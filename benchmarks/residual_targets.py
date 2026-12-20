"""Account for Debian rows still lacking an IR observation, using package target manifests."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

from compare_recovery import read_run,tally
from debian_corpus import DB, ROOT, isolated, save, snapshot
from paired_alarm_review import check_coordinates


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def literal_list(path,key):
    text=path.read_text().replace("\\\n"," ")
    value,=re.findall(r"^"+re.escape(key)+r"\s*=\s*([^\n]+)",text,re.M)
    words=value.split()
    if not all(re.fullmatch(r"[\w.+-]+",s) for s in words):
        raise ValueError("not a literal source list: "+key)
    return words


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("baseline",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--workers",type=int,default=6)
    opt=p.parse_args()
    out=opt.output.resolve();out.mkdir(parents=True,exist_ok=False)
    rows=read_run(opt.baseline)
    profile=json.loads((opt.baseline/"summary.json").read_text())
    gt={(g["package"],g["alarm_index"]):g for g in json.loads(DB.read_text())["records"]}
    if len(rows)!=405 or rows.keys()!=gt.keys() or sha(DB)!=profile["gt_sha256"]:
        raise ValueError("expected an identical complete 405-alarm ledger")
    for key,r in rows.items(): check_coordinates(r,gt[key])
    todo=[r for r in rows.values() if "source_ir" not in r]
    if {r["package"] for r in todo}!={"mlock","libplib1","dcraw"}: raise ValueError("unexpected residual set")
    folders={r["package"]:Path(r["root"]) for r in todo}
    inc=[ROOT/"build"/s/"sysroot/usr/include" for s in ("debian-gl-headers","focal-target-deps","jammy-sdk")]
    flags=[v for i in inc for v in ("-idirafter",str(i),"-idirafter",str(i/"x86_64-linux-gnu"))]
    receipts={}
    modules={}
    def build(name,cwd,units,extra,recipe):
        dst=out/name;dst.mkdir()
        def compile_one(src):
            obj=dst/(src.name+".bc")
            cmd=["clang++-10" if src.suffix==".cxx" else "clang-10","-O0","-gline-tables-only",
                 "-Xclang","-disable-O0-optnone","-emit-llvm",*extra,*flags,"-c",str(src),"-o",str(obj)]
            proc=subprocess.run(cmd,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            if proc.returncode: raise ValueError(f"{src}: {proc.stdout[-1200:]}")
            return obj,dict(source=str(src),sha256=sha(src),object_sha256=sha(obj),command=cmd)
        with ThreadPoolExecutor(opt.workers) as pool: built=list(pool.map(compile_one,units))
        mod=dst/"module.bc"
        subprocess.run(["llvm-link-10",*[str(o) for o,_ in built],"-o",str(mod)],check=True)
        funcs=json.loads(subprocess.check_output([ROOT/"build/target-index",mod]))
        locs={(str(Path(f).resolve()),line) for d in funcs.values() for f,ll in d["files"].items() for line in ll}
        receipts[name]=dict(recipe=str(recipe),recipe_sha256=sha(recipe),units=[r for _,r in built],
                            module_sha256=sha(mod),defines_main="main" in funcs)
        modules[name]=mod,locs

    root=folders["dcraw"]; recipe=root/"Makefile.am"
    dc={}
    for name in ("dcparse","dcfujigreen","dcraw"):
        if name not in literal_list(recipe,"bin_PROGRAMS"): raise ValueError(name)
        unit,=literal_list(recipe,name+"_SOURCES")
        extra=literal_list(recipe,"dcraw_CFLAGS") if name=="dcraw" else []
        build(name,root,[root/unit],extra,recipe)
        if not receipts[name]["defines_main"]: raise ValueError("missing independent main: "+name)
        dc[str(root/unit)]=name
    root=folders["mlock"]/"src/mlock"; recipe=root/"Makefile"
    if not re.search(r"^mlock:\s*mlock\.o\s*\n\s*\$\(CC\) \$\(CFLAGS\) -o mlock mlock\.o\s*$",
                     recipe.read_text(),re.M): raise ValueError("mlock link recipe changed")
    build("mlock",root,[root/"mlock.c"],[],recipe)
    if not receipts["mlock"]["defines_main"]: raise ValueError("missing mlock main")
    root=folders["libplib1"]/"src/ssg"; recipe=root/"Makefile.am"
    units=[root/s for s in literal_list(recipe,"libplibssg_la_SOURCES") if s.endswith(".cxx")]
    build("plibssg",root,units,["-std=gnu++98","-I"+str(root.parent/"sg"),"-I"+str(root.parent/"util")],recipe)
    save(out/"builds.json",receipts)
    plib=[r for r in todo if r["package"]=="libplib1"]
    with tempfile.TemporaryDirectory() as tmp:
        script,hashes=snapshot(tmp,profile["backend"])
        if hashes!=profile["worker_files_sha256"]: raise ValueError("baseline worker mismatch")
        budget=profile["budget"]
        res=isolated(dict(budget,stage="analyze",objects=[str(modules["plibssg"][0])],
             coordinates=[[r["source"],r["sink"]] for r in plib],memory_gib=budget["worker_memory_gib"],
             **{k:profile[k] for k in ("backend","libc_models","guard_intervals","audit_intervals")}),script)
    save(out/"plib_worker.json",res)
    if not res["ok"] or len(res["rows"])!=len(plib): raise ValueError("incomplete plib analysis")
    for r,diag in zip(plib,res["rows"]):
        r.update(previous_status=r["status"],**diag,analysis_ran=res["stats"]["ran"],target_scope="libplibssg")
    for r in todo:
        if r["package"]=="libplib1": continue
        owners=[dc[r[k][0]] for k in ("source","sink")] if r["package"]=="dcraw" else ["mlock","mlock"]
        if r["package"]=="dcraw" and owners[0]==owners[1]: raise ValueError("expected separate images")
        for k,name in zip(("source","sink"),owners):
            r[k+"_ir"]=tuple(r[k]) in modules[name][1]
        if r["package"]=="mlock" and (r["source_ir"] or r["sink_ir"]): raise ValueError("unexpected mlock coordinate")
        r.update(previous_status=r["status"],analysis_ran=False,target_scope=owners,
                 status="separate_executables" if r["package"]=="dcraw" else "absent_from_mlock_executable")
    complete=sum(all(type(r.get(k+"_ir")) is bool for k in ("source","sink")) for r in rows.values())
    if complete!=405: raise ValueError("some IR observations missing")
    save(out/"alarms.json",list(rows.values()))
    result=dict(scope="IR inspection can be negative or per executable; not a shared value-flow search",
                gt_sha256=sha(DB),parent_ledger_sha256=sha(opt.baseline/"alarms.json"),ir_inspected=complete,
                overall=tally(rows.values()),without_value_search=Counter(r["status"] for r in rows.values() if not r.get("analysis_ran")))
    save(out/"summary.json",result)
    print(json.dumps(result,indent=2))


if __name__=="__main__": main()
