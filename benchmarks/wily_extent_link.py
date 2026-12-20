"""Compile-only replay: compare each wily sink TU with the same objects in one link."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile

from call_extents import AST, TOOL, corroborate
from juliet_suite import ROOT, digest
from write_checks import inspect

B=ROOT/"benchmarks"


def run(cmd,cwd):
    p=subprocess.run(cmd,cwd=cwd,capture_output=True,timeout=90)
    if p.returncode: raise ValueError(str(cmd[:2])+" "+p.stderr.decode(errors="replace")[-2200:])
    return p.stdout


def replay(tmp,workers):
    read=lambda path:json.loads(path.read_bytes())
    old=B/"debian405_reconverged_call_extents"
    base=B/"debian405_caller_extents"
    parent=read(old/"summary.json")
    if parent["tools"]!={p.name:digest(p) for p in (AST,TOOL)}: raise ValueError("different checkers")
    rows=[r for r in read(old/"rows.json") if r["package"]=="wily"]
    sources={r["sink"][0] for r in rows}
    builds=[b for b in read(base/"builds.json") if b["file"] in sources]
    if {b["file"] for b in builds}!=sources or any(digest(Path(b["file"]))!=b["sha256"] for b in builds):
        raise ValueError("missing or changed TU")
    flags,={tuple(b["flags"]) for b in builds}
    root,={Path(b["cwd"]) for b in builds}
    recipe={}
    files={}
    for sub,var in (("wily","OBJECTS"),("libmsg","OBJS"),("libframe","OBJS"),("libXg","OBJS")):
        path=root/sub/"Makefile.in"; txt=path.read_text().replace("\\\n"," ")
        recipe[str(path.relative_to(root))]=digest(path)
        if sub=="wily" and not all(s in txt for s in (
            "TARGET=wily","OPTS=-DNDEBUG","MYLIBS=../libmsg/libmsg.a ../libframe/libframe.a ../libXg/libXg.a",
            "$(CC) $(LDFLAGS) -o $(TARGET) $(OBJECTS) $(MYLIBS) $(XLIBS)")):
            raise ValueError("changed application recipe")
        members,=re.findall("^"+var+r"\s*=([^\n]+)",txt,re.M)
        names=members.split()
        if not names or len(set(names))!=len(names) or not all(re.fullmatch(r"\w+\.o",n) for n in names):
            raise ValueError("unrecognized member list")
        files[sub]=[root/sub/(n[:-2]+".c") for n in names]
        (tmp/sub).mkdir()
    def build(p):
        sub=p.parent.name; dst=tmp/sub/p.stem
        opts=[*flags,*(["-DNDEBUG"] if sub=="wily" else [])]
        bc=dst.with_suffix(".bc"); obj=dst.with_suffix(".o")
        run(["clang-10",*opts,"-O0","-Xclang","-disable-O0-optnone","-gline-tables-only",
             "-emit-llvm","-c",p,"-o",bc],root)
        run(["llc-10","-relocation-model=pic","-filetype=obj",bc,"-o",obj],root)
        return p,(bc,obj,opts)
    with ThreadPoolExecutor(workers) as pool: objects=dict(pool.map(build,[p for group in files.values() for p in group]))
    archives=[]
    for sub in ("libmsg","libframe","libXg"):
        lib=sub+".a"
        run(["ar","rcs",lib,*[objects[p][1] for p in files[sub]]],tmp)
        archives.append(lib)
    run(["clang-10","-Wl,-Map=link.map","-o","wily.bin",*[objects[p][1] for p in files["wily"]],
         *archives,"-lXt","-lX11","-lm"],tmp)
    maptext=(tmp/"link.map").read_text()
    # GNU ld lists selected archive members at the start of the map. Parse
    # only that section (discarded and input sections can also repeat names).
    if not maptext.startswith("Archive member included"): raise ValueError("unexpected linker map format")
    sections=maptext.split("\n\n")
    used=set(re.findall(r"^(lib\w+)\.a\((\w+\.o)\)",sections[1],re.M))
    selected=[*files["wily"],*[p for sub in ("libmsg","libframe","libXg") for p in files[sub]
                              if (sub,p.stem+".o") in used]]
    if len(selected)!=len(files["wily"])+len(used) or not all(any(k[0]==a[:-2] for k in used) for a in archives):
        raise ValueError("incomplete archive map: "+str(used))
    linked=tmp/"link.bc"
    run(["llvm-link-10",*[objects[p][0] for p in selected],"-o",linked],root)
    def measure(bc):
        ssa=tmp/"analysis.bc"
        run(["opt-10","-mem2reg",bc,"-o",ssa],root)
        return json.loads(run([TOOL,ssa],root))
    whole=measure(linked)
    reports={}
    for f in sources:
        path=Path(f)
        if path not in selected: continue
        bc,_,opts=objects[path]
        parsed=inspect((f,opts,root))
        if "error" in parsed: raise ValueError(parsed["error"])
        sites=parsed["sites"]
        reports[f]=[corroborate(sites,ir,root) for ir in (measure(bc),whole)]
    def evaluate(call_sites,sink):
        hits=[s for s in call_sites if list(s["where"][:2])==sink and s["status"]=="matched"]
        contexts=[c for s in hits for c in s["contexts"]]
        return dict(matched=bool(hits),direct_callers=max((s["direct_callers"] for s in hits),default=0),
                    inspected=sum(bool(c["callers"]) for c in contexts),
                    allocation=any(c["allocation_remaining"] is not None for c in contexts),
                    literal=any("literal_bytes" in a for c in contexts for a in c["open_strings"]),
                    exceeds=any(c["exceeds"] for c in contexts))
    results=[]
    for r in rows:
        f=r["sink"][0]
        row=dict(alarm=r["alarm"],label=r["gt"],focus=r["focus"],in_target=f in reports)
        if f in reports: row["local"],row["linked"]=[evaluate(a,r["sink"]) for a in reports[f]]
        results.append(row)
    present=[r for r in results if r["in_target"]]
    report=dict(rows=len(rows),in_target=len(present),focused=sum(r["focus"] for r in present),
                listed_objects=len(objects),linked_objects=len(selected),archives={s:sum(x[0]==s for x in used) for s in files if s!="wily"},
                recipes=recipe,flags=flags,app_extra=["-DNDEBUG"],parent_sha256=digest(old/"rows.json"),
                normalized_linker_map_sha256=hashlib.sha256(maptext.replace(str(tmp),"WORKDIR").encode()).hexdigest(),
                by_arm={arm:{k:sum(bool(r[arm][k]) for r in present) for k in ("matched","direct_callers","inspected","allocation","literal","exceeds")}
                        for arm in ("local","linked")})
    receipts=[dict(file=str(p.relative_to(root)),sha256=digest(p),linked=p in selected,
                   bitcode_sha256=digest(objects[p][0])) for p in objects]
    return results,report,receipts,maptext.replace(str(tmp),"WORKDIR")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("out",type=Path)
    p.add_argument("--workers",type=int,default=4)
    a=p.parse_args()
    if a.out.exists() or a.workers<1:p.error("fresh output directory and positive workers required")
    with tempfile.TemporaryDirectory() as tmp: rows,s,objects,maptext=replay(Path(tmp),a.workers)
    a.out.mkdir(parents=True)
    for name,v in (("rows",rows),("summary",s),("objects",objects)):
        (a.out/(name+".json")).write_text(json.dumps(v,indent=2)+"\n")
    (a.out/"link.map").write_text(maptext)
    print(json.dumps(s,indent=2))
