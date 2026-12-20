"""Can the project provide a body in a partial IR link? Not a Debian binary replay."""
import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shlex
import subprocess
import tempfile

def actual_body(program, name, source, sink, index):
    """Require the exact call result in the indicated operand, same function/block."""
    def position(i):
        return (str((Path(i.get("directory",""))/i.get("file","")).resolve()),i.get("line"),i.get("column"))
    hits=[]
    for fn in program.values():
        for block in fn["blocks"]:
            earlier={}
            for ins in block["instructions"]:
                if position(ins)==sink and ins.get("callee")=="sprintf":
                    ref=ins["operands"][index] if 0<=index<len(ins["operands"]) else None
                    producer=earlier.get(ref,{})
                    hits.append(bool(producer.get("callee")==name and position(producer)==source
                                     and producer.get("local_body_call")))
                if "result" in ins: earlier[ins["result"]]=ins
    return hits==[True]


def library_options(root):
    configure=(root/"configure.ac").read_text().splitlines()
    if ('GRASS_VERSION_FILE=include/VERSION' not in configure or
            'GRASS_VERSION_DATE=`sed -n 4p "${GRASS_VERSION_FILE}"`' not in configure):
        raise ValueError("unknown GRASS_VERSION_DATE source")
    date=(root/"include/VERSION").read_text().splitlines()[3]
    if not date.isascii() or not date.isdecimal():
        raise ValueError("unexpected release date")
    recipe,=(l.partition("=")[2] for l in (root/"lib/gis/Makefile").read_text().splitlines()
             if l.startswith("EXTRA_CFLAGS ="))
    args=shlex.split(recipe.replace("$(GRASS_VERSION_DATE)",date))
    if args != ['-DGRASS_VERSION_DATE="'+date+'"']:
        raise ValueError("unexpected GIS library compile flags")
    return args


def audit(out,workers):
    from write_extent_audit import B, ROOT, sha
    read=lambda p:json.loads(p.read_bytes())
    base=B/"debian405_caller_extents"
    events=B/"debian405_return_providers"
    flows=B/"debian405_ncat_abi"
    alarms=read(events/"alarms.json")
    if (len(alarms)!=405 or read(events/"summary.json")["flow_ledger_sha256"]!=sha(flows/"alarms.json")
            or read(base/"builds.json")!=read(events/"builds.json")): raise ValueError("unpaired receipts")
    # The first inventory predated the AST call-column fields. Use the final
    # disclosures and rejoin the original write calls by replaying the sink TU.
    from write_checks import inspect
    subset=[r for r in alarms if r["package"]=="grass-doc" and r["gt"] and r["qualifier"]=="BufferOverflow."
            and r["assessment"]=="length_unresolved" and any(s.get("unbounded_return_forms") for s in r.get("calls",()))]
    roots={Path(r["root"]) for r in read(flows/"alarms.json") if r["package"]=="grass-doc"}
    root,=roots
    gis=root/"lib/gis"
    builds={b["file"]: b for b in read(base/"builds.json")}
    options={tuple(b["flags"]) for b in builds.values() if Path(b["file"]).parent==gis and b["cwd"]==str(root)}
    flags,=options
    sink_units={r["unit"] for r in subset}
    sites={}
    for u in sorted(sink_units):
        b=builds[u]
        if b["sha256"]!=sha(Path(u)) or b["error"]: raise ValueError("source changed")
        result=inspect((u,b["flags"],b["cwd"]))
        if "error" in result: raise ValueError(result["error"])
        sites[u]=result["sites"]
    targets=[]
    for r in subset:
        for s in sites[r["unit"]]:
            if (s["file"],s["line"])!=(r["file"],r["line"]): continue
            for d in s.get("unbounded_return_declarations",()):
                targets.append((r,s,d))
    names={d["name"] for _,_,d in targets}
    if not names: raise ValueError("empty provider set")
    needles=[n.encode() for n in names]
    sources=[]
    for p in sorted(gis.glob("*.c")):
        content=p.read_bytes()
        if any(n in content for n in needles): sources.append(p)
    extra=library_options(root)
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        def compile_bc(path,opts,cwd,obj):
            return subprocess.run(["clang-10",*opts,"-O0","-gline-tables-only","-emit-llvm","-c",path,"-o",obj],
                                  cwd=cwd,capture_output=True,timeout=60)
        def provider(item):
            i,p=item
            obj=tmp/f"lib{i}.bc"
            proc=compile_bc(p,[*flags,*extra],root,obj)
            if proc.returncode: return p,obj,None,proc.stderr.decode(errors="replace")[-2000:]
            syms=subprocess.check_output(["llvm-nm-10","--defined-only","--extern-only","--format=posix",obj],text=True)
            return p,obj,sorted(v[0] for line in syms.splitlines() if len(v:=line.split())>=2 and v[1]=="T" and v[0] in names),None
        providers=defaultdict(list); receipts=[]
        with ThreadPoolExecutor(workers) as pool:
            for p,obj,defined,error in pool.map(provider,enumerate(sources)):
                receipts.append(dict(source=str(p.relative_to(root)),sha256=sha(p),defined=defined,error=error))
                for n in defined or (): providers[n].append((p,obj))
        rows=[]
        for j,u in enumerate(sorted(sink_units)):
            selected=[(r,s,d) for r,s,d in targets if r["unit"]==u]
            b=builds[u]; obj=tmp/f"sink{j}.bc"
            compile_bc(u,b["flags"],b["cwd"],obj).check_returncode()
            others={o for _,_,d in selected if len(providers[d["name"]])==1 for p,o in providers[d["name"]] if p!=Path(u)}
            linked=tmp/f"linked{j}.bc"
            subprocess.run(["llvm-link-10",obj,*sorted(others),"-o",linked],check=True,timeout=60)
            program=json.loads(subprocess.check_output([ROOT/"build/ir-dump",linked],timeout=60))
            for r,s,d in selected:
                n=d["name"]
                source=(str((Path(b["cwd"])/d["call_file"]).resolve()),d["call_line"],d["call_column"])
                sink=(s["file"],s["line"],s["column"])
                rows.append(dict(alarm=r["alarm"],name=n,argument=d["argument"],declaration_shape=d["shape"],
                                 unique_candidate=len(providers[n])==1,
                                 body_in_link=bool(program.get(n,{}).get("blocks")),
                                 exact_operand_with_body=actual_body(program,n,source,sink,d["argument"])))
    by_alarm=defaultdict(list)
    for r in rows: by_alarm[r["alarm"]].append(r)
    summary=dict(alarms=len(by_alarm),occurrences=len(rows),candidate_objects=len(sources),
                 candidate_compile_failures=sum(r["defined"] is None for r in receipts),
                 unique_project_definitions=sum(len(providers[n])==1 for n in names),names=len(names),
                 resolved_occurrences=sum(r["exact_operand_with_body"] for r in rows),
                 alarms_all_operands_resolved=sum(all(v["exact_operand_with_body"] for v in a) for a in by_alarm.values()),
                 install_manifest_sha256=sha(root/"debian/grass-doc.install"),
                 library_extra_flags=extra,
                 library_config_sha256={p:sha(root/p) for p in ("lib/gis/Makefile","configure.ac","include/VERSION")},
                 flags=flags,caller_receipts_sha256=sha(base/"builds.json"),
                 scope="Selected source objects only. Neither an installed binary nor proof of runtime binding or length.")
    out.mkdir(parents=True,exist_ok=False)
    for n,v in (("summary",summary),("rows",rows),("objects",receipts)):
        (out/(n+".json")).write_text(json.dumps(v,indent=2)+"\n")
    print(json.dumps(summary,indent=2))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("out",type=Path)
    p.add_argument("--workers",type=int,default=4)
    a=p.parse_args()
    if a.out.exists() or a.workers<=0: p.error("use a new directory and positive workers")
    audit(a.out,a.workers)
