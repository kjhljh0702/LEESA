"""Compare direct-call connectivity in endpoint modules vs the configured XSane object list."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile
from debian_corpus import engine_for, isolated, snapshot
from cfg_paths import location
from frontend import load
from worklist import reverse_distances

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("run","makefile","out"): p.add_argument(k,type=Path)
    o=p.parse_args()
    def get(n): return json.loads((o.run/(n+".json")).read_text())
    rows=[r for r in get("alarms") if r["package"]=="xsane-common"]
    roots={Path(r["root"]) for r in rows}
    if len(roots)!=1: raise ValueError("expected one package root")
    root=roots.pop()
    if root.name!="xsane-0.999": raise ValueError("wrong release")
    text=o.makefile.read_text().replace("\\\n"," ")
    value,=re.findall(r"^XSANE_OBJS\s*=([^\n]+)",text,re.M)
    objs=value.split()
    if not objs or len(set(objs))!=len(objs) or not all(re.fullmatch(r"xsane(?:-[a-z0-9-]+)?\.o",v) for v in objs):
        raise ValueError("unexpected Makefile list")
    files=[root/"src"/(v[:-2]+".c") for v in objs]
    bu=get("builds")
    flags=bu[str(root/"src/xsane-save.c")]["flags"]
    if flags!=bu[str(root/"src/xsane-viewer.c")]["flags"]: raise ValueError("inconsistent shared CPPFLAGS")
    o.out.mkdir(parents=True,exist_ok=False)
    def save(n,v): (o.out/(n+".json")).write_text(json.dumps(v,indent=2)+"\n")
    with tempfile.TemporaryDirectory() as temp:
        temp=Path(temp)
        def build(f):
            obj=temp/(f.stem+".bc")
            c=subprocess.run(["clang-10",*flags,"-gline-tables-only","-O0","-Xclang","-disable-O0-optnone",
                              "-emit-llvm","-c",str(f),"-o",str(obj)],cwd=root,capture_output=True,timeout=90)
            return obj,(None if not c.returncode else c.stderr.decode(errors="replace")[-1400:])
        with ThreadPoolExecutor(4) as pool: builds=dict(zip(files,pool.map(build,files)))
        failures={str(f):err for f,(_,err) in builds.items() if err}
        good=[obj for obj,err in builds.values() if not err]
        receipt=dict(makefile_sha256=hashlib.sha256(o.makefile.read_bytes()).hexdigest(),units=len(files),
                     built=len(good),errors=failures,flags=flags,source_objects=objs)
        save("build",receipt)
        if not good: raise RuntimeError("no program objects compiled")
        def common(objects,subset):
            program=load(objects,[])
            callers=defaultdict(set)
            targets={tuple(r[k]) for r in subset for k in ("source","sink")}
            owners=defaultdict(set)
            for fn,b in program.items():
                for block in b["blocks"]:
                    for i in block["instructions"]:
                        if i.get("callee"): callers[i["callee"]].add(fn)
                        loc=location(i)
                        if loc in targets: owners[loc].add(fn)
            result={}
            for r in subset:
                a,b=[reverse_distances(callers,owners[tuple(r[k])]) for k in ("source","sink")]
                result[r["alarm"]]=sorted(a.keys()&b.keys())
            return result
        baseline={}
        for fs in {tuple(sorted({r["source"][0],r["sink"][0]})) for r in rows}:
            subset=[r for r in rows if tuple(sorted({r["source"][0],r["sink"][0]}))==fs]
            baseline.update(common([builds[Path(f)][0] for f in fs],subset))
        larger=common(good,rows)
        structural=[dict(alarm=r["alarm"],endpoint_common_roots=baseline[r["alarm"]],
                         expanded_common_roots=larger[r["alarm"]]) for r in rows]
        save("common_roots",structural)
        engine_for("native")
        script,hashes=snapshot(temp,"native")
        req=dict(stage="analyze",objects=list(map(str,good)),coordinates=[(r["source"],r["sink"]) for r in rows],
                 max_states=350000,timeout=300,backend="native",search="corridor",memory_gib=7,
                 max_depth=2600,loop_unroll=5,libc_models=True,guard_intervals=True,root_retry=True)
        result=isolated(req,script)
        save("flow",result)
        summary=dict(compile_scope="all declared application objects" if not failures else "compiled subset only",
                     compiled=len(good),declared=len(files),alarms=len(rows),endpoint_common=sum(map(bool,baseline.values())),
                     larger_common=sum(map(bool,larger.values())),worker_ok=result["ok"],worker_files_sha256=hashes,
                     exact=sum(x["status"]=="exact_flow" for x in result.get("rows",[])),
                     alarm_order=[r["alarm"] for r in rows],note="common ancestry is neither ordered control flow nor value propagation")
        save("summary",summary)
        print(json.dumps({k:v for k,v in summary.items() if k not in ("worker_files_sha256","alarm_order")}))
        if not result["ok"]: raise RuntimeError(result.get("error",result["status"]))

if __name__=="__main__": main()
