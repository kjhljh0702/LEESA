"""Static control using the configured executable's object list (never build/run the executable)."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import shlex
import subprocess
import tempfile

from compare_recovery import data, read_run, tally
from debian_corpus import ROOT, save, snapshot, isolated


def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()


def compile_target(build,root,out,jobs):
    dry=subprocess.check_output(["make","-Bn","-o","makefile","-o","configure","-o","configure.in",
                                 "-o","src/autoconf.h","V=1","zangband"],cwd=build,text=True)
    commands=[shlex.split(line) for line in dry.splitlines() if line.startswith("clang-10 ")]
    link,=[cmd for cmd in commands if "-c" not in cmd and "zangband" in cmd]
    objects=[arg for arg in link if arg.endswith(".o")]
    units={}
    generated={}
    for cmd in commands:
        if "-c" not in cmd: continue
        oi=cmd.index("-o")+1
        obj=cmd[oi]
        if obj not in objects: continue  # host code-generator objects are not game objects
        src,=[arg for arg in cmd if arg.endswith(".c")]
        if obj in units or Path(src).is_absolute() or ".." in Path(src).parts:
            raise ValueError("duplicate object or invalid source path")
        if (root/src).is_file():
            if sha(root/src)!=sha(build/src): raise ValueError("changed source")
        else:
            spec=Path(src).with_suffix(".pkg")
            if not (root/spec).is_file() or sha(root/spec)!=sha(build/spec) or not (build/src).is_file():
                raise ValueError("generate official Lua bindings from unchanged .pkg inputs first: "+src)
            generated[src]=dict(input=str(spec),input_sha256=sha(root/spec),source_sha256=sha(build/src),
                                generator_sha256=sha(build/"src/lua/tolua"))
        dst=out/(obj+".bc")
        dst.parent.mkdir(parents=True,exist_ok=True)
        cmd[oi]=str(dst)
        cmd+=["-O0","-gline-tables-only","-Xclang","-disable-O0-optnone","-emit-llvm",
              "-fdebug-prefix-map="+str(build)+"="+str(root)]
        units[obj]=(src,dst,cmd)
    if set(units)!=set(objects) or len(objects)!=len(units):
        raise ValueError("compiler recipes do not cover the final link inputs exactly")
    def compile(k):
        src,dst,cmd=units[k]
        r=subprocess.run(cmd,cwd=build,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,timeout=120)
        return dict(source=src,source_sha256=sha(build/src),ok=r.returncode==0,
                    error=next((s for s in r.stderr.splitlines() if "error:" in s),""),
                    bitcode_sha256=sha(dst) if r.returncode==0 else None)
    with ThreadPoolExecutor(jobs) as pool: receipts=list(pool.map(compile,objects))
    save(out/"builds.json",dict(target="zangband",units=receipts,generated=generated,makefile_sha256=sha(build/"makefile"),
                               config_sha256=sha(build/"src/autoconf.h"),dry_run_sha256=hashlib.sha256(dry.encode()).hexdigest()))
    print("built",sum(r["ok"] for r in receipts),"/",len(objects),flush=True)
    if not all(r["ok"] for r in receipts): raise ValueError("not a complete target; see builds.json")
    mod=out/"target.bc"
    subprocess.run(["llvm-link-10",*(str(units[k][1]) for k in objects),"-o",mod],check=True,timeout=120)
    return mod


def closure(graph,roots):
    todo=list(roots); seen=set(todo)
    while todo:
        for dest in graph[todo.pop()]:
            if dest not in seen: seen.add(dest);todo.append(dest)
    return seen


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for key in ("baseline","build","output"): p.add_argument(key,type=Path)
    p.add_argument("--jobs",type=int,default=6)
    p.add_argument("--search",action="store_true")
    o=p.parse_args()
    base=data(o.baseline,"summary")
    rows=[r for (pkg,_),r in read_run(o.baseline).items() if pkg=="zangband-data"]
    root,={Path(r["root"]).resolve() for r in rows}
    build=o.build.resolve()
    if root==build or not (build/"config.status").is_file(): raise ValueError("use configured private copy")
    out=o.output.resolve();out.mkdir(parents=True,exist_ok=False)
    mod=compile_target(build,root,out,o.jobs)
    index=json.loads(subprocess.check_output([ROOT/"build/target-index",mod],timeout=120))
    graph={f:r["direct"] for f,r in index.items()}
    inverse={f:set() for f in graph}
    for f,children in graph.items():
        for g in children: inverse[g].add(f)
    live=closure(graph,["main"])
    def owners(pos): return {f for f,r in index.items() if pos[1] in r["files"].get(pos[0],[])}
    reports=[]
    for r in rows:
        a,b=owners(r["source"]),owners(r["sink"])
        reports.append(dict(package=r["package"],alarm=r["alarm"],label=r["label"],previous_status=r["status"],
                            source_ir=bool(a),sink_ir=bool(b),main_directly_reaches_both=bool(a&live and b&live),
                            common_direct_ancestor=bool(closure(inverse,a)&closure(inverse,b))))
    report=dict(scope="entire configured target; structural flags do not establish ordering, feasibility or value flow",
                baseline_ledger_sha256=sha(o.baseline/"alarms.json"),bitcode_sha256=sha(mod),
                functions=len(graph),directly_reachable_from_main=len(live),alarms=reports)
    save(out/"structural.json",report)
    if o.search:
        b=base["budget"]
        with tempfile.TemporaryDirectory() as tmp:
            script,hashes=snapshot(tmp,base["backend"])
            if hashes!=base["worker_files_sha256"]: raise ValueError("baseline engine changed")
            result=isolated(dict(b,stage="analyze",objects=[str(mod)],backend=base["backend"],
                memory_gib=b["worker_memory_gib"],libc_models=base["libc_models"],guard_intervals=base["guard_intervals"],
                audit_intervals=base["audit_intervals"],coordinates=[[r["source"],r["sink"]] for r in rows]),script)
        save(out/"worker.json",result)
        if not result.get("ok") or len(result["rows"])!=len(rows):
            raise ValueError("full-target search incomplete; see worker.json")
        for r,observation in zip(rows,result["rows"]): r.update(observation,analysis_ran=result["stats"]["ran"])
        save(out/"alarms.json",rows)
        print("target search",tally(rows))
    print("structural",dict(Counter((r["main_directly_reaches_both"],r["common_direct_ancestor"]) for r in reports)))


if __name__=="__main__": main()
