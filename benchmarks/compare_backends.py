"""Offline A/B replay of the buildable Debian audit modules in filename order."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import gc
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
from statistics import median
from time import monotonic
from types import SimpleNamespace

from debian_corpus import DB, ROOT, corpus, engine_for, group_units, load, profile, save, score_module


def budget(**extra):
    return SimpleNamespace(max_states=90000, timeout=180, search="guided",max_depth=1536,
                           max_loop_unroll=3,max_recursion_depth=4,max_call_depth=80,**extra)


def fixed(repeats):
    files=sorted((ROOT.parent/"debian_source_refetch_20260514/sources/newmail-0.5").glob("*.c"))
    p=load(files,[])
    sources,sinks=profile(p)
    cfg=dict(entries=["main"],sources=sources,sinks=sinks)
    results=[]
    for i in range(repeats):
        for name in (("python","native") if i%2==0 else ("native","python")):
            gc.collect()
            engine=engine_for(name)
            start=monotonic()
            a=engine(p,cfg,budget())
            a.run()
            secs=monotonic()-start
            h=hashlib.sha256()
            for data in (a.nodes,sorted((k,sorted(v)) for k,v in a.deps.items()),
                         sorted(a.src.items()),sorted(a.sinks.items()),a.hits,a.bindings,
                         a.cuts,a.notes,a.pruned):
                h.update(json.dumps(data,sort_keys=True,separators=(",",":")).encode()+b"\n")
            results.append(dict(backend=name,seconds=secs,states=len(a.nodes),hits=len(a.hits),
                                evidence_sha256=h.hexdigest()))
            del a
    if len({r["evidence_sha256"] for r in results})!=1:
        raise ValueError("engine outputs diverged; speed comparison is not valid")
    return dict(runs=results,median_seconds={n:median(r["seconds"] for r in results if r["backend"]==n)
                                             for n in ("python","native")})


def prepare(tmp, audit):
    meta=json.loads((audit/"summary.json").read_text())
    if meta["gt_sha256"]!=hashlib.sha256(DB.read_bytes()).hexdigest():
        raise ValueError("GT has changed")
    groups,roots=group_units(corpus(DB))
    # Freeze inclusion and build flags; order ignores all labels, rates and hits.
    mods=sorted(tuple(Path(p) for p in m["units"]) for m in json.loads((audit/"modules.json").read_text()))
    flags=json.loads((audit/"builds.json").read_text())
    units=sorted({p for group in mods for p in group})
    objects={p:tmp/(str(i)+".bc") for i,p in enumerate(units)}
    def compile_one(p):
        cmd=["clang-10" if p.suffix==".c" else "clang++-10",*flags[str(p)]["flags"],
             "-O0","-Xclang","-disable-O0-optnone","-gline-tables-only","-emit-llvm","-c",str(p),"-o",str(objects[p])]
        subprocess.run(cmd,cwd=str(roots[p]),check=True,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,timeout=45)
    with ThreadPoolExecutor(4) as pool: list(pool.map(compile_one,units))
    todo=[]
    for i,g in enumerate(mods):
        file=tmp/("ir-%03d.json"%i)
        file.write_bytes(json.dumps(load([objects[p] for p in g],[]),separators=(",",":")).encode())
        todo.append((file,g,groups[g]))
    # Populate filesystem cache before either arm. Include JSON decoding in both.
    for file,_,_ in todo: file.read_bytes()
    return todo


def timed(todo, name, seconds):
    gc.collect()
    engine_for(name)
    start=monotonic()
    limit=budget(backend=name,wall_deadline=start+seconds)
    result=[]
    for file,units,rows in todo:
        if monotonic()>=limit.wall_deadline: break
        p=json.loads(file.read_bytes())
        _,_,_,hits,_,stats=score_module(p,limit)
        found=[dict(package=r["package"],alarm=r["alarm"],label=r["label"])
               for r in rows if (r["source"],r["sink"]) in hits]
        result.append(dict(units=list(map(str,units)),alarms=len(rows),found=found,
                           states=stats["states"],timeout="timeout" in stats["cuts"]))
        del p
    return dict(seconds=monotonic()-start,modules_started=len(result),
                states=sum(r["states"] for r in result),
                matches_by_label=dict(Counter(x["label"] for r in result for x in r["found"])),modules=result)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output",type=Path,required=True)
    ap.add_argument("--seconds",type=int,default=120)
    ap.add_argument("--repeats",type=int,default=3)
    ap.add_argument("--audit",type=Path,default=ROOT/"benchmarks/debian405_configured")
    opts=ap.parse_args()
    if min(opts.repeats,opts.seconds)<1 or opts.output.exists(): ap.error("positive budgets and new output required")
    cpu=min(os.sched_getaffinity(0))
    with tempfile.TemporaryDirectory(prefix="leesa-ab-") as temp:
        todo=prepare(Path(temp),opts.audit)
        os.sched_setaffinity(0,{cpu})
        out=dict(cpu=cpu,scope="one core, precompiled GT-scoped modules, lexical order, separate non-overlapping arms",
                 budget_seconds=opts.seconds,module_count=len(todo),alarm_count=sum(len(r) for _,_,r in todo),timed={})
        for name in ("python","native"):
            out["timed"][name]=timed(todo,name,opts.seconds)
            print(name,out["timed"][name]["matches_by_label"],flush=True)
        out["fixed"]=fixed(opts.repeats)
        save(opts.output,out)
        print(out["fixed"]["median_seconds"])


if __name__=="__main__": main()
