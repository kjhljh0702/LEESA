"""Measure plain wall time separately from cProfile instrumentation on newmail."""
import argparse
import cProfile
import gc
import json
import pstats
from pathlib import Path
from time import perf_counter
from types import SimpleNamespace

from debian_corpus import ROOT, Analysis, load, profile, validate


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output",type=Path,required=True)
    ap.add_argument("--max-states",type=int,default=90000)
    opts=ap.parse_args()
    if opts.max_states<1 or opts.output.exists(): ap.error("positive max-states and a new output required")
    files=sorted((ROOT.parent/"debian_source_refetch_20260514/sources/newmail-0.5").glob("*.c"))
    start=perf_counter()
    program=load(files,[])
    front=perf_counter()-start
    s,t=profile(program)
    cfg=dict(entries=["main"],sources=s,sinks=t)
    validate(program,cfg)
    limits=SimpleNamespace(max_states=opts.max_states,timeout=180,search="guided",
                           max_depth=1536,max_loop_unroll=3,max_recursion_depth=4,max_call_depth=80)
    def explore():
        a=Analysis(program,cfg,limits)
        a.run()
        return dict(states=len(a.nodes),hits=len(a.hits),cuts=dict(a.cuts))
    start=perf_counter()
    plain=explore()
    plain_seconds=perf_counter()-start
    gc.collect()
    profiler=cProfile.Profile()
    again=profiler.runcall(explore)
    if plain!=again: raise RuntimeError("runs did not explore the same counts")
    stats=pstats.Stats(profiler)
    times=sorted((dict(function=name,file=Path(file).name,line=line,calls=count,
                       self_seconds=round(own,4),inclusive_seconds=round(full,4))
                  for (file,line,name),(_,count,own,full,_) in stats.stats.items()),
                 key=lambda r:-r["self_seconds"])
    result=dict(input_files=list(map(str,files)),entry="main",limits=vars(limits),counts=plain,
                frontend_seconds=round(front,4),plain_engine_seconds=round(plain_seconds,4),
                profiled_seconds=round(stats.total_tt,4),functions=times[:30])
    opts.output.write_text(json.dumps(result,indent=2)+"\n")
    print("frontend, plain engine, instrumented seconds:",front,plain_seconds,stats.total_tt)
    print(plain)
    print(*times[:8],sep="\n")


if __name__=="__main__": main()
