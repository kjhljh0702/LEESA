"""Do both coordinates of a Debian alarm lie on one release-then-use witness?

The operand search needs a modeled input API and a sink operand, so an alarm
whose trace is allocation -> release has no endpoint rule. This separate pass
enters the functions that contain the alarm's two lines and asks the existing
lifetime checker for (allocation, release, later use) triples. An alarm matches
only if its source and sink lines are two distinct, ordered members of one
triple. All 405 IDs stay in the denominator; labels are joined afterwards.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace

from backends import engine_for
from frontend import ROOT, load
from debian_unit_checks import read, sha

B=ROOT/"benchmarks"


def unit(job):
    build,pairs,budget,seconds=job
    file,cwd=build["file"],build["cwd"]
    if sha(file)!=build["sha256"]: return dict(status="source_changed"),[]
    cc="clang-10" if Path(file).suffix==".c" else "clang++-10"
    try:
        with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryFile() as log:
            bc=Path(tmp)/"unit.bc"
            subprocess.run([cc,*build["flags"],"-O0","-Xclang","-disable-O0-optnone","-gline-tables-only",
                            "-emit-llvm","-c",file,"-o",bc],cwd=cwd,check=True,timeout=90,stdout=log,stderr=log)
            program=load([bc],[],timeout=90,stderr=log)
        sites={}; owners=defaultdict(set)
        for fn,definition in program.items():
            for block in definition["blocks"]:
                for index,ins in enumerate(block["instructions"]):
                    if ins.get("line") and ins.get("file"):
                        pos=os.path.normpath(os.path.join(cwd,ins.get("directory",""),ins["file"])),ins["line"]
                        sites[fn,block["id"],index]=pos
                        owners[pos].add(fn)
        config=dict(sources=[],sinks=[],libc_models=True,integer_constants=True,lifetime_checks=True,
                    callee_lifetime_checks=True,string_models=True,guard_intervals=True)
        limits=SimpleNamespace(max_states=budget,max_depth=1536,max_call_depth=80,max_recursion_depth=4,
                               max_loop_unroll=3,max_deterministic_unroll=128,timeout=seconds,search="rootfair")
        out=[]
        for source,sink in pairs:
            entries=sorted(owners.get(tuple(source),set())|owners.get(tuple(sink),set()))
            if not owners.get(tuple(source)) or not owners.get(tuple(sink)):
                out.append(dict(status="no_endpoint_ir",entries=len(entries))); continue
            triples=set(); cuts=Counter(); states=0
            for fn in entries:
                run=engine_for("native")(program,dict(config,entries=[fn]),limits)
                run.run()
                cuts.update(run.cuts); states+=len(run.nodes)
                where=lambda n:sites.get(run.nodes[n]["site"])
                for kind,alloc,release,use in run.lifetime_events:
                    triples.add((kind,where(alloc),where(release),where(use)))
            match=[]
            for kind,*members in triples:
                order=[m for m in members if m]
                s,t=tuple(source),tuple(sink)
                if s in order and t in order and s!=t and order.index(s)<order.index(t):
                    match.append(dict(kind=kind,allocation=members[0],release=members[1],use=members[2]))
            out.append(dict(status="lifetime_witness" if match else "searched_no_witness",entries=len(entries),states=states,
                            cuts=dict(cuts),witnesses=sorted(match,key=str),lifetime_events_in_entries=len(triples)))
        return dict(status="evaluated"),out
    except (subprocess.CalledProcessError,subprocess.TimeoutExpired,OSError,RuntimeError,KeyError,IndexError,ValueError,MemoryError) as exc:
        return dict(status="failed",error=type(exc).__name__+": "+str(exc)[:300]),[]


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("out",type=Path)
    p.add_argument("--workers",type=int,default=8)
    p.add_argument("--budget",type=int,default=20000)
    p.add_argument("--timeout",type=float,default=10)
    p.add_argument("--alignment",type=Path,help="alignment.json of debian_realign.py: use re-anchored coordinates where an alarm was re-anchored without undoing patches")
    a=p.parse_args()
    if a.out.exists(): p.error("fresh output directory required")
    d=B/"debian405_caller_extents"
    alarms=read(d/"alarms.json"); builds={b["file"]:b for b in read(d/"builds.json")}
    coords={(r["package"],str(r["alarm"])):r for r in read(B/"debian405_direct_operand_coverage/rows.json")}
    if len(alarms)!=405 or len(coords)!=405: raise ValueError("denominator")
    moved=set()
    if a.alignment:
        for x in read(a.alignment):
            if x["kind"]=="reanchored" and not x["quilt_patches_undone"]:
                c=coords[x["package"],str(x["alarm"])]
                c["source"],c["sink"]=x["reanchored"]["source"],x["reanchored"]["sink"]
                moved.add((x["package"],str(x["alarm"])))
    groups=defaultdict(list)
    for r in alarms:
        if r.get("unit"): groups[r["unit"]].append(r)
    jobs=[(builds[u],[(coords[r["package"],str(r["alarm"])]["source"],coords[r["package"],str(r["alarm"])]["sink"]) for r in rs],a.budget,a.timeout)
          for u,rs in groups.items()]
    with ProcessPoolExecutor(a.workers) as pool: results=list(pool.map(unit,jobs))
    rows=[]
    for (u,rs),(receipt,outs) in zip(groups.items(),results):
        for i,r in enumerate(rs):
            c=coords[r["package"],str(r["alarm"])]
            row=dict(package=r["package"],alarm=r["alarm"],gt=r["gt"],qualifier=r["qualifier"],source=c["source"],sink=c["sink"],
                     operand_search_ran=c["native_searched"],operand_status=c["native_status"],
                     coordinates="reanchored" if (r["package"],str(r["alarm"])) in moved else "frozen")
            row.update(outs[i] if receipt["status"]=="evaluated" else dict(status="unit_"+receipt["status"],error=receipt.get("error")))
            rows.append(row)
    for r in alarms:
        if not r.get("unit"):
            c=coords[r["package"],str(r["alarm"])]
            rows.append(dict(package=r["package"],alarm=r["alarm"],gt=r["gt"],qualifier=r["qualifier"],source=c["source"],sink=c["sink"],
                             operand_search_ran=c["native_searched"],operand_status=c["native_status"],status="no_unit_in_named_target"))
    if len(rows)!=405: raise ValueError("lost rows")
    summary=dict(ids=405,status=Counter(r["status"] for r in rows),
                 witness_by_gt={str(g):sum(r["status"]=="lifetime_witness" and r["gt"]==g for r in rows) for g in (1,0)},
                 witness_by_qualifier=Counter(r["qualifier"] for r in rows if r["status"]=="lifetime_witness"),
                 newly_path_checked=[(r["package"],r["alarm"],r["status"]) for r in rows if not r["operand_search_ran"] and r["status"] in ("lifetime_witness","searched_no_witness")],
                 budget=a.budget,timeout=a.timeout,engine_sha256=sha(ROOT/"engine.py"),alarms_sha256=sha(d/"alarms.json"),builds_sha256=sha(d/"builds.json"))
    a.out.mkdir(parents=True)
    for name,data in (("summary",summary),("rows",rows)):
        (a.out/(name+".json")).write_text(json.dumps(data,indent=2)+"\n")
    print(json.dumps(summary,indent=2))
