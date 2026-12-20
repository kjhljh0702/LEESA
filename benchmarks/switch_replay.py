"""Paired, compile-only controls for bounded switch exploration."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, ProcessPoolExecutor
import json
from pathlib import Path
import subprocess
import tempfile

from debian_corpus import DB, isolated, save, snapshot
from frontend import load
from juliet_ir_forms import CWES, score
from juliet_suite import ROOT, analyze_entry, digest, inventory, roots, windows_flags
from paired_alarm_review import check_coordinates

B=ROOT/"benchmarks"


def read(p):
    return json.loads(p.read_bytes())


def debian(out,workers,globals_only,wide):
    source=B/"debian405_ncat_abi/alarms.json"
    rows=read(source)
    gt={(g["package"],g["alarm_index"]):g for g in read(DB)["records"]}
    key=lambda r:(r["package"],r["alarm"])
    if len(rows)!=405 or {key(r) for r in rows}!=gt.keys(): raise ValueError("incomplete cohort")
    for r in rows: check_coordinates(r,gt[key(r)])
    def visited(r): return r["source_visited"] and r["sink_visited"]
    def emitted(r): return r["source_ir"] and r["sink_ir"]
    def modeled(r): return r["source_rule"] and r["sink_rule"]
    missing=[r for r in rows if r["analysis_ran"] and not visited(r)]
    stages={g:dict(not_visited=sum(r["label"]==g for r in missing),
                   both_emitted=sum(r["label"]==g and emitted(r) for r in missing),
                   both_modeled_and_emitted=sum(r["label"]==g and modeled(r) and emitted(r) for r in missing))
            for g in (0,1)}
    receipts=B/"debian405_caller_extents/builds.json"
    builds={b["file"]:b for b in read(receipts)}
    units={r["sink"][0] for r in missing if emitted(r) and modeled(r) and
           r["source"][0]==r["sink"][0] and r["sink"][0] in builds}
    groups=defaultdict(list)
    for r in rows:
        if r["sink"][0] in units and r["source"][0]==r["sink"][0]: groups[r["sink"][0]].append(r)
    standard=read(B/"debian405_format_strings/summary.json")
    cfg=dict(standard["budget"], **{k:standard[k] for k in ("backend","libc_models","guard_intervals","audit_intervals")},
             dirent_inputs=True,immutable_formats=True)
    if wide: cfg.update(max_states=2*cfg["max_states"],timeout=2*cfg["timeout"],worker_memory_gib=6)
    with tempfile.TemporaryDirectory() as tmp,ThreadPoolExecutor(workers) as pool:
        script,hashes=snapshot(tmp,"native")
        def unit(job):
            n,(path,rs)=job
            b=builds[path]
            if b["error"] or digest(Path(path))!=b["sha256"]: raise ValueError("changed unit")
            bc=Path(tmp)/(str(n)+".bc")
            subprocess.run(["clang-10" if path.endswith(".c") else "clang++-10",*b["flags"],"-O0","-Xclang",
                            "-disable-O0-optnone","-gline-tables-only","-emit-llvm","-c",path,"-o",bc],
                           cwd=b["cwd"],capture_output=True,timeout=120,check=True)
            arms={}
            for arm in ("control","filtered"):
                req=dict(cfg,stage="analyze",objects=[str(bc)],memory_gib=cfg["worker_memory_gib"],
                         switch_checks=arm=="filtered" and not globals_only,constant_global_reads=arm=="filtered" and globals_only,
                         coordinates=[[r["source"],r["sink"]] for r in rs])
                a=isolated(req,script)
                if not a["ok"] or not a["stats"]["ran"] or len(a["rows"])!=len(rs):
                    raise ValueError((path,arm,a.get("error",a.get("status"))))
                arms[arm]=a
            return dict(file=path,source_sha256=b["sha256"],bitcode_sha256=digest(bc),
                        stats={arm:a["stats"] for arm,a in arms.items()},
                        ids=[dict(package=r["package"],alarm=r["alarm"],gt=r["label"],
                                  **{arm:a["rows"][i] for arm,a in arms.items()}) for i,r in enumerate(rs)])
        modules=[]
        for m in pool.map(unit,enumerate(sorted(groups.items()))):
            modules.append(m)
            print("compiled and compared:",len(modules),"/",len(groups),flush=True)
    flat=[r for m in modules for r in m["ids"]]
    outcomes={a:{g:dict(total=sum(r["gt"]==g for r in flat),
                         exact=sum(r["gt"]==g and r[a]["status"]=="exact_flow" for r in flat),
                         both_visited=sum(r["gt"]==g and visited(r[a]) for r in flat)) for g in (0,1)}
              for a in ("control","filtered")}
    transitions=Counter((r["gt"],r["control"]["status"]=="exact_flow",r["filtered"]["status"]=="exact_flow") for r in flat)
    save(out/"modules.json",modules)
    return dict(all_ids=len(rows),missing_by_gt=stages,tested_ids=len(flat),modules=len(modules),outcomes=outcomes,
                exact_transitions=[list(k)+[v] for k,v in sorted(transitions.items())],
                switch_edges_pruned=sum(m["stats"]["filtered"].get("switch_edges_pruned",0) for m in modules),
                constant_global_reads=sum(m["stats"]["filtered"].get("constant_global_reads",0) for m in modules),
                timeout_arms=sum(bool(s["cuts"].get("timeout") or s.get("retry_cuts",{}).get("timeout"))
                                 for m in modules for s in m["stats"].values()),
                cfg=cfg,worker_hashes=hashes,builds_sha256=digest(receipts),ledger_sha256=digest(source))


def juliet_case(task):
    (name,cwe,files,flaws),suite,win,globals_only,budget=task
    units=[f for f in files if f and f.endswith((".c",".cpp"))]
    if len(units)!=1 or None in files: raise ValueError("expected a single-unit variant: "+name)
    flags=["-I"+str(suite/"testcasesupport"),"-DINCLUDEMAIN","-w"]
    platform="host"
    with tempfile.TemporaryFile() as err:
        try: program=load(units,flags,stderr=err,timeout=30)
        except subprocess.CalledProcessError:
            err.seek(0)
            if b"'process.h' file not found" not in err.read(): raise
            platform="win64"
            program=load(units,[*win,*flags],stderr=err,timeout=30)
    entries=roots(program)
    if any(len(entries[k])!=1 for k in ("good","bad")): raise ValueError("ambiguous entries")
    row=dict(case=name,cwe=cwe,platform=platform,visits=0,edges_pruned=0,constant_global_reads=0,states={})
    for arm,enabled in (("control",False),("filtered",True)):
        run=dict(status="evaluated",flaws=flaws)
        for side in ("bad","good"):
            entry,=entries[side]
            run[side]=analyze_entry(program,entry,files,"native",budget,True,True,
                                    switch_checks=enabled and not globals_only,constant_global_reads=enabled and globals_only)
            if enabled:
                row["visits"]+=run[side].get("switch_visits",0)
                row["edges_pruned"]+=run[side].get("switch_edges_pruned",0)
                row["constant_global_reads"]+=run[side].get("constant_global_reads",0)
        row["states"][arm]=run["bad"]["states"]+run["good"]["states"]
        row[arm]=score(run)
    return row


def juliet(out,workers,globals_only,budget):
    suite=ROOT.parent/"JulietDB/C"
    cases,inputs=inventory(suite)
    variant="07" if globals_only else "15"
    cases=[c for c in cases if c[1] in CWES and c[0].endswith(("_"+variant+".c","_"+variant+".cpp"))]
    if {c[1] for c in cases}!=CWES: raise ValueError("incomplete family set")
    win=windows_flags(ROOT/"build/juliet-windows-sdk",out)
    with ProcessPoolExecutor(workers) as pool:
        rows=list(pool.map(juliet_case,((c,suite,win,globals_only,budget) for c in cases),chunksize=4))
    measures=("bad_typed","good_typed","bad_flow","good_flow")
    save(out/"cases.json",rows)
    return dict(pairs=len(rows),platforms=Counter(r["platform"] for r in rows),inputs=inputs,variant=variant,
                per_entry_states=budget,engine_sha256=digest(ROOT/"engine.py"),ir_dump_sha256=digest(ROOT/"build/ir-dump"),
                state_limited={arm:sum(bool(r[arm]["cuts"][s].get("max_states")) for r in rows for s in ("good","bad"))
                               for arm in ("control","filtered")},
                pairs_using_global=sum(bool(r["constant_global_reads"]) for r in rows),
                states={arm:sum(r["states"][arm] for r in rows) for arm in ("control","filtered")},
                pairs_with_switch=sum(bool(r["visits"]) for r in rows),
                pairs_with_filtered_edges=sum(bool(r["edges_pruned"]) for r in rows),
                switch_edges_pruned=sum(r["edges_pruned"] for r in rows),
                timeout_arms=sum(bool(r[a]["cuts"][s].get("timeout")) for r in rows for s in ("bad","good")
                                 for a in ("control","filtered")),
                outcomes={m:dict(control=sum(r["control"][m] for r in rows),filtered=sum(r["filtered"][m] for r in rows),
                                 gained=sum(r["filtered"][m] and not r["control"][m] for r in rows),
                                 lost=sum(r["control"][m] and not r["filtered"][m] for r in rows)) for m in measures})


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("corpus",choices=("debian","juliet"))
    p.add_argument("out",type=Path)
    p.add_argument("--workers",type=int,default=3)
    p.add_argument("--local-globals",action="store_true",help="test the independent local-integer initializer policy, not switch filtering")
    p.add_argument("--wide",action="store_true",help="double Debian state budget per pass; give both arms the same extra time/memory headroom")
    p.add_argument("--per-entry-states",type=int,help="Juliet states per good or bad entry (default 10000)")
    a=p.parse_args()
    if a.workers<1 or a.out.exists(): p.error("fresh output directory and positive workers required")
    if a.wide and a.corpus!="debian": p.error("--wide is a Debian budget control")
    if a.per_entry_states is not None and (a.corpus!="juliet" or a.per_entry_states<1): p.error("positive Juliet budget required")
    a.out.mkdir(parents=True)
    report=debian(a.out,a.workers,a.local_globals,a.wide) if a.corpus=="debian" else juliet(a.out,a.workers,a.local_globals,a.per_entry_states or 10000)
    report["enabled_policy"]="constant_global_reads" if a.local_globals else "switch_checks"
    save(a.out/"summary.json",report)
    print(json.dumps(report,indent=2))
