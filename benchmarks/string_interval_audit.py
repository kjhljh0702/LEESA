"""Compare write bounds with and without path-supported string intervals on identical ASTs."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess

from allocation_width_audit import prepared_component
from juliet_ir_forms import CWES
from juliet_suite import ROOT, digest, inventory, windows_flags
from return_bound_pairs import warned
from write_checks import TOOL, inspect
from write_extent_audit import classify

B=ROOT/"benchmarks"
ARMS=("baseline","interval")


def read(p):
    return json.loads(p.read_bytes())


def paired(job):
    result=inspect(job,compare_intervals=True)
    if "error" in result: raise ValueError((job[0],result["error"]))
    arms=[[s for s in result["sites"] if s["policy"]==a] for a in ARMS]
    key=lambda s:(s["file"],s["line"],s["column"],s["api"])
    if list(map(key,arms[0]))!=list(map(key,arms[1])): raise ValueError("unpaired AST sites")
    return arms


def describe(sites):
    return dict(status=classify(sites),warning=any(map(warned,sites)),interval=any(s.get("cfg_string_interval") for s in sites),
                contexts=[s.get("under_direct_call",{}) for s in sites],
                estimates=[{k:s[k] for k in ("api","column","status","min_write","max_write","remaining_bytes") if k in s}
                           for s in sites])


def debian(workers):
    base=B/"debian405_caller_extents"
    rows=read(base/"alarms.json")
    builds=read(base/"builds.json")
    key=lambda r:(r["package"],r["alarm"])
    parent=B/"debian405_payload_review/rows.json"
    prev={key(r):r for r in read(parent)}
    native={key(r):r for r in read(B/"debian405_ncat_abi/alarms.json")}
    old=read(B/"debian405_returned_bounds_live_ab/summary.json")
    if (len(rows)!=405 or set(map(key,rows))!=prev.keys() or native.keys()!=prev.keys() or
        digest(base/"builds.json")!=old["builds_sha256"]): raise ValueError("unpaired cohort")
    def unit(b):
        if b["error"] or digest(Path(b["file"]))!=b["sha256"]: raise ValueError("changed source")
        return b["file"],paired((b["file"],b["flags"],b["cwd"]))
    with ThreadPoolExecutor(workers) as pool: units=dict(pool.map(unit,builds))
    if units.keys()!={r["unit"] for r in rows if r.get("unit")}: raise ValueError("incomplete target units")
    missing=[r for r in rows if not r.get("unit")]
    if len(missing)!=3 or any(r["package"]!="mlock" for r in missing): raise ValueError("changed source-only scope")
    coords={tuple(native[key(r)][k]) for r in missing for k in ("source","sink")}
    root,={p for f,_ in coords for p in Path(f).parents if (p/"src/c-client").is_dir()}
    receipt=read(B/"debian405_allocation_width/summary.json")["alternative"]
    with prepared_component(root) as (copy,cwd,flags):
        if (digest(cwd/"osdep.c")!=receipt["generated_unit_sha256"] or flags!=receipt["flags"] or
            any(digest(Path(f))!=digest(copy/Path(f).relative_to(root)) for f,_ in coords)):
            raise ValueError("component changed")
        arms=paired((str(cwd/"osdep.c"),flags,cwd))
        units[None]=[[dict(s,file=str(root/Path(s["file"]).relative_to(copy))) for s in side
                      if Path(s["file"]).is_relative_to(copy)] for side in arms]
    result=[]
    for r in rows:
        prior=prev[key(r)]; n=native[key(r)]
        if n["sink"]!=[r["file"],r["line"]] or n["label"]!=r["gt"] or prior["gt"]!=r["gt"]:
            raise ValueError("different alarm")
        arms=[describe([s for s in sites if [s["file"],s["line"]]==n["sink"]]) for sites in units[r.get("unit")]]
        if r.get("unit") and arms[0]["status"]!=r["assessment"]: raise ValueError("previous line assessment differs")
        result.append(dict(package=r["package"],alarm=r["alarm"],gt=r["gt"],
                           scope="target" if r.get("unit") else "source_component_only",
                           focus=prior["new_flow_evidence"] and prior["prior_line_extent"]=="length_unresolved",
                           **dict(zip(ARMS,arms))))
    def counts(group):
        return dict(rows=len(group),new_interval=sum(r["interval"]["interval"] for r in group),
                    status_changes=sum(r["baseline"]["status"]!=r["interval"]["status"] for r in group),
                    bounds_changes=sum(r["baseline"]["estimates"]!=r["interval"]["estimates"] for r in group),
                    context_changes=sum(r["baseline"]["contexts"]!=r["interval"]["contexts"] for r in group),
                    by_arm={a:dict(warned=sum(r[a]["warning"] for r in group),status=Counter(r[a]["status"] for r in group)) for a in ARMS})
    return result,dict(ids=len(result),target_units=len(builds),component_units=1,
                       scopes=Counter(r["scope"] for r in result),focus=counts([r for r in result if r["focus"]]),
                       by_gt={g:counts([r for r in result if r["gt"]==g]) for g in (0,1)},parent_sha256=digest(parent))


def juliet(out,workers,buffer_suite):
    suite=ROOT.parent/"JulietDB/C"
    cases,inputs=inventory(suite)
    frozen=B/("juliet_reconverged_call_extents" if buffer_suite else "juliet_01_ir_forms_paired")
    prior={r["case"]:r for r in read(frozen/("rows.json" if buffer_suite else "cases.json"))}
    if not buffer_suite and prior.keys()!={c[0] for c in cases if c[1] in CWES and c[0].endswith(("_01.c","_01.cpp"))}:
        raise ValueError("different seven-family set")
    chosen=[c for c in cases if c[0] in prior]
    if len(chosen)!=len(prior) or inputs!=read(frozen/"summary.json")["inputs"]: raise ValueError("different case inputs")
    platforms={"host":()}
    if not buffer_suite:
        resource=Path(subprocess.check_output(["clang-10","-print-resource-dir"],text=True).strip())
        if not (resource/"include/x86intrin.h").is_file(): raise ValueError("Clang builtin headers unavailable")
        platforms["win64"]=[*windows_flags(ROOT/"build/juliet-windows-sdk",out),"-resource-dir="+str(resource)]
    def one(case):
        name,cwe,files,flaws=case
        p=prior[name]
        platform="host" if buffer_suite else p["platform"]
        marked={(f,n) for base,n,k in flaws for f in files if Path(f).name==base and k==cwe}
        if not marked: raise ValueError("unmapped flaw")
        row=dict(case=name,cwe=cwe,platform=platform)
        for role,omit in (("bad","-DOMITGOOD"),("good","-DOMITBAD")):
            calls=[[],[]]
            for f in files:
                if Path(f).suffix not in (".c",".cpp"): continue
                per=paired((f,[*platforms[platform],"-DINCLUDEMAIN",omit,"-I"+str(suite/"testcasesupport")],suite))
                for arm,sites in zip(calls,per): arm.extend(s for s in sites if s["file"] in files)
            def qualifies(s): return role=="good" or (s["file"],s["line"]) in marked
            decisions=[any(warned(s) and qualifies(s) for s in arm) for arm in calls]
            if buffer_suite and decisions[0]!=p[role]["baseline"]: raise ValueError("AST baseline changed: "+name)
            row[role]=dict(zip(ARMS,decisions))
            row[role].update(interval_used=any(s.get("cfg_string_interval") for s in calls[1]),
                             bound_changed=any(any(x.get(k)!=y.get(k) for k in ("min_write","max_write","under_direct_call"))
                                               for x,y in zip(*calls)))
            if buffer_suite:
                row[role]["previous_union"]=p[role]["combined"]
                row[role]["trial_union"]=p[role]["combined"] or decisions[1]
        return row
    with ThreadPoolExecutor(workers) as pool: rows=list(pool.map(one,chosen))
    return rows,dict(pairs=len(rows),inputs=inputs,by_role={r:{k:sum(x[r][k] for x in rows)
                      for k in rows[0][r]} for r in ("bad","good")})


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("corpus",choices=("debian","juliet","juliet-buffer"))
    p.add_argument("out",type=Path)
    p.add_argument("--workers",type=int,default=4)
    a=p.parse_args()
    if a.workers<1 or a.out.exists(): p.error("fresh output and positive worker count required")
    binary=digest(TOOL);a.out.mkdir(parents=True)
    rows,summary=debian(a.workers) if a.corpus=="debian" else juliet(a.out,a.workers,a.corpus=="juliet-buffer")
    if binary!=digest(TOOL): raise ValueError("checker changed during evaluation")
    summary["checker_sha256"]=binary
    for key,data in (("rows",rows),("summary",summary)):
        (a.out/(key+".json")).write_text(json.dumps(data,indent=2)+"\n")
    print(json.dumps(summary,indent=2))
