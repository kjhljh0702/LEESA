"""Paired integer experiments. No target binaries executed, no GT input to the checker."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path

from juliet_suite import ROOT, analyze, digest, inventory, windows_flags
from narrowing_checks import FLAGS, WRAP_FLAGS, TOOL, inspect

B = ROOT / "benchmarks"


def read(path):
    return json.loads(path.read_bytes())


def checked(job,wrap=False):
    result = inspect(job,unsigned_wrap=wrap)
    if result["status"] != "checked":
        raise RuntimeError(result)
    return result["sites"]


def debian(workers,wrap=False):
    prior = B/"debian405_direct_operand_coverage"
    base = B/"debian405_caller_extents"
    native = B/"debian405_ncat_abi/alarms.json"
    key = lambda r: (r["package"], r["alarm"])
    ledger = read(base/"alarms.json")
    builds = read(base/"builds.json")
    previous = {key(r):r for r in read(prior/"rows.json")}
    flows = {key(r):r for r in read(native)}
    manifest = {key(r) for r in ledger}
    if (len(ledger)!=405 or len(manifest)!=405 or previous.keys()!=manifest or flows.keys()!=manifest
            or digest(native)!=read(prior/"summary.json")["native_ledger_sha256"]
            or digest(base/"builds.json")!=read(B/"debian405_returned_bounds_live_ab/summary.json")["builds_sha256"]):
        raise ValueError("mismatched 405-ID cohort or compiler receipts")
    def unit(b):
        if b["error"] or digest(Path(b["file"]))!=b["sha256"]: raise ValueError("changed unit")
        return b["file"], checked((b["file"], b["flags"], b["cwd"]),wrap)
    with ThreadPoolExecutor(workers) as pool:
        by_unit = dict(pool.map(unit,builds))
    if len(by_unit)!=len(builds) or set(by_unit)!={r["unit"] for r in ledger if r.get("unit")}:
        raise ValueError("incomplete unit join")
    component_sites,component_summary=[],{}
    if wrap:
        from allocation_width_audit import prepared_component
        missing=[previous[key(r)] for r in ledger if not r.get("unit")]
        if len(missing)!=3 or any(r["native_status"]!="absent_from_mlock_executable" for r in missing):
            raise ValueError("unexpected non-target units")
        coords={tuple(r[k]) for r in missing for k in ("source","sink")}
        roots={p for f,_ in coords for p in Path(f).parents if (p/"src/c-client").is_dir()}
        if len(roots)!=1: raise ValueError("ambiguous component")
        root=roots.pop()
        receipt=read(B/"debian405_allocation_width/summary.json")["alternative"]
        with prepared_component(root) as (copy,cwd,flags):
            if (digest(cwd/"osdep.c")!=receipt["generated_unit_sha256"] or flags!=receipt["flags"] or
                    any(digest(Path(f))!=digest(copy/Path(f).relative_to(root)) for f,_ in coords)):
                raise ValueError("source-component receipt changed")
            for s in checked(("osdep.c",flags,cwd),True):
                f=Path(s["file"])
                if f.is_relative_to(copy):
                    component_sites.append(dict(s,file=str(root/f.relative_to(copy))))
        component_summary=dict(component_profile=receipt["profile"],component_units=1,
                               component_checked=len(missing), component_sites=len(component_sites))
    rows = []
    for r in ledger:
        p, f = previous[key(r)], flows[key(r)]
        if p["gt"]!=r["gt"] or f["label"]!=r["gt"] or f["sink"]!=[r["file"],r["line"]]:
            raise ValueError("unaligned GT")
        named=bool(r.get("unit"))
        hits = [s for s in (by_unit[r["unit"]] if named else component_sites) if [s["file"],s["line"]]==f["sink"]]
        direction = {"IntOverflow.":"above_max","IntUnderflow.":"below_min"}.get(r["qualifier"])
        if f.get("analysis_ran") and not isinstance(f.get("observed_prefix"),list):
            raise ValueError("missing prefix instrumentation for completed search")
        if not f.get("analysis_ran"): stage = "no_native_search"
        elif p["native_exact"]: stage = "exact_flow"
        elif not (f["source_visited"] and f["sink_visited"]): stage = "not_both_visited"
        elif "ordered_locations" not in f.get("observed_prefix",[]): stage = "both_visited_no_order_observed"
        elif "ordered_active_endpoints" not in f["observed_prefix"]: stage = "ordered_no_active_endpoint_pair"
        else: stage = "ordered_active_no_value_match"
        rows.append(dict(package=r["package"],alarm=r["alarm"],gt=r["gt"],qualifier=r["qualifier"],
                         checked=named or bool(component_summary),stage=stage,hits=hits,
                         unit_scope="named_target_tu" if named else ("alternative_source_component" if wrap else "not_checked"),
                         previously_reviewed=p["prior_tier"]==2 or p["match"],
                         typed=bool(named and direction and any(s["direction"]==direction for s in hits))))
    return rows, dict(ids=len(rows),units=len(by_unit),checked=sum(r["checked"] for r in rows),
                      named_target_checked=sum(r["unit_scope"]=="named_target_tu" for r in rows),
                      **component_summary,unit_checks=sum(map(len,by_unit.values())),stages_by_gt={
                          g:Counter(r["stage"] for r in rows if r["gt"]==g) for g in (0,1)},
                      label_matched={g:sum(r["typed"] for r in rows if r["gt"]==g) for g in (0,1)},
                      additional={g:sum(r["typed"] and not r["previously_reviewed"] for r in rows if r["gt"]==g)
                                  for g in (0,1)},parent_sha256=digest(prior/"rows.json"))


def juliet(out,workers,wrap=False):
    suite = ROOT.parent/"JulietDB/C"
    cases, inputs = inventory(suite)
    cohort = [c for c in cases if c[1] in (190,191) and c[0].endswith(("_01.c","_01.cpp"))]
    parent = B/"juliet_01_ir_forms_paired"
    prior = {r["case"]:r for r in read(parent/"cases.json") if r["cwe"] in (190,191)}
    earlier=B/"juliet_01_narrowing_paired"
    narrowing={r["case"]:r for r in read(earlier/"rows.json")} if wrap else {}
    if wrap and (narrowing.keys()!=prior.keys() or read(earlier/"summary.json")["inputs"]!=inputs):
        raise ValueError("changed integer-narrowing cohort")
    channel="wrap" if wrap else "narrow"
    if inputs!=read(parent/"summary.json")["inputs"] or set(prior)!={c[0] for c in cohort}:
        raise ValueError("different manifest or case selection")
    flags = {"host":[]}
    if any(r["platform"]=="win64" for r in prior.values()):
        flags["win64"] = windows_flags(ROOT/"build/juliet-windows-sdk",out)
    def case(c):
        name,cwe,files,flaws = c
        p = prior[name]
        if p["promoted"]["status"]!="evaluated" or None in files: raise ValueError("unpaired case")
        annotated={(f,n) for filename,n,k in flaws for f in files if Path(f).name==filename and k==cwe}
        if not annotated: raise ValueError("no typed annotation")
        baseline=analyze((c,suite,"native",10000,flags[p["platform"]],None,False,True,True))
        if baseline["status"]!="evaluated": raise ValueError("native replay failed: "+name)
        row = dict(case=name,cwe=cwe,platform=p["platform"])
        for role,omit in (("bad","-DOMITGOOD"),("good","-DOMITBAD")):
            opts = [*flags[p["platform"]],"-DINCLUDEMAIN",omit,"-I"+str(suite/"testcasesupport")]
            sites = [s for f in files if Path(f).suffix in (".c",".cpp")
                     for s in checked((f,opts,suite),wrap) if s["file"] in files]
            criterion = any((s["file"],s["line"]) in annotated and
                            s["direction"]=={190:"above_max",191:"below_min"}[cwe] for s in sites)
            new = criterion if role=="bad" else bool(sites)
            old_sites=set(map(tuple,baseline[role]["arithmetic_sites"]))
            old=bool(old_sites.intersection(map(tuple,flaws))) if role=="bad" else bool(old_sites)
            row[role+"_agrees_with_frozen"]=old==p["promoted"][role+"_typed"]
            if wrap:
                if old!=narrowing[name][role]["prior"]: raise ValueError("native baseline changed: "+name)
                old=narrowing[name][role]["combined"]
            row[role] = dict(prior=old,combined=old or new,sites=sites,**{channel:new})
        return row
    with ThreadPoolExecutor(workers) as pool: rows=list(pool.map(case,cohort))
    return rows, dict(inputs=inputs,paired=len(rows),parent_sha256=digest(parent/"cases.json"),
                      native_replay_changed_rows=sum(not all(x[r+"_agrees_with_frozen"] for r in ("good","bad")) for x in rows),
                      native_engine_sha256=digest(ROOT/"engine.py"),native_max_states=10000,
                      by_cwe={c:{r:{k:sum(x[r][k] for x in rows if x["cwe"]==c)
                                    for k in ("prior",channel,"combined")} for r in ("bad","good")} for c in (190,191)},
                      **({"narrowing_baseline_sha256":digest(earlier/"rows.json")} if wrap else {}))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("corpus",choices=["juliet","debian"])
    parser.add_argument("out",type=Path)
    parser.add_argument("--workers",default=4,type=int)
    parser.add_argument("--unsigned-wrap",action="store_true",help="evaluate constant unsigned arithmetic, separately from conversion loss")
    a=parser.parse_args()
    if a.workers<1: parser.error("positive workers required")
    a.out.mkdir(parents=True,exist_ok=False)
    binary=digest(TOOL)
    rows,summary=juliet(a.out,a.workers,a.unsigned_wrap) if a.corpus=="juliet" else debian(a.workers,a.unsigned_wrap)
    if digest(TOOL)!=binary: raise ValueError("checker changed during replay")
    summary.update(checker_sha256=binary,flags=WRAP_FLAGS if a.unsigned_wrap else FLAGS)
    for name,value in (("rows",rows),("summary",summary)):
        (a.out/(name+".json")).write_text(json.dumps(value,indent=2)+"\n")
    print(json.dumps(summary,indent=2))
