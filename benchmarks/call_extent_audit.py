"""Paired denominator-preserving replay of the write extent pass."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path

from call_extents import AST, TOOL, check
from juliet_suite import ROOT, digest, inventory
from write_extent_audit import classify

B=ROOT/"benchmarks"


def read(path):
    return json.loads(path.read_bytes())


def checked(files,flags,cwd,*,combined_counts=False):
    r=check(files,flags,cwd,with_sites=True,combined_counts=combined_counts)
    if r["status"] not in ("checked","no_ast_candidate"):
        raise ValueError((files,r))
    return r


def warnings(result):
    found=[set(),set(),set()]
    for s in result["sites"]:
        if s["status"]=="exceeds_capacity" or s.get("under_direct_call",{}).get("exceeds_capacity"):
            found[0].add((s["file"],s["line"]))
    for s in result["calls"]:
        for c in s["contexts"]:
            if c["exceeds"]: found[1+bool(c["callers"])].add(tuple(s["where"][:2]))
    return found


def juliet(workers,combined_counts=False):
    suite=ROOT.parent/"JulietDB/C"
    cases,inputs=inventory(suite)
    ref=B/"juliet_direct_string_operands"
    prior={r["case"]:r for r in read(ref/"rows.json") if r["group"]=="buffer"}
    chosen=[c for c in cases if c[0] in prior]
    pair_base=B/"juliet_reconverged_call_extents/rows.json"
    paired={r["case"]:r for r in read(pair_base)} if combined_counts else {}
    if combined_counts and paired.keys()!=prior.keys(): raise ValueError("different stored IR baseline")
    if inputs!=read(ref/"summary.json")["inputs"] or len(chosen)!=len(prior): raise ValueError("corpus mismatch")
    def one(c):
        name,cwe,files,flaws=c
        units=[f for f in files if Path(f).suffix in (".cpp",".c")]
        annotated={(f,n) for filename,n,k in flaws for f in files if Path(f).name==filename and k==cwe}
        if not annotated: raise ValueError("missing annotations")
        row=dict(case=name,cwe=cwe)
        for side,omit in (("bad","-DOMITGOOD"),("good","-DOMITBAD")):
            got=checked(units,[omit,"-DINCLUDEMAIN","-I"+str(suite/"testcasesupport")],suite,combined_counts=combined_counts)
            sets=warnings(got)
            case_sites=[{p for p in v if p[0] in files} for v in sets]
            old,local,caller=[bool(v & annotated) if side=="bad" else bool(v) for v in case_sites]
            if old!=prior[name][side]["exact_strict" if side=="bad" else "any_strict"]:
                raise ValueError("baseline mismatch: "+name)
            row[side]=dict(baseline=old,ir_local=local,under_call=caller,combined=old or local or caller,
                           context_only=caller and not old and not local,
                           new_sites=sorted((case_sites[1]|case_sites[2])-case_sites[0]))
            if combined_counts:
                if any(row[side][k]!=paired[name][side][k] for k in ("baseline","ir_local","under_call","combined")):
                    raise ValueError("previous IR/AST baseline changed: "+name)
                relevant=[ctx for s in got["calls"] if s["where"][0] in files and
                          (side=="good" or tuple(s["where"][:2]) in annotated) for ctx in s["contexts"]]
                joint=any(ctx.get("joined_exceeds") for ctx in relevant)
                row[side].update(joint=joint,with_join=row[side]["combined"] or joint,
                                 count_conflict=any(ctx.get("count_conflict") for ctx in relevant))
        return row
    with ThreadPoolExecutor(workers) as p: rows=list(p.map(one,chosen))
    return rows,dict(pairs=len(rows),inputs=inputs,previous_sha256=digest(ref/"rows.json"),
                     **(dict(ir_baseline_sha256=digest(pair_base),fusion={s:{k:sum(r[s][k] for r in rows)
                                  for k in ("combined","joint","with_join","count_conflict")} for s in ("good","bad")})
                        if combined_counts else {}),
                     sides={s:{k:sum(r[s][k] for r in rows) for k in ("baseline","ir_local","under_call","context_only","combined")}
                            for s in ("good","bad")})


def debian(workers,combined_counts=False):
    key=lambda r:(r["package"],r["alarm"])
    d=B/"debian405_caller_extents"
    base=read(d/"alarms.json")
    builds=read(d/"builds.json")
    ref=B/"debian405_direct_operand_coverage/rows.json"
    prior={key(r):r for r in read(ref)}
    recent=B/"debian405_narrowing"
    stages={key(r):r for r in read(recent/"rows.json")}
    if (read(recent/"summary.json")["parent_sha256"]!=digest(ref)
            or digest(d/"builds.json")!=read(B/"debian405_returned_bounds_live_ab/summary.json")["builds_sha256"]
            or len(base)!=405 or len(prior)!=405 or prior.keys()!=stages.keys() or prior.keys()!={key(r) for r in base}):
        raise ValueError("unpaired inputs")
    def one(b):
        if b["error"] or digest(Path(b["file"]))!=b["sha256"]: raise ValueError("invalid build receipt")
        return b["file"],checked([b["file"]],b["flags"],b["cwd"],combined_counts=combined_counts)
    with ThreadPoolExecutor(workers) as p: by_unit=dict(p.map(one,builds))
    if len(by_unit)!=len(builds) or by_unit.keys()!={r["unit"] for r in base if r.get("unit")}:
        raise ValueError("ambiguous unit")
    rows=[]
    if combined_counts:
        from allocation_width_audit import prepared_component
        missing=[r for r in base if not r.get("unit")]
        if len(missing)!=3 or any(r["package"]!="mlock" for r in missing): raise ValueError("unexpected component rows")
        coords={tuple(prior[key(r)][k]) for r in missing for k in ("source","sink")}
        root,={p for f,_ in coords for p in Path(f).parents if (p/"src/c-client").is_dir()}
        receipt=read(B/"debian405_allocation_width/summary.json")["alternative"]
        with prepared_component(root) as (copy,cwd,flags):
            if (digest(cwd/"osdep.c")!=receipt["generated_unit_sha256"] or flags!=receipt["flags"] or
                any(digest(Path(f))!=digest(copy/Path(f).relative_to(root)) for f,_ in coords)):
                raise ValueError("component receipt changed")
            got=checked([cwd/"osdep.c"],flags,cwd,combined_counts=True)
            for s in got["sites"]:
                if Path(s["file"]).is_relative_to(copy): s["file"]=str(root/Path(s["file"]).relative_to(copy))
            for s in got["calls"]:
                f=Path(s["where"][0])
                if f.is_relative_to(copy): s["where"]=(str(root/f.relative_to(copy)),*s["where"][1:])
            by_unit[None]=got
    for r in base:
        prev=prior[key(r)]; stage=stages[key(r)]
        if prev["gt"]!=r["gt"] or stage["gt"]!=r["gt"] or prev["sink"]!=[r["file"],r["line"]]:
            raise ValueError("changed GT")
        result=by_unit.get(r.get("unit"))
        sites=[s for s in result["sites"] if [s["file"],s["line"]]==prev["sink"]] if result else []
        if r.get("unit") and classify(sites)!=prev["assessment"]: raise ValueError("changed bounds")
        calls=[s for s in result["calls"] if list(s["where"][:2])==prev["sink"]] if result else []
        contexts=[c for s in calls for c in s["contexts"]]
        focus=(stage["stage"]=="ordered_active_no_value_match" and r["gt"]==1 and
               r["qualifier"]=="BufferOverflow." and r["assessment"] in ("unknown_capacity","length_unresolved"))
        rows.append(dict(package=r["package"],alarm=r["alarm"],gt=r["gt"],focus=focus,
                         sink=prev["sink"],prior=r["assessment"],checked=bool(result),calls=calls,
                         dest_nominal=any(c["allocation_remaining"] is not None for c in contexts),
                         any_open_storage=any("allocation_remaining" in a for c in contexts for a in c["open_strings"]),
                         any_open_literal=any("literal_bytes" in a for c in contexts for a in c["open_strings"]),
                         exceeds=any(c["exceeds"] for c in contexts),
                         reviewed=prev["prior_tier"]==2 or prev["match"]))
        if combined_counts:
            rows[-1].update(scope="target" if r.get("unit") else "alternative_source_component",
                            count_conflict=any(c.get("count_conflict") for c in contexts),
                            joint=any(c.get("joined_exceeds") for c in contexts))
    focus=[r for r in rows if r["focus"]]
    def count(rs):
        return dict(rows=len(rs),locations=len({tuple(r["sink"]) for r in rs}),
                    emitted=sum(any(s["contexts"] for s in r["calls"]) for r in rs),
                    with_direct_caller=sum(any(s.get("direct_callers",0)>0 for s in r["calls"]) for r in rs),
                    with_evaluated_context=sum(any(c["callers"] for s in r["calls"] for c in s["contexts"]) for r in rs),
                    dest_nominal=sum(r["dest_nominal"] for r in rs),
                    newly_known_allocation=sum(r["dest_nominal"] and r["prior"]=="unknown_capacity" for r in rs),
                    any_open_storage=sum(r["any_open_storage"] for r in rs),
                    any_open_literal=sum(r["any_open_literal"] for r in rs),
                    exceeds=sum(r["exceeds"] for r in rs))
    return rows,dict(ids=len(rows),checked=sum(r["checked"] for r in rows),units=len(builds),
                     **(dict(component_units=1,scopes=Counter(r["scope"] for r in rows),
                             joint_by_gt={g:sum(r["joint"] for r in rows if r["gt"]==g and r["scope"]=="target") for g in (0,1)},
                             count_conflicts=sum(r["count_conflict"] for r in rows)) if combined_counts else {}),
                     focus=count(focus),by_label={g:count([r for r in rows if r["gt"]==g]) for g in (0,1)},
                     new_over_review=Counter(r["gt"] for r in rows if r["exceeds"] and not r["reviewed"]),
                     previous_sha256=digest(ref),stages_sha256=digest(recent/"rows.json"))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("corpus",choices=["debian","juliet"])
    p.add_argument("out",type=Path)
    p.add_argument("--workers",type=int,default=4)
    p.add_argument("--combined-counts",action="store_true")
    a=p.parse_args()
    if a.out.exists() or a.workers<1: p.error("fresh output directory and positive workers required")
    tools={f.name:digest(f) for f in (AST,TOOL)}
    rows,summary=(debian if a.corpus=="debian" else juliet)(a.workers,a.combined_counts)
    if tools!={f.name:digest(f) for f in (AST,TOOL)}: raise ValueError("changed binary")
    summary["tools"]=tools
    a.out.mkdir(parents=True)
    for name,data in (("summary",summary),("rows",rows)):
        (a.out/(name+".json")).write_text(json.dumps(data,indent=2)+"\n")
    print(json.dumps(summary,indent=2))
