"""Debian 405 transfer check of the extended extent checker (call_extents_joins).

All 405 alarm IDs stay in the denominator. GT labels are joined only after the
checker ran on the verified sink translation units; no rule reads a label,
qualifier or alarm line. A row whose unit was not checked is recorded as such
and never counted as clean.

A flagged line is a line with a fact of call_extents_joins.facts(), the same
warning definition as benchmarks/juliet_buffer_full.py: AST statuses, IR call
contexts, counted-loop accesses and string copy calls, kept apart by tier
(must / subobject / potential). The original checker (call_extents) runs on the same unit as the
baseline; its status is recorded, and when it did not run the unit's flags
are reported as "baseline unavailable", never as new.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import time

import call_extents
import call_extents_joins
from call_extents_joins import TIERS, facts
from juliet_suite import ROOT, digest

B=ROOT/"benchmarks"
RAN=("checked","no_ast_candidate")


def flagged(result):
    """tier -> {(file,line): sorted kinds}."""
    found={t:{} for t in TIERS}
    for f in facts(result): found[f["tier"]].setdefault(f["where"],set()).add(f["kind"])
    return {t:{k:sorted(v) for k,v in lines.items()} for t,lines in found.items()}


def one(b):
    if b["error"]: return b["file"],dict(status="build_receipt_error")
    if digest(Path(b["file"]))!=b["sha256"]: return b["file"],dict(status="source_changed")
    started=time.time()
    try:
        after=call_extents_joins.check([b["file"]],b["flags"],b["cwd"],with_sites=True,combined_counts=True,loops=True)
    except Exception as e:
        return b["file"],dict(status="checker_exception",error=repr(e)[:300])
    seconds=round(time.time()-started,2)
    if after["status"] not in RAN: return b["file"],dict(status="checker_failed",error=after.get("error","")[-300:])
    try:
        before=call_extents.check([b["file"]],b["flags"],b["cwd"],with_sites=True,combined_counts=True)
    except Exception as e:
        before=dict(status="checker_exception",error=repr(e)[:300])
    ran=before["status"] in RAN
    return b["file"],dict(status="checked",baseline_status=before["status"],
                          baseline_error=None if ran else before.get("error","")[-300:],
                          before=flagged(before)["must"] if ran else None,after=flagged(after),seconds=seconds,
                          # Calls judged unable to return for their arguments, for audit: [file, line, column].
                          guard_stops=sorted(after.get("guard_stops",[])),
                          # Must facts whose pointer was followed through a memory cell: [file, line, kind].
                          through_memory=sorted({(f["where"][0],f["where"][1],f["kind"]) for f in facts(after)
                                                 if f["tier"]=="must" and f.get("through_memory")}),
                          memory_contexts=sum(bool(c.get("destination_origin",{}).get("through_memory") or c.get("source_through_memory"))
                                              for s in after["calls"] for c in s["contexts"])+
                                          sum(bool(c.get("through_memory")) for s in after.get("loops",[]) for c in s["contexts"]),
                          ast_sites=len(after["sites"]),call_sites=len(after["calls"]),ir_calls=len(after["ir_calls"]),
                          loop_accesses=len(after.get("loops",[])),string_calls=len(after.get("strings",[])),
                          # Plain load/store records (only those with a claim) and what the IR tool examined.
                          plain_accesses=len(after.get("accesses",[])),access_stats=after.get("access_stats",{}),
                          # Contexts in which a string length or a length-derived count was available, and usable.
                          string_fact_contexts=[sum(k in c for s in [*after.get("strings",[]),*after["ir_sites"]] for c in s["contexts"])
                                                for k in ("facts_usable",)][0],
                          string_fact_contexts_usable=sum(bool(c.get("facts_usable")) for s in [*after.get("strings",[]),*after["ir_sites"]] for c in s["contexts"]),
                          string_bound_loops=sum(bool(s.get("string_bound")) for s in after.get("loops",[])),
                          # Facts by origin (ast / call / loop / string) and tier, for audit: [file, line, kind, tier, origin].
                          fact_origins=sorted({(f["where"][0],f["where"][1],f["kind"],f["tier"],f["origin"]) for f in facts(after)}),
                          length_check_sites=sorted([s["file"],s["line"],s["api"],s["status"]] for s in after["sites"] if s.get("length_check_excludes")),
                          unreachable_sites=sum(bool(s.get("ir_unreachable")) for s in after["sites"]),
                          # Sites for which clang emitted no instruction, for audit: [file, line, api, AST status].
                          not_emitted_sites=sorted([s["file"],s["line"],s["api"],s["status"]] for s in after["sites"] if s.get("not_emitted")))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("out",type=Path)
    p.add_argument("--workers",type=int,default=8)
    a=p.parse_args()
    if a.out.exists(): p.error("fresh output directory required")
    if not 1<=a.workers<=24: p.error("1 to 24 workers")
    d=B/"debian405_caller_extents"
    alarms=json.loads((d/"alarms.json").read_bytes()); builds=json.loads((d/"builds.json").read_bytes())
    if len(alarms)!=405: raise ValueError("denominator")
    binaries=(call_extents.AST,call_extents.TOOL,call_extents_joins.AST,call_extents_joins.TOOL)
    tools={f.name:digest(f) for f in binaries}
    with ThreadPoolExecutor(a.workers) as pool: units=dict(pool.map(one,builds))
    if tools!={f.name:digest(f) for f in binaries}: raise ValueError("changed binary")
    rows=[]
    for r in alarms:
        u=units.get(r.get("unit"))
        row=dict(package=r["package"],alarm=r["alarm"],gt=r["gt"],qualifier=r["qualifier"],sink=[r["file"],r["line"]],
                 status="no_unit_in_named_target" if not r.get("unit") else u["status"] if u else "unit_without_receipt")
        if row["status"]=="checked":
            key=(r["file"],r["line"])
            row.update(baseline_status=u["baseline_status"],
                       before=None if u["before"] is None else u["before"].get(key,[]),
                       after={t:u["after"][t].get(key,[]) for t in TIERS})
            row["new_at_sink"]=None if u["before"] is None else sorted(set(row["after"]["must"])-set(row["before"]))
        rows.append(row)
    ok=[u for u in units.values() if u["status"]=="checked"]
    based=[u for u in ok if u["before"] is not None]
    alarm_lines={tuple(r["sink"]) for r in rows}
    listing=lambda us,pick:sorted([*k,v] for u in us for k,v in pick(u).items())
    summary=dict(ids=405,row_status=Counter(r["status"] for r in rows),units=len(builds),unit_status=Counter(u["status"] for u in units.values()),
                 baseline_status=Counter(u["baseline_status"] for u in ok),
                 ast_sites=sum(u["ast_sites"] for u in ok),call_sites=sum(u["call_sites"] for u in ok),
                 ir_calls=sum(u["ir_calls"] for u in ok),loop_accesses=sum(u["loop_accesses"] for u in ok),
                 string_calls=sum(u["string_calls"] for u in ok),
                 plain_accesses=sum(u["plain_accesses"] for u in ok),
                 access_examined=sum(u["access_stats"].get("examined",0) for u in ok),
                 access_budget_spent=sorted(f for f,u in units.items() if u["status"]=="checked" and u["access_stats"].get("budget_spent")),string_fact_contexts=sum(u["string_fact_contexts"] for u in ok),
                 string_fact_contexts_usable=sum(u["string_fact_contexts_usable"] for u in ok),
                 string_bound_loops=sum(u["string_bound_loops"] for u in ok),
                 facts_by_origin_and_tier=Counter(f[4]+"/"+f[3] for u in ok for f in u["fact_origins"]),
                 length_check_sites=sorted(s for u in ok for s in u["length_check_sites"]),
                 unreachable_sites=sum(u["unreachable_sites"] for u in ok),
                 not_emitted_sites=sum(len(u["not_emitted_sites"]) for u in ok),
                 not_emitted_sites_by_status=Counter(s[3] for u in ok for s in u["not_emitted_sites"]),
                 # The baseline has one tier: all of its claims are its own must-claims.
                 flagged_lines_before=sum(len(u["before"]) for u in based),
                 flagged_lines_after={t:sum(len(u["after"][t]) for u in ok) for t in TIERS},
                 flagged_before=listing(based,lambda u:u["before"]),
                 flagged_after={t:listing(ok,lambda u:u["after"][t]) for t in TIERS},
                 new_flagged_lines=sorted([*k,v] for u in based for k,v in u["after"]["must"].items() if k not in u["before"]),
                 new_flagged_lines_off_alarm=sum(1 for u in based for k in u["after"]["must"] if k not in u["before"] and k not in alarm_lines),
                 flagged_through_memory=sorted(list(f) for u in ok for f in u["through_memory"]),
                 memory_contexts=sum(u["memory_contexts"] for u in ok),
                 guard_stops=sorted(g for u in ok for g in u["guard_stops"]),
                 seconds=dict(total=round(sum(u["seconds"] for u in ok),1),slowest=sorted(((u["seconds"],f) for f,u in units.items() if u["status"]=="checked"),reverse=True)[:5]),
                 flagged_lines_baseline_unavailable=sorted([*k,v] for u in ok if u["before"] is None for k,v in u["after"]["must"].items()),
                 at_sink_by_gt={str(g):dict(before=sum(bool(r.get("before")) for r in rows if r["gt"]==g),
                                            new=sum(bool(r.get("new_at_sink")) for r in rows if r["gt"]==g),
                                            **{t:sum(bool(r.get("after",{}).get(t)) for r in rows if r["gt"]==g) for t in TIERS}) for g in (1,0)},
                 tools=tools,alarms_sha256=digest(d/"alarms.json"),builds_sha256=digest(d/"builds.json"))
    for u in units.values():
        if u["status"]=="checked":
            if u["before"] is not None: u["before"]={"%s:%d"%k:v for k,v in u["before"].items()}
            u["after"]={t:{"%s:%d"%k:v for k,v in lines.items()} for t,lines in u["after"].items()}
    a.out.mkdir(parents=True)
    for name,data in (("summary",summary),("rows",rows),("units",units)):
        (a.out/(name+".json")).write_text(json.dumps(data,indent=2)+"\n")
    print(json.dumps(summary,indent=2))
