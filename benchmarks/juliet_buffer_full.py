"""Every Juliet buffer-family pair through the write-size checker.

Unlike call_extent_audit.py this keeps the whole manifest denominator for the
selected CWEs: a case that cannot be checked is recorded with its reason and
is never counted as clean. Manifest flaw lines are consulted only after the
checker has produced its facts.

Scoring is tiered (call_extents_joins.facts): only "must" facts make
bad.warn / good.warn and the headline bad_at_flaw / good_any. "subobject" and
"potential" facts are scored next to them (warn_subobject, warn_potential) and
never mixed in. bad = a fact at a manifest flaw line; good = a fact anywhere in
the case's files.

String copy calls (strcpy, strncat, wcsncpy, ...) are IR-only records like the
counted loops: they count as candidates at the flaw line, and a call the AST
checker also flags gives one fact, not two (call_extents_joins.facts).
Plain load/store records (call_extents_joins check(accesses=...), on with
--joins) are IR-only as well; only records with a claim are listed, so a
flaw line has a plain-access candidate exactly when it has such a record.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re

import call_extents
from call_extents import check
from call_extents_joins import KIND_CLASS, TIERS, facts
from juliet_suite import ROOT, digest, inventory

B=ROOT/"benchmarks"
CWES=(121,122,124,126,127,680)
# The weakness class each CWE labels; CWE-680 ends in a write past the buffer.
CWE_CLASS={121:"write_overflow",122:"write_overflow",680:"write_overflow",124:"underwrite",126:"over_read",127:"under_read"}
PLAIN={"ast_exceeds_capacity","ast_under_direct_call","exceeds","joined_exceeds"}
# The one deliberate demotion of an archived must hit: a raw byte transfer that
# crosses a member boundary inside its object.
RAW_APIS={"memcpy","memmove","memset"}
MEMBER_CROSSING={"ast_exceeds_subobject","crosses_subobject"}


def variant(name):
    """(functional variant, flow variant). Class-based cases are named after their header."""
    m=re.match(r"CWE\d+_[A-Za-z0-9_]+?__(.+?)_(\d\d)(?:[a-z]|_bad|_good[A-Za-z0-9]*)?\.(?:c|cpp|h|hpp)$",name)
    return (m[1],m[2]) if m else (name,"")


def one(case,suite,check=check,extra={}):
    name,cwe,files,flaws=case
    functional,flow=variant(name)
    row=dict(case=name,cwe=cwe,functional=functional,flow=flow)
    if None in files: return dict(row,status="missing_or_ambiguous_file")
    units=[f for f in files if Path(f).suffix in (".cpp",".c")]
    if not units: return dict(row,status="no_translation_unit")
    annotated={(f,n) for filename,n,k in flaws for f in files if Path(f).name==filename and k==cwe}
    if not annotated: return dict(row,status="no_annotation_for_cwe")
    for side,omit in (("bad","-DOMITGOOD"),("good","-DOMITBAD")):
        try:
            got=check(units,[omit,"-DINCLUDEMAIN","-I"+str(suite/"testcasesupport")],suite,with_sites=True,combined_counts=True,**extra)
        except Exception as e:
            return dict(row,status="checker_exception",side=side,error=repr(e)[:400])
        if got["status"]=="failed": return dict(row,status="checker_failed",side=side,error=got.get("error","")[-400:])
        found=[f for f in facts(got) if f["where"][0] in files]
        lines={t:{f["where"] for f in found if f["tier"]==t} for t in TIERS}
        kinds={t:sorted({f["kind"] for f in found if f["tier"]==t}) for t in TIERS}
        hit=(lambda ps:bool(ps & annotated)) if side=="bad" else bool
        # What the checker had to examine in this case's files.
        mine=[s for s in got.get("sites",[]) if s["file"] in files]
        ir=[c for c in got.get("ir_calls",[]) if c[0] in files]
        loops=[s for s in got.get("loops",[]) if s["where"][0] in files]
        texts=[s for s in got.get("strings",[]) if s["where"][0] in files]
        plain=[s for s in got.get("accesses",[]) if s["where"][0] in files]
        known=(sum(c["allocation_remaining"] is not None for s in got["calls"] if s["where"][0] in files for c in s["contexts"])+
               sum("allocation_remaining" in c or "before_allocation" in c for s in loops for c in s["contexts"])+
               sum(bool(c["pointers"].get("0")) for s in texts for c in s["contexts"]))
        row[side]=dict(checked=True,candidate_sites=len(mine),ir_calls=len(ir),loop_accesses=len(loops),string_calls=len(texts),
                       plain_accesses=len(plain),
                       known_capacity_contexts=known,nothing_examined=not mine and not ir and not loops and not texts and not plain,
                       warn=hit(lines["must"]),warned=sorted(lines["must"]),
                       warn_subobject=hit(lines["subobject"]),warned_subobject=sorted(lines["subobject"]),
                       warn_potential=hit(lines["potential"]),warned_potential=sorted(lines["potential"]),
                       kinds=kinds,other_kinds=sorted(set(kinds["must"])-PLAIN))
        if side=="bad":
            at_flaw=[s for s in mine if (s["file"],s["line"]) in annotated]
            at=[f for f in found if f["tier"]=="must" and f["where"] in annotated]
            flaw_kinds=sorted({f["kind"] for f in at})
            row[side].update(other_line_warning=bool(lines["must"]-annotated),
                             flaw_site_apis=sorted({s["api"] for s in at_flaw}),
                             flaw_site_status=sorted({s["status"] for s in at_flaw}),
                             flaw_ir_calls=sum(tuple(c[:2]) in annotated for c in ir),
                             flaw_loop_accesses=sorted({s["access"] for s in loops if tuple(s["where"][:2]) in annotated}),
                             flaw_string_calls=sorted({s["api"] for s in texts if tuple(s["where"][:2]) in annotated}),
                             # Plain load/store records with a claim at a flaw line (only claims are recorded).
                             flaw_plain_accesses=sorted({s["access"] for s in plain if tuple(s["where"][:2]) in annotated}),
                             flaw_kinds=flaw_kinds,
                             # Where the must facts at the flaw line come from: ast, call, loop, string.
                             flaw_origins=sorted({f["origin"] for f in at}),
                             flaw_kinds_potential=sorted({f["kind"] for f in found if f["tier"]=="potential" and f["where"] in annotated}),
                             # Every must fact at the flaw line measures a pointer that was read from a memory cell.
                             flaw_only_through_memory=bool(at) and all(f.get("through_memory") for f in at),
                             flaw_kinds_subobject=sorted({f["kind"] for f in found if f["tier"]=="subobject" and f["where"] in annotated}),
                             # A hit whose every kind claims another weakness than the case's CWE.
                             kind_matches_cwe=any(KIND_CLASS[k]==CWE_CLASS[cwe] for k in flaw_kinds))
            row[side]["no_candidate_at_flaw"]=not (row[side]["flaw_site_apis"] or row[side]["flaw_ir_calls"] or row[side]["flaw_loop_accesses"] or
                                                   row[side]["flaw_string_calls"] or row[side]["flaw_plain_accesses"])
    return dict(row,status="checked")


def count(rs):
    """Tiers are never summed. `bad_no_candidate_at_flaw`: no AST site and no IR record at any flaw line."""
    return dict(pairs=len(rs),bad_at_flaw=sum(r["bad"]["warn"] for r in rs),good_any=sum(r["good"]["warn"] for r in rs),
                bad_subobject_at_flaw=sum(r["bad"]["warn_subobject"] for r in rs),good_subobject_any=sum(r["good"]["warn_subobject"] for r in rs),
                bad_potential_at_flaw=sum(r["bad"]["warn_potential"] for r in rs),good_potential_any=sum(r["good"]["warn_potential"] for r in rs),
                # bad_at_flaw = kind_match + kind_mismatch: a hit of another weakness class is counted apart, not dropped.
                bad_at_flaw_kind_match=sum(r["bad"]["warn"] and r["bad"]["kind_matches_cwe"] for r in rs),
                bad_at_flaw_kind_mismatch=sum(r["bad"]["warn"] and not r["bad"]["kind_matches_cwe"] for r in rs),
                # Hits that exist only because a pointer was followed through a memory cell.
                bad_at_flaw_only_through_memory=sum(bool(r["bad"]["warn"] and r["bad"].get("flaw_only_through_memory")) for r in rs),
                # Hits whose only must facts at the flaw line are string copy records.
                bad_at_flaw_only_string_records=sum(bool(r["bad"]["warn"] and r["bad"].get("flaw_origins")==["string"]) for r in rs),
                # Hits whose only must facts at the flaw line are plain load/store records.
                bad_at_flaw_only_access_records=sum(bool(r["bad"]["warn"] and r["bad"].get("flaw_origins")==["access"]) for r in rs),
                bad_no_candidate_at_flaw=sum(r["bad"]["no_candidate_at_flaw"] for r in rs),
                bad_no_ast_site_at_flaw=sum(not r["bad"]["flaw_site_apis"] for r in rs),
                bad_nothing_examined=sum(r["bad"]["nothing_examined"] for r in rs),
                good_nothing_examined=sum(r["good"]["nothing_examined"] for r in rs))


def families(rows):
    """One entry per (CWE, functional variant) over every manifest case, checked or not."""
    groups=defaultdict(list)
    for r in rows: groups[(r["cwe"],r["functional"])].append(r)
    out=[]
    for k,v in sorted(groups.items(),key=lambda kv:(-len(kv[1]),kv[0])):
        ok=[r for r in v if r["status"]=="checked"]
        out.append(dict(cwe=k[0],functional=k[1],manifest_cases=len(v),not_checked=len(v)-len(ok),**count(ok)))
    return out


def kind_table(rs):
    """Must hits at the flaw line: claimed weakness class against the case's CWE."""
    table=defaultdict(Counter); kinds=defaultdict(Counter); mismatched=[]
    for r in rs:
        if not r["bad"]["warn"]: continue
        for c in sorted({KIND_CLASS[k] for k in r["bad"]["flaw_kinds"]}): table[r["cwe"]][c]+=1
        for k in r["bad"]["flaw_kinds"]: kinds[r["cwe"]][k]+=1
        if not r["bad"]["kind_matches_cwe"]: mismatched.append(dict(case=r["case"],cwe=r["cwe"],kinds=r["bad"]["flaw_kinds"]))
    return dict(expected_class={str(k):v for k,v in CWE_CLASS.items()},
                class_by_cwe={str(k):dict(sorted(v.items())) for k,v in sorted(table.items())},
                kind_by_cwe={str(k):dict(sorted(v.items())) for k,v in sorted(kinds.items())},
                mismatched_hits=mismatched)


def member_crossing(row):
    """The flaw line holds a raw byte transfer whose only subobject-tier facts say it crosses a member boundary."""
    bad=row["bad"]
    kinds=set(bad.get("flaw_kinds_subobject",[]))
    return bool(bad["warn_subobject"] and kinds and kinds<=MEMBER_CROSSING and set(bad["flaw_site_apis"])&RAW_APIS)


def compare(rows,path):
    """Must-tier hits against an archived rows.json (only its bad.warn / good.warn are read).

    A lost hit is "reclassified" only when it is the member-crossing raw
    transfer that the subobject policy demotes on purpose (member_crossing);
    any other hit that left the must tier is lost, whatever tier it is in now.
    """
    old={r["case"]:r for r in json.loads(path.read_bytes()) if r["status"]=="checked"}
    both=[r for r in rows if r["status"]=="checked" and r["case"] in old]
    was=lambda r:old[r["case"]]["bad"]["warn"]
    lost=[r for r in both if was(r) and not r["bad"]["warn"]]
    gained=[r for r in both if r["bad"]["warn"] and not was(r)]
    moved=[r for r in lost if member_crossing(r)]
    return dict(reference=str(path),reference_sha256=digest(path),compared=len(both),
                reference_bad_at_flaw=sum(was(r) for r in both),bad_at_flaw=sum(r["bad"]["warn"] for r in both),
                kept=sum(was(r) and r["bad"]["warn"] for r in both),
                lost_to_subobject_tier=sorted(r["case"] for r in moved),
                lost_to_subobject_tier_by_functional=dict(sorted(Counter(r["functional"] for r in moved).items())),
                lost=sorted(r["case"] for r in lost if not member_crossing(r)),
                # Lost hits that are now in another tier without being that reclassification.
                lost_now_in_other_tier=sorted(r["case"] for r in lost if not member_crossing(r) and
                                              (r["bad"]["warn_subobject"] or r["bad"]["warn_potential"])),
                gained=sorted(r["case"] for r in gained),
                gained_by_cwe=dict(sorted(Counter(str(r["cwe"]) for r in gained).items())),
                gained_by_flow=dict(sorted(Counter(r["flow"] for r in gained).items())),
                good_gained=sorted(r["case"] for r in both if r["good"]["warn"] and not old[r["case"]]["good"]["warn"]),
                good_lost=sorted(r["case"] for r in both if old[r["case"]]["good"]["warn"] and not r["good"]["warn"]))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("out",type=Path)
    p.add_argument("--workers",type=int,default=8)
    p.add_argument("--limit",type=int,default=0)
    p.add_argument("--joins",action="store_true",help="use call_extents_joins (joined origins, returns, snprintf)")
    p.add_argument("--development-cohort-only",action="store_true")
    p.add_argument("--compare",type=Path,help="archived rows.json: report lost and gained must-tier hits")
    a=p.parse_args()
    if a.out.exists(): p.error("fresh output directory required")
    if not 1<=a.workers<=24: p.error("1 to 24 workers")
    if a.joins:
        import call_extents_joins
        check=call_extents_joins.check
        AST,TOOL=call_extents_joins.AST,call_extents_joins.TOOL
    else: AST,TOOL=call_extents.AST,call_extents.TOOL
    suite=ROOT.parent/"JulietDB/C"
    cases,inputs=inventory(suite)
    chosen=[c for c in cases if c[1] in CWES]
    if a.development_cohort_only:
        keep={r["case"] for r in json.loads((B/"juliet_combined_copy_counts/rows.json").read_bytes())}
        chosen=[c for c in chosen if c[0] in keep]
    if a.limit: chosen=chosen[::max(1,len(chosen)//a.limit)]
    tools={f.name:digest(f) for f in (AST,TOOL)}
    with ThreadPoolExecutor(a.workers) as pool: rows=list(pool.map(lambda c:one(c,suite,check,dict(loops=True) if a.joins else {}),chosen))
    if tools!={f.name:digest(f) for f in (AST,TOOL)}: raise ValueError("changed binary")
    ok=[r for r in rows if r["status"]=="checked"]
    # A hit can never sit in the no-candidate bucket.
    if any(r["bad"]["warn"] and r["bad"]["no_candidate_at_flaw"] for r in ok): raise ValueError("hit without a candidate")
    # Agreement with the archived 1,528-pair development cohort.
    ref={r["case"]:r for r in json.loads((B/"juliet_combined_copy_counts/rows.json").read_bytes())}
    seen=[r for r in ok if r["case"] in ref]
    disagree=[r["case"] for r in seen if r["bad"]["warn"]!=ref[r["case"]]["bad"]["with_join"] or r["good"]["warn"]!=ref[r["case"]]["good"]["with_join"]]
    def table(key):
        groups=defaultdict(list)
        for r in ok: groups[key(r)].append(r)
        return groups
    summary=dict(manifest_cases=len(chosen),inputs=inputs,tools=tools,status=Counter(r["status"] for r in rows),
                 tiers=dict(must="bad_at_flaw / good_any",subobject="bad_subobject_at_flaw / good_subobject_any",
                            potential="bad_potential_at_flaw / good_potential_any"),
                 all=count(ok),by_cwe={k:count(v) for k,v in sorted(table(lambda r:r["cwe"]).items())},
                 by_flow={k:count(v) for k,v in sorted(table(lambda r:r["flow"]).items())},
                 kind_vs_cwe=kind_table(ok),
                 unparsed_case_names=sorted(r["case"] for r in rows if not r["flow"]),
                 development_cohort=dict(pairs=len(seen),disagreements=disagree,**{k:v for k,v in count(seen).items() if k!="pairs"}),
                 outside_development_cohort=count([r for r in ok if r["case"] not in ref]),
                 by_functional_variant=families(rows))
    if sum(f["manifest_cases"] for f in summary["by_functional_variant"])!=len(rows): raise ValueError("family table does not cover every case")
    if a.compare: summary["compare"]=compare(rows,a.compare)
    a.out.mkdir(parents=True)
    for name,data in (("summary",summary),("rows",rows)):
        (a.out/(name+".json")).write_text(json.dumps(data,indent=2)+"\n")
    shown={k:v for k,v in summary.items() if k not in ("by_functional_variant","by_flow")}
    shown["development_cohort"]=dict(summary["development_cohort"],disagreements=len(disagree))
    if a.compare:
        c=summary["compare"]
        shown["compare"]=dict(c,gained=len(c["gained"]),lost_to_subobject_tier=len(c["lost_to_subobject_tier"]))
        for case in c["lost"]: print("LOST must hit:",case,"(now in another tier)" if case in c["lost_now_in_other_tier"] else "")
        for name,n in c["lost_to_subobject_tier_by_functional"].items(): print("reclassified to the subobject tier (member-crossing raw transfer):",name,n)
        for case in c["good_gained"]: print("NEW good-side must warning:",case)
    print(json.dumps(shown,indent=2))
    if summary["all"]["bad_at_flaw_kind_mismatch"]:
        print("NOTE: %d must hits claim another weakness class than the case CWE (kind_vs_cwe.mismatched_hits); "
              "bad_at_flaw_kind_match=%d is the number to compare."%(summary["all"]["bad_at_flaw_kind_mismatch"],summary["all"]["bad_at_flaw_kind_match"]))
