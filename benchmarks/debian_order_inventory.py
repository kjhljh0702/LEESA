"""Compare bounded observations with matched-return structural order on the same endpoint modules."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import tempfile

from debian_corpus import DB, ROOT, corpus, group_units, save
from ordered_audit import EXE, ask, ordered_input, sha
from paired_alarm_review import check_coordinates


def run(cmd, cwd=None):
    subprocess.run(cmd,cwd=cwd,check=True,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,timeout=90)


def scope(r):
    if r["status"]=="separate_executables": return "separate_targets"
    if not (r.get("source_ir") and r.get("sink_ir")): return "missing_ir"
    return "eligible"


def classify(a):
    if a["ordered"]: return "ordered"
    if a["entries_with_both"]: return "common_entry_without_order"
    if a["source_reachable"] and a["sink_reachable"]: return "different_entries_only"
    return "not_both_reachable"


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ("base","configured_headers","ledger","out"): p.add_argument(n,type=Path)
    p.add_argument("--workers",type=int,default=6)
    o=p.parse_args();o.out.mkdir(parents=True,exist_ok=False)
    rows=json.loads((o.ledger/"alarms.json").read_text())
    gt={(g["package"],g["alarm_index"]):g for g in json.loads(DB.read_text())["records"]}
    key=lambda r:(r["package"],r["alarm"])
    if len(rows)!=405 or {key(r) for r in rows}!=gt.keys(): raise ValueError("incomplete source ledger")
    for r in rows: check_coordinates(r,gt[key(r)])
    root,={Path(r["root"]) for r in rows if r["package"]=="tome"}
    groups,roots=group_units(corpus(DB,root),True)
    by_id={key(r):group for group,items in groups.items() for r in items}
    builds=json.loads((o.base/"builds.json").read_text())
    targets=json.loads((o.ledger/"builds.json").read_text())
    header=json.loads((o.configured_headers/"build_receipt.json").read_text())
    packed={}
    eligible=defaultdict(list)
    for r in rows:
        if scope(r)!="eligible": continue
        if r.get("target_scope")=="libplibssg":
            obj=o.ledger/"plibssg/module.bc";packed[obj]=targets["plibssg"]["module_sha256"];group=(obj,)
        elif r.get("configured_header_replay"):
            obj=ROOT/"build/gnuplot-headless/src/term.o";packed[obj]=header["compiler_object"];group=(obj,)
        else: group=by_id[key(r)]
        eligible[group].append(r)
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(o.workers) as pool:
        tmp=Path(tmp)
        def compile_one(item):
            i,u=item
            if u in packed:
                if sha(u)!=packed[u]: raise ValueError("saved object mismatch")
                return u,u
            b=builds[str(u)]
            if not b["ok"]: raise ValueError("unexpected failed baseline build")
            obj=tmp/f"tu{i}.bc"
            run(["clang-10" if u.suffix==".c" else "clang++-10",*b["flags"],"-O0","-Xclang",
                 "-disable-O0-optnone","-gline-tables-only","-emit-llvm","-c",u,"-o",obj],roots[u])
            return u,obj
        objects=dict(pool.map(compile_one,enumerate(sorted({u for group in eligible for u in group}))))
        def audit(item):
            i,(group,items)=item
            linked=tmp/f"linked{i}.bc";ssa=tmp/f"ssa{i}.bc"
            run(["llvm-link-10",*[objects[u] for u in group],"-o",linked])
            run(["opt-10","-mem2reg",linked,"-o",ssa])
            ans=ask(ssa,[dict(all_defined_entries=True,source=ordered_input(r["source"]),
                              sink=ordered_input(r["sink"])) for r in items])
            if any(r["status"]!="evaluated" or not r["entries"] for r in ans): raise ValueError("unresolved query")
            digest=sha(ssa)
            return [(key(r),dict(structure=classify(a),facts=a,module_sha256=digest))
                    for r,a in zip(items,ans)]
        matches=dict(pair for grp in pool.map(audit,enumerate(eligible.items())) for pair in grp)
    enriched=[]
    for r in rows:
        prefix=r.get("observed_prefix")
        enriched.append(dict(package=r["package"],alarm=r["alarm"],label=r["label"],native_status=r["status"],
             exact=r["status"]=="exact_flow",bounded_order=None if prefix is None else "ordered_locations" in prefix,
             active_order=None if prefix is None else "ordered_active_endpoints" in prefix,
             both_visited=bool(r.get("source_visited") and r.get("sink_visited")),
             both_rules=bool(r.get("source_rule") and r.get("sink_rule")),
             **matches.get(key(r),{"structure":scope(r)})))
    cohort=[r for r in enriched if r["label"] and r["both_visited"] and r["both_rules"] and not r["exact"]]
    summary=dict(rows=len(rows),queried=len(matches),structures=Counter(r["structure"] for r in enriched),
                 missed_both_visited=len(cohort),missed_joint=Counter(
                f'{r["structure"]}:bounded={r["bounded_order"]}:active={r["active_order"]}' for r in cohort),
                 exact_control=Counter(r["structure"] for r in enriched if r["exact"]),
                 gt_sha256=sha(DB),ledger_sha256=sha(o.ledger/"alarms.json"),tool_sha256=sha(EXE))
    save(o.out/"alarms.json",enriched);save(o.out/"summary.json",summary);print(json.dumps(summary,indent=2))


if __name__=="__main__": main()
