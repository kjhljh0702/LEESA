"""Apply independent source checks first, then join warning start lines to an existing GT ledger."""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from source_checks import inspect_file, pair_context


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("run",type=Path)
    p.add_argument("--output",type=Path,required=True)
    a=p.parse_args()
    rows=json.loads((a.run/"alarms.json").read_text())
    ids={(r["package"],r["alarm"]) for r in rows}
    if len(rows)!=len(ids): raise ValueError("duplicate alarm identity")
    out=a.output
    out.mkdir(parents=True,exist_ok=False)
    locations=defaultdict(set)
    def valid(r):
        return all(Path(r["root"]).resolve() in Path(r[k][0]).resolve().parents for k in ("source","sink"))
    for r in rows:
        for k in ("source","sink"):
            f,n=r[k]
            if Path(r["root"]).resolve() in Path(f).resolve().parents: locations[f].add(n)
    files={f:inspect_file(Path(f),lines) for f,lines in sorted(locations.items())}
    results=[]
    for r in rows:
        rec={k:r[k] for k in ("package","alarm","label")}
        rec.update(native_search=bool(r.get("analysis_ran")),native_status=r["status"])
        if not valid(r):
            rec.update(source_status="source_tree_mismatch",sink_signals=None)
        else:
            f,n=r["sink"]
            rec.update(source_status="inspected",sink_signals=files[f]["signals"].get(n,[]))
            rec["sink_format_forms"]=files[f]["format_call_forms"][n]
            for k in ("source","sink"):
                path,line=r[k]
                rec[k+"_location"]=files[path]["locations"][line]
            sf,sl=r["source"]
            rec["pair_context"]=pair_context(files[sf]["contexts"].get(sl),files[f]["contexts"].get(n),sf==f)
        results.append(rec)
    checked=[r for r in results if r["source_status"]=="inspected"]
    report=dict(rows=len(rows),unique_files=len(files),files_with_parse_errors=sum(v["parse_has_errors"] for v in files.values()),
                source_pairs_inspected=len(checked),both_locations_in_function=sum(
                    r["source_location"]==r["sink_location"]=="function_definition" for r in checked),
                statuses=Counter(r["source_status"] for r in results),
                matched_sink_signal_by_gt=Counter(r["label"] for r in checked if r["sink_signals"]),
                inspected_by_gt=Counter(r["label"] for r in checked),
                source_pair_contexts=Counter(r["pair_context"] for r in checked),
                signals_without_native_exact_by_gt=Counter(r["label"] for r in checked if r["sink_signals"] and r["native_status"]!="exact_flow"),
                input_ledger_sha256=hashlib.sha256((a.run/"alarms.json").read_bytes()).hexdigest(),
                scope="build-free, full endpoint files, exact sink-line syntax warning; not source-to-sink confirmation")
    for name,v in (("files",files),("alarms",results),("summary",report)):
        (out/(name+".json")).write_text(json.dumps(v,indent=2)+"\n")
    print(json.dumps(report,indent=2))


if __name__=="__main__": main()
