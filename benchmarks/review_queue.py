"""Group known Debian coordinates by evidence. GT is joined for counting, never prioritization."""
import argparse
from collections import Counter
import csv
import hashlib
import json
from pathlib import Path


def tier(row):
    if row["standard"]=="exact_flow":
        return 1,"standard_exact"
    if row["effective"]=="exact_flow":
        return 2,"expanded_only_exact"
    if row["sink_syntax"]=="True":
        return 3,"syntax_only"
    return 4,"no_positive_evidence"


def source_queue(ledger, inventory, out):
    raw=ledger.read_bytes()
    if json.loads((inventory/"summary.json").read_text())["input_ledger_sha256"]!=hashlib.sha256(raw).hexdigest():
        raise ValueError("source pass inspected a different native ledger")
    native=json.loads(raw)
    sources=json.loads((inventory/"alarms.json").read_text())
    key=lambda r:(r["package"],r["alarm"])
    src={key(r):r for r in sources}
    if len(native)!=405 or len(src)!=405 or len(sources)!=405 or {key(r) for r in native}!=src.keys():
        raise ValueError("expected 405 matching unique IDs")
    table=[]
    for r in native:
        s=src[key(r)]
        if (s["source_status"]!="inspected" or s["label"]!=r["label"] or s["native_status"]!=r["status"]
                or s["native_search"]!=r["analysis_ran"] or not isinstance(s["sink_signals"],list)):
            raise ValueError("inconsistent source and native evidence")
        n,name=tier(dict(standard=r["status"],effective=r["status"],sink_syntax=str(bool(s["sink_signals"]))))
        table.append((n,name,*key(r),r["label"],s["source_status"],int(r["analysis_ran"]),r["status"],
                      int(r["source_ir"]),int(r["sink_ir"]),",".join(sorted({sig for _,sig in s["sink_signals"]}))))
    with out.open("x") as f:
        w=csv.writer(f,delimiter="\t")
        w.writerow(("tier","evidence","package","alarm","gt","source_pass","module_search","native_status",
                    "source_ir","sink_ir","source_signals"))
        w.writerows(sorted(table,key=lambda r:(r[0],r[2],r[3])))
    for (name,label),count in sorted(Counter((r[1],r[4]) for r in table).items()):
        print(name,label,count,sep="\t")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("ledger",type=Path)
    p.add_argument("out",type=Path)
    p.add_argument("--source-inventory",type=Path,help="join a native alarms.json to its own source_inventory.py run")
    args=p.parse_args()
    if args.source_inventory:
        source_queue(args.ledger,args.source_inventory,args.out)
        return
    with args.ledger.open() as src:
        rows=list(csv.DictReader(src,delimiter="\t"))
    if len(rows)!=405 or len({(r["package"],r["alarm"]) for r in rows})!=405:
        p.error("expected the full 405 unique alarm IDs")
    if any(not r["standard"] or r["searched"] not in ("True","False") or
           r["sink_syntax"] not in ("True","False") for r in rows):
        p.error("a completed standard comparison and source inventory are required")
    counts=Counter()
    with args.out.open("x") as dst:
        writer=csv.writer(dst,delimiter="\t")
        writer.writerow(("tier","evidence","package","alarm","gt","wide_search_ran","wide_status","local_size"))
        for r in sorted(rows,key=lambda r:(tier(r)[0],r["package"],int(r["alarm"]))):
            n,name=tier(r)
            writer.writerow((n,name,r["package"],r["alarm"],r["gt"],r["searched"],r["effective"],r["size_assessment"]))
            counts[name,r["gt"]]+=1
    for (name,gt),count in sorted(counts.items()): print(name,gt,count,sep="\t")


if __name__=="__main__": main()
