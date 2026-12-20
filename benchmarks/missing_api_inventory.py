"""Inspect actual debug-line IR for unsearched same-TU pairs; never synthesize API rules."""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import tempfile

from debian_corpus import DB, save
from debian_order_inventory import run
from frontend import load
from ordered_audit import sha
from paired_alarm_review import check_coordinates


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for field in ("base","ledger","out"):p.add_argument(field,type=Path)
    o=p.parse_args()
    gt={(g["package"],g["alarm_index"]):g for g in json.loads(DB.read_text())["records"]}
    allrows=json.loads((o.ledger/"alarms.json").read_text())
    if len(allrows)!=405 or {(r["package"],r["alarm"]) for r in allrows}!=gt.keys():
        raise ValueError("incomplete ledger")
    builds=json.loads((o.base/"builds.json").read_text())
    groups=defaultdict(list)
    for r in allrows:
        check_coordinates(r,gt[r["package"],r["alarm"]])
        if not r["analysis_ran"] and r["status"]=="no_direct_endpoint_rule":
            if r["source"][0]!=r["sink"][0]:raise ValueError("requires multi-TU replay")
            groups[Path(r["source"][0])].append(r)
    report=[]
    with tempfile.TemporaryDirectory() as tmp:
        for u,rows in groups.items():
            b=builds[str(u)]
            if not b["ok"]:raise ValueError("no original compiler receipt")
            obj=Path(tmp)/"tu.bc"
            run(["clang-10" if u.suffix==".c" else "clang++-10",*b["flags"],"-O0","-Xclang",
                 "-disable-O0-optnone","-gline-tables-only","-emit-llvm","-c",u,"-o",obj],rows[0]["root"])
            program=load([obj],[])
            wanted={tuple(r[k]) for r in rows for k in ("source","sink")}
            byline=defaultdict(list)
            for fn,body in program.items():
                for block in body["blocks"]:
                    for ins in block["instructions"]:
                        if not ins.get("file") or not ins.get("line"):continue
                        loc=(str((Path(ins["directory"])/ins["file"]).resolve()),ins["line"])
                        if loc in wanted:byline[loc].append(ins)
            for r in rows:
                rec={"package":r["package"],"alarm":r["alarm"],"unit_sha256":sha(u),"object_sha256":sha(obj)}
                for k in ("source","sink"):
                    items=byline[tuple(r[k])]
                    if bool(items)!=r[k+"_ir"]:raise ValueError("different debug-coordinate coverage")
                    calls={i["callee"] for i in items if i.get("callee") and not i["callee"].startswith("llvm.dbg.")}
                    rec[k]=dict(rule=r[k+"_rule"],instructions=Counter(i["op"] for i in items),
                                defined_calls=sorted(f for f in calls if program.get(f,{}).get("blocks")),
                                external_calls=sorted(f for f in calls if not program.get(f,{}).get("blocks")),
                                indirect_calls=sum(i["op"] in ("call","invoke") and not i.get("callee") for i in items))
                report.append(rec)
    o.out.mkdir(parents=True,exist_ok=False)
    save(o.out/"rows.json",report)
    print("inspected",len(report),"rows across",len(groups),"TUs")


if __name__=="__main__":main()
