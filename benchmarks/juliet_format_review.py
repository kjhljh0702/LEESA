"""Compare type-and-line results across two complete CWE-134 paired experiments."""
import argparse
from collections import Counter
import csv
import hashlib
import json
from pathlib import Path
import sqlite3


def read(path):
    with sqlite3.connect(path.resolve().as_uri()+"?mode=ro",uri=True) as db:
        meta=json.loads(db.execute("select settings from meta where id=1").fetchone()[0])
        cases={k:json.loads(s) for k,s in db.execute("select id,result from cases")}
    if not meta.get("format_checks") or any(r["cwe"]!=134 or r["id"]!=k for k,r in cases.items()):
        raise ValueError("not a typed format-only run")
    return meta,cases


def collect(native,windows,expected):
    meta,rows=read(native)
    wmeta,retries=read(windows)
    if set(rows)!=expected or set(retries)!={k for k,r in rows.items() if r["status"]=="build_error"}:
        raise ValueError("incomplete platform coverage or unexpected retry")
    if (wmeta["platform"]!="windows-gnu-x86_64" or
            any(meta.get(k)!=wmeta.get(k) for k in ("manifest","source_tree","max_states","artifacts","backend","format_checks","string_models"))):
        raise ValueError("platform retry has incompatible analyzer or inputs")
    for k,r in retries.items():
        if rows[k]["flaws"]!=r["flaws"]: raise ValueError("inconsistent annotation")
        rows[k]=r
    return meta,rows,set(retries)


def metrics(r):
    flaws=set(map(tuple,r["flaws"]))
    def has(role,e):
        sites=set(map(tuple,r[role]["format_"+e+"_sites"]))
        return int(bool(sites if role=="good" else sites&flaws))
    d={role+"_"+e:has(role,e) for role in ("bad","good") for e in ("cell","offset_unknown")}
    for role in ("bad","good"): d[role+"_either"]=d[role+"_cell"] | d[role+"_offset_unknown"]
    return d


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for key in ("manifest_ledger","before_native","before_windows","after_native","after_windows","output"):
        p.add_argument(key,type=Path)
    p.add_argument("--same-string-profile",action="store_true",
                   help="compare two distinct analyzer builds, both with string models enabled")
    o=p.parse_args()
    with o.manifest_ledger.open() as f:
        expected={r["case_id"] for r in csv.DictReader(f,delimiter="\t") if r["cwe"]=="134"}
    a,b=[collect(d/"cases.sqlite3",w/"cases.sqlite3",expected) for d,w in
         ((o.before_native,o.before_windows),(o.after_native,o.after_windows))]
    if (a[2]!=b[2] or any(a[0][k]!=b[0][k] for k in ("source_tree","manifest","max_states","backend")) or
            bool(a[0].get("string_models"))!=o.same_string_profile or not b[0].get("string_models") or
            (o.same_string_profile and a[0]["artifacts"]==b[0]["artifacts"])):
        raise ValueError("incompatible paired string-profile experiment")
    tally,changes=Counter(),Counter()
    ledger=[]
    for k in sorted(expected):
        old,new=a[1][k],b[1][k]
        if old["status"]!=new["status"] or old["flaws"]!=new["flaws"]: raise ValueError("unpaired case")
        record=dict(case=k,platform="win64" if k in b[2] else "native",status=new["status"])
        tally["manifest"]+=1
        if new["status"]=="evaluated":
            tally["paired"]+=1
            v0,v1=metrics(old),metrics(new)
            for name in v0:
                for phase,v in (("before_",v0),("after_",v1)):
                    record[phase+name]=v[name]
                    tally[phase+name]+=v[name]
                if v0[name]!=v1[name]: changes[name+("_gained" if v1[name] else "_lost")]+=1
        ledger.append(record)
    o.output.mkdir(parents=True,exist_ok=False)
    fields=list(dict.fromkeys(key for row in ledger for key in row))
    with (o.output/"cases.tsv").open("w",newline="") as f:
        w=csv.DictWriter(f,fieldnames=fields,delimiter="\t"); w.writeheader(); w.writerows(ledger)
    report=dict(totals=tally,paired_changes=changes,manifest_sha256=a[0]["manifest"],
                comparison="new_build_same_string_profile" if o.same_string_profile else "enable_string_models",
                inputs_sha256={d.name:hashlib.sha256((d/"cases.sqlite3").read_bytes()).hexdigest()
                               for d in (o.before_native,o.before_windows,o.after_native,o.after_windows)})
    (o.output/"summary.json").write_text(json.dumps(report,indent=2)+"\n")
    print(dict(tally),dict(changes))


if __name__=="__main__": main()
