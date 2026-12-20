"""Score both sides on the same platform, not whichever build gives a hit."""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path

from juliet_format_review import metrics, read
from ordered_audit import sha


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("standard","before","after","out"): p.add_argument(k,type=Path)
    o=p.parse_args()
    with (o.standard/"cases.tsv").open() as f: parent=list(csv.DictReader(f,delimiter="\t"))
    old,prev=read(o.before/"cases.sqlite3");new,cur=read(o.after/"cases.sqlite3")
    token=old["case_token"]
    expected={r["case"] for r in parent if token in r["case"]}
    fields=("root","case_token","selected_cwes","manifest","source_tree","clang","backend","max_states",
            "platform","vfs_sha256","sdk_receipt","suite_io","format_checks","string_models")
    if (len(parent)!=2880 or len({r["case"] for r in parent})!=len(parent) or
        old["platform"]!="windows-gnu-x86_64" or any(old[k]!=new[k] for k in fields)
        or prev.keys()!=expected or cur.keys()!=expected or old["artifacts"]==new["artifacts"]):
        raise ValueError("not a paired Windows cohort")
    def flags(m):
        raw=list(m["platform_flags"])
        raw[raw.index("-ivfsoverlay")+1]=m["vfs_sha256"]
        return raw
    if flags(old)!=flags(new): raise ValueError("different target flags")
    if json.loads((o.standard/"summary.json").read_text())["manifest_sha256"]!=old["manifest"]:
        raise ValueError("different manifests")
    totals=Counter();win=Counter();changes=Counter();rows=[]
    for r in parent:
        ident=r["case"]
        if r["status"]!="evaluated": raise ValueError("incomplete pair")
        rec=dict(case=ident,policy=r["platform"],platform_changed=False)
        if ident in expected:
            a,b=prev[ident],cur[ident]
            if a["flaws"]!=b["flaws"] or (a["status"],b["status"])!=("evaluated","evaluated"):
                raise ValueError("changed annotation or incomplete Windows pair")
            rec.update(policy="win64-explicit",platform_changed=r["platform"]!="win64")
            for tag,run in (("before",a),("after",b)):
                for name,val in metrics(run).items():
                    rec[tag+"_"+name]=val
                    win[tag+"_"+name]+=val
        else:
            rec.update({k:int(v) for k,v in r.items() if k.startswith(("before_","after_"))})
        for k,v in rec.items():
            if k.startswith(("before_","after_")): totals[k]+=v
            if k.startswith("after_") and v!=rec["before_"+k[6:]]:
                changes[k[6:]+("_gain" if v else "_loss")]+=1
        rows.append(rec)
    o.out.mkdir(parents=True,exist_ok=False)
    with (o.out/"cases.tsv").open("w",newline="") as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]),delimiter="\t");w.writeheader();w.writerows(rows)
    summary=dict(cohort=len(rows),windows_cohort=len(expected),window_pairs=win,
        overall=totals,changes=changes,platform_switched=sum(r["platform_changed"] for r in rows),
        policy="all cases bearing the named Windows CRT token on win64 in both arms; same native-first policy for the remainder",
        token=token,inputs={d.name:sha(d/"cases.sqlite3") for d in (o.before,o.after)},base_sha256=sha(o.standard/"cases.tsv"))
    (o.out/"summary.json").write_text(json.dumps(summary,indent=2)+"\n");print(json.dumps(summary,indent=2))


if __name__=="__main__":main()
