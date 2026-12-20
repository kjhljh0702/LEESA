"""Single, lossless Juliet denominator across native and two fallback target ABIs."""
import argparse
from collections import Counter
import csv
import hashlib
import json
from pathlib import Path
import xml.etree.ElementTree as ET
from zipfile import ZipFile

from juliet_paired_review import observations, read
from juliet_suite import digest


def compose(native,x64,x86,singles,archive,out):
    m,rows,base=read(native)
    if len(rows)!=base["total"]["manifest"]: raise ValueError("incomplete native run")
    raw={k:(r,"native") for k,r in rows.items()}
    inputs={}; previous=native
    for platform,path in (("windows-gnu-x86_64",x64),("windows-gnu-i686",x86)):
        settings,retry,_=read(path)
        if (settings["platform"]!=platform or settings["baseline_sha256"]!=digest(previous/"cases.sqlite3")
                or settings["manifest"]!=m["manifest"] or settings["source_tree"]!=m["source_tree"]):
            raise ValueError("incompatible fallback")
        inputs[platform]=settings["baseline_sha256"]
        expected={k for k,(r,_) in raw.items() if r["status"]=="build_error"}
        if set(retry)!=expected: raise ValueError("not all build errors were retried exactly once")
        for k,r in retry.items():
            if any(r[f]!=rows[k][f] for f in ("cwe","flaws")): raise ValueError("label mismatch")
            raw[k]=(r,platform)
        previous=path
    wanted={k for k,(r,_) in raw.items() if r["status"]=="wrapper_unresolved"}
    with (singles/"cases.jsonl").open() as f:
        for line in f:
            r=json.loads(line);k=r["id"]
            if k not in wanted or r["platform"]!=raw[k][1] or r["entries"]!=raw[k][0]["entries"]:
                raise ValueError("unpaired driver mismatch")
            if any(r[field]!=rows[k][field] for field in ("cwe","flaws")): raise ValueError("single-side label mismatch")
            wanted.remove(k)
            raw[k]=(r,r["platform"])
    if wanted: raise ValueError("incomplete wrapper review")
    with ZipFile(archive) as z:
        manifest=z.read("C/manifest.xml")
        if hashlib.sha256(manifest).hexdigest()!=m["manifest"]: raise ValueError("release manifest differs")
        names={n.rsplit("/",1)[-1] for n in z.namelist() if n.startswith("C/testcases/")}
    missing={}
    for tc in ET.fromstring(manifest).findall("testcase"):
        files=[f.attrib["path"] for f in tc.findall("file")]
        k=files[0]
        if raw[k][0]["status"]=="missing_or_ambiguous_file":
            missing[k]=sorted(set(files)-names)
    out.mkdir(parents=True,exist_ok=False)
    totals=Counter(); platforms=Counter(); hits=Counter()
    with (out/"cases.tsv").open("x",newline="") as f:
        w=csv.writer(f,delimiter="\t")
        w.writerow(["case_id","cwe","target_platform","status","paired_bad_flow_at_line",
                    "paired_bad_typed_arithmetic","paired_bad_typed_lifetime","filenames_absent_from_release"])
        for k,(r,plat) in sorted(raw.items()):
            status=r["status"]
            totals[status]+=1
            flags=observations(r)
            if status=="evaluated":
                platforms[plat]+=1
                hits.update(flags)
            w.writerow([k,r["cwe"],plat,status,*[int(x in flags) if status=="evaluated" else ""
                        for x in ("bad_flow_at_line","typed_arithmetic","typed_lifetime")],";".join(missing.get(k,[]))])
    result=dict(total=len(raw),status=totals,paired_by_platform=platforms,paired_observations=hits,
                missing_cases_with_absent_release_member=sum(bool(v) for v in missing.values()),
                distinct_absent_filenames=len(set().union(*missing.values())),manifest_sha256=m["manifest"],
                baseline_hashes=inputs,last_retry_sha256=digest(x86/"cases.sqlite3"),
                singles_sha256=digest(singles/"cases.jsonl"))
    (out/"summary.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("native","x64","x86","singles","archive","out"): parser.add_argument(name,type=Path)
    compose(**vars(parser.parse_args()))
