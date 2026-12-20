"""Keep compiler-reported bare returns separate from flows and from standard-mode acceptance."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
import json
from pathlib import Path
import re
import subprocess

from juliet_suite import ROOT,analyze,digest,inventory,windows_flags
from juliet_paired_review import observations


MESSAGE=re.compile(r"^(.*?):(\d+):\d+: (?:warning|error): non-void function .* should return a value \[-Wreturn-type\]$")


def check(task):
    case,suite,platform,flags,retry,budget=task
    name,cwe,files,flaws=case
    row=dict(id=name,platform=platform,cwe=cwe)
    for role,exclude in (("bad","OMITGOOD"),("good","OMITBAD")):
        warnings=set()
        for file in files:
            if not file or Path(file).suffix not in (".c",".cpp"): continue
            cc="clang-10" if file.endswith(".c") else "clang++-10"
            args=[cc,*flags,"-DINCLUDEMAIN","-D"+exclude,"-I"+str(suite/"testcasesupport"),
                  "-fno-color-diagnostics","-fsyntax-only",file]
            proc=subprocess.run(args,capture_output=True,text=True,timeout=45)
            if proc.returncode!=0:
                errors=[s for s in proc.stderr.splitlines() if "error:" in s]
                if not errors or any(not MESSAGE.match(s) for s in errors):
                    raise ValueError("unexpected compiler rejection: "+name+" "+proc.stderr[-500:])
            for line in proc.stderr.splitlines():
                m=MESSAGE.match(line)
                if m and str(Path(m[1]).resolve()) in files:
                    warnings.add((Path(m[1]).name,int(m[2]),758))
        row[role+"_sites"]=sorted(warnings)
    row["bad_at_annotation"]=bool(set(row["bad_sites"]) & set(map(tuple,flaws)))
    if retry:
        row["ir_retry"]=analyze((case,suite,"native",budget,[*flags,"-Wno-error=return-type"]))
        if row["ir_retry"]["status"]!="evaluated": raise ValueError("no paired IR: "+str(row))
    return row


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("parent","win64","win32","out"):p.add_argument(k,type=Path)
    p.add_argument("--suite",type=Path,default=ROOT.parent/"JulietDB/C")
    p.add_argument("--workers",type=int,default=6)
    o=p.parse_args();out=o.out;out.mkdir(parents=True,exist_ok=False)
    cases,meta=inventory(o.suite)
    with (o.parent/"cases.tsv").open() as f: ledger=list(csv.DictReader(f,delimiter="\t"))
    ref={r["case_id"]:r for r in ledger}
    if (len(ref)!=len(ledger) or ref.keys()!={c[0] for c in cases} or
        meta["manifest"]!=json.loads((o.parent/"summary.json").read_text())["manifest_sha256"]):
        raise ValueError("incompatible corpus")
    dirs={p:out/p for p in ("windows-gnu-x86_64","windows-gnu-i686")}
    for d in dirs.values():d.mkdir()
    flags={"native":[]}
    for name,sdk in (("windows-gnu-x86_64",o.win64),("windows-gnu-i686",o.win32)):
        flags[name]=windows_flags(sdk,dirs[name],name.split("-")[-1])
    wanted={k for k,r in ref.items() if r["status"]=="build_error"}
    work=[]
    for c in cases:
        if c[1]!=758:continue
        r=ref[c[0]];platform=r["target_platform"]
        if r["status"] not in ("evaluated","build_error") or None in c[2]: raise ValueError("unexpected incomplete input")
        work.append((c,o.suite.resolve(),platform,flags[platform],c[0] in wanted,10000))
    with ProcessPoolExecutor(o.workers) as pool: checks=list(pool.map(check,work,chunksize=4))
    got={r["id"]:r for r in checks if "ir_retry" in r}
    if got.keys()!=wanted: raise ValueError("not all residual build failures covered")
    with (out/"cases.tsv").open("x",newline="") as f:
        w=csv.DictWriter(f,fieldnames=[*ledger[0],"compile_mode","bad_bare_return_at_annotation","good_bare_return_warning"],delimiter="\t")
        w.writeheader()
        results={r["id"]:r for r in checks}
        for row in ledger:
            k=row["case_id"];row["compile_mode"]="original"
            if k in got:
                row.update(status="evaluated",compile_mode="return_diagnostic_downgraded")
                obs=observations(got[k]["ir_retry"])
                for col,key in (("paired_bad_flow_at_line","bad_flow_at_line"),("paired_bad_typed_arithmetic","typed_arithmetic"),
                                ("paired_bad_typed_lifetime","typed_lifetime")):row[col]=int(key in obs)
            if k in results:
                r=results[k];row.update(bad_bare_return_at_annotation=int(r["bad_at_annotation"]),
                                        good_bare_return_warning=int(bool(r["good_sites"])))
            w.writerow(row)
    report=dict(inputs=meta,previous_ledger=digest(o.parent/"cases.tsv"),checked_cwe758=len(checks),
                bad_exact=sum(r["bad_at_annotation"] for r in checks),good_warn=sum(bool(r["good_sites"]) for r in checks),
                ir_repaired=len(got),full_ledger=Counter(r["status"] for r in ledger),
                tool=subprocess.check_output(["clang-10","--version"],text=True).splitlines()[0])
    (out/"checks.json").write_text(json.dumps(checks,indent=2)+"\n")
    (out/"summary.json").write_text(json.dumps(report,indent=2)+"\n")
    print(report)


if __name__=="__main__":main()
