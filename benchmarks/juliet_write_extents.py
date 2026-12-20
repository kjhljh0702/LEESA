"""Compile both sides of selected native narrow-character CWE121/122 write families."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path

from compiler_extent_review import diagnose
from juliet_suite import ROOT, inventory
from write_extent_audit import TOOL, inspect, sha


def run(case, suite):
    name,cwe,files,flaws=case
    row={"case":name,"cwe":cwe}
    if None in files:
        return dict(row,status="missing_source")
    to_check=[f for f in files if Path(f).suffix in (".c",".cpp")]
    annotated={(str((Path(f)).resolve()),n) for file,n,_ in flaws for f in files if Path(f).name==file}
    for role,omit in (("bad","-DOMITGOOD"),("good","-DOMITBAD")):
        flags=["-DINCLUDEMAIN",omit,"-I"+str(suite/"testcasesupport")]
        states=Counter()
        strict=set()
        contextual=set()
        control=set()
        warnings=set()
        failures=[]
        for f in to_check:
            a=inspect((f,flags,str(suite)),compare=True)
            g=diagnose(Path(f),flags,suite)
            if "error" in a or g["status"]!="compiled":
                failures.append({"file":f,"clang":a.get("error"),"gcc":g["status"]})
            sites=a.get("sites",[])
            def coordinates(policy):
                return Counter((s["file"],s["line"],s["column"],s["api"]) for s in sites if s["policy"]==policy)
            if coordinates("call_local")!=coordinates("cfg_prefix"):
                raise ValueError("control and treatment did not visit the same calls")
            for s in sites:
                if s["file"] in files:
                    if s["policy"]=="call_local":
                        if s["status"]=="exceeds_capacity": control.add((s["file"],s["line"]))
                        continue
                    states[s["status"]]+=1
                    if s["status"]=="exceeds_capacity":
                        strict.add((s["file"],s["line"]))
                    if s.get("under_direct_call",{}).get("exceeds_capacity",0):
                        contextual.add((s["file"],s["line"]))
            warnings.update((f,n) for f,n,_ in g.get("warnings",[]) if f in files)
        row[role]=dict(complete=bool(to_check) and not failures,failures=failures,
                       caller_warning=bool(contextual),caller_at_annotation=bool(contextual & annotated),
                       control=bool(control),control_at_annotation=bool(control & annotated),
                       statuses=states,strict=bool(strict),compiler_warning=bool(warnings),
                       strict_at_annotation=bool(strict & annotated),
                       compiler_warning_at_annotation=bool(warnings & annotated))
    row["status"]="paired" if all(row[r]["complete"] for r in ("bad","good")) else "incomplete"
    return row


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    p.add_argument("--suite",type=Path,default=ROOT.parent/"JulietDB/C")
    p.add_argument("--api",action="append",choices=("snprintf","memmove","memcpy"),
                   help="manifest filename family; repeat for multiple families (default: snprintf)")
    opts=p.parse_args()
    suite=opts.suite.resolve()
    cases,hashes=inventory(suite)
    families=sorted(set(opts.api or ["snprintf"]))
    def family(name):
        return next((f for f in families if "_"+f+"_" in name),None)
    cohort=[c for c in cases if c[1] in (121,122) and "_char_" in c[0] and family(c[0])]
    if not cohort: raise ValueError("empty manifest cohort")
    with ThreadPoolExecutor(6) as pool:
        results=list(pool.map(lambda c:run(c,suite),cohort))
    paired=[r for r in results if r["status"]=="paired"]
    summary=dict(inputs=hashes,checker_sha256=sha(TOOL),total=len(cohort),paired=len(paired),
                 scope="CWE121/122 narrow char, good warnings counted anywhere in case sources",
                 by_family={f:dict(paired=sum(family(r["case"])==f for r in paired),
                                   control_bad=sum(family(r["case"])==f and r["bad"]["control_at_annotation"] for r in paired),
                                   control_good=sum(family(r["case"])==f and r["good"]["control"] for r in paired),
                                   bad_at_annotation=sum(family(r["case"])==f and r["bad"]["strict_at_annotation"] for r in paired),
                                   additional_with_caller=sum(family(r["case"])==f and r["bad"]["caller_at_annotation"] and not r["bad"]["strict_at_annotation"] for r in paired),
                                   good_with_caller=sum(family(r["case"])==f and (r["good"]["caller_warning"] or r["good"]["strict"]) for r in paired),
                                   good_warning=sum(family(r["case"])==f and r["good"]["strict"] for r in paired))
                            for f in families},
                 bad_strict_at_annotation=sum(r["bad"]["strict_at_annotation"] for r in paired),
                 bad_including_caller=sum(r["bad"]["strict_at_annotation"] or r["bad"]["caller_at_annotation"] for r in paired),
                 good_including_caller=sum(r["good"]["strict"] or r["good"]["caller_warning"] for r in paired),
                 control_bad_at_annotation=sum(r["bad"]["control_at_annotation"] for r in paired),
                 control_good_warning=sum(r["good"]["control"] for r in paired),
                 bad_gcc_at_annotation=sum(r["bad"]["compiler_warning_at_annotation"] for r in paired),
                 good_strict=sum(r["good"]["strict"] for r in paired),
                 good_gcc=sum(r["good"]["compiler_warning"] for r in paired))
    opts.output.mkdir(parents=True,exist_ok=False)
    for name,result in (("cases",results),("summary",summary)):
        (opts.output/(name+".json")).write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(summary,indent=2))


if __name__=="__main__":
    main()
