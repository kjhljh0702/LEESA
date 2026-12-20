"""Replay physical source coordinates through preprocessing, lowering and SSA promotion."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import csv
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parents[1]
B=ROOT/"benchmarks"


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def load(path):
    return json.loads(path.read_bytes())


def key(r):
    return r["package"],r["alarm"]


def stage(entered, token, raw, promoted):
    if promoted: return "present_after_promotion"
    if raw: return "removed_by_promotion"
    if not entered: return "file_not_observed"
    if token: return "token_without_ir_location"
    return "no_expanded_token_at_line"


def replay(job):
    unit,cwd,flags=job
    def run(cmd):
        return subprocess.run(cmd,cwd=cwd,check=True,capture_output=True,timeout=90).stdout
    def normalize(file):
        return os.path.normpath(os.path.join(cwd,file))
    def index(obj):
        functions=json.loads(run([ROOT/"build/target-index","--instructions-only",obj]))
        def positions(k):
            return {(normalize(f),n) for fn in functions.values() for f,lines in fn[k].items() for n in lines}
        return positions("files"),positions("call_lines")
    try:
        tokens=json.loads(run([ROOT/"build/size-bounds","--token-lines",unit,*flags]))
        entered={normalize(f) for f in tokens}
        def token_positions(k):
            return {(normalize(f),n) for f,lines in tokens.items() for n in lines[k]}
        with tempfile.TemporaryDirectory() as tmp:
            raw,ssa=Path(tmp)/"raw.bc",Path(tmp)/"ssa.bc"
            cc="clang-10" if Path(unit).suffix==".c" else "clang++-10"
            run([cc,*flags,"-O0","-Xclang","-disable-O0-optnone","-gline-tables-only",
                 "-emit-llvm","-c",unit,"-o",raw])
            run(["opt-10","-mem2reg",raw,"-o",ssa])
            return entered,token_positions("expanded"),token_positions("non_delimiter"),index(raw),index(ssa)
    except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as e:
        return {"error":type(e).__name__,"tool":str(e.cmd[0]),"diagnostic":(e.stderr or b"")[-800:].decode(errors="replace")}


def audit(native,base,out):
    n=load(native/"alarms.json")
    cl=load(base/"alarms.json")
    ids={key(r):r for r in cl}
    if (len(n)!=405 or len(cl)!=405 or len(ids)!=405 or {key(r) for r in n}!=ids.keys()
        or load(base/"summary.json")["flow_ledger_sha256"]!=sha(native/"alarms.json")):
        raise ValueError("not the paired 405 ledger")
    builds=load(base/"builds.json")
    byfile={u["file"]:u for u in builds}
    if len(byfile)!=len(builds): raise ValueError("ambiguous TU")
    old=load(B/"debian405_format_strings/builds.json")
    with (base/"review/ledger.tsv").open() as f:
        tiers=list(csv.DictReader(f,delimiter="\t"))
    ranks={(r["package"],int(r["alarm"])):int(r["tier"]) for r in tiers}
    if len(tiers)!=405 or ranks.keys()!=ids.keys() or load(base/"review/summary.json")["run_sha256"]!=sha(native/"alarms.json"):
        raise ValueError("review cohort differs")
    source={key(r):r for r in load(base/"source/alarms.json")}
    if source.keys()!=ids.keys() or load(base/"source/summary.json")["input_ledger_sha256"]!=sha(native/"alarms.json"):
        raise ValueError("source cohort differs")
    rows,jobs,expected=[],defaultdict(list),{}
    for r in n:
        if r["status"]!="no_endpoint_ir": continue
        sinkunit=ids[key(r)]["unit"]
        row=dict(package=r["package"],alarm=r["alarm"],gt=r["label"],tier=ranks[key(r)])
        rows.append(row)
        for side in ("source","sink"):
            file,line=r[side]
            u=(byfile[sinkunit] if side=="sink" or file==r["sink"][0] else byfile.get(file))
            if u is None and Path(file).suffix not in (".c",".cc",".cpp",".cxx",".C"):
                u=byfile[sinkunit]  # Must actually enter the header; never assume inclusion.
            o=dict(file=file,line=line,native_ir=r[side+"_ir"],lexical=source[key(r)][side+"_location"])
            row[side]=o
            if u is not None:
                if u["error"]: raise ValueError("failed TU in compiler receipts")
                job=u["file"],u["cwd"],tuple(u["flags"])
                expected[job]=u["sha256"]
                o["receipt"]="sink_audit"
            elif old.get(file,{}).get("ok") and Path(file).suffix in (".c",".cc",".cpp",".cxx",".C"):
                job=file,r["root"],tuple(old[file]["flags"])
                o["receipt"]="earlier_build_flags"
            else:
                o["stage"]="no_tu_receipt"
                continue
            o["unit"]=job[0]
            jobs[job].append(o)
    hashes={j:sha(j[0]) for j in jobs}
    if any(hashes[j]!=h for j,h in expected.items()): raise ValueError("TU source changed")
    receipts=[]
    with ThreadPoolExecutor(3) as pool:
        for job,result in zip(jobs,pool.map(replay,jobs)):
            receipt=dict(unit=job[0],cwd=job[1],flags=job[2],sha256=hashes[job])
            receipts.append(receipt)
            if isinstance(result,dict):
                receipt.update(result)
                for o in jobs[job]: o["stage"]="replay_failed"
                continue
            entered,pp,non_delimiter,(raw,rawcalls),(promoted,promotedcalls)=result
            for o in jobs[job]:
                pos=o["file"],o["line"]
                o.update(entered=pos[0] in entered,expanded_token=pos in pp,non_delimiter_token=pos in non_delimiter,
                         before_mem2reg=pos in raw,after_mem2reg=pos in promoted,
                         call_before_mem2reg=pos in rawcalls,call_after_mem2reg=pos in promotedcalls)
                o["stage"]=stage(o["entered"],o["expanded_token"],o["before_mem2reg"],o["after_mem2reg"])
    def stats(subset):
        missing=[o for r in subset for o in (r["source"],r["sink"]) if not o["native_ir"]]
        known=[o for r in subset for o in (r["source"],r["sink"]) if o["native_ir"]]
        return dict(alarms=len(subset),missing_endpoints=len(missing),
                    distinct_missing_locations=len({(o["file"],o["line"]) for o in missing}),
                    stages=Counter(o["stage"] for o in missing),
                    token_without_ir_kinds=Counter("non_delimiter" if o["non_delimiter_token"] else "delimiters_only"
                        for o in missing if o["stage"]=="token_without_ir_location"),
                    controls_expected_present=len(known),controls_reproduced=sum(o.get("after_mem2reg",False) for o in known),
                    alarms_with_both_before=sum(all(r[k].get("before_mem2reg",False) for k in ("source","sink")) for r in subset),
                    recovered_locations_with_call=sum(o.get("call_before_mem2reg",False) for o in missing if o["stage"]=="removed_by_promotion"),
                    alarms_with_any_missing_raw_only=sum(any(not o["native_ir"] and o["stage"]=="removed_by_promotion"
                                                            for o in (r["source"],r["sink"])) for r in subset),
                    lexical_without_expanded_token=Counter(o["lexical"] for o in missing if o["stage"]=="no_expanded_token_at_line"))
    summary=dict(all=stats(rows),true_below_review=stats([r for r in rows if r["gt"] and r["tier"]==0]),
                 units=len(jobs),failed=sum("error" in r for r in receipts),native_ledger_sha256=sha(native/"alarms.json"),
                 results="Unit-local exact line coordinates, no new flow or vulnerability verdict.")
    out.mkdir(parents=True,exist_ok=False)
    for name,value in (("summary",summary),("alarms",rows),("builds",receipts)):
        (out/(name+".json")).write_text(json.dumps(value,indent=2)+"\n")
    print(json.dumps(summary,indent=2))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for k in ("native","base","output"): parser.add_argument(k,type=Path)
    a=parser.parse_args()
    audit(a.native,a.base,a.output)
