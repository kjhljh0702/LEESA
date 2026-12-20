"""Run the Clang arithmetic checker on built endpoint TUs, then join GT for evaluation only."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess

ROOT=Path(__file__).resolve().parents[1]


def inspect(unit,flags):
    cmd=[str(ROOT/"build/size-bounds"),unit,*flags]
    try:
        p=subprocess.run(cmd,capture_output=True,timeout=70)
        if p.returncode:
            return dict(ok=False,error=p.stderr.decode(errors="replace")[-1200:])
        return dict(ok=True,sites=[json.loads(line) for line in p.stdout.splitlines()])
    except subprocess.TimeoutExpired: return dict(ok=False,error="timeout")


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("run",type=Path)
    ap.add_argument("output",type=Path)
    o=ap.parse_args()
    rows=json.loads((o.run/"alarms.json").read_text())
    mods=json.loads((o.run/"modules.json").read_text())
    builds=json.loads((o.run/"builds.json").read_text())
    # Infer membership from the runner's grouping, not by choosing any TU that happened
    # to include the file under a potentially different preprocessor configuration.
    from debian_corpus import group_units
    fresh=[{k:r[k] for k in ("package","alarm","root","source","sink")} for r in rows if r.get("analysis_ran")]
    groups,_=group_units(fresh,paired_headers=True)
    matched={tuple(m["units"]) for m in mods if m.get("ran")}
    by_id={}
    units=set()
    for paths,members in groups.items():
        group=tuple(str(p) for p in paths)
        if group not in matched: raise ValueError("inconsistent run grouping")
        units.update(group)
        for r in members: by_id[r["package"],r["alarm"]]=group
    us=sorted(units)
    with ThreadPoolExecutor(4) as pool:
        results=dict(zip(us,pool.map(lambda u:inspect(u,builds[u]["flags"]),us)))
    sites={}
    for u,result in results.items():
        loc=defaultdict(list)
        for site in result.get("sites",[]):
            loc[str(Path(site["file"]).resolve()),site["line"]].append(site)
        sites[u]=loc
    out=[]
    for r in rows:
        group=by_id.get((r["package"],r["alarm"]),())
        ok=bool(group) and all(results[u]["ok"] for u in group)
        found=[s for u in group for s in sites[u][tuple(r["sink"])]]
        # Never remove a flow. A bounded expression is a statement-local fact, not
        # evidence that values assigned earlier or the entire allocation are safe.
        evidence=("not_checked" if not ok else "no_allocation_at_line" if not found else
                  "bounded_local_size" if all(s["bounded_local_arithmetic"] for s in found)
                  else "not_proved")
        out.append(dict(package=r["package"],alarm=r["alarm"],gt=r["label"],flow=r["status"]=="exact_flow",
                        assessment=evidence,sites=found))
    o.output.mkdir(parents=True,exist_ok=False)
    def save(n,v): (o.output/(n+".json")).write_text(json.dumps(v,indent=2)+"\n")
    save("alarms",out)
    save("errors",{u:r["error"] for u,r in results.items() if not r["ok"]})
    summary=dict(input_sha256={f:hashlib.sha256((o.run/f).read_bytes()).hexdigest()
                               for f in ("alarms.json","modules.json","builds.json")},
                 translation_units=len(us),success=sum(r["ok"] for r in results.values()),
                 rows=len(out),by_gt_exact={str(k):dict(Counter(r["assessment"] for r in out if r["gt"]==k and r["flow"]))
                                            for k in (0,1)})
    save("summary",summary)
    print(json.dumps(summary,indent=2))


if __name__=="__main__": main()
