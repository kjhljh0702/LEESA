"""Apply a label-blind, compile-only size check, then evaluate against all 405 rows."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import csv
import hashlib
import json
from pathlib import Path
import shutil
import tempfile

from allocation_width import TOOL, inspect, run

B = Path(__file__).resolve().parent


def read(path):
    return json.loads(path.read_bytes())


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def auc(rows,key):
    # Count positive/negative orderings using tied score buckets.
    by_score={}
    for r in rows:
        by_score.setdefault(r[key],Counter())[r["gt"]]+=1
    lower_neg=wins2=total_pos=0
    for _, counts in sorted(by_score.items()):
        p,n=counts[1],counts[0]
        wins2+=p*(2*lower_neg+n)
        lower_neg+=n
        total_pos+=p
    return wins2/(2*lower_neg*total_pos)


@contextmanager
def prepared_component(root):
    # The distribution builds c-client from a generated osdep.c, not tcp_unix.c
    # on its own. This portable source-component control is NOT the mlock target.
    with tempfile.TemporaryDirectory(prefix="leesa-c-client-") as tmp:
        copy = Path(tmp)/"srcpkg"
        shutil.copytree(root, copy, symlinks=True)
        run(["make", "an"], copy)
        cwd = copy/"c-client"
        run(["make", "once", "OS=lnx", "SIGTYPE=psx", "CRXTYPE=nfs", "IP=6",
             "PASSWDTYPE=nul", "SSLTYPE=none", "MAILSPOOL=/var/mail"], cwd)
        flags = (cwd/"CFLAGS").read_text().split() + (cwd/"OSCFLAGS").read_text().split()
        flags += ["-D_REENTRANT", "-DDISABLE_POP_PROXY"]
        yield copy, cwd, flags


def component(root, coordinates):
    with prepared_component(root) as (copy, cwd, flags):
        report = inspect("osdep.c", flags, cwd, index=True)
        def original(p):
            return str(root / Path(p).relative_to(copy))
        found = {(original(p), n) for p, ns in report["lines"].items()
                 if copy in Path(p).parents for n in ns}
        for p, n in coordinates:
            if sha(Path(p)) != sha(copy/Path(p).relative_to(root)) or (p,n) not in found:
                raise ValueError("source-component coordinate not verified")
        sites = []
        for s in report["sites"]:
            if any(copy not in Path(s[k][0]).parents for k in ("sink","arithmetic")):
                continue
            for k in ("sink","arithmetic"):
                s[k][0] = original(s[k][0])
            sites.append(s)
        return sites, dict(profile="Linux c-client osdep, IPv6, no TLS/PAM; not the mlock binary",
                           generated_unit_sha256=sha(cwd/"osdep.c"), flags=flags,
                           verified_distinct_ir_locations=len(coordinates))


def audit(out, workers):
    old = B/"debian405_direct_operand_coverage"
    parent = B/"debian405_caller_extents"
    builds, ledger = read(parent/"builds.json"), read(parent/"alarms.json")
    prior = read(old/"rows.json")
    key = lambda r: (r["package"],r["alarm"])
    by_id = {key(r):r for r in ledger}
    if (len(by_id)!=len(ledger) or len(prior)!=405 or len(set(map(key,prior)))!=405
            or by_id.keys()!=set(map(key,prior)) or
            sha(parent/"builds.json")!=read(B/"debian405_returned_bounds_live_ab/summary.json")["builds_sha256"]):
        raise ValueError("cohort/build receipts mismatch")
    binary = sha(TOOL)
    def one(b):
        f = b["file"]
        if b["error"] or sha(Path(f))!=b["sha256"]:
            raise ValueError("changed source: "+f)
        return f, inspect(f,b["flags"],b["cwd"])["sites"]
    with ThreadPoolExecutor(workers) as pool:
        sites = dict(pool.map(one, builds))
    if len(sites)!=len(builds) or sites.keys()!={r["unit"] for r in ledger if r.get("unit")}:
        raise ValueError("incomplete unit replay")
    missing = [r for r in prior if not by_id[key(r)].get("unit")]
    if not missing or any(r["package"]!="mlock" or r["native_status"]!="absent_from_mlock_executable" for r in missing):
        raise ValueError("unexpected source-only scope")
    coords = {tuple(r[k]) for r in missing for k in ("source","sink")}
    roots = {p for f,_ in coords for p in Path(f).parents if (p/"src/c-client").is_dir()}
    if len(roots)!=1: raise ValueError("ambiguous source root")
    alternate, receipt = component(roots.pop(),coords)
    rows=[]
    for r in prior:
        b=by_id[key(r)]
        if [b["file"],b["line"]]!=r["sink"] or b["gt"]!=r["gt"]: raise ValueError("changed GT")
        named=bool(b.get("unit"))
        same=[s for s in (sites[b["unit"]] if named else alternate) if s["sink"][:2]==r["sink"]]
        review=(named and r["native_status"]!="separate_executables" and any(s["range_may_exceed"] for s in same))
        previous=r["prior_tier"]==2 or r["match"]
        tier=2 if previous else r["prior_tier"]
        proposed=3 if previous else 2 if review else tier
        rows.append(dict(package=r["package"],alarm=r["alarm"],gt=r["gt"],
                         unit_scope="named_target_tu" if named else "alternative_source_component",
                         native_searched=r["native_searched"],native_status=r["native_status"],
                         native_exact=r["native_exact"],previous_review=previous,
                         previous_tier=tier,trial_tier=proposed,width_review=review,sites=same))
    def counts(part):
        return dict(rows=len(part),native_searched=sum(r["native_searched"] for r in part),
                    native_exact=sum(r["native_exact"] for r in part),
                    previously_reviewed=sum(r["previous_review"] for r in part),
                    width_signal=sum(r["width_review"] for r in part),
                    additional=sum(r["width_review"] and not r["previous_review"] for r in part),
                    additional_over_syntax=sum(r["width_review"] and not r["previous_tier"] for r in part),
                    covered_by_any_prior_signal=sum(bool(r["previous_tier"]) for r in part),
                    review_union=sum(r["previous_review"] or r["width_review"] for r in part))
    summary=dict(ids=len(rows),units=len(builds)+1,scopes=Counter(r["unit_scope"] for r in rows),
                 counts={gt:counts([r for r in rows if r["gt"]==gt]) for gt in (0,1)},
                 native_not_searched=Counter(r["native_status"] for r in rows if not r["native_searched"]),
                 prior_tier_auc=auc(rows,"previous_tier"),trial_tier_auc=auc(rows,"trial_tier"),
                 alternative=receipt,prior_sha256=sha(old/"rows.json"),checker_sha256=binary,
                 distinct_additional_sink_lines=len({tuple(s["sink"][:2]) for r in rows if r["width_review"] and not r["previous_review"]
                                                     for s in r["sites"] if s["range_may_exceed"]}))
    if sha(TOOL)!=binary: raise ValueError("changed checker")
    out.mkdir(parents=True,exist_ok=False)
    (out/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    (out/"rows.json").write_text(json.dumps(rows,indent=2)+"\n")
    with (out/"ledger.tsv").open("w") as f:
        writer=csv.DictWriter(f,fieldnames=[k for k in rows[0] if k!="sites"],delimiter="\t",extrasaction="ignore")
        writer.writeheader()
        writer.writerows(rows)
    print(json.dumps(summary,indent=2))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("out",type=Path)
    p.add_argument("--workers",type=int,default=4)
    args=p.parse_args()
    if args.out.exists() or args.workers<1: p.error("fresh output directory and positive worker count required")
    audit(args.out,args.workers)
