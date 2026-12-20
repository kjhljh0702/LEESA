"""Retry unassigned headers or a failed compilation using a configured TU and depfile."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import shlex
import shutil
import tempfile

from compare_recovery import read_run, tally
from debian_corpus import DB, isolated, save, snapshot
from paired_alarm_review import check_coordinates


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def dependencies(depfile, cwd, obj):
    # This reader accepts a single clang -MD target plus optional -MP stubs.
    rules = depfile.read_text().replace("\\\n", " ").splitlines()
    target, sep, body = rules[0].partition(":")
    targets = shlex.split(target)
    if not sep or len(targets) != 1 or (cwd / targets[0]).resolve() != obj:
        raise ValueError("dependency rule does not name the supplied object")
    return {(cwd / s).resolve(strict=True) for s in shlex.split(body)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("baseline", "cwd", "object", "depfile", "output"):
        p.add_argument(name, type=Path)
    p.add_argument("--package", required=True)
    p.add_argument("--previous-status", choices=("no_direct_including_unit","compile_error"),
                   default="no_direct_including_unit")
    p.add_argument("--parent-profile",type=Path,help="original run for a legacy replay without frozen-profile fields")
    p.add_argument("--gt", type=Path, default=DB)
    o = p.parse_args()
    obj = o.object.resolve(strict=True)
    deps = dependencies(o.depfile, o.cwd.resolve(strict=True), obj)
    baseline = json.loads((o.baseline / "summary.json").read_text())
    config=baseline
    if o.parent_profile:
        config=json.loads((o.parent_profile/"summary.json").read_text())
        if (baseline.get("original_ledger_sha256") != sha(o.parent_profile/"alarms.json")
            or any(config[k]!=baseline[k] for k in ("gt_sha256","budget","backend"))):
            raise ValueError("frozen parent does not match replay ledger")
    rows = read_run(o.baseline)
    gt = {(g["package"], g["alarm_index"]): g for g in json.loads(o.gt.read_text())["records"]}
    if len(rows) != 405 or rows.keys() != gt.keys() or sha(o.gt) != baseline["gt_sha256"]:
        raise ValueError("expected a complete matching Debian 405 run")
    for k,r in rows.items():
        check_coordinates(r, gt[k])
    candidates = [r for (pkg,_),r in rows.items() if pkg == o.package and
                  r["status"] == o.previous_status and not r.get("analysis_ran")]
    covered = [r for r in candidates if all(Path(r[k][0]) in deps for k in ("source","sink"))]
    if not covered:
        raise ValueError("no previously unsearched coordinate pair covered by the compiler receipt")
    receipt = {"compiler_object":sha(obj), "dependency_file":sha(o.depfile),
               "dependencies":{str(s):sha(s) for s in sorted(deps)}}
    budget = baseline["budget"]
    with tempfile.TemporaryDirectory() as tmp:
        script, hashes = snapshot(tmp, baseline["backend"])
        if hashes != config["worker_files_sha256"]:
            raise ValueError("replay requires the same frozen analyzer as the baseline")
        with obj.open("rb") as f:
            if f.read(4) != b"BC\xc0\xde":
                raise ValueError("expected raw LLVM bitcode, not a native object")
        bitcode = Path(tmp)/"configured.bc"
        shutil.copyfile(obj,bitcode)
        if sha(bitcode)!=receipt["compiler_object"]:
            raise ValueError("bitcode no longer matches receipt")
        result = isolated(dict(budget, stage="analyze", objects=[str(bitcode)],
                          coordinates=[[r["source"],r["sink"]] for r in covered],
                          memory_gib=budget["worker_memory_gib"], backend=baseline["backend"],
                          libc_models=config["libc_models"], guard_intervals=config["guard_intervals"],
                          audit_intervals=config["audit_intervals"]), script)
    if not result["ok"] or len(result["rows"]) != len(covered):
        raise ValueError("configured worker did not complete: "+str(result.get("error",result.get("status"))))
    if sha(obj)!=receipt["compiler_object"] or sha(o.depfile)!=receipt["dependency_file"]:
        raise ValueError("compiler inputs changed during replay")
    for r,observation in zip(covered,result["rows"]):
        r.update(observation,analysis_ran=result["stats"]["ran"],configured_replay_previous_status=o.previous_status)
        if o.previous_status=="no_direct_including_unit": r["configured_header_replay"]=True
    o.output.mkdir(parents=True,exist_ok=False)
    save(o.output/"alarms.json",list(rows.values()))
    save(o.output/"build_receipt.json",receipt)
    save(o.output/"summary.json", dict(scope="frozen 405-row run plus configured dependency-verified TU replay",
         gt_sha256=baseline["gt_sha256"],original_ledger_sha256=sha(o.baseline/"alarms.json"),
         previous_status=o.previous_status,**{k:config[k] for k in ("worker_files_sha256","libc_models","guard_intervals","audit_intervals")},
         backend=baseline["backend"],budget=budget,package=o.package,applicable=len(candidates),
         replayed=len(covered), stats=result["stats"], overall=tally(rows.values()),
         replay_status=Counter(r["status"] for r in covered)))
    print(tally(rows.values()))


if __name__ == "__main__":
    main()
