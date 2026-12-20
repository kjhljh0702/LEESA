"""Compare two compiler configurations on an entire single-TU package in the 405 ledger."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import tempfile

from compare_recovery import tally
from configured_header_replay import dependencies, sha
from debian_corpus import DB, isolated, save, snapshot
from paired_alarm_review import check_coordinates


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ("ledger","profile","out","config_include","config_header"):
        p.add_argument(arg,type=Path)
    p.add_argument("--package",required=True)
    o=p.parse_args()
    rows=json.loads((o.ledger/"alarms.json").read_text())
    gt={(r["package"],r["alarm_index"]):r for r in json.loads(DB.read_text())["records"]}
    keys={(r["package"],r["alarm"]) for r in rows}
    if len(rows)!=405 or keys!=gt.keys() or len(keys)!=len(rows): raise ValueError("expected full GT ledger")
    for r in rows: check_coordinates(r,gt[r["package"],r["alarm"]])
    pack=[r for r in rows if r["package"]==o.package]
    src,={Path(r[k][0]) for r in pack for k in ("source","sink")}
    root,={r["root"] for r in pack}
    base=json.loads((o.profile/"summary.json").read_text())
    receipt=json.loads((o.profile/"builds.json").read_text())[str(src)]
    if not receipt["ok"] or base["gt_sha256"]!=sha(DB): raise ValueError("wrong source profile")
    before=tally(rows)
    config=o.config_header.resolve(strict=True)
    arms={}
    with tempfile.TemporaryDirectory() as d:
        d=Path(d);script,worker_hashes=snapshot(d,base["backend"])
        for name,extra in (("standard",[]),("configured",["-DHAVE_CONFIG_H=1","-I"+str(o.config_include.resolve(strict=True))])):
            obj=d/(name+".bc");dep=d/(name+".d")
            flags=[*receipt["flags"],*extra,"-O0","-Xclang","-disable-O0-optnone","-gline-tables-only"]
            cc="clang-10" if src.suffix==".c" else "clang++-10"
            subprocess.run([cc,*flags,"-MD","-MF",dep,"-emit-llvm","-c",src,"-o",obj],cwd=root,check=True)
            deps=dependencies(dep,Path(root),obj)
            if src not in deps or (config in deps)!=(name=="configured"):
                raise ValueError("configured header not distinguished by actual TU dependencies")
            cfg=base["budget"]
            result=isolated(dict(cfg,stage="analyze",objects=[str(obj)],coordinates=[
                [r["source"],r["sink"]] for r in pack],memory_gib=cfg["worker_memory_gib"],
                **{k:base[k] for k in ("backend","libc_models","guard_intervals","audit_intervals")}),script)
            if not result["ok"] or len(result["rows"])!=len(pack): raise ValueError(str(result)[:300])
            arms[name]=dict(compiler=cc,flags=flags,module_sha256=sha(obj),included_config=config in deps,
                            stats=result["stats"],rows=result["rows"])
    for i,r in enumerate(pack):
        control=arms["standard"];current=arms["configured"]
        if (any(r[k]!=control["rows"][i][k] for k in ("source_ir","sink_ir","status"))
                or r["analysis_ran"]!=control["stats"]["ran"]):
            raise ValueError("clean control did not reproduce parent")
        r.update(current["rows"][i],analysis_ran=current["stats"]["ran"],configured_package_tu=o.package)
    o.out.mkdir(parents=True,exist_ok=False)
    save(o.out/"alarms.json",rows)
    save(o.out/"comparison.json",dict(arms=arms,ids=[r["alarm"] for r in pack],worker_hashes=worker_hashes,
        config_sha256=sha(config),tu_sha256=sha(src),parent_ledger_sha256=sha(o.ledger/"alarms.json"),
        gt_sha256=sha(DB),profile_sha256=sha(o.profile/"summary.json")))
    after=tally(rows)
    summary=dict(before=before,after=after,scope="complete package TU replaced; other 405 ledger rows unchanged",
                 remaining_without_search=Counter(r["status"] for r in rows if not r["analysis_ran"]))
    save(o.out/"summary.json",summary);print(json.dumps(summary,indent=2))


if __name__=="__main__": main()
