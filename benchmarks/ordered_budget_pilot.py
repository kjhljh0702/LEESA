"""Whole-package matched budget and scheduling controls; GT is used only to score results."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import tempfile

from debian_corpus import DB, corpus, group_units, isolated, save, snapshot
from debian_order_inventory import run
from ordered_audit import sha
from paired_alarm_review import check_coordinates


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ("base","ledger","out"): p.add_argument(n,type=Path)
    p.add_argument("--package",action="append",required=True)
    p.add_argument("--workers",type=int,default=6)
    o=p.parse_args();o.out.mkdir(parents=True,exist_ok=True)
    parent=json.loads((o.base/"summary.json").read_text())
    rows=json.loads((o.ledger/"alarms.json").read_text())
    key=lambda r:(r["package"],r["alarm"])
    gt={(g["package"],g["alarm_index"]):g for g in json.loads(DB.read_text())["records"]}
    if len(rows)!=405 or {key(r) for r in rows}!=gt.keys() or sha(DB)!=parent["gt_sha256"]:
        raise ValueError("incomplete ledger")
    for r in rows: check_coordinates(r,gt[key(r)])
    root,={Path(r["root"]) for r in rows if r["package"]=="tome"}
    pkgs=set(o.package)
    table={key(r):r for r in rows if r["package"] in pkgs}
    if {k[0] for k in table}!=pkgs: raise ValueError("unknown package")
    selected=[r for r in corpus(DB,root) if key(r) in table]
    groups,roots=group_units(selected,True)
    if {key(r) for group in groups.values() for r in group}!=table.keys():
        raise ValueError("cannot use endpoint TU for every row of this pilot")
    builds=json.loads((o.base/"builds.json").read_text())
    cfg=dict(parent["budget"],backend=parent["backend"],libc_models=parent["libc_models"],
             audit_intervals=parent["audit_intervals"],guard_intervals=parent["guard_intervals"])
    wide=dict(cfg,max_states=180000,max_depth=2400,timeout=240,deterministic_unroll=16,worker_memory_gib=6)
    variants={"standard":cfg,"wide":wide,"wide_order":dict(wide,ordered_retry=True)}
    with tempfile.TemporaryDirectory() as tmp,ThreadPoolExecutor(o.workers) as pool:
        script,hashes=snapshot(tmp,parent["backend"],True)
        tmp=Path(tmp)
        def compile_one(item):
            i,u=item;b=builds[str(u)]
            if not b["ok"]: raise ValueError("pilot requires original successful build")
            obj=tmp/f"unit{i}.bc"
            run(["clang-10" if u.suffix==".c" else "clang++-10",*b["flags"],"-O0","-Xclang",
                 "-disable-O0-optnone","-gline-tables-only","-emit-llvm","-c",u,"-o",obj],roots[u])
            return u,obj
        objects=dict(pool.map(compile_one,enumerate(sorted(roots))))
        receipts={str(u):sha(obj) for u,obj in objects.items()}
        meta=dict(compiler_outputs=receipts,workers=hashes,variants=variants,packages=sorted(pkgs),
                  ledger=sha(o.ledger/"alarms.json"),builds=sha(o.base/"builds.json"),gt=sha(DB))
        config=o.out/"settings.json"
        if config.exists() and json.loads(config.read_text())!=meta: raise ValueError("different pilot settings")
        save(config,meta)
        jobs=[(group,items,arm,conf) for group,items in groups.items() for arm,conf in variants.items()]
        def evaluate(job):
            group,items,arm,conf=job
            ident=hashlib.sha256(json.dumps(list(map(str,group))).encode()).hexdigest()[:20]
            dst=o.out/f"{arm}_{ident}.json"
            if dst.exists():
                res=json.loads(dst.read_text())
            else:
                req=dict(conf,stage="analyze",objects=[str(objects[u]) for u in group],
                         coordinates=[[r["source"],r["sink"]] for r in items],memory_gib=conf["worker_memory_gib"])
                res=isolated(req,script)
                res.update(ids=[list(key(r)) for r in items],units=list(map(str,group)))
                if res["ok"]: save(dst,res)
            if (not res["ok"] or res["ids"]!=[list(key(r)) for r in items] or len(res["rows"])!=len(items)):
                raise ValueError("incomplete module "+str(group)+" "+str(res.get("error",res.get("status"))))
            return arm,res
        results={a:{} for a in variants}; module_stats={a:Counter() for a in variants}
        for i,(arm,res) in enumerate(pool.map(evaluate,jobs),1):
            stats=res["stats"];m=module_stats[arm];m["groups"]+=1
            m["states"]+=stats["states"]+stats.get("retry_states",0)
            m["timeout_groups"]+=bool(stats["cuts"].get("timeout") or stats.get("retry_cuts",{}).get("timeout"))
            m["root_sets_narrowed"]+=0<stats.get("retry_ordered_roots",0)<stats.get("retry_candidate_roots",0)
            results[arm].update((tuple(k),r) for k,r in zip(res["ids"],res["rows"]))
            if i%12==0: print(i,"/",len(jobs),flush=True)
    report={};full=[]
    for arm,rr in results.items():
        if rr.keys()!=table.keys(): raise ValueError("whole package ledger not covered")
        c=Counter()
        for k,r in rr.items():
            tag="true" if table[k]["label"] else "false"
            c[tag+"_total"]+=1;c[tag+"_exact"]+=r["status"]=="exact_flow"
            c[tag+"_ordered"]+="ordered_locations" in (r.get("observed_prefix") or [])
            for ref,prev in (("legacy",table[k]),("standard",results["standard"][k]),("wide",results["wide"][k])):
                old,new=prev["status"]=="exact_flow",r["status"]=="exact_flow"
                if old!=new:c[ref+"_"+tag+("_gain" if new else "_loss")]+=1
        report[arm]=dict(counts=c,modules=module_stats[arm])
    for k,r in sorted(table.items()):
        full.append(dict(package=k[0],alarm=k[1],label=r["label"],legacy=r["status"],
                         runs={a:rr[k] for a,rr in results.items()}))
    save(o.out/"alarms.json",full);save(o.out/"summary.json",report);print(json.dumps(report,indent=2))


if __name__=="__main__": main()
