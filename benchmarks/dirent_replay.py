"""ABI profile A/B on the Debian 405 ledger. No target execution or cross-image joins."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import tempfile

from compare_recovery import tally
from debian_corpus import DB, ROOT, corpus, group_units, isolated, save, snapshot
from debian_order_inventory import run
from engine import FORMAT_ABI
from ordered_audit import sha
from paired_alarm_review import check_coordinates


def read(folder, name):
    return json.loads((folder/(name+".json")).read_text())


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("standard","headers","targets","audio","out"): p.add_argument(k,type=Path)
    p.add_argument("--workers",type=int,default=6)
    p.add_argument("--literal-control",type=Path,help="prior directory-input ledger: keep that rule on, compare immutable format handling")
    o=p.parse_args()
    parent=o.literal_control or o.audio
    rows=read(parent,"alarms")
    key=lambda r:(r["package"],r["alarm"])
    gt={(r["package"],r["alarm_index"]):r for r in json.loads(DB.read_text())["records"]}
    if len(rows)!=405 or {key(r) for r in rows}!=gt.keys(): raise ValueError("expected full corpus")
    for r in rows: check_coordinates(r,gt[key(r)])
    profile=read(o.standard,"summary")
    audio=read(o.audio,"comparison")
    if (sha(DB)!=profile["gt_sha256"] or sha(DB)!=audio["gt_sha256"] or
            sha(o.targets/"alarms.json")!=audio["parent_ledger_sha256"]):
        raise ValueError("mismatched receipts")
    if o.literal_control and read(parent,"summary")["input_ledger_sha256"]!=sha(o.audio/"alarms.json"):
        raise ValueError("different baseline for literal control")
    root,={Path(r["root"]) for r in rows if r["package"]=="tome"}
    groups,roots=group_units(corpus(DB,root),True)
    originals={key(r):group for group,items in groups.items() for r in items}
    builds=read(o.standard,"builds")
    packed_receipts=read(o.targets,"builds")
    h=read(o.headers,"build_receipt")
    dests=defaultdict(list);preserved=Counter();packed={};flags={}
    for r in rows:
        target=r.get("target_scope")
        if isinstance(target,list):
            if r["status"] not in ("absent_from_mlock_executable","separate_executables") or r["analysis_ran"]:
                raise ValueError("unexpected multi-image parent")
            preserved[r["status"]]+=1
            continue
        if target=="libplibssg":
            obj=(o.targets/"plibssg/module.bc").resolve();group=(obj,);packed[obj]=packed_receipts["plibssg"]["module_sha256"]
        elif r.get("configured_header_replay"):
            obj=ROOT/"build/gnuplot-headless/src/term.o";group=(obj,);packed[obj]=h["compiler_object"]
        elif r["package"]=="minidlna" and r.get("configured_replay_previous_status")=="compile_error":
            obj=ROOT/"build/minidlna-source-config/abi.bc";group=(obj,)
            packed[obj]=read(ROOT/"benchmarks/debian405_minidlna_abi","build_receipt")["compiler_object"]
        else:
            group=originals[key(r)]
            for u in group:
                if r.get("configured_package_tu"):
                    if len(group)!=1 or sha(u)!=audio["tu_sha256"]: raise ValueError("audio TU mismatch")
                    flags[u]=audio["arms"]["configured"]["flags"]
                else:
                    b=builds[str(u)]
                    if not b["ok"]: raise ValueError("unrecovered compile: "+str(u))
                    flags[u]=[*b["flags"],"-O0","-Xclang","-disable-O0-optnone","-gline-tables-only"]
        dests[group].append(r)
    before=tally(rows)
    cfg=dict(profile["budget"],**{k:profile[k] for k in ("backend","libc_models","audit_intervals","guard_intervals")})
    counters=Counter();records=[];control_diffs=[]
    with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(o.workers) as pool:
        d=Path(d);script,hashes=snapshot(d,cfg["backend"])
        def compile_one(pair):
            i,u=pair
            if u in packed:
                obj=u
                if sha(obj)!=packed[u]: raise ValueError("saved compiler object changed")
            else:
                obj=d/(str(i)+".bc")
                run(["clang-10" if u.suffix==".c" else "clang++-10",*flags[u],"-emit-llvm","-c",u,"-o",obj],roots[u])
            nm=subprocess.check_output(["llvm-nm-10","--undefined-only",obj],text=True)
            names={s.split()[-1] for s in nm.splitlines() if s.split()}
            return u,(obj,sorted(names & (set(FORMAT_ABI) if o.literal_control else {"readdir","readdir64"})))
        objects=dict(pool.map(compile_one,enumerate(sorted({u for group in dests for u in group}))))
        def compare(item):
            group,pack=item
            result=dict(units=list(map(str,group)),ids=[key(r) for r in pack],
                        symbols=sorted({s for u in group for s in objects[u][1]}))
            if result["symbols"]:
                for arm in (False,True):
                    req=dict(cfg,stage="analyze",objects=[str(objects[u][0]) for u in group],dirent_inputs=bool(o.literal_control) or arm,
                             immutable_formats=bool(o.literal_control) and arm,
                             memory_gib=cfg["worker_memory_gib"],coordinates=[[r["source"],r["sink"]] for r in pack])
                    a=isolated(req,script)
                    if not a.get("ok") or len(a["rows"])!=len(pack):
                        raise ValueError(f"incomplete worker for {group}: {a.get('error',a.get('status'))}")
                    result["enabled" if arm else "disabled"]=a
            return pack,result
        for pack,result in pool.map(compare,dests.items()):
            records.append(result)
            if not result["symbols"]:
                preserved["no_relevant_symbol"]+=len(pack);continue
            a,b=result["disabled"],result["enabled"]
            for i,r in enumerate(pack):
                control,treated=a["rows"][i],b["rows"][i]
                if (any(control[k]!=r[k] for k in ("status","source_ir","sink_ir","source_rule","sink_rule","source_visited","sink_visited"))
                        or a["stats"]["ran"]!=r["analysis_ran"]): control_diffs.append(key(r))
                for attr,old,new in (("exact",control["status"]=="exact_flow",treated["status"]=="exact_flow"),
                                     ("ran",a["stats"]["ran"],b["stats"]["ran"])):
                    if old!=new: counters[f"{attr}_{'gain' if new else 'loss'}_gt{r['label']}"]+=1
                r.update(treated,analysis_ran=b["stats"]["ran"])
        objhash={str(k):sha(v[0]) for k,v in objects.items()}
    o.out.mkdir(parents=True,exist_ok=False)
    save(o.out/"modules.json",records)
    if control_diffs: raise ValueError("control differs from parent ledger: "+str(control_diffs))
    after=tally(rows)
    rep=dict(before=before,after=after,paired_changes=counters,preserved=preserved,
             modules_screened=len(records),modules_replayed=sum(bool(r["symbols"]) for r in records),
             rows_replayed=sum(len(r["ids"]) for r in records if r["symbols"]),gt_sha256=sha(DB),
             input_ledger_sha256=sha(parent/"alarms.json"),worker_hashes=hashes,
             arm="immutable_formats" if o.literal_control else "dirent_inputs",
             residual=Counter(r["status"] for r in rows if not r["analysis_ran"]))
    save(o.out/"objects.json",objhash);save(o.out/"alarms.json",rows);save(o.out/"summary.json",rep)
    print(json.dumps({k:v for k,v in rep.items() if k!="worker_hashes"},indent=2))


if __name__=="__main__": main()
