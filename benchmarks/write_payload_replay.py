"""Screen every Debian ID, then replay literal string writes within the original sink TU."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import tempfile

from allocation_width_audit import auc, prepared_component
from debian_corpus import isolated, save, snapshot
from juliet_suite import ROOT, analyze, digest, inventory, windows_flags
from juliet_ir_forms import CWES, score

B=ROOT/"benchmarks"


def read(p):
    return json.loads(p.read_bytes())


def screen(source,flags,cwd,bc):
    cc="clang-10" if Path(source).suffix==".c" else "clang++-10"
    def run(args):
        return subprocess.run(args,cwd=cwd,check=True,capture_output=True,timeout=120).stdout
    run([cc,*flags,"-O0","-Xclang","-disable-O0-optnone","-gline-tables-only",
         "-emit-llvm","-c",source,"-o",bc])
    promoted=bc.with_suffix(".ssa")
    run(["opt-10","-mem2reg",bc,"-o",promoted])
    result=json.loads(run([ROOT/"build/ir-dump",promoted,"--write-string-sites"]))
    return {(str((Path(cwd)/s["directory"]/s["file"]).resolve()),s["line"]) for s in result}


def audit(out,workers,wide=False):
    key=lambda r:(r["package"],r["alarm"])
    base=B/"debian405_caller_extents"
    old=B/"debian405_unsigned_wrap_all"
    rows=read(base/"alarms.json")
    previous={key(r):r for r in read(old/"rows.json")}
    reference=B/"debian405_ncat_abi/alarms.json"
    native={key(r):r for r in read(reference)}
    builds={r["file"]:r for r in read(base/"builds.json")}
    cfg=read(B/"debian405_switch_pilot/summary.json")
    if wide:
        cfg["cfg"].update(max_states=2*cfg["cfg"]["max_states"],timeout=2*cfg["cfg"]["timeout"],worker_memory_gib=6)
    if (len(rows)!=405 or len(previous)!=405 or set(map(key,rows))!=native.keys() or
        previous.keys()!=native.keys() or digest(base/"builds.json")!=cfg["builds_sha256"] or
        digest(reference)!=cfg["ledger_sha256"]): raise ValueError("mismatched cohort or build receipts")
    groups=defaultdict(list)
    for r in rows:
        f=native[key(r)]
        if r["gt"]!=f["label"] or [r["file"],r["line"]]!=f["sink"] or previous[key(r)]["gt"]!=r["gt"]:
            raise ValueError("GT alignment changed")
        groups[r.get("unit")].append(r)
    missing=groups.pop(None)
    if len(missing)!=3 or groups.keys()!=builds.keys(): raise ValueError("unexpected build scope")
    def record(r,sites,scope):
        f=native[key(r)]
        return dict(package=r["package"],alarm=r["alarm"],gt=r["gt"],qualifier=r["qualifier"],
                    prior_stage=previous[key(r)]["stage"],unit_scope=scope,
                    eligible_sink=tuple(f["sink"]) in sites)
    with tempfile.TemporaryDirectory() as tmp,ThreadPoolExecutor(workers) as pool:
        tmp=Path(tmp)
        script,hashes=snapshot(tmp,"native")
        def unit(job):
            i,(name,b)=job
            if b["error"] or digest(Path(name))!=b["sha256"]: raise ValueError("changed unit")
            bc=tmp/(str(i)+".bc")
            sites=screen(name,b["flags"],b["cwd"],bc)
            rs=groups[name]
            report=[record(r,sites,"named_target_tu") for r in rs]
            subset=[(r,p) for r,p in zip(rs,report) if p["eligible_sink"] and native[key(r)]["analysis_ran"]]
            receipt=dict(file=name,source_sha256=b["sha256"],bitcode_sha256=digest(bc))
            if subset:
                request=dict(cfg["cfg"],stage="analyze",objects=[str(bc)],memory_gib=cfg["cfg"]["worker_memory_gib"],
                             coordinates=[[native[key(r)]["source"],native[key(r)]["sink"]] for r,p in subset])
                # The observation is read-only. Count ordinary flow and payload
                # in the same state tree, without unioning them across retries.
                ans=isolated(dict(request,write_payload_checks=True),script)
                if not ans["ok"] or len(ans["rows"])!=len(subset): raise ValueError("worker failed: "+name)
                receipt["stats"]=ans["stats"]
                for (_,p),a in zip(subset,ans["rows"]):
                    p.update(sink_tu_search=ans["stats"]["ran"],source_ir=a["source_ir"],
                             ordinary_exact=a["status"]=="exact_flow",status=a["status"],
                             observations=a["observed_prefix"] or [])
            return report,receipt
        ledger,receipts=[],[]
        for part,rec in pool.map(unit,enumerate(sorted(builds.items()))):
            ledger.extend(part)
            receipts.append(rec)
        coords={tuple(native[key(r)][k]) for r in missing for k in ("source","sink")}
        roots={p for f,_ in coords for p in Path(f).parents if (p/"src/c-client").is_dir()}
        if len(roots)!=1: raise ValueError("ambiguous component root")
        root=roots.pop()
        prior=read(B/"debian405_allocation_width/summary.json")["alternative"]
        with prepared_component(root) as (copy,cwd,flags):
            if (digest(cwd/"osdep.c")!=prior["generated_unit_sha256"] or flags!=prior["flags"] or
                any(digest(Path(f))!=digest(copy/Path(f).relative_to(root)) for f,_ in coords)):
                raise ValueError("component receipt changed")
            sites=screen(str(cwd/"osdep.c"),flags,cwd,tmp/"component.bc")
            sites={(str(root/Path(f).relative_to(copy)),n) for f,n in sites if Path(f).is_relative_to(copy)}
            ledger.extend(record(r,sites,"alternative_source_component") for r in missing)
    def counts(group):
        flags=("ordered_active_endpoints","payload_argument_visited","payload_cell_resolved",
               "payload_cell_has_source","payload_cell_matches_source")
        return dict(ids=len(group),eligible=sum(r["eligible_sink"] for r in group),
                    searched=sum(r.get("sink_tu_search",False) for r in group),
                    ordinary_exact=sum(r.get("ordinary_exact",False) for r in group),
                    new_vs_full_native=sum("payload_cell_matches_source" in r.get("observations",[]) and
                                           r["prior_stage"]!="exact_flow" for r in group),
                    **{k:sum(k in r.get("observations",[]) for r in group) for k in flags})
    if len(ledger)!=405 or set(map(key,ledger))!=previous.keys(): raise ValueError("incomplete report")
    stats=[r["stats"] for r in receipts if "stats" in r]
    summary=dict(checked=len(ledger),scopes=Counter(r["unit_scope"] for r in ledger),target_units=len(receipts),
                 searched_units=len(stats),timeouts=sum(bool(s["cuts"].get("timeout") or
                 s.get("retry_cuts",{}).get("timeout")) for s in stats),
                 full_by_gt={gt:counts([r for r in ledger if r["gt"]==gt]) for gt in (0,1)},
                 prior_ordered_no_match={gt:counts([r for r in ledger if r["gt"]==gt and
                                         r["prior_stage"]=="ordered_active_no_value_match"]) for gt in (0,1)},
                 cfg=cfg["cfg"],reference_sha256=digest(reference),worker_hashes=hashes)
    save(out/"rows.json",sorted(ledger,key=key))
    save(out/"builds.json",receipts)
    save(out/"summary.json",summary)
    print(json.dumps(summary,indent=2))


def juliet_case(job):
    task,prior=job
    row=analyze(task,write_payload_checks=True)
    result=score(row)
    if result["status"]!="evaluated": raise ValueError((task[0][0],result))
    measures=("bad_typed","good_typed","bad_flow","good_flow")
    return dict(case=task[0][0],platform=prior["platform"],changed=any(result[m]!=prior["promoted"][m] for m in measures),
                **{m:result[m] for m in measures},**{s:{k:row[s][k] for k in
                ("payload_eligible","payload_seen","payload_signal")} for s in ("good","bad")})


def juliet(out,workers):
    suite=ROOT.parent/"JulietDB/C"
    cases,inputs=inventory(suite)
    cases=[c for c in cases if c[1] in CWES and c[0].endswith(("_01.c","_01.cpp"))]
    parent=B/"juliet_01_ir_forms_paired"
    baseline={r["case"]:r for r in read(parent/"cases.json")}
    if baseline.keys()!={c[0] for c in cases} or inputs!=read(parent/"summary.json")["inputs"]:
        raise ValueError("different Juliet cohort")
    flags={"host":(),"win64":windows_flags(ROOT/"build/juliet-windows-sdk",out)}
    with ProcessPoolExecutor(workers) as pool:
        pairs=list(pool.map(juliet_case,(((c,suite,"native",10000,flags[baseline[c[0]]["platform"]],None,False,True,True),
                                          baseline[c[0]]) for c in cases),chunksize=4))
    summary=dict(pairs=len(pairs),changed=sum(r["changed"] for r in pairs),inputs=inputs,baseline=digest(parent/"cases.json"),
                 **{s:{k:sum(r[s][k] for r in pairs) for k in ("payload_eligible","payload_seen","payload_signal")}
                    for s in ("good","bad")},**{m:sum(r[m] for r in pairs) for m in ("bad_typed","good_typed","bad_flow","good_flow")})
    save(out/"cases.json",pairs)
    save(out/"summary.json",summary)
    print(json.dumps(summary,indent=2))


def review(out):
    source=B/"debian405_literal_write_payload/rows.json"
    levels=B/"debian405_allocation_width/rows.json"
    extents=B/"debian405_caller_extents/alarms.json"
    key=lambda r:(r["package"],r["alarm"])
    data=read(source)
    tiers={key(r):r for r in read(levels)}
    bounds={key(r):r for r in read(extents)}
    if len(data)!=405 or set(map(key,data))!=tiers.keys() or tiers.keys()!=bounds.keys():
        raise ValueError("different development sets")
    joined=[]
    for r in data:
        old,b=tiers[key(r)],bounds[key(r)]
        if old["gt"]!=r["gt"] or b["gt"]!=r["gt"]: raise ValueError("changed labels")
        match="payload_cell_matches_source" in r.get("observations",[])
        fresh=match and r["prior_stage"]!="exact_flow"
        joined.append(dict(package=r["package"],alarm=r["alarm"],gt=r["gt"],previous=old["previous_tier"],
                           trial=max(old["previous_tier"],2 if match else 0),payload=match,new_flow_evidence=fresh,
                           prior_line_extent=b["assessment"] if fresh else None))
    summary=dict(ids=len(joined),inputs={p.name+":"+p.parent.name:digest(p) for p in (source,levels,extents)},
                 added_over_any_prior_signal=sum(r["new_flow_evidence"] and not r["previous"] for r in joined),
                 new_by_extent=Counter(r["prior_line_extent"] for r in joined if r["new_flow_evidence"]),
                 ordinary_or_payload_by_gt={g:sum(r["prior_stage"]=="exact_flow" or
                    "payload_cell_matches_source" in r.get("observations",[]) for r in data if r["gt"]==g) for g in (0,1)},
                 previous_development_auc=auc(joined,"previous"),trial_development_auc=auc(joined,"trial"))
    save(out/"rows.json",joined)
    save(out/"summary.json",summary)
    print(json.dumps(summary,indent=2))


def compare_budgets(out):
    dirs=[B/("debian405_literal_write_payload"+suffix) for suffix in ("","_wide")]
    byfile=[{b["file"]:b for b in read(d/"builds.json")} for d in dirs]
    conf=[read(d/"summary.json") for d in dirs]
    key=lambda r:(r["package"],r["alarm"])
    pair=[{key(r):r for r in read(d/"rows.json")} for d in dirs]
    if pair[0].keys()!=pair[1].keys() or byfile[0].keys()!=byfile[1].keys():
        raise ValueError("mismatched replay cohorts")
    for arm in conf:
        adjusted={**arm["cfg"],**{k:conf[0]["cfg"][k] for k in ("max_states","timeout","worker_memory_gib")}}
        if adjusted!=conf[0]["cfg"] or arm["worker_hashes"]!=conf[0]["worker_hashes"]:
            raise ValueError("unpaired policies")
    native={key(r):r for r in read(B/"debian405_ncat_abi/alarms.json")}
    parent=B/"debian405_caller_extents"
    units={key(r):r.get("unit") for r in read(parent/"alarms.json")}
    builds={b["file"]:b for b in read(parent/"builds.json")}
    retry={}
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td); script,hashes=snapshot(tmp,"native")
        # CLI and graph export do not participate in worker search. Verify
        # all other search, frontend and native binary hashes before replay.
        if any(v!=conf[0]["worker_hashes"][k] for k,v in hashes.items() if k not in ("export.py","leesa.py")):
            raise ValueError("search implementation changed")
        for i,(f,u) in enumerate(byfile[0].items()):
            if u["bitcode_sha256"]==byfile[1][f]["bitcode_sha256"]: continue
            b=builds[f]
            if u["source_sha256"]!=digest(Path(f)) or b["error"]: raise ValueError("changed input")
            bc=tmp/(str(i)+".bc")
            sites=screen(f,b["flags"],b["cwd"],bc)
            ids=[k for k in pair[0] if units[k]==f]
            if any((tuple(native[k]["sink"]) in sites)!=pair[a][k]["eligible_sink"] for k in ids for a in (0,1)):
                raise ValueError("call sites changed across builds")
            keys=[k for k in ids if pair[0][k]["eligible_sink"] and native[k]["analysis_ran"]]
            retry[f]=dict(bitcode_sha256=digest(bc),ids=len(ids),compared=len(keys))
            if not keys: continue
            for arm,summary in enumerate(conf):
                cfg=summary["cfg"]
                req=dict(cfg,stage="analyze",objects=[str(bc)],memory_gib=cfg["worker_memory_gib"],
                         write_payload_checks=True,coordinates=[[native[k]["source"],native[k]["sink"]] for k in keys])
                ans=isolated(req,script)
                if not ans["ok"] or len(ans["rows"])!=len(keys): raise ValueError("paired worker failed")
                for k,r in zip(keys,ans["rows"]):
                    previous=pair[arm][k]
                    if r["observed_prefix"]!=previous["observations"] or (r["status"]=="exact_flow")!=previous["ordinary_exact"]:
                        raise ValueError("replay changed findings; do not combine")
    different=Counter(field for k,l in pair[0].items() for field in l if l[field]!=pair[1][k][field])
    result=dict(ids=len(pair[0]),initial_identical_units=len(builds)-len(retry),replayed=retry,
                changed_fields=different,source_hashes={str(d.name):digest(d/"rows.json") for d in dirs},worker_hashes=hashes)
    save(out/"summary.json",result)
    print(json.dumps(result,indent=2))


def wily(out,workers):
    from wily_extent_link import replay
    parent=B/"wily_target_call_extents"
    subset=[r for r in read(B/"debian405_ncat_abi/alarms.json") if r["package"]=="wily"]
    local={r["alarm"]:r for r in read(B/"debian405_literal_write_payload/rows.json") if r["package"]=="wily"}
    cfg=read(B/"debian405_switch_pilot/summary.json")["cfg"]
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td)
        _,build,objects,_=replay(tmp,workers)
        baseline=read(parent/"summary.json")
        if (objects!=read(parent/"objects.json") or list(build["flags"])!=baseline["flags"] or
            any(build[k]!=baseline[k] for k in ("app_extra","recipes","normalized_linker_map_sha256"))):
            raise ValueError("target link receipts differ")
        script,hashes=snapshot(tmp,"native")
        req=dict(cfg,stage="analyze",objects=[str(tmp/"link.bc")],memory_gib=cfg["worker_memory_gib"],
                 coordinates=[[r["source"],r["sink"]] for r in subset])
        runs=[isolated(dict(req,write_payload_checks=enabled),script) for enabled in (False,True)]
        if any(not a["ok"] or not a["stats"]["ran"] or len(a["rows"])!=len(subset) for a in runs):
            raise ValueError("incomplete link replay: "+str([a.get("error") for a in runs]))
        link_hash=digest(tmp/"link.bc")
    result=[]
    for r,c,p in zip(subset,runs[0]["rows"],runs[1]["rows"]):
        orig=local[r["alarm"]]
        result.append(dict(alarm=r["alarm"],gt=r["label"],local_match="payload_cell_matches_source" in orig.get("observations",[]),
                           control=c,observed=p))
    comparable=lambda row:{k:v for k,v in row.items() if k!="observed_prefix"}
    summary=dict(ids=len(result),control_changed=sum(comparable(r["control"])!=comparable(r["observed"]) or
                 r["control"]["observed_prefix"]!=[k for k in r["observed"]["observed_prefix"] if not k.startswith("payload_")]
                 for r in result),local_payload=sum(r["local_match"] for r in result),
                 linked_payload=sum("payload_cell_matches_source" in r["observed"]["observed_prefix"] for r in result),
                 linked_ordinary=sum(r["control"]["status"]=="exact_flow" for r in result),
                 linked_objects=build["linked_objects"],link_sha256=link_hash,worker_hashes=hashes,stats=[a["stats"] for a in runs])
    save(out/"rows.json",result)
    save(out/"summary.json",summary)
    print(json.dumps(summary,indent=2))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("out",type=Path)
    p.add_argument("--workers",type=int,default=3)
    modes=p.add_mutually_exclusive_group()
    modes.add_argument("--juliet",action="store_true")
    modes.add_argument("--review",action="store_true")
    modes.add_argument("--verify-budgets",action="store_true")
    modes.add_argument("--linked-wily",action="store_true")
    p.add_argument("--wide",action="store_true",help="double the Debian sink-TU state and time limits")
    a=p.parse_args()
    if a.out.exists() or a.workers<1: p.error("use fresh directory and positive workers")
    if a.wide and (a.review or a.linked_wily or a.juliet or a.verify_budgets): p.error("--wide requires the standard Debian replay")
    a.out.mkdir(parents=True)
    if a.review: review(a.out)
    elif a.verify_budgets: compare_budgets(a.out)
    elif a.linked_wily: wily(a.out,a.workers)
    elif a.juliet: juliet(a.out,a.workers)
    else: audit(a.out,a.workers,a.wide)
