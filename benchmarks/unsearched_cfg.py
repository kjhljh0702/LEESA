"""Replay successful build receipts for rows without a value-flow search. No target is executed."""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from compare_recovery import data, read_run
from debian_corpus import group_units
from cfg_paths import location, query, walk
from frontend import load


def describe(program, source, sink):
    sites={source:defaultdict(set),sink:defaultdict(set)}
    calls={fn:set() for fn,v in program.items() if v["blocks"]}
    for fn in calls:
        for b in program[fn]["blocks"]:
            for ins in b["instructions"]:
                loc=location(ins)
                if loc in sites:
                    sites[loc][fn].add(b["id"])
                callee=ins.get("callee")
                if callee in calls:
                    calls[fn].add(callee)
    s,t=sites[source],sites[sink]
    result=dict(source_ir=bool(s),sink_ir=bool(t))
    if not s or not t:
        return dict(result,structural="missing_ir")
    if not (s.keys() & t.keys()):
        reverse={fn:set() for fn in calls}
        for fn,edges in calls.items():
            for dest in edges: reverse[dest].add(fn)
        def roots(functions):
            return set().union(*(walk(reverse,fn).keys() for fn in functions))
        return dict(result,structural="different_functions",
                    has_common_direct_root=bool(roots(s) & roots(t)),
                    source_calls_sink=any(t.keys() & walk(calls,fn).keys() for fn in s),
                    sink_calls_source=any(s.keys() & walk(calls,fn).keys() for fn in t))
    lengths=[]
    for fn in s.keys() & t.keys():
        for start in s[fn]:
            for end in t[fn]:
                path=query(program[fn]["blocks"],start,end,0,1)
                if path["reachable"] and path["start_reachable_from_entry"]:
                    lengths.append(len(path["shortest_path"])-1)
    return dict(result,structural="blocks_connected_from_entry" if lengths else "no_same_function_block_route",
                min_block_edges=min(lengths) if lengths else None)


def replay_current(run, sink_audit):
    """Reuse verified sink TU receipts only where both endpoints are in that TU."""
    digest=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    flow_sha=digest(run/"alarms.json")
    if data(sink_audit,"summary")["flow_ledger_sha256"]!=flow_sha:
        raise ValueError("sink receipts belong to a different flow ledger")
    rows=read_run(run)
    receipts=data(sink_audit,"builds")
    units={r["file"]:r for r in receipts}
    if len(rows)!=405 or len(units)!=len(receipts):
        raise ValueError("incomplete flow ledger or ambiguous sink build")
    records=[]
    groups=defaultdict(list)
    for key,r in rows.items():
        if r.get("analysis_ran"): continue
        item=dict(package=key[0],alarm=key[1],native_status=r["status"])
        records.append(item)
        if r["status"] in ("absent_from_mlock_executable","separate_executables"):
            item["structural"]="outside_single_executable_scope"
        elif not r.get("source_ir") or not r.get("sink_ir"):
            item["structural"]="missing_ir_in_native_run"
        elif r["source"][0]!=r["sink"][0] or r["sink"][0] not in units:
            item["structural"]="no_verified_shared_tu"
        else:
            groups[r["sink"][0]].append((item,r))
    with tempfile.TemporaryDirectory() as tmp:
        for filename,items in groups.items():
            u=units[filename]
            if u["error"] or u["sha256"]!=digest(Path(filename)):
                raise ValueError("compiler receipt no longer matches source")
            cc="clang-10" if filename.endswith(".c") else "clang++-10"
            obj=Path(tmp)/"unit.bc"
            subprocess.run([cc,*u["flags"],"-O0","-Xclang","-disable-O0-optnone","-gline-tables-only",
                            "-emit-llvm","-c",filename,"-o",str(obj)],cwd=u["cwd"],
                           check=True,timeout=90,capture_output=True)
            program=load([obj],[],timeout=90)
            for item,r in items:
                result=describe(program,tuple(r["source"]),tuple(r["sink"]))
                if any(result[k]!=r[k] for k in ("source_ir","sink_ir")):
                    raise ValueError("replayed IR disagrees on endpoint presence")
                item.update(result)
    return dict(scope="CFG and direct-call structure only; not an operand-flow search",
                flow_ledger_sha256=flow_sha,build_receipts_sha256=digest(sink_audit/"builds.json"),
                total=len(records),replayed=sum(map(len,groups.values())),
                counts=Counter(r["structural"] for r in records),rows=records)


def audit(run,missing_prefix=False):
    rows=read_run(run)
    if len(rows)!=405:
        raise ValueError("expected complete Debian 405 run")
    def eligible(r):
        if not missing_prefix: return not r.get("analysis_ran")
        if not r.get("analysis_ran"): return False
        if "observed_prefix" not in r: raise ValueError("expected --prefix-audit run")
        return (r["status"]!="exact_flow" and "ordered_locations" not in r["observed_prefix"] and
                all(r[k] for k in ("source_rule","sink_rule","source_visited","sink_visited")))
    records={k:dict(package=k[0],alarm=k[1],native_status=r["status"],structural="no_replayable_module")
             for k,r in rows.items() if eligible(r)}
    replay=[{field:rows[k][field] for field in ("package","alarm","root","source","sink")}
            for k in records if "source_ir" in rows[k]]
    groups,units=group_units(replay,paired_headers=data(run,"summary")["paired_headers"])
    builds=data(run,"builds")
    modules={tuple(m["units"]):m for m in data(run,"modules")}
    with tempfile.TemporaryDirectory() as tmp:
        objs={}
        for i,(u,root) in enumerate(units.items()):
            receipt=builds[str(u)]
            if not receipt["ok"]: raise ValueError("cannot replay failed build")
            cc="clang-10" if u.suffix==".c" else "clang++-10"
            objs[u]=Path(tmp)/f"{i}.bc"
            subprocess.run([cc,*receipt["flags"],"-O0","-Xclang","-disable-O0-optnone","-gline-tables-only",
                            "-emit-llvm","-c",u,"-o",objs[u]],cwd=root,check=True,timeout=45,stderr=subprocess.PIPE)
        for group,items in groups.items():
            module=modules[tuple(map(str,group))]
            if module.get("status") or bool(module["ran"])!=missing_prefix:
                raise ValueError("module search status differs from requested cohort")
            program=load([objs[u] for u in group],[],timeout=45)
            for item in items:
                key=item["package"],item["alarm"]
                r=rows[key]
                result=describe(program,tuple(r["source"]),tuple(r["sink"]))
                if any(result[k]!=r[k] for k in ("source_ir","sink_ir")):
                    raise ValueError("replay does not reproduce original endpoint coordinates")
                records[key].update(result)
    if sum("source_ir" in v for v in records.values())!=len(replay):
        raise ValueError("missing replay rows")
    return dict(scope="basic-block reachability or direct-call graph only; not value flow or safety",
                selection="both modeled and visited but no ordered prefix" if missing_prefix else "no value-flow search",
                input_sha256={f:hashlib.sha256((run/f).read_bytes()).hexdigest()
                              for f in ("alarms.json","builds.json","modules.json","summary.json")},
                total=len(records),counts=Counter(r["structural"] for r in records.values()),
                rows=list(records.values()))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("run",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--missing-prefix",action="store_true")
    p.add_argument("--current-sink-builds",type=Path,help="use verified shared TUs for unsearched rows")
    o=p.parse_args()
    if o.missing_prefix and o.current_sink_builds: p.error("choose one audit mode")
    report=replay_current(o.run,o.current_sink_builds) if o.current_sink_builds else audit(o.run,o.missing_prefix)
    with o.output.open("x") as f:
        json.dump(report,f,indent=2)
        f.write("\n")
    print(dict(report["counts"]))
