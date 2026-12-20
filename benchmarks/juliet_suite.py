"""Paired static Juliet evaluation. Manifest coordinates are consulted only after analysis."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import sqlite3
import subprocess
import tempfile
from types import SimpleNamespace
import xml.etree.ElementTree as ET

from debian_corpus import ROOT, profile, save
from backends import engine_for
from frontend import load


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory(suite):
    manifest=suite/"manifest.xml"
    outputs=[]
    index=defaultdict(list)
    treehash=hashlib.sha256()
    for folder in ("testcases","testcasesupport"):
        for path in sorted((suite/folder).rglob("*")):
            if path.suffix not in {".c",".cpp",".h",".hpp"} or not path.is_file(): continue
            treehash.update(str(path.relative_to(suite)).encode()+b"\0"+digest(path).encode()+b"\n")
            if folder=="testcases": index[path.name].append(path)
    for entry in ET.parse(str(manifest)).getroot().findall("testcase"):
        files,sites=[],[]
        names=[x.attrib["path"] for x in entry.findall("file")]
        for x,name in zip(entry.findall("file"),names):
            fs=index.get(name,[])
            files.append(str(fs[0]) if len(fs)==1 else None)
            for flaw in x.findall("flaw"):
                cwe=int(re.match(r"CWE-(\d+)",flaw.attrib["name"])[1])
                sites.append((name,int(flaw.attrib["line"]),cwe))
        outputs.append((names[0],int(re.match(r"CWE(\d+)_",names[0])[1]),files,sites))
    if len({c[0] for c in outputs})!=len(outputs): raise ValueError("non-unique case identity")
    return outputs,dict(manifest=digest(manifest),source_tree=treehash.hexdigest())


def order(cases):
    buckets=defaultdict(list)
    for c in cases: buckets[c[1]].append(c)
    ranked=[]
    for cwe,group in buckets.items():
        for n,c in enumerate(sorted(group,key=lambda v:hashlib.sha256(v[0].encode()).digest())):
            ranked.append((n,cwe,c))
    return [c for _,_,c in sorted(ranked)]


def roots(program):
    calls={i.get("callee","") for b in program.get("main",{}).get("blocks",[]) for i in b["instructions"]}
    def matches(fn,role):
        return fn.endswith("_"+role) or fn==role or (fn.startswith("_Z") and fn.endswith(str(len(role))+role+"Ev"))
    return {role:[f for f in calls if matches(f,role) and program.get(f,{}).get("blocks")] for role in ("bad","good")}


KIND={"double_release":415,"use_after_release":416,"integer_overflow":190,"integer_underflow":191}


def analyze(task, *, promote=True, callee_uses=False, switch_checks=False, write_payload_checks=False):
    case,suite,backend,budget,*platform=task
    flags=platform[0] if platform else ()
    name,cwe,files,sites=case
    support=platform[1] if len(platform)>1 else None
    allow_single=len(platform)>2 and platform[2]
    row=dict(id=name,cwe=cwe,flaws=sites)
    if None in files: return dict(row,status="missing_or_ambiguous_file")
    units=[Path(f) for f in files if Path(f).suffix in {".c",".cpp"}]
    if not units: return dict(row,status="no_translation_unit")
    with tempfile.TemporaryFile() as log:
        def compile_units(group):
            return load(group+([support] if support else []),
                        [*flags,"-I"+str(suite/"testcasesupport"),"-DINCLUDEMAIN","-w"],stderr=log,timeout=30,promote=promote)
        try:
            try: programs=[compile_units(units)]
            except subprocess.CalledProcessError as e:
                log.seek(0)
                text=log.read()
                if Path(e.cmd[0]).name!="llvm-link-10" or b"globals named 'main'" not in text: raise
                programs=[compile_units([u]) for u in units]
                if not all(p.get("main",{}).get("blocks") for p in programs):
                    return dict(row,status="ambiguous_program_group")
                row["separate_drivers"]=True
        except subprocess.TimeoutExpired: return dict(row,status="tool_timeout")
        except subprocess.CalledProcessError as e:
            log.seek(0)
            err=log.read().decode(errors="replace").splitlines()
            return dict(row,status="build_error",tool=Path(e.cmd[0]).name,
                        diagnostic=next((s for s in err if "error:" in s),err[-1] if err else ""))
    entries={role:[(p,r) for p in programs for r in roots(p)[role]] for role in ("good","bad")}
    status="evaluated"
    if any(len(v)!=1 for v in entries.values()):
        row["entries"]={k:[r for _,r in pairs] for k,pairs in entries.items()}
        if not allow_single or sorted(map(len,entries.values()))!=[0,1]:
            return dict(row,status="wrapper_unresolved")
        entries={k:v for k,v in entries.items() if v}
        status=next(iter(entries))+"_only"
    for role,((program,entry),) in entries.items():
        try: row[role]=analyze_entry(program,entry,files,backend,budget,len(platform)>3 and platform[3],
                                    len(platform)>4 and platform[4],callee_uses,switch_checks,
                                    write_payload_checks=write_payload_checks)
        except (ValueError,KeyError,IndexError,RuntimeError,MemoryError) as e:
            return dict(row,status="analysis_error",diagnostic=type(e).__name__+": "+str(e))
    return dict(row,status=status)


def analyze_entry(program,entry,files,backend,budget,format_checks=False,string_models=False,callee_uses=False,switch_checks=False,constant_global_reads=False,write_payload_checks=False):
    src,sink=profile(program,True,string_models=string_models)
    limits=SimpleNamespace(max_states=budget,max_depth=1536,max_call_depth=80,max_recursion_depth=4,
                           max_loop_unroll=3,max_deterministic_unroll=128,timeout=10,search="coverage")
    blocks={(f,b["id"]):b for f,v in program.items() for b in v["blocks"]}
    paths={str(Path(f).resolve()):Path(f).name for f in files}
    def loc(site):
        f,b,i=site
        ins=blocks[f,b]["instructions"][i]
        if not ins.get("file") or not ins.get("line"): return None
        path=str((Path(ins.get("directory",""))/ins["file"]).resolve())
        return (paths[path],ins["line"]) if path in paths else None
    cfg=dict(entries=[entry],sources=src,sinks=sink,format_checks=format_checks,string_models=string_models,libc_models=True,guard_intervals=True,
             lifetime_checks=True,integer_constants=True,callee_lifetime_checks=callee_uses,switch_checks=switch_checks,
             constant_global_reads=constant_global_reads,write_payload_checks=write_payload_checks)
    a=engine_for(backend)(program,cfg,limits)
    a.run()
    flow={loc(a.nodes[n]["site"]) for _,n,_ in a.hits}
    flow.discard(None)
    def sites(events):
        found=set()
        for kind,n in events:
            where=loc(a.nodes[n]["site"])
            if where: found.add((*where,KIND[kind]))
        return sorted(found)
    pairs=set()
    for kind,_,first,last in a.lifetime_events:
        before,after=loc(a.nodes[first]["site"]),loc(a.nodes[last]["site"])
        if before and after:
            pairs.add((*before,*after,KIND[kind]))
    typed_format={}
    if write_payload_checks:
        typed_format["payload_eligible"]=any(ins.get("write_string_slots") for b in blocks.values() for ins in b["instructions"])
        typed_format["payload_seen"]=bool(a.write_payload_reads)
        typed_format["payload_signal"]=any(keys for reads in a.write_payload_reads.values() for _,_,keys in reads)
    if callee_uses:
        witnesses=set()
        for _,first,caller,last,i,kind in a.callee_lifetime_events:
            release,site=loc(a.nodes[first]["site"]),loc(a.nodes[caller]["site"])
            fn,b,at=a.nodes[last]["site"]
            ins=blocks[fn,b]["instructions"][at]
            if release and site and ins.get("file") and ins.get("line"):
                filename=str((Path(ins.get("directory",""))/ins["file"]).resolve())
                witnesses.add((*release,*site,filename,ins["line"],i,kind))
        typed_format["callee_uses"]=sorted(witnesses)
    if format_checks:
        for strength in ("cell","offset_unknown"):
            typed_format["format_"+strength+"_sites"]=sorted({(*loc(a.nodes[n]["site"]),134)
                for _,n,_,e in a.format_events if e==strength and loc(a.nodes[n]["site"])})
    if switch_checks:
        typed_format.update(switch_edges_pruned=a.notes["switch_edges_pruned"],
                            switch_visits=a.notes["unchecked_switch"]+a.notes["switch_filtered"])
    if constant_global_reads: typed_format["constant_global_reads"]=a.notes["constant_global_reads"]
    return dict(**typed_format,flow_sites=sorted(flow),lifetime_sites=sites((k,n) for k,_,_,n in a.lifetime_events),
                lifetime_pairs=sorted(pairs),
                arithmetic_sites=sites(a.arithmetic_events),states=len(a.nodes),cuts=dict(a.cuts))


def summary(cases,db):
    out=defaultdict(Counter)
    for _,cwe,_,_ in cases: out[cwe]["manifest"]+=1
    for (s,) in db.execute("SELECT result FROM cases"):
        r=json.loads(s); c=out[r["cwe"]]
        c[r["status"]]+=1
        if r["status"]!="evaluated": continue
        flaws={tuple(v) for v in r["flaws"]}
        coordinates={v[:2] for v in flaws}
        c["bad_flow_exact"]+=bool(coordinates & {tuple(v) for v in r["bad"]["flow_sites"]})
        c["bad_lifetime_exact_kind_and_line"]+=bool(flaws & {tuple(v) for v in r["bad"]["lifetime_sites"]})
        c["good_with_flow"]+=bool(r["good"]["flow_sites"])
        c["good_with_lifetime_warning"]+=bool(r["good"]["lifetime_sites"])
        c["bad_arithmetic_exact_kind_and_line"]+=bool(flaws & {tuple(v) for v in r["bad"]["arithmetic_sites"]})
        c["good_with_arithmetic_warning"]+=bool(r["good"]["arithmetic_sites"])
        if "format_cell_sites" in r["bad"]:
            for evidence in ("cell","offset_unknown","either"):
                tiers=("cell","offset_unknown") if evidence=="either" else (evidence,)
                c["bad_format_"+evidence+"_exact_kind_and_line"]+=any(
                    tuple(v) in flaws for t in tiers for v in r["bad"]["format_"+t+"_sites"])
                c["good_with_format_"+evidence+"_warning"]+=any(r["good"]["format_"+t+"_sites"] for t in tiers)
        c["bad_with_search_cut"]+=bool(r["bad"]["cuts"])
        c["good_with_search_cut"]+=bool(r["good"]["cuts"])
    total=Counter()
    for c in out.values(): total.update(c)
    return dict(total=total,by_cwe=out,attempted=db.execute("SELECT COUNT(*) FROM cases").fetchone()[0])


def failed_build_ids(previous,meta,cases,target="x86_64"):
    with sqlite3.connect(previous.resolve().as_uri()+"?mode=ro",uri=True) as db:
        saved=json.loads(db.execute("SELECT settings FROM meta WHERE id=1").fetchone()[0])
        for key in ("root","manifest","source_tree","backend","max_states","clang"):
            if saved.get(key)!=meta[key]: raise ValueError("baseline mismatch: "+key)
        recorded={ident:json.loads(value)["status"] for ident,value in db.execute("select id,result from cases")}
    names={c[0] for c in cases}
    if target=="i686":
        baseline=json.loads((previous.parent/"summary.json").read_text())
        if (saved.get("platform")!="windows-gnu-x86_64" or saved.get("full_manifest")!=len(names)
                or len(recorded)!=baseline["attempted"] or len(recorded)!=baseline["total"]["manifest"]
                or not set(recorded)<=names): raise ValueError("expected a complete x86-64 Windows retry")
    elif saved.get("platform") not in (None,"native") or set(recorded)!=names:
        raise ValueError("not a complete native baseline")
    return {k for k,v in recorded.items() if v=="build_error"}


def windows_flags(sdk,out,arch="x86_64"):
    sdk=sdk.resolve()
    triple=arch+"-w64-mingw32"
    usr=sdk/"sysroot/usr"
    target=usr/triple
    include=target/"include"
    cpp,=(usr/"lib/gcc"/triple).glob("*/include/c++")
    if not all(p.is_file() for p in (include/"windows.h",include/"process.h",cpp/triple/"bits/c++config.h")):
        raise ValueError("incomplete Windows target headers")
    # The SDK is stored on a case-sensitive host; Windows resolves Winldap.h
    # and winldap.h to the same file. Do not invent a header that isn't present.
    headers=[f for f in sorted(include.iterdir()) if f.is_file()]
    if len({f.name.casefold() for f in headers})!=len(headers): raise ValueError("ambiguous SDK header names")
    overlay=out.resolve()/"windows-headers.vfs.json"
    overlay.write_text(json.dumps({"version":0,"case-sensitive":"false","use-external-names":False,"roots":[
        {"type":"directory","name":str(include),"contents":[{"type":"file","name":f.name,
         "external-contents":str(f.resolve(strict=True))} for f in headers]}]}))
    return ["-target",arch+"-w64-windows-gnu","--sysroot="+str(target),"-ivfsoverlay",str(overlay),
            "-isystem",str(cpp),"-isystem",str(cpp/triple),"-isystem",str(cpp/"backward")]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--suite",type=Path,default=ROOT.parent/"JulietDB/C")
    p.add_argument("--output",required=True,type=Path)
    p.add_argument("--workers",type=int,default=6)
    p.add_argument("--max-states",type=int,default=10000)
    p.add_argument("--next",type=int,help="maximum number of pending cases to process this invocation")
    p.add_argument("--cwe",type=int,action="append",help="restrict this invocation only")
    p.add_argument("--backend",choices=["python","native"],default="native")
    p.add_argument("--retry-builds-from",type=Path,help="complete native cases.sqlite3; retry only build errors under Windows")
    p.add_argument("--windows-sdk",type=Path,help="private target headers from prepare_jammy_sdk.py --mingw-headers")
    p.add_argument("--windows-case-token",help="evaluate an explicit manifest-name cohort on Windows, including native build successes")
    p.add_argument("--windows-arch",choices=["x86_64","i686"],default="x86_64")
    p.add_argument("--link-suite-io",action="store_true",help="link the suite's actual shared io.c once per executable")
    p.add_argument("--format-checks",action="store_true",help="audit externally influenced format operands")
    p.add_argument("--string-models",action="store_true",help="use bounded libc string-head summaries")
    o=p.parse_args()
    if (o.retry_builds_from and o.windows_case_token or
            bool(o.retry_builds_from or o.windows_case_token)!=bool(o.windows_sdk)):
        p.error("with a Windows SDK choose exactly one: --retry-builds-from or --windows-case-token")
    if not o.windows_sdk and o.windows_arch!="x86_64": p.error("Windows architecture requires a Windows SDK")
    if o.workers<1 or o.max_states<1 or (o.next is not None and o.next<1): p.error("invalid limit")
    suite=o.suite.resolve()
    cases,meta=inventory(suite)
    engine_for(o.backend)
    artifacts=[Path(__file__).resolve()]+[ROOT/n for n in ("frontend.py","engine.py","ir_dump.cpp","intervals.py",
                                                            "backends.py","worklist.py","build/ir-dump","benchmarks/debian_corpus.py")]
    if o.backend=="native":
        import leesa_native
        artifacts.append(Path(leesa_native.__file__))
    meta.update(backend=o.backend,max_states=o.max_states,artifacts={p.name:digest(p) for p in artifacts},
                root=str(suite),clang=subprocess.check_output(["clang-10","--version"],text=True).splitlines()[0])
    o.output.mkdir(parents=True,exist_ok=True)
    if o.format_checks: meta["format_checks"]=True
    if o.string_models: meta["string_models"]=True
    flags=[]
    if o.windows_sdk:
        if o.retry_builds_from:
            if (o.output/"cases.sqlite3").resolve()==o.retry_builds_from.resolve(): p.error("use a new output for the retry")
            selected=failed_build_ids(o.retry_builds_from,meta,cases,o.windows_arch)
            meta["baseline_sha256"]=digest(o.retry_builds_from)
        else:
            selected={c[0] for c in cases if o.windows_case_token in c[0] and (not o.cwe or c[1] in o.cwe)}
            if not selected: p.error("empty Windows cohort")
            meta.update(case_token=o.windows_case_token,selected_cwes=sorted(o.cwe or []))
        flags=windows_flags(o.windows_sdk,o.output,o.windows_arch)
        meta.update(platform="windows-gnu-"+o.windows_arch,
                    sdk_receipt=digest(o.windows_sdk/"packages.json"),vfs_sha256=digest(o.output/"windows-headers.vfs.json"),
                    platform_flags=flags,full_manifest=len(cases))
        cases=[c for c in cases if c[0] in selected]
    support=None
    if o.link_suite_io:
        support=(o.output/"suite-io.bc").resolve()
        source=suite/"testcasesupport/io.c"
        with tempfile.TemporaryDirectory(dir=o.output) as tmp:
            new=Path(tmp)/"io.bc"
            subprocess.run(["clang-10",*flags,"-I"+str(source.parent),"-DINCLUDEMAIN","-w","-O0",
                            "-Xclang","-disable-O0-optnone","-gline-tables-only","-emit-llvm","-c",str(source),
                            "-o",str(new)],check=True,timeout=30)
            if support.exists() and digest(support)!=digest(new):
                raise ValueError("different shared support object; use a fresh output")
            if not support.exists(): new.replace(support)
        meta["suite_io"]={"path":str(source),"source_sha256":digest(source),"ir_sha256":digest(support)}
    with sqlite3.connect(str(o.output/"cases.sqlite3")) as db:
        db.execute("CREATE TABLE IF NOT EXISTS meta (id INTEGER PRIMARY KEY,settings TEXT NOT NULL)")
        db.execute("CREATE TABLE IF NOT EXISTS cases (id TEXT PRIMARY KEY,result TEXT NOT NULL)")
        settings=json.dumps(meta,sort_keys=True)
        old=db.execute("SELECT settings FROM meta WHERE id=1").fetchone()
        if old is not None and old[0]!=settings: raise ValueError("different source, analyzer or budget; use a new output")
        db.execute("INSERT OR IGNORE INTO meta VALUES(1,?)",(settings,));db.commit()
        done={s for (s,) in db.execute("SELECT id FROM cases")}
        pending=[c for c in order(cases) if c[0] not in done and (not o.cwe or c[1] in o.cwe)][:o.next]
        print("manifest:",len(cases),"previous:",len(done),"this run:",len(pending),flush=True)
        with ProcessPoolExecutor(o.workers) as pool:
            for j in range(0,len(pending),4*o.workers):
                group=pending[j:j+4*o.workers]
                for r in pool.map(analyze,((c,suite,o.backend,o.max_states,flags,support,False,o.format_checks,o.string_models) for c in group)):
                    db.execute("INSERT INTO cases VALUES(?,?)",(r["id"],json.dumps(r)))
                db.commit()
        result=summary(cases,db)
        save(o.output/"summary.json",result)
        print(json.dumps(result["total"],sort_keys=True),"attempted:",result["attempted"])


if __name__=="__main__": main()
