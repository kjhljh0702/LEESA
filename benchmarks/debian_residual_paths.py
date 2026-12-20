"""Path searches for the Debian alarms the operand search could not run on.

Eleven of the 405 alarms never reached the native value-flow search. One
(mailutils) is covered by benchmarks/debian_lifetime_endpoints.py. This script
handles the other ten, each in an explicitly named ALTERNATIVE SCOPE, because
the frozen scope (one named executable, libc input APIs only) cannot contain
their paths. A result here is never merged into the frozen-scope counts.

  dcraw 0-3        source and sink are in different executables, and the
                   coordinates were recorded before the last Debian patch was
                   applied. Scope: the sink executable alone, in the quilt
                   patch state where both lines are modelled endpoint calls; a
                   flow is reported when an input API call inside the function
                   with the same name as the one containing the alarm's source
                   reaches the alarm's sink line ("equivalent source").
  mlock 0-2        both lines are in the c-client library, not in mlock.
                   Scope: the generated c-client source component.
  rawtherapee 0-1  the input is read by project functions that overload stdio
                   reader names for an in-memory file. Scope: the same unit
                   with those definitions modelled as the readers they shadow.
  zangband-data 1  the source line is conditional code that the configured
                   build does not compile. Scope: that unit compiled with the
                   guarding macros defined, linked with the sink unit.

Budgets are the standard ones of the frozen run. Labels are joined afterwards.
"""
import argparse
from collections import Counter, defaultdict
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from types import SimpleNamespace

import debian_corpus
from debian_corpus import ROOT, score_module
from frontend import load
from debian_unit_checks import read, sha

B=ROOT/"benchmarks"
READERS={"fread":("pointee",0,4),"fgets":("pointee",0,3),"fgetc":("return_value",None,1),"getc":("return_value",None,1)}


def limits(states,seconds):
    return SimpleNamespace(max_states=states,timeout=seconds,search="guided",backend="native",max_depth=1536,
                           max_loop_unroll=3,max_recursion_depth=4,max_call_depth=80,max_deterministic_unroll=3,
                           libc_models=True,root_retry=True,phase_retry=True,input_prefix_bytes=8)


def bitcode(unit,flags,cwd,out):
    cc="clang-10" if Path(unit).suffix==".c" else "clang++-10"
    subprocess.run([cc,*flags,"-O0","-Xclang","-disable-O0-optnone","-gline-tables-only","-emit-llvm","-c",str(unit),"-o",str(out)],
                   cwd=cwd,check=True,capture_output=True,timeout=300)
    return str(out)


def lines_of(program,cwd):
    """function -> set of (file,line); and the inverse."""
    by=defaultdict(set)
    for fn,d in program.items():
        for b in d["blocks"]:
            for ins in b["instructions"]:
                if ins.get("file") and ins.get("line"):
                    by[fn].add((os.path.normpath(os.path.join(ins.get("directory",""),ins["file"])),ins["line"]))
    return by


def classify(s,t,ir,src,sink,hits,visited,stats):
    return ("exact_flow" if (s,t) in hits else "no_endpoint_ir" if s not in ir or t not in ir else
            "no_direct_endpoint_rule" if s not in src or t not in sink else
            "bounded_no_match" if stats["cuts"] else "no_modeled_flow")


def facts(s,t,ir,src,sink,hits,visited,stats):
    return dict(source_ir=s in ir,sink_ir=t in ir,source_rule=s in src,sink_rule=t in sink,source_visited=s in visited,
                sink_visited=t in visited,sources_reaching_sink=sorted(a for a,b in hits if b==t),
                states=stats.get("states"),cuts=stats.get("cuts"),retry_states=stats.get("retry_states"))


def endpoints(program):
    """(source call lines, sink call lines, function -> lines) by the frozen endpoint profile."""
    src,sink=debian_corpus.profile(program,True)
    si,ti=({r["function"] for r in side} for side in (src,sink))
    s,t,owner=set(),set(),defaultdict(set)
    for fn,d in program.items():
        for b in d["blocks"]:
            for ins in b["instructions"]:
                if not ins.get("file") or not ins.get("line"): continue
                loc=(os.path.normpath(os.path.join(ins.get("directory",""),ins["file"])),ins["line"])
                owner[fn].add(loc)
                if ins.get("callee") in si: s.add(loc)
                if ins.get("callee") in ti: t.add(loc)
    return s,t,owner


def patch_state(root,copy,popped):
    """Private copy of a quilt-managed tree with the last ``popped`` patches undone from .pc/."""
    if copy.exists(): shutil.rmtree(copy)
    shutil.copytree(root,copy,symlinks=True)
    series=[l.strip() for l in (root/"debian/patches/series").read_text().splitlines() if l.strip() and not l.startswith("#")]
    undone=[]
    for name in reversed(series[len(series)-popped:] if popped else []):
        saved=root/".pc"/name
        if not saved.is_dir(): raise ValueError("no saved pre-patch files for "+name)
        for f in saved.rglob("*"):
            if not f.is_file() or f.name==".timestamp": continue
            dest=copy/f.relative_to(saved)
            if f.stat().st_size==0:
                if dest.exists(): dest.unlink()       # the patch created this file
            else: shutil.copyfile(f,dest)
        undone.append(name)
    return undone,len(series)


def dcraw(rows,builds,lim,tmp):
    unit,={r["sink"][0] for r in rows}
    b=builds[unit]
    root=Path(b["cwd"])
    if Path(unit).parent!=root: raise ValueError("unexpected layout")
    moved=lambda loc:(str(copy/Path(loc[0]).relative_to(root)),loc[1])
    back=lambda loc:None if loc is None else (str(root/Path(loc[0]).relative_to(copy)),loc[1]) if Path(loc[0]).is_relative_to(copy) else loc
    copy=tmp/"dcraw-state"
    chosen=None
    # The coordinates were recorded on some quilt patch state. Take the least
    # number of undone patches in which every source line is a modelled input
    # call and every sink line a modelled sink call. Labels are not consulted.
    for popped in range(0,64):
        undone,total=patch_state(root,copy,popped)
        program=load([bitcode(copy/Path(unit).name,b["flags"],copy,tmp/"dcraw.bc")],[])
        _,sink_lines,owner=endpoints(program)
        sources={}
        for f in sorted({r["source"][0] for r in rows}):
            other=load([bitcode(copy/Path(f).name,b["flags"],copy,tmp/"other.bc")],[])
            sources[f]=endpoints(other)
        agree=sum(moved(tuple(r["source"])) in sources[r["source"][0]][0] and moved(tuple(r["sink"])) in sink_lines for r in rows)
        if agree==len(rows): chosen=(popped,undone,program,owner,sources); break
        if popped>=total: break
    if chosen is None:
        return [dict(scope="sink_executable_with_equivalent_source",status="no_patch_state_matches_both_endpoint_rules") for _ in rows]
    popped,undone,program,owner,sources=chosen
    result=list(score_module(program,lim))
    for i in (0,1,2,4): result[i]={back(l) for l in result[i]}
    result[3]={(back(x),back(y)) for x,y in result[3]}
    ir,src,sink,hits,visited,stats=result
    owner={fn:{back(l) for l in ls} for fn,ls in owner.items()}
    out=[]
    for r in rows:
        s,t=tuple(r["source"]),tuple(r["sink"])
        names=sorted(fn for fn,ls in sources[s[0]][2].items() if moved(s) in ls)
        inputs=sorted(l for fn in names for l in owner.get(fn,()) if l in src)
        same=sorted({x for x,y in hits if y==t and x in inputs})
        row=dict(scope="sink_executable_with_equivalent_source",quilt_patches_undone=undone,source_function=names,
                 input_calls_in_same_named_function=inputs,equivalent_source_flows=same,**facts(s,t,*result))
        row["equivalent_source_visited"]=any(l in visited for l in inputs)
        row["status"]=("equivalent_source_flow" if same else "no_same_named_input_function" if not inputs else
                       "no_endpoint_ir" if t not in ir else "no_direct_endpoint_rule" if t not in sink else
                       "bounded_no_match" if stats["cuts"] else "no_modeled_flow")
        out.append(row)
    return out


def mlock(rows,lim,tmp):
    from allocation_width_audit import prepared_component
    files={p for r in rows for p in (r["source"][0],r["sink"][0])}
    root,={q for f in files for q in Path(f).parents if (q/"src/c-client").is_dir()}
    with prepared_component(root) as (copy,cwd,flags):
        program=load([bitcode(cwd/"osdep.c",flags,cwd,tmp/"osdep.bc")],[])
        result=list(score_module(program,lim))
        # The component is built from a private copy; report original paths.
        def back(loc):
            if loc is None: return None
            p=Path(loc[0])
            try: rel=p.resolve().relative_to(copy.resolve())
            except ValueError: return loc
            for cand in (root/rel,*(root/"src"/sub/p.name for sub in ("osdep/unix","c-client"))):
                if cand.is_file() and cand.read_bytes()==p.read_bytes(): return (str(cand),loc[1])
            return loc
        for i in (0,1,2,4): result[i]={back(l) for l in result[i]}
        result[3]={(back(a),back(b)) for a,b in result[3]}
    out=[]
    for r in rows:
        s,t=tuple(r["source"]),tuple(r["sink"])
        out.append(dict(scope="c_client_source_component_not_the_named_executable",status=classify(s,t,*result),**facts(s,t,*result)))
    return out


def rawtherapee(rows,builds,lim,tmp):
    unit,={r["sink"][0] for r in rows}
    b=builds[unit]
    program=load([bitcode(unit,b["flags"],b["cwd"],tmp/"rt.bc")],[])
    defined=[fn for fn,d in program.items() if d["blocks"]]
    plain=subprocess.run(["c++filt"],input="\n".join(defined),capture_output=True,text=True,check=True).stdout.splitlines()
    modelled=[]
    for fn,text in zip(defined,plain):
        base=text.split("(")[0].split("::")[-1].strip()
        if base in READERS and "(" in text and len(program[fn]["args"])==READERS[base][2] and not program[fn]["variadic"]:
            kind,index,_=READERS[base]
            modelled.append((fn,text,dict(function=fn,kind=kind,**({} if index is None else {"index":index}))))
    for fn,_,_ in modelled: program[fn]["blocks"]=[]          # boundary model instead of the body
    original=debian_corpus.profile
    def profile(p,*a,**k):
        src,sink=original(p,*a,**k)
        return src+[rule for _,_,rule in modelled],sink
    debian_corpus.profile=profile
    try: result=score_module(program,lim)
    finally: debian_corpus.profile=original
    out=[]
    for r in rows:
        s,t=tuple(r["source"]),tuple(r["sink"])
        out.append(dict(scope="project_definitions_shadowing_stdio_readers_modelled_as_input",
                        modelled_readers=[text for _,text,_ in modelled],status=classify(s,t,*result),**facts(s,t,*result)))
    return out


def zangband(rows,builds,lim,tmp):
    out=[]
    for r in rows:
        s,t=tuple(r["source"]),tuple(r["sink"])
        b=builds[t[0]]
        # Macros that guard the source line, read from the file's own conditionals.
        stack=[]; guards=None
        for n,line in enumerate(Path(s[0]).read_text(errors="replace").splitlines(),1):
            w=line.split()
            if w[:1]==["#ifdef"]: stack.append(w[1])
            elif w and w[0] in ("#if","#ifndef"): stack.append(None)
            elif w[:1]==["#endif"] and stack: stack.pop()
            if n==s[1]: guards=list(stack); break
        row=dict(scope="source_unit_with_its_guard_macros_defined_linked_with_sink_unit",guard_macros=guards)
        if guards is None or None in guards:
            out.append(dict(row,status="guard_not_a_plain_ifdef")); continue
        try:
            objs=[bitcode(s[0],[*b["flags"],*("-D"+g for g in guards)],b["cwd"],tmp/"zsrc.bc"),bitcode(t[0],b["flags"],b["cwd"],tmp/"zsink.bc")]
            program=load(objs,[])
        except subprocess.CalledProcessError as e:
            out.append(dict(row,status="alternative_configuration_does_not_compile",error=(e.stderr or b"").decode(errors="replace")[-600:])); continue
        result=score_module(program,lim)
        out.append(dict(row,status=classify(s,t,*result),**facts(s,t,*result)))
    return out


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("out",type=Path)
    p.add_argument("--only",action="append")
    p.add_argument("--max-states",type=int,default=90000)
    p.add_argument("--timeout",type=float,default=120)
    a=p.parse_args()
    if a.out.exists(): p.error("fresh output directory required")
    ledger=read(B/"debian405_direct_operand_coverage/rows.json")
    builds={b["file"]:b for b in read(B/"debian405_caller_extents/builds.json")}
    todo=[r for r in ledger if not r["native_searched"] and r["package"]!="mailutils-common"]
    if len(ledger)!=405 or len(todo)!=10: raise ValueError("unexpected residual set")
    groups=defaultdict(list)
    for r in todo: groups[r["package"]].append(r)
    lim=limits(a.max_states,a.timeout)
    rows=[]
    with tempfile.TemporaryDirectory(prefix="leesa-residual-") as tmp:
        tmp=Path(tmp)
        for package,handler in (("dcraw",lambda rs:dcraw(rs,builds,lim,tmp)),("mlock",lambda rs:mlock(rs,lim,tmp)),
                                ("rawtherapee",lambda rs:rawtherapee(rs,builds,lim,tmp)),("zangband-data",lambda rs:zangband(rs,builds,lim,tmp))):
            rs=groups.pop(package,[])
            if a.only and package not in a.only: continue
            try: got=handler(rs)
            except Exception as e: got=[dict(status="scope_failed",error=type(e).__name__+": "+str(e)[:500]) for _ in rs]
            for r,g in zip(rs,got):
                rows.append(dict(package=r["package"],alarm=r["alarm"],gt=r["gt"],qualifier=r["qualifier"],source=r["source"],sink=r["sink"],
                                 frozen_scope_status=r["native_status"],**g))
    summary=dict(residual_ids=10,rows=len(rows),status=Counter(r["status"] for r in rows),
                 by_label={str(g):Counter(r["status"] for r in rows if r["gt"]==g) for g in (1,0)},
                 budget=dict(max_states=a.max_states,timeout=a.timeout),engine_sha256=sha(ROOT/"engine.py"),
                 ledger_sha256=sha(B/"debian405_direct_operand_coverage/rows.json"))
    a.out.mkdir(parents=True)
    for name,data in (("summary",summary),("rows",rows)):
        (a.out/(name+".json")).write_text(json.dumps(data,indent=2,default=list)+"\n")
    print(json.dumps(summary,indent=2))
    for r in rows: print(r["package"],r["alarm"],r["gt"],r["status"],r.get("error","")[:300])
