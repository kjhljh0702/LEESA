#!/usr/bin/env python3
import argparse
import json
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path
from time import monotonic

from backends import engine_for
from export import export, save
from frontend import load


def validate(p,c):
    if not c["entries"] or any(not p.get(fn,{}).get("blocks") for fn in c["entries"]):
        raise ValueError("entries must name defined functions (LLVM linkage names)")
    if c.get("unknown_calls","arguments_and_memory") not in ("arguments_and_memory","stop"):
        raise ValueError("invalid unknown_calls")
    prefix=c.get("input_prefix_bytes",0)
    if c.get("constant_global_reads") and not c.get("integer_constants"):
        raise ValueError("constant_global_reads requires integer_constants")
    if c.get("callee_lifetime_checks") and not c.get("lifetime_checks"):
        raise ValueError("callee_lifetime_checks requires lifetime_checks")
    if c.get("string_models") and not c.get("libc_models"):
        raise ValueError("string_models requires libc_models")
    if c.get("immutable_formats") and not c.get("format_checks"):
        raise ValueError("immutable_formats requires format_checks")
    if type(prefix) is not int or not 0<=prefix<=64 or (prefix and not c.get("libc_models")):
        raise ValueError("input_prefix_bytes must be 0, or 1..64 with libc_models")
    for side,kinds in (("sources",("parameter","pointee","return_value","return_pointee","variadic_pointees","dirent_name")),("sinks",("argument","pointee"))):
        for r in c[side]:
            fn=r["function"]
            if fn not in p or r["kind"] not in kinds: raise ValueError("unknown rule: "+str(r))
            if r["kind"]=="dirent_name" and (not c.get("libc_models") or "dirent_name_offset" not in p[fn]):
                raise ValueError("dirent_name requires a verified libc directory-entry ABI")
            if r["kind"] not in ("return_value","return_pointee","dirent_name"):
                i=r["index"]
                vararg=p[fn].get("variadic",False) and r["kind"]!="parameter"
                if r["kind"]=="variadic_pointees" and (not vararg or i!=len(p[fn]["args"])):
                    raise ValueError("variadic_pointees must start at the first variadic actual")
                if type(i) is not int or i<0 or (not vararg and i>=len(p[fn]["args"])):
                    raise ValueError("invalid argument index: "+str(r))


def main():
    parser=argparse.ArgumentParser(description="LEESA: bounded source-to-sink analysis over LLVM IR")
    parser.add_argument("action",choices=["analyze"])
    parser.add_argument("files",nargs="+",type=Path)
    parser.add_argument("--config",required=True,type=Path)
    parser.add_argument("--output",required=True,type=Path)
    parser.add_argument("--flag",action="append",default=[],help="common compile flag, e.g. --flag=-Iinclude")
    parser.add_argument("--search", choices=["coverage","dfs","guided","corridor","rootfair","phasefair"], default="guided")
    parser.add_argument("--backend",choices=["python","native"],default="python")
    parser.add_argument("--ir-form",choices=["promoted","emitted"],default="promoted",
                        help="apply mem2reg (default), or keep the linked input IR as emitted")
    for name,default in (("max-paths",32),("max-depth",1024),("max-loop-unroll",2),
                         ("max-recursion-depth",3),("max-call-depth",64),("max-states",60000),("timeout",90)):
        parser.add_argument("--"+name,type=int,default=default)
    parser.add_argument("--export-dot",dest="dot",action="store_true")
    parser.add_argument("--write-checks",action="store_true",help="report independent source-level destination bounds and compiler warnings")
    parser.add_argument("--write-payload-checks",action="store_true",help="report input-derived string data read by literal formatted writes (not an overflow verdict)")
    parser.add_argument("--narrowing-checks",action="store_true",help="report independently corroborated constant implicit integer narrowing; source inputs only")
    parser.add_argument("--unsigned-wrap-checks",action="store_true",help="report verified constant unsigned arithmetic wrap on a function entry prefix; not a defect verdict")
    parser.add_argument("--call-extents",action="store_true",help="check write bounds across direct calls in the supplied source units")
    parser.add_argument("--combined-write-bounds",action="store_true",help="also compare same-site AST copy counts to IR storage in each calling context")
    parser.add_argument("--length-intervals",action="store_true",help="compare write sizes with and without branch and terminator length bounds")
    parser.add_argument("--allocation-width",action="store_true",help="review arithmetic widened after computation in libc allocation sizes; not a confirmed overflow")
    l=parser.parse_args()
    if min(l.max_paths,l.max_loop_unroll)<0 or min(l.max_depth,l.max_recursion_depth,l.max_call_depth,l.max_states,l.timeout)<1:
        parser.error("invalid analysis limit")
    start=datetime.now(timezone.utc); t=monotonic()
    engine=engine_for(l.backend)
    c=json.loads(l.config.read_text())
    if l.write_payload_checks: c["write_payload_checks"]=True
    p=load(l.files,l.flag,promote=l.ir_form=="promoted"); validate(p,c)
    if l.output.exists() and any(l.output.iterdir()): raise ValueError("output must be new or empty")
    a=engine(p,c,l); a.run()
    stats=export(a,l.output)
    if l.allocation_width:
        from allocation_width import inspect
        save(l.output,"allocation_width.json",dict(units=[inspect(f,l.flag,Path.cwd()) for f in l.files]))
    if l.write_checks:
        from write_checks import check_inputs
        save(l.output,"write_checks.json",check_inputs(l.files,l.flag))
    if l.narrowing_checks:
        from narrowing_checks import FLAGS, inspect
        save(l.output,"narrowing_checks.json",dict(flags=FLAGS,units=[
            inspect((f,l.flag,Path.cwd())) for f in l.files]))
    if l.unsigned_wrap_checks:
        from narrowing_checks import WRAP_FLAGS, inspect
        save(l.output,"unsigned_wrap_checks.json",dict(flags=WRAP_FLAGS,units=[
            inspect((f,l.flag,Path.cwd()),unsigned_wrap=True) for f in l.files]))
    if l.length_intervals:
        from write_checks import inspect
        save(l.output,"length_intervals.json",dict(units=[dict(file=str(f),result=inspect((str(f.resolve()),l.flag,Path.cwd()),
             compare_intervals=True) if f.suffix in (".c",".cpp",".C",".cc",".cxx") else {"status":"source_only"}) for f in l.files]))
    if l.write_checks or l.call_extents or l.combined_write_bounds:
        from call_extents import check
        save(l.output,"call_extents.json",check(l.files,l.flag,Path.cwd(),combined_counts=l.combined_write_bounds))
    save(l.output,"metadata.json",dict(schema_version=1,analyzer="LEESA 0.4",backend=l.backend,search=l.search,inputs=[str(x.resolve()) for x in l.files],
         clang=subprocess.check_output(["clang-10","--version"],text=True).splitlines()[0],
         llvm=subprocess.check_output(["llvm-config-10","--version"],text=True).strip(),
         config=c,flags=l.flag,ir_form=l.ir_form,limits={k:v for k,v in vars(l).items() if k.startswith("max_") or k=="timeout"},
         start=start.isoformat(),end=datetime.now(timezone.utc).isoformat(),elapsed_seconds=monotonic()-t,
         feasibility="unknown",concrete_completeness="not_guaranteed",cuts=a.cuts,approximations=a.notes))
    print(json.dumps(stats,sort_keys=True))
    return 0


if __name__=="__main__":
    try: sys.exit(main())
    except (KeyError,ValueError,OSError,RuntimeError,subprocess.CalledProcessError) as e:
        sys.exit("LEESA: "+str(e))
