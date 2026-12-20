"""Join declared write operands to a single LLVM call and keep callers separate."""
from collections import defaultdict
import json
from pathlib import Path
import subprocess
import tempfile

from write_checks import TOOL as AST, inspect

TOOL = AST.with_name("call-extents")
APIS = {"sprintf", "memcpy", "memmove"}


def corroborate(sites, emitted, cwd, *, combined_counts=False):
    def key(file, line, column, api):
        return str((Path(cwd)/file).resolve()), line, column, api
    ast, ir = defaultdict(list), defaultdict(list)
    for s in sites:
        if s["api"] in APIS:
            ast[key(s["file"], s["line"], s["column"], s["api"])].append(s)
    for r in emitted:
        ir[key(*r["where"],r["api"])].append(r)
    matches=[]
    for where, group in ast.items():
        out=dict(where=where,contexts=[])
        matches.append(out)
        if len(group)!=1 or len(ir[where])!=1:
            out["status"]="missing_or_ambiguous_site"
            continue
        s, r = group[0], ir[where][0]
        out.update(status="matched", capped=r["capped"], direct_callers=r["direct_callers"],
                   unavoidable_block=r["unavoidable_block"])
        for fact in r["contexts"]:
            ptrs=fact["pointers"]
            alloc=ptrs.get("0",{}).get("allocation_remaining")
            cap=s.get("remaining_bytes")
            # A containing allocation need not end at the closest subobject.
            # Use it as an upper bound only, never as proof a write fits.
            sizes=[n for n in (alloc,cap) if n is not None]
            bound=min(sizes) if sizes else None
            opened=[]
            lower=None
            if where[3]=="sprintf":
                if "min_write" in s:
                    lower=int(s["min_write"])
                    for arg in s.get("open_operands",[]):
                        info=ptrs.get(str(arg["argument"]),{})
                        opened.append({**arg,**info})
                        if "literal_bytes" in info:
                            lower+=max(0,info["literal_bytes"]-arg["floor"])
            else:
                lower=fact.get("count")
            record=dict(callers=fact["callers"],allocation_remaining=alloc,
                                        open_strings=opened,count_lower=lower,
                                        exceeds=bound is not None and lower is not None and lower>bound)
            if combined_counts and where[3] in ("memcpy","memmove"):
                lo=int(s["min_write"]) if "min_write" in s else None
                hi=int(s["max_write"]) if "max_write" in s else None
                conflict=lower is not None and ((lo is not None and lower<lo) or (hi is not None and lower>hi))
                # The AST interval belongs to this exact call, independent of
                # its caller. The allocation belongs only to this IR context.
                joined=None if conflict else lower if lower is not None else lo
                record.update(ast_lower=lo,ast_upper=hi,count_conflict=conflict,joined_lower=joined,
                              joined_exceeds=bound is not None and joined is not None and joined>bound)
            out["contexts"].append(record)
    return matches


def check(files, flags, cwd, *, with_sites=False, combined_counts=False):
    sources=[(Path(cwd)/p).resolve() for p in files]
    if not sources or any(p.suffix not in (".c",".cpp",".cc",".C",".cxx") for p in sources):
        return dict(status="requires_source_units",calls=[])
    sites=[]
    for p in sources:
        try:
            report=inspect((str(p),flags,cwd))
        except OSError as e:
            return dict(status="failed",error=str(e),calls=[])
        if "error" in report: return dict(status="failed",error=report["error"],calls=[])
        sites.extend(report["sites"])
    def result(status,calls):
        row=dict(status=status,calls=calls)
        if with_sites: row["sites"]=sites
        return row
    if not any(s["api"] in APIS for s in sites): return result("no_ast_candidate",[])
    def run(cmd):
        return subprocess.run(cmd,cwd=cwd,check=True,capture_output=True,timeout=90)
    with tempfile.TemporaryDirectory(prefix="leesa-extent-") as tmp:
        path=Path(tmp)
        try:
            objects=[]
            for i,p in enumerate(sources):
                obj=path/(str(i)+".bc")
                run(["clang-10" if p.suffix==".c" else "clang++-10",*flags,"-O0","-Xclang",
                     "-disable-O0-optnone","-gline-tables-only","-emit-llvm","-c",p,"-o",obj])
                objects.append(obj)
            linked=path/"linked.bc"
            if len(objects)>1: run(["llvm-link-10",*objects,"-o",linked])
            else: linked=objects[0]
            ssa=path/"ssa.bc"
            run(["opt-10","-mem2reg",linked,"-o",ssa])
            ir=json.loads(run([TOOL,ssa]).stdout)
        except subprocess.CalledProcessError as e:
            return dict(status="failed",error=e.stderr.decode(errors="replace")[-1600:],calls=[])
        except (OSError,subprocess.TimeoutExpired) as e:
            return dict(status="failed",error=str(e),calls=[])
    return result("checked",corroborate(sites,ir,cwd,combined_counts=combined_counts))
