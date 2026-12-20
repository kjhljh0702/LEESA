"""Offline GT-scoped Debian audit. No package build scripts or target execution."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from engine import Analysis, format_operands, with_format_sinks
from backends import engine_for
from frontend import load
from leesa import validate
from benchmarks.jammy_profiles import configure_overlay, flags_for, extra_flags, recovery_flags
from worklist import reverse_distances

SOURCE_EXT = {".c", ".cc", ".cpp", ".cxx", ".C"}
DIRECT_INCLUDE = re.compile(rb'^\s*#\s*include\s*["<]([^">]+)[">]', re.M)
MISSING_HEADER = re.compile(r"fatal error: '([^'\n]+)' file not found")
DB = ROOT.parent / "debian_infer_source_gt_bundle/metadata/debian_gt_infer_source_matched.json"


def save(path, data):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    tmp.replace(path)


def corpus(db,tome_source=None):
    rows = []
    for r in json.loads(db.read_text())["records"]:
        root = Path(r["function_body"]["meta"]["source_root_dir"]).resolve()
        ends = []
        status = {}
        original_root=root
        recovered=tome_source is not None and r["package"]=="tome"
        if recovered: root=tome_source
        original_ends=[]
        for role in ("gt_source", "gt_sink"):
            c, = (c for c in r["source_contexts"] if c["role"] == role)
            p = Path(c["resolved_path"]).resolve()
            original_ends.append((str(p),int(c["line"])))
            if recovered:
                target=r["gt"]["src" if role=="gt_source" else "sink"]
                if int(c["line"])!=int(target["line"]) or target["file"] not in ("src/util.cc","src/z-form.c"):
                    raise ValueError("unexpected tome GT endpoint")
                p=(root/target["file"]).resolve(strict=True)
            if root not in p.parents:
                status["status"] = "source_tree_mismatch"
            ends.append((str(p), int(c["line"])))
        if recovered:
            status.update(original_root=str(original_root),original_ends=original_ends,
                          source_revision="Debian 2.4~0.git.2015.12.29-1.2, coordinate-compatible candidate")
        rows.append(dict(package=r["package"], alarm=r["alarm_index"], label=r["gt"]["label"],
                         root=str(root), source=ends[0], sink=ends[1], **status))
    if len({(r["package"], r["alarm"]) for r in rows}) != len(rows):
        raise ValueError("non-unique alarm identity")
    return rows


def include_dir(root, name):
    # Never pick arbitrarily between multiple files with the same include path.
    rel = Path(name)
    if rel.is_absolute() or ".." in rel.parts:
        return None
    if rel.name == "config.h":
        return root if (root/rel).is_file() else None
    matches = {p.parents[len(rel.parts)-1] for p in root.rglob(rel.name)
               if not any(x.startswith(".") for x in p.relative_to(root).parts)
               and p.is_file() and root in p.resolve().parents
               and p.parts[-len(rel.parts):] == rel.parts}
    return matches.pop() if len(matches) == 1 else None


def unit_for(root, file):
    if not file.is_file():
        return None, "missing_source_file"
    if file.suffix in SOURCE_EXT:
        return file, None
    candidates = []
    for p in root.rglob("*"):
        if (p.suffix not in SOURCE_EXT or not p.is_file() or root not in p.resolve().parents
                or any(x.startswith(".") for x in p.relative_to(root).parts)):
            continue
        for raw in DIRECT_INCLUDE.findall(p.read_bytes()):
            rel = Path(os.fsdecode(raw))
            if rel.name != file.name:
                continue
            if (p.parent / rel).resolve() == file or (root / rel).resolve() == file:
                candidates.append(p)
                break
        if len(candidates) > 1:
            break
    if len(candidates) == 1:
        return candidates[0], None
    return None, "ambiguous_including_unit" if candidates else "no_direct_including_unit"


def library_units(root, build):
    # Read only the literal Automake source-list variables, never eval a makefile.
    text=(build/"src/Makefile").read_text().replace(chr(92)+"\n"," ")
    values={}
    for name in ("FSEEKO_SRC","lqt_sources","libquicktime_la_SOURCES"):
        m=re.search("^"+name+r"\s*=([^\n]*)$",text,re.M)
        if not m: raise ValueError("missing make variable: "+name)
        value=m[1]
        for k,v in values.items(): value=value.replace("$("+k+")",v)
        values[name]=value
    names=value.split()
    if not names or not all(re.fullmatch(r"[\w.-]+\.c",n) for n in names):
        raise ValueError("unrecognized library source list")
    return sorted({root/"src"/n for n in names})


def compile_unit(root, path, obj, db_include, lqt_build, sdk_dirs=(), project_flags=(),required_headers=()):
    flags = []
    cc = "clang-10" if path.suffix == ".c" else "clang++-10"
    first_error = ""
    plain_ok = False
    for attempt in range(12):
        cmd = [cc, *flags, "-O0", "-Xclang", "-disable-O0-optnone", "-gline-tables-only",
               "-emit-llvm", "-c", str(path), "-o", str(obj)]
        if required_headers: cmd.insert(1,"-H")
        p = subprocess.run(cmd, cwd=str(root), capture_output=True, timeout=45)
        needs_config = not attempt and ((root.name=="libquicktime-1.2.4" and lqt_build) or project_flags)
        if not attempt: plain_ok = p.returncode == 0
        if p.returncode == 0 and not needs_config:
            ret=dict(ok=True, plain=plain_ok, flags=flags, first_error=first_error)
            if required_headers:
                hdr={str((root/m[1]).resolve()) for m in re.finditer(r"^\.+ (.+)$",p.stderr.decode(errors="replace"),re.M)}
                ret["verified_headers"]=sorted(hdr.intersection(required_headers))
            return ret
        err = p.stderr.decode(errors="replace")
        msg = next((s for s in err.splitlines() if "error:" in s), err[-300:])
        if not attempt and p.returncode:
            first_error = msg
        if not attempt and project_flags:
            flags.extend(project_flags)
            continue
        match = MISSING_HEADER.search(err)
        new_flags = []
        if root.name=="libquicktime-1.2.4" and lqt_build and not flags:
            b=Path(lqt_build)
            new_flags=["-DHAVE_CONFIG_H", "-I"+str(b), "-I"+str(root/"include"),
                       "-I"+str(b/"include"), '-DLOCALE_DIR="/usr/local/share/locale"']
        if path.name == "vacation.c" and root.name.startswith("vacation-") and db_include:
            new_flags = ["-DHAVE_PATHS_H", "-I"+db_include]
        if root.name=="4ti2-1.6.9+ds" and "FORTY_TWO_BANNER" in err:
            if "AC_INIT(4ti2, 1.6.9)" in (root/"configure.ac").read_text():
                new_flags = ['-DPACKAGE_VERSION="1.6.9"']
        if not set(new_flags).difference(flags) and match:
            parent = include_dir(root, match[1])
            new_flags = ["-I"+str(parent)] if parent else []
            # Explicit external SDKs only, searched after normal system headers.
            header=Path(match[1])
            if not new_flags and not header.is_absolute() and ".." not in header.parts and header.name!="config.h":
                for sdk in sdk_dirs:
                    if (Path(sdk)/header).is_file() and "-idirafter"+sdk not in flags:
                        new_flags=["-idirafter"+sdk]
                        break
        extra = [f for f in new_flags if f not in flags]
        if not extra or attempt == 11:
            return dict(ok=False, plain=plain_ok, flags=flags, error=msg, first_error=first_error)
        flags.extend(extra)


def profile(program,libc_models=False,posix_endpoints=False,format_checks=False,string_models=False,dirent_inputs=False):
    sources, sinks = [], []
    def add(side, names, kind, *indices):
        for name in names.split():
            if name not in program:
                continue
            for i in indices or (None,):
                r = dict(function=name, kind=kind)
                if i is not None:
                    if not program[name]["variadic"] and i >= len(program[name]["args"]):
                        continue
                    r["index"] = i
                side.append(r)
    add(sources, "getenv getchar getc fgetc getw fgetwc", "return_value")
    add(sources, "getenv", "return_pointee")
    if dirent_inputs and libc_models:
        for name in ("readdir","readdir64"):
            if "dirent_name_offset" in program.get(name,{}): add(sources,name,"dirent_name")
    if string_models:
        for name,kind,idx,argc in (("fgetws","pointee",(0,),3),("_wgetenv","return_pointee",(),1)):
            decl=program.get(name,{})
            if decl and not decl["blocks"] and not decl["variadic"] and len(decl["args"])==argc:
                add(sources,name,kind,*idx)
    add(sources, "fread fgets gets", "pointee", 0)
    add(sources, "read pread recv recvfrom", "pointee", 1)
    add(sources, "scanf __isoc99_scanf", "variadic_pointees", 1)
    add(sources, "fscanf __isoc99_fscanf", "variadic_pointees", 2)
    add(sinks, "malloc alloca _Znwm _Znam calloc", "argument", 0)
    add(sinks, "realloc calloc", "argument", 1)
    add(sinks, "memcpy memmove memset strncpy strncat", "argument", 2)
    add(sinks, "strcpy strcat", "pointee", 1)
    add(sinks, "system popen printf", "pointee", 0)
    add(sinks, "fprintf sprintf", "pointee", 1)
    add(sinks, "snprintf", "pointee", 2)
    # Data supplied to a formatted write is a flow observation, not proof of misuse.
    add(sinks, "snprintf", "argument", 3)
    if posix_endpoints:
        # Only the executable name (not argv or envp), and only external APIs.
        # An influenced name is a flow signal, not proof of shell interpretation.
        for names,index in (("execl execle execlp execv execve execvp execvpe",0),
                            ("posix_spawn posix_spawnp execveat",1)):
            for name in names.split():
                if name in program and not program[name]["blocks"]:
                    add(sinks,name,"pointee",index)
    if libc_models:
        for name in program:
            if name.startswith(("llvm.memcpy.","llvm.memmove.","llvm.memset.")):
                add(sinks,name,"argument",2)
    return sources, with_format_sinks(sinks,format_operands(program)) if format_checks else sinks


def audit_prefixes(run,where,observations):
    """Post-search join; do not count different roots, siblings or different passes as an ordered prefix."""
    bits={s:1<<i for i,s in enumerate(sorted({s for s,_ in observations}))}
    ends=defaultdict(list)
    for (s,t),flags in observations.items(): ends[t].append((bits[s],flags))
    generated={n for n,_ in run.src}
    ancestors=[]
    active_sources=[]
    for i,node in enumerate(run.nodes):
        parent=node["parent"]
        if parent is not None and not 0<=parent<i: raise ValueError("invalid execution prefix parent")
        seen=ancestors[parent] if parent is not None else 0
        tagged=active_sources[parent] if parent is not None else 0
        loc=where(node["site"])
        for bit,flags in ends.get(loc,()):
            if seen & bit: flags.add("ordered_locations")
            if i in run.sinks and tagged & bit: flags.add("ordered_active_endpoints")
            if tagged & bit:
                for slot,known,keys in getattr(run,"write_payload_reads",{}).get(i,()):
                    flags.add("payload_argument_visited")
                    if known: flags.add("payload_cell_resolved")
                    if keys: flags.add("payload_cell_has_source")
                    if any(bits.get(where(run.src[key]),0)==bit for key in keys):
                        flags.add("payload_cell_matches_source")
        bit=bits.get(loc,0)
        ancestors.append(seen|bit)
        active_sources.append(tagged|bit if i in generated else tagged)


def score_module(program, limits,first_hits=None,witnesses=None,prefix_observations=None,format_pairs=None,ordered_entries=None):
    libc_models=getattr(limits,"libc_models",False)
    fc=getattr(limits,"format_checks",False)
    sc=getattr(limits,"string_models",False)
    src, sink = profile(program,libc_models,getattr(limits,"posix_endpoints",False),fc,sc,getattr(limits,"dirent_inputs",False))
    si, ti = ({r["function"] for r in side} for side in (src,sink))
    blocks = {(fn,b["id"]): b for fn,v in program.items() for b in v["blocks"]}
    cache, files = {}, {}
    def where(site):
        if site not in cache:
            fn, b, i = site
            ins = blocks[fn,b]["instructions"][i]
            name = ins.get("file")
            key = ins.get("directory",""),name
            if name and key not in files:
                files[key] = str((Path(key[0])/name).resolve())
            cache[site] = (files[key], ins["line"]) if name and ins.get("line") else None
        return cache[site]
    ir, src_sites, sink_sites = set(), set(), set()
    for (fn,b), block in blocks.items():
        for i, ins in enumerate(block["instructions"]):
            loc = where((fn,b,i))
            if loc:
                ir.add(loc)
                callee=ins.get("callee")
                if callee in si and (callee not in ("readdir","readdir64") or ins.get("dirent_call")): src_sites.add(loc)
                if callee in ti and ("crt_format_index" not in program[callee] or ins.get("crt_format_call")): sink_sites.add(loc)
    entries = sorted({fn for fn,_ in blocks})
    hits = set()
    visited = set()
    stats = dict(entry_count=len(entries), states=0, cuts={}, ran=False)
    if entries and src and sink:
        cfg = dict(entries=entries, sources=src, sinks=sink,format_checks=fc,string_models=sc,libc_models=libc_models,integer_constants=getattr(limits,"integer_constants",False),
                   switch_checks=getattr(limits,"switch_checks",False),
                   write_payload_checks=getattr(limits,"write_payload_checks",False),
                   constant_global_reads=getattr(limits,"constant_global_reads",False),
                   immutable_formats=getattr(limits,"immutable_formats",False),
                   input_prefix_bytes=getattr(limits,"input_prefix_bytes",0),
                   guard_intervals=getattr(limits,"guard_intervals",False),audit_intervals=getattr(limits,"audit_intervals",False))
        validate(program,cfg)
        engine=engine_for(getattr(limits,"backend","python"))
        a = engine(program,cfg,limits)
        a.run()
        def collect(run):
            if prefix_observations is not None: audit_prefixes(run,where,prefix_observations)
            if format_pairs is not None:
                for key,n,_,strength in run.format_events:
                    pair=where(run.src[key]),where(run.nodes[n]["site"])
                    if all(pair): format_pairs[pair].add(strength)
            for s,n,_ in run.hits:
                pair=where(run.src[s]),where(run.nodes[n]["site"])
                if all(pair):
                    hits.add(pair)
                    if witnesses is not None and cfg["audit_intervals"]:
                        witnesses[pair].add("contradiction" if n in run.inconsistent_sinks else "not_disproved")
            visited.update(where(n["site"]) for n in run.nodes)
        collect(a)
        if first_hits is not None: first_hits.update(hits)
        stats.update(ran=True, states=len(a.nodes), cuts=dict(a.cuts),interval_pruned=a.notes["integer_bound_pruned"])
        if cfg["switch_checks"]: stats["switch_edges_pruned"]=a.notes["switch_edges_pruned"]
        if cfg["constant_global_reads"]: stats["constant_global_reads"]=a.notes["constant_global_reads"]
        if getattr(limits,"root_retry",False) and a.cuts:
            # The first pass keeps every root. Supplement on roots whose direct
            # call closure includes both API roles. No GT locations or labels.
            callers=defaultdict(set)
            for (fn,_),block in blocks.items():
                for ins in block["instructions"]:
                    if ins.get("callee"): callers[ins["callee"]].add(fn)
            roots=sorted(set(entries) & reverse_distances(callers,si).keys() &
                         reverse_distances(callers,ti).keys())
            if ordered_entries is not None:
                eligible=[f for f in roots if f in ordered_entries]
                stats.update(retry_candidate_roots=len(roots),retry_ordered_roots=len(eligible))
                if eligible: roots=eligible
            if roots:
                before=len(hits)
                del a
                opts=SimpleNamespace(**dict(vars(limits),search="phasefair" if getattr(limits,"phase_retry",False) else "rootfair"))
                retry=engine(program,dict(cfg,entries=roots),opts)
                retry.run()
                collect(retry)
                if cfg["switch_checks"]: stats["switch_edges_pruned"]+=retry.notes["switch_edges_pruned"]
                if cfg["constant_global_reads"]: stats["constant_global_reads"]+=retry.notes["constant_global_reads"]
                stats.update(retry_roots=len(roots),retry_states=len(retry.nodes),retry_cuts=dict(retry.cuts),
                             retry_new_pairs=len(hits)-before,retry_interval_pruned=retry.notes["integer_bound_pruned"])
    return ir, src_sites, sink_sites, hits, visited, stats


def worker(req):
    memory=int(req.get("memory_gib",2))*1024**3
    resource.setrlimit(resource.RLIMIT_AS,(memory,memory))
    if req["stage"] == "build":
        return compile_unit(Path(req["root"]),Path(req["unit"]),Path(req["obj"]),req["db_include"],
                            req["lqt_build"],req.get("sdk_dirs",[]),req.get("project_flags",[]),req.get("required_headers",[]))
    ordered_entries=None
    def inspect_ssa(program,ssa):
        nonlocal ordered_entries
        source,sink=profile(program,req.get("libc_models",False),req.get("posix_endpoints",False),
                            req.get("format_checks",False),req.get("string_models",False),req.get("dirent_inputs",False))
        if not source or not sink or any(r["kind"]=="parameter" for r in source): return
        names=lambda rules:dict(calls=sorted({r["function"] for r in rules}))
        query=dict(all_defined_entries=True,source=names(source),sink=names(sink),list_ordered_entries=True)
        answer,=json.loads(subprocess.check_output([ROOT/"build/ordered-sites",ssa],input=json.dumps([query]),
                                                  text=True,timeout=req["timeout"]))
        ordered_entries=set(answer["ordered_entries"])
        if answer["status"]!="evaluated" or len(ordered_entries)!=answer["entries_with_order"]:
            raise ValueError("incomplete order summary")
    try:
        program = load(req["objects"], [],inspect_ssa=inspect_ssa if req.get("ordered_retry") else None)
    except subprocess.CalledProcessError as exc:
        if Path(exc.cmd[0]).name != "llvm-link-10": raise
        mains=0
        for obj in req["objects"]:
            names=subprocess.check_output(["llvm-nm-10","--defined-only","--extern-only",obj],text=True)
            mains+=any(re.search(r"\bT main$",line) for line in names.splitlines())
        if mains<2: raise
        return dict(ok=False,status="separate_executables",defined_entry_points=mains)
    limits = SimpleNamespace(max_states=req["max_states"], timeout=req["timeout"], search=req.get("search","guided"),backend=req["backend"],
                             max_depth=req.get("max_depth",1536),max_loop_unroll=req.get("loop_unroll",3),
                             max_recursion_depth=req.get("recursion_depth",4),max_call_depth=req.get("call_depth",80),
                             max_deterministic_unroll=req.get("deterministic_unroll",req.get("loop_unroll",3)),
                             libc_models=req.get("libc_models",False),root_retry=req.get("root_retry",False),
                             integer_constants=req.get("integer_constants",False),
                             switch_checks=req.get("switch_checks",False),
                             write_payload_checks=req.get("write_payload_checks",False),
                             constant_global_reads=req.get("constant_global_reads",False),
                             input_prefix_bytes=req.get("input_prefix_bytes",0),
                             phase_retry=req.get("phase_retry",False),format_checks=req.get("format_checks",False),string_models=req.get("string_models",False),
                             posix_endpoints=req.get("posix_endpoints",False),dirent_inputs=req.get("dirent_inputs",False),
                             immutable_formats=req.get("immutable_formats",False),
                             guard_intervals=req.get("guard_intervals",False),audit_intervals=req.get("audit_intervals",False))
    first_hits=set()
    witnesses=defaultdict(set)
    prefixes=({(tuple(s),tuple(t)):set() for s,t in req["coordinates"]} if req.get("prefix_audit") else None)
    formats=defaultdict(set) if limits.format_checks else None
    ir, src, sink, hits, visited, stats = score_module(program, limits,first_hits,witnesses,prefixes,formats,ordered_entries)
    rows = []
    for s,t in req["coordinates"]:
        s,t = tuple(s),tuple(t)
        match = (s,t) in hits
        status = ("exact_flow" if match else "no_endpoint_ir" if s not in ir or t not in ir else
                  "no_direct_endpoint_rule" if s not in src or t not in sink else
                  "bounded_no_match" if stats["cuts"] else "no_modeled_flow")
        rows.append(dict(status=status, first_pass_exact=(s,t) in first_hits,source_ir=s in ir, sink_ir=t in ir, source_rule=s in src,
                         sink_rule=t in sink, source_visited=s in visited, sink_visited=t in visited,
                         **({"format_evidence":sorted(formats[s,t]) if stats["ran"] else None} if formats is not None else {}),
                         **({"observed_prefix":sorted(prefixes[s,t]) if stats["ran"] else None} if prefixes is not None else {}),
                         **({"observed_witnesses":sorted(witnesses[s,t])} if limits.audit_intervals else {})))
    return dict(ok=True, stats=stats, rows=rows)


def snapshot(directory,backend,ordered_retry=False):
    stage=Path(directory)/"worker"
    files=[Path(f) for f in ("benchmarks/debian_corpus.py","benchmarks/jammy_profiles.py","engine.py","worklist.py","intervals.py","backends.py",
                              "leesa.py","frontend.py","export.py","build/ir-dump")]
    if backend=="native":
        files.append(Path(sys.modules[engine_for(backend).__module__].__file__).relative_to(ROOT))
    if ordered_retry: files.append(Path("build/ordered-sites"))
    hashes={}
    for name in files:
        dest=stage/name
        dest.parent.mkdir(parents=True,exist_ok=True)
        shutil.copy2(str(ROOT/name),str(dest))
        hashes[str(name)]=hashlib.sha256(dest.read_bytes()).hexdigest()
    return stage/files[0],hashes


def isolated(req, script):
    deadline = 120 if req["stage"] == "build" else req["timeout"]*(2 if req.get("root_retry") else 1)+90
    p = subprocess.Popen([sys.executable, str(script), "--worker"],
                         stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                         start_new_session=True)
    try:
        out, err = p.communicate(json.dumps(req).encode(), timeout=deadline)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.communicate()
        return dict(ok=False, status="worker_timeout", error="wall clock limit")
    if p.returncode:
        return dict(ok=False,status="worker_error",error=err[-1200:].decode(errors="replace"))
    try: return json.loads(out)
    except (ValueError,UnicodeError):
        return dict(ok=False,status="worker_error",error="worker returned invalid JSON")


def group_units(rows,paired_headers=False):
    cache={}
    units={}
    groups=defaultdict(list)
    for r in rows:
        if "status" in r: continue
        root=Path(r["root"])
        tu=[]
        ends=[Path(r[k][0]) for k in ("source","sink")]
        primary=[p for p in ends if p.suffix in SOURCE_EXT]
        if paired_headers and len(primary)==1 and all(p.is_file() for p in ends):
            # Prefer the other endpoint's own TU only if this exact build actually includes the header.
            header=next(p for p in ends if p!=primary[0])
            if (root,str(header)) not in cache: cache[root,str(header)]=unit_for(root,header)
            if cache[root,str(header)][1] in ("ambiguous_including_unit","no_direct_including_unit"):
                r["required_header"]=str(header)
                groups[(primary[0],)].append(r)
                units[primary[0]]=root
                continue
        for path,_ in (r["source"],r["sink"]):
            if (root,path) not in cache: cache[root,path]=unit_for(root,Path(path))
            unit,err=cache[root,path]
            if err:
                r["status"]=err
            else: tu.append(unit)
        if "status" not in r:
            if r["package"]=="newmail": tu.extend(root.glob("*.c"))
            key=tuple(sorted(set(tu)))
            groups[key].append(r)
            for p in key: units[p]=root
    return groups,units


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--gt",type=Path,default=DB)
    ap.add_argument("--output",type=Path,required=True)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--package",action="append",default=[],help="whole-package selection for a named follow-up; never filter by label or outcome")
    ap.add_argument("--max-depth",type=int,default=1536)
    ap.add_argument("--loop-unroll",type=int,default=3)
    ap.add_argument("--recursion-depth",type=int,default=4)
    ap.add_argument("--call-depth",type=int,default=80)
    ap.add_argument("--backend",choices=["python","native"],default="python")
    ap.add_argument("--search",choices=["guided","corridor"],default="guided")
    ap.add_argument("--max-states", type=int, default=90000)
    ap.add_argument("--timeout", type=int, default=120)
    ap.add_argument("--worker-memory-gib", type=int,choices=range(2,9),default=2,
                    help="per flow worker address-space limit (compilers stay at 2 GiB)")
    ap.add_argument("--db-include",default="")
    ap.add_argument("--libquicktime-build",type=Path,help="isolated configure output for version 1.2.4")
    ap.add_argument("--sdk-include",type=Path,action="append",default=[],
                    help="opt-in external SDK directory for missing headers, in precedence order")
    ap.add_argument("--jammy-sdk",type=Path,help="private SDK produced by prepare_jammy_sdk.py")
    ap.add_argument("--xsane-config",type=Path,help="optional regenerated XSane 0.999 include/config.h")
    ap.add_argument("--header-pack",type=Path,help="separately verified supplemental Jammy SDK")
    ap.add_argument("--optional-configs",type=Path,help="output of configure_optional.sh")
    ap.add_argument("--build-pack",type=Path,help="additional signed archive header collection")
    ap.add_argument("--restored-configs",type=Path,help="output of restore_build_configs.py")
    ap.add_argument("--libc-models",action="store_true",help="model buffer-return aliases and LLVM memory-length sink arguments")
    ap.add_argument("--root-retry",action="store_true",help="one extra full budget on cut modules, divided among eligible roots")
    ap.add_argument("--phase-retry",action="store_true",help="use 3:1 post-input versus pre-input scheduling on the bounded root retry")
    ap.add_argument("--ordered-retry",action="store_true",help="focus the second search on entries with an ordered API pair in the direct-call graph; no GT locations")
    ap.add_argument("--deterministic-unroll",type=int,help="edge cap on unconditional or constant-outcome branches only")
    ap.add_argument("--guard-intervals",action="store_true",help="prune contradictory same-SSA integer literal bounds")
    ap.add_argument("--integer-constants",action="store_true",help="fold known fixed-width integer results, leaving no-wrap violations unknown")
    ap.add_argument("--input-prefix-bytes",type=int,default=0,help="weakly track up to N bytes of known-size external reads (0 disables, maximum 64)")
    ap.add_argument("--posix-endpoints",action="store_true",help="observe executable name arguments to external POSIX process-launch APIs")
    ap.add_argument("--audit-intervals",action="store_true",help="label contradictory witnesses without pruning them")
    ap.add_argument("--paired-headers",action="store_true",help="verify header inclusion by the other endpoint's translation unit with clang -H")
    ap.add_argument("--prefix-audit",action="store_true",help="after searching, distinguish separate visits from ordered events on one prefix")
    ap.add_argument("--format-checks",action="store_true",help="record source provenance at the external format operand, separately from any-operand flow")
    ap.add_argument("--string-models",action="store_true",help="model string heads on libc copies, concatenation and length queries; model wide input")
    ap.add_argument("--tome-source",type=Path,help="coordinate-compatible tree from prepare_tome.py")
    ap.add_argument("--dirent-inputs",action="store_true",help="model the name field of verified GNU x86-64 directory records")
    ap.add_argument("--immutable-formats",action="store_true",help="exclude read-only literal format operands from generic taint matches")
    ap.add_argument("--switch-checks",action="store_true",help="filter switch edges by compiler ranges and modeled selector values")
    ap.add_argument("--constant-global-reads",action="store_true",help="use verified initializer values of nonescaping, never-written local scalar globals")
    o=ap.parse_args()
    if o.audit_intervals and o.guard_intervals: ap.error("select audit or prune mode, not both")
    if o.constant_global_reads and not o.integer_constants: ap.error("--constant-global-reads requires --integer-constants")
    if o.phase_retry and not o.root_retry: ap.error("--phase-retry requires --root-retry")
    if o.ordered_retry and not o.root_retry: ap.error("--ordered-retry requires --root-retry")
    if o.deterministic_unroll is not None and o.deterministic_unroll<o.loop_unroll: ap.error("deterministic unroll must be >= ordinary loop unroll")
    if o.string_models and not o.libc_models: ap.error("--string-models requires --libc-models")
    if o.dirent_inputs and not o.libc_models: ap.error("--dirent-inputs requires --libc-models")
    if o.immutable_formats and not o.format_checks: ap.error("--immutable-formats requires --format-checks")
    if not 0<=o.input_prefix_bytes<=64 or (o.input_prefix_bytes and not o.libc_models):
        ap.error("input prefix requires --libc-models and a bound of 1 to 64")
    engine_for(o.backend)
    if min(o.workers,o.max_states,o.timeout,o.max_depth,o.recursion_depth,o.call_depth)<1 or o.loop_unroll<0: ap.error("invalid limits")
    bounds=dict(max_depth=o.max_depth,loop_unroll=o.loop_unroll,recursion_depth=o.recursion_depth,
                call_depth=o.call_depth,integer_constants=o.integer_constants,posix_endpoints=o.posix_endpoints,
                input_prefix_bytes=o.input_prefix_bytes,prefix_audit=o.prefix_audit,phase_retry=o.phase_retry,format_checks=o.format_checks,
                string_models=o.string_models)
    if o.ordered_retry: bounds["ordered_retry"]=True
    if o.dirent_inputs: bounds["dirent_inputs"]=True
    if o.immutable_formats: bounds["immutable_formats"]=True
    if o.switch_checks: bounds["switch_checks"]=True
    if o.constant_global_reads: bounds["constant_global_reads"]=True
    if o.deterministic_unroll is not None: bounds["deterministic_unroll"]=o.deterministic_unroll
    sdks=[str(p.resolve()) for p in o.sdk_include]
    if any(not Path(s).is_dir() for s in sdks): ap.error("missing SDK include directory")
    out=o.output
    out.mkdir(parents=True,exist_ok=True)
    if any(out.iterdir()): ap.error("output must be empty")
    tome=o.tome_source.resolve() if o.tome_source else None
    if tome:
        from benchmarks.prepare_tome import verified
        if not verified(tome): ap.error("tome endpoint file hash mismatch")
    rows=corpus(o.gt,tome)
    jammy=overlay=None
    sdk_receipt={}
    if o.jammy_sdk:
        receipt=o.jammy_sdk/"packages.json"
        packages=json.loads(receipt.read_text())
        if not any(p["package"]=="grass-dev" and p["version"]=="7.8.7-1" and p["arch"]=="amd64" for p in packages):
            ap.error("expected verified Jammy grass-dev=7.8.7-1 amd64")
        jammy=(o.jammy_sdk/"sysroot").resolve()
        if not (jammy/"usr/lib/grass78/include/grass/config.h").is_file(): ap.error("missing grass-dev headers")
        save(out/"sdk_packages.json",packages)
        sdk_receipt["packages_sha256"]=hashlib.sha256(receipt.read_bytes()).hexdigest()
    if o.xsane_config:
        if not jammy: ap.error("--xsane-config requires --jammy-sdk")
        roots={Path(r["root"]) for r in rows if r["package"]=="xsane-common"}
        if len(roots)!=1: ap.error("expected one XSane source root")
        config=(out/"xsane_config.h").resolve()
        shutil.copyfile(o.xsane_config,config)
        overlay=(out/"xsane_overlay.json").resolve()
        configure_overlay(roots.pop(),config,overlay)
        sdk_receipt["xsane_config_sha256"]=hashlib.sha256(config.read_bytes()).hexdigest()
    extra=configs=None
    if o.header_pack:
        if not jammy: ap.error("--header-pack requires --jammy-sdk")
        receipt=o.header_pack/"packages.json"
        if not receipt.is_file(): ap.error("missing header-pack receipt")
        extra=(o.header_pack/"sysroot").resolve()
        sdk_receipt["header_pack_sha256"]=hashlib.sha256(receipt.read_bytes()).hexdigest()
        save(out/"extra_packages.json",json.loads(receipt.read_text()))
    if o.optional_configs:
        if not extra: ap.error("--optional-configs requires --header-pack")
        configs=o.optional_configs.resolve()
        for name in ("wily-0.13.41","htmldoc-1.9.15"):
            sdk_receipt[name+"_config_sha256"]=hashlib.sha256((configs/name/"config.h").read_bytes()).hexdigest()
    pack=restored=restored_overlay=None
    if bool(o.build_pack)!=bool(o.restored_configs): ap.error("provide both build-pack and restored-configs")
    if o.build_pack:
        if not extra: ap.error("--build-pack requires --header-pack")
        pack=(o.build_pack/"sysroot").resolve()
        restored=o.restored_configs.resolve()
        receipt=json.loads((restored/"configs.json").read_text())
        vfs=[]
        for root in {Path(r["root"]) for r in rows}:
            for name,sha in receipt.get(root.name,{}).get("files",{}).items():
                if Path(name).is_absolute() or ".." in Path(name).parts: raise ValueError("invalid generated path")
                p=restored/root.name/name
                if hashlib.sha256(p.read_bytes()).hexdigest()!=sha: raise ValueError("generated header checksum mismatch")
                vfs.append({"type":"file","name":str(root/name),"external-contents":str(p)})
        restored_overlay=(out/"restored_overlay.json").resolve()
        restored_overlay.write_text(json.dumps({"version":0,"use-external-names":False,
                "roots":sorted(vfs,key=lambda e:e["name"])},indent=2)+"\n")
        save(out/"restored_configs.json",receipt)
        save(out/"build_pack.json",json.loads((o.build_pack/"packages.json").read_text()))
        sdk_receipt["build_pack_sha256"]=hashlib.sha256((o.build_pack/"packages.json").read_bytes()).hexdigest()
        sdk_receipt["config_receipt_sha256"]=hashlib.sha256((restored/"configs.json").read_bytes()).hexdigest()
    builddir=o.libquicktime_build.resolve() if o.libquicktime_build else None
    if builddir and not (builddir/"config.h").is_file(): ap.error("missing configured libquicktime config.h")
    if o.package:
        if set(o.package)-{r["package"] for r in rows}: ap.error("unknown package")
        rows=[r for r in rows if r["package"] in set(o.package)]
    groups,units=group_units(rows,o.paired_headers)
    required=defaultdict(set)
    for group,items in groups.items():
        for r in items:
            if "required_header" in r: required[group[0]].add(r["required_header"])
    library=[]
    library_rows=[r for r in rows if r["package"]=="libquicktime2"]
    if builddir and library_rows:
        project=Path(library_rows[0]["root"])
        if project.name!="libquicktime-1.2.4": raise ValueError("libquicktime recipe/version mismatch")
        library=library_units(project,builddir)
        for p in library: units[p]=project
    with tempfile.TemporaryDirectory(prefix="leesa-debian-") as tmp, ThreadPoolExecutor(o.workers) as pool:
        script,hashes=snapshot(tmp,o.backend,o.ordered_retry)
        def run(req): return isolated(req,script)
        objects={u:str(Path(tmp)/(str(i)+".bc")) for i,u in enumerate(units)}
        builds=list(pool.map(run,[dict(stage="build",root=str(root),unit=str(u),obj=objects[u],
                    db_include=o.db_include,lqt_build=str(builddir or ""),sdk_dirs=sdks,
                    project_flags=flags_for(root,u,jammy,overlay)+extra_flags(root,u,jammy,extra,configs)+
                                  recovery_flags(root,u,jammy,extra,pack,restored,restored_overlay),
                    required_headers=sorted(required[u])) for u,root in units.items()]))
        build=dict(zip(units,builds))
        save(out/"builds.json",{str(k):v for k,v in build.items()})
        print("units:",len(build),"built:",sum(v["ok"] for v in builds),flush=True)
        tasks=[]
        for group,items in groups.items():
            failed=[build[p] for p in group if not build[p]["ok"]]
            if failed:
                for r in items:
                    r.update(status=failed[0].get("status","compile_error"))
                continue
            verified=set(build[group[0]].get("verified_headers",[]))
            for r in items:
                if "required_header" in r and r["required_header"] not in verified:
                    r["status"]="header_not_in_paired_unit"
            items=[r for r in items if "status" not in r]
            if not items: continue
            req=dict(stage="analyze",objects=[objects[u] for u in group],
                     coordinates=[(r["source"],r["sink"]) for r in items],
                     max_states=o.max_states,timeout=o.timeout,backend=o.backend,search=o.search,
                     memory_gib=o.worker_memory_gib,libc_models=o.libc_models,root_retry=o.root_retry,guard_intervals=o.guard_intervals,audit_intervals=o.audit_intervals,**bounds)
            tasks.append((group,items,req))
        modules=[]
        for (group,items,_),result in zip(tasks,pool.map(run,(t[2] for t in tasks))):
            record=dict(units=list(map(str,group)),alarms=len(items))
            if result["ok"]:
                record.update(result["stats"])
                if len(items)!=len(result["rows"]): raise RuntimeError("invalid worker row count")
                for r,diag in zip(items,result["rows"]): r.update(diag,analysis_ran=record["ran"])
            else:
                record.update(result)
                for r in items: r.update(status=result["status"])
            modules.append(record)
        save(out/"modules.json",modules)
        if library:
            failed=[str(p) for p in library if not build[p]["ok"]]
            lib=dict(scope="full configured core library, all defined functions as roots; plugins excluded",
                     package="libquicktime2",units=list(map(str,library)),unbuilt=failed,
                     config_sha256=hashlib.sha256((builddir/"config.h").read_bytes()).hexdigest())
            if not failed:
                result=run(dict(stage="analyze",objects=[objects[u] for u in library],
                                coordinates=[(r["source"],r["sink"]) for r in library_rows],
                                max_states=o.max_states,timeout=o.timeout,backend=o.backend,search=o.search,
                                memory_gib=o.worker_memory_gib,libc_models=o.libc_models,root_retry=o.root_retry,guard_intervals=o.guard_intervals,audit_intervals=o.audit_intervals,**bounds))
                lib["result"]=result
                for r,diag in zip(library_rows,result.get("rows",[])):
                    diag.update(alarm=r["alarm"],label=r["label"])
            save(out/"libquicktime_core.json",lib)
    def tally(items): return dict(Counter(r["status"] for r in items))
    summary=dict(scope="GT endpoint translation units; all defined functions as separate roots; not whole-package detection",
                 gt_sha256=hashlib.sha256(o.gt.read_bytes()).hexdigest(),rows=len(rows),package_selection=sorted(set(o.package)),
                 packages=len({r["package"] for r in rows}), units=len(units),
                 plain_units=sum(bool(v.get("plain")) for v in builds),built_units=sum(v["ok"] for v in builds),
                 modules=len(modules), libc_models=o.libc_models, paired_headers=o.paired_headers,guard_intervals=o.guard_intervals,audit_intervals=o.audit_intervals,
                 analyzed_rows=sum(bool(r.get("analysis_ran")) for r in rows),
                 budget=dict(max_states=o.max_states, timeout=o.timeout,search=o.search,
                             worker_memory_gib=o.worker_memory_gib,**bounds,**({"root_retry":True} if o.root_retry else {})),backend=o.backend,sdk_dirs=sdks,
                 worker_files_sha256=hashes,jammy_profile=sdk_receipt,statuses=tally(rows),by_gt={k:tally(r for r in rows if r["label"]==v)
                                         for k,v in (("true",1),("false",0))})
    save(out/"alarms.json",rows)
    save(out/"summary.json",summary)
    print(json.dumps(summary,indent=2))
    if (any(r["status"] in ("worker_error","worker_timeout") for r in rows) or
        library and not lib.get("result",{}).get("ok",False)):
        sys.exit("Incomplete worker execution; see alarm ledger and library result.")


if __name__=="__main__":
    if sys.argv[1:]==["--worker"]:
        print(json.dumps(worker(json.load(sys.stdin))))
    else:
        main()
