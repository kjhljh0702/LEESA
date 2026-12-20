"""Opt-in source-level destination bounds and compiler warnings. No target execution."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
from collections import Counter, defaultdict

TOOL = Path(__file__).resolve().parent / "build/size-bounds"
OPTIONS = ("-Wformat-overflow", "-Wstringop-overflow")


def direct_string_operands(job, sites):
    """Intersect AST conversion evidence with a unique, actual LLVM operand.

    A matched site is review evidence, not a capacity violation or proof that
    the process executes this function. Never infer the length of getenv().
    """
    unit, flags, cwd = job
    def pos(file, line, col):
        return str((Path(cwd) / file).resolve()), line, col
    candidates = defaultdict(list)
    counts = Counter()
    for s in sites:
        if s["api"] != "sprintf": continue
        where = pos(s["file"], s["line"], s["column"])
        counts[where] += 1
        if s["status"] != "length_unresolved" or s.get("remaining_bytes", 0) <= 0: continue
        for d in s.get("unbounded_return_declarations", []):
            if (d.get("name") == "getenv" and d["shape"] == "declaration_only"
                    and d.get("system_header") and not d["implicit"] and not d["internal_linkage"]
                    and d.get("call_column") and d.get("call_line") and d.get("call_file")):
                candidates[where].append((d["argument"], pos(d["call_file"], d["call_line"], d["call_column"])))
    if not candidates: return {"status":"no_ast_candidate","matches":[]}
    with tempfile.TemporaryDirectory() as tmp:
        obj = Path(tmp) / "unit.bc"
        cc = "clang-10" if Path(unit).suffix == ".c" else "clang++-10"
        try:
            subprocess.run([cc,*flags,"-O0","-gline-tables-only","-emit-llvm","-c",unit,"-o",obj],
                           cwd=cwd,check=True,capture_output=True,timeout=90)
            raw = subprocess.run([TOOL.parent/"target-index","--string-operands",obj],cwd=cwd,
                                 check=True,capture_output=True,timeout=90)
        except (OSError,subprocess.CalledProcessError,subprocess.TimeoutExpired) as e:
            return {"status":"ir_failed","error":str(e),"matches":[]}
    ir = defaultdict(list)
    for site in json.loads(raw.stdout): ir[pos(*site["sink"])].append(site)
    matches = []
    for sink, args in candidates.items():
        if counts[sink]!=1 or len(ir[sink])!=1: continue
        operands = {(item["argument"],pos(*item["source"])) for item in ir[sink][0]["operands"]}
        for arg, source in sorted(operands.intersection(args)):
            matches.append(dict(source=source,sink=sink,argument=arg))
    return {"status":"ir_checked","matches":matches}


def inspect(job, compare=False, *, compare_returns=False, compare_intervals=False):
    unit, flags, cwd = job
    try:
        if sum((compare,compare_returns,compare_intervals))>1: raise ValueError("choose one comparison")
        mode=("--compare-length-intervals" if compare_intervals else "--compare-return-bounds" if compare_returns
              else "--compare-write-bounds" if compare else "--write-bounds")
        p = subprocess.run([str(TOOL), mode, unit, *flags], cwd=cwd,
                           capture_output=True, timeout=90)
    except subprocess.TimeoutExpired:
        return {"error": "timeout"}
    if p.returncode:
        return {"error": p.stderr.decode(errors="replace")[-1600:]}
    sites = [json.loads(line) for line in p.stdout.splitlines()]
    for s in sites:
        s["file"] = str((Path(cwd) / s["file"]).resolve())
    return {"sites": sites}


def diagnose(path, flags, cwd):
    # Remove only LLVM code-generation options, never include paths or macros.
    flags = list(flags)
    if "-Xclang" in flags:
        i=flags.index("-Xclang")
        if flags[i:i+2]!=["-Xclang","-disable-O0-optnone"]:
            return {"status":"incompatible_driver_flags"}
        del flags[i:i+2]
    flags = [f for f in flags if f not in ("-O0","-gline-tables-only")]
    cc = "gcc" if path.suffix == ".c" else "g++"
    cmd = [cc,*flags,"-O2","-Wformat","-Wformat-security","-Wformat-overflow=2","-Wstringop-overflow=2",
           "-fdiagnostics-format=json","-S",str(path),"-o",os.devnull]
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, timeout=90,
                           env={**os.environ,"LC_ALL":"C"})
    except subprocess.TimeoutExpired:
        return {"status":"timeout"}
    if p.returncode:
        return {"status":"compile_error","stderr_tail":p.stderr.decode(errors="replace")[-800:]}
    try:
        diagnostics = [d for line in p.stderr.splitlines() if line.strip() for d in json.loads(line)]
    except (ValueError,TypeError):
        return {"status":"diagnostic_parse_error"}
    sites, formats = [], []
    for d in diagnostics:
        opt=d.get("option","").partition("=")[0]
        if d.get("kind")!="warning" or (opt not in OPTIONS and opt!="-Wformat-security") or not d.get("locations"):
            continue
        caret=d["locations"][0].get("caret",{})
        if "file" in caret and "line" in caret:
            bucket = formats if opt=="-Wformat-security" else sites
            bucket.append([os.path.abspath(cwd/caret["file"]),caret["line"],opt])
    result={"status":"compiled","warnings":sites}
    if formats:
        result["format_security"]=formats
    return result


def check_inputs(files, flags):
    results = []
    for file in files:
        path = file.resolve()
        row = {"file": str(path)}
        if path.suffix not in (".c", ".C", ".cc", ".cpp", ".cxx"):
            row["status"] = "requires_source_translation_unit"
        else:
            row["status"] = "attempted"
            try:
                job = (str(path), flags, str(Path.cwd()))
                row["bounds"] = inspect(job)
                if "sites" in row["bounds"]:
                    row["direct_string_operands"] = direct_string_operands(job, row["bounds"]["sites"])
            except OSError as exc:
                row["bounds"] = {"error":str(exc)}
            try:
                row["compiler"] = ({"status":"clang_overlay_requires_verified_replay"}
                                   if "-ivfsoverlay" in flags else diagnose(path, flags, Path.cwd()))
            except OSError as exc:
                row["compiler"] = {"status":"tool_unavailable","error":str(exc)}
        results.append(row)
    return {"scope":"translation-unit write diagnostics, not interprocedural flow or feasibility",
            "units":results}
