"""Variant of call_extents.py for build/call-extents-joins. The original is unchanged.

Adds snprintf (the AST length of this exact call against the IR capacity in
one context) and reports how a joined destination origin was resolved.

The AST side is the cloned build/size-bounds-joins: raw byte transfers are
bounded by their enclosing object, and code that cannot execute (statically
dead arms, statements after one that cannot complete, unevaluated operands) is
not a site. A site or a direct caller is also discounted when the IR shows it
never executes: every call instruction at its position is unreachable, or
clang emitted no instruction for it at all (see check()).

Every reported fact carries a tier (see facts()):

  must       if the site executes in the stated calling context, the access
             leaves the enclosing object or starts before it. String-building
             calls (sprintf, snprintf, strcpy, strncpy) keep the closest
             subobject as "the object": overrunning one string member is
             reported here.
  subobject  a raw byte transfer (memcpy, memmove, memset) that crosses a
             member or row boundary but stays inside the enclosing object, or
             whose enclosing object is unknown.
  potential  anything that is not a must-claim. Emitted for "overflow or
             uninitialized read": the string length behind the claim holds on
             every execution that wrote the string at all, and the remaining
             executions read never-written elements of a fresh stack or heap
             object (kinds ending in "_or_uninitialized_read").

Pointers kept in memory cells (a global, a struct field, a slot behind a
char **, an object member) are followed to the stores that can reach the read
(check(memory=True), the default). Such a fact says "through_memory"; it is a
must-claim only because every reaching store resolved, and it assumes what
the IR tool states: no earlier undefined behaviour, no data race on the cell,
and callees that return normally. The same walk folds branch conditions that
read a cell holding one constant, so a guard on a stored capacity is seen; a
call of a helper that cannot return for the arguments it is given (a check
that exits for this capacity) ends the path like a call that never returns.

String contents (check(strings=True), on whenever loops=True unless turned
off): the IR tool tracks the bytes of one stack or heap object forward from
its creation and reports must string lengths (see extent_strings.h). They are
used for
  - strlen/wcslen-derived counts of memcpy/memmove ("string_count"), the
    output of sprintf/snprintf with the format "%s", and loops whose trip
    count is such a length ("string_bound" loop records);
  - the string copy calls themselves, result["strings"]: IR-only records like
    the loops, one per strcpy/stpcpy/strcat/strncpy/strncat call, their wcs*
    and wmem* counterparts and the _chk variants (string_verdicts()).
A claim that rests on string contents is made only in a context where the
site is reached on every execution ("facts_usable"): a hand-written length
check makes the site dead exactly when the length would overflow.

Plain loads and stores (check(accesses=True), on whenever loops=True unless
turned off): result["accesses"], IR-only records like the loops, one per
load/store with a claim (extent_accesses.h).
  must       the index is a finite set of constants, members that cannot
             reach the access with the index fixed to them are dropped, and
             every remaining one addresses bytes past the enclosing object
             (access_write_exceeds / access_read_exceeds) or before it
             (access_write_before_start / access_read_before_start).
  potential  the index derives from a libc numeric input (atoi, strtol, rand,
             a scanf cell) and the comparisons made on it leave an interval
             with out-of-bounds members (index_write_may_exceed, ...); each
             context carries the claim's wording as "statement".
"""
from collections import defaultdict
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
AST = ROOT / "build/size-bounds-joins"
TOOL = ROOT / "build/call-extents-joins"
APIS = {"sprintf", "snprintf", "memcpy", "memmove"}
RAW = {"memcpy", "memmove", "memset"}
TIERS = ("must", "subobject", "potential")
CONTEXT_KINDS = ("exceeds", "joined_exceeds", "write_before_start", "read_before_start", "read_exceeds")
# Verdicts of a string copy call in one calling context (string_verdicts()).
STRING_KINDS = ("exceeds", "write_before_start", "dest_access_before_start", "read_before_start", "read_exceeds")
# The same verdict when the string lengths hold only where the strings were written at all.
UNWRITTEN = "_or_uninitialized_read"
# AST sites that are the same call as a string record.
STRING_SITES = {"strcpy", "strncpy"}
# What each kind claims, for comparison with a labelled weakness class.
KIND_CLASS = {
    "ast_exceeds_capacity": "write_overflow", "ast_under_direct_call": "write_overflow",
    "ast_exceeds_subobject": "write_overflow", "exceeds": "write_overflow", "joined_exceeds": "write_overflow",
    "crosses_subobject": "write_overflow", "loop_write_exceeds": "write_overflow",
    "write_before_start": "underwrite", "loop_write_before_start": "underwrite",
    "read_exceeds": "over_read", "loop_read_exceeds": "over_read",
    "read_before_start": "under_read", "loop_read_before_start": "under_read",
    # strcat/strncat first scan the destination: the certain access is that read.
    "dest_access_before_start": "under_read",
    # Plain loads and stores (extent_accesses.h).
    "access_write_exceeds": "write_overflow", "access_write_before_start": "underwrite",
    "access_read_exceeds": "over_read", "access_read_before_start": "under_read",
    "index_write_may_exceed": "write_overflow", "index_write_may_precede": "underwrite",
    "index_read_may_exceed": "over_read", "index_read_may_precede": "under_read",
}
KIND_CLASS.update({k+UNWRITTEN: v for k, v in list(KIND_CLASS.items())})


def inspect(job):
    """Sites of one unit from the cloned AST checker (write_checks.inspect is unchanged)."""
    unit, flags, cwd = job
    try:
        p = subprocess.run([str(AST), "--write-bounds", unit, *flags], cwd=cwd, capture_output=True, timeout=90)
    except subprocess.TimeoutExpired:
        return {"error": "timeout"}
    if p.returncode:
        return {"error": p.stderr.decode(errors="replace")[-1600:]}
    sites = [json.loads(line) for line in p.stdout.splitlines()]
    for s in sites:
        s["file"] = str((Path(cwd) / s["file"]).resolve())
        if s.get("function"): s["function"][0] = str((Path(cwd) / s["function"][0]).resolve())
        for group in s.get("under_direct_call", {}).get("callers", {}).values():
            for caller in group:
                caller[0] = str((Path(cwd) / caller[0]).resolve())
                if caller[3]: caller[3][0] = str((Path(cwd) / caller[3][0]).resolve())
    return {"sites": sites}


def site_kinds(site):
    """(kind, tier) claims of one AST site on its own."""
    if site.get("ir_unreachable"): return []
    under=site.get("under_direct_call",{})
    # Callers the IR shows can never execute are discounted (see check()).
    under=under.get("live",under)
    found=[]
    if site["status"]=="exceeds_capacity": found.append(("ast_exceeds_capacity","must"))
    if under.get("exceeds_capacity"): found.append(("ast_under_direct_call","must"))
    if site["status"]=="exceeds_subobject" or under.get("exceeds_subobject"): found.append(("ast_exceeds_subobject","subobject"))
    return found


def never_runs(site, placed):
    """Whether the IR shows that this AST site cannot execute.

    `placed` maps a source position to its call instructions (callee, constant
    length, can execute); only positions with a dead instruction are listed.
    Calls of one macro expansion share a position: a raw transfer of a known
    length is then identified by its callee and length.
    """
    group=placed.get((site["file"],site["line"],site["column"]))
    if not group: return False
    if not any(alive for _,_,alive in group): return True
    if site["api"] not in RAW or "min_write" not in site or site.get("max_write")!=site["min_write"]: return False
    count=int(site["min_write"])
    same=[(n,alive) for name,n,alive in group if name==site["api"]]
    return any(n==count and not alive for n,alive in same) and not any(alive and n in (count,None) for n,alive in same)


def not_emitted(function, where, api, code):
    """Whether clang emitted no instruction for the source call at `where`.

    `function` is [file, line, invisible to other units] of the function
    holding the call (None when unknown: nothing is concluded). `code` is the
    emitted_code() view of the IR. No call instruction that could be this call
    exists at the position (an inlined copy would count), and either
      - the function itself was emitted: the front end dropped the call (a
        folded arm, code after a jump, an unevaluated operand), or
      - no other unit can refer to the function and it was not emitted (an
        unused static function or closure: no emitted code refers to it). This
        needs every emitted function to be placed and one of them to be in the
        same file, which shows that positions of that file are comparable.
    A function that is visible to other units and not emitted here (inline, a
    template that is not instantiated) proves nothing. `api` None stands for
    any callee.
    """
    if not function: return False
    functions, files, present, complete = code
    names=present.get(tuple(where),())
    # A redirected or checked variant (__isoc99_..., __..._chk) still holds the name.
    if any(not name or api is None or api in name for name in names): return False
    if (function[0], function[1]) in functions: return True
    return bool(function[2] and complete and function[0] in files)


def emitted_code(report, cwd):
    """(function positions, their files, call position -> callee names, all functions placed) of an IR report."""
    def real(f): return str((Path(cwd)/f).resolve())
    present=defaultdict(set)
    for f,line,column,name in report.get("call_positions",[]): present[(real(f),line,column)].add(name)
    functions={(real(f),line) for f,line in report.get("functions",[])}
    return functions, {f for f,_ in functions}, present, bool(report.get("functions_complete"))


def strongest(tiers):
    for t in TIERS:
        if t in tiers: return t
    return None


def string_extents(kind, count, source, dest):
    """(elements written from the destination pointer, elements read from the source pointer).

    Lower bounds for one string copy call. `source` / `dest` are lower bounds
    of the two string lengths (0 when unknown), `count` the element count of a
    counted call (None when unknown). A written extent of None is unknown.
      c  strcpy:  the string and its terminator
      n  strncpy: exactly `count` elements (the rest is padded)
      a  strcat:  from the end of the destination string
      A  strncat: at most `count` source elements, then always a terminator
      m  wmemcpy/wmemmove: `count` elements both ways
    """
    if kind=="c": return source+1, source+1
    if kind=="n": return count, 0 if count is None else min(source+1,count)
    if kind=="a": return dest+source+1, source+1
    if kind=="A": return dest+min(source,count or 0)+1, min(source+1,count or 0)
    return count, count or 0


def string_verdicts(site):
    """Fill in the verdicts of every context of one IR string copy record.

    exceeds                  the write ends past the destination object
    write_before_start       the destination pointer is before its object and
                             at least one element is written
    dest_access_before_start the same for strcat/strncat, whose first access
                             is the scan of the destination
    read_before_start        the source pointer is before its object and at
                             least one element is read
    read_exceeds             the read ends past the source object (a source
                             that is not terminated inside it)
    Each is a must-claim for this context. Pointer positions and constant
    counts need nothing else; string lengths and length-derived counts are
    used only where "facts_usable" says the call is reached on every
    execution. "<verdict>_if_initialized" is the weaker claim that rests on
    lengths of strings written on some paths only (tier "potential").
    """
    kind, width = site["kind"], site["width"]
    for c in site["contexts"]:
        dest=c["pointers"].get("0",{}); source=c["pointers"].get("1",{})
        usable=bool(c.get("facts_usable"))
        def verdicts(weak):
            def length(key):
                f=c.get(key) if usable else None
                if not f: return 0
                return f["if_initialized"]["min"] if weak and "if_initialized" in f else f["min"]
            count=c.get("count")
            sc=c.get("string_count") if usable else None
            if count is None and sc and (weak or sc["basis"]=="must"): count=sc["value"]
            written,read=string_extents(kind,count,length("source_length"),length("dest_length"))
            room=dest.get("allocation_remaining"); held=source.get("allocation_remaining")
            before=bool(dest.get("before_allocation")) and (written or 0)>=1
            return dict(exceeds=room is not None and written is not None and written*width>room,
                        write_before_start=before and kind not in "aA",
                        dest_access_before_start=before and kind in "aA",
                        read_before_start=bool(source.get("before_allocation")) and read>=1,
                        read_exceeds=held is not None and read*width>held), written, read
        must,written,read=verdicts(False)
        weak,_,_=verdicts(True)
        c.update(must, written_elements=written, read_elements=read)
        for k in STRING_KINDS: c[k+"_if_initialized"]=bool(weak[k] and not must[k])
        c["tier"]=("must" if any(must.values()) else
                   "potential" if any(c[k+"_if_initialized"] for k in STRING_KINDS) else None)
    return site


def plain_name(api):
    """strcpy for __strcpy_chk: the name the source spells."""
    return api[2:-4] if api.startswith("__") and api.endswith("_chk") else api


def facts(result):
    """Every reported fact: dict(where=(file,line), kind, tier, origin, callers, through_memory).

    `through_memory`: the pointer the fact measures was read from a memory
    cell on the way (always False for AST facts).

    Works on check() results of this module and of the original call_extents
    (whose sites and contexts carry no tier: all of its claims are its own
    "must", under its closest-subobject policy).
    """
    found=[]
    def add(file,line,kind,tier,origin,callers=None,stored=False):
        found.append(dict(where=(file,line),kind=kind,tier=tier,origin=origin,callers=callers,through_memory=bool(stored)))
    for s in result.get("sites",[]):
        for kind,tier in site_kinds(s): add(s["file"],s["line"],kind,tier,"ast")
    for s in result.get("calls",[]):
        for c in s["contexts"]:
            for kind in CONTEXT_KINDS:
                stored=c.get("source_through_memory") if kind.startswith("read") else c.get("destination_origin",{}).get("through_memory")
                if c.get(kind): add(*s["where"][:2],kind,"must","call",c["callers"],stored)
            if c.get("crosses_subobject"): add(*s["where"][:2],"crosses_subobject","subobject","call",c["callers"])
            for kind in ("exceeds","read_exceeds"):
                if c.get(kind+"_if_initialized"): add(*s["where"][:2],kind+UNWRITTEN,"potential","call",c["callers"])
    for s in result.get("loops",[]):
        access="write" if s["access"]=="store" else "read"
        for c in s["contexts"]:
            tier=c.get("tier") or "must"
            tail=UNWRITTEN if tier=="potential" else ""
            if c["exceeds"]: add(*s["where"][:2],"loop_"+access+"_exceeds"+tail,tier,"loop",c["callers"],c.get("through_memory"))
            if c["before_start"]: add(*s["where"][:2],"loop_"+access+"_before_start"+tail,tier,"loop",c["callers"],c.get("through_memory"))
    for s in result.get("accesses",[]):
        access="write" if s["access"]=="store" else "read"
        for c in s["contexts"]:
            if c.get("tier")=="must":
                if c["exceeds"]: add(*s["where"][:2],"access_"+access+"_exceeds","must","access",c["callers"],c.get("through_memory"))
                if c["before_start"]: add(*s["where"][:2],"access_"+access+"_before_start","must","access",c["callers"],c.get("through_memory"))
            elif c.get("tier")=="potential":
                if c["exceeds"]: add(*s["where"][:2],"index_"+access+"_may_exceed","potential","access",c["callers"],c.get("through_memory"))
                if c["before_start"]: add(*s["where"][:2],"index_"+access+"_may_precede","potential","access",c["callers"],c.get("through_memory"))
    for s in result.get("strings",[]):
        for c in s["contexts"]:
            for kind in STRING_KINDS:
                stored=c["pointers"].get("1" if kind.startswith("read") else "0",{}).get("through_memory")
                # The AST site of this very call already makes the claim: one fact per call.
                if c.get(kind) and not (kind=="exceeds" and s.get("ast_claims_overflow")):
                    add(*s["where"][:2],kind,"must","string",c["callers"],stored)
                if c.get(kind+"_if_initialized"): add(*s["where"][:2],kind+UNWRITTEN,"potential","string",c["callers"],stored)
    return found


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
        if all(s.get("ir_unreachable") for s in group):
            # No call instruction of this site can execute.
            out["status"]="unreachable_site"
            continue
        if len(group)!=1 or len(ir[where])!=1:
            out["status"]="missing_or_ambiguous_site"
            continue
        s, r = group[0], ir[where][0]
        out.update(status="matched", capped=r["capped"], direct_callers=r["direct_callers"],
                   unavoidable_block=r["unavoidable_block"])
        raw=where[3] in RAW
        for fact in r["contexts"]:
            ptrs=fact["pointers"]
            alloc=ptrs.get("0",{}).get("allocation_remaining")
            cap=s.get("remaining_bytes")
            # Raw byte transfers are bounded by the enclosing object; string
            # builders by the closest subobject. A containing allocation need
            # not end at that subobject: it is an upper bound only, never
            # proof that a write fits.
            obj=s.get("whole_bytes") if raw else cap
            sizes=[n for n in (alloc,obj) if n is not None]
            bound=min(sizes) if sizes else None
            # A dominating strlen(source) test that no resolved constant-string
            # origin passes: the site cannot run in this context at all.
            gone=bool(fact.get("source_length_guard_excludes_origins"))
            opened=[]
            lower=None
            # String contents count only where the call is reached on every execution.
            usable=bool(fact.get("facts_usable"))
            counted=fact.get("string_count") if usable else None
            text=fact.get("source_length") if usable and fact.get("format_is_one_string") else None
            def printed(weak):
                """Bytes the format "%s" writes: the string and its terminator, cut to the size."""
                if not text: return None
                n=text["if_initialized"]["min"]+1 if weak and "if_initialized" in text else text["min"]+1
                if where[3]=="sprintf": return n
                size=fact.get("size")
                if size is None and counted and (weak or counted["basis"]=="must"): size=counted["value"]
                return None if size is None else min(size,n)
            maybe=None
            if where[3]=="sprintf":
                if "min_write" in s:
                    lower=int(s["min_write"])
                    for arg in s.get("open_operands",[]):
                        info=ptrs.get(str(arg["argument"]),{})
                        opened.append({**arg,**info})
                        if "literal_bytes" in info:
                            lower+=max(0,info["literal_bytes"]-arg["floor"])
            elif where[3]=="snprintf":
                # The AST lower bound already accounts for the size argument.
                if "min_write" in s: lower=int(s["min_write"])
            else:
                lower=fact.get("count")
                # A count that exact string lengths fix (strlen(s)*sizeof(*s), ...).
                if lower is None and counted:
                    if counted["basis"]=="must": lower=counted["value"]
                    else: maybe=counted["value"]
            if where[3] in ("sprintf","snprintf"):
                sure,maybe=printed(False),printed(True)
                if sure is not None: lower=max(lower or 0,sure)
                if maybe is not None and lower is not None and maybe<=lower: maybe=None
            record=dict(callers=fact["callers"],allocation_remaining=alloc,
                                        open_strings=opened,count_lower=lower,
                                        destination_origin={k:v for k,v in ptrs.get("0",{}).items() if k!="allocation_remaining"},
                                        exceeds=not gone and bound is not None and lower is not None and lower>bound)
            # Independent of the destination capacity: a pointer that starts before
            # its object, and a transfer longer than the source allocation.
            source=ptrs.get("1",{}) if where[3] in ("memcpy","memmove") else {}
            record.update(write_before_start=None if gone else ptrs.get("0",{}).get("before_allocation"),
                          read_before_start=None if gone else source.get("before_allocation"),
                          read_exceeds=False,source_through_memory=bool(source.get("through_memory")))
            if gone:
                record["source_length_guard_excludes_origins"]=True
                # Without a caller nothing was assumed: the site never runs.
                if not fact["callers"]: s["ir_unreachable"]=True
            # The transfer length is this call's IR constant, else its AST lower bound.
            moved=lower if lower is not None or "min_write" not in s else int(s["min_write"])
            if source.get("allocation_remaining") is not None and moved is not None and not gone:
                record["read_exceeds"]=moved>source["allocation_remaining"]
            # The same two claims for a length that holds only where the string was written at all.
            record["exceeds_if_initialized"]=bool(not gone and maybe is not None and bound is not None and maybe>bound and not record["exceeds"])
            record["read_exceeds_if_initialized"]=bool(not gone and maybe is not None and not record["read_exceeds"] and
                                                       source.get("allocation_remaining") is not None and maybe>source["allocation_remaining"])
            if counted: record["string_count"]=counted
            crossing=lower
            if combined_counts and where[3] in ("memcpy","memmove"):
                lo=int(s["min_write"]) if "min_write" in s else None
                hi=int(s["max_write"]) if "max_write" in s else None
                conflict=lower is not None and ((lo is not None and lower<lo) or (hi is not None and lower>hi))
                # The AST interval belongs to this exact call, independent of
                # its caller. The allocation belongs only to this IR context.
                joined=None if conflict else lower if lower is not None else lo
                record.update(ast_lower=lo,ast_upper=hi,count_conflict=conflict,joined_lower=joined,
                              joined_exceeds=not gone and bound is not None and joined is not None and joined>bound)
                crossing=joined
            # Leaves the closest member or row, not shown to leave the object.
            record["crosses_subobject"]=bool(raw and not gone and cap is not None and crossing is not None and crossing>cap
                                             and not record["exceeds"] and not record.get("joined_exceeds"))
            record["tier"]=("must" if any(record.get(k) for k in CONTEXT_KINDS) else
                            "subobject" if record["crosses_subobject"] else
                            "potential" if record["exceeds_if_initialized"] or record["read_exceeds_if_initialized"] else None)
            out["contexts"].append(record)
    return matches


def check(files, flags, cwd, *, with_sites=False, combined_counts=False, loops=False, memory=True, strings=None, accesses=None):
    """`memory=False` turns off everything that reads memory cells in the IR tool (--no-memory).

    `strings`: string contents in the IR tool (see the module text). None, the
    default, follows `loops`: with loops=False the result is what it was
    before string contents existed. When on, result["strings"] lists the
    string copy calls with their verdicts.

    `accesses`: plain loads and stores (see the module text), None follows
    `loops` as well. When on, result["accesses"] lists the records with a
    claim and result["access_stats"] what was examined.
    """
    if strings is None: strings=loops
    if accesses is None: accesses=loops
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
    counted=[]
    emitted=[]
    stopped=[]
    texts=[]
    plain=[]
    stats={}
    def result(status,calls):
        for s in sites: s["tier"]=strongest({t for _,t in site_kinds(s)})
        row=dict(status=status,calls=calls)
        if loops: row["loops"]=counted
        if strings: row["strings"]=texts
        if accesses: row["accesses"]=plain; row["access_stats"]=stats
        if with_sites:
            row["sites"]=sites
            # Every IR call record, matched to an AST site or not.
            row["ir_calls"]=[[*r["where"],r["api"]] for r in emitted]
            # Calls the IR tool judged unable to return for the arguments they pass: [file, line, column].
            row["guard_stops"]=stopped
            # The IR call records themselves (per context: pointers, count, string facts).
            row["ir_sites"]=emitted
        return row
    candidate=any(s["api"] in APIS for s in sites)
    # The IR is also what shows that a warned AST-only site never executes.
    if not loops and not strings and not accesses and not candidate and not any(site_kinds(s) for s in sites): return result("no_ast_candidate",[])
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
            report=json.loads(run([TOOL,"--report",*([] if memory else ["--no-memory"]),*([] if strings else ["--no-strings"]),
                                   *([] if accesses else ["--no-accesses"]),ssa]).stdout)
        except subprocess.CalledProcessError as e:
            return dict(status="failed",error=e.stderr.decode(errors="replace")[-1600:],calls=[])
        except (OSError,subprocess.TimeoutExpired) as e:
            return dict(status="failed",error=str(e),calls=[])
    emitted.extend(report["sites"])
    stopped.extend([str((Path(cwd)/f).resolve()),line,column] for f,line,column in report.get("guard_stops",[]))
    placed=defaultdict(list)
    for f,line,column,name,length,alive in report["dead_calls"]:
        placed[(str((Path(cwd)/f).resolve()),line,column)].append((name,length,alive))
    dead={k for k,group in placed.items() if not any(alive for _,_,alive in group)}
    code=emitted_code(report,cwd)
    for s in sites:
        if never_runs(s,placed): s["ir_unreachable"]=True
        elif not_emitted(s.get("function"),(s["file"],s["line"],s["column"]),s["api"],code):
            s["ir_unreachable"]=s["not_emitted"]=True
        under=s.get("under_direct_call")
        if under and "callers" in under:
            # A caller is a call of a user function: any instruction at its position will do.
            under["live"]={status:sum(tuple(c[:3]) not in dead and not not_emitted(c[3],c[:3],None,code) for c in group)
                           for status,group in under["callers"].items()}
    # Counted-loop loads and stores need no AST site; lines are IR debug locations.
    if loops:
        counted.extend(report["loops"])
        for s in counted:
            for c in s["contexts"]:
                # A trip count from a string written on some paths only is no must-claim.
                c["tier"]=("must" if c.get("basis","must")=="must" else "potential") if c["exceeds"] or c["before_start"] else None
    if strings:
        # A site in front of which a length check always fails (decided by
        # exact string lengths, no caller assumed) never executes.
        gone={(str((Path(cwd)/r["where"][0]).resolve()),r["where"][1],r["where"][2],plain_name(r["api"]))
              for r in [*emitted,*report.get("strings",[])] if r.get("never_runs")}
        for s in sites:
            if (s["file"],s["line"],s["column"],s["api"]) in gone: s["ir_unreachable"]=s["length_check_excludes"]=True
    calls=corroborate(sites,emitted,cwd,combined_counts=combined_counts)
    for r in emitted: r["where"][0]=str((Path(cwd)/r["where"][0]).resolve())
    if strings:
        # String copy calls need no AST site either. Where the AST has this
        # very call and already claims the overflow, the record says so.
        twins=defaultdict(list)
        for s in sites:
            if s["api"] in STRING_SITES: twins[(s["file"],s["line"],s["column"],s["api"])].append(s)
        for r in report.get("strings",[]):
            r["where"][0]=str((Path(cwd)/r["where"][0]).resolve())
            twin=twins.get((*r["where"],plain_name(r["api"])),[])
            if len(twin)==1:
                r["ast_status"]=twin[0]["status"]
                r["ast_claims_overflow"]=any(k in ("ast_exceeds_capacity","ast_under_direct_call") for k,_ in site_kinds(twin[0]))
            string_verdicts(r)
            if r.get("never_runs"):
                # Decided with no caller assumed, so it holds in every calling context.
                for c in r["contexts"]:
                    c.update({k:False for k in STRING_KINDS},tier=None,**{k+"_if_initialized":False for k in STRING_KINDS})
            texts.append(r)
    if accesses:
        stats.update(report.get("access_stats",{}))
        for r in report.get("accesses",[]):
            r["where"][0]=str((Path(cwd)/r["where"][0]).resolve())
            plain.append(r)
    return result("checked" if loops or strings or accesses or candidate else "no_ast_candidate",calls)
