"""Independent GCC compile-only diagnostics, scored at the very same Debian sink line."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
import json
from pathlib import Path
import subprocess
import tempfile

from write_extent_audit import sha
from write_checks import diagnose


def shadow_flags(root, path, flags, stage):
    where = flags.index("-ivfsoverlay")
    overlay = json.loads(Path(flags[where+1]).read_text())
    if overlay.get("version") != 0 or overlay.get("use-external-names") is not False:
        raise ValueError("unsupported overlay type")
    replacements = {}
    for item in overlay["roots"]:
        if item["type"] != "file":
            raise ValueError("not a flat file overlay")
        name = Path(item["name"])
        if root in name.parents:
            replacements[name] = Path(item["external-contents"]).resolve(strict=True)
    # Only materialize directory entries along overridden paths. All leaf files
    # are read-only inputs to the compiler; no target build scripts are used.
    branches = {d for p in replacements for d in p.parents if d == root or root in d.parents}
    # A quoted "../config.h" from src/ must walk up inside the shadow, not
    # through a symlinked src/ directory back into the unconfigured tree.
    branches.update(d for d in path.parents if d == root or root in d.parents)
    def populate(src, dst):
        dst.mkdir()
        children = set(src.iterdir()) if src.is_dir() else set()
        children.update(p for p in replacements.keys() | branches if p.parent == src)
        for child in children:
            dest = dst / child.name
            if child in replacements:
                dest.symlink_to(replacements[child])
            elif child in branches:
                populate(child,dest)
            else:
                dest.symlink_to(child)
    populate(root, stage)
    def translate(f):
        for prefix in ("-isystem","-I","-iquote"):
            if f.startswith(prefix):
                folder=Path(f[len(prefix):])
                if folder == root or root in folder.parents:
                    return prefix + str(stage / folder.relative_to(root))
        return f
    clean=[translate(f) for f in flags[:where]+flags[where+2:]]
    clean.append("-ffile-prefix-map="+str(stage)+"="+str(root))
    replay=stage/path.relative_to(root)
    cc="clang-10" if path.suffix==".c" else "clang++-10"
    def pre(cwd, src, opts):
        return subprocess.run([cc,*opts,"-E","-P",str(src)],cwd=cwd,capture_output=True,timeout=45)
    a,b=pre(root,path,flags),pre(stage,replay,clean)
    if a.returncode or b.returncode or a.stdout!=b.stdout:
        raise ValueError("preprocessed source differs or could not compile")
    return clean,replay


def compile_unit(unit):
    path, flags = Path(unit["file"]), list(unit["flags"])
    if sha(path) != unit["sha256"]:
        raise ValueError("source changed since Clang audit")
    root=Path(unit["cwd"])
    with tempfile.TemporaryDirectory() as tmp:
        stage=Path(tmp)/"tree"
        cwd=root
        if "-ivfsoverlay" in flags:
            try:
                flags,path=shadow_flags(root,path,flags,stage)
            except (ValueError,OSError,subprocess.TimeoutExpired) as e:
                return {"status":"overlay_not_verified","reason":str(e)}
            cwd=stage
        result=diagnose(path,flags,cwd)
        if cwd==stage:
            result["verified_clang_preprocessing"]=True
            for site in result.get("warnings",[])+result.get("format_security",[]):
                f=Path(site[0])
                if stage in f.parents:
                    site[0]=str(root / f.relative_to(stage))
        return result




def save_ledger(out, rows):
    fields = ("package","alarm","gt","qualifier","source_check","search_ran","flow_status",
              "assessment","caller_exceeds","caller_fits","gcc_status","gcc_warnings","gcc_format_security","previously_lost")
    with (out/"ledger.tsv").open("w",newline="") as stream:
        w=csv.DictWriter(stream,fieldnames=fields,extrasaction="ignore",delimiter="\t")
        w.writeheader()
        for r in rows:
            w.writerow(dict(r,gcc_warnings=";".join(r.get("gcc_warnings",()))))


def review(source, out):
    units=json.loads((source/"builds.json").read_text())
    rows=json.loads((source/"alarms.json").read_text())
    if len({u["file"] for u in units})!=len(units):
        raise ValueError("ambiguous build flags for one sink file")
    with ThreadPoolExecutor(4) as pool:
        results=dict(zip((u["file"] for u in units),pool.map(compile_unit,units)))
    for r in rows:
        if "calls" not in r:
            r["gcc_status"]="not_in_compiled_write_cohort"
            continue
        unit=results[r.get("unit",r["file"])]
        r["gcc_status"]=unit["status"]
        r["gcc_warnings"]=sorted({opt for f,n,opt in unit.get("warnings",[]) if (f,n)==(r["file"],r["line"])})
        r["gcc_format_security"]=any((f,n)==(r["file"],r["line"]) for f,n,_ in unit.get("format_security",[]))
    new=[r for r in rows if r.get("gcc_warnings")]
    formats=[r for r in rows if r.get("gcc_format_security")]
    def prior(r):
        return r["flow_status"]=="exact_flow" or bool(r.get("gcc_warnings"))
    extra=[r for r in formats if not prior(r)]
    summary=dict(parent_sha256=sha(source/"alarms.json"),source_rows=len(rows),
                 gcc=subprocess.check_output(["gcc","--version"],text=True).splitlines()[0],
                 translation_units=Counter(x["status"] for x in results.values()),
                 cohort_status=Counter(r["gcc_status"] for r in rows if r["assessment"]!="outside_write_cohort"),
                 warning_alarms=len(new), warning_distinct_sites=len({(r["file"],r["line"]) for r in new}),
                 warning_by_gt=Counter(r["gt"] for r in new),
                 warning_by_qualifier_and_gt=Counter((r["qualifier"] or "(untyped)")+"/"+str(r["gt"]) for r in new),
                 additional_over_exact_flow=Counter(r["gt"] for r in new if r["flow_status"]!="exact_flow"),
                 mixed_evidence_by_gt=Counter(r["gt"] for r in rows if r["flow_status"]=="exact_flow" or r.get("gcc_warnings")),
                 format_security=dict(exact_sink_by_gt=Counter(r["gt"] for r in formats),
                                      additional_over_prior_by_gt=Counter(r["gt"] for r in extra),
                                      additional_distinct_sites=len({(r["file"],r["line"]) for r in extra}),
                                      union_by_gt=Counter(r["gt"] for r in rows if prior(r) or r.get("gcc_format_security")),
                                      scope="compiler format-security warning; does not establish attacker control"),
                 previously_lost_with_warning=sum(r["previously_lost"] for r in new),
                 scope="possible destination overflow at exact sink line, independent of source; not a flow proof")
    out.mkdir(exist_ok=False,parents=True)
    for name,v in (("summary",summary),("alarms",rows),("compiler_receipts",results)):
        (out/(name+".json")).write_text(json.dumps(v,indent=2)+"\n")
    save_ledger(out,rows)
    print(json.dumps(summary,indent=2))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",type=Path)
    p.add_argument("out",type=Path)
    opt=p.parse_args()
    review(opt.source,opt.out)
