"""Read-only Debian benchmark frontend. Compile IR; do not execute target binaries."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys
from time import monotonic
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from frontend import load
from engine import Analysis
from leesa import validate


def rule(function, kind, index=None):
    r = dict(function=function, kind=kind)
    if index is not None:
        r["index"] = index
    return r


def endpoints(row):
    g = row["gt"]
    return tuple((g[k]["file"], g[k]["line"]) for k in ("src", "sink"))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--db-include", required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--search",choices=["dfs","coverage","guided"],default="dfs")
    parser.add_argument("--wide",action="store_true",help="60k states, depth 1024, 90 seconds")
    opts = parser.parse_args()
    if opts.output.exists(): parser.error("choose a new result file")
    tracer = ROOT.parent
    data = json.loads((tracer/"debian_infer_source_gt_bundle/metadata/debian_gt_infer_source_matched.json").read_text())["records"]
    read_lines = {}
    coverage = Counter()
    for row in data:
        valid = []
        for role in ("gt_source", "gt_sink"):
            c, = [item for item in row["source_contexts"] if item["role"] == role]
            p = Path(c.get("resolved_path") or "")
            if p not in read_lines:
                read_lines[p] = len(p.read_bytes().splitlines()) if p.is_file() else 0
            valid.append(0 < c["line"] <= read_lines[p])
        coverage[str(tuple(valid))] += 1
    results = dict(rows=len(data), labels=dict(Counter(r["gt"]["label"] for r in data)),
                   readable_in_range_endpoints=dict(coverage), targets=[])
    srcroot = tracer/"debian_source_refetch_20260514/sources"
    pilots = [
        ("vacation","vacation-3.3.3","vacation.c",["-DHAVE_PATHS_H","-I"+opts.db_include],
         "initialize",[rule("getenv","return_value")],[rule("system","pointee",0)]),
        ("printer-driver-foo2zjs-common","foo2zjs-20200505dfsg0","hbpldecode.c",[],
         "decode",[rule("fread","pointee",0),rule("fgetc","return_value")],[rule("malloc","argument",0)]),
        ("newmail","newmail-0.5","*.c",[],"add_default_folder",
         [rule("getenv","return_value")],[rule("snprintf","argument",3)])]
    for package,folder,pattern,flags,local,sources,sinks in pilots:
        root=srcroot/folder
        files=sorted(root.glob(pattern))
        rows=[r for r in data if r["package"]==package and all(root/f in files for f,_ in endpoints(r))]
        target=dict(package=package,files=[str(p) for p in files], flags=flags,
                    gt=[{"id":r["gt"]["exact_id"],"label":r["gt"]["label"]} for r in rows],runs=[])
        results["targets"].append(target)
        program=load(files,flags)
        def locus(site):
            fn,b,i=site
            ins=blocks[fn,b]["instructions"][i]
            p=Path(ins.get("directory",""))/ins.get("file","")
            if not p.is_absolute():
                p=Path.cwd()/p
            return str(p),ins.get("line")
        blocks={(fn,b["id"]):b for fn,v in program.items() for b in v["blocks"]}
        for entry in ("main",local):
            cfg=dict(entries=[entry],sources=sources,sinks=sinks)
            report=dict(config=cfg)
            target["runs"].append(report)
            try: validate(program,cfg)
            except ValueError as e:
                report["configuration_rejected"]=str(e); continue
            limits=SimpleNamespace(search=opts.search,max_states=60000 if opts.wide else 20000,
                                   timeout=90 if opts.wide else 60,max_depth=1024 if opts.wide else 512,max_recursion_depth=3,
                                   max_call_depth=64,max_loop_unroll=2,max_paths=32)
            before=monotonic()
            a=Analysis(program,cfg,limits); a.run()
            seconds=monotonic()-before
            srcs={locus(site) for site in a.src.values()}
            snks={locus(a.nodes[n]["site"]) for n in a.sinks}
            pairs={(locus(a.src[s]),locus(a.nodes[n]["site"])) for s,n,i in a.hits}
            observed=[]
            for row in rows:
                s,t=((str(root/f),l) for f,l in endpoints(row))
                observed.append(dict(id=row["gt"]["exact_id"],source_seen=s in srcs,sink_seen=t in snks,
                                     exact_flow=(s,t) in pairs))
            report.update(states=len(a.nodes),static_sites=len({tuple(n["site"]) for n in a.nodes}),
                          seconds=round(seconds,3),cuts=dict(a.cuts),approximations=dict(a.notes),
                          limits=vars(limits),gt_results=observed)
            print(package,entry,len(a.nodes),sum(x["exact_flow"] for x in observed),"/",len(rows),flush=True)
            del a
    opts.output.write_text(json.dumps(results,indent=2)+"\n")


if __name__=="__main__":
    main()
