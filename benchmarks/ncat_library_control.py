"""Resolve a project I/O call by linking its real implementation, never by renaming the caller as input."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from compare_recovery import tally
from debian_corpus import DB, isolated, save, snapshot
from ordered_audit import sha
from paired_alarm_review import check_coordinates


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("standard","parent","out"):p.add_argument(k,type=Path)
    o=p.parse_args()
    rows=json.loads((o.parent/"alarms.json").read_text())
    gt={(g["package"],g["alarm_index"]):g for g in json.loads(DB.read_text())["records"]}
    if len(rows)!=405 or {(r["package"],r["alarm"]) for r in rows}!=gt.keys():raise ValueError("incomplete ledger")
    for r in rows:check_coordinates(r,gt[r["package"],r["alarm"]])
    pack=[r for r in rows if r["package"]=="nmap"]
    u,={Path(r[k][0]) for r in pack for k in ("source","sink")}
    root,={Path(r["root"]) for r in pack};core=u.with_name("ncat_core.c")
    make=u.parent/"Makefile.in"
    units,=[line[7:].split() for line in make.read_text().splitlines() if line.startswith("SRCS = ")]
    if u.name!="http.c" or not {u.name,core.name}<=set(units):raise ValueError("not in the NCAT source list")
    cfg=json.loads((o.standard/"summary.json").read_text())
    flags=json.loads((o.standard/"builds.json").read_text())[str(u)]["flags"]
    b=cfg["budget"];before=tally(rows)
    rep=dict(scope="two participating objects of the NCAT target; not its complete link",
             gt_sha256=sha(DB),parent_sha256=sha(o.parent/"alarms.json"),flags=flags,
             sources={str(s):sha(s) for s in (u,core,make)},ids=[r["alarm"] for r in pack])
    with tempfile.TemporaryDirectory() as d:
        d=Path(d);script,rep["worker_hashes"]=snapshot(d,cfg["backend"]);objs=[]
        for unit in (u,core):
            obj=d/(unit.stem+".bc");objs.append(obj)
            subprocess.run(["clang-10",*flags,"-O0","-Xclang","-disable-O0-optnone","-gline-tables-only","-emit-llvm",
                            "-c",unit,"-o",obj],cwd=root,check=True)
        rep["object_hashes"]={s.name:sha(s) for s in objs}
        for name,group in (("control",objs[:1]),("linked",objs)):
            bc=d/(name+".bc")
            subprocess.run(["llvm-link-10",*group,"-o",bc],check=True)
            syms=subprocess.check_output(["llvm-nm-10",bc],text=True).splitlines()
            kind,=[parts[-2] for s in syms if (parts:=s.split()) and parts[-1]=="fdinfo_recv"]
            if kind!=("U" if name=="control" else "T"):raise ValueError("wrapper definition not distinguished")
            a=isolated(dict(b,stage="analyze",objects=[str(bc)],memory_gib=b["worker_memory_gib"],
                            **{k:cfg[k] for k in ("backend","libc_models","guard_intervals","audit_intervals")},
                            dirent_inputs=True,immutable_formats=True,coordinates=[[r["source"],r["sink"]] for r in pack]),script)
            if not a["ok"] or len(a["rows"])!=len(pack):raise ValueError(str(a.get("error",a.get("status"))))
            rep[name]=a
    for i,r in enumerate(pack):
        a=rep["control"];b=rep["linked"]
        if a["stats"]["ran"]!=r["analysis_ran"] or any(a["rows"][i][k]!=r[k] for k in
            ("status","source_ir","sink_ir","source_rule","sink_rule","source_visited","sink_visited")):
            raise ValueError("parent not reproduced")
        r.update(b["rows"][i],analysis_ran=b["stats"]["ran"],partial_target="ncat_http_core")
    rep.update(before=before,after=tally(rows),without_search={})
    for r in rows:
        if not r["analysis_ran"]:
            statuses=rep["without_search"];statuses[r["status"]]=statuses.get(r["status"],0)+1
    o.out.mkdir(parents=True,exist_ok=False);save(o.out/"alarms.json",rows);save(o.out/"summary.json",rep)
    print(rep["before"],rep["after"],rep["without_search"])


if __name__=="__main__":main()
