"""Assemble already verified local header archives and generated package configurations."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def write(p,obj):
    p.write_text(json.dumps(obj,indent=2,sort_keys=True)+"\n")


def combine(packs,configs,out):
    out.mkdir(parents=True,exist_ok=False)
    pack=out/"pack"
    sysroot=pack/"sysroot"
    sysroot.mkdir(parents=True)
    dest=out/"configs"
    dest.mkdir()
    if len({(p/"sources.list").read_text() for p in packs})!=1:
        raise ValueError("different archive sources")
    combined={}
    for p in packs:
        expected={r["sha256"]:r for r in json.loads((p/"packages.json").read_text())}
        archives={digest(d):d for d in (p/"debs").glob("*.deb")}
        if archives.keys()!=expected.keys(): raise ValueError("archive inventory mismatch: "+str(p))
        for sha,d in sorted(archives.items()):
            r=expected[sha]
            if r["package"] in combined:
                if combined[r["package"]]!=r: raise ValueError("conflicting package version")
                continue
            subprocess.run(["dpkg-deb","-x",str(d),str(sysroot)],check=True)
            combined[r["package"]]=r
    write(pack/"packages.json",[combined[k] for k in sorted(combined)])
    chosen={}
    for p in configs:
        for name,r in json.loads((p/"configs.json").read_text()).items():
            if Path(name).name!=name or name in (".","..",""): raise ValueError("invalid release")
            if not r["returncode"] and r["files"]: chosen[name]=(p,r)
    for name,(p,r) in chosen.items():
        for path,sha in r["files"].items():
            if Path(path).is_absolute() or ".." in Path(path).parts: raise ValueError("invalid header path")
            src=p/name/path
            if digest(src)!=sha: raise ValueError("generated header mismatch: "+str(src))
            dst=dest/name/path
            dst.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(src,dst)
    write(dest/"configs.json",{n:r for n,(p,r) in chosen.items()})
    write(out/"provenance.json",dict(archives={str(p):digest(p/"packages.json") for p in packs},
          config_receipts={str(p):digest(p/"configs.json") for p in configs},
          selected_configs={name:str(p) for name,(p,r) in chosen.items()}))
    print(len(combined),"archives,",len(chosen),"successful whole-release configurations")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    p.add_argument("--pack",type=Path,action="append",required=True)
    p.add_argument("--configs",type=Path,action="append",required=True,
                   help="last successful receipt for a release wins, never mix individual headers")
    o=p.parse_args()
    combine(o.pack,o.configs,o.output)
