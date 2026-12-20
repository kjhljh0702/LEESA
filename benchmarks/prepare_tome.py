"""Restore a release containing both original GT paths without modifying the corpus."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
from urllib.request import urlopen

VERSION="2.4~0.git.2015.12.29-1.2"
EXPECTED={"src/util.cc":"ae0d964524614483976294dd839723a7acccf5e6aab3e9fcc00efb0ac10c6ffc",
          "src/z-form.c":"531b2fffb9dbd31b39a556dcb18dbd376c87db124fc7006fb0d6a8d721afeac8"}
ARCHIVE="https://archive.debian.org/debian/pool/non-free/t/tome/"


def verified(root):
    return all((root/k).is_file() and hashlib.sha256((root/k).read_bytes()).hexdigest()==v
               for k,v in EXPECTED.items())


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path)
    d=p.parse_args().directory.resolve()
    d.mkdir(parents=True,exist_ok=False)
    dsc="tome_"+VERSION+".dsc"
    def fetch(name):
        with urlopen(ARCHIVE+name,timeout=45) as response:
            data=response.read()
        (d/name).write_bytes(data)
        return data
    spec=fetch(dsc).decode()
    entries=re.findall(r"^ ([0-9a-f]{64}) (\d+) (tome_[^/\s]+)$",spec,re.M)
    if {n for _,_,n in entries}!={"tome_"+VERSION+".diff.gz","tome_"+VERSION.rsplit("-",1)[0]+".orig.tar.gz"}:
        raise ValueError("unexpected Debian source manifest")
    for sha,size,name in entries:
        raw=fetch(name)
        if len(raw)!=int(size) or hashlib.sha256(raw).hexdigest()!=sha:
            raise ValueError("source archive hash mismatch: "+name)
    root=d/"source"
    subprocess.run(["dpkg-source","-x",str(d/dsc),str(root)],cwd=d,check=True)
    if not verified(root): raise ValueError("endpoint source differs from Debian Sources checksums")
    print("verified both endpoint files:",root)


if __name__=="__main__": main()
