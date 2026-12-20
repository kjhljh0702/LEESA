"""Fetch signed Jammy release-pocket development packages into a private sysroot."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess


PACKAGES = """
grass-dev=7.8.7-1 libgdal-dev libproj-dev libgeos-dev libgeos++-dev libpq-dev
libglu1-mesa-dev libgl-dev unixodbc-dev libsqlite3-dev
libsane-dev libgtk2.0-dev libglib2.0-dev libgdk-pixbuf-2.0-dev libpango1.0-dev
libatk1.0-dev libcairo2-dev libharfbuzz-dev libfreetype-dev libfontconfig-dev
libgimp2.0-dev libgegl-dev libbabl-dev libtiff-dev liblcms2-dev
libjpeg-dev libjpeg-turbo8-dev libgsl-dev libcfitsio-dev
coinor-libcoinutils-dev coinor-libosi-dev coinor-libclp-dev
libpcre3-dev libpcre2-dev libffi-dev zlib1g-dev libfribidi-dev libthai-dev
libdatrie-dev libgraphite2-dev uuid-dev libpixman-1-dev libpng-dev libbrotli-dev
libxcb-render0-dev libxcb-shm0-dev libxrender-dev libxext-dev libx11-dev
libxft-dev libmount-dev libblkid-dev libxcomposite-dev libxdamage-dev libxfixes-dev
libxi-dev libxrandr-dev libxcursor-dev libxinerama-dev libexpat1-dev
libepoxy-dev libjson-glib-dev liblzma-dev libselinux1-dev libsepol-dev r-base-core
""".split()

HEADER_PACK = """libmotif-dev libxaw7-dev libxmu-dev libxpm-dev libasound2-dev
libsdl1.2-dev libfltk1.3-dev libcups2-dev libxmu-headers libgc-dev
libgmp-dev tk8.6-dev tcl8.6-dev libcorosync-common-dev libcmap-dev""".split()

BUILD_PACK = """xaw3dg-dev xaw3dg libatopology-dev libplib-dev libqb-dev
libgtk-3-dev libfftw3-dev libraw-dev wcslib-dev libconfig-dev libexiv2-dev
libgtkmm-3.0-dev libglibmm-2.4-dev libsigc++-2.0-dev libatkmm-1.6-dev
libcairomm-1.0-dev libpangomm-1.4-dev libatk-bridge2.0-dev
libwayland-dev libxkbcommon-dev libepoxy-dev libgraphicsmagick1-dev
libcap-dev libcap2 libev-dev libev4 libdlm-dev libxml2-dev librsvg2-dev
libiptcdata0-dev libpaper-dev""".split()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory",type=Path)
    modes=parser.add_mutually_exclusive_group()
    modes.add_argument("--focal-target-deps",action="store_true",help="private host-compatible SDK for ToME and MiniDLNA configure probes")
    modes.add_argument("--focal-gettext",action="store_true",help="prepare a separate host-compatible gettext tools directory")
    modes.add_argument("--header-pack",action="store_true",help="supplementary SDK; use its own fresh directory")
    modes.add_argument("--build-pack",action="store_true",help="additional build dependencies; use a separate directory")
    modes.add_argument("--mail-headers",action="store_true",help="release mail library and plugin API headers for package-only builds")
    modes.add_argument("--legacy-build-deps",action="store_true",help="release YAML and Dia build dependencies for the remaining legacy packages")
    modes.add_argument("--mingw-headers",action="store_true",help="Windows x86-64 C/C++ target headers for Juliet static IR")
    modes.add_argument("--mingw32-headers",action="store_true",help="32-bit Windows C/C++ target headers")
    opts=parser.parse_args()
    suite="focal" if opts.focal_gettext or opts.focal_target_deps else "jammy"
    requested=(("""libjansson-dev libjansson4 libboost-system1.71-dev libboost-filesystem1.71-dev
                libboost-filesystem1.71.0 libboost-system1.71.0 autopoint libavformat-dev libavcodec-dev
                libswresample-dev libavutil-dev libavformat58 libavcodec58 libswresample3 libavutil56
                libid3tag0-dev libexif-dev libflac-dev libogg-dev libvorbis-dev
                libid3tag0 libexif12 libflac8 libogg0 libvorbis0a libvorbisenc2 libvorbisfile3
                libjpeg-turbo8-dev libjpeg-turbo8 libgme0 libopenmpt0 libchromaprint1
                libbluray2 libssh-gcrypt-4 libaom0 libcodec2-0.9 libgsm1 libshine3 libsnappy1v5
                libva-drm2 libva-x11-2 libva2 libvdpau1 libx264-155 libx265-179 libxvidcore4
                libzvbi-common libzvbi0 ocl-icd-libopencl1""").split()
               if opts.focal_target_deps else ["gettext","libcroco3"] if opts.focal_gettext else
               ["mingw-w64-common","mingw-w64-x86-64-dev","g++-mingw-w64-x86-64-posix"]
               if opts.mingw_headers else
               ["mingw-w64-common","mingw-w64-i686-dev","g++-mingw-w64-i686-posix"]
               if opts.mingw32_headers else
               ["libmailutils-dev=1:3.14-1","exim4-dev"] if opts.mail_headers else
               ["libyaml-dev","libyaml-0-2","intltool","libart-2.0-dev","libart-2.0-2","libpopt-dev","libpopt0",
                "libltdl-dev","libltdl7","libtool","libglib2.0-dev-bin"]
               if opts.legacy_build_deps else BUILD_PACK if opts.build_pack else HEADER_PACK if opts.header_pack else PACKAGES)
    root=opts.directory.resolve()
    if '"' in str(root) or "\n" in str(root): parser.error("unsupported path")
    for sub in ("debs","sysroot","lists/partial","empty","cache"):
        (root/sub).mkdir(parents=True,exist_ok=True)
    cfg=root/"apt.conf"
    cfg.write_text(f'''Dir::Etc::Parts "{root}/empty";
Dir::Etc::main "/dev/null";
Dir::Etc::sourcelist "{root}/sources.list";
Dir::Etc::sourceparts "{root}/empty";
Dir::State::lists "{root}/lists";
Dir::State::status "/dev/null";
Dir::Cache "{root}/cache";
APT::Architecture "amd64";
Acquire::Languages "none";
Acquire::Retries "1";
Acquire::http::Timeout "12";
Acquire::https::Timeout "12";
''')
    sources=root/"sources.list"
    line=("deb [arch=amd64 signed-by=/usr/share/keyrings/ubuntu-archive-keyring.gpg] "
          f"https://archive.ubuntu.com/ubuntu {suite} main universe\n")
    if sources.exists() and sources.read_text()!=line: parser.error("use a separate directory for each suite")
    sources.write_text(line)
    env=dict(os.environ,APT_CONFIG=str(cfg),LC_ALL="C")
    def apt(*args):
        subprocess.run(["apt-get",*args],cwd=root/"debs",env=env,check=True,timeout=300)
    if not list((root/"lists").glob("*_InRelease")): apt("update")
    apt("download",*requested)
    receipt=[]
    seen=set()
    for deb in sorted((root/"debs").glob("*.deb")):
        name,ver,arch=[subprocess.check_output(["dpkg-deb","-f",str(deb),field],text=True).strip()
                       for field in ("Package","Version","Architecture")]
        if not any(i.split("=")[0]==name and ("=" not in i or i.split("=",1)[1]==ver) for i in requested):
            raise ValueError("unexpected package in private cache: "+name)
        if name in seen or arch not in ("amd64","all"):
            raise ValueError("duplicate package or unexpected architecture: "+name+" "+arch)
        seen.add(name)
        meta=subprocess.check_output(["apt-cache","show",name+"="+ver],env=env,text=True)
        digest=hashlib.sha256(deb.read_bytes()).hexdigest()
        if "SHA256: "+digest not in meta.splitlines(): raise ValueError("archive digest mismatch: "+name)
        # dpkg-deb -x only unpacks data; no maintainer scripts or target programs run.
        subprocess.run(["dpkg-deb","-x",str(deb),str(root/"sysroot")],check=True)
        receipt.append(dict(package=name,version=ver,arch=arch,sha256=digest))
    if len(receipt)!=len(requested): raise ValueError("incomplete or duplicated archive set")
    (root/"packages.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(len(receipt),"verified packages:",root/"packages.json")


if __name__=="__main__": main()
