"""Generate real project headers in an offline, isolated copy of each release."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess


# (configuration command, generated include name -> package-relative name).
RECIPES = {
    "ispell-3.4.02": ("ln -sf local.h.linux local.h && make config.h msgs.h",
                      {"config.h":"config.h","defhash.h":"defhash.h","local.h":"local.h","msgs.h":"msgs.h"}),
    "gv-3.7.4": ("sh configure && make -C src gv_class.h gv_spartan.h gv_widgetless.h gv_intern_res_unix.h gv-i18n.h",
                 {"src/"+f:"src/"+f for f in ("ac_config.h","gv_class.h","gv_spartan.h","gv_widgetless.h","gv_intern_res_unix.h","gv-i18n.h")}),
    "bubblewrap-0.6.1": ("sh configure --disable-man --disable-selinux",
                          {"config.h":"config.h"}),
    "nickle-2.91": ("autoreconf -fi && sh configure && make gram.h",
                    {"nickle/"+h:h for h in ("nickle-config.h","mem.h","ref.h","value.h","nickle.h","builtin.h",
                                             "builtin-namespaces.h","gram.h","memp.h","opcode.h","stack.h")}),
    "util-linux-2.37.2": ("sh configure --disable-all-programs --disable-nls",
                          {"config.h":"config.h"}),
    "rlwrap-0.43": ("autoreconf -fi && sh configure", {"config.h":"config.h"}),
    "dvbstreamer-2.1.0": (
        "autoconf --force -o configure.leesa configure.in && mkdir /tmp/host-ltdl && "
        "test -r /usr/lib/x86_64-linux-gnu/libltdl.so.7 && "
        "ln -s /usr/lib/x86_64-linux-gnu/libltdl.so.7 /tmp/host-ltdl/libltdl.so && "
        'LDFLAGS="-L/tmp/host-ltdl $LDFLAGS" sh configure.leesa',
        {"config.h":"config.h"}),
    "dia-0.97.3+git20160930": (
        "export PATH=/pack/usr/bin:/hosttools/usr/bin:$PATH "
        "LD_LIBRARY_PATH=/hosttools/usr/lib/x86_64-linux-gnu:$LD_LIBRARY_PATH "
        "PKG_CONFIG_PATH=/sdk/usr/lib/x86_64-linux-gnu/pkgconfig:/sdk/usr/share/pkgconfig:"
        "/pack/usr/lib/x86_64-linux-gnu/pkgconfig:/pack/usr/share/pkgconfig; "
        "aclocal --force -I /pack/usr/share/aclocal -I /sdk/usr/share/aclocal -I /hosttools/usr/share/aclocal && autoheader && autoconf --force && "
        'am=$(automake --print-libdir) && cp "$am/compile" "$am/install-sh" "$am/missing" "$am/depcomp" . && '
        "cp /usr/share/misc/config.guess /usr/share/misc/config.sub /pack/usr/share/libtool/build-aux/ltmain.sh . && "
        "sh configure --no-create && ./config.status config.h",
        {"config.h":"config.h"}),
    "scheme48-1.9.2": ("sh configure",{"c/sysdep.h":"c/sysdep.h","c/scheme48arch.h":"c/scheme48arch.h"}),
    "sane-frontends-1.0.14": ("aclocal --force -I /sdk/usr/share/aclocal && autoconf --force -o configure.leesa configure.in && "
                              "PKG_CONFIG_PATH=/sdk/usr/lib/x86_64-linux-gnu/pkgconfig:/sdk/usr/share/pkgconfig "
                              "PKG_CONFIG_SYSROOT_DIR=/sdk sh configure.leesa --disable-gtktest && "
                              "test -s include/sane/config.h && test -s src/Makefile",
                              {"include/sane/config.h":"include/sane/config.h"}),
    "crrcsim-0.9.13": ("test -r /headers/usr/include/SDL/SDL.h && "
                       'CPPFLAGS="$CPPFLAGS -I/sdk/usr/include/x86_64-linux-gnu" '
                       "sh configure --with-sdl-prefix=/headers/usr --disable-sdltest",
                       {"crrc_config.h":"crrc_config.h"}),
    "xfig-3.2.8b": ("sh configure",{"config.h":"config.h"}),
    "nmap-7.91+dfsg1+really7.80+dfsg1": ("(cd ncat && sh configure) && (cd nbase && sh configure) && (cd nsock/src && sh configure)",
                                          {h:h for h in ("ncat/config.h","nbase/nbase_config.h","nsock/include/nsock_config.h")}),
    "sa-exim-4.2.1": ("SOURCE_DATE_EPOCH=0 make sa-exim.h",{"sa-exim.h":"sa-exim.h"}),
    "w3m-0.5.3+git20210102": (
        "mkdir /tmp/gc-link && test -f /usr/lib/x86_64-linux-gnu/libgc.so.1 && "
        "ln -s /usr/lib/x86_64-linux-gnu/libgc.so.1 /tmp/gc-link/libgc.so && "
        'LDFLAGS="-L/tmp/gc-link $LDFLAGS" sh configure --disable-nls --disable-ssl --disable-image && make funcname1.h',
        {"config.h":"config.h","funcname1.h":"funcname1.h"}),
    "gettext-0.21": ("(cd gettext-tools && sh configure --disable-java --disable-csharp --without-emacs)",
                     {"gettext-tools/config.h":"gettext-tools/config.h"}),
    "krb5-1.19.2": ("(cd src && sh configure --without-system-verto && make -C util/et compile_et includes && "
                    "make -C util/profile includes && make -C include osconf.h krb5/krb5.h && "
                    "make -C lib/gssapi/generic gssapi-include && make -C lib/kadm5 includes)",
                    {"src/include/"+f:"src/include/"+f for f in
                     ("autoconf.h","osconf.h","com_err.h","profile.h","krb5/krb5.h","gssrpc/types.h","gssapi/gssapi.h",
                      "kadm5/admin.h","kadm5/server_internal.h","kadm5/admin_internal.h","kadm5/admin_xdr.h",
                      "kadm5/kadm_rpc.h","kadm5/chpass_util_strings.h","kadm5/kadm_err.h")}),
    "xbuffy-3.3.bl.3.dfsg": ("autoreconf -fi && sh configure",{"config.h":"config.h"}),
    # The celeste/svm TU uses only the log1p portability probe. Other material
    # in the project template is deliberately unusable, not guessed.
    "hugin-2019.2.0+dfsg_full": (
        "(cmake -S . -B /tmp/hugin-probes || :) && "
        "grep -qx 'HAVE_LOG1P:INTERNAL=1' /tmp/hugin-probes/CMakeCache.txt && "
        """awk '/^#cmakedefine HAVE_LOG1P / {print "#define HAVE_LOG1P 1"; next}
        /^#(cmakedefine|define) / {print "#pragma GCC poison " $2}' src/hugin_config.h.in.cmake > hugin_config.h""",
        {"hugin_config.h":"hugin_config.h"}),
}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for name in ("sources","sdk","headers","build_pack","output"):
        ap.add_argument(name,type=Path)
    ap.add_argument("--only",action="append",choices=sorted(RECIPES),
                    help="generate only the specified release(s) for a package-level rerun")
    ap.add_argument("--host-gettext",type=Path,help="private host-compatible gettext sysroot for Dia configuration")
    o=ap.parse_args()
    out=o.output.resolve()
    out.mkdir(parents=True,exist_ok=False)
    def configure(item):
        name,(cmd,headers)=item
        dest=out/name
        dest.mkdir()
        args=["timeout","100","bwrap","--unshare-all","--die-with-parent","--new-session"]
        for d in ("/usr","/bin","/lib","/lib64","/etc/alternatives"):
            args+=["--ro-bind",d,d]
        for path,target in ((o.sources/name,"/src"),(o.sdk/"sysroot","/sdk"),
                            (o.headers/"sysroot","/headers"),(o.build_pack/"sysroot","/pack")):
            args+=["--ro-bind",str(path.resolve()),target]
        if name=="dia-0.97.3+git20160930" and o.host_gettext:
            args+=["--ro-bind",str(o.host_gettext.resolve()),"/hosttools"]
        args+=["--tmpfs","/tmp","--dev","/dev","--proc","/proc","--bind",str(dest),"/out"]
        # The original source is read-only; preserve only named generated files.
        copy=" && ".join("mkdir -p /out/"+str(Path(to).parent)+" && cp -L "+src+" /out/"+to
                          for to,src in headers.items())
        run=("set -eu; cp -R /src /tmp/project; cd /tmp/project; "
             "trap 'if test -f config.log; then cp config.log /out/config-probes.log; fi' EXIT; "+cmd+" && "+copy)
        env=dict(PATH="/usr/bin:/bin",HOME="/tmp",LC_ALL="C",CC="clang-10",CXX="clang++-10",
                 CPPFLAGS="-I/pack/usr/include -I/headers/usr/include -I/sdk/usr/include",
                 LDFLAGS="-L/pack/usr/lib/x86_64-linux-gnu -L/headers/usr/lib/x86_64-linux-gnu -Wl,-rpath-link,/pack/usr/lib/x86_64-linux-gnu",
                 LD_LIBRARY_PATH="/pack/usr/lib/x86_64-linux-gnu")
        with (dest/"configure.log").open("wb") as log:
            result=subprocess.run(args+["/bin/sh","-c",run],env=env,stdout=log,stderr=subprocess.STDOUT)
        files={n:hashlib.sha256((dest/n).read_bytes()).hexdigest() for n in headers
               if not result.returncode and (dest/n).is_file()}
        return name,dict(returncode=result.returncode,files=files)
    with ThreadPoolExecutor(3) as pool:
        receipt=dict(pool.map(configure,((n,r) for n,r in RECIPES.items() if not o.only or n in o.only)))
    (out/"configs.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt,indent=2))


if __name__=="__main__": main()
