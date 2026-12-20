"""Optional header/configuration profiles for the corresponding source releases only."""
import json
from pathlib import Path
import re


def includes(sdk, dirs):
    return ["-isystem"+str(sdk/d) for d in dirs if (sdk/d).is_dir()]


def flags_for(root,path,sdk,overlay=None):
    if not sdk: return []
    sdk=Path(sdk)
    usr=["usr/include","usr/include/x86_64-linux-gnu"]
    graphics=["usr/include/"+d for d in ("glib-2.0","atk-1.0","pango-1.0","cairo","harfbuzz",
                                         "gdk-pixbuf-2.0","freetype2","pixman-1","libpng16")]
    graphics+=["usr/lib/x86_64-linux-gnu/glib-2.0/include"]
    if root.name=="grass-7.8.7":
        # Make/Module.make, Lib.make, Compile.make and the release's Platform.make.
        flags=includes(sdk,["usr/lib/grass78/include","usr/include/gdal","usr/include/postgresql"]+usr)
        lib="lib" in path.relative_to(root).parts[:1]
        flags+=['-DPACKAGE="grass%s"'%("libs" if lib else "mods"),
                '-DRELDIR="'+str(path.parent.relative_to(root))+'"',"-DNDEBUG"]
        if path.parent==root/"raster/r.terraflow":
            flags+=["-DNODATA_FIX","-DELEV_FLOAT"]
        return flags
    if root.name=="xsane-0.999" and overlay:
        # Generated src/Makefile: unquoted install paths are stringified in C.
        return (["-ivfsoverlay",str(overlay),"-DHAVE_CONFIG_H","-D_GNU_SOURCE",
                 "-DV_MAJOR=0","-DV_MINOR=999","-DSANE_V_MAJOR=1",
                 "-I"+str(root/"src"),"-I"+str(root/"include"),"-DLOCALEDIR=/usr/local/share/locale",
                 "-DSANELOCALEDIR=/usr/share/locale","-DPATH_XSANE_DOC_DIR=/usr/local/share/sane/xsane/doc",
                 "-DPATH_SANE_DATA_DIR=/usr/local/share/sane"]
                +includes(sdk,["usr/include/gtk-2.0","usr/lib/x86_64-linux-gnu/gtk-2.0/include",
                               "usr/include/gimp-2.0","usr/include/gegl-0.4","usr/include/babl-0.1",
                               "usr/include/gio-unix-2.0","usr/include/fribidi","usr/include/libmount",
                               "usr/include/blkid","usr/include/uuid","usr/include/json-glib-1.0"]+graphics+usr))
    if root.name=="r-cran-lpsolve-5.6.15":
        return includes(sdk,["usr/share/R/include"]+usr)
    if root.name=="sane-frontends-1.0.14":
        return includes(sdk,["usr/include/gtk-2.0","usr/lib/x86_64-linux-gnu/gtk-2.0/include"]+graphics+usr)
    if root.name in ("coinor-cgl-0.60.3+repack1","clp-1.17.5+repack1"):
        # Use the package's own Cgl/Clp headers before dependency headers in coin/.
        dirs=[root/i for i in ("Clp/src","Clp/src/OsiClp","Cgl/src")]
        return ["-I"+str(d) for d in dirs if d.is_dir()]+["-idirafter"+str(sdk/"usr/include/coin")]
    return []


def configure_overlay(root,config,dest):
    """Replace just the generated file even for quoted ../include/config.h."""
    expected=root/"include/config.h"
    fields=config.read_text()
    if not re.search(r'^#define PACKAGE "xsane"$',fields,re.M) or not re.search(
            r'^#define VERSION "0\.999"$',fields,re.M):
        raise ValueError("not a generated XSane 0.999 configuration")
    if "#define HAVE_DCGETTEXT 1" not in fields.splitlines():
        raise ValueError("XSane profile expects a system-gettext build")
    dest.write_text(json.dumps({"version":0,"use-external-names":False,"roots":[
        {"type":"file","name":str(expected),"external-contents":str(config.resolve())}]},indent=2)+"\n")


def extra_flags(root,path,sdk,extra,configs):
    if not extra: return []
    name=root.name
    paths=["usr/include","usr/include/x86_64-linux-gnu"]
    if name in ("wily-0.13.41","htmldoc-1.9.15") and configs:
        return ["-I"+str(configs/name),"-I"+str(root/"include"),"-I"+str(root)]+includes(sdk,paths)
    if name=="cron-3.0pl1": return ["-I"+str(root),"-DDEBUGGING=0"]
    if name=="crafty-23.4": return ["-std=gnu++98"]
    if name=="mathomatic-16.0.5": return ["-DUNIX",'-DVERSION="16.0.5"']
    if name=="lrslib-0.71a": return ["-DGMP","-DMA"]+includes(extra,paths)
    if name=="dcraw-9.28": return ["-DNO_JASPER"]+includes(sdk,paths)
    if name=="iortcw-1.51.c+dfsg1": return ['-DARCH_STRING="x86_64"']
    if name=="seaview-5.0.5":
        return (["-DUSE_XFT","-DFLTK1","-Dunix","-DNO_PDF","-I"+str(root/"csrc"),"-I"+str(root),
                 '-DDEFAULT_HELPFILE="/usr/share/seaview/seaview.html"','-DPHYMLNAME="phyml"']
                +includes(extra,paths)+includes(sdk,["usr/include/freetype2"]+paths))
    if name in ("libpano13-2.9.20~rc3+dfsg","alsa-utils-1.2.6","mdadm-4.2",
                "xfig-3.2.8b","nedit-5.7","nas-1.9.4","opentyrian-2.1.20130907+dfsg",
                "crrcsim-0.9.13","zangband-2.7.5pre1","w3m-0.5.3+git20210102"):
        return includes(extra,paths+["usr/include/SDL","usr/include/tcl8.6"])+includes(sdk,paths)
    return []


def recovery_flags(root,path,sdk,extra,pack,configs,overlay=None):
    if not pack: return []
    name=root.name
    generated=configs/name
    cf=["-I"+str(generated),"-I"+str(generated/"src")] if generated.is_dir() else []
    if overlay and cf: cf+=["-ivfsoverlay",str(overlay)]
    if name=="hugin-2019.2.0+dfsg_full":
        return cf if path.relative_to(root).as_posix()=="src/celeste/svm.cpp" else []
    usr=["usr/include","usr/include/x86_64-linux-gnu"]
    if name=="gettext-0.21" and (generated/"gettext-tools/config.h").is_file():
        paths=[generated/"gettext-tools",root/"gettext-tools/gnulib-lib",root/"gettext-tools/src",root/"gettext-tools/intl"]
        return cf+["-DHAVE_CONFIG_H"]+["-I"+str(p) for p in paths]
    if name=="krb5-1.19.2" and (generated/"src/include/osconf.h").is_file():
        return cf+["-DHAVE_CONFIG_H","-I"+str(generated/"src/include"),"-I"+str(root/"src/include")]
    if name=="mailutils-3.14" and (pack/"usr/include/mailutils/types.h").is_file():
        return cf+["-I"+str(root/"include")]+includes(pack,usr)
    gui=["usr/include/"+s for s in ("gtk-3.0","glib-2.0","gdk-pixbuf-2.0","cairo","pango-1.0",
         "atk-1.0","at-spi2-atk/2.0","at-spi-2.0","freetype2","harfbuzz","pixman-1","fribidi",
         "libpng16","json-glib-1.0","gio-unix-2.0","GraphicsMagick","wcslib","x86_64-linux-gnu/wcslib")]
    gui+=["usr/include/libxml2","usr/include/librsvg-2.0"]
    for lib in ("glibmm-2.4","giomm-2.4","sigc++-2.0","gtkmm-3.0","gdkmm-3.0",
                "cairomm-1.0","pangomm-1.4","atkmm-1.6","glib-2.0"):
        gui+=["usr/include/"+lib,"usr/lib/x86_64-linux-gnu/"+lib+"/include"]
    if name in ("siril-0.99.10.1","dia-0.97.3+git20160930","darktable-3.8.1","rawtherapee-5.8"):
        flags=["-I"+str(root/"src")]
        if name.startswith("siril-"):
            version=re.search(r"version\s*:\s*'([0-9.]+)'",(root/"meson.build").read_text())
            if not version: raise ValueError("unknown siril version")
            flags+=['-DPACKAGE="siril"','-DVERSION="'+version[1]+'"']
        if name.startswith("dia-"):
            gui=["usr/include/gtk-2.0","usr/lib/x86_64-linux-gnu/gtk-2.0/include",
                 "usr/include/libart-2.0"]+[d for d in gui if "gtk-3" not in d]
            if path.parent==root/"lib":
                flags+=["-I"+str(root/"lib"),"-DLIBDIA_COMPILATION"]
        return cf+flags+includes(pack,gui+usr)+includes(sdk,gui+usr)
    if name in ("ispell-3.4.02","gv-3.7.4","nickle-2.91","rlwrap-0.43","bubblewrap-0.6.1",
                "dvbstreamer-2.1.0","util-linux-2.37.2","xfig-3.2.8b","zangband-2.7.5pre1","alsa-utils-1.2.6",
                "drawxtl-5.5","mdadm-4.2","crrcsim-0.9.13","scheme48-1.9.2","sane-frontends-1.0.14",
                "nmap-7.91+dfsg1+really7.80+dfsg1","w3m-0.5.3+git20210102","sa-exim-4.2.1","xbuffy-3.3.bl.3.dfsg"):
        flags=[]
        if name.startswith("util-linux-") and (generated/"config.h").is_file(): flags=["-include",str(generated/"config.h"),"-I"+str(root/"include")]
        if name.startswith("xfig-"): flags=['-DOBJLIBDIR="/usr/share/xfig/Libraries"','-DXFIGDOCDIR="/usr/share/doc/xfig"']
        if name.startswith("zangband-") and "tk" in path.parts: flags=["-DPLATFORM_X11"]
        if name.startswith("scheme48-"): flags=["-I"+str(root/"c"),"-I"+str(root/"c/unix"),"-I"+str(generated/"c")]
        if name.startswith("nmap-") and (generated/"ncat/config.h").is_file(): flags=["-DHAVE_CONFIG_H=1","-I"+str(generated/"ncat"),"-I"+str(root/"nbase")]
        if name.startswith("xfig-") and (generated/"config.h").is_file(): flags+=["-DHAVE_CONFIG_H"]
        if name.startswith("rlwrap-"): flags+=['-DDATADIR="/usr/share"']
        if name=="sa-exim-4.2.1" and (pack/"usr/include/exim4/local_scan.h").is_file():
            flags+=["-DLOCAL_SCAN","-fPIC","-I"+str(pack/"usr/include/exim4")]
        if name=="gv-3.7.4": flags+=["-DNON_BLOCKING_IO","-DGV_CODE",'-DGV_LIBDIR="/usr/local/share/gv"',"-I"+str(root/"lib")]
        return cf+flags+includes(pack,usr)+includes(extra,usr)+includes(sdk,usr)
    return []
