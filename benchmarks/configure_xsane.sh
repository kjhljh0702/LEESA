#!/bin/sh
# Only configure; regenerate from the patched configure.in, not the stale shipped configure.
set -eu
src=$(realpath "${1:?source tree}")
sdk=$(realpath "${2:?Jammy SDK sysroot}")
hosttools=$(realpath "${4:?Focal gettext sysroot}")
case "${5:-}" in ""|--host-image-libs) ;; *) echo "unknown image-library option" >&2; exit 2;; esac
test "$(basename "$src")" = xsane-0.999
test -f "$src/m4/gtk-2.0.m4"
test -f "$sdk/usr/include/sane/sane.h"
test -x "$hosttools/usr/bin/msgfmt"
mkdir "${3:?new output directory}"
out=$(realpath "$3")
exec timeout 100s env -i PATH=/usr/bin:/bin LC_ALL=C HOME=/tmp CC=clang-10 \
    IMAGE_LIBS="${5:-}" \
    PKG_CONFIG_PATH=/sdk/usr/lib/x86_64-linux-gnu/pkgconfig:/sdk/usr/share/pkgconfig \
    PKG_CONFIG_SYSROOT_DIR=/sdk CPPFLAGS="-I/sdk/usr/include -I/sdk/usr/include/x86_64-linux-gnu" \
    LDFLAGS="-L/sdk/usr/lib/x86_64-linux-gnu" \
    bwrap --unshare-all --die-with-parent --new-session \
    --ro-bind /usr /usr --ro-bind /bin /bin --ro-bind /lib /lib --ro-bind /lib64 /lib64 \
    --ro-bind /etc/alternatives /etc/alternatives --tmpfs /tmp --dev /dev --proc /proc \
    --ro-bind "$src" /src --ro-bind "$sdk" /sdk --ro-bind "$hosttools" /hosttools --bind "$out" /out --chdir /tmp \
    /bin/sh -ec '
        cp -R /src source
        cd source
        aclocal --force -I m4
        autoconf --force -o configure.leesa configure.in
        mkdir /tmp/obj
        cd /tmp/obj
        # The final status banner reads this file from the build directory.
        cp /tmp/source/xsane.NEWS .
        export PATH=/hosttools/usr/bin:$PATH LD_LIBRARY_PATH=/hosttools/usr/lib/x86_64-linux-gnu
        if test "$IMAGE_LIBS" = --host-image-libs; then
            # Use the installed ABI libraries for configure link probes only.
            mkdir /tmp/link
            for item in lcms2:2 tiff:5; do
                name=${item%:*}
                lib=/usr/lib/x86_64-linux-gnu/lib$name.so.${item#*:}
                test -f "$lib"
                sha256sum "$lib" >> /out/image-library-sha256.txt
                ln -s "$lib" "/tmp/link/lib$name.so"
            done
            export LDFLAGS="-L/tmp/link $LDFLAGS"
        fi
        msgfmt --version > /out/gettext-version.txt
        if ! /bin/sh /tmp/source/configure.leesa --srcdir=/tmp/source --enable-gimp --disable-gtktest --disable-gimptest > /out/configure.log 2>&1; then
            cp config.log /out; exit 1
        fi
        cp config.log /out
        test -f src/Makefile
        # With system gettext the generated build-side intl/ has no libintl.h.
        # Do not let the stale symlink from the unpacked source shadow libc.
        test ! -e intl/libintl.h
        grep -q "^#define HAVE_DCGETTEXT 1" include/config.h
        if test "$IMAGE_LIBS" = --host-image-libs; then
            for macro in HAVE_LIBTIFF HAVE_LIBLCMS HAVE_LIBLCMS2; do
                grep -qx "#define $macro 1" include/config.h
            done
        fi
        cp include/config.h src/Makefile /out/
        tail -25 /out/configure.log
    '
