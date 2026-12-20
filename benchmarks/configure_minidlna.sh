#!/usr/bin/env bash
# Prepare a private configuration and compile the original TU, not the daemon.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
src=$(realpath "${1:?original MiniDLNA 1.3.0+dfsg source directory}")
out=$(realpath -m "${2:?new build directory}")
sdk="$root/build/focal-target-deps/sysroot/usr"
test -f "$src/debian/patches/fix_FTBFS_configure_error.patch"
test -f "$sdk/share/gettext/archive.dir.tar.xz"
case "$out/" in "$src/"*) echo "build outside the original tree" >&2; exit 2;; esac
mkdir "$out"
cp -a "$src/." "$out/"
cd "$out"
# The bundled Debian configure-only patch targets Autoconf 2.70+ cache names.
if [[ "$(autoconf --version | head -1)" == *" 2.69" ]]; then
    patch --batch -R -p1 -i debian/patches/fix_FTBFS_configure_error.patch
fi
export PATH="$sdk/bin:$root/build/focal-gettext/sysroot/usr/bin:$PATH"
export gettext_datadir="$sdk/share/gettext"
autoreconf -fi
incs=(-I"$sdk/include" -I"$sdk/include/x86_64-linux-gnu")
lib="$sdk/lib/x86_64-linux-gnu"
CC=clang-10 CPPFLAGS="${incs[*]}" LDFLAGS="-L$lib -Wl,-rpath-link,$lib" ./configure --disable-nls
clang-10 -g -O0 -Xclang -disable-O0-optnone -D_LARGEFILE_SOURCE -D_FILE_OFFSET_BITS=64 \
    -DHAVE_CONFIG_H -I"$out" "${incs[@]}" -MD -MF "$out/abi.d" -emit-llvm \
    -c "$src/upnphttp.c" -o "$out/abi.bc"
