#!/bin/sh
# Prepare headers only. Do not build or run any package binary.
set -eu
src=$(realpath "${1:?usage: sh configure_libquicktime.sh SOURCE_ROOT NEW_BUILD_DIR}")
test "$(basename "$src")" = libquicktime-1.2.4
test -f "$src/config.h.in"
mkdir "${2:?missing NEW_BUILD_DIR}"
out=$(realpath "$2")
exec timeout 90s env -i PATH=/usr/bin:/bin LC_ALL=C HOME=/tmp CC=clang-10 CXX=clang++-10 \
    bwrap --unshare-all --die-with-parent --new-session \
    --ro-bind /usr /usr --ro-bind /bin /bin --ro-bind /lib /lib --ro-bind /lib64 /lib64 \
    --ro-bind /etc/alternatives /etc/alternatives --tmpfs /tmp --dev /dev --proc /proc \
    --ro-bind "$src" /src --bind "$out" /out --chdir /out \
    /bin/sh /src/configure --srcdir=/src --without-doxygen --disable-asm
