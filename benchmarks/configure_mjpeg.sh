#!/usr/bin/env bash
# Generate only the package config needed to compile the audio TU. No target is run.
set -euo pipefail
src=$(realpath "${1:?mjpegtools source directory required}")
out=$(realpath -m "${2:?new build directory required}")
sdk=$(realpath "${3:?directory containing the SDK usr/ required}")
test ! -e "$out"
mkdir -p "$out"
cd "$out"
export CPPFLAGS="-idirafter $sdk/usr/include -idirafter $sdk/usr/include/x86_64-linux-gnu"
export LDFLAGS="-L$sdk/usr/lib/x86_64-linux-gnu"
if ! bash "$src/configure" --disable-simd-accel > configure-output.log 2>&1; then
    # This repacked release omits an unrelated makefile template. Only this
    # post-probe failure is acceptable, not a missing compiler or dependency.
    grep -Eq 'config.status: error: cannot find input file: .debian/Makefile\.in.' configure-output.log
fi
bash config.status config.h lavtools/Makefile
grep -qx '#define HAVE_SYS_SOUNDCARD_H 1' config.h
