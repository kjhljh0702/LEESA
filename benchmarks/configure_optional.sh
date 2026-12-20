#!/bin/sh
# Configure in an isolated copy. Never build or execute the target applications.
set -eu
sources=$(realpath "${1:?source collection}")
mkdir "${2:?new output directory}"
out=$(realpath "$2")
exec timeout 180s env -i PATH=/usr/bin:/bin HOME=/tmp LC_ALL=C CC=clang-10 CXX=clang++-10 \
    bwrap --unshare-all --die-with-parent --new-session \
    --ro-bind /usr /usr --ro-bind /bin /bin --ro-bind /lib /lib --ro-bind /lib64 /lib64 \
    --ro-bind /etc/alternatives /etc/alternatives --tmpfs /tmp --dev /dev --proc /proc \
    --ro-bind "$sources" /sources --bind "$out" /out --chdir /tmp \
    /bin/sh -ec '
        for pkg in wily-0.13.41 htmldoc-1.9.15; do
            cp -R "/sources/$pkg" "/tmp/$pkg"
            mkdir "/out/$pkg"
            cd "/tmp/$pkg"
            case $pkg in
                wily-*) set -- --with-X ;;
                htmldoc-*) set -- --without-gui ;;
            esac
            sh ./configure "$@" > "/out/$pkg/configure.log" 2>&1
            test -s config.h
            cp config.h "/out/$pkg/"
        done
    '
