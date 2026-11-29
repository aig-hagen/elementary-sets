#!/bin/sh
# Download and build CaDiCaL (static library with the IPASIR interface) into
# ./cadical, where build.rs looks for it by default.
set -eu
VERSION=${1:-3.1.0}
cd "$(dirname "$0")/.."
rm -rf cadical
curl -sSfL "https://github.com/arminbiere/cadical/archive/refs/tags/rel-$VERSION.tar.gz" | tar xz
mv "cadical-rel-$VERSION" cadical
cd cadical
# the tarball has no .git: keep configure from stamping our repo's commit id
export GIT_CEILING_DIRECTORIES="$(dirname "$(pwd)")"
./configure
make -j"$(nproc 2>/dev/null || echo 4)"
echo "built $(pwd)/build/libcadical.a ($(cat VERSION))"
