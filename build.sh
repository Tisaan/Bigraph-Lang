#!/bin/sh
# Build & run the λ-bigraph prototype.
# Z3 is taken from the python z3-solver wheel (headers + dylib).
set -e
Z3=$(python3 -c "import z3, os; print(os.path.dirname(z3.__file__))")
export PATH="$HOME/.cargo/bin:$PATH"
export Z3_SYS_Z3_HEADER="$Z3/include/z3.h"
export BINDGEN_EXTRA_CLANG_ARGS="-I$Z3/include"
export RUSTFLAGS="-L $Z3/lib"
export DYLD_LIBRARY_PATH="$Z3/lib"
cd "$(dirname "$0")"
# Pick the binary matching the build profile (`./build.sh --release` works).
PROFILE=debug
for arg in "$@"; do
    case "$arg" in
        --release) PROFILE=release ;;
    esac
done
cargo build "$@"
DYLD_LIBRARY_PATH="$Z3/lib" "./target/$PROFILE/lambda_bigraph"
