#!/usr/bin/env bash
set -euo pipefail
cd "${1:?Set BKW_MATCHING_DIR to the prepared matching build directory.}"
# The caller runs inside the main project's older Lake environment.
unset LEAN_SYSROOT LEAN_PATH LEAN_SRC_PATH LEAN LEANC LEAN_AR LEAN_GITHASH
unset LAKE LAKE_HOME LAKE_PKG_URL_MAP LD_LIBRARY_PATH DYLD_LIBRARY_PATH
export ELAN_TOOLCHAIN="$(<lean-toolchain)"
lean_bin="$(dirname "$(elan which lean)")"
export PATH="$lean_bin:$PATH"
exec "$lean_bin/lake" env lean --run Oracle.lean
