#!/usr/bin/env bash
# Build the matching server in its own pinned Lean environment.
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
target="${1:?Usage: build-service.sh BUILD_DIRECTORY}"
mkdir -p "$target"
target="$(cd "$target" && pwd)"
if [[ -e "$target/lakefile.toml" && ! -e "$target/source-hashes.json" ]]; then
  echo "Choose an empty directory or an existing BKW matching build." >&2
  exit 2
fi
python3 "$root/integrations/bkw-matching/fetch.py" "$target"
cd "$target"
mkdir -p MathPapers/Combinatorics
cp "$root"/MathPapers/Combinatorics/{BKWMatchingInterface,BKWMatchingWire}.lean MathPapers/Combinatorics/
cp "$root"/integrations/bkw-matching/{Decision,Adapter,Oracle}.lean .
printf '\n[[lean_lib]]\nname = "MathPapers"\n' >> lakefile.toml
unset LEAN_SYSROOT LEAN_PATH LEAN_SRC_PATH LEAN LEANC LEAN_AR LEAN_GITHASH
unset LAKE LAKE_HOME LAKE_PKG_URL_MAP LD_LIBRARY_PATH DYLD_LIBRARY_PATH
export ELAN_TOOLCHAIN="$(<lean-toolchain)"
elan toolchain install "$ELAN_TOOLCHAIN"
lean_bin="$(dirname "$(elan which lean)")"
export PATH="$lean_bin:$PATH"
lake update
lake exe cache get
lake build OAI.Computability.MatchingCount.BinarySolve MathPapers.Combinatorics.BKWMatchingWire
lake env lean -o .lake/build/lib/lean/Decision.olean Decision.lean
lake env lean -o .lake/build/lib/lean/Adapter.olean Adapter.lean
lake env lean -o .lake/build/lib/lean/Oracle.olean Oracle.lean
python3 "$root/integrations/bkw-matching/check_wire.py"
