#!/usr/bin/env bash
set -euo pipefail
PROJECT_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$PROJECT_ROOT"
LOCAL_LEAN="$PROJECT_ROOT/.tools/lean-4.19.0-darwin_aarch64/bin"
if [[ -x "$LOCAL_LEAN/lake" ]]; then
  export PATH="$LOCAL_LEAN:$PATH"
fi
if ! command -v lake >/dev/null 2>&1; then
  echo "Lean/Lake not installed. Install elan and the version in lean-toolchain." >&2
  exit 1
fi
if [[ "${1:-build}" == build ]]; then
  python3 scripts/prepare_alon_parity.py
fi
exec lake "$@"
