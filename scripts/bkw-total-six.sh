#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
if [[ $# == 1 && -n "${BKW_MATCHING_DIR:-}" ]]; then
  set -- "$1" "$root/integrations/bkw-matching/serve.sh" "$BKW_MATCHING_DIR"
fi
exec bash "$root/scripts/lake.sh" env lean --run "$root/scripts/BKWTotalSix.lean" "$@"
