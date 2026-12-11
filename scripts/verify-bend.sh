#!/usr/bin/env bash
# Gate of lib-bend-security-property (intent D12): separate and minimal, not
# in CI, not in tools/vc.py, not in scripts/verify.sh.
#
#   scripts/verify-bend.sh
#
# 1. Toolchain: a checkout of Bend at the pinned commit (fetched if missing),
#    run by bun 1.4.5 (bend2/main.ts is Bend's documented checkout route).
# 2. Escape hatches: no `@unsafe`, no holes (`def f?(...)`, `?` terms), no
#    TODO, and no import but Base and the package's own files.
# 3. `bun bend2/main.ts PROOF.bend` must print ALL PROOFS CHECK. PROOF.bend
#    imports main.bend (decoders), SPEC.bend (model and spec tests) and
#    LAWS.bend (the law statements), so this checks all four.
#
# The spec (SPEC.bend, LAWS.bend, and main.bend outside <vc-helpers>/
# <vc-code>) is frozen by convention and review (intent D13).
set -euo pipefail

BEND_COMMIT=7ac3ae514b9b3f7caf9ba579e3a3fab012072554
BUN_VERSION=1.4.5

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
pkg="$repo_root/bend/security-property"
BEND_HOME="${BEND_HOME:-$HOME/.cache/vericoding-kata/bend}"

# --- 1. toolchain -----------------------------------------------------------
if ! command -v bun >/dev/null; then
  command -v npm >/dev/null || { echo "verify-bend: neither bun nor npm found" >&2; exit 1; }
  echo "verify-bend: installing bun $BUN_VERSION"
  npm install -g -s "bun@$BUN_VERSION"
fi
[[ "$(bun --version)" == "$BUN_VERSION" ]] \
  || echo "verify-bend: warning: bun $(bun --version), the gate pins $BUN_VERSION" >&2
if [[ ! -f "$BEND_HOME/bend2/main.ts" ]]; then
  echo "verify-bend: fetching Bend $BEND_COMMIT into $BEND_HOME"
  rm -rf "$BEND_HOME"
  git clone -q https://github.com/bendlang/bend "$BEND_HOME"
  git -C "$BEND_HOME" checkout -q "$BEND_COMMIT"
fi
[[ "$(git -C "$BEND_HOME" rev-parse HEAD)" == "$BEND_COMMIT" ]] \
  || { echo "verify-bend: $BEND_HOME is not at $BEND_COMMIT" >&2; exit 1; }

# --- 2. escape hatches ------------------------------------------------------
# comments start with `#`; strip them before looking at the code
code() { sed -E 's/#.*$//' "$1"; }
bad=0
for f in "$pkg"/*.bend; do
  if code "$f" | grep -nE '@unsafe|\bdef[[:space:]]+[A-Za-z0-9_.]+\?|(^|[[:space:](,])\?[[:space:]),]|\?$|TODO' >/dev/null; then
    echo "verify-bend: escape hatch in $(basename "$f"):" >&2
    code "$f" | grep -nE '@unsafe|\bdef[[:space:]]+[A-Za-z0-9_.]+\?|(^|[[:space:](,])\?[[:space:]),]|\?$|TODO' >&2
    bad=1
  fi
  if code "$f" | grep -E '^[[:space:]]*import' | grep -vE '^[[:space:]]*import[[:space:]]+(Base|\./(main|SPEC|LAWS)\.bend[[:space:]]+as[[:space:]]+[A-Za-z]+)[[:space:]]*$' >/dev/null; then
    echo "verify-bend: foreign import in $(basename "$f")" >&2; bad=1
  fi
done
((bad == 0)) || exit 1

# --- 3. proofs --------------------------------------------------------------
out="$(bun "$BEND_HOME/bend2/main.ts" "$pkg/PROOF.bend" 2>&1)" || true
echo "$out" | tail -5
if ! grep -q 'ALL PROOFS CHECK' <<<"$out"; then
  echo "❌ lib-bend-security-property: proofs FAILED" >&2; exit 1
fi
echo "✅ lib-bend-security-property: ALL PROOFS CHECK"
