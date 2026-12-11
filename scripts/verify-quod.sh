#!/usr/bin/env bash
# Gate of lib-quod-security-property (intent D12): separate and minimal, not
# in CI, not in tools/vc.py, not in scripts/verify.sh.
#
#   scripts/verify-quod.sh
#
# 1. Toolchain: Quod at the pinned commit (built from source with dotnet if
#    missing) and z3 4.12.1 (pip z3-solver in a venv if missing).
# 2. Escape hatches: no `loose` in the package, no `--runtime-checks` in it or
#    in this gate (it turns unproved obligations into run-time checks).
# 3. quod build --target python: it proves every obligation of every function
#    and lemma first (no time budget, every proof redone with --reverify) and
#    writes code only for a verified program; without --runtime-checks it
#    never turns an unproved obligation into a run-time check.
# 4. The runtime tests of E1-E6 and random round trips on the generated Python.
#
# The spec (everything outside <vc-helpers>/<vc-code>) is frozen by
# convention and review (intent D13): check `git diff` of the package.
set -euo pipefail

QUOD_COMMIT=aeae92c5388d8f885604e168529a0b84f53757da   # Quod 1.0.1
Z3_VERSION=4.12.1

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
pkg="$repo_root/quod/security-property"
QUOD_HOME="${QUOD_HOME:-$HOME/.cache/vericoding-kata/quod}"

# --- 1. toolchain -----------------------------------------------------------
quod="${QUOD:-}"
if [[ -z "$quod" ]]; then
  if [[ -x "$QUOD_HOME/bin/quod" ]]; then
    quod="$QUOD_HOME/bin/quod"
  else
    command -v dotnet >/dev/null || { echo "verify-quod: dotnet not found (needed to build Quod)" >&2; exit 1; }
    echo "verify-quod: building Quod $QUOD_COMMIT into $QUOD_HOME"
    rm -rf "$QUOD_HOME/src"
    git clone -q https://github.com/quod-lang/quodlang "$QUOD_HOME/src"
    git -C "$QUOD_HOME/src" checkout -q "$QUOD_COMMIT"
    dotnet publish "$QUOD_HOME/src/src/Quod/Quod.fsproj" -c Release -o "$QUOD_HOME/bin" >/dev/null
    quod="$QUOD_HOME/bin/quod"
  fi
fi
if [[ -z "${QUOD_Z3:-}" ]]; then
  if [[ ! -x "$QUOD_HOME/z3venv/bin/z3" ]]; then
    echo "verify-quod: installing z3 $Z3_VERSION into $QUOD_HOME/z3venv"
    python3 -m venv "$QUOD_HOME/z3venv"
    "$QUOD_HOME/z3venv/bin/pip" install -q "z3-solver==$Z3_VERSION.0"
  fi
  export QUOD_Z3="$QUOD_HOME/z3venv/bin/z3"
fi
"$QUOD_Z3" --version | grep -q "Z3 version $Z3_VERSION" \
  || { echo "verify-quod: $QUOD_Z3 is not z3 $Z3_VERSION" >&2; exit 1; }

# --- 2. escape hatches ------------------------------------------------------
hatches=$(grep -nE '\bloose\b|runtime-checks' "$pkg"/*.quod "$pkg"/tests/*.py || true)
if [[ -n "$hatches" ]]; then
  echo "verify-quod: escape hatch in the package:" >&2; echo "$hatches" >&2; exit 1
fi

# --- 3. proofs and generated Python ----------------------------------------
cd "$pkg"
build="$(mktemp -d)"; log="$build/quod.log"; trap 'rm -rf "$build"' EXIT
status=0
"$quod" build security_property.quod --target python -o "$build/py" --budget 0 --reverify >"$log" 2>&1 || status=$?
grep -E 'error|warning: not fully proved|^built|^rejected' "$log" || true
if ((status != 0)) || grep -qE ': error:|not fully proved' "$log" || ! grep -q '^built ' "$log"; then
  echo "❌ lib-quod-security-property: quod build (verification) FAILED" >&2; exit 1
fi

# --- 4. runtime tests -------------------------------------------------------
(cd tests && QUOD_BUILD="$build/py" python3 -m unittest -q test_examples)

echo "✅ lib-quod-security-property: verified (budget 0), Python built, runtime tests pass"
