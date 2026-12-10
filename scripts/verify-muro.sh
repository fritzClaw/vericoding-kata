#!/usr/bin/env bash
# Gate of lib-muro-security-property (intent D12): separate and minimal, not
# in CI, not in tools/vc.py, not in scripts/verify.sh.
#
#   scripts/verify-muro.sh
#
# 1. Toolchain: Muro at the pinned commit, built with mix (Elixir/Erlang
#    needed) if missing.
# 2. Escape hatches: no `axiom`, no import of `classical`, no `?` holes.
# 3. `mix muro.check` of lib.muro (decoders and proofs, importing spec.muro),
#    then of examples.muro (E1-E6 on the real decoders): each must print
#    "All terms check" and never "out of fuel". backslash-ok is proved by
#    evaluation, so each check takes several minutes.
#
# The spec (spec.muro, examples.muro, and lib.muro outside <vc-helpers>/
# <vc-code>) is frozen by convention and review (intent D13).
set -euo pipefail

MURO_COMMIT=40f7a17dd9f26aa81c67bb544f717c2b9859777b   # Muro 0.27.9
FUEL=20000

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
pkg="$repo_root/muro/security-property"
MURO_HOME="${MURO_HOME:-$HOME/.cache/vericoding-kata/muro}"

# --- 1. toolchain -----------------------------------------------------------
[[ -d /opt/elixir/bin ]] && export PATH="/opt/elixir/bin:$PATH"
command -v mix >/dev/null || { echo "verify-muro: mix (Elixir) not found" >&2; exit 1; }
export LC_ALL=C.UTF-8 ELIXIR_ERL_OPTIONS="+fnu" MIX_ENV=prod
if [[ ! -f "$MURO_HOME/mix.exs" ]]; then
  echo "verify-muro: building Muro $MURO_COMMIT into $MURO_HOME"
  rm -rf "$MURO_HOME"
  git clone -q https://github.com/murolang/muro "$MURO_HOME"
  git -C "$MURO_HOME" checkout -q "$MURO_COMMIT"
  (cd "$MURO_HOME" && mix local.hex --force >/dev/null && mix deps.get >/dev/null && mix compile >/dev/null)
fi
[[ "$(git -C "$MURO_HOME" rev-parse HEAD)" == "$MURO_COMMIT" ]] \
  || { echo "verify-muro: $MURO_HOME is not at $MURO_COMMIT" >&2; exit 1; }

# --- 2. escape hatches ------------------------------------------------------
# comments start with `--`; strip them before looking at the code
code() { sed -E 's/--.*$//' "$1"; }
bad=0
for f in "$pkg"/*.muro; do
  if code "$f" | grep -nE '\baxiom\b|classical|\?' >/dev/null; then
    echo "verify-muro: escape hatch in $(basename "$f"):" >&2
    code "$f" | grep -nE '\baxiom\b|classical|\?' >&2
    bad=1
  fi
done
((bad == 0)) || exit 1

# --- 3. proofs --------------------------------------------------------------
for book in lib.muro examples.muro; do
  out="$(cd "$MURO_HOME" && mix muro.check --fuel "$FUEL" "$pkg/$book" 2>&1)" || true
  echo "$book: $(echo "$out" | grep -E 'All terms check|error|hole|fuel' | head -5)"
  if ! grep -q 'All terms check' <<<"$out" || grep -qi 'out of fuel' <<<"$out"; then
    echo "❌ lib-muro-security-property: $book FAILED" >&2
    echo "$out" | tail -20 >&2
    exit 1
  fi
done
echo "✅ lib-muro-security-property: lib.muro and examples.muro, all terms check"
