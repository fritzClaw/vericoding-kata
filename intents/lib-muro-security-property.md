---
id: lib-muro-security-property
status: draft
owner: fritzClaw
---

# lib-muro-security-property — the round trip (T1–T4) of lib-security-property, in Muro

## Intent

Bring the round-trip guarantees of `lib-security-property` (Verus) to
[Muro](https://github.com/murolang/muro), the survey's kernel-checked
candidate with the strictest checker discipline (§4.3, §9 item 2): nothing is
inferred, the agent writes every proof step, and `mix muro.check` accepts the
file or names each definition that fails. For **every** escape table that
meets conditions C0–C4, encoding records or grouped documents is injective,
and a strict decoder inverts it exactly: parse(unparse(x)) = x (Hermerschmidt,
Kugelmann and Rumpe, IEEE SPW 2015). So a file name can never forge a record
delimiter, a `NAME:` header or a group separator. One proof covers every
table, and vls's `backslash` table is shown to meet the conditions.

## Muro facts that shape the design (found while exploring)

- A book holds `spec` (meaning), `evidence` (proofs) and `run` (programs)
  definitions; evidence never becomes run. Identity types `{a ≡ b : A}`,
  `refl` by conversion, `rewrite` with an explicit motive, `match` with an
  explicit motive. No tactics, implicits or unification.
- `Nat` is Peano. Byte equality is decidable and provable by induction.
  (`U8` builtins reduce only on closed literals, so a generic proof can't use
  them.) Bytes are `Nat`s below 256.
- **Affine by default.** A field bound by `match` has the quantity its
  constructor declares, so `std:list.muro`'s `List` gives affine fields. The
  library declares its own list types with reusable (`+`) fields.
- `param` makes a library generic, but a library with params is checked
  *in the book that supplies them*, against that supplier's definitions. To
  make every theorem a statement about an arbitrary codec, the codec is an
  **explicit argument** of every definition instead.
- Escape hatches: `axiom NAME : evidence T` declarations,
  `import "std:classical.muro"` (excluded middle, an axiom), and `?` holes
  (always refused). `mix muro.check` lists the axioms a book reaches.
- Evidence calls discard the uses of their arguments, but λ-binders inside
  a proof are affine. Bool-valued predicates make the conditions decidable
  by `refl` on a closed table, and a hypothesis `{codec_ok c ≡ true : Bool}`
  is an ordinary argument. So, as in the Bend port, the conditions and
  predicates are **`Bool`-valued** run functions; `ReadingCodes` and
  `ReadingPrefixFree` state what `codec_ok` means byte by byte.
- `A × B × C` is `(A × B) × C`.
- The checker is fuelled; `out of fuel` is not acceptance. Measured: the
  quadratic C3 check of the 256-entry table by `refl` takes about 5 minutes
  at `--fuel 20000`.
- Toolchain: Muro's `mix.exs` asks Elixir `~> 1.15`; the agent's environment
  has Erlang/OTP 25 from Ubuntu, with Elixir 1.17.3 from hex's builds. (The
  repo's own `mise.toml` pins Elixir 1.20.4/OTP 29; one unrelated CLI
  command, `synth`, needs Elixir 1.18.)

## Interface

- Muro books under `muro/security-property/`:
  - `spec.muro` — the model: data types, `codec_ok`, `encode`,
    `unparse_records`, `count_byte`, `wf_document`, `unparse_document`, byte
    predicates (all `Bool`), `backslash`, `prefix_table`, the **theorem
    statements as `spec` types**, parameterised by the decoders, and the
    spec tests about the model (`spec-e*`, closed equations by `refl`).
  - `lib.muro` — the decoders (`run`) and the proofs (`evidence`), one
    definition per theorem statement, whose type is that statement applied
    to the decoders.
  - `examples.muro` — the decoders on the examples, closed equations
    checked by `refl`.

## Decisions

| #   | Question | Decision | Spec clause |
|-----|----------|----------|-------------|
| D1  | Where are the theorems proved? | In Muro's checker (`mix muro.check`) at commit `40f7a17dd9f26aa81c67bb544f717c2b9859777b` (Muro 0.27.9), built with mix. *(The self-contained release binary is not reachable from the agent's environment; agent default; review.)* | — (toolchain) |
| D2  | How is the library generic? | **Codec as an explicit argument** (a table of 256 codes as data, a delimiter, a marker); every theorem is a Π over the codec and `{codec_ok c ≡ true : Bool}`. Not `param` (see above). | `codec_ok`, theorem types |
| D3  | Conditions on a codec? | lib-security-property D3 over bytes `< 256`: C0 `d != m`; C1 every code non-empty; C2 no code contains `d`; C3 prefix-free; C4 no code starts with `m`. Plus the representation facts `u8` gives in Verus: 256 entries, every table byte and `d`, `m` below 256. | `codec_ok` |
| D4  | Which shapes? | As lib-security-property D2/D7, definition for definition, so the bytes are the Verus library's on every input (`join_groups` recurses from the left where Verus appends from the right: the same lines). Data byte strings must hold bytes (`< 256`). | `unparse_records`, `unparse_document`, `wf_document`, byte predicates |
| D5  | How are T2/T3 stated? | As `spec` types over a decoder `dec`: (a) **round trip** `dec c (unparse c x) ≡ just x` (well-formed `x` for documents); (b) **strictness** `dec c s ≡ just y` ⇒ `unparse c y ≡ s` (and `y` well formed, all bytes); (c) **`None` is exact**: `dec c s ≡ nothing` ⇒ `unparse c x ≡ s` is `Empty` for every (well-formed) `x`; (d) **injectivity**. `lib.muro` gives evidence of each for its decoders. (a)+(b) pin the decoder on every input. | theorem types in `spec.muro` |
| D6  | Executable functions? | The unparsers are `run` definitions in `spec.muro`; the decoders are `run` definitions in `lib.muro`. Emit can compile them (Elixir, C, Rust, JS, …). | — |
| D7  | T1 (exact record count)? | Included. | `RecordCount` |
| D8  | T4 (chunked counting)? | Included. *(Agent default.)* | `CountConcat` |
| D9  | Which table ships? | `backslash` = vls's table (kata 0002 D12), delimiter LF, marker `:`. A theorem type states it meets `codec_ok`. | `BackslashOk` |
| D10 | Regression for bug B1? | Included: the pre-fix table (`:` literal) does not meet `codec_ok` (C4 fails for `:`). | `PrefixTableRejected` |
| D11 | Escape-family builder? | Out of scope. | — |
| D12 | Gate? | Separate and minimal, as Truss D12: `scripts/verify-muro.sh` builds the pinned Muro if missing, checks the books, and refuses `axiom`, `classical.muro`, holes and an `out of fuel`. Not in CI, not in `vc.py`. | — (pipeline) |
| D13 | What protects the approved spec? | Convention and review (Truss D13): `spec.muro` and `examples.muro` are frozen; in `lib.muro` the names and types of the theorem definitions are frozen and the bodies are vericode, marked by `-- <vc-helpers>` / `-- <vc-code>` regions. | — (review) |
| D14 | What if Muro can't express or prove part of D5? | **Stop and report** (rule 3); no silent narrowing. | — |
| D15 | Decoder performance? | Not verified. | — |

## Examples

| #  | Codec / input | Expected | Plausible wrong answer the spec must reject |
|----|---------------|----------|---------------------------------------------|
| E1 | `backslash`, records `["a⏎b", "c"]` | bytes `a\nb⏎c⏎`, delimiter count 2, decodes back to the same records | count 3 |
| E2 | `backslash`, document `[{-, [a]}, {x:, [b:]}]` | `a⏎⏎x\::⏎b\:⏎`, which decodes back to the same document | header `x` + name `:` prints the same bytes |
| E3 | strict decoding with `backslash`: `\q⏎`, `\x41⏎`, `a` (no final LF); as a document also `⏎` | `nothing` each | any of them accepted |
| E4 | the pre-fix table (`:` literal) | violates `codec_ok`: C4 fails for byte `:` | accepted |
| E5 | `backslash`, records `[]` and document `[]` | empty bytes; empty bytes decode to `just []` | `nothing`, or a record holding the empty string |
| E6 | `backslash`, records `[""]` | `⏎` (one empty record), count 1 | empty output |

## Properties

- P1 Every codec with `codec_ok` gets T1–T4 with no further proof.
- P2 The conditions aren't vacuous: `backslash` meets them.
- P3 The conditions catch the real bug B1 (E4).

## Not verified

- The Muro toolchain (parser, checker `lib/muro/check.ex`, which is an
  unproved Elixir mirror of the Agda specification; emitters) at the pinned
  commit, and the Elixir/OTP it runs on.
- Decoder performance (D15); unary `Nat` makes decoding slow.
- The spec freeze: by convention and review (D12, D13).

## Open questions

None.
