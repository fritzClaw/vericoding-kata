---
id: lib-quod-security-property
status: draft
owner: fritzClaw
---

# lib-quod-security-property — the round trip (T1–T4) of lib-security-property, in Quod

## Intent

Bring the round-trip guarantees of `lib-security-property` (Verus) to
[Quod](https://github.com/quod-lang/quodlang), the agent-first language the
survey (`docs/agent-languages-parser-roundtrip-survey.md`, §4.1 and §9) ranks
closest to this pipeline. For **every** escape table that meets conditions
C0–C4, encoding records or grouped documents is injective, and a strict
decoder inverts it exactly: parse(unparse(x)) = x, the correctness criterion
of Hermerschmidt, Kugelmann and Rumpe (IEEE SPW 2015). So a file name can
never forge a record delimiter, a `NAME:` header or a group separator. One
proof covers every table, and the ready-made `backslash` table (vls's) is
shown to meet the conditions.

This is the survey's recommendation 6 carried through: not only the T3
*statement* but its proof, checked by Quod's own verifier.

## Quod facts that shape the design (found while exploring)

- Contracts quantify only over bounded ranges (`forall i in a..b`). A
  universal statement over unbounded values ("for every document") is a
  **lemma**, whose parameters are universally quantified. A recursive lemma
  with `decreases` is a proof by induction.
- **Generics are copied per use and proved only for the types they are used
  with**, and type parameters have no constraints. So a generic `Codec` type
  would not give one proof for every codec. Quod has no function values
  either. The codec is therefore **data**: a table `seq<seq<int>>` of 256
  codes, a delimiter and a marker, with `requires codec_ok(table, d, m)`.
  (The survey's "codec as data" variant, rejected for Truss D2, natural here.)
- Expression functions (a body that is one expression) are known to the
  verifier by their definition, may appear in contracts, and compile to
  Python and C#. They are the spec functions *and* the executable code.
- `quod seal` / `contracts.lock` seal function contracts and the definitions
  they call, **but not lemmas**, so it cannot lock the theorem statements.
- Every `ensures` must determine its result (completeness check); lemmas are
  exempt. There is no `assume`/`admit`. `--runtime-checks` turns unproved
  obligations into run-time checks, which is the one way around a proof.
- `quod check FILE --function NAME` proves one function and takes the others
  as proved; that is how a pending spec checks its spec tests.
- Bytes are `int` in `0..256` (there is no `u8`).
- Quantifiers may appear in contracts and assertions only, not in function
  bodies, so predicates such as `codec_ok` and `wf_document` are recursive
  expression functions. Lemmas `reading_codec_ok` and `reading_wf_document`
  state their quantified meaning, as the Verus library writes it (proved in
  the vericode stage). A `property` clause would say the same, but it is
  proved where the function is defined, and the checker spent minutes on
  its counterexample runs over 256-entry tables.
- A spec test does not unfold `backslash_table()` (256 recursive steps):
  it requires of its table `t` that `t[b] == backslash_code(b)` for every
  byte, and `theorem_backslash_table` proves that `backslash_table()` is such
  a table, so the spec tests are not vacuous.

## Interface

- Quod module `quod/security-property/security_property.quod` (+ tests).
- Codec: `table: seq<seq<int>>`, `d: int`, `m: int`; `codec_ok(table, d, m)`.
- Spec functions (same shape as the Verus library): `encode`,
  `encode_all`, `unparse_lines`, `unparse_records`, `count_byte`,
  `struct Group { header: option.Option<seq<int>>, names: seq<seq<int>> }`,
  `wf_document`, `group_lines`, `groups_lines`, `join_groups`,
  `unparse_document`.
- Decoders (expression functions, bodies are vericode): `decode_records`,
  `decode_document`.
- Theorems as lemmas (statements frozen, bodies vericode).
- `backslash_table()`; `prefix_table()` (pre-fix B1 table) for E4.

## Decisions

| #   | Question | Decision | Spec clause |
|-----|----------|----------|-------------|
| D1  | Where are the theorems proved? | In Quod's verifier, Quod built from source at commit `aeae92c5388d8f885604e168529a0b84f53757da` (Quod 1.0.1) with z3 4.12.1, the version Quod's releases bundle. No Verus, no shared code; the Verus library is untouched. *(Release binaries are not reachable from the agent's environment, so the gate builds from source; agent default; review.)* | — (toolchain) |
| D2  | How is the library generic? | **Codec as data**: every spec function, decoder and theorem takes `(table, d, m)`; theorems `requires codec_ok(table, d, m)`. One proof covers every table. | `codec_ok` |
| D3  | Conditions on a codec? | lib-security-property D3, over indices `0..256`: C0 `d != m`; C1 every code non-empty; C2 no code contains `d`; C3 prefix-free; C4 no code starts with `m`. Plus representation facts that Verus gets from `u8`: the table has 256 entries, every table byte and `d`, `m` are in `0..256`. | `codec_ok` |
| D4  | Which shapes? | As lib-security-property D2/D7, definition for definition, so the bytes are the Verus library's on every input. Data byte strings must hold bytes (`0..256`), which `u8` gives in Verus. | `unparse_records`, `unparse_document`, `wf_document`, `is_bytes` |
| D5  | How are T2/T3 stated without unbounded quantifiers? | Lemmas over the decoders: (a) **round trip** `decode(unparse(x)) == Some(x)` (well-formed `x` for documents); (b) **strictness** `decode(s) == Some(y)` ⇒ `unparse(y) == s` (and `y` well formed, all bytes); (c) **`None` is exact**: `decode(s) == None` ⇒ `unparse(x) != s` for every (well-formed) `x`; (d) **injectivity**. (a)+(b) pin the decoder on every input, so its definition is free (vericode). | `theorem_*` lemmas |
| D6  | Executable functions? | The spec unparsers are executable (expression functions); `decode_records`, `decode_document` are the decoders. All compile to Python. | — |
| D7  | T1 (exact record count)? | Included: `count_byte(unparse_records(rs), d) == len(rs)`. | `theorem_record_count` |
| D8  | T4 (chunked counting)? | Included: `count_byte(a + b, x) == count_byte(a, x) + count_byte(b, x)`. *(Agent default: one-line lemma.)* | `theorem_count_concat` |
| D9  | Which table ships? | `backslash_table()` = vls's table (kata 0002 D12): `\` → `\\`, LF → `\n`, TAB → `\t`, `:` → `\:`, other printable ASCII 0x20–0x7E as itself, every other byte → `\x` + 2 lowercase hex digits; delimiter LF, marker `:`. A lemma proves it meets `codec_ok`. | `theorem_backslash_ok` |
| D10 | Regression for bug B1? | Included: the pre-fix table (`:` written literally) violates `codec_ok`, proved with witness byte `:` (C4). | `theorem_prefix_table_rejected` |
| D11 | Escape-family builder (lib D14)? | Out of scope; the table is written directly. | — |
| D12 | Gate? | Separate and minimal, as Truss D12: `scripts/verify-quod.sh` builds the pinned Quod if missing, runs `quod check` on the package, refuses `--runtime-checks` and escape hatches, builds Python and runs the runtime tests. Not in CI, not in `vc.py`. | — (pipeline) |
| D13 | What protects the approved spec? | Convention and review, as Truss D13. Editable parts are marked with the repo's own comment regions (`// <vc-helpers>`, `// <vc-code>`): decoder bodies, lemma bodies, helpers. Everything else is frozen. `contracts.lock` is not used (it cannot hold lemmas). | — (review) |
| D14 | What if Quod can't express or prove part of D5? | **Stop and report** (rule 3) with a minimal example; no silent narrowing. | — |
| D15 | Decoder performance, recursion depth in generated Python? | Not verified (as lib D12). | — |

## Examples

| #  | Codec / input | Expected | Plausible wrong answer the spec must reject |
|----|---------------|----------|---------------------------------------------|
| E1 | `backslash`, records `["a⏎b", "c"]` | bytes `a\nb⏎c⏎`, delimiter count 2, decodes back to the same records | count 3 |
| E2 | `backslash`, document `[{-, [a]}, {x:, [b:]}]` | `a⏎⏎x\::⏎b\:⏎`, which decodes back to the same document | header `x` + name `:` prints the same bytes |
| E3 | strict decoding with `backslash`: `\q⏎`, `\x41⏎`, `a` (no final LF); as a document also `⏎` | `None` each | any of them accepted |
| E4 | the pre-fix table (`:` literal) | violates `codec_ok`: C4 fails for byte `:` | accepted |
| E5 | `backslash`, records `[]` and document `[]` | empty bytes; empty bytes decode to `Some([])` | `None`, or a record holding the empty string |
| E6 | `backslash`, records `[""]` | `⏎` (one empty record), count 1 | empty output |

## Properties

- P1 Every table with `codec_ok` gets T1–T4 with no further proof.
- P2 The conditions aren't vacuous: `backslash_table()` meets them.
- P3 The conditions catch the real bug B1 (E4).

## Not verified

- The Quod toolchain: compiler, verifier, Python/C# backends, z3, at the
  pinned commit. This is Quod's trust base, the counterpart of Verus/vstd/Z3.
- Decoder performance and recursion depth in the generated code (D15).
- The spec freeze: by convention and review (D12, D13).

## Open questions

None.
