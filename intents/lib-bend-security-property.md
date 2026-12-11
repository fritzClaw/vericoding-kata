---
id: lib-bend-security-property
status: draft
owner: fritzClaw
---

# lib-bend-security-property — the round trip (T1–T4) of lib-security-property, in Bend 2

## Intent

Bring the round-trip guarantees of `lib-security-property` (Verus) to
[Bend 2](https://github.com/bendlang/bend), whose `LAWS.bend` / `PROOF.bend`
convention (survey §4.4, §9 item 3) is this pipeline's intent → spec →
vericode split in Bend's own terms. For **every** escape table that meets
conditions C0–C4, encoding records or grouped documents is injective, and a
strict decoder inverts it exactly: parse(unparse(x)) = x (Hermerschmidt,
Kugelmann and Rumpe, IEEE SPW 2015). So a file name can never forge a record
delimiter, a `NAME:` header or a group separator. One proof covers every
table, and vls's `backslash` table is shown to meet the conditions.

## Bend facts that shape the design (found while exploring)

- Dependent types; a `law` is a claim, proved by a `def` of the same name.
  By Bend's convention `LAWS.bend` holds the claims (the human's) and
  `PROOF.bend` the proofs (the AI's); `bend PROOF.bend` prints
  `ALL PROOFS CHECK` only when every law is proved, `SOME PROOFS FAIL` while
  one is open or false.
- **Functions are affine `Type` values**: a closure may be called at most
  once. A codec passed as a function `code: Nat -> List<Nat>` could not be
  called per byte. Lists of `Nat` are `Data` (reusable), so the codec is
  **data**: a table `List<List<Nat>>`, a delimiter and a marker.
- `Nat` is a Peano datatype, so byte equality is decidable and provable by
  induction. Bytes are `Nat`s below 256.
- No mutual recursion; termination is structural, read left to right.
  `match` only on parameters and pattern variables (helper defs otherwise).
- Escape hatches: `@unsafe def` (skips termination; checks then print
  `SOME PROOFS FAIL`), `?TODO`, foreign `import "./x.js"`/`.c` bodies.
- `bend PROOF.bend --verdict` re-checks with BendTT's Lean-proved kernel, but
  needs Lean v4.34.0 from GitHub releases, which the agent's environment
  cannot reach.
- A closed computation over the 256-entry table checks by `{==}` in seconds
  (measured: the full quadratic C3 check, about 8 s).
- A hypothesis that is a *function* (an erased `@b -> P(b)`) cannot be
  applied twice ("consumed more than once"), but an equality on a `Bool`
  (`+h: {P(x) == True{} : Bool}`) is reusable data. So the conditions and
  predicates are **`Bool`-valued** functions, and laws take them as such
  equalities; laws `reading_codes` and `reading_prefix_free` state what
  `codec_ok` means byte by byte.

## Interface

- Bend package `bend/security-property/`, Bend's own layout:
  - `SPEC.bend` — the model: codec, `codec_ok`, `encode`,
    `unparse_records`, `count_byte`, `Group`, `wf_document`,
    `unparse_document`, byte-ness predicates (all predicates `Bool`),
    `backslash` and `prefix_table`, and the spec tests (`spec_e*`, checked
    by computation whenever the file is checked).
  - `main.bend` — the decoders `decode_records`, `decode_document`
    (signatures frozen, bodies vericode).
  - `LAWS.bend` — the theorems and the examples as laws.
  - `PROOF.bend` — the proofs.

## Decisions

| #   | Question | Decision | Spec clause |
|-----|----------|----------|-------------|
| D1  | Where are the theorems proved? | In Bend's checker (`bend2/main.ts`) at commit `7ac3ae514b9b3f7caf9ba579e3a3fab012072554`, run by bun 1.4.5 from a checkout. *(Release archives are not reachable from the agent's environment; `bun bend2/main.ts` is Bend's documented checkout route; agent default; review.)* | — (toolchain) |
| D2  | How is the library generic? | **Codec as data**: `type Codec: Codec{table, delim, marker}`; every law takes `for +c: Codec` and `for +ok: {Spec.codec_ok(c) == True{} : Bool}`. | `Codec`, `codec_ok` |
| D3  | Conditions on a codec? | lib-security-property D3 over bytes `< 256`: C0 `d != m`; C1 every code non-empty; C2 no code contains `d`; C3 prefix-free; C4 no code starts with `m`. Plus the representation facts `u8` gives in Verus: 256 entries, every table byte and `d`, `m` below 256. | `codec_ok`, laws `reading_*` |
| D4  | Which shapes? | As lib-security-property D2/D7, definition for definition, so the bytes are the Verus library's on every input (`join_groups` recurses from the left where Verus appends from the right: the same lines). Data byte strings must hold bytes (`< 256`). | `unparse_records`, `unparse_document`, `wf_document`, byte predicates |
| D5  | How are T2/T3 stated? | Laws over the decoders: (a) **round trip** `decode(c, unparse(c, x)) == Some(x)` (well-formed `x` for documents); (b) **strictness** `decode(c, s) == Some(y)` ⇒ `unparse(c, y) == s` (and `y` well formed, all bytes); (c) **`None` is exact**: `decode(c, s) == None` ⇒ `unparse(c, x) != s` for every (well-formed) `x`; (d) **injectivity**. (a)+(b) pin the decoder on every input, so its body is free (vericode). | laws in `LAWS.bend` |
| D6  | Executable functions? | The `SPEC.bend` unparsers run as they are; `decode_records`, `decode_document` in `main.bend`. | — |
| D7  | T1 (exact record count)? | Included. | law `record_count` |
| D8  | T4 (chunked counting)? | Included. *(Agent default.)* | law `count_concat` |
| D9  | Which table ships? | `backslash` = vls's table (kata 0002 D12), delimiter LF, marker `:`. A law states it meets `codec_ok`. | law `backslash_ok` |
| D10 | Regression for bug B1? | Included: the pre-fix table (`:` literal) does not meet `codec_ok` (C4 fails for `:`). | law `prefix_table_rejected` |
| D11 | Escape-family builder? | Out of scope. | — |
| D12 | Gate? | Separate and minimal, as Truss D12: `scripts/verify-bend.sh` fetches the pinned Bend checkout and bun if missing, requires `ALL PROOFS CHECK` from `bend PROOF.bend`, and refuses `@unsafe`, `?` holes and foreign imports in the package. Not in CI, not in `vc.py`. | — (pipeline) |
| D13 | What protects the approved spec? | Convention and review (Truss D13), in Bend's own split: `SPEC.bend` and `LAWS.bend` are frozen; `main.bend` signatures are frozen and its bodies are vericode (marked `# <vc-code>`); `PROOF.bend` is vericode. | — (review) |
| D14 | What if Bend can't express or prove part of D5? | **Stop and report** (rule 3); no silent narrowing. | — |
| D15 | Decoder performance? | Not verified. | — |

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

- P1 Every codec with `codec_ok` gets T1–T4 with no further proof.
- P2 The conditions aren't vacuous: `backslash` meets them.
- P3 The conditions catch the real bug B1 (E4).

## Not verified

- The Bend toolchain (`bend2/bend.ts` checker, bun) at the pinned commit.
  Bend has `Type : Type` and no positivity check; its consistency argument is
  the live/dead wall proved for BendTT in `bend2/bendtt.lean`. The second,
  kernel check (`--verdict`) is not run (needs Lean from GitHub releases).
- Decoder performance (D15).
- The spec freeze: by convention and review (D12, D13).

## Open questions

None.
