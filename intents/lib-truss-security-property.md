---
id: lib-truss-security-property
status: grilled
owner: fritzClaw
---

# lib-truss-security-property — the round trip (T1–T3) of lib-security-property, in Truss

## Intent

Bring the round-trip guarantees of `lib-security-property` (Verus) to
[Truss](https://github.com/finiteloop/truss). For **every** escape table that
meets conditions C0–C4, encoding records or grouped documents is injective,
and a strict decoder inverts it exactly: parse(unparse(x)) = x, the
correctness criterion of Hermerschmidt, Kugelmann and Rumpe (IEEE SPW 2015).
So a file name can never forge a record delimiter, a `NAME:` header or a
group separator. The library is generic over the table, so a new table only
needs a provider and its proofs. Its first consumer is kata 0005 (`trls`).

## Truss facts that shape the design (found while grilling)

- Truss's proof language has `model predicate`, `model function`,
  `model lemma`, `Seq<T>` and bounded `forall`/`exists`. **Model functions
  can only return integers**, so `unparse(x)` can't be a mathematical
  function as in Verus. The round trip has to be stated as a relation, with
  contracts on functions that actually run (D5).
- Quantifiers range over bounded indices only. So "no AST unparses to these
  bytes" (the `None` arm of the Verus decoders) has to be stated some other
  way (D5).
- Truss expresses genericity through contracts with swappable providers.
  An opaque type can carry `{ abstract }` predicates and
  `proof { abstract }` lemmas that each provider refines and proves, as in
  Truss's own `OwningMap` contract. There are no abstract model functions.
- Truss's own library lists a general encode/decode round-trip theorem as
  open (HPACK), so this is new ground for Truss.

## Interface

- Truss packages under `truss/security-property/`. Exact Truss types and
  signatures are fixed in the spec stage.
  - Contract `Codec`: an opaque codec type; abstract predicates for "these
    bytes are the code of byte `b`", the delimiter and the marker; abstract
    lemmas for C0–C4; exec operations to obtain the codec and append a
    byte's code.
  - Provider `backslash`: vls's table (`BackslashEscape`).
  - A contract for the theorems and exec functions, generic over `Codec` via
    `imports C = Codec`, plus one provider for it.
- An AST holds byte strings as (offset, length) windows into byte buffers
  (Truss has no `Seq<Seq<UInt8>>`). AST equality is content equality.

## Decisions

| #   | Question | Decision | Spec clause |
|-----|----------|----------|-------------|
| D1  | Where are the theorems proved? | In Truss's checker, Truss pinned at commit `281b9611f459b8e43b5934046649de40edeff162`. No Verus, no shared code; the Verus `lib-security-property` is untouched. | — (toolchain) |
| D2  | How is the library generic? | **Contract + providers.** Contract `Codec` with an opaque codec type, abstract predicates, and abstract lemmas for C0–C4. Each table is a provider and proves those lemmas in its `package.proof`. A table that breaks a condition fails to verify, at compile time. *(Chosen over "table as data + runtime `check_codec`".)* | `Codec` contract |
| D3  | Conditions on a codec? | Exactly lib-security-property D3: C0 `delim != marker`; C1 every code non-empty; C2 no code contains `delim`; C3 prefix-free (no code is a prefix of another byte's code); C4 no code starts with `marker`. | abstract lemmas C0–C4 |
| D4  | Which shapes? | As lib-security-property D2/D7. **Records**: each value encoded and followed by `delim`. **Grouped documents**: groups separated by an empty line, each with an optional header `encode(name) + marker` and its names. Well formed: all names non-empty; only the first group may lack a header; a headerless group isn't empty. | `unparses_records`, `unparses_document`, `wf_document` |
| D5  | How are T2/T3 stated without Seq-valued model functions? | **Relation + strict decoder.** Model predicates `unparses_records(codec, x, bytes)` and `unparses_document(codec, x, bytes)`. (a) Each encoder ensures `unparses_*(codec, x, output)`. (b) A decoder returns `Some(y)` only if `unparses_*(codec, y, input)` holds (and `y` is well formed, for documents). (c) **Injectivity** lemma: `unparses_*(codec, x, b)` and `unparses_*(codec, y, b)` imply `x == y`. (d) **Completeness / strictness:** a decoder returns `None` only if no (well-formed) AST unparses to the input. Truss can't quantify over ASTs, so (d) is stated through a byte-level rejection predicate over input positions, plus a lemma that it contradicts every `unparses_*`. (a)–(d) together give lib-security-property's T2/T3: round trip, strictness, injectivity. *(Rejected: a round-trip function alone, which proves no strictness or injectivity.)* | decoder/encoder contracts, injectivity and rejection lemmas |
| D6  | Executable functions? | `unparse_records`, `decode_records`, `unparse_document`, `decode_document`, generic over `Codec`. Every one declares `terminates` (no trap, no endless loop). | contracts |
| D7  | T1 (exact record count)? | **Included:** if `unparses_records(codec, x, bytes)`, then the number of `delim` bytes in `bytes` equals the number of records. This is why `trls DIR \| wc -l` is exact. | T1 lemma (`count_byte` as a ranked model function) |
| D8  | T4 (chunked counting)? | Out of scope: no counting tool in Truss for now. | — |
| D9  | Which providers ship? | `backslash` = vls's table (kata 0002 D12): `\` → `\\`, LF → `\n`, TAB → `\t`, `:` → `\:`, other printable ASCII 0x20–0x7E as itself, every other byte → `\x` + 2 lowercase hex digits; delimiter LF, marker `:`. | `backslash` provider |
| D10 | Regression for bug B1? | **Included:** a provider with vls's pre-fix table (`:` written literally) must **fail** to verify C4. It is an expected-rejection case in `package.tests` (witness byte `:`). This is header-injection bug B1 from `katas/0002-ls/vls-injection.md`. | rejection case |
| D11 | Escape-family builder (lib D14)? | Out of scope. Tables are written directly as providers. *(Agent default; not asked.)* | — |
| D12 | Gate? | Separate and minimal for now: `scripts/verify-truss.sh` installs the pinned Truss if missing, then runs `truss check` and `truss test` on the Truss packages, plus kata 0005's diff test. Not in CI and not in `vc.py`: no hash lock, no escape-hatch scan. | — (pipeline) |
| D13 | What protects the approved spec? | Convention only (CLAUDE.md rule 1, no CODEOWNERS change). In Truss terms, **contract files are the spec** (signatures, model predicates, abstract lemmas, spec tests), and **providers plus `package.proof` are the vericode**. Likewise by convention (rule 2): no `external` declarations in our packages, and every contract function declares `terminates`. | — (review) |
| D14 | What if Truss can't express or prove part of D5? | **Stop and report** (rule 3): a minimal Truss example of what fails, then back to the human. No silent narrowing, e.g. to one concrete table. | — |
| D15 | Decoder performance? | Not verified (as lib-security-property D12). | — |

## Examples

| #  | Codec / input | Expected | Plausible wrong answer the spec must reject |
|----|---------------|----------|---------------------------------------------|
| E1 | `backslash`, records `["a⏎b", "c"]` | bytes `a\nb⏎c⏎`, delimiter count 2, decodes back to the same records | count 3 |
| E2 | `backslash`, document `[{-, [a]}, {x:, [b:]}]` | `a⏎⏎x\::⏎b\:⏎`, which decodes back to the same document | decoding as header `x` + name `:` |
| E3 | strict decoding with `backslash`: `\q⏎`, `\x41⏎`, `a` (no final LF); as a document also `⏎` | `None` each | any of them accepted |
| E4 | provider with the pre-fix table (`:` literal) | rejected by the checker: C4 fails for byte `:` | verifies |
| E5 | `backslash`, records `[]` and document `[]` | empty bytes; empty bytes decode to `Some([])` | `None`, or a record containing the empty string |
| E6 | `backslash`, records `[""]` | `⏎` (one empty record), count 1 | empty output |

## Properties

- P1 Every `Codec` provider that verifies gets T1–T3 with no further proof.
- P2 The conditions aren't vacuous: the `backslash` provider verifies (kata 0005 uses it).
- P3 The conditions catch the real bug B1 (E4).

## Not verified

- The Truss toolchain: compiler, proof checker, audited host adapters, at
  the pinned commit. This is Truss's own trust base, the counterpart of Verus/vstd/Z3.
- Decoder performance (D15).
- How a consumer writes the bytes (for `trls`: its shell, see kata 0005).
- The spec freeze and the bans on `external` and missing `terminates`: by
  convention and review, not checked by the minimal gate (D12, D13).

## Open questions

None.
