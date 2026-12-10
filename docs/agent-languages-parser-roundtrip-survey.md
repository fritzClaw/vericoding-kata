# Agent languages with mandatory formal verification vs. the parser round trip

*Survey for vericoding-kata · desk research · state of 2026-12-10*

## TL;DR

- **Bar.** The yardstick is `lib-security-property` T3: for every well-formed AST
  `x`, `parse(unparse(x)) = Some(x)`, plus a strict decoder. It must hold generically
  for any codec that meets C0–C4. Proving it for all inputs needs induction, because
  the ASTs are unbounded nested sequences. Pure SMT (Z3 without user lemmas),
  bounded model checking and runtime contracts cannot get there.
- **Field.** I looked at about 135 named candidates:
  - the 69 entries of agentlanguages.dev;
  - 56 agent-first languages found on GitHub that are not in the catalogue;
  - about ten from the web, arXiv and conferences.

  Most of them are agent-first in name only, or they verify effects, types or
  integer ranges rather than functional properties.
- **Result.** No agent-first language has published this round trip; every verdict
  below is about what each one *can express*. Eight languages appear able to state
  T3 and prove it by induction over the executable code (✅). Four more could do it
  only through a relational encoding over flat buffers, as your Truss intent plans
  (🟡). 27 are in scope but fail the bar (extension chapter). The rest are out
  of scope (reject table).
- **Closest fit to your pipeline.**
  - **Quod**: Z3 with recursive lemmas and sequence-valued spec functions. Its
    sealed contracts work like your spec lock, and it refuses to build when an
    obligation is unproved.
  - **Codex** (Cobblestone): it already proves `reverse (reverse xs) === xs` by
    induction.
  - **Muro**: dependent types, with genericity through library parameters.
  - **Bend 2**: dependent types, with `LAWS.bend` aimed at agents.
  - **Aver**: universal laws exported to Lean.
- **Thermite and Vera, the two best-known mandatory-contract languages, cannot
  express T3 today.** Thermite's specification "cage" forbids it by design, and
  Vera's Tier 2 (quantifiers and lemmas) is specified but not implemented. Thermite
  lowers to Verus, so your existing Verus proof is the practical route there.

---

## 1. Decisions from the grilling

| #  | Question | Decision |
|----|----------|----------|
| D1 | Minimum bar to count as "capable" | The checker proves the round trip for **all** well-formed ASTs (unbounded). A bounded or sampled check does not count. **Relational encodings count** (as in `lib-truss-security-property` D5). Genericity over C0–C4, strictness, injectivity and T1 are graded columns, not part of the bar. |
| D2 | Scope | **Agent-first languages only, with strictly mandatory formal verification.** Opt-in verification is out of scope. Verus, Dafny, Lean, F* and similar appear only as base languages (§7). |
| D3 | "Extend in their base language" | **Both readings.** (a) What the language itself would need. (b) Whether the property can be proved in the language it lowers to or lives in. |
| D4 | Evidence depth | **Desk research only**: docs, papers and compiler source. Nothing was installed or run. |
| D5 | Mandatory with runtime fallback (Vera, Thermite, …) | **In scope, flagged**, if the obligation can be forced to a static proof. |
| D6 | In-scope languages that fail the bar | **Extension chapter plus a reject table** of every rejected candidate with its reason. |
| D7 | Output | Markdown for `vericoding-kata/docs/`, in English. |
| D8 | Defaults I set without asking | Paper-only or spec-only projects count if their spec language can be judged; they are flagged "no artifact". The search window is 2023 to 2026-12-10. |

## 2. The yardstick

From `lib-security-property/README.md` and `intents/lib-security-property.md` in
this repo:

- **T3 (round trip and strictness).** For every well-formed `x`,
  `parse_document::<C>(unparse_document::<C>(x)) == Some(x)`.
  `decode_document` returns `Some(d)` only if its input is the unparse of a
  well-formed document, and `d` is then unique. This is the correctness criterion
  of Hermerschmidt, Kugelmann and Rumpe (IEEE SPW 2015).
- **Genericity.** All theorems hold for every `C: Codec` that meets C0–C4. The
  codec is a table `code(b)`, a delimiter and a marker.
- **Also proved there.** T1 (exact record count), T2 (records injective),
  T3 (document injective) and T4 (chunked counting).

### What a language needs (the bar)

| Req | Meaning | Why |
|-----|---------|-----|
| R1 | Unbounded structured values: sequences of byte strings, or ADTs, in code and spec | ASTs and outputs are unbounded |
| R2 | Spec-level functions or relations over them, either sequence-valued or relational (D1) | `unparse` has to be a mathematical object |
| R3 | Universal quantification over unbounded values, either explicit `∀` or lemma/theorem parameters | "for every x" |
| R4 | User-directed induction (recursive lemmas, proof terms, tactics) or automatic induction | Z3 alone does no induction, and the property is inductive over nested sequences |
| R5 | A link to executable code: the theorem is about the functions that run, or proved equal to them | otherwise it proves a model |
| R6 | Static and unbounded: not bounded checking, sampling or runtime checks | D1 |

### Graded columns (not part of the bar)

| Col | Meaning |
|-----|---------|
| G1 | Generic over the codec, with C0–C4 as obligations (trait, typeclass, module parameter, abstract predicates, or a codec passed as data with a `requires codec_ok`) |
| G2 | Strictness: the decoder returns `None` only when no well-formed AST unparses to the input |
| G3 | Injectivity |
| G4 | T1 record count |

## 3. Method and sources

1. **Catalogue.** All 69 entries of agentlanguages.dev, from the source repo
   `aallan/agentlanguages`, using each entry's `key_idea`, `repo` and `maturity`.
2. **GitHub.** `gh search repos` by topic (`programming-language` combined with
   `formal-verification`, `smt`, `z3`, `lean4`, `refinement-types`,
   `theorem-proving`, `ai-agents`, `contracts`, `vericoding`, …). I cloned 77
   repositories and scanned their docs for quantifiers, lemmas, induction, spec
   functions, backends and runtime fallbacks. For every candidate that could plausibly
   pass, I read the relevant parts of the language docs and source.
3. **Web, arXiv and conferences.** Targeted searches covered ICSE, FSE, POPL, PLDI,
   OOPSLA, the Dafny workshop and arXiv cs.PL/cs.SE (2024–2026), plus blogs and
   Hacker News. No conference paper introduces an agent-first language with
   mandatory verification. The academic work is tools and benchmarks on
   Dafny, Verus and Lean, plus Bosque (§6).
4. **Secondary lists.** I cross-checked against `JGalego/awesome-vericoding` and
   the `cognitive-fab/poly` landscape (2026-09). Neither adds an agent-first
   language with mandatory verification.

Every verdict says what the documented language allows. **No candidate has published
this round trip, and I did not run any of them** (D4). Commit ids are given so
each claim can be re-checked.

---

## 4. Capable: the main list (✅)

All of these are agent-first, their verification is mandatory or flagged per D5,
and they meet R1–R6 as documented. Confidence refers to *expressibility*; the proof
effort is noted separately.

| Language | Repo @ commit | Engine | G1 generic | G2 strict | G3/G4 | Flags | Confidence |
|---|---|---|---|---|---|---|---|
| **Quod** | `quod-lang/quodlang` @ aeae92c (2026-12-09) | Z3 + recursive user lemmas | codec as data + `requires` | lemma over `(s, doc)` | ✓/✓ | refuses unproved by default; `--runtime-checks` is opt-in | High |
| **Codex** (Cobblestone) | `damiant3/Cobblestone` @ a22ce3e (2026-11-01) | dependent types, own unifier | function/record parameters (not checked) | ✓ | ✓/✓ | huge single-author system; bare metal | High |
| **Muro** | `murolang/muro` @ c7d4a0b (2026-12-09) | affine dependent type theory, own checker | ✓ `param` + Π over a codec record | ✓ | ✓/✓ | every proof step written out; fuelled checker; `axiom` exists | High |
| **Bend 2** | `bendlang/bend` @ 7ac3ae5 (2026-12-04) | dependent types | ✓ (Π over functions) | ✓ | ✓/✓ | laws are opt-in per project (`LAWS.bend`); `@unsafe` skips termination | High |
| **Omega** | `CathedralOS/Omega` @ f3d7ea01 (2026-12-09) | dependent core (Π, Σ, Id/J, inductive recursors) | ✓ traits with checked laws | ✓ | ✓/✓ | early implementation | Medium |
| **Aver** | `jasisz/aver` @ 526baec (2026-12-08) | Lean 4 kernel (export) | codec as data (no closures) | ✓ (law) | ✓/✓ | mandatory part is *sampled*; universal proof is the `aver proof --check` gate | Medium-High |
| **flang** | `digitable-lol/flang` @ 7e46da4 (2026-12-07) | fixed inference-rule table + user theorems | unclear | ✓ | ✓/✓ | Russian-first; no proof search | Medium |
| **Locque** | `jaggederest/locque` @ 6c3445a (2026-03-25) | dependent types (Pi/Sigma, equality, rewrite) | ✓ in principle | ✓ | ✓/✓ | thin proof library; inactive for 8 months | Low-Medium |

### 4.1 Quod

**Why it qualifies** (`spec/quod-0.1.md`):

- Expression functions can be used inside contracts, and the verifier knows their
  definitions. They can be recursive with `decreases`.
- `seq<T>`, recursive `enum`/`struct` types and unconstrained generics exist.
- A `lemma` has no result, its `ensures` is what it proves, and it is erased. A
  recursive lemma requires `decreases`, which makes it a proof by induction.
- Quantifiers are bounded index ranges, but lemma parameters give the unbounded
  `∀`.
- `--runtime-checks` replaces "refusing to build when an obligation is not proved",
  so refusing is the default. `unknown` or a timeout is an error.
- **Sealed contracts**: `contracts.lock`, and changes are proposals a person
  accepts. This is your spec lock under another name.

**How T3 maps.** Pass the codec as data: `code: seq<seq<int>>`, `d`, `m`, with
`requires codec_ok(code, d, m)`. C0–C4 are bounded quantifiers over `0..256`, so
one proof covers every table. This is the "table as data" variant you rejected for
Truss D2. In Quod it is the natural one, because generics are only proved per
instantiation and have no trait constraints. Then:

- `unparse`/`parse` are expression functions.
- `lemma roundtrip(code, d, m, doc)` has
  `ensures parse(...unparse(...doc)) == Some(doc)`.
- Strictness is two lemmas, `parse(s) == Some(x) ⇒ unparse(x) == s` and
  `parse(s) == None ⇒ unparse(doc) != s`.

**Risk.** Proof stability of Z3 over nested sequences. Bytes would be `seq<int>`
with range `requires`.

**Targets.** Python and C#.

### 4.2 Codex (Cobblestone)

**Why it qualifies.**

- Propositional equality `===` and structural induction with per-constructor
  subgoals. Proofs erase at emit (`TechnicalDetails.md` §4).
- `codex/test/reverse-reverse.codex` proves `reverse (reverse xs) === xs` through a
  chain of four lemmas, using `claim … for all … proof … induction on xs … qed` over
  the same functions that compile.
- T3 is the same shape, with more lemmas.
- Negative tests (`induction-list-unsound.codex`, …) show that the checker rejects
  unsound inductions.

**Caveat.** One very large, single-author system (OS, kernel, compiler). Genericity
over the codec would use function or record parameters; I did not find typeclass
documentation.

### 4.3 Muro

**Why it qualifies.**

- Every definition is `spec`, `evidence` or `run`, and evidence never becomes run.
- The language has identity types `{x ≡ y : A}`, `rewrite`, and `match` with an
  explicit motive.
- `examples/cshrl/std/list.muro` proves `map-cong` for all `xs : List A` by
  structural recursion.
- A library `param` is supplied by the importing book. That is how a generic codec
  library with C0–C4 obligations (as evidence parameters) would be written.
- An Agda proof covers a fragment of the checker (`README.md`, `manual/limits.md`).
- Targets include Elixir, C, Rust, Zig, Go, JS and Haskell. There is also
  `--backend lean`, but only *closed* evidence equations become Lean theorems.

**Caveats.**

- There are no tactics, no unification and no implicits; the agent writes every
  step.
- `Bytes` builtins reduce only on closed literals. Model bytes as `List U8`, as
  `examples/fnv.muro` does with a cons list.
- The checker is fuelled, and running out of fuel is not a verdict.
- `axiom` exists as evidence, so audit for it the way you scan for `assume`.

### 4.4 Bend 2

**Why it qualifies.**

- Dependent types: `{a == b : T}`, `{==}` for reflexivity, induction with the
  induction hypothesis, and rewriting with `%e` (`guide/GUIDE.md`, around lines
  286–348).
- `LAWS.bend` declares laws that the AI-written `PROOF.bend` must prove; the
  README pitches exactly this for agent-written code.
- T3 is a law over all documents.

**Flags (D5).**

- Laws are declared per project, and the gate is `bend PROOF.bend`, which the agent
  or CI has to run.
- `@unsafe def` skips the termination check.

### 4.5 Omega

**Why it qualifies.**

- The kernel has Π, Σ, `Id`/`J` and native inductive types with recursors
  (`wiki/spec/proofs/kernel_metatheory.md`).
- A machine's `ensures` "states the conclusions its body must prove". Writing a
  condition does not prove it.
- **Traits bundle operations, witnesses and checked laws**
  (`wiki/spec/proofs/contracts.md`). A `Codec` trait with C0–C4 as laws would mirror
  your `trait Codec` most directly of any candidate.

**Caveat.** The catalogue rates it early implementation. The kernel metatheory is a
paper argument, not mechanised.

### 4.6 Aver

**Why it qualifies.**

- `aver check` expects a `verify` block on every pure, non-trivial function. That is
  the mandatory part, and it is *sampled*.
- `verify f law name` with `given` domains is exported to Lean as
  `∀ givens, when → lhs = rhs`, never only over the sample.
- The proof is automatic for supported shapes. Otherwise it is guided by
  `because`, `using`, `induction x` or Aver-level proof plans, all kernel-checked.
  If none of these closes it, the law is emitted with `sorry` and recorded as
  sampled, not universal.
- `aver proof --check-json` reports `universal`/`sorries`.

**Fit.** Aver has no closures, so the codec has to be passed as data. The Lean export
is the base route (D3b): you can finish the T3 proof in Lean against the exported
definitions.

### 4.7 flang

**Why it qualifies.**

- `ensures` is proved for all inputs, or `flang run` refuses (exit 3).
- Contracts work over lists, strings, records and sums.
- Users can write theorems (`теорема`) and plans when the rule table does not close
  a goal (`docs/guide/limits.md`).
- A Lean reference semantics serves as the yardstick.

**Open question.** The prover is a fixed table of inference rules with induction
families and no proof search. Whether it closes a two-function round trip is the
open question.

### 4.8 Locque

Dependently typed: `for-all`/`there-exists` are core, and `equal`, `reflexive` and
`rewrite` are first class. The TODO still lists arithmetic lemmas such as add-comm,
and there have been no commits since March 2026. It can state the property in
principle, but it is not a practical choice today.

---

## 5. Conditional: relational encoding only (🟡)

These meet R3–R6, but their specs have no sequence-valued functions, or their
arrays are flat. T3 has to be stated as a relation over buffers plus offsets, as in
your `lib-truss-security-property` D5. They count under D1, with the highest
uncertainty.

| Language | Repo @ commit | What exists | What is missing | Verdict |
|---|---|---|---|---|
| **Truss** | `finiteloop/truss` @ 281b961 (2026-12-04), which is **exactly your pin** | `model predicate` over `Seq`/`Slice`; `model function … -> Integer`, ranked recursion allowed; ranked `model lemma` that applies itself, i.e. induction (`docs/language/10-proving-a-contract.md` §534); abstract predicates and lemmas refined by providers (G1 ✓) | Model functions return integers only; `forall`/`exists` are bounded index ranges. Truss's own HPACK README says the general encode/decode round-trip theorem "remains open". | Plausible via your D5. G2 (strictness via a byte-level rejection predicate) is the hard part, and your D14 (stop and report) is the right guard. |
| **Keel** | `swperb/keel` @ b7c9228 (2026-10-26) | `spec fn` (recursive, `decreases`); `lemma`, where "a recursive lemma is a proof by induction"; `forall` over ranges and over all `i64`; no runtime checks; deterministic Z3 budgets; no `assume`/`admit` | Arrays only of integer element types; spec fns return scalars, structs or enums, not sequences; no generics | Encode documents as a flat byte buffer plus an offsets array and state `unparses(...)` relationally. G1 only through data. |
| **Sleight** | `emmarion/sleight` @ 3bfe3a6 (2026-12-09) | Restricted dependent types; proofs as erased relational "dataprops" (`Length`, `Nth`, … with `Eq`); induction lemmas; LLM authorship is a stated aim | Restricted dependency pushes specs toward relations | Relational T3 is natural here. Medium confidence. |
| **Nova Lingua** (Novae Linguae) | `kds1729/novae-linguae` @ 0bfdb56 (2026-12-04) | `∀` laws proved by SMT over the unbounded domain; list laws through **automatic** structural induction with lemma discovery (curated catalogue plus theory exploration); `.smt2` certificates | No user-written lemmas documented; unclear whether proof is mandatory for every record | Stateable; it is provable only if automation finds the lemma chain. |

---

## 6. Extension chapter: in scope, fails the bar

Each entry covers what is missing, (a) the language extension it would need, and
(b) the base-language route. Effort is a rough guess: S, M, L or XL.

### 6.1 Thermite (`Corvidae-Coding-Projects/Thermite` @ 84d276e, 2026-08-01)

**Mandatory:** `req`/`ens`/`fx` are compulsory. Forge proves at L3 (Verus/Z3, all
inputs) or L4 (kernel-grounded). Timeouts degrade to L2 (bounded), L1 (runtime) or
L0 (`#[slag]`), while counterexamples never degrade. `--level l3` forces static proof
(flag D5).

**Missing:** the **SpecTherm cage**.

- Contracts may quantify only through eight frozen, bounded combinators over
  `&[u32]` (`sorted`, `forall_in`, …), with no raw `forall`/`exists`.
- Recursion over ADTs in specs must go through fixed `fold`/`traverse`/`map`/`for_all`
  schemes, which "never [use] fresh induction".
- There are no traits or generics in v0.1.
- Forge-tier `lemma` items go to Lean, but the examples are integer-level.
- What exists close to T1 is `split` with `count_sep` (`examples/parser/`).

**(a) Extension.** Combinators are added only through a budget-gated RFC. T3 needs
sequence concatenation and flattening in specs, inductive lemmas over ADTs, and
traits for G1. That runs against the design's stated thesis. **L–XL.**

**(b) Base route.** L3 lowers to Verus, and `docs/verification.md` says that
lowering is "proven faithful". Your `security_property` crate is already a
`--no-cheating` Verus proof, so linking it in is the pragmatic route. But Thermite
would treat it as trusted (`#[boundary]` or slag), outside its own guarantee.
**M.**

### 6.2 Vera (`aallan/vera` @ ecc2940, 2026-12-09)

**Mandatory:** contracts on every function. Tier 1 uses Z3. Anything that lands
outside the decidable fragment becomes a Tier 3 runtime check (flag D5).

**Missing** (`spec/06-contracts.md`):

- Tier 2, which covers quantifiers, `assert` hints and **lemma functions**, is
  specified (§6.3.2, §6.6) but **not implemented** (#427).
- `forall`/`exists` fall to Tier 3.
- Array indexing is an uninterpreted function.
- A pure callee is inlined *by its contract*, not by its definition.

**(a) Extension.** Implement Tier 2 as specified. In addition, T3 needs recursive
lemma functions with `decreases`, definitional unfolding of recursive pure
functions, and a sequence model for `Array<Byte>`. Then it can be stated as a lemma.
**L.**

**(b) Base route.** None natively: the compiler is in Python, it targets WASM, and
its only solver is Z3. Translating the pure fragment to Dafny or Lean would be new
work. **XL.**

### 6.3 Vow (`vow-lang/vow` @ a9f4a90, 2026-11-13)

**Mandatory:** a `vow` (requires/ensures) on every function, discharged by **ESBMC
bounded model checking**.

**Missing:** unboundedness (R6). A bounded round trip up to N is easy, which makes it
a good regression check, but it is not a proof.

**(a) Extension.** A deductive backend. k-induction does not cover recursion over
data. **XL.**

**(b) Base route.** Vow lowers to C for ESBMC. A switch to a deductive C verifier
(Frama-C/WP, VeriFast) is conceivable but impractical. **XL.**

### 6.4 Calor (`juanmicrosoft/calor` @ 7f3711a6, 2026-12-09)

**Mandatory:** refinements and postconditions. Z3 handles them inside a documented
modelled subset; everything else stays a runtime guard (flag D5).

**Missing:** lemmas and induction.

**(a) Extension.** **L.**

**(b) Base route.** Calor emits C# for .NET. **Dafny compiles to C#**, so a
Dafny-verified codec with T3 could be linked in as a .NET assembly. Calor would see
only its contract. **M.**

### 6.5 Edict (`Sowiedu/Edict` @ f6b6864, 2026-12-02)

**Mandatory:** the pipeline runs validator, resolver, type checker, effect checker
and Z3 contract verifier on every MCP submission. An unproven contract returns a
counterexample.

**Missing:** lemma nodes and induction, and a sequence theory in contracts.

**(a) Extension.** A `lemma` node kind with `decreases` and recursive pure
definitions. The JSON AST makes this a schema change. **L.**

**(b) Base route.** None: it targets WASM with no ambient authority. **XL.**

### 6.6 Millipede (`graydon/millipede` @ 8041777, 2026-12-09)

**Mandatory:** every `mp def` is elaborated into a Core term and a Lean function
proved equal. Partial operations carry obligations that must be proved before
compilation, and the compiler itself is a verified Lean function.

**Missing:** R1 at the executable level. `doc/REFERENCE.md` lists no heap, no
recursion, and arrays `Arr T n` whose `n` is known before the program runs. An
unbounded document cannot be processed. Status: `NEWS.md` says development was
terminated, and the README (2026-12-05) says it is restarting.

**(a) Extension.** Variable-length buffers with proven bounds. **L.**

**(b) Base route.** Lean 4, the host, can state and prove T3 over the Lean shadow
functions. Doing that steps outside the restricted compiled fragment. **M** for the
proof itself.

### 6.7 LLMLL (`machunter/llmll` @ d75a83b, 2026-12-09)

**Mandatory:** contracts are proved in Σ_auto (QF-LIA plus a *closed* measure
catalogue `{string-length, list-length}` plus admissible datatypes), and
`--strict-verified-core` enforces this transitively. A function can otherwise be
`asserted` (runtime).

**Missing, by design** (`LLMLL.md` non-goals): no proof terms and no type-level
equality. Non-linear or out-of-fragment predicates become `?proof-required` holes.

**(a) Extension.** None in the surface language; the non-goals rule it out.

**(b) Base route.** The holes are routed to an offline Lean pipeline (a
`verified-lean` trust level). State T3 so that it lands in a hole, then prove it in
Lean. **M**, depending on how mature that pipeline is.

### 6.8 Una (`una-lang/una` @ 001dc8b4, 2026-12-09)

**Mandatory:** header contracts, proved by Z3 at Tier 1 (quantifier-free).

**Missing:** "Tiers 2 (quantified laws) and 3 (property tests, benchmarks) are
deferred" (`docs/spec/12-verification.md`). Constraints on generics have "no laws"
until quantified laws arrive.

**(a) Extension.** This is the planned roadmap item. T3 also needs lemmas and
induction. **L.**

**(b) Base route.** None documented.

### 6.9 Curlee (`Capsize-Games/curlee` @ 218d412, 2026-12-07)

**Mandatory:** "No proof, no run." Z3 must prove every contract before `run`/`build`.

**Missing, by design:** proof only within a bounded, decidable fragment (bounded
`forall`, fuel bounds).

**(a) Extension.** It contradicts the language's thesis. **XL.**

**(b) Base route.** Freestanding C codegen. None. **XL.**

### 6.10 Assura (`assura-lang/assura` @ 6b33ac4, 2026-12-07)

**Mandatory?** Z3 and CVC5 check clauses. But "not yet encoded in SMT" results are
warnings (exit 0), and acceptance of AI-written code is "no counterexample", not
"every clause verified" (`docs/WHAT-WE-PROVE.md`). That is a soft gate (flag D5).

**Missing:** documented induction. Lemmas with `apply` exist.

**(a) Extension.** A strict mode plus recursive lemmas. **L.**

**(b) Base route.** It ships Rust, but the generated Rust is not Verus code. **L.**

### 6.11 Compact table: the rest of the in-scope field

None of these documents a user-level lemma, induction or proof-term facility.
That was found by a README read plus a keyword scan, and is less certain than the
entries above. Without induction (R4) none can prove T3.

| Language | Repo @ commit | Verification as documented | Missing for T3 | (a) / (b) |
|---|---|---|---|---|
| AICore | `keaz/aicore` @ fe402f4 | a restricted *integer* verifier discharges, rejects, or leaves runtime checks | sequences, lemmas | L / none |
| Clank | `dalurness/clank` @ cb913c1 | numeric refinements by a built-in QF_LIA micro-solver | everything beyond integers | XL / none |
| SIGIL (nxrobins) | `nxrobins/sigil` @ f96adcd | Z3 refinement and capability obligations; Lean proves the *language's* soundness, not user code | user lemmas, sequences | L / none (WASM) |
| Tez | `mryesiller/tez-lang` @ 382f83e | refinement types plus SMT, "what cannot be proven is rejected" | lemmas, induction | L / none (WasmGC) |
| Vibelang | `NicoNex/vibelang` @ 260cdcc | z3 discharges division, index and overflow; termination proofs | functional lemmas | L / none (C99) |
| Aether | `masonwyatt23/aether` @ 1a29bd9 | "every postcondition is proved at compile time" | lemmas, induction | L / none |
| Sello | `abp002/sello` @ 9c9adb6 | level 1 runtime, level 2 SMT, level 3 determined; undecided stays at level 1 (flag) | lemmas, induction | L / none |
| Lume (OmegaSoft) | `OmegaSoftDLL/Lume` @ cf6378d | compile-time QF_LIA/QF_NIA "OmniProof" | sequences, induction | XL / none |
| tpt-telos | `tpt-solutions/tpt-telos` @ bfa9637 | SMT-style verifier, some failures fall back to warnings (flag); emits Rust and Go | lemmas | L / Verus or Kani on the emitted Rust (weak) |
| Mashinny | `ivanivorontsov-sudo/mashinny` @ 36a0ae2 | Z3 contracts; recursion only with a Z3-proved `dec` measure | lemmas | L / none |
| Infimum | `aminadav-ai/infimum` @ fbcfbb0 | Z3 proof pass before Wasm emission | lemmas, sequences | L / none |
| Laudas | `looooown2006/laudas` @ 797c3e8 | Z3 proves postconditions "over all inputs"; pre-alpha; idle since 2026-05 | lemmas | L / none |
| Tessera | `developerz-ai/tessera` @ 0251598 | "proves the laws or returns a counterexample" (declarative logic layer) | induction over unbounded data | L / none |
| marv | `joaoh82/marv-lang` @ 13082db | `marv verify` via SMT; "unsupported" falls back to runtime (flag) | lemmas | L / none |
| AIPL | `forart82/aipl` @ 19e6977 | "SMT contract verifier" | lemmas, sequences | L / none |
| Morphic | `thvtzy/morphic` @ fb02782 | specs plus MCTS/Z3/LLM synthesis | induction | L / none |
| Mente | `Menteion/Mente` @ f926b4a | design spec; most of it is not implemented (`docs/STATUS.md`) | an implementation | n/a |

---

## 7. Base languages (out of scope as agent languages, in scope for D3b)

All of these can express T3 and are general verification languages, not agent-first:

- **Verus.** Your `lib-security-property` is the existence proof (T1–T4, generic
  over `C: Codec`, strict decoders). It is also the base of Thermite.
- **Lean 4.** The base of Aver's export, Millipede's host, Muro's
  `--backend lean`, LLMLL's offline holes and flang's reference semantics.
- **Dafny.** A route into .NET (Calor) and an export target of Aver.
- **F\***, **Idris 2**, **Agda**, **Rocq**: none of the agent languages found here
  lower to them, so they are not a route for any candidate.

**Takeaway.** When a candidate lowers to Verus or Lean, re-using your Verus proof
(Thermite) or proving in Lean (Aver, Muro, LLMLL, Millipede) is cheaper than
waiting for the agent language to grow inductive specifications.

---

## 8. Reject table (out of scope)

**Reasons:**

- **not FV**: no formal verification
- **runtime**: contracts are checked at run time only
- **opt-in**: verification exists but is not mandatory
- **not functional**: verifies effects, types, architecture or integer ranges, not
  functional properties
- **not agent-first**
- **no artifact**

### 8.1 Catalogue (agentlanguages.dev)

Unless noted, the evidence is the catalogue entry's `key_idea`, read from the
`aallan/agentlanguages` source.

| Language | Reason |
|---|---|
| AILANG | not functional: HM types, row-polymorphic capability effects, no proof backend |
| Astra | runtime: contracts "checked at runtime rather than proved" |
| BHC/hx | not a new language: Haskell toolchain |
| Canlang | not FV: example-based outcome checks |
| Cohesive | not FV: IR validation |
| Gallowglass | not FV as documented: contracts carry a declared proof status, no prover named |
| Goth | runtime pre- and postconditions |
| Gooo | not FV: finite behaviour checks and replay |
| Hale | not functional: architectural rules (`forbid reaches`) with countermodels |
| Intent | opt-in: contracts are mandatory, but Z3 runs only via the separate `intentc verify`; `build` emits runtime asserts (`lhaig/intent` README); no lemmas |
| Jacquard | not functional: effect rows enforced as runtime authority |
| Lion | opt-in: kernel-checked certificates (SMT, SAT, IC3, rule induction, list induction) via explicit `proof/prove`; no mandatory contracts (`andrueandersoncs/lion`). Worth watching as a proof back end. |
| Lom | not FV: LLM repair loop, dynamic language |
| LOOM | not functional: effect rows and provenance |
| Modula-9 | not FV: differential execution against the reference |
| MoonBit | not FV: AI-friendly tooling and sampler (ICSE 2024) |
| NanoLang | not FV of user code: mandatory shadow *tests*; Coq covers only the NanoCore semantics |
| Pact | not FV: intent blocks and effects |
| Prove | not FV as documented (refinement types, contracts, no backend named); no public repo; the license bars AI training use |
| Raptor | runtime: refinements re-checked on assignment |
| reqlan | not FV: requirements graph |
| SEMAPRAX | runtime contracts |
| Sigil (goodnasubi) | not functional: the checker enforces exact effect sets; no prover found |
| Tersalang | runtime: "checked means checked at run time, not proven" |
| Truss, Vera, Thermite, Vow, Calor, Edict, Millipede, AICore, Clank, Aver, Muro, Codex, Omega | assessed in §§4–6 |
| Syntactic camp without FV: Axis, B-IR, Codong, Faber Romanus, H0, ilo, Laze, ll-lang, LLMLang (paulprogrammer), Lume (mavboas), Magpie, Mog, NERD, Separan, Sever, Tacit, With, X07, Zero | not FV, or types/ownership/structure only |
| Orchestration and adjacent: Boruna, Fabro, Hot, Kujo, Lumen, Pel, Plasm, Quasar, Marsha, Plumbing | not FV of functional properties (capabilities, workflows, statistical conformal prediction, tests, type-checked wiring) |
| Unclassified: Koru, Spec, Valea | not FV / no artifact |

### 8.2 Found elsewhere

| Language | Source | Reason |
|---|---|---|
| Kōdo | kodo-lang.dev | opt-in: contract mode `runtime` is the default; `static` (Z3) and `none` are flags |
| Bosque | Marron, arXiv 2407.06356 (Onward! 2023), arXiv 2602.20979 | opt-in: designed for mechanised reasoning and AI agents, but checking is a separate tool; not agent-first only |
| Modality | modality.org | not a programming language for code: contracts between cooperating agents |
| Prova | LinkedIn post (Fable 5 + "Andrea") | no artifact: v0.4 spec reported, no public spec or compiler found; claims SMT contracts and termination |
| LLL / llmlang (didier1969) | GitHub search hit | no artifact: the repo was unreachable at clone time; it claims Z3 contracts and termination; not assessed |
| C++L | `MattCCC/cppl` | not agent-first ("human or AI"): C++ superset with laws, quantified propositions and induction; **worth a look** as a proof-carrying C++ layer |
| shard | `computer-whisperer/shard` | not agent-first: Lean-kernel-checked language; a strong candidate otherwise |
| Tenon | `akamoyoo/tenon` | not agent-first: Lean-backed kernels with fixed-capacity data |
| tpt-eidos | `tpt-solutions/tpt-eidos` | not agent-first; QF_LRA decision procedure only |
| Cambra | `cambra-dev/cambra` | not FV of user code: whole-program checks |
| Kovrek | `RenegadeImmortal-777/Kovrek` | opt-in: `kovrek verify` is a separate command |
| Glyph, Deed, Writ, SSPUR, vo, Maxon, Kova, AIL, Fi, Weave, Scourge, AIR, Revia, Brass, typeshi | GitHub (README check) | no prover for functional properties documented: effects, capabilities, runtime contracts or domain-specific bug classes; Brass has no compiler yet (v0.3: "a formal compiler and runtime are what's up next") |
| Oath, Elephant (eleph) | GitHub | not FV of user code: oath keepers prove by laws and examples; eleph's theorems are "proved on paper and tested, not mechanised" |
| prim | `ChrisOfLondon/prim` | no artifact: empty repository |
| Djinnlang, Anka, SLOP, Daffy | arXiv, GitHub (headline check only) | no formal verification described: LLM-in-compiler, DSLs, typed holes |

---

## 9. Recommendations for vericoding-kata

1. **One agent-first port of T3 to measure against Verus: Quod.** It matches your
   pipeline most closely:
   - Z3 plus recursive lemmas;
   - sequence-valued expression functions in contracts;
   - "refuse to build when unproved" as the default;
   - sealed contracts with human acceptance, equivalent to `vc.py lock`.

   The codec-as-data design gives G1 in one proof. A kata
   `lib-quod-security-property` would mirror `lib-truss-security-property`.
2. **For kernel-checked proofs, take Codex or Muro.** Codex already has the list
   induction pattern T3 needs. Muro has the cleanest story for genericity (`param`)
   and the strictest checker discipline, but every proof step is written by hand.
3. **Bend 2 has the momentum.** `LAWS.bend` is close to your intent-to-spec flow.
   Budget for the fact that law checking is a command you have to gate in CI.
4. **Truss: keep D5 and D14 as they are.** Nothing has changed upstream since your
   pin, and Truss's own README still lists the round-trip theorem as open.
5. **Don't chase Thermite or Vera for T3.** Reuse the Verus proof through Thermite's
   lowering, or wait for Vera's Tier 2.
6. **Next step: a statement-only check.** Have each top candidate accept the T3
   *statement* with a stubbed proof, as your pending katas do. That would turn the
   expressibility verdicts here into facts for Quod, Codex, Muro, Bend 2 and Aver.

## 10. Threats to validity

- **Desk research only (D4).** Expressibility is judged from docs and source, not
  from running the checkers. The long-tail verdicts in §6.11 and §8.2 rest on a
  README read plus a keyword scan, and are less certain than §§4–6.10.
- **A fast-moving field.** Most projects are under a year old, and many are written
  mostly by LLM agents. Several claim more than they implement, and some docs
  contradict each other (Millipede's NEWS against its README).
- **No ground truth for proof effort.** "Capable" does not mean "cheap". Your Verus
  library is about 2,700 lines of spec, proof and code, and a port could cost as much or more.
- **"Agent-first" is self-declared.** I followed each project's own README and the
  catalogue's inclusion rule (designers explicitly target LLMs or agents as
  authors).

## Sources

**Catalogue and lists**

- agentlanguages.dev: https://agentlanguages.dev/ and https://agentlanguages.dev/llms.txt
- Catalogue source: https://github.com/aallan/agentlanguages
- awesome-vericoding: https://github.com/JGalego/awesome-vericoding
- poly landscape (2026-09): https://github.com/cognitive-fab/poly/blob/main/docs/research/landscape-2026-09.md

**Capable and conditional**

- Quod: https://github.com/quod-lang/quodlang
- Cobblestone / Codex: https://github.com/damiant3/Cobblestone
- Muro: https://github.com/murolang/muro
- Bend 2: https://github.com/bendlang/bend
- Omega: https://github.com/CathedralOS/Omega
- Aver: https://github.com/jasisz/aver
- flang: https://github.com/digitable-lol/flang
- Locque: https://github.com/jaggederest/locque
- Truss: https://github.com/finiteloop/truss
- Keel: https://github.com/swperb/keel
- Sleight: https://github.com/emmarion/sleight
- Novae Linguae: https://github.com/kds1729/novae-linguae

**Extension chapter**

- Thermite: https://github.com/Corvidae-Coding-Projects/Thermite
- Vera: https://github.com/aallan/vera
- Vow: https://github.com/vow-lang/vow and https://p.ocmatos.com/blog/whats-in-a-vow-a-language-for-the-future-of-agentic-coding.html
- Calor: https://github.com/juanmicrosoft/calor
- Edict: https://github.com/Sowiedu/Edict
- Millipede: https://github.com/graydon/millipede
- LLMLL: https://github.com/machunter/llmll
- Una: https://github.com/una-lang/una
- Curlee: https://github.com/Capsize-Games/curlee
- Assura: https://github.com/assura-lang/assura
- AICore: https://github.com/keaz/aicore
- Clank: https://github.com/dalurness/clank
- SIGIL: https://github.com/nxrobins/sigil
- Tez: https://github.com/mryesiller/tez-lang
- Vibelang: https://github.com/NicoNex/vibelang
- Aether: https://github.com/masonwyatt23/aether
- Sello: https://github.com/abp002/sello
- Lume: https://github.com/OmegaSoftDLL/Lume
- tpt-telos: https://github.com/tpt-solutions/tpt-telos
- Mashinny: https://github.com/ivanivorontsov-sudo/mashinny
- Infimum: https://github.com/aminadav-ai/infimum
- Laudas: https://github.com/looooown2006/laudas
- Tessera: https://github.com/developerz-ai/tessera
- marv: https://github.com/joaoh82/marv-lang
- AIPL: https://github.com/forart82/aipl
- Morphic: https://github.com/thvtzy/morphic
- Mente: https://github.com/Menteion/Mente

**Rejected, outside the catalogue**

- Intent: https://github.com/lhaig/intent
- Lion: https://github.com/andrueandersoncs/lion
- Kōdo: https://kodo-website.pages.dev/docs/guide/contracts
- Bosque: https://arxiv.org/abs/2407.06356, https://arxiv.org/abs/2602.20979 and https://bosquelanguage.github.io/assets/research/papers/TrustworthyAgents.pdf
- Modality: https://www.modality.org/blog/karpathy-languages-agent-era
- Prova: https://ca.linkedin.com/in/ovorona
- C++L: https://github.com/MattCCC/cppl
- shard: https://github.com/computer-whisperer/shard
- Tenon: https://github.com/akamoyoo/tenon

**Academic context**

- Dafny as verification-aware IL (Dafny workshop at POPL 2025): https://arxiv.org/abs/2501.06283
- Astrogator: https://arxiv.org/abs/2507.13290
- AxDafny: https://arxiv.org/abs/2606.32007
- Intent formalization (Lahiri): https://arxiv.org/abs/2603.17150
- Bend 2 critique and context: https://akitaonrails.com/en/2026/09/19/new-ai-language-just-released-bend-2/

**Yardstick**

- This repo: `lib-security-property/README.md`, `intents/lib-security-property.md`,
  `intents/lib-truss-security-property.md`
