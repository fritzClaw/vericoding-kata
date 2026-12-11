# The parser round trip in Quod, Bend 2 and Muro: effort and experience

*Experience report for vericoding-kata · follow-up to
[`agent-languages-parser-roundtrip-survey.md`](agent-languages-parser-roundtrip-survey.md)
· work done on 2026-12-10 by one agent in one session*

## TL;DR

- **Built.** One kata per top candidate of the survey that runs on Linux:
  Quod, Bend 2 and Muro. (Codex is left out because its toolchain needs Windows,
  PowerShell and a Perforce-versioned VM.) Each proves the same theorems as
  `lib-security-property`:
  - T1, the record count;
  - T2, records: round trip, strict decoder, "none", injectivity;
  - T3, grouped documents: the same four laws;
  - T4, counting in chunks;
  - both readings of the codec conditions, and the two tables.

  Each passes its own gate, with no escape hatches.
- **Effort.** Active agent time:

  | Bend 2 | Muro | Quod |
  |---|---|---|
  | ≈ 37 min | ≈ 60 min | ≈ 89 min |

  Bend went first and carried the design cost. The other two reused its
  decoder design and its breakdown into lemmas.
- **What decided the effort was feedback, not automation.**
  - Bend checks the whole package in about 10 s, so its many failed attempts
    were cheap.
  - Quod's solver writes most of the proof for you: it has the shortest proof
    and the highest first-try rate. But its failures were the slowest to find
    and the hardest to understand.
  - Muro sits between the two: deterministic, but verbose.
- **Trade-offs.**
  - **Bend 2:** least effort, fastest checker, largest proof. The weakest final
    assurance as run here, because the stronger Lean `--verdict` was unreachable.
  - **Muro:** most predictable, no solver. Verbose, and slow to evaluate the
    256-entry table.
  - **Quod:** shortest proof, and the only port that produces runnable code
    (Python with runtime tests). Brittle solver proofs and the slowest gate.

---

## 1. What was built

| Package | Proved by | Spec (frozen) | Vericode | Gate | Result |
|---|---|---|---|---|---|
| `quod/security-property/` | Quod 1.0.1, Z3 4.12.1 | `security_property.quod` outside `<vc-*>`, `tests/test_examples.py` | decoder bodies, lemmas | `scripts/verify-quod.sh` | ✅ 869 proof obligations, 72 lemmas, Python built, 9 runtime tests pass |
| `bend/security-property/` | Bend 2 checker (`bend2/main.ts`, bun 1.4.5) | `SPEC.bend`, `LAWS.bend`, `main.bend` outside `<vc-*>` | decoders, `PROOF.bend` | `scripts/verify-bend.sh` | ✅ ALL PROOFS CHECK |
| `muro/security-property/` | Muro 0.27.9 (`mix muro.check`) | `spec.muro`, `examples.muro`, `lib.muro` outside `<vc-*>` | decoders, proofs | `scripts/verify-muro.sh` | ✅ All terms check (`lib.muro`, `examples.muro`) |

**One decoder design in all three.** The decoder is *certifying*:
1. split the input at the delimiter;
2. read each line code by code (the marker counts only where a code would
   start);
3. rebuild the records or the groups;
4. keep the result only if it is made of bytes, is well formed, and unparses to
   exactly the input.

Strictness follows directly from step 4. The proofs show the round trip, and
"none" and injectivity follow from it.

**Stages.** Each stage is its own commit:

| Stage | Commits |
|---|---|
| Intents | `76da03f` |
| Specs | `0aa4243` (Quod), `38abe4a` (Bend), `cc8c27f` (Muro) |
| Vericode | `1c2aae5` (Bend), `8e2a80c` (Muro), `5de1294` and `955e271` (Quod) |
| Gates | `355c84f` |

Outside the `<vc-*>` regions, every file is byte-identical to its spec commit.
**The intents and specs are still drafts that no human has approved.**

## 2. Effort

| | Bend 2 | Muro | Quod |
|---|---|---|---|
| Proof style | dependent types, explicit rewrites | dependent types, explicit rewrites, each with an explicit rewrite target | Z3 proves each lemma from a few calls and asserts |
| Spec size (non-blank, non-comment lines) | 421 | 382 | 384 |
| Proof and decoder size (same count) | 1,317 | 1,177 | **747** |
| Proof units | 153 definitions in `PROOF.bend` | 97 evidence definitions | 52 helper lemmas |
| Proof checks run | 45, of which 33 failed | 26, of which 12 failed | 37 runs, of which 15 had a failure (most runs checked dozens of functions) |
| Active agent time | **≈ 37 min** | ≈ 60 min | ≈ 89 min |
| One edit-and-check cycle | ≈ 10 s, whole package | ≈ 1–2 s; 4½ min with the table law | ≈ 1 s per function |
| Full gate | **12 s** | 13½ min | 14 min |
| Toolchain setup | bun from npm, runs from a git checkout | Erlang (apt) and Elixir 1.17.3 (separate download), 50 s compile | .NET 10 SDK (apt), 20 s build; z3 4.12.1 from PyPI, because apt has only 4.8.12 |

**How this was measured.** I worked from the session transcript.
- **Time.** Each tool call is credited with the time spent writing it and the
  time it ran. Each part is capped at 20 minutes, and a period of 8.8 hours
  with no work is left out. Background checks return at once, so most of their
  run time is not counted.
- **Check counts.** A check counts as failed when its output reported a
  failure. Some failures were planned: parts left open on purpose, or a wrong
  proof planted to see the checker reject it. This affects Muro most.
- **Release binaries.** None of the three could be downloaded (HTTP 403 from
  this environment), so all three toolchains were built or run from source at
  pinned commits. Setup took about 4 minutes in total.

## 3. Bend 2

**Good**
- **Fast, whole-package feedback.** About 10 s per check, so a failed attempt
  cost almost nothing. That is why Bend took the least time despite the most
  failed checks.
- **Proof by computation.** A law about concrete values is proved with `{==}`.
  Both table laws check in seconds; in Muro the same law takes 4½ minutes.
- **Clear errors.** Mismatches print the expected and observed terms side by
  side.
- **Laws for agents.** `LAWS.bend` holds the law statements and `PROOF.bend`
  holds the proofs. This split maps directly onto the spec freeze.

**Problems**

Nearly all failures were bookkeeping, not mathematics:

| Problem | Times | What it took |
|---|---|---|
| A parameter used more than once had to be marked reusable (`+`) | ≈ 8 | one mark each |
| A definition used before its body, since definitions are checked in file order and cannot be mutually recursive | 3 | a script that sorts the definitions by dependency |
| Termination: arguments are compared left to right, and the shrinking one must come first | 2 | reordering parameters (`join_tail` in the spec, `tok.go` in the proof) |
| A rewrite (`%e : P`) in the wrong direction | a few | flipping the equation |
| Matching on a computed value is not allowed | — | helper functions |

The main limitation is the strength of the final result. "ALL PROOFS CHECK"
comes from Bend's own TypeScript checker, which itself prints "Use --verdict for
mathematical validity". That `--verdict` check needs Lean, which was unreachable
here. This is the weakest final assurance of the three as run.

## 4. Muro

**Good**
- **Deterministic.** Proofs are explicit terms: no solver, no timeouts, and
  the same result on every run.
- **One pass, all errors.** The checker reports every open problem at once. A
  deliberately wrong proof was rejected with a precise message
  (`cannot convert m ≁ d`).
- **Code and proof kept apart.** `run` functions (code) and `evidence`
  functions (proofs) are distinct, and evidence is erased.
- **Porting was mechanical.** Translating Bend's lemmas took little thought.
  Apart from planned open parts, only 3 real mistakes surfaced in the documents
  part.

**Problems**
- **The most verbose to write.**
  - Every rewrite names its target type in full.
  - A match on a value that other hypotheses depend on needs the "convoy"
    pattern: extra wrapper code around the match.
  - An equality hypothesis can be used only once; only data marked with `+`
    can be reused.
  - `×` groups to the left, so a triple is written `((a, b), c)`.
- **Rewrites run in the opposite direction from Bend's.** Every lemma ported
  from Bend had to be turned around.
- **Surprises in the syntax.**
  - `run` and `tail` are reserved words.
  - Match branches must follow the order in which the type declares its cases.
  - Parse errors such as `expected term` or `expected def` give only a column
    number.
- **An open proof blocks every file that imports it.** To test the decoders
  before the proofs were done, I needed a separate copy without the open
  proofs.
- **Slow evaluation of the 256-entry table.** It takes 4½ minutes and needs
  `--fuel 20000`. Checking `examples.muro` re-checks what it imports (9 more
  minutes), which is why the gate takes 13½ minutes.
- **Noise.** Every run prints a `JSON.encode!/1 is undefined` warning
  (Elixir 1.17); it is harmless.

## 5. Quod

**Good**
- **The least code.** Most lemmas are 1–5 lines: a recursive call plus a
  couple of `assert`s, and Z3 does the case work.
- **High first-try rate.** About 9 in 10 functions passed on the first try. In
  the records batch, 36 of 37 passed.
- **Fast per-function checks.** `quod check --function NAME` takes about a
  second.
- **Runnable output.** It is the only port that generates runnable code. The
  gate builds Python from the verified program and runs the E1–E6 and random
  round-trip tests against it.
- **Counterexamples by execution.** Before calling the solver, Quod runs each
  function on concrete inputs and reports any it breaks, which finds real bugs
  quickly.

**Problems**
- **Context-dependent solver results.** Two assertions passed when checked
  alone but timed out in the whole-file run. That only showed up 15 minutes
  into the full gate. The fix was to move list equalities such as
  `[x[0]] + x[1..] == x` into tiny separate lemmas, as had already been needed
  for other element types.
- **Runaway counterexample search.** Quod's work limit counts statements, not
  expression evaluation. A table lemma with few statements but an expensive
  `ensures` therefore ran for more than 10 minutes before I stopped it. The fix
  was to pass the table in as a value.
- **Quantifiers only in contracts.**
  - **Spec:** it uses recursive predicates plus "reading" lemmas (R1/R2) that
    connect them to their quantified meaning, so it is less direct than the
    Verus original.
  - **Proofs:** three helper predicates had to be inlined into the contracts
    that use them.
- **A long full check.** The whole file takes about 14 minutes and exceeds the
  default 5-minute check budget, so the gate runs with `--budget 0`. Building
  Python repeats the full verification.
- **An escape hatch to police.** `--runtime-checks` turns unproved obligations
  into run-time checks, and the gate has to refuse it.
- **Spec-stage friction.** `property` clauses failed and were dropped, and the
  spec tests needed reworking to prove within the budget.
- **Trust base.** It includes Z3 and Quod's own axioms for sequences and its
  generation of proof obligations. No proof certificate is produced.

## 6. Comparison

| Attribute | Best | Middle | Worst |
|---|---|---|---|
| Agent time to a green gate | Bend | Muro | Quod |
| Speed of one check cycle | Muro (1–2 s, with the table law left open), Quod (≈ 1 s per function) | Bend (≈ 10 s, everything at once) | — |
| Full gate time | Bend (12 s) | Muro (13½ min) | Quod (14 min) |
| Proof size | Quod (747) | Muro (1,177) | Bend (1,317) |
| Robustness: same result every run | Muro, Bend | — | Quod (timeouts depend on context) |
| Diagnosing a failure | Bend (expected vs observed) | Muro (all errors, terse parse errors) | Quod (timeouts with no counterexample) |
| Strength of the final result, as run here | Muro (explicit proof terms, no axioms) | Quod (Z3 plus its own axioms) | Bend (`--verdict` not run) |
| Runnable output | Quod (Python, tested by the gate) | — | Bend, Muro (decoders run only inside the checker; no standalone build made here) |
| How directly the spec reads | Bend, Muro | — | Quod (recursive predicates plus reading lemmas) |

**Lessons for agent-driven verification**
1. **Fast, deterministic feedback beats automation.** Bend's 33 failed checks
   cost less than Quod's 4 solver timeouts and its one runaway counterexample
   search.
2. **Solver proofs need checking the way the gate checks them.** A proof that
   passes with `--function` is not done until the whole-file check passes.
3. **Evaluation cost is part of the design.** Concrete tables are cheap in
   Bend, slow in Muro, and can make Quod's counterexample search run away.
   Decide early how to prove facts about concrete data.
4. **A shared decoder design makes porting cheap.** Because the decoder checks
   its own result, strictness came almost free in every language. The second
   and third ports reused the first one's breakdown into lemmas.

## 7. Threats to validity

- **Order bias.** Bend was done first, and its time includes designing the
  decoder and the lemma plan. Muro and Quod reused both.
- **One agent, one session, one machine.** Times come from the transcript, with
  caps and idle time removed. They are estimates, not benchmarks.
- **The failed-check counts are a heuristic.** They include planned failures:
  parts left open on purpose, and deliberately wrong proofs.
- **Bend's result is unconfirmed by Lean.** Its stronger `--verdict` check was
  not run.
- **All toolchains were built or run from source** at the pinned commits named
  in the intents, not from releases.
- **The specs are unapproved drafts.** If a reviewer changes them, the proofs
  may need redoing.

## 8. Reproduce

```sh
scripts/verify-bend.sh   # ≈ 12 s
scripts/verify-muro.sh   # ≈ 13½ min
scripts/verify-quod.sh   # ≈ 14 min
```

Each script fetches and builds its pinned toolchain if it is missing. Set
`BEND_HOME`, `MURO_HOME`, `QUOD_HOME` (or `QUOD` and `QUOD_Z3`) to point at an
existing installation.
