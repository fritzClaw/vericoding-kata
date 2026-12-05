---
id: 0005-truss-ls
status: grilled
owner: fritzClaw
---

# 0005 — `trls`, an `ls` in Truss on the Truss round-trip library

## Intent

A small `ls` written in [Truss](https://github.com/finiteloop/truss), whose
output **is**, by proof in Truss's checker, the unparse of a well-formed
document by `lib-truss-security-property`. So the library's T1–T3 apply to
everything `trls` prints: exact record count, parse(unparse(x)) = x, strict
decoding, and no injection of headers or separators by hostile file names.
It uses vls's output format (kata 0002) with less scope: operands, no flags.
Within that scope its stdout bytes and exit code are exactly those of `vls`.

## Architecture

```
argv ──▶ [shell, Truss] check args, classify operands by open attempts, read directories
              │  Request { operands: [(name, Missing(msg) | Unreadable(msg) | File | Dir([entry names]))] }
              ▼
         [core, Truss]  terminating function with a contract (D9)
              │  Response { stdout bytes, stderr bytes, exit: 0 | 2 }
              ▼
         [shell, Truss] write the bytes, exit
```

- Everything is Truss, so the Truss checker checks types, ownership, memory
  bounds and effects everywhere. "Shell" here means code with **no
  functional contract**. It only translates between the OS and the core:
  no sorting, filtering or escaping (CLAUDE.md rule 4). It is reviewed.
- Names are byte strings throughout (no UTF-8 assumption).

## Interface

- Truss program package `truss/0005-truss-ls/`, binary **`trls`**.
- Core: `run(request) -> response`. Exact Truss types are fixed in the spec stage.
- Depends on `truss/security-property/` (`lib-truss-security-property`) by
  local path, with `Codec` bound to its `backslash` provider.
- Truss pinned at commit `281b9611f459b8e43b5934046649de40edeff162`. It
  installs from source with Truss's `tools/install-truss.sh` (checked on
  x86-64 Linux: about 2 minutes).

## Decisions

| #   | Question | Decision | Spec clause |
|-----|----------|----------|-------------|
| D1  | Technology? | Whole kata in Truss at the pinned commit. No Verus and no Rust in the program; the round trip comes from `lib-truss-security-property`. | — |
| D2  | Scope? | `trls [PATH...]`: operands only, **no flags**. A strict subset of vls's behaviour (vls with no flags). | Request type |
| D3  | Same format as vls? | Yes, within D2: stdout bytes and exit code equal `vls` with the same arguments. Kata 0002 rules apply: D4 (bytewise order), D5 without `-a` (names starting with `.` hidden), D10 (drop empty, `.` and `..` entries; collapse duplicates), D11–D12 (one escaped line per name, vls's escape table), D13–D16 (file group first, directory groups, headers iff 2+ operands, one empty line between groups), D18 (exit 0 or 2). | D9 + diff test |
| D4  | Arguments starting with `-` (including `-` and `--`)? | Usage error: stderr `trls: unsupported argument ARG` (ARG escaped), then `usage: trls [PATH...]`; exit 2; nothing listed. A deliberate difference from vls. *(Agent default; review.)* | — (shell) |
| D5  | No operand? | The shell substitutes `.` (as 0002 D8). | — (shell) |
| D6  | Operand classification? | Truss's `Files` library has **no stat**. So the shell first opens the operand as a directory (following symlinks); on success it's `Dir` with its entry names, never stat'd. If reading the entries fails, it's `Unreadable`. Otherwise the shell opens it as a file for reading: success → `File`, failure → `Missing(msg)`. **Accepted, documented differences from vls:** a mode-000 file is reported missing, exit 2 (vls lists it); an unreadable directory gives `cannot access` (vls: `cannot open directory`); opening a FIFO or device may block. The diff test leaves these cases out. | — (shell) |
| D7  | Error lines? | For each `Missing`/`Unreadable` operand, in argument order: `trls: cannot access NAME: MSG` / `trls: cannot open directory NAME: MSG`, NAME and MSG escaped. MSG comes from a small error-number table in the shell (ENOENT `No such file or directory`, EACCES `Permission denied`, ENOTDIR `Not a directory`, ELOOP `Too many levels of symbolic links`, ENAMETOOLONG `File name too long`). Any other number gives `error N`; `unknown error` if none is available. *(Agent default; review.)* | stderr (format tested) |
| D8  | Which codec? | `backslash` from `lib-truss-security-property` (= vls's table, LF delimiter, `:` marker). | binding |
| D9  | What is proved about the core? | **Round trip + content.** (a) stdout satisfies the library's `unparses_document(backslash, ast, stdout)` for a well-formed `ast`, so T3 applies. With exactly one operand it also satisfies `unparses_records` of that group's names, so T1 and T2 apply. (b) Each directory group holds exactly that directory's visible entries (non-empty, not starting with `.`), each once, in strictly increasing byte order. (c) Each directory group has a header iff 2 or more operands were given (missing and unreadable ones count), and the header is the operand name. (d) exit is 2 iff some operand is `Missing`/`Unreadable`, iff stderr is non-empty. (e) `run` and every core function `terminates`. | `run` contract |
| D10 | What is only tested, not proved? | The file group's contents and order (file operands as typed, sorted bytewise, duplicates kept, never hidden), the order of directory groups (by operand name, equal names in argument order), and the stderr lines. Checked against vls by the diff test (D11). | — (tests) |
| D11 | How is "same format" checked? | A **diff test**: build `vls` (kata 0002) and `trls`, run both on temp trees with hostile names (newline, tab, `\`, `:`, non-UTF-8, leading `.`), several operands, missing operands and empty directories. stdout bytes and exit codes must be equal; stderr equal after mapping the `vls:` prefix to `trls:`, up to MSG. D4/D6 cases are excluded. | — (tests) |
| D12 | Gate? | Separate and minimal for now, shared with the library: `scripts/verify-truss.sh` installs the pinned Truss if missing, then runs `truss check` and `truss test` on both packages, plus D11. Not in CI and not in `vc.py`: no hash lock, no escape-hatch scan. | — (pipeline) |
| D13 | What protects the approved spec? | Convention (CLAUDE.md rule 1), no CODEOWNERS change. The spec is the core's contract file(s) and the spec tests (spec stage). The core's implementation and the shell are vericode. By convention too: no `external` declarations in our code. | — (review) |
| D14 | Write or allocation failure? | The shell stops, writes `trls: ` + a short reason to stderr where possible, and exits 2. *(Agent default; review.)* | — (shell) |
| D15 | What if the contract can't be expressed or proved in Truss? | Stop and report with a minimal example (rule 3); no silent narrowing. | — |

## Examples

Directory `d1` holds `b`, `a`, `.h`, `!x`. `d2` holds `z`. `d3` is empty.
`f1` and `.hid` are regular files. `missing` doesn't exist. (As in kata 0002.)

| #   | Command | Expected stdout (⏎ = newline) / stderr / exit | Plausible wrong answer the spec must reject |
|-----|---------|-----------------------------------------------|---------------------------------------------|
| E1  | `trls d1` | `!x⏎a⏎b⏎`, exit 0 | `a⏎b⏎!x⏎` (alphabetic, not bytewise); including `.h` |
| E2  | `trls d1 d2 f1` | `f1⏎⏎d1:⏎!x⏎a⏎b⏎⏎d2:⏎z⏎`, exit 0 | no headers; `d1` listed without its `d1:` header |
| E3  | `trls f1 .hid d2 d3` | `.hid⏎f1⏎⏎d2:⏎z⏎⏎d3:⏎` | `.hid` hidden; no header for empty `d3`; trailing blank line |
| E4  | `trls d1 missing` | stdout `d1:⏎!x⏎a⏎b⏎`; stderr `trls: cannot access missing: No such file or directory⏎`; exit 2 | no `d1:` header (missing operand not counted); exit 0 |
| E5  | `trls missing` | stdout empty; one stderr line; exit 2 | exit 0 |
| E6  | dir with entry names `a⏎b`, `back\slash`, `café`, `x:` | `a\nb⏎back\\slash⏎caf\xc3\xa9⏎x\:⏎` | a raw newline inside an entry; `\` or `:` left unescaped |
| E7  | core gets `Dir` entries `["a","a",".","","b",".h"]`, one operand | `a⏎b⏎` | `a` twice; an empty line; `.h` shown |
| E8  | `trls x: d` (`x:` a file, `d` an empty dir) | `x\:⏎⏎d:⏎` | `x:⏎⏎d:⏎`: the file name forges a header (bug B1) |
| E9  | `trls -a d1` | stderr unsupported-argument line + usage line; stdout empty; exit 2 | listing `d1` anyway |
| E10 | `trls` (no operand) inside `d1` | same as E1 | empty output |
| E11 | `trls d1` output fed to the library | `decode_records` gives `["!x","a","b"]`; 3 LF bytes (T1, T2) | 4 records |

## Properties

- P1 **Round trip** (T3): stdout is the library unparse of a well-formed AST,
  so it decodes strictly back to that AST, and different ASTs never print
  the same bytes.
- P2 **Exact count** (T1): with one operand, the number of LF bytes in stdout
  equals the number of names listed, so `trls DIR | wc -l` is exact even for
  names that contain a newline.
- P3 **Faithful listing** (D9b).
- P4 **Errors ⇔ exit 2** (D9d).
- P5 **Totality**: the core terminates and never traps.

## Not verified

- The shell (D4–D7, D14): argument checks, the `.` default, operand
  classification, reading directories, error-number texts, writing bytes.
  Covered by review and the diff test (D11).
- The file group, the order of directory groups, and stderr contents (D10):
  diff test.
- The Truss toolchain and its audited host adapters (`Files`, `Process`) at
  the pinned commit.
- Deliberate differences from vls: no flags (D2, D4), stat-less operand
  classification (D6), the `trls:` prefix.
- Performance and memory for huge directories: review.
- The spec freeze and the ban on `external`: by convention (D12, D13).

## Open questions

None.
