# lib-bend-security-property: the model. Specification for LAWS.bend; not
# part of the editable program. Intent: intents/lib-bend-security-property.md
# (yardstick: lib-security-property, Verus).
#
# This file and LAWS.bend are the frozen, human-approved specification
# (D13). Keep them unchanged when writing main.bend's bodies or PROOF.bend.
#
# Bytes are Nats below 256. A codec is data (D2): a table of 256 codes, a
# record delimiter and a header marker. Its conditions, and the other
# predicates, are Bools (a Bool is reusable data, so a law takes the
# hypothesis `{Spec.codec_ok(c) == True{} : Bool}` and may use it again and
# again); LAWS.bend's reading_* laws state what they mean.

import Base

def Bytes() -> Data:
  List<&2, Nat>

def Lines() -> Data:
  List<&2, List<&2, Nat>>

# Bytes and lists
# ---------------

def is_byte(+x: Nat) -> Bool:
  Nat.is_lt(x, 256n)

# every element is a byte
def is_bytes(s: Bytes()) -> Bool:
  match s:
    case Nil{}:
      True{}
    case h <> t:
      is_byte(h) && is_bytes(t)

def all_bytes(xs: Lines()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case h <> t:
      is_bytes(h) && all_bytes(t)

def cat(xs: Bytes(), ys: Bytes()) -> Bytes():
  match xs:
    case Nil{}:
      ys
    case h <> t:
      h <> cat(t, ys)

def cat_lines(xs: Lines(), ys: Lines()) -> Lines():
  match xs:
    case Nil{}:
      ys
    case h <> t:
      h <> cat_lines(t, ys)

def len_lines(xs: Lines()) -> Nat:
  match xs:
    case Nil{}:
      0n
    case h <> t:
      1n+len_lines(t)

# the n-th element (empty past the end)
def nth(xs: Lines(), n: Nat) -> Bytes():
  match xs n:
    case Nil{} _:
      Nil{}
    case h <> t 0n:
      h
    case h <> t 1n+p:
      nth(t, p)

def is_empty(s: Bytes()) -> Bool:
  match s:
    case Nil{}:
      True{}
    case h <> t:
      False{}

# `a` is a prefix of `b`
def is_prefix(a: Bytes(), b: Bytes()) -> Bool:
  match a b:
    case Nil{} _:
      True{}
    case Con{x, xs} Nil{}:
      False{}
    case Con{x, xs} Con{y, ys}:
      Nat.is_eq(x, y) && is_prefix(xs, ys)

# `x` does not occur in `s`
def lacks(s: Bytes(), +x: Nat) -> Bool:
  match s:
    case Nil{}:
      True{}
    case h <> t:
      Nat.is_ne(h, x) && lacks(t, x)

# `s` does not start with `x`
def head_is_not(s: Bytes(), +x: Nat) -> Bool:
  match s:
    case Nil{}:
      True{}
    case h <> t:
      Nat.is_ne(h, x)

# The codec and its conditions (D2, D3)
# -------------------------------------

type Codec is Data:
  Codec{table: List<&2, List<&2, Nat>>, delim: Nat, marker: Nat}

def table(c: Codec) -> Lines():
  match c:
    case Codec{t, d, m}:
      t

def delim(c: Codec) -> Nat:
  match c:
    case Codec{t, d, m}:
      d

def marker(c: Codec) -> Nat:
  match c:
    case Codec{t, d, m}:
      m

# the code of byte b
def code(c: Codec, b: Nat) -> Bytes():
  nth(table(c), b)

# C1 C2 C4 and R for one code: non-empty, bytes, no delimiter `d`, does not
# start with the marker `m`
def code_ok(+d: Nat, +m: Nat, +s: Bytes()) -> Bool:
  Bool.not(is_empty(s)) && is_bytes(s) && lacks(s, d) && head_is_not(s, m)

def codes_ok(+d: Nat, +m: Nat, ts: Lines()) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case h <> t:
      code_ok(d, m, h) && codes_ok(d, m, t)

# neither of `x` and any entry of `ys` is a prefix of the other
def none_prefix(+x: Bytes(), +ys: Lines()) -> Bool:
  match ys:
    case Nil{}:
      True{}
    case y <> t:
      Bool.not(is_prefix(x, y)) && Bool.not(is_prefix(y, x)) && none_prefix(x, t)

# C3: no code is a prefix of the code at another index
def prefix_free(+ts: Lines()) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case x <> t:
      none_prefix(x, t) && prefix_free(t)

# C0-C4 for codec c, plus what `u8` gives the Verus library: 256 codes made
# of bytes, and the delimiter and marker are bytes.
#   C0  delim != marker
#   C1  every code is non-empty
#   C2  no code contains the delimiter
#   C3  prefix-free: no code is a prefix of another byte's code
#   C4  no code starts with the marker
def codec_ok.go(+t: Lines(), +d: Nat, +m: Nat) -> Bool:
  Nat.is_eq(len_lines(t), 256n) && is_byte(d) && is_byte(m) && Nat.is_ne(d, m)
    && codes_ok(d, m, t) && prefix_free(t)

def codec_ok(c: Codec) -> Bool:
  match c:
    case Codec{t, d, m}:
      codec_ok.go(t, d, m)

# Encoding and records (D4)
# -------------------------

def encode(+c: Codec, s: Bytes()) -> Bytes():
  match s:
    case Nil{}:
      Nil{}
    case h <> t:
      cat(code(c, h), encode(c, t))

def encode_all(+c: Codec, xs: Lines()) -> Lines():
  match xs:
    case Nil{}:
      Nil{}
    case h <> t:
      encode(c, h) <> encode_all(c, t)

# lines written out, each followed by the delimiter d
def unparse_lines(+d: Nat, ls: Lines()) -> Bytes():
  match ls:
    case Nil{}:
      Nil{}
    case h <> t:
      cat(h, d <> unparse_lines(d, t))

# records: every value encoded and terminated by the delimiter
def unparse_records(+c: Codec, rs: Lines()) -> Bytes():
  unparse_lines(delim(c), encode_all(c, rs))

def bump(b: Bool, n: Nat) -> Nat:
  match b:
    case True{}:
      1n+n
    case False{}:
      n

# the number of occurrences of x
def count_byte(s: Bytes(), +x: Nat) -> Nat:
  match s:
    case Nil{}:
      0n
    case h <> t:
      bump(Nat.is_eq(h, x), count_byte(t, x))

# Grouped documents (D4)
# ----------------------

type Group is Data:
  Group{header: Maybe<&2, List<&2, Nat>>, names: List<&2, List<&2, Nat>>}

def Doc() -> Data:
  List<&2, Group>

def names(g: Group) -> Lines():
  match g:
    case Group{h, ns}:
      ns

def has_header(g: Group) -> Bool:
  match g:
    case Group{h, ns}:
      Maybe.is_some(&2, List<&2, Nat>, h)

def header_bytes(h: Maybe<&2, List<&2, Nat>>) -> Bool:
  match h:
    case None{}:
      True{}
    case Some{v}:
      is_bytes(v)

def group_bytes(g: Group) -> Bool:
  match g:
    case Group{h, ns}:
      header_bytes(h) && all_bytes(ns)

def doc_bytes(doc: Doc()) -> Bool:
  match doc:
    case Nil{}:
      True{}
    case g <> t:
      group_bytes(g) && doc_bytes(t)

# every name is non-empty
def names_ok(ns: Lines()) -> Bool:
  match ns:
    case Nil{}:
      True{}
    case h <> t:
      Bool.not(is_empty(h)) && names_ok(t)

def has_names(ns: Lines()) -> Bool:
  match ns:
    case Nil{}:
      False{}
    case h <> t:
      True{}

# the groups after the first: each has a header and non-empty names
def wf_rest(+doc: Doc()) -> Bool:
  match doc:
    case Nil{}:
      True{}
    case g <> t:
      has_header(g) && names_ok(names(g)) && wf_rest(t)

# well-formed documents: every name non-empty; only the first group may lack
# a header; a headerless group is not empty
def wf_document(+doc: Doc()) -> Bool:
  match doc:
    case Nil{}:
      True{}
    case g <> t:
      names_ok(names(g)) && (has_header(g) || has_names(names(g))) && wf_rest(t)

# a group's lines: `encode(header) + marker` (if any), then the encoded names
def header_lines(+c: Codec, h: Maybe<&2, List<&2, Nat>>) -> Lines():
  match h:
    case None{}:
      Nil{}
    case Some{v}:
      [cat(encode(c, v), [marker(c)])]

def group_lines(+c: Codec, g: Group) -> Lines():
  match g:
    case Group{h, ns}:
      cat_lines(header_lines(c, h), encode_all(c, ns))

def groups_lines(+c: Codec, doc: Doc()) -> List<&2, Lines()>:
  match doc:
    case Nil{}:
      Nil{}
    case g <> t:
      group_lines(c, g) <> groups_lines(c, t)

# groups separated by exactly one empty line (the Verus library's
# join_groups, which appends from the right; `cat_lines` is associative, so
# this left-to-right form gives the same lines)
def join_tail(rest: List<&2, Lines()>, g: Lines()) -> Lines():
  match rest:
    case Nil{}:
      g
    case h <> t:
      cat_lines(g, Nil{} <> join_tail(t, h))

def join_groups(gs: List<&2, Lines()>) -> Lines():
  match gs:
    case Nil{}:
      Nil{}
    case g <> t:
      join_tail(t, g)

def unparse_document(+c: Codec, doc: Doc()) -> Bytes():
  unparse_lines(delim(c), join_groups(groups_lines(c, doc)))

# The ready-made table: vls's (D9), and its pre-fix version (D10)
# ----------------------------------------------------------------

def pick(-A: Data, c: Bool, a: A, b: A) -> A:
  match c:
    case True{}:
      a
    case False{}:
      b

def hex_digit(+v: Nat) -> Nat:
  pick(Nat, Nat.is_lt(v, 10n), Nat.add(48n, v), Nat.add(87n, v))

def hex_code.go(q: Nat & Nat) -> Bytes():
  (hi, lo) = q
  [92n, 120n, hex_digit(hi), hex_digit(lo)]

def hex_code(+b: Nat) -> Bytes():
  hex_code.go(Nat.divmod(b, 16n))

# `\` -> `\\`, LF -> `\n`, TAB -> `\t`, `:` -> `\:`, other printable ASCII
# (0x20-0x7E) as itself, every other byte `\xHH` (lowercase)
def backslash_code(+b: Nat) -> Bytes():
  pick(Bytes(), Nat.is_eq(b, 92n), [92n, 92n],
  pick(Bytes(), Nat.is_eq(b, 10n), [92n, 110n],
  pick(Bytes(), Nat.is_eq(b, 9n), [92n, 116n],
  pick(Bytes(), Nat.is_eq(b, 58n), [92n, 58n],
  pick(Bytes(), Nat.is_le(32n, b) && Nat.is_le(b, 126n), [b], hex_code(b))))))

# the codes of n bytes from b on
def backslash_from(n: Nat, +b: Nat) -> Lines():
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      backslash_code(b) <> backslash_from(p, 1n+b)

# delimiter LF (10), marker `:` (58)
def backslash() -> Codec:
  Codec{backslash_from(256n, 0n), 10n, 58n}

# vls's table before the fix of bug B1: `:` written as itself
def prefix_code(+b: Nat) -> Bytes():
  pick(Bytes(), Nat.is_eq(b, 58n), [58n], backslash_code(b))

def prefix_from(n: Nat, +b: Nat) -> Lines():
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      prefix_code(b) <> prefix_from(p, 1n+b)

def prefix_table() -> Codec:
  Codec{prefix_from(256n, 0n), 10n, 58n}

# Spec tests: the intent's examples about the model, checked whenever this
# file is (they compute). Decoder examples are laws in LAWS.bend.
# -------------------------------------------------------------------------

# E1: records ["a<LF>b", "c"] print `a\nb<LF>c<LF>`, two delimiters (not 3)
def spec_e1() -> {(unparse_records(backslash(), [[97n, 10n, 98n], [99n]]),
    count_byte([97n, 92n, 110n, 98n, 10n, 99n, 10n], 10n))
  == ([97n, 92n, 110n, 98n, 10n, 99n, 10n], 2n) : Bytes() & Nat}:
  {==}

# E2: [{-, [a]}, {x:, [b:]}] prints `a | | x\:: | b\:`; the forged reading
# (header `x`, name `:`) prints `a | | x: | \:`
def spec_e2() -> {(unparse_document(backslash(), [Group{None{}, [[97n]]}, Group{Some{[120n, 58n]}, [[98n, 58n]]}]),
    unparse_document(backslash(), [Group{None{}, [[97n]]}, Group{Some{[120n]}, [[58n]]}]))
  == ([97n, 10n, 10n, 120n, 92n, 58n, 58n, 10n, 98n, 92n, 58n, 10n],
      [97n, 10n, 10n, 120n, 58n, 10n, 92n, 58n, 10n]) : Bytes() & Bytes()}:
  {==}

# E4: the pre-fix table fails C4 at byte `:`, and only there; vls's table
# does not
def spec_e4() -> {(code_ok(10n, 58n, code(prefix_table(), 58n)), code(prefix_table(), 58n),
    code_ok(10n, 58n, code(backslash(), 58n)))
  == (False{}, [58n], True{}) : Bool & Bytes() & Bool}:
  {==}

# E5: nothing prints nothing
def spec_e5() -> {(unparse_records(backslash(), []), unparse_document(backslash(), []))
  == ([], []) : Bytes() & Bytes()}:
  {==}

# E6: one empty record prints one delimiter
def spec_e6() -> {(unparse_records(backslash(), [[]]), count_byte([10n], 10n))
  == ([10n], 1n) : Bytes() & Nat}:
  {==}

# well-formedness on the examples
def spec_wf() -> {(wf_document([Group{None{}, [[97n]]}, Group{Some{[120n, 58n]}, [[98n, 58n]]}]),
    wf_document([Group{None{}, []}]),
    wf_document([Group{None{}, [[97n]]}, Group{None{}, [[98n]]}]),
    wf_document([Group{Some{[100n]}, [[]]}]))
  == (True{}, False{}, False{}, False{}) : Bool & Bool & Bool & Bool}:
  {==}
