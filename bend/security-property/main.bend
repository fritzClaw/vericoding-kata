# lib-bend-security-property: the decoders. Their signatures are frozen
# (D13); their bodies, between `# <vc-code>` and `# </vc-code>`, are
# vericode, as are any helper defs added between `# <vc-helpers>` and
# `# </vc-helpers>`. LAWS.bend states what they must do; PROOF.bend proves
# it. main decodes E1.
#
#   bun bend2/main.ts bend/security-property/PROOF.bend

import Base
import ./SPEC.bend as Spec

# <vc-helpers>
# The decoders split the input at the delimiter, decode each line with a
# scanner, and (documents) read the groups off the lines. Each then
# re-encodes what it found and answers it only when that gives the input
# back, all bytes and (documents) well formed: so what they accept is an
# unparse by a check, and the proofs are of the round trip only.

# A decoded line: its value, and whether it was `encode(value) + marker`
type Ln is Data:
  Ln{value: List<&2, Nat>, hdr: Bool}

def Lns() -> Data:
  List<&2, Ln>

# Byte strings
# ------------

def eq_bytes(a: Spec.Bytes(), b: Spec.Bytes()) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Nil{} Con{y, ys}:
      False{}
    case Con{x, xs} Nil{}:
      False{}
    case Con{x, xs} Con{y, ys}:
      Nat.is_eq(x, y) && eq_bytes(xs, ys)

# The index of the first code equal to p
# --------------------------------------

def suc_opt(r: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match r:
    case None{}:
      None{}
    case Some{k}:
      Some{1n+k}

def lookup.pick(e: Bool, r: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match e:
    case True{}:
      Some{0n}
    case False{}:
      suc_opt(r)

def lookup(t: Spec.Lines(), +p: Spec.Bytes()) -> Maybe<&2, Nat>:
  match t:
    case Nil{}:
      None{}
    case h <> r:
      lookup.pick(eq_bytes(h, p), lookup(r, p))

# The scanner of one line
# -----------------------
# Go{cur, part}: cur decoded so far, part the bytes of a code not yet
# complete; Hd{cur}: a marker at a code boundary after cur, which must end
# the line; Bad{}: not a line of the codec.

type St is Data:
  Go{cur: List<&2, Nat>, part: List<&2, Nat>}
  Hd{cur: List<&2, Nat>}
  Bad{}

def step.code(o: Maybe<&2, Nat>, cur: Spec.Bytes(), p2: Spec.Bytes()) -> St:
  match o:
    case None{}:
      Go{cur, p2}
    case Some{b}:
      Go{Spec.cat(cur, [b]), []}

def step.go(k: Bool, +t: Spec.Lines(), cur: Spec.Bytes(), +p: Spec.Bytes(), +x: Nat) -> St:
  match k:
    case True{}:
      Hd{cur}
    case False{}:
      step.code(lookup(t, Spec.cat(p, [x])), cur, Spec.cat(p, [x]))

def step(+t: Spec.Lines(), +m: Nat, +st: St, +x: Nat) -> St:
  match st:
    case Go{cur, p}:
      step.go(Spec.is_empty(p) && Nat.is_eq(x, m), t, cur, p, x)
    case Hd{cur}:
      Bad{}
    case Bad{}:
      Bad{}

def run(l: Spec.Bytes(), +t: Spec.Lines(), +m: Nat, st: St) -> St:
  match l:
    case Nil{}:
      st
    case x <> r:
      run(r, t, m, step(t, m, st, x))

def fin.go(p: Spec.Bytes(), cur: Spec.Bytes()) -> Maybe<&2, Ln>:
  match p:
    case Nil{}:
      Some{Ln{cur, False{}}}
    case h <> r:
      None{}

def fin(st: St) -> Maybe<&2, Ln>:
  match st:
    case Go{cur, p}:
      fin.go(p, cur)
    case Hd{cur}:
      Some{Ln{cur, True{}}}
    case Bad{}:
      None{}

def decode_line(+c: Spec.Codec, l: Spec.Bytes()) -> Maybe<&2, Ln>:
  fin(run(l, Spec.table(c), Spec.marker(c), Go{[], []}))

def cons_ln.go(x: Ln, r: Maybe<&2, Lns()>) -> Maybe<&2, Lns()>:
  match r:
    case None{}:
      None{}
    case Some{xs}:
      Some{x <> xs}

def cons_ln(o: Maybe<&2, Ln>, r: Maybe<&2, Lns()>) -> Maybe<&2, Lns()>:
  match o:
    case None{}:
      None{}
    case Some{x}:
      cons_ln.go(x, r)

def decode_lines(+c: Spec.Codec, ls: Spec.Lines()) -> Maybe<&2, Lns()>:
  match ls:
    case Nil{}:
      Some{[]}
    case l <> r:
      cons_ln(decode_line(c, l), decode_lines(c, r))

# Lines: split at the delimiter
# -----------------------------

def cons_line(l: Spec.Bytes(), r: Maybe<&2, Spec.Lines()>) -> Maybe<&2, Spec.Lines()>:
  match r:
    case None{}:
      None{}
    case Some{ls}:
      Some{l <> ls}

def split.end(cur: Spec.Bytes()) -> Maybe<&2, Spec.Lines()>:
  match cur:
    case Nil{}:
      Some{[]}
    case h <> t:
      None{}

def split.acc(k: Bool, cur: Spec.Bytes(), +x: Nat) -> Spec.Bytes():
  match k:
    case True{}:
      []
    case False{}:
      Spec.cat(cur, [x])

def split.post(k: Bool, cur: Spec.Bytes(), r: Maybe<&2, Spec.Lines()>) -> Maybe<&2, Spec.Lines()>:
  match k:
    case True{}:
      cons_line(cur, r)
    case False{}:
      r

# the lines of s, each ended by d; cur is the line so far
def split(+s: Spec.Bytes(), +d: Nat, +cur: Spec.Bytes()) -> Maybe<&2, Spec.Lines()>:
  match s:
    case Nil{}:
      split.end(cur)
    case x <> r:
      split.post(Nat.is_eq(x, d), cur, split(r, d, split.acc(Nat.is_eq(x, d), cur, x)))

# Records
# -------

def plain.go(h: Bool, v: Spec.Bytes(), r: Maybe<&2, Spec.Lines()>) -> Maybe<&2, Spec.Lines()>:
  match h:
    case True{}:
      None{}
    case False{}:
      cons_line(v, r)

def plain.ln(x: Ln, r: Maybe<&2, Spec.Lines()>) -> Maybe<&2, Spec.Lines()>:
  match x:
    case Ln{v, h}:
      plain.go(h, v, r)

# the values of lines none of which is a header
def plain(lns: Lns()) -> Maybe<&2, Spec.Lines()>:
  match lns:
    case Nil{}:
      Some{[]}
    case x <> r:
      plain.ln(x, plain(r))

def rec.lns(o: Maybe<&2, Lns()>) -> Maybe<&2, Spec.Lines()>:
  match o:
    case None{}:
      None{}
    case Some{lns}:
      plain(lns)

def rec.lines(+c: Spec.Codec, o: Maybe<&2, Spec.Lines()>) -> Maybe<&2, Spec.Lines()>:
  match o:
    case None{}:
      None{}
    case Some{ls}:
      rec.lns(decode_lines(c, ls))

def decode0_records(+c: Spec.Codec, s: Spec.Bytes()) -> Maybe<&2, Spec.Lines()>:
  rec.lines(c, split(s, Spec.delim(c), []))

def rec.guard(k: Bool, rs: Spec.Lines()) -> Maybe<&2, Spec.Lines()>:
  match k:
    case True{}:
      Some{rs}
    case False{}:
      None{}

def rec.check(+c: Spec.Codec, +s: Spec.Bytes(), +r: Maybe<&2, Spec.Lines()>) -> Maybe<&2, Spec.Lines()>:
  match r:
    case None{}:
      None{}
    case Some{rs}:
      rec.guard(Spec.all_bytes(rs) && eq_bytes(Spec.unparse_records(c, rs), s), rs)

# Documents
# ---------
# pg(lns, sep) reads lines inside a group (sep False: the rest of its
# names, then what follows) or just after a separator (sep True: a header
# must come); it answers the names left in the current group and the
# groups after it.

type NsDoc is Data:
  NsDoc{ns: List<&2, List<&2, Nat>>, gs: List<&2, Spec.Group>}

def pg.next.go(h: Bool, v: Spec.Bytes()) -> Bool:
  match h:
    case True{}:
      False{}
    case False{}:
      Spec.is_empty(v)

def pg.next(sep: Bool, h: Bool, +v: Spec.Bytes()) -> Bool:
  match sep:
    case True{}:
      False{}
    case False{}:
      pg.next.go(h, v)

def add_name.go(v: Spec.Bytes(), q: NsDoc) -> Maybe<&2, NsDoc>:
  match q:
    case NsDoc{ns, gs}:
      Some{NsDoc{v <> ns, gs}}

def add_name(v: Spec.Bytes(), r: Maybe<&2, NsDoc>) -> Maybe<&2, NsDoc>:
  match r:
    case None{}:
      None{}
    case Some{q}:
      add_name.go(v, q)

def add_group.go(h: Maybe<&2, List<&2, Nat>>, q: NsDoc) -> Maybe<&2, NsDoc>:
  match q:
    case NsDoc{ns, gs}:
      Some{NsDoc{[], Spec.Group{h, ns} <> gs}}

def add_group(h: Maybe<&2, List<&2, Nat>>, r: Maybe<&2, NsDoc>) -> Maybe<&2, NsDoc>:
  match r:
    case None{}:
      None{}
    case Some{q}:
      add_group.go(h, q)

def pg.in.go(e: Bool, v: Spec.Bytes(), r: Maybe<&2, NsDoc>) -> Maybe<&2, NsDoc>:
  match e:
    case True{}:
      r
    case False{}:
      add_name(v, r)

def pg.in(h: Bool, +v: Spec.Bytes(), r: Maybe<&2, NsDoc>) -> Maybe<&2, NsDoc>:
  match h:
    case True{}:
      None{}
    case False{}:
      pg.in.go(Spec.is_empty(v), v, r)

def pg.sep(h: Bool, v: Spec.Bytes(), r: Maybe<&2, NsDoc>) -> Maybe<&2, NsDoc>:
  match h:
    case True{}:
      add_group(Some{v}, r)
    case False{}:
      None{}

def pg.post.go(sep: Bool, h: Bool, +v: Spec.Bytes(), r: Maybe<&2, NsDoc>) -> Maybe<&2, NsDoc>:
  match sep:
    case True{}:
      pg.sep(h, v, r)
    case False{}:
      pg.in(h, v, r)

def pg.post(sep: Bool, x: Ln, r: Maybe<&2, NsDoc>) -> Maybe<&2, NsDoc>:
  match x:
    case Ln{v, h}:
      pg.post.go(sep, h, v, r)

def pg.end(sep: Bool) -> Maybe<&2, NsDoc>:
  match sep:
    case True{}:
      None{}
    case False{}:
      Some{NsDoc{[], []}}

def ln_next(+sep: Bool, x: Ln) -> Bool:
  match x:
    case Ln{v, h}:
      pg.next(sep, h, v)

def pg(+lns: Lns(), +sep: Bool) -> Maybe<&2, NsDoc>:
  match lns:
    case Nil{}:
      pg.end(sep)
    case x <> r:
      pg.post(sep, x, pg(r, ln_next(sep, x)))

def first.go(q: NsDoc, h: Maybe<&2, List<&2, Nat>>, pre: Spec.Lines()) -> Maybe<&2, Spec.Doc()>:
  match q:
    case NsDoc{ns, gs}:
      Some{Spec.Group{h, Spec.cat_lines(pre, ns)} <> gs}

def first(h: Maybe<&2, List<&2, Nat>>, pre: Spec.Lines(), r: Maybe<&2, NsDoc>) -> Maybe<&2, Spec.Doc()>:
  match r:
    case None{}:
      None{}
    case Some{q}:
      first.go(q, h, pre)

def start.go(e: Bool, v: Spec.Bytes(), r: Maybe<&2, NsDoc>) -> Maybe<&2, Spec.Doc()>:
  match e:
    case True{}:
      None{}
    case False{}:
      first(None{}, [v], r)

def start.ln(h: Bool, +v: Spec.Bytes(), r: Maybe<&2, NsDoc>) -> Maybe<&2, Spec.Doc()>:
  match h:
    case True{}:
      first(Some{v}, [], r)
    case False{}:
      start.go(Spec.is_empty(v), v, r)

def start.post(x: Ln, r: Maybe<&2, NsDoc>) -> Maybe<&2, Spec.Doc()>:
  match x:
    case Ln{v, h}:
      start.ln(h, v, r)

# the document whose lines are lns
def start(lns: Lns()) -> Maybe<&2, Spec.Doc()>:
  match lns:
    case Nil{}:
      Some{[]}
    case x <> r:
      start.post(x, pg(r, False{}))

def doc.lns(o: Maybe<&2, Lns()>) -> Maybe<&2, Spec.Doc()>:
  match o:
    case None{}:
      None{}
    case Some{lns}:
      start(lns)

def doc.lines(+c: Spec.Codec, o: Maybe<&2, Spec.Lines()>) -> Maybe<&2, Spec.Doc()>:
  match o:
    case None{}:
      None{}
    case Some{ls}:
      doc.lns(decode_lines(c, ls))

def decode0_document(+c: Spec.Codec, s: Spec.Bytes()) -> Maybe<&2, Spec.Doc()>:
  doc.lines(c, split(s, Spec.delim(c), []))

def doc.guard(k: Bool, x: Spec.Doc()) -> Maybe<&2, Spec.Doc()>:
  match k:
    case True{}:
      Some{x}
    case False{}:
      None{}

def doc.check(+c: Spec.Codec, +s: Spec.Bytes(), +r: Maybe<&2, Spec.Doc()>) -> Maybe<&2, Spec.Doc()>:
  match r:
    case None{}:
      None{}
    case Some{x}:
      doc.guard(Spec.doc_bytes(x) && Spec.wf_document(x) && eq_bytes(Spec.unparse_document(c, x), s), x)
# </vc-helpers>

# The records that `s` is the unparse of, under codec c; None when `s` is
# not an unparse (D5).
def decode_records(+c: Spec.Codec, +s: Spec.Bytes()) -> Maybe<&2, Spec.Lines()>:
  # <vc-code>
  rec.check(c, s, decode0_records(c, s))
  # </vc-code>

# The well-formed document that `s` is the unparse of, under codec c; None
# when there is none (D5).
def decode_document(+c: Spec.Codec, +s: Spec.Bytes()) -> Maybe<&2, Spec.Doc()>:
  # <vc-code>
  doc.check(c, s, decode0_document(c, s))
  # </vc-code>

def main() -> Maybe<&2, Spec.Lines()>:
  decode_records(Spec.backslash(), [97n, 92n, 110n, 98n, 10n, 99n, 10n])
