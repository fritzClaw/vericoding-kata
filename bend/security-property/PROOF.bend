# lib-bend-security-property: the proofs (vericode). Bend checks them with
#   bun bend2/main.ts bend/security-property/PROOF.bend

import Base
import ./main.bend as Main
import ./SPEC.bend as Spec
import ./LAWS.bend as Laws

def Laws.backslash_ok():
  {==}

def Laws.prefix_table_rejected():
  {==}

def Laws.e1_decode():
  {==}

def Laws.e2_decode():
  {==}

def Laws.e3_strict():
  {==}

def Laws.e5_decode():
  {==}

def Laws.e6_decode():
  {==}

# Bool and Nat
# ------------

def disc(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

# False == True is absurd
def ft(-A: Type, e: {False{} == True{} : Bool}) -> A:
  Empty.absurd(A, (%e : disc(_)
    Unit{}))

def and_l(a: Bool, -b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      ft({False{} == True{} : Bool}, e)

def and_r(a: Bool, -b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      e
    case False{}:
      ft({b == True{} : Bool}, e)

def and_i(a: Bool, -b: Bool, ea: {a == True{} : Bool}, eb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a:
    case True{}:
      eb
    case False{}:
      ft({Bool.and(False{}, b) == True{} : Bool}, ea)

def not_t(a: Bool, e: {Bool.not(a) == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      ft({True{} == False{} : Bool}, e)
    case False{}:
      {==}

def nat_eq_refl(x: Nat) -> {Nat.is_eq(x, x) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      nat_eq_refl(p)

def nat_eq_sound(x: Nat, y: Nat, e: {Nat.is_eq(x, y) == True{} : Bool}) -> {x == y : Nat}:
  match x y:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      ft({0n == 1n+q : Nat}, e)
    case 1n+p 0n:
      ft({1n+p == 0n : Nat}, e)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, k => 1n+k, p, q, nat_eq_sound(p, q, e))

def nat_eq_sym(x: Nat, y: Nat) -> {Nat.is_eq(x, y) == Nat.is_eq(y, x) : Bool}:
  match x y:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      nat_eq_sym(p, q)

# Byte strings
# ------------

def cat_nil(a: Spec.Bytes()) -> {Spec.cat(a, []) == a : Spec.Bytes()}:
  match a:
    case Nil{}:
      {==}
    case h <> t:
      %cat_nil(t) : {h <> Spec.cat(t, []) == h <> _ : Spec.Bytes()}
      {==}

def cat_assoc(a: Spec.Bytes(), -b: Spec.Bytes(), -c: Spec.Bytes()) -> {Spec.cat(Spec.cat(a, b), c) == Spec.cat(a, Spec.cat(b, c)) : Spec.Bytes()}:
  match a:
    case Nil{}:
      {==}
    case h <> t:
      %cat_assoc(t, b, c) : {h <> Spec.cat(Spec.cat(t, b), c) == h <> _ : Spec.Bytes()}
      {==}

def cat_lines_nil(a: Spec.Lines()) -> {Spec.cat_lines(a, []) == a : Spec.Lines()}:
  match a:
    case Nil{}:
      {==}
    case h <> t:
      %cat_lines_nil(t) : {h <> Spec.cat_lines(t, []) == h <> _ : Spec.Lines()}
      {==}

def eq_bytes_refl(+a: Spec.Bytes()) -> {Main.eq_bytes(a, a) == True{} : Bool}:
  match a:
    case Nil{}:
      {==}
    case h <> t:
      and_i(Nat.is_eq(h, h), Main.eq_bytes(t, t), nat_eq_refl(h), eq_bytes_refl(t))

def eq_bytes_sound(+a: Spec.Bytes(), +b: Spec.Bytes(), +e: {Main.eq_bytes(a, b) == True{} : Bool}) -> {a == b : Spec.Bytes()}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{y, ys}:
      ft({[] == y <> ys : Spec.Bytes()}, e)
    case Con{x, xs} Nil{}:
      ft({x <> xs == [] : Spec.Bytes()}, e)
    case Con{x, xs} Con{y, ys}:
      %nat_eq_sound(x, y, and_l(Nat.is_eq(x, y), Main.eq_bytes(xs, ys), e)) : {x <> xs == _ <> ys : Spec.Bytes()}
      %eq_bytes_sound(xs, ys, and_r(Nat.is_eq(x, y), Main.eq_bytes(xs, ys), e)) : {x <> xs == x <> _ : Spec.Bytes()}
      {==}

def count_bump(k: Bool, -n: Nat, -p: Nat, -q: Nat, e: {n == Nat.add(p, q) : Nat}) -> {Spec.bump(k, n) == Nat.add(Spec.bump(k, p), q) : Nat}:
  match k:
    case True{}:
      %e : {1n+n == 1n+_ : Nat}
      {==}
    case False{}:
      e


# T4
def Laws.count_concat(a, b, x):
  match a:
    case Nil{}:
      {==}
    case h <> t:
      count_bump(Nat.is_eq(h, x), Spec.count_byte(Spec.cat(t, b), x), Spec.count_byte(t, x), Spec.count_byte(b, x),
        Laws.count_concat(t, b, x))

def disc_f(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

# True == False is absurd
def tf(-A: Type, e: {True{} == False{} : Bool}) -> A:
  Empty.absurd(A, (%e : disc_f(_)
    Unit{}))

# conjunctions, which && nests to the left: one projection per part
def c3_1(+a: Bool, +b: Bool, -c: Bool, +h: {Bool.and(Bool.and(a, b), c) == True{} : Bool}) -> {a == True{} : Bool}:
  and_l(a, b, and_l(Bool.and(a, b), c, h))

def c3_2(+a: Bool, +b: Bool, -c: Bool, +h: {Bool.and(Bool.and(a, b), c) == True{} : Bool}) -> {b == True{} : Bool}:
  and_r(a, b, and_l(Bool.and(a, b), c, h))

def c3_3(+a: Bool, +b: Bool, -c: Bool, +h: {Bool.and(Bool.and(a, b), c) == True{} : Bool}) -> {c == True{} : Bool}:
  and_r(Bool.and(a, b), c, h)

def c4_123(+a: Bool, +b: Bool, +c: Bool, -d: Bool, +h: {Bool.and(Bool.and(Bool.and(a, b), c), d) == True{} : Bool})
  -> {Bool.and(Bool.and(a, b), c) == True{} : Bool}:
  and_l(Bool.and(Bool.and(a, b), c), d, h)

def c4_4(+a: Bool, +b: Bool, +c: Bool, -d: Bool, +h: {Bool.and(Bool.and(Bool.and(a, b), c), d) == True{} : Bool})
  -> {d == True{} : Bool}:
  and_r(Bool.and(Bool.and(a, b), c), d, h)

# nothing is below 0
def lt_zero(-A: Type, b: Nat, lt: {Nat.is_lt(b, 0n) == True{} : Bool}) -> A:
  match b:
    case 0n:
      ft(A, lt)
    case 1n+p:
      ft(A, lt)

# The codec's conditions
# ----------------------

# the parts of codec_ok
def ok_5(+t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool})
  -> {Bool.and(Bool.and(Bool.and(Bool.and(Nat.is_eq(Spec.len_lines(t), 256n), Spec.is_byte(d)), Spec.is_byte(m)),
       Bool.not(Nat.is_eq(d, m))), Spec.codes_ok(d, m, t)) == True{} : Bool}:
  and_l(Bool.and(Bool.and(Bool.and(Bool.and(Nat.is_eq(Spec.len_lines(t), 256n), Spec.is_byte(d)), Spec.is_byte(m)),
    Bool.not(Nat.is_eq(d, m))), Spec.codes_ok(d, m, t)), Spec.prefix_free(t), ok)

def ok_4(+t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool})
  -> {Bool.and(Bool.and(Bool.and(Nat.is_eq(Spec.len_lines(t), 256n), Spec.is_byte(d)), Spec.is_byte(m)),
       Bool.not(Nat.is_eq(d, m))) == True{} : Bool}:
  and_l(Bool.and(Bool.and(Bool.and(Nat.is_eq(Spec.len_lines(t), 256n), Spec.is_byte(d)), Spec.is_byte(m)),
    Bool.not(Nat.is_eq(d, m))), Spec.codes_ok(d, m, t), ok_5(t, d, m, ok))

def ok_pf(+t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool})
  -> {Spec.prefix_free(t) == True{} : Bool}:
  and_r(Bool.and(Bool.and(Bool.and(Bool.and(Nat.is_eq(Spec.len_lines(t), 256n), Spec.is_byte(d)), Spec.is_byte(m)),
    Bool.not(Nat.is_eq(d, m))), Spec.codes_ok(d, m, t)), Spec.prefix_free(t), ok)

def ok_codes(+t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool})
  -> {Spec.codes_ok(d, m, t) == True{} : Bool}:
  and_r(Bool.and(Bool.and(Bool.and(Nat.is_eq(Spec.len_lines(t), 256n), Spec.is_byte(d)), Spec.is_byte(m)),
    Bool.not(Nat.is_eq(d, m))), Spec.codes_ok(d, m, t), ok_5(t, d, m, ok))

def ok_ne(+t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool})
  -> {Bool.not(Nat.is_eq(d, m)) == True{} : Bool}:
  c4_4(Nat.is_eq(Spec.len_lines(t), 256n), Spec.is_byte(d), Spec.is_byte(m), Bool.not(Nat.is_eq(d, m)), ok_4(t, d, m, ok))

def ok_len(+t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool})
  -> {Nat.is_eq(Spec.len_lines(t), 256n) == True{} : Bool}:
  c3_1(Nat.is_eq(Spec.len_lines(t), 256n), Spec.is_byte(d), Spec.is_byte(m),
    c4_123(Nat.is_eq(Spec.len_lines(t), 256n), Spec.is_byte(d), Spec.is_byte(m), Bool.not(Nat.is_eq(d, m)), ok_4(t, d, m, ok)))

def ok_bd(+t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool})
  -> {Spec.is_byte(d) == True{} : Bool}:
  c3_2(Nat.is_eq(Spec.len_lines(t), 256n), Spec.is_byte(d), Spec.is_byte(m),
    c4_123(Nat.is_eq(Spec.len_lines(t), 256n), Spec.is_byte(d), Spec.is_byte(m), Bool.not(Nat.is_eq(d, m)), ok_4(t, d, m, ok)))

def ok_bm(+t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool})
  -> {Spec.is_byte(m) == True{} : Bool}:
  c3_3(Nat.is_eq(Spec.len_lines(t), 256n), Spec.is_byte(d), Spec.is_byte(m),
    c4_123(Nat.is_eq(Spec.len_lines(t), 256n), Spec.is_byte(d), Spec.is_byte(m), Bool.not(Nat.is_eq(d, m)), ok_4(t, d, m, ok)))

# a byte is an index of the table
def byte_lt(+t: Spec.Lines(), +b: Nat, +e: {Nat.is_eq(Spec.len_lines(t), 256n) == True{} : Bool},
  bb: {Spec.is_byte(b) == True{} : Bool}) -> {Nat.is_lt(b, Spec.len_lines(t)) == True{} : Bool}:
  %Equal.sym(Nat, Spec.len_lines(t), 256n, nat_eq_sound(Spec.len_lines(t), 256n, e)) : {Nat.is_lt(b, _) == True{} : Bool}
  bb

# every code meets C1 C2 C4 and R
def codes_nth(+d: Nat, +m: Nat, +t: Spec.Lines(), +b: Nat, +h: {Spec.codes_ok(d, m, t) == True{} : Bool},
  lt: {Nat.is_lt(b, Spec.len_lines(t)) == True{} : Bool}) -> {Spec.code_ok(d, m, Spec.nth(t, b)) == True{} : Bool}:
  match t b:
    case Nil{} _:
      lt_zero({Spec.code_ok(d, m, Spec.nth([], b)) == True{} : Bool}, b, lt)
    case Con{x, r} 0n:
      and_l(Spec.code_ok(d, m, x), Spec.codes_ok(d, m, r), h)
    case Con{x, r} 1n+p:
      codes_nth(d, m, r, p, and_r(Spec.code_ok(d, m, x), Spec.codes_ok(d, m, r), h), lt)

# x is not a prefix of an entry of ys, nor the converse
def np1(+x: Spec.Bytes(), +ys: Spec.Lines(), +j: Nat, +h: {Spec.none_prefix(x, ys) == True{} : Bool},
  lt: {Nat.is_lt(j, Spec.len_lines(ys)) == True{} : Bool}) -> {Spec.is_prefix(x, Spec.nth(ys, j)) == False{} : Bool}:
  match ys j:
    case Nil{} _:
      lt_zero({Spec.is_prefix(x, Spec.nth([], j)) == False{} : Bool}, j, lt)
    case Con{y, r} 0n:
      not_t(Spec.is_prefix(x, y), c3_1(Bool.not(Spec.is_prefix(x, y)), Bool.not(Spec.is_prefix(y, x)), Spec.none_prefix(x, r), h))
    case Con{y, r} 1n+p:
      np1(x, r, p, c3_3(Bool.not(Spec.is_prefix(x, y)), Bool.not(Spec.is_prefix(y, x)), Spec.none_prefix(x, r), h), lt)

def np2(+x: Spec.Bytes(), +ys: Spec.Lines(), +j: Nat, +h: {Spec.none_prefix(x, ys) == True{} : Bool},
  lt: {Nat.is_lt(j, Spec.len_lines(ys)) == True{} : Bool}) -> {Spec.is_prefix(Spec.nth(ys, j), x) == False{} : Bool}:
  match ys j:
    case Nil{} _:
      lt_zero({Spec.is_prefix(Spec.nth([], j), x) == False{} : Bool}, j, lt)
    case Con{y, r} 0n:
      not_t(Spec.is_prefix(y, x), c3_2(Bool.not(Spec.is_prefix(x, y)), Bool.not(Spec.is_prefix(y, x)), Spec.none_prefix(x, r), h))
    case Con{y, r} 1n+p:
      np2(x, r, p, c3_3(Bool.not(Spec.is_prefix(x, y)), Bool.not(Spec.is_prefix(y, x)), Spec.none_prefix(x, r), h), lt)

# C3 by index: the code at b is not a prefix of the code at another index b2
def pf_nth(+t: Spec.Lines(), +b: Nat, +b2: Nat, +h: {Spec.prefix_free(t) == True{} : Bool},
  +lt1: {Nat.is_lt(b, Spec.len_lines(t)) == True{} : Bool}, +lt2: {Nat.is_lt(b2, Spec.len_lines(t)) == True{} : Bool},
  +ne: {Nat.is_eq(b, b2) == False{} : Bool}) -> {Spec.is_prefix(Spec.nth(t, b), Spec.nth(t, b2)) == False{} : Bool}:
  match t:
    case Nil{}:
      lt_zero({Spec.is_prefix(Spec.nth([], b), Spec.nth([], b2)) == False{} : Bool}, b, lt1)
    case x <> r:
      match b b2:
        case 0n 0n:
          tf({Spec.is_prefix(Spec.nth(x <> r, 0n), Spec.nth(x <> r, 0n)) == False{} : Bool}, ne)
        case 0n 1n+q:
          np1(x, r, q, and_l(Spec.none_prefix(x, r), Spec.prefix_free(r), h), lt2)
        case 1n+p 0n:
          np2(x, r, p, and_l(Spec.none_prefix(x, r), Spec.prefix_free(r), h), lt1)
        case 1n+p 1n+q:
          pf_nth(r, p, q, and_r(Spec.none_prefix(x, r), Spec.prefix_free(r), h), lt1, lt2, ne)

# Readings (R1, R2)
# -----------------

def R8() -> Type:
  Bool & Bool & Bool & Bool & Nat & Bool & Bool & Bool

def eq8(-a1: Bool, -a2: Bool, -a3: Bool, -a4: Bool, -a5: Nat, -a6: Bool, -a7: Bool, -a8: Bool,
  -b1: Bool, -b2: Bool, -b3: Bool, -b4: Bool, -b5: Nat, -b6: Bool, -b7: Bool, -b8: Bool,
  e1: {a1 == b1 : Bool}, e2: {a2 == b2 : Bool}, e3: {a3 == b3 : Bool}, e4: {a4 == b4 : Bool},
  e5: {a5 == b5 : Nat}, e6: {a6 == b6 : Bool}, e7: {a7 == b7 : Bool}, e8: {a8 == b8 : Bool})
  -> {(a1, a2, a3, a4, a5, a6, a7, a8) == (b1, b2, b3, b4, b5, b6, b7, b8) : R8()}:
  %e1 : {(a1, a2, a3, a4, a5, a6, a7, a8) == (_, b2, b3, b4, b5, b6, b7, b8) : R8()}
  %e2 : {(a1, a2, a3, a4, a5, a6, a7, a8) == (a1, _, b3, b4, b5, b6, b7, b8) : R8()}
  %e3 : {(a1, a2, a3, a4, a5, a6, a7, a8) == (a1, a2, _, b4, b5, b6, b7, b8) : R8()}
  %e4 : {(a1, a2, a3, a4, a5, a6, a7, a8) == (a1, a2, a3, _, b5, b6, b7, b8) : R8()}
  %e5 : {(a1, a2, a3, a4, a5, a6, a7, a8) == (a1, a2, a3, a4, _, b6, b7, b8) : R8()}
  %e6 : {(a1, a2, a3, a4, a5, a6, a7, a8) == (a1, a2, a3, a4, a5, _, b7, b8) : R8()}
  %e7 : {(a1, a2, a3, a4, a5, a6, a7, a8) == (a1, a2, a3, a4, a5, a6, _, b8) : R8()}
  %e8 : {(a1, a2, a3, a4, a5, a6, a7, a8) == (a1, a2, a3, a4, a5, a6, a7, _) : R8()}
  {==}

# the parts of code_ok
def cok_ne(+d: Nat, +m: Nat, +s: Spec.Bytes(), +co: {Spec.code_ok(d, m, s) == True{} : Bool}) -> {Spec.is_empty(s) == False{} : Bool}:
  not_t(Spec.is_empty(s), c3_1(Bool.not(Spec.is_empty(s)), Spec.is_bytes(s), Spec.lacks(s, d),
    c4_123(Bool.not(Spec.is_empty(s)), Spec.is_bytes(s), Spec.lacks(s, d), Spec.head_is_not(s, m), co)))

def cok_bytes(+d: Nat, +m: Nat, +s: Spec.Bytes(), +co: {Spec.code_ok(d, m, s) == True{} : Bool}) -> {Spec.is_bytes(s) == True{} : Bool}:
  c3_2(Bool.not(Spec.is_empty(s)), Spec.is_bytes(s), Spec.lacks(s, d),
    c4_123(Bool.not(Spec.is_empty(s)), Spec.is_bytes(s), Spec.lacks(s, d), Spec.head_is_not(s, m), co))

def cok_lacks(+d: Nat, +m: Nat, +s: Spec.Bytes(), +co: {Spec.code_ok(d, m, s) == True{} : Bool}) -> {Spec.lacks(s, d) == True{} : Bool}:
  c3_3(Bool.not(Spec.is_empty(s)), Spec.is_bytes(s), Spec.lacks(s, d),
    c4_123(Bool.not(Spec.is_empty(s)), Spec.is_bytes(s), Spec.lacks(s, d), Spec.head_is_not(s, m), co))

def cok_head(+d: Nat, +m: Nat, +s: Spec.Bytes(), +co: {Spec.code_ok(d, m, s) == True{} : Bool}) -> {Spec.head_is_not(s, m) == True{} : Bool}:
  c4_4(Bool.not(Spec.is_empty(s)), Spec.is_bytes(s), Spec.lacks(s, d), Spec.head_is_not(s, m), co)

# the code of a byte meets code_ok
def ok_code(+t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool}, +b: Nat,
  +bb: {Spec.is_byte(b) == True{} : Bool}) -> {Spec.code_ok(d, m, Spec.nth(t, b)) == True{} : Bool}:
  codes_nth(d, m, t, b, ok_codes(t, d, m, ok), byte_lt(t, b, ok_len(t, d, m, ok), bb))

def r1(+t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool}, +b: Nat,
  +bb: {Spec.is_byte(b) == True{} : Bool})
  -> {(Spec.is_empty(Spec.nth(t, b)), Spec.is_bytes(Spec.nth(t, b)), Spec.lacks(Spec.nth(t, b), d),
       Spec.head_is_not(Spec.nth(t, b), m), Spec.len_lines(t), Spec.is_byte(d), Spec.is_byte(m), Nat.is_eq(d, m))
      == (False{}, True{}, True{}, True{}, 256n, True{}, True{}, False{}) : R8()}:
  eq8(Spec.is_empty(Spec.nth(t, b)), Spec.is_bytes(Spec.nth(t, b)), Spec.lacks(Spec.nth(t, b), d),
    Spec.head_is_not(Spec.nth(t, b), m), Spec.len_lines(t), Spec.is_byte(d), Spec.is_byte(m), Nat.is_eq(d, m),
    False{}, True{}, True{}, True{}, 256n, True{}, True{}, False{},
    cok_ne(d, m, Spec.nth(t, b), ok_code(t, d, m, ok, b, bb)),
    cok_bytes(d, m, Spec.nth(t, b), ok_code(t, d, m, ok, b, bb)),
    cok_lacks(d, m, Spec.nth(t, b), ok_code(t, d, m, ok, b, bb)),
    cok_head(d, m, Spec.nth(t, b), ok_code(t, d, m, ok, b, bb)),
    nat_eq_sound(Spec.len_lines(t), 256n, ok_len(t, d, m, ok)),
    ok_bd(t, d, m, ok), ok_bm(t, d, m, ok), not_t(Nat.is_eq(d, m), ok_ne(t, d, m, ok)))

def Laws.reading_codes(c, ok, b, bb):
  match c:
    case Spec.Codec{t, d, m}:
      r1(t, d, m, ok, b, bb)

def Laws.reading_prefix_free(c, ok, b, b2, bb, bb2, ne):
  match c:
    case Spec.Codec{t, d, m}:
      pf_nth(t, b, b2, ok_pf(t, d, m, ok), byte_lt(t, b, ok_len(t, d, m, ok), bb),
        byte_lt(t, b2, ok_len(t, d, m, ok), bb2), ne)

# More Bool, Maybe and byte-string facts
# --------------------------------------

def not_f(a: Bool, e: {a == False{} : Bool}) -> {Bool.not(a) == True{} : Bool}:
  match a:
    case True{}:
      tf({Bool.not(True{}) == True{} : Bool}, e)
    case False{}:
      {==}

def isnone(-A: Data, o: Maybe<&2, A>) -> Type:
  match o:
    case None{}:
      Unit
    case Some{x}:
      Empty

def none_some(-A: Data, -B: Type, -x: A, e: {None{} == Some{x} : Maybe<&2, A>}) -> B:
  Empty.absurd(B, (%e : isnone(A, _)
    Unit{}))

def some_inj(-A: Data, -a: A, -b: A, e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, o => Maybe.default(&2, A, o, a), Some{a}, Some{b}, e)

def isnil(s: Spec.Bytes()) -> Type:
  match s:
    case Nil{}:
      Empty
    case h <> t:
      Unit

def tail(s: Spec.Bytes()) -> Spec.Bytes():
  match s:
    case Nil{}:
      []
    case h <> t:
      t

# a string is not a proper prefix of itself
def cat_ne(+p: Spec.Bytes(), +y: Nat, +q: Spec.Bytes(), e: {Spec.cat(p, y <> q) == p : Spec.Bytes()}) -> Empty:
  match p:
    case Nil{}:
      (%e : isnil(_)
        Unit{})
    case h <> r:
      cat_ne(r, y, q, Equal.cong(Spec.Bytes(), Spec.Bytes(), s => tail(s), h <> Spec.cat(r, y <> q), h <> r, e))

def prefix_refl(+x: Spec.Bytes()) -> {Spec.is_prefix(x, x) == True{} : Bool}:
  match x:
    case Nil{}:
      {==}
    case h <> t:
      and_i(Nat.is_eq(h, h), Spec.is_prefix(t, t), nat_eq_refl(h), prefix_refl(t))

def prefix_cat(+a: Spec.Bytes(), -b: Spec.Bytes()) -> {Spec.is_prefix(a, Spec.cat(a, b)) == True{} : Bool}:
  match a:
    case Nil{}:
      {==}
    case h <> t:
      and_i(Nat.is_eq(h, h), Spec.is_prefix(t, Spec.cat(t, b)), nat_eq_refl(h), prefix_cat(t, b))

# a prefix of b when a == b
def prefix_eq(+x: Spec.Bytes(), +y: Spec.Bytes(), e: {x == y : Spec.Bytes()}) -> {True{} == Spec.is_prefix(x, y) : Bool}:
  %e : {True{} == Spec.is_prefix(x, _) : Bool}
  Equal.sym(Bool, Spec.is_prefix(x, x), True{}, prefix_refl(x))

# a is a prefix of b, given b == cat(a, q)
def prefix_of(+a: Spec.Bytes(), +q: Spec.Bytes(), +b: Spec.Bytes(), e: {Spec.cat(a, q) == b : Spec.Bytes()}) -> {Spec.is_prefix(a, b) == True{} : Bool}:
  %e : {Spec.is_prefix(a, _) == True{} : Bool}
  prefix_cat(a, q)

# eq_bytes is False when equality is absurd
def eqb_false.go(k: Bool, +a: Spec.Bytes(), +b: Spec.Bytes(), +ek: {Main.eq_bytes(a, b) == k : Bool},
  f: {a == b : Spec.Bytes()} -> Empty) -> {Main.eq_bytes(a, b) == False{} : Bool}:
  match k:
    case True{}:
      Empty.absurd({Main.eq_bytes(a, b) == False{} : Bool}, f(eq_bytes_sound(a, b, ek)))
    case False{}:
      ek

def eqb_false(+a: Spec.Bytes(), +b: Spec.Bytes(), f: {a == b : Spec.Bytes()} -> Empty) -> {Main.eq_bytes(a, b) == False{} : Bool}:
  eqb_false.go(Main.eq_bytes(a, b), a, b, {==}, f)

# True == False from two answers of is_prefix
def prefix_clash(+x: Spec.Bytes(), +y: Spec.Bytes(), et: {True{} == Spec.is_prefix(x, y) : Bool},
  ef: {Spec.is_prefix(x, y) == False{} : Bool}) -> Empty:
  tf(Empty, Equal.trans(Bool, True{}, Spec.is_prefix(x, y), False{}, et, ef))

# The table lookup
# ----------------

def pick_true(e: Bool, -r: Maybe<&2, Nat>, h: {e == True{} : Bool}) -> {Some{0n} == Main.lookup.pick(e, r) : Maybe<&2, Nat>}:
  match e:
    case True{}:
      {==}
    case False{}:
      ft({Some{0n} == Main.lookup.pick(False{}, r) : Maybe<&2, Nat>}, h)

def pick_false(e: Bool, +r: Maybe<&2, Nat>, +k: Nat, h: {e == False{} : Bool}, ih: {Some{k} == r : Maybe<&2, Nat>})
  -> {Some{1n+k} == Main.lookup.pick(e, r) : Maybe<&2, Nat>}:
  match e:
    case True{}:
      tf({Some{1n+k} == Main.lookup.pick(True{}, r) : Maybe<&2, Nat>}, h)
    case False{}:
      %ih : {Some{1n+k} == Main.suc_opt(_) : Maybe<&2, Nat>}
      {==}

def pick_none(e: Bool, +r: Maybe<&2, Nat>, h: {e == False{} : Bool}, ih: {None{} == r : Maybe<&2, Nat>})
  -> {None{} == Main.lookup.pick(e, r) : Maybe<&2, Nat>}:
  match e:
    case True{}:
      tf({None{} == Main.lookup.pick(True{}, r) : Maybe<&2, Nat>}, h)
    case False{}:
      %ih : {None{} == Main.suc_opt(_) : Maybe<&2, Nat>}
      {==}

# LA: the lookup of a code finds its byte
def lookup_hit(+t: Spec.Lines(), +b: Nat, +h: {Spec.prefix_free(t) == True{} : Bool},
  +lt: {Nat.is_lt(b, Spec.len_lines(t)) == True{} : Bool}) -> {Some{b} == Main.lookup(t, Spec.nth(t, b)) : Maybe<&2, Nat>}:
  match t:
    case Nil{}:
      lt_zero({Some{b} == Main.lookup([], Spec.nth([], b)) : Maybe<&2, Nat>}, b, lt)
    case x <> r:
      match b:
        case 0n:
          pick_true(Main.eq_bytes(x, x), Main.lookup(r, x), eq_bytes_refl(x))
        case 1n+p:
          pick_false(Main.eq_bytes(x, Spec.nth(r, p)), Main.lookup(r, Spec.nth(r, p)), p,
            eqb_false(x, Spec.nth(r, p), e => prefix_clash(x, Spec.nth(r, p), prefix_eq(x, Spec.nth(r, p), e),
              np1(x, r, p, and_l(Spec.none_prefix(x, r), Spec.prefix_free(r), h), lt))),
            lookup_hit(r, p, and_r(Spec.none_prefix(x, r), Spec.prefix_free(r), h), lt))

def miss0_t(+x: Spec.Bytes(), +y: Spec.Bytes(), +p: Spec.Bytes(), e: {y == p : Spec.Bytes()},
  pp: {Spec.is_prefix(p, x) == True{} : Bool}) -> {True{} == Spec.is_prefix(y, x) : Bool}:
  %Equal.sym(Spec.Bytes(), y, p, e) : {True{} == Spec.is_prefix(_, x) : Bool}
  Equal.sym(Bool, Spec.is_prefix(p, x), True{}, pp)

def miss0_clash(+x: Spec.Bytes(), +y: Spec.Bytes(), +p: Spec.Bytes(), e: {y == p : Spec.Bytes()},
  pp: {Spec.is_prefix(p, x) == True{} : Bool}, yf: {Spec.is_prefix(y, x) == False{} : Bool}) -> Empty:
  tf(Empty, Equal.trans(Bool, True{}, Spec.is_prefix(y, x), False{}, miss0_t(x, y, p, e, pp), yf))

# no entry of ys equals a prefix p of x, when none of them is a prefix of x
def lookup_miss0(+x: Spec.Bytes(), +ys: Spec.Lines(), +p: Spec.Bytes(), +h: {Spec.none_prefix(x, ys) == True{} : Bool},
  +pp: {Spec.is_prefix(p, x) == True{} : Bool}) -> {None{} == Main.lookup(ys, p) : Maybe<&2, Nat>}:
  match ys:
    case Nil{}:
      {==}
    case y <> r:
      pick_none(Main.eq_bytes(y, p), Main.lookup(r, p),
        eqb_false(y, p, e => miss0_clash(x, y, p, e, pp,
          not_t(Spec.is_prefix(y, x), c3_2(Bool.not(Spec.is_prefix(x, y)), Bool.not(Spec.is_prefix(y, x)), Spec.none_prefix(x, r), h)))),
        lookup_miss0(x, r, p, c3_3(Bool.not(Spec.is_prefix(x, y)), Bool.not(Spec.is_prefix(y, x)), Spec.none_prefix(x, r), h), pp))

# cat(p, y <> q) == x and x == p give cat(p, y <> q) == p
def miss_e0(+x: Spec.Bytes(), +p: Spec.Bytes(), +y: Nat, +q: Spec.Bytes(), ex: {x == p : Spec.Bytes()},
  e: {Spec.cat(p, y <> q) == x : Spec.Bytes()}) -> {Spec.cat(p, y <> q) == p : Spec.Bytes()}:
  Equal.trans(Spec.Bytes(), Spec.cat(p, y <> q), x, p, e, ex)

# x == p and cat(p, w) == z make x a prefix of z
def miss_t1(+x: Spec.Bytes(), +p: Spec.Bytes(), +z: Spec.Bytes(), +w: Spec.Bytes(), ex: {x == p : Spec.Bytes()},
  e: {Spec.cat(p, w) == z : Spec.Bytes()}) -> {True{} == Spec.is_prefix(x, z) : Bool}:
  %Equal.sym(Spec.Bytes(), x, p, ex) : {True{} == Spec.is_prefix(_, z) : Bool}
  Equal.sym(Bool, Spec.is_prefix(p, z), True{}, prefix_of(p, w, z, e))


# LB: no code equals a proper prefix p of the code at b
def lookup_miss(+t: Spec.Lines(), +b: Nat, +p: Spec.Bytes(), +y: Nat, +q: Spec.Bytes(),
  +h: {Spec.prefix_free(t) == True{} : Bool}, +lt: {Nat.is_lt(b, Spec.len_lines(t)) == True{} : Bool},
  +e: {Spec.cat(p, y <> q) == Spec.nth(t, b) : Spec.Bytes()}) -> {None{} == Main.lookup(t, p) : Maybe<&2, Nat>}:
  match t:
    case Nil{}:
      lt_zero({None{} == Main.lookup([], p) : Maybe<&2, Nat>}, b, lt)
    case x <> r:
      match b:
        case 0n:
          pick_none(Main.eq_bytes(x, p), Main.lookup(r, p),
            eqb_false(x, p, ex => cat_ne(p, y, q, miss_e0(x, p, y, q, ex, e))),
            lookup_miss0(x, r, p, and_l(Spec.none_prefix(x, r), Spec.prefix_free(r), h), prefix_of(p, y <> q, x, e)))
        case 1n+k:
          pick_none(Main.eq_bytes(x, p), Main.lookup(r, p),
            eqb_false(x, p, ex => prefix_clash(x, Spec.nth(r, k), miss_t1(x, p, Spec.nth(r, k), y <> q, ex, e),
              np1(x, r, k, and_l(Spec.none_prefix(x, r), Spec.prefix_free(r), h), lt))),
            lookup_miss(r, k, p, y, q, and_r(Spec.none_prefix(x, r), Spec.prefix_free(r), h), lt, e))

# The scanner
# -----------

def run_cat(+a: Spec.Bytes(), -b: Spec.Bytes(), +t: Spec.Lines(), +m: Nat, +st: Main.St)
  -> {Main.run(b, t, m, Main.run(a, t, m, st)) == Main.run(Spec.cat(a, b), t, m, st) : Main.St}:
  match a:
    case Nil{}:
      {==}
    case x <> r:
      run_cat(r, b, t, m, Main.step(t, m, st, x))

# the head of x <> q is not the marker
def hd_x(+x: Nat, +q: Spec.Bytes(), +s: Spec.Bytes(), +m: Nat, e: {x <> q == s : Spec.Bytes()},
  hd: {Spec.head_is_not(s, m) == True{} : Bool}) -> {Spec.head_is_not(x <> q, m) == True{} : Bool}:
  %Equal.sym(Spec.Bytes(), x <> q, s, e) : {Spec.head_is_not(_, m) == True{} : Bool}
  hd

# inside a code, a marker is no marker (C4)
def km(+p: Spec.Bytes(), +x: Nat, +q: Spec.Bytes(), +m: Nat, +s: Spec.Bytes(), +e: {Spec.cat(p, x <> q) == s : Spec.Bytes()},
  +hd: {Spec.head_is_not(s, m) == True{} : Bool}) -> {False{} == Bool.and(Spec.is_empty(p), Nat.is_eq(x, m)) : Bool}:
  match p:
    case Nil{}:
      Equal.sym(Bool, Nat.is_eq(x, m), False{}, not_t(Nat.is_eq(x, m), hd_x(x, q, s, m, e, hd)))
    case y <> r:
      {==}

def la2(+t: Spec.Lines(), +b: Nat, +s: Spec.Bytes(), e: {s == Spec.nth(t, b) : Spec.Bytes()},
  +h: {Spec.prefix_free(t) == True{} : Bool}, +lt: {Nat.is_lt(b, Spec.len_lines(t)) == True{} : Bool})
  -> {Some{b} == Main.lookup(t, s) : Maybe<&2, Nat>}:
  %Equal.sym(Spec.Bytes(), s, Spec.nth(t, b), e) : {Some{b} == Main.lookup(t, _) : Maybe<&2, Nat>}
  lookup_hit(t, b, h, lt)

def cat_snoc(+p: Spec.Bytes(), +x: Nat, +y: Nat, +q: Spec.Bytes(), +s: Spec.Bytes(), e: {Spec.cat(p, x <> y <> q) == s : Spec.Bytes()})
  -> {Spec.cat(Spec.cat(p, [x]), y <> q) == s : Spec.Bytes()}:
  Equal.trans(Spec.Bytes(), Spec.cat(Spec.cat(p, [x]), y <> q), Spec.cat(p, x <> y <> q), s, cat_assoc(p, [x], y <> q), e)

def tok.next(+t: Spec.Lines(), +m: Nat, +b: Nat, +cur: Spec.Bytes(), +p: Spec.Bytes(), +x: Nat, +q: Spec.Bytes(),
  +e: {Spec.cat(p, x <> q) == Spec.nth(t, b) : Spec.Bytes()},
  +h: {Spec.prefix_free(t) == True{} : Bool}, +lt: {Nat.is_lt(b, Spec.len_lines(t)) == True{} : Bool},
  ih: {Spec.cat(Spec.cat(p, [x]), q) == Spec.nth(t, b) : Spec.Bytes()} -> {Spec.is_empty(q) == False{} : Bool}
    -> {Main.Go{Spec.cat(cur, [b]), []} == Main.run(q, t, m, Main.Go{cur, Spec.cat(p, [x])}) : Main.St})
  -> {Main.Go{Spec.cat(cur, [b]), []} == Main.run(q, t, m, Main.step.code(Main.lookup(t, Spec.cat(p, [x])), cur, Spec.cat(p, [x]))) : Main.St}:
  match q:
    case Nil{}:
      %la2(t, b, Spec.cat(p, [x]), e, h, lt) : {Main.Go{Spec.cat(cur, [b]), []} == Main.run([], t, m, Main.step.code(_, cur, Spec.cat(p, [x]))) : Main.St}
      {==}
    case y <> r:
      %lookup_miss(t, b, Spec.cat(p, [x]), y, r, h, lt, cat_snoc(p, x, y, r, Spec.nth(t, b), e))
        : {Main.Go{Spec.cat(cur, [b]), []} == Main.run(y <> r, t, m, Main.step.code(_, cur, Spec.cat(p, [x]))) : Main.St}
      ih(cat_snoc(p, x, y, r, Spec.nth(t, b), e), {==})

# one code: scanning the rest q of the code of b, after its first part p
def tok.go(+t: Spec.Lines(), +m: Nat, +b: Nat, +q: Spec.Bytes(), +cur: Spec.Bytes(), +p: Spec.Bytes(),
  +e: {Spec.cat(p, q) == Spec.nth(t, b) : Spec.Bytes()}, +ne: {Spec.is_empty(q) == False{} : Bool},
  +hd: {Spec.head_is_not(Spec.nth(t, b), m) == True{} : Bool},
  +h: {Spec.prefix_free(t) == True{} : Bool}, +lt: {Nat.is_lt(b, Spec.len_lines(t)) == True{} : Bool})
  -> {Main.Go{Spec.cat(cur, [b]), []} == Main.run(q, t, m, Main.Go{cur, p}) : Main.St}:
  match q:
    case Nil{}:
      tf({Main.Go{Spec.cat(cur, [b]), []} == Main.run([], t, m, Main.Go{cur, p}) : Main.St}, ne)
    case x <> r:
      %km(p, x, r, m, Spec.nth(t, b), e, hd)
        : {Main.Go{Spec.cat(cur, [b]), []} == Main.run(r, t, m, Main.step.go(_, t, cur, p, x)) : Main.St}
      tok.next(t, m, b, cur, p, x, r, e, h, lt, e2 => n2 => tok.go(t, m, b, r, cur, Spec.cat(p, [x]), e2, n2, hd, h, lt))

def tok(+t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool}, +b: Nat,
  +bb: {Spec.is_byte(b) == True{} : Bool}, +cur: Spec.Bytes())
  -> {Main.Go{Spec.cat(cur, [b]), []} == Main.run(Spec.nth(t, b), t, m, Main.Go{cur, []}) : Main.St}:
  tok.go(t, m, b, Spec.nth(t, b), cur, [], {==}, cok_ne(d, m, Spec.nth(t, b), ok_code(t, d, m, ok, b, bb)),
    cok_head(d, m, Spec.nth(t, b), ok_code(t, d, m, ok, b, bb)), ok_pf(t, d, m, ok), byte_lt(t, b, ok_len(t, d, m, ok), bb))

# a whole encoding
def enc_run(+t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool}, +v: Spec.Bytes(),
  +vb: {Spec.is_bytes(v) == True{} : Bool}, +cur: Spec.Bytes())
  -> {Main.Go{Spec.cat(cur, v), []} == Main.run(Spec.encode(Spec.Codec{t, d, m}, v), t, m, Main.Go{cur, []}) : Main.St}:
  match v:
    case Nil{}:
      %cat_nil(cur) : {Main.Go{Spec.cat(cur, []), []} == Main.Go{_, []} : Main.St}
      {==}
    case h <> r:
      %run_cat(Spec.nth(t, h), Spec.encode(Spec.Codec{t, d, m}, r), t, m, Main.Go{cur, []}) : {Main.Go{Spec.cat(cur, h <> r), []} == _ : Main.St}
      %tok(t, d, m, ok, h, and_l(Spec.is_byte(h), Spec.is_bytes(r), vb), cur)
        : {Main.Go{Spec.cat(cur, h <> r), []} == Main.run(Spec.encode(Spec.Codec{t, d, m}, r), t, m, _) : Main.St}
      %enc_run(t, d, m, ok, r, and_r(Spec.is_byte(h), Spec.is_bytes(r), vb), Spec.cat(cur, [h])) : {Main.Go{Spec.cat(cur, h <> r), []} == _ : Main.St}
      %cat_assoc(cur, [h], r) : {Main.Go{_, []} == Main.Go{Spec.cat(Spec.cat(cur, [h]), r), []} : Main.St}
      {==}

# decoded lines
# -------------

def raw.go(h: Bool, +c: Spec.Codec, v: Spec.Bytes()) -> Spec.Bytes():
  match h:
    case True{}:
      Spec.cat(Spec.encode(c, v), [Spec.marker(c)])
    case False{}:
      Spec.encode(c, v)

# the line that a decoded line came from
def raw(+c: Spec.Codec, x: Main.Ln) -> Spec.Bytes():
  match x:
    case Main.Ln{v, h}:
      raw.go(h, c, v)

def raws(+c: Spec.Codec, lns: Main.Lns()) -> Spec.Lines():
  match lns:
    case Nil{}:
      []
    case x <> r:
      raw(c, x) <> raws(c, r)

def ln_bytes(x: Main.Ln) -> Bool:
  match x:
    case Main.Ln{v, h}:
      Spec.is_bytes(v)

def lns_bytes(lns: Main.Lns()) -> Bool:
  match lns:
    case Nil{}:
      True{}
    case x <> r:
      Bool.and(ln_bytes(x), lns_bytes(r))

def dl_plain(+t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool}, +v: Spec.Bytes(),
  +vb: {Spec.is_bytes(v) == True{} : Bool})
  -> {Some{Main.Ln{v, False{}}} == Main.decode_line(Spec.Codec{t, d, m}, Spec.encode(Spec.Codec{t, d, m}, v)) : Maybe<&2, Main.Ln>}:
  %enc_run(t, d, m, ok, v, vb, []) : {Some{Main.Ln{v, False{}}} == Main.fin(_) : Maybe<&2, Main.Ln>}
  {==}

def dl_header(+t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool}, +v: Spec.Bytes(),
  +vb: {Spec.is_bytes(v) == True{} : Bool})
  -> {Some{Main.Ln{v, True{}}} == Main.decode_line(Spec.Codec{t, d, m}, Spec.cat(Spec.encode(Spec.Codec{t, d, m}, v), [m])) : Maybe<&2, Main.Ln>}:
  %run_cat(Spec.encode(Spec.Codec{t, d, m}, v), [m], t, m, Main.Go{[], []}) : {Some{Main.Ln{v, True{}}} == Main.fin(_) : Maybe<&2, Main.Ln>}
  %enc_run(t, d, m, ok, v, vb, []) : {Some{Main.Ln{v, True{}}} == Main.fin(Main.run([m], t, m, _)) : Maybe<&2, Main.Ln>}
  %Equal.sym(Bool, Nat.is_eq(m, m), True{}, nat_eq_refl(m)) : {Some{Main.Ln{v, True{}}} == Main.fin(Main.step.go(_, t, v, [], m)) : Maybe<&2, Main.Ln>}
  {==}

def dl_raw.go(h: Bool, +t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool}, +v: Spec.Bytes(),
  +vb: {Spec.is_bytes(v) == True{} : Bool})
  -> {Some{Main.Ln{v, h}} == Main.decode_line(Spec.Codec{t, d, m}, raw.go(h, Spec.Codec{t, d, m}, v)) : Maybe<&2, Main.Ln>}:
  match h:
    case True{}:
      dl_header(t, d, m, ok, v, vb)
    case False{}:
      dl_plain(t, d, m, ok, v, vb)

def dl_raw(+t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool}, +x: Main.Ln,
  +xb: {ln_bytes(x) == True{} : Bool})
  -> {Some{x} == Main.decode_line(Spec.Codec{t, d, m}, raw(Spec.Codec{t, d, m}, x)) : Maybe<&2, Main.Ln>}:
  match x:
    case Main.Ln{v, h}:
      dl_raw.go(h, t, d, m, ok, v, xb)

def dls(+t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool}, +lns: Main.Lns(),
  +lb: {lns_bytes(lns) == True{} : Bool})
  -> {Some{lns} == Main.decode_lines(Spec.Codec{t, d, m}, raws(Spec.Codec{t, d, m}, lns)) : Maybe<&2, Main.Lns()>}:
  match lns:
    case Nil{}:
      {==}
    case x <> r:
      %dl_raw(t, d, m, ok, x, and_l(ln_bytes(x), lns_bytes(r), lb))
        : {Some{x <> r} == Main.cons_ln(_, Main.decode_lines(Spec.Codec{t, d, m}, raws(Spec.Codec{t, d, m}, r))) : Maybe<&2, Main.Lns()>}
      %dls(t, d, m, ok, r, and_r(ln_bytes(x), lns_bytes(r), lb)) : {Some{x <> r} == Main.cons_ln.go(x, _) : Maybe<&2, Main.Lns()>}
      {==}

# Lines: split, and no line holds the delimiter
# ---------------------------------------------

def lacks_all(ls: Spec.Lines(), +d: Nat) -> Bool:
  match ls:
    case Nil{}:
      True{}
    case l <> r:
      Bool.and(Spec.lacks(l, d), lacks_all(r, d))

def sp1(+l: Spec.Bytes(), +rest: Spec.Bytes(), +d: Nat, +cur: Spec.Bytes(), +la: {Spec.lacks(l, d) == True{} : Bool})
  -> {Main.cons_line(Spec.cat(cur, l), Main.split(rest, d, [])) == Main.split(Spec.cat(l, d <> rest), d, cur) : Maybe<&2, Spec.Lines()>}:
  match l:
    case Nil{}:
      %Equal.sym(Bool, Nat.is_eq(d, d), True{}, nat_eq_refl(d))
        : {Main.cons_line(Spec.cat(cur, []), Main.split(rest, d, [])) == Main.split.post(_, cur, Main.split(rest, d, Main.split.acc(_, cur, d))) : Maybe<&2, Spec.Lines()>}
      %cat_nil(cur) : {Main.cons_line(Spec.cat(cur, []), Main.split(rest, d, [])) == Main.cons_line(_, Main.split(rest, d, [])) : Maybe<&2, Spec.Lines()>}
      {==}
    case x <> r:
      %Equal.sym(Bool, Nat.is_eq(x, d), False{}, not_t(Nat.is_eq(x, d), and_l(Bool.not(Nat.is_eq(x, d)), Spec.lacks(r, d), la)))
        : {Main.cons_line(Spec.cat(cur, x <> r), Main.split(rest, d, [])) == Main.split.post(_, cur, Main.split(Spec.cat(r, d <> rest), d, Main.split.acc(_, cur, x))) : Maybe<&2, Spec.Lines()>}
      %sp1(r, rest, d, Spec.cat(cur, [x]), and_r(Bool.not(Nat.is_eq(x, d)), Spec.lacks(r, d), la))
        : {Main.cons_line(Spec.cat(cur, x <> r), Main.split(rest, d, [])) == _ : Maybe<&2, Spec.Lines()>}
      %cat_assoc(cur, [x], r) : {Main.cons_line(_, Main.split(rest, d, [])) == Main.cons_line(Spec.cat(Spec.cat(cur, [x]), r), Main.split(rest, d, [])) : Maybe<&2, Spec.Lines()>}
      {==}

def sp2(+ls: Spec.Lines(), +d: Nat, +la: {lacks_all(ls, d) == True{} : Bool})
  -> {Some{ls} == Main.split(Spec.unparse_lines(d, ls), d, []) : Maybe<&2, Spec.Lines()>}:
  match ls:
    case Nil{}:
      {==}
    case l <> r:
      %sp1(l, Spec.unparse_lines(d, r), d, [], and_l(Spec.lacks(l, d), lacks_all(r, d), la)) : {Some{l <> r} == _ : Maybe<&2, Spec.Lines()>}
      %sp2(r, d, and_r(Spec.lacks(l, d), lacks_all(r, d), la)) : {Some{l <> r} == Main.cons_line(l, _) : Maybe<&2, Spec.Lines()>}
      {==}

def lacks_cat(+a: Spec.Bytes(), +b: Spec.Bytes(), +x: Nat, +la: {Spec.lacks(a, x) == True{} : Bool}, +lb: {Spec.lacks(b, x) == True{} : Bool})
  -> {Spec.lacks(Spec.cat(a, b), x) == True{} : Bool}:
  match a:
    case Nil{}:
      lb
    case h <> r:
      and_i(Bool.not(Nat.is_eq(h, x)), Spec.lacks(Spec.cat(r, b), x), and_l(Bool.not(Nat.is_eq(h, x)), Spec.lacks(r, x), la),
        lacks_cat(r, b, x, and_r(Bool.not(Nat.is_eq(h, x)), Spec.lacks(r, x), la), lb))

def lacks_enc(+t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool}, +v: Spec.Bytes(),
  +vb: {Spec.is_bytes(v) == True{} : Bool}) -> {Spec.lacks(Spec.encode(Spec.Codec{t, d, m}, v), d) == True{} : Bool}:
  match v:
    case Nil{}:
      {==}
    case h <> r:
      lacks_cat(Spec.nth(t, h), Spec.encode(Spec.Codec{t, d, m}, r), d,
        cok_lacks(d, m, Spec.nth(t, h), ok_code(t, d, m, ok, h, and_l(Spec.is_byte(h), Spec.is_bytes(r), vb))),
        lacks_enc(t, d, m, ok, r, and_r(Spec.is_byte(h), Spec.is_bytes(r), vb)))

def md_ne(+t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool}) -> {Nat.is_eq(m, d) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(m, d), Nat.is_eq(d, m), False{}, nat_eq_sym(m, d), not_t(Nat.is_eq(d, m), ok_ne(t, d, m, ok)))

def lacks_raw.go(h: Bool, +t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool}, +v: Spec.Bytes(),
  +vb: {Spec.is_bytes(v) == True{} : Bool}) -> {Spec.lacks(raw.go(h, Spec.Codec{t, d, m}, v), d) == True{} : Bool}:
  match h:
    case True{}:
      lacks_cat(Spec.encode(Spec.Codec{t, d, m}, v), [m], d, lacks_enc(t, d, m, ok, v, vb),
        and_i(Bool.not(Nat.is_eq(m, d)), True{}, not_f(Nat.is_eq(m, d), md_ne(t, d, m, ok)), {==}))
    case False{}:
      lacks_enc(t, d, m, ok, v, vb)

def lacks_raws.cons(+t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool}, +x: Main.Ln, +r: Main.Lns(),
  +xb: {ln_bytes(x) == True{} : Bool}, +ih: {lacks_all(raws(Spec.Codec{t, d, m}, r), d) == True{} : Bool})
  -> {lacks_all(raws(Spec.Codec{t, d, m}, x <> r), d) == True{} : Bool}:
  match x:
    case Main.Ln{v, h}:
      and_i(Spec.lacks(raw.go(h, Spec.Codec{t, d, m}, v), d), lacks_all(raws(Spec.Codec{t, d, m}, r), d),
        lacks_raw.go(h, t, d, m, ok, v, xb), ih)

def lacks_raws(+t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool}, +lns: Main.Lns(),
  +lb: {lns_bytes(lns) == True{} : Bool}) -> {lacks_all(raws(Spec.Codec{t, d, m}, lns), d) == True{} : Bool}:
  match lns:
    case Nil{}:
      {==}
    case x <> r:
      lacks_raws.cons(t, d, m, ok, x, r, and_l(ln_bytes(x), lns_bytes(r), lb), lacks_raws(t, d, m, ok, r, and_r(ln_bytes(x), lns_bytes(r), lb)))

# Records (T1, T2)
# ----------------

def name_lns(rs: Spec.Lines()) -> Main.Lns():
  match rs:
    case Nil{}:
      []
    case v <> r:
      Main.Ln{v, False{}} <> name_lns(r)

def ra_names(+c: Spec.Codec, +rs: Spec.Lines()) -> {raws(c, name_lns(rs)) == Spec.encode_all(c, rs) : Spec.Lines()}:
  match rs:
    case Nil{}:
      {==}
    case v <> r:
      %ra_names(c, r) : {Spec.encode(c, v) <> raws(c, name_lns(r)) == Spec.encode(c, v) <> _ : Spec.Lines()}
      {==}

def nb(+rs: Spec.Lines(), +rb: {Spec.all_bytes(rs) == True{} : Bool}) -> {lns_bytes(name_lns(rs)) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case v <> r:
      and_i(Spec.is_bytes(v), lns_bytes(name_lns(r)), and_l(Spec.is_bytes(v), Spec.all_bytes(r), rb),
        nb(r, and_r(Spec.is_bytes(v), Spec.all_bytes(r), rb)))

def plain_names(+rs: Spec.Lines()) -> {Some{rs} == Main.plain(name_lns(rs)) : Maybe<&2, Spec.Lines()>}:
  match rs:
    case Nil{}:
      {==}
    case v <> r:
      %plain_names(r) : {Some{v <> r} == Main.cons_line(v, _) : Maybe<&2, Spec.Lines()>}
      {==}

def rt_rec(+t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool}, +rs: Spec.Lines(),
  +rb: {Spec.all_bytes(rs) == True{} : Bool})
  -> {Some{rs} == Main.decode_records(Spec.Codec{t, d, m}, Spec.unparse_records(Spec.Codec{t, d, m}, rs)) : Maybe<&2, Spec.Lines()>}:
  %ra_names(Spec.Codec{t, d, m}, rs)
    : {Some{rs} == Main.rec.check(Spec.Codec{t, d, m}, Spec.unparse_records(Spec.Codec{t, d, m}, rs),
         Main.rec.lines(Spec.Codec{t, d, m}, Main.split(Spec.unparse_lines(d, _), d, []))) : Maybe<&2, Spec.Lines()>}
  %sp2(raws(Spec.Codec{t, d, m}, name_lns(rs)), d, lacks_raws(t, d, m, ok, name_lns(rs), nb(rs, rb)))
    : {Some{rs} == Main.rec.check(Spec.Codec{t, d, m}, Spec.unparse_records(Spec.Codec{t, d, m}, rs),
         Main.rec.lines(Spec.Codec{t, d, m}, _)) : Maybe<&2, Spec.Lines()>}
  %dls(t, d, m, ok, name_lns(rs), nb(rs, rb))
    : {Some{rs} == Main.rec.check(Spec.Codec{t, d, m}, Spec.unparse_records(Spec.Codec{t, d, m}, rs), Main.rec.lns(_)) : Maybe<&2, Spec.Lines()>}
  %plain_names(rs)
    : {Some{rs} == Main.rec.check(Spec.Codec{t, d, m}, Spec.unparse_records(Spec.Codec{t, d, m}, rs), _) : Maybe<&2, Spec.Lines()>}
  %Equal.sym(Bool, Bool.and(Spec.all_bytes(rs), Main.eq_bytes(Spec.unparse_records(Spec.Codec{t, d, m}, rs), Spec.unparse_records(Spec.Codec{t, d, m}, rs))), True{},
      and_i(Spec.all_bytes(rs), Main.eq_bytes(Spec.unparse_records(Spec.Codec{t, d, m}, rs), Spec.unparse_records(Spec.Codec{t, d, m}, rs)),
        rb, eq_bytes_refl(Spec.unparse_records(Spec.Codec{t, d, m}, rs))))
    : {Some{rs} == Main.rec.guard(_, rs) : Maybe<&2, Spec.Lines()>}
  {==}

def Laws.records_round_trip(c, ok, rs, rb):
  match c:
    case Spec.Codec{t, d, m}:
      Equal.sym(Maybe<&2, Spec.Lines()>, Some{rs}, Main.decode_records(Spec.Codec{t, d, m}, Spec.unparse_records(Spec.Codec{t, d, m}, rs)),
        rt_rec(t, d, m, ok, rs, rb))

def guard_rec(k: Bool, +c: Spec.Codec, +s: Spec.Bytes(), +rs0: Spec.Lines(), +rs: Spec.Lines(),
  +ek: {Bool.and(Spec.all_bytes(rs0), Main.eq_bytes(Spec.unparse_records(c, rs0), s)) == k : Bool},
  +e: {Main.rec.guard(k, rs0) == Some{rs} : Maybe<&2, Spec.Lines()>})
  -> {(Spec.all_bytes(rs), Spec.unparse_records(c, rs)) == (True{}, s) : Bool & Spec.Bytes()}:
  match k:
    case True{}:
      %some_inj(Spec.Lines(), rs0, rs, e) : {(Spec.all_bytes(_), Spec.unparse_records(c, _)) == (True{}, s) : Bool & Spec.Bytes()}
      %and_l(Spec.all_bytes(rs0), Main.eq_bytes(Spec.unparse_records(c, rs0), s), ek)
        : {(Spec.all_bytes(rs0), Spec.unparse_records(c, rs0)) == (_, s) : Bool & Spec.Bytes()}
      %eq_bytes_sound(Spec.unparse_records(c, rs0), s, and_r(Spec.all_bytes(rs0), Main.eq_bytes(Spec.unparse_records(c, rs0), s), ek))
        : {(Spec.all_bytes(rs0), Spec.unparse_records(c, rs0)) == (Spec.all_bytes(rs0), _) : Bool & Spec.Bytes()}
      {==}
    case False{}:
      none_some(Spec.Lines(), {(Spec.all_bytes(rs), Spec.unparse_records(c, rs)) == (True{}, s) : Bool & Spec.Bytes()}, rs, e)

def check_rec(+c: Spec.Codec, +s: Spec.Bytes(), +r: Maybe<&2, Spec.Lines()>, +rs: Spec.Lines(),
  +e: {Main.rec.check(c, s, r) == Some{rs} : Maybe<&2, Spec.Lines()>})
  -> {(Spec.all_bytes(rs), Spec.unparse_records(c, rs)) == (True{}, s) : Bool & Spec.Bytes()}:
  match r:
    case None{}:
      none_some(Spec.Lines(), {(Spec.all_bytes(rs), Spec.unparse_records(c, rs)) == (True{}, s) : Bool & Spec.Bytes()}, rs, e)
    case Some{rs0}:
      guard_rec(Bool.and(Spec.all_bytes(rs0), Main.eq_bytes(Spec.unparse_records(c, rs0), s)), c, s, rs0, rs, {==}, e)

def Laws.records_strict(c, ok, s, rs, e):
  check_rec(c, s, Main.decode0_records(c, s), rs, e)

def move_rec(+c: Spec.Codec, +s: Spec.Bytes(), +rs: Spec.Lines(), u: {Spec.unparse_records(c, rs) == s : Spec.Bytes()},
  rt: {Main.decode_records(c, Spec.unparse_records(c, rs)) == Some{rs} : Maybe<&2, Spec.Lines()>})
  -> {Main.decode_records(c, s) == Some{rs} : Maybe<&2, Spec.Lines()>}:
  %u : {Main.decode_records(c, _) == Some{rs} : Maybe<&2, Spec.Lines()>}
  rt

def Laws.records_none(c, ok, s, e, rs, rb):
  u => none_some(Spec.Lines(), Empty, rs,
    Equal.trans(Maybe<&2, Spec.Lines()>, None{}, Main.decode_records(c, s), Some{rs},
      Equal.sym(Maybe<&2, Spec.Lines()>, Main.decode_records(c, s), None{}, e),
      move_rec(c, s, rs, u, Laws.records_round_trip(c, ok, rs, rb))))

def Laws.records_injective(c, ok, x, xb, y, yb, e):
  some_inj(Spec.Lines(), x, y,
    Equal.trans(Maybe<&2, Spec.Lines()>, Some{x}, Main.decode_records(c, Spec.unparse_records(c, y)), Some{y},
      Equal.sym(Maybe<&2, Spec.Lines()>, Main.decode_records(c, Spec.unparse_records(c, y)), Some{x},
        move_rec(c, Spec.unparse_records(c, y), x, e, Laws.records_round_trip(c, ok, x, xb))),
      Laws.records_round_trip(c, ok, y, yb)))

# T1
def count_zero(+s: Spec.Bytes(), +x: Nat, +la: {Spec.lacks(s, x) == True{} : Bool}) -> {0n == Spec.count_byte(s, x) : Nat}:
  match s:
    case Nil{}:
      {==}
    case h <> r:
      %Equal.sym(Bool, Nat.is_eq(h, x), False{}, not_t(Nat.is_eq(h, x), and_l(Bool.not(Nat.is_eq(h, x)), Spec.lacks(r, x), la)))
        : {0n == Spec.bump(_, Spec.count_byte(r, x)) : Nat}
      count_zero(r, x, and_r(Bool.not(Nat.is_eq(h, x)), Spec.lacks(r, x), la))

def rc.step(+t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool}, +v: Spec.Bytes(),
  +vb: {Spec.is_bytes(v) == True{} : Bool}, +u: Spec.Bytes(), +n: Nat, +ih: {Spec.count_byte(u, d) == n : Nat})
  -> {Nat.add(Spec.count_byte(Spec.encode(Spec.Codec{t, d, m}, v), d), Spec.count_byte(d <> u, d)) == 1n+n : Nat}:
  %count_zero(Spec.encode(Spec.Codec{t, d, m}, v), d, lacks_enc(t, d, m, ok, v, vb)) : {Nat.add(_, Spec.count_byte(d <> u, d)) == 1n+n : Nat}
  %Equal.sym(Bool, Nat.is_eq(d, d), True{}, nat_eq_refl(d)) : {Spec.bump(_, Spec.count_byte(u, d)) == 1n+n : Nat}
  %ih : {1n+Spec.count_byte(u, d) == 1n+_ : Nat}
  {==}

def rc(+t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool}, +rs: Spec.Lines(),
  +rb: {Spec.all_bytes(rs) == True{} : Bool})
  -> {Spec.count_byte(Spec.unparse_lines(d, Spec.encode_all(Spec.Codec{t, d, m}, rs)), d) == Spec.len_lines(rs) : Nat}:
  match rs:
    case Nil{}:
      {==}
    case v <> r:
      Equal.trans(Nat, Spec.count_byte(Spec.cat(Spec.encode(Spec.Codec{t, d, m}, v), d <> Spec.unparse_lines(d, Spec.encode_all(Spec.Codec{t, d, m}, r))), d),
        Nat.add(Spec.count_byte(Spec.encode(Spec.Codec{t, d, m}, v), d), Spec.count_byte(d <> Spec.unparse_lines(d, Spec.encode_all(Spec.Codec{t, d, m}, r)), d)),
        1n+Spec.len_lines(r),
        Laws.count_concat(Spec.encode(Spec.Codec{t, d, m}, v), d <> Spec.unparse_lines(d, Spec.encode_all(Spec.Codec{t, d, m}, r)), d),
        rc.step(t, d, m, ok, v, and_l(Spec.is_bytes(v), Spec.all_bytes(r), rb), Spec.unparse_lines(d, Spec.encode_all(Spec.Codec{t, d, m}, r)),
          Spec.len_lines(r), rc(t, d, m, ok, r, and_r(Spec.is_bytes(v), Spec.all_bytes(r), rb))))

def Laws.record_count(c, ok, rs, rb):
  match c:
    case Spec.Codec{t, d, m}:
      rc(t, d, m, ok, rs, rb)

# Documents (T3)
# --------------

def cat_lns(a: Main.Lns(), b: Main.Lns()) -> Main.Lns():
  match a:
    case Nil{}:
      b
    case x <> r:
      x <> cat_lns(r, b)

def hdr_lns(h: Maybe<&2, List<&2, Nat>>) -> Main.Lns():
  match h:
    case None{}:
      []
    case Some{v}:
      [Main.Ln{v, True{}}]

def group_lns(g: Spec.Group) -> Main.Lns():
  match g:
    case Spec.Group{h, ns}:
      cat_lns(hdr_lns(h), name_lns(ns))

# the groups after the first, each after its separating empty line
def sep_part(t: Spec.Doc()) -> Main.Lns():
  match t:
    case Nil{}:
      []
    case g <> r:
      Main.Ln{[], False{}} <> cat_lns(group_lns(g), sep_part(r))

# the decoded lines of a document
def doc_lns(x: Spec.Doc()) -> Main.Lns():
  match x:
    case Nil{}:
      []
    case g <> t:
      cat_lns(group_lns(g), sep_part(t))

# its lines are bytes
def lb_cat(+a: Main.Lns(), +b: Main.Lns(), +ha: {lns_bytes(a) == True{} : Bool}, +hb: {lns_bytes(b) == True{} : Bool})
  -> {lns_bytes(cat_lns(a, b)) == True{} : Bool}:
  match a:
    case Nil{}:
      hb
    case x <> r:
      and_i(ln_bytes(x), lns_bytes(cat_lns(r, b)), and_l(ln_bytes(x), lns_bytes(r), ha),
        lb_cat(r, b, and_r(ln_bytes(x), lns_bytes(r), ha), hb))

def hb_lns(+h: Maybe<&2, List<&2, Nat>>, +hb: {Spec.header_bytes(h) == True{} : Bool}) -> {lns_bytes(hdr_lns(h)) == True{} : Bool}:
  match h:
    case None{}:
      {==}
    case Some{v}:
      and_i(Spec.is_bytes(v), True{}, hb, {==})

def gb_lns(+g: Spec.Group, +gb: {Spec.group_bytes(g) == True{} : Bool}) -> {lns_bytes(group_lns(g)) == True{} : Bool}:
  match g:
    case Spec.Group{h, ns}:
      lb_cat(hdr_lns(h), name_lns(ns), hb_lns(h, and_l(Spec.header_bytes(h), Spec.all_bytes(ns), gb)),
        nb(ns, and_r(Spec.header_bytes(h), Spec.all_bytes(ns), gb)))

def sb_lns(+t: Spec.Doc(), +tb: {Spec.doc_bytes(t) == True{} : Bool}) -> {lns_bytes(sep_part(t)) == True{} : Bool}:
  match t:
    case Nil{}:
      {==}
    case g <> r:
      lb_cat(group_lns(g), sep_part(r), gb_lns(g, and_l(Spec.group_bytes(g), Spec.doc_bytes(r), tb)),
        sb_lns(r, and_r(Spec.group_bytes(g), Spec.doc_bytes(r), tb)))

def db_lns(+x: Spec.Doc(), +xb: {Spec.doc_bytes(x) == True{} : Bool}) -> {lns_bytes(doc_lns(x)) == True{} : Bool}:
  match x:
    case Nil{}:
      {==}
    case g <> t:
      lb_cat(group_lns(g), sep_part(t), gb_lns(g, and_l(Spec.group_bytes(g), Spec.doc_bytes(t), xb)),
        sb_lns(t, and_r(Spec.group_bytes(g), Spec.doc_bytes(t), xb)))

# its lines print as the document's lines (join_groups)
def raws_cat(+c: Spec.Codec, +a: Main.Lns(), +b: Main.Lns())
  -> {Spec.cat_lines(raws(c, a), raws(c, b)) == raws(c, cat_lns(a, b)) : Spec.Lines()}:
  match a:
    case Nil{}:
      {==}
    case x <> r:
      %raws_cat(c, r, b) : {raw(c, x) <> Spec.cat_lines(raws(c, r), raws(c, b)) == raw(c, x) <> _ : Spec.Lines()}
      {==}

def rh(+c: Spec.Codec, +h: Maybe<&2, List<&2, Nat>>) -> {Spec.header_lines(c, h) == raws(c, hdr_lns(h)) : Spec.Lines()}:
  match h:
    case None{}:
      {==}
    case Some{v}:
      {==}

def rg(+c: Spec.Codec, +g: Spec.Group) -> {Spec.group_lines(c, g) == raws(c, group_lns(g)) : Spec.Lines()}:
  match g:
    case Spec.Group{h, ns}:
      %raws_cat(c, hdr_lns(h), name_lns(ns)) : {Spec.group_lines(c, Spec.Group{h, ns}) == _ : Spec.Lines()}
      %rh(c, h) : {Spec.group_lines(c, Spec.Group{h, ns}) == Spec.cat_lines(_, raws(c, name_lns(ns))) : Spec.Lines()}
      %ra_names(c, ns) : {Spec.cat_lines(Spec.header_lines(c, h), _) == Spec.cat_lines(Spec.header_lines(c, h), raws(c, name_lns(ns))) : Spec.Lines()}
      {==}

def jt(+c: Spec.Codec, +t: Spec.Doc(), +a: Spec.Lines())
  -> {Spec.cat_lines(a, raws(c, sep_part(t))) == Spec.join_tail(Spec.groups_lines(c, t), a) : Spec.Lines()}:
  match t:
    case Nil{}:
      cat_lines_nil(a)
    case g <> r:
      %raws_cat(c, group_lns(g), sep_part(r))
        : {Spec.cat_lines(a, Nil{} <> _) == Spec.cat_lines(a, Nil{} <> Spec.join_tail(Spec.groups_lines(c, r), Spec.group_lines(c, g))) : Spec.Lines()}
      %rg(c, g)
        : {Spec.cat_lines(a, Nil{} <> Spec.cat_lines(_, raws(c, sep_part(r)))) == Spec.cat_lines(a, Nil{} <> Spec.join_tail(Spec.groups_lines(c, r), Spec.group_lines(c, g))) : Spec.Lines()}
      %jt(c, r, Spec.group_lines(c, g))
        : {Spec.cat_lines(a, Nil{} <> Spec.cat_lines(Spec.group_lines(c, g), raws(c, sep_part(r)))) == Spec.cat_lines(a, Nil{} <> _) : Spec.Lines()}
      {==}

def jg(+c: Spec.Codec, +x: Spec.Doc()) -> {raws(c, doc_lns(x)) == Spec.join_groups(Spec.groups_lines(c, x)) : Spec.Lines()}:
  match x:
    case Nil{}:
      {==}
    case g <> t:
      %raws_cat(c, group_lns(g), sep_part(t)) : {_ == Spec.join_tail(Spec.groups_lines(c, t), Spec.group_lines(c, g)) : Spec.Lines()}
      %rg(c, g) : {Spec.cat_lines(_, raws(c, sep_part(t))) == Spec.join_tail(Spec.groups_lines(c, t), Spec.group_lines(c, g)) : Spec.Lines()}
      jt(c, t, Spec.group_lines(c, g))

# the line parser gives the document back
def p1(+ns: Spec.Lines(), +tail: Main.Lns(), +gs: Spec.Doc(), +nk: {Spec.names_ok(ns) == True{} : Bool},
  +ht: {Some{Main.NsDoc{[], gs}} == Main.pg(tail, False{}) : Maybe<&2, Main.NsDoc>})
  -> {Some{Main.NsDoc{ns, gs}} == Main.pg(cat_lns(name_lns(ns), tail), False{}) : Maybe<&2, Main.NsDoc>}:
  match ns:
    case Nil{}:
      ht
    case v <> r:
      %Equal.sym(Bool, Spec.is_empty(v), False{}, not_t(Spec.is_empty(v), and_l(Bool.not(Spec.is_empty(v)), Spec.names_ok(r), nk)))
        : {Some{Main.NsDoc{v <> r, gs}} == Main.pg.in.go(_, v, Main.pg(cat_lns(name_lns(r), tail), _)) : Maybe<&2, Main.NsDoc>}
      %p1(r, tail, gs, and_r(Bool.not(Spec.is_empty(v)), Spec.names_ok(r), nk), ht)
        : {Some{Main.NsDoc{v <> r, gs}} == Main.add_name(v, _) : Maybe<&2, Main.NsDoc>}
      {==}

def p2.grp(+hd: Maybe<&2, List<&2, Nat>>, +ns: Spec.Lines(), +r: Spec.Doc(),
  +w: {Spec.wf_rest(Spec.Group{hd, ns} <> r) == True{} : Bool},
  +ih: {Some{Main.NsDoc{[], r}} == Main.pg(sep_part(r), False{}) : Maybe<&2, Main.NsDoc>})
  -> {Some{Main.NsDoc{[], Spec.Group{hd, ns} <> r}} == Main.pg(sep_part(Spec.Group{hd, ns} <> r), False{}) : Maybe<&2, Main.NsDoc>}:
  match hd:
    case None{}:
      ft({Some{Main.NsDoc{[], Spec.Group{None{}, ns} <> r}} == Main.pg(sep_part(Spec.Group{None{}, ns} <> r), False{}) : Maybe<&2, Main.NsDoc>}, w)
    case Some{hv}:
      %p1(ns, sep_part(r), r, and_r(True{}, Spec.names_ok(ns), and_l(Bool.and(True{}, Spec.names_ok(ns)), Spec.wf_rest(r), w)), ih)
        : {Some{Main.NsDoc{[], Spec.Group{Some{hv}, ns} <> r}} == Main.add_group(Some{hv}, _) : Maybe<&2, Main.NsDoc>}
      {==}

def p2.cons(+g: Spec.Group, +r: Spec.Doc(), +w: {Spec.wf_rest(g <> r) == True{} : Bool},
  +ih: {Some{Main.NsDoc{[], r}} == Main.pg(sep_part(r), False{}) : Maybe<&2, Main.NsDoc>})
  -> {Some{Main.NsDoc{[], g <> r}} == Main.pg(sep_part(g <> r), False{}) : Maybe<&2, Main.NsDoc>}:
  match g:
    case Spec.Group{hd, ns}:
      p2.grp(hd, ns, r, w, ih)

def p2(+t: Spec.Doc(), +w: {Spec.wf_rest(t) == True{} : Bool})
  -> {Some{Main.NsDoc{[], t}} == Main.pg(sep_part(t), False{}) : Maybe<&2, Main.NsDoc>}:
  match t:
    case Nil{}:
      {==}
    case g <> r:
      p2.cons(g, r, w, p2(r, and_r(Bool.and(Spec.has_header(g), Spec.names_ok(Spec.names(g))), Spec.wf_rest(r), w)))

def start_plain(+ns: Spec.Lines(), +t: Spec.Doc(), +w: {Spec.wf_document(Spec.Group{None{}, ns} <> t) == True{} : Bool})
  -> {Some{Spec.Group{None{}, ns} <> t} == Main.start(doc_lns(Spec.Group{None{}, ns} <> t)) : Maybe<&2, Spec.Doc()>}:
  match ns:
    case Nil{}:
      ft({Some{Spec.Group{None{}, []} <> t} == Main.start(doc_lns(Spec.Group{None{}, []} <> t)) : Maybe<&2, Spec.Doc()>}, w)
    case v <> r:
      %Equal.sym(Bool, Spec.is_empty(v), False{}, not_t(Spec.is_empty(v), and_l(Bool.not(Spec.is_empty(v)), Spec.names_ok(r),
          and_l(Bool.and(Bool.not(Spec.is_empty(v)), Spec.names_ok(r)), True{},
            and_l(Bool.and(Bool.and(Bool.not(Spec.is_empty(v)), Spec.names_ok(r)), True{}), Spec.wf_rest(t), w)))))
        : {Some{Spec.Group{None{}, v <> r} <> t} == Main.start.go(_, v, Main.pg(cat_lns(name_lns(r), sep_part(t)), False{})) : Maybe<&2, Spec.Doc()>}
      %p1(r, sep_part(t), t,
          and_r(Bool.not(Spec.is_empty(v)), Spec.names_ok(r),
            and_l(Bool.and(Bool.not(Spec.is_empty(v)), Spec.names_ok(r)), True{},
              and_l(Bool.and(Bool.and(Bool.not(Spec.is_empty(v)), Spec.names_ok(r)), True{}), Spec.wf_rest(t), w))),
          p2(t, and_r(Bool.and(Bool.and(Bool.not(Spec.is_empty(v)), Spec.names_ok(r)), True{}), Spec.wf_rest(t), w)))
        : {Some{Spec.Group{None{}, v <> r} <> t} == Main.first(None{}, [v], _) : Maybe<&2, Spec.Doc()>}
      {==}

def start_grp(+hd: Maybe<&2, List<&2, Nat>>, +ns: Spec.Lines(), +t: Spec.Doc(),
  +w: {Spec.wf_document(Spec.Group{hd, ns} <> t) == True{} : Bool})
  -> {Some{Spec.Group{hd, ns} <> t} == Main.start(doc_lns(Spec.Group{hd, ns} <> t)) : Maybe<&2, Spec.Doc()>}:
  match hd:
    case None{}:
      start_plain(ns, t, w)
    case Some{hv}:
      %p1(ns, sep_part(t), t, and_l(Spec.names_ok(ns), True{}, and_l(Bool.and(Spec.names_ok(ns), True{}), Spec.wf_rest(t), w)),
          p2(t, and_r(Bool.and(Spec.names_ok(ns), True{}), Spec.wf_rest(t), w)))
        : {Some{Spec.Group{Some{hv}, ns} <> t} == Main.first(Some{hv}, [], _) : Maybe<&2, Spec.Doc()>}
      {==}

def start_cons(+g: Spec.Group, +t: Spec.Doc(), +w: {Spec.wf_document(g <> t) == True{} : Bool})
  -> {Some{g <> t} == Main.start(doc_lns(g <> t)) : Maybe<&2, Spec.Doc()>}:
  match g:
    case Spec.Group{hd, ns}:
      start_grp(hd, ns, t, w)

def start_doc(+x: Spec.Doc(), +w: {Spec.wf_document(x) == True{} : Bool}) -> {Some{x} == Main.start(doc_lns(x)) : Maybe<&2, Spec.Doc()>}:
  match x:
    case Nil{}:
      {==}
    case g <> t:
      start_cons(g, t, w)

# T3 (a)
def rt_doc(+t: Spec.Lines(), +d: Nat, +m: Nat, +ok: {Spec.codec_ok.go(t, d, m) == True{} : Bool}, +x: Spec.Doc(),
  +xb: {Spec.doc_bytes(x) == True{} : Bool}, +xw: {Spec.wf_document(x) == True{} : Bool})
  -> {Some{x} == Main.decode_document(Spec.Codec{t, d, m}, Spec.unparse_document(Spec.Codec{t, d, m}, x)) : Maybe<&2, Spec.Doc()>}:
  %jg(Spec.Codec{t, d, m}, x)
    : {Some{x} == Main.doc.check(Spec.Codec{t, d, m}, Spec.unparse_document(Spec.Codec{t, d, m}, x),
         Main.doc.lines(Spec.Codec{t, d, m}, Main.split(Spec.unparse_lines(d, _), d, []))) : Maybe<&2, Spec.Doc()>}
  %sp2(raws(Spec.Codec{t, d, m}, doc_lns(x)), d, lacks_raws(t, d, m, ok, doc_lns(x), db_lns(x, xb)))
    : {Some{x} == Main.doc.check(Spec.Codec{t, d, m}, Spec.unparse_document(Spec.Codec{t, d, m}, x),
         Main.doc.lines(Spec.Codec{t, d, m}, _)) : Maybe<&2, Spec.Doc()>}
  %dls(t, d, m, ok, doc_lns(x), db_lns(x, xb))
    : {Some{x} == Main.doc.check(Spec.Codec{t, d, m}, Spec.unparse_document(Spec.Codec{t, d, m}, x), Main.doc.lns(_)) : Maybe<&2, Spec.Doc()>}
  %start_doc(x, xw)
    : {Some{x} == Main.doc.check(Spec.Codec{t, d, m}, Spec.unparse_document(Spec.Codec{t, d, m}, x), _) : Maybe<&2, Spec.Doc()>}
  %Equal.sym(Bool,
      Bool.and(Bool.and(Spec.doc_bytes(x), Spec.wf_document(x)),
        Main.eq_bytes(Spec.unparse_document(Spec.Codec{t, d, m}, x), Spec.unparse_document(Spec.Codec{t, d, m}, x))),
      True{},
      and_i(Bool.and(Spec.doc_bytes(x), Spec.wf_document(x)),
        Main.eq_bytes(Spec.unparse_document(Spec.Codec{t, d, m}, x), Spec.unparse_document(Spec.Codec{t, d, m}, x)),
        and_i(Spec.doc_bytes(x), Spec.wf_document(x), xb, xw), eq_bytes_refl(Spec.unparse_document(Spec.Codec{t, d, m}, x))))
    : {Some{x} == Main.doc.guard(_, x) : Maybe<&2, Spec.Doc()>}
  {==}

def Laws.document_round_trip(c, ok, x, xb, xw):
  match c:
    case Spec.Codec{t, d, m}:
      Equal.sym(Maybe<&2, Spec.Doc()>, Some{x}, Main.decode_document(Spec.Codec{t, d, m}, Spec.unparse_document(Spec.Codec{t, d, m}, x)),
        rt_doc(t, d, m, ok, x, xb, xw))

# T3 (b), (c), (d)
def guard_doc(k: Bool, +c: Spec.Codec, +s: Spec.Bytes(), +x0: Spec.Doc(), +x: Spec.Doc(),
  +ek: {Bool.and(Bool.and(Spec.doc_bytes(x0), Spec.wf_document(x0)), Main.eq_bytes(Spec.unparse_document(c, x0), s)) == k : Bool},
  +e: {Main.doc.guard(k, x0) == Some{x} : Maybe<&2, Spec.Doc()>})
  -> {(Spec.doc_bytes(x), Spec.wf_document(x), Spec.unparse_document(c, x)) == (True{}, True{}, s) : Bool & Bool & Spec.Bytes()}:
  match k:
    case True{}:
      %some_inj(Spec.Doc(), x0, x, e)
        : {(Spec.doc_bytes(_), Spec.wf_document(_), Spec.unparse_document(c, _)) == (True{}, True{}, s) : Bool & Bool & Spec.Bytes()}
      %and_l(Spec.doc_bytes(x0), Spec.wf_document(x0),
          and_l(Bool.and(Spec.doc_bytes(x0), Spec.wf_document(x0)), Main.eq_bytes(Spec.unparse_document(c, x0), s), ek))
        : {(Spec.doc_bytes(x0), Spec.wf_document(x0), Spec.unparse_document(c, x0)) == (_, True{}, s) : Bool & Bool & Spec.Bytes()}
      %and_r(Spec.doc_bytes(x0), Spec.wf_document(x0),
          and_l(Bool.and(Spec.doc_bytes(x0), Spec.wf_document(x0)), Main.eq_bytes(Spec.unparse_document(c, x0), s), ek))
        : {(Spec.doc_bytes(x0), Spec.wf_document(x0), Spec.unparse_document(c, x0)) == (Spec.doc_bytes(x0), _, s) : Bool & Bool & Spec.Bytes()}
      %eq_bytes_sound(Spec.unparse_document(c, x0), s,
          and_r(Bool.and(Spec.doc_bytes(x0), Spec.wf_document(x0)), Main.eq_bytes(Spec.unparse_document(c, x0), s), ek))
        : {(Spec.doc_bytes(x0), Spec.wf_document(x0), Spec.unparse_document(c, x0)) == (Spec.doc_bytes(x0), Spec.wf_document(x0), _) : Bool & Bool & Spec.Bytes()}
      {==}
    case False{}:
      none_some(Spec.Doc(), {(Spec.doc_bytes(x), Spec.wf_document(x), Spec.unparse_document(c, x)) == (True{}, True{}, s) : Bool & Bool & Spec.Bytes()}, x, e)

def check_doc(+c: Spec.Codec, +s: Spec.Bytes(), +r: Maybe<&2, Spec.Doc()>, +x: Spec.Doc(),
  +e: {Main.doc.check(c, s, r) == Some{x} : Maybe<&2, Spec.Doc()>})
  -> {(Spec.doc_bytes(x), Spec.wf_document(x), Spec.unparse_document(c, x)) == (True{}, True{}, s) : Bool & Bool & Spec.Bytes()}:
  match r:
    case None{}:
      none_some(Spec.Doc(), {(Spec.doc_bytes(x), Spec.wf_document(x), Spec.unparse_document(c, x)) == (True{}, True{}, s) : Bool & Bool & Spec.Bytes()}, x, e)
    case Some{x0}:
      guard_doc(Bool.and(Bool.and(Spec.doc_bytes(x0), Spec.wf_document(x0)), Main.eq_bytes(Spec.unparse_document(c, x0), s)), c, s, x0, x, {==}, e)

def Laws.document_strict(c, ok, s, x, e):
  check_doc(c, s, Main.decode0_document(c, s), x, e)

def move_doc(+c: Spec.Codec, +s: Spec.Bytes(), +x: Spec.Doc(), u: {Spec.unparse_document(c, x) == s : Spec.Bytes()},
  rt: {Main.decode_document(c, Spec.unparse_document(c, x)) == Some{x} : Maybe<&2, Spec.Doc()>})
  -> {Main.decode_document(c, s) == Some{x} : Maybe<&2, Spec.Doc()>}:
  %u : {Main.decode_document(c, _) == Some{x} : Maybe<&2, Spec.Doc()>}
  rt

def Laws.document_none(c, ok, s, e, x, xb, xw):
  u => none_some(Spec.Doc(), Empty, x,
    Equal.trans(Maybe<&2, Spec.Doc()>, None{}, Main.decode_document(c, s), Some{x},
      Equal.sym(Maybe<&2, Spec.Doc()>, Main.decode_document(c, s), None{}, e),
      move_doc(c, s, x, u, Laws.document_round_trip(c, ok, x, xb, xw))))

def Laws.document_injective(c, ok, x, xb, xw, y, yb, yw, e):
  some_inj(Spec.Doc(), x, y,
    Equal.trans(Maybe<&2, Spec.Doc()>, Some{x}, Main.decode_document(c, Spec.unparse_document(c, y)), Some{y},
      Equal.sym(Maybe<&2, Spec.Doc()>, Main.decode_document(c, Spec.unparse_document(c, y)), Some{x},
        move_doc(c, Spec.unparse_document(c, y), x, e, Laws.document_round_trip(c, ok, x, xb, xw))),
      Laws.document_round_trip(c, ok, y, yb, yw)))
