# lib-bend-security-property: the laws. The human states them (frozen,
# D13); PROOF.bend must prove them. Intent:
# intents/lib-bend-security-property.md (yardstick: lib-security-property).
#
# For every codec with codec_ok (C0-C4):
#   - records: the delimiter count equals the record count (T1), and a
#     strict decoder inverts the encoding exactly (T2);
#   - grouped documents: parse(unparse(x)) = x for every well-formed x
#     (Hermerschmidt et al., IEEE SPW 2015), a strict decoder, and
#     injectivity (T3);
#   - counting in chunks (T4).
# A hypothesis is an equality `{P == True{} : Bool}` on a Bool predicate of
# SPEC.bend, so a proof may use it more than once.

import Base
import ./main.bend as Main
import ./SPEC.bend as Spec

# Readings: what codec_ok's recursion means (R1, R2)
# --------------------------------------------------

# LAW R1: under codec_ok, the code of every byte b is a non-empty string of
# bytes without the delimiter that does not start with the marker (R, C1,
# C2, C4); the table has 256 codes; delimiter and marker are distinct bytes
# (C0)
law reading_codes:
  for +c: Spec.Codec
  for +ok: {Spec.codec_ok(c) == True{} : Bool}
  for +b: Nat
  for +bb: {Spec.is_byte(b) == True{} : Bool}
  {(Spec.is_empty(Spec.code(c, b)), Spec.is_bytes(Spec.code(c, b)),
    Spec.lacks(Spec.code(c, b), Spec.delim(c)), Spec.head_is_not(Spec.code(c, b), Spec.marker(c)),
    Spec.len_lines(Spec.table(c)), Spec.is_byte(Spec.delim(c)), Spec.is_byte(Spec.marker(c)),
    Nat.is_eq(Spec.delim(c), Spec.marker(c)))
   == (False{}, True{}, True{}, True{}, 256n, True{}, True{}, False{})
   : Bool & Bool & Bool & Bool & Nat & Bool & Bool & Bool}

# LAW R2: under codec_ok, the code of a byte is never a prefix of the code
# of another byte (C3)
law reading_prefix_free:
  for +c: Spec.Codec
  for +ok: {Spec.codec_ok(c) == True{} : Bool}
  for +b: Nat
  for +b2: Nat
  for +bb: {Spec.is_byte(b) == True{} : Bool}
  for +bb2: {Spec.is_byte(b2) == True{} : Bool}
  for +ne: {Nat.is_eq(b, b2) == False{} : Bool}
  {Spec.is_prefix(Spec.code(c, b), Spec.code(c, b2)) == False{} : Bool}

# Records (T1, T2) and counting (T4)
# ----------------------------------

# LAW T1: the delimiter count of a record stream is the number of records
law record_count:
  for +c: Spec.Codec
  for +ok: {Spec.codec_ok(c) == True{} : Bool}
  for +rs: Spec.Lines()
  for +rb: {Spec.all_bytes(rs) == True{} : Bool}
  {Spec.count_byte(Spec.unparse_records(c, rs), Spec.delim(c)) == Spec.len_lines(rs) : Nat}

# LAW T4: counting chunk by chunk gives the count of the whole
law count_concat:
  for +a: Spec.Bytes()
  for +b: Spec.Bytes()
  for +x: Nat
  {Spec.count_byte(Spec.cat(a, b), x) == Nat.add(Spec.count_byte(a, x), Spec.count_byte(b, x)) : Nat}

# LAW T2 (a): records round trip
law records_round_trip:
  for +c: Spec.Codec
  for +ok: {Spec.codec_ok(c) == True{} : Bool}
  for +rs: Spec.Lines()
  for +rb: {Spec.all_bytes(rs) == True{} : Bool}
  {Main.decode_records(c, Spec.unparse_records(c, rs)) == Some{rs} : Maybe<&2, Spec.Lines()>}

# LAW T2 (b): the record decoder is strict: what it accepts is the unparse
# of records of bytes
law records_strict:
  for +c: Spec.Codec
  for +ok: {Spec.codec_ok(c) == True{} : Bool}
  for +s: Spec.Bytes()
  for +rs: Spec.Lines()
  for +e: {Main.decode_records(c, s) == Some{rs} : Maybe<&2, Spec.Lines()>}
  {(Spec.all_bytes(rs), Spec.unparse_records(c, rs)) == (True{}, s) : Bool & Spec.Bytes()}

# LAW T2 (c): the record decoder rejects only what no records unparse to
law records_none:
  for +c: Spec.Codec
  for +ok: {Spec.codec_ok(c) == True{} : Bool}
  for +s: Spec.Bytes()
  for +e: {Main.decode_records(c, s) == None{} : Maybe<&2, Spec.Lines()>}
  for +rs: Spec.Lines()
  for +rb: {Spec.all_bytes(rs) == True{} : Bool}
  {Spec.unparse_records(c, rs) == s : Spec.Bytes()} -> Empty

# LAW T2 (d): record streams are injective (no value can forge or hide a
# record)
law records_injective:
  for +c: Spec.Codec
  for +ok: {Spec.codec_ok(c) == True{} : Bool}
  for +x: Spec.Lines()
  for +xb: {Spec.all_bytes(x) == True{} : Bool}
  for +y: Spec.Lines()
  for +yb: {Spec.all_bytes(y) == True{} : Bool}
  for +e: {Spec.unparse_records(c, x) == Spec.unparse_records(c, y) : Spec.Bytes()}
  {x == y : Spec.Lines()}

# Grouped documents (T3)
# ----------------------

# LAW T3 (a): parse(unparse(x)) = x for every well-formed document
law document_round_trip:
  for +c: Spec.Codec
  for +ok: {Spec.codec_ok(c) == True{} : Bool}
  for +x: Spec.Doc()
  for +xb: {Spec.doc_bytes(x) == True{} : Bool}
  for +xw: {Spec.wf_document(x) == True{} : Bool}
  {Main.decode_document(c, Spec.unparse_document(c, x)) == Some{x} : Maybe<&2, Spec.Doc()>}

# LAW T3 (b): the document decoder is strict: what it accepts is the
# unparse of a well-formed document of bytes
law document_strict:
  for +c: Spec.Codec
  for +ok: {Spec.codec_ok(c) == True{} : Bool}
  for +s: Spec.Bytes()
  for +x: Spec.Doc()
  for +e: {Main.decode_document(c, s) == Some{x} : Maybe<&2, Spec.Doc()>}
  {(Spec.doc_bytes(x), Spec.wf_document(x), Spec.unparse_document(c, x))
   == (True{}, True{}, s) : Bool & Bool & Spec.Bytes()}

# LAW T3 (c): the document decoder rejects only what no well-formed
# document unparses to
law document_none:
  for +c: Spec.Codec
  for +ok: {Spec.codec_ok(c) == True{} : Bool}
  for +s: Spec.Bytes()
  for +e: {Main.decode_document(c, s) == None{} : Maybe<&2, Spec.Doc()>}
  for +x: Spec.Doc()
  for +xb: {Spec.doc_bytes(x) == True{} : Bool}
  for +xw: {Spec.wf_document(x) == True{} : Bool}
  {Spec.unparse_document(c, x) == s : Spec.Bytes()} -> Empty

# LAW T3 (d): different well-formed documents never print the same bytes
# (no structure injection)
law document_injective:
  for +c: Spec.Codec
  for +ok: {Spec.codec_ok(c) == True{} : Bool}
  for +x: Spec.Doc()
  for +xb: {Spec.doc_bytes(x) == True{} : Bool}
  for +xw: {Spec.wf_document(x) == True{} : Bool}
  for +y: Spec.Doc()
  for +yb: {Spec.doc_bytes(y) == True{} : Bool}
  for +yw: {Spec.wf_document(y) == True{} : Bool}
  for +e: {Spec.unparse_document(c, x) == Spec.unparse_document(c, y) : Spec.Bytes()}
  {x == y : Spec.Doc()}

# The tables (P2, P3)
# -------------------

# LAW P2 (D9): vls's table is a valid codec
law backslash_ok:
  {Spec.codec_ok(Spec.backslash()) == True{} : Bool}

# LAW P3 (D10, E4): the pre-fix table is not
law prefix_table_rejected:
  {Spec.codec_ok(Spec.prefix_table()) == False{} : Bool}

# The decoders on the intent's examples (E1, E2, E3, E5, E6)
# ---------------------------------------------------------

# LAW E1: `a\nb<LF>c<LF>` decodes to ["a<LF>b", "c"]
law e1_decode:
  {Main.decode_records(Spec.backslash(), [97n, 92n, 110n, 98n, 10n, 99n, 10n])
   == Some{[[97n, 10n, 98n], [99n]]} : Maybe<&2, Spec.Lines()>}

# LAW E2: `a | | x\:: | b\:` decodes to [{-, [a]}, {x:, [b:]}]
law e2_decode:
  {Main.decode_document(Spec.backslash(), [97n, 10n, 10n, 120n, 92n, 58n, 58n, 10n, 98n, 92n, 58n, 10n])
   == Some{[Spec.Group{None{}, [[97n]]}, Spec.Group{Some{[120n, 58n]}, [[98n, 58n]]}]} : Maybe<&2, Spec.Doc()>}

# LAW E3: `\q<LF>`, `\x41<LF>`, `a` are not unparses, as records or as a
# document; nor is `<LF>` as a document
law e3_strict:
  {(Main.decode_records(Spec.backslash(), [92n, 113n, 10n]),
    Main.decode_records(Spec.backslash(), [92n, 120n, 52n, 49n, 10n]),
    Main.decode_records(Spec.backslash(), [97n]),
    Main.decode_document(Spec.backslash(), [92n, 113n, 10n]),
    Main.decode_document(Spec.backslash(), [92n, 120n, 52n, 49n, 10n]),
    Main.decode_document(Spec.backslash(), [97n]),
    Main.decode_document(Spec.backslash(), [10n]))
   == (None{}, None{}, None{}, None{}, None{}, None{}, None{})
   : Maybe<&2, Spec.Lines()> & Maybe<&2, Spec.Lines()> & Maybe<&2, Spec.Lines()>
     & Maybe<&2, Spec.Doc()> & Maybe<&2, Spec.Doc()> & Maybe<&2, Spec.Doc()> & Maybe<&2, Spec.Doc()>}

# LAW E5: the empty input decodes to no records and the empty document
law e5_decode:
  {(Main.decode_records(Spec.backslash(), []), Main.decode_document(Spec.backslash(), []))
   == (Some{[]}, Some{[]}) : Maybe<&2, Spec.Lines()> & Maybe<&2, Spec.Doc()>}

# LAW E6: one delimiter decodes to one empty record
law e6_decode:
  {Main.decode_records(Spec.backslash(), [10n]) == Some{[[]]} : Maybe<&2, Spec.Lines()>}
