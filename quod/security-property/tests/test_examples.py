"""Runtime tests of lib-quod-security-property: the intent's examples E1-E6
on the Python that `quod build --target python` generates, plus random round
trips. Part of the spec (frozen, D13).

Usage: QUOD_BUILD=<dir with security_property.py> python3 -m unittest test_examples
(scripts/verify-quod.sh does this.)
"""

import os
import random
import sys
import unittest

sys.setrecursionlimit(100000)
sys.path.insert(0, os.environ["QUOD_BUILD"])

import option as qopt  # noqa: E402
import security_property as sp  # noqa: E402

LF, COLON = 10, 58
T = sp.backslash_table()


def b(text):
    return list(text.encode("latin-1"))


def opt(o):
    """A generated Option as Python: None, or the value."""
    return None if type(o).__name__.endswith("_None") else o.f0


def doc(groups):
    """[(header or None, [names])] as Quod Groups."""
    out = []
    for header, names in groups:
        h = qopt.Option__seq__int_None() if header is None else qopt.Option__seq__int_Some(b(header))
        out.append(sp.Group(h, [b(n) for n in names]))
    return out


def plain(document):
    """Quod Groups as [(header or None, [names])] of byte lists."""
    if document is None:
        return None
    return [(opt(g.header), [list(n) for n in g.names]) for g in document]


class Examples(unittest.TestCase):
    def test_e1_records(self):
        rs = [b("a\nb"), b("c")]
        s = sp.unparse_records(T, LF, rs)
        self.assertEqual(s, b("a\\nb\nc\n"))
        self.assertEqual(sp.count_byte(s, LF), 2)
        self.assertEqual(opt(sp.decode_records(T, LF, COLON, s)), rs)

    def test_e2_document(self):
        x = doc([(None, ["a"]), ("x:", ["b:"])])
        s = sp.unparse_document(T, LF, COLON, x)
        self.assertEqual(s, b("a\n\nx\\::\nb\\:\n"))
        self.assertEqual(plain(opt(sp.decode_document(T, LF, COLON, s))), plain(x))
        forged = doc([(None, ["a"]), ("x", [":"])])
        self.assertNotEqual(sp.unparse_document(T, LF, COLON, forged), s)

    def test_e3_strict(self):
        for s in ["\\q\n", "\\x41\n", "a"]:
            self.assertIsNone(opt(sp.decode_records(T, LF, COLON, b(s))), s)
            self.assertIsNone(opt(sp.decode_document(T, LF, COLON, b(s))), s)
        self.assertIsNone(opt(sp.decode_document(T, LF, COLON, b("\n"))))

    def test_e4_prefix_table(self):
        self.assertTrue(sp.codec_ok(T, LF, COLON))
        self.assertFalse(sp.codec_ok(sp.prefix_table(), LF, COLON))

    def test_e5_empty(self):
        self.assertEqual(sp.unparse_records(T, LF, []), [])
        self.assertEqual(sp.unparse_document(T, LF, COLON, []), [])
        self.assertEqual(opt(sp.decode_records(T, LF, COLON, [])), [])
        self.assertEqual(opt(sp.decode_document(T, LF, COLON, [])), [])

    def test_e6_empty_record(self):
        s = sp.unparse_records(T, LF, [[]])
        self.assertEqual(s, [LF])
        self.assertEqual(sp.count_byte(s, LF), 1)
        self.assertEqual(opt(sp.decode_records(T, LF, COLON, s)), [[]])


class RandomRoundTrips(unittest.TestCase):
    ALPHABET = [0, 9, LF, 32, 65, 92, 97, 110, 120, COLON, 127, 200, 255]

    def value(self, rng, nonempty=False):
        n = rng.randint(1 if nonempty else 0, 4)
        return [rng.choice(self.ALPHABET) for _ in range(n)]

    def test_records(self):
        rng = random.Random(1)
        for _ in range(300):
            rs = [self.value(rng) for _ in range(rng.randint(0, 4))]
            s = sp.unparse_records(T, LF, rs)
            self.assertEqual(opt(sp.decode_records(T, LF, COLON, s)), rs)

    def test_documents(self):
        rng = random.Random(2)
        for _ in range(300):
            groups = []
            for i in range(rng.randint(0, 3)):
                header = self.value(rng) if (i > 0 or rng.random() < 0.5) else None
                names = [self.value(rng, nonempty=True) for _ in range(rng.randint(0 if header is not None else 1, 3))]
                h = qopt.Option__seq__int_None() if header is None else qopt.Option__seq__int_Some(header)
                groups.append(sp.Group(h, names))
            self.assertTrue(sp.wf_document(groups))
            s = sp.unparse_document(T, LF, COLON, groups)
            self.assertEqual(plain(opt(sp.decode_document(T, LF, COLON, s))), plain(groups))

    def test_strict_on_noise(self):
        rng = random.Random(3)
        noise = [LF, COLON, 92, 97, 110, 120, 48, 102]
        for _ in range(2000):
            s = [rng.choice(noise) for _ in range(rng.randint(0, 8))]
            rs = opt(sp.decode_records(T, LF, COLON, s))
            if rs is not None:
                self.assertEqual(sp.unparse_records(T, LF, rs), s)
            x = opt(sp.decode_document(T, LF, COLON, s))
            if x is not None:
                self.assertTrue(sp.wf_document(x))
                self.assertEqual(sp.unparse_document(T, LF, COLON, x), s)


if __name__ == "__main__":
    unittest.main()
