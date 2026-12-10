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
# </vc-helpers>

# The records that `s` is the unparse of, under codec c; None when `s` is
# not an unparse (D5).
def decode_records(+c: Spec.Codec, +s: Spec.Bytes()) -> Maybe<&2, Spec.Lines()>:
  # <vc-code>
  None{}
  # </vc-code>

# The well-formed document that `s` is the unparse of, under codec c; None
# when there is none (D5).
def decode_document(+c: Spec.Codec, +s: Spec.Bytes()) -> Maybe<&2, Spec.Doc()>:
  # <vc-code>
  None{}
  # </vc-code>

def main() -> Maybe<&2, Spec.Lines()>:
  decode_records(Spec.backslash(), [97n, 92n, 110n, 98n, 10n, 99n, 10n])
