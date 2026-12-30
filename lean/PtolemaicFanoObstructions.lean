import PtolemaicFanoObstructions.Basic
import PtolemaicFanoObstructions.Johnson73
import PtolemaicFanoObstructions.PaddedFanoF7

/-!
# Ptolemaic Fano Obstructions — Root Library Module

Re-exports the zero-import Lean 4 v4.37.1 formalization over `Init`:
- `PtolemaicFanoObstructions.Basic`: Admissibility definitions & universal cross-block 4-point
  Ptolemy margin transport theorem (`cross_block_ptolemy_margin_transport`).
- `PtolemaicFanoObstructions.Johnson73`: Tripod symmetry-breaking chain on `J(7,3)`, rational
  `S_7` star + Ptolemy polynomial ceiling, 21-`K_5` edge-partition & degree-1 copositivity identity,
  and negative-type Bose–Mesner kernel metric `d_0 = (5/8, 5/12, 5/8)`.
- `PtolemaicFanoObstructions.PaddedFanoF7`: Canonical `(14, 13, 8)` tripod 3-square SOS copositivity
  identity, full 14-point `F_7` admissibility & attainment of `39601 / 1456`, and `3 × 3` KKT
  determinant `529,984 ≠ 0` quotient uniqueness.
-/
