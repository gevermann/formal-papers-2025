module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanat Abdukhalikov, Duy Ho, San Ling,
   Gyanendra K. Verma, "Linear Complementary Pairs of Quasi-Cyclic and Quasi-Twisted Codes",
   arXiv:2504.15231 (v2), https://arxiv.org/abs/2504.15231v2, DOI:
   https://doi.org/10.3934/amc.2026036. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15231.DistCert

import Papers.arxiv_2504_15231.FiniteFields
import Mathlib.Tactic.ComputeDegree

/-!
# Binary Quasi-Cyclic LCP Examples (`arXiv:2504.15231v2`, Section 6)

Formalization of Examples 6.5, 6.6, and 6.7 in Section 6 of Kanat
Abdukhalikov, Duy Ho, San Ling, and Gyanendra K. Verma, *"Linear Complementary Pairs of
Quasi-Cyclic and Quasi-Twisted Codes"* (`arXiv:2504.15231v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_15231.example_qc_f2_len30_dim15`: length-`30`, dimension-`15` binary
  quasi-cyclic LCP with $d(C) = d(D^\perp) = d_{\mathrm{LCP}}(C, D) = 7$.
* `Papers.arxiv_2504_15231.example_qc_f2_len30_dim14`: length-`30`, dimension-`14`/`16` binary
  quasi-cyclic LCP with $d(C) = d(D^\perp) = d_{\mathrm{LCP}}(C, D) = 8 = d_{\mathrm{opt}}$.
* `Papers.arxiv_2504_15231.example_qc_f2_len42_dim11`: length-`42`, dimension-`11`/`31` binary
  quasi-cyclic LCP with $d(C) = d(D^\perp) = d_{\mathrm{LCP}}(C, D) = 16 = d_{\mathrm{opt}}$.

## Source correspondence

* Section 6, Example 6.5 (L833–851): `example_qc_f2_len30_dim15`.
* Section 6, Example 6.6 (L854–872): `example_qc_f2_len30_dim14`.
* Section 6, Example 6.7 (L875–893): `example_qc_f2_len42_dim11`.
-/

public section

namespace Papers.arxiv_2504_15231

open Finset Polynomial TauCeti InformationTheory

local instance instFactPrimeTwoExQCBin : Fact (Nat.Prime 2) := ⟨by decide⟩

/-! ### Example 6.5: Length-$30$, dimension-$15$ binary quasi-cyclic LCP -/

private def GC0_65 : List (List F2) := mkMat F2.fromNat
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1],
   [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1]]
private def PC0_65 : List (List F2) := mkMat F2.fromNat
  [[1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1],
   [0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
   [0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1],
   [0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1],
   [0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1],
   [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]]
private def QC0_65 : List (List F2) := mkMat F2.fromNat
  [[1, 1], [0, 1], [], [1], [], [], [1], [], [1, 1], [], [1, 1], [1, 1], [1], [0, 1], [1, 1]]
private def GC1_65 : List (List F2) := mkMat F2.fromNat
  [[1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   [0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   [0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
   [1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
   [0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
private def TC1_65 : List (List F2) := mkMat F2.fromNat
  [[1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1], [1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0],
   [1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1], [0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0],
   [1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1], [1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0],
   [0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0],
   [0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0], [1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1],
   [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1], [0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0],
   [0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1], [1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0],
   [0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1]]
private def GD_65 : List (List F2) := mkMat F2.fromNat
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1],
   [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1]]
private def PD_65 : List (List F2) := mkMat F2.fromNat
  [[1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1],
   [0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1],
   [0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1],
   [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
   [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
   [0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1],
   [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1]]
private def QD_65 : List (List F2) := mkMat F2.fromNat
  [[1], [1], [1], [], [], [1], [], [1], [1], [1], [], [], [1], [1], [1]]
private def HD0_65 : List (List F2) := mkMat F2.fromNat
  [[1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
   [1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   [1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   [1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
   [1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
   [0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
private def HD1_65 : List (List F2) := mkMat F2.fromNat
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1],
   [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1]]
private def pivC0_65 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
private def pivC1_65 : List ℕ := [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
private def pivD_65 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
private def pivHD0_65 : List ℕ := [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
private def pivHD1_65 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
private def nonPivsC0_65 : List ℕ := [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
private def nonPivsC1_65 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
private def nonPivsHD0_65 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
private def nonPivsHD1_65 : List ℕ := [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
private def uC_65 : List F2 :=
  mkVec F2.fromNat [1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1,
    0, 0, 0]
private def cuC_65 : List F2 := mkVec F2.fromNat [1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def uD_65 : List F2 :=
  mkVec F2.fromNat [0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0]

private lemma cert_GC1_65_lc :
    checkLinCombRows 30 F2.v0 F2.add F2.mul GC0_65 GC1_65 TC1_65 = true := by decide

private lemma cert_HD0_65_orth :
    checkOrthRows F2.v0 F2.isNz F2.add F2.mul GD_65 HD0_65 = true := by decide

private lemma cert_HD1_65_orth :
    checkOrthRows F2.v0 F2.isNz F2.add F2.mul GD_65 HD1_65 = true := by decide

private lemma cert_GC0_65_len : checkRowsLen 30 GC0_65 = true := by decide
private lemma cert_GD_65_len : checkRowsLen 30 GD_65 = true := by decide
private lemma cert_HD0_65_len : checkRowsLen 30 HD0_65 = true := by decide
private lemma cert_HD1_65_len : checkRowsLen 30 HD1_65 = true := by decide

private lemma cert_GC0_65_qc :
    checkQTRows F2.v0 F2.add F2.mul F2.v1 15 (by decide : 0 < 15)
      [.v1, .v1, .v1]
      [.v0, .v0, .v1, .v0, .v1, .v1, .v0, .v1, .v1, .v1, .v0, .v1, .v1]
      [.v1, .v1, .v0, .v1, .v1, .v0, .v1, .v1, .v0, .v1, .v1, .v0, .v1, .v1]
      GC0_65 PC0_65 QC0_65 = true := by decide

private lemma cert_GD_65_qc :
    checkQTRows F2.v0 F2.add F2.mul F2.v1 15 (by decide : 0 < 15)
      [.v1, .v1]
      [.v1, .v1, .v0, .v0, .v0, .v0, .v1, .v1, .v1, .v0, .v1, .v0, .v1]
      [.v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1]
      GD_65 PD_65 QD_65 = true := by decide

private lemma cert_pivD_65 : checkPivRows F2.v0 F2.v1 30 GD_65 pivD_65 = true := by decide
private lemma cert_pivC0_65 : checkPivRows F2.v0 F2.v1 30 GC0_65 pivC0_65 = true := by decide
private lemma cert_pivC1_65 : checkPivRows F2.v0 F2.v1 30 GC1_65 pivC1_65 = true := by decide
private lemma cert_pivHD0_65 : checkPivRows F2.v0 F2.v1 30 HD0_65 pivHD0_65 = true := by decide
private lemma cert_pivHD1_65 : checkPivRows F2.v0 F2.v1 30 HD1_65 pivHD1_65 = true := by decide

private lemma cert_npC0_65 : checkNonPivs 30 nonPivsC0_65 pivC0_65 = true := by decide
private lemma cert_npC1_65 : checkNonPivs 30 nonPivsC1_65 pivC1_65 = true := by decide
private lemma cert_npHD0_65 : checkNonPivs 30 nonPivsHD0_65 pivHD0_65 = true := by decide
private lemma cert_npHD1_65 : checkNonPivs 30 nonPivsHD1_65 pivHD1_65 = true := by decide

private lemma cert_disjC_65 : pivC0_65.all (fun p ↦ !(p ∈ pivC1_65)) = true := by decide
private lemma cert_disjHD_65 : pivHD0_65.all (fun p ↦ !(p ∈ pivHD1_65)) = true := by decide

private lemma cert_uC_65_lc :
    listEqZ F2.v0 uC_65 (listLinComb 30 F2.v0 F2.add F2.mul cuC_65 GC0_65) = true := by decide
private lemma cert_uC_65_len : uC_65.length = 30 := by decide
private lemma cert_uC_65_wt : listWeightA F2.isNz uC_65 = 7 := by decide

private lemma cert_uD_65_rows : ∀ r ∈ [uD_65], r.length = 30 := by decide
private lemma cert_uD_65_orth :
    checkOrthRows F2.v0 F2.isNz F2.add F2.mul GD_65 [uD_65] = true := by decide
private lemma cert_uD_65_len : uD_65.length = 30 := by decide
private lemma cert_uD_65_wt : listWeightA F2.isNz uD_65 = 7 := by decide

private lemma cert_pairC0_65 :
    checkRowsPair F2.isNz F2.add F2.mul nzF2 7 GC0_65 = true := by decide

private lemma cert_pairC1_65 :
    checkRowsPair F2.isNz F2.add F2.mul nzF2 7 GC1_65 = true := by decide

private lemma cert_pairHD0_65 :
    checkRowsPair F2.isNz F2.add F2.mul nzF2 7 HD0_65 = true := by decide

private lemma cert_pairHD1_65 :
    checkRowsPair F2.isNz F2.add F2.mul nzF2 7 HD1_65 = true := by decide

private lemma checkTripleC0_65 :
    checkTripleRows F2.isNz F2.add F2.mul nzF2 4 (sliceCols .v0 nonPivsC0_65 GC0_65) = true := by
  decide

private lemma checkTripleC1_65 :
    checkTripleRows F2.isNz F2.add F2.mul nzF2 4 (sliceCols .v0 nonPivsC1_65 GC1_65) = true := by
  decide

private lemma checkTripleHD0_65 :
    checkTripleRows F2.isNz F2.add F2.mul nzF2 4 (sliceCols .v0 nonPivsHD0_65 HD0_65) = true := by
  decide

private lemma checkTripleHD1_65 :
    checkTripleRows F2.isNz F2.add F2.mul nzF2 4 (sliceCols .v0 nonPivsHD1_65 HD1_65) = true := by
  decide

private lemma ex65_g22_exp :
    ((X ^ 4 + X ^ 3 + 1 : (ZMod 2)[X]) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) *
        (X ^ 4 + X + 1) * (X + 1)) =
      X ^ 13 + X ^ 12 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X + 1 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  linear_combination (
    X ^ 12 + 2 * X ^ 11 + 2 * X ^ 10 + 4 * X ^ 9 + 6 * X ^ 8 + 5 * X ^ 7 + 5 * X ^ 6 +
    6 * X ^ 5 + 4 * X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + X) * h2

private lemma ex65_f22_exp :
    ((X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) * (X ^ 4 + X + 1) *
        (X ^ 4 + X ^ 3 + 1) * (X ^ 2 + X + 1)) =
      X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 +
        X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  linear_combination (
    X ^ 13 + 2 * X ^ 12 + 3 * X ^ 11 + 5 * X ^ 10 + 7 * X ^ 9 + 8 * X ^ 8 + 8 * X ^ 7 +
    8 * X ^ 6 + 7 * X ^ 5 + 5 * X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 + X) * h2

private lemma ex65_compl :
    let g₁₁ : (ZMod 2)[X] := X ^ 2 + X + 1
    let g₁₂ : (ZMod 2)[X] :=
      X ^ 12 + X ^ 11 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 5 + X ^ 4 + X ^ 2
    let g₂₂ : (ZMod 2)[X] :=
      X ^ 13 + X ^ 12 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X + 1
    let f₁₁ : (ZMod 2)[X] := X + 1
    let f₁₂ : (ZMod 2)[X] := X ^ 12 + X ^ 10 + X ^ 8 + X ^ 7 + X ^ 6 + X + 1
    let f₂₂ : (ZMod 2)[X] :=
      X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 +
        X ^ 4 + X ^ 3 + X ^ 2 + X + 1
    IsQCIndexTwoNormalForm 15 g₁₁ g₁₂ g₂₂ ∧
      IsQCIndexTwoNormalForm 15 f₁₁ f₁₂ f₂₂ ∧
      IsCompl (qcIndexTwoCode (ZMod 2) 15 g₁₁ g₁₂ g₂₂)
        (qcIndexTwoCode (ZMod 2) 15 f₁₁ f₁₂ f₂₂) ∧
      Module.finrank (ZMod 2) (qcIndexTwoCode (ZMod 2) 15 g₁₁ g₁₂ g₂₂) = 15 ∧
      Module.finrank (ZMod 2) (qcIndexTwoCode (ZMod 2) 15 f₁₁ f₁₂ f₂₂) = 15 := by
  intro g₁₁ g₁₂ g₂₂ f₁₁ f₁₂ f₂₂
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  have hqg₁₁ : g₁₁ * g₂₂ = X ^ 15 - 1 := by
    dsimp [g₁₁, g₂₂]; linear_combination (
      X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 +
      X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * h2
  have hqg₂₂ : g₂₂ * g₁₁ = X ^ 15 - 1 := by rw [mul_comm]; exact hqg₁₁
  have hqgm : g₁₁ * g₂₂ * g₁₂ = (X ^ 15 - 1) * g₁₂ := by rw [hqg₁₁]
  have hqf₁₁ : f₁₁ * f₂₂ = X ^ 15 - 1 := by
    dsimp [f₁₁, f₂₂]; linear_combination (
      X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 +
      X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * h2
  have hqf₂₂ : f₂₂ * f₁₁ = X ^ 15 - 1 := by rw [mul_comm]; exact hqf₁₁
  have hqfm : f₁₁ * f₂₂ * f₁₂ = (X ^ 15 - 1) * f₁₂ := by rw [hqf₁₁]
  have hnf_g : IsQCIndexTwoNormalForm 15 g₁₁ g₁₂ g₂₂ :=
    isQCIndexTwoNormalForm_of_witnesses _ _ _ 12 13 hqg₁₁ hqg₂₂ hqgm
      (by dsimp [g₁₂]; compute_degree!) (by dsimp [g₂₂]; compute_degree!) (by decide)
  have hnf_f : IsQCIndexTwoNormalForm 15 f₁₁ f₁₂ f₂₂ :=
    isQCIndexTwoNormalForm_of_witnesses _ _ _ 12 14 hqf₁₁ hqf₂₂ hqfm
      (by dsimp [f₁₂]; compute_degree!) (by dsimp [f₂₂]; compute_degree!) (by decide)
  have hI : polyGcd f₁₁ g₁₁ = 1 := polyGcd_eq_one_of_bezout X 1 (by
    dsimp [f₁₁, g₁₁]; linear_combination (X ^ 2 + X) * h2)
  have hg_cop : polyGcd g₁₁ g₂₂ = 1 :=
    polyGcd_eq_one_of_bezout (X ^ 12 + X ^ 10 + X ^ 6 + X ^ 4 + 1) X (by
    dsimp [g₁₁, g₂₂]; linear_combination (
      X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 +
      X ^ 2 + X) * h2)
  have hf_cop : polyGcd f₁₁ f₂₂ = 1 :=
    polyGcd_eq_one_of_bezout (X ^ 13 + X ^ 11 + X ^ 9 + X ^ 7 + X ^ 5 + X ^ 3 + X) 1 (by
    dsimp [f₁₁, f₂₂]; linear_combination (
      X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 +
      X ^ 4 + X ^ 3 + X ^ 2 + X) * h2)
  have hprod_f : (1 * f₁₁ * f₂₂) * 1 = X ^ 15 - 1 := by rw [one_mul, mul_one]; exact hqf₁₁
  have hprod_g : (1 * g₁₁ * g₂₂) * 1 = X ^ 15 - 1 := by rw [one_mul, mul_one]; exact hqg₁₁
  have hIV : polyGcd (polyGcd g₂₂ f₂₂) (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1 :=
    polyGcd3_eq_one_of_bezout (X ^ 14 + X ^ 11 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 2 + X)
      (X ^ 13 + X ^ 10 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X + 1) (X ^ 11 + X ^ 7 + X) (by
        dsimp [g₁₁, f₁₂, g₁₂, f₁₁, g₂₂, f₂₂]; linear_combination (
          X ^ 27 + X ^ 26 + X ^ 25 + 2 * X ^ 24 + 2 * X ^ 23 + X ^ 22 + 4 * X ^ 21 + 4 * X ^ 20 +
          4 * X ^ 19 + 6 * X ^ 18 + 6 * X ^ 17 + 3 * X ^ 16 + 7 * X ^ 15 + 8 * X ^ 14 +
          6 * X ^ 13 + 6 * X ^ 12 + 7 * X ^ 11 + 5 * X ^ 10 + 6 * X ^ 9 + 7 * X ^ 8 + 5 * X ^ 7 +
          3 * X ^ 6 + 3 * X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 + 3 * X ^ 2 + 2 * X) * h2)
  have hcompl := isCompl_qcIndexTwoCode_of_witnesses (by decide : ((15 : ℕ) : ZMod 2) ≠ 0)
    ⟨_, hqg₁₁.symm⟩ ⟨_, hqg₂₂.symm⟩ ⟨_, hqgm.symm⟩ ⟨_, hqf₁₁.symm⟩ ⟨_, hqf₂₂.symm⟩ ⟨_, hqfm.symm⟩
    monic_one (by dsimp [g₁₁]; monicity!) (by dsimp [g₂₂]; monicity!)
    monic_one (by dsimp [f₁₁]; monicity!) (by dsimp [f₂₂]; monicity!)
    (one_mul _) (one_mul _) (one_mul _) (one_mul _) hI hg_cop hf_cop hprod_f hprod_g hIV
  have hdimC : Module.finrank (ZMod 2) (qcIndexTwoCode (ZMod 2) 15 g₁₁ g₁₂ g₂₂) = 15 := by
    rw [finrank_qcIndexTwoCode_of_normalForm hnf_g,
      show g₁₁.natDegree = 2 by dsimp [g₁₁]; compute_degree!,
      show g₂₂.natDegree = 13 by dsimp [g₂₂]; compute_degree!]
  have hdimD : Module.finrank (ZMod 2) (qcIndexTwoCode (ZMod 2) 15 f₁₁ f₁₂ f₂₂) = 15 := by
    rw [finrank_qcIndexTwoCode_of_normalForm hnf_f,
      show f₁₁.natDegree = 1 by dsimp [f₁₁]; compute_degree!,
      show f₂₂.natDegree = 14 by dsimp [f₂₂]; compute_degree!]
  exact ⟨hnf_g, hnf_f, hcompl, hdimC, hdimD⟩

private lemma ex65_hdC
    (hdimC : Module.finrank (ZMod 2) (qcIndexTwoCode (ZMod 2) 15 (X ^ 2 + X + 1)
      (X ^ 12 + X ^ 11 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 5 + X ^ 4 + X ^ 2)
      (X ^ 13 + X ^ 12 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X + 1)) = 15) :
    Set.hammingMinDist ((qcIndexTwoCode (ZMod 2) 15 (X ^ 2 + X + 1)
      (X ^ 12 + X ^ 11 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 5 + X ^ 4 + X ^ 2)
      (X ^ 13 + X ^ 12 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X + 1) :
        LinearCode (ZMod 2) (Fin (15 * 2))) : Set (Fin (15 * 2) → ZMod 2)) = 7 := by
  obtain ⟨hinj2, hsurj2, hnz2, hadd2, hmul2, hmem_nz2⟩ := F2_props
  have hGC0_row : ∀ r ∈ GC0_65, r.length = 30 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp cert_GC0_65_len r hr)
  have hGC0_mem : ∀ r ∈ GC0_65, listVec F2.v0 F2.dec 30 r ∈
      qcIndexTwoCode (ZMod 2) 15 (X ^ 2 + X + 1)
        (X ^ 12 + X ^ 11 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 5 + X ^ 4 + X ^ 2)
        (X ^ 13 + X ^ 12 + X ^ 10 + X ^ 9 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 + X + 1) := by
    refine mem_qcIndexTwoCode_of_qtRows (by decide : 0 < 15) F2.v0 F2.dec F2.add F2.mul F2.v1
      rfl rfl hadd2 hmul2 [.v1, .v1, .v1]
      [.v0, .v0, .v1, .v0, .v1, .v1, .v0, .v1, .v1, .v1, .v0, .v1, .v1]
      [.v1, .v1, .v0, .v1, .v1, .v0, .v1, .v1, .v0, .v1, .v1, .v0, .v1, .v1]
      ⟨0, by simp only [listToPoly_cons, listToPoly_nil, F2.dec_v1, map_one, mul_zero,
        add_zero]; ring⟩
      ⟨0, by simp only [listToPoly_cons, listToPoly_nil, F2.dec_v0, F2.dec_v1, map_zero, map_one,
        mul_zero, add_zero]; ring⟩
      ⟨0, by simp only [listToPoly_cons, listToPoly_nil, F2.dec_v0, F2.dec_v1, map_zero, map_one,
        mul_zero, add_zero]; ring⟩
      GC0_65 PC0_65 QC0_65 ?_
    exact cert_GC0_65_qc
  have hGC1 := mem_of_checkLinCombRows 30 F2.v0 F2.dec F2.add F2.mul rfl hadd2 hmul2 GC0_65
    hGC0_row hGC0_mem GC1_65 TC1_65 cert_GC1_65_lc
  have huC_mem : listVec F2.v0 F2.dec 30 uC_65 ∈ _ :=
    mem_of_listLinComb 30 F2.v0 F2.dec F2.add F2.mul rfl hadd2 hmul2 GC0_65 hGC0_row hGC0_mem
      cuC_65 uC_65 cert_uC_65_lc
  exact hammingMinDist_twoDisjointTriple_of_le_eight (w := 4) (by decide) (by decide) (by decide)
    F2.v0 F2.v1 F2.dec F2.isNz F2.add F2.mul nzF2 rfl rfl hinj2 hsurj2 hnz2 hadd2 hmul2 hmem_nz2
    hdimC GC0_65 rfl hGC0_row hGC0_mem pivC0_65 nonPivsC0_65 cert_pivC0_65 cert_npC0_65
    GC1_65 rfl (fun r hr ↦ (hGC1 r hr).1) (fun r hr ↦ (hGC1 r hr).2) pivC1_65 nonPivsC1_65
    cert_pivC1_65 cert_npC1_65 cert_disjC_65 uC_65 cert_uC_65_len huC_mem cert_uC_65_wt
    cert_pairC0_65 checkTripleC0_65 cert_pairC1_65 checkTripleC1_65

private lemma ex65_hdD
    (hdimD : Module.finrank (ZMod 2) (qcIndexTwoCode (ZMod 2) 15 (X + 1)
      (X ^ 12 + X ^ 10 + X ^ 8 + X ^ 7 + X ^ 6 + X + 1)
      (X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 +
        X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) = 15) :
    Set.hammingMinDist (((qcIndexTwoCode (ZMod 2) 15 (X + 1)
      (X ^ 12 + X ^ 10 + X ^ 8 + X ^ 7 + X ^ 6 + X + 1)
      (X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 +
        X ^ 4 + X ^ 3 + X ^ 2 + X + 1)).euclideanDual :
        LinearCode (ZMod 2) (Fin (15 * 2))) : Set (Fin (15 * 2) → ZMod 2)) = 7 := by
  have hdimDp : Module.finrank (ZMod 2) (qcIndexTwoCode (ZMod 2) 15 (X + 1)
      (X ^ 12 + X ^ 10 + X ^ 8 + X ^ 7 + X ^ 6 + X + 1)
      (X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 +
        X ^ 4 + X ^ 3 + X ^ 2 + X + 1)).euclideanDual = 15 := by
    have h := Submodule.finrank_add_finrank_euclideanDual (qcIndexTwoCode (ZMod 2) 15 (X + 1)
      (X ^ 12 + X ^ 10 + X ^ 8 + X ^ 7 + X ^ 6 + X + 1)
      (X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 +
        X ^ 4 + X ^ 3 + X ^ 2 + X + 1))
    rw [hdimD, Fintype.card_fin] at h; omega
  obtain ⟨hinj2, hsurj2, hnz2, hadd2, hmul2, hmem_nz2⟩ := F2_props
  have hGD_row : ∀ r ∈ GD_65, r.length = 30 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp cert_GD_65_len r hr)
  have hHD0_row : ∀ r ∈ HD0_65, r.length = 30 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp cert_HD0_65_len r hr)
  have hHD1_row : ∀ r ∈ HD1_65, r.length = 30 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp cert_HD1_65_len r hr)
  have hGD_mem : ∀ r ∈ GD_65, listVec F2.v0 F2.dec 30 r ∈
      qcIndexTwoCode (ZMod 2) 15 (X + 1)
        (X ^ 12 + X ^ 10 + X ^ 8 + X ^ 7 + X ^ 6 + X + 1)
        (X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 +
          X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by
    refine mem_qcIndexTwoCode_of_qtRows (by decide : 0 < 15) F2.v0 F2.dec F2.add F2.mul F2.v1
      rfl rfl hadd2 hmul2 [.v1, .v1]
      [.v1, .v1, .v0, .v0, .v0, .v0, .v1, .v1, .v1, .v0, .v1, .v0, .v1]
      [.v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1]
      ⟨0, by simp only [listToPoly_cons, listToPoly_nil, F2.dec_v1, map_one, mul_zero,
        add_zero]; ring⟩
      ⟨0, by simp only [listToPoly_cons, listToPoly_nil, F2.dec_v0, F2.dec_v1, map_zero, map_one,
        mul_zero, add_zero]; ring⟩
      ⟨0, by simp only [listToPoly_cons, listToPoly_nil, F2.dec_v1, map_one, mul_zero,
        add_zero]; ring⟩
      GD_65 PD_65 QD_65 ?_
    exact cert_GD_65_qc
  have hHD0_mem := mem_euclideanDual_of_checkOrthRows F2.v0 F2.v1 F2.dec F2.isNz F2.add F2.mul rfl
    rfl hnz2 hadd2 hmul2 hdimD GD_65 rfl hGD_row hGD_mem pivD_65 cert_pivD_65 HD0_65 hHD0_row
    cert_HD0_65_orth
  have hHD1_mem := mem_euclideanDual_of_checkOrthRows F2.v0 F2.v1 F2.dec F2.isNz F2.add F2.mul rfl
    rfl hnz2 hadd2 hmul2 hdimD GD_65 rfl hGD_row hGD_mem pivD_65 cert_pivD_65 HD1_65 hHD1_row
    cert_HD1_65_orth
  have huD_mem : listVec F2.v0 F2.dec 30 uD_65 ∈ _ :=
    mem_euclideanDual_of_checkOrthRows F2.v0 F2.v1 F2.dec F2.isNz F2.add F2.mul rfl rfl hnz2 hadd2
      hmul2 hdimD GD_65 rfl hGD_row hGD_mem pivD_65 cert_pivD_65 [uD_65] cert_uD_65_rows
      cert_uD_65_orth uD_65 List.mem_cons_self
  exact hammingMinDist_twoDisjointTriple_of_le_eight (w := 4) (by decide) (by decide) (by decide)
    F2.v0 F2.v1 F2.dec F2.isNz F2.add F2.mul nzF2 rfl rfl hinj2 hsurj2 hnz2 hadd2 hmul2 hmem_nz2
    hdimDp HD0_65 rfl hHD0_row hHD0_mem pivHD0_65 nonPivsHD0_65 cert_pivHD0_65 cert_npHD0_65
    HD1_65 rfl hHD1_row hHD1_mem pivHD1_65 nonPivsHD1_65 cert_pivHD1_65 cert_npHD1_65
    cert_disjHD_65 uD_65 cert_uD_65_len huD_mem cert_uD_65_wt cert_pairHD0_65
    checkTripleHD0_65 cert_pairHD1_65 checkTripleHD1_65

/-- **Example 6.5**: Over $\mathbb{F}_2$ (`ZMod 2`) with $m = 15$, the index-2 quasi-cyclic codes
$C$ and $D$ of length $30$ generated by $(g_{11}, g_{12}), (0, g_{22})$ and
$(f_{11}, f_{12}), (0, f_{22})$ form a linear complementary pair of dimension $15$ each, with
$d(C) = 7$, $d(D^\perp) = 7$, and $d_{\mathrm{LCP}}(C, D) = 7$. -/
theorem example_qc_f2_len30_dim15 :
    let g₁₁ : (ZMod 2)[X] := X ^ 2 + X + 1
    let g₁₂ : (ZMod 2)[X] :=
      X ^ 12 + X ^ 11 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 5 + X ^ 4 + X ^ 2
    let g₂₂ : (ZMod 2)[X] :=
      (X ^ 4 + X ^ 3 + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * (X ^ 4 + X + 1) * (X + 1)
    let f₁₁ : (ZMod 2)[X] := X + 1
    let f₁₂ : (ZMod 2)[X] := X ^ 12 + X ^ 10 + X ^ 8 + X ^ 7 + X ^ 6 + X + 1
    let f₂₂ : (ZMod 2)[X] :=
      (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * (X ^ 4 + X + 1) * (X ^ 4 + X ^ 3 + 1) * (X ^ 2 + X + 1)
    let C := qcIndexTwoCode (ZMod 2) 15 g₁₁ g₁₂ g₂₂
    let D := qcIndexTwoCode (ZMod 2) 15 f₁₁ f₁₂ f₂₂
    IsQuasiCyclicCode 2 C ∧
      IsQuasiCyclicCode 2 D ∧
      IsQCIndexTwoNormalForm 15 g₁₁ g₁₂ g₂₂ ∧
      IsQCIndexTwoNormalForm 15 f₁₁ f₁₂ f₂₂ ∧
      IsCompl C D ∧
      Module.finrank (ZMod 2) C = 15 ∧
      Module.finrank (ZMod 2) D = 15 ∧
      Set.hammingMinDist (C : Set (Fin (15 * 2) → ZMod 2)) = 7 ∧
      Set.hammingMinDist (D.euclideanDual : Set (Fin (15 * 2) → ZMod 2)) = 7 ∧
      lcpSecurityParam C D = 7 := by
  intro g₁₁ g₁₂ g₂₂ f₁₁ f₁₂ f₂₂ codeC codeD
  have hg₂₂_exp : g₂₂ = _ := ex65_g22_exp
  have hf₂₂_exp : f₂₂ = _ := ex65_f22_exp
  obtain ⟨hnf_g, hnf_f, hcompl, hdimC, hdimD⟩ := ex65_compl
  rw [← hg₂₂_exp] at hnf_g hcompl hdimC
  rw [← hf₂₂_exp] at hnf_f hcompl hdimD
  have hdC : Set.hammingMinDist (codeC : Set (Fin (15 * 2) → ZMod 2)) = 7 := by
    dsimp [codeC]; rw [hg₂₂_exp]; exact ex65_hdC (by rw [← hg₂₂_exp]; exact hdimC)
  have hdD : Set.hammingMinDist (codeD.euclideanDual : Set (Fin (15 * 2) → ZMod 2)) = 7 := by
    dsimp [codeD]; rw [hf₂₂_exp]; exact ex65_hdD (by rw [← hf₂₂_exp]; exact hdimD)
  refine ⟨isQuasiCyclicCode_qcIndexTwoCode g₁₁ g₁₂ g₂₂,
    isQuasiCyclicCode_qcIndexTwoCode f₁₁ f₁₂ f₂₂, hnf_g, hnf_f, hcompl, hdimC, hdimD,
    hdC, hdD, ?_⟩
  rw [lcpSecurityParam_def, hdC, hdD, min_self]

/-! ### Example 6.6: Length-$30$, dimension-$14$ binary quasi-cyclic LCP -/

private def GC0_66 : List (List F2) := mkMat F2.fromNat
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1],
   [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]]
private def PC0_66 : List (List F2) := mkMat F2.fromNat
  [[1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1],
   [0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
   [0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
   [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
   [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
   [0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1],
   [0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 1]]
private def QC0_66 : List (List F2) := mkMat F2.fromNat
  [[], [], [], [], [], [], [], [], [], [], [], [], [], []]
private def GC1_66 : List (List F2) := mkMat F2.fromNat
  [[1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
   [1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
   [1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
   [0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
   [1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1],
   [0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1],
   [1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1],
   [1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0],
   [1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   [1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   [1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1]]
private def TC1_66 : List (List F2) := mkMat F2.fromNat
  [[1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], [1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0],
   [0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1], [1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0], [1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0],
   [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0], [0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0],
   [0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1], [1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0],
   [1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0], [1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0],
   [1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1], [1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1]]
private def GD_66 : List (List F2) := mkMat F2.fromNat
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1],
   [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1]]
private def PD_66 : List (List F2) := mkMat F2.fromNat
  [[1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1],
   [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1],
   [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1]]
private def QD_66 : List (List F2) := mkMat F2.fromNat
  [[1], [], [], [], [1], [], [1], [], [1], [], [], [], [], [], [1], [1]]
private def HD0_66 : List (List F2) := mkMat F2.fromNat
  [[1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
   [1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   [0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
   [1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
   [1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
private def HD1_66 : List (List F2) := mkMat F2.fromNat
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1]]
private def pivC0_66 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14]
private def pivC1_66 : List ℕ := [13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
private def pivD_66 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
private def pivHD0_66 : List ℕ := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
private def pivHD1_66 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
private def nonPivsC0_66 : List ℕ :=
  [13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
private def nonPivsC1_66 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 28, 29]
private def nonPivsHD0_66 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
private def nonPivsHD1_66 : List ℕ :=
  [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
private def uC_66 : List F2 :=
  mkVec F2.fromNat [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0,
    1, 0, 0]
private def cuC_66 : List F2 := mkVec F2.fromNat [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def uD_66 : List F2 :=
  mkVec F2.fromNat [1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0]

private lemma cert_GC1_66_lc :
    checkLinCombRows 30 F2.v0 F2.add F2.mul GC0_66 GC1_66 TC1_66 = true := by decide

private lemma cert_HD0_66_orth :
    checkOrthRows F2.v0 F2.isNz F2.add F2.mul GD_66 HD0_66 = true := by decide

private lemma cert_HD1_66_orth :
    checkOrthRows F2.v0 F2.isNz F2.add F2.mul GD_66 HD1_66 = true := by decide

private lemma cert_GC0_66_len : checkRowsLen 30 GC0_66 = true := by decide
private lemma cert_GD_66_len : checkRowsLen 30 GD_66 = true := by decide
private lemma cert_HD0_66_len : checkRowsLen 30 HD0_66 = true := by decide
private lemma cert_HD1_66_len : checkRowsLen 30 HD1_66 = true := by decide

private lemma cert_GC0_66_qc :
    checkQTRows F2.v0 F2.add F2.mul F2.v1 15 (by decide : 0 < 15)
      [.v1, .v1]
      [.v1, .v1, .v1, .v1, .v0, .v1, .v0, .v1]
      []
      GC0_66 PC0_66 QC0_66 = true := by decide

private lemma cert_GD_66_qc :
    checkQTRows F2.v0 F2.add F2.mul F2.v1 15 (by decide : 0 < 15)
      [.v1]
      [.v1, .v0, .v0, .v1, .v1, .v1, .v0, .v1]
      [.v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1]
      GD_66 PD_66 QD_66 = true := by decide

private lemma cert_pivD_66 : checkPivRows F2.v0 F2.v1 30 GD_66 pivD_66 = true := by decide
private lemma cert_pivC0_66 : checkPivRows F2.v0 F2.v1 30 GC0_66 pivC0_66 = true := by decide
private lemma cert_pivC1_66 : checkPivRows F2.v0 F2.v1 30 GC1_66 pivC1_66 = true := by decide
private lemma cert_pivHD0_66 : checkPivRows F2.v0 F2.v1 30 HD0_66 pivHD0_66 = true := by decide
private lemma cert_pivHD1_66 : checkPivRows F2.v0 F2.v1 30 HD1_66 pivHD1_66 = true := by decide

private lemma cert_npC0_66 : checkNonPivs 30 nonPivsC0_66 pivC0_66 = true := by decide
private lemma cert_npC1_66 : checkNonPivs 30 nonPivsC1_66 pivC1_66 = true := by decide
private lemma cert_npHD0_66 : checkNonPivs 30 nonPivsHD0_66 pivHD0_66 = true := by decide
private lemma cert_npHD1_66 : checkNonPivs 30 nonPivsHD1_66 pivHD1_66 = true := by decide

private lemma cert_disjC_66 : pivC0_66.all (fun p ↦ !(p ∈ pivC1_66)) = true := by decide
private lemma cert_disjHD_66 : pivHD0_66.all (fun p ↦ !(p ∈ pivHD1_66)) = true := by decide

private lemma cert_uC_66_lc :
    listEqZ F2.v0 uC_66 (listLinComb 30 F2.v0 F2.add F2.mul cuC_66 GC0_66) = true := by decide
private lemma cert_uC_66_len : uC_66.length = 30 := by decide
private lemma cert_uC_66_wt : listWeightA F2.isNz uC_66 = 8 := by decide

private lemma cert_uD_66_rows : ∀ r ∈ [uD_66], r.length = 30 := by decide
private lemma cert_uD_66_orth :
    checkOrthRows F2.v0 F2.isNz F2.add F2.mul GD_66 [uD_66] = true := by decide
private lemma cert_uD_66_len : uD_66.length = 30 := by decide
private lemma cert_uD_66_wt : listWeightA F2.isNz uD_66 = 8 := by decide

private lemma cert_pairC0_66 :
    checkRowsPair F2.isNz F2.add F2.mul nzF2 8 GC0_66 = true := by decide

private lemma cert_pairC1_66 :
    checkRowsPair F2.isNz F2.add F2.mul nzF2 8 GC1_66 = true := by decide

private lemma cert_pairHD0_66 :
    checkRowsPair F2.isNz F2.add F2.mul nzF2 8 HD0_66 = true := by decide

private lemma cert_pairHD1_66 :
    checkRowsPair F2.isNz F2.add F2.mul nzF2 8 HD1_66 = true := by decide

private lemma checkTripleC0_66 :
    checkTripleRows F2.isNz F2.add F2.mul nzF2 5 (sliceCols .v0 nonPivsC0_66 GC0_66) = true := by
  decide

private lemma checkTripleC1_66 :
    checkTripleRows F2.isNz F2.add F2.mul nzF2 5 (sliceCols .v0 nonPivsC1_66 GC1_66) = true := by
  decide

private lemma checkTripleHD0_66 :
    checkTripleRows F2.isNz F2.add F2.mul nzF2 5 (sliceCols .v0 nonPivsHD0_66 HD0_66) = true := by
  decide

private lemma checkTripleHD1_66 :
    checkTripleRows F2.isNz F2.add F2.mul nzF2 5 (sliceCols .v0 nonPivsHD1_66 HD1_66) = true := by
  decide

private lemma ex66_g12_exp :
    ((X + 1 : (ZMod 2)[X]) * (X ^ 6 + X ^ 5 + X ^ 2 + 1)) =
      X ^ 7 + X ^ 5 + X ^ 3 + X ^ 2 + X + 1 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  linear_combination (X ^ 6) * h2

private lemma ex66_f22_exp :
    ((X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) * (X ^ 4 + X + 1) *
        (X ^ 4 + X ^ 3 + 1) * (X ^ 2 + X + 1)) =
      X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 +
        X ^ 4 + X ^ 3 + X ^ 2 + X + 1 :=
  ex65_f22_exp

private lemma ex66_compl :
    let g₁₁ : (ZMod 2)[X] := X + 1
    let g₁₂ : (ZMod 2)[X] := X ^ 7 + X ^ 5 + X ^ 3 + X ^ 2 + X + 1
    let g₂₂ : (ZMod 2)[X] := X ^ 15 - 1
    let f₁₁ : (ZMod 2)[X] := 1
    let f₁₂ : (ZMod 2)[X] := X ^ 7 + X ^ 5 + X ^ 4 + X ^ 3 + 1
    let f₂₂ : (ZMod 2)[X] :=
      X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 +
        X ^ 4 + X ^ 3 + X ^ 2 + X + 1
    IsQCIndexTwoNormalForm 15 g₁₁ g₁₂ g₂₂ ∧
      IsQCIndexTwoNormalForm 15 f₁₁ f₁₂ f₂₂ ∧
      IsCompl (qcIndexTwoCode (ZMod 2) 15 g₁₁ g₁₂ g₂₂)
        (qcIndexTwoCode (ZMod 2) 15 f₁₁ f₁₂ f₂₂) ∧
      Module.finrank (ZMod 2) (qcIndexTwoCode (ZMod 2) 15 g₁₁ g₁₂ g₂₂) = 14 ∧
      Module.finrank (ZMod 2) (qcIndexTwoCode (ZMod 2) 15 f₁₁ f₁₂ f₂₂) = 16 := by
  intro g₁₁ g₁₂ g₂₂ f₁₁ f₁₂ f₂₂
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  let g₂₂' : (ZMod 2)[X] := f₂₂
  have hg₂₂_eq : g₁₁ * g₂₂' = g₂₂ := by
    dsimp [g₁₁, g₂₂', f₂₂, g₂₂]; linear_combination (
      X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 +
      X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * h2
  have hqg₁₁ : g₁₁ * g₂₂' = X ^ 15 - 1 := by simpa [g₂₂] using hg₂₂_eq
  have hqg₂₂ : g₂₂ * 1 = X ^ 15 - 1 := by dsimp [g₂₂]; ring
  have hqgm : g₁₁ * g₂₂ * (X ^ 6 + X ^ 5 + X ^ 2 + 1) = (X ^ 15 - 1) * g₁₂ := by
    dsimp [g₁₁, g₂₂, g₁₂]; linear_combination (X ^ 21 - X ^ 6) * h2
  have hqf₁₁ : f₁₁ * (X ^ 15 - 1) = X ^ 15 - 1 := by dsimp [f₁₁]; ring
  have hqf₂₂ : f₂₂ * (X + 1) = X ^ 15 - 1 := by
    dsimp [f₂₂]; linear_combination (
      X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 +
      X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * h2
  have hqfm : f₁₁ * f₂₂ * (X ^ 8 + X ^ 7 + X ^ 6 + X ^ 3 + X + 1) = (X ^ 15 - 1) * f₁₂ := by
    dsimp [f₁₁, f₁₂, f₂₂]; linear_combination (
      X ^ 21 + X ^ 20 + X ^ 19 + X ^ 18 + 2 * X ^ 17 + 2 * X ^ 16 + 2 * X ^ 15 + 3 * X ^ 14 +
      3 * X ^ 13 + 3 * X ^ 12 + 3 * X ^ 11 + 3 * X ^ 10 + 3 * X ^ 9 + 3 * X ^ 8 + 3 * X ^ 7 +
      2 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 + X ^ 2 + X + 1) * h2
  have hnf_g : IsQCIndexTwoNormalForm 15 g₁₁ g₁₂ g₂₂ :=
    isQCIndexTwoNormalForm_of_witnesses _ _ _ 7 15 hqg₁₁ hqg₂₂ hqgm
      (by dsimp [g₁₂]; compute_degree!) (by dsimp [g₂₂]; compute_degree!) (by decide)
  have hnf_f : IsQCIndexTwoNormalForm 15 f₁₁ f₁₂ f₂₂ :=
    isQCIndexTwoNormalForm_of_witnesses _ _ _ 7 14 hqf₁₁ hqf₂₂ hqfm
      (by dsimp [f₁₂]; compute_degree!) (by dsimp [f₂₂]; compute_degree!) (by decide)
  have hI : polyGcd f₁₁ g₁₁ = 1 := polyGcd_eq_one_of_bezout 1 0 (by dsimp [f₁₁]; ring)
  have hg_cop : polyGcd 1 g₂₂' = 1 := polyGcd_eq_one_of_bezout 1 0 (by ring)
  have hf_cop : polyGcd 1 f₂₂ = 1 := polyGcd_eq_one_of_bezout 1 0 (by ring)
  have hprod_f : (1 * 1 * f₂₂) * g₁₁ = X ^ 15 - 1 := by
    rw [one_mul, one_mul]; dsimp [g₁₁]; exact hqf₂₂
  have hprod_g : (g₁₁ * 1 * g₂₂') * 1 = X ^ 15 - 1 := by
    rw [mul_one, mul_one]; exact hqg₁₁
  have hIV : polyGcd (polyGcd g₂₂' f₂₂) (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1 :=
    polyGcd3_eq_one_of_bezout 0 (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)
      (X ^ 10 + X ^ 7 + X ^ 6 + X ^ 2 + 1) (by
        dsimp [g₁₁, f₁₂, f₁₁, g₁₂, f₂₂]; linear_combination (
          X ^ 18 + X ^ 17 + 2 * X ^ 16 + 3 * X ^ 15 + 4 * X ^ 14 + 3 * X ^ 13 + 3 * X ^ 12 +
          4 * X ^ 11 + 4 * X ^ 10 + 2 * X ^ 9 + 3 * X ^ 8 + 3 * X ^ 7 + 4 * X ^ 6 + 3 * X ^ 5 +
          3 * X ^ 4 + 2 * X ^ 3 + X ^ 2 + X) * h2)
  have hcompl := isCompl_qcIndexTwoCode_of_witnesses (by decide : ((15 : ℕ) : ZMod 2) ≠ 0)
    ⟨_, hqg₁₁.symm⟩ ⟨_, hqg₂₂.symm⟩ ⟨_, hqgm.symm⟩ ⟨_, hqf₁₁.symm⟩ ⟨_, hqf₂₂.symm⟩ ⟨_, hqfm.symm⟩
    (by dsimp [g₁₁]; monicity!) monic_one (by dsimp [g₂₂', f₂₂]; monicity!)
    monic_one monic_one (by dsimp [f₂₂]; monicity!)
    (mul_one _) hg₂₂_eq (one_mul _) (one_mul _) hI hg_cop hf_cop hprod_f hprod_g hIV
  have hdimC : Module.finrank (ZMod 2) (qcIndexTwoCode (ZMod 2) 15 g₁₁ g₁₂ g₂₂) = 14 := by
    rw [finrank_qcIndexTwoCode_of_normalForm hnf_g,
      show g₁₁.natDegree = 1 by dsimp [g₁₁]; compute_degree!,
      show g₂₂.natDegree = 15 by dsimp [g₂₂]; compute_degree!]
  have hdimD : Module.finrank (ZMod 2) (qcIndexTwoCode (ZMod 2) 15 f₁₁ f₁₂ f₂₂) = 16 := by
    rw [finrank_qcIndexTwoCode_of_normalForm hnf_f,
      show f₁₁.natDegree = 0 by dsimp [f₁₁]; compute_degree!,
      show f₂₂.natDegree = 14 by dsimp [f₂₂]; compute_degree!]
  exact ⟨hnf_g, hnf_f, hcompl, hdimC, hdimD⟩

private lemma ex66_hdC
    (hdimC : Module.finrank (ZMod 2) (qcIndexTwoCode (ZMod 2) 15 (X + 1)
      (X ^ 7 + X ^ 5 + X ^ 3 + X ^ 2 + X + 1) (X ^ 15 - 1)) = 14) :
    Set.hammingMinDist ((qcIndexTwoCode (ZMod 2) 15 (X + 1)
      (X ^ 7 + X ^ 5 + X ^ 3 + X ^ 2 + X + 1) (X ^ 15 - 1) :
        LinearCode (ZMod 2) (Fin (15 * 2))) : Set (Fin (15 * 2) → ZMod 2)) = 8 := by
  obtain ⟨hinj2, hsurj2, hnz2, hadd2, hmul2, hmem_nz2⟩ := F2_props
  have hGC0_row : ∀ r ∈ GC0_66, r.length = 30 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp cert_GC0_66_len r hr)
  have hGC0_mem : ∀ r ∈ GC0_66, listVec F2.v0 F2.dec 30 r ∈
      qcIndexTwoCode (ZMod 2) 15 (X + 1) (X ^ 7 + X ^ 5 + X ^ 3 + X ^ 2 + X + 1)
        (X ^ 15 - 1) := by
    refine mem_qcIndexTwoCode_of_qtRows (by decide : 0 < 15) F2.v0 F2.dec F2.add F2.mul F2.v1
      rfl rfl hadd2 hmul2 [.v1, .v1] [.v1, .v1, .v1, .v1, .v0, .v1, .v0, .v1] []
      ⟨0, by simp only [listToPoly_cons, listToPoly_nil, F2.dec_v1, map_one, mul_zero,
        add_zero]; ring⟩
      ⟨0, by simp only [listToPoly_cons, listToPoly_nil, F2.dec_v0, F2.dec_v1, map_zero, map_one,
        mul_zero, add_zero]; ring⟩
      ⟨-1, by simp⟩
      GC0_66 PC0_66 QC0_66 ?_
    exact cert_GC0_66_qc
  have hGC1 := mem_of_checkLinCombRows 30 F2.v0 F2.dec F2.add F2.mul rfl hadd2 hmul2 GC0_66
    hGC0_row hGC0_mem GC1_66 TC1_66 cert_GC1_66_lc
  have huC_mem : listVec F2.v0 F2.dec 30 uC_66 ∈ _ :=
    mem_of_listLinComb 30 F2.v0 F2.dec F2.add F2.mul rfl hadd2 hmul2 GC0_66 hGC0_row hGC0_mem
      cuC_66 uC_66 cert_uC_66_lc
  exact hammingMinDist_twoDisjointTriple F2.v0 F2.v1 F2.dec F2.isNz F2.add F2.mul nzF2 rfl rfl
    hinj2 hsurj2 hnz2 hadd2 hmul2 hmem_nz2 hdimC
    GC0_66 rfl hGC0_row hGC0_mem pivC0_66 nonPivsC0_66 cert_pivC0_66 cert_npC0_66
    GC1_66 rfl (fun r hr ↦ (hGC1 r hr).1) (fun r hr ↦ (hGC1 r hr).2) pivC1_66 nonPivsC1_66
    cert_pivC1_66 cert_npC1_66 cert_disjC_66 uC_66 cert_uC_66_len huC_mem cert_uC_66_wt
    cert_pairC0_66 checkTripleC0_66 cert_pairC1_66 checkTripleC1_66

private lemma ex66_hdD
    (hdimD : Module.finrank (ZMod 2) (qcIndexTwoCode (ZMod 2) 15 1
      (X ^ 7 + X ^ 5 + X ^ 4 + X ^ 3 + 1)
      (X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 +
        X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) = 16) :
    Set.hammingMinDist (((qcIndexTwoCode (ZMod 2) 15 1 (X ^ 7 + X ^ 5 + X ^ 4 + X ^ 3 + 1)
      (X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 +
        X ^ 4 + X ^ 3 + X ^ 2 + X + 1)).euclideanDual :
        LinearCode (ZMod 2) (Fin (15 * 2))) : Set (Fin (15 * 2) → ZMod 2)) = 8 := by
  have hdimDp : Module.finrank (ZMod 2) (qcIndexTwoCode (ZMod 2) 15 1
      (X ^ 7 + X ^ 5 + X ^ 4 + X ^ 3 + 1)
      (X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 +
        X ^ 4 + X ^ 3 + X ^ 2 + X + 1)).euclideanDual = 14 := by
    have h := Submodule.finrank_add_finrank_euclideanDual (qcIndexTwoCode (ZMod 2) 15 1
      (X ^ 7 + X ^ 5 + X ^ 4 + X ^ 3 + 1)
      (X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 +
        X ^ 4 + X ^ 3 + X ^ 2 + X + 1))
    rw [hdimD, Fintype.card_fin] at h; omega
  obtain ⟨hinj2, hsurj2, hnz2, hadd2, hmul2, hmem_nz2⟩ := F2_props
  have hGD_row : ∀ r ∈ GD_66, r.length = 30 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp cert_GD_66_len r hr)
  have hHD0_row : ∀ r ∈ HD0_66, r.length = 30 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp cert_HD0_66_len r hr)
  have hHD1_row : ∀ r ∈ HD1_66, r.length = 30 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp cert_HD1_66_len r hr)
  have hGD_mem : ∀ r ∈ GD_66, listVec F2.v0 F2.dec 30 r ∈
      qcIndexTwoCode (ZMod 2) 15 1 (X ^ 7 + X ^ 5 + X ^ 4 + X ^ 3 + 1)
        (X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 +
          X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by
    refine mem_qcIndexTwoCode_of_qtRows (by decide : 0 < 15) F2.v0 F2.dec F2.add F2.mul F2.v1
      rfl rfl hadd2 hmul2 [.v1] [.v1, .v0, .v0, .v1, .v1, .v1, .v0, .v1]
      [.v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1, .v1]
      ⟨0, by simp only [listToPoly_cons, listToPoly_nil, F2.dec_v1, map_one, mul_zero,
        add_zero]; ring⟩
      ⟨0, by simp only [listToPoly_cons, listToPoly_nil, F2.dec_v0, F2.dec_v1, map_zero, map_one,
        mul_zero, add_zero]; ring⟩
      ⟨0, by simp only [listToPoly_cons, listToPoly_nil, F2.dec_v1, map_one, mul_zero,
        add_zero]; ring⟩
      GD_66 PD_66 QD_66 ?_
    exact cert_GD_66_qc
  have hHD0_mem := mem_euclideanDual_of_checkOrthRows F2.v0 F2.v1 F2.dec F2.isNz F2.add F2.mul rfl
    rfl hnz2 hadd2 hmul2 hdimD GD_66 rfl hGD_row hGD_mem pivD_66 cert_pivD_66 HD0_66 hHD0_row
    cert_HD0_66_orth
  have hHD1_mem := mem_euclideanDual_of_checkOrthRows F2.v0 F2.v1 F2.dec F2.isNz F2.add F2.mul rfl
    rfl hnz2 hadd2 hmul2 hdimD GD_66 rfl hGD_row hGD_mem pivD_66 cert_pivD_66 HD1_66 hHD1_row
    cert_HD1_66_orth
  have huD_mem : listVec F2.v0 F2.dec 30 uD_66 ∈ _ :=
    mem_euclideanDual_of_checkOrthRows F2.v0 F2.v1 F2.dec F2.isNz F2.add F2.mul rfl rfl hnz2 hadd2
      hmul2 hdimD GD_66 rfl hGD_row hGD_mem pivD_66 cert_pivD_66 [uD_66] cert_uD_66_rows
      cert_uD_66_orth uD_66 List.mem_cons_self
  exact hammingMinDist_twoDisjointTriple F2.v0 F2.v1 F2.dec F2.isNz F2.add F2.mul nzF2 rfl rfl
    hinj2 hsurj2 hnz2 hadd2 hmul2 hmem_nz2 hdimDp
    HD0_66 rfl hHD0_row hHD0_mem pivHD0_66 nonPivsHD0_66 cert_pivHD0_66 cert_npHD0_66
    HD1_66 rfl hHD1_row hHD1_mem pivHD1_66 nonPivsHD1_66 cert_pivHD1_66 cert_npHD1_66
    cert_disjHD_66 uD_66 cert_uD_66_len huD_mem cert_uD_66_wt cert_pairHD0_66
    checkTripleHD0_66 cert_pairHD1_66 checkTripleHD1_66

/-- **Example 6.6**: Over $\mathbb{F}_2$ (`ZMod 2`) with $m = 15$, the index-2 quasi-cyclic codes
$C$ and $D$ of length $30$ generated by $(g_{11}, g_{12}), (0, g_{22})$ and
$(f_{11}, f_{12}), (0, f_{22})$ form a linear complementary pair of dimensions $14$ and $16$, with
$d(C) = 8$, $d(D^\perp) = 8$, and optimal security parameter $d_{\mathrm{LCP}}(C, D) = 8$. -/
theorem example_qc_f2_len30_dim14 :
    let g₁₁ : (ZMod 2)[X] := X + 1
    let g₁₂ : (ZMod 2)[X] := (X + 1) * (X ^ 6 + X ^ 5 + X ^ 2 + 1)
    let g₂₂ : (ZMod 2)[X] := X ^ 15 - 1
    let f₁₁ : (ZMod 2)[X] := 1
    let f₁₂ : (ZMod 2)[X] := X ^ 7 + X ^ 5 + X ^ 4 + X ^ 3 + 1
    let f₂₂ : (ZMod 2)[X] :=
      (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * (X ^ 4 + X + 1) * (X ^ 4 + X ^ 3 + 1) * (X ^ 2 + X + 1)
    let C := qcIndexTwoCode (ZMod 2) 15 g₁₁ g₁₂ g₂₂
    let D := qcIndexTwoCode (ZMod 2) 15 f₁₁ f₁₂ f₂₂
    IsQuasiCyclicCode 2 C ∧
      IsQuasiCyclicCode 2 D ∧
      IsQCIndexTwoNormalForm 15 g₁₁ g₁₂ g₂₂ ∧
      IsQCIndexTwoNormalForm 15 f₁₁ f₁₂ f₂₂ ∧
      IsCompl C D ∧
      Module.finrank (ZMod 2) C = 14 ∧
      Module.finrank (ZMod 2) D = 16 ∧
      Set.hammingMinDist (C : Set (Fin (15 * 2) → ZMod 2)) = 8 ∧
      Set.hammingMinDist (D.euclideanDual : Set (Fin (15 * 2) → ZMod 2)) = 8 ∧
      lcpSecurityParam C D = 8 := by
  intro g₁₁ g₁₂ g₂₂ f₁₁ f₁₂ f₂₂ codeC codeD
  have hg₁₂_exp : g₁₂ = _ := ex66_g12_exp
  have hf₂₂_exp : f₂₂ = _ := ex66_f22_exp
  obtain ⟨hnf_g, hnf_f, hcompl, hdimC, hdimD⟩ := ex66_compl
  rw [← hg₁₂_exp] at hnf_g hcompl hdimC
  rw [← hf₂₂_exp] at hnf_f hcompl hdimD
  have hdC : Set.hammingMinDist (codeC : Set (Fin (15 * 2) → ZMod 2)) = 8 := by
    dsimp [codeC]; rw [hg₁₂_exp]; exact ex66_hdC (by rw [← hg₁₂_exp]; exact hdimC)
  have hdD : Set.hammingMinDist (codeD.euclideanDual : Set (Fin (15 * 2) → ZMod 2)) = 8 := by
    dsimp [codeD]; rw [hf₂₂_exp]; exact ex66_hdD (by rw [← hf₂₂_exp]; exact hdimD)
  refine ⟨isQuasiCyclicCode_qcIndexTwoCode g₁₁ g₁₂ g₂₂,
    isQuasiCyclicCode_qcIndexTwoCode f₁₁ f₁₂ f₂₂, hnf_g, hnf_f, hcompl, hdimC, hdimD,
    hdC, hdD, ?_⟩
  rw [lcpSecurityParam_def, hdC, hdD, min_self]

/-! ### Example 6.7: Length-$42$, dimension-$11$ binary quasi-cyclic LCP -/

private def GC0_67 : List (List F2) := mkMat F2.fromNat
  [
   [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1,
     1, 1, 1, 0, 1, 0, 0, 0, 1, 1],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1,
     1, 1, 1, 1, 1, 1, 0, 1, 0, 1],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0,
     1, 1, 1, 0, 1, 1, 1, 1, 1, 0],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1,
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0,
     1, 1, 0, 1, 0, 0, 1, 1, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0,
     1, 1, 0, 0, 0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1,
     1, 0, 1, 1, 0, 1, 0, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0,
     1, 1, 0, 1, 1, 0, 0, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0,
     1, 1, 1, 1, 1, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1,
     1, 0, 1, 0, 0, 0, 1, 1, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0,
     0, 1, 0, 1, 0, 1, 1, 0, 1, 1]]
private def PC0_67 : List (List F2) := mkMat F2.fromNat
  [[1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 1, 1, 1],
   [0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
   [0, 0, 1, 0, 1, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
   [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1],
   [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1],
   [0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1]]
private def QC0_67 : List (List F2) := mkMat F2.fromNat
  [[], [], [], [], [], [], [], [], [], [], []]
private def GD_67 : List (List F2) := mkMat F2.fromNat
  [
   [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
     0, 0, 0, 1, 1, 1, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
     0, 1, 1, 1, 0, 0, 1, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     1, 0, 0, 0, 0, 1, 1, 1, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     1, 0, 0, 1, 1, 1, 0, 0, 1, 0],
   [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 1, 0, 0, 0, 0, 1, 1, 1],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
     0, 0, 1, 1, 1, 0, 1, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 1, 1, 0, 0, 1, 1, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     1, 0, 0, 0, 1, 1, 1, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
     0, 1, 1, 0, 1, 0, 1, 1, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 1, 0, 0, 1, 1, 0, 1, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
     1, 0, 0, 0, 0, 1, 1, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
     0, 0, 0, 0, 1, 1, 1, 1, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     1, 1, 0, 0, 1, 1, 1, 1, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
     1, 1, 1, 1, 0, 0, 0, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
     0, 0, 1, 0, 1, 1, 1, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     1, 1, 0, 1, 0, 0, 1, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     1, 1, 1, 0, 0, 1, 0, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
     0, 1, 0, 0, 0, 1, 1, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 1, 0, 1, 0, 1, 1, 1, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
     1, 0, 0, 0, 1, 1, 0, 1, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
     0, 1, 1, 0, 0, 1, 1, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
     1, 0, 1, 1, 1, 1, 1, 1, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     1, 1, 1, 1, 0, 1, 1, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0,
     1, 1, 0, 1, 1, 1, 0, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
     0, 1, 0, 1, 0, 0, 1, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
     1, 1, 0, 1, 1, 0, 0, 1, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
     0, 1, 1, 1, 1, 0, 1, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0,
     0, 1, 0, 0, 0, 1, 0, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
     0, 1, 1, 1, 0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0,
     1, 1, 1, 0, 0, 0, 1, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
     1, 0, 1, 1, 1, 0, 0, 0, 1, 1]]
private def PD_67 : List (List F2) := mkMat F2.fromNat
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1],
   [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1],
   [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1]]
private def QD_67 : List (List F2) := mkMat F2.fromNat
  [[1, 1, 1, 0, 1, 0, 1, 1, 1], [0, 1, 1, 0, 0, 1, 0, 0, 1], [0, 1, 1, 1, 0, 1, 0, 1, 1, 1],
   [0, 0, 1, 1, 0, 0, 1, 0, 0, 1], [1, 0, 0, 1, 0, 0, 0, 1, 1, 1], [0, 1, 0, 1, 1, 0, 0, 1, 1],
   [0, 1, 1, 0, 1, 1, 0, 0, 1, 1], [0, 0, 1, 0, 1, 1, 0, 0, 1, 1],
   [1, 1, 1, 1, 1, 0, 0, 1, 1, 1], [0, 0, 1, 1, 0, 0, 1, 0, 0, 1],
   [0, 0, 1, 1, 1, 1, 0, 0, 0, 1], [0, 1, 0, 1, 1, 0, 0, 1, 1], [0, 0, 1, 1, 1, 0, 1],
   [0, 1, 0, 0, 1, 0, 0, 0, 0, 1], [1, 1, 1, 1, 0, 1, 1, 0, 1], [],
   [1, 1, 1, 1, 0, 1, 0, 0, 0, 1], [0, 1, 1, 0, 0, 1, 0, 0, 1], [0, 1, 0, 1, 1, 1, 1],
   [1, 1, 0, 1, 1, 0, 0, 1, 1, 1], [0, 1, 0, 0, 1, 0, 1, 1, 1], [0, 0, 1, 0, 1, 1, 0, 0, 0, 1],
   [1, 0, 1, 0, 1, 0, 1, 0, 1, 1], [1, 1, 0, 1, 1, 0, 0, 1, 1], [0, 1, 1, 1, 0, 0, 0, 1, 0, 1],
   [1, 1, 1, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 1, 1, 0, 0, 1], [1, 0, 1, 1, 1, 1, 1, 0, 0, 1],
   [1, 0, 0, 0, 0, 0, 0, 1, 0, 1], [1, 0, 0, 1, 0, 0, 0, 0, 1], [0, 1, 0, 0, 1, 0, 0, 0, 0, 1]]
private def HD0_67 : List (List F2) := mkMat F2.fromNat
  [
   [1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1,
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0,
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1,
     0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
   [1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1,
     0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1,
     0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
   [0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0,
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   [0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
   [0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1,
     0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
private def pivC0_67 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
private def pivD_67 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
    27, 28, 29, 31]
private def pivHD0_67 : List ℕ := [30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41]
private def uC_67 : List F2 :=
  mkVec F2.fromNat [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0,
    1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1]
private def cuC_67 : List F2 := mkVec F2.fromNat [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def uD_67 : List F2 :=
  mkVec F2.fromNat [1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0,
    1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private lemma cert_GC0_67_len : checkRowsLen 42 GC0_67 = true := by decide
private lemma cert_GD_67_len : checkRowsLen 42 GD_67 = true := by decide
private lemma cert_HD0_67_len : checkRowsLen 42 HD0_67 = true := by decide

private lemma cert_GC0_67_qc :
    checkQTRows F2.v0 F2.add F2.mul F2.v1 21 (by decide : 0 < 21)
      [.v1, .v0, .v1, .v0, .v1, .v0, .v1, .v1, .v0, .v0, .v1]
      [.v1, .v0, .v0, .v1, .v1, .v0, .v0, .v0, .v0, .v1, .v0, .v0, .v1, .v0, .v0, .v1, .v1,
       .v0, .v1, .v1, .v1] [] GC0_67 PC0_67 QC0_67 = true := by decide

private lemma cert_GD_67_qc :
    checkQTRows F2.v0 F2.add F2.mul F2.v1 21 (by decide : 0 < 21)
      [.v1] [.v1, .v1, .v0, .v1, .v0, .v0, .v1, .v0, .v0, .v1]
      [.v1, .v0, .v1, .v0, .v0, .v0, .v0, .v1, .v1, .v0, .v0, .v1]
      GD_67 PD_67 QD_67 = true := by decide

private lemma cert_HD0_67_orth :
    checkOrthRows F2.v0 F2.isNz F2.add F2.mul GD_67 HD0_67 = true := by decide

private lemma cert_pivD_67 : checkPivRows F2.v0 F2.v1 42 GD_67 pivD_67 = true := by decide
private lemma cert_pivC0_67 : checkPivRows F2.v0 F2.v1 42 GC0_67 pivC0_67 = true := by decide
private lemma cert_pivHD0_67 : checkPivRows F2.v0 F2.v1 42 HD0_67 pivHD0_67 = true := by decide

private lemma cert_uC_67_lc :
    listEqZ F2.v0 uC_67 (listLinComb 42 F2.v0 F2.add F2.mul cuC_67 GC0_67) = true := by decide
private lemma cert_uC_67_len : uC_67.length = 42 := by decide
private lemma cert_uC_67_wt : listWeightA F2.isNz uC_67 = 16 := by decide

private lemma cert_uD_67_rows : ∀ r ∈ [uD_67], r.length = 42 := by decide
private lemma cert_uD_67_orth :
    checkOrthRows F2.v0 F2.isNz F2.add F2.mul GD_67 [uD_67] = true := by decide
private lemma cert_uD_67_len : uD_67.length = 42 := by decide
private lemma cert_uD_67_wt : listWeightA F2.isNz uD_67 = 16 := by decide

private lemma checkMonicSpan_cons_f2 (d : ℕ) (r : List F2) (rs : List (List F2))
    (h1 : checkAllComb F2.isNz F2.add F2.mul allF2 d r rs = true)
    (h2 : checkMonicSpan F2.isNz F2.add F2.mul allF2 d rs = true) :
    checkMonicSpan F2.isNz F2.add F2.mul allF2 d (r :: rs) = true :=
  (Bool.and_eq_true _ _).mpr ⟨h1, h2⟩

private lemma checkAllComb_cons_f2 (d : ℕ) (acc r : List F2) (rs : List (List F2))
    (h0 : checkAllComb F2.isNz F2.add F2.mul allF2 d
      (listMulAdd F2.add F2.mul .v0 acc r) rs = true)
    (h1 : checkAllComb F2.isNz F2.add F2.mul allF2 d
      (listMulAdd F2.add F2.mul .v1 acc r) rs = true) :
    checkAllComb F2.isNz F2.add F2.mul allF2 d acc (r :: rs) = true :=
  (Bool.and_eq_true _ _).mpr ⟨h0, (Bool.and_eq_true _ _).mpr ⟨h1, rfl⟩⟩

private def f2S1 (a : F2) (acc r : List F2) : List F2 := listMulAdd F2.add F2.mul a acc r
private def f2S2 (a b : F2) (acc r0 r1 : List F2) : List F2 := f2S1 b (f2S1 a acc r0) r1
private def f2S3 (a b c : F2) (acc r0 r1 r2 : List F2) : List F2 :=
  f2S1 c (f2S2 a b acc r0 r1) r2

private lemma checkAllComb_split2_f2 (d : ℕ) (acc r0 r1 : List F2) (rs : List (List F2))
    (h00 : checkAllComb F2.isNz F2.add F2.mul allF2 d (f2S2 .v0 .v0 acc r0 r1) rs = true)
    (h01 : checkAllComb F2.isNz F2.add F2.mul allF2 d (f2S2 .v0 .v1 acc r0 r1) rs = true)
    (h10 : checkAllComb F2.isNz F2.add F2.mul allF2 d (f2S2 .v1 .v0 acc r0 r1) rs = true)
    (h11 : checkAllComb F2.isNz F2.add F2.mul allF2 d (f2S2 .v1 .v1 acc r0 r1) rs = true) :
    checkAllComb F2.isNz F2.add F2.mul allF2 d acc (r0 :: r1 :: rs) = true :=
  checkAllComb_cons_f2 d acc r0 (r1 :: rs)
    (checkAllComb_cons_f2 d _ r1 rs h00 h01) (checkAllComb_cons_f2 d _ r1 rs h10 h11)

private lemma checkAllComb_split3_f2 (d : ℕ) (acc r0 r1 r2 : List F2) (rs : List (List F2))
    (h000 : checkAllComb F2.isNz F2.add F2.mul allF2 d (f2S3 .v0 .v0 .v0 acc r0 r1 r2) rs = true)
    (h001 : checkAllComb F2.isNz F2.add F2.mul allF2 d (f2S3 .v0 .v0 .v1 acc r0 r1 r2) rs = true)
    (h010 : checkAllComb F2.isNz F2.add F2.mul allF2 d (f2S3 .v0 .v1 .v0 acc r0 r1 r2) rs = true)
    (h011 : checkAllComb F2.isNz F2.add F2.mul allF2 d (f2S3 .v0 .v1 .v1 acc r0 r1 r2) rs = true)
    (h100 : checkAllComb F2.isNz F2.add F2.mul allF2 d (f2S3 .v1 .v0 .v0 acc r0 r1 r2) rs = true)
    (h101 : checkAllComb F2.isNz F2.add F2.mul allF2 d (f2S3 .v1 .v0 .v1 acc r0 r1 r2) rs = true)
    (h110 : checkAllComb F2.isNz F2.add F2.mul allF2 d (f2S3 .v1 .v1 .v0 acc r0 r1 r2) rs = true)
    (h111 : checkAllComb F2.isNz F2.add F2.mul allF2 d (f2S3 .v1 .v1 .v1 acc r0 r1 r2) rs = true) :
    checkAllComb F2.isNz F2.add F2.mul allF2 d acc (r0 :: r1 :: r2 :: rs) = true :=
  checkAllComb_cons_f2 d acc r0 (r1 :: r2 :: rs)
    (checkAllComb_split2_f2 d _ r1 r2 rs h000 h001 h010 h011)
    (checkAllComb_split2_f2 d _ r1 r2 rs h100 h101 h110 h111)

private def spanC67 (a : List F2) : Bool :=
  checkAllComb F2.isNz F2.add F2.mul allF2 16 a (GC0_67.drop 4)

private lemma c67_000 : spanC67 (f2S3 .v0 .v0 .v0 GC0_67[0]! GC0_67[1]! GC0_67[2]! GC0_67[3]!) =
    true := by decide
private lemma c67_001 : spanC67 (f2S3 .v0 .v0 .v1 GC0_67[0]! GC0_67[1]! GC0_67[2]! GC0_67[3]!) =
    true := by decide
private lemma c67_010 : spanC67 (f2S3 .v0 .v1 .v0 GC0_67[0]! GC0_67[1]! GC0_67[2]! GC0_67[3]!) =
    true := by decide
private lemma c67_011 : spanC67 (f2S3 .v0 .v1 .v1 GC0_67[0]! GC0_67[1]! GC0_67[2]! GC0_67[3]!) =
    true := by decide
private lemma c67_100 : spanC67 (f2S3 .v1 .v0 .v0 GC0_67[0]! GC0_67[1]! GC0_67[2]! GC0_67[3]!) =
    true := by decide
private lemma c67_101 : spanC67 (f2S3 .v1 .v0 .v1 GC0_67[0]! GC0_67[1]! GC0_67[2]! GC0_67[3]!) =
    true := by decide
private lemma c67_110 : spanC67 (f2S3 .v1 .v1 .v0 GC0_67[0]! GC0_67[1]! GC0_67[2]! GC0_67[3]!) =
    true := by decide
private lemma c67_111 : spanC67 (f2S3 .v1 .v1 .v1 GC0_67[0]! GC0_67[1]! GC0_67[2]! GC0_67[3]!) =
    true := by decide

private lemma c67_1_00 : spanC67 (f2S2 .v0 .v0 GC0_67[1]! GC0_67[2]! GC0_67[3]!) = true := by
  decide
private lemma c67_1_01 : spanC67 (f2S2 .v0 .v1 GC0_67[1]! GC0_67[2]! GC0_67[3]!) = true := by
  decide
private lemma c67_1_10 : spanC67 (f2S2 .v1 .v0 GC0_67[1]! GC0_67[2]! GC0_67[3]!) = true := by
  decide
private lemma c67_1_11 : spanC67 (f2S2 .v1 .v1 GC0_67[1]! GC0_67[2]! GC0_67[3]!) = true := by
  decide

private lemma c67_2_0 : spanC67 (f2S1 .v0 GC0_67[2]! GC0_67[3]!) = true := by decide
private lemma c67_2_1 : spanC67 (f2S1 .v1 GC0_67[2]! GC0_67[3]!) = true := by decide
private lemma c67_3 : spanC67 GC0_67[3]! = true := by decide
private lemma c67_tail :
    checkMonicSpan F2.isNz F2.add F2.mul allF2 16 (GC0_67.drop 4) = true := by decide

private lemma checkSpanC_67 :
    checkMonicSpan F2.isNz F2.add F2.mul allF2 16 GC0_67 = true :=
  checkMonicSpan_cons_f2 16 _ _
    (checkAllComb_split3_f2 16 _ _ _ _ _ c67_000 c67_001 c67_010 c67_011
      c67_100 c67_101 c67_110 c67_111)
    (checkMonicSpan_cons_f2 16 _ _
      (checkAllComb_split2_f2 16 _ _ _ _ c67_1_00 c67_1_01 c67_1_10 c67_1_11)
      (checkMonicSpan_cons_f2 16 _ _
        (checkAllComb_cons_f2 16 _ _ _ c67_2_0 c67_2_1)
        (checkMonicSpan_cons_f2 16 _ _ c67_3 c67_tail)))

private def spanHD67 (a : List F2) : Bool :=
  checkAllComb F2.isNz F2.add F2.mul allF2 16 a (HD0_67.drop 4)

private lemma hd67_000 : spanHD67 (f2S3 .v0 .v0 .v0 HD0_67[0]! HD0_67[1]! HD0_67[2]! HD0_67[3]!) =
    true := by decide
private lemma hd67_001 : spanHD67 (f2S3 .v0 .v0 .v1 HD0_67[0]! HD0_67[1]! HD0_67[2]! HD0_67[3]!) =
    true := by decide
private lemma hd67_010 : spanHD67 (f2S3 .v0 .v1 .v0 HD0_67[0]! HD0_67[1]! HD0_67[2]! HD0_67[3]!) =
    true := by decide
private lemma hd67_011 : spanHD67 (f2S3 .v0 .v1 .v1 HD0_67[0]! HD0_67[1]! HD0_67[2]! HD0_67[3]!) =
    true := by decide
private lemma hd67_100 : spanHD67 (f2S3 .v1 .v0 .v0 HD0_67[0]! HD0_67[1]! HD0_67[2]! HD0_67[3]!) =
    true := by decide
private lemma hd67_101 : spanHD67 (f2S3 .v1 .v0 .v1 HD0_67[0]! HD0_67[1]! HD0_67[2]! HD0_67[3]!) =
    true := by decide
private lemma hd67_110 : spanHD67 (f2S3 .v1 .v1 .v0 HD0_67[0]! HD0_67[1]! HD0_67[2]! HD0_67[3]!) =
    true := by decide
private lemma hd67_111 : spanHD67 (f2S3 .v1 .v1 .v1 HD0_67[0]! HD0_67[1]! HD0_67[2]! HD0_67[3]!) =
    true := by decide

private lemma hd67_1_00 : spanHD67 (f2S2 .v0 .v0 HD0_67[1]! HD0_67[2]! HD0_67[3]!) = true := by
  decide
private lemma hd67_1_01 : spanHD67 (f2S2 .v0 .v1 HD0_67[1]! HD0_67[2]! HD0_67[3]!) = true := by
  decide
private lemma hd67_1_10 : spanHD67 (f2S2 .v1 .v0 HD0_67[1]! HD0_67[2]! HD0_67[3]!) = true := by
  decide
private lemma hd67_1_11 : spanHD67 (f2S2 .v1 .v1 HD0_67[1]! HD0_67[2]! HD0_67[3]!) = true := by
  decide

private lemma hd67_2_0 : spanHD67 (f2S1 .v0 HD0_67[2]! HD0_67[3]!) = true := by decide
private lemma hd67_2_1 : spanHD67 (f2S1 .v1 HD0_67[2]! HD0_67[3]!) = true := by decide
private lemma hd67_3 : spanHD67 HD0_67[3]! = true := by decide
private lemma hd67_tail :
    checkMonicSpan F2.isNz F2.add F2.mul allF2 16 (HD0_67.drop 4) = true := by decide

private lemma checkSpanHD_67 :
    checkMonicSpan F2.isNz F2.add F2.mul allF2 16 HD0_67 = true :=
  checkMonicSpan_cons_f2 16 _ _
    (checkAllComb_split3_f2 16 _ _ _ _ _ hd67_000 hd67_001 hd67_010 hd67_011
      hd67_100 hd67_101 hd67_110 hd67_111)
    (checkMonicSpan_cons_f2 16 _ _
      (checkAllComb_split2_f2 16 _ _ _ _ hd67_1_00 hd67_1_01 hd67_1_10 hd67_1_11)
      (checkMonicSpan_cons_f2 16 _ _
        (checkAllComb_cons_f2 16 _ _ _ hd67_2_0 hd67_2_1)
        (checkMonicSpan_cons_f2 16 _ _ hd67_3 hd67_tail)))

private lemma ex67_g11_exp :
    ((X + 1 : (ZMod 2)[X]) * (X ^ 3 + X ^ 2 + 1) * (X ^ 6 + X ^ 4 + X ^ 2 + X + 1)) =
      X ^ 10 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 2 + 1 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  linear_combination (
    X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 + X ^ 2 + X) * h2

private lemma ex67_g12_exp :
    ((X + 1 : (ZMod 2)[X]) ^ 3 * (X ^ 3 + X ^ 2 + 1) ^ 2 * (X ^ 5 + X ^ 2 + 1) *
        (X ^ 6 + X ^ 4 + X ^ 2 + X + 1)) =
      X ^ 20 + X ^ 19 + X ^ 18 + X ^ 16 + X ^ 15 + X ^ 12 + X ^ 9 + X ^ 4 + X ^ 3 + 1 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  linear_combination (
    2 * X ^ 19 + 5 * X ^ 18 + 9 * X ^ 17 + 14 * X ^ 16 + 21 * X ^ 15 + 30 * X ^ 14 +
    40 * X ^ 13 + 47 * X ^ 12 + 53 * X ^ 11 + 57 * X ^ 10 + 56 * X ^ 9 + 53 * X ^ 8 +
    47 * X ^ 7 + 38 * X ^ 6 + 28 * X ^ 5 + 18 * X ^ 4 + 10 * X ^ 3 + 5 * X ^ 2 + 2 * X) * h2

private lemma ex67_f22_exp :
    ((X ^ 2 + X + 1 : (ZMod 2)[X]) * (X ^ 3 + X + 1) *
        (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 2 + 1)) =
      X ^ 11 + X ^ 8 + X ^ 7 + X ^ 2 + 1 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  linear_combination (
    X ^ 10 + 2 * X ^ 9 + 2 * X ^ 8 + 3 * X ^ 7 + 3 * X ^ 6 + 3 * X ^ 5 + 2 * X ^ 4 +
    2 * X ^ 3 + X ^ 2 + X) * h2

private lemma ex67_compl :
    let g₁₁ : (ZMod 2)[X] := X ^ 10 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 2 + 1
    let g₁₂ : (ZMod 2)[X] :=
      X ^ 20 + X ^ 19 + X ^ 18 + X ^ 16 + X ^ 15 + X ^ 12 + X ^ 9 + X ^ 4 + X ^ 3 + 1
    let g₂₂ : (ZMod 2)[X] := X ^ 21 - 1
    let f₁₁ : (ZMod 2)[X] := 1
    let f₁₂ : (ZMod 2)[X] := X ^ 9 + X ^ 6 + X ^ 3 + X + 1
    let f₂₂ : (ZMod 2)[X] := X ^ 11 + X ^ 8 + X ^ 7 + X ^ 2 + 1
    IsQCIndexTwoNormalForm 21 g₁₁ g₁₂ g₂₂ ∧
      IsQCIndexTwoNormalForm 21 f₁₁ f₁₂ f₂₂ ∧
      IsCompl (qcIndexTwoCode (ZMod 2) 21 g₁₁ g₁₂ g₂₂)
        (qcIndexTwoCode (ZMod 2) 21 f₁₁ f₁₂ f₂₂) ∧
      Module.finrank (ZMod 2) (qcIndexTwoCode (ZMod 2) 21 g₁₁ g₁₂ g₂₂) = 11 ∧
      Module.finrank (ZMod 2) (qcIndexTwoCode (ZMod 2) 21 f₁₁ f₁₂ f₂₂) = 31 := by
  intro g₁₁ g₁₂ g₂₂ f₁₁ f₁₂ f₂₂
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  have hg₂₂_eq : g₁₁ * f₂₂ = g₂₂ := by
    dsimp [g₁₁, f₂₂, g₂₂]; linear_combination (
      X ^ 18 + X ^ 17 + X ^ 15 + X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 +
      X ^ 7 + X ^ 6 + X ^ 4 + X ^ 2 + 1) * h2
  have hqg₁₁ : g₁₁ * f₂₂ = X ^ 21 - 1 := by simpa [g₂₂] using hg₂₂_eq
  have hqg₂₂ : g₂₂ * 1 = X ^ 21 - 1 := by dsimp [g₂₂]; ring
  have hqgm : g₁₁ * g₂₂ * (X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 +
    1) = (X ^ 21 - 1) * g₁₂ := by
    dsimp [g₁₁, g₁₂, g₂₂]; linear_combination (
      X ^ 38 + X ^ 37 + X ^ 36 + 2 * X ^ 35 + 2 * X ^ 34 + 2 * X ^ 33 + 2 * X ^ 32 + 3 * X ^ 31 +
      2 * X ^ 30 + 2 * X ^ 29 + 2 * X ^ 28 + 2 * X ^ 27 + X ^ 26 + X ^ 25 + X ^ 23 - X ^ 17 -
      X ^ 16 - X ^ 15 - 2 * X ^ 14 - 2 * X ^ 13 - 2 * X ^ 12 - 2 * X ^ 11 - 3 * X ^ 10 -
      2 * X ^ 9 - 2 * X ^ 8 - 2 * X ^ 7 - 2 * X ^ 6 - X ^ 5 - X ^ 4 - X ^ 2) * h2
  have hqf₁₁ : f₁₁ * (X ^ 21 - 1) = X ^ 21 - 1 := by dsimp [f₁₁]; ring
  have hqf₂₂ : f₂₂ * g₁₁ = X ^ 21 - 1 := by rw [mul_comm]; exact hqg₁₁
  have hqfm : f₁₁ * f₂₂ * (X ^ 19 + X ^ 15 + X ^ 13 + X ^ 12 + X ^ 10 + X ^ 7 + X ^ 4 + X ^ 2 + X +
    1) = (X ^ 21 - 1) * f₁₂ := by
    dsimp [f₁₁, f₁₂, f₂₂]; linear_combination (
      X ^ 26 + X ^ 23 + X ^ 21 + X ^ 20 + X ^ 19 + X ^ 18 + X ^ 17 + 2 * X ^ 15 + X ^ 14 +
      X ^ 13 + 2 * X ^ 12 + X ^ 11 + X ^ 10 + 2 * X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 3 +
      X ^ 2 + X + 1) * h2
  have hnf_g : IsQCIndexTwoNormalForm 21 g₁₁ g₁₂ g₂₂ :=
    isQCIndexTwoNormalForm_of_witnesses _ _ _ 20 21 hqg₁₁ hqg₂₂ hqgm
      (by dsimp [g₁₂]; compute_degree!) (by dsimp [g₂₂]; compute_degree!) (by decide)
  have hnf_f : IsQCIndexTwoNormalForm 21 f₁₁ f₁₂ f₂₂ :=
    isQCIndexTwoNormalForm_of_witnesses _ _ _ 9 11 hqf₁₁ hqf₂₂ hqfm
      (by dsimp [f₁₂]; compute_degree!) (by dsimp [f₂₂]; compute_degree!) (by decide)
  have hI : polyGcd f₁₁ g₁₁ = 1 := polyGcd_eq_one_of_bezout 1 0 (by dsimp [f₁₁]; ring)
  have hg_cop : polyGcd 1 f₂₂ = 1 := polyGcd_eq_one_of_bezout 1 0 (by ring)
  have hf_cop : polyGcd 1 f₂₂ = 1 := polyGcd_eq_one_of_bezout 1 0 (by ring)
  have hprod_f : (1 * 1 * f₂₂) * g₁₁ = X ^ 21 - 1 := by
    rw [one_mul, one_mul, mul_comm]; exact hqg₁₁
  have hprod_g : (g₁₁ * 1 * f₂₂) * 1 = X ^ 21 - 1 := by rw [mul_one, mul_one]; exact hqg₁₁
  have hIV : polyGcd (polyGcd f₂₂ f₂₂) (g₁₁ * f₁₂ - g₁₂ * f₁₁) = 1 :=
    polyGcd3_eq_one_of_bezout 0
      (X ^ 18 + X ^ 17 + X ^ 16 + X ^ 15 + X ^ 14 + X ^ 13 + X ^ 10 + X ^ 8 + X ^ 6 + X ^ 5 +
        X ^ 3 + X ^ 2 + 1)
      (X ^ 9 + X ^ 8 + X ^ 6 + X ^ 4 + X ^ 2) (by
        dsimp [f₁₂, f₁₁, g₁₁, g₁₂, f₂₂]; linear_combination (
          2 * X ^ 25 + X ^ 24 + X ^ 23 + 2 * X ^ 22 + 3 * X ^ 21 + 2 * X ^ 20 + 5 * X ^ 19 +
          4 * X ^ 18 + 6 * X ^ 17 + 6 * X ^ 16 + 7 * X ^ 15 + 6 * X ^ 14 + 6 * X ^ 13 +
          5 * X ^ 12 + 5 * X ^ 11 + 5 * X ^ 10 + 4 * X ^ 9 + 3 * X ^ 8 + 3 * X ^ 7 + X ^ 6 +
          2 * X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2) * h2)
  have hcompl := isCompl_qcIndexTwoCode_of_witnesses (by decide : ((21 : ℕ) : ZMod 2) ≠ 0)
    ⟨_, hqg₁₁.symm⟩ ⟨_, hqg₂₂.symm⟩ ⟨_, hqgm.symm⟩ ⟨_, hqf₁₁.symm⟩ ⟨_, hqf₂₂.symm⟩ ⟨_, hqfm.symm⟩
    (by dsimp [g₁₁]; monicity!) monic_one (by dsimp [f₂₂]; monicity!)
    monic_one monic_one (by dsimp [f₂₂]; monicity!)
    (mul_one _) hg₂₂_eq (one_mul _) (one_mul _) hI hg_cop hf_cop hprod_f hprod_g hIV
  have hdimC : Module.finrank (ZMod 2) (qcIndexTwoCode (ZMod 2) 21 g₁₁ g₁₂ g₂₂) = 11 := by
    rw [finrank_qcIndexTwoCode_of_normalForm hnf_g,
      show g₁₁.natDegree = 10 by dsimp [g₁₁]; compute_degree!,
      show g₂₂.natDegree = 21 by dsimp [g₂₂]; compute_degree!]
  have hdimD : Module.finrank (ZMod 2) (qcIndexTwoCode (ZMod 2) 21 f₁₁ f₁₂ f₂₂) = 31 := by
    rw [finrank_qcIndexTwoCode_of_normalForm hnf_f,
      show f₁₁.natDegree = 0 by dsimp [f₁₁]; compute_degree!,
      show f₂₂.natDegree = 11 by dsimp [f₂₂]; compute_degree!]
  exact ⟨hnf_g, hnf_f, hcompl, hdimC, hdimD⟩

private lemma ex67_hdC
    (hdimC : Module.finrank (ZMod 2) (qcIndexTwoCode (ZMod 2) 21
      (X ^ 10 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 2 + 1)
      (X ^ 20 + X ^ 19 + X ^ 18 + X ^ 16 + X ^ 15 + X ^ 12 + X ^ 9 + X ^ 4 + X ^ 3 + 1)
      (X ^ 21 - 1)) = 11) :
    Set.hammingMinDist ((qcIndexTwoCode (ZMod 2) 21
      (X ^ 10 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 2 + 1)
      (X ^ 20 + X ^ 19 + X ^ 18 + X ^ 16 + X ^ 15 + X ^ 12 + X ^ 9 + X ^ 4 + X ^ 3 + 1)
      (X ^ 21 - 1) : LinearCode (ZMod 2) (Fin (21 * 2))) : Set (Fin (21 * 2) → ZMod 2)) = 16 := by
  obtain ⟨hinj2, hsurj2, hnz2, hadd2, hmul2, -⟩ := F2_props
  have hGC0_row : ∀ r ∈ GC0_67, r.length = 42 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp cert_GC0_67_len r hr)
  have hGC0_mem : ∀ r ∈ GC0_67, listVec F2.v0 F2.dec 42 r ∈
      qcIndexTwoCode (ZMod 2) 21 (X ^ 10 + X ^ 7 + X ^ 6 + X ^ 4 + X ^ 2 + 1)
        (X ^ 20 + X ^ 19 + X ^ 18 + X ^ 16 + X ^ 15 + X ^ 12 + X ^ 9 + X ^ 4 + X ^ 3 + 1)
        (X ^ 21 - 1) := by
    refine mem_qcIndexTwoCode_of_qtRows (by decide : 0 < 21) F2.v0 F2.dec F2.add F2.mul F2.v1
      rfl rfl hadd2 hmul2 [.v1, .v0, .v1, .v0, .v1, .v0, .v1, .v1, .v0, .v0, .v1]
      [.v1, .v0, .v0, .v1, .v1, .v0, .v0, .v0, .v0, .v1, .v0, .v0, .v1, .v0, .v0, .v1, .v1,
       .v0, .v1, .v1, .v1] []
      ⟨0, by simp only [listToPoly_cons, listToPoly_nil, F2.dec_v0, F2.dec_v1, map_zero, map_one,
        mul_zero, add_zero]; ring⟩
      ⟨0, by simp only [listToPoly_cons, listToPoly_nil, F2.dec_v0, F2.dec_v1, map_zero, map_one,
        mul_zero, add_zero]; ring⟩
      ⟨-1, by simp⟩
      GC0_67 PC0_67 QC0_67 ?_
    exact cert_GC0_67_qc
  have huC_mem : listVec F2.v0 F2.dec 42 uC_67 ∈ _ :=
    mem_of_listLinComb 42 F2.v0 F2.dec F2.add F2.mul rfl hadd2 hmul2 GC0_67 hGC0_row hGC0_mem
      cuC_67 uC_67 cert_uC_67_lc
  exact hammingMinDist_oneMatrix (by decide) F2.v0 F2.v1 F2.dec F2.isNz F2.add F2.mul allF2 rfl
    rfl hinj2 hsurj2 hnz2 hadd2 hmul2 mem_allF2 hdimC GC0_67 rfl hGC0_row hGC0_mem pivC0_67
    cert_pivC0_67 uC_67 cert_uC_67_len huC_mem cert_uC_67_wt checkSpanC_67

private lemma ex67_hdD
    (hdimD : Module.finrank (ZMod 2) (qcIndexTwoCode (ZMod 2) 21 1 (X ^ 9 + X ^ 6 + X ^ 3 + X + 1)
      (X ^ 11 + X ^ 8 + X ^ 7 + X ^ 2 + 1)) = 31) :
    Set.hammingMinDist (((qcIndexTwoCode (ZMod 2) 21 1 (X ^ 9 + X ^ 6 + X ^ 3 + X + 1)
      (X ^ 11 + X ^ 8 + X ^ 7 + X ^ 2 + 1)).euclideanDual :
        LinearCode (ZMod 2) (Fin (21 * 2))) : Set (Fin (21 * 2) → ZMod 2)) = 16 := by
  have hdimDp : Module.finrank (ZMod 2) (qcIndexTwoCode (ZMod 2) 21 1
      (X ^ 9 + X ^ 6 + X ^ 3 + X + 1) (X ^ 11 + X ^ 8 + X ^ 7 + X ^ 2 + 1)).euclideanDual =
      11 := by
    have h := Submodule.finrank_add_finrank_euclideanDual (qcIndexTwoCode (ZMod 2) 21 1
      (X ^ 9 + X ^ 6 + X ^ 3 + X + 1) (X ^ 11 + X ^ 8 + X ^ 7 + X ^ 2 + 1))
    rw [hdimD, Fintype.card_fin] at h; omega
  obtain ⟨hinj2, hsurj2, hnz2, hadd2, hmul2, -⟩ := F2_props
  have hGD_row : ∀ r ∈ GD_67, r.length = 42 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp cert_GD_67_len r hr)
  have hHD0_row : ∀ r ∈ HD0_67, r.length = 42 := fun r hr ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp cert_HD0_67_len r hr)
  have hGD_mem : ∀ r ∈ GD_67, listVec F2.v0 F2.dec 42 r ∈
      qcIndexTwoCode (ZMod 2) 21 1 (X ^ 9 + X ^ 6 + X ^ 3 + X + 1)
        (X ^ 11 + X ^ 8 + X ^ 7 + X ^ 2 + 1) := by
    refine mem_qcIndexTwoCode_of_qtRows (by decide : 0 < 21) F2.v0 F2.dec F2.add F2.mul F2.v1
      rfl rfl hadd2 hmul2 [.v1] [.v1, .v1, .v0, .v1, .v0, .v0, .v1, .v0, .v0, .v1]
      [.v1, .v0, .v1, .v0, .v0, .v0, .v0, .v1, .v1, .v0, .v0, .v1]
      ⟨0, by simp only [listToPoly_cons, listToPoly_nil, F2.dec_v1, map_one, mul_zero,
        add_zero]; ring⟩
      ⟨0, by simp only [listToPoly_cons, listToPoly_nil, F2.dec_v0, F2.dec_v1, map_zero, map_one,
        mul_zero, add_zero]; ring⟩
      ⟨0, by simp only [listToPoly_cons, listToPoly_nil, F2.dec_v0, F2.dec_v1, map_zero, map_one,
        mul_zero, add_zero]; ring⟩
      GD_67 PD_67 QD_67 ?_
    exact cert_GD_67_qc
  have hHD0_mem := mem_euclideanDual_of_checkOrthRows F2.v0 F2.v1 F2.dec F2.isNz F2.add F2.mul rfl
    rfl hnz2 hadd2 hmul2 hdimD GD_67 rfl hGD_row hGD_mem pivD_67 cert_pivD_67 HD0_67 hHD0_row
    cert_HD0_67_orth
  have huD_mem : listVec F2.v0 F2.dec 42 uD_67 ∈ _ :=
    mem_euclideanDual_of_checkOrthRows F2.v0 F2.v1 F2.dec F2.isNz F2.add F2.mul rfl rfl hnz2 hadd2
      hmul2 hdimD GD_67 rfl hGD_row hGD_mem pivD_67 cert_pivD_67 [uD_67] cert_uD_67_rows
      cert_uD_67_orth uD_67 List.mem_cons_self
  exact hammingMinDist_oneMatrix (by decide) F2.v0 F2.v1 F2.dec F2.isNz F2.add F2.mul allF2 rfl
    rfl hinj2 hsurj2 hnz2 hadd2 hmul2 mem_allF2 hdimDp HD0_67 rfl hHD0_row hHD0_mem pivHD0_67
    cert_pivHD0_67 uD_67 cert_uD_67_len huD_mem cert_uD_67_wt checkSpanHD_67

/-- **Example 6.7**: Over $\mathbb{F}_2$ (`ZMod 2`) with $m = 21$, the index-2 quasi-cyclic codes
$C$ and $D$ of length $42$ generated by $(g_{11}, g_{12}), (0, g_{22})$ and
$(f_{11}, f_{12}), (0, f_{22})$ form a linear complementary pair of dimensions $11$ and $31$, with
$d(C) = 16$, $d(D^\perp) = 16$, and optimal security parameter $d_{\mathrm{LCP}}(C, D) = 16$. -/
theorem example_qc_f2_len42_dim11 :
    let g₁₁ : (ZMod 2)[X] := (X + 1) * (X ^ 3 + X ^ 2 + 1) * (X ^ 6 + X ^ 4 + X ^ 2 + X + 1)
    let g₁₂ : (ZMod 2)[X] :=
      (X + 1) ^ 3 * (X ^ 3 + X ^ 2 + 1) ^ 2 * (X ^ 5 + X ^ 2 + 1) *
        (X ^ 6 + X ^ 4 + X ^ 2 + X + 1)
    let g₂₂ : (ZMod 2)[X] := X ^ 21 - 1
    let f₁₁ : (ZMod 2)[X] := 1
    let f₁₂ : (ZMod 2)[X] := X ^ 9 + X ^ 6 + X ^ 3 + X + 1
    let f₂₂ : (ZMod 2)[X] :=
      (X ^ 2 + X + 1) * (X ^ 3 + X + 1) * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 2 + 1)
    let C := qcIndexTwoCode (ZMod 2) 21 g₁₁ g₁₂ g₂₂
    let D := qcIndexTwoCode (ZMod 2) 21 f₁₁ f₁₂ f₂₂
    IsQuasiCyclicCode 2 C ∧
      IsQuasiCyclicCode 2 D ∧
      IsQCIndexTwoNormalForm 21 g₁₁ g₁₂ g₂₂ ∧
      IsQCIndexTwoNormalForm 21 f₁₁ f₁₂ f₂₂ ∧
      IsCompl C D ∧
      Module.finrank (ZMod 2) C = 11 ∧
      Module.finrank (ZMod 2) D = 31 ∧
      Set.hammingMinDist (C : Set (Fin (21 * 2) → ZMod 2)) = 16 ∧
      Set.hammingMinDist (D.euclideanDual : Set (Fin (21 * 2) → ZMod 2)) = 16 ∧
      lcpSecurityParam C D = 16 := by
  intro g₁₁ g₁₂ g₂₂ f₁₁ f₁₂ f₂₂ codeC codeD
  have hg₁₁_exp : g₁₁ = _ := ex67_g11_exp
  have hg₁₂_exp : g₁₂ = _ := ex67_g12_exp
  have hf₂₂_exp : f₂₂ = _ := ex67_f22_exp
  obtain ⟨hnf_g, hnf_f, hcompl, hdimC, hdimD⟩ := ex67_compl
  rw [← hg₁₁_exp, ← hg₁₂_exp] at hnf_g hcompl hdimC
  rw [← hf₂₂_exp] at hnf_f hcompl hdimD
  have hdC : Set.hammingMinDist (codeC : Set (Fin (21 * 2) → ZMod 2)) = 16 := by
    dsimp [codeC]; rw [hg₁₁_exp, hg₁₂_exp]
    exact ex67_hdC (by rw [← hg₁₁_exp, ← hg₁₂_exp]; exact hdimC)
  have hdD : Set.hammingMinDist (codeD.euclideanDual : Set (Fin (21 * 2) → ZMod 2)) = 16 := by
    dsimp [codeD]; rw [hf₂₂_exp]; exact ex67_hdD (by rw [← hf₂₂_exp]; exact hdimD)
  refine ⟨isQuasiCyclicCode_qcIndexTwoCode g₁₁ g₁₂ g₂₂,
    isQuasiCyclicCode_qcIndexTwoCode f₁₁ f₁₂ f₂₂, hnf_g, hnf_f, hcompl, hdimC, hdimD,
    hdC, hdD, ?_⟩
  rw [lcpSecurityParam_def, hdC, hdD, min_self]

end Papers.arxiv_2504_15231
