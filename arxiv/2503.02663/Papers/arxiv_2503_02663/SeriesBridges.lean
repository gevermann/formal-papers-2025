module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Serena and William J Buchanan,
   "Equivalence Classes Induced by Binary Tree Isomorphism -- Generating Functions",
   arXiv:2503.02663 (2025-03-04), https://arxiv.org/abs/2503.02663.
   Original paper copyright (c) 2025 David Serena and William J Buchanan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2503_02663.CombinatorialBridges
public import Papers.arxiv_2503_02663.SiblingParamElimination
public import Papers.arxiv_2503_02663.ThreeParamSeries
public import Papers.arxiv_2503_02663.TwoColorElimination

/-!
# Cross-Section Series Bridges (`S(x, y, 0) = L(x, y)` and `S(x, 1, z) = M(x, z)`)

This module links the generating functions across Sections 4, 5, and 6 of David Serena and
William J Buchanan, *Equivalence Classes Induced by Binary Tree Isomorphism -- Generating
Functions* (`arXiv:2503.02663v1`, https://arxiv.org/abs/2503.02663), under standard Lean axioms:

1. Evaluating the trivariate generating function `S(x, y, z)` (`threeParamSeries`) at `z = 0`
   recovers the bivariate sibling-parameter generating function `L(x, y)` (`siblingParamSeries`):
   `threeParamSeriesAtZZero = siblingParamSeries`, and evaluating `L(x, y)` at `y = 1` agrees
   with evaluating `S(x, y, z)` at `(y, z) = (1, 0)` (both equal `nonIsoBinaryTreeSeries`,
   `G(x)`).
2. Evaluating `S(x, y, z)` at `y = 1` recovers the bivariate two-color generating function
   `M(x, z)` (`twoColorNonIsoSeries` in `(x, z)`): `threeParamSeriesAtYOne = twoColorNonIsoSeries`.

## Main declarations

* `Papers.arxiv_2503_02663.threeParamSeriesAtZZero_eq_siblingParamSeries`
* `Papers.arxiv_2503_02663.threeParamSeriesAtYOne_eq_twoColorNonIsoSeries`
* `Papers.arxiv_2503_02663.threeParamSeriesAtYOneZZero_eq_siblingParamEvalY_one`
* `Papers.arxiv_2503_02663.threeParamSeriesAtYOneZZero_eq_twoColorSubstZero`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.02663v1`),
lines 1283–1301 connecting Eq. (56) to Eq. (7), Eq. (53), and Eq. (2).
-/

public section

namespace Papers.arxiv_2503_02663

/-- Evaluating the trivariate generating function `S(x, y, z)` at `z = 0`
(`threeParamSeriesAtZZero`) equals the bivariate sibling-parameter generating function `L(x, y)`
(`siblingParamSeries`). -/
theorem threeParamSeriesAtZZero_eq_siblingParamSeries :
    threeParamSeriesAtZZero = siblingParamSeries := by
  ext d
  rw [coeff_threeParamSeriesAtZZero, coeff_siblingParamSeries, threeParamCount_zero_color]

/-- Evaluating the trivariate generating function `S(x, y, z)` at `y = 1` (`threeParamSeriesAtYOne`)
equals the bivariate two-color generating function `M(x, z)` (`twoColorNonIsoSeries`). -/
theorem threeParamSeriesAtYOne_eq_twoColorNonIsoSeries :
    threeParamSeriesAtYOne = twoColorNonIsoSeries := by
  ext d
  rw [coeff_threeParamSeriesAtYOne, coeff_twoColorNonIsoSeries]
  exact_mod_cast sum_threeParamCount_siblings (d 0) (d 1)

/-- Evaluating `S(x, y, z)` at `(y, z) = (1, 0)` equals evaluating `L(x, y)` at `y = 1`. -/
theorem threeParamSeriesAtYOneZZero_eq_siblingParamEvalY_one :
    threeParamSeriesAtYOneZZero = siblingParamEvalY 1 := by
  rw [threeParamSeriesAtYOneZZero_eq_nonIsoBinaryTreeSeries,
    siblingParamEvalY_one_eq_nonIsoBinaryTreeSeries]

/-- Evaluating `S(x, y, z)` at `(y, z) = (1, 0)` equals evaluating `M(x, y)` at `y = 0`. -/
theorem threeParamSeriesAtYOneZZero_eq_twoColorSubstZero :
    threeParamSeriesAtYOneZZero =
      twoColorNonIsoSeries.subst ![PowerSeries.X, (0 : PowerSeries ℚ)] := by
  rw [threeParamSeriesAtYOneZZero_eq_nonIsoBinaryTreeSeries, twoColorNonIsoSeries_subst_zero]

end Papers.arxiv_2503_02663
