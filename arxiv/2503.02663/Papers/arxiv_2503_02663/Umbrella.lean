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
public import Papers.arxiv_2503_02663.Defs
public import Papers.arxiv_2503_02663.MvSeries
public import Papers.arxiv_2503_02663.OrderedTrees
public import Papers.arxiv_2503_02663.SeriesBridges
public import Papers.arxiv_2503_02663.SiblingParam
public import Papers.arxiv_2503_02663.SiblingParamElimination
public import Papers.arxiv_2503_02663.SiblingParamSeries
public import Papers.arxiv_2503_02663.ThreeParamSeries
public import Papers.arxiv_2503_02663.ThreeParamTrees
public import Papers.arxiv_2503_02663.TwoColorElimination
public import Papers.arxiv_2503_02663.TwoColorSeries
public import Papers.arxiv_2503_02663.TwoColorTrees

/-!
# Equivalence Classes Induced by Binary Tree Isomorphism -- Generating Functions

Public entry-point module for the formalization of David Serena and William J Buchanan,
*Equivalence Classes Induced by Binary Tree Isomorphism -- Generating Functions*,
`arXiv:2503.02663v1` (https://arxiv.org/abs/2503.02663, 2025-03-04), proved under standard Lean
axioms inside `namespace Papers.arxiv_2503_02663`.

## Modules

* `Papers.arxiv_2503_02663.Defs`: flip-isomorphism (`FlipIso`) on `BinaryTree α`, `countLabel`,
  `numNonIsoSiblings`, equivalence-class cardinality `2 ^ t.numNonIsoSiblings`, two-colored finite
  tree sets, and the `Quotient (flipSetoid α)` API.
* `Papers.arxiv_2503_02663.OrderedTrees`: Catalan ordered binary tree generating function `F(z)`,
  Wedderburn-Etherington numbers `B_n`, `Quotient (flipSetoid Unit)` cardinality, coupled series
  `H(s), I(s)`, and Etherington's functional equation `G(s) = 1 + (s / 2)(G(s)^2 + G(s^2))`.
* `Papers.arxiv_2503_02663.MvSeries`: degree-`≤ 15` expansions of `G(s)` and `G(s)^2`,
  multivariate positive formal square root `mvPosSqrt`, and row-finite power-series embeddings.
* `Papers.arxiv_2503_02663.SiblingParam`: two-parameter sibling counts `K_{n,ℓ}`, equivalence
  classes on `Quotient (flipSetoid Unit)`, base cases, Table 1 (`0 ≤ n ≤ 11`), row sums, and
  tightened summation bounds.
* `Papers.arxiv_2503_02663.SiblingParamSeries`: bivariate generating function `L(x, y)`, parity
  components `P, Q, R, P_0, P_1`, and their coupled polynomial functional equations.
* `Papers.arxiv_2503_02663.SiblingParamElimination`: formal-inverse and `mvPosSqrt` elimination,
  denominator note refutation, main bivariate functional equation Eq. (7), uniqueness,
  and specializations at `y = 1` and `y = 2`.
* `Papers.arxiv_2503_02663.TwoColorTrees`: two-colored counts `B_{n,k}`, parity recurrences,
  `Quotient (flipSetoid Bool)` bridge, color-flip symmetry, Table 2 (`0 ≤ n ≤ 10`), and tightened
  bounds.
* `Papers.arxiv_2503_02663.TwoColorSeries`: bivariate two-colored generating function `M(x, y)`,
  parity components, `y = 0` specializations, and coupled equations.
* `Papers.arxiv_2503_02663.TwoColorElimination`: quadratic and `mvPosSqrt` elimination (with
  factor-of-2 note refutations), formal-inverse formulas, main functional equation
  Eq. (53), and uniqueness.
* `Papers.arxiv_2503_02663.ThreeParamTrees`: three-parameter counts `K_{n,ℓ,c}`, `p, q, r` parity
  recurrences, `Quotient (flipSetoid Bool)` bridge, symmetry, weighted row sum, and Table 3
  (`0 ≤ n ≤ 8`).
* `Papers.arxiv_2503_02663.ThreeParamSeries`: trivariate generating function `S(x, y, z)`,
  8-octant decomposition, main functional equations Eq. (56) and Eq. (55),
  uniqueness, and specializations at `z = 0`, `y = 1`, and `(y, z) = (1, 0)` (with un-substituted
  `y` note witnesses).
* `Papers.arxiv_2503_02663.CombinatorialBridges`: manifestation lower bounds (`B_n ≥ 2` for
  `n > 2`), `H(s)` and `I(s)` series expansions (with `k = 1` note witness), and combinatorial
  identities `K_{n,ℓ,0} = K_{n,ℓ}` and `∑_{ℓ=0}^n K_{n,ℓ,c} = B_{n,c}`.
* `Papers.arxiv_2503_02663.SeriesBridges`: cross-section series identifications
  `S(x, y, 0) = L(x, y)` and `S(x, 1, z) = M(x, z)`.
-/

public section

namespace Papers.arxiv_2503_02663

end Papers.arxiv_2503_02663
