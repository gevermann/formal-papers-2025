module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Zhibin Du, "Determinants of
   Steiner Distance Hypermatrices", arXiv:2505.10501 (v1), https://arxiv.org/abs/2505.10501.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2505_10501.Defs

import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.FinCases
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Action of Steiner Distance Hypermatrices on the Zero-Sum Hyperplane (`arXiv:2505.10501v1`)

Formalizes Section 2 (`\label{sec:only_on_H}`, lines 65–202 of
`main.tex`) of Cooper & Du (`arXiv:2505.10501v1`) inside
`namespace Papers.arxiv_2505_10501`: centered cut vectors and dot-product invariance on
`zeroSumSubmodule V`, the tree edge-cut `k`-form identity, even/odd zero-sum corollaries, sharp
Waring rank bounds (`≤ |V| - 1`) with the `pathGraph 3` (`|V| = 3`, `k = 2`) counterexample
refuting `k - 1` over characteristic-zero fields (`ℝ` and `ℂ`), the explicit inverse of
`augCutCoordMatrix` and `Module.Basis` property of `{centeredCutVec hT r e}`, conditional strict
negative definiteness, multilinear diagonalization via Thomas polarization, and the normalized
affine positivity criterion.

## Main declarations

* `centeredCutVec_mem_zeroSumSubmodule`, `dotProduct_centeredCutVec_of_mem_zeroSumSubmodule`,
  `cutCoordMatrix_mulVec_apply`, `eval_steinerHypermatrix_eq_sum_cut`
* `eval_steinerHypermatrix_zeroSum_even`, `steinerZeroSumForm`,
  `hasWaringRankAtMost_steinerZeroSumForm`, `waringRank_steinerZeroSumForm_le`,
  `pathThreeQuadForm`, `pathThreeZeroSumParam`, `not_hasWaringRankAtMost_one_pathThree_quadForm`,
  `waringRank_pathThree_quadForm_eq_two`, `waringRank_steinerZeroSumForm_pathGraph_three`,
  `eval_steinerHypermatrix_zeroSum_odd`
* `augCutCoordMatrix_mul_augIncidenceMatrix`, `augIncidenceMatrix_mul_augCutCoordMatrix`,
  `isUnit_augCutCoordMatrix`, `centeredCutBasis`, `finrank_zeroSumSubmodule`
* `sum_univ_eq_add_sum_neighborFinset_edgeSide`, `isConditionallyStrictNegDef_steinerHypermatrix`,
  `isConditionallyNegDef_steinerHypermatrix`,
  `exists_mem_zeroSumSubmodule_eval_steinerHypermatrix_lt_zero`,
  `isConditionallyStrictNegDef_steinerHypermatrix_of_three_le_card`,
  `toMultilinearMap_steinerHypermatrix_eq_fwdDiffList`,
  `toMultilinearMap_steinerHypermatrix_zeroSum_even`,
  `eval_steinerHypermatrix_nonneg_iff_of_sum_eq_one`,
  `centeredCut_sum_eq_one_counterexample_pathGraph_three`

## Source correspondence

* `main.tex` (`arXiv:2505.10501v1`):
  * Lines 67, 107, 176: `centeredCutVec_mem_zeroSumSubmodule`,
    `dotProduct_centeredCutVec_of_mem_zeroSumSubmodule`, `centeredCutBasis`,
    `finrank_zeroSumSubmodule`.
  * Lines 70–95: `eval_steinerHypermatrix_eq_sum_cut`.
  * Lines 99–111: `eval_steinerHypermatrix_zeroSum_even`,
    `steinerZeroSumForm`, `hasWaringRankAtMost_steinerZeroSumForm`,
    `waringRank_steinerZeroSumForm_le`, `not_hasWaringRankAtMost_one_pathThree_quadForm`,
    `waringRank_pathThree_quadForm_eq_two`.
  * Lines 113–124: `eval_steinerHypermatrix_zeroSum_odd`.
  * Lines 134–146: `sum_univ_eq_add_sum_neighborFinset_edgeSide`,
    `isConditionallyStrictNegDef_steinerHypermatrix`,
    `isConditionallyStrictNegDef_steinerHypermatrix_of_three_le_card`.
  * Lines 158–163: `MultilinearMap.thomas_polarization` and
    `toMultilinearMap_steinerHypermatrix_eq_fwdDiffList`.
  * Lines 169–174: `augCutCoordMatrix_mul_augIncidenceMatrix`,
    `augIncidenceMatrix_mul_augCutCoordMatrix`, `isUnit_augCutCoordMatrix`.
  * Lines 179–191: `toMultilinearMap_steinerHypermatrix_zeroSum_even`.
  * Lines 197–201: `eval_steinerHypermatrix_nonneg_iff_of_sum_eq_one`,
    `centeredCut_sum_eq_one_counterexample_pathGraph_three`.

## Formalization Notes

1. In `\label{cor:diagonalform}` (line 104 of `arXiv:2505.10501v1`), the sum over `E(T)` has
   `|E(T)| = n - 1` summands rather than `k - 1`, giving Waring rank at most `n - 1`
   (`waringRank_steinerZeroSumForm_le`); for `T = pathGraph 3` (`n = 3`) and `k = 2`, the quadratic
   form `-2 (y_0^2 + y_1^2)` has Waring rank `2 > k - 1 = 1` over both `ℝ` and `ℂ`.
2. In lines 197–201 of `arXiv:2505.10501v1`, on the affine hyperplane `∑_i c_i = 1`, nonnegativity
   is governed by the uncentered cut sums `c ⬝ᵥ cutIndicator hT r e`
   (`eval_steinerHypermatrix_nonneg_iff_of_sum_eq_one`), which differ from `(P_T c)_e` by
   `|A(e)| / |V|` outside `zeroSumSubmodule V`
   (`centeredCut_sum_eq_one_counterexample_pathGraph_three`).
-/

public section

namespace Papers.arxiv_2505_10501

open SimpleGraph PaperLib
open scoped Matrix

/-! ### 1. Centered Cut Vectors and Dot-Product Invariance on `ℋ_V` -/

/-- Every centered cut vector `centeredCutVec hT r e` belongs to `zeroSumSubmodule V`. -/
theorem centeredCutVec_mem_zeroSumSubmodule {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (e : T.edgeFinset) :
    centeredCutVec hT r e ∈ zeroSumSubmodule V := by
  rw [mem_zeroSumSubmodule_iff]
  simp only [centeredCutVec_apply, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [mul_div_cancel₀ _
    (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Fintype.card_pos_iff.mpr ⟨r⟩))), sub_self]

/-- Dot product of any vector `c : V → ℝ` with `centeredCutVec hT r e`. -/
theorem dotProduct_centeredCutVec {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (e : T.edgeFinset) (c : V → ℝ) :
    c ⬝ᵥ centeredCutVec hT r e = c ⬝ᵥ cutIndicator hT r e -
      ((cutSet hT r e).card / (Fintype.card V : ℝ)) * (c ⬝ᵥ allOnesVec V) := by
  rw [centeredCutVec_def, dotProduct_sub, dotProduct_smul, smul_eq_mul]

/-- On `zeroSumSubmodule V`, `c ⬝ᵥ centeredCutVec hT r e` equals `c ⬝ᵥ cutIndicator hT r e`. -/
theorem dotProduct_centeredCutVec_of_mem_zeroSumSubmodule {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (e : T.edgeFinset) {c : V → ℝ}
    (hc : c ∈ zeroSumSubmodule V) :
    c ⬝ᵥ centeredCutVec hT r e = c ⬝ᵥ cutIndicator hT r e := by
  rw [dotProduct_centeredCutVec, dotProduct_allOnesVec, (mem_zeroSumSubmodule_iff c).mp hc,
    mul_zero, sub_zero]

/-- Entry `e` of `(cutCoordMatrix hT r).mulVec c` equals `c ⬝ᵥ centeredCutVec hT r e`. -/
@[simp]
theorem cutCoordMatrix_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (c : V → ℝ) (e : T.edgeFinset) :
    (cutCoordMatrix hT r).mulVec c e = c ⬝ᵥ centeredCutVec hT r e := by
  rw [Matrix.mulVec, funext (cutCoordMatrix_apply hT r e), dotProduct_comm]

/-! ### 2. Edge-Cut Formula, Parity Corollaries, and Sharp Waring Rank -/

private lemma sum_edgeSide_parent_child_eq_sub {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (e : T.edgeFinset)
    (c : V → ℝ) :
    (∑ v ∈ T.edgeSide (hT.treeParent r (edgeChild hT r e).1) (edgeChild hT r e).1, c v) =
      c ⬝ᵥ allOnesVec V - c ⬝ᵥ cutIndicator hT r e := by
  let w := edgeChild hT r e
  have hcompl : (cutSet hT r e)ᶜ = T.edgeSide (hT.treeParent r w.1) w.1 := by
    rw [cutSet_def]
    exact (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic
      (hT.adj_treeParent w.2).symm).compl_edgeSide hT.connected.preconnected
  have htot := Finset.sum_add_sum_compl (cutSet hT r e) c
  rw [hcompl] at htot
  rw [dotProduct_allOnesVec, dotProduct_cutIndicator]; linarith

/-- Edge-cut decomposition of `Hypermatrix.eval (T.steinerHypermatrix k) c` (`1 ≤ k`) for a finite
tree `T` rooted at `r` in terms of `c ⬝ᵥ allOnesVec V` and `c ⬝ᵥ cutIndicator hT r e`. -/
theorem eval_steinerHypermatrix_eq_sum_cut {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V) {k : ℕ} (hk : 1 ≤ k)
    (c : V → ℝ) :
    Hypermatrix.eval (T.steinerHypermatrix k : Hypermatrix k V ℝ) c = ∑ e : T.edgeFinset,
      ((c ⬝ᵥ allOnesVec V) ^ k - (c ⬝ᵥ cutIndicator hT r e) ^ k -
        (c ⬝ᵥ allOnesVec V - c ⬝ᵥ cutIndicator hT r e) ^ k) := by
  rw [hT.eval_steinerHypermatrix_eq_sum hk c, ← Finset.sum_coe_sort T.edgeFinset]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hedge : ((e : T.edgeFinset) : Sym2 V) =
      s(hT.treeParent r (edgeChild hT r e).1, (edgeChild hT r e).1) := by
    conv_lhs => rw [← treeParentEdgeEquiv_edgeChild hT r e]
    exact hT.treeParentEdgeEquiv_apply_coe r (edgeChild hT r e)
  rw [hedge, Sym2.lift_mk]; dsimp only
  rw [sum_edgeSide_parent_child_eq_sub hT r e c, ← cutSet_def, ← dotProduct_cutIndicator,
    ← dotProduct_allOnesVec]; ring

/-- For a finite tree `T`, even order `2 ≤ k`, and `c ∈ zeroSumSubmodule V`, the homogeneous form
of `T.steinerHypermatrix k` equals `-2 * ∑ e : T.edgeFinset, (c ⬝ᵥ centeredCutVec hT r e) ^ k`. -/
theorem eval_steinerHypermatrix_zeroSum_even {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V) {k : ℕ} (hk : 2 ≤ k)
    (hke : Even k) {c : V → ℝ} (hc : c ∈ zeroSumSubmodule V) :
    Hypermatrix.eval (T.steinerHypermatrix k : Hypermatrix k V ℝ) c =
      -2 * ∑ e : T.edgeFinset, (c ⬝ᵥ centeredCutVec hT r e) ^ k := by
  have hsum : c ⬝ᵥ allOnesVec V = 0 := by
    rw [dotProduct_allOnesVec]; exact (mem_zeroSumSubmodule_iff c).mp hc
  rw [eval_steinerHypermatrix_eq_sum_cut hT r (by omega : 1 ≤ k) c, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hsub : c ⬝ᵥ allOnesVec V - c ⬝ᵥ cutIndicator hT r e = -(c ⬝ᵥ cutIndicator hT r e) := by
    rw [hsum, zero_sub]
  rw [hsub, hsum, zero_pow (by omega : k ≠ 0), hke.neg_pow,
    ← dotProduct_centeredCutVec_of_mem_zeroSumSubmodule hT r e hc]; ring

/-- Diagonal degree-`k` homogeneous polynomial `-2 ∑_{e ∈ E(T)} X_e^k` in edge-cut coordinates. -/
noncomputable def steinerZeroSumForm {V : Type*} (T : SimpleGraph V) [Fintype T.edgeSet]
    (k : ℕ) : MvPolynomial T.edgeFinset ℝ :=
  ∑ e : T.edgeFinset, MvPolynomial.C (-2 : ℝ) * MvPolynomial.X e ^ k

theorem steinerZeroSumForm_def {V : Type*} (T : SimpleGraph V) [Fintype T.edgeSet] (k : ℕ) :
    steinerZeroSumForm T k =
      ∑ e : T.edgeFinset, MvPolynomial.C (-2 : ℝ) * MvPolynomial.X e ^ k := by rfl

/-- Evaluating `steinerZeroSumForm T k` at `(cutCoordMatrix hT r).mulVec c` for `2 ≤ k` even and
`c ∈ zeroSumSubmodule V` recovers `Hypermatrix.eval (T.steinerHypermatrix k) c`. -/
theorem eval_steinerZeroSumForm_of_mem_zeroSumSubmodule {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V) {k : ℕ} (hk : 2 ≤ k)
    (hke : Even k) {c : V → ℝ} (hc : c ∈ zeroSumSubmodule V) :
    MvPolynomial.eval ((cutCoordMatrix hT r).mulVec c) (steinerZeroSumForm T k) =
      Hypermatrix.eval (T.steinerHypermatrix k : Hypermatrix k V ℝ) c := by
  rw [steinerZeroSumForm_def, eval_steinerHypermatrix_zeroSum_even hT r hk hke hc, map_sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by
    simp only [map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X,
      cutCoordMatrix_mulVec_apply]

/-- `steinerZeroSumForm T k` has degree-`k` Waring rank at most `T.edgeFinset.card`. -/
theorem hasWaringRankAtMost_steinerZeroSumForm {V : Type*} (T : SimpleGraph V) [Fintype T.edgeSet]
    (k : ℕ) : MvPolynomial.HasWaringRankAtMost k T.edgeFinset.card (steinerZeroSumForm T k) := by
  have hsum :
      MvPolynomial.HasWaringRankAtMost k (∑ _ : T.edgeFinset, 1) (steinerZeroSumForm T k) := by
    rw [steinerZeroSumForm_def]
    exact MvPolynomial.HasWaringRankAtMost.sum Finset.univ fun e _ ↦
      MvPolynomial.hasWaringRankAtMost_one_of_isHomogeneous (MvPolynomial.isHomogeneous_X ℝ e) (-2)
  simpa [Fintype.card_coe] using hsum

/-- For any finite tree `T` on `V`, `steinerZeroSumForm T k` has degree-`k` Waring rank at most
`Fintype.card V - 1`. -/
theorem waringRank_steinerZeroSumForm_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (k : ℕ) :
    MvPolynomial.waringRank k (steinerZeroSumForm T k) ≤ Fintype.card V - 1 := by
  have hle := MvPolynomial.waringRank_le_of_hasWaringRankAtMost
    (hasWaringRankAtMost_steinerZeroSumForm T k)
  have hcard := hT.card_edgeFinset_add_one r; omega

/-- Binary quadratic form `-2 (X_0^2 + X_1^2)` representing `(pathGraph 3).steinerHypermatrix 2`
restricted to `zeroSumSubmodule (Fin 3)`. -/
noncomputable def pathThreeQuadForm (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  MvPolynomial.C (-2 : R) * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)

theorem pathThreeQuadForm_def (R : Type*) [CommRing R] :
    pathThreeQuadForm R =
      MvPolynomial.C (-2 : R) * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) := by rfl

/-- Linear parametrization `(y_0, y_1) ↦ (y_0, y_1 - y_0, -y_1)` of `zeroSumSubmodule (Fin 3)`. -/
def pathThreeZeroSumParam (y : Fin 2 → ℝ) : Fin 3 → ℝ := ![y 0, y 1 - y 0, -y 1]

theorem pathThreeZeroSumParam_def (y : Fin 2 → ℝ) :
    pathThreeZeroSumParam y = ![y 0, y 1 - y 0, -y 1] := by rfl

/-- `pathThreeZeroSumParam` surjects onto `zeroSumSubmodule (Fin 3)` and pulls back
`(pathGraph 3).steinerHypermatrix 2` to `pathThreeQuadForm ℝ`. -/
theorem eval_steinerHypermatrix_pathThreeZeroSumParam :
    (∀ y : Fin 2 → ℝ, pathThreeZeroSumParam y ∈ zeroSumSubmodule (Fin 3)) ∧
      (∀ c ∈ zeroSumSubmodule (Fin 3), ∃ y : Fin 2 → ℝ, pathThreeZeroSumParam y = c) ∧
      ∀ y : Fin 2 → ℝ,
        Hypermatrix.eval ((pathGraph 3).steinerHypermatrix 2 : Hypermatrix 2 (Fin 3) ℝ)
          (pathThreeZeroSumParam y) = MvPolynomial.eval y (pathThreeQuadForm ℝ) := by
  have hv0 : ∀ y : Fin 2 → ℝ, pathThreeZeroSumParam y 0 = y 0 := fun _ ↦ rfl
  have hv1 : ∀ y : Fin 2 → ℝ, pathThreeZeroSumParam y 1 = y 1 - y 0 := fun _ ↦ rfl
  have hv2 : ∀ y : Fin 2 → ℝ, pathThreeZeroSumParam y 2 = -y 1 := fun _ ↦ rfl
  refine ⟨fun y ↦ ?_, fun c hc ↦ ?_, fun y ↦ ?_⟩
  · rw [mem_zeroSumSubmodule_iff, Fin.sum_univ_three, hv0, hv1, hv2]; ring
  · rw [mem_zeroSumSubmodule_iff, Fin.sum_univ_three] at hc
    refine ⟨![c 0, -c 2], funext fun i ↦ ?_⟩
    rcases i with ⟨_ | _ | _ | n, hi⟩
    · exact hv0 ![c 0, -c 2]
    · rw [show (⟨1, hi⟩ : Fin 3) = 1 from rfl, hv1]; change -c 2 - c 0 = c 1; linarith
    · rw [show (⟨2, hi⟩ : Fin 3) = 2 from rfl, hv2]; change -(-c 2) = c 2; ring
    · omega
  · have hT3 : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
    have h01 : (pathGraph 3).dist 0 1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
    have h12 : (pathGraph 3).dist 1 2 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
    have h02 : (pathGraph 3).dist 0 2 = 2 := by
      have hadj01 : (pathGraph 3).Adj 0 1 := by decide
      have hadj12 : (pathGraph 3).Adj 1 2 := by decide
      have hle : (pathGraph 3).dist 0 2 ≤ 2 :=
        SimpleGraph.dist_le (Walk.cons hadj01 (Walk.cons hadj12 Walk.nil))
      have hne0 : (pathGraph 3).dist 0 2 ≠ 0 := fun h0 ↦
        absurd (hT3.connected.dist_eq_zero_iff.mp h0) (by decide)
      have hne1 : (pathGraph 3).dist 0 2 ≠ 1 := fun h1 ↦
        absurd (SimpleGraph.dist_eq_one_iff_adj.mp h1) (by decide)
      omega
    rw [Hypermatrix.eval_def, ← Equiv.sum_comp (finTwoArrowEquiv (Fin 3)).symm]
    simp_rw [steinerHypermatrix_two_eq_dist hT3.connected]
    simp only [Fintype.sum_prod_type, finTwoArrowEquiv_symm_apply, Fin.prod_univ_two,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, SimpleGraph.dist_self, h01,
      h12, h02, SimpleGraph.dist_comm.trans h01, SimpleGraph.dist_comm.trans h02,
      SimpleGraph.dist_comm.trans h12, hv0, hv1, hv2, pathThreeQuadForm_def, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, map_mul, MvPolynomial.eval_C, map_add, map_pow,
      MvPolynomial.eval_X]; ring

/-- Over any commutative ring `K` of characteristic zero (in particular `K = ℝ` and `K = ℂ`),
`pathThreeQuadForm K` does not have degree-`2` Waring rank at most `1`, refuting `k - 1`. -/
theorem not_hasWaringRankAtMost_one_pathThree_quadForm (K : Type*) [CommRing K] [CharZero K] :
    ¬ MvPolynomial.HasWaringRankAtMost 2 1 (pathThreeQuadForm K) := by
  rw [MvPolynomial.hasWaringRankAtMost_iff]
  rintro ⟨c, l, hl, hsum⟩
  have hlin : l 0 = (l 0).coeff (Finsupp.single 0 1) • MvPolynomial.X 0 +
      (l 0).coeff (Finsupp.single 1 1) • MvPolynomial.X 1 := by
    have hcomp := MvPolynomial.homogeneousComponent_one_eq_sum (l 0)
    rwa [MvPolynomial.homogeneousComponent_eq_self (hl 0), Fin.sum_univ_two] at hcomp
  set a : K := (l 0).coeff (Finsupp.single 0 1)
  set b : K := (l 0).coeff (Finsupp.single 1 1)
  have heq : MvPolynomial.C (c 0) * (a • MvPolynomial.X (0 : Fin 2) + b • MvPolynomial.X 1) ^ 2 =
      pathThreeQuadForm K := by simpa [hlin] using hsum
  have h10 : c 0 * a ^ 2 = -2 := by
    simpa [pathThreeQuadForm_def, smul_eq_mul] using congrArg (MvPolynomial.eval ![1, 0]) heq
  have h01 : c 0 * b ^ 2 = -2 := by
    simpa [pathThreeQuadForm_def, smul_eq_mul] using congrArg (MvPolynomial.eval ![0, 1]) heq
  have h11 : c 0 * (a + b) ^ 2 = -4 := by
    have h := congrArg (MvPolynomial.eval ![1, 1]) heq
    simp only [MvPolynomial.smul_eq_C_mul, pathThreeQuadForm_def, map_mul, MvPolynomial.eval_C,
      map_add, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    linear_combination h
  have h16 : (-16 : K) = 0 := by
    calc (-16 : K) = (-4 - (-2) - (-2)) ^ 2 - 4 * (-2) * (-2) := by norm_num
      _ = (c 0 * (a + b) ^ 2 - c 0 * a ^ 2 - c 0 * b ^ 2) ^ 2 -
            4 * (c 0 * a ^ 2) * (c 0 * b ^ 2) := by rw [h11, h10, h01]
      _ = 0 := by ring
  exact absurd h16 (by norm_num)

/-- Over any field `K` of characteristic zero (in particular `K = ℝ` and `K = ℂ`),
`pathThreeQuadForm K` has degree-`2` Waring rank `2 = 3 - 1 > 2 - 1`. -/
theorem waringRank_pathThree_quadForm_eq_two (K : Type*) [Field K] [CharZero K] :
    MvPolynomial.waringRank 2 (pathThreeQuadForm K) = 2 := by
  have h2 : MvPolynomial.HasWaringRankAtMost 2 2 (pathThreeQuadForm K) := by
    have hadd := (MvPolynomial.hasWaringRankAtMost_one_of_isHomogeneous
      (d := 2) (MvPolynomial.isHomogeneous_X K (0 : Fin 2)) (-2)).add
      (MvPolynomial.hasWaringRankAtMost_one_of_isHomogeneous
        (d := 2) (MvPolynomial.isHomogeneous_X K (1 : Fin 2)) (-2))
    rwa [← mul_add, ← pathThreeQuadForm_def] at hadd
  have hle := MvPolynomial.waringRank_le_of_hasWaringRankAtMost h2
  have hnot1 : ¬ MvPolynomial.waringRank 2 (pathThreeQuadForm K) ≤ 1 := by
    rw [MvPolynomial.waringRank_le_iff_of_exists ⟨2, h2⟩]
    exact not_hasWaringRankAtMost_one_pathThree_quadForm K
  omega

/-- On `T = pathGraph 3` at order `k = 2`, `steinerZeroSumForm (pathGraph 3) 2` has exact Waring
rank `2`, matching `Fintype.card (Fin 3) - 1 = 2` and exceeding `k - 1 = 1`. -/
theorem waringRank_steinerZeroSumForm_pathGraph_three :
    MvPolynomial.waringRank 2 (steinerZeroSumForm (pathGraph 3) 2) = 2 := by
  let eEdge : Fin 2 ≃ (pathGraph 3).edgeFinset :=
    ({ toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
       invFun := fun w ↦ w.1.pred w.2
       left_inv := fun i ↦ Fin.pred_succ i
       right_inv := fun w ↦ Subtype.ext (Fin.succ_pred w.1 w.2) } :
      Fin 2 ≃ {w : Fin 3 // w ≠ 0}).trans ((isTree_pathGraph_add_one 2).treeParentEdgeEquiv 0)
  have hren : MvPolynomial.rename eEdge (pathThreeQuadForm ℝ) =
      steinerZeroSumForm (pathGraph 3) 2 := by
    rw [steinerZeroSumForm_def, ← Equiv.sum_comp eEdge, Fin.sum_univ_two, pathThreeQuadForm_def,
      mul_add, map_add, map_mul, map_mul, MvPolynomial.rename_C, map_pow, map_pow,
      MvPolynomial.rename_X, MvPolynomial.rename_X]
  rw [← hren, MvPolynomial.waringRank_rename_equiv, waringRank_pathThree_quadForm_eq_two]

/-- For any finite tree `T`, odd order `1 ≤ k`, and `c ∈ zeroSumSubmodule V`, the homogeneous form
`Hypermatrix.eval (T.steinerHypermatrix k) c` vanishes identically. -/
theorem eval_steinerHypermatrix_zeroSum_odd {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ} (hk : 1 ≤ k) (hko : Odd k) {c : V → ℝ}
    (hc : c ∈ zeroSumSubmodule V) :
    Hypermatrix.eval (T.steinerHypermatrix k : Hypermatrix k V ℝ) c = 0 := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  have hsum : c ⬝ᵥ allOnesVec V = 0 := by
    rw [dotProduct_allOnesVec]; exact (mem_zeroSumSubmodule_iff c).mp hc
  rw [eval_steinerHypermatrix_eq_sum_cut hT r hk c]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  have hsub : c ⬝ᵥ allOnesVec V - c ⬝ᵥ cutIndicator hT r e = -(c ⬝ᵥ cutIndicator hT r e) := by
    rw [hsum, zero_sub]
  rw [hsub, hsum, zero_pow (by omega : k ≠ 0), hko.neg_pow]; ring

/-! ### 3. Explicit Inverse of `P'_T` and Centered Cut Basis of `ℋ_V` -/

private lemma augIncidenceMatrix_apply_ne_root_eq_sub {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r w : V} (hw : w ≠ r) (v : V) :
    augIncidenceMatrix hT r v w =
      (if v = w then (1 : ℝ) else 0) - (if v = hT.treeParent r w then 1 else 0) := by
  rw [augIncidenceMatrix_apply_ne_root hT hw v]
  have hpw : hT.treeParent r w ≠ w := (hT.isChild_treeParent hw).ne
  rcases eq_or_ne v w with rfl | hvw
  · simp [hpw.symm]
  · rcases eq_or_ne v (hT.treeParent r w) with rfl | hvp
    · simp [hpw]
    · simp [hvw, hvp]

/-- Right-inverse identity `augCutCoordMatrix hT r * augIncidenceMatrix hT r = 1`. -/
theorem augCutCoordMatrix_mul_augIncidenceMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V) :
    augCutCoordMatrix hT r * augIncidenceMatrix hT r = 1 := by
  ext u w; rw [Matrix.mul_apply, Matrix.one_apply]
  rcases eq_or_ne u r with rfl | hu
  · rcases eq_or_ne w u with rfl | hwu
    · simp_rw [augCutCoordMatrix_apply_root, augIncidenceMatrix_apply_root, one_mul]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ↓reduceIte]
      exact mul_one_div_cancel
        (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Fintype.card_pos_iff.mpr ⟨w⟩)))
    · simp_rw [augCutCoordMatrix_apply_root, one_mul,
        augIncidenceMatrix_apply_ne_root_eq_sub hT hwu, Finset.sum_sub_distrib]; simp [hwu.symm]
  · rcases eq_or_ne w r with rfl | hw
    · simp_rw [augCutCoordMatrix_apply_ne_root hT hu, augIncidenceMatrix_apply_root,
        ← Finset.sum_mul]
      rw [(mem_zeroSumSubmodule_iff _).mp
        (centeredCutVec_mem_zeroSumSubmodule hT w (hT.treeParentEdgeEquiv w ⟨u, hu⟩)), zero_mul,
        ite_eq_right hu]
    · simp_rw [augCutCoordMatrix_apply_ne_root hT hu,
        augIncidenceMatrix_apply_ne_root_eq_sub hT hw, mul_sub, Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero]
      rw [centeredCutVec_apply, centeredCutVec_apply, sub_sub_sub_cancel_right,
        cutSet_treeParentEdgeEquiv]
      rcases eq_or_ne u w with rfl | huw
      · rw [ite_eq_left (T.self_mem_edgeSide u (hT.treeParent r u)),
          ite_eq_right (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic
            (hT.adj_treeParent hu).symm).notMem_edgeSide, ite_eq_left rfl, sub_zero]
      · have hne_edge : s(w, hT.treeParent r w) ≠ s(u, hT.treeParent r u) := fun heq ↦ by
          have heq' : ((hT.treeParentEdgeEquiv r ⟨w, hw⟩ : T.edgeFinset) : Sym2 V) =
              ((hT.treeParentEdgeEquiv r ⟨u, hu⟩ : T.edgeFinset) : Sym2 V) := by
            rw [hT.treeParentEdgeEquiv_apply_coe, hT.treeParentEdgeEquiv_apply_coe,
              Sym2.eq_swap, heq, Sym2.eq_swap]
          exact huw (congrArg Subtype.val
            ((hT.treeParentEdgeEquiv r).injective (Subtype.ext heq'))).symm
        rw [ite_congr (propext (((hT.adj_treeParent hw).symm).mem_edgeSide_iff hne_edge))
          (fun _ ↦ rfl) (fun _ ↦ rfl), sub_self, ite_eq_right huw]

/-- Left-inverse identity `augIncidenceMatrix hT r * augCutCoordMatrix hT r = 1`. -/
theorem augIncidenceMatrix_mul_augCutCoordMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V) :
    augIncidenceMatrix hT r * augCutCoordMatrix hT r = 1 :=
  mul_eq_one_comm.mp (augCutCoordMatrix_mul_augIncidenceMatrix hT r)

/-- `augCutCoordMatrix hT r` is invertible in `Matrix V V ℝ`. -/
theorem isUnit_augCutCoordMatrix {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) : IsUnit (augCutCoordMatrix hT r) :=
  ⟨⟨augCutCoordMatrix hT r, augIncidenceMatrix hT r,
    augCutCoordMatrix_mul_augIncidenceMatrix hT r,
    augIncidenceMatrix_mul_augCutCoordMatrix hT r⟩, rfl⟩

private lemma vecMul_augCutCoordMatrix {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (y : V → ℝ) :
    y ᵥ* augCutCoordMatrix hT r = y r • allOnesVec V +
      ∑ e : T.edgeFinset, y (edgeChild hT r e).1 • centeredCutVec hT r e := by
  ext v
  simp only [Matrix.vecMul, dotProduct, Pi.add_apply, Pi.smul_apply, allOnesVec_apply, smul_eq_mul,
    mul_one, Finset.sum_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), augCutCoordMatrix_apply_root,
    mul_one]
  congr 1
  rw [← Equiv.sum_comp (hT.treeParentEdgeEquiv r)]; simp_rw [edgeChild_treeParentEdgeEquiv]
  refine (Finset.sum_bij (fun (w : {u : V // u ≠ r}) _ ↦ w.1)
    (fun w _ ↦ Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ w.1⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun u hu ↦ ⟨⟨u, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩)
    fun w _ ↦ augCutCoordMatrix_apply_ne_root hT w.2 v ▸ rfl).symm

private lemma linearIndependent_centeredCutSub {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V) :
    LinearIndependent ℝ (fun e : T.edgeFinset ↦
      (⟨centeredCutVec hT r e, centeredCutVec_mem_zeroSumSubmodule hT r e⟩ :
        zeroSumSubmodule V)) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg e ↦ ?_
  have hg_val : (∑ f : T.edgeFinset, g f • centeredCutVec hT r f) = 0 := by
    simpa only [map_sum, map_smul, map_zero, Submodule.coe_subtype] using
      congrArg (zeroSumSubmodule V).subtype hg
  let y : V → ℝ := fun u ↦ if hu : u = r then 0 else g (hT.treeParentEdgeEquiv r ⟨u, hu⟩)
  have hy_child : ∀ f : T.edgeFinset, y (edgeChild hT r f).1 = g f := fun f ↦ by
    dsimp only [y]; rw [dite_eq_right_of_eq_false (eq_false (edgeChild hT r f).2)]
    have hsub : (⟨(edgeChild hT r f).1, (edgeChild hT r f).2⟩ : {u : V // u ≠ r}) =
        edgeChild hT r f := Subtype.ext rfl
    rw [hsub, treeParentEdgeEquiv_edgeChild]
  have hvec : y ᵥ* augCutCoordMatrix hT r = 0 := by
    rw [vecMul_augCutCoordMatrix hT r y,
      show y r = 0 from dite_eq_left_of_eq_true (eq_true rfl), zero_smul, zero_add]
    simp_rw [hy_child]; exact hg_val
  have hy0 : y = 0 := by
    calc y = y ᵥ* (augCutCoordMatrix hT r * augIncidenceMatrix hT r) := by
          rw [augCutCoordMatrix_mul_augIncidenceMatrix, Matrix.vecMul_one]
      _ = (y ᵥ* augCutCoordMatrix hT r) ᵥ* augIncidenceMatrix hT r :=
          (Matrix.vecMul_vecMul y _ _).symm
      _ = 0 := by rw [hvec, Matrix.zero_vecMul]
  rw [← hy_child e, hy0, Pi.zero_apply]

private lemma span_centeredCutSub_eq_top {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V) :
    ⊤ ≤ Submodule.span ℝ (Set.range fun e : T.edgeFinset ↦
      (⟨centeredCutVec hT r e, centeredCutVec_mem_zeroSumSubmodule hT r e⟩ :
        zeroSumSubmodule V)) := by
  intro c _
  let y : V → ℝ := c.1 ᵥ* augIncidenceMatrix hT r
  have hy_root : y r = 0 := by
    dsimp only [y]; simp only [Matrix.vecMul, dotProduct, augIncidenceMatrix_apply_root,
      ← Finset.sum_mul]; rw [(mem_zeroSumSubmodule_iff c.1).mp c.2, zero_mul]
  have hy_rec : y ᵥ* augCutCoordMatrix hT r = c.1 := by
    dsimp only [y]; rw [Matrix.vecMul_vecMul, augIncidenceMatrix_mul_augCutCoordMatrix,
      Matrix.vecMul_one]
  rw [vecMul_augCutCoordMatrix hT r y, hy_root, zero_smul, zero_add] at hy_rec
  have hc_eq : c = ∑ e : T.edgeFinset, y (edgeChild hT r e).1 •
      (⟨centeredCutVec hT r e, centeredCutVec_mem_zeroSumSubmodule hT r e⟩ :
        zeroSumSubmodule V) :=
    (zeroSumSubmodule V).subtype_injective
      (by simpa only [map_sum, map_smul, Submodule.coe_subtype] using hy_rec.symm)
  rw [hc_eq]
  exact sum_mem fun e _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self e))

/-- The family `𝒞(T) = {centeredCutVec hT r e}_{e ∈ E(T)}` forms an `ℝ`-basis of
`zeroSumSubmodule V`. -/
noncomputable def centeredCutBasis {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) :
    Module.Basis T.edgeFinset ℝ (zeroSumSubmodule V) :=
  Module.Basis.mk (linearIndependent_centeredCutSub hT r) (span_centeredCutSub_eq_top hT r)

@[simp]
theorem centeredCutBasis_coe_apply {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (e : T.edgeFinset) :
    ((centeredCutBasis hT r e : zeroSumSubmodule V) : V → ℝ) = centeredCutVec hT r e := by
  change ((Module.Basis.mk (linearIndependent_centeredCutSub hT r)
    (span_centeredCutSub_eq_top hT r) e : zeroSumSubmodule V) : V → ℝ) = _
  rw [Module.Basis.mk_apply]

/-- For a finite tree `T` on `V`, `zeroSumSubmodule V` has dimension `Fintype.card V - 1`. -/
theorem finrank_zeroSumSubmodule {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    Module.finrank ℝ (zeroSumSubmodule V) = Fintype.card V - 1 := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  rw [Module.finrank_eq_card_basis (centeredCutBasis hT r), Fintype.card_coe]
  have hcard := hT.card_edgeFinset_add_one r; omega

/-! ### 4. Conditional Strict Negative Definiteness and Vertex-Star Partition -/

/-- Vertex-star cut partition identity: for any vertex `u : V` in a finite tree `T`, partitioning
`V \ {u}` across the neighbor components `T.edgeSide w u` (`w ∈ T.neighborFinset u`) decomposes
`∑ v : V, c v` as `c u + ∑ w ∈ T.neighborFinset u, ∑ v ∈ T.edgeSide w u, c v`. -/
theorem sum_univ_eq_add_sum_neighborFinset_edgeSide {V : Type*} [Fintype V]
    {T : SimpleGraph V} [LocallyFinite T] (hT : T.IsTree) (u : V) (c : V → ℝ) :
    (∑ v : V, c v) = c u + ∑ w ∈ T.neighborFinset u, ∑ v ∈ T.edgeSide w u, c v := by
  classical
  have hchild_iff : ∀ w : V, w ∈ T.neighborFinset u ↔ hT.IsChild u u w := fun w ↦ by
    rw [mem_neighborFinset]
    exact ⟨fun hadj ↦ ((hT.adj_iff_isChild_or_isChild (o := u)).mp hadj).resolve_right
      fun hc ↦ hc.ne_root rfl, fun hc ↦ hc.adj⟩
  have hside_iff : ∀ {w : V}, w ∈ T.neighborFinset u → ∀ v : V,
      v ∈ T.edgeSide w u ↔ v ∈ hT.sector u w := fun {w} hw v ↦ by
    have hc := (hchild_iff w).mp hw
    have hmem := hT.mem_edgeSide_child_parent_iff hc.ne_root v
    rwa [hT.isAncestor_treeParent_of_isChild hc, ← hT.mem_sector_iff] at hmem
  have hnot_u : u ∉ (T.neighborFinset u).biUnion (fun w ↦ T.edgeSide w u) := by
    rw [Finset.mem_biUnion]; rintro ⟨w, hw, hu_mem⟩
    exact hT.notMem_sector_of_isChild ((hchild_iff w).mp hw) ((hside_iff hw u).mp hu_mem)
  have hdisj : Set.PairwiseDisjoint (T.neighborFinset u : Set V) (fun w ↦ T.edgeSide w u) :=
    fun w₁ hw₁ w₂ hw₂ hne ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
      Set.disjoint_left.mp
        (hT.disjoint_sector_of_isChild_ne ((hchild_iff w₁).mp hw₁) ((hchild_iff w₂).mp hw₂) hne)
        ((hside_iff hw₁ v).mp hv₁) ((hside_iff hw₂ v).mp hv₂)
  have huniv : (Finset.univ : Finset V) =
      insert u ((T.neighborFinset u).biUnion fun w ↦ T.edgeSide w u) := by
    ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_biUnion, true_iff]
    rcases eq_or_ne v u with rfl | hne
    · exact Or.inl rfl
    · obtain ⟨w, ⟨hwc, hv_sec⟩, -⟩ :=
        (hT.mem_sector_ne_iff_existsUnique_child (o := u) (u := u) (v := v)).mp
          ⟨hT.isAncestor_root u v, hne⟩
      exact Or.inr ⟨w, (hchild_iff w).mpr hwc, (hside_iff ((hchild_iff w).mpr hwc) v).mpr hv_sec⟩
  rw [huniv, Finset.sum_insert hnot_u, Finset.sum_biUnion hdisj]

private lemma eq_zero_of_mem_zeroSumSubmodule_of_forall_dotProduct_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V) {c : V → ℝ}
    (hc : c ∈ zeroSumSubmodule V) (hdot : ∀ e : T.edgeFinset, c ⬝ᵥ centeredCutVec hT r e = 0) :
    c = 0 := by
  have hmul : (augCutCoordMatrix hT r).mulVec c = 0 := by
    ext u; rw [Pi.zero_apply, Matrix.mulVec]
    rcases eq_or_ne u r with rfl | hu
    · rw [dotProduct]; simp only [augCutCoordMatrix_apply_root, one_mul]
      exact (mem_zeroSumSubmodule_iff c).mp hc
    · rw [funext (augCutCoordMatrix_apply_ne_root hT hu), dotProduct_comm]; exact hdot _
  calc c = (augIncidenceMatrix hT r * augCutCoordMatrix hT r).mulVec c := by
          rw [augIncidenceMatrix_mul_augCutCoordMatrix, Matrix.one_mulVec]
    _ = (augIncidenceMatrix hT r).mulVec ((augCutCoordMatrix hT r).mulVec c) :=
          (Matrix.mulVec_mulVec c _ _).symm
    _ = 0 := by rw [hmul, Matrix.mulVec_zero]

/-- For any finite tree `T` and any even order `2 ≤ k`, `T.steinerHypermatrix k` is conditionally
strictly negative definite on `zeroSumSubmodule V`. -/
theorem isConditionallyStrictNegDef_steinerHypermatrix {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ} (hk : 2 ≤ k) (hke : Even k) :
    IsConditionallyStrictNegDef (T.steinerHypermatrix k : Hypermatrix k V ℝ) := by
  classical
  rw [isConditionallyStrictNegDef_iff]; intro c hc0 hc
  obtain ⟨r⟩ := hT.connected.nonempty
  rw [eval_steinerHypermatrix_zeroSum_even hT r hk hke hc]
  have hex : ∃ e : T.edgeFinset, c ⬝ᵥ centeredCutVec hT r e ≠ 0 := by
    by_contra hall; push Not at hall
    exact hc0 (eq_zero_of_mem_zeroSumSubmodule_of_forall_dotProduct_eq_zero hT r hc hall)
  obtain ⟨e₀, he₀⟩ := hex
  have hpos : 0 < ∑ e : T.edgeFinset, (c ⬝ᵥ centeredCutVec hT r e) ^ k :=
    Finset.sum_pos' (fun e _ ↦ hke.pow_nonneg _) ⟨e₀, Finset.mem_univ e₀, hke.pow_pos he₀⟩
  linarith

/-- For any finite tree `T` and any even order `2 ≤ k`, `T.steinerHypermatrix k` is conditionally
negative definite on `zeroSumSubmodule V`. -/
theorem isConditionallyNegDef_steinerHypermatrix {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ} (hk : 2 ≤ k) (hke : Even k) :
    IsConditionallyNegDef (T.steinerHypermatrix k : Hypermatrix k V ℝ) :=
  (isConditionallyStrictNegDef_steinerHypermatrix hT hk hke).isConditionallyNegDef

/-- Non-vacuity of conditional strict negative definiteness for `2 ≤ Fintype.card V`: there exists
`c ≠ 0` in `zeroSumSubmodule V` with `(T.steinerHypermatrix k).eval c < 0`. -/
theorem exists_mem_zeroSumSubmodule_eval_steinerHypermatrix_lt_zero {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k)
    (hke : Even k) : ∃ c : V → ℝ, c ≠ 0 ∧ c ∈ zeroSumSubmodule V ∧
      (T.steinerHypermatrix k : Hypermatrix k V ℝ).eval c < 0 := by
  classical
  obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
  let c : V → ℝ := Pi.single u 1 - Pi.single v 1
  have hc0 : c ≠ 0 := fun h0 ↦ by
    have hu1 : c u = 1 := by simp [c, huv]
    rw [h0, Pi.zero_apply] at hu1; exact one_ne_zero hu1.symm
  have hc_mem : c ∈ zeroSumSubmodule V := by rw [mem_zeroSumSubmodule_iff]; simp [c]
  exact ⟨c, hc0, hc_mem, (isConditionallyStrictNegDef_iff _).mp
    (isConditionallyStrictNegDef_steinerHypermatrix hT hk hke) c hc0 hc_mem⟩

/-- Specialization to trees on `3 ≤ Fintype.card V` vertices and even `2 ≤ k`:
`T.steinerHypermatrix k` is conditionally strictly negative definite on a zero-sum hyperplane of
dimension at least `2`. -/
theorem isConditionallyStrictNegDef_steinerHypermatrix_of_three_le_card {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k)
    (hke : Even k) : IsConditionallyStrictNegDef (T.steinerHypermatrix k : Hypermatrix k V ℝ) ∧
      2 ≤ Module.finrank ℝ (zeroSumSubmodule V) := by
  refine ⟨isConditionallyStrictNegDef_steinerHypermatrix hT hk hke, ?_⟩
  rw [finrank_zeroSumSubmodule hT]; omega

/-! ### 5. Polarization Diagonalization on `ℋ_V` and Affine Positivity Locus -/

/-- Specialization of Thomas's polarization identity recovering the multilinear form
`(G.steinerHypermatrix k).toMultilinearMap` from `Hypermatrix.eval (G.steinerHypermatrix k)`. -/
theorem toMultilinearMap_steinerHypermatrix_eq_fwdDiffList {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (x : Fin k → V → ℝ) :
    (G.steinerHypermatrix k : Hypermatrix k V ℝ).toMultilinearMap x =
      ((Nat.factorial k : ℝ)⁻¹) • TauCeti.fwdDiffList (List.ofFn x)
        (Hypermatrix.eval (G.steinerHypermatrix k : Hypermatrix k V ℝ)) 0 := by
  rw [MultilinearMap.thomas_polarization (G.isSymmetric_steinerHypermatrix k).toMultilinearMap x]
  simp_rw [Hypermatrix.toMultilinearMap_diag]

/-- Multilinear diagonalization of `T.steinerHypermatrix k` on `zeroSumSubmodule V` for even
`2 ≤ k` in the edge-cut coordinates `(cutCoordMatrix hT r).mulVec (c j)`. -/
theorem toMultilinearMap_steinerHypermatrix_zeroSum_even {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V) {k : ℕ} (hk : 2 ≤ k)
    (hke : Even k) (c : Fin k → V → ℝ) (hc : ∀ j, c j ∈ zeroSumSubmodule V) :
    (T.steinerHypermatrix k : Hypermatrix k V ℝ).toMultilinearMap c =
      ((-2 : ℝ) •
        (Hypermatrix.unitTensor k T.edgeFinset : Hypermatrix k T.edgeFinset ℝ)).toMultilinearMap
        (fun j ↦ (cutCoordMatrix hT r).mulVec (c j)) := by
  let B : Hypermatrix k T.edgeFinset ℝ :=
    (-2 : ℝ) • (Hypermatrix.unitTensor k T.edgeFinset : Hypermatrix k T.edgeFinset ℝ)
  have hdiag : ∀ x ∈ zeroSumSubmodule V,
      (T.steinerHypermatrix k : Hypermatrix k V ℝ).eval x =
        (B.congruenceTransform (cutCoordMatrix hT r)).eval x := fun x hx ↦ by
    rw [Hypermatrix.congruenceTransform_eval, Hypermatrix.eval_smul_left,
      Hypermatrix.eval_unitTensor (by omega : 1 ≤ k),
      eval_steinerHypermatrix_zeroSum_even hT r hk hke hx]
    simp_rw [cutCoordMatrix_mulVec_apply]
  rw [Hypermatrix.toMultilinearMap_eq_on_submodule_of_eval_eq
    (T.isSymmetric_steinerHypermatrix k)
    (((Hypermatrix.isSymmetric_unitTensor k T.edgeFinset).smul (-2 : ℝ)).congruenceTransform
      (cutCoordMatrix hT r)) hdiag c hc,
    Hypermatrix.congruenceTransform_toMultilinearMap, MultilinearMap.compLinearMap_apply]; rfl

/-- Normalized affine-hyperplane positivity criterion: for a finite tree `T` rooted at `r`, `1 ≤ k`,
and `c : V → ℝ` with `c ⬝ᵥ allOnesVec V = 1`, `(T.steinerHypermatrix k).eval c` is nonnegative iff
`∑ e : T.edgeFinset, ((c ⬝ᵥ cutIndicator hT r e)^k + (1 - c ⬝ᵥ cutIndicator hT r e)^k) ≤ |V| - 1`.
-/
theorem eval_steinerHypermatrix_nonneg_iff_of_sum_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V) {k : ℕ} (hk : 1 ≤ k)
    {c : V → ℝ} (hc : c ⬝ᵥ allOnesVec V = 1) :
    0 ≤ (T.steinerHypermatrix k : Hypermatrix k V ℝ).eval c ↔ ∑ e : T.edgeFinset,
      ((c ⬝ᵥ cutIndicator hT r e) ^ k + (1 - c ⬝ᵥ cutIndicator hT r e) ^ k) ≤
        (Fintype.card V - 1 : ℝ) := by
  have hcard : (T.edgeFinset.card : ℝ) = (Fintype.card V - 1 : ℝ) := by
    linarith [show (T.edgeFinset.card : ℝ) + 1 = (Fintype.card V : ℝ) from
      by exact_mod_cast hT.card_edgeFinset_add_one r]
  rw [eval_steinerHypermatrix_eq_sum_cut hT r hk c]
  have hterm : ∀ e : T.edgeFinset,
      (c ⬝ᵥ allOnesVec V) ^ k - (c ⬝ᵥ cutIndicator hT r e) ^ k -
        (c ⬝ᵥ allOnesVec V - c ⬝ᵥ cutIndicator hT r e) ^ k =
        (1 : ℝ) - ((c ⬝ᵥ cutIndicator hT r e) ^ k + (1 - c ⬝ᵥ cutIndicator hT r e) ^ k) :=
    fun _ ↦ by rw [hc, one_pow]; ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    mul_one, hcard, sub_nonneg]

/-- Machine-checked counterexample on `T = pathGraph 3` (`|V| = 3`, `k = 2`, root `r = 2`) at
`c = ![4 / 3, 0, -1 / 3]` (`c ⬝ᵥ allOnesVec (Fin 3) = 1`): `(T.steinerHypermatrix 2).eval c =
-16 / 9 < 0`, whereas the centered-coordinate sum `∑ e, (((P_T c) e)^2 + (1 - (P_T c) e)^2)` equals
`14 / 9 ≤ 2 = |V| - 1`, showing that `eval_steinerHypermatrix_nonneg_iff_of_sum_eq_one` requires
uncentered cut sums `c ⬝ᵥ cutIndicator hT r e` rather than `(cutCoordMatrix hT r *ᵥ c) e`. -/
theorem centeredCut_sum_eq_one_counterexample_pathGraph_three :
    let T := pathGraph 3
    let hT : T.IsTree := isTree_pathGraph_add_one 2
    let c : Fin 3 → ℝ := ![4 / 3, 0, -1 / 3]
    c ⬝ᵥ allOnesVec (Fin 3) = 1 ∧
      (T.steinerHypermatrix 2 : Hypermatrix 2 (Fin 3) ℝ).eval c < 0 ∧
      ∑ e : T.edgeFinset,
        (((cutCoordMatrix hT 2).mulVec c e) ^ 2 +
          (1 - (cutCoordMatrix hT 2).mulVec c e) ^ 2) ≤ (Fintype.card (Fin 3) - 1 : ℝ) := by
  let T := pathGraph 3
  have hT : T.IsTree := isTree_pathGraph_add_one 2
  let c : Fin 3 → ℝ := ![4 / 3, 0, -1 / 3]
  have hc1 : c ⬝ᵥ allOnesVec (Fin 3) = 1 := by
    rw [dotProduct_allOnesVec, Fin.sum_univ_three]
    dsimp [c]; norm_num
  have h01 : T.dist 0 1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have h12 : T.dist 1 2 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have h02 : T.dist 0 2 = 2 := by
    have hadj01 : T.Adj 0 1 := by decide
    have hadj12 : T.Adj 1 2 := by decide
    have hle : T.dist 0 2 ≤ 2 := SimpleGraph.dist_le (Walk.cons hadj01 (Walk.cons hadj12 Walk.nil))
    have hne0 : T.dist 0 2 ≠ 0 :=
      fun h0 ↦ absurd (hT.connected.dist_eq_zero_iff.mp h0) (by decide)
    have hne1 : T.dist 0 2 ≠ 1 :=
      fun h1 ↦ absurd (SimpleGraph.dist_eq_one_iff_adj.mp h1) (by decide)
    omega
  have heval : (T.steinerHypermatrix 2 : Hypermatrix 2 (Fin 3) ℝ).eval c < 0 := by
    rw [Hypermatrix.eval_def, ← Equiv.sum_comp (finTwoArrowEquiv (Fin 3)).symm]
    simp_rw [steinerHypermatrix_two_eq_dist hT.connected]
    simp only [Fintype.sum_prod_type, finTwoArrowEquiv_symm_apply, Fin.prod_univ_two,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, SimpleGraph.dist_self, h01,
      h12, h02, SimpleGraph.dist_comm.trans h01, SimpleGraph.dist_comm.trans h02,
      SimpleGraph.dist_comm.trans h12, c, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    norm_num
  have hcent : ∑ e : T.edgeFinset,
      (((cutCoordMatrix hT 2).mulVec c e) ^ 2 +
        (1 - (cutCoordMatrix hT 2).mulVec c e) ^ 2) ≤ (Fintype.card (Fin 3) - 1 : ℝ) := by
    simp_rw [cutCoordMatrix_mulVec_apply, dotProduct_centeredCutVec, hc1, mul_one,
      dotProduct_cutIndicator]
    rw [← Equiv.sum_comp (hT.treeParentEdgeEquiv 2)]
    simp_rw [cutSet_treeParentEdgeEquiv]
    let eSub : Fin 2 ≃ {w : Fin 3 // w ≠ 2} :=
      { toFun := fun i ↦
          ⟨⟨i.1, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
        invFun := fun w ↦
          ⟨w.1.1, by have := w.1.2; have := Fin.val_ne_of_ne w.2; dsimp at this; omega⟩
        left_inv := fun i ↦ Fin.ext rfl
        right_inv := fun w ↦ Subtype.ext (Fin.ext rfl) }
    rw [← Equiv.sum_comp eSub, Fin.sum_univ_two]
    have hp0 : hT.treeParent 2 0 = 1 := by
      have hadj : T.Adj (hT.treeParent 2 0) 0 := hT.adj_treeParent (by decide : (0 : Fin 3) ≠ 2)
      generalize hT.treeParent 2 0 = p at hadj ⊢
      fin_cases p <;> first | rfl | exact absurd hadj (by decide)
    have hp1 : hT.treeParent 2 1 = 2 := by
      have hc12 : hT.IsChild 2 2 1 :=
        ((hT.adj_iff_isChild_or_isChild (o := 2)).mp (by decide : T.Adj 2 1)).resolve_right
          fun hc ↦ hc.ne_root rfl
      exact hT.isAncestor_treeParent_of_isChild hc12
    have hs0 : T.edgeSide 0 1 = {0} :=
      T.edgeSide_eq_singleton fun y hy ↦ by
        fin_cases y <;> first | rfl | exact absurd hy (by decide)
    have hs1 : T.edgeSide 1 2 = {0, 1} :=
      T.edgeSide_eq_of_forall_adj hT.connected.preconnected (by decide) (by decide)
        fun y z hyz hne ↦ by
          fin_cases y <;> fin_cases z <;>
            first
              | decide
              | exact absurd hyz (by decide)
              | exact absurd rfl hne
              | exact absurd Sym2.eq_swap hne
    change ((∑ x ∈ T.edgeSide 0 (hT.treeParent 2 0), c x -
        (T.edgeSide 0 (hT.treeParent 2 0)).card / (Fintype.card (Fin 3) : ℝ)) ^ 2 +
      (1 - (∑ x ∈ T.edgeSide 0 (hT.treeParent 2 0), c x -
        (T.edgeSide 0 (hT.treeParent 2 0)).card / (Fintype.card (Fin 3) : ℝ))) ^ 2) +
      (((∑ x ∈ T.edgeSide 1 (hT.treeParent 2 1), c x -
        (T.edgeSide 1 (hT.treeParent 2 1)).card / (Fintype.card (Fin 3) : ℝ)) ^ 2 +
      (1 - (∑ x ∈ T.edgeSide 1 (hT.treeParent 2 1), c x -
        (T.edgeSide 1 (hT.treeParent 2 1)).card / (Fintype.card (Fin 3) : ℝ))) ^ 2)) ≤
      (Fintype.card (Fin 3) - 1 : ℝ)
    rw [hp0, hp1, hs0, hs1]
    simp [c]
    norm_num
  exact ⟨hc1, heval, hcent⟩

end Papers.arxiv_2505_10501
