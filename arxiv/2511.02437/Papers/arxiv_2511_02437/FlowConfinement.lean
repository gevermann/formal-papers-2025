/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. M. D. Chan, D. T. Crommelin, M. R. H.
   Mandjes, "Asymptotic behavior for a general class of spreading models", arXiv:2511.02437
   (v1), https://arxiv.org/abs/2511.02437v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02437.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Flow Conservation, Matrix Formulation, State Confinement, and Global Well-Posedness

This module formalizes the flow conservation identities of Section 2.2.3, Lemma 2 (state variable
confinement) and Lemma 3 (inflow-outflow inequality) of Section 3.1 and Appendix A, the matrix
formulation identities of Appendix D.1, and global forward existence and uniqueness of solutions on
the open probability simplex for K. M. D. Chan, D. T. Crommelin, and M. R. H. Mandjes,
*"Asymptotic behavior for a general class of spreading models"* (`arXiv:2511.02437v1`).

## Main declarations

- `Papers.arxiv_2511_02437.DispersionModel.sum_netFlow_subset`,
  `Papers.arxiv_2511_02437.DispersionModel.sum_inflow_eq_sum_outflow`,
  `Papers.arxiv_2511_02437.DispersionModel.sum_netFlow_eq_zero`,
  `Papers.arxiv_2511_02437.DispersionModel.sum_netFlow_subset_of_closed_predecessors`
- `Papers.arxiv_2511_02437.DispersionModel.pairwiseInflow_le_outflow`,
  `Papers.arxiv_2511_02437.DispersionModel.inflow_le_sum_transitionPredecessors_outflow`
- `Papers.arxiv_2511_02437.DispersionModel.sum_rateMatrix_eq_zero`,
  `Papers.arxiv_2511_02437.DispersionModel.dotProduct_rateMatrix_mulVec`,
  `Papers.arxiv_2511_02437.DispersionModel.stateBlockMatrix_mul_blockRateMatrix_mulVec`,
  `Papers.arxiv_2511_02437.DispersionModel.isSolution_iff_matrix_ode`
- `Papers.arxiv_2511_02437.DispersionModel.IsSolution.sum_eq_one`,
  `Papers.arxiv_2511_02437.DispersionModel.IsSolution.pos`,
  `Papers.arxiv_2511_02437.DispersionModel.IsSolution.lt_one`,
  `Papers.arxiv_2511_02437.DispersionModel.IsSolution.mem_Ioo`
- `Papers.arxiv_2511_02437.DispersionModel.exists_isSolution_of_init`,
  `Papers.arxiv_2511_02437.DispersionModel.IsSolution.eqOn_Ici`

## Source correspondence

- `main.tex`:
  - Section 2.2.3 & Section 3.1 (lines 195–210, 445): `sum_netFlow_subset`,
    `sum_inflow_eq_sum_outflow`, `sum_netFlow_eq_zero`,
    `sum_netFlow_subset_of_closed_predecessors`.
  - Section 3.1, Lemma 2 (`\label{lemma:bounded_y}`, lines 402–404 & Appendix A lines 1770–1803):
    `IsSolution.sum_eq_one`, `IsSolution.pos`, `IsSolution.lt_one`, `IsSolution.mem_Ioo`,
    `exists_isSolution_of_init`, `IsSolution.eqOn_Ici`.
  - Section 3.1, Lemma 3 (`\label{lem:I_leq_O}`, lines 408–411 & Appendix A lines 1804–1820):
    `pairwiseInflow_le_outflow`, `inflow_le_sum_transitionPredecessors_outflow`.
  - Appendix D.1 (`\label{app:Bmatrix}`, lines 1966–2025): `sum_rateMatrix_eq_zero`,
    `dotProduct_rateMatrix_mulVec`, `blockRateMatrix_mulVec_stackedStateVec`,
    `stateBlockMatrix_mul_blockRateMatrix_mulVec`, `isSolution_iff_matrix_ode`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02437

open Digraph Finset Function Matrix

namespace DispersionModel
variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Flow non-negativity, conservation laws, and Lemma 3 -/

/-- For non-negative state fractions `y`, the unit outflow rate $S_i(y)$ is non-negative. -/
theorem unitOutflowRate_nonneg (M : DispersionModel V) {y : V → ℝ} (hy : ∀ i, 0 ≤ y i) (i : V) :
    0 ≤ M.unitOutflowRate y i := by
  rw [unitOutflowRate_def]
  exact sum_nonneg fun m _ ↦ mul_nonneg (M.rate_nonneg i i m) (hy m)

/-- For non-negative state fractions `y`, the outflow $O_i(y)$ is non-negative. -/
theorem outflow_nonneg (M : DispersionModel V) {y : V → ℝ} (hy : ∀ i, 0 ≤ y i) (i : V) :
    0 ≤ M.outflow y i := by
  rw [outflow_def]
  exact mul_nonneg (hy i) (M.unitOutflowRate_nonneg hy i)

/-- For non-negative state fractions `y`, the inflow $I_i(y)$ is non-negative. -/
theorem inflow_nonneg (M : DispersionModel V) {y : V → ℝ} (hy : ∀ i, 0 ≤ y i) (i : V) :
    0 ≤ M.inflow y i := by
  rw [inflow_def]
  exact sum_nonneg fun n _ ↦ sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (M.rate_nonneg i n k) (hy n)) (hy k)

/-- For any subset of states `U : Finset V`, the sum of net flows over `U` equals total inflow into
`U` from its complement `Uᶜ` minus total outflow from `U` into `Uᶜ`. -/
theorem sum_netFlow_subset (M : DispersionModel V) (y : V → ℝ) (U : Finset V) :
    ∑ k ∈ U, M.netFlow y k =
      (∑ k ∈ U, ∑ n ∈ Uᶜ, ∑ j : V, M.rate k n j * y n * y j) -
        (∑ k ∈ U, ∑ p ∈ Uᶜ, ∑ j : V, M.rate p k j * y k * y j) := by
  simp only [netFlow_def, sum_sub_distrib]
  have hsplit : ∀ k ∈ U, Finset.univ.erase k = U.erase k ∪ Uᶜ := fun k hk ↦ by
    ext x
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_compl]
    exact ⟨fun hne ↦ by by_cases hx : x ∈ U <;> [exact .inl ⟨hne, hx⟩; exact .inr hx],
      fun h ↦ h.elim And.left fun hx hxk ↦ hx (hxk ▸ hk)⟩
  have hdisj : ∀ k : V, Disjoint (U.erase k) Uᶜ :=
    fun k ↦ disjoint_left.mpr fun x hx hxc ↦ (mem_compl.mp hxc) (mem_of_mem_erase hx)
  have hin : ∑ k ∈ U, M.inflow y k =
      (∑ k ∈ U, ∑ n ∈ U.erase k, ∑ j : V, M.rate k n j * y n * y j) +
        (∑ k ∈ U, ∑ n ∈ Uᶜ, ∑ j : V, M.rate k n j * y n * y j) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [inflow_def, hsplit k hk, sum_union (hdisj k)]
  have hout : ∑ k ∈ U, M.outflow y k =
      (∑ k ∈ U, ∑ p ∈ U.erase k, ∑ j : V, M.rate p k j * y k * y j) +
        (∑ k ∈ U, ∑ p ∈ Uᶜ, ∑ j : V, M.rate p k j * y k * y j) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    have hok : M.outflow y k = ∑ p ∈ Finset.univ.erase k, ∑ j : V, M.rate p k j * y k * y j := by
      rw [outflow_eq_sum, ← sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← M.sum_rate_eq k j, sum_mul, sum_mul]
    rw [hok, hsplit k hk, sum_union (hdisj k)]
  have hinternal :
      (∑ k ∈ U, ∑ n ∈ U.erase k, ∑ j : V, M.rate k n j * y n * y j) =
        ∑ k ∈ U, ∑ p ∈ U.erase k, ∑ j : V, M.rate p k j * y k * y j := by
    have herase : ∀ (f : V → ℝ) (k : V), k ∈ U →
        ∑ n ∈ U.erase k, f n = ∑ n ∈ U, if n = k then 0 else f n := by
      intro f k hk
      conv_rhs => rw [← insert_erase hk, sum_insert (notMem_erase k U)]
      simp only [↓reduceIte, zero_add]
      refine sum_congr rfl fun n hn ↦ ?_
      have hnk : n ≠ k := (mem_erase.mp hn).1
      simp [hnk]
    calc
      (∑ k ∈ U, ∑ n ∈ U.erase k, ∑ j : V, M.rate k n j * y n * y j)
        = ∑ k ∈ U, ∑ n ∈ U, if n = k then 0 else ∑ j : V, M.rate k n j * y n * y j :=
          sum_congr rfl fun k hk ↦ herase _ k hk
      _ = ∑ n ∈ U, ∑ k ∈ U, if k = n then 0 else ∑ j : V, M.rate k n j * y n * y j := by
          rw [sum_comm]
          refine sum_congr rfl fun n _ ↦ sum_congr rfl fun k _ ↦ ?_
          simp only [eq_comm]
      _ = ∑ n ∈ U, ∑ k ∈ U.erase n, ∑ j : V, M.rate k n j * y n * y j :=
          sum_congr rfl fun n hn ↦ (herase _ n hn).symm
  rw [hin, hout, hinternal, add_sub_add_left_eq_sub]

/-- The sum of inflows across all states equals the sum of outflows across all states. -/
theorem sum_inflow_eq_sum_outflow (M : DispersionModel V) (y : V → ℝ) :
    ∑ i : V, M.inflow y i = ∑ i : V, M.outflow y i := by
  have h := M.sum_netFlow_subset y Finset.univ
  simp only [compl_univ, sum_empty, sub_self, netFlow_def, sum_sub_distrib, sub_eq_zero] at h
  exact h

/-- The sum of net flows across all states vanishes identically. -/
theorem sum_netFlow_eq_zero (M : DispersionModel V) (y : V → ℝ) :
    ∑ i : V, M.netFlow y i = 0 := by
  simp only [netFlow_def, sum_sub_distrib, M.sum_inflow_eq_sum_outflow y, sub_self]

/-- If `i` is a source in `M.transitionGraph`, then its inflow $I_i(y)$ vanishes identically. -/
theorem inflow_eq_zero_of_isSource (M : DispersionModel V) (y : V → ℝ) {i : V}
    (hi : M.transitionGraph.IsSource i) : M.inflow y i = 0 := by
  rw [inflow_def]
  refine sum_eq_zero fun n hn ↦ sum_eq_zero fun k _ ↦ ?_
  have hzero : M.rate i n k = 0 :=
    (M.not_transitionGraph_adj_iff (mem_erase.mp hn).1).mp (hi n) k
  simp [hzero]

/-- If `i` is a sink in `M.dependencyGraph`, then its unit outflow rate $S_i(y)$ vanishes
identically. -/
theorem unitOutflowRate_eq_zero_of_isSink_dependencyGraph (M : DispersionModel V) (y : V → ℝ)
    {i : V} (hi : M.dependencyGraph.IsSink i) : M.unitOutflowRate y i = 0 := by
  rw [unitOutflowRate_def]
  refine sum_eq_zero fun m _ ↦ ?_
  have hzero : M.rate i i m = 0 := M.not_dependencyGraph_adj_iff.mp (hi m)
  simp [hzero]

/-- If `i` is a sink in `M.transitionGraph`, then its unit outflow rate $S_i(y)$ vanishes
identically. -/
theorem unitOutflowRate_eq_zero_of_isSink (M : DispersionModel V) (y : V → ℝ) {i : V}
    (hi : M.transitionGraph.IsSink i) : M.unitOutflowRate y i = 0 :=
  M.unitOutflowRate_eq_zero_of_isSink_dependencyGraph y
    ((M.isSink_dependencyGraph_iff_isSink_transitionGraph i).mpr hi)

/-- If `i` is a sink in `M.dependencyGraph`, then its outflow $O_i(y)$ vanishes identically. -/
theorem outflow_eq_zero_of_isSink_dependencyGraph (M : DispersionModel V) (y : V → ℝ) {i : V}
    (hi : M.dependencyGraph.IsSink i) : M.outflow y i = 0 := by
  rw [outflow_def, M.unitOutflowRate_eq_zero_of_isSink_dependencyGraph y hi, mul_zero]

/-- If `i` is a sink in `M.transitionGraph`, then its outflow $O_i(y)$ vanishes identically. -/
theorem outflow_eq_zero_of_isSink (M : DispersionModel V) (y : V → ℝ) {i : V}
    (hi : M.transitionGraph.IsSink i) : M.outflow y i = 0 :=
  M.outflow_eq_zero_of_isSink_dependencyGraph y
    ((M.isSink_dependencyGraph_iff_isSink_transitionGraph i).mpr hi)

/-- If `U : Finset V` is closed under transition predecessors, then the total net flow of `U`
equals the negative of the total outflow from `U` to `Uᶜ`. -/
theorem sum_netFlow_subset_of_closed_predecessors (M : DispersionModel V) (y : V → ℝ)
    (U : Finset V) (hclosed : ∀ k ∈ U, ∀ n : V, M.transitionGraph.Adj n k → n ∈ U) :
    ∑ k ∈ U, M.netFlow y k = - ∑ k ∈ U, ∑ p ∈ Uᶜ, ∑ j : V, M.rate p k j * y k * y j := by
  rw [M.sum_netFlow_subset y U]
  have hin_zero : (∑ k ∈ U, ∑ n ∈ Uᶜ, ∑ j : V, M.rate k n j * y n * y j) = 0 := by
    refine sum_eq_zero fun k hk ↦ sum_eq_zero fun n hn ↦ sum_eq_zero fun j _ ↦ ?_
    have hnk : n ≠ k := fun hEq ↦ (mem_compl.mp hn) (hEq ▸ hk)
    have hnot : ¬ M.transitionGraph.Adj n k := fun hadj ↦ (mem_compl.mp hn) (hclosed k hk n hadj)
    have hzero : M.rate k n j = 0 := (M.not_transitionGraph_adj_iff hnk).mp hnot j
    simp [hzero]
  rw [hin_zero, zero_sub]

/-- For non-negative state fractions `y`, the pairwise inflow $I_{i \leftarrow k}(y)$ is
non-negative. -/
theorem pairwiseInflow_nonneg (M : DispersionModel V) {y : V → ℝ} (hy : ∀ j, 0 ≤ y j) (i k : V) :
    0 ≤ M.pairwiseInflow y i k := by
  rw [pairwiseInflow_def]
  exact mul_nonneg (hy k) (sum_nonneg fun j _ ↦ mul_nonneg (M.rate_nonneg i k j) (hy j))

/-- If `k ≠ i` is not a transition predecessor of `i`, then $I_{i \leftarrow k}(y) = 0$. -/
theorem pairwiseInflow_eq_zero_of_not_adj (M : DispersionModel V) (y : V → ℝ) {i k : V}
    (hne : k ≠ i) (hnot : ¬ M.transitionGraph.Adj k i) : M.pairwiseInflow y i k = 0 := by
  rw [pairwiseInflow_def]
  have hsum : (∑ j : V, M.rate i k j * y j) = 0 := by
    refine sum_eq_zero fun j _ ↦ ?_
    rw [(M.not_transitionGraph_adj_iff hne).mp hnot j, zero_mul]
  rw [hsum, mul_zero]

/-- The total inflow $I_i(y)$ equals the sum of pairwise inflows $I_{i \leftarrow k}(y)$ over all
$k \ne i$. -/
theorem inflow_eq_sum_erase_pairwiseInflow (M : DispersionModel V) (y : V → ℝ) (i : V) :
    M.inflow y i = ∑ k ∈ Finset.univ.erase i, M.pairwiseInflow y i k := by
  rw [inflow_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [pairwiseInflow_def, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

/-- The total inflow $I_i(y)$ equals the sum of pairwise inflows $I_{i \leftarrow k}(y)$ over the
transition predecessors of state `i`. -/
theorem inflow_eq_sum_transitionPredecessors_pairwiseInflow (M : DispersionModel V) (y : V → ℝ)
    (i : V) : M.inflow y i = ∑ k ∈ M.transitionPredecessors i, M.pairwiseInflow y i k := by
  rw [M.inflow_eq_sum_erase_pairwiseInflow y i]
  refine (sum_subset (M.transitionPredecessors_subset_erase i) fun k hk hnot ↦ ?_).symm
  rw [mem_transitionPredecessors_iff_transitionGraph_adj] at hnot
  exact M.pairwiseInflow_eq_zero_of_not_adj y (mem_erase.mp hk).1 hnot

/-- The sum of pairwise inflows $I_{i \leftarrow k}(y)$ over all target states $i \ne k$ equals the
total outflow $O_k(y)$ of state `k`. -/
theorem sum_erase_pairwiseInflow_eq_outflow (M : DispersionModel V) (y : V → ℝ) (k : V) :
    ∑ i ∈ Finset.univ.erase k, M.pairwiseInflow y i k = M.outflow y k := by
  simp only [pairwiseInflow_def, ← mul_sum, outflow_apply]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_mul, M.sum_rate_eq k j]

/-- For non-negative state fractions `y` and any $k \ne i$, the pairwise inflow $I_{i \leftarrow k}$
is bounded above by the outflow $O_k(y)$. -/
theorem pairwiseInflow_le_outflow (M : DispersionModel V) {y : V → ℝ} (hy : ∀ j, 0 ≤ y j)
    {i k : V} (hik : k ≠ i) : M.pairwiseInflow y i k ≤ M.outflow y k := by
  rw [← M.sum_erase_pairwiseInflow_eq_outflow y k]
  exact single_le_sum (fun l _ ↦ M.pairwiseInflow_nonneg hy l k)
    (mem_erase.mpr ⟨hik.symm, mem_univ i⟩)

/-- For non-negative state fractions `y`, the inflow $I_i(y)$ into state `i` is bounded above by
the sum of outflows $O_k(y)$ over all transition predecessors `k` of state `i`. -/
theorem inflow_le_sum_transitionPredecessors_outflow (M : DispersionModel V) {y : V → ℝ}
    (hy : ∀ i, 0 ≤ y i) (i : V) :
    M.inflow y i ≤ ∑ k ∈ M.transitionPredecessors i, M.outflow y k := by
  rw [M.inflow_eq_sum_transitionPredecessors_pairwiseInflow y i]
  exact sum_le_sum fun k hk ↦
    M.pairwiseInflow_le_outflow hy (mem_transitionPredecessors.mp hk).1

/-! ### Matrix formulation identities -/

/-- The state rate matrices sum to the zero matrix: $\sum_{i \in V} B_i = 0$. -/
@[simp] theorem sum_rateMatrix_eq_zero (M : DispersionModel V) : ∑ i : V, M.rateMatrix i = 0 := by
  ext n k
  rw [Matrix.sum_apply, Matrix.zero_apply, ← insert_erase (mem_univ n),
    sum_insert (notMem_erase n univ), rateMatrix_apply_self]
  have hrest : ∑ i ∈ Finset.univ.erase n, M.rateMatrix i n k =
      ∑ i ∈ Finset.univ.erase n, M.rate i n k :=
    sum_congr rfl fun i hi ↦ M.rateMatrix_apply_of_ne k (mem_erase.mp hi).1.symm
  rw [hrest, M.sum_rate_eq n k, neg_add_cancel]

/-- Quadratic-form representation of net flow: $y^\top B_i y = I_i(y) - O_i(y)$. -/
theorem dotProduct_rateMatrix_mulVec (M : DispersionModel V) (y : V → ℝ) (i : V) :
    dotProduct y (M.rateMatrix i *ᵥ y) = M.netFlow y i := by
  rw [dotProduct, ← insert_erase (mem_univ i), sum_insert (notMem_erase i univ)]
  have hrow_i : y i * (M.rateMatrix i *ᵥ y) i = -M.outflow y i := by
    simp only [mulVec, dotProduct, rateMatrix_apply_self, neg_mul, sum_neg_distrib, mul_neg,
      outflow_apply]
  have hrest : ∑ n ∈ Finset.univ.erase i, y n * (M.rateMatrix i *ᵥ y) n = M.inflow y i := by
    rw [inflow_def]
    refine sum_congr rfl fun n hn ↦ ?_
    have hni : n ≠ i := (mem_erase.mp hn).1
    simp only [mulVec, dotProduct, M.rateMatrix_apply_of_ne _ hni, mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [hrow_i, hrest, netFlow_def, sub_eq_add_neg, add_comm]

/-- Action of `M.blockRateMatrix` on `stackedStateVec y`. -/
@[simp] theorem blockRateMatrix_mulVec_stackedStateVec (M : DispersionModel V) (y : V → ℝ)
    (p : V × V) : (M.blockRateMatrix *ᵥ stackedStateVec y) p = (M.rateMatrix p.1 *ᵥ y) p.2 := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [blockRateMatrix_apply, stackedStateVec_apply]
  rw [sum_eq_single p.1]
  · simp [mulVec, dotProduct]
  · intro j _ hjp; exact sum_eq_zero fun k _ ↦ by simp [hjp.symm]
  · intro hp; exact (hp (mem_univ p.1)).elim

/-- Coordinate form of the block matrix representation:
$((Y(y)\, B)\, \hat{y})_i = I_i(y) - O_i(y)$. -/
theorem stateBlockMatrix_mul_blockRateMatrix_mulVec (M : DispersionModel V) (y : V → ℝ) (i : V) :
    ((stateBlockMatrix y * M.blockRateMatrix) *ᵥ stackedStateVec y) i = M.netFlow y i := by
  rw [← Matrix.mulVec_mulVec, stateBlockMatrix_mulVec]
  simp only [blockRateMatrix_mulVec_stackedStateVec]
  exact M.dotProduct_rateMatrix_mulVec y i

/-- Vector form of the block matrix representation:
$(Y(y)\, B)\, \hat{y} = \mathrm{netFlow}_M(y)$. -/
theorem stateBlockMatrix_mul_blockRateMatrix_mulVec_eq (M : DispersionModel V) (y : V → ℝ) :
    (stateBlockMatrix y * M.blockRateMatrix) *ᵥ stackedStateVec y = M.netFlow y :=
  funext (M.stateBlockMatrix_mul_blockRateMatrix_mulVec y)

/-- Equivalence between `M.IsSolution y` and the block-matrix differential equation
$\frac{d}{dt} y(t) = Y(y(t))\, B\, \hat{y}(t)$ on $[0, \infty)$ with initial state in $(0, 1)^V$
summing to $1$. -/
theorem isSolution_iff_matrix_ode (M : DispersionModel V) (y : ℝ → V → ℝ) :
    M.IsSolution y ↔
      (∀ i : V, 0 < y 0 i) ∧ (∀ i : V, y 0 i < 1) ∧ ∑ i : V, y 0 i = 1 ∧
        ∀ t ≥ 0, HasDerivAt y
          ((stateBlockMatrix (y t) * M.blockRateMatrix) *ᵥ stackedStateVec (y t)) t := by
  refine ⟨fun hy ↦ ⟨hy.init_pos, hy.init_lt_one, hy.sum_init, fun t ht ↦ ?_⟩,
    fun ⟨hpos, hlt, hsum, hd⟩ ↦ ⟨hpos, hlt, hsum, fun t ht i ↦ ?_⟩⟩
  · rw [M.stateBlockMatrix_mul_blockRateMatrix_mulVec_eq (y t), hasDerivAt_pi]
    exact hy.hasDerivAt_apply t ht
  · have hpi := hd t ht
    rw [M.stateBlockMatrix_mul_blockRateMatrix_mulVec_eq (y t), hasDerivAt_pi] at hpi
    exact hpi i

/-! ### Trajectory confinement (Lemma 2) -/

namespace IsSolution
variable {M : DispersionModel V} {y : ℝ → V → ℝ}

/-- Every solution trajectory has a within-derivative on $[0, \infty)$ at every $t \ge 0$. -/
theorem hasDerivWithinAt_apply (hy : M.IsSolution y) {t : ℝ} (ht : 0 ≤ t) (i : V) :
    HasDerivWithinAt (fun s ↦ y s i) (M.netFlow (y t) i) (Set.Ici 0) t :=
  (hy.hasDerivAt_apply t ht i).hasDerivWithinAt

/-- Every state component $t \mapsto y_i(t)$ of a solution is continuous at each $t \ge 0$. -/
theorem continuousAt_apply (hy : M.IsSolution y) {t : ℝ} (ht : 0 ≤ t) (i : V) :
    ContinuousAt (fun s ↦ y s i) t := (hy.hasDerivAt_apply t ht i).continuousAt

/-- Every state component $t \mapsto y_i(t)$ of a solution is continuous on $[0, \infty)$. -/
theorem continuousOn_apply (hy : M.IsSolution y) (i : V) :
    ContinuousOn (fun t ↦ y t i) (Set.Ici 0) :=
  fun _ ht ↦ (hy.continuousAt_apply ht i).continuousWithinAt

/-- The total population $\sum_{i \in V} y_i(t)$ has zero derivative at every $t \ge 0$. -/
theorem hasDerivAt_sum (hy : M.IsSolution y) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ ∑ i : V, y s i) 0 t := by
  have h := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hy.hasDerivAt_apply t ht i
  simpa only [sum_fn, M.sum_netFlow_eq_zero (y t)] using h

/-- Population conservation along trajectories: $\sum_{i \in V} y_i(t) = 1$ for all $t \ge 0$. -/
theorem sum_eq_one (hy : M.IsSolution y) {t : ℝ} (ht : 0 ≤ t) : ∑ i : V, y t i = 1 := by
  have hcont : ContinuousOn (fun s ↦ ∑ i : V, y s i) (Set.Icc 0 t) :=
    fun s hs ↦ (hy.hasDerivAt_sum hs.1).continuousAt.continuousWithinAt
  have hderiv : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt (fun τ ↦ ∑ i : V, y τ i) 0 (Set.Ici s) s :=
    fun s hs ↦ (hy.hasDerivAt_sum hs.1).hasDerivWithinAt
  exact (constant_of_has_deriv_right_zero hcont hderiv t ⟨ht, le_rfl⟩).trans hy.sum_init

/-- For any solution `y` of `M`, every state fraction remains strictly positive ($0 < y_i(t)$) for
all $t \ge 0$. -/
theorem pos (hy : M.IsSolution y) {t : ℝ} (ht : 0 ≤ t) (i : V) : 0 < y t i := by
  have : Nonempty V := ⟨i⟩
  by_contra! hnot
  let S : Set ℝ := {s ∈ Set.Icc 0 t | ∃ j : V, y s j ≤ 0}
  have hS_nonempty : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, i, hnot⟩
  have hS_eq : S = ⋃ j : V, {s ∈ Set.Icc 0 t | y s j ≤ 0} := by ext s; simp [S, exists_and_left]
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    refine isClosed_iUnion_of_finite fun j ↦ ?_
    exact ((hy.continuousOn_apply j).mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hS_compact : IsCompact S := IsCompact.of_isClosed_subset isCompact_Icc hS_closed
    fun _ hs ↦ hs.1
  let t₀ : ℝ := sInf S
  obtain ⟨⟨ht₀_nonneg, ht₀_le⟩, k, hyk_t₀⟩ := hS_compact.sInf_mem hS_nonempty
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_nonneg fun hzero ↦
    not_lt_of_ge (hzero ▸ hyk_t₀) (hy.init_pos k)
  have hbefore_pos : ∀ τ ∈ Set.Ico 0 t₀, ∀ j : V, 0 < y τ j := fun τ hτ j ↦ by
    by_contra! hle
    exact not_lt_of_ge (csInf_le hS_compact.bddBelow ⟨⟨hτ.1, hτ.2.le.trans ht₀_le⟩, j, hle⟩) hτ.2
  have hbefore_le_one : ∀ τ ∈ Set.Ico 0 t₀, ∀ j : V, y τ j ≤ 1 := fun τ hτ j ↦ by
    rw [← hy.sum_eq_one hτ.1]
    exact single_le_sum (fun m _ ↦ (hbefore_pos τ hτ m).le) (mem_univ j)
  let B : ℝ := ∑ m : V, M.rate k k m
  let g : ℝ → ℝ := fun τ ↦ y τ k * Real.exp (B * τ)
  let g' : ℝ → ℝ := fun τ ↦ (M.netFlow (y τ) k + B * y τ k) * Real.exp (B * τ)
  have hg_deriv : ∀ τ ≥ 0, HasDerivAt g (g' τ) τ := fun τ hτ ↦ by
    have hd1 := hy.hasDerivAt_apply τ hτ k
    have hd2 : HasDerivAt (fun s ↦ Real.exp (B * s)) (Real.exp (B * τ) * B) τ := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id τ).const_mul B).exp
    convert hd1.mul hd2 using 1; dsimp [g']; ring
  have hg_cont : ContinuousOn g (Set.Icc 0 t₀) :=
    fun τ hτ ↦ (hg_deriv τ hτ.1).continuousAt.continuousWithinAt
  have hg_deriv_right : ∀ τ ∈ Set.Ico 0 t₀, HasDerivWithinAt g (g' τ) (Set.Ici τ) τ :=
    fun τ hτ ↦ (hg_deriv τ hτ.1).hasDerivWithinAt
  have hg_deriv_nonneg : ∀ τ ∈ Set.Ico 0 t₀, 0 ≤ g' τ := fun τ hτ ↦ by
    have hyτ_nonneg : ∀ j, 0 ≤ y τ j := fun j ↦ (hbefore_pos τ hτ j).le
    have hin_nonneg : 0 ≤ M.inflow (y τ) k := M.inflow_nonneg hyτ_nonneg k
    have hunit_le : M.unitOutflowRate (y τ) k ≤ B := by
      rw [unitOutflowRate_def]
      refine sum_le_sum fun m _ ↦ ?_
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hbefore_le_one τ hτ m) (M.rate_nonneg k k m)
    have hout_le : M.outflow (y τ) k ≤ B * y τ k := by
      rw [outflow_def, mul_comm]
      exact mul_le_mul_of_nonneg_right hunit_le (hyτ_nonneg k)
    have hnet_nonneg : 0 ≤ M.netFlow (y τ) k + B * y τ k := by rw [netFlow_def]; linarith
    exact mul_nonneg hnet_nonneg (Real.exp_pos _).le
  have hg_le : g 0 ≤ g t₀ :=
    image_le_of_deriv_right_le_deriv_boundary continuousOn_const
      (fun τ _ ↦ hasDerivWithinAt_const τ (Set.Ici τ) (g 0)) le_rfl hg_cont hg_deriv_right
      hg_deriv_nonneg ⟨ht₀_pos.le, le_rfl⟩
  have hg0_pos : 0 < g 0 := by simpa [g] using hy.init_pos k
  have hgt₀_nonpos : g t₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hyk_t₀ (Real.exp_pos _).le
  exact not_lt_of_ge (hg_le.trans hgt₀_nonpos) hg0_pos

/-- Every state fraction of a solution is non-negative ($0 \le y_i(t)$) for all $t \ge 0$. -/
theorem nonneg (hy : M.IsSolution y) {t : ℝ} (ht : 0 ≤ t) (i : V) : 0 ≤ y t i := (hy.pos ht i).le

/-- For any solution `y` of `M`, every state fraction remains strictly less than $1$ ($y_i(t) < 1$)
for all $t \ge 0$. -/
theorem lt_one (hy : M.IsSolution y) {t : ℝ} (ht : 0 ≤ t) (i : V) : y t i < 1 := by
  have hex : ∃ j : V, j ≠ i := by
    by_contra! hall
    have hsum0 : ∑ j : V, y 0 j = y 0 i := by
      rw [← insert_erase (mem_univ i), sum_insert (notMem_erase i univ)]
      have hempty : Finset.univ.erase i = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun j hj ↦ (mem_erase.mp hj).1 (hall j)
      simp [hempty]
    exact (hy.init_lt_one i).ne (hsum0.symm.trans hy.sum_init)
  obtain ⟨j, hji⟩ := hex
  rw [← hy.sum_eq_one ht, ← insert_erase (mem_univ i), sum_insert (notMem_erase i univ)]
  have hj_pos : 0 < ∑ k ∈ Finset.univ.erase i, y t k :=
    sum_pos' (fun k _ ↦ hy.nonneg ht k) ⟨j, mem_erase.mpr ⟨hji, mem_univ j⟩, hy.pos ht j⟩
  linarith

/-- Every state fraction of a solution is bounded above by $1$ ($y_i(t) \le 1$) for all $t \ge 0$.
-/
theorem le_one (hy : M.IsSolution y) {t : ℝ} (ht : 0 ≤ t) (i : V) : y t i ≤ 1 := (hy.lt_one ht i).le

/-- For any solution `y` of `M`, $y_i(t) \in (0, 1)$ for all $t \ge 0$ and all $i \in V$. -/
theorem mem_Ioo (hy : M.IsSolution y) {t : ℝ} (ht : 0 ≤ t) (i : V) : y t i ∈ Set.Ioo 0 1 :=
  ⟨hy.pos ht i, hy.lt_one ht i⟩

/-- For any solution `y` of `M`, $y_i(t) \in [0, 1]$ for all $t \ge 0$ and all $i \in V$. -/
theorem mem_Icc (hy : M.IsSolution y) {t : ℝ} (ht : 0 ≤ t) (i : V) : y t i ∈ Set.Icc 0 1 :=
  ⟨hy.nonneg ht i, hy.le_one ht i⟩

/-- Along any solution `y` of `M`, $S_i(y(t)) \ge 0$ for all $t \ge 0$. -/
theorem unitOutflowRate_nonneg (hy : M.IsSolution y) {t : ℝ} (ht : 0 ≤ t) (i : V) :
    0 ≤ M.unitOutflowRate (y t) i := M.unitOutflowRate_nonneg (hy.nonneg ht) i

/-- Along any solution `y` of `M`, $O_i(y(t)) \ge 0$ for all $t \ge 0$. -/
theorem outflow_nonneg (hy : M.IsSolution y) {t : ℝ} (ht : 0 ≤ t) (i : V) :
    0 ≤ M.outflow (y t) i := M.outflow_nonneg (hy.nonneg ht) i

/-- Along any solution `y` of `M`, $I_i(y(t)) \ge 0$ for all $t \ge 0$. -/
theorem inflow_nonneg (hy : M.IsSolution y) {t : ℝ} (ht : 0 ≤ t) (i : V) :
    0 ≤ M.inflow (y t) i := M.inflow_nonneg (hy.nonneg ht) i

/-- Along any solution `y` of `M`, $S_i(y(t)) \le \sum_m \beta^i_{im}$ for all $t \ge 0$. -/
theorem unitOutflowRate_le (hy : M.IsSolution y) {t : ℝ} (ht : 0 ≤ t) (i : V) :
    M.unitOutflowRate (y t) i ≤ ∑ m : V, M.rate i i m := by
  rw [unitOutflowRate_def]
  refine sum_le_sum fun m _ ↦ ?_
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hy.le_one ht m) (M.rate_nonneg i i m)

/-- Along any solution `y` of `M`, $O_i(y(t)) \le \sum_m \beta^i_{im}$ for all $t \ge 0$. -/
theorem outflow_le (hy : M.IsSolution y) {t : ℝ} (ht : 0 ≤ t) (i : V) :
    M.outflow (y t) i ≤ ∑ m : V, M.rate i i m := by
  rw [outflow_def]
  have h1 := mul_le_mul_of_nonneg_left (hy.unitOutflowRate_le ht i) (hy.nonneg ht i)
  have h2 : y t i * ∑ m : V, M.rate i i m ≤ 1 * ∑ m : V, M.rate i i m :=
    mul_le_mul_of_nonneg_right (hy.le_one ht i) (sum_nonneg fun m _ ↦ M.rate_nonneg i i m)
  exact h1.trans (by simpa only [one_mul] using h2)

/-- Along any solution `y` of `M`, $I_i(y(t)) \le \sum_{k \in \mathscr{P}_i} O_k(y(t))$ for all
$t \ge 0$. -/
theorem inflow_le_sum_transitionPredecessors_outflow (hy : M.IsSolution y) {t : ℝ} (ht : 0 ≤ t)
    (i : V) : M.inflow (y t) i ≤ ∑ k ∈ M.transitionPredecessors i, M.outflow (y t) k :=
  M.inflow_le_sum_transitionPredecessors_outflow (hy.nonneg ht) i

end IsSolution

/-! ### Global forward existence and uniqueness on the open probability simplex -/

private def clampUnit (x : ℝ) : ℝ := max 0 (min 1 x)

private lemma clampUnit_nonneg (x : ℝ) : 0 ≤ clampUnit x := le_max_left 0 _

private lemma clampUnit_le_one (x : ℝ) : clampUnit x ≤ 1 :=
  max_le zero_le_one (min_le_left 1 x)

private lemma clampUnit_eq_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clampUnit x = x := by
  simp [clampUnit, min_eq_right h1, max_eq_right h0]

private lemma abs_clampUnit_sub_le (x y : ℝ) : |clampUnit x - clampUnit y| ≤ |x - y| := by
  refine abs_le.mpr ⟨?_, ?_⟩ <;>
    simp only [clampUnit, min_def, max_def] <;>
    split_ifs <;>
    linarith [le_abs_self (x - y), neg_le_abs (x - y)]

omit [DecidableEq V] in
private lemma abs_mul_clampUnit_sub_le (x y : V → ℝ) (a b : V) :
    |clampUnit (x a) * clampUnit (x b) - clampUnit (y a) * clampUnit (y b)| ≤
      2 * dist x y := by
  have heq : clampUnit (x a) * clampUnit (x b) - clampUnit (y a) * clampUnit (y b) =
      (clampUnit (x a) - clampUnit (y a)) * clampUnit (x b) +
        clampUnit (y a) * (clampUnit (x b) - clampUnit (y b)) := by ring
  rw [heq]
  have h1 : |(clampUnit (x a) - clampUnit (y a)) * clampUnit (x b)| ≤ dist x y := by
    rw [abs_mul, abs_of_nonneg (clampUnit_nonneg (x b))]
    have ha : |clampUnit (x a) - clampUnit (y a)| ≤ dist x y :=
      (abs_clampUnit_sub_le (x a) (y a)).trans (dist_le_pi_dist x y a)
    calc
      |clampUnit (x a) - clampUnit (y a)| * clampUnit (x b)
        ≤ dist x y * 1 :=
          mul_le_mul ha (clampUnit_le_one (x b)) (clampUnit_nonneg _) dist_nonneg
      _ = dist x y := mul_one _
  have h2 : |clampUnit (y a) * (clampUnit (x b) - clampUnit (y b))| ≤ dist x y := by
    rw [abs_mul, abs_of_nonneg (clampUnit_nonneg (y a))]
    have hb : |clampUnit (x b) - clampUnit (y b)| ≤ dist x y :=
      (abs_clampUnit_sub_le (x b) (y b)).trans (dist_le_pi_dist x y b)
    calc
      clampUnit (y a) * |clampUnit (x b) - clampUnit (y b)|
        ≤ 1 * dist x y :=
          mul_le_mul (clampUnit_le_one (y a)) hb (abs_nonneg _) zero_le_one
      _ = dist x y := one_mul _
  linarith [abs_add_le ((clampUnit (x a) - clampUnit (y a)) * clampUnit (x b))
    (clampUnit (y a) * (clampUnit (x b) - clampUnit (y b)))]

private def clampedNetFlow (M : DispersionModel V) (y : V → ℝ) : V → ℝ :=
  M.netFlow (fun j ↦ clampUnit (y j))

private lemma exists_lipschitzWith_clampedNetFlow (M : DispersionModel V) :
    ∃ K : NNReal, LipschitzWith K (clampedNetFlow M) := by
  let L : ℝ := ∑ i : V,
    ((∑ n ∈ Finset.univ.erase i, ∑ k : V, M.rate i n k * 2) + ∑ m : V, M.rate i i m * 2)
  have hL_nonneg : 0 ≤ L := sum_nonneg fun i _ ↦ add_nonneg
    (sum_nonneg fun n _ ↦ sum_nonneg fun k _ ↦ mul_nonneg (M.rate_nonneg i n k) zero_le_two)
    (sum_nonneg fun m _ ↦ mul_nonneg (M.rate_nonneg i i m) zero_le_two)
  refine ⟨L.toNNReal, LipschitzWith.of_dist_le' fun x y ↦ ?_⟩
  rw [dist_pi_le_iff (mul_nonneg hL_nonneg dist_nonneg)]
  intro i
  rw [Real.dist_eq]
  dsimp [clampedNetFlow]
  rw [netFlow_def, netFlow_def, sub_sub_sub_comm]
  have hin : |M.inflow (fun j ↦ clampUnit (x j)) i - M.inflow (fun j ↦ clampUnit (y j)) i| ≤
      (∑ n ∈ Finset.univ.erase i, ∑ k : V, M.rate i n k * 2) * dist x y := by
    rw [inflow_def, inflow_def, ← sum_sub_distrib, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ ↦ ?_)
    rw [← sum_sub_distrib, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ ?_)
    have hterm : M.rate i n k * clampUnit (x n) * clampUnit (x k) -
        M.rate i n k * clampUnit (y n) * clampUnit (y k) =
        M.rate i n k * (clampUnit (x n) * clampUnit (x k) -
          clampUnit (y n) * clampUnit (y k)) := by ring
    rw [hterm, abs_mul, abs_of_nonneg (M.rate_nonneg i n k), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_mul_clampUnit_sub_le x y n k) (M.rate_nonneg i n k)
  have hout : |M.outflow (fun j ↦ clampUnit (x j)) i - M.outflow (fun j ↦ clampUnit (y j)) i| ≤
      (∑ m : V, M.rate i i m * 2) * dist x y := by
    rw [outflow_eq_sum, outflow_eq_sum, ← sum_sub_distrib, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ ↦ ?_)
    have hterm : M.rate i i m * clampUnit (x i) * clampUnit (x m) -
        M.rate i i m * clampUnit (y i) * clampUnit (y m) =
        M.rate i i m * (clampUnit (x i) * clampUnit (x m) -
          clampUnit (y i) * clampUnit (y m)) := by ring
    rw [hterm, abs_mul, abs_of_nonneg (M.rate_nonneg i i m), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_mul_clampUnit_sub_le x y i m) (M.rate_nonneg i i m)
  have hLi : ((∑ n ∈ Finset.univ.erase i, ∑ k : V, M.rate i n k * 2) +
      ∑ m : V, M.rate i i m * 2) * dist x y ≤ L * dist x y := by
    dsimp only [L]
    refine mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun j : V ↦
        (∑ n ∈ Finset.univ.erase j, ∑ k : V, M.rate j n k * 2) + ∑ m : V, M.rate j j m * 2)
        (fun j _ ↦ add_nonneg ?_ ?_) (mem_univ i)) dist_nonneg
    · exact sum_nonneg fun n _ ↦ sum_nonneg fun k _ ↦ mul_nonneg (M.rate_nonneg j n k) zero_le_two
    · exact sum_nonneg fun m _ ↦ mul_nonneg (M.rate_nonneg j j m) zero_le_two
  linarith [abs_sub (M.inflow (fun j ↦ clampUnit (x j)) i - M.inflow (fun j ↦ clampUnit (y j)) i)
    (M.outflow (fun j ↦ clampUnit (x j)) i - M.outflow (fun j ↦ clampUnit (y j)) i)]

/-- For every interaction-driven dispersion model `M` and every initial distribution `y₀` in the
open probability simplex ($0 < y_0(i) < 1$ and $\sum_i y_0(i) = 1$), there exists a global solution
trajectory `y` with `M.IsSolution y` and `y 0 = y₀`. -/
theorem exists_isSolution_of_init (M : DispersionModel V) {y₀ : V → ℝ}
    (hpos : ∀ i : V, 0 < y₀ i) (hlt : ∀ i : V, y₀ i < 1) (hsum : ∑ i : V, y₀ i = 1) :
    ∃ y : ℝ → V → ℝ, M.IsSolution y ∧ y 0 = y₀ := by
  obtain ⟨K, hLip⟩ := exists_lipschitzWith_clampedNetFlow M
  let φ := TauCeti.flowOfLipschitz (clampedNetFlow M) hLip
  let y : ℝ → V → ℝ := fun t ↦ φ t y₀
  have hy0 : y 0 = y₀ := φ.map_zero_apply y₀
  have hderiv_clamped : ∀ t : ℝ, ∀ i : V,
      HasDerivAt (fun s ↦ y s i) (M.netFlow (fun j ↦ clampUnit (y t j)) i) t := fun t ↦
    hasDerivAt_pi.mp (TauCeti.hasDerivAt_flowOfLipschitz hLip y₀ t)
  have hsum_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ ∑ i : V, y s i) 0 t := fun t ↦ by
    have h := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hderiv_clamped t i
    simpa only [sum_fn, M.sum_netFlow_eq_zero] using h
  have hsum_eq : ∀ {t : ℝ}, 0 ≤ t → ∑ i : V, y t i = 1 := fun {t} ht ↦ by
    have hcont : ContinuousOn (fun s ↦ ∑ i : V, y s i) (Set.Icc 0 t) :=
      fun s _ ↦ (hsum_deriv s).continuousAt.continuousWithinAt
    have hright : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt (fun τ ↦ ∑ i : V, y τ i) 0 (Set.Ici s) s :=
      fun s _ ↦ (hsum_deriv s).hasDerivWithinAt
    exact (constant_of_has_deriv_right_zero hcont hright t ⟨ht, le_rfl⟩).trans (by rw [hy0, hsum])
  have hy_pos : ∀ {t : ℝ}, 0 ≤ t → ∀ i : V, 0 < y t i := fun {t} ht i ↦ by
    have : Nonempty V := ⟨i⟩
    by_contra! hnot
    let S : Set ℝ := {s ∈ Set.Icc 0 t | ∃ j : V, y s j ≤ 0}
    have hS_nonempty : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, i, hnot⟩
    have hS_eq : S = ⋃ j : V, {s ∈ Set.Icc 0 t | y s j ≤ 0} := by ext s; simp [S, exists_and_left]
    have hS_closed : IsClosed S := by
      rw [hS_eq]
      refine isClosed_iUnion_of_finite fun j ↦ ?_
      have hc : ContinuousOn (fun s ↦ y s j) (Set.Icc 0 t) :=
        fun s _ ↦ (hderiv_clamped s j).continuousAt.continuousWithinAt
      exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_compact : IsCompact S := IsCompact.of_isClosed_subset isCompact_Icc hS_closed
      fun _ hs ↦ hs.1
    let t₀ : ℝ := sInf S
    obtain ⟨⟨ht₀_nonneg, ht₀_le⟩, k, hyk_t₀⟩ := hS_compact.sInf_mem hS_nonempty
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_nonneg fun hzero ↦ by
      have hy0k : y 0 k ≤ 0 := hzero ▸ (hyk_t₀ : y t₀ k ≤ 0)
      rw [hy0] at hy0k
      exact not_lt_of_ge hy0k (hpos k)
    have hbefore_pos : ∀ τ ∈ Set.Ico 0 t₀, ∀ j : V, 0 < y τ j := fun τ hτ j ↦ by
      by_contra! hle
      exact not_lt_of_ge (csInf_le hS_compact.bddBelow ⟨⟨hτ.1, hτ.2.le.trans ht₀_le⟩, j, hle⟩) hτ.2
    have hbefore_clamp : ∀ τ ∈ Set.Ico 0 t₀, (fun j ↦ clampUnit (y τ j)) = y τ := fun τ hτ ↦ by
      funext j
      refine clampUnit_eq_self (hbefore_pos τ hτ j).le ?_
      rw [← hsum_eq hτ.1]
      exact single_le_sum (fun m _ ↦ (hbefore_pos τ hτ m).le) (mem_univ j)
    let B : ℝ := ∑ m : V, M.rate k k m
    let g : ℝ → ℝ := fun τ ↦ y τ k * Real.exp (B * τ)
    let g' : ℝ → ℝ :=
      fun τ ↦ (M.netFlow (fun j ↦ clampUnit (y τ j)) k + B * y τ k) * Real.exp (B * τ)
    have hg_deriv : ∀ τ : ℝ, HasDerivAt g (g' τ) τ := fun τ ↦ by
      have hd1 := hderiv_clamped τ k
      have hd2 : HasDerivAt (fun s ↦ Real.exp (B * s)) (Real.exp (B * τ) * B) τ := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id τ).const_mul B).exp
      convert hd1.mul hd2 using 1; dsimp [g']; ring
    have hg_cont : ContinuousOn g (Set.Icc 0 t₀) :=
      fun τ _ ↦ (hg_deriv τ).continuousAt.continuousWithinAt
    have hg_deriv_right : ∀ τ ∈ Set.Ico 0 t₀, HasDerivWithinAt g (g' τ) (Set.Ici τ) τ :=
      fun τ _ ↦ (hg_deriv τ).hasDerivWithinAt
    have hg_deriv_nonneg : ∀ τ ∈ Set.Ico 0 t₀, 0 ≤ g' τ := fun τ hτ ↦ by
      dsimp only [g']
      rw [hbefore_clamp τ hτ]
      have hyτ_nonneg : ∀ j, 0 ≤ y τ j := fun j ↦ (hbefore_pos τ hτ j).le
      have hin_nonneg : 0 ≤ M.inflow (y τ) k := M.inflow_nonneg hyτ_nonneg k
      have hunit_le : M.unitOutflowRate (y τ) k ≤ B := by
        rw [unitOutflowRate_def]
        refine sum_le_sum fun m _ ↦ ?_
        have hm1 : y τ m ≤ 1 := by
          rw [← hsum_eq hτ.1]
          exact single_le_sum (fun l _ ↦ hyτ_nonneg l) (mem_univ m)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hm1 (M.rate_nonneg k k m)
      have hout_le : M.outflow (y τ) k ≤ B * y τ k := by
        rw [outflow_def, mul_comm]
        exact mul_le_mul_of_nonneg_right hunit_le (hyτ_nonneg k)
      have hnet_nonneg : 0 ≤ M.netFlow (y τ) k + B * y τ k := by rw [netFlow_def]; linarith
      exact mul_nonneg hnet_nonneg (Real.exp_pos _).le
    have hg_le : g 0 ≤ g t₀ :=
      image_le_of_deriv_right_le_deriv_boundary continuousOn_const
        (fun τ _ ↦ hasDerivWithinAt_const τ (Set.Ici τ) (g 0)) le_rfl hg_cont hg_deriv_right
        hg_deriv_nonneg ⟨ht₀_pos.le, le_rfl⟩
    have hg0_pos : 0 < g 0 := by simpa [g, hy0] using hpos k
    have hgt₀_nonpos : g t₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hyk_t₀ (Real.exp_pos _).le
    exact not_lt_of_ge (hg_le.trans hgt₀_nonpos) hg0_pos
  refine ⟨y, ⟨fun i ↦ by simpa [hy0] using hpos i, fun i ↦ by simpa [hy0] using hlt i,
    by simpa [hy0] using hsum, fun t ht i ↦ ?_⟩, hy0⟩
  have hclamp_t : (fun j ↦ clampUnit (y t j)) = y t := by
    funext j
    refine clampUnit_eq_self (hy_pos ht j).le ?_
    rw [← hsum_eq ht]
    exact single_le_sum (fun m _ ↦ (hy_pos ht m).le) (mem_univ j)
  simpa only [hclamp_t] using hderiv_clamped t i

/-- Forward uniqueness on $[0, \infty)$: any two solutions of `M` with the same initial state
`y₁ 0 = y₂ 0` agree at all times $t \ge 0$. -/
theorem IsSolution.eqOn_Ici {M : DispersionModel V} {y₁ y₂ : ℝ → V → ℝ}
    (hy₁ : M.IsSolution y₁) (hy₂ : M.IsSolution y₂) (hinit : y₁ 0 = y₂ 0) :
    Set.EqOn y₁ y₂ (Set.Ici 0) := by
  obtain ⟨K, hLip⟩ := exists_lipschitzWith_clampedNetFlow M
  have hcurve : ∀ {z : ℝ → V → ℝ}, M.IsSolution z →
      IsIntegralCurveOn z (fun _ w ↦ clampedNetFlow M w) (Set.Ici 0) := fun {z} hz t ht ↦ by
    have hclamp : (fun j ↦ clampUnit (z t j)) = z t :=
      funext fun j ↦ clampUnit_eq_self (hz.nonneg ht j) (hz.le_one ht j)
    have hpi : HasDerivAt z (clampedNetFlow M (z t)) t := by
      dsimp [clampedNetFlow]
      rw [hclamp, hasDerivAt_pi]
      exact hz.hasDerivAt_apply t ht
    exact hpi.hasDerivWithinAt
  intro t ht
  have hsub : Set.uIcc 0 t ⊆ Set.Ici 0 := by
    rw [Set.uIcc_of_le ht]
    exact Set.Icc_subset_Ici_self
  have h1 := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hLip (hcurve hy₁) hsub
  have h2 := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hLip (hcurve hy₂) hsub
  rw [h1, h2, hinit]

end DispersionModel
end Papers.arxiv_2511_02437
