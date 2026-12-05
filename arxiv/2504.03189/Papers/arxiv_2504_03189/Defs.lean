module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohith Reddy Mada, Rajasekhar Anguluri,
   "Structure Learning via ADMM in Networks obeying Conservation Laws", arXiv:2504.03189,
   https://arxiv.org/abs/2504.03189. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Preliminaries: Graph Laplacians, Conservation Laws, and Regularized MLE

Foundational definitions and structural lemmas from Section 2 (`sec: prelims`) and Section 4
(`sec: simulations`) of Rohith Reddy Mada and Rajasekhar Anguluri,
*Structure Learning via ADMM in Networks obeying Conservation Laws* (`arXiv:2504.03189`;
`main.tex`).

## Main declarations

- `fullLaplacian`, `reducedLaplacian`, `weightSupportGraph`: full $(p+1) \times (p+1)$ weighted
  graph Laplacian, $p \times p$ reduced Laplacian obtained by deleting reference node $0$, and
  its positive-weight support graph (`sec: prelims`, lines 324–336).
- `fullLaplacian_eq_weightedLapMatrix`, `reducedLaplacian_eq_groundedLapMatrix`: exact bridges to
  `SimpleGraph.weightedLapMatrix` and `SimpleGraph.groundedLapMatrix`.
- `two_mul_dotProduct_fullLaplacian_mulVec`, `fullLaplacian_posSemidef`,
  `reducedLaplacian_posDef_of_connected`: positive semidefiniteness of the full Laplacian and
  symmetric positive definiteness (hence invertibility) of the reduced Laplacian of a connected
  positively-weighted network (`sec: prelims`, line 335).
- `benchmarkLaplacian`, `benchmarkLaplacian_posDef_of_posSemidef`: shifted adjacency Laplacian
  $A + \varepsilon I$ (`sec: simulations`, line 754).
- `outputPrecision`, `outputPrecision_posDef`, `sampleCovariance`, `sampleCovariance_posSemidef`,
  `sampleCovariance_posDef_of_span_top`: precision law $\Theta_y = L^* \Theta_x L^*$ and empirical
  sample covariance $S = N^{-1} \sum_{t=1}^N y_t y_t^\top$ (`sec: prelims`, lines 415–416, 464).
- `offDiagL1Norm`, `unregNegLogLik`, `regMleObjective`: off-diagonal $\ell_1$ penalty
  $\|L\|_{1,\mathrm{off}}$ and $\ell_1$-regularized Gaussian maximum likelihood objective
  (`eq:log-likelihood-L`, `eq: log-det0`, `eq: first`, `eq: second`).
- `edgeFScore`, `offDiagLInfNorm`, `rescaledSampleSize`: structural recovery F-score, worst-case
  off-diagonal error, and rescaled sample complexity $\tau = N / (d^2 \log p)$
  (`sec: simulations`, lines 740–746).

## Source correspondence

`main.tex`:
- `sec: prelims` (lines 324–336), `Fig. \ref{eq: sparsity of L}` (lines 399–403):
  `fullLaplacian`, `reducedLaplacian`, `weightSupportGraph`, `reducedLaplacian_posDef_of_connected`.
- `eq:log-likelihood-L` (line 425), `eq: log-det0` (line 432): `outputPrecision`,
  `sampleCovariance`, `offDiagL1Norm`, `unregNegLogLik`, `regMleObjective`.
- `sec: simulations` (lines 740–754): `edgeFScore`, `offDiagLInfNorm`, `rescaledSampleSize`,
  `benchmarkLaplacian`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` and `ErrataWitnesses.lean` for
discrepancies in Sections 3–4.
-/

@[expose] public section

noncomputable section

open Matrix SimpleGraph
open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2504_03189

/-! ### 1. Full and Reduced Weighted Graph Laplacians -/

section GraphLaplacian

/-- Full $(p + 1) \times (p + 1)$ weighted graph Laplacian on vertex set
`Fin (p + 1) = {0, 1, ..., p}` induced by edge weights `a : Fin (p + 1) → Fin (p + 1) → ℝ`:
`[L^*_full]_{ij} = -a_{ij}` for `i ≠ j` and `∑_{k ≠ i} a_{ik}` for `i = j`. -/
def fullLaplacian {p : ℕ} (a : Fin (p + 1) → Fin (p + 1) → ℝ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then ∑ k ∈ Finset.univ.erase i, a i k else -a i j

/-- Definitional formula for `fullLaplacian`. -/
lemma fullLaplacian_def {p : ℕ} (a : Fin (p + 1) → Fin (p + 1) → ℝ) :
    fullLaplacian a = Matrix.of fun i j ↦
      if i = j then ∑ k ∈ Finset.univ.erase i, a i k else -a i j := rfl

/-- Diagonal entry of `fullLaplacian a`. -/
@[simp]
lemma fullLaplacian_apply_same {p : ℕ} (a : Fin (p + 1) → Fin (p + 1) → ℝ) (i : Fin (p + 1)) :
    fullLaplacian a i i = ∑ k ∈ Finset.univ.erase i, a i k := by
  simp [fullLaplacian_def]

/-- Off-diagonal entry of `fullLaplacian a`. -/
@[simp]
lemma fullLaplacian_apply_of_ne {p : ℕ} (a : Fin (p + 1) → Fin (p + 1) → ℝ)
    {i j : Fin (p + 1)} (hij : i ≠ j) :
    fullLaplacian a i j = -a i j := by
  simp [fullLaplacian_def, hij]

/-- `fullLaplacian a` is symmetric whenever the weight function `a` is symmetric. -/
theorem isSymm_fullLaplacian {p : ℕ} {a : Fin (p + 1) → Fin (p + 1) → ℝ}
    (ha : ∀ i j, a i j = a j i) : (fullLaplacian a).IsSymm := by
  ext i j
  rw [transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [fullLaplacian_apply_of_ne a (Ne.symm hij), fullLaplacian_apply_of_ne a hij, ha j i]

/-- Every row of `fullLaplacian a` sums to zero. -/
theorem sum_row_fullLaplacian_eq_zero {p : ℕ} (a : Fin (p + 1) → Fin (p + 1) → ℝ)
    (i : Fin (p + 1)) : ∑ j : Fin (p + 1), fullLaplacian a i j = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), fullLaplacian_apply_same]
  have hoff : (∑ j ∈ Finset.univ.erase i, fullLaplacian a i j) =
      ∑ j ∈ Finset.univ.erase i, -a i j :=
    Finset.sum_congr rfl fun j hj ↦ fullLaplacian_apply_of_ne a (Finset.ne_of_mem_erase hj).symm
  rw [hoff, Finset.sum_neg_distrib, add_neg_cancel]

/-- Every column of `fullLaplacian a` sums to zero when `a` is symmetric. -/
theorem sum_col_fullLaplacian_eq_zero {p : ℕ} {a : Fin (p + 1) → Fin (p + 1) → ℝ}
    (ha : ∀ i j, a i j = a j i) (j : Fin (p + 1)) :
    ∑ i : Fin (p + 1), fullLaplacian a i j = 0 := by
  have hsymm := isSymm_fullLaplacian ha
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (sum_row_fullLaplacian_eq_zero a j)
  simpa [transpose_apply] using congrFun (congrFun hsymm.eq j) i

/-- Bridge to `SimpleGraph.weightedLapMatrix`: when `G` contains all edges with nonzero weight,
`fullLaplacian a` coincides with `G.weightedLapMatrix a`. -/
theorem fullLaplacian_eq_weightedLapMatrix {p : ℕ} (G : SimpleGraph (Fin (p + 1)))
    {a : Fin (p + 1) → Fin (p + 1) → ℝ}
    (ha : ∀ i j, a i j = a j i)
    (hsupp : ∀ i j, i ≠ j → ¬G.Adj i j → a i j = 0) :
    fullLaplacian a = G.weightedLapMatrix a := by
  classical
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [fullLaplacian_apply_same, G.weightedLapMatrix_apply_same,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (G.loopless.irrefl i h)), zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    by_cases hadj : G.Adj k i
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hadj)), ha i k]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hadj h)),
        hsupp i k hki.symm (fun h ↦ hadj h.symm)]
  · rw [fullLaplacian_apply_of_ne a hij, G.weightedLapMatrix_apply_of_ne a hij]
    by_cases hadj : G.Adj i j
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hadj))]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hadj h)), hsupp i j hij hadj, neg_zero]

/-- Reduced $p \times p$ Laplacian matrix $L^*$ formed by deleting row $0$ and column $0$ from
`fullLaplacian a` (`sec: prelims`, line 335). -/
def reducedLaplacian {p : ℕ} (a : Fin (p + 1) → Fin (p + 1) → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (fullLaplacian a).submatrix Fin.succ Fin.succ

/-- Definitional formula for `reducedLaplacian`. -/
lemma reducedLaplacian_def {p : ℕ} (a : Fin (p + 1) → Fin (p + 1) → ℝ) :
    reducedLaplacian a = (fullLaplacian a).submatrix Fin.succ Fin.succ := rfl

/-- Entrywise evaluation of `reducedLaplacian a`. -/
@[simp]
lemma reducedLaplacian_apply {p : ℕ} (a : Fin (p + 1) → Fin (p + 1) → ℝ) (i j : Fin p) :
    reducedLaplacian a i j = fullLaplacian a i.succ j.succ := rfl

/-- Off-diagonal entries of `reducedLaplacian a` encode the edge weights between nodes
`i.succ` and `j.succ` (`Fig. \ref{eq: sparsity of L}`). -/
theorem reducedLaplacian_ne_zero_iff {p : ℕ} (a : Fin (p + 1) → Fin (p + 1) → ℝ)
    {i j : Fin p} (hij : i ≠ j) :
    reducedLaplacian a i j ≠ 0 ↔ a i.succ j.succ ≠ 0 := by
  have hsucc : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective p h)
  rw [reducedLaplacian_apply, fullLaplacian_apply_of_ne a hsucc, neg_ne_zero]

/-- `reducedLaplacian a` is symmetric whenever `a` is symmetric. -/
theorem isSymm_reducedLaplacian {p : ℕ} {a : Fin (p + 1) → Fin (p + 1) → ℝ}
    (ha : ∀ i j, a i j = a j i) : (reducedLaplacian a).IsSymm := by
  ext i j
  rw [transpose_apply, reducedLaplacian_apply, reducedLaplacian_apply]
  simpa [transpose_apply] using congrFun (congrFun (isSymm_fullLaplacian ha).eq i.succ) j.succ

/-- Bridge to `SimpleGraph.groundedLapMatrix`: deleting node `0` from the cone-weighted graph
yields `G.groundedLapMatrix w d`. -/
theorem reducedLaplacian_eq_groundedLapMatrix {p : ℕ} (G : SimpleGraph (Fin p))
    (w : Fin p → Fin p → ℝ) (d : Fin p → ℝ)
    (hw : ∀ i j, w i j = w j i)
    (hsupp : ∀ i j, i ≠ j → ¬G.Adj i j → w i j = 0) :
    let e : Option (Fin p) ≃ Fin (p + 1) :=
      { toFun := fun u ↦ Option.casesOn u (0 : Fin (p + 1)) Fin.succ
        invFun := Fin.cases none some
        left_inv := fun u ↦ by cases u <;> rfl
        right_inv := fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
    reducedLaplacian (fun i j ↦ coneWeight w d (e.symm i) (e.symm j)) =
      G.groundedLapMatrix w d := by
  intro e
  classical
  ext i j
  rw [reducedLaplacian_apply]
  by_cases hij : i = j
  · subst hij
    rw [fullLaplacian_apply_same, G.groundedLapMatrix_apply_same]
    have hsum_eq : (∑ k ∈ Finset.univ.erase i.succ,
          coneWeight w d (e.symm i.succ) (e.symm k)) =
        d i + ∑ m : Fin p, if G.Adj m i then w m i else 0 := by
      have htot : (∑ k : Fin (p + 1), if k = i.succ then 0 else
            coneWeight w d (e.symm i.succ) (e.symm k)) =
          ∑ k ∈ Finset.univ.erase i.succ,
            coneWeight w d (e.symm i.succ) (e.symm k) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.succ)]
        simp only [ite_true, zero_add]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
      rw [← htot, Fin.sum_univ_succ,
        ite_eq_right_iff.mpr (fun h ↦ False.elim ((Fin.succ_ne_zero i).symm h))]
      have h0 : coneWeight w d (e.symm i.succ) (e.symm 0) = d i := by simp [e]
      rw [h0]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hmi : m = i
      · subst hmi
        simp
      · have hsucc : m.succ ≠ i.succ := fun h ↦ hmi (Fin.succ_injective p h)
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hsucc h))]
        have hcw : coneWeight w d (e.symm i.succ) (e.symm m.succ) = w m i := by
          simpa [e] using hw i m
        rw [hcw]
        by_cases hadj : G.Adj m i
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hadj))]
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hadj h)), hsupp m i hmi hadj]
    rw [hsum_eq, add_comm]
  · have hsucc : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective p h)
    rw [fullLaplacian_apply_of_ne _ hsucc, G.groundedLapMatrix_apply_of_ne w d hij,
      G.weightedLapMatrix_apply_of_ne w hij]
    have hcw : coneWeight w d (e.symm i.succ) (e.symm j.succ) = w i j := by simp [e]
    rw [hcw]
    by_cases hadj : G.Adj i j
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hadj))]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hadj h)), hsupp i j hij hadj, neg_zero]

/-- Quadratic form identity for `fullLaplacian a`:
`2 * (u ⬝ᵥ fullLaplacian a *ᵥ u) = ∑ i, ∑ j, a i j * (u i - u j) ^ 2`. -/
theorem two_mul_dotProduct_fullLaplacian_mulVec {p : ℕ}
    {a : Fin (p + 1) → Fin (p + 1) → ℝ} (ha : ∀ i j, a i j = a j i)
    (u : Fin (p + 1) → ℝ) :
    2 * (u ⬝ᵥ (fullLaplacian a *ᵥ u)) =
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), a i j * (u i - u j) ^ 2 := by
  have h1 : u ⬝ᵥ (fullLaplacian a *ᵥ u) =
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), a i j * (u i * (u i - u j)) := by
    simp only [dotProduct, mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), fullLaplacian_apply_same,
      mul_add, Finset.mul_sum]
    have hdiag : u i * ((∑ k ∈ Finset.univ.erase i, a i k) * u i) =
        ∑ j ∈ Finset.univ.erase i, a i j * (u i * u i) := by
      rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hoff : (∑ j ∈ Finset.univ.erase i, u i * (fullLaplacian a i j * u j)) =
        ∑ j ∈ Finset.univ.erase i, -(a i j * (u i * u j)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [fullLaplacian_apply_of_ne a (Finset.ne_of_mem_erase hj).symm]; ring
    rw [hdiag, hoff, ← Finset.sum_add_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, mul_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : u ⬝ᵥ (fullLaplacian a *ᵥ u) =
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), a i j * (u j * (u j - u i)) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ha j i]
  have hsum : (∑ i : Fin (p + 1), ∑ j : Fin (p + 1), a i j * (u i * (u i - u j))) +
      (∑ i : Fin (p + 1), ∑ j : Fin (p + 1), a i j * (u j * (u j - u i))) =
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), a i j * (u i - u j) ^ 2 := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- For symmetric nonnegative weights `a`, `fullLaplacian a` is positive semidefinite. -/
theorem fullLaplacian_posSemidef {p : ℕ} {a : Fin (p + 1) → Fin (p + 1) → ℝ}
    (ha_symm : ∀ i j, a i j = a j i) (ha_nonneg : ∀ i j, 0 ≤ a i j) :
    (fullLaplacian a).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_fullLaplacian ha_symm) fun u ↦ ?_
  rw [star_trivial]
  have hquad := two_mul_dotProduct_fullLaplacian_mulVec ha_symm u
  have hsum : 0 ≤ ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), a i j * (u i - u j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (ha_nonneg i j) (sq_nonneg _)
  linarith

/-- Quadratic form identity for `reducedLaplacian a`: extending `v : Fin p → ℝ` by `0` at node `0`
recovers the quadratic form of `fullLaplacian a`. -/
theorem dotProduct_reducedLaplacian_mulVec_eq {p : ℕ}
    (a : Fin (p + 1) → Fin (p + 1) → ℝ) (v : Fin p → ℝ) :
    v ⬝ᵥ (reducedLaplacian a *ᵥ v) =
      (Fin.cons (0 : ℝ) v) ⬝ᵥ (fullLaplacian a *ᵥ Fin.cons (0 : ℝ) v) := by
  simp [dotProduct, mulVec, reducedLaplacian_apply, Fin.sum_univ_succ]

/-- Positive-weight support graph on `Fin (p + 1)`: `i` and `j` are adjacent iff `i ≠ j` and
`0 < a i j`. -/
def weightSupportGraph {p : ℕ} (a : Fin (p + 1) → Fin (p + 1) → ℝ)
    (ha_symm : ∀ i j, a i j = a j i) : SimpleGraph (Fin (p + 1)) where
  Adj i j := i ≠ j ∧ 0 < a i j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, ha_symm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- If the network on `{0, 1, ..., p}` is connected under positive edge weights, then the
reduced Laplacian $L^* \in \mathbb{R}^{p \times p}$ is symmetric positive definite, hence
invertible (`sec: prelims`, line 335). -/
theorem reducedLaplacian_posDef_of_connected {p : ℕ} {a : Fin (p + 1) → Fin (p + 1) → ℝ}
    (ha_symm : ∀ i j, a i j = a j i) (ha_nonneg : ∀ i j, 0 ≤ a i j)
    (hconn : (weightSupportGraph a ha_symm).Connected) :
    (reducedLaplacian a).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isSymm_reducedLaplacian ha_symm) fun v hv ↦ ?_
  rw [star_trivial]
  set u : Fin (p + 1) → ℝ := Fin.cons 0 v
  have hnonneg : 0 ≤ v ⬝ᵥ (reducedLaplacian a *ᵥ v) := by
    rw [dotProduct_reducedLaplacian_mulVec_eq]
    have h := (fullLaplacian_posSemidef ha_symm ha_nonneg).dotProduct_mulVec_nonneg u
    simpa only [star_trivial] using h
  refine lt_of_le_of_ne hnonneg fun heq ↦ hv ?_
  have hsum_zero : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), a i j * (u i - u j) ^ 2 = 0 := by
    rw [← two_mul_dotProduct_fullLaplacian_mulVec ha_symm u,
      ← dotProduct_reducedLaplacian_mulVec_eq, ← heq, mul_zero]
  have hadj_eq : ∀ i j : Fin (p + 1), (weightSupportGraph a ha_symm).Adj i j → u i = u j := by
    intro i j hadj
    have houter := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ ↦
      Finset.sum_nonneg fun j' _ ↦ mul_nonneg (ha_nonneg i' j') (sq_nonneg _))).mp
      hsum_zero i (Finset.mem_univ i)
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦
      mul_nonneg (ha_nonneg i j') (sq_nonneg _))).mp houter j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hinner with h0 | hsq
    · exact False.elim (hadj.2.ne' h0)
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hwalk_eq : ∀ {i j : Fin (p + 1)}, (weightSupportGraph a ha_symm).Walk i j → u i = u j := by
    intro i j w
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hadj_eq _ _ h).trans ih
  ext k
  have hk : u k.succ = u 0 := hwalk_eq (hconn.preconnected k.succ 0).some
  simpa [u] using hk

end GraphLaplacian

/-! ### 2. Benchmark Shifted Laplacian, Gaussian Precision Law, and MLE Objective -/

section ObjectiveAndMetrics

/-- Benchmark ground-truth precision/Laplacian matrix $L^* = A + \varepsilon I_p$ used in
Section 4 (`sec: simulations`, line 754). -/
def benchmarkLaplacian {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (eps : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  A + eps • (1 : Matrix (Fin p) (Fin p) ℝ)

/-- Definitional formula for `benchmarkLaplacian`. -/
lemma benchmarkLaplacian_def {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (eps : ℝ) :
    benchmarkLaplacian A eps = A + eps • (1 : Matrix (Fin p) (Fin p) ℝ) := rfl

/-- When $A$ is positive semidefinite and $\varepsilon > 0$, $A + \varepsilon I_p$ is positive
definite (`sec: simulations`, line 754). -/
theorem benchmarkLaplacian_posDef_of_posSemidef {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) {eps : ℝ} (heps : 0 < eps) :
    (benchmarkLaplacian A eps).PosDef :=
  Matrix.PosDef.posSemidef_add hA ((PosDef.one (n := Fin p) (R := ℝ)).smul heps)

/-- Off-diagonal entries of $A + \varepsilon I_p$ coincide with those of $A$, so
$A + \varepsilon I_p$ preserves the off-diagonal sparsity pattern of $A$
(`sec: simulations`, line 754). -/
@[simp]
theorem benchmarkLaplacian_apply_of_ne {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (eps : ℝ)
    {i j : Fin p} (hij : i ≠ j) :
    benchmarkLaplacian A eps i j = A i j := by
  simp [benchmarkLaplacian_def, Matrix.one_apply_ne hij]

/-- Output inverse covariance matrix $\Theta_y = L^* \Theta_x L^*$ induced by the linear
conservation law $x = L^* y$ (`sec: prelims`, line 416). -/
def outputPrecision {p : ℕ} (LStar Θx : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  LStar * Θx * LStar

/-- Definitional formula for `outputPrecision`. -/
lemma outputPrecision_def {p : ℕ} (LStar Θx : Matrix (Fin p) (Fin p) ℝ) :
    outputPrecision LStar Θx = LStar * Θx * LStar := rfl

/-- When $L^*$ and $\Theta_x$ are symmetric positive definite, $\Theta_y = L^* \Theta_x L^*$ is
symmetric positive definite. -/
theorem outputPrecision_posDef {p : ℕ} {LStar Θx : Matrix (Fin p) (Fin p) ℝ}
    (hLStar : LStar.PosDef) (hΘx : Θx.PosDef) :
    (outputPrecision LStar Θx).PosDef := by
  have h := hΘx.conjTranspose_mul_mul_same (B := LStar) hLStar.mulVec_injective
  have hT : LStarᴴ = LStar := hLStar.isHermitian.eq
  rwa [hT] at h

/-- Empirical sample covariance matrix $S = N^{-1} \sum_{t=1}^N y_t y_t^\top$ from $N$ sample
vectors $y_1, \dots, y_N \in \mathbb{R}^p$ (`sec: prelims`, lines 416, 798). -/
def sampleCovariance {N p : ℕ} (y : Fin N → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ((N : ℝ)⁻¹) • ∑ t : Fin N, Matrix.vecMulVec (y t) (y t)

/-- Definitional formula for `sampleCovariance`. -/
lemma sampleCovariance_def {N p : ℕ} (y : Fin N → Fin p → ℝ) :
    sampleCovariance y = ((N : ℝ)⁻¹) • ∑ t : Fin N, Matrix.vecMulVec (y t) (y t) := rfl

/-- The empirical sample covariance matrix $S$ is always symmetric positive semidefinite. -/
theorem sampleCovariance_posSemidef {N p : ℕ} (y : Fin N → Fin p → ℝ) :
    (sampleCovariance y).PosSemidef := by
  refine (posSemidef_sum Finset.univ fun t _ ↦ ?_).smul (inv_nonneg.mpr (Nat.cast_nonneg N))
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star (y t)

/-- When $N > 0$ and the sample vectors $y_1, \dots, y_N$ span $\mathbb{R}^p$ (which holds with
probability one when $N > p$ for non-degenerate Gaussian observations; Dykstra 1970, cited at
`main.tex:464`), the sample covariance matrix $S$ is positive definite. -/
theorem sampleCovariance_posDef_of_span_top {N p : ℕ} (hN : 0 < N) {y : Fin N → Fin p → ℝ}
    (hspan : Submodule.span ℝ (Set.range y) = ⊤) :
    (sampleCovariance y).PosDef := by
  have hpsd := sampleCovariance_posSemidef y
  refine PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun v hv ↦ ?_
  rw [star_trivial]
  have hnonneg : 0 ≤ v ⬝ᵥ (sampleCovariance y *ᵥ v) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
  refine lt_of_le_of_ne hnonneg fun heq ↦ hv ?_
  have hquad : v ⬝ᵥ (sampleCovariance y *ᵥ v) =
      ((N : ℝ)⁻¹) * ∑ t : Fin N, (v ⬝ᵥ y t) ^ 2 := by
    simp only [sampleCovariance_def, smul_mulVec, dotProduct_smul, smul_eq_mul,
      sum_mulVec, dotProduct_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [dotProduct, mulVec, vecMulVec_apply]
    have hinner : (∑ i : Fin p, v i * ∑ j : Fin p, y t i * y t j * v j) =
        (∑ i : Fin p, v i * y t i) * (∑ j : Fin p, v j * y t j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hinner, sq]
  rw [hquad] at heq
  have hNpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  have hsum0 : ∑ t : Fin N, (v ⬝ᵥ y t) ^ 2 = 0 :=
    (mul_eq_zero.mp heq.symm).resolve_left hNpos.ne'
  have horth : ∀ t : Fin N, v ⬝ᵥ y t = 0 := fun t ↦
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      hsum0 t (Finset.mem_univ t))
  have horth_span : ∀ w ∈ Submodule.span ℝ (Set.range y), v ⬝ᵥ w = 0 := by
    intro w hw_mem
    induction hw_mem using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨t, rfl⟩
      exact horth t
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ => simp [dotProduct_add, ih₁, ih₂]
    | smul c x _ ih => simp [dotProduct_smul, ih]
  have hvv : v ⬝ᵥ v = 0 := horth_span v (by rw [hspan]; trivial)
  ext i
  have hsq_i : v i ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      (by simpa [dotProduct, sq] using hvv) i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hsq_i

/-- Off-diagonal $\ell_1$-norm $\|L\|_{1,\mathrm{off}} = \sum_{i \neq j} |L_{ij}|$
(`sec: prelims`, line 439). -/
def offDiagL1Norm {n : Type*} [Fintype n] [DecidableEq n] (L : Matrix n n ℝ) : ℝ :=
  ∑ i : n, ∑ j ∈ Finset.univ.erase i, |L i j|

/-- Definitional formula for `offDiagL1Norm`. -/
lemma offDiagL1Norm_def {n : Type*} [Fintype n] [DecidableEq n] (L : Matrix n n ℝ) :
    offDiagL1Norm L = ∑ i : n, ∑ j ∈ Finset.univ.erase i, |L i j| := rfl

/-- `offDiagL1Norm L` is always nonnegative. -/
theorem offDiagL1Norm_nonneg {n : Type*} [Fintype n] [DecidableEq n] (L : Matrix n n ℝ) :
    0 ≤ offDiagL1Norm L :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `offDiagL1Norm L = 0` iff `L` is diagonal (`L i j = 0` for all `i ≠ j`). -/
theorem offDiagL1Norm_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n] (L : Matrix n n ℝ) :
    offDiagL1Norm L = 0 ↔ ∀ i j, i ≠ j → L i j = 0 := by
  rw [offDiagL1Norm_def]
  constructor
  · intro h i j hij
    have hi : ∑ j' ∈ Finset.univ.erase i, |L i j'| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp h i (Finset.mem_univ i)
    have hj : |L i j| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp
        hi j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    exact abs_eq_zero.mp hj
  · intro h
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    rw [h i j (Finset.ne_of_mem_erase hj).symm, abs_zero]

/-- Unregularized negative log-likelihood $f(L) = \mathrm{Tr}(S L \Theta_x L) - 2 \log\det(L)$
(`eq:log-likelihood-L`, `eq: first`). -/
def unregNegLogLik {n : Type*} [Fintype n] [DecidableEq n]
    (S Θx L : Matrix n n ℝ) : ℝ :=
  (S * L * Θx * L).trace - 2 * Real.log L.det

/-- Definitional formula for `unregNegLogLik`. -/
lemma unregNegLogLik_def {n : Type*} [Fintype n] [DecidableEq n]
    (S Θx L : Matrix n n ℝ) :
    unregNegLogLik S Θx L = (S * L * Θx * L).trace - 2 * Real.log L.det := rfl

/-- $\ell_1$-regularized maximum likelihood objective
$J_\lambda(L) = \mathrm{Tr}(S L \Theta_x L) - 2 \log\det(L) + \lambda \|L\|_{1,\mathrm{off}}$
(`eq: log-det0`). -/
def regMleObjective {n : Type*} [Fintype n] [DecidableEq n]
    (S Θx : Matrix n n ℝ) (lam : ℝ) (L : Matrix n n ℝ) : ℝ :=
  unregNegLogLik S Θx L + lam * offDiagL1Norm L

/-- Definitional formula for `regMleObjective`. -/
lemma regMleObjective_def {n : Type*} [Fintype n] [DecidableEq n]
    (S Θx : Matrix n n ℝ) (lam : ℝ) (L : Matrix n n ℝ) :
    regMleObjective S Θx lam L = unregNegLogLik S Θx L + lam * offDiagL1Norm L := rfl

/-- At $\lambda = 0$, `regMleObjective` coincides with `unregNegLogLik`. -/
@[simp]
theorem regMleObjective_zero {n : Type*} [Fintype n] [DecidableEq n]
    (S Θx L : Matrix n n ℝ) :
    regMleObjective S Θx 0 L = unregNegLogLik S Θx L := by
  simp [regMleObjective_def]

/-- Structural recovery F-score
$\mathrm{F\text{-}score} = \frac{2\mathrm{TP}}{2\mathrm{TP} + \mathrm{FP} + \mathrm{FN}}$
(`sec: simulations`, line 742). -/
def edgeFScore (tp fp fn : ℕ) : ℝ :=
  (2 * (tp : ℝ)) / (2 * (tp : ℝ) + (fp : ℝ) + (fn : ℝ))

/-- Definitional formula for `edgeFScore`. -/
lemma edgeFScore_def (tp fp fn : ℕ) :
    edgeFScore tp fp fn = (2 * (tp : ℝ)) / (2 * (tp : ℝ) + (fp : ℝ) + (fn : ℝ)) := rfl

/-- `edgeFScore tp fp fn` always lies in $[0, 1]$ (`sec: simulations`, line 742). -/
theorem edgeFScore_mem_Icc (tp fp fn : ℕ) :
    edgeFScore tp fp fn ∈ Set.Icc (0 : ℝ) 1 := by
  rw [edgeFScore_def]
  have htp : (0 : ℝ) ≤ 2 * (tp : ℝ) := by positivity
  have hfp : (0 : ℝ) ≤ (fp : ℝ) := Nat.cast_nonneg fp
  have hfn : (0 : ℝ) ≤ (fn : ℝ) := Nat.cast_nonneg fn
  refine ⟨div_nonneg htp (by linarith), ?_⟩
  by_cases hden : 2 * (tp : ℝ) + (fp : ℝ) + (fn : ℝ) = 0
  · rw [hden, div_zero]; exact zero_le_one
  · have hpos : 0 < 2 * (tp : ℝ) + (fp : ℝ) + (fn : ℝ) :=
      lt_of_le_of_ne (by linarith) (Ne.symm hden)
    exact (div_le_one hpos).mpr (by linarith)

/-- Worst-case off-diagonal $\ell_\infty$ entrywise error
$\max_{i \neq j} |A_{ij}|$ (`Figs. 2–4` captions, lines 819, 825, 833). -/
def offDiagLInfNorm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : ℝ :=
  ((Finset.sup Finset.univ fun i : n ↦
    Finset.sup (Finset.univ.erase i) fun j ↦ Real.toNNReal |A i j| : ℝ≥0) : ℝ)

/-- `offDiagLInfNorm A` is always nonnegative. -/
theorem offDiagLInfNorm_nonneg {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    0 ≤ offDiagLInfNorm A :=
  NNReal.coe_nonneg _

/-- Rescaled sample complexity $\tau = N / (d^2 \log p)$ (`sec: simulations`, line 746). -/
def rescaledSampleSize (N d p : ℕ) : ℝ :=
  (N : ℝ) / (((d : ℝ) ^ 2) * Real.log (p : ℝ))

/-- Definitional formula for `rescaledSampleSize`. -/
lemma rescaledSampleSize_def (N d p : ℕ) :
    rescaledSampleSize N d p = (N : ℝ) / (((d : ℝ) ^ 2) * Real.log (p : ℝ)) := rfl

/-- The rescaled sample size $\tau = N / (d^2 \log p)$ is nonnegative (`sec: simulations`,
line 746). -/
theorem rescaledSampleSize_nonneg (N d p : ℕ) :
    0 ≤ rescaledSampleSize N d p := by
  rw [rescaledSampleSize_def]
  refine div_nonneg (Nat.cast_nonneg N) (mul_nonneg (sq_nonneg _) ?_)
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · exact Real.log_nonneg (by exact_mod_cast hp)

end ObjectiveAndMetrics

end Papers.arxiv_2504_03189
