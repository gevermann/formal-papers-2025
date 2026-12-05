module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eva Mikušová and Iveta Hnětynková,
   "Fast Flexible LSQR with a Hybrid Variant for Efficient Large-Scale Regularization",
   arXiv:2506.19666 (2025-06-24), https://arxiv.org/abs/2506.19666. Original paper
   copyright (c) 2025 Eva Mikušová and Iveta Hnětynková, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.WeightedGMRES
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2506_19666.FlexibleCGLS

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Flexible CGLS (FCGLS): Orthogonality, Least-Squares Optimality, and Span Recurrence

Formalization of the orthogonality relations, step-size positivity, residual-norm optimality, and
normal-residual span recurrence for Flexible CGLS (FCGLS) from Sections 2, 4.2, and the Appendix
of Eva Mikušová and Iveta Hnětynková, "Fast Flexible LSQR with a Hybrid Variant for Efficient
Large-Scale Regularization" (`arXiv:2506.19666v1`):

1. **Conjugacy and residual orthogonality**: pairwise orthogonality of `q_k`,
   $A^T A$-orthogonality of `p_k`, and residual orthogonality `r_k ⊥ q_i` for `i < k`
   (`\label{LemmaROG}`).
2. **Preconditioned normal-residual orthogonality**: positivity of step sizes `fcglsGamma`,
   characterization of `FCGLSNoBreakdown` via `s_j ≠ 0`, and
   `s_k ⊥_{M_{i+1}^{-1}} s_i` for `i < k` (`\label{expression_sksi}`), bridged to
   `Matrix.weightedInner`.
3. **FCGLS optimality (`\eqref{FCGLSsolution}`)**: unique minimization of `‖b - A x‖` by
   `fcglsX` over $x_0 + \mathrm{span}\{\hat{s}_0, \dots, \hat{s}_{k-1}\}$.
4. **Span recurrence (`\eqref{equationSpanvksk}`)**: exact membership of `s_{k+1}` in
   $\mathrm{span}\{s_0, \dots, s_k, A^T A M_k^{-1} s_k\}$.

## Main declarations

* `Papers.«arxiv-2506.19666».fcglsQ_orthog`,
  `Papers.«arxiv-2506.19666».fcglsQ_orthog_of_ne`,
  `Papers.«arxiv-2506.19666».fcglsP_ata_orthog`,
  `Papers.«arxiv-2506.19666».fcglsR_orthog_fcglsQ`,
  `Papers.«arxiv-2506.19666».fcgls_inner_r_q_eq_inner_s_sHat`,
  `Papers.«arxiv-2506.19666».fcglsQ_ne_zero_iff_fcglsS_ne_zero`,
  `Papers.«arxiv-2506.19666».fcglsGamma_pos`,
  `Papers.«arxiv-2506.19666».fcglsNoBreakdown_iff_forall_s_ne_zero`.
* `Papers.«arxiv-2506.19666».fcglsS_orthog_precond`,
  `Papers.«arxiv-2506.19666».fcglsS_orthog_precond_inv`,
  `Papers.«arxiv-2506.19666».fcglsS_weightedInner_eq_zero`.
* `Papers.«arxiv-2506.19666».fcgls_toEuclideanLin_injOn_span_sHat`,
  `Papers.«arxiv-2506.19666».fcglsX_isLeast_norm_residual`,
  `Papers.«arxiv-2506.19666».fcglsX_unique_minimizer`,
  `Papers.«arxiv-2506.19666».fcglsX_existsUnique_minimizer`.
* `Papers.«arxiv-2506.19666».fcglsS_succ_sub_neg_gamma_mul_ata_mem_span`,
  `Papers.«arxiv-2506.19666».fcglsS_succ_mem_span_ata`.

## Source correspondence

From `arXiv:2506.19666v1` (`arxivSubmission.tex`):
* `\eqref{FCGLSsolution}`: `fcgls_toEuclideanLin_injOn_span_sHat`,
  `fcglsX_isLeast_norm_residual`, `fcglsX_unique_minimizer`, `fcglsX_existsUnique_minimizer`.
* Appendix Lemma `\label{LemmaROG}`: `fcglsR_orthog_fcglsQ`.
* Section 4.2 and Appendix Theorem (`\label{derivation_sksi}`, `\label{expression_sksi}`):
  `fcglsS_orthog_precond`, `fcglsS_orthog_precond_inv`, `fcglsS_weightedInner_eq_zero`.
* Equation `\eqref{equationSpanvksk}` (FCGLS span relation):
  `fcglsS_succ_sub_neg_gamma_mul_ata_mem_span`, `fcglsS_succ_mem_span_ata`.

-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2506_19666

section Helpers

variable {m n : ℕ}

private lemma inner_toEuclideanLin_transpose_left (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪Aᵀ.toEuclideanLin u, v⟫_ℝ = ⟪u, A.toEuclideanLin v⟫_ℝ := by
  have h : Aᵀ.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [h, LinearMap.adjoint_inner_left]

private lemma toEuclideanLin_mul_apply (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (Aᵀ * A).toEuclideanLin v = Aᵀ.toEuclideanLin (A.toEuclideanLin v) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_pos_of_posDef {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    0 < ⟪v, B.toEuclideanLin v⟫_ℝ := by
  have hof : v.ofLp ≠ 0 := by
    intro h
    apply hv
    ext i
    exact congrFun h i
  have hpos := hB.dotProduct_mulVec_pos hof
  have heq : ⟪v, B.toEuclideanLin v⟫_ℝ = star v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) := by
    simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, mul_comm]
  rwa [heq]

end Helpers

section Orthogonality

variable {m n : ℕ}
variable {A : Matrix (Fin m) (Fin n) ℝ}
  {b : EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
  {M : ℕ → Matrix (Fin n) (Fin n) ℝ}

/-- Under non-breakdown up to step `k`, the vectors `q_0, …, q_k` are pairwise orthogonal:
`⟪q_j, q_i⟫ = 0` for `i < j ≤ k`. -/
theorem fcglsQ_orthog {k i j : ℕ} (hnb : FCGLSNoBreakdown A b x₀ M k)
    (hij : i < j) (hjk : j ≤ k) :
    ⟪fcglsQ A b x₀ M j, fcglsQ A b x₀ M i⟫_ℝ = 0 := by
  induction j using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    cases j with
    | zero => exact (Nat.not_lt_zero i hij).elim
    | succ j' =>
      rw [fcglsQ_succ, inner_add_left, sum_inner]
      have hterm : ∀ t : Fin (j' + 1),
          ⟪fcglsTheta A b x₀ M t j' • fcglsQ A b x₀ M t, fcglsQ A b x₀ M i⟫_ℝ =
            if (t : ℕ) = i then
              -⟪A.toEuclideanLin (fcglsSHat A b x₀ M (j' + 1)), fcglsQ A b x₀ M i⟫_ℝ
            else 0 := by
        intro t
        rw [real_inner_smul_left]
        split_ifs with hti
        · rw [hti, fcglsTheta_eq, real_inner_self_eq_norm_sq]
          have hqi : ‖fcglsQ A b x₀ M i‖ ^ 2 ≠ 0 := by
            have hne := hnb.ne_zero (lt_of_lt_of_le hij hjk)
            positivity
          exact div_mul_cancel₀ _ hqi
        · have horth : ⟪fcglsQ A b x₀ M t, fcglsQ A b x₀ M i⟫_ℝ = 0 := by
            rcases lt_or_gt_of_ne hti with hlt | hgt
            · rw [real_inner_comm]
              exact ih i hij hlt (le_trans (le_of_lt hij) hjk)
            · exact ih t t.isLt hgt (le_trans (le_of_lt t.isLt) hjk)
          rw [horth, mul_zero]
      have hi_lt : i < j' + 1 := hij
      rw [Finset.sum_congr rfl fun t _ ↦ hterm t]
      have hsum :
          ∑ t : Fin (j' + 1),
            (if (t : ℕ) = i then
              -⟪A.toEuclideanLin (fcglsSHat A b x₀ M (j' + 1)), fcglsQ A b x₀ M i⟫_ℝ
            else 0) =
            -⟪A.toEuclideanLin (fcglsSHat A b x₀ M (j' + 1)), fcglsQ A b x₀ M i⟫_ℝ := by
        rw [Finset.sum_eq_single ⟨i, hi_lt⟩]
        · simp
        · intro t _ hne
          have hne' : (t : ℕ) ≠ i := fun h ↦ hne (Fin.ext h)
          simp [hne']
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      rw [hsum, add_neg_cancel]

/-- Symmetric form of orthogonality of `q_0, …, q_k`: `⟪q_i, q_j⟫ = 0` for `i ≠ j` with
`i, j ≤ k`. -/
theorem fcglsQ_orthog_of_ne {k i j : ℕ} (hnb : FCGLSNoBreakdown A b x₀ M k)
    (hi : i ≤ k) (hj : j ≤ k) (hne : i ≠ j) :
    ⟪fcglsQ A b x₀ M i, fcglsQ A b x₀ M j⟫_ℝ = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [real_inner_comm]
    exact fcglsQ_orthog hnb hlt hj
  · exact fcglsQ_orthog hnb hgt hi

/-- Under non-breakdown up to step `k`, the search directions `p_0, …, p_k` are `AᵀA`-orthogonal:
`⟪p_j, (Aᵀ * A) p_i⟫ = 0` for `i ≠ j` with `i, j ≤ k`. -/
theorem fcglsP_ata_orthog {k i j : ℕ} (hnb : FCGLSNoBreakdown A b x₀ M k)
    (hi : i ≤ k) (hj : j ≤ k) (hne : i ≠ j) :
    ⟪fcglsP A b x₀ M j, (Aᵀ * A).toEuclideanLin (fcglsP A b x₀ M i)⟫_ℝ = 0 := by
  rw [toEuclideanLin_mul_apply, real_inner_comm, inner_toEuclideanLin_transpose_left,
    real_inner_comm, ← fcglsQ_eq_toEuclideanLin_fcglsP, ← fcglsQ_eq_toEuclideanLin_fcglsP]
  exact fcglsQ_orthog_of_ne hnb hj hi hne.symm

/-- Residual orthogonality in Flexible CGLS: under non-breakdown up to step `k`, `r_k` is
orthogonal to every `q_i` with `i < k`. -/
theorem fcglsR_orthog_fcglsQ {k i : ℕ} (hnb : FCGLSNoBreakdown A b x₀ M k) (hi : i < k) :
    ⟪fcglsR A b x₀ M k, fcglsQ A b x₀ M i⟫_ℝ = 0 := by
  induction k with
  | zero => exact (Nat.not_lt_zero i hi).elim
  | succ k ih =>
    have hnb_k : FCGLSNoBreakdown A b x₀ M k := hnb.mono (Nat.le_succ k)
    rw [fcglsR_succ, inner_sub_left, real_inner_smul_left]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [ih hnb_k hlt, fcglsQ_orthog hnb_k hlt le_rfl, mul_zero, sub_zero]
    · rw [fcglsGamma_eq, real_inner_self_eq_norm_sq]
      have hqk : ‖fcglsQ A b x₀ M i‖ ^ 2 ≠ 0 := by
        have hne := hnb.ne_zero (Nat.lt_succ_self i)
        positivity
      rw [div_mul_cancel₀ _ hqk, sub_self]

/-- Under non-breakdown up to step `k`, `⟪r_k, q_k⟫ = ⟪s_k, ŝ_k⟫`. -/
theorem fcgls_inner_r_q_eq_inner_s_sHat {k : ℕ} (hnb : FCGLSNoBreakdown A b x₀ M k) :
    ⟪fcglsR A b x₀ M k, fcglsQ A b x₀ M k⟫_ℝ =
      ⟪fcglsS A b x₀ M k, fcglsSHat A b x₀ M k⟫_ℝ := by
  rw [fcglsS_eq, inner_toEuclideanLin_transpose_left]
  cases k with
  | zero => rw [fcglsQ_zero, fcglsP_zero]
  | succ k =>
    rw [fcglsQ_succ, inner_add_right, inner_sum]
    have hzero :
        ∑ j : Fin (k + 1),
          ⟪fcglsR A b x₀ M (k + 1),
            fcglsTheta A b x₀ M j k • fcglsQ A b x₀ M j⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [real_inner_smul_right, fcglsR_orthog_fcglsQ hnb j.isLt, mul_zero]
    rw [hzero, add_zero]

/-- Under non-breakdown up to step `k` and positive definiteness of `M k`, `q_k ≠ 0` if and only
if `s_k ≠ 0`. -/
theorem fcglsQ_ne_zero_iff_fcglsS_ne_zero {k : ℕ} (hnb : FCGLSNoBreakdown A b x₀ M k)
    (hM : (M k).PosDef) :
    fcglsQ A b x₀ M k ≠ 0 ↔ fcglsS A b x₀ M k ≠ 0 := by
  constructor
  · intro hq hs
    apply hq
    have hsHat : fcglsSHat A b x₀ M k = 0 := by
      rw [fcglsSHat_eq, hs, map_zero]
    cases k with
    | zero => rw [fcglsQ_zero, fcglsP_zero, hsHat, map_zero]
    | succ k =>
      rw [fcglsQ_succ, hsHat, map_zero, zero_add]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [fcglsTheta_eq, hsHat, map_zero, inner_zero_left, neg_zero, zero_div, zero_smul]
  · intro hs hq
    have hpos : 0 < ⟪fcglsS A b x₀ M k, fcglsSHat A b x₀ M k⟫_ℝ := by
      rw [fcglsSHat_eq]
      exact inner_toEuclideanLin_pos_of_posDef hM.inv hs
    rw [← fcgls_inner_r_q_eq_inner_s_sHat hnb, hq, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos

/-- Under non-breakdown up to step `k + 1` and positive definiteness of `M k`, the step size `γ_k`
is strictly positive. -/
theorem fcglsGamma_pos {k : ℕ} (hnb : FCGLSNoBreakdown A b x₀ M (k + 1))
    (hM : (M k).PosDef) :
    0 < fcglsGamma A b x₀ M k := by
  have hnb_k : FCGLSNoBreakdown A b x₀ M k := hnb.mono (Nat.le_succ k)
  have hqk : fcglsQ A b x₀ M k ≠ 0 := hnb.ne_zero (Nat.lt_succ_self k)
  have hsk : fcglsS A b x₀ M k ≠ 0 := (fcglsQ_ne_zero_iff_fcglsS_ne_zero hnb_k hM).mp hqk
  rw [fcglsGamma_eq, fcgls_inner_r_q_eq_inner_s_sHat hnb_k, fcglsSHat_eq]
  exact div_pos (inner_toEuclideanLin_pos_of_posDef hM.inv hsk) (by positivity)

/-- When `M 0, …, M (k - 1)` are positive definite, non-breakdown up to step `k` is equivalent to
non-vanishing of the normal residuals `s_0, …, s_{k-1}`. -/
theorem fcglsNoBreakdown_iff_forall_s_ne_zero {k : ℕ} (hM : ∀ j < k, (M j).PosDef) :
    FCGLSNoBreakdown A b x₀ M k ↔ ∀ j < k, fcglsS A b x₀ M j ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hM_k : ∀ j < k, (M j).PosDef := fun j hj ↦ hM j (Nat.lt_succ_of_lt hj)
    constructor
    · intro hnb j hj
      exact (fcglsQ_ne_zero_iff_fcglsS_ne_zero (hnb.mono (le_of_lt hj)) (hM j hj)).mp
        (hnb.ne_zero hj)
    · intro hs
      have hnb_k : FCGLSNoBreakdown A b x₀ M k :=
        (ih hM_k).mpr fun j hj ↦ hs j (Nat.lt_succ_of_lt hj)
      rw [fcglsNoBreakdown_iff]
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hnb_k.ne_zero hlt
      · exact (fcglsQ_ne_zero_iff_fcglsS_ne_zero hnb_k (hM j (Nat.lt_succ_self j))).mpr
          (hs j (Nat.lt_succ_self j))

/-- Step invariance of preconditioned normal-residual inner products: under non-breakdown up to
step `k`, `⟪s_{k+1}, ŝ_i⟫ = ⟪s_k, ŝ_i⟫` for every `i < k`. -/
theorem fcglsS_inner_sHat_step {k i : ℕ} (hnb : FCGLSNoBreakdown A b x₀ M k) (hi : i < k) :
    ⟪fcglsS A b x₀ M (k + 1), fcglsSHat A b x₀ M i⟫_ℝ =
      ⟪fcglsS A b x₀ M k, fcglsSHat A b x₀ M i⟫_ℝ := by
  rw [fcglsS_eq, fcglsR_succ, map_sub, map_smul, ← fcglsS_eq, inner_sub_left,
    real_inner_smul_left, inner_toEuclideanLin_transpose_left]
  have hq0 : ⟪fcglsQ A b x₀ M k, A.toEuclideanLin (fcglsSHat A b x₀ M i)⟫_ℝ = 0 := by
    cases i with
    | zero =>
      rw [← fcglsP_zero, ← fcglsQ_zero]
      exact fcglsQ_orthog hnb hi le_rfl
    | succ i' =>
      have hq : A.toEuclideanLin (fcglsSHat A b x₀ M (i' + 1)) =
          fcglsQ A b x₀ M (i' + 1) -
            ∑ j : Fin (i' + 1), fcglsTheta A b x₀ M j i' • fcglsQ A b x₀ M j := by
        rw [fcglsQ_succ, add_sub_cancel_right]
      rw [hq, inner_sub_right, inner_sum, fcglsQ_orthog hnb hi le_rfl, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [real_inner_smul_right, fcglsQ_orthog hnb (lt_trans j.isLt hi) le_rfl, mul_zero]
  rw [hq0, mul_zero, sub_zero]

/-- Preconditioned orthogonality of the normal residuals in Flexible CGLS: under non-breakdown up
to step `k`, `⟪s_k, ŝ_i⟫ = 0` for all `i < k`. -/
theorem fcglsS_orthog_precond {k i : ℕ} (hnb : FCGLSNoBreakdown A b x₀ M k) (hi : i < k) :
    ⟪fcglsS A b x₀ M k, fcglsSHat A b x₀ M i⟫_ℝ = 0 := by
  rw [fcglsS_eq, inner_toEuclideanLin_transpose_left]
  cases i with
  | zero =>
    rw [← fcglsP_zero, ← fcglsQ_zero]
    exact fcglsR_orthog_fcglsQ hnb hi
  | succ i' =>
    have hq : A.toEuclideanLin (fcglsSHat A b x₀ M (i' + 1)) =
        fcglsQ A b x₀ M (i' + 1) -
          ∑ j : Fin (i' + 1), fcglsTheta A b x₀ M j i' • fcglsQ A b x₀ M j := by
      rw [fcglsQ_succ, add_sub_cancel_right]
    rw [hq, inner_sub_right, inner_sum, fcglsR_orthog_fcglsQ hnb hi, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [real_inner_smul_right, fcglsR_orthog_fcglsQ hnb (lt_trans j.isLt hi), mul_zero]

/-- Equivalent form of preconditioned orthogonality of normal residuals: under non-breakdown up to
step `k`, `⟪s_k, (M i)⁻¹ s_i⟫ = 0` for all `i < k`. -/
theorem fcglsS_orthog_precond_inv {k i : ℕ} (hnb : FCGLSNoBreakdown A b x₀ M k) (hi : i < k) :
    ⟪fcglsS A b x₀ M k, (M i)⁻¹.toEuclideanLin (fcglsS A b x₀ M i)⟫_ℝ = 0 := by
  rw [← fcglsSHat_eq]
  exact fcglsS_orthog_precond hnb hi

/-- Weighted inner-product form of preconditioned orthogonality of normal residuals: under
non-breakdown up to step `k`, `(M i)⁻¹.weightedInner (fcglsS A b x₀ M k) (fcglsS A b x₀ M i) = 0`
for all `i < k`. -/
theorem fcglsS_weightedInner_eq_zero {k i : ℕ} (hnb : FCGLSNoBreakdown A b x₀ M k) (hi : i < k) :
    (M i)⁻¹.weightedInner (fcglsS A b x₀ M k) (fcglsS A b x₀ M i) = 0 := by
  rw [Matrix.weightedInner_def]
  exact fcglsS_orthog_precond_inv hnb hi

end Orthogonality

section Optimality

variable {m n : ℕ}
variable {A : Matrix (Fin m) (Fin n) ℝ}
  {b : EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
  {M : ℕ → Matrix (Fin n) (Fin n) ℝ}

private lemma exists_coeffs_of_mem_span_fcglsP {k : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ fcglsP A b x₀ M j)) :
    ∃ c : Fin k → ℝ, w = ∑ j : Fin k, c j • fcglsP A b x₀ M j := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨c, rfl⟩ := hw
  exact ⟨c, rfl⟩

/-- Under non-breakdown up to step `k`, the linear map `A.toEuclideanLin` is injective on
`span {ŝ_0, …, ŝ_{k-1}}`. -/
theorem fcgls_toEuclideanLin_injOn_span_sHat {k : ℕ} (hnb : FCGLSNoBreakdown A b x₀ M k) :
    Set.InjOn A.toEuclideanLin
      (Submodule.span ℝ (Set.range fun j : Fin k ↦ fcglsSHat A b x₀ M j)) := by
  intro u hu v hv huv
  have hmem : u - v ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ fcglsP A b x₀ M j) := by
    rw [fcgls_span_p_eq_span_sHat]
    exact Submodule.sub_mem _ hu hv
  obtain ⟨c, hc⟩ := exists_coeffs_of_mem_span_fcglsP hmem
  have hAw : A.toEuclideanLin (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  have hc0 : ∀ i : Fin k, c i = 0 := by
    intro i
    have hinner : ⟪A.toEuclideanLin (u - v), fcglsQ A b x₀ M i⟫_ℝ = 0 := by
      rw [hAw, inner_zero_left]
    rw [hc, map_sum, sum_inner] at hinner
    have hterm : ∀ j : Fin k,
        ⟪A.toEuclideanLin (c j • fcglsP A b x₀ M j), fcglsQ A b x₀ M i⟫_ℝ =
          if j = i then c i * ‖fcglsQ A b x₀ M i‖ ^ 2 else 0 := by
      intro j
      rw [map_smul, ← fcglsQ_eq_toEuclideanLin_fcglsP, real_inner_smul_left]
      split_ifs with hji
      · rw [hji, real_inner_self_eq_norm_sq]
      · have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hji (Fin.ext h)
        rw [fcglsQ_orthog_of_ne hnb (le_of_lt j.isLt) (le_of_lt i.isLt) hne, mul_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq'] at hinner
    simp only [Finset.mem_univ, ↓reduceIte] at hinner
    have hqi : ‖fcglsQ A b x₀ M i‖ ^ 2 ≠ 0 := by
      have hne := hnb.ne_zero i.isLt
      positivity
    exact (mul_eq_zero.mp hinner).resolve_right hqi
  have hsub0 : u - v = 0 := by
    rw [hc]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hc0 j, zero_smul]
  exact sub_eq_zero.mp hsub0

private lemma fcglsX_norm_residual_sq_eq {k : ℕ} (hnb : FCGLSNoBreakdown A b x₀ M k)
    {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ fcglsSHat A b x₀ M j)) :
    ‖b - A.toEuclideanLin (x₀ + v)‖ ^ 2 =
      ‖b - A.toEuclideanLin (fcglsX A b x₀ M k)‖ ^ 2 +
        ‖A.toEuclideanLin (fcglsX A b x₀ M k - x₀ - v)‖ ^ 2 := by
  have hw : fcglsX A b x₀ M k - x₀ - v ∈
      Submodule.span ℝ (Set.range fun j : Fin k ↦ fcglsP A b x₀ M j) := by
    rw [fcgls_span_p_eq_span_sHat]
    exact Submodule.sub_mem _ (fcglsX_sub_x₀_mem_span_sHat A b x₀ M k) hv
  obtain ⟨c, hc⟩ := exists_coeffs_of_mem_span_fcglsP hw
  have hsplit : b - A.toEuclideanLin (x₀ + v) =
      fcglsR A b x₀ M k + A.toEuclideanLin (fcglsX A b x₀ M k - x₀ - v) := by
    rw [fcglsR_eq_sub_toEuclideanLin_fcglsX, map_add, map_sub, map_sub]
    abel
  have horth : ⟪fcglsR A b x₀ M k, A.toEuclideanLin (fcglsX A b x₀ M k - x₀ - v)⟫_ℝ = 0 := by
    rw [hc, map_sum, inner_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, ← fcglsQ_eq_toEuclideanLin_fcglsP, real_inner_smul_right,
      fcglsR_orthog_fcglsQ hnb j.isLt, mul_zero]
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero, fcglsR_eq_sub_toEuclideanLin_fcglsX]

/-- Least-squares optimality of Flexible CGLS: under non-breakdown up to step `k`, `x̂_k` minimizes
`‖b - A x‖` over the affine subspace `x₀ + span {ŝ_0, …, ŝ_{k-1}}`. -/
theorem fcglsX_isLeast_norm_residual {k : ℕ} (hnb : FCGLSNoBreakdown A b x₀ M k)
    {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ fcglsSHat A b x₀ M j)) :
    ‖b - A.toEuclideanLin (fcglsX A b x₀ M k)‖ ≤ ‖b - A.toEuclideanLin (x₀ + v)‖ := by
  have hsq : ‖b - A.toEuclideanLin (fcglsX A b x₀ M k)‖ ^ 2 ≤
      ‖b - A.toEuclideanLin (x₀ + v)‖ ^ 2 := by
    rw [fcglsX_norm_residual_sq_eq hnb hv]
    linarith [sq_nonneg ‖A.toEuclideanLin (fcglsX A b x₀ M k - x₀ - v)‖]
  nlinarith [norm_nonneg (b - A.toEuclideanLin (fcglsX A b x₀ M k)),
    norm_nonneg (b - A.toEuclideanLin (x₀ + v))]

/-- Uniqueness of the Flexible CGLS minimizer: under non-breakdown up to step `k`, a vector
`x₀ + v` with `v ∈ span {ŝ_0, …, ŝ_{k-1}}` attains the minimal residual norm if and only if
`x₀ + v = x̂_k`. -/
theorem fcglsX_unique_minimizer {k : ℕ} (hnb : FCGLSNoBreakdown A b x₀ M k)
    {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ fcglsSHat A b x₀ M j)) :
    ‖b - A.toEuclideanLin (x₀ + v)‖ = ‖b - A.toEuclideanLin (fcglsX A b x₀ M k)‖ ↔
      x₀ + v = fcglsX A b x₀ M k := by
  constructor
  · intro heq
    have hsq := fcglsX_norm_residual_sq_eq hnb hv
    rw [heq] at hsq
    have hnorm0 : ‖A.toEuclideanLin (fcglsX A b x₀ M k - x₀ - v)‖ = 0 := by
      have : ‖A.toEuclideanLin (fcglsX A b x₀ M k - x₀ - v)‖ ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp this
    have hAw0 : A.toEuclideanLin (fcglsX A b x₀ M k - x₀ - v) = 0 := norm_eq_zero.mp hnorm0
    have hmem : fcglsX A b x₀ M k - x₀ - v ∈
        Submodule.span ℝ (Set.range fun j : Fin k ↦ fcglsSHat A b x₀ M j) :=
      Submodule.sub_mem _ (fcglsX_sub_x₀_mem_span_sHat A b x₀ M k) hv
    have hw0 : fcglsX A b x₀ M k - x₀ - v = 0 :=
      fcgls_toEuclideanLin_injOn_span_sHat hnb hmem (Submodule.zero_mem _) (by simp [hAw0])
    calc
      x₀ + v = fcglsX A b x₀ M k - (fcglsX A b x₀ M k - x₀ - v) := by abel
      _ = fcglsX A b x₀ M k := by rw [hw0, sub_zero]
  · intro heq
    rw [heq]

/-- **Existence and uniqueness of the FCGLS minimizer.** Under `FCGLSNoBreakdown A b x₀ M k`,
`fcglsX A b x₀ M k` is the unique minimizer of `‖b - A x‖` over
`x₀ + span {ŝ_0, …, ŝ_{k-1}}`. -/
theorem fcglsX_existsUnique_minimizer {k : ℕ} (hnb : FCGLSNoBreakdown A b x₀ M k) :
    ∃! x : EuclideanSpace ℝ (Fin n),
      x - x₀ ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ fcglsSHat A b x₀ M j) ∧
      ∀ z : EuclideanSpace ℝ (Fin n),
        z - x₀ ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ fcglsSHat A b x₀ M j) →
          ‖b - A.toEuclideanLin x‖ ≤ ‖b - A.toEuclideanLin z‖ := by
  refine ⟨fcglsX A b x₀ M k, ⟨fcglsX_sub_x₀_mem_span_sHat A b x₀ M k, fun z hz ↦ ?_⟩, ?_⟩
  · have hz_eq : z = x₀ + (z - x₀) := by abel
    rw [hz_eq]
    exact fcglsX_isLeast_norm_residual hnb hz
  · rintro x ⟨hx, hmin⟩
    have hx_eq : x = x₀ + (x - x₀) := by abel
    have hle1 : ‖b - A.toEuclideanLin (fcglsX A b x₀ M k)‖ ≤ ‖b - A.toEuclideanLin x‖ := by
      rw [hx_eq]
      exact fcglsX_isLeast_norm_residual hnb hx
    have hle2 : ‖b - A.toEuclideanLin x‖ ≤ ‖b - A.toEuclideanLin (fcglsX A b x₀ M k)‖ :=
      hmin _ (fcglsX_sub_x₀_mem_span_sHat A b x₀ M k)
    have heq : ‖b - A.toEuclideanLin (x₀ + (x - x₀))‖ =
        ‖b - A.toEuclideanLin (fcglsX A b x₀ M k)‖ := by
      rw [← hx_eq]
      exact le_antisymm hle2 hle1
    rw [hx_eq]
    exact (fcglsX_unique_minimizer hnb hx).mp heq

end Optimality

section SpanRecurrence

variable {m n : ℕ}
variable {A : Matrix (Fin m) (Fin n) ℝ}
  {b : EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
  {M : ℕ → Matrix (Fin n) (Fin n) ℝ}

/-- Span recurrence for Flexible CGLS normal residuals: under non-breakdown up to step `k + 1` and
positive definiteness of `M 0, …, M k`, `s_{k+1} - (-γ_k) • (Aᵀ * A) ŝ_k` lies in
`span {s_0, …, s_k}`. -/
theorem fcglsS_succ_sub_neg_gamma_mul_ata_mem_span {k : ℕ}
    (hnb : FCGLSNoBreakdown A b x₀ M (k + 1)) (hM : ∀ j ≤ k, (M j).PosDef) :
    fcglsS A b x₀ M (k + 1) -
        (-fcglsGamma A b x₀ M k) • (Aᵀ * A).toEuclideanLin (fcglsSHat A b x₀ M k) ∈
      Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦ fcglsS A b x₀ M j) := by
  have hs_succ : fcglsS A b x₀ M (k + 1) =
      fcglsS A b x₀ M k - fcglsGamma A b x₀ M k • Aᵀ.toEuclideanLin (fcglsQ A b x₀ M k) := by
    rw [fcglsS_eq, fcglsR_succ, map_sub, map_smul, ← fcglsS_eq]
  cases k with
  | zero =>
    have heq :
        fcglsS A b x₀ M 1 -
            (-fcglsGamma A b x₀ M 0) • (Aᵀ * A).toEuclideanLin (fcglsSHat A b x₀ M 0) =
          fcglsS A b x₀ M 0 := by
      rw [hs_succ, fcglsQ_zero, fcglsP_zero, toEuclideanLin_mul_apply, neg_smul, sub_neg_eq_add,
        sub_add_cancel]
    rw [heq]
    exact Submodule.subset_span ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩
  | succ k' =>
    have hq_succ := fcglsQ_succ A b x₀ M k'
    have hterm_mem : ∀ j : Fin (k' + 1),
        Aᵀ.toEuclideanLin (fcglsQ A b x₀ M j) ∈
          Submodule.span ℝ (Set.range fun i : Fin (k' + 2) ↦ fcglsS A b x₀ M i) := by
      intro j
      have hnb_j : FCGLSNoBreakdown A b x₀ M (j + 1) := hnb.mono (by omega)
      have hγ_ne : fcglsGamma A b x₀ M j ≠ 0 :=
        (fcglsGamma_pos hnb_j (hM j (by omega))).ne'
      have hrel : fcglsGamma A b x₀ M j • Aᵀ.toEuclideanLin (fcglsQ A b x₀ M j) =
          fcglsS A b x₀ M j - fcglsS A b x₀ M (j + 1) := by
        rw [fcglsS_eq, fcglsS_eq, fcglsR_succ, map_sub, map_smul, sub_sub_cancel]
      have hinv : Aᵀ.toEuclideanLin (fcglsQ A b x₀ M j) =
          (fcglsGamma A b x₀ M j)⁻¹ • (fcglsS A b x₀ M j - fcglsS A b x₀ M (j + 1)) := by
        rw [← hrel, inv_smul_smul₀ hγ_ne]
      rw [hinv]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
      · exact Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩
      · exact Submodule.subset_span ⟨⟨j + 1, by omega⟩, rfl⟩
    have heq :
        fcglsS A b x₀ M (k' + 2) -
            (-fcglsGamma A b x₀ M (k' + 1)) •
              (Aᵀ * A).toEuclideanLin (fcglsSHat A b x₀ M (k' + 1)) =
          fcglsS A b x₀ M (k' + 1) -
            fcglsGamma A b x₀ M (k' + 1) •
              ∑ j : Fin (k' + 1),
                fcglsTheta A b x₀ M j k' • Aᵀ.toEuclideanLin (fcglsQ A b x₀ M j) := by
      rw [hs_succ, hq_succ, map_add, map_sum, smul_add, toEuclideanLin_mul_apply, neg_smul,
        sub_neg_eq_add]
      have hsum :
          ∑ j : Fin (k' + 1),
              Aᵀ.toEuclideanLin (fcglsTheta A b x₀ M j k' • fcglsQ A b x₀ M j) =
            ∑ j : Fin (k' + 1),
              fcglsTheta A b x₀ M j k' • Aᵀ.toEuclideanLin (fcglsQ A b x₀ M j) :=
        Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
      rw [hsum]
      abel
    rw [heq]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨Fin.last (k' + 1), rfl⟩) ?_
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ ?_)
    exact Submodule.smul_mem _ _ (hterm_mem j)

/-- Span membership of `s_{k+1}` in Flexible CGLS: under non-breakdown up to step `k + 1` and
positive definiteness of `M 0, …, M k`, `s_{k+1}` lies in
`span {s_0, …, s_k} ⊔ ℝ ∙ (Aᵀ * A) ((M k)⁻¹ s_k)`. -/
theorem fcglsS_succ_mem_span_ata {k : ℕ}
    (hnb : FCGLSNoBreakdown A b x₀ M (k + 1)) (hM : ∀ j ≤ k, (M j).PosDef) :
    fcglsS A b x₀ M (k + 1) ∈
      Submodule.span ℝ (Set.range fun j : Fin (k + 1) ↦ fcglsS A b x₀ M j) ⊔
        ℝ ∙ (Aᵀ * A).toEuclideanLin ((M k)⁻¹.toEuclideanLin (fcglsS A b x₀ M k)) := by
  have hsub := fcglsS_succ_sub_neg_gamma_mul_ata_mem_span hnb hM
  rw [← fcglsSHat_eq A b x₀ M k]
  have heq : fcglsS A b x₀ M (k + 1) =
      (fcglsS A b x₀ M (k + 1) -
        (-fcglsGamma A b x₀ M k) • (Aᵀ * A).toEuclideanLin (fcglsSHat A b x₀ M k)) +
      (-fcglsGamma A b x₀ M k) • (Aᵀ * A).toEuclideanLin (fcglsSHat A b x₀ M k) := by
    abel
  rw [heq]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hsub)
    (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))

end SpanRecurrence

end Papers.arxiv_2506_19666
