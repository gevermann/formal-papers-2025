module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Usevitch, Jackson Sahleen, "Safety
   for Time-Varying Parameterized Sets Using Control Barrier Function Methods",
   arXiv:2503.12003, https://arxiv.org/abs/2503.12003v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12003.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Log-Sum-Exp Bounds, Strict Convexity, Set Overapproximations, and Full Column Rank

This module formalizes Lemmas 1–4 from James Usevitch and Jackson Sahleen,
*"Safety for Time-Varying Parameterized Sets Using Control Barrier Function Methods"*
(`arXiv:2503.12003v1`):
1. **Lemma 1 (`\label{lem:LSE_bounds}`, `root.tex:140-146`, `573-576`)**:
   `maxZeroVec_lt_lseEpsPlus`, `lseEpsPlus_zero`, `lseEpsPlus_zero_gt_maxZeroVec_add_log_div_eps`,
   `not_lseEpsPlus_le_maxZeroVec_add_log_div_eps`, `lseEpsPlus_le_maxZeroVec_add_log_succ_div_eps`.
2. **Lemma 2 (`\label{lem:LSE_positive_def}`, `root.tex:153-156`, `578-587`)**:
   `lseEpsPlusGrad_pos`, `hasFDerivAt_lseEpsPlus`, `contDiff_lseEpsPlus_euclidean`,
   `hessianMat_lseEpsPlus_eq`, `posDef_lseEpsPlusHessian`, `posDef_hessianMat_lseEpsPlus`,
   `strictConvexOn_univ_lseEpsPlus`.
3. **Lemma 3 (`\label{lem:S_subset_Sepsplus}`, `root.tex:167-170`, `589-593`)**:
   `exists_standardConditions_fullColumnRank_box`,
   `not_paramSublevelSet_subset_lseOverapproxSetLit`, `paramSublevelSet_subset_lseOverapproxSet`,
   `lseEpsPlus_lt_log_succ_div_eps_of_strict`, `exists_lseEpsPlus_lt_log_succ_div_eps_of_standard`,
   `isCompact_lseOverapproxSet_of_standardConditions`, `isClosed_lseOverapproxSet`,
   `closure_paramSublevelSet_subset_lseOverapproxSet`.
4. **Lemma 4 (`\label{lemma:assume_full_column_rank}`, `root.tex:226-229`, `597-604`)**:
   `spatialJacobianMatrix_eq_of_affine`, `hasFullColumnRank_of_compact_affine_sublevel`,
   `hasFullColumnRank_spatialJacobianMatrix_of_compact_affine_sublevel`,
   `fullColumnRankAssumption_of_compact_affine_polytopes`.
-/

public section

namespace Papers.arxiv_2503_12003

open ContDiff Filter Matrix Metric Set Topology

/-! ## 1. Lemma 1: $LSE_\epsilon^+$ Sandwich Bounds (`root.tex:140-146`, `573-576`) -/

/-- For $q \ge 1$ and $\epsilon > 0$, $\max(0, \bm x) < LSE_\epsilon^+(\bm x)$ (`root.tex:144`). -/
theorem maxZeroVec_lt_lseEpsPlus {q : ℕ} (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) (x : Fin q → ℝ) :
    maxZeroVec x < lseEpsPlus ε x := by
  rw [lseEpsPlus_apply, inv_mul_eq_div, lt_div_iff₀ hε, mul_comm _ ε]
  have hdenom : 0 < 1 + ∑ i : Fin q, Real.exp (ε * x i) := by
    simpa only [lseDenom_apply] using lseDenom_pos ε x
  rw [← Real.exp_lt_exp, Real.exp_log hdenom]
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Fin.cons (0 : ℝ) x)
  have hmax : maxZeroVec x = (Fin.cons (0 : ℝ) x : Fin (q + 1) → ℝ) j := by
    rw [maxZeroVec_def]; exact hj
  rw [hmax]; refine Fin.cases ?_ ?_ j
  · simp only [Fin.cons_zero, mul_zero, Real.exp_zero, lt_add_iff_pos_right]
    exact Finset.sum_pos (fun i _ ↦ Real.exp_pos (ε * x i)) ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  · intro i; simp only [Fin.cons_succ]
    have hle := Finset.single_le_sum (fun k _ ↦ Real.exp_nonneg (ε * x k)) (Finset.mem_univ i)
    linarith

/-- At $\bm x = \bm 0 \in \mathbb{R}^q$, $LSE_\epsilon^+(\bm 0) = \frac{\log(q + 1)}{\epsilon}$. -/
theorem lseEpsPlus_zero {q : ℕ} (ε : ℝ) :
    lseEpsPlus ε (0 : Fin q → ℝ) = Real.log ((q : ℝ) + 1) / ε := by
  rw [lseEpsPlus_apply]; simp [inv_mul_eq_div, add_comm (1 : ℝ) (q : ℝ)]

/-- At $\bm x = \bm 0 \in \mathbb{R}^q$ with $q \ge 1$ and $\epsilon > 0$,
$LSE_\epsilon^+(\bm 0) = \frac{\log(q + 1)}{\epsilon} > \max(0, \bm 0) + \frac{\log(q)}{\epsilon}$
(`root.tex:144`). -/
theorem lseEpsPlus_zero_gt_maxZeroVec_add_log_div_eps {q : ℕ} (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) :
    maxZeroVec (0 : Fin q → ℝ) + Real.log (q : ℝ) / ε < lseEpsPlus ε (0 : Fin q → ℝ) := by
  rw [maxZeroVec_zero, zero_add, lseEpsPlus_zero]
  exact div_lt_div_of_pos_right (Real.log_lt_log (Nat.cast_pos.mpr hq) (by linarith)) hε

/-- Public disproof of the literal upper bound in Lemma 1 (`root.tex:144`). -/
theorem not_lseEpsPlus_le_maxZeroVec_add_log_div_eps {q : ℕ} (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) :
    ¬ (∀ x : Fin q → ℝ, lseEpsPlus ε x ≤ maxZeroVec x + Real.log (q : ℝ) / ε) :=
  fun h ↦ (lseEpsPlus_zero_gt_maxZeroVec_add_log_div_eps hq hε).not_ge (h 0)

/-- Sharp repaired upper bound for Lemma 1 (`root.tex:144`, `573-576`). -/
theorem lseEpsPlus_le_maxZeroVec_add_log_succ_div_eps {q : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : Fin q → ℝ) : lseEpsPlus ε x ≤ maxZeroVec x + Real.log ((q : ℝ) + 1) / ε := by
  set M := maxZeroVec x
  have h1 : 1 ≤ Real.exp (ε * M) := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (mul_nonneg hε.le (zero_le_maxZeroVec x))
  have hsum : ∑ i : Fin q, Real.exp (ε * x i) ≤ (q : ℝ) * Real.exp (ε * M) := by
    calc ∑ i : Fin q, Real.exp (ε * x i)
      _ ≤ ∑ _ : Fin q, Real.exp (ε * M) := Finset.sum_le_sum fun i _ ↦
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_maxZeroVec x i) hε.le)
      _ = (q : ℝ) * Real.exp (ε * M) := by simp
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hdenom : 0 < 1 + ∑ i : Fin q, Real.exp (ε * x i) := by
    simpa only [lseDenom_apply] using lseDenom_pos ε x
  have hlog : Real.log (1 + ∑ i : Fin q, Real.exp (ε * x i)) ≤ ε * M + Real.log ((q : ℝ) + 1) := by
    calc Real.log (1 + ∑ i : Fin q, Real.exp (ε * x i))
      _ ≤ Real.log (((q : ℝ) + 1) * Real.exp (ε * M)) := Real.log_le_log hdenom (by linarith)
      _ = Real.log ((q : ℝ) + 1) + Real.log (Real.exp (ε * M)) :=
          Real.log_mul hq1_pos.ne' (Real.exp_ne_zero _)
      _ = ε * M + Real.log ((q : ℝ) + 1) := by rw [Real.log_exp, add_comm]
  rw [lseEpsPlus_apply, inv_mul_eq_div, div_le_iff₀ hε]
  calc Real.log (1 + ∑ i : Fin q, Real.exp (ε * x i))
    _ ≤ ε * M + Real.log ((q : ℝ) + 1) := hlog
    _ = (M + Real.log ((q : ℝ) + 1) / ε) * ε := by
        rw [add_mul, div_mul_cancel₀ _ hε.ne', mul_comm M ε]

/-! ## 2. Lemma 2: Gradient, Positive Definite Hessian, and Strict Convexity (`root.tex:153-156`) -/

/-- Every entry of $\frac{\partial}{\partial \bm x} LSE_\epsilon^+(\bm x)$ is strictly positive. -/
theorem lseEpsPlusGrad_pos {q : ℕ} (ε : ℝ) (x : Fin q → ℝ) (i : Fin q) :
    0 < lseEpsPlusGrad ε x i := by
  rw [lseEpsPlusGrad_apply]; exact div_pos (Real.exp_pos (ε * x i)) (lseDenom_pos ε x)

/-- Every entry of $\frac{\partial}{\partial \bm x} LSE_\epsilon^+(\bm x)$ is nonnegative. -/
theorem lseEpsPlusGrad_nonneg {q : ℕ} (ε : ℝ) (x : Fin q → ℝ) (i : Fin q) :
    0 ≤ lseEpsPlusGrad ε x i := (lseEpsPlusGrad_pos ε x i).le

/-- Exact Fréchet derivative of $LSE_\epsilon^+$ on `Fin q → ℝ` (`root.tex:580`). -/
theorem hasFDerivAt_lseEpsPlus {q : ℕ} {ε : ℝ} (hε : ε ≠ 0) (x : Fin q → ℝ) :
    HasFDerivAt (lseEpsPlus ε)
      (∑ i : Fin q,
        lseEpsPlusGrad ε x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) i) x := by
  let P (i : Fin q) : (Fin q → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) i
  have hfun : lseEpsPlus ε = fun y : Fin q → ℝ ↦
      ε⁻¹ * Real.log (1 + (∑ i : Fin q, fun z : Fin q → ℝ ↦ Real.exp (ε * P i z)) y) := by
    ext y; simp [P, lseEpsPlus_apply]
  rw [hfun]
  have hsum : HasFDerivAt (∑ i : Fin q, fun y : Fin q → ℝ ↦ Real.exp (ε * P i y))
      (∑ i : Fin q, Real.exp (ε * P i x) • (ε • P i)) x :=
    HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ (((P i).hasFDerivAt).const_mul ε).exp
  have hdenom_pos : 0 < 1 + (∑ i : Fin q, fun y : Fin q → ℝ ↦ Real.exp (ε * P i y)) x := by
    simpa only [P, Finset.sum_apply, ContinuousLinearMap.proj_apply, lseDenom_apply] using
      lseDenom_pos ε x
  refine (((hsum.const_add 1).log hdenom_pos.ne').const_mul ε⁻¹).congr_fderiv ?_
  ext v
  simp only [P, smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, lseEpsPlusGrad_apply, lseDenom_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ε⁻¹ * ((1 + ∑ k : Fin q, Real.exp (ε * x k))⁻¹ * (Real.exp (ε * x i) * (ε * v i)))
    _ = (1 + ∑ k : Fin q, Real.exp (ε * x k))⁻¹ *
        ((ε⁻¹ * ε) * (Real.exp (ε * x i) * v i)) := by ring
    _ = Real.exp (ε * x i) / (1 + ∑ k : Fin q, Real.exp (ε * x k)) * v i := by
        rw [inv_mul_cancel₀ hε, one_mul, div_eq_inv_mul, mul_assoc]

/-- $LSE_\epsilon^+$ is continuous on `Fin q → ℝ`. -/
theorem continuous_lseEpsPlus {q : ℕ} (ε : ℝ) :
    Continuous (lseEpsPlus ε : (Fin q → ℝ) → ℝ) := by
  have hfun : lseEpsPlus ε =
      fun y : Fin q → ℝ ↦ ε⁻¹ * Real.log (1 + ∑ i : Fin q, Real.exp (ε * y i)) := by
    ext y; exact lseEpsPlus_apply ε y
  rw [hfun]
  have hdenom_cont : Continuous (fun y : Fin q → ℝ ↦ 1 + ∑ i : Fin q, Real.exp (ε * y i)) := by
    fun_prop
  refine continuous_const.mul (hdenom_cont.log fun y ↦ ?_)
  have hpos : 0 < 1 + ∑ i : Fin q, Real.exp (ε * y i) := by
    simpa only [lseDenom_apply] using lseDenom_pos ε y
  exact hpos.ne'

/-- $LSE_\epsilon^+$ is nondecreasing in each of its arguments (`root.tex:607`). -/
theorem lseEpsPlus_mono {q : ℕ} {ε : ℝ} (hε : 0 < ε) {x y : Fin q → ℝ}
    (hxy : ∀ i : Fin q, x i ≤ y i) : lseEpsPlus ε x ≤ lseEpsPlus ε y := by
  rw [lseEpsPlus_apply, lseEpsPlus_apply]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hε.le)
  have hdenom : 0 < 1 + ∑ i : Fin q, Real.exp (ε * x i) := by
    simpa only [lseDenom_apply] using lseDenom_pos ε x
  exact Real.log_le_log hdenom (add_le_add_right
    (Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hxy i) hε.le)) 1)

/-- $LSE_\epsilon^+$ is strictly increasing whenever $\bm x \le \bm y$ and $x_{i_0} < y_{i_0}$. -/
theorem lseEpsPlus_strictMono_of_lt {q : ℕ} {ε : ℝ} (hε : 0 < ε) {x y : Fin q → ℝ}
    (hxy : ∀ i : Fin q, x i ≤ y i) (hlt : ∃ i : Fin q, x i < y i) :
    lseEpsPlus ε x < lseEpsPlus ε y := by
  rw [lseEpsPlus_apply, lseEpsPlus_apply]; refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hε)
  have hdenom : 0 < 1 + ∑ i : Fin q, Real.exp (ε * x i) := by
    simpa only [lseDenom_apply] using lseDenom_pos ε x
  obtain ⟨i₀, hi₀⟩ := hlt
  exact Real.log_lt_log hdenom (add_lt_add_of_le_of_lt le_rfl (Finset.sum_lt_sum
    (fun i _ ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hxy i) hε.le))
    ⟨i₀, Finset.mem_univ i₀, Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hi₀ hε)⟩))

/-- The matrix $(\bm 1^\intercal \tilde{\bm z})\,\mathrm{diag}(\tilde{\bm z}) -
\tilde{\bm z}\tilde{\bm z}^\intercal$ is positive semidefinite (`root.tex:584-586`). -/
theorem posSemidef_lseCovarianceBlock {q : ℕ} (ε : ℝ) (x : Fin q → ℝ) :
    (lseCovarianceBlock ε x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [Matrix.IsHermitian, lseCovarianceBlock_def]; ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal, Matrix.vecMulVec_apply, mul_comm]
    · simp [hij, ne_comm.mp hij, Matrix.diagonal, Matrix.vecMulVec_apply, mul_comm]
  · intro v; rw [lseCovarianceBlock_def]
    have hsq (i : Fin q) : (Real.sqrt (lseExpVec ε x i)) ^ 2 = lseExpVec ε x i :=
      Real.sq_sqrt (by rw [lseExpVec_apply]; exact Real.exp_nonneg (ε * x i))
    have hdiag : Matrix.diagonal (lseExpVec ε x) *ᵥ v = fun i ↦ lseExpVec ε x i * v i := by
      ext i; exact Matrix.mulVec_diagonal (lseExpVec ε x) v i
    have hquad :
        star v ⬝ᵥ (((∑ k : Fin q, lseExpVec ε x k) • Matrix.diagonal (lseExpVec ε x) -
          Matrix.vecMulVec (lseExpVec ε x) (lseExpVec ε x)) *ᵥ v) =
          (∑ k : Fin q, (Real.sqrt (lseExpVec ε x k)) ^ 2) *
            (∑ i : Fin q, (Real.sqrt (lseExpVec ε x i) * v i) ^ 2) -
          (∑ i : Fin q, Real.sqrt (lseExpVec ε x i) * (Real.sqrt (lseExpVec ε x i) * v i)) ^ 2 := by
      have hterm1 (i : Fin q) :
          (Real.sqrt (lseExpVec ε x i) * v i) ^ 2 = lseExpVec ε x i * (v i) ^ 2 := by
        rw [mul_pow, hsq i]
      have hterm2 (i : Fin q) :
          Real.sqrt (lseExpVec ε x i) * (Real.sqrt (lseExpVec ε x i) * v i) =
            lseExpVec ε x i * v i := by rw [← mul_assoc, ← sq, hsq i]
      simp_rw [hsq, hterm1, hterm2]
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        hdiag, Matrix.vecMulVec_mulVec]
      simp only [star_trivial, dotProduct, Pi.smul_apply, op_smul_eq_smul, smul_eq_mul, sq]
      congr 1
      · congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
      · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hquad, sub_nonneg]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ Real.sqrt (lseExpVec ε x i)) (fun i ↦ Real.sqrt (lseExpVec ε x i) * v i)

/-- The diagonal matrix $\mathrm{diag}(\tilde{\bm z})$ is positive definite (`root.tex:586`). -/
theorem posDef_diagonal_lseExpVec {q : ℕ} (ε : ℝ) (x : Fin q → ℝ) :
    (Matrix.diagonal (lseExpVec ε x)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.IsHermitian]; ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal]
    · simp [hij, ne_comm.mp hij, Matrix.diagonal]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · simp only [star_trivial, Matrix.mulVec_diagonal, lseExpVec_apply]
      have h1 : v i * (Real.exp (ε * x i) * v i) = Real.exp (ε * x i) * v i ^ 2 := by ring
      rw [h1]; exact mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
    · simp only [star_trivial, Matrix.mulVec_diagonal, lseExpVec_apply]
      have h1 : v i₀ * (Real.exp (ε * x i₀) * v i₀) = Real.exp (ε * x i₀) * v i₀ ^ 2 := by ring
      rw [h1]; exact mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hi₀)

private lemma posSemidef_smul_real {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • M).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.IsHermitian]; ext i j
    simpa [Matrix.smul_apply] using congr_arg (c * ·) (congr_fun (congr_fun hM.1 i) j)
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (hM.dotProduct_mulVec_nonneg v)

private lemma posDef_smul_real {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {c : ℝ} (hc : 0 < c) : (c • M).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.IsHermitian]; ext i j
    simpa [Matrix.smul_apply] using congr_arg (c * ·) (congr_fun (congr_fun hM.1 i) j)
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos hc (hM.dotProduct_mulVec_pos hv)

/-- For $\epsilon > 0$, the Hessian matrix formula `lseEpsPlusHessian` is positive definite
(`\label{lem:LSE_positive_def}`, `root.tex:153-156`, `583-587`). -/
theorem posDef_lseEpsPlusHessian {q : ℕ} {ε : ℝ} (hε : 0 < ε) (x : Fin q → ℝ) :
    (lseEpsPlusHessian ε x).PosDef := by
  rw [lseEpsPlusHessian_def]
  exact posDef_smul_real
    ((posDef_diagonal_lseExpVec ε x).add_posSemidef (posSemidef_lseCovarianceBlock ε x))
    (div_pos hε (sq_pos_of_pos (lseDenom_pos ε x)))

/-- $LSE_\epsilon^+$ is smooth ($C^\infty$) on `EuclideanSpace ℝ (Fin q)`. -/
theorem contDiff_lseEpsPlus_euclidean {q : ℕ} (ε : ℝ) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun x : EuclideanSpace ℝ (Fin q) ↦ lseEpsPlus ε x.ofLp) := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin q) ↦ lseEpsPlus ε x.ofLp) =
      fun x : EuclideanSpace ℝ (Fin q) ↦
        ε⁻¹ * Real.log (1 + ∑ i : Fin q, Real.exp (ε * x.ofLp i)) := by
    ext x; exact lseEpsPlus_apply ε x.ofLp
  rw [hfun]
  have hsum : ContDiff ℝ (∞ : ℕ∞ω)
      (fun x : EuclideanSpace ℝ (Fin q) ↦ 1 + ∑ i : Fin q, Real.exp (ε * x.ofLp i)) := by
    refine contDiff_const.add (ContDiff.sum fun i _ ↦ ?_)
    exact (contDiff_const.mul (EuclideanSpace.proj i).contDiff).exp
  exact contDiff_const.mul (hsum.log fun x ↦ by
    simpa only [lseDenom_apply] using (lseDenom_pos ε x.ofLp).ne')

/-- Fréchet derivative of $LSE_\epsilon^+$ on `EuclideanSpace ℝ (Fin q)` (`root.tex:580`). -/
theorem hasFDerivAt_lseEpsPlus_euclidean {q : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (x : EuclideanSpace ℝ (Fin q)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin q) ↦ lseEpsPlus ε y.ofLp)
      (∑ i : Fin q, lseEpsPlusGrad ε x.ofLp i • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  let P (i : Fin q) : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hfun : (fun y : EuclideanSpace ℝ (Fin q) ↦ lseEpsPlus ε y.ofLp) =
      fun y ↦ ε⁻¹ * Real.log (1 + (∑ i : Fin q, fun z : EuclideanSpace ℝ (Fin q) ↦
        Real.exp (ε * P i z)) y) := by
    ext y; simp [P, lseEpsPlus_apply]
  rw [hfun]
  have hsum : HasFDerivAt (∑ i : Fin q, fun y : EuclideanSpace ℝ (Fin q) ↦ Real.exp (ε * P i y))
      (∑ i : Fin q, Real.exp (ε * P i x) • (ε • P i)) x :=
    HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ (((P i).hasFDerivAt).const_mul ε).exp
  have hdenom_pos : 0 < 1 + (∑ i : Fin q, fun y : EuclideanSpace ℝ (Fin q) ↦
      Real.exp (ε * P i y)) x := by
    simpa only [P, Finset.sum_apply, EuclideanSpace.proj, PiLp.proj_apply, lseDenom_apply] using
      lseDenom_pos ε x.ofLp
  refine (((hsum.const_add 1).log hdenom_pos.ne').const_mul ε⁻¹).congr_fderiv ?_
  ext v
  simp only [P, smul_apply, FunLike.coe_sum, Finset.sum_apply, EuclideanSpace.proj,
    PiLp.proj_apply, smul_eq_mul, lseEpsPlusGrad_apply, lseDenom_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ε⁻¹ * ((1 + ∑ k : Fin q, Real.exp (ε * x.ofLp k))⁻¹ *
        (Real.exp (ε * x.ofLp i) * (ε * v.ofLp i)))
    _ = (1 + ∑ k : Fin q, Real.exp (ε * x.ofLp k))⁻¹ *
        ((ε⁻¹ * ε) * (Real.exp (ε * x.ofLp i) * v.ofLp i)) := by ring
    _ = Real.exp (ε * x.ofLp i) / (1 + ∑ k : Fin q, Real.exp (ε * x.ofLp k)) * v.ofLp i := by
        rw [inv_mul_cancel₀ hε, one_mul, div_eq_inv_mul, mul_assoc]

/-- Partial derivative of $LSE_\epsilon^+$ along coordinate $i$ (`root.tex:580`). -/
theorem fderiv_lseEpsPlus_euclidean_single {q : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (x : EuclideanSpace ℝ (Fin q)) (i : Fin q) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin q) ↦ lseEpsPlus ε y.ofLp) x
      (EuclideanSpace.single i 1) = lseEpsPlusGrad ε x.ofLp i := by
  rw [(hasFDerivAt_lseEpsPlus_euclidean hε x).fderiv]
  simp [EuclideanSpace.proj]

/-- The actual Hessian matrix `Optimization.hessianMat` of $LSE_\epsilon^+$ on
`EuclideanSpace ℝ (Fin q)` coincides with the closed-form matrix `lseEpsPlusHessian`
(`root.tex:583-585`). -/
theorem hessianMat_lseEpsPlus_eq {q : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (x : EuclideanSpace ℝ (Fin q)) :
    Optimization.hessianMat (fun y : EuclideanSpace ℝ (Fin q) ↦ lseEpsPlus ε y.ofLp) x =
      lseEpsPlusHessian ε x.ofLp := by
  ext i j
  rw [Optimization.hessianMat_apply]
  let f : EuclideanSpace ℝ (Fin q) → ℝ := fun y ↦ lseEpsPlus ε y.ofLp
  let gi : EuclideanSpace ℝ (Fin q) → ℝ := fun y ↦ lseEpsPlusGrad ε y.ofLp i
  have hgi_eq : (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) = gi := by
    ext y; exact fderiv_lseEpsPlus_euclidean_single hε y i
  have hfd_f : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (((contDiff_lseEpsPlus_euclidean ε).fderiv_right (m := 1) (by simp)).differentiable
      (by decide)).differentiableAt
  have hclm' := hfd_f.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single i 1) x)
  have hnum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin q) ↦ Real.exp (ε * y.ofLp i))
      (Real.exp (ε * x.ofLp i) • (ε • EuclideanSpace.proj (𝕜 := ℝ) i)) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul ε).exp
  have hden : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin q) ↦ lseDenom ε y.ofLp)
      (∑ k : Fin q, Real.exp (ε * x.ofLp k) • (ε • EuclideanSpace.proj (𝕜 := ℝ) k)) x := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin q) ↦ lseDenom ε y.ofLp) =
        fun y ↦ 1 + (∑ k : Fin q, fun z : EuclideanSpace ℝ (Fin q) ↦
          Real.exp (ε * z.ofLp k)) y := by
      ext y; simp [lseDenom_apply]
    rw [hfun]
    exact (HasFDerivAt.sum fun k _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.const_mul ε).exp).const_add 1
  have hdiv := hnum.mul ((hasDerivAt_inv (lseDenom_pos ε x.ofLp).ne').comp_hasFDerivAt x hden)
  have hgi_fun : gi = fun y ↦ Real.exp (ε * y.ofLp i) * (lseDenom ε y.ofLp)⁻¹ := by
    ext y; dsimp [gi]; rw [lseEpsPlusGrad_apply, div_eq_mul_inv]
  rw [hgi_eq, hgi_fun] at hclm'
  have heq := congr_arg (fun L : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single j 1)) (hclm'.unique hdiv)
  have hsingle (k : Fin q) :
      (EuclideanSpace.single j (1 : ℝ)).ofLp k = if k = j then 1 else 0 := by
    simp [EuclideanSpace.single]
  simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, zero_add, smul_apply, sum_apply, EuclideanSpace.proj, PiLp.proj_apply,
    Function.comp_apply, smul_eq_mul, hsingle] at heq
  change fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) =
    lseEpsPlusHessian ε x.ofLp i j
  have hsum_j : ∑ k : Fin q, Real.exp (ε * x.ofLp k) * (ε * if k = j then (1 : ℝ) else 0) =
      Real.exp (ε * x.ofLp j) * ε := by
    simp [mul_ite, mul_one, mul_zero]
  rw [hsum_j] at heq
  rw [heq, lseEpsPlusHessian_def, lseCovarianceBlock_def]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.vecMulVec_apply, lseExpVec_apply, lseDenom_apply, smul_eq_mul]
  have hden_ne : (1 + ∑ k : Fin q, Real.exp (ε * x.ofLp k)) ≠ 0 := by
    simpa only [lseDenom_apply] using (lseDenom_pos ε x.ofLp).ne'
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, mul_one]; field_simp [hden_ne]; ring
  · simp only [hij, ↓reduceIte, mul_zero]; field_simp [hden_ne]; ring

/-- **Lemma 2** (`\label{lem:LSE_positive_def}`, `root.tex:153-156`, `578-587`): for $\epsilon > 0$,
the actual Hessian `Optimization.hessianMat` of $LSE_\epsilon^+$ is positive definite everywhere on
$\mathbb{R}^q$. -/
theorem posDef_hessianMat_lseEpsPlus {q : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin q)) :
    (Optimization.hessianMat
      (fun y : EuclideanSpace ℝ (Fin q) ↦ lseEpsPlus ε y.ofLp) x).PosDef := by
  rw [hessianMat_lseEpsPlus_eq hε.ne' x]
  exact posDef_lseEpsPlusHessian hε x.ofLp

private lemma lsePlus_eq_univ_logSumExp_cons {q : ℕ} (x : Fin q → ℝ) :
    lsePlus x = (Finset.univ : Finset (Fin (q + 1))).logSumExp (Fin.cons 0 x) := by
  rw [lsePlus_eq_lse_cons, lse_apply, Finset.logSumExp_def]

/-- For $\epsilon > 0$, $LSE_\epsilon^+$ is strictly convex on $\mathbb{R}^q$
(`\label{lem:LSE_positive_def}`, `root.tex:153-156`, `586-587`). -/
theorem strictConvexOn_univ_lseEpsPlus {q : ℕ} {ε : ℝ} (hε : 0 < ε) :
    StrictConvexOn ℝ Set.univ (lseEpsPlus ε : (Fin q → ℝ) → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  let s : Finset (Fin (q + 1)) := Finset.univ
  have hs : s.Nonempty := Finset.univ_nonempty
  let fx : Fin (q + 1) → ℝ := Fin.cons 0 (fun i ↦ ε * x i)
  let fy : Fin (q + 1) → ℝ := Fin.cons 0 (fun i ↦ ε * y i)
  let fz : Fin (q + 1) → ℝ := Fin.cons 0 (fun i ↦ ε * (a • x + b • y) i)
  have hfz_eq (j : Fin (q + 1)) : fz j = a * fx j + b * fy j := by
    refine Fin.cases (by simp [fx, fy, fz]) (fun i ↦ ?_) j
    simp only [fx, fy, fz, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hexp_x (j : Fin (q + 1)) : Real.exp (fx j - s.logSumExp fx) = s.softmax fx j := by
    rw [← s.log_softmax hs fx j, Real.exp_log (s.softmax_pos hs fx j)]
  have hexp_y (j : Fin (q + 1)) : Real.exp (fy j - s.logSumExp fy) = s.softmax fy j := by
    rw [← s.log_softmax hs fy j, Real.exp_log (s.softmax_pos hs fy j)]
  have hrew (j : Fin (q + 1)) : fz j - (a * s.logSumExp fx + b * s.logSumExp fy) =
      a * (fx j - s.logSumExp fx) + b * (fy j - s.logSumExp fy) := by rw [hfz_eq j]; ring
  have hterm_le (j : Fin (q + 1)) : Real.exp (fz j - (a * s.logSumExp fx + b * s.logSumExp fy)) ≤
      a * s.softmax fx j + b * s.softmax fy j := by
    rw [hrew j, ← hexp_x j, ← hexp_y j]
    simpa only [smul_eq_mul] using
      convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha.le hb.le hab
  have hex_ne : ∃ j ∈ s, fx j - s.logSumExp fx ≠ fy j - s.logSumExp fy := by
    by_cases hL : s.logSumExp fx = s.logSumExp fy
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy; refine ⟨i.succ, Finset.mem_univ _, ?_⟩
      simp only [fx, fy, Fin.cons_succ, hL, ne_eq, sub_left_inj]
      exact fun h ↦ hi (mul_left_cancel₀ hε.ne' h)
    · refine ⟨0, Finset.mem_univ _, ?_⟩
      simp only [fx, fy, Fin.cons_zero, zero_sub, ne_eq, neg_inj]; exact hL
  obtain ⟨j₀, hj₀, hne₀⟩ := hex_ne
  have hterm_lt : Real.exp (fz j₀ - (a * s.logSumExp fx + b * s.logSumExp fy)) <
      a * s.softmax fx j₀ + b * s.softmax fy j₀ := by
    rw [hrew j₀, ← hexp_x j₀, ← hexp_y j₀]
    simpa only [smul_eq_mul] using
      strictConvexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hne₀ ha hb hab
  have hsum : ∑ j ∈ s, Real.exp (fz j - (a * s.logSumExp fx + b * s.logSumExp fy)) < 1 := by
    calc ∑ j ∈ s, Real.exp (fz j - (a * s.logSumExp fx + b * s.logSumExp fy))
      _ < ∑ j ∈ s, (a * s.softmax fx j + b * s.softmax fy j) :=
          Finset.sum_lt_sum (fun j _ ↦ hterm_le j) ⟨j₀, hj₀, hterm_lt⟩
      _ = a * (∑ j ∈ s, s.softmax fx j) + b * (∑ j ∈ s, s.softmax fy j) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 1 := by rw [s.sum_softmax hs fx, s.sum_softmax hs fy, mul_one, mul_one, hab]
  have hlog := Real.log_lt_log (s.sum_exp_pos hs _) hsum
  rw [Real.log_one, ← Finset.logSumExp_def] at hlog
  have hshift := s.logSumExp_add_const hs fz (-(a * s.logSumExp fx + b * s.logSumExp fy))
  simp only [← sub_eq_add_neg] at hshift
  have hL_lt : s.logSumExp fz < a * s.logSumExp fx + b * s.logSumExp fy := by
    linarith [hlog, hshift]
  simp only [lseEpsPlus_def, lsePlus_eq_univ_logSumExp_cons, smul_eq_mul]
  calc ε⁻¹ * s.logSumExp fz
    _ < ε⁻¹ * (a * s.logSumExp fx + b * s.logSumExp fy) :=
        mul_lt_mul_of_pos_left hL_lt (inv_pos.mpr hε)
    _ = a * (ε⁻¹ * s.logSumExp fx) + b * (ε⁻¹ * s.logSumExp fy) := by ring

/-! ## 3. Lemma 3: $LSE_\epsilon^+$ Set Overapproximation Properties (`root.tex:167-170`) -/

/-- Repaired Lemma 3 (`\label{lem:S_subset_Sepsplus}`, `root.tex:167-170`, `589-593`). -/
theorem paramSublevelSet_subset_lseOverapproxSet {N M q : ℕ}
    (F : Fin q → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (lam : EuclideanSpace ℝ (Fin M)) :
    paramSublevelSet F lam ⊆ lseOverapproxSet F ε lam := by
  intro x hx; rw [mem_paramSublevelSet_iff] at hx; rw [mem_lseOverapproxSet_iff]
  have hmax := (maxZeroVec_le_iff (fun j ↦ F j x lam) 0).mpr ⟨le_rfl, hx⟩
  linarith [lseEpsPlus_le_maxZeroVec_add_log_succ_div_eps hε (fun j ↦ F j x lam)]

/-- Strict Slater feasibility in $S_\epsilon^+(\bm \lambda)$ from strictly negative constraints
(`root.tex:305`, `640`). -/
theorem lseEpsPlus_lt_log_succ_div_eps_of_strict {N M q : ℕ} (hq : 0 < q)
    (F : Fin q → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin N)} {lam : EuclideanSpace ℝ (Fin M)}
    (hstrict : ∀ j : Fin q, F j x lam < 0) :
    lseEpsPlus ε (fun j ↦ F j x lam) < Real.log ((q : ℝ) + 1) / ε := by
  rw [← lseEpsPlus_zero (q := q) ε]
  exact lseEpsPlus_strictMono_of_lt hε (fun j ↦ (hstrict j).le) ⟨⟨0, hq⟩, hstrict ⟨0, hq⟩⟩

/-- **Slater's condition derived from Definition 2 and Assumption 3** (`root.tex:310`, `640`):
if $N \ge 1$, $S$ satisfies `SatisfiesStandardConditions S F`, the spatial Jacobian of $F$ has
full column rank at an interior point $\bm x_0 \in \mathrm{int}(S(\bm \lambda'))$, and
$\epsilon > 0$, then
$LSE_\epsilon^+(\bm F(\bm x_0, \bm \lambda')) < \frac{\log(n_F + 1)}{\epsilon}$. -/
theorem exists_lseEpsPlus_lt_log_succ_div_eps_of_standard {N M' nF : ℕ} (hN : 0 < N)
    {S : EuclideanSpace ℝ (Fin M') → Set (EuclideanSpace ℝ (Fin N))}
    {F : Fin nF → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M') → ℝ}
    {ε : ℝ} (hε : 0 < ε) (lam' : EuclideanSpace ℝ (Fin M'))
    (hStd : SatisfiesStandardConditions S F)
    (hRank : ∀ x : EuclideanSpace ℝ (Fin N), HasFullColumnRank (spatialJacobianMatrix F x lam')) :
    ∃ x0 : EuclideanSpace ℝ (Fin N),
      lseEpsPlus ε (fun k ↦ F k x0 lam') < Real.log ((nF : ℝ) + 1) / ε := by
  obtain ⟨x0, hx0_int⟩ := hStd.interior_nonempty lam'
  have hx0_mem : x0 ∈ paramSublevelSet F lam' := by
    rw [← hStd.set_eq lam']; exact interior_subset hx0_int
  have hx0_le : ∀ k : Fin nF, F k x0 lam' ≤ 0 := mem_paramSublevelSet_iff.mp hx0_mem
  have hex_lt : ∃ k : Fin nF, F k x0 lam' < 0 := by
    by_contra hnot; push Not at hnot
    have heq0 : ∀ k : Fin nF, F k x0 lam' = 0 := fun k ↦ le_antisymm (hx0_le k) (hnot k)
    have hnhds : paramSublevelSet F lam' ∈ 𝓝 x0 := by
      rw [← hStd.set_eq lam']; exact mem_interior_iff_mem_nhds.mp hx0_int
    have hjac0 :
        spatialJacobianMatrix F x0 lam' *ᵥ (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) = 0 := by
      ext k; rw [Pi.zero_apply]
      have hmax : IsLocalMax (fun z : EuclideanSpace ℝ (Fin N) ↦ F k z lam') x0 := by
        filter_upwards [hnhds] with z hz
        rw [heq0 k]; exact mem_paramSublevelSet_iff.mp hz k
      have hfd0 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin N) ↦ F k z lam') x0 = 0 :=
        hmax.fderiv_eq_zero
      simp [Matrix.mulVec, dotProduct, spatialJacobianMatrix_apply, hfd0]
    have h0 := (hasFullColumnRank_iff.mp (hRank x0)) _ hjac0
    have h1 := congr_fun h0 ⟨0, hN⟩
    simp at h1
  refine ⟨x0, ?_⟩
  rw [← lseEpsPlus_zero (q := nF) ε]
  exact lseEpsPlus_strictMono_of_lt hε hx0_le hex_lt

/-- When each $F^j(\cdot, \bm \lambda)$ is continuous, $S_\epsilon^+(\bm \lambda)$ is closed. -/
theorem isClosed_lseOverapproxSet {N M q : ℕ}
    (F : Fin q → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (ε : ℝ) (lam : EuclideanSpace ℝ (Fin M))
    (hcont : ∀ j : Fin q, Continuous (fun x ↦ F j x lam)) :
    IsClosed (lseOverapproxSet F ε lam) := by
  rw [lseOverapproxSet_def]
  exact isClosed_le ((continuous_lseEpsPlus ε).comp (continuous_pi hcont)) continuous_const

private lemma continuous_maxZeroVec {q : ℕ} : Continuous (maxZeroVec : (Fin q → ℝ) → ℝ) := by
  let comp (j : Fin (q + 1)) (v : Fin q → ℝ) : ℝ := Fin.cons (α := fun _ ↦ ℝ) 0 v j
  have hcomp_cont (j : Fin (q + 1)) : Continuous (comp j) := by
    refine Fin.cases ?_ ?_ j
    · simpa [comp] using (continuous_const : Continuous (fun _ : Fin q → ℝ ↦ (0 : ℝ)))
    · intro k; simpa [comp] using (continuous_apply k : Continuous (fun v : Fin q → ℝ ↦ v k))
  have hsup : ∀ (s : Finset (Fin (q + 1))) (hs : s.Nonempty),
      Continuous (fun v : Fin q → ℝ ↦ s.sup' hs (fun j ↦ comp j v)) := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => exact (Finset.not_nonempty_empty hs).elim
    | cons a s ha ih =>
      by_cases hs' : s.Nonempty
      · have hfun : (fun v : Fin q → ℝ ↦
            (Finset.cons a s ha).sup' hs (fun j ↦ comp j v)) =
            fun v ↦ max (comp a v) (s.sup' hs' (fun j ↦ comp j v)) := by
          ext v; exact Finset.sup'_cons hs' _
        rw [hfun]
        exact (hcomp_cont a).max (ih hs')
      · rw [Finset.not_nonempty_iff_eq_empty] at hs'
        subst hs'
        simpa using hcomp_cont a
  have hEq : (maxZeroVec : (Fin q → ℝ) → ℝ) = fun v ↦
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (q + 1) ↦ comp j v) :=
    funext fun v ↦ maxZeroVec_def v
  rw [hEq]
  exact hsup Finset.univ Finset.univ_nonempty

/-- Under `SatisfiesStandardConditions S F` and $\epsilon > 0$, the overapproximated set
$S_\epsilon^+(\bm \lambda')$ is compact (`root.tex:198`, `255-266`). -/
theorem isCompact_lseOverapproxSet_of_standardConditions {N M' nF : ℕ}
    {S : EuclideanSpace ℝ (Fin M') → Set (EuclideanSpace ℝ (Fin N))}
    {F : Fin nF → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M') → ℝ}
    {ε : ℝ} (hε : 0 < ε) (lam' : EuclideanSpace ℝ (Fin M'))
    (hStd : SatisfiesStandardConditions S F) :
    IsCompact (lseOverapproxSet F ε lam') := by
  have hcont : ∀ k : Fin nF, Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ F k x lam') :=
    fun k ↦ ((hStd.contDiff_fun k).comp (contDiff_id.prodMk contDiff_const)).continuous
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨isClosed_lseOverapproxSet F ε lam' hcont, ?_⟩
  obtain ⟨x0, hx0_int⟩ := hStd.interior_nonempty lam'
  have hx0_mem : x0 ∈ paramSublevelSet F lam' := by
    rw [← hStd.set_eq lam']; exact interior_subset hx0_int
  have hx0_le : ∀ k : Fin nF, F k x0 lam' ≤ 0 := mem_paramSublevelSet_iff.mp hx0_mem
  obtain ⟨R0, hR0⟩ := (hStd.compact_set lam').isBounded.subset_closedBall x0
  let r : ℝ := max R0 0 + 1
  have hr_pos : 0 < r := by dsimp [r]; positivity
  let sph : Set (EuclideanSpace ℝ (Fin N)) := Metric.sphere x0 r
  by_cases hsph_ne : sph.Nonempty
  · let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ maxZeroVec (fun k ↦ F k x lam')
    have hg_cont : Continuous g := continuous_maxZeroVec.comp (continuous_pi hcont)
    obtain ⟨yMin, hyMin_mem, hyMin_le⟩ :=
      (isCompact_sphere x0 r).exists_isMinOn hsph_ne hg_cont.continuousOn
    have hc_pos : 0 < g yMin := by
      have hnot_mem : yMin ∉ S lam' := by
        intro hmem
        have hdist : dist yMin x0 ≤ R0 := Metric.mem_closedBall.mp (hR0 hmem)
        have hsph_eq : dist yMin x0 = r := Metric.mem_sphere.mp hyMin_mem
        linarith [le_max_left R0 0]
      rw [hStd.set_eq lam', mem_paramSublevelSet_iff] at hnot_mem
      push Not at hnot_mem
      obtain ⟨k, hk⟩ := hnot_mem
      exact hk.trans_le (le_maxZeroVec (fun j ↦ F j yMin lam') k)
    let C : ℝ := Real.log ((nF : ℝ) + 1) / ε
    rw [Metric.isBounded_iff_subset_closedBall x0]
    refine ⟨max r (r * (max C 0 / g yMin + 1)), fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall]
    by_cases hdist_le : dist x x0 ≤ r
    · exact hdist_le.trans (le_max_left _ _)
    · push Not at hdist_le
      have hdist_pos : 0 < dist x x0 := hr_pos.trans hdist_le
      let t : ℝ := r / dist x x0
      have ht_pos : 0 < t := div_pos hr_pos hdist_pos
      have ht_lt_one : t < 1 := (div_lt_one hdist_pos).mpr hdist_le
      let y : EuclideanSpace ℝ (Fin N) := (1 - t) • x0 + t • x
      have hy_sph : y ∈ sph := by
        rw [Metric.mem_sphere, dist_eq_norm]
        have hsub : y - x0 = t • (x - x0) := by dsimp [y]; module
        rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm]
        exact div_mul_cancel₀ r hdist_pos.ne'
      have hgy_ge : g yMin ≤ g y := hyMin_le hy_sph
      have hgy_le : g y ≤ t * g x := by
        rw [show g y = maxZeroVec (fun k ↦ F k y lam') from rfl, maxZeroVec_le_iff]
        refine ⟨mul_nonneg ht_pos.le (zero_le_maxZeroVec _), fun k ↦ ?_⟩
        have hconv := (hStd.convex_fun k lam').2 (Set.mem_univ x0) (Set.mem_univ x)
          (sub_nonneg.mpr ht_lt_one.le) ht_pos.le (by ring)
        simp only [smul_eq_mul] at hconv
        have h1 : (1 - t) * F k x0 lam' ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht_lt_one.le) (hx0_le k)
        have h2 : t * F k x lam' ≤ t * g x :=
          mul_le_mul_of_nonneg_left (le_maxZeroVec (fun j ↦ F j x lam') k) ht_pos.le
        linarith
      have hgx_lt : g x < lseEpsPlus ε (fun k ↦ F k x lam') :=
        maxZeroVec_lt_lseEpsPlus hStd.nF_pos hε (fun k ↦ F k x lam')
      have hlse_le : lseEpsPlus ε (fun k ↦ F k x lam') ≤ C := mem_lseOverapproxSet_iff.mp hx
      have hgx_le : g x ≤ max C 0 := (hgx_lt.le.trans hlse_le).trans (le_max_left C 0)
      have hmul : g yMin * dist x x0 ≤ r * max C 0 := by
        have h1 : g yMin ≤ r / dist x x0 * max C 0 :=
          hgy_ge.trans (hgy_le.trans (mul_le_mul_of_nonneg_left hgx_le ht_pos.le))
        have h2 := mul_le_mul_of_nonneg_right h1 hdist_pos.le
        have h3 : r / dist x x0 * max C 0 * dist x x0 = r * max C 0 := by
          rw [mul_right_comm, div_mul_cancel₀ _ hdist_pos.ne']
        linarith
      have hdist_bound : dist x x0 ≤ r * (max C 0 / g yMin) := by
        rw [← mul_div_assoc, le_div_iff₀ hc_pos, mul_comm]; exact hmul
      have hdist_bound' : dist x x0 ≤ r * (max C 0 / g yMin + 1) := by
        nlinarith [hr_pos]
      exact hdist_bound'.trans (le_max_right _ _)
  · rw [Metric.isBounded_iff_subset_closedBall x0]
    refine ⟨r, fun x _ ↦ ?_⟩
    rw [Metric.mem_closedBall]
    by_contra hgt; push Not at hgt
    have hdist_pos : 0 < dist x x0 := hr_pos.trans hgt
    let t : ℝ := r / dist x x0
    have hy : (1 - t) • x0 + t • x ∈ sph := by
      rw [Metric.mem_sphere, dist_eq_norm]
      have hsub : (1 - t) • x0 + t • x - x0 = t • (x - x0) := by module
      rw [hsub, norm_smul, Real.norm_of_nonneg (div_pos hr_pos hdist_pos).le, ← dist_eq_norm]
      exact div_mul_cancel₀ r hdist_pos.ne'
    exact hsph_ne ⟨_, hy⟩

/-- When $\epsilon > 0$ and each $F^j(\cdot, \bm \lambda)$ is continuous,
$\mathrm{cl}(S(\bm \lambda)) \subseteq S_\epsilon^+(\bm \lambda)$ (`root.tex:445`). -/
theorem closure_paramSublevelSet_subset_lseOverapproxSet {N M q : ℕ}
    (F : Fin q → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (lam : EuclideanSpace ℝ (Fin M))
    (hcont : ∀ j : Fin q, Continuous (fun x ↦ F j x lam)) :
    closure (paramSublevelSet F lam) ⊆ lseOverapproxSet F ε lam :=
  closure_minimal (paramSublevelSet_subset_lseOverapproxSet F hε lam)
    (isClosed_lseOverapproxSet F ε lam hcont)

/-- The canonical 1D compact interval $[-1, 1] \subseteq \mathbb{R}^1$. -/
noncomputable def unitIntervalSet :
    EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Metric.closedBall 0 1

/-- The affine constraints $F^0(x, \lambda) = x_0 - 1$ and $F^1(x, \lambda) = -x_0 - 1$. -/
def unitIntervalConstraint : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun k x _ ↦ if k = 0 then x.ofLp 0 - 1 else -x.ofLp 0 - 1

private lemma norm_euclidean_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x.ofLp 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma satisfiesStandardConditions_unitInterval :
    SatisfiesStandardConditions unitIntervalSet unitIntervalConstraint where
  nF_pos := by decide
  set_eq _ := by
    ext x; simp only [unitIntervalSet, Metric.mem_closedBall, dist_zero_right,
      norm_euclidean_fin_one, abs_le, mem_paramSublevelSet_iff, Fin.forall_fin_two,
      unitIntervalConstraint, Fin.isValue, ↓reduceIte, one_ne_zero]
    constructor <;> intro h <;> constructor <;> linarith
  convex_set _ := convex_closedBall 0 1
  compact_set _ := isCompact_closedBall 0 1
  interior_nonempty _ :=
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)⟩
  convex_fun k _ := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩; fin_cases k <;>
      simp only [unitIntervalConstraint, Fin.isValue, Fin.zero_eta, ↓reduceIte,
        Fin.mk_one, one_ne_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> linarith
  contDiff_fun k := by
    let L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (0 : Fin 1)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
    fin_cases k
    · change ContDiff ℝ (1 : ℕ∞ω) (fun p ↦ L p - 1); exact L.contDiff.sub contDiff_const
    · change ContDiff ℝ (1 : ℕ∞ω) (fun p ↦ -L p - 1); exact L.contDiff.neg.sub contDiff_const
  contDiff_fderiv_x k := by
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl
    · have hfd : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          fderiv ℝ (fun x ↦ unitIntervalConstraint 0 x p.2) p.1) = fun _ ↦ L := by
        ext p v
        have h : HasFDerivAt (fun x ↦ unitIntervalConstraint 0 x p.2) L p.1 := by
          change HasFDerivAt (fun x ↦ L x - 1) L p.1; exact L.hasFDerivAt.sub_const 1
        rw [h.fderiv]
      rw [hfd]; exact contDiff_const
    · have hfd : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          fderiv ℝ (fun x ↦ unitIntervalConstraint 1 x p.2) p.1) = fun _ ↦ -L := by
        ext p v
        have h : HasFDerivAt (fun x ↦ unitIntervalConstraint 1 x p.2) (-L) p.1 := by
          change HasFDerivAt (fun x ↦ -L x - 1) (-L) p.1; exact L.hasFDerivAt.neg.sub_const 1
        rw [h.fderiv]
      rw [hfd]; exact contDiff_const

private lemma hasFullColumnRank_unitIntervalConstraint (x lam' : EuclideanSpace ℝ (Fin 1)) :
    HasFullColumnRank (spatialJacobianMatrix unitIntervalConstraint x lam') := by
  rw [hasFullColumnRank_iff]; intro v hv; have hrow0 := congr_fun hv 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.zero_apply,
    spatialJacobianMatrix_apply] at hrow0
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hfderiv :
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ unitIntervalConstraint 0 z lam') L x := by
    change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ L z - 1) L x
    simpa using L.hasFDerivAt.sub_const (1 : ℝ)
  rw [hfderiv.fderiv] at hrow0; have hL1 : L (EuclideanSpace.single 0 1) = 1 := by simp [L]
  rw [hL1, one_mul] at hrow0; ext i; fin_cases i; exact hrow0

/-- Non-vacuity witness inhabiting `SatisfiesStandardConditions` and `HasFullColumnRank`. -/
theorem exists_standardConditions_fullColumnRank_box :
    SatisfiesStandardConditions unitIntervalSet unitIntervalConstraint ∧
      ∀ x lam' : EuclideanSpace ℝ (Fin 1),
        HasFullColumnRank (spatialJacobianMatrix unitIntervalConstraint x lam') :=
  ⟨satisfiesStandardConditions_unitInterval, hasFullColumnRank_unitIntervalConstraint⟩

/-- Public disproof of literal Lemma 3 (`root.tex:167-170`) with threshold $\log(q)/\epsilon$. -/
theorem not_paramSublevelSet_subset_lseOverapproxSetLit {ε : ℝ} (hε : 0 < ε)
    (lam : EuclideanSpace ℝ (Fin 1)) :
    ¬ (paramSublevelSet unitIntervalConstraint lam ⊆
        lseOverapproxSetLit unitIntervalConstraint ε lam) := by
  intro hsub; let x1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hx1_coord : x1.ofLp 0 = 1 := by simp [x1]
  have hx1_mem : x1 ∈ paramSublevelSet unitIntervalConstraint lam := by
    rw [mem_paramSublevelSet_iff, Fin.forall_fin_two]; simp [unitIntervalConstraint, hx1_coord]
  have hx1_lit := hsub hx1_mem
  rw [mem_lseOverapproxSetLit_iff, lseEpsPlus_apply, Fin.sum_univ_two] at hx1_lit
  simp only [unitIntervalConstraint, Fin.isValue, ↓reduceIte, one_ne_zero, hx1_coord,
    sub_self, mul_zero, Real.exp_zero, inv_mul_eq_div] at hx1_lit
  have hexp_pos : 0 < Real.exp (ε * (-1 - 1)) := Real.exp_pos _
  have hlog_lt : Real.log ((2 : ℕ) : ℝ) < Real.log (1 + (1 + Real.exp (ε * (-1 - 1)))) := by
    rw [Nat.cast_ofNat]; exact Real.log_lt_log (by norm_num) (by linarith)
  exact (div_lt_div_of_pos_right hlog_lt hε).not_ge hx1_lit

/-! ## 4. Lemma 4: Full Column Rank of Compact Affine Sublevel Sets (`root.tex:226-229`) -/

/-- For affine constraints $F^k(\bm x, \bm \lambda) = (A\bm x)_k - b_k$, the spatial Jacobian
matrix equals $A$ (`root.tex:600`). -/
theorem spatialJacobianMatrix_eq_of_affine {N M' nF : ℕ}
    {A : Matrix (Fin nF) (Fin N) ℝ} {b : Fin nF → ℝ}
    {F : Fin nF → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M') → ℝ}
    {lam : EuclideanSpace ℝ (Fin M')}
    (hF : ∀ (k : Fin nF) (x : EuclideanSpace ℝ (Fin N)), F k x lam = (A *ᵥ x.ofLp) k - b k)
    (x : EuclideanSpace ℝ (Fin N)) :
    spatialJacobianMatrix F x lam = A := by
  ext k i
  rw [spatialJacobianMatrix_apply]
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
    ∑ j : Fin N, A k j • EuclideanSpace.proj j
  have hfun : (fun z : EuclideanSpace ℝ (Fin N) ↦ F k z lam) = fun z ↦ L z - b k := by
    ext z
    rw [hF k z]
    simp [L, Matrix.mulVec, dotProduct]
  have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ F k z lam) L x := by
    rw [hfun]; exact L.hasFDerivAt.sub_const (b k)
  rw [hfd.fderiv]
  simp [L, EuclideanSpace.proj]

/-- Lemma 4 (`\label{lemma:assume_full_column_rank}`, `root.tex:226-229`, `597-604`). -/
theorem hasFullColumnRank_of_compact_affine_sublevel {N M' nF : ℕ}
    {A : Matrix (Fin nF) (Fin N) ℝ} {b : Fin nF → ℝ}
    {F : Fin nF → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M') → ℝ}
    {lam : EuclideanSpace ℝ (Fin M')}
    (hF : ∀ (k : Fin nF) (x : EuclideanSpace ℝ (Fin N)), F k x lam = (A *ᵥ x.ofLp) k - b k)
    (hcomp : IsCompact (paramSublevelSet F lam)) (hne : (paramSublevelSet F lam).Nonempty) :
    HasFullColumnRank A := by
  rw [hasFullColumnRank_iff]; intro v hv; by_contra hv_ne
  obtain ⟨x0, hx0⟩ := hne; rw [mem_paramSublevelSet_iff] at hx0
  let vLp : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 v
  have hvLp_ne : vLp ≠ 0 := fun h0 ↦ hv_ne (funext fun i ↦ congr_fun (congr_arg WithLp.ofLp h0) i)
  have hvLp_pos : 0 < ‖vLp‖ := norm_pos_iff.mpr hvLp_ne
  have hray (γ : ℝ) : x0 + γ • vLp ∈ paramSublevelSet F lam := by
    rw [mem_paramSublevelSet_iff]; intro k
    have hmul : A *ᵥ (x0 + γ • vLp).ofLp = A *ᵥ x0.ofLp := by
      change A *ᵥ (x0.ofLp + γ • v) = A *ᵥ x0.ofLp
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv, smul_zero, add_zero]
    rw [hF k (x0 + γ • vLp), hmul, ← hF k x0]; exact hx0 k
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
  let γ : ℝ := (|R| + ‖x0‖ + 1) / ‖vLp‖
  have hγ_nonneg : 0 ≤ γ := by positivity
  have hmem_ball := hR (hray γ); rw [Metric.mem_closedBall, dist_zero_right] at hmem_ball
  have htri : γ * ‖vLp‖ ≤ ‖x0 + γ • vLp‖ + ‖x0‖ := by
    have h1 := by simpa only [add_sub_cancel_left] using norm_sub_le (x0 + γ • vLp) x0
    rwa [norm_smul, Real.norm_of_nonneg hγ_nonneg] at h1
  have hγ_mul : γ * ‖vLp‖ = |R| + ‖x0‖ + 1 := div_mul_cancel₀ _ hvLp_pos.ne'
  linarith [le_abs_self R]

/-- Lemma 4 in terms of `spatialJacobianMatrix` (`\label{lemma:assume_full_column_rank}`,
`root.tex:226-229`). -/
theorem hasFullColumnRank_spatialJacobianMatrix_of_compact_affine_sublevel {N M' nF : ℕ}
    {A : Matrix (Fin nF) (Fin N) ℝ} {b : Fin nF → ℝ}
    {F : Fin nF → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M') → ℝ}
    {lam : EuclideanSpace ℝ (Fin M')}
    (hF : ∀ (k : Fin nF) (x : EuclideanSpace ℝ (Fin N)), F k x lam = (A *ᵥ x.ofLp) k - b k)
    (hcomp : IsCompact (paramSublevelSet F lam)) (hne : (paramSublevelSet F lam).Nonempty)
    (x : EuclideanSpace ℝ (Fin N)) :
    HasFullColumnRank (spatialJacobianMatrix F x lam) := by
  rw [spatialJacobianMatrix_eq_of_affine hF x]
  exact hasFullColumnRank_of_compact_affine_sublevel hF hcomp hne

/-- **Lemma 4** (`\label{lemma:assume_full_column_rank}`, `root.tex:226-229`): if the defining
functions $F_E^i, F_j^k$ are affine in $\bm x$ and the resulting polytopes are compact with
nonempty interior for every parameter value, then Assumption 3 (`FullColumnRankAssumption`) holds.
-/
theorem fullColumnRankAssumption_of_compact_affine_polytopes {N ME J nFE : ℕ} {Mj nFj : Fin J → ℕ}
    {FE : Fin nFE → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin ME) → ℝ}
    {Fj : ∀ j : Fin J, Fin (nFj j) → EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin (Mj j)) → ℝ}
    {AE : EuclideanSpace ℝ (Fin ME) → Matrix (Fin nFE) (Fin N) ℝ}
    {bE : EuclideanSpace ℝ (Fin ME) → Fin nFE → ℝ}
    {Aj : ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j)) → Matrix (Fin (nFj j)) (Fin N) ℝ}
    {bj : ∀ j : Fin J, EuclideanSpace ℝ (Fin (Mj j)) → Fin (nFj j) → ℝ}
    (hFE : ∀ lamE k x, FE k x lamE = (AE lamE *ᵥ x.ofLp) k - bE lamE k)
    (hFj : ∀ j lamj k x, Fj j k x lamj = (Aj j lamj *ᵥ x.ofLp) k - bj j lamj k)
    (hcompE : ∀ lamE, IsCompact (paramSublevelSet FE lamE))
    (hintE : ∀ lamE, (interior (paramSublevelSet FE lamE)).Nonempty)
    (hcompj : ∀ j lamj, IsCompact (paramSublevelSet (Fj j) lamj))
    (hintj : ∀ j lamj, (interior (paramSublevelSet (Fj j) lamj)).Nonempty) :
    FullColumnRankAssumption FE Fj where
  ego_fullColumnRank x lamE :=
    hasFullColumnRank_spatialJacobianMatrix_of_compact_affine_sublevel (hFE lamE) (hcompE lamE)
      ((hintE lamE).mono interior_subset) x
  unsafe_fullColumnRank j x lamj :=
    hasFullColumnRank_spatialJacobianMatrix_of_compact_affine_sublevel (hFj j lamj)
      (hcompj j lamj) ((hintj j lamj).mono interior_subset) x

end Papers.arxiv_2503_12003
