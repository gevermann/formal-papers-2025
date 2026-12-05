module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiujiang Jin, Aryan Mokhtari,
   "Affine-Invariant Global Non-Asymptotic Convergence Analysis of BFGS under Self-Concordance",
   arXiv:2507.00361v2, https://arxiv.org/abs/2507.00361. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00361.Defs
public import Papers.arxiv_2507_00361.SelfConcordantLemmas
public import Papers.arxiv_2507_00361.BFGSDescent

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Optimization.SelfConcordant.MatrixBounds
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Global Linear Convergence Rates for Self-Concordant BFGS

Global non-asymptotic linear convergence rates for Armijo–Wolfe BFGS under strict convexity and
strong self-concordance (`arXiv:2507.00361v2`, Section 3 and Appendix C.2–C.3):
* **Theorem 3.1 & Corollary 3.1**: `first_linear_rate`, `first_linear_rate_mul`,
  `first_linear_rate_simplified`, `coro_first_linear_rate`, `coro_first_linear_rate_simplified`.
* **Theorem 3.2 & Corollary 3.2**: `second_linear_rate_exp`, `sum_scaledGap_le`,
  `second_linear_rate`, `second_linear_rate_mul`, `coro_second_linear_rate`.

All results hold under standard Lean axioms.

## Source correspondence

Read against `main.tex` (`arXiv:2507.00361v2`):
* `\label{thm:first_linear_rate}`,
  `\label{coro:first_linear_rate}`: `first_linear_rate*`, `coro_first_linear_rate*`.
* `\label{thm:second_linear_rate}`, `\label{coro:second_linear_rate}`: `second_linear_rate_exp`,
  `sum_scaledGap_le`, `second_linear_rate*`, `coro_second_linear_rate`.

## Formalization notes

None in this module.
-/

public section

open Filter InnerProductSpace Set
open scoped Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2507_00361

/-! ### 1. Matrix-Scaling, Weighted-Norm, and Rate-Aggregation Helpers -/

section ScalarHelpers

private lemma one_div_three_le_exp_neg_one : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num)).le

private lemma finite_geom_sum_exp_neg_le {u : ℝ} (hu : 0 < u) (m : ℕ) :
    ∑ j ∈ Finset.range m, (Real.exp (-u)) ^ j ≤ 1 + 1 / u := by
  set r : ℝ := Real.exp (-u)
  have hr_pos : 0 < r := Real.exp_pos (-u)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  rw [geom_sum_eq hr_lt.ne m, show (r ^ m - 1) / (r - 1) = (1 - r ^ m) / (1 - r) from by
    rw [← neg_sub 1 (r ^ m), ← neg_sub 1 r, neg_div_neg_eq]]
  have hgeom : (1 - r ^ m) / (1 - r) ≤ 1 / (1 - r) :=
    div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_pos.le m)) h1r_pos.le
  have hexp : (u + 1) * r ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) hr_pos.le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
  refine hgeom.trans ?_
  rw [show (1 : ℝ) + 1 / u = (u + 1) / u by field_simp [hu.ne'], div_le_div_iff₀ h1r_pos hu]
  linarith

private lemma base_pow_rpow_exp_neg {a c : ℝ} (ha : 0 ≤ a) {t : ℕ} (ht : 1 ≤ t) :
    (a ^ t * Real.exp (-c)) ^ ((t : ℝ)⁻¹) = a * Real.exp (-c / (t : ℝ)) := by
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Real.mul_rpow (pow_nonneg ha t) (Real.exp_nonneg (-c)),
    ← Real.rpow_natCast a t, ← Real.rpow_mul ha, mul_inv_cancel₀ ht_ne, Real.rpow_one,
    ← Real.exp_mul, show -c * (t : ℝ)⁻¹ = -c / (t : ℝ) from (div_eq_mul_inv (-c) t).symm]

private lemma div_self_le_one_of_nonneg {a : ℝ} : a / a ≤ 1 := by
  by_cases ha : a = 0 <;> simp [ha]

private lemma pow_one_sub_mul_exp_le_div_three {a c : ℝ} {t : ℕ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hc0 : 0 ≤ c) (ht : c ≤ t) :
    (1 - a * Real.exp (-c / (t : ℝ))) ^ t ≤ (1 - a / 3) ^ t := by
  rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
  · simp
  · have ht_r : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
    have hdiv : c / (t : ℝ) ≤ 1 := (div_le_one ht_r).mpr ht
    have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-c / (t : ℝ)) :=
      one_div_three_le_exp_neg_one.trans (Real.exp_le_exp.mpr (by rw [neg_div]; linarith))
    have hexp_le1 : Real.exp (-c / (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_nonneg hc0 ht_r.le))
    exact pow_le_pow_left₀ (by linarith [mul_le_mul_of_nonneg_left hexp_le1 ha0])
      (by linarith [mul_le_mul_of_nonneg_left hexp_ge ha0]) t

end ScalarHelpers

section ScalingAndHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Scalar scaling law `weightedBFGSMat (c • P) B = (1 / c) • weightedBFGSMat P B` for
`0 < c` and `P.PosDef`. -/
theorem weightedBFGSMat_smul {P B : Matrix ι ι ℝ} (hP : P.PosDef) {c : ℝ} (hc : 0 < c) :
    weightedBFGSMat (c • P) B = (1 / c) • weightedBFGSMat P B := by
  have hb_nn : (0 : Matrix ι ι ℝ) ≤ Real.sqrt c • CFC.sqrt P := Matrix.nonneg_iff_posSemidef.mpr
    ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).smul (Real.sqrt_nonneg c))
  have hsqrt : CFC.sqrt (c • P) = Real.sqrt c • CFC.sqrt P := by
    refine CFC.sqrt_unique (a := c • P) (b := Real.sqrt c • CFC.sqrt P) ?_ hb_nn
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc.le,
      CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  have hS_det : IsUnit (CFC.sqrt P).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hP.isStrictlyPositive.isUnit_cfcSqrt P)
  let _ : Invertible (Real.sqrt c) := invertibleOfNonzero (Real.sqrt_pos.mpr hc).ne'
  rw [weightedBFGSMat_def, hsqrt, show (Real.sqrt c • CFC.sqrt P)⁻¹ =
      (Real.sqrt c)⁻¹ • (CFC.sqrt P)⁻¹ from by
    rw [Matrix.inv_smul (CFC.sqrt P) (Real.sqrt c) hS_det, invOf_eq_inv], Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← mul_inv, Real.mul_self_sqrt hc.le, ← one_div,
    weightedBFGSMat_def]

private lemma posDef_inv_smul {A : Matrix ι ι ℝ} {c : ℝ} (hA : A.PosDef) (hc : c ≠ 0) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  let _ : Invertible c := invertibleOfNonzero hc
  rw [Matrix.inv_smul A c ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), invOf_eq_inv]

private lemma traj_step {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ} {x : ℕ → EuclideanSpace ℝ ι}
    {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ} (htraj : IsArmijoWolfeBFGS f α β x B η) (t : ℕ) :
    0 < η t ∧ x (t + 1) = x t + η t • qnDir f (B t) (x t) ∧
      B (t + 1) = Optimization.bfgsUpdate (B t) (x (t + 1) - x t).ofLp
        (gradient f (x (t + 1)) - gradient f (x t)).ofLp := by
  rw [isArmijoWolfeBFGS_def, isBFGSTrajectory_def] at htraj; exact htraj.1 t

private lemma dotProduct_weightedGrad_self {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (g : EuclideanSpace ℝ ι) :
    weightedGrad P g ⬝ᵥ weightedGrad P g = g.ofLp ⬝ᵥ (P⁻¹ *ᵥ g.ofLp) := by
  let S : Matrix ι ι ℝ := CFC.sqrt P
  have hSS : S * S = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hS_det : IsUnit S.det := by
    have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
    rw [← hSS, Matrix.det_mul] at hdet; exact isUnit_of_mul_isUnit_left hdet
  have hP_inv : P⁻¹ = S⁻¹ * S⁻¹ := Matrix.inv_eq_right_inv <| by
    calc P * (S⁻¹ * S⁻¹) = S * (S * S⁻¹) * S⁻¹ := by rw [← hSS]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv S hS_det, Matrix.mul_one, Matrix.mul_nonsing_inv S hS_det]
  rw [weightedGrad_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    (isSymm_inv_cfcSqrt P).eq, Matrix.mulVec_mulVec, ← hP_inv, dotProduct_comm]

private lemma dotProduct_weightedGrad_sq_smul {P : Matrix ι ι ℝ} (hP : P.PosDef) {c : ℝ}
    (hc : 0 < c) (g : EuclideanSpace ℝ ι) :
    weightedGrad (c • P) g ⬝ᵥ weightedGrad (c • P) g =
      (1 / c) * (weightedGrad P g ⬝ᵥ weightedGrad P g) := by
  rw [dotProduct_weightedGrad_self (hP.smul hc), dotProduct_weightedGrad_self hP,
    posDef_inv_smul hP hc.ne', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, one_div]

private lemma weightedGradDiff_sq_div_le_of_averageHessianMat_le {f : EuclideanSpace ℝ ι → ℝ}
    {M : ℝ} (hf : IsStrictlyConvexStronglySelfConcordant f M) {P : Matrix ι ι ℝ}
    (hP : P.PosDef) {x x_next : EuclideanSpace ℝ ι} {c : ℝ} (hc : 0 < c)
    (hJ_le : Optimization.averageHessianMat f x x_next ≤ c • P)
    (hys : 0 < weightedGradDiff P (gradient f x_next - gradient f x) ⬝ᵥ
      weightedStep P (x_next - x)) :
    (weightedGradDiff P (gradient f x_next - gradient f x) ⬝ᵥ
        weightedGradDiff P (gradient f x_next - gradient f x)) /
      (weightedGradDiff P (gradient f x_next - gradient f x) ⬝ᵥ
        weightedStep P (x_next - x)) ≤ c := by
  set J : Matrix ι ι ℝ := Optimization.averageHessianMat f x x_next
  set s : ι → ℝ := (x_next - x).ofLp
  set y : ι → ℝ := (gradient f x_next - gradient f x).ofLp
  have hJ_pos : J.PosDef := hf.posDef_averageHessianMat x x_next
  have hJ_symm : J.IsSymm := Optimization.isSymm_averageHessianMat hf.contDiff_two x x_next
  have hJ_det : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ_pos.isUnit
  have hy_eq : y = J *ᵥ s := by
    have h := Optimization.gradient_ofLp_eq_add_averageHessianMat_mulVec hf.contDiff_two x x_next
    rw [show y = (gradient f x_next).ofLp - (gradient f x).ofLp from rfl, h, add_sub_cancel_left]
  have hinv_le : P⁻¹ ≤ c • J⁻¹ := by
    have h0 : (c • P)⁻¹ ≤ J⁻¹ := hJ_pos.inv_le_inv hJ_le
    rw [posDef_inv_smul hP hc.ne'] at h0
    have h1 := smul_le_smul_of_nonneg_left h0 hc.le
    rwa [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at h1
  have hconj := Matrix.transpose_mul_mul_le_of_le hinv_le J
  rw [hJ_symm.eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_nonsing_inv J hJ_det,
    Matrix.one_mul] at hconj
  have hquad := Matrix.dotProduct_mulVec_le_of_loewner hconj s
  have hlhs : weightedGradDiff P (gradient f x_next - gradient f x) ⬝ᵥ
      weightedGradDiff P (gradient f x_next - gradient f x) = s ⬝ᵥ ((J * P⁻¹ * J) *ᵥ s) := by
    rw [weightedGradDiff_def, ← weightedGrad_def, dotProduct_weightedGrad_self hP]
    calc y ⬝ᵥ (P⁻¹ *ᵥ y) = (P⁻¹ *ᵥ (J *ᵥ s)) ⬝ᵥ (J *ᵥ s) := by rw [hy_eq, dotProduct_comm]
      _ = ((P⁻¹ *ᵥ (J *ᵥ s)) ᵥ* J) ⬝ᵥ s := Matrix.dotProduct_mulVec _ J s
      _ = (Jᵀ *ᵥ (P⁻¹ *ᵥ (J *ᵥ s))) ⬝ᵥ s := by rw [← Matrix.mulVec_transpose]
      _ = s ⬝ᵥ ((J * P⁻¹ * J) *ᵥ s) := by
          rw [hJ_symm.eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
            dotProduct_comm]
  have hrhs : s ⬝ᵥ ((c • J) *ᵥ s) = c * (weightedGradDiff P (gradient f x_next - gradient f x) ⬝ᵥ
      weightedStep P (x_next - x)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← hy_eq, dotProduct_comm s y,
      ← dotProduct_weightedGradDiff_weightedStep hP]
  rw [← hlhs, hrhs] at hquad; exact (div_le_iff₀ hys).mpr hquad

omit [Fintype ι] [DecidableEq ι] in
private lemma scaledGap_le_of_apply_le {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    {x_star z x : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star) (hle : f z ≤ f x) :
    scaledGap f M x_star z ≤ scaledGap f M x_star x := by
  rw [scaledGap_def, scaledGap_def]
  refine mul_le_mul_of_nonneg_left (nesterovOmegaInv_mono ?_ ?_) two_pos.le
  · rw [suboptimalityGap_def]
    exact mul_nonneg (mul_nonneg (sq_nonneg M) (sub_nonneg.mpr (hx_star (mem_univ z))))
      (by norm_num)
  · simp only [suboptimalityGap_def]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hle _)
      (sq_nonneg M)) (by norm_num)

private lemma suboptimality_mul_of_div_le {f : EuclideanSpace ℝ ι → ℝ} {α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (htraj : IsArmijoWolfeBFGS f α β x B η) (hα : 0 ≤ α) (hβ1 : β < 1) (hB0 : (B 0).PosDef)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star) (t : ℕ) {r : ℝ}
    (hdiv : (f (x t) - f x_star) / (f (x 0) - f x_star) ≤ r) :
    f (x t) - f x_star ≤ r * (f (x 0) - f x_star) := by
  rcases eq_or_lt_of_le (sub_nonneg.mpr (hx_star (mem_univ (x 0)))) with h0 | hpos
  · have hxt_le := htraj.apply_le_of_le hα hβ1 hB0 (Nat.zero_le t)
    have hxt_eq : f (x t) - f x_star = 0 :=
      le_antisymm (by linarith) (sub_nonneg.mpr (hx_star (mem_univ (x t))))
    rw [hxt_eq, ← h0, mul_zero]
  · exact (div_le_iff₀ hpos).mp hdiv

private lemma linear_rate_of_step_bounds {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η)
    (hα : 0 ≤ α) (hβ1 : β < 1) (hB0 : (B 0).PosDef)
    {P : Matrix ι ι ℝ} (hP : P.PosDef) (t : ℕ) {q0 : ℝ} (hq0 : 0 ≤ q0)
    {c_step c_q : ℕ → ℝ}
    (hc_step : ∀ i ∈ Finset.range t, gradient f (x i) ≠ 0 →
      (weightedGradDiff P (gradient f (x (i + 1)) - gradient f (x i)) ⬝ᵥ
          weightedGradDiff P (gradient f (x (i + 1)) - gradient f (x i))) /
        (weightedGradDiff P (gradient f (x (i + 1)) - gradient f (x i)) ⬝ᵥ
          weightedStep P (x (i + 1) - x i)) ≤ 1 + c_step i)
    (hq_step : ∀ i ∈ Finset.range t, gradient f (x i) ≠ 0 →
      q0 * Real.exp (-c_q i) ≤ qHat f P x_star (x i))
    (hq_le1 : α * q0 * (1 - β) ≤ 1)
    (hc_nn : 0 ≤ potentialPsi (weightedBFGSMat P (B 0)) +
      ∑ i ∈ Finset.range t, (c_step i + c_q i)) :
    (f (x t) - f x_star) / (f (x 0) - f x_star) ≤
      (1 - α * q0 * (1 - β) * Real.exp (-(potentialPsi (weightedBFGSMat P (B 0)) +
        ∑ i ∈ Finset.range t, (c_step i + c_q i)) / (t : ℝ))) ^ t := by
  set ψ : ℝ := potentialPsi (weightedBFGSMat P (B 0))
  set S1 : ℝ := ∑ i ∈ Finset.range t, c_step i
  set S2 : ℝ := ∑ i ∈ Finset.range t, c_q i
  have hS12 : ∑ i ∈ Finset.range t, (c_step i + c_q i) = S1 + S2 := Finset.sum_add_distrib
  have h1β_nn : 0 ≤ 1 - β := sub_nonneg.mpr hβ1.le
  have hexp_le1 : Real.exp (-(ψ + (S1 + S2)) / (t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr <| by
    rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (hS12 ▸ hc_nn) (Nat.cast_nonneg t))
  have hbase_nn : 0 ≤ 1 - α * q0 * (1 - β) * Real.exp (-(ψ + (S1 + S2)) / (t : ℝ)) := by
    linarith [mul_le_mul_of_nonneg_left hexp_le1 (mul_nonneg (mul_nonneg hα hq0) h1β_nn)]
  rw [hS12]
  rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
  · simp only [pow_zero]; exact div_self_le_one_of_nonneg
  · by_cases hnz : ∀ i < t, gradient f (x i) ≠ 0
    · have hls := fun i (hi : i < t) ↦
        lemma_line_search_trajectory htraj hα hβ1 hB0 P hP (hnz i hi)
      have hlog_ge : -(ψ + S1) ≤ ∑ i ∈ Finset.range t,
          Real.log (cosThetaSq P (gradient f (x i)) (x (i + 1) - x i) /
            mHat f P (x i) (x (i + 1))) := by
        have hsum_ge : -S1 ≤ ∑ i ∈ Finset.range t,
            (1 - (weightedGradDiff P (gradient f (x (i + 1)) - gradient f (x i)) ⬝ᵥ
                weightedGradDiff P (gradient f (x (i + 1)) - gradient f (x i))) /
              (weightedGradDiff P (gradient f (x (i + 1)) - gradient f (x i)) ⬝ᵥ
                weightedStep P (x (i + 1) - x i))) := by
          rw [show -S1 = ∑ i ∈ Finset.range t, (-c_step i) by simp [S1, Finset.sum_neg_distrib]]
          exact Finset.sum_le_sum fun i hi ↦ by
            linarith [hc_step i hi (hnz i (Finset.mem_range.mp hi))]
        linarith [sum_log_cosThetaSq_div_mHat_ge htraj hα hβ1 hB0 P hP t hnz]
      have hprod_cm : Real.exp (-(ψ + S1)) ≤ ∏ i ∈ Finset.range t,
          cosThetaSq P (gradient f (x i)) (x (i + 1) - x i) / mHat f P (x i) (x (i + 1)) := by
        have hcm_pos : ∀ i ∈ Finset.range t, 0 < cosThetaSq P (gradient f (x i))
            (x (i + 1) - x i) / mHat f P (x i) (x (i + 1)) := fun i hi ↦ by
          have hi_lt := Finset.mem_range.mp hi
          have hst := traj_step htraj i
          have hBi := htraj.posDef_B hβ1 hB0 i
          exact div_pos (cosThetaSq_pos hP hBi hst.1 (hnz i hi_lt) hst.2.1)
            (mHat_pos hP hBi hst.1 (hnz i hi_lt) hst.2.1 <| by
              rw [← dotProduct_weightedGradDiff_weightedStep hP]; exact (hls i hi_lt).2.2.2.2.1)
        exact (Real.exp_le_exp.mpr hlog_ge).trans_eq <| by
          rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i hi ↦ Real.exp_log (hcm_pos i hi)
      have hprod_q : q0 ^ t * Real.exp (-S2) ≤ ∏ i ∈ Finset.range t, qHat f P x_star (x i) := by
        have h1 := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
          fun i hi ↦ hq_step i hi (hnz i (Finset.mem_range.mp hi))
        rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
          ← Real.exp_sum, Finset.sum_neg_distrib] at h1
      have hprod_p : α ^ t ≤ ∏ i ∈ Finset.range t, pHat f P (x i) (x (i + 1)) := by
        simpa only [Finset.prod_const, Finset.card_range] using Finset.prod_le_prod₀
          (fun _ _ ↦ hα) fun i hi ↦ (hls i (Finset.mem_range.mp hi)).2.1
      have hprod_n : (1 - β) ^ t ≤ ∏ i ∈ Finset.range t, nHat f P (x i) (x (i + 1)) := by
        simpa only [Finset.prod_const, Finset.card_range] using Finset.prod_le_prod₀
          (fun _ _ ↦ h1β_nn) fun i hi ↦ (hls i (Finset.mem_range.mp hi)).2.2.1
      let fac : ℕ → ℝ := fun i ↦
        pHat f P (x i) (x (i + 1)) * qHat f P x_star (x i) * nHat f P (x i) (x (i + 1)) *
          cosThetaSq P (gradient f (x i)) (x (i + 1) - x i) / mHat f P (x i) (x (i + 1))
      have hpq_ge : (α * q0 * (1 - β)) ^ t * Real.exp (-(ψ + (S1 + S2))) ≤
          ∏ i ∈ Finset.range t, fac i := by
        have h_p_nn := (pow_nonneg hα t).trans hprod_p
        have h_pq_nn := mul_nonneg h_p_nn
          ((mul_nonneg (pow_nonneg hq0 t) (Real.exp_nonneg _)).trans hprod_q)
        rw [show ∏ i ∈ Finset.range t, fac i =
          (∏ i ∈ Finset.range t, pHat f P (x i) (x (i + 1))) *
            (∏ i ∈ Finset.range t, qHat f P x_star (x i)) *
            (∏ i ∈ Finset.range t, nHat f P (x i) (x (i + 1))) *
            (∏ i ∈ Finset.range t, cosThetaSq P (gradient f (x i)) (x (i + 1) - x i) /
              mHat f P (x i) (x (i + 1))) from by
          simp only [fac, mul_div_assoc, Finset.prod_mul_distrib],
          show (α * q0 * (1 - β)) ^ t * Real.exp (-(ψ + (S1 + S2))) =
            α ^ t * (q0 ^ t * Real.exp (-S2)) * (1 - β) ^ t * Real.exp (-(ψ + S1)) from by
          rw [mul_pow, mul_pow, show -(ψ + (S1 + S2)) = -S2 + -(ψ + S1) from by ring,
            Real.exp_add]; ring]
        exact mul_le_mul (mul_le_mul (mul_le_mul hprod_p hprod_q (by positivity) h_p_nn)
          hprod_n (pow_nonneg h1β_nn t) h_pq_nn) hprod_cm (Real.exp_nonneg _)
          (mul_nonneg h_pq_nn ((pow_nonneg h1β_nn t).trans hprod_n))
      have hroot := Real.rpow_le_rpow (by positivity) hpq_ge (inv_nonneg.mpr (Nat.cast_nonneg t))
      rw [base_pow_rpow_exp_neg (by positivity) ht_pos] at hroot
      have hfac_mem : ∀ i ∈ Finset.range t, 0 ≤ fac i ∧ fac i ≤ 1 := fun i hi ↦ by
        have hi_lt := Finset.mem_range.mp hi
        have hne : x i ≠ x_star := fun h0 ↦
          hnz i hi_lt ((hf.gradient_eq_zero_iff_eq hx_star (x i)).mpr h0)
        have hden := sub_pos_of_isMinOn_of_ne hf.strictConvexOn hx_star hne
        have hst := traj_step htraj i
        dsimp only [fac]
        rw [pHat_mul_qHat_mul_nHat_mul_cosThetaSq_div_mHat hP (htraj.posDef_B hβ1 hB0 i) hst.1
          (hnz i hi_lt) (sub_pos.mp hden) hst.2.1
          (by rw [← dotProduct_weightedGradDiff_weightedStep hP]; exact (hls i hi_lt).2.2.2.2.1)]
        exact ⟨div_nonneg (sub_nonneg.mpr (htraj.apply_succ_le hα hβ1 hB0 i)) hden.le,
          (div_le_one hden).mpr (sub_le_sub_left (hx_star (mem_univ (x (i + 1)))) _)⟩
      have h0_prod : 0 ≤ 1 - (∏ i ∈ Finset.range t, fac i) ^ ((t : ℝ)⁻¹) := by
        linarith [Real.rpow_le_one (Finset.prod_nonneg fun i hi ↦ (hfac_mem i hi).1)
          (Finset.prod_le_one₀ (fun i hi ↦ (hfac_mem i hi).1) (fun i hi ↦ (hfac_mem i hi).2))
          (inv_nonneg.mpr (Nat.cast_nonneg t))]
      exact (suboptimality_ratio_le_geom_mean_product htraj hα hβ1 hB0 P hP
        hf.differentiable hf.convexOn hx_star ht_pos).trans
        (pow_le_pow_left₀ h0_prod (by linarith) t)
    · push Not at hnz; rcases hnz with ⟨i0, hi0, hg0⟩
      have hfx_i0 := eq_of_gradient_eq_zero_of_convex hf.differentiable hf.convexOn hx_star hg0
      have hfx_t : f (x t) = f x_star := le_antisymm
        (by linarith [htraj.apply_le_of_le hα hβ1 hB0 hi0.le]) (hx_star (mem_univ (x t)))
      rw [hfx_t, sub_self, zero_div]; exact pow_nonneg hbase_nn t

end ScalingAndHelpers

/-! ### 2. First Global Linear Convergence Rate (Theorem 3.1 and Corollary 3.1) -/

section FirstLinearRate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma barB0_posDef {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) {x_star x0 : EuclideanSpace ℝ ι}
    {B0 : Matrix ι ι ℝ} (hB0 : B0.PosDef) : (barB0 f M x_star x0 B0).PosDef := by
  have hc : 0 < 1 / (1 + scaledGap f M x_star x0) := by
    have := scaledGap_nonneg f M x_star x0; positivity
  rw [barB0_def, tildeB0_def]
  exact (posDef_weightedBFGSMat (hf.posDef_hessianMat x_star) hB0).smul hc

/-- **Theorem 3.1**:
Global affine-invariant linear convergence rate for Armijo–Wolfe BFGS under strict convexity
and strong self-concordance. -/
theorem first_linear_rate {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η)
    (hα : 0 ≤ α) (hβ : α < β) (hβ1 : β < 1) (hB0 : (B 0).PosDef) (t : ℕ) :
    (f (x t) - f x_star) / (f (x 0) - f x_star) ≤
      (1 - α * (1 - β) * Real.exp (-potentialPsi (barB0 f M x_star (x 0) (B 0)) / t) /
        (1 + scaledGap f M x_star (x 0)) ^ 2) ^ t := by
  set D0 : ℝ := scaledGap f M x_star (x 0)
  set H_star : Matrix ι ι ℝ := Optimization.hessianMat f x_star
  set P : Matrix ι ι ℝ := (1 + D0) • H_star
  have hD0_nn : 0 ≤ D0 := scaledGap_nonneg f M x_star (x 0)
  have h1D0_pos : 0 < 1 + D0 := by linarith
  have hH_star : H_star.PosDef := hf.posDef_hessianMat x_star
  have hP : P.PosDef := hH_star.smul h1D0_pos
  have hPB0 : weightedBFGSMat P (B 0) = barB0 f M x_star (x 0) (B 0) := by
    rw [show P = (1 + D0) • H_star from rfl, weightedBFGSMat_smul hH_star h1D0_pos,
      barB0_def, tildeB0_def]
  have hc_step : ∀ i ∈ Finset.range t, gradient f (x i) ≠ 0 →
      (weightedGradDiff P (gradient f (x (i + 1)) - gradient f (x i)) ⬝ᵥ
          weightedGradDiff P (gradient f (x (i + 1)) - gradient f (x i))) /
        (weightedGradDiff P (gradient f (x (i + 1)) - gradient f (x i)) ⬝ᵥ
          weightedStep P (x (i + 1) - x i)) ≤ 1 + (0 : ℝ) := fun i _ hg ↦ by
    have hDi_le := scaledGap_le_of_apply_le (M := M) hx_star
      (htraj.apply_le_of_le hα hβ1 hB0 (Nat.zero_le i))
    have hJ_le : Optimization.averageHessianMat f (x i) (x (i + 1)) ≤ (1 : ℝ) • P := by
      have h1 := (hf.averageHessianMat_step_le_scaledGap hx_star
        (htraj.apply_succ_le hα hβ1 hB0 i)).2
      rw [one_smul]; exact h1.trans (by
        rw [Matrix.le_iff, ← sub_smul]; exact hH_star.posSemidef.smul (by linarith))
    rw [add_zero]
    exact weightedGradDiff_sq_div_le_of_averageHessianMat_le hf hP one_pos hJ_le
      (lemma_line_search_trajectory htraj hα hβ1 hB0 P hP hg).2.2.2.2.1
  have hq_step : ∀ i ∈ Finset.range t, gradient f (x i) ≠ 0 →
      (1 / (1 + D0) ^ 2) * Real.exp (-(0 : ℝ)) ≤ qHat f P x_star (x i) := fun i _ hg ↦ by
    have hne : x i ≠ x_star := fun h0 ↦ hg ((hf.gradient_eq_zero_iff_eq hx_star (x i)).mpr h0)
    have hDi_le := scaledGap_le_of_apply_le (M := M) hx_star
      (htraj.apply_le_of_le hα hβ1 hB0 (Nat.zero_le i))
    have h1Di_pos : 0 < 1 + scaledGap f M x_star (x i) := by
      linarith [scaledGap_nonneg f M x_star (x i)]
    rw [neg_zero, Real.exp_zero, mul_one, qHat_def, show P = (1 + D0) • H_star from rfl,
      dotProduct_weightedGrad_sq_smul hH_star h1D0_pos, mul_div_assoc, ← tildeGrad_def,
      show 1 / (1 + D0) ^ 2 = (1 / (1 + D0)) * (1 / (1 + D0)) from by field_simp [h1D0_pos.ne']]
    exact mul_le_mul_of_nonneg_left ((one_div_le_one_div_of_le h1Di_pos (by linarith)).trans
      (hf.div_one_add_scaledGap_le_tildeGrad_sq_div hx_star hne)) (by positivity)
  have hq_le1 : α * (1 / (1 + D0) ^ 2) * (1 - β) ≤ 1 := by
    rw [show α * (1 / (1 + D0) ^ 2) * (1 - β) = α * (1 - β) / (1 + D0) ^ 2 from by ring]
    exact (div_le_one (sq_pos_of_pos h1D0_pos)).mpr (by nlinarith)
  have hrate := linear_rate_of_step_bounds hf hx_star htraj hα hβ1 hB0 hP t (by positivity)
    hc_step hq_step hq_le1 (by simpa [hPB0] using potentialPsi_nonneg (barB0_posDef hf hB0))
  simpa only [hPB0, add_zero, Finset.sum_const_zero, mul_one_div, mul_div_right_comm] using hrate

/-- Multiplicative form of Theorem 3.1. -/
theorem first_linear_rate_mul {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η)
    (hα : 0 ≤ α) (hβ : α < β) (hβ1 : β < 1) (hB0 : (B 0).PosDef) (t : ℕ) :
    f (x t) - f x_star ≤
      (1 - α * (1 - β) * Real.exp (-potentialPsi (barB0 f M x_star (x 0) (B 0)) / t) /
        (1 + scaledGap f M x_star (x 0)) ^ 2) ^ t * (f (x 0) - f x_star) :=
  suboptimality_mul_of_div_le htraj hα hβ1 hB0 hx_star t
    (first_linear_rate hf hx_star htraj hα hβ hβ1 hB0 t)

/-- **Theorem 3.1, simplified rate**: when `t ≥ Ψ(B̄₀)`, the
factor `e^(-Ψ(B̄₀)/t)` is bounded below by `1 / 3`. -/
theorem first_linear_rate_simplified {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η)
    (hα : 0 ≤ α) (hβ : α < β) (hβ1 : β < 1) (hB0 : (B 0).PosDef)
    {t : ℕ} (ht : potentialPsi (barB0 f M x_star (x 0) (B 0)) ≤ t) :
    (f (x t) - f x_star) / (f (x 0) - f x_star) ≤
      (1 - α * (1 - β) / (3 * (1 + scaledGap f M x_star (x 0)) ^ 2)) ^ t := by
  set D0 : ℝ := scaledGap f M x_star (x 0)
  have hD0 : 0 ≤ D0 := scaledGap_nonneg f M x_star (x 0)
  have ha0 : 0 ≤ α * (1 - β) / (1 + D0) ^ 2 := by
    have := sub_nonneg.mpr hβ1.le; positivity
  have hpow := pow_one_sub_mul_exp_le_div_three ha0
    ((div_le_one (sq_pos_of_pos (by linarith))).mpr (by nlinarith))
    (potentialPsi_nonneg (barB0_posDef hf hB0)) ht
  rw [div_mul_eq_mul_div, div_div, mul_comm ((1 + D0) ^ 2) 3] at hpow
  exact (first_linear_rate hf hx_star htraj hα hβ hβ1 hB0 t).trans hpow

/-- **Corollary 3.1**:
Specialization of Theorem 3.1 to scaled-identity initialization `B₀ = a • 1` (`0 < a`). -/
theorem coro_first_linear_rate {f : EuclideanSpace ℝ ι → ℝ} {M α β a : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η)
    (hα : 0 ≤ α) (hβ : α < β) (hβ1 : β < 1) (ha : 0 < a)
    (hB0 : B 0 = a • (1 : Matrix ι ι ℝ)) (t : ℕ) :
    (f (x t) - f x_star) / (f (x 0) - f x_star) ≤
      (1 - α * (1 - β) * Real.exp (-delta1Init f M x_star (x 0) a / t) /
        (1 + scaledGap f M x_star (x 0)) ^ 2) ^ t := by
  have hB0_pos : (B 0).PosDef := by rw [hB0]; exact Matrix.PosDef.one.smul ha
  have hψ : potentialPsi (barB0 f M x_star (x 0) (B 0)) = delta1Init f M x_star (x 0) a := by
    rw [hB0]; exact (potentialPsi_tildeB0_and_barB0_smul_one (hf.posDef_hessianMat x_star) a).2
  simpa only [hψ] using first_linear_rate hf hx_star htraj hα hβ hβ1 hB0_pos t

/-- **Corollary 3.1, simplified rate**: when `t ≥ Δ₁`
and `B₀ = a • 1` (`0 < a`). -/
theorem coro_first_linear_rate_simplified {f : EuclideanSpace ℝ ι → ℝ} {M α β a : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η)
    (hα : 0 ≤ α) (hβ : α < β) (hβ1 : β < 1) (ha : 0 < a)
    (hB0 : B 0 = a • (1 : Matrix ι ι ℝ))
    {t : ℕ} (ht : delta1Init f M x_star (x 0) a ≤ t) :
    (f (x t) - f x_star) / (f (x 0) - f x_star) ≤
      (1 - α * (1 - β) / (3 * (1 + scaledGap f M x_star (x 0)) ^ 2)) ^ t := by
  have hB0_pos : (B 0).PosDef := by rw [hB0]; exact Matrix.PosDef.one.smul ha
  have hψ : potentialPsi (barB0 f M x_star (x 0) (B 0)) = delta1Init f M x_star (x 0) a := by
    rw [hB0]; exact (potentialPsi_tildeB0_and_barB0_smul_one (hf.posDef_hessianMat x_star) a).2
  exact first_linear_rate_simplified hf hx_star htraj hα hβ hβ1 hB0_pos (by rwa [hψ])

end FirstLinearRate

/-! ### 3. Second Global Linear Convergence Rate (Theorem 3.2 and Corollary 3.2) -/

section SecondLinearRate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma tildeB0_posDef {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M) {x_star : EuclideanSpace ℝ ι}
    {B0 : Matrix ι ι ℝ} (hB0 : B0.PosDef) : (tildeB0 f x_star B0).PosDef := by
  rw [tildeB0_def]; exact posDef_weightedBFGSMat (hf.posDef_hessianMat x_star) hB0

/-- **Proposition**: Exponential sum-of-gaps linear convergence rate
under weight matrix `P = ∇²f(x_*)`. -/
theorem second_linear_rate_exp {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2)
    (hB0 : (B 0).PosDef) (t : ℕ) :
    (f (x t) - f x_star) / (f (x 0) - f x_star) ≤
      (1 - 2 * α * (1 - β) * Real.exp
        (-(potentialPsi (tildeB0 f x_star (B 0)) +
          3 * ∑ i ∈ Finset.range t, scaledGap f M x_star (x i)) / t)) ^ t := by
  set P : Matrix ι ι ℝ := Optimization.hessianMat f x_star
  have hP : P.PosDef := hf.posDef_hessianMat x_star
  have hPB0 : weightedBFGSMat P (B 0) = tildeB0 f x_star (B 0) :=
    (tildeB0_def f x_star (B 0)).symm
  have hc_step : ∀ i ∈ Finset.range t, gradient f (x i) ≠ 0 →
      (weightedGradDiff P (gradient f (x (i + 1)) - gradient f (x i)) ⬝ᵥ
          weightedGradDiff P (gradient f (x (i + 1)) - gradient f (x i))) /
        (weightedGradDiff P (gradient f (x (i + 1)) - gradient f (x i)) ⬝ᵥ
          weightedStep P (x (i + 1) - x i)) ≤ 1 + scaledGap f M x_star (x i) := fun i _ hg ↦
    weightedGradDiff_sq_div_le_of_averageHessianMat_le hf hP
      (by linarith [scaledGap_nonneg f M x_star (x i)])
      (hf.averageHessianMat_step_le_scaledGap hx_star (htraj.apply_succ_le hα.le hβ1 hB0 i)).2
      (lemma_line_search_trajectory htraj hα.le hβ1 hB0 P hP hg).2.2.2.2.1
  have hq_step : ∀ i ∈ Finset.range t, gradient f (x i) ≠ 0 →
      2 * Real.exp (-(2 * scaledGap f M x_star (x i))) ≤ qHat f P x_star (x i) :=
    fun i _ hg ↦ by
      have hne : x i ≠ x_star := fun h0 ↦ hg ((hf.gradient_eq_zero_iff_eq hx_star (x i)).mpr h0)
      have hDi_nn := scaledGap_nonneg f M x_star (x i)
      have hexp_sq : (1 + scaledGap f M x_star (x i)) ^ 2 ≤
          Real.exp (2 * scaledGap f M x_star (x i)) := by
        have h1 := pow_le_pow_left₀ (by linarith)
          (by linarith [Real.add_one_le_exp (scaledGap f M x_star (x i))] :
            1 + scaledGap f M x_star (x i) ≤ Real.exp (scaledGap f M x_star (x i))) 2
        rwa [← Real.exp_nat_mul, Nat.cast_ofNat] at h1
      have h2div : 2 * Real.exp (-(2 * scaledGap f M x_star (x i))) ≤
          2 / (1 + scaledGap f M x_star (x i)) ^ 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos (by linarith)) hexp_sq
      have hq_eq : qHat f P x_star (x i) =
          (tildeGrad f x_star (x i) ⬝ᵥ tildeGrad f x_star (x i)) / (f (x i) - f x_star) := by
        rw [qHat_def, tildeGrad_def]
      exact h2div.trans (hq_eq ▸ (hf.tildeGrad_sq_div_suboptimalityGap_bounds hx_star hne).1)
  have hc_nn : 0 ≤ potentialPsi (weightedBFGSMat P (B 0)) +
      ∑ i ∈ Finset.range t, (scaledGap f M x_star (x i) + 2 * scaledGap f M x_star (x i)) :=
    add_nonneg (potentialPsi_nonneg (hPB0 ▸ tildeB0_posDef hf hB0))
      (Finset.sum_nonneg fun i _ ↦ by linarith [scaledGap_nonneg f M x_star (x i)])
  have hrate := linear_rate_of_step_bounds hf hx_star htraj hα.le hβ1 hB0 hP t (by norm_num)
    hc_step hq_step (by nlinarith) hc_nn
  have hsum_eq : ∑ i ∈ Finset.range t,
      (scaledGap f M x_star (x i) + 2 * scaledGap f M x_star (x i)) =
      3 * ∑ i ∈ Finset.range t, scaledGap f M x_star (x i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  simpa only [hPB0, hsum_eq, show α * 2 * (1 - β) = 2 * α * (1 - β) from by ring] using hrate

/-- **Finite sum bound on scaled gaps**:
`∑_{i < t} D_i ≤ D_0 (Ψ(B̄_0) + 3 (1 + D_0)² / (α (1 - β)))`. -/
theorem sum_scaledGap_le {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2)
    (hB0 : (B 0).PosDef) (t : ℕ) :
    ∑ i ∈ Finset.range t, scaledGap f M x_star (x i) ≤
      scaledGap f M x_star (x 0) *
        (potentialPsi (barB0 f M x_star (x 0) (B 0)) +
          3 * (1 + scaledGap f M x_star (x 0)) ^ 2 / (α * (1 - β))) := by
  set D0 : ℝ := scaledGap f M x_star (x 0)
  set C0 : ℝ := f (x 0) - f x_star
  set ψ : ℝ := potentialPsi (barB0 f M x_star (x 0) (B 0))
  set x0 : ℝ := M ^ 2 * C0 / 4
  have hD0_eq : D0 = 2 * nesterovOmegaInv x0 := by
    rw [show D0 = scaledGap f M x_star (x 0) from rfl, scaledGap_def, suboptimalityGap_def]
  have hx0_nn : 0 ≤ x0 := mul_nonneg (mul_nonneg (sq_nonneg M)
    (sub_nonneg.mpr (hx_star (mem_univ (x 0))))) (by norm_num)
  have hψ_nn : 0 ≤ ψ := potentialPsi_nonneg (barB0_posDef hf hB0)
  have hD0_nn : 0 ≤ D0 := scaledGap_nonneg f M x_star (x 0)
  have hαβ_pos : 0 < α * (1 - β) := mul_pos hα (sub_pos.mpr hβ1)
  set ρ0 : ℝ := α * (1 - β) / (1 + D0) ^ 2
  have h1D0_ge1 : 1 ≤ 1 + D0 := by linarith
  have hρ0_pos : 0 < ρ0 := div_pos hαβ_pos (sq_pos_of_pos (by linarith))
  have hρ0_lt_half : ρ0 < 1 / 2 :=
    lt_of_le_of_lt (div_le_self hαβ_pos.le (by nlinarith)) (by nlinarith)
  have h_inv_ρ0 : 2 < ρ0⁻¹ := by rw [← one_div, lt_div_iff₀ hρ0_pos]; linarith
  rw [show 3 * (1 + D0) ^ 2 / (α * (1 - β)) = 3 * ρ0⁻¹ from by
    dsimp only [ρ0]; field_simp [hαβ_pos.ne']]
  rcases eq_or_lt_of_le hx0_nn with hx0_zero | hx0_pos
  · have hC0_zero : C0 = 0 := by
      have hM2 : 0 < M ^ 2 / 4 := div_pos (sq_pos_of_pos hf.pos) (by norm_num)
      have hx0' : (M ^ 2 / 4) * C0 = 0 := by linarith [show x0 = M ^ 2 * C0 / 4 from rfl]
      exact (mul_eq_zero.mp hx0').resolve_left hM2.ne'
    have hDi_zero : ∀ i : ℕ, scaledGap f M x_star (x i) = 0 := fun i ↦ by
      have hle := htraj.apply_le_of_le hα.le hβ1 hB0 (Nat.zero_le i)
      have hge : f x_star ≤ f (x i) := hx_star (mem_univ (x i))
      rw [scaledGap_def, suboptimalityGap_def, show f (x i) - f x_star = 0 by linarith,
        mul_zero, zero_div, nesterovOmegaInv_zero, mul_zero]
    have hD0_zero : D0 = 0 := hDi_zero 0
    simp only [hDi_zero, Finset.sum_const_zero]; rw [hD0_zero, zero_mul]
  · set K : ℕ := Nat.floor ψ + 1
    have hK_pos : 1 ≤ K := Nat.le_add_left 1 _
    have hK_le_ψ1 : (K : ℝ) ≤ ψ + 1 := by push_cast [K]; linarith [Nat.floor_le hψ_nn]
    have hDi_le_D0 : ∀ i : ℕ, scaledGap f M x_star (x i) ≤ D0 := fun i ↦
      scaledGap_le_of_apply_le hx_star (htraj.apply_le_of_le hα.le hβ1 hB0 (Nat.zero_le i))
    by_cases htK : t ≤ K
    · have hsum_le : ∑ i ∈ Finset.range t, scaledGap f M x_star (x i) ≤ (t : ℝ) * D0 :=
        (Finset.sum_le_sum fun i _ ↦ hDi_le_D0 i).trans_eq (by simp)
      exact hsum_le.trans <| (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr htK) hD0_nn).trans <|
        (mul_le_mul_of_nonneg_right hK_le_ψ1 hD0_nn).trans <|
        (mul_le_mul_of_nonneg_right (by linarith : ψ + 1 ≤ ψ + 3 * ρ0⁻¹) hD0_nn).trans_eq
          (by ring)
    · have hKt : K ≤ t := Nat.le_of_not_ge htK
      have hsplit : ∑ i ∈ Finset.range t, scaledGap f M x_star (x i) =
          (∑ i ∈ Finset.range K, scaledGap f M x_star (x i)) +
            ∑ j ∈ Finset.range (t - K), scaledGap f M x_star (x (K + j)) := by
        have heq := Finset.sum_range_add (fun i ↦ scaledGap f M x_star (x i)) K (t - K)
        rwa [Nat.add_sub_of_le hKt] at heq
      have hpart1 : ∑ i ∈ Finset.range K, scaledGap f M x_star (x i) ≤ (ψ + 1) * D0 :=
        ((Finset.sum_le_sum fun i _ ↦ hDi_le_D0 i).trans_eq (by simp)).trans
          (mul_le_mul_of_nonneg_right hK_le_ψ1 hD0_nn)
      have hD0_upper : D0 ≤ 2 * Real.sqrt (2 * x0) + 2 * x0 := by
        rw [hD0_eq]; linarith [nesterovOmegaInv_le_sqrt_add hx0_nn]
      have htail_point : ∀ j : ℕ, scaledGap f M x_star (x (K + j)) ≤
          (2 * Real.sqrt (2 * x0)) * (Real.exp (-ρ0 / 2)) ^ j +
            (2 * x0) * (Real.exp (-ρ0)) ^ j := fun j ↦ by
        set i : ℕ := K + j
        have hi_r : (0 : ℝ) < i := Nat.cast_pos.mpr (le_trans hK_pos (Nat.le_add_right K j))
        have hrate : (f (x i) - f x_star) / C0 ≤ (1 - ρ0 * Real.exp (-ψ / (i : ℝ))) ^ i := by
          simpa only [C0, ρ0, ψ, mul_div_right_comm] using
            first_linear_rate hf hx_star htraj hα.le hβ hβ1 hB0 i
        have hexp_psi_le1 : Real.exp (-ψ / (i : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr <| by
          rw [neg_div]; exact neg_nonpos.mpr (div_nonneg hψ_nn hi_r.le)
        have hbase_exp : (1 - ρ0 * Real.exp (-ψ / (i : ℝ))) ^ i ≤
            Real.exp (-((i : ℝ) * (ρ0 * Real.exp (-ψ / (i : ℝ))))) := by
          have h1 := pow_le_pow_left₀
            (by linarith [mul_le_mul_of_nonneg_left hexp_psi_le1 hρ0_pos.le])
            (by linarith [Real.add_one_le_exp (-(ρ0 * Real.exp (-ψ / (i : ℝ))))] :
              1 - ρ0 * Real.exp (-ψ / (i : ℝ)) ≤ Real.exp (-(ρ0 * Real.exp (-ψ / (i : ℝ))))) i
          rwa [← Real.exp_nat_mul, mul_neg] at h1
        have hexp_arg : -((i : ℝ) * (ρ0 * Real.exp (-ψ / (i : ℝ)))) ≤ -ρ0 * (j : ℝ) := by
          have h1 : 1 - ψ / (i : ℝ) ≤ Real.exp (-ψ / (i : ℝ)) := by
            linarith [Real.add_one_le_exp (-ψ / (i : ℝ)),
              show -ψ / (i : ℝ) = -(ψ / (i : ℝ)) from by ring]
          have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hρ0_pos.le) hi_r.le
          rw [show (i : ℝ) * (ρ0 * (1 - ψ / (i : ℝ))) = ρ0 * ((i : ℝ) - ψ) from by
            field_simp [hi_r.ne']] at h2
          have h4 : (j : ℝ) ≤ (i : ℝ) - ψ := by
            have hi_cast : (i : ℝ) = (K : ℝ) + (j : ℝ) := by simp [i]
            linarith [Nat.lt_floor_add_one ψ, show (K : ℝ) = ↑⌊ψ⌋₊ + 1 from by push_cast [K]; rfl]
          linarith [mul_le_mul_of_nonneg_left h4 hρ0_pos.le]
        have hratio_le : (f (x i) - f x_star) / C0 ≤ (Real.exp (-ρ0)) ^ j := by
          refine (hrate.trans hbase_exp).trans ((Real.exp_le_exp.mpr hexp_arg).trans_eq ?_)
          rw [show -ρ0 * (j : ℝ) = (j : ℝ) * (-ρ0) from by ring, Real.exp_nat_mul]
        have hxi_le : M ^ 2 * (f (x i) - f x_star) / 4 ≤ (Real.exp (-ρ0)) ^ j * x0 := by
          have hC0_pos : 0 < C0 := by
            have hM2 : 0 < M ^ 2 / 4 := div_pos (sq_pos_of_pos hf.pos) (by norm_num)
            nlinarith [show (M ^ 2 / 4) * C0 = x0 from by dsimp [x0]; ring]
          rw [show M ^ 2 * (f (x i) - f x_star) / 4 = ((f (x i) - f x_star) / C0) * x0 from by
            dsimp [x0]; field_simp [hC0_pos.ne']]
          exact mul_le_mul_of_nonneg_right hratio_le hx0_nn
        have hxi_nn : 0 ≤ M ^ 2 * (f (x i) - f x_star) / 4 :=
          div_nonneg (mul_nonneg (sq_nonneg M) (sub_nonneg.mpr (hx_star (mem_univ (x i)))))
            (by norm_num)
        have hDi_inv : scaledGap f M x_star (x i) ≤
            2 * (Real.sqrt (2 * ((Real.exp (-ρ0)) ^ j * x0)) + (Real.exp (-ρ0)) ^ j * x0) := by
          rw [scaledGap_def, suboptimalityGap_def]
          exact mul_le_mul_of_nonneg_left ((nesterovOmegaInv_mono hxi_nn hxi_le).trans <|
            nesterovOmegaInv_le_sqrt_add (mul_nonneg (pow_nonneg (Real.exp_nonneg (-ρ0)) j)
              hx0_nn)) two_pos.le
        have hsqrt_eq : Real.sqrt (2 * ((Real.exp (-ρ0)) ^ j * x0)) =
            (Real.exp (-ρ0 / 2)) ^ j * Real.sqrt (2 * x0) := by
          have hexp2 : Real.exp (-ρ0) = (Real.exp (-ρ0 / 2)) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          rw [hexp2, ← pow_mul, mul_comm 2 j, pow_mul,
            show 2 * (((Real.exp (-ρ0 / 2)) ^ j) ^ 2 * x0) =
              ((Real.exp (-ρ0 / 2)) ^ j) ^ 2 * (2 * x0) from by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg (Real.exp_nonneg _) j)]
        rw [hsqrt_eq] at hDi_inv; linarith
      have hpart2 : ∑ j ∈ Finset.range (t - K), scaledGap f M x_star (x (K + j)) ≤
          (2 * Real.sqrt (2 * x0)) * (1 + 2 * ρ0⁻¹) + (2 * x0) * (1 + ρ0⁻¹) := by
        have hsum := Finset.sum_le_sum (s := Finset.range (t - K)) fun j _ ↦ htail_point j
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
        have hg1 := finite_geom_sum_exp_neg_le (div_pos hρ0_pos two_pos) (t - K)
        have hg2 := finite_geom_sum_exp_neg_le hρ0_pos (t - K)
        rw [show -(ρ0 / 2) = -ρ0 / 2 from by ring, one_div_div,
          show 2 / ρ0 = 2 * ρ0⁻¹ from div_eq_mul_inv 2 ρ0] at hg1
        rw [one_div] at hg2
        linarith [mul_le_mul_of_nonneg_left hg1 (by positivity : 0 ≤ 2 * Real.sqrt (2 * x0)),
          mul_le_mul_of_nonneg_left hg2 (by positivity : 0 ≤ 2 * x0)]
      have hcomb : ∑ i ∈ Finset.range t, scaledGap f M x_star (x i) ≤
          ψ * D0 + (2 * ρ0⁻¹ + 2) * (2 * Real.sqrt (2 * x0)) + (2 * ρ0⁻¹ + 4) * x0 := by
        rw [hsplit]; linarith [hD0_upper]
      have htail_D0 : (2 * ρ0⁻¹ + 2) * (2 * Real.sqrt (2 * x0)) + (2 * ρ0⁻¹ + 4) * x0 ≤
          (3 * ρ0⁻¹) * D0 := by
        have h1 := mul_le_mul_of_nonneg_right (by linarith : 2 * ρ0⁻¹ + 2 ≤ 3 * ρ0⁻¹)
          (by positivity : 0 ≤ 2 * Real.sqrt (2 * x0))
        have h2 := mul_le_mul_of_nonneg_right
          (by linarith : 2 * ρ0⁻¹ + 4 ≤ (3 * ρ0⁻¹) * (4 / 3)) hx0_nn
        have h3 : 2 * Real.sqrt (2 * x0) + (4 / 3) * x0 ≤ D0 := by
          rw [hD0_eq]; linarith [nesterovOmegaInv_ge_sqrt_add hx0_nn]
        calc (2 * ρ0⁻¹ + 2) * (2 * Real.sqrt (2 * x0)) + (2 * ρ0⁻¹ + 4) * x0
            ≤ (3 * ρ0⁻¹) * (2 * Real.sqrt (2 * x0)) + (3 * ρ0⁻¹) * (4 / 3) * x0 := by linarith
          _ = (3 * ρ0⁻¹) * (2 * Real.sqrt (2 * x0) + (4 / 3) * x0) := by ring
          _ ≤ (3 * ρ0⁻¹) * D0 := mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith [show D0 * (ψ + 3 * ρ0⁻¹) = ψ * D0 + (3 * ρ0⁻¹) * D0 from by ring]

/-- **Theorem 3.2**:
For all `t ≥ Ψ(B̃₀) + 3 D₀ (Ψ(B̄₀) + 3(1 + D₀)² / (α (1 - β)))`, BFGS achieves the
initial-point- and `B₀`-independent linear convergence rate `(1 - 2α(1 - β) / 3)^t`. -/
theorem second_linear_rate {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2)
    (hB0 : (B 0).PosDef) {t : ℕ}
    (ht : potentialPsi (tildeB0 f x_star (B 0)) +
      3 * scaledGap f M x_star (x 0) *
        (potentialPsi (barB0 f M x_star (x 0) (B 0)) +
          3 * (1 + scaledGap f M x_star (x 0)) ^ 2 / (α * (1 - β))) ≤ t) :
    (f (x t) - f x_star) / (f (x 0) - f x_star) ≤ (1 - 2 * α * (1 - β) / 3) ^ t := by
  have hsum_le := sum_scaledGap_le hf hx_star htraj hα hβ hβ1 hα2 hB0 t
  have hc_nn : 0 ≤ potentialPsi (tildeB0 f x_star (B 0)) +
      3 * ∑ i ∈ Finset.range t, scaledGap f M x_star (x i) :=
    add_nonneg (potentialPsi_nonneg (tildeB0_posDef hf hB0))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ scaledGap_nonneg f M x_star (x i)))
  exact (second_linear_rate_exp hf hx_star htraj hα hβ hβ1 hα2 hB0 t).trans
    (pow_one_sub_mul_exp_le_div_three (by positivity) (by nlinarith) hc_nn (by linarith))

/-- Multiplicative form of Theorem 3.2. -/
theorem second_linear_rate_mul {f : EuclideanSpace ℝ ι → ℝ} {M α β : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2)
    (hB0 : (B 0).PosDef) {t : ℕ}
    (ht : potentialPsi (tildeB0 f x_star (B 0)) +
      3 * scaledGap f M x_star (x 0) *
        (potentialPsi (barB0 f M x_star (x 0) (B 0)) +
          3 * (1 + scaledGap f M x_star (x 0)) ^ 2 / (α * (1 - β))) ≤ t) :
    f (x t) - f x_star ≤ (1 - 2 * α * (1 - β) / 3) ^ t * (f (x 0) - f x_star) :=
  suboptimality_mul_of_div_le htraj hα.le hβ1 hB0 hx_star t
    (second_linear_rate hf hx_star htraj hα hβ hβ1 hα2 hB0 ht)

/-- **Corollary 3.2**:
Specialization of Theorem 3.2 to scaled-identity initialization `B₀ = a • 1` (`0 < a`). -/
theorem coro_second_linear_rate {f : EuclideanSpace ℝ ι → ℝ} {M α β a : ℝ}
    {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {η : ℕ → ℝ}
    (hf : IsStrictlyConvexStronglySelfConcordant f M)
    {x_star : EuclideanSpace ℝ ι} (hx_star : IsMinOn f Set.univ x_star)
    (htraj : IsArmijoWolfeBFGS f α β x B η)
    (hα : 0 < α) (hβ : α < β) (hβ1 : β < 1) (hα2 : α < 1 / 2)
    (ha : 0 < a) (hB0 : B 0 = a • (1 : Matrix ι ι ℝ)) {t : ℕ}
    (ht : delta2Init f x_star a +
      3 * scaledGap f M x_star (x 0) *
        (delta1Init f M x_star (x 0) a +
          3 * (1 + scaledGap f M x_star (x 0)) ^ 2 / (α * (1 - β))) ≤ t) :
    (f (x t) - f x_star) / (f (x 0) - f x_star) ≤ (1 - 2 * α * (1 - β) / 3) ^ t := by
  have hB0_pos : (B 0).PosDef := by rw [hB0]; exact Matrix.PosDef.one.smul ha
  have hψ := potentialPsi_tildeB0_and_barB0_smul_one
    (M := M) (x0 := x 0) (hf.posDef_hessianMat x_star) a
  rw [← hB0] at hψ
  exact second_linear_rate hf hx_star htraj hα hβ hβ1 hα2 hB0_pos (by rwa [hψ.1, hψ.2])

end SecondLinearRate

end Papers.arxiv_2507_00361
