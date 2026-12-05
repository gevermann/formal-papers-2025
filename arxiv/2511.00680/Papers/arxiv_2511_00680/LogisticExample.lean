module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Yuntian Jiang, Chuwen Zhang, Bo Jiang, and Yinyu Ye,
"Accelerating Trust-Region Methods: An Attempt to Balance Global and Local
Efficiency", arXiv:2511.00680, https://arxiv.org/abs/2511.00680. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2511_00680/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2511_00680.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Regularized Logistic Regression Example and Non-Vacuity Witness

Formalization of Section 5 (Numerical Experiments, regularized logistic regression) of Yuntian
Jiang, Chuwen Zhang, Bo Jiang, and Yinyu Ye, *Accelerating Trust-Region Methods: An Attempt to
Balance Global and Local Efficiency* (`main_arxiv.tex`,
`arXiv:2511.00680`), on `EuclideanSpace ℝ (Fin n)` for arbitrary sample count `N : ℕ` and dimension
`n : ℕ`, together with a concrete non-degenerate `N = 2`, `n = 2` witness satisfying all standing
assumptions of the paper jointly.

## Main declarations

- **Softplus and logistic objective**: `Papers.arxiv_2511_00680.softplus`,
  `Papers.arxiv_2511_00680.logisticRegObj`, `Papers.arxiv_2511_00680.logisticCovOp`,
  `Papers.arxiv_2511_00680.logisticLipEst`.
- **Regularity and exact derivatives**: `Papers.arxiv_2511_00680.contDiff_softplus`,
  `Papers.arxiv_2511_00680.hasDerivAt_softplus`,
  `Papers.arxiv_2511_00680.abs_sigmoid_deriv_sub_le`,
  `Papers.arxiv_2511_00680.contDiff_logisticRegObj`,
  `Papers.arxiv_2511_00680.contDiff_two_logisticRegObj`,
  `Papers.arxiv_2511_00680.hasGradientAt_logisticRegObj`,
  `Papers.arxiv_2511_00680.gradient_logisticRegObj`,
  `Papers.arxiv_2511_00680.hasFDerivAt_gradient_logisticRegObj`,
  `Papers.arxiv_2511_00680.gradHessian_logisticRegObj`,
  `Papers.arxiv_2511_00680.gradHessian_logisticRegObj_of_pm_one`.
- **Verification of standing assumptions**:
  `Papers.arxiv_2511_00680.hessian_lower_logisticRegObj`,
  `Papers.arxiv_2511_00680.convexOn_logisticRegObj`,
  `Papers.arxiv_2511_00680.hasBoundedHessian_logisticRegObj`,
  `Papers.arxiv_2511_00680.hasLipschitzHessian_logisticRegObj`,
  `Papers.arxiv_2511_00680.exists_isSolvable_logisticRegObj`,
  `Papers.arxiv_2511_00680.trPlusPair_logisticRegObj_isTRPlusKKT`.
- **Concrete `N = 2`, `n = 2` intended-domain witness**: `Papers.arxiv_2511_00680.sampleA`,
  `Papers.arxiv_2511_00680.sampleB`, `Papers.arxiv_2511_00680.sampleGamma`,
  `Papers.arxiv_2511_00680.logisticJointAssumptions_witness`,
  `Papers.arxiv_2511_00680.logisticTRPlus_witness`,
  `Papers.arxiv_2511_00680.logistic_variantOne_complexity_and_local_witness`,
  `Papers.arxiv_2511_00680.logistic_variantTwo_complexity_witness`.

## Source correspondence

- `main_arxiv.tex` (`\label{sec.experiments}`, `arXiv:2511.00680`):
  - `\label{eq.logistic regression}`: `logisticRegObj`, `sampleA`, `sampleB`, `sampleGamma`.
  - Lipschitz Hessian estimate `M̂`: `logisticCovOp`, `logisticLipEst`,
    `hasLipschitzHessian_logisticRegObj`.
  - Joint verification of `\label{assm.lipschitz}`, and headline complexity/local guarantees:
    `convexOn_logisticRegObj`, `hasBoundedHessian_logisticRegObj`,
    `hasLipschitzHessian_logisticRegObj`, `exists_isSolvable_logisticRegObj`,
    `logisticJointAssumptions_witness`, `logistic_variantOne_complexity_and_local_witness`,
    `logistic_variantTwo_complexity_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Optimization
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2511_00680

/-! ### Section 1: Softplus, Regularized Logistic Objective, and Data Covariance -/

section Definitions

/-- The scalar softplus function `t ↦ Real.log (1 + Real.exp t)`. -/
noncomputable def softplus (t : ℝ) : ℝ :=
  Real.log (1 + Real.exp t)

lemma softplus_def (t : ℝ) : softplus t = Real.log (1 + Real.exp t) := rfl

@[simp, grind =]
lemma softplus_zero : softplus 0 = Real.log 2 := by
  rw [softplus_def, Real.exp_zero]
  norm_num

/-- `softplus t` is strictly positive for all `t : ℝ`. -/
lemma softplus_pos (t : ℝ) : 0 < softplus t := by
  rw [softplus_def]
  exact Real.log_pos (by linarith [Real.exp_pos t])

/-- `softplus t` is nonnegative for all `t : ℝ`. -/
lemma softplus_nonneg (t : ℝ) : 0 ≤ softplus t :=
  (softplus_pos t).le

/-- `softplus` is smooth (`ContDiff ℝ ω`). -/
theorem contDiff_softplus : ContDiff ℝ ω softplus := by
  have hfun : softplus = fun t ↦ Real.log (1 + Real.exp t) := funext softplus_def
  rw [hfun]
  exact (contDiff_const.add Real.contDiff_exp).log fun t ↦ (by positivity : 1 + Real.exp t ≠ 0)

/-- `softplus` is `C^2` on `ℝ`. -/
theorem contDiff_two_softplus : ContDiff ℝ 2 softplus :=
  contDiff_softplus.of_le le_top

/-- First derivative of `softplus`: `d/dt softplus t = Real.sigmoid t`. -/
theorem hasDerivAt_softplus (t : ℝ) : HasDerivAt softplus (Real.sigmoid t) t := by
  have hfun : softplus = fun x ↦ Real.log (1 + Real.exp x) := funext softplus_def
  rw [hfun]
  exact Real.hasDerivAt_log_one_add_exp t

/-- Closed-form derivative `deriv softplus = Real.sigmoid`. -/
theorem deriv_softplus : deriv softplus = Real.sigmoid :=
  funext fun t ↦ (hasDerivAt_softplus t).deriv

/-- Second derivative of `softplus`:
`d/dt (deriv softplus) t = Real.sigmoid t * (1 - Real.sigmoid t)`. -/
theorem hasDerivAt_deriv_softplus (t : ℝ) :
    HasDerivAt (deriv softplus) (Real.sigmoid t * (1 - Real.sigmoid t)) t := by
  rw [deriv_softplus]
  exact Real.hasDerivAt_sigmoid t

private lemma sigmoid_deriv_nonneg (t : ℝ) : 0 ≤ Real.sigmoid t * (1 - Real.sigmoid t) :=
  mul_nonneg (Real.sigmoid_nonneg t) (sub_nonneg.mpr (Real.sigmoid_le_one t))

private lemma sigmoid_deriv_le_quarter (t : ℝ) : Real.sigmoid t * (1 - Real.sigmoid t) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (Real.sigmoid t - 1 / 2)]

/-- Global `(1 / 4)`-Lipschitz bound for the sigmoid derivative
`t ↦ Real.sigmoid t * (1 - Real.sigmoid t)`. -/
theorem abs_sigmoid_deriv_sub_le (s t : ℝ) :
    |Real.sigmoid s * (1 - Real.sigmoid s) - Real.sigmoid t * (1 - Real.sigmoid t)| ≤
      (1 / 4 : ℝ) * |s - t| := by
  let φ : ℝ → ℝ := fun u ↦ Real.sigmoid u * (1 - Real.sigmoid u)
  have hderiv : ∀ u : ℝ,
      HasDerivAt φ (Real.sigmoid u * (1 - Real.sigmoid u) * (1 - 2 * Real.sigmoid u)) u :=
    fun u ↦ by
      have hs := Real.hasDerivAt_sigmoid u
      have h1s : HasDerivAt (fun x ↦ (1 : ℝ) - Real.sigmoid x)
          (-(Real.sigmoid u * (1 - Real.sigmoid u))) u :=
        hs.const_sub 1
      convert hs.mul h1s using 1
      ring
  have hbound : ∀ u : ℝ, ‖deriv φ u‖ ≤ (1 / 4 : ℝ) := fun u ↦ by
    rw [(hderiv u).deriv, Real.norm_eq_abs, abs_mul]
    have h1 : |Real.sigmoid u * (1 - Real.sigmoid u)| ≤ 1 / 4 := by
      rw [abs_of_nonneg (sigmoid_deriv_nonneg u)]
      exact sigmoid_deriv_le_quarter u
    have h2 : |1 - 2 * Real.sigmoid u| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [Real.sigmoid_nonneg u, Real.sigmoid_le_one u]
    calc
      |Real.sigmoid u * (1 - Real.sigmoid u)| * |1 - 2 * Real.sigmoid u|
          ≤ (1 / 4 : ℝ) * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 1 / 4 := mul_one _
  simpa only [φ, Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ ↦ (hderiv u).differentiableAt)
      (fun u _ ↦ hbound u) convex_univ (Set.mem_univ t) (Set.mem_univ s)

/-- Regularized logistic regression objective
`((1 : ℝ) / N) * ∑ i, Real.log (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ)) + (γ / 2) * ‖x‖ ^ 2`. -/
noncomputable def logisticRegObj {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((1 : ℝ) / N) * ∑ i : Fin N, Real.log (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ)) + (γ / 2) * ‖x‖ ^ 2

lemma logisticRegObj_def {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    logisticRegObj a b γ x =
      ((1 : ℝ) / N) * ∑ i : Fin N, Real.log (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ)) +
        (γ / 2) * ‖x‖ ^ 2 :=
  rfl

/-- Reformulation of `logisticRegObj` in terms of `softplus`. -/
lemma logisticRegObj_eq_sum_softplus {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    logisticRegObj a b γ x =
      ((1 : ℝ) / N) * ∑ i : Fin N, softplus (-b i * ⟪a i, x⟫_ℝ) + (γ / 2) * ‖x‖ ^ 2 :=
  rfl

@[simp, grind =]
lemma logisticRegObj_zero {N n : ℕ} [NeZero N] (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (γ : ℝ) :
    logisticRegObj a b γ 0 = Real.log 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [logisticRegObj_def]
  simp only [inner_zero_right, mul_zero, Real.exp_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num
  field_simp [hN]

/-- Lower bound `(γ / 2) * ‖x‖ ^ 2 ≤ logisticRegObj a b γ x` unconditionally. -/
lemma half_mul_norm_sq_le_logisticRegObj {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (γ / 2) * ‖x‖ ^ 2 ≤ logisticRegObj a b γ x := by
  rw [logisticRegObj_eq_sum_softplus]
  have hsum : 0 ≤ ((1 : ℝ) / N) * ∑ i : Fin N, softplus (-b i * ⟪a i, x⟫_ℝ) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ softplus_nonneg _)
  linarith

/-- Nonnegativity of `logisticRegObj a b γ x` when `0 ≤ γ`. -/
lemma logisticRegObj_nonneg {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ logisticRegObj a b γ x :=
  (mul_nonneg (div_nonneg hγ (by norm_num)) (sq_nonneg _)).trans
    (half_mul_norm_sq_le_logisticRegObj a b γ x)

/-- Empirical data covariance operator `((1 : ℝ) / N) • ∑ i, a_i a_iᵀ` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def logisticCovOp {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((1 : ℝ) / N) • ∑ i : Fin N, (innerSL ℝ (a i)).smulRight (a i)

lemma logisticCovOp_def {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n)) :
    logisticCovOp a = ((1 : ℝ) / N) • ∑ i : Fin N, (innerSL ℝ (a i)).smulRight (a i) :=
  rfl

@[simp, grind =]
lemma logisticCovOp_apply {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) :
    logisticCovOp a u = ((1 : ℝ) / N) • ∑ i : Fin N, ⟪a i, u⟫_ℝ • a i := by
  rw [logisticCovOp_def]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

/-- Quadratic form of the empirical covariance operator:
`⟪u, logisticCovOp a u⟫_ℝ = ((1 : ℝ) / N) * ∑ i, ⟪a i, u⟫_ℝ ^ 2`. -/
lemma inner_logisticCovOp_apply_self {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) :
    ⟪u, logisticCovOp a u⟫_ℝ = ((1 : ℝ) / N) * ∑ i : Fin N, ⟪a i, u⟫_ℝ ^ 2 := by
  rw [logisticCovOp_apply, inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, real_inner_comm u (a i), sq]

/-- `logisticCovOp a` is symmetric on `EuclideanSpace ℝ (Fin n)`. -/
theorem isSymmetric_logisticCovOp {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n)) :
    (logisticCovOp a : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric := by
  intro u v
  change ⟪logisticCovOp a u, v⟫_ℝ = ⟪u, logisticCovOp a v⟫_ℝ
  simp only [logisticCovOp_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum,
    conj_trivial]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (a i) u, real_inner_comm u (a i), mul_comm]

/-- `logisticCovOp a` is positive semidefinite on `EuclideanSpace ℝ (Fin n)`. -/
theorem isPositive_logisticCovOp {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n)) :
    (logisticCovOp a : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsPositive := by
  refine ⟨isSymmetric_logisticCovOp a, fun u ↦ ?_⟩
  change 0 ≤ ⟪logisticCovOp a u, u⟫_ℝ
  rw [real_inner_comm, inner_logisticCovOp_apply_self]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

private lemma inner_op_self_le_opNorm_mul_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : E →L[ℝ] E) (u : E) :
    ⟪u, T u⟫_ℝ ≤ ‖T‖ * ‖u‖ ^ 2 := by
  calc
    ⟪u, T u⟫_ℝ ≤ ‖u‖ * ‖T u‖ := (abs_le.mp (abs_real_inner_le_norm u (T u))).2
    _ ≤ ‖u‖ * (‖T‖ * ‖u‖) := by gcongr; exact T.le_opNorm u
    _ = ‖T‖ * ‖u‖ ^ 2 := by ring

/-- Strict positivity of `‖logisticCovOp a‖` when `N ≠ 0` and some data vector `a i₀ ≠ 0`. -/
theorem opNorm_logisticCovOp_pos {N n : ℕ} [NeZero N] {a : Fin N → EuclideanSpace ℝ (Fin n)}
    (ha : ∃ i₀, a i₀ ≠ 0) : 0 < ‖logisticCovOp a‖ := by
  obtain ⟨i₀, hi₀⟩ := ha
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsq_pos : 0 < ‖a i₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi₀)
  have hquad_pos : 0 < ⟪a i₀, logisticCovOp a (a i₀)⟫_ℝ := by
    rw [inner_logisticCovOp_apply_self]
    have hterm : ⟪a i₀, a i₀⟫_ℝ ^ 2 ≤ ∑ i : Fin N, ⟪a i, a i₀⟫_ℝ ^ 2 :=
      Finset.single_le_sum (f := fun i ↦ ⟪a i, a i₀⟫_ℝ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
    have hself : 0 < ⟪a i₀, a i₀⟫_ℝ ^ 2 := by
      rw [real_inner_self_eq_norm_sq]
      positivity
    exact mul_pos (div_pos one_pos hN) (lt_of_lt_of_le hself hterm)
  have hupper := inner_op_self_le_opNorm_mul_sq (logisticCovOp a) (a i₀)
  nlinarith

/-- Paper Lipschitz Hessian estimate
`M̂ = ‖logisticCovOp a‖ * max_{i ∈ [N]} ‖a i‖` for `N ≠ 0`. -/
noncomputable def logisticLipEst {N n : ℕ} [NeZero N] (a : Fin N → EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  ‖logisticCovOp a‖ * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖a i‖)

lemma logisticLipEst_def {N n : ℕ} [NeZero N] (a : Fin N → EuclideanSpace ℝ (Fin n)) :
    logisticLipEst a = ‖logisticCovOp a‖ * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖a i‖) :=
  rfl

/-- Nonnegativity of `logisticLipEst a`. -/
lemma logisticLipEst_nonneg {N n : ℕ} [NeZero N] (a : Fin N → EuclideanSpace ℝ (Fin n)) :
    0 ≤ logisticLipEst a := by
  rw [logisticLipEst_def]
  have hmax : 0 ≤ Finset.univ.sup' (Finset.univ_nonempty (α := Fin N)) (fun i ↦ ‖a i‖) := by
    have i0 : Fin N := ⟨0, NeZero.pos N⟩
    exact (norm_nonneg (a i0)).trans (Finset.le_sup' (fun i ↦ ‖a i‖) (Finset.mem_univ i0))
  exact mul_nonneg (norm_nonneg _) hmax

/-- Strict positivity of `logisticLipEst a` when `N ≠ 0` and some data vector `a i₀ ≠ 0`. -/
theorem logisticLipEst_pos {N n : ℕ} [NeZero N] {a : Fin N → EuclideanSpace ℝ (Fin n)}
    (ha : ∃ i₀, a i₀ ≠ 0) : 0 < logisticLipEst a := by
  obtain ⟨i₀, hi₀⟩ := ha
  have hcov : 0 < ‖logisticCovOp a‖ := opNorm_logisticCovOp_pos ⟨i₀, hi₀⟩
  have hmax : 0 < Finset.univ.sup' (Finset.univ_nonempty (α := Fin N)) (fun i ↦ ‖a i‖) :=
    lt_of_lt_of_le (norm_pos_iff.mpr hi₀) (Finset.le_sup' (fun i ↦ ‖a i‖) (Finset.mem_univ i₀))
  rw [logisticLipEst_def]
  exact mul_pos hcov hmax

end Definitions

/-! ### Section 2: Smoothness, Exact Gradient, and Exact Hessian -/

section Derivatives

private lemma contDiff_inner_const_left {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ω (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪v, x⟫_ℝ) :=
  (innerSL ℝ v).contDiff

/-- `logisticRegObj a b γ` is smooth (`ContDiff ℝ ω`) on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_logisticRegObj {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (γ : ℝ) : ContDiff ℝ ω (logisticRegObj a b γ) := by
  have hfun : logisticRegObj a b γ =
      fun x ↦ ((1 : ℝ) / N) * ∑ i : Fin N, softplus (-b i * ⟪a i, x⟫_ℝ) + (γ / 2) * ‖x‖ ^ 2 :=
    funext (logisticRegObj_eq_sum_softplus a b γ)
  rw [hfun]
  have hsum : ContDiff ℝ ω (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin N, softplus (-b i * ⟪a i, x⟫_ℝ)) :=
    ContDiff.sum fun i _ ↦
      contDiff_softplus.comp (contDiff_const.mul (contDiff_inner_const_left (a i)))
  exact (contDiff_const.mul hsum).add (contDiff_const.mul (contDiff_norm_sq ℝ))

/-- `logisticRegObj a b γ` is `C^2` on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_two_logisticRegObj {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (γ : ℝ) : ContDiff ℝ 2 (logisticRegObj a b γ) :=
  (contDiff_logisticRegObj a b γ).of_le le_top

private lemma hasGradientAt_inner_const_left {n : ℕ} (v x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪v, y⟫_ℝ) v x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (innerSL ℝ v).hasFDerivAt

private lemma hasGradientAt_fun_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {f' : ι → E} {x : E}
    (h : ∀ i ∈ s, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf := HasFDerivAt.fun_sum fun i hi ↦ (hasGradientAt_iff_hasFDerivAt.mp (h i hi))
  simpa only [map_sum] using hf

private lemma hasGradientAt_const_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {f' x : E} (c : ℝ) (h : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at h ⊢
  simpa only [map_smul] using h.const_mul c

private lemma hasGradientAt_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E} (hf : HasGradientAt f f' x)
    (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  simpa only [map_add] using hf.fun_add hg

/-- Exact Fréchet gradient of `logisticRegObj a b γ` at `x`. -/
theorem hasGradientAt_logisticRegObj {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (logisticRegObj a b γ)
      (((1 : ℝ) / N) • ∑ i : Fin N, (-b i * Real.sigmoid (-b i * ⟪a i, x⟫_ℝ)) • a i + γ • x)
      x := by
  have hterm : ∀ i : Fin N, HasGradientAt (fun y ↦ softplus (-b i * ⟪a i, y⟫_ℝ))
      ((-b i * Real.sigmoid (-b i * ⟪a i, x⟫_ℝ)) • a i) x := fun i ↦ by
    have hlin : HasGradientAt (fun y ↦ -b i * ⟪a i, y⟫_ℝ) ((-b i) • a i) x :=
      hasGradientAt_const_mul (-b i) (hasGradientAt_inner_const_left (a i) x)
    have hcomp := (hasDerivAt_softplus (-b i * ⟪a i, x⟫_ℝ)).comp_hasGradientAt
      (g := fun y ↦ -b i * ⟪a i, y⟫_ℝ) hlin
    simpa only [Function.comp_def, smul_smul, mul_comm (Real.sigmoid _) (-b i)] using hcomp
  have hdata : HasGradientAt (fun y ↦ ((1 : ℝ) / N) * ∑ i : Fin N, softplus (-b i * ⟪a i, y⟫_ℝ))
      (((1 : ℝ) / N) • ∑ i : Fin N, (-b i * Real.sigmoid (-b i * ⟪a i, x⟫_ℝ)) • a i) x :=
    hasGradientAt_const_mul ((1 : ℝ) / N) (hasGradientAt_fun_sum Finset.univ fun i _ ↦ hterm i)
  have hquad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (γ / 2) * ‖y‖ ^ 2) (γ • x) x := by
    have h0 := TauCeti.hasGradientAt_mul_norm_sq_add γ 0 x
    rwa [show (fun y : EuclideanSpace ℝ (Fin n) ↦ γ / 2 * ‖y‖ ^ 2 + 0) =
        fun y ↦ (γ / 2) * ‖y‖ ^ 2 from funext fun y ↦ add_zero _] at h0
  have hfun : logisticRegObj a b γ =
      fun y ↦ ((1 : ℝ) / N) * ∑ i : Fin N, softplus (-b i * ⟪a i, y⟫_ℝ) + (γ / 2) * ‖y‖ ^ 2 :=
    funext (logisticRegObj_eq_sum_softplus a b γ)
  rw [hfun]
  exact hasGradientAt_add hdata hquad

/-- Closed-form gradient formula for `logisticRegObj a b γ`. -/
theorem gradient_logisticRegObj {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (logisticRegObj a b γ) x =
      ((1 : ℝ) / N) • ∑ i : Fin N, (-b i * Real.sigmoid (-b i * ⟪a i, x⟫_ℝ)) • a i + γ • x :=
  (hasGradientAt_logisticRegObj a b γ x).gradient

/-- Fréchet derivative of `∇ (logisticRegObj a b γ)` at `x`. -/
theorem hasFDerivAt_gradient_logisticRegObj {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (∇ (logisticRegObj a b γ))
      (((1 : ℝ) / N) • ∑ i : Fin N,
        (b i ^ 2 * (Real.sigmoid (-b i * ⟪a i, x⟫_ℝ) *
          (1 - Real.sigmoid (-b i * ⟪a i, x⟫_ℝ)))) • ((innerSL ℝ (a i)).smulRight (a i)) +
        γ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x := by
  have hgrad_fun : ∇ (logisticRegObj a b γ) = fun y ↦
      ((1 : ℝ) / N) • ∑ i : Fin N, (-b i * Real.sigmoid (-b i * ⟪a i, y⟫_ℝ)) • a i + γ • y :=
    funext (gradient_logisticRegObj a b γ)
  rw [hgrad_fun]
  have hterm : ∀ i : Fin N,
      HasFDerivAt (fun y ↦ (-b i * Real.sigmoid (-b i * ⟪a i, y⟫_ℝ)) • a i)
        ((b i ^ 2 * (Real.sigmoid (-b i * ⟪a i, x⟫_ℝ) *
          (1 - Real.sigmoid (-b i * ⟪a i, x⟫_ℝ)))) • ((innerSL ℝ (a i)).smulRight (a i))) x :=
    fun i ↦ by
      have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ -b i * ⟪a i, y⟫_ℝ)
          ((-b i) • innerSL ℝ (a i)) x :=
        (innerSL ℝ (a i)).hasFDerivAt.const_mul (-b i)
      have hsig : HasFDerivAt (fun y ↦ -b i * Real.sigmoid (-b i * ⟪a i, y⟫_ℝ))
          ((-b i) • ((Real.sigmoid (-b i * ⟪a i, x⟫_ℝ) *
            (1 - Real.sigmoid (-b i * ⟪a i, x⟫_ℝ))) • ((-b i) • innerSL ℝ (a i)))) x :=
        ((Real.hasDerivAt_sigmoid (-b i * ⟪a i, x⟫_ℝ)).comp_hasFDerivAt x hlin).const_mul (-b i)
      have hsmul : (-b i) • ((Real.sigmoid (-b i * ⟪a i, x⟫_ℝ) *
            (1 - Real.sigmoid (-b i * ⟪a i, x⟫_ℝ))) • ((-b i) • innerSL ℝ (a i))) =
          (b i ^ 2 * (Real.sigmoid (-b i * ⟪a i, x⟫_ℝ) *
            (1 - Real.sigmoid (-b i * ⟪a i, x⟫_ℝ)))) • innerSL ℝ (a i) := by
        ext v
        simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
        ring
      rw [hsmul] at hsig
      refine (hsig.smul_const (a i)).congr_fderiv ?_
      ext v
      simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        smul_eq_mul, PiLp.smul_apply]
      ring
  have hsum : HasFDerivAt (fun y ↦ ((1 : ℝ) / N) •
      ∑ i : Fin N, (-b i * Real.sigmoid (-b i * ⟪a i, y⟫_ℝ)) • a i)
      (((1 : ℝ) / N) • ∑ i : Fin N,
        (b i ^ 2 * (Real.sigmoid (-b i * ⟪a i, x⟫_ℝ) *
          (1 - Real.sigmoid (-b i * ⟪a i, x⟫_ℝ)))) • ((innerSL ℝ (a i)).smulRight (a i))) x :=
    (HasFDerivAt.fun_sum fun i _ ↦ hterm i).const_smul ((1 : ℝ) / N)
  have hquad : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ γ • y)
      (γ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).const_smul γ
  exact hsum.add hquad

/-- Exact closed-form Hessian `gradHessian (logisticRegObj a b γ) x` for general `b`. -/
theorem gradHessian_logisticRegObj {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradHessian (logisticRegObj a b γ) x =
      ((1 : ℝ) / N) • ∑ i : Fin N,
        (b i ^ 2 * (Real.sigmoid (-b i * ⟪a i, x⟫_ℝ) *
          (1 - Real.sigmoid (-b i * ⟪a i, x⟫_ℝ)))) • ((innerSL ℝ (a i)).smulRight (a i)) +
        γ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
  Optimization.gradHessian_eq_of_hasFDerivAt (hasFDerivAt_gradient_logisticRegObj a b γ x)

/-- Simplified Hessian formula when `b i ∈ {-1, 1}` for every `i`, so `(b i) ^ 2 = 1`. -/
theorem gradHessian_logisticRegObj_of_pm_one {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    {b : Fin N → ℝ} (hb : ∀ i, b i = 1 ∨ b i = -1) (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradHessian (logisticRegObj a b γ) x =
      ((1 : ℝ) / N) • ∑ i : Fin N,
        (Real.sigmoid (-b i * ⟪a i, x⟫_ℝ) *
          (1 - Real.sigmoid (-b i * ⟪a i, x⟫_ℝ))) • ((innerSL ℝ (a i)).smulRight (a i)) +
        γ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  rw [gradHessian_logisticRegObj]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hb i with h | h <;> simp [h]

end Derivatives

/-! ### Section 3: Verification of All Standing Paper Assumptions -/

section AssumptionsVerification

private lemma opNorm_le_of_isSymmetric_of_abs_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ u : E, |⟪u, T u⟫_ℝ| ≤ C * ‖u‖ ^ 2) :
    ‖T‖ ≤ C := by
  have hT' : T.IsSymmetric := hT
  rw [T.norm_eq_iSup_rayleighQuotient hT']
  refine ciSup_le fun u ↦ ?_
  by_cases hu : u = 0
  · subst u
    simpa only [ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero] using hC
  · have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu)
    rw [ContinuousLinearMap.rayleighQuotient, abs_div, abs_sq,
      ContinuousLinearMap.reApplyInnerSelf_apply, div_le_iff₀ hpos, real_inner_comm]
    exact hbound u

/-- Uniform Hessian lower bound `γ * ‖v‖ ^ 2 ≤ ⟪v, gradHessian (logisticRegObj a b γ) x v⟫_ℝ`. -/
theorem hessian_lower_logisticRegObj {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (γ : ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    γ * ‖v‖ ^ 2 ≤ ⟪v, gradHessian (logisticRegObj a b γ) x v⟫_ℝ := by
  rw [gradHessian_logisticRegObj]
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, ContinuousLinearMap.id_apply, inner_add_right, inner_smul_right,
    inner_sum, real_inner_self_eq_norm_sq]
  have hrew : ∑ i : Fin N,
      (b i ^ 2 * (Real.sigmoid (-b i * ⟪a i, x⟫_ℝ) *
        (1 - Real.sigmoid (-b i * ⟪a i, x⟫_ℝ)))) * (⟪a i, v⟫_ℝ * ⟪v, a i⟫_ℝ) =
      ∑ i : Fin N,
        (b i ^ 2 * (Real.sigmoid (-b i * ⟪a i, x⟫_ℝ) *
          (1 - Real.sigmoid (-b i * ⟪a i, x⟫_ℝ)))) * ⟪a i, v⟫_ℝ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm v (a i), ← sq]
  have hdata : 0 ≤ ((1 : ℝ) / N) * ∑ i : Fin N,
      (b i ^ 2 * (Real.sigmoid (-b i * ⟪a i, x⟫_ℝ) *
        (1 - Real.sigmoid (-b i * ⟪a i, x⟫_ℝ)))) * ⟪a i, v⟫_ℝ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (sigmoid_deriv_nonneg _)) (sq_nonneg _))
  rw [hrew]
  linarith

/-- Global convexity of `logisticRegObj a b γ` on `Set.univ` whenever `0 ≤ γ`. -/
theorem convexOn_logisticRegObj {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ConvexOn ℝ Set.univ (logisticRegObj a b γ) := by
  refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
    (H := gradHessian (logisticRegObj a b γ))
    (fun x _ ↦ (hasGradientAt_logisticRegObj a b γ x).differentiableAt)
    (fun x _ ↦ ?_) (fun x _ v ↦ ?_)
  · rw [gradHessian_logisticRegObj a b γ x]
    exact hasFDerivAt_gradient_logisticRegObj a b γ x
  · rw [real_inner_comm]
    exact (mul_nonneg hγ (sq_nonneg ‖v‖)).trans (hessian_lower_logisticRegObj a b γ x v)

/-- Bounded Hessian assumption `HasBoundedHessian` for `logisticRegObj a b γ` with bound
`(1 / 4) * ‖logisticCovOp a‖ + γ` when `0 < γ` and `b i ∈ {-1, 1}`. -/
theorem hasBoundedHessian_logisticRegObj {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    {b : Fin N → ℝ} (hb : ∀ i, b i = 1 ∨ b i = -1) {γ : ℝ} (hγ : 0 < γ) :
    HasBoundedHessian (logisticRegObj a b γ) ((1 / 4 : ℝ) * ‖logisticCovOp a‖ + γ) := by
  refine (hasBoundedHessian_iff _ _).mpr ⟨by positivity, fun x ↦ ?_⟩
  have hsym : (gradHessian (logisticRegObj a b γ) x :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric :=
    Optimization.isSymmetric_gradHessian (contDiff_two_logisticRegObj a b γ).contDiffAt le_rfl
  refine opNorm_le_of_isSymmetric_of_abs_inner_le hsym (by positivity) fun u ↦ ?_
  have hlow : 0 ≤ ⟪u, gradHessian (logisticRegObj a b γ) x u⟫_ℝ :=
    (mul_nonneg hγ.le (sq_nonneg ‖u‖)).trans (hessian_lower_logisticRegObj a b γ x u)
  rw [abs_of_nonneg hlow, gradHessian_logisticRegObj_of_pm_one a hb γ x]
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, ContinuousLinearMap.id_apply, inner_add_right, inner_smul_right,
    inner_sum, real_inner_self_eq_norm_sq]
  have hsum_le :
      ((1 : ℝ) / N) * ∑ i : Fin N,
          (Real.sigmoid (-b i * ⟪a i, x⟫_ℝ) * (1 - Real.sigmoid (-b i * ⟪a i, x⟫_ℝ))) *
            (⟪a i, u⟫_ℝ * ⟪u, a i⟫_ℝ) ≤
        (1 / 4 : ℝ) * ⟪u, logisticCovOp a u⟫_ℝ := by
    rw [inner_logisticCovOp_apply_self, mul_left_comm (1 / 4 : ℝ) ((1 : ℝ) / N)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [real_inner_comm u (a i), ← sq]
    exact mul_le_mul_of_nonneg_right (sigmoid_deriv_le_quarter _) (sq_nonneg _)
  have hcov := inner_op_self_le_opNorm_mul_sq (logisticCovOp a) u
  nlinarith

/-- Lipschitz Hessian assumption `HasLipschitzHessian` for `logisticRegObj a b γ` with the
paper's estimate `logisticLipEst a` when `N ≠ 0`, `b i ∈ {-1, 1}`, and some `a i₀ ≠ 0`. -/
theorem hasLipschitzHessian_logisticRegObj {N n : ℕ} [NeZero N]
    (a : Fin N → EuclideanSpace ℝ (Fin n)) {b : Fin N → ℝ} (hb : ∀ i, b i = 1 ∨ b i = -1)
    (γ : ℝ) (ha : ∃ i₀, a i₀ ≠ 0) :
    HasLipschitzHessian (logisticRegObj a b γ) (logisticLipEst a) := by
  refine (hasLipschitzHessian_iff _ _).mpr
    ⟨logisticLipEst_pos ha, contDiff_two_logisticRegObj a b γ, fun x y ↦ ?_⟩
  have hsym_x : (gradHessian (logisticRegObj a b γ) x :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric :=
    Optimization.isSymmetric_gradHessian (contDiff_two_logisticRegObj a b γ).contDiffAt le_rfl
  have hsym_y : (gradHessian (logisticRegObj a b γ) y :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric :=
    Optimization.isSymmetric_gradHessian (contDiff_two_logisticRegObj a b γ).contDiffAt le_rfl
  have hsym_diff : ((gradHessian (logisticRegObj a b γ) x -
      gradHessian (logisticRegObj a b γ) y :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric := by
    intro u v
    change ⟪gradHessian (logisticRegObj a b γ) x u - gradHessian (logisticRegObj a b γ) y u,
        v⟫_ℝ =
      ⟪u, gradHessian (logisticRegObj a b γ) x v - gradHessian (logisticRegObj a b γ) y v⟫_ℝ
    rw [inner_sub_left, inner_sub_right]
    exact congrArg₂ (· - ·) (hsym_x u v) (hsym_y u v)
  refine opNorm_le_of_isSymmetric_of_abs_inner_le hsym_diff
    (mul_nonneg (logisticLipEst_nonneg a) (norm_nonneg (x - y))) fun u ↦ ?_
  rw [sub_apply, inner_sub_right,
    gradHessian_logisticRegObj_of_pm_one a hb γ x,
    gradHessian_logisticRegObj_of_pm_one a hb γ y]
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, ContinuousLinearMap.id_apply, inner_add_right, inner_smul_right,
    inner_sum, real_inner_self_eq_norm_sq]
  let φ : ℝ → ℝ := fun t ↦ Real.sigmoid t * (1 - Real.sigmoid t)
  have hdiff_eq :
      (((1 : ℝ) / N) * ∑ i : Fin N, φ (-b i * ⟪a i, x⟫_ℝ) * (⟪a i, u⟫_ℝ * ⟪u, a i⟫_ℝ) +
          γ * ‖u‖ ^ 2) -
        (((1 : ℝ) / N) * ∑ i : Fin N, φ (-b i * ⟪a i, y⟫_ℝ) * (⟪a i, u⟫_ℝ * ⟪u, a i⟫_ℝ) +
          γ * ‖u‖ ^ 2) =
      ((1 : ℝ) / N) * ∑ i : Fin N,
        (φ (-b i * ⟪a i, x⟫_ℝ) - φ (-b i * ⟪a i, y⟫_ℝ)) * ⟪a i, u⟫_ℝ ^ 2 := by
    have h1 : ∀ z : EuclideanSpace ℝ (Fin n),
        ∑ i : Fin N, φ (-b i * ⟪a i, z⟫_ℝ) * (⟪a i, u⟫_ℝ * ⟪u, a i⟫_ℝ) =
          ∑ i : Fin N, φ (-b i * ⟪a i, z⟫_ℝ) * ⟪a i, u⟫_ℝ ^ 2 := fun z ↦
      Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm u (a i), ← sq]
    rw [h1 x, h1 y, add_sub_add_right_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [show
      ((1 : ℝ) / N) * ∑ i : Fin N,
          (Real.sigmoid (-b i * ⟪a i, x⟫_ℝ) * (1 - Real.sigmoid (-b i * ⟪a i, x⟫_ℝ))) *
            (⟪a i, u⟫_ℝ * ⟪u, a i⟫_ℝ) + γ * ‖u‖ ^ 2 -
        (((1 : ℝ) / N) * ∑ i : Fin N,
          (Real.sigmoid (-b i * ⟪a i, y⟫_ℝ) * (1 - Real.sigmoid (-b i * ⟪a i, y⟫_ℝ))) *
            (⟪a i, u⟫_ℝ * ⟪u, a i⟫_ℝ) + γ * ‖u‖ ^ 2) =
      ((1 : ℝ) / N) * ∑ i : Fin N,
        (φ (-b i * ⟪a i, x⟫_ℝ) - φ (-b i * ⟪a i, y⟫_ℝ)) * ⟪a i, u⟫_ℝ ^ 2 from hdiff_eq]
  let maxNorm : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖a i‖)
  have hterm : ∀ i : Fin N,
      |(φ (-b i * ⟪a i, x⟫_ℝ) - φ (-b i * ⟪a i, y⟫_ℝ)) * ⟪a i, u⟫_ℝ ^ 2| ≤
        (maxNorm * ‖x - y‖) * ⟪a i, u⟫_ℝ ^ 2 := fun i ↦ by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (⟪a i, u⟫_ℝ))]
    have hφ : |φ (-b i * ⟪a i, x⟫_ℝ) - φ (-b i * ⟪a i, y⟫_ℝ)| ≤
        |-b i * ⟪a i, x⟫_ℝ - (-b i * ⟪a i, y⟫_ℝ)| := by
      have hq := abs_sigmoid_deriv_sub_le (-b i * ⟪a i, x⟫_ℝ) (-b i * ⟪a i, y⟫_ℝ)
      linarith [abs_nonneg (-b i * ⟪a i, x⟫_ℝ - (-b i * ⟪a i, y⟫_ℝ))]
    have harg : |-b i * ⟪a i, x⟫_ℝ - (-b i * ⟪a i, y⟫_ℝ)| ≤ maxNorm * ‖x - y‖ := by
      have hb_abs : |b i| = 1 := by rcases hb i with h | h <;> simp [h]
      rw [show -b i * ⟪a i, x⟫_ℝ - (-b i * ⟪a i, y⟫_ℝ) = -b i * ⟪a i, x - y⟫_ℝ by
          rw [inner_sub_right]; ring,
        abs_mul, abs_neg, hb_abs, one_mul]
      calc
        |⟪a i, x - y⟫_ℝ| ≤ ‖a i‖ * ‖x - y‖ := abs_real_inner_le_norm (a i) (x - y)
        _ ≤ maxNorm * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right (Finset.le_sup' (fun j ↦ ‖a j‖) (Finset.mem_univ i))
              (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right (hφ.trans harg) (sq_nonneg _)
  calc
    |((1 : ℝ) / N) * ∑ i : Fin N,
        (φ (-b i * ⟪a i, x⟫_ℝ) - φ (-b i * ⟪a i, y⟫_ℝ)) * ⟪a i, u⟫_ℝ ^ 2|
        = ((1 : ℝ) / N) * |∑ i : Fin N,
            (φ (-b i * ⟪a i, x⟫_ℝ) - φ (-b i * ⟪a i, y⟫_ℝ)) * ⟪a i, u⟫_ℝ ^ 2| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ ((1 : ℝ) / N) * ∑ i : Fin N,
          |(φ (-b i * ⟪a i, x⟫_ℝ) - φ (-b i * ⟪a i, y⟫_ℝ)) * ⟪a i, u⟫_ℝ ^ 2| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ ((1 : ℝ) / N) * ∑ i : Fin N, (maxNorm * ‖x - y‖) * ⟪a i, u⟫_ℝ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
    _ = (maxNorm * ‖x - y‖) * ⟪u, logisticCovOp a u⟫_ℝ := by
        rw [inner_logisticCovOp_apply_self, ← Finset.mul_sum]; ring
    _ ≤ (maxNorm * ‖x - y‖) * (‖logisticCovOp a‖ * ‖u‖ ^ 2) := by
        have hmax_nn : 0 ≤ maxNorm := by
          have i0 : Fin N := ⟨0, NeZero.pos N⟩
          exact (norm_nonneg (a i0)).trans (Finset.le_sup' (fun j ↦ ‖a j‖) (Finset.mem_univ i0))
        exact mul_le_mul_of_nonneg_left (inner_op_self_le_opNorm_mul_sq (logisticCovOp a) u)
          (mul_nonneg hmax_nn (norm_nonneg _))
    _ = (logisticLipEst a * ‖x - y‖) * ‖u‖ ^ 2 := by
        rw [logisticLipEst_def]; dsimp only [maxNorm]; ring

/-- Existence and uniqueness of the global minimizer `xStar` of `logisticRegObj a b γ` when
`0 < γ`, together with `∇ f xStar = 0` and uniform Hessian positivity `γ I ⪯ ∇² f(xStar)`. -/
theorem exists_isSolvable_logisticRegObj {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ xStar, IsSolvable (logisticRegObj a b γ) xStar ∧
      (∀ x, IsSolvable (logisticRegObj a b γ) x → x = xStar) ∧
      ∇ (logisticRegObj a b γ) xStar = 0 ∧
      ∀ v, γ * ‖v‖ ^ 2 ≤ ⟪v, gradHessian (logisticRegObj a b γ) xStar v⟫_ℝ := by
  let f := logisticRegObj a b γ
  let R : ℝ := Real.sqrt (2 * (f 0 + 1) / γ) + 1
  have hf0_nn : 0 ≤ f 0 := logisticRegObj_nonneg a b hγ.le 0
  have hR_pos : 0 < R := by positivity
  have hR_sq : f 0 < (γ / 2) * R ^ 2 := by
    have harg : 0 < 2 * (f 0 + 1) / γ := by positivity
    have hlt : Real.sqrt (2 * (f 0 + 1) / γ) < R := by linarith
    have hsq : 2 * (f 0 + 1) / γ < R ^ 2 := by
      have hs := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * (f 0 + 1) / γ)]) hlt
      rwa [Real.sq_sqrt harg.le] at hs
    have hmul : 2 * (f 0 + 1) < γ * R ^ 2 := by
      linarith [(div_lt_iff₀ hγ).mp hsq]
    linarith
  have hK_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  have hK_comp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    isCompact_closedBall 0 R
  obtain ⟨xStar, hxStarK, hxStar_min⟩ := hK_comp.exists_isMinOn hK_ne
    (contDiff_logisticRegObj a b γ).continuous.continuousOn
  have hxStar_solv : IsSolvable f xStar := by
    rw [isSolvable_iff]
    intro x _
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
    · exact hxStar_min hx
    · have hgt : R < ‖x‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        exact hx
      have hsq : R ^ 2 < ‖x‖ ^ 2 := sq_lt_sq' (by linarith) hgt
      have hfx : f 0 < f x := by
        have h1 : (γ / 2) * R ^ 2 < (γ / 2) * ‖x‖ ^ 2 := by nlinarith
        exact hR_sq.trans (h1.trans_le (half_mul_norm_sq_le_logisticRegObj a b γ x))
      exact (hxStar_min (Metric.mem_closedBall_self hR_pos.le)).trans hfx.le
  have huniq : ∀ x, IsSolvable f x → x = xStar := fun x hx_solv ↦ by
    have hfx_eq : f x = f xStar := le_antisymm (hx_solv.le xStar) (hxStar_solv.le x)
    let g := logisticRegObj a b 0
    have hg_conv : ConvexOn ℝ Set.univ g := convexOn_logisticRegObj a b le_rfl
    let m : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • xStar
    have hgm : g m ≤ (1 / 2 : ℝ) * g x + (1 / 2 : ℝ) * g xStar := by
      simpa only [smul_eq_mul] using
        hg_conv.2 (Set.mem_univ x) (Set.mem_univ xStar) (by norm_num) (by norm_num) (by norm_num)
    have hnorm_id : ‖m‖ ^ 2 + (1 / 4 : ℝ) * ‖x - xStar‖ ^ 2 =
        (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖xStar‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      dsimp only [m]
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, conj_trivial, real_inner_comm x xStar]
      ring
    have hf_eq_g : ∀ y, f y = g y + (γ / 2) * ‖y‖ ^ 2 := fun y ↦ by
      dsimp only [f, g]
      rw [logisticRegObj_def, logisticRegObj_def]
      ring
    have hfm : f m + (γ / 8 : ℝ) * ‖x - xStar‖ ^ 2 ≤
        (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f xStar := by
      rw [hf_eq_g m, hf_eq_g x, hf_eq_g xStar]
      nlinarith
    have hm_le : f xStar ≤ f m := hxStar_solv.le m
    have hsq0 : ‖x - xStar‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))
  exact ⟨xStar, hxStar_solv, huniq, hxStar_solv.grad_eq_zero (contDiff_two_logisticRegObj a b γ),
    hessian_lower_logisticRegObj a b γ xStar⟩

/-- Positivity of `gradHessian (logisticRegObj a b γ) x` as a linear operator whenever `0 ≤ γ`. -/
theorem isPositive_gradHessian_logisticRegObj {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (x : EuclideanSpace ℝ (Fin n)) :
    (gradHessian (logisticRegObj a b γ) x :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsPositive :=
  Optimization.isPositive_gradHessian_of_convexOn (convexOn_logisticRegObj a b hγ)
    (contDiff_two_logisticRegObj a b γ) x

/-- Canonical `(TR_+)` primal-dual step `trPlusPair` satisfies `IsTRPlusKKT` for
`logisticRegObj a b γ` whenever `0 ≤ γ`, `0 ≤ σ`, and `0 < r` (or `r = 0 ∧ ∇ f x = 0`). -/
theorem trPlusPair_logisticRegObj_isTRPlusKKT {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) {γ σ r : ℝ} (hγ : 0 ≤ γ) (x : EuclideanSpace ℝ (Fin n)) (hσ : 0 ≤ σ)
    (hr : 0 < r ∨ (r = 0 ∧ ∇ (logisticRegObj a b γ) x = 0)) :
    IsTRPlusKKT (logisticRegObj a b γ) x σ r
      (trPlusPair (logisticRegObj a b γ) x σ r).1
      (trPlusPair (logisticRegObj a b γ) x σ r).2 :=
  trPlusPair_isTRPlusKKT (convexOn_logisticRegObj a b hγ)
    (contDiff_two_logisticRegObj a b γ) x hσ hr

end AssumptionsVerification

/-! ### Section 4: Concrete `N = 2`, `n = 2` Intended-Domain Witness -/

section ConcreteWitness

/-- Sample covariate vectors `a₀ = (1, 0)` and `a₁ = (0, 2)` in `EuclideanSpace ℝ (Fin 2)`. -/
def sampleA : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 2]]

lemma sampleA_def :
    sampleA = ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 2]] := rfl

@[simp, grind =]
lemma sampleA_zero : sampleA 0 = WithLp.toLp 2 ![1, 0] := rfl

@[simp, grind =]
lemma sampleA_one : sampleA 1 = WithLp.toLp 2 ![0, 2] := rfl

/-- Sample binary labels `b = (1, -1)` in `{-1, 1}`. -/
def sampleB : Fin 2 → ℝ := ![1, -1]

lemma sampleB_def : sampleB = ![1, -1] := rfl

@[simp, grind =]
lemma sampleB_zero : sampleB 0 = 1 := rfl

@[simp, grind =]
lemma sampleB_one : sampleB 1 = -1 := rfl

/-- Section 5 regularization parameter `γ = 10⁻⁴ = 1 / 10000`. -/
noncomputable def sampleGamma : ℝ := 1 / 10000

lemma sampleGamma_def : sampleGamma = 1 / 10000 := rfl

private lemma sampleA_zero_ne_zero : sampleA 0 ≠ 0 := fun h ↦ by
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp [sampleA_zero] at hc

private lemma sampleB_pm_one : ∀ i : Fin 2, sampleB i = 1 ∨ sampleB i = -1 := by
  intro i
  fin_cases i
  · exact Or.inl sampleB_zero
  · exact Or.inr sampleB_one

private lemma sample_grad_zero_ne_zero :
    ∇ (logisticRegObj sampleA sampleB sampleGamma) 0 ≠ 0 := by
  intro h
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  rw [gradient_logisticRegObj] at hc
  simp only [inner_zero_right, mul_zero, Real.sigmoid_zero, smul_zero, add_zero,
    Fin.sum_univ_two, sampleB_zero, sampleB_one, sampleA_zero, sampleA_one, PiLp.smul_apply,
    PiLp.add_apply, smul_eq_mul, Matrix.cons_val_zero, PiLp.zero_apply] at hc
  norm_num at hc

/-- Joint non-vacuity and intended-domain witness for Section 5's regularized logistic regression
problem with `N = 2`, `n = 2`, `a = sampleA`, `b = sampleB`, and `γ = 1 / 10000`: verifies
positivity of `(M̂, κH, ν)`, global convexity, `HasLipschitzHessian`, `HasBoundedHessian`,
existence and uniqueness of a non-degenerate minimizer `xStar` with `∇ f xStar = 0` and
`ν I ⪯ ∇² f(xStar)`, and non-stationarity `∇ f 0 ≠ 0` at the origin. -/
theorem logisticJointAssumptions_witness :
    let f := logisticRegObj sampleA sampleB sampleGamma
    let M := logisticLipEst sampleA
    let κH := (1 / 4 : ℝ) * ‖logisticCovOp sampleA‖ + sampleGamma
    let ν := sampleGamma
    0 < M ∧ 0 < κH ∧ 0 < ν ∧ ConvexOn ℝ Set.univ f ∧ HasLipschitzHessian f M ∧
      HasBoundedHessian f κH ∧
      (∃ xStar, IsSolvable f xStar ∧ (∀ x, IsSolvable f x → x = xStar) ∧ ∇ f xStar = 0 ∧
        ∀ v, ν * ‖v‖ ^ 2 ≤ ⟪v, gradHessian f xStar v⟫_ℝ) ∧
      ∇ f 0 ≠ 0 := by
  intro f M κH ν
  have hγ : 0 < sampleGamma := by rw [sampleGamma_def]; norm_num
  have hM : 0 < M := logisticLipEst_pos ⟨0, sampleA_zero_ne_zero⟩
  have hκH : 0 < κH := by positivity
  refine ⟨hM, hκH, hγ, convexOn_logisticRegObj sampleA sampleB hγ.le,
    hasLipschitzHessian_logisticRegObj sampleA sampleB_pm_one sampleGamma ⟨0, sampleA_zero_ne_zero⟩,
    hasBoundedHessian_logisticRegObj sampleA sampleB_pm_one hγ,
    exists_isSolvable_logisticRegObj sampleA sampleB hγ,
    sample_grad_zero_ne_zero⟩

/-- Non-trivial `(TR_+)` primal-dual step witness at the origin `x₀ = 0` for the concrete
regularized logistic regression instance (`σ = 1`, `r = 1`). -/
theorem logisticTRPlus_witness :
    let f := logisticRegObj sampleA sampleB sampleGamma
    let pair := trPlusPair f 0 1 1
    IsTRPlusKKT f 0 1 1 pair.1 pair.2 ∧
      IsMinOn (trPlusObj f 0 1) (Metric.closedBall 0 1) pair.1 ∧
      pair.1 ≠ 0 := by
  intro f pair
  have hγ : 0 ≤ sampleGamma := by rw [sampleGamma_def]; norm_num
  have hKKT := trPlusPair_logisticRegObj_isTRPlusKKT sampleA sampleB hγ 0 zero_le_one
    (Or.inl one_pos)
  have hmin := trPlusPair_isMinOn (convexOn_logisticRegObj sampleA sampleB hγ)
    (contDiff_two_logisticRegObj sampleA sampleB sampleGamma) 0 zero_le_one zero_le_one
  have hne : pair.1 ≠ 0 := fun h0 ↦ by
    have hstat := hKKT.stationarity
    change (gradHessian f 0 + (1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
      pair.2 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) pair.1 = -∇ f 0 at hstat
    dsimp only [f] at hstat
    rw [h0, map_zero, zero_eq_neg] at hstat
    exact sample_grad_zero_ne_zero hstat
  exact ⟨hKKT, hmin, hne⟩

end ConcreteWitness

end Papers.arxiv_2511_00680
