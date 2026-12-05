module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Jaenada, Juan Manuel Millán, Leandro
   Pardo, "Robust Estimation in Step-Stress Experiments under Exponential Lifetime
   Distributions", arXiv:2506.04445 (v1), https://arxiv.org/abs/2506.04445v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Papers.arxiv_2506_04445.AsymptoticTools
public import Papers.arxiv_2506_04445.MixedExpectation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# SSALT Parametric Score Bridge, DPD Estimating Equations, and Master MDPDE CLTs

Formalizes the parametric score vector `ssaltScoreVec`, the integral DPD estimating score
`ssaltDPDScoreVec`, the integral information and variability matrices `ssaltInfoMatrixInt` and
`ssaltVarMatrixInt`, their exact differentiation and covariance identities under
`ssaltMixedMeasure`, uniform $C^1$ regularity on compact sets, and the joint and marginal master
MDPDE asymptotic normality theorems (using standard Lean axioms).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set WithLp
open Metric (closedBall mem_closedBall mem_closedBall_self mem_ball)
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2506_04445

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev D2 := StrongDual ℝ E2
private abbrev L2 := E2 →L[ℝ] E2
private noncomputable abbrev μM (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :=
  ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂

/-! ### 1. Parametric Score Vector and Log-Density Partial Derivatives -/

private noncomputable def eVec (x : ℝ) : E2 := !₂[1, x]
private noncomputable def sLin (x : ℝ) : D2 := innerSL ℝ (eVec x)
private noncomputable def rank1 (v : E2) : L2 := (innerSL ℝ v).smulRight v

private lemma sLin_apply (x : ℝ) (θ : E2) : sLin x θ = θ 0 + θ 1 * x := by
  simp [sLin, eVec, PiLp.inner_apply, Fin.sum_univ_two]

private lemma norm_rank1_le (v : E2) : ‖rank1 v‖ ≤ ‖v‖ ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun w ↦ by
    rw [rank1, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul,
      Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v w) (norm_nonneg _)).trans_eq
      (by ring)

private lemma norm_rank1_sub_le (v₁ v₂ : E2) :
    ‖rank1 v₁ - rank1 v₂‖ ≤ (‖v₁‖ + ‖v₂‖) * ‖v₁ - v₂‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
    rw [show (rank1 v₁ - rank1 v₂) w = ⟪v₁ - v₂, w⟫ • v₁ + ⟪v₂, w⟫ • (v₁ - v₂) by
      simp [rank1, inner_sub_left, sub_smul, smul_sub]]
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (add_le_add (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _))).trans_eq (by ring)

private lemma continuous_rank1 : Continuous rank1 :=
  (ContinuousLinearMap.smulRightL ℝ E2 E2).continuous₂.comp
    ((innerSL ℝ).continuous.prodMk continuous_id)

private noncomputable def nlA (τ₁ t : ℝ) : ℝ := if t ≤ 0 then 0 else if t < τ₁ then 1 else 0
private noncomputable def nlB (τ₁ τ₂ t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t < τ₁ then 0 else if t < τ₂ then 1 else 0
private noncomputable def nlC1 (τ₁ t : ℝ) : ℝ := if t ≤ 0 then 0 else if t < τ₁ then t else τ₁
private noncomputable def nlC2 (τ₁ τ₂ t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t < τ₁ then 0 else if t < τ₂ then t - τ₁ else τ₂ - τ₁

private lemma measurable_nl (τ₁ τ₂ : ℝ) : Measurable (nlA τ₁) ∧ Measurable (nlB τ₁ τ₂) ∧
    Measurable (nlC1 τ₁) ∧ Measurable (nlC2 τ₁ τ₂) :=
  let ic := measurableSet_Iic; let io {a : ℝ} := measurableSet_Iio (a := a)
  let mc {c : ℝ} : Measurable (fun _ : ℝ ↦ c) := measurable_const
  ⟨.ite ic mc (.ite io mc mc), .ite ic mc (.ite io mc (.ite io mc mc)), .ite ic mc
    (.ite io measurable_id mc), .ite ic mc (.ite io mc (.ite io (measurable_id.sub_const _) mc))⟩

private lemma nl_bounds (τ₁ τ₂ t : ℝ) : |nlA τ₁ t| ≤ 1 ∧ |nlB τ₁ τ₂ t| ≤ 1 ∧
    |nlC1 τ₁ t| ≤ max |τ₁| |τ₂ - τ₁| ∧ |nlC2 τ₁ τ₂ t| ≤ max |τ₁| |τ₂ - τ₁| := by
  refine ⟨by dsimp [nlA]; split_ifs <;> norm_num, by dsimp [nlB]; split_ifs <;> norm_num,
    le_max_of_le_left ?_, le_max_of_le_right ?_⟩
  · dsimp [nlC1]; split_ifs with h0 h1
    · exact abs_zero.le.trans (abs_nonneg _)
    · exact abs_le.mpr ⟨by linarith [abs_nonneg τ₁], (le_abs_self _).trans' h1.le⟩
    · exact le_rfl
  · dsimp [nlC2]; split_ifs with h0 h1 h2
    · exact abs_zero.le.trans (abs_nonneg _)
    · exact abs_zero.le.trans (abs_nonneg _)
    · exact abs_le.mpr ⟨by linarith [abs_nonneg (τ₂ - τ₁)], (le_abs_self _).trans' (by linarith)⟩
    · exact le_rfl

private noncomputable def linExpLog (a b c₁ c₂ x₁ x₂ : ℝ) (θ : E2) : ℝ :=
  a * sLin x₁ θ + b * sLin x₂ θ + c₁ * exp (-sLin x₁ θ) + c₂ * exp (-sLin x₂ θ)
private noncomputable def linExpU (a b c₁ c₂ x₁ x₂ : ℝ) (θ : E2) : E2 :=
  (c₁ * exp (-sLin x₁ θ) - a) • eVec x₁ + (c₂ * exp (-sLin x₂ θ) - b) • eVec x₂
private noncomputable def linExpDU (c₁ c₂ x₁ x₂ : ℝ) (θ : E2) : L2 :=
  (-c₁ * exp (-sLin x₁ θ)) • rank1 (eVec x₁) + (-c₂ * exp (-sLin x₂ θ)) • rank1 (eVec x₂)
private noncomputable def linExpUDeriv (p a b c₁ c₂ x₁ x₂ : ℝ) (θ : E2) : L2 :=
  (p * exp (-p * linExpLog a b c₁ c₂ x₁ x₂ θ)) • rank1 (linExpU a b c₁ c₂ x₁ x₂ θ) +
    exp (-p * linExpLog a b c₁ c₂ x₁ x₂ θ) • linExpDU c₁ c₂ x₁ x₂ θ

private lemma hasFDerivAt_linExpLog (a b c₁ c₂ x₁ x₂ : ℝ) (θ : E2) :
    HasFDerivAt (linExpLog a b c₁ c₂ x₁ x₂) (-innerSL ℝ (linExpU a b c₁ c₂ x₁ x₂ θ)) θ := by
  have he₁ := (Real.hasDerivAt_exp (-sLin x₁ θ)).comp_hasFDerivAt θ (sLin x₁).hasFDerivAt.neg
  have he₂ := (Real.hasDerivAt_exp (-sLin x₂ θ)).comp_hasFDerivAt θ (sLin x₂).hasFDerivAt.neg
  refine (((((sLin x₁).hasFDerivAt.const_mul a).add ((sLin x₂).hasFDerivAt.const_mul b)).add
    (he₁.const_mul c₁)).add (he₂.const_mul c₂)).congr_fderiv ?_
  ext v; simp [linExpU, sLin]; ring

private lemma hasFDerivAt_linExpU (a b c₁ c₂ x₁ x₂ : ℝ) (θ : E2) :
    HasFDerivAt (linExpU a b c₁ c₂ x₁ x₂) (linExpDU c₁ c₂ x₁ x₂ θ) θ := by
  have he₁ := ((Real.hasDerivAt_exp (-sLin x₁ θ)).comp_hasFDerivAt θ
    (sLin x₁).hasFDerivAt.neg).const_mul c₁ |>.sub_const a
  have he₂ := ((Real.hasDerivAt_exp (-sLin x₂ θ)).comp_hasFDerivAt θ
    (sLin x₂).hasFDerivAt.neg).const_mul c₂ |>.sub_const b
  refine ((he₁.smul_const (eVec x₁)).add (he₂.smul_const (eVec x₂))).congr_fderiv ?_
  ext v; simp [linExpDU, rank1, sLin, smul_smul]

private lemma hasFDerivAt_exp_neg_mul_linExpLog (p a b c₁ c₂ x₁ x₂ : ℝ) (θ : E2) :
    HasFDerivAt (fun φ : E2 ↦ exp (-p * linExpLog a b c₁ c₂ x₁ x₂ φ))
      (innerSL ℝ ((p * exp (-p * linExpLog a b c₁ c₂ x₁ x₂ θ)) • linExpU a b c₁ c₂ x₁ x₂ θ)) θ := by
  have h := (Real.hasDerivAt_exp (-p * linExpLog a b c₁ c₂ x₁ x₂ θ)).comp_hasFDerivAt θ
    ((hasFDerivAt_linExpLog a b c₁ c₂ x₁ x₂ θ).const_mul (-p))
  exact h.congr_fderiv (by ext v; simp; ring)

private lemma hasFDerivAt_exp_smul_linExpU (p a b c₁ c₂ x₁ x₂ : ℝ) (θ : E2) :
    HasFDerivAt (fun φ : E2 ↦ exp (-p * linExpLog a b c₁ c₂ x₁ x₂ φ) • linExpU a b c₁ c₂ x₁ x₂ φ)
      (linExpUDeriv p a b c₁ c₂ x₁ x₂ θ) θ :=
  ((hasFDerivAt_exp_neg_mul_linExpLog p a b c₁ c₂ x₁ x₂ θ).smul
    (hasFDerivAt_linExpU a b c₁ c₂ x₁ x₂ θ)).congr_fderiv
    (by ext v; simp [linExpUDeriv, rank1, smul_smul, add_comm])

/-- Parametric score vector $\mathbf{u}(t; \theta) = \nabla_\theta \log w_\theta(t)$ for the
exponential cumulative-exposure Type-I censored step-stress model. -/
noncomputable def ssaltScoreVec (x₁ x₂ τ₁ τ₂ t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  linExpU (nlA τ₁ t) (nlB τ₁ τ₂ t) (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t) x₁ x₂ θ

private lemma ssaltScoreVec_def (x₁ x₂ τ₁ τ₂ t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ =
      (nlC1 τ₁ t * exp (-(θ 0 + θ 1 * x₁)) - nlA τ₁ t) • !₂[1, x₁] +
        (nlC2 τ₁ τ₂ t * exp (-(θ 0 + θ 1 * x₂)) - nlB τ₁ τ₂ t) • !₂[1, x₂] := by
  unfold ssaltScoreVec linExpU eVec; rw [sLin_apply, sLin_apply]

@[simp]
theorem ssaltScoreVec_of_nonpos {x₁ x₂ τ₁ τ₂ t : ℝ} (ht : t ≤ 0) (θ : EuclideanSpace ℝ (Fin 2)) :
    ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ = 0 := by
  simp [ssaltScoreVec_def, nlA, nlB, nlC1, nlC2, ht]

theorem ssaltScoreVec_of_mem_Ioo {x₁ x₂ τ₁ τ₂ t : ℝ} (ht0 : 0 < t) (ht1 : t < τ₁)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ =
      !₂[t / ssaltScale (θ 0) (θ 1) x₁ - 1, x₁ * (t / ssaltScale (θ 0) (θ 1) x₁ - 1)] := by
  ext i; rw [ssaltScoreVec_def]
  simp only [nlA, nlB, nlC1, nlC2, not_le.mpr ht0, ht1, ite_false, ite_true, zero_mul, sub_zero,
    zero_smul, add_zero, ssaltScale_def, div_eq_mul_inv, ← exp_neg]
  fin_cases i <;> simp [mul_comm]

theorem ssaltScoreVec_of_mem_Ico {x₁ x₂ τ₁ τ₂ t : ℝ} (ht0 : 0 < t) (ht1 : τ₁ ≤ t) (ht2 : t < τ₂)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ =
      !₂[(-1 - τ₁ / ssaltScale (θ 0) (θ 1) x₂ + τ₁ / ssaltScale (θ 0) (θ 1) x₁) +
          t / ssaltScale (θ 0) (θ 1) x₂,
        (-x₂ - (τ₁ / ssaltScale (θ 0) (θ 1) x₂) * x₂ + (τ₁ / ssaltScale (θ 0) (θ 1) x₁) * x₁) +
          (x₂ / ssaltScale (θ 0) (θ 1) x₂) * t] := by
  ext i; rw [ssaltScoreVec_def]
  simp only [nlA, nlB, nlC1, nlC2, not_le.mpr ht0, not_lt.mpr ht1, ht2, ite_false, ite_true,
    sub_zero, ssaltScale_def, div_eq_mul_inv, ← exp_neg]
  fin_cases i <;> (simp; ring)

theorem ssaltScoreVec_of_ge_tau2 {x₁ x₂ τ₁ τ₂ t : ℝ} (ht0 : 0 < t) (ht1 : τ₁ ≤ t) (ht2 : τ₂ ≤ t)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ =
      !₂[(τ₂ + ceShift (ssaltScale (θ 0) (θ 1) x₁) (ssaltScale (θ 0) (θ 1) x₂) τ₁) /
          ssaltScale (θ 0) (θ 1) x₂,
        (τ₂ / ssaltScale (θ 0) (θ 1) x₂) * x₂ + (τ₁ / ssaltScale (θ 0) (θ 1) x₁) * x₁ -
          (τ₁ / ssaltScale (θ 0) (θ 1) x₂) * x₂] := by
  ext i; rw [ssaltScoreVec_def,
    tau2_add_ceShift_div_eq (ssaltScale_ne_zero _ _ _) (ssaltScale_ne_zero _ _ _)]
  simp only [nlA, nlB, nlC1, nlC2, not_le.mpr ht0, not_lt.mpr ht1, not_lt.mpr ht2, ite_false,
    sub_zero, ssaltScale_def, div_eq_mul_inv, ← exp_neg]
  fin_cases i <;> (simp; ring)

theorem measurable_ssaltScoreVec (x₁ x₂ τ₁ τ₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun t ↦ ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ) := by
  obtain ⟨ha, hb, hc1, hc2⟩ := measurable_nl τ₁ τ₂; simp_rw [ssaltScoreVec_def]
  exact (((hc1.mul_const _).sub ha).smul_const (!₂[1, x₁] : E2)).add
    (((hc2.mul_const _).sub hb).smul_const (!₂[1, x₂] : E2))

private lemma log_expBranchPdf_eq (x₁ t : ℝ) (θ : E2) :
    log (expBranchPdf (ssaltScale (θ 0) (θ 1) x₁) t) = -linExpLog 1 0 t 0 x₁ 0 θ := by
  rw [expBranchPdf_def, log_mul (one_div_ne_zero (ssaltScale_ne_zero _ _ _)) (exp_ne_zero _),
    one_div, log_inv, log_ssaltScale, log_exp, ssaltScale_def, div_eq_mul_inv, ← exp_neg]
  simp [linExpLog, sLin_apply]; ring

private lemma log_shifted_expBranchPdf_eq (x₁ x₂ τ₁ t : ℝ) (θ : E2) :
    log (expBranchPdf (ssaltScale (θ 0) (θ 1) x₂)
      (t + ceShift (ssaltScale (θ 0) (θ 1) x₁) (ssaltScale (θ 0) (θ 1) x₂) τ₁)) =
      -linExpLog 0 1 τ₁ (t - τ₁) x₁ x₂ θ := by
  rw [expBranchPdf_def, log_mul (one_div_ne_zero (ssaltScale_ne_zero _ _ _)) (exp_ne_zero _),
    one_div, log_inv, log_ssaltScale, log_exp, neg_div,
    time_add_ceShift_div_eq (ssaltScale_ne_zero _ _ _) (ssaltScale_ne_zero _ _ _),
    ssaltScale_def, ssaltScale_def, div_eq_mul_inv, div_eq_mul_inv, ← exp_neg, ← exp_neg]
  simp [linExpLog, sLin_apply]; ring

private lemma log_ssaltSurvivalMass_eq (x₁ x₂ τ₁ τ₂ : ℝ) (θ : E2) :
    log (ssaltSurvivalMass (ssaltScale (θ 0) (θ 1) x₁) (ssaltScale (θ 0) (θ 1) x₂) τ₁ τ₂) =
      -linExpLog 0 0 τ₁ (τ₂ - τ₁) x₁ x₂ θ := by
  rw [ssaltSurvivalMass_eq_exp, log_exp, neg_div,
    tau2_add_ceShift_div_eq (ssaltScale_ne_zero _ _ _) (ssaltScale_ne_zero _ _ _),
    ssaltScale_def, ssaltScale_def, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← exp_neg,
    ← exp_neg]
  simp [linExpLog, sLin_apply]; ring

/-- Fréchet derivative of $\theta \mapsto \log f_1(t \mid \lambda_1(\theta))$. -/
theorem hasFDerivAt_log_expBranchPdf (x₁ t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun φ : EuclideanSpace ℝ (Fin 2) ↦
        log (expBranchPdf (ssaltScale (φ 0) (φ 1) x₁) t))
      (innerSL ℝ !₂[t / ssaltScale (θ 0) (θ 1) x₁ - 1,
        x₁ * (t / ssaltScale (θ 0) (θ 1) x₁ - 1)]) θ := by
  refine ((hasFDerivAt_linExpLog 1 0 t 0 x₁ 0 θ).neg.congr_of_eventuallyEq
    (Eventually.of_forall fun φ ↦ log_expBranchPdf_eq x₁ t φ)).congr_fderiv ?_
  rw [neg_neg]; congr 1; ext i
  simp only [linExpU, eVec, sLin_apply, zero_mul, sub_zero, zero_smul, add_zero, ssaltScale_def,
    div_eq_mul_inv, ← exp_neg]
  fin_cases i <;> simp [mul_comm]

/-- Fréchet derivative of $\theta \mapsto \log f_2(t + h(\theta) \mid \lambda_2(\theta))$. -/
theorem hasFDerivAt_log_shifted_expBranchPdf (x₁ x₂ τ₁ t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun φ : EuclideanSpace ℝ (Fin 2) ↦
        log (expBranchPdf (ssaltScale (φ 0) (φ 1) x₂)
          (t + ceShift (ssaltScale (φ 0) (φ 1) x₁) (ssaltScale (φ 0) (φ 1) x₂) τ₁)))
      (innerSL ℝ !₂[(-1 - τ₁ / ssaltScale (θ 0) (θ 1) x₂ + τ₁ / ssaltScale (θ 0) (θ 1) x₁) +
          t / ssaltScale (θ 0) (θ 1) x₂,
        (-x₂ - (τ₁ / ssaltScale (θ 0) (θ 1) x₂) * x₂ + (τ₁ / ssaltScale (θ 0) (θ 1) x₁) * x₁) +
          (x₂ / ssaltScale (θ 0) (θ 1) x₂) * t]) θ := by
  refine ((hasFDerivAt_linExpLog 0 1 τ₁ (t - τ₁) x₁ x₂ θ).neg.congr_of_eventuallyEq
    (Eventually.of_forall fun φ ↦ log_shifted_expBranchPdf_eq x₁ x₂ τ₁ t φ)).congr_fderiv ?_
  rw [neg_neg]; congr 1; ext i
  simp only [linExpU, eVec, sLin_apply, sub_zero, ssaltScale_def, div_eq_mul_inv, ← exp_neg]
  fin_cases i <;> (simp; ring)

/-- Fréchet derivative of
$\theta \mapsto \log (1 - F_2(\tau_2 + h(\theta) \mid \lambda(\theta)))$. -/
theorem hasFDerivAt_log_ssaltSurvivalMass (x₁ x₂ τ₁ τ₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun φ : EuclideanSpace ℝ (Fin 2) ↦
        log (ssaltSurvivalMass (ssaltScale (φ 0) (φ 1) x₁) (ssaltScale (φ 0) (φ 1) x₂) τ₁ τ₂))
      (innerSL ℝ !₂[(τ₂ + ceShift (ssaltScale (θ 0) (θ 1) x₁) (ssaltScale (θ 0) (θ 1) x₂) τ₁) /
          ssaltScale (θ 0) (θ 1) x₂,
        (τ₂ / ssaltScale (θ 0) (θ 1) x₂) * x₂ + (τ₁ / ssaltScale (θ 0) (θ 1) x₁) * x₁ -
          (τ₁ / ssaltScale (θ 0) (θ 1) x₂) * x₂]) θ := by
  refine ((hasFDerivAt_linExpLog 0 0 τ₁ (τ₂ - τ₁) x₁ x₂ θ).neg.congr_of_eventuallyEq
    (Eventually.of_forall fun φ ↦ log_ssaltSurvivalMass_eq x₁ x₂ τ₁ τ₂ φ)).congr_fderiv ?_
  rw [neg_neg]; congr 1; ext i
  rw [tau2_add_ceShift_div_eq (ssaltScale_ne_zero _ _ _) (ssaltScale_ne_zero _ _ _)]
  simp only [linExpU, eVec, sLin_apply, sub_zero, ssaltScale_def, div_eq_mul_inv, ← exp_neg]
  fin_cases i <;> (simp; ring)

/-! ### 2. DPD Estimating Score and Integral Information / Variability Matrices -/

/-- Integral bias-correction vector
$\xi_\beta(\theta) = \frac{1}{\beta+1} \nabla_\theta h_1(\theta)$. -/
noncomputable def ssaltXiVecInt (β x₁ x₂ τ₁ τ₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (β + 1)⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
    (fderiv ℝ (fun φ : EuclideanSpace ℝ (Fin 2) ↦ ssaltH1 β (φ 0) (φ 1) x₁ x₂ τ₁ τ₂) θ)

/-- Definitional expansion of `ssaltXiVecInt`. -/
theorem ssaltXiVecInt_def (β x₁ x₂ τ₁ τ₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    ssaltXiVecInt β x₁ x₂ τ₁ τ₂ θ =
      (β + 1)⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
        (fderiv ℝ (fun φ : EuclideanSpace ℝ (Fin 2) ↦ ssaltH1 β (φ 0) (φ 1) x₁ x₂ τ₁ τ₂) θ) := by
  unfold ssaltXiVecInt; rfl

/-- Single-observation DPD estimating score $\psi_\beta(t; \theta) = \xi_\beta(\theta) -
w_\theta(t)^\beta \mathbf{u}(t; \theta)$. -/
noncomputable def ssaltDPDScoreVec (β x₁ x₂ τ₁ τ₂ t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ssaltXiVecInt β x₁ x₂ τ₁ τ₂ θ -
    ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ • ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ

/-- Definitional expansion of `ssaltDPDScoreVec`. -/
theorem ssaltDPDScoreVec_def (β x₁ x₂ τ₁ τ₂ t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ t θ =
      ssaltXiVecInt β x₁ x₂ τ₁ τ₂ θ -
        ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ • ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ := by
  unfold ssaltDPDScoreVec; rfl

theorem measurable_ssaltDPDScoreVec (β x₁ x₂ τ₁ τ₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun t ↦ ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ t θ) := by
  simp_rw [ssaltDPDScoreVec_def]
  exact measurable_const.sub ((measurable_ssaltWeightRpow ..).smul (measurable_ssaltScoreVec ..))

/-- Integral DPD information matrix
$J_\beta(a_0, a_1) =
  \mathbb{E}[w_\theta(T)^\beta \mathbf{u}(T; \theta) \mathbf{u}(T; \theta)^\top]$. -/
noncomputable def ssaltInfoMatrixInt (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ ∫ t, ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] *
    (ssaltScoreVec x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] i * ssaltScoreVec x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] j)
      ∂ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂

/-- Definitional expansion of `ssaltInfoMatrixInt`. -/
theorem ssaltInfoMatrixInt_def (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) (i j : Fin 2) :
    ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ i j =
      ∫ t, ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] *
        (ssaltScoreVec x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] i * ssaltScoreVec x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] j)
          ∂ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ := by
  unfold ssaltInfoMatrixInt; rfl

/-- Integral DPD score covariance (variability) matrix
$K_\beta(a_0, a_1) = J_{2\beta}(a_0, a_1) - \xi_\beta(a_0, a_1) \xi_\beta(a_0, a_1)^\top$. -/
noncomputable def ssaltVarMatrixInt (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ssaltInfoMatrixInt (2 * β) a₀ a₁ x₁ x₂ τ₁ τ₂ -
    Matrix.vecMulVec (ssaltXiVecInt β x₁ x₂ τ₁ τ₂ !₂[a₀, a₁]).ofLp
      (ssaltXiVecInt β x₁ x₂ τ₁ τ₂ !₂[a₀, a₁]).ofLp

/-- Definitional expansion of `ssaltVarMatrixInt`. -/
theorem ssaltVarMatrixInt_def (β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :
    ssaltVarMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ =
      ssaltInfoMatrixInt (2 * β) a₀ a₁ x₁ x₂ τ₁ τ₂ -
        Matrix.vecMulVec (ssaltXiVecInt β x₁ x₂ τ₁ τ₂ !₂[a₀, a₁]).ofLp
          (ssaltXiVecInt β x₁ x₂ τ₁ τ₂ !₂[a₀, a₁]).ofLp := by
  unfold ssaltVarMatrixInt; rfl

private lemma hasFDerivAt_intervalIntegral_of_continuous {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a b : ℝ} (hab : a ≤ b) (g : ℝ → E2 → F)
    (Dg : ℝ → E2 → E2 →L[ℝ] F) (θ : E2) (hg_cont : Continuous fun q : ℝ × E2 ↦ g q.1 q.2)
    (hDg_cont : Continuous fun q : ℝ × E2 ↦ Dg q.1 q.2)
    (hdiff : ∀ t ∈ Ioc a b, ∀ φ ∈ closedBall θ 1, HasFDerivAt (g t) (Dg t φ) φ) :
    HasFDerivAt (fun φ : E2 ↦ ∫ t in a..b, g t φ) (∫ t in a..b, Dg t θ) θ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall θ 1)).exists_bound_of_continuousOn
    hDg_cont.continuousOn
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun φ t ↦ g t φ)
    (F' := fun φ t ↦ Dg t φ) (μ := volume.restrict (Ioc a b)) (Metric.ball_mem_nhds θ one_pos)
    (Eventually.of_forall fun φ ↦
      (hg_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    ((hg_cont.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)
    (hDg_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht φ hφ ↦
      hM (t, φ) ⟨Ioc_subset_Icc_self ht, Metric.ball_subset_closedBall hφ⟩)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht φ hφ ↦
      hdiff t ht φ (Metric.ball_subset_closedBall hφ))
  simpa only [intervalIntegral.integral_of_le hab] using h

private lemma mul_rpow_add_one {a : ℝ} (ha : 0 < a) (β : ℝ) : a * a ^ β = a ^ (β + 1) := by
  rw [mul_comm, ← rpow_add_one ha.ne' β]

private lemma rpow_pdf_eq_exp (p x₁ t : ℝ) (θ : E2) :
    expBranchPdf (ssaltScale (θ 0) (θ 1) x₁) t ^ p = exp (-p * linExpLog 1 0 t 0 x₁ 0 θ) := by
  rw [rpow_def_of_pos (expBranchPdf_pos (ssaltScale_pos ..) _), log_expBranchPdf_eq]; ring_nf

private lemma rpow_spdf_eq_exp (p x₁ x₂ τ₁ t : ℝ) (θ : E2) :
    expBranchPdf (ssaltScale (θ 0) (θ 1) x₂)
        (t + ceShift (ssaltScale (θ 0) (θ 1) x₁) (ssaltScale (θ 0) (θ 1) x₂) τ₁) ^ p =
      exp (-p * linExpLog 0 1 τ₁ (t - τ₁) x₁ x₂ θ) := by
  rw [rpow_def_of_pos (expBranchPdf_pos (ssaltScale_pos ..) _), log_shifted_expBranchPdf_eq]
  ring_nf

private lemma rpow_sm_eq_exp (p x₁ x₂ τ₁ τ₂ : ℝ) (θ : E2) :
    ssaltSurvivalMass (ssaltScale (θ 0) (θ 1) x₁) (ssaltScale (θ 0) (θ 1) x₂) τ₁ τ₂ ^ p =
      exp (-p * linExpLog 0 0 τ₁ (τ₂ - τ₁) x₁ x₂ θ) := by
  rw [rpow_def_of_pos (ssaltSurvivalMass_pos ..), log_ssaltSurvivalMass_eq]; ring_nf

private lemma wrp_eq_exp_lin (β x₁ x₂ τ₁ τ₂ t : ℝ) (ht : 0 < t) (θ : E2) :
    ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ =
      exp (-β * linExpLog (nlA τ₁ t) (nlB τ₁ τ₂ t) (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t) x₁ x₂ θ) := by
  by_cases h1 : t < τ₁
  · rw [ssaltWeightRpow_of_mem_Ioo ht h1, rpow_pdf_eq_exp]
    simp [nlA, nlB, nlC1, nlC2, not_le.mpr ht, h1, linExpLog]
  · by_cases h2 : t < τ₂
    · rw [ssaltWeightRpow_of_mem_Ico ht (not_lt.mp h1) h2, rpow_spdf_eq_exp]
      simp [nlA, nlB, nlC1, nlC2, not_le.mpr ht, h1, h2, linExpLog]
    · rw [ssaltWeightRpow_of_ge_tau2 ht (not_lt.mp h1) (not_lt.mp h2), rpow_sm_eq_exp]
      simp [nlA, nlB, nlC1, nlC2, not_le.mpr ht, h1, h2, linExpLog]

/-- At $\beta = 0$, the integral bias vector $\xi_0(\theta)$ vanishes identically. -/
theorem ssaltXiVecInt_zero_eq_zero (x₁ x₂ τ₁ τ₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    ssaltXiVecInt 0 x₁ x₂ τ₁ τ₂ θ = 0 := by
  have h1 : (fun φ : E2 ↦ ssaltH1 0 (φ 0) (φ 1) x₁ x₂ τ₁ τ₂) = fun _ ↦ (1 : ℝ) := funext fun φ ↦ by
    rw [← ssaltH1_eq_integral_add 0 (φ 0) (φ 1) x₁ x₂ τ₁ τ₂ (by norm_num)]
    simp only [zero_add, rpow_one]
    exact ssaltMixed_total_mass (ssaltScale_ne_zero _ _ _) (ssaltScale_ne_zero _ _ _) τ₁ τ₂
  rw [ssaltXiVecInt_def, h1, fderiv_const_apply]; simp

private lemma du_bound {x₁ x₂ τ₁ τ₂ C : ℝ} {θ : E2} (h1 : exp (-sLin x₁ θ) ≤ C)
    (h2 : exp (-sLin x₂ θ) ≤ C) (t : ℝ) :
    ‖linExpDU (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t) x₁ x₂ θ‖ ≤
      max |τ₁| |τ₂ - τ₁| * C * (‖rank1 (eVec x₁)‖ + ‖rank1 (eVec x₂)‖) := by
  obtain ⟨_, _, hc1, hc2⟩ := nl_bounds τ₁ τ₂ t
  rw [linExpDU]; refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (exp_pos _)]
  have a1 := mul_le_mul_of_nonneg_right (mul_le_mul hc1 h1 (exp_pos _).le (by positivity))
    (norm_nonneg (rank1 (eVec x₁)))
  have a2 := mul_le_mul_of_nonneg_right (mul_le_mul hc2 h2 (exp_pos _).le (by positivity))
    (norm_nonneg (rank1 (eVec x₂)))
  linarith

private lemma ssaltScoreVec_bound_on_ball (x₁ x₂ τ₁ τ₂ : ℝ) (θ₀ : E2) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ) (θ : E2), θ ∈ closedBall θ₀ R →
      ‖ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ‖ ≤ M := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall θ₀ R).exists_bound_of_continuousOn
    ((Real.continuous_exp.comp (sLin x₁).continuous.neg).max
      (Real.continuous_exp.comp (sLin x₂).continuous.neg)).continuousOn
  let C := max C₀ 0; let T := max |τ₁| |τ₂ - τ₁|
  refine ⟨(T * C + 1) * (‖eVec x₁‖ + ‖eVec x₂‖), by positivity, fun t θ hθ ↦ ?_⟩
  obtain ⟨hE₁, hE₂⟩ := max_le_iff.mp ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ (hC₀ θ hθ).trans
    (le_max_left C₀ 0)))
  obtain ⟨ha, hb, hc1, hc2⟩ := nl_bounds τ₁ τ₂ t
  have h1 : |nlC1 τ₁ t * exp (-sLin x₁ θ) - nlA τ₁ t| ≤ T * C + 1 :=
    (abs_sub _ _).trans (add_le_add ((abs_mul _ _).trans_le (mul_le_mul hc1
      ((abs_of_pos (exp_pos _)).le.trans hE₁) (abs_nonneg _) (by positivity))) ha)
  have h2 : |nlC2 τ₁ τ₂ t * exp (-sLin x₂ θ) - nlB τ₁ τ₂ t| ≤ T * C + 1 :=
    (abs_sub _ _).trans (add_le_add ((abs_mul _ _).trans_le (mul_le_mul hc2
      ((abs_of_pos (exp_pos _)).le.trans hE₂) (abs_nonneg _) (by positivity))) hb)
  rw [ssaltScoreVec, linExpU]; refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg (eVec x₁)),
    mul_le_mul_of_nonneg_right h2 (norm_nonneg (eVec x₂))]

private lemma wrp_bound_on_ball (β x₁ x₂ τ₁ τ₂ : ℝ) (θ₀ : E2) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ) (θ : E2), θ ∈ closedBall θ₀ R →
      ‖ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ‖ ≤ M := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall θ₀ R).exists_bound_of_continuousOn
    (((sLin x₁).continuous.abs.max (sLin x₂).continuous.abs).max
      ((Real.continuous_exp.comp (sLin x₁).continuous.neg).max
        (Real.continuous_exp.comp (sLin x₂).continuous.neg))).continuousOn
  let C := max C₀ 0; let T := max |τ₁| |τ₂ - τ₁|; let M₀ := 2 * C + 2 * T * C
  refine ⟨max 1 (exp (|β| * M₀)), by positivity, fun t θ hθ ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (ssaltWeightRpow_nonneg ..)]
  by_cases ht0 : t ≤ 0
  · rw [ssaltWeightRpow_of_nonpos ht0]; exact le_trans zero_le_one (le_max_left _ _)
  · push Not at ht0; rw [wrp_eq_exp_lin β x₁ x₂ τ₁ τ₂ t ht0 θ]
    have hM := max_le_iff.mp ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ (hC₀ θ hθ).trans
      (le_max_left C₀ 0)))
    obtain ⟨hS₁, hS₂⟩ := max_le_iff.mp hM.1; obtain ⟨hE₁, hE₂⟩ := max_le_iff.mp hM.2
    dsimp only [Function.comp_apply, Pi.neg_apply] at hE₁ hE₂
    obtain ⟨ha, hb, hc1, hc2⟩ := nl_bounds τ₁ τ₂ t
    have hm {a b M N : ℝ} (h1 : |a| ≤ M) (h2 : |b| ≤ N) (hM0 : 0 ≤ M) : |a * b| ≤ M * N :=
      (abs_mul _ _).trans_le (mul_le_mul h1 h2 (abs_nonneg _) hM0)
    have hnl : |linExpLog (nlA τ₁ t) (nlB τ₁ τ₂ t) (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t) x₁ x₂ θ| ≤ M₀ := by
      rw [linExpLog]
      have b1 := hm ha hS₁ zero_le_one; have b2 := hm hb hS₂ zero_le_one
      have b3 := hm hc1 ((abs_of_pos (exp_pos _)).le.trans hE₁) (by positivity)
      have b4 := hm hc2 ((abs_of_pos (exp_pos _)).le.trans hE₂) (by positivity)
      dsimp only [C, T, M₀] at b1 b2 b3 b4 ⊢
      linarith [abs_add_le (nlA τ₁ t * sLin x₁ θ + nlB τ₁ τ₂ t * sLin x₂ θ +
          nlC1 τ₁ t * exp (-sLin x₁ θ)) (nlC2 τ₁ τ₂ t * exp (-sLin x₂ θ)),
        abs_add_le (nlA τ₁ t * sLin x₁ θ + nlB τ₁ τ₂ t * sLin x₂ θ)
          (nlC1 τ₁ t * exp (-sLin x₁ θ)),
        abs_add_le (nlA τ₁ t * sLin x₁ θ) (nlB τ₁ τ₂ t * sLin x₂ θ)]
    have hexp : -β * linExpLog (nlA τ₁ t) (nlB τ₁ τ₂ t) (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t) x₁ x₂ θ ≤
        |β| * M₀ := (le_abs_self _).trans <| by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hnl (abs_nonneg _)
    exact (exp_le_exp.mpr hexp).trans (le_max_right _ _)

private lemma memLp_wrp_smul_score {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂)
    (θ : E2) (p : ℝ≥0∞) :
    MemLp (fun t ↦ ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ • ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ) p
      (μM a₀ a₁ x₁ x₂ τ₁ τ₂) := by
  obtain ⟨Mw, _, hMw⟩ := wrp_bound_on_ball β x₁ x₂ τ₁ τ₂ θ 0
  obtain ⟨Mu, _, hMu⟩ := ssaltScoreVec_bound_on_ball x₁ x₂ τ₁ τ₂ θ 0
  refine memLp_ssaltMixedMeasure_of_bounded_on_Ioc (C := Mw * Mu) (ssaltScale_pos ..)
    (ssaltScale_pos ..) hτ₁ hτ₂
    ((measurable_ssaltWeightRpow ..).smul (measurable_ssaltScoreVec ..)).aestronglyMeasurable
    fun t _ ↦ ?_
  rw [norm_smul]
  exact mul_le_mul (hMw t θ (mem_closedBall_self le_rfl))
    (hMu t θ (mem_closedBall_self le_rfl)) (norm_nonneg _) (by positivity)

private lemma intervalIntegral_congr_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {f g : ℝ → E} (h : ∀ t, a < t → t < b → f t = g t) :
    (∫ t in a..b, f t) = ∫ t in a..b, g t :=
  intervalIntegral.integral_congr_ae <| by
    filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ b by rw [ae_iff]; simp] with t ht hm
    rw [uIoc_of_le hab] at hm; exact h t hm.1 (lt_of_le_of_ne hm.2 ht)

private lemma cont_linExp_pieces (a b x₁ x₂ : ℝ) {c₁ c₂ : ℝ → ℝ} (hc₁ : Continuous c₁)
    (hc₂ : Continuous c₂) :
    Continuous (fun q : ℝ × E2 ↦ linExpLog a b (c₁ q.1) (c₂ q.1) x₁ x₂ q.2) ∧
    Continuous (fun q : ℝ × E2 ↦ linExpU a b (c₁ q.1) (c₂ q.1) x₁ x₂ q.2) ∧
    Continuous (fun q : ℝ × E2 ↦ linExpDU (c₁ q.1) (c₂ q.1) x₁ x₂ q.2) := by
  have hs1 : Continuous fun q : ℝ × E2 ↦ sLin x₁ q.2 := (sLin x₁).continuous.comp continuous_snd
  have hs2 : Continuous fun q : ℝ × E2 ↦ sLin x₂ q.2 := (sLin x₂).continuous.comp continuous_snd
  have he1 : Continuous fun q : ℝ × E2 ↦ exp (-sLin x₁ q.2) := Real.continuous_exp.comp hs1.neg
  have he2 : Continuous fun q : ℝ × E2 ↦ exp (-sLin x₂ q.2) := Real.continuous_exp.comp hs2.neg
  have h1 : Continuous fun q : ℝ × E2 ↦ c₁ q.1 := hc₁.comp continuous_fst
  have h2 : Continuous fun q : ℝ × E2 ↦ c₂ q.1 := hc₂.comp continuous_fst
  exact ⟨(((continuous_const.mul hs1).add (continuous_const.mul hs2)).add (h1.mul he1)).add
      (h2.mul he2),
    (((h1.mul he1).sub continuous_const).smul continuous_const).add
      (((h2.mul he2).sub continuous_const).smul continuous_const),
    ((h1.neg.mul he1).smul continuous_const).add ((h2.neg.mul he2).smul continuous_const)⟩

private lemma toDual_eq_innerSL (v : E2) : InnerProductSpace.toDual ℝ E2 v = innerSL ℝ v := by
  ext w; simp [InnerProductSpace.toDual_apply_apply]

private lemma toDual_symm_innerSL (v : E2) :
    (InnerProductSpace.toDual ℝ E2).symm (innerSL ℝ v) = v := by
  rw [← toDual_eq_innerSL]; exact (InnerProductSpace.toDual ℝ E2).symm_apply_apply v

private lemma contDiff_ssaltH1_three (β x₁ x₂ τ₁ τ₂ : ℝ) :
    ContDiff ℝ 3 (fun θ : E2 ↦ ssaltH1 β (θ 0) (θ 1) x₁ x₂ τ₁ τ₂) := by
  let L1 := sLin x₁; let L2 := sLin x₂
  rw [show (fun θ : E2 ↦ ssaltH1 β (θ 0) (θ 1) x₁ x₂ τ₁ τ₂) = fun θ ↦ (1 / (β + 1)) *
      exp (-β * L1 θ) - (1 / (β + 1)) * (exp (-β * L1 θ) - exp (-β * L2 θ)) * exp (-(τ₁ *
      exp (-L1 θ)) * (β + 1)) + exp (-(τ₂ * exp (-L2 θ) + τ₁ * exp (-L1 θ) - τ₁ * exp (-L2 θ)) *
      (β + 1)) * (1 - (1 / (β + 1)) * exp (-β * L2 θ)) by
    ext θ; rw [ssaltH1_def,
      tau2_add_ceShift_div_eq (ssaltScale_ne_zero _ _ _) (ssaltScale_ne_zero _ _ _),
      ssaltScale_def, ssaltScale_def, ← sLin_apply, ← sLin_apply]
    simp only [div_eq_mul_inv, mul_inv, ← exp_neg, show ∀ u, (exp u ^ β)⁻¹ = exp (-β * u) from
      fun u ↦ by rw [rpow_def_of_pos (exp_pos _), log_exp, ← exp_neg]; congr 1; ring]; ring]
  have := L1.contDiff (n := 3); have := L2.contDiff (n := 3); fun_prop

private lemma contDiff_ssaltXiVecInt_two (β x₁ x₂ τ₁ τ₂ : ℝ) :
    ContDiff ℝ 2 (ssaltXiVecInt β x₁ x₂ τ₁ τ₂) := by
  have h1 : ContDiff ℝ 2 (fderiv ℝ fun θ : E2 ↦ ssaltH1 β (θ 0) (θ 1) x₁ x₂ τ₁ τ₂) :=
    (contDiff_ssaltH1_three β x₁ x₂ τ₁ τ₂).fderiv_right (m := 2) (by norm_num)
  exact ((InnerProductSpace.toDual ℝ E2).symm.toContinuousLinearMap.contDiff.comp h1).const_smul _

private lemma hasFDerivAt_linExp_int {a b p x₁ x₂ u v : ℝ} (huv : u ≤ v) {c₁ c₂ : ℝ → ℝ}
    (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) (θ : E2) :
    HasFDerivAt (fun φ : E2 ↦ ∫ t in u..v, exp (-p * linExpLog a b (c₁ t) (c₂ t) x₁ x₂ φ))
      (innerSL ℝ (p • ∫ t in u..v,
        exp (-p * linExpLog a b (c₁ t) (c₂ t) x₁ x₂ θ) • linExpU a b (c₁ t) (c₂ t) x₁ x₂ θ)) θ := by
  obtain ⟨hl, hu, _⟩ := cont_linExp_pieces a b x₁ x₂ hc₁ hc₂
  have hf : Continuous fun q : ℝ × E2 ↦ exp (-p * linExpLog a b (c₁ q.1) (c₂ q.1) x₁ x₂ q.2) :=
    Real.continuous_exp.comp (continuous_const.mul hl)
  have hv : Continuous fun t : ℝ ↦
      exp (-p * linExpLog a b (c₁ t) (c₂ t) x₁ x₂ θ) • linExpU a b (c₁ t) (c₂ t) x₁ x₂ θ :=
    (hf.comp (continuous_id.prodMk (continuous_const (y := θ)))).smul
      (hu.comp (continuous_id.prodMk (continuous_const (y := θ))))
  have hDg : Continuous fun q : ℝ × E2 ↦
      (innerSL ℝ (p • (exp (-p * linExpLog a b (c₁ q.1) (c₂ q.1) x₁ x₂ q.2) •
        linExpU a b (c₁ q.1) (c₂ q.1) x₁ x₂ q.2)) : E2 →L[ℝ] ℝ) :=
    (innerSL ℝ).continuous.comp ((hf.smul hu).const_smul p)
  have hd := hasFDerivAt_intervalIntegral_of_continuous (F := ℝ) huv
    (fun t φ ↦ exp (-p * linExpLog a b (c₁ t) (c₂ t) x₁ x₂ φ))
    (fun t φ ↦ innerSL ℝ (p • (exp (-p * linExpLog a b (c₁ t) (c₂ t) x₁ x₂ φ) •
      linExpU a b (c₁ t) (c₂ t) x₁ x₂ φ))) θ hf hDg
    fun t _ φ _ ↦ (hasFDerivAt_exp_neg_mul_linExpLog p a b (c₁ t) (c₂ t) x₁ x₂ φ).congr_fderiv
      (by rw [mul_smul])
  refine hd.congr_fderiv ?_
  ext w
  rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv]
  have hv_int : Integrable (fun t ↦ exp (-p * linExpLog a b (c₁ t) (c₂ t) x₁ x₂ θ) •
      linExpU a b (c₁ t) (c₂ t) x₁ x₂ θ) (volume.restrict (Ioc u v)) :=
    (hv.continuousOn.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have hL_int : Integrable (fun t ↦ (innerSL ℝ
      (p • (exp (-p * linExpLog a b (c₁ t) (c₂ t) x₁ x₂ θ) •
        linExpU a b (c₁ t) (c₂ t) x₁ x₂ θ)) : E2 →L[ℝ] ℝ)) (volume.restrict (Ioc u v)) :=
    (((innerSL ℝ).continuous.comp (hv.const_smul p)).continuousOn.integrableOn_Icc
      (μ := volume)).mono_set Ioc_subset_Icc_self
  rw [ContinuousLinearMap.integral_apply hL_int w]
  simp only [innerSL_apply_apply, real_inner_smul_left]
  rw [integral_const_mul, real_inner_comm w _]
  congr 1
  rw [show (fun t ↦ exp (-p * linExpLog a b (c₁ t) (c₂ t) x₁ x₂ θ) *
        ⟪linExpU a b (c₁ t) (c₂ t) x₁ x₂ θ, w⟫) = fun t ↦
      (innerSL ℝ w) (exp (-p * linExpLog a b (c₁ t) (c₂ t) x₁ x₂ θ) •
        linExpU a b (c₁ t) (c₂ t) x₁ x₂ θ) from funext fun t ↦ by
    rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm]]
  exact (innerSL ℝ w).integral_comp_comm hv_int

private lemma hasFDerivAt_linExpU_int {a b p x₁ x₂ u v : ℝ} (huv : u ≤ v) {c₁ c₂ : ℝ → ℝ}
    (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) (θ : E2) :
    HasFDerivAt (fun φ : E2 ↦ ∫ t in u..v,
        exp (-p * linExpLog a b (c₁ t) (c₂ t) x₁ x₂ φ) • linExpU a b (c₁ t) (c₂ t) x₁ x₂ φ)
      (∫ t in u..v, (p * exp (-p * linExpLog a b (c₁ t) (c₂ t) x₁ x₂ θ)) •
          rank1 (linExpU a b (c₁ t) (c₂ t) x₁ x₂ θ) +
        exp (-p * linExpLog a b (c₁ t) (c₂ t) x₁ x₂ θ) • linExpDU (c₁ t) (c₂ t) x₁ x₂ θ) θ := by
  obtain ⟨hl, hu, hdu⟩ := cont_linExp_pieces a b x₁ x₂ hc₁ hc₂
  have hf : Continuous fun q : ℝ × E2 ↦ exp (-p * linExpLog a b (c₁ q.1) (c₂ q.1) x₁ x₂ q.2) :=
    Real.continuous_exp.comp (continuous_const.mul hl)
  exact hasFDerivAt_intervalIntegral_of_continuous huv
    (fun t φ ↦ exp (-p * linExpLog a b (c₁ t) (c₂ t) x₁ x₂ φ) • linExpU a b (c₁ t) (c₂ t) x₁ x₂ φ)
    (fun t φ ↦ (p * exp (-p * linExpLog a b (c₁ t) (c₂ t) x₁ x₂ φ)) •
        rank1 (linExpU a b (c₁ t) (c₂ t) x₁ x₂ φ) +
      exp (-p * linExpLog a b (c₁ t) (c₂ t) x₁ x₂ φ) • linExpDU (c₁ t) (c₂ t) x₁ x₂ φ) θ
    (hf.smul hu) (((continuous_const.mul hf).smul (continuous_rank1.comp hu)).add (hf.smul hdu))
    fun t _ φ _ ↦ hasFDerivAt_exp_smul_linExpU p a b (c₁ t) (c₂ t) x₁ x₂ φ

private lemma ssaltXiVecInt_eq_branch_sum {β x₁ x₂ τ₁ τ₂ : ℝ} (hβ1 : β + 1 ≠ 0) (hτ₁ : 0 < τ₁)
    (hτ₂ : τ₁ < τ₂) (θ : E2) :
    ssaltXiVecInt β x₁ x₂ τ₁ τ₂ θ =
      (∫ t in (0 : ℝ)..τ₁, exp (-(β + 1) * linExpLog 1 0 t 0 x₁ 0 θ) • linExpU 1 0 t 0 x₁ 0 θ) +
        (∫ t in τ₁..τ₂, exp (-(β + 1) * linExpLog 0 1 τ₁ (t - τ₁) x₁ x₂ θ) •
          linExpU 0 1 τ₁ (t - τ₁) x₁ x₂ θ) +
        exp (-(β + 1) * linExpLog 0 0 τ₁ (τ₂ - τ₁) x₁ x₂ θ) •
          linExpU 0 0 τ₁ (τ₂ - τ₁) x₁ x₂ θ := by
  let p := β + 1
  have hH1_eq : (fun φ : E2 ↦ ssaltH1 β (φ 0) (φ 1) x₁ x₂ τ₁ τ₂) =
      ((fun φ : E2 ↦ ∫ t in (0 : ℝ)..τ₁, exp (-p * linExpLog 1 0 t 0 x₁ 0 φ)) +
       (fun φ : E2 ↦ ∫ t in τ₁..τ₂, exp (-p * linExpLog 0 1 τ₁ (t - τ₁) x₁ x₂ φ))) +
       (fun φ : E2 ↦ exp (-p * linExpLog 0 0 τ₁ (τ₂ - τ₁) x₁ x₂ φ)) := by
    ext φ; simp only [Pi.add_apply]
    rw [← ssaltH1_eq_integral_add β (φ 0) (φ 1) x₁ x₂ τ₁ τ₂ hβ1]
    simp_rw [rpow_spdf_eq_exp, rpow_pdf_eq_exp, rpow_sm_eq_exp]; dsimp only [p]
  have hd1 := hasFDerivAt_linExp_int (a := 1) (b := 0) (p := p) (x₁ := x₁) (x₂ := 0)
    (c₁ := fun t ↦ t) (c₂ := fun _ ↦ 0) hτ₁.le continuous_id continuous_const θ
  have hd2 := hasFDerivAt_linExp_int (a := 0) (b := 1) (p := p) (x₁ := x₁) (x₂ := x₂)
    (c₁ := fun _ ↦ τ₁) (c₂ := fun t ↦ t - τ₁) hτ₂.le continuous_const
    (continuous_id.sub continuous_const) θ
  have hfd :=
    ((hd1.add hd2).add (hasFDerivAt_exp_neg_mul_linExpLog p 0 0 τ₁ (τ₂ - τ₁) x₁ x₂ θ)).fderiv
  rw [mul_smul, ← map_add, ← map_add, ← smul_add, ← smul_add] at hfd
  rw [ssaltXiVecInt_def, hH1_eq, hfd, toDual_symm_innerSL, inv_smul_smul₀ hβ1]

/-- Integral representation of $\xi_\beta(\theta)$ under `ssaltMixedMeasure`. -/
theorem ssaltXiVecInt_eq_integral {β x₁ x₂ τ₁ τ₂ : ℝ} (hβ1 : β + 1 ≠ 0) (hτ₁ : 0 < τ₁)
    (hτ₂ : τ₁ < τ₂) (θ : EuclideanSpace ℝ (Fin 2)) :
    ssaltXiVecInt β x₁ x₂ τ₁ τ₂ θ =
      ∫ t, ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ • ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ
        ∂ssaltMixedMeasure (ssaltScale (θ 0) (θ 1) x₁) (ssaltScale (θ 0) (θ 1) x₂) τ₁ τ₂ := by
  have := isProbabilityMeasure_ssaltMixedMeasure (ssaltScale_pos (θ 0) (θ 1) x₁)
    (ssaltScale_pos (θ 0) (θ 1) x₂) hτ₁ hτ₂
  rw [ssaltXiVecInt_eq_branch_sum hβ1 hτ₁ hτ₂ θ, integral_ssaltMixedMeasure (ssaltScale_pos ..)
    (ssaltScale_pos ..) hτ₁ hτ₂
    ((memLp_wrp_smul_score (a₀ := θ 0) (a₁ := θ 1) hτ₁ hτ₂ θ 1).integrable le_rfl)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine intervalIntegral_congr_Ioo hτ₁.le fun t ht0 ht1 ↦ ?_
    rw [smul_smul, ssaltWeightRpow_of_mem_Ioo ht0 ht1,
      mul_rpow_add_one (expBranchPdf_pos (ssaltScale_pos ..) _), rpow_pdf_eq_exp]
    congr 1; simp [ssaltScoreVec, linExpU, nlA, nlB, nlC1, nlC2, not_le.mpr ht0, ht1]
  · refine intervalIntegral_congr_Ioo hτ₂.le fun t ht1 ht2 ↦ ?_
    rw [smul_smul, ssaltWeightRpow_of_mem_Ico (lt_trans hτ₁ ht1) ht1.le ht2,
      mul_rpow_add_one (expBranchPdf_pos (ssaltScale_pos ..) _), rpow_spdf_eq_exp]
    congr 1; simp [ssaltScoreVec, linExpU, nlA, nlB, nlC1, nlC2,
      not_le.mpr (lt_trans hτ₁ ht1), not_lt.mpr ht1.le, ht2]
  · rw [smul_smul, ssaltWeightRpow_of_ge_tau2 (lt_trans hτ₁ hτ₂) hτ₂.le le_rfl,
      mul_rpow_add_one (ssaltSurvivalMass_pos ..), rpow_sm_eq_exp]
    congr 1; simp [ssaltScoreVec, linExpU, nlA, nlB, nlC1, nlC2,
      not_le.mpr (lt_trans hτ₁ hτ₂), not_lt.mpr hτ₂.le]

private lemma int_mixed_wrp_mul {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂)
    {g : ℝ → ℝ} (hint : Integrable (fun t ↦ ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] * g t)
      (μM a₀ a₁ x₁ x₂ τ₁ τ₂)) :
    (∫ t, ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] * g t ∂μM a₀ a₁ x₁ x₂ τ₁ τ₂) =
      (∫ t in (0 : ℝ)..τ₁, g t * expBranchPdf (ssaltScale a₀ a₁ x₁) t ^ (β + 1)) +
      (∫ t in τ₁..τ₂, g t * expBranchPdf (ssaltScale a₀ a₁ x₂)
        (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1)) +
      g τ₂ * ssaltSurvivalMass (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ ^ (β + 1) := by
  rw [integral_ssaltMixedMeasure (ssaltScale_pos ..) (ssaltScale_pos ..) hτ₁ hτ₂ hint]
  simp only [smul_eq_mul]; refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine intervalIntegral_congr_Ioo hτ₁.le fun t ht0 ht1 ↦ ?_
    rw [ssaltWeightRpow_of_mem_Ioo ht0 ht1, ← mul_assoc]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_rpow_add_one (expBranchPdf_pos (ssaltScale_pos ..) _), mul_comm]
  · refine intervalIntegral_congr_Ioo hτ₂.le fun t ht1 ht2 ↦ ?_
    rw [ssaltWeightRpow_of_mem_Ico (lt_trans hτ₁ ht1) ht1.le ht2, ← mul_assoc]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_rpow_add_one (expBranchPdf_pos (ssaltScale_pos ..) _), mul_comm]
  · rw [ssaltWeightRpow_of_ge_tau2 (lt_trans hτ₁ hτ₂) hτ₂.le le_rfl, ← mul_assoc]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_rpow_add_one (ssaltSurvivalMass_pos ..), mul_comm]

/-- Coordinatewise branch-integral expansion of `ssaltXiVecInt`. -/
theorem ssaltXiVecInt_eq_sum_integrals {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ1 : β + 1 ≠ 0)
    (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) (i : Fin 2) :
    ssaltXiVecInt β x₁ x₂ τ₁ τ₂ !₂[a₀, a₁] i =
      (∫ t in (0 : ℝ)..τ₁, ssaltScoreVec x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] i *
        expBranchPdf (ssaltScale a₀ a₁ x₁) t ^ (β + 1)) +
      (∫ t in τ₁..τ₂, ssaltScoreVec x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] i *
        expBranchPdf (ssaltScale a₀ a₁ x₂)
          (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1)) +
      ssaltScoreVec x₁ x₂ τ₁ τ₂ τ₂ !₂[a₀, a₁] i *
        ssaltSurvivalMass (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ ^ (β + 1) := by
  let θ : E2 := !₂[a₀, a₁]
  have := isProbabilityMeasure_ssaltMixedMeasure (ssaltScale_pos a₀ a₁ x₁)
    (ssaltScale_pos a₀ a₁ x₂) hτ₁ hτ₂
  have hint := (memLp_wrp_smul_score (β := β) (a₀ := a₀) (a₁ := a₁) (x₁ := x₁) (x₂ := x₂) hτ₁ hτ₂
    θ 1).integrable le_rfl
  have hxi := congrArg (fun v : E2 ↦ (EuclideanSpace.proj i : D2) v)
    (ssaltXiVecInt_eq_integral (x₁ := x₁) (x₂ := x₂) hβ1 hτ₁ hτ₂ θ)
  simp only [θ, Matrix.cons_val_zero, Matrix.cons_val_one] at hxi
  rw [← (EuclideanSpace.proj i : D2).integral_comp_comm hint] at hxi
  exact hxi.trans (int_mixed_wrp_mul hτ₁ hτ₂ ((EuclideanSpace.proj i : D2).integrable_comp hint))

private lemma integrable_info_integrand {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂)
    (i j : Fin 2) :
    Integrable (fun t ↦ ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] *
      (ssaltScoreVec x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] i * ssaltScoreVec x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] j))
      (μM a₀ a₁ x₁ x₂ τ₁ τ₂) := by
  let θ : E2 := !₂[a₀, a₁]
  obtain ⟨Mw, _, hMw⟩ := wrp_bound_on_ball β x₁ x₂ τ₁ τ₂ θ 0
  obtain ⟨Mu, _, hMu⟩ := ssaltScoreVec_bound_on_ball x₁ x₂ τ₁ τ₂ θ 0
  refine integrable_ssaltMixedMeasure_of_bounded_on_Ioc (C := Mw * (Mu * Mu)) (ssaltScale_pos ..)
    (ssaltScale_pos ..) hτ₁ hτ₂ (((measurable_ssaltWeightRpow ..).mul
      (((EuclideanSpace.proj i).continuous.measurable.comp (measurable_ssaltScoreVec ..)).mul
        ((EuclideanSpace.proj j).continuous.measurable.comp
          (measurable_ssaltScoreVec ..)))).aestronglyMeasurable) fun t _ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h2 (k : Fin 2) : |ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ k| ≤ Mu :=
    (Real.norm_eq_abs _).symm.trans_le
      ((PiLp.norm_apply_le _ k).trans (hMu t θ (mem_closedBall_self le_rfl)))
  exact mul_le_mul ((Real.norm_eq_abs _).symm.trans_le (hMw t θ (mem_closedBall_self le_rfl)))
    (mul_le_mul (h2 i) (h2 j) (abs_nonneg _) (by positivity)) (by positivity) (by positivity)

/-- Entrywise branch-integral expansion of `ssaltInfoMatrixInt`. -/
theorem ssaltInfoMatrixInt_apply_eq_sum_integrals {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁)
    (hτ₂ : τ₁ < τ₂) (i j : Fin 2) :
    ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ i j =
      (∫ t in (0 : ℝ)..τ₁,
        (ssaltScoreVec x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] i * ssaltScoreVec x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] j) *
          expBranchPdf (ssaltScale a₀ a₁ x₁) t ^ (β + 1)) +
      (∫ t in τ₁..τ₂,
        (ssaltScoreVec x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] i * ssaltScoreVec x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] j) *
          expBranchPdf (ssaltScale a₀ a₁ x₂)
            (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) ^ (β + 1)) +
      (ssaltScoreVec x₁ x₂ τ₁ τ₂ τ₂ !₂[a₀, a₁] i * ssaltScoreVec x₁ x₂ τ₁ τ₂ τ₂ !₂[a₀, a₁] j) *
        ssaltSurvivalMass (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ ^ (β + 1) :=
  (ssaltInfoMatrixInt_def ..).trans (int_mixed_wrp_mul hτ₁ hτ₂
    (integrable_info_integrand hτ₁ hτ₂ i j))

private lemma crit0_eq_linExpLog {x₁ x₂ τ₁ τ₂ t : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) (ht : 0 < t)
    (θ : E2) : ssaltDPDCriterionSingle 0 x₁ x₂ τ₁ τ₂ t θ =
      linExpLog (nlA τ₁ t) (nlB τ₁ τ₂ t) (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t) x₁ x₂ θ := by
  have hθ : (!₂[θ 0, θ 1] : E2) = θ := by ext i; fin_cases i <;> rfl
  by_cases h1 : t < τ₁
  · have hs := sum_ssaltDPDCriterionSingle_zero_eq (a₀ := θ 0) (a₁ := θ 1) (x₁ := x₁) (x₂ := x₂)
      (N := 1) (n₁ := 1) (n₂ := 0) (t₁ := ![t]) (t₂ := Fin.elim0) hτ₁ hτ₂.le le_rfl
      (fun i ↦ by fin_cases i; exact ⟨ht, h1⟩) (fun j ↦ j.elim0)
    rw [hθ] at hs
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero, Nat.sub_self, Nat.cast_zero, zero_mul, Nat.factorial_one, Nat.factorial_zero,
      Nat.cast_one, log_one, sub_self, zero_sub, ssaltLogLikelihood_def, one_mul, sub_zero,
      ssaltScale_def, log_exp, div_eq_mul_inv, ← exp_neg] at hs
    rw [hs]; simp only [linExpLog, nlA, nlB, nlC1, nlC2, not_le.mpr ht, h1, ite_false, ite_true,
      sLin_apply]; ring
  · by_cases h2 : t < τ₂
    · have hs := sum_ssaltDPDCriterionSingle_zero_eq (a₀ := θ 0) (a₁ := θ 1) (x₁ := x₁) (x₂ := x₂)
        (N := 1) (n₁ := 0) (n₂ := 1) (t₁ := Fin.elim0) (t₂ := ![t]) hτ₁ hτ₂.le le_rfl
        (fun i ↦ i.elim0) (fun j ↦ by fin_cases j; exact ⟨not_lt.mp h1, h2⟩)
      rw [hθ] at hs
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Fin.sum_univ_one, Matrix.cons_val_zero,
        zero_add, add_zero, Nat.sub_zero, Nat.sub_self, Nat.cast_zero, zero_mul, Nat.factorial_one,
        Nat.factorial_zero, Nat.cast_one, log_one, sub_self, zero_sub, ssaltLogLikelihood_def,
        one_mul, sub_zero] at hs
      rw [hs, time_add_ceShift_div_eq (ssaltScale_ne_zero _ _ _) (ssaltScale_ne_zero _ _ _),
        ssaltScale_def, ssaltScale_def, log_exp, div_eq_mul_inv, div_eq_mul_inv, ← exp_neg,
        ← exp_neg]
      simp only [linExpLog, nlA, nlB, nlC1, nlC2, not_le.mpr ht, h1, h2, ite_false, ite_true,
        sLin_apply]; ring
    · let e : Fin 1 ≃ Fin 0 ⊕ Fin 0 ⊕ Fin 1 :=
        ⟨fun i ↦ Sum.inr (Sum.inr i),
          fun | Sum.inl i => i.elim0 | Sum.inr (Sum.inl i) => i.elim0 | Sum.inr (Sum.inr i) => i,
          fun _ ↦ rfl,
          fun | Sum.inl i => i.elim0 | Sum.inr (Sum.inl i) => i.elim0 | Sum.inr (Sum.inr _) => rfl⟩
      have hs := ssaltDPDCriterionAvg_zero_eq (a₀ := θ 0) (a₁ := θ 1) (x₁ := x₁) (x₂ := x₂)
        (N := 1) (n₁ := 0) (n₂ := 0) (t := ![t]) (t₁ := Fin.elim0) (t₂ := Fin.elim0) hτ₁ hτ₂.le
        (by norm_num) e (fun i ↦ i.elim0) (fun j ↦ j.elim0)
        (fun k ↦ by fin_cases k; exact not_lt.mp h2) (fun i ↦ i.elim0) (fun j ↦ j.elim0)
      rw [ssaltDPDCriterionAvg_def, hθ] at hs
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Nat.cast_one, div_one, one_mul,
        Nat.sub_zero, Nat.factorial_one, log_one, sub_self, zero_sub, ssaltLogLikelihood_def,
        Nat.cast_zero, zero_mul, Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hs
      rw [hs, tau2_add_ceShift_div_eq (ssaltScale_ne_zero _ _ _) (ssaltScale_ne_zero _ _ _),
        ssaltScale_def, ssaltScale_def, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← exp_neg,
        ← exp_neg]
      simp only [linExpLog, nlA, nlB, nlC1, nlC2, not_le.mpr ht, h1, h2, ite_false,
        sLin_apply]; ring

/-- Exact Fréchet derivative of the single-observation empirical DPD/MLE criterion equals
$(\beta + 1) \cdot \psi_\beta(t; \theta)$ uniformly for both $\beta = 0$ and $\beta \ne 0$. -/
theorem hasFDerivAt_ssaltDPDCriterionSingle_eq_score {β x₁ x₂ τ₁ τ₂ t : ℝ} (hβ1 : β + 1 ≠ 0)
    (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) (ht : 0 < t) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t)
      (innerSL ℝ ((β + 1) • ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ t θ)) θ := by
  by_cases hβ : β = 0
  · subst hβ
    have hw0 : ssaltWeightRpow 0 x₁ x₂ τ₁ τ₂ t θ = 1 := by
      rw [wrp_eq_exp_lin 0 x₁ x₂ τ₁ τ₂ t ht θ]; simp
    refine ((hasFDerivAt_linExpLog (nlA τ₁ t) (nlB τ₁ τ₂ t) (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t) x₁ x₂
      θ).congr_of_eventuallyEq (Eventually.of_forall fun φ ↦
      crit0_eq_linExpLog hτ₁ hτ₂ ht φ)).congr_fderiv ?_
    rw [ssaltDPDScoreVec_def, ssaltXiVecInt_zero_eq_zero, hw0, one_smul, zero_sub, zero_add,
      one_smul]; ext v; simp [ssaltScoreVec]
  · have hH1 := ((contDiff_ssaltH1_three β x₁ x₂ τ₁ τ₂).differentiable (by norm_num) θ).hasFDerivAt
    have hfdH1 : fderiv ℝ (fun φ : E2 ↦ ssaltH1 β (φ 0) (φ 1) x₁ x₂ τ₁ τ₂) θ =
        innerSL ℝ ((β + 1) • ssaltXiVecInt β x₁ x₂ τ₁ τ₂ θ) := by
      rw [ssaltXiVecInt_def, smul_inv_smul₀ hβ1]
      exact ((InnerProductSpace.toDual ℝ E2).apply_symm_apply _).symm
    have hw : HasFDerivAt (fun φ : E2 ↦ ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t φ)
        (innerSL ℝ ((β * ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ) • ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ)) θ :=
      ((hasFDerivAt_exp_neg_mul_linExpLog β (nlA τ₁ t) (nlB τ₁ τ₂ t) (nlC1 τ₁ t)
        (nlC2 τ₁ τ₂ t) x₁ x₂ θ).congr_of_eventuallyEq (Eventually.of_forall fun φ ↦
        wrp_eq_exp_lin β x₁ x₂ τ₁ τ₂ t ht φ)).congr_fderiv
        (by rw [wrp_eq_exp_lin β x₁ x₂ τ₁ τ₂ t ht θ]; rfl)
    refine ((hH1.sub (hw.const_mul ((β + 1) / β))).congr_of_eventuallyEq (Eventually.of_forall
      fun φ ↦ ssaltDPDCriterionSingle_of_ne_zero hβ x₁ x₂ τ₁ τ₂ t φ)).congr_fderiv ?_
    rw [hfdH1, ssaltDPDScoreVec_def]; ext v; simp; field_simp [hβ]

/-- Zero population mean of the DPD estimating score:
$\mathbb{E}[\psi_\beta(T; \theta_0)] = 0$. -/
theorem integral_ssaltDPDScoreVec_eq_zero {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ1 : β + 1 ≠ 0)
    (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) :
    ∫ t, ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁]
      ∂ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ = 0 := by
  have := isProbabilityMeasure_ssaltMixedMeasure (ssaltScale_pos a₀ a₁ x₁)
    (ssaltScale_pos a₀ a₁ x₂) hτ₁ hτ₂
  simp_rw [ssaltDPDScoreVec_def]
  rw [integral_sub (integrable_const _)
      ((memLp_wrp_smul_score hτ₁ hτ₂ !₂[a₀, a₁] 1).integrable le_rfl),
    integral_const, probReal_univ, one_smul]
  have hxi := ssaltXiVecInt_eq_integral (x₁ := x₁) (x₂ := x₂) hβ1 hτ₁ hτ₂ !₂[a₀, a₁]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hxi
  rw [← hxi, sub_self]

private lemma memLp_ssaltDPDScoreVec {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂)
    (θ : E2) (p : ℝ≥0∞) :
    MemLp (fun t ↦ ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ t θ) p (μM a₀ a₁ x₁ x₂ τ₁ τ₂) := by
  have := isProbabilityMeasure_ssaltMixedMeasure (ssaltScale_pos a₀ a₁ x₁)
    (ssaltScale_pos a₀ a₁ x₂) hτ₁ hτ₂
  simp_rw [ssaltDPDScoreVec_def]; exact (memLp_const _).sub (memLp_wrp_smul_score hτ₁ hτ₂ θ p)

/-- Exact pushforward covariance matrix identity:
$\mathrm{Cov}(\psi_\beta(T; \theta_0)) = K_\beta(a_0, a_1)$. -/
theorem covMatrix_ssaltDPDScoreVec_eq {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ1 : β + 1 ≠ 0)
    (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) :
    TauCeti.covMatrix ((ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂).map
      fun t ↦ ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁]) =
      ssaltVarMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  let θ₀ : E2 := !₂[a₀, a₁]; let μ₀ := μM a₀ a₁ x₁ x₂ τ₁ τ₂
  have := isProbabilityMeasure_ssaltMixedMeasure (ssaltScale_pos a₀ a₁ x₁)
    (ssaltScale_pos a₀ a₁ x₂) hτ₁ hτ₂
  have hLp := memLp_ssaltDPDScoreVec (β := β) (a₀ := a₀) (a₁ := a₁) (x₁ := x₁) (x₂ := x₂) hτ₁ hτ₂
    θ₀ 2
  have h0i (k : Fin 2) : ∫ t, ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ t θ₀ k ∂μ₀ = 0 := by
    have h := congrArg (fun v : E2 ↦ (EuclideanSpace.proj k : D2) v)
      (integral_ssaltDPDScoreVec_eq_zero (β := β) (a₀ := a₀) (a₁ := a₁) (x₁ := x₁) (x₂ := x₂)
        hβ1 hτ₁ hτ₂)
    rw [← (EuclideanSpace.proj k : D2).integral_comp_comm (hLp.integrable one_le_two)] at h
    simpa using h
  have hxi (k : Fin 2) : ∫ t, ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ *
      ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ k ∂μ₀ = ssaltXiVecInt β x₁ x₂ τ₁ τ₂ θ₀ k := by
    have h := congrArg (fun v : E2 ↦ (EuclideanSpace.proj k : D2) v)
      (ssaltXiVecInt_eq_integral (x₁ := x₁) (x₂ := x₂) hβ1 hτ₁ hτ₂ θ₀)
    simp only [θ₀, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [← (EuclideanSpace.proj k : D2).integral_comp_comm
      ((memLp_wrp_smul_score hτ₁ hτ₂ θ₀ 1).integrable le_rfl)] at h; exact h.symm
  have hwi (k : Fin 2) : Integrable (fun t ↦ ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ *
      ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ k) μ₀ :=
    (EuclideanSpace.proj k : D2).integrable_comp
      ((memLp_wrp_smul_score hτ₁ hτ₂ θ₀ 1).integrable le_rfl)
  have hmul (t : ℝ) : ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ * ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ =
      ssaltWeightRpow (2 * β) x₁ x₂ τ₁ τ₂ t θ₀ := by
    by_cases ht : t ≤ 0
    · simp [ssaltWeightRpow_of_nonpos ht]
    · push Not at ht; simp only [wrp_eq_exp_lin _ x₁ x₂ τ₁ τ₂ t ht θ₀, ← exp_add]; congr 1; ring
  ext i j
  rw [covMatrix_map_apply hLp i j, covariance, h0i i, h0i j, ssaltVarMatrixInt_def,
    Matrix.sub_apply, ssaltInfoMatrixInt_def, Matrix.vecMulVec_apply]
  simp only [sub_zero, ssaltDPDScoreVec_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  let xi := ssaltXiVecInt β x₁ x₂ τ₁ τ₂ θ₀ i; let xj := ssaltXiVecInt β x₁ x₂ τ₁ τ₂ θ₀ j
  have h1 : Integrable (fun t ↦ xi * xj - xi * (ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ *
      ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ j)) μ₀ := (integrable_const _).sub ((hwi j).const_mul _)
  have h2 : Integrable (fun t ↦ xi * xj - xi * (ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ *
      ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ j) - xj * (ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ *
      ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ i)) μ₀ := h1.sub ((hwi i).const_mul _)
  have h3 : Integrable (fun t ↦ ssaltWeightRpow (2 * β) x₁ x₂ τ₁ τ₂ t θ₀ *
      (ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ i * ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ j)) μ₀ :=
    integrable_info_integrand hτ₁ hτ₂ i j
  change ∫ t, (xi - ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ * ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ i) *
      (xj - ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ * ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ j) ∂μ₀ =
      (∫ t, ssaltWeightRpow (2 * β) x₁ x₂ τ₁ τ₂ t θ₀ *
        (ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ i * ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ j) ∂μ₀) - xi * xj
  rw [show (fun t ↦ (xi - ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ * ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ i) *
      (xj - ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ * ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ j)) =
      fun t ↦ (xi * xj - xi * (ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ *
          ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ j) - xj * (ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ *
          ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ i)) + ssaltWeightRpow (2 * β) x₁ x₂ τ₁ τ₂ t θ₀ *
        (ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ i * ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ j) from
      funext fun t ↦ by rw [← hmul t]; ring,
    integral_add h2 h3, integral_sub h1 ((hwi i).const_mul _),
    integral_sub (integrable_const _) ((hwi j).const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_const_mul, hxi i, hxi j, sub_self, zero_sub,
    mul_comm xj xi, add_comm, ← sub_eq_add_neg]

/-- Positive semidefiniteness of the integral DPD variability matrix $K_\beta(a_0, a_1)$. -/
theorem posSemidef_ssaltVarMatrixInt {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ1 : β + 1 ≠ 0)
    (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) :
    (ssaltVarMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂).PosSemidef := by
  have := isProbabilityMeasure_ssaltMixedMeasure (ssaltScale_pos a₀ a₁ x₁)
    (ssaltScale_pos a₀ a₁ x₂) hτ₁ hτ₂
  rw [← covMatrix_ssaltDPDScoreVec_eq hβ1 hτ₁ hτ₂]
  exact posSemidef_covMatrix_map (memLp_ssaltDPDScoreVec hτ₁ hτ₂ !₂[a₀, a₁] 2)

/-- Coordinate variance of `ssaltDPDScoreVec` equals the diagonal entry of `ssaltVarMatrixInt`. -/
theorem variance_ssaltDPDScoreVec_apply_eq {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ1 : β + 1 ≠ 0)
    (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) (i : Fin 2) :
    Var[fun t ↦ ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] i;
      ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂] =
      ssaltVarMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ i i := by
  rw [← covMatrix_ssaltDPDScoreVec_eq hβ1 hτ₁ hτ₂,
    covMatrix_map_apply (memLp_ssaltDPDScoreVec hτ₁ hτ₂ !₂[a₀, a₁] 2) i i]
  exact (covariance_self ((EuclideanSpace.proj i).continuous.measurable.comp
    (measurable_ssaltDPDScoreVec ..)).aemeasurable).symm

/-- Nonnegativity of diagonal entries of `ssaltVarMatrixInt`. -/
theorem ssaltVarMatrixInt_diag_nonneg {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ1 : β + 1 ≠ 0)
    (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) (i : Fin 2) :
    0 ≤ ssaltVarMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ i i :=
  variance_ssaltDPDScoreVec_apply_eq hβ1 hτ₁ hτ₂ i ▸ variance_nonneg _ _

/-! ### 3. Exact Score Jacobian, Uniform $C^1$ Bounds, and Master MDPDE CLTs -/

private noncomputable def ssaltDPDScoreDeriv (β x₁ x₂ τ₁ τ₂ t : ℝ) (θ : E2) : L2 :=
  fderiv ℝ (ssaltXiVecInt β x₁ x₂ τ₁ τ₂) θ -
    ((β * ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ) • rank1 (ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ) +
      ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ • linExpDU (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t) x₁ x₂ θ)

private lemma hasFDerivAt_ssaltDPDScoreVec (β x₁ x₂ τ₁ τ₂ t : ℝ) (θ : E2) :
    HasFDerivAt (ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ t) (ssaltDPDScoreDeriv β x₁ x₂ τ₁ τ₂ t θ) θ := by
  have hxi :=
    ((contDiff_ssaltXiVecInt_two β x₁ x₂ τ₁ τ₂).differentiable (by norm_num) θ).hasFDerivAt
  have hw : HasFDerivAt (fun φ : E2 ↦ ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t φ •
      ssaltScoreVec x₁ x₂ τ₁ τ₂ t φ)
      ((β * ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ) • rank1 (ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ) +
        ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ • linExpDU (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t) x₁ x₂ θ) θ := by
    by_cases ht : t ≤ 0
    · exact ((hasFDerivAt_const (0 : E2) θ).congr_of_eventuallyEq (Eventually.of_forall fun φ ↦ by
        simp [ssaltWeightRpow_of_nonpos ht])).congr_fderiv (by simp [ht])
    · push Not at ht
      exact ((hasFDerivAt_exp_smul_linExpU β (nlA τ₁ t) (nlB τ₁ τ₂ t) (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t)
        x₁ x₂ θ).congr_of_eventuallyEq (Eventually.of_forall fun φ ↦ by
        rw [wrp_eq_exp_lin β x₁ x₂ τ₁ τ₂ t ht φ]; rfl)).congr_fderiv
        (by rw [wrp_eq_exp_lin β x₁ x₂ τ₁ τ₂ t ht θ]; rfl)
  exact (hxi.sub hw).congr_of_eventuallyEq
    (Eventually.of_forall fun φ ↦ by rw [ssaltDPDScoreVec_def]; rfl)

private lemma measurable_ssaltDPDScoreDeriv (β x₁ x₂ τ₁ τ₂ : ℝ) (θ : E2) :
    Measurable (fun t ↦ ssaltDPDScoreDeriv β x₁ x₂ τ₁ τ₂ t θ) := by
  obtain ⟨_, _, hc1, hc2⟩ := measurable_nl τ₁ τ₂; unfold ssaltDPDScoreDeriv linExpDU
  exact measurable_const.sub ((((measurable_ssaltWeightRpow ..).const_mul β).smul
    (continuous_rank1.measurable.comp (measurable_ssaltScoreVec ..))).add
    ((measurable_ssaltWeightRpow ..).smul
      (((hc1.neg.mul_const _).smul_const _).add ((hc2.neg.mul_const _).smul_const _))))

private lemma integrable_wrp_rank1_du {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂)
    (θ : E2) :
    Integrable (fun t ↦ ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ • rank1 (ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ))
      (μM a₀ a₁ x₁ x₂ τ₁ τ₂) ∧
    Integrable (fun t ↦ ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ •
      linExpDU (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t) x₁ x₂ θ) (μM a₀ a₁ x₁ x₂ τ₁ τ₂) := by
  obtain ⟨Mw, _, hMw⟩ := wrp_bound_on_ball β x₁ x₂ τ₁ τ₂ θ 0
  obtain ⟨Mu, _, hMu⟩ := ssaltScoreVec_bound_on_ball x₁ x₂ τ₁ τ₂ θ 0
  obtain ⟨_, _, hc1, hc2⟩ := measurable_nl τ₁ τ₂
  let C := max (exp (-sLin x₁ θ)) (exp (-sLin x₂ θ))
  have hm2 : Measurable fun t ↦ ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ •
      linExpDU (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t) x₁ x₂ θ :=
    (measurable_ssaltWeightRpow ..).smul <| by
      unfold linExpDU
      exact ((hc1.neg.mul_const _).smul_const _).add ((hc2.neg.mul_const _).smul_const _)
  refine ⟨integrable_ssaltMixedMeasure_of_bounded_on_Ioc (C := Mw * Mu ^ 2) (ssaltScale_pos ..)
    (ssaltScale_pos ..) hτ₁ hτ₂ ((measurable_ssaltWeightRpow ..).smul
      (continuous_rank1.measurable.comp (measurable_ssaltScoreVec ..))).aestronglyMeasurable
    fun t _ ↦ ?_,
    integrable_ssaltMixedMeasure_of_bounded_on_Ioc
      (C := Mw * (max |τ₁| |τ₂ - τ₁| * C * (‖rank1 (eVec x₁)‖ + ‖rank1 (eVec x₂)‖)))
      (ssaltScale_pos ..) (ssaltScale_pos ..) hτ₁ hτ₂ hm2.aestronglyMeasurable fun t _ ↦ ?_⟩
  · rw [norm_smul]
    exact mul_le_mul (hMw t θ (mem_closedBall_self le_rfl)) ((norm_rank1_le _).trans
      (sq_le_sq' (by linarith [norm_nonneg (ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ)])
        (hMu t θ (mem_closedBall_self le_rfl)))) (norm_nonneg _) (by positivity)
  · rw [norm_smul]
    exact mul_le_mul (hMw t θ (mem_closedBall_self le_rfl))
      (du_bound (le_max_left _ _) (le_max_right _ _) t) (norm_nonneg _) (by positivity)

private lemma fderiv_ssaltXiVecInt_eq_integral {β x₁ x₂ τ₁ τ₂ : ℝ} (hβ1 : β + 1 ≠ 0)
    (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) (θ : E2) :
    fderiv ℝ (ssaltXiVecInt β x₁ x₂ τ₁ τ₂) θ =
      ∫ t, ((β + 1) * ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ) • rank1 (ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ) +
        ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ • linExpDU (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t) x₁ x₂ θ
          ∂ssaltMixedMeasure (ssaltScale (θ 0) (θ 1) x₁) (ssaltScale (θ 0) (θ 1) x₂) τ₁ τ₂ := by
  let p := β + 1
  have hXi_eq : ssaltXiVecInt β x₁ x₂ τ₁ τ₂ =
      ((fun φ : E2 ↦ ∫ t in (0 : ℝ)..τ₁,
          exp (-p * linExpLog 1 0 t 0 x₁ 0 φ) • linExpU 1 0 t 0 x₁ 0 φ) +
       (fun φ : E2 ↦ ∫ t in τ₁..τ₂,
          exp (-p * linExpLog 0 1 τ₁ (t - τ₁) x₁ x₂ φ) • linExpU 0 1 τ₁ (t - τ₁) x₁ x₂ φ)) +
       (fun φ : E2 ↦ exp (-p * linExpLog 0 0 τ₁ (τ₂ - τ₁) x₁ x₂ φ) •
          linExpU 0 0 τ₁ (τ₂ - τ₁) x₁ x₂ φ) := by
    funext φ; simp only [Pi.add_apply]
    exact ssaltXiVecInt_eq_branch_sum (x₁ := x₁) (x₂ := x₂) hβ1 hτ₁ hτ₂ φ
  have hd1 := hasFDerivAt_linExpU_int (a := 1) (b := 0) (p := p) (x₁ := x₁) (x₂ := 0)
    (c₁ := fun t ↦ t) (c₂ := fun _ ↦ 0) hτ₁.le continuous_id continuous_const θ
  have hd2 := hasFDerivAt_linExpU_int (a := 0) (b := 1) (p := p) (x₁ := x₁) (x₂ := x₂)
    (c₁ := fun _ ↦ τ₁) (c₂ := fun t ↦ t - τ₁) hτ₂.le continuous_const
    (continuous_id.sub continuous_const) θ
  have hfd :=
    ((hd1.add hd2).add (hasFDerivAt_exp_smul_linExpU p 0 0 τ₁ (τ₂ - τ₁) x₁ x₂ θ)).fderiv
  obtain ⟨hi1, hi2⟩ := integrable_wrp_rank1_du (β := β) (a₀ := θ 0) (a₁ := θ 1) (x₁ := x₁)
    (x₂ := x₂) hτ₁ hτ₂ θ
  have hInt : Integrable (fun t ↦ (p * ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ) •
      rank1 (ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ) +
      ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ • linExpDU (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t) x₁ x₂ θ)
      (μM (θ 0) (θ 1) x₁ x₂ τ₁ τ₂) := by
    simp_rw [mul_smul]; exact (hi1.smul p).add hi2
  have hpa {a : ℝ} (ha : 0 < a) : a * (p * a ^ β) = p * a ^ p := by
    rw [← mul_assoc, mul_comm a p, mul_assoc, mul_rpow_add_one ha β]
  rw [hXi_eq, hfd, integral_ssaltMixedMeasure (ssaltScale_pos ..) (ssaltScale_pos ..) hτ₁ hτ₂ hInt]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine intervalIntegral_congr_Ioo hτ₁.le fun t ht0 ht1 ↦ ?_
    rw [smul_add, smul_smul, smul_smul, ssaltWeightRpow_of_mem_Ioo ht0 ht1,
      hpa (expBranchPdf_pos (ssaltScale_pos ..) _),
      mul_rpow_add_one (expBranchPdf_pos (ssaltScale_pos ..) _), rpow_pdf_eq_exp]
    simp [ssaltScoreVec, linExpU, linExpDU, nlA, nlB, nlC1, nlC2, not_le.mpr ht0, ht1]
  · refine intervalIntegral_congr_Ioo hτ₂.le fun t ht1 ht2 ↦ ?_
    rw [smul_add, smul_smul, smul_smul, ssaltWeightRpow_of_mem_Ico (lt_trans hτ₁ ht1) ht1.le ht2,
      hpa (expBranchPdf_pos (ssaltScale_pos ..) _),
      mul_rpow_add_one (expBranchPdf_pos (ssaltScale_pos ..) _), rpow_spdf_eq_exp]
    simp [ssaltScoreVec, linExpU, linExpDU, nlA, nlB, nlC1, nlC2,
      not_le.mpr (lt_trans hτ₁ ht1), not_lt.mpr ht1.le, ht2]
  · rw [smul_add, smul_smul, smul_smul, ssaltWeightRpow_of_ge_tau2 (lt_trans hτ₁ hτ₂) hτ₂.le le_rfl,
      hpa (ssaltSurvivalMass_pos ..), mul_rpow_add_one (ssaltSurvivalMass_pos ..), rpow_sm_eq_exp]
    simp [ssaltScoreVec, linExpUDeriv, linExpU, linExpDU, nlA, nlB, nlC1, nlC2,
      not_le.mpr (lt_trans hτ₁ hτ₂), not_lt.mpr hτ₂.le, neg_mul]

/-- Population Jacobian identity:
$\mathbb{E}[D_\theta \psi_\beta(T; \theta_0)] = J_\beta(a_0, a_1)$. -/
theorem integral_fderiv_ssaltDPDScoreVec_eq {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ1 : β + 1 ≠ 0)
    (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) :
    ∫ t, fderiv ℝ (ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ t) !₂[a₀, a₁]
      ∂ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂ =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂) := by
  let θ₀ : E2 := !₂[a₀, a₁]; let μ₀ := μM a₀ a₁ x₁ x₂ τ₁ τ₂
  have := isProbabilityMeasure_ssaltMixedMeasure (ssaltScale_pos a₀ a₁ x₁)
    (ssaltScale_pos a₀ a₁ x₂) hτ₁ hτ₂
  obtain ⟨h1, h2⟩ := integrable_wrp_rank1_du (β := β) (a₀ := a₀) (a₁ := a₁) (x₁ := x₁) (x₂ := x₂)
    hτ₁ hτ₂ θ₀
  have hxi := fderiv_ssaltXiVecInt_eq_integral (x₁ := x₁) (x₂ := x₂) hβ1 hτ₁ hτ₂ θ₀
  simp only [θ₀, Matrix.cons_val_zero, Matrix.cons_val_one] at hxi
  change fderiv ℝ (ssaltXiVecInt β x₁ x₂ τ₁ τ₂) θ₀ =
    ∫ t, ((β + 1) * ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀) • rank1 (ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀) +
      ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ • linExpDU (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t) x₁ x₂ θ₀ ∂μ₀ at hxi
  change ∫ t, fderiv ℝ (ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ t) θ₀ ∂μ₀ = _
  simp_rw [(hasFDerivAt_ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ _ θ₀).fderiv]
  have h1b : Integrable (fun t ↦ β • (ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ •
      rank1 (ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀))) μ₀ := h1.smul β
  have h1p : Integrable (fun t ↦ (β + 1) • (ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ •
      rank1 (ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀))) μ₀ := h1.smul (β + 1)
  have h12 : Integrable (fun t ↦ β • (ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ •
      rank1 (ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀)) +
      ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ • linExpDU (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t) x₁ x₂ θ₀) μ₀ :=
    h1b.add h2
  have hderiv_int : ∫ t, ssaltDPDScoreDeriv β x₁ x₂ τ₁ τ₂ t θ₀ ∂μ₀ =
      ∫ t, ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ • rank1 (ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀) ∂μ₀ := by
    unfold ssaltDPDScoreDeriv; simp_rw [mul_smul]
    rw [integral_sub (integrable_const _) h12, integral_const, probReal_univ, one_smul, hxi]
    simp_rw [mul_smul]
    rw [integral_add h1p h2, integral_add h1b h2, integral_smul, integral_smul,
      add_sub_add_right_eq_sub, ← sub_smul, add_sub_cancel_left, one_smul]
  rw [hderiv_int]; ext v i; rw [ContinuousLinearMap.integral_apply h1 v]
  have h1v : Integrable (fun t ↦ (ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ •
      rank1 (ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀)) v) μ₀ :=
    (ContinuousLinearMap.apply ℝ E2 v).integrable_comp h1
  change (EuclideanSpace.proj i : D2) (∫ t, (ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ •
      rank1 (ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀)) v ∂μ₀) = _
  rw [← (EuclideanSpace.proj i : D2).integral_comp_comm h1v]
  simp only [smul_apply, rank1, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply_apply,
    ssaltInfoMatrixInt_def, Fin.sum_univ_two, map_smul, smul_eq_mul]
  change (∫ t, ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ *
      ((v 0 * ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ 0 + v 1 * ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ 1) *
        ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ i) ∂μ₀) = _
  have hi0 : Integrable (fun t ↦ v 0 * (ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ *
      (ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ i * ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ 0))) μ₀ :=
    (integrable_info_integrand hτ₁ hτ₂ i 0).const_mul _
  have hi1 : Integrable (fun t ↦ v 1 * (ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ *
      (ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ i * ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ 1))) μ₀ :=
    (integrable_info_integrand hτ₁ hτ₂ i 1).const_mul _
  rw [show (fun t ↦ ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ *
      ((v 0 * ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ 0 + v 1 * ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ 1) *
        ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ i)) =
      fun t ↦ v 0 * (ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ *
        (ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ i * ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ 0)) +
        v 1 * (ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₀ *
        (ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ i * ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₀ 1)) from
      funext fun t ↦ by ring,
    integral_add hi0 hi1, integral_const_mul, integral_const_mul]
  exact congrArg₂ (· + ·) (mul_comm (v 0) _) (mul_comm (v 1) _)

private lemma bl_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E2}
    {f : ℝ → E2 → ℝ} {g : ℝ → E2 → E} {Mf Lf Mg Lg : ℝ} (hMf : 0 ≤ Mf)
    (hfM : ∀ t, ∀ θ ∈ s, |f t θ| ≤ Mf)
    (hfL : ∀ t, ∀ θ₁ ∈ s, ∀ θ₂ ∈ s, |f t θ₁ - f t θ₂| ≤ Lf * ‖θ₁ - θ₂‖)
    (hgM : ∀ t, ∀ θ ∈ s, ‖g t θ‖ ≤ Mg)
    (hgL : ∀ t, ∀ θ₁ ∈ s, ∀ θ₂ ∈ s, ‖g t θ₁ - g t θ₂‖ ≤ Lg * ‖θ₁ - θ₂‖) :
    (∀ t, ∀ θ ∈ s, ‖f t θ • g t θ‖ ≤ Mf * Mg) ∧
    (∀ t, ∀ θ₁ ∈ s, ∀ θ₂ ∈ s, ‖f t θ₁ • g t θ₁ - f t θ₂ • g t θ₂‖ ≤
      (Lf * Mg + Mf * Lg) * ‖θ₁ - θ₂‖) := by
  refine ⟨fun t θ hθ ↦ ?_, fun t θ₁ h₁ θ₂ h₂ ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul (hfM t θ hθ) (hgM t θ hθ) (norm_nonneg _) hMf
  · rw [show f t θ₁ • g t θ₁ - f t θ₂ • g t θ₂ =
        (f t θ₁ - f t θ₂) • g t θ₁ + f t θ₂ • (g t θ₁ - g t θ₂) by rw [sub_smul, smul_sub]; abel]
    calc ‖(f t θ₁ - f t θ₂) • g t θ₁ + f t θ₂ • (g t θ₁ - g t θ₂)‖
        ≤ |f t θ₁ - f t θ₂| * ‖g t θ₁‖ + |f t θ₂| * ‖g t θ₁ - g t θ₂‖ :=
          (norm_add_le _ _).trans_eq (by simp only [norm_smul, Real.norm_eq_abs])
      _ ≤ (Lf * ‖θ₁ - θ₂‖) * Mg + Mf * (Lg * ‖θ₁ - θ₂‖) :=
          add_le_add (mul_le_mul (hfL t θ₁ h₁ θ₂ h₂) (hgM t θ₁ h₁) (norm_nonneg _)
            ((abs_nonneg _).trans (hfL t θ₁ h₁ θ₂ h₂)))
            (mul_le_mul (hfM t θ₂ h₂) (hgL t θ₁ h₁ θ₂ h₂) (norm_nonneg _) hMf)
      _ = (Lf * Mg + Mf * Lg) * ‖θ₁ - θ₂‖ := by ring

private lemma exists_bound_lip_ssaltDPDScoreDeriv (β x₁ x₂ τ₁ τ₂ : ℝ) (θ₀ : E2) (R : ℝ) :
    ∃ MD LD : ℝ, 0 ≤ MD ∧ 0 ≤ LD ∧
      (∀ t, ∀ θ ∈ closedBall θ₀ R, ‖ssaltDPDScoreDeriv β x₁ x₂ τ₁ τ₂ t θ‖ ≤ MD) ∧
      (∀ t, ∀ θ₁ ∈ closedBall θ₀ R, ∀ θ₂ ∈ closedBall θ₀ R,
        ‖ssaltDPDScoreDeriv β x₁ x₂ τ₁ τ₂ t θ₁ - ssaltDPDScoreDeriv β x₁ x₂ τ₁ τ₂ t θ₂‖ ≤
          LD * ‖θ₁ - θ₂‖) := by
  have hK := isCompact_closedBall θ₀ R; have hcv := convex_closedBall θ₀ R
  have hxi1 : ContDiff ℝ 1 (fderiv ℝ (ssaltXiVecInt β x₁ x₂ τ₁ τ₂)) :=
    (contDiff_ssaltXiVecInt_two β x₁ x₂ τ₁ τ₂).fderiv_right (m := 1) (by norm_num)
  obtain ⟨Mxi₀, hMxi₀⟩ := hK.exists_bound_of_continuousOn hxi1.continuous.continuousOn
  obtain ⟨Lxi₀, hLxi₀⟩ := hK.exists_bound_of_continuousOn
    (hxi1.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨Mw, hMw0, hMw⟩ := wrp_bound_on_ball β x₁ x₂ τ₁ τ₂ θ₀ R
  obtain ⟨Mu, _, hMu⟩ := ssaltScoreVec_bound_on_ball x₁ x₂ τ₁ τ₂ θ₀ R
  obtain ⟨Ce₀, hCe₀⟩ := hK.exists_bound_of_continuousOn
    ((Real.continuous_exp.comp (sLin x₁).continuous.neg).max
      (Real.continuous_exp.comp (sLin x₂).continuous.neg)).continuousOn
  let Ce := max Ce₀ 0; let T := max |τ₁| |τ₂ - τ₁|
  have hE (θ : E2) (hθ : θ ∈ closedBall θ₀ R) : exp (-sLin x₁ θ) ≤ Ce ∧ exp (-sLin x₂ θ) ≤ Ce :=
    max_le_iff.mp ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ (hCe₀ θ hθ).trans (le_max_left _ 0)))
  have hE_lip (x : ℝ) (hx : ∀ θ ∈ closedBall θ₀ R, exp (-sLin x θ) ≤ Ce) :
      ∀ θ₁ ∈ closedBall θ₀ R, ∀ θ₂ ∈ closedBall θ₀ R,
        |exp (-sLin x θ₁) - exp (-sLin x θ₂)| ≤ (Ce * ‖sLin x‖) * ‖θ₁ - θ₂‖ := fun θ₁ h₁ θ₂ h₂ ↦ by
    rw [← Real.norm_eq_abs]
    exact hcv.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun θ _ ↦ ((Real.hasDerivAt_exp
      (-sLin x θ)).comp_hasFDerivAt θ (sLin x).hasFDerivAt.neg).hasFDerivWithinAt) (fun θ hθ ↦ by
      rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hx θ hθ) (norm_nonneg _)) h₂ h₁
  let Mdu := T * Ce * (‖rank1 (eVec x₁)‖ + ‖rank1 (eVec x₂)‖)
  let Ldu := T * Ce * (‖sLin x₁‖ * ‖rank1 (eVec x₁)‖ + ‖sLin x₂‖ * ‖rank1 (eVec x₂)‖)
  have hduM (t : ℝ) (θ : E2) (hθ : θ ∈ closedBall θ₀ R) :
      ‖linExpDU (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t) x₁ x₂ θ‖ ≤ Mdu :=
    du_bound (hE θ hθ).1 (hE θ hθ).2 t
  have hduL (t : ℝ) (θ₁ : E2) (h₁ : θ₁ ∈ closedBall θ₀ R) (θ₂ : E2) (h₂ : θ₂ ∈ closedBall θ₀ R) :
      ‖linExpDU (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t) x₁ x₂ θ₁ -
        linExpDU (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t) x₁ x₂ θ₂‖ ≤ Ldu * ‖θ₁ - θ₂‖ := by
    obtain ⟨_, _, hc1, hc2⟩ := nl_bounds τ₁ τ₂ t
    rw [show linExpDU (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t) x₁ x₂ θ₁ -
        linExpDU (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t) x₁ x₂ θ₂ =
        (-nlC1 τ₁ t * (exp (-sLin x₁ θ₁) - exp (-sLin x₁ θ₂))) • rank1 (eVec x₁) +
        (-nlC2 τ₁ τ₂ t * (exp (-sLin x₂ θ₁) - exp (-sLin x₂ θ₂))) • rank1 (eVec x₂) by
      unfold linExpDU; simp only [mul_sub, sub_smul]; abel]
    refine (norm_add_le _ _).trans ?_; simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul hc1 (hE_lip x₁ (fun θ h ↦ (hE θ h).1) θ₁ h₁ θ₂
        h₂) (abs_nonneg _) (by positivity)) (norm_nonneg (rank1 (eVec x₁))),
      mul_le_mul_of_nonneg_right (mul_le_mul hc2 (hE_lip x₂ (fun θ h ↦ (hE θ h).2) θ₁ h₁ θ₂ h₂)
        (abs_nonneg _) (by positivity)) (norm_nonneg (rank1 (eVec x₂)))]
  have hwL (t : ℝ) (θ₁ : E2) (h₁ : θ₁ ∈ closedBall θ₀ R) (θ₂ : E2) (h₂ : θ₂ ∈ closedBall θ₀ R) :
      |ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₁ - ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₂| ≤
        (|β| * Mw * Mu) * ‖θ₁ - θ₂‖ := by
    by_cases ht : t ≤ 0
    · rw [ssaltWeightRpow_of_nonpos ht, ssaltWeightRpow_of_nonpos ht, sub_self, abs_zero]
      positivity
    · push Not at ht; rw [← Real.norm_eq_abs]
      refine hcv.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun θ _ ↦
        ((hasFDerivAt_exp_neg_mul_linExpLog β (nlA τ₁ t) (nlB τ₁ τ₂ t) (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t)
          x₁ x₂ θ).congr_of_eventuallyEq (Eventually.of_forall fun φ ↦
          wrp_eq_exp_lin β x₁ x₂ τ₁ τ₂ t ht φ)).hasFDerivWithinAt) (fun θ hθ ↦ ?_) h₂ h₁
      rw [← wrp_eq_exp_lin β x₁ x₂ τ₁ τ₂ t ht θ]
      have hnorm : ‖innerSL ℝ ((β * ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ) •
          ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ)‖ ≤
          ‖(β * ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ) • ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
          rw [innerSL_apply_apply, Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
      refine hnorm.trans ?_; rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le (hMw t θ hθ))
        (abs_nonneg _)) (hMu t θ hθ) (norm_nonneg _) (by positivity)
  have huL (t : ℝ) (θ₁ : E2) (h₁ : θ₁ ∈ closedBall θ₀ R) (θ₂ : E2) (h₂ : θ₂ ∈ closedBall θ₀ R) :
      ‖ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₁ - ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₂‖ ≤ Mdu * ‖θ₁ - θ₂‖ :=
    hcv.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun θ _ ↦
      (hasFDerivAt_linExpU (nlA τ₁ t) (nlB τ₁ τ₂ t) (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t) x₁ x₂
        θ).hasFDerivWithinAt) (fun θ hθ ↦ hduM t θ hθ) h₂ h₁
  obtain ⟨hT1M, hT1L⟩ := bl_smul (s := closedBall θ₀ R)
    (f := fun t θ ↦ β * ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ)
    (g := fun t θ ↦ rank1 (ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ))
    (Mf := |β| * Mw) (Lf := |β| * (|β| * Mw * Mu)) (Mg := Mu ^ 2) (Lg := 2 * Mu * Mdu)
    (by positivity)
    (fun t θ hθ ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le (hMw t θ hθ))
        (abs_nonneg _))
    (fun t θ₁ h₁ θ₂ h₂ ↦ by
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hwL t θ₁ h₁ θ₂ h₂) (abs_nonneg _))
    (fun t θ hθ ↦ (norm_rank1_le _).trans (sq_le_sq' (by linarith [norm_nonneg (ssaltScoreVec x₁ x₂
      τ₁ τ₂ t θ)]) (hMu t θ hθ)))
    (fun t θ₁ h₁ θ₂ h₂ ↦ (norm_rank1_sub_le _ _).trans ((mul_le_mul (add_le_add (hMu t θ₁ h₁)
      (hMu t θ₂ h₂)) (huL t θ₁ h₁ θ₂ h₂) (norm_nonneg _) (by positivity)).trans_eq (by ring)))
  obtain ⟨hT2M, hT2L⟩ := bl_smul (s := closedBall θ₀ R)
    (f := fun t θ ↦ ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ)
    (g := fun t θ ↦ linExpDU (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t) x₁ x₂ θ)
    (Mf := Mw) (Lf := |β| * Mw * Mu) (Mg := Mdu) (Lg := Ldu)
    hMw0 (fun t θ hθ ↦ (Real.norm_eq_abs _).symm.trans_le (hMw t θ hθ)) hwL hduM hduL
  refine ⟨max Mxi₀ 0 + (|β| * Mw * Mu ^ 2 + Mw * Mdu),
    max Lxi₀ 0 + ((|β| * (|β| * Mw * Mu) * Mu ^ 2 + |β| * Mw * (2 * Mu * Mdu)) +
      (|β| * Mw * Mu * Mdu + Mw * Ldu)), by positivity, by positivity, fun t θ hθ ↦ ?_,
    fun t θ₁ h₁ θ₂ h₂ ↦ ?_⟩
  · unfold ssaltDPDScoreDeriv
    exact (norm_sub_le _ _).trans (add_le_add ((hMxi₀ θ hθ).trans (le_max_left _ _))
      ((norm_add_le _ _).trans (add_le_add (hT1M t θ hθ) (hT2M t θ hθ))))
  · have hxiL := hcv.norm_image_sub_le_of_norm_fderiv_le
      (fun θ _ ↦ hxi1.differentiable one_ne_zero θ)
      (fun θ hθ ↦ (hLxi₀ θ hθ).trans (le_max_left Lxi₀ 0)) h₂ h₁
    have hsplit : ssaltDPDScoreDeriv β x₁ x₂ τ₁ τ₂ t θ₁ - ssaltDPDScoreDeriv β x₁ x₂ τ₁ τ₂ t θ₂ =
        (fderiv ℝ (ssaltXiVecInt β x₁ x₂ τ₁ τ₂) θ₁ - fderiv ℝ (ssaltXiVecInt β x₁ x₂ τ₁ τ₂) θ₂) -
        (((β * ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₁) • rank1 (ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₁) -
          (β * ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₂) • rank1 (ssaltScoreVec x₁ x₂ τ₁ τ₂ t θ₂)) +
          (ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₁ • linExpDU (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t) x₁ x₂ θ₁ -
          ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ₂ • linExpDU (nlC1 τ₁ t) (nlC2 τ₁ τ₂ t) x₁ x₂ θ₂)) := by
      unfold ssaltDPDScoreDeriv; abel
    rw [hsplit]
    exact (norm_sub_le _ _).trans ((add_le_add hxiL ((norm_add_le _ _).trans
      (add_le_add (hT1L t θ₁ h₁ θ₂ h₂) (hT2L t θ₁ h₁ θ₂ h₂)))).trans_eq (by ring))

/-- **Master joint SSALT MDPDE asymptotic normality theorem** (Theorem 1 / integral formulation):
$\sqrt{N}(\hat{\theta}_N -
  \theta_0) \xrightarrow{d} \mathcal{N}_2(0, J_\beta^{-1} K_\beta J_\beta^{-\top})$. -/
theorem tendstoInDistribution_ssaltDPDE_joint_int {Ω Ω'' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} {D₀ : Set (EuclideanSpace ℝ (Fin 2))}
    {T : ℕ → Ω → ℝ} {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    {W : Ω'' → EuclideanSpace ℝ (Fin 2)} (hβ : 0 ≤ β) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂)
    (hx : x₁ ≠ x₂) (hJ : IsUnit (ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂).det)
    (hD₀ : IsCompact D₀) (hθ₀_int : !₂[a₀, a₁] ∈ interior D₀) (hindep : iIndepFun T P)
    (hlaw : ∀ k, HasLaw (T k) (ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂)
      τ₁ τ₂) P)
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) P) (hθ_in : ∀ N ω, θ_hat N ω ∈ D₀)
    (hθ_min : ∀ (N : ℕ) ω, IsMinOn (fun θ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (T k ω) θ) D₀ (θ_hat N ω))
    (hW : HasLaw W (multivariateGaussian 0 ((ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹ *
      ssaltVarMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ *
      (ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂)⁻¹.transpose)) P'') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - !₂[a₀, a₁])) atTop W
      (fun _ ↦ P) P'' := by
  let θ₀ : E2 := !₂[a₀, a₁]; let μ₀ := μM a₀ a₁ x₁ x₂ τ₁ τ₂; have hβ1 : β + 1 ≠ 0 := by linarith
  obtain ⟨R, hsub⟩ := hD₀.isBounded.subset_closedBall θ₀
  obtain ⟨Mm, _, hMm⟩ := exists_bound_ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ θ₀ R
  obtain ⟨Lm, _, hLm⟩ := exists_lipschitz_ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ θ₀ R
  obtain ⟨MD, LD, _, _, hMD, hLD⟩ := exists_bound_lip_ssaltDPDScoreDeriv β x₁ x₂ τ₁ τ₂ θ₀ R
  have hident : ∀ k, IdentDistrib (T k) (T 0) P P := fun k ↦
    ⟨(hlaw k).aemeasurable, (hlaw 0).aemeasurable, (hlaw k).map_eq.trans (hlaw 0).map_eq.symm⟩
  have hT0m := (hlaw 0).aemeasurable
  have hint_m (θ : E2) : ∫ ω, ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (T 0 ω) θ ∂P =
      ∫ t, ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t θ ∂μ₀ := by
    dsimp only [μ₀, μM]
    rw [← (hlaw 0).map_eq,
      integral_map hT0m (measurable_ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ θ).aestronglyMeasurable]
  exact tendsto_huber_sandwich_c1_iid_of_isMinOn
    (m := ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂) (ψ := ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂)
    (Dψ := ssaltDPDScoreDeriv β x₁ x₂ τ₁ τ₂) (c := β + 1) hD₀ hθ₀_int hindep hident
    (fun θ _ ↦ measurable_ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ θ)
    (fun t θ hθ ↦ by simpa only [Real.norm_eq_abs] using hMm t θ (hsub hθ))
    (fun t θ₁ h₁ θ₂ h₂ ↦ by
      simpa only [Real.norm_eq_abs, dist_eq_norm] using hLm t θ₁ θ₂ (hsub h₁) (hsub h₂))
    (fun θ _ hne ↦ by
      rw [hint_m θ₀, hint_m θ]; exact strictMin_integral_ssaltDPDCriterionSingle hβ hτ₁ hτ hx hne)
    (fun k ↦ (ae_of_ae_map (hlaw k).aemeasurable (by
      rw [(hlaw k).map_eq]; exact ae_pos_ssaltMixedMeasure hτ₁.le hτ)).mono fun ω ht θ _ ↦
      hasFDerivAt_ssaltDPDCriterionSingle_eq_score hβ1 hτ₁ hτ ht θ)
    hβ1 (fun t θ _ ↦ hasFDerivAt_ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ t θ)
    (fun θ _ ↦ measurable_ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ θ)
    (fun θ _ ↦ measurable_ssaltDPDScoreDeriv β x₁ x₂ τ₁ τ₂ θ)
    ((memLp_map_measure_iff (measurable_ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ θ₀).aestronglyMeasurable
      hT0m).mp ((hlaw 0).map_eq.symm ▸ memLp_ssaltDPDScoreVec hτ₁ hτ θ₀ 2))
    (fun t θ hθ ↦ hMD t θ (hsub hθ)) (fun t θ₁ h₁ θ₂ h₂ ↦ hLD t θ₁ (hsub h₁) θ₂ (hsub h₂))
    (by rw [← integral_map hT0m (measurable_ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ θ₀).aestronglyMeasurable,
          (hlaw 0).map_eq]; exact integral_ssaltDPDScoreVec_eq_zero hβ1 hτ₁ hτ)
    hJ
    (by rw [← integral_map hT0m
              (measurable_ssaltDPDScoreDeriv β x₁ x₂ τ₁ τ₂ θ₀).aestronglyMeasurable,
          (hlaw 0).map_eq]
        have h := integral_fderiv_ssaltDPDScoreVec_eq (β := β) (a₀ := a₀) (a₁ := a₁) (x₁ := x₁)
          (x₂ := x₂) hβ1 hτ₁ hτ
        change ∫ t, fderiv ℝ (ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ t) θ₀ ∂μ₀ = _ at h
        simp_rw [(hasFDerivAt_ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ _ θ₀).fderiv] at h; exact h)
    (by rw [show (fun ω ↦ ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ (T 0 ω) θ₀) =
            (fun t ↦ ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ t θ₀) ∘ T 0 from rfl,
          ← AEMeasurable.map_map_of_aemeasurable
            (measurable_ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ θ₀).aemeasurable hT0m, (hlaw 0).map_eq]
        exact covMatrix_ssaltDPDScoreVec_eq hβ1 hτ₁ hτ)
    hθ_meas hθ_in (fun N ω ↦ by simpa only [smul_eq_mul] using hθ_min N ω) hW

private lemma tendstoInDistribution_ssaltDPDE_marginal_int {Ω Ω'' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {β a₀ a₁ x₁ x₂ τ₁ τ₂ aᵢ : ℝ} {i : Fin 2} {γ : ℝ → E2} {eᵢ : E2}
    {D₀ : Set ℝ} {T : ℕ → Ω → ℝ} {a_hat : ℕ → Ω → ℝ} {W : Ω'' → ℝ}
    (hβ : 0 ≤ β) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂)
    (hJ : 0 < ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ i i) (hD₀ : IsCompact D₀)
    (haᵢ_int : aᵢ ∈ interior D₀) (hindep : iIndepFun T P)
    (hlaw : ∀ k, HasLaw (T k) (μM a₀ a₁ x₁ x₂ τ₁ τ₂) P)
    (hγ_at : γ aᵢ = !₂[a₀, a₁]) (hγ_deriv : ∀ b, HasDerivAt γ eᵢ b)
    (hγ_norm : ∀ b₁ b₂, ‖γ b₁ - γ b₂‖ = |b₁ - b₂|) (heᵢ_norm : ‖eᵢ‖ = 1)
    (heᵢ_inner : ∀ v : E2, ⟪v, eᵢ⟫ = v i)
    (heᵢ_mat : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, (Matrix.toEuclideanCLM (𝕜 := ℝ) M eᵢ) i = M i i)
    (hstrict : ∀ b, b ≠ aᵢ →
      ∫ t, ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] ∂μM a₀ a₁ x₁ x₂ τ₁ τ₂ <
      ∫ t, ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t (γ b) ∂μM a₀ a₁ x₁ x₂ τ₁ τ₂)
    (ha_meas : ∀ N, AEMeasurable (a_hat N) P) (ha_in : ∀ N ω, a_hat N ω ∈ D₀)
    (ha_min : ∀ (N : ℕ) ω, IsMinOn (fun b ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (T k ω) (γ b)) D₀ (a_hat N ω))
    (hW : HasLaw W (gaussianReal 0 (Real.toNNReal
      ((ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ i i)⁻¹ *
        ssaltVarMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ i i *
        (ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ i i)⁻¹))) P'') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) * (a_hat N ω - aᵢ)) atTop W
      (fun _ ↦ P) P'' := by
  let θ₀ : E2 := !₂[a₀, a₁]; let μ₀ := μM a₀ a₁ x₁ x₂ τ₁ τ₂; have hβ1 : β + 1 ≠ 0 := by linarith
  have := isProbabilityMeasure_ssaltMixedMeasure (ssaltScale_pos a₀ a₁ x₁)
    (ssaltScale_pos a₀ a₁ x₂) hτ₁ hτ
  obtain ⟨R, hsub⟩ := hD₀.isBounded.subset_closedBall aᵢ
  have hsub2 {b : ℝ} (hb : b ∈ D₀) : γ b ∈ closedBall θ₀ R := by
    have h := hsub hb; simp only [mem_closedBall, dist_eq_norm, Real.norm_eq_abs] at h ⊢
    dsimp only [θ₀]; rwa [← hγ_at, hγ_norm]
  obtain ⟨Mm, _, hMm⟩ := exists_bound_ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ θ₀ R
  obtain ⟨Lm, _, hLm⟩ := exists_lipschitz_ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ θ₀ R
  obtain ⟨MD, LD, _, _, hMD, hLD⟩ := exists_bound_lip_ssaltDPDScoreDeriv β x₁ x₂ τ₁ τ₂ θ₀ R
  let mᵢ : ℝ → ℝ → ℝ := fun t b ↦ ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t (γ b)
  let ψᵢ : ℝ → ℝ → ℝ := fun t b ↦ ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ t (γ b) i
  let dψᵢ : ℝ → ℝ → ℝ := fun t b ↦ (ssaltDPDScoreDeriv β x₁ x₂ τ₁ τ₂ t (γ b) eᵢ) i
  have hident : ∀ k, IdentDistrib (T k) (T 0) P P := fun k ↦
    ⟨(hlaw k).aemeasurable, (hlaw 0).aemeasurable, (hlaw k).map_eq.trans (hlaw 0).map_eq.symm⟩
  have hT0m := (hlaw 0).aemeasurable
  have hint_m (b : ℝ) : ∫ ω, mᵢ (T 0 ω) b ∂P = ∫ t, mᵢ t b ∂μ₀ := by
    dsimp only [μ₀]; rw [← (hlaw 0).map_eq, integral_map hT0m
      (measurable_ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (γ b)).aestronglyMeasurable]
  have hψ_meas (b : ℝ) : Measurable (fun t ↦ ψᵢ t b) :=
    (EuclideanSpace.proj i).continuous.measurable.comp
      (measurable_ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ (γ b))
  have hdψ_meas (b : ℝ) : Measurable (fun t ↦ dψᵢ t b) :=
    ((EuclideanSpace.proj i).continuous.measurable.comp
      ((ContinuousLinearMap.apply ℝ E2 eᵢ).continuous.measurable)).comp
      (measurable_ssaltDPDScoreDeriv β x₁ x₂ τ₁ τ₂ (γ b))
  have hψ_memLp : MemLp (fun ω ↦ ψᵢ (T 0 ω) aᵢ) 2 P := by
    refine (memLp_map_measure_iff (hψ_meas aᵢ).aestronglyMeasurable hT0m).mp ?_
    rw [(hlaw 0).map_eq]; simp only [ψᵢ, hγ_at]
    exact (EuclideanSpace.proj i : D2).comp_memLp' (memLp_ssaltDPDScoreVec hτ₁ hτ θ₀ 2)
  have hΨ0 : ∫ ω, ψᵢ (T 0 ω) aᵢ ∂P = 0 := by
    rw [← integral_map hT0m (hψ_meas aᵢ).aestronglyMeasurable, (hlaw 0).map_eq]
    have h := congrArg (fun v : E2 ↦ (EuclideanSpace.proj i : D2) v)
      (integral_ssaltDPDScoreVec_eq_zero (β := β) (a₀ := a₀) (a₁ := a₁) (x₁ := x₁) (x₂ := x₂)
        hβ1 hτ₁ hτ)
    rw [← (EuclideanSpace.proj i : D2).integral_comp_comm
      ((memLp_ssaltDPDScoreVec (a₀ := a₀) (a₁ := a₁) hτ₁ hτ θ₀ 1).integrable le_rfl)] at h
    simpa [ψᵢ, hγ_at] using h
  have hJ_eq : ∫ ω, dψᵢ (T 0 ω) aᵢ ∂P = ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ i i := by
    rw [← integral_map hT0m (hdψ_meas aᵢ).aestronglyMeasurable, (hlaw 0).map_eq]
    have hθ₀B : θ₀ ∈ closedBall θ₀ R := by
      simpa only [θ₀, ← hγ_at] using hsub2 (interior_subset haᵢ_int)
    have hintD : Integrable (fun t ↦ ssaltDPDScoreDeriv β x₁ x₂ τ₁ τ₂ t θ₀) μ₀ :=
      integrable_ssaltMixedMeasure_of_bounded_on_Ioc (ssaltScale_pos ..) (ssaltScale_pos ..) hτ₁ hτ
        (measurable_ssaltDPDScoreDeriv β x₁ x₂ τ₁ τ₂ θ₀).aestronglyMeasurable
        fun t _ ↦ hMD t θ₀ hθ₀B
    have h := congrArg (fun L : L2 ↦ (L eᵢ) i)
      (integral_fderiv_ssaltDPDScoreVec_eq (β := β) (a₀ := a₀) (a₁ := a₁) (x₁ := x₁) (x₂ := x₂)
        hβ1 hτ₁ hτ)
    change ((∫ t, fderiv ℝ (ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ t) θ₀ ∂μ₀) eᵢ) i = _ at h
    simp_rw [(hasFDerivAt_ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ _ θ₀).fderiv] at h
    rw [ContinuousLinearMap.integral_apply hintD eᵢ, heᵢ_mat] at h
    have hv := ((EuclideanSpace.proj i : D2).integral_comp_comm
      ((ContinuousLinearMap.apply ℝ E2 eᵢ).integrable_comp hintD)).symm
    simpa [dψᵢ, hγ_at] using hv.symm.trans h
  have hK_eq : Var[fun ω ↦ ψᵢ (T 0 ω) aᵢ; P] = ssaltVarMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ i i := by
    rw [show (fun ω ↦ ψᵢ (T 0 ω) aᵢ) = (fun t ↦ ψᵢ t aᵢ) ∘ T 0 from rfl,
      ← variance_map (hψ_meas aᵢ).aemeasurable hT0m, (hlaw 0).map_eq]
    simpa [ψᵢ, hγ_at] using variance_ssaltDPDScoreVec_apply_eq hβ1 hτ₁ hτ i
  exact tendsto_scalar_huber_sandwich_c1_iid_of_isMinOn (m := mᵢ) (ψ := ψᵢ) (dψ := dψᵢ)
    (c := β + 1) (Lm := Lm) (Mm := Mm) (LD := LD) (MD := MD) hD₀ haᵢ_int hindep hident
    (fun b _ ↦ measurable_ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (γ b))
    (fun t b hb ↦ by simpa only [Real.norm_eq_abs] using hMm t (γ b) (hsub2 hb))
    (fun t b₁ h₁ b₂ h₂ ↦ by
      simpa only [Real.norm_eq_abs, dist_eq_norm, hγ_norm] using
        hLm t (γ b₁) (γ b₂) (hsub2 h₁) (hsub2 h₂))
    (fun b _ hne ↦ by rw [hint_m aᵢ, hint_m b]; simpa [mᵢ, hγ_at] using hstrict b hne)
    (fun k ↦ (ae_of_ae_map (hlaw k).aemeasurable (by
      rw [(hlaw k).map_eq]; exact ae_pos_ssaltMixedMeasure hτ₁.le hτ)).mono fun ω ht b _ ↦ by
      have hd := (hasFDerivAt_ssaltDPDCriterionSingle_eq_score (x₁ := x₁) (x₂ := x₂) hβ1 hτ₁ hτ ht
        (γ b)).comp_hasDerivAt b (hγ_deriv b)
      exact hd.congr_deriv (by rw [innerSL_apply_apply, real_inner_smul_left, heᵢ_inner]))
    hβ1
    (fun t b _ ↦ ((EuclideanSpace.proj i : D2).hasFDerivAt.comp (γ b)
      (hasFDerivAt_ssaltDPDScoreVec β x₁ x₂ τ₁ τ₂ t (γ b))).comp_hasDerivAt b (hγ_deriv b))
    (fun b _ ↦ hψ_meas b) (fun b _ ↦ hdψ_meas b) hψ_memLp
    (fun t b hb ↦ ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ i)).trans
      (((ssaltDPDScoreDeriv β x₁ x₂ τ₁ τ₂ t (γ b)).le_opNorm eᵢ).trans
        (by rw [heᵢ_norm, mul_one]; exact hMD t (γ b) (hsub2 hb))))
    (fun t b₁ h₁ b₂ h₂ ↦ ((Real.norm_eq_abs _).symm.trans_le
      (PiLp.norm_apply_le ((ssaltDPDScoreDeriv β x₁ x₂ τ₁ τ₂ t (γ b₁) -
        ssaltDPDScoreDeriv β x₁ x₂ τ₁ τ₂ t (γ b₂)) eᵢ) i)).trans
      ((ContinuousLinearMap.le_opNorm _ eᵢ).trans
        (by rw [heᵢ_norm, mul_one, ← hγ_norm b₁ b₂]
            exact hLD t (γ b₁) (hsub2 h₁) (γ b₂) (hsub2 h₂))))
    hΨ0 hJ hJ_eq hK_eq ha_meas ha_in (fun N ω ↦ by simpa only [smul_eq_mul] using ha_min N ω) hW

/-- **Master marginal SSALT MDPDE asymptotic normality theorem for $a_0$** (known $a_1$):
$\sqrt{N}(\hat{a}_{0,N} - a_0) \xrightarrow{d} \mathcal{N}(0, (J_{\beta,00})^{-2} K_{\beta,00})$. -/
theorem tendstoInDistribution_ssaltDPDE_a0_int {Ω Ω'' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} {D₀ : Set ℝ} {T : ℕ → Ω → ℝ}
    {a0_hat : ℕ → Ω → ℝ} {W : Ω'' → ℝ} (hβ : 0 ≤ β) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂)
    (hJ : 0 < ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ 0 0) (hD₀ : IsCompact D₀)
    (ha₀_int : a₀ ∈ interior D₀) (hindep : iIndepFun T P)
    (hlaw : ∀ k, HasLaw (T k) (ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂)
      τ₁ τ₂) P)
    (ha0_meas : ∀ N, AEMeasurable (a0_hat N) P) (ha0_in : ∀ N ω, a0_hat N ω ∈ D₀)
    (ha0_min : ∀ (N : ℕ) ω, IsMinOn (fun b₀ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (T k ω) !₂[b₀, a₁]) D₀ (a0_hat N ω))
    (hW : HasLaw W (gaussianReal 0 (Real.toNNReal
      ((ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ 0 0)⁻¹ *
        ssaltVarMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ 0 0 *
        (ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ 0 0)⁻¹))) P'') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) * (a0_hat N ω - a₀)) atTop W
      (fun _ ↦ P) P'' :=
  tendstoInDistribution_ssaltDPDE_marginal_int (i := 0) (γ := fun b₀ ↦ !₂[b₀, a₁]) (eᵢ := !₂[1, 0])
    hβ hτ₁ hτ hJ hD₀ ha₀_int hindep hlaw rfl
    (fun b₀ ↦ by
      rw [show (fun b ↦ (!₂[b, a₁] : E2)) = fun b ↦ b • (!₂[1, 0] : E2) + !₂[0, a₁] by
        ext b k; fin_cases k <;> simp]
      simpa using ((hasDerivAt_id b₀).smul_const (!₂[1, 0] : E2)).add_const (!₂[0, a₁] : E2))
    (fun b₁ b₂ ↦ by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs])
    (by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two])
    (fun v ↦ by simp [PiLp.inner_apply, Fin.sum_univ_two])
    (fun M ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (fun _ hne ↦ strictMin_integral_ssaltDPDCriterionSingle_a0 hβ hτ₁ hτ hne)
    ha0_meas ha0_in ha0_min hW

/-- **Master marginal SSALT MDPDE asymptotic normality theorem for $a_1$** (known $a_0$):
$\sqrt{N}(\hat{a}_{1,N} - a_1) \xrightarrow{d} \mathcal{N}(0, (J_{\beta,11})^{-2} K_{\beta,11})$. -/
theorem tendstoInDistribution_ssaltDPDE_a1_int {Ω Ω'' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} {D₀ : Set ℝ} {T : ℕ → Ω → ℝ}
    {a1_hat : ℕ → Ω → ℝ} {W : Ω'' → ℝ} (hβ : 0 ≤ β) (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂)
    (hx : x₁ ≠ 0 ∨ x₂ ≠ 0) (hJ : 0 < ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ 1 1)
    (hD₀ : IsCompact D₀) (ha₁_int : a₁ ∈ interior D₀) (hindep : iIndepFun T P)
    (hlaw : ∀ k, HasLaw (T k) (ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂)
      τ₁ τ₂) P)
    (ha1_meas : ∀ N, AEMeasurable (a1_hat N) P) (ha1_in : ∀ N ω, a1_hat N ω ∈ D₀)
    (ha1_min : ∀ (N : ℕ) ω, IsMinOn (fun b₁ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (T k ω) !₂[a₀, b₁]) D₀ (a1_hat N ω))
    (hW : HasLaw W (gaussianReal 0 (Real.toNNReal
      ((ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ 1 1)⁻¹ *
        ssaltVarMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ 1 1 *
        (ssaltInfoMatrixInt β a₀ a₁ x₁ x₂ τ₁ τ₂ 1 1)⁻¹))) P'') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) * (a1_hat N ω - a₁)) atTop W
      (fun _ ↦ P) P'' :=
  tendstoInDistribution_ssaltDPDE_marginal_int (i := 1) (γ := fun b₁ ↦ !₂[a₀, b₁]) (eᵢ := !₂[0, 1])
    hβ hτ₁ hτ hJ hD₀ ha₁_int hindep hlaw rfl
    (fun b₁ ↦ by
      rw [show (fun b ↦ (!₂[a₀, b] : E2)) = fun b ↦ b • (!₂[0, 1] : E2) + !₂[a₀, 0] by
        ext b k; fin_cases k <;> simp]
      simpa using ((hasDerivAt_id b₁).smul_const (!₂[0, 1] : E2)).add_const (!₂[a₀, 0] : E2))
    (fun b₁ b₂ ↦ by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs])
    (by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two])
    (fun v ↦ by simp [PiLp.inner_apply, Fin.sum_univ_two])
    (fun M ↦ by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (fun _ hne ↦ strictMin_integral_ssaltDPDCriterionSingle_a1 hβ hτ₁ hτ hx hne)
    ha1_meas ha1_in ha1_min hW

end Papers.arxiv_2506_04445

end
