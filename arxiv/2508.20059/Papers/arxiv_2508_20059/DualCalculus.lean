module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Le Corre, Julien Cardinal, Ana
   Bušić, "Moment Constrained Optimal Transport for Thermostatically Controlled Loads",
   arXiv:2508.20059, https://arxiv.org/abs/2508.20059. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20059.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Basic

import all Papers.arxiv_2508_20059.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Regularized Dual Calculus for MCOT-C

Convexity, Fréchet gradient and conditional-covariance Hessian formulas, `C^1` regularity, and
strict convexity on `\mathbb{R}_{\ge 0}^A` for `\mathcal{J}(\zeta)` (Section 3.3, Proposition 2,
Eq. `\eqref{e:GradHessRegCov}`).
-/

public section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2508_20059

variable {𝒳 𝒳₀ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒳₀] {A : ℕ}

/-- Integral representation `\int \varepsilon^{-1} B_{\varepsilon\zeta,\varepsilon}(x) \, d\mu_1`
of `\mathcal{J}`. -/
@[expose] noncomputable def rescaledDualIntegral (initState : 𝒳 → 𝒳₀) (μ₁ μ₂ : Measure 𝒳)
    (c : 𝒳 × 𝒳 → ℝ) (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (zeta : Fin A → ℝ) : ℝ :=
  ∫ x, ε⁻¹ * regLogMGF initState μ₂ c f ε (fun a ↦ ε * zeta a) x ∂μ₁

/-- Fréchet derivative `\nabla \mathcal{J}(\zeta)` acting on `v : Fin A → ℝ` by
`-\int \langle v, f(y) \rangle \, d\mu^{\varepsilon\zeta}(y)`. -/
@[expose] noncomputable def rescaledDualGrad (initState : 𝒳 → 𝒳₀) (μ₁ μ₂ : Measure 𝒳)
    (c : 𝒳 × 𝒳 → ℝ) (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (zeta : Fin A → ℝ) : (Fin A → ℝ) →L[ℝ] ℝ :=
  ∑ a : Fin A, (-∫ y, f y a ∂(gibbsMarginal initState μ₁ μ₂ c f ε (fun a ↦ ε * zeta a))) •
    ContinuousLinearMap.proj a

/-- Conditional feature covariance bilinear form. -/
@[expose] noncomputable def rescaledDualHessian (initState : 𝒳 → 𝒳₀) (μ₁ μ₂ : Measure 𝒳)
    (c : 𝒳 × 𝒳 → ℝ) (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (zeta u v : Fin A → ℝ) : ℝ :=
  ∫ x, (∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator (fun y' ↦ Real.exp
    (gibbsLogRatio initState μ₂ c f ε (fun a ↦ ε * zeta a) x y') * (∑ a, u a * f y' a) *
    (∑ a, v a * f y' a))) y ∂μ₂ - (∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator
    (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε (fun a ↦ ε * zeta a) x y') *
    (∑ a, u a * f y' a))) y ∂μ₂) * (∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator
    (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε (fun a ↦ ε * zeta a) x y') *
    (∑ a, v a * f y' a))) y ∂μ₂)) ∂μ₁

/-- Second Fréchet derivative `\nabla^2 \mathcal{J}(\zeta)` as a bilinear continuous map. -/
@[expose] noncomputable def rescaledDualHessianCLM (initState : 𝒳 → 𝒳₀) (μ₁ μ₂ : Measure 𝒳)
    (c : 𝒳 × 𝒳 → ℝ) (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (zeta : Fin A → ℝ) :
    (Fin A → ℝ) →L[ℝ] ((Fin A → ℝ) →L[ℝ] ℝ) :=
  ∑ a : Fin A, (ContinuousLinearMap.proj (R := ℝ) a).smulRight (∑ b : Fin A, rescaledDualHessian
    initState μ₁ μ₂ c f ε zeta (Pi.single a 1) (Pi.single b 1) • ContinuousLinearMap.proj b)

omit [MeasurableSpace 𝒳₀] in
/-- Unfolding equation for `rescaledDualIntegral`. -/
theorem rescaledDualIntegral_def (initState : 𝒳 → 𝒳₀) (μ₁ μ₂ : Measure 𝒳) (c : 𝒳 × 𝒳 → ℝ)
    (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (zeta : Fin A → ℝ) : rescaledDualIntegral initState μ₁ μ₂ c f
      ε zeta = ∫ x, ε⁻¹ * regLogMGF initState μ₂ c f ε (fun a ↦ ε * zeta a) x ∂μ₁ := rfl

omit [MeasurableSpace 𝒳₀] in
/-- Unfolding equation for `rescaledDualHessian`. -/
theorem rescaledDualHessian_def (initState : 𝒳 → 𝒳₀) (μ₁ μ₂ : Measure 𝒳) (c : 𝒳 × 𝒳 → ℝ)
    (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (zeta u v : Fin A → ℝ) : rescaledDualHessian initState μ₁ μ₂ c
    f ε zeta u v = ∫ x, (∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator (fun y' ↦ Real.exp
    (gibbsLogRatio initState μ₂ c f ε (fun a ↦ ε * zeta a) x y') * (∑ a, u a * f y' a) *
    (∑ a, v a * f y' a))) y ∂μ₂ - (∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator
    (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε (fun a ↦ ε * zeta a) x y') *
    (∑ a, u a * f y' a))) y ∂μ₂) * (∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator
    (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε (fun a ↦ ε * zeta a) x y') *
    (∑ a, v a * f y' a))) y ∂μ₂)) ∂μ₁ := rfl

variable {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}

private noncomputable def ceInd (initState : 𝒳 → 𝒳₀) (μ₂ : Measure 𝒳) (c : 𝒳 × 𝒳 → ℝ) (f : 𝒳 → Fin A
    → ℝ) (ε : ℝ) (z : Fin A → ℝ) (g : 𝒳 → ℝ) (x y : 𝒳) : ℝ := {y' : 𝒳 | initState y' = initState
  x}.indicator (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε (fun a ↦ ε * z a) x y') *
  g y') y
private noncomputable def ftm (_ : MCOTRegularity initState μ₁ μ₂ c f ε) (z : Fin A → ℝ)
    (g : 𝒳 → ℝ) (x : 𝒳) : ℝ := ∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator
  (fun y' ↦ Real.exp (ε⁻¹ * dualTilt c f (fun a ↦ ε * z a) x y') * g y')) y ∂μ₂
private noncomputable def cea (_ : MCOTRegularity initState μ₁ μ₂ c f ε) (z : Fin A → ℝ) (g : 𝒳 →
    ℝ) (x : 𝒳) : ℝ := ∫ y, ceInd initState μ₂ c f ε z g x y ∂μ₂
private noncomputable def cca (h : MCOTRegularity initState μ₁ μ₂ c f ε) (z : Fin A → ℝ) (g₁ g₂ :
    𝒳 → ℝ) (x : 𝒳) : ℝ := cea h z (fun y' ↦ g₁ y' * g₂ y') x - cea h z g₁ x * cea h z g₂ x
private noncomputable def linFun (w : Fin A → ℝ) : (Fin A → ℝ) →L[ℝ] ℝ := ∑ a : Fin A, w a •
  ContinuousLinearMap.proj a
private lemma linFun_apply (w v : Fin A → ℝ) : linFun w v = ∑ a, v a * w a := by
  simp [linFun, mul_comm]
private lemma linFun_meas {μ : Measure 𝒳} {g : 𝒳 → Fin A → ℝ} (hg : ∀ a, Measurable (g · a)) :
    AEStronglyMeasurable (fun x ↦ linFun (g x)) μ := by
  let L : (Fin A → ℝ) →L[ℝ] ((Fin A → ℝ) →L[ℝ] ℝ) := ∑ a : Fin A,
    (ContinuousLinearMap.proj (R := ℝ) a).smulRight (ContinuousLinearMap.proj a)
  exact (show (fun x ↦ linFun (g x)) = fun x ↦ L (g x) by ext x v; simp [L, linFun]) ▸
    L.continuous.comp_aestronglyMeasurable (measurable_pi_iff.mpr hg).aestronglyMeasurable
private lemma linFun_norm_le {w : Fin A → ℝ} {M : ℝ} (hM : 0 ≤ M) (hw : ∀ a, |w a| ≤ M) :
    ‖linFun w‖ ≤ (A : ℝ) * M := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
  (Real.norm_eq_abs _ ▸ linFun_apply w v ▸ Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun a _ ↦ (abs_mul _ _).le.trans <| mul_le_mul (norm_le_pi_norm v a)
      (hw a) (abs_nonneg _) (norm_nonneg _)).trans_eq (by simp [Finset.sum_const]; ring)
private lemma integral_linFun_neg_apply {μ : Measure 𝒳} {g : Fin A → 𝒳 → ℝ} (hg : ∀ a, Integrable
    (g a) μ) (hg' : Integrable (fun x ↦ linFun fun a ↦ -g a x) μ) (v : Fin A → ℝ) :
    (∫ x, linFun (fun a ↦ -g a x) ∂μ) v = ∑ a, -v a * ∫ x, g a x ∂μ := by
  rw [ContinuousLinearMap.integral_apply hg', show (fun x ↦ linFun (fun a ↦ -g a x) v) = fun x ↦
    ∑ a, -v a * g a x from funext fun x ↦ by simp [linFun_apply], integral_finsetSum _ fun a _ ↦
    (hg a).const_mul _]; exact Finset.sum_congr rfl fun a _ ↦ integral_const_mul (-v a) (g a)
omit [MeasurableSpace 𝒳] in
private lemma tilted_le (hε : 0 < ε) (hc0 : ∀ z, 0 ≤ c z) {M_f R : ℝ} (hR : 0 ≤ R) (hf : ∀ y a,
    |f y a| ≤ M_f) {w : Fin A → ℝ} (hw : ‖w‖ ≤ R) (x y : 𝒳) : ε⁻¹ * dualTilt c f (fun a ↦ ε *
    w a) x y ≤ (A : ℝ) * R * M_f := by
  rw [dualTilt_rescaled c f ε hε.ne' w x y]; have hs : -(∑ a : Fin A, w a * f y a) ≤ (A : ℝ) * R
    * M_f := (neg_le_abs _).trans <| (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum
    fun a _ ↦ (abs_mul _ _).le.trans (mul_le_mul ((norm_le_pi_norm w a).trans hw) (hf y a)
    (abs_nonneg _) hR)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc])
  linarith [mul_nonneg (inv_nonneg.mpr hε.le) (hc0 (x, y))]
private lemma f_meas (h : MCOTRegularity initState μ₁ μ₂ c f ε) (a : Fin A) : Measurable (f · a)
  := (measurable_pi_apply a).comp h.meas_feat
private lemma tilt_meas (h : MCOTRegularity initState μ₁ μ₂ c f ε) (z : Fin A → ℝ) (x : 𝒳) :
    Measurable fun y' ↦ ε⁻¹ * dualTilt c f (fun a ↦ ε * z a) x y' := measurable_const.mul
  ((dualTilt_measurable h.meas_cost h.meas_feat _).comp (measurable_const.prodMk measurable_id))
private lemma condZ_pos (h : MCOTRegularity initState μ₁ μ₂ c f ε) (z : Fin A → ℝ) {x : 𝒳}
    (hx : 0 < μ₂.real {y' | initState y' = initState x}) :
    0 < condPartition initState μ₂ c f ε (fun a ↦ ε * z a) x :=
  condPartition_pos h (fun a ↦ ε * z a) hx
private lemma regLogMGF_eq_log (h : MCOTRegularity initState μ₁ μ₂ c f ε) (z : Fin A → ℝ)
    (x : 𝒳) : ε⁻¹ * regLogMGF initState μ₂ c f ε (fun a ↦ ε * z a) x = Real.log (condPartition
      initState μ₂ c f ε (fun a ↦ ε * z a) x) := by
  change ε⁻¹ * (ε * Real.log _) = _; rw [← mul_assoc, inv_mul_cancel₀ h.eps_pos.ne', one_mul]
private lemma ftm_one (h : MCOTRegularity initState μ₁ μ₂ c f ε) (z : Fin A → ℝ) (x : 𝒳) : ftm h
    z (fun _ ↦ 1) x = condPartition initState μ₂ c f ε (fun a ↦ ε * z a) x := by
  simp only [ftm, mul_one]; rfl
private lemma cea_one (h : MCOTRegularity initState μ₁ μ₂ c f ε) (z : Fin A → ℝ) {x : 𝒳}
    (hx : 0 < μ₂.real {y' | initState y' = initState x}) : cea h z (fun _ ↦ 1) x = 1 := by
  simpa [cea, ceInd] using integral_exp_gibbsLogRatio_eq_one h (fun a ↦ ε * z a) hx
private lemma exp_gibbs_eq (h : MCOTRegularity initState μ₁ μ₂ c f ε) (z : Fin A → ℝ)
    (g : 𝒳 → ℝ) {x : 𝒳} (hx : 0 < μ₂.real {y' | initState y' = initState x}) (y : 𝒳) :
    ceInd initState μ₂ c f ε z g x y = (condPartition initState μ₂ c f ε
      (fun a ↦ ε * z a) x)⁻¹ * {y' : 𝒳 | initState y' = initState x}.indicator (fun y' ↦
      Real.exp (ε⁻¹ * dualTilt c f (fun a ↦ ε * z a) x y') * g y') y := by
  by_cases hy : initState y = initState x <;> simp only [ceInd, Set.mem_ofPred_eq, hy,
    Set.indicator_of_mem, not_false_eq_true, Set.indicator_of_notMem, mul_zero]
  change Real.exp (ε⁻¹ * (dualTilt c f _ x y - regLogMGF initState μ₂ c f ε _ x)) * g y = _
  rw [mul_sub, regLogMGF_eq_log h, Real.exp_sub, Real.exp_log (condZ_pos h z hx)]; ring
private lemma exp_gibbs_factor (_h : MCOTRegularity initState μ₁ μ₂ c f ε) (z : Fin A → ℝ)
    (g : 𝒳 → ℝ) (x y : 𝒳) : ceInd initState μ₂ c f ε z g x y =
      Real.exp (-(ε⁻¹ * regLogMGF initState μ₂ c f ε (fun a ↦ ε * z a) x)) *
      {y' : 𝒳 | initState y' = initState x}.indicator (fun y' ↦
      Real.exp (ε⁻¹ * dualTilt c f (fun a ↦ ε * z a) x y') * g y') y := by
  by_cases hy : initState y = initState x <;> simp only [ceInd, Set.mem_ofPred_eq, hy,
    Set.indicator_of_mem, not_false_eq_true, Set.indicator_of_notMem, mul_zero]
  change Real.exp (ε⁻¹ * (dualTilt c f _ x y - regLogMGF initState μ₂ c f ε _ x)) * g y = _
  rw [mul_sub, Real.exp_sub, div_eq_inv_mul, ← Real.exp_neg]; ring
private lemma cea_eq_inv_mul (h : MCOTRegularity initState μ₁ μ₂ c f ε) (z : Fin A → ℝ)
    (g : 𝒳 → ℝ) {x : 𝒳} (hx : 0 < μ₂.real {y' | initState y' = initState x}) :
    cea h z g x = (condPartition initState μ₂ c f ε (fun a ↦ ε * z a)
      x)⁻¹ * ftm h z g x := by simp only [cea, exp_gibbs_eq h z g hx]; rw [integral_const_mul]; rfl
private lemma ftm_int (h : MCOTRegularity initState μ₁ μ₂ c f ε) (z : Fin A → ℝ) {g : 𝒳 → ℝ}
    (hgm : Measurable g) {M : ℝ} (hgb : ∀ y, |g y| ≤ M) (x : 𝒳) : Integrable ({y' : 𝒳 | initState
      y' = initState x}.indicator (fun y' ↦ Real.exp (ε⁻¹ * dualTilt c f (fun a ↦ ε * z a) x y')
      * g y')) μ₂ := by
  have := h.prob_snd; obtain ⟨M_f, _, hMf⟩ := h.feat_bdd
  refine (Integrable.of_bound ((tilt_meas h z x).exp.mul hgm).aestronglyMeasurable
    (Real.exp ((A : ℝ) * ‖z‖ * M_f) * max M 0) (Filter.Eventually.of_forall fun y ↦ ?_)).indicator
    (h.meas_fiber (initState x))
  dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
  exact mul_le_mul (Real.exp_le_exp.mpr (tilted_le h.eps_pos h.cost_nonneg (norm_nonneg _) hMf
    le_rfl x y)) ((hgb y).trans (le_max_left M 0)) (abs_nonneg _) (Real.exp_pos _).le
private lemma cea_int_y (h : MCOTRegularity initState μ₁ μ₂ c f ε) (z : Fin A → ℝ) {g : 𝒳 → ℝ}
    (hgm : Measurable g) {M : ℝ} (hgb : ∀ y, |g y| ≤ M) (x : 𝒳) : Integrable (ceInd initState μ₂
      c f ε z g x) μ₂ := ((ftm_int h z hgm hgb x).const_mul _).congr (Filter.Eventually.of_forall
  fun y ↦ (exp_gibbs_factor h z g x y).symm)
private lemma cea_sum {ι : Type*} (s : Finset ι) (h : MCOTRegularity initState μ₁ μ₂ c f ε)
    (z : Fin A → ℝ) (w : ι → ℝ) {g : ι → 𝒳 → ℝ} (hgm : ∀ i ∈ s, Measurable (g i)) {M : ℝ}
    (hgb : ∀ i ∈ s, ∀ y, |g i y| ≤ M) (x : 𝒳) : cea h z (fun y' ↦ ∑ i ∈ s, w i * g i y') x =
      ∑ i ∈ s, w i * cea h z (g i) x := by
  simp only [cea, ← integral_const_mul]; rw [← integral_finsetSum _ fun i hi ↦ (cea_int_y h z
    (hgm i hi) (hgb i hi) x).const_mul (w i)]; refine integral_congr_ae (Filter.Eventually.of_forall
    fun y ↦ ?_); by_cases hy : initState y = initState x
  · simp only [ceInd, Set.mem_ofPred_eq, hy, Set.indicator_of_mem, Finset.mul_sum]; exact
      Finset.sum_congr rfl fun i _ ↦ by ring
  · simp [ceInd, Set.mem_ofPred_eq, hy]
private lemma abs_cea_le (h : MCOTRegularity initState μ₁ μ₂ c f ε) (z : Fin A → ℝ) {g : 𝒳 → ℝ}
    (hgm : Measurable g) {M : ℝ} (hgb : ∀ y, |g y| ≤ M) {x : 𝒳}
    (hx : 0 < μ₂.real {y' | initState y' = initState x}) : |cea h z g x| ≤ M := by
  have h2 := integral_mono (cea_int_y h z hgm hgb x).norm ((cea_int_y h z measurable_const
    (fun _ ↦ abs_one.le) x).const_mul M) fun y ↦ by by_cases hy : initState y = initState x <;>
    simp [ceInd, Set.mem_ofPred_eq, hy, mul_comm M, mul_le_mul_of_nonneg_left (hgb y) (exp_pos
      _).le]
  rw [integral_const_mul] at h2; change _ ≤ M * cea h z (fun _ ↦ 1) x at h2; rw [cea_one h z hx,
    mul_one] at h2; exact (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans h2
private lemma cea_meas (h : MCOTRegularity initState μ₁ μ₂ c f ε) (z : Fin A → ℝ) {g : 𝒳 → ℝ}
    (hgm : Measurable g) : Measurable (cea h z g) := let _ := h.prob_snd; ((show (fun p : 𝒳 × 𝒳 ↦
    ceInd initState μ₂ c f ε z g p.1 p.2) = {p : 𝒳 × 𝒳 | initState p.2 = initState p.1}.indicator
    (fun p : 𝒳 × 𝒳 ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε (fun a ↦ ε * z a) p.1 p.2) *
    g p.2) from funext fun p ↦ by by_cases hp : initState p.2 = initState p.1 <;> simp [ceInd,
    Set.mem_ofPred_eq, hp]) ▸ (((gibbsLogRatio_measurable h (fun a ↦ ε * z a)).exp.mul
    (hgm.comp measurable_snd)).indicator (meas_eq_init_swap h.meas_eq_init))).stronglyMeasurable
    |>.integral_prod_right'.measurable
private lemma cea_int_x (h : MCOTRegularity initState μ₁ μ₂ c f ε) (z : Fin A → ℝ) {g : 𝒳 → ℝ}
    (hgm : Measurable g) {M : ℝ} (hgb : ∀ y, |g y| ≤ M) : Integrable (cea h z g) μ₁ :=
  let _ := h.prob_fst
  Integrable.of_bound (cea_meas h z hgm).aestronglyMeasurable M
    (h.ae_fiber_pos.mono fun _ hx ↦ abs_cea_le h z hgm hgb hx)
private lemma cca_comm (h : MCOTRegularity initState μ₁ μ₂ c f ε) (z : Fin A → ℝ) (g₁ g₂ : 𝒳 → ℝ)
    (x : 𝒳) : cca h z g₁ g₂ x = cca h z g₂ g₁ x := by
  simp only [cca, cea, ceInd, mul_comm (g₁ _)]; ring
omit [MeasurableSpace 𝒳] in
private lemma f_prod_b {M_f : ℝ} (hMf0 : 0 ≤ M_f) (hMf : ∀ y a, |f y a| ≤ M_f) (a b : Fin A)
    (y : 𝒳) : |f y a * f y b| ≤ M_f * M_f := (abs_mul (f y a) (f y b)).symm ▸ mul_le_mul
  (hMf y a) (hMf y b) (abs_nonneg _) hMf0
private lemma abs_cca_le (h : MCOTRegularity initState μ₁ μ₂ c f ε) (z : Fin A → ℝ) {M_f : ℝ}
    (hMf0 : 0 ≤ M_f) (hMf : ∀ y a, |f y a| ≤ M_f) (a b : Fin A) {x : 𝒳}
    (hx : 0 < μ₂.real {y' | initState y' = initState x}) :
    |cca h z (fun y' ↦ f y' a) (fun y' ↦ f y' b) x| ≤ 2 * M_f * M_f := (abs_sub _ _).trans <| by
  linarith [abs_cea_le h z (g := fun y' ↦ f y' a * f y' b) ((f_meas h a).mul (f_meas h b))
    (f_prod_b hMf0 hMf a b) hx, (abs_mul _ _).trans_le <| mul_le_mul (abs_cea_le h z (f_meas h a)
    (fun y ↦ hMf y a) hx) (abs_cea_le h z (f_meas h b) (fun y ↦ hMf y b) hx) (abs_nonneg _) hMf0]
private lemma cca_int_x (h : MCOTRegularity initState μ₁ μ₂ c f ε) (z : Fin A → ℝ) (a b : Fin A) :
    Integrable (fun x ↦ cca h z (fun y' ↦ f y' a) (fun y' ↦ f y' b) x) μ₁ :=
  let _ := h.prob_fst; let ⟨M_f, hMf0, hMf⟩ := h.feat_bdd
  Integrable.of_bound ((cea_meas h z ((f_meas h a).mul (f_meas h b))).sub ((cea_meas h z
    (f_meas h a)).mul (cea_meas h z (f_meas h b)))).aestronglyMeasurable (2 * M_f * M_f)
    (h.ae_fiber_pos.mono fun _ hx ↦ Real.norm_eq_abs _ ▸ abs_cca_le h z hMf0 hMf a b hx)
private lemma hasFDerivAt_ftm (h : MCOTRegularity initState μ₁ μ₂ c f ε) (z₀ : Fin A → ℝ)
    {g : 𝒳 → ℝ} (hgm : Measurable g) {M_g : ℝ} (hMg0 : 0 ≤ M_g) (hgb : ∀ y, |g y| ≤ M_g)
    (x : 𝒳) : HasFDerivAt (fun z ↦ ftm h z g x) (linFun fun a ↦ -ftm h z₀ (fun y' ↦ g y' *
      f y' a) x) z₀ := by
  have := h.prob_snd; have hε := h.eps_pos.ne'; obtain ⟨M_f, _, hMf⟩ := h.feat_bdd
  let S := {y' : 𝒳 | initState y' = initState x}; let E (z : Fin A → ℝ) (y' : 𝒳) := Real.exp
    (ε⁻¹ * dualTilt c f (fun a ↦ ε * z a) x y'); let F' (z : Fin A → ℝ) (y : 𝒳) := linFun fun a ↦
    -S.indicator (fun y' ↦ E z y' * (g y' * f y' a)) y
  let L := (A : ℝ) * (Real.exp ((A : ℝ) * (‖z₀‖ + 1) * M_f) * M_g * M_f)
  have hF'_m : AEStronglyMeasurable (F' z₀) μ₂ := linFun_meas fun a ↦ (((tilt_meas h z₀
    x).exp.mul (hgm.mul (f_meas h a))).indicator (h.meas_fiber (initState x))).neg
  have hbd (y : 𝒳) (z : Fin A → ℝ) (hz : z ∈ Metric.ball z₀ 1) : ‖F' z y‖ ≤ L := by
    by_cases hy : y ∈ S
    · have hzR : ‖z‖ ≤ ‖z₀‖ + 1 := by
        linarith [norm_sub_norm_le z z₀, dist_eq_norm z z₀ ▸ Metric.mem_ball.mp hz]
      refine linFun_norm_le (by positivity) fun a ↦ ?_; simp only [Set.indicator_of_mem hy,
        abs_neg, abs_mul, Real.abs_exp, E]; rw [← mul_assoc]; exact mul_le_mul (mul_le_mul
        (Real.exp_le_exp.mpr (tilted_le h.eps_pos h.cost_nonneg (by positivity) hMf hzR x y))
        (hgb y) (abs_nonneg _) (Real.exp_pos _).le) (hMf y a) (abs_nonneg _) (by positivity)
    · simp only [F', Set.indicator_of_notMem hy, neg_zero, linFun, zero_smul,
        Finset.sum_const_zero, norm_zero]; positivity
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun z y ↦ S.indicator (fun y' ↦ E z
    y' * g y') y) (F' := F') (Metric.ball_mem_nhds z₀ zero_lt_one) (Filter.Eventually.of_forall fun
    z ↦ (((tilt_meas h z x).exp.mul hgm).indicator (h.meas_fiber
    (initState x))).aestronglyMeasurable) (ftm_int h z₀ hgm hgb x) hF'_m
    (Filter.Eventually.of_forall hbd) (integrable_const L) (Filter.Eventually.of_forall fun y z _ ↦
      by
        by_cases hy : y ∈ S
        · have ht : HasFDerivAt (fun w : Fin A → ℝ ↦ ε⁻¹ * dualTilt c f (fun a ↦ ε * w a) x y)
              (linFun (-f y)) z := (show (fun w : Fin A → ℝ ↦ ε⁻¹ * dualTilt c f (fun a ↦ ε * w a)
              x y) = fun w ↦ linFun (-f y) w - ε⁻¹ * c (x, y) by ext w; simp [dualTilt_rescaled c f
              ε hε w x y, linFun_apply]) ▸ ((ContinuousLinearMap.hasFDerivAt _).sub_const _)
          simpa [F', hy] using (ht.exp.mul_const (g y)).congr_fderiv (by
            ext v; simp only [smul_apply, linFun_apply, smul_eq_mul, Finset.mul_sum, Pi.neg_apply]
            exact Finset.sum_congr rfl fun a _ ↦ by dsimp only [E]; ring)
        · simpa [F', hy, linFun] using hasFDerivAt_const (0 : ℝ) z)).congr_fderiv ?_
  ext v; refine (integral_linFun_neg_apply (fun a ↦ ftm_int h z₀ (hgm.mul (f_meas h a)) (fun y ↦
    (abs_mul (g y) (f y a)).symm ▸ mul_le_mul (hgb y) (hMf y a) (abs_nonneg _) hMg0) x)
    ((integrable_const L).mono' hF'_m (Filter.Eventually.of_forall fun y ↦ hbd y z₀
    (Metric.mem_ball_self zero_lt_one))) v).trans (by
      simp only [linFun_apply, ftm]; exact Finset.sum_congr rfl fun a _ ↦ by
        simp only [Pi.mul_apply]; ring)
private lemma hasFDerivAt_regLogMGF_x (h : MCOTRegularity initState μ₁ μ₂ c f ε) (z₀ : Fin A → ℝ)
    {x : 𝒳} (hx : 0 < μ₂.real {y' | initState y' = initState x}) :
    HasFDerivAt (fun z : Fin A → ℝ ↦ ε⁻¹ * regLogMGF initState μ₂ c f ε
      (fun a ↦ ε * z a) x) (linFun (fun a ↦ -cea h z₀ (fun y' ↦ f y' a) x)) z₀ := by
  rw [show (fun z : Fin A → ℝ ↦ ε⁻¹ * regLogMGF initState μ₂ c f ε (fun a ↦ ε * z a) x) =
      fun z ↦ Real.log (ftm h z (fun _ ↦ 1) x) by ext z; rw [regLogMGF_eq_log h, ftm_one]]
  refine ((hasFDerivAt_ftm h z₀ (g := fun _ ↦ 1) measurable_const zero_le_one (fun _ ↦ abs_one.le)
    x).log (by simpa [ftm_one] using (condZ_pos h z₀ hx).ne')).congr_fderiv ?_
  ext v; simp only [smul_apply, linFun_apply, smul_eq_mul, Finset.mul_sum, ftm_one,
    cea_eq_inv_mul h _ _ hx, one_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring
private lemma regLogMGF_lip (h : MCOTRegularity initState μ₁ μ₂ c f ε) {M_f : ℝ} (hMf0 : 0 ≤ M_f)
    (hMf : ∀ y a, |f y a| ≤ M_f) (w₁ w₂ : Fin A → ℝ) {x : 𝒳}
    (hx : 0 < μ₂.real {y' | initState y' = initState x}) :
    ‖ε⁻¹ * regLogMGF initState μ₂ c f ε (fun i ↦ ε * w₂ i) x -
      ε⁻¹ * regLogMGF initState μ₂ c f ε (fun i ↦ ε * w₁ i) x‖ ≤ (A : ℝ) * M_f * ‖w₂ - w₁‖ :=
  convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hasFDerivAt_regLogMGF_x h z hx).hasFDerivWithinAt)
    (fun z _ ↦ linFun_norm_le hMf0 fun a ↦
      (abs_neg _).trans_le (abs_cea_le h z (f_meas h a) (fun y ↦ hMf y a) hx))
    (Set.mem_univ w₁) (Set.mem_univ w₂)
private lemma regLogMGF_shift_int (h : MCOTRegularity initState μ₁ μ₂ c f ε) {M_f : ℝ}
    (hMf0 : 0 ≤ M_f) (hMf : ∀ y a, |f y a| ≤ M_f) {w₁ w₂ : Fin A → ℝ}
    (hw₁ : Integrable (fun x ↦ ε⁻¹ * regLogMGF initState μ₂ c f ε (fun i ↦ ε * w₁ i) x) μ₁) :
    Integrable (fun x ↦ ε⁻¹ * regLogMGF initState μ₂ c f ε (fun i ↦ ε * w₂ i) x) μ₁ :=
  let _ := h.prob_fst; ((Integrable.of_bound (μ := μ₁) (f := fun x ↦ ε⁻¹ * regLogMGF initState μ₂
    c f ε (fun i ↦ ε * w₂ i) x - ε⁻¹ * regLogMGF initState μ₂ c f ε (fun i ↦ ε * w₁ i) x)
    ((measurable_const.mul (regLogMGF_measurable h _)).sub (measurable_const.mul
      (regLogMGF_measurable h _))).aestronglyMeasurable (((A : ℝ) * M_f) * ‖w₂ - w₁‖)
    (h.ae_fiber_pos.mono fun _ hx ↦ regLogMGF_lip h hMf0 hMf w₁ w₂ hx)).add hw₁).congr
    (Filter.Eventually.of_forall fun x ↦ by dsimp only [Pi.add_apply]; ring)
private lemma integral_gibbsMarginal_eq (h : MCOTRegularity initState μ₁ μ₂ c f ε) (z : Fin A → ℝ)
    (b : Fin A) : ∫ y, f y b ∂(gibbsMarginal initState μ₁ μ₂ c f ε (fun a ↦ ε * z a)) =
      ∫ x, cea h z (fun y' ↦ f y' b) x ∂μ₁ := by
  have := h.prob_fst; have := h.prob_snd; obtain ⟨M_f, _, hMf⟩ := h.feat_bdd
  set lam : Fin A → ℝ := fun a ↦ ε * z a; have := gibbsCoupling_isProbabilityMeasure h lam
  let d (p : 𝒳 × 𝒳) := ({q : 𝒳 × 𝒳 | initState q.2 = initState q.1}.indicator fun q ↦
    Real.exp (gibbsLogRatio initState μ₂ c f ε lam q.1 q.2)) p
  have hdm : Measurable d := (gibbsLogRatio_measurable h lam).exp.indicator (meas_eq_init_swap
    h.meas_eq_init); have hd0 (p) : 0 ≤ d p := Set.indicator_nonneg (fun _ _ ↦ (exp_pos _).le) p
  have hdi : Integrable d (μ₁.prod μ₂) := ⟨hdm.aestronglyMeasurable, by
    rw [HasFiniteIntegral, show (∫⁻ p, ‖d p‖ₑ ∂(μ₁.prod μ₂)) = (gibbsCoupling initState μ₁ μ₂ c f
        ε lam) Set.univ from by
      change _ = ((μ₁.prod μ₂).withDensity _) Set.univ; rw [withDensity_apply _
        MeasurableSet.univ, setLIntegral_univ]; exact lintegral_congr fun p ↦ by rw
        [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hd0 p)], measure_univ]; exact ENNReal.one_lt_top⟩
  have hji : Integrable (fun p : 𝒳 × 𝒳 ↦ d p * f p.2 b) (μ₁.prod μ₂) := (hdi.const_mul M_f).mono'
    (hdm.mul ((f_meas h b).comp measurable_snd)).aestronglyMeasurable (Filter.Eventually.of_forall
    fun p ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd0 p), mul_comm M_f]; exact
      mul_le_mul_of_nonneg_left (hMf p.2 b) (hd0 p))
  rw [← gibbsCoupling_snd_eq_gibbsMarginal h lam, Measure.snd, integral_map
    measurable_snd.aemeasurable (f_meas h b).aestronglyMeasurable, show ∫ q : 𝒳 × 𝒳, f q.2 b
      ∂(gibbsCoupling initState μ₁ μ₂ c f ε lam) = ∫ p : 𝒳 × 𝒳, d p * f p.2 b ∂(μ₁.prod μ₂) by
    change ∫ p : 𝒳 × 𝒳, f p.2 b ∂((μ₁.prod μ₂).withDensity (ENNReal.ofReal ∘ d)) = _
    rw [integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp hdm)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]; exact integral_congr_ae
      (Filter.Eventually.of_forall fun p ↦ by simp [ENNReal.toReal_ofReal (hd0 p), smul_eq_mul]),
    integral_prod _ hji]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ integral_congr_ae
    (Filter.Eventually.of_forall fun y ↦ by by_cases hy : initState y = initState x <;>
      simp [d, ceInd, Set.mem_ofPred_eq, hy, lam]))
private lemma rescaledDualHessian_single (h : MCOTRegularity initState μ₁ μ₂ c f ε)
    (z : Fin A → ℝ) (a b : Fin A) : rescaledDualHessian initState μ₁ μ₂ c f ε z (Pi.single a 1)
      (Pi.single b 1) = ∫ x, cca h z (fun y' ↦ f y' a) (fun y' ↦ f y' b) x ∂μ₁ := by
  have hs (i : Fin A) (y : 𝒳) : (∑ j : Fin A, (Pi.single i (1 : ℝ) : Fin A → ℝ) j * f y j) =
      f y i := by rw [Finset.sum_eq_single i] <;> simp +contextual
  simp only [rescaledDualHessian, cca, cea, ceInd]; exact integral_congr_ae
    (Filter.Eventually.of_forall fun x ↦ by simp_rw [hs, mul_assoc])

/-- Evaluation formula for `rescaledDualGrad` matching `\nabla \mathcal{J}(\zeta)(v) =
-\int \langle v, f(y) \rangle \, d\mu^{\varepsilon\zeta}(y)`. -/
@[simp] theorem rescaledDualGrad_apply (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (zeta v : Fin A → ℝ) : (rescaledDualGrad initState μ₁ μ₂ c f ε zeta) v =
      -∫ y, (∑ a, v a * f y a) ∂(gibbsMarginal initState μ₁ μ₂ c f ε (fun a ↦ ε * zeta a)) := by
  have := gibbsMarginal_isProbabilityMeasure hreg (fun a ↦ ε * zeta a)
  obtain ⟨M_f, _, hMf⟩ := hreg.feat_bdd; simp only [rescaledDualGrad, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [integral_finsetSum _ fun a _ ↦ (Integrable.of_bound (f_meas hreg a).aestronglyMeasurable M_f
    (Filter.Eventually.of_forall fun y ↦ (Real.norm_eq_abs _).symm ▸ hMf y a)).const_mul (v a),
    ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by rw [integral_const_mul]; ring

/-- Global convexity of the rescaled dual `\mathcal{J}(\zeta)` via Hölder's inequality. -/
theorem rescaledDualIntegral_convex (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) :
    ConvexOn ℝ Set.univ (rescaledDualIntegral initState μ₁ μ₂ c f ε) := by
  have := hreg.prob_fst; have := hreg.prob_snd; have hε := hreg.eps_pos.ne'
  obtain ⟨M_f, hMf0, hMf⟩ := hreg.feat_bdd; refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · rw [show b = 1 by linarith]; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · rw [show a = 1 by linarith]; simp
  let B (z : Fin A → ℝ) (x : 𝒳) := ε⁻¹ * regLogMGF initState μ₂ c f ε (fun i ↦ ε * z i) x
  have h_pt (x : 𝒳) (hx : 0 < μ₂.real {y' | initState y' = initState x}) :
      B (a • z₁ + b • z₂) x ≤ a * B z₁ x + b * B z₂ x := by
    simp only [B, regLogMGF_eq_log hreg]; let S := {y' : 𝒳 | initState y' = initState x}
    let g (w : ℝ) (z : Fin A → ℝ) (y' : 𝒳) := Real.exp (w * (ε⁻¹ * dualTilt c f (fun i ↦ ε * z i)
      x y'))
    have hmlp (w : ℝ) (hw : 0 ≤ w) (z : Fin A → ℝ) : MemLp (S.indicator (g w z)) (ENNReal.ofReal
        w⁻¹) μ₂ := MemLp.of_bound ((((measurable_const.mul (tilt_meas hreg z x)).exp).indicator
        (hreg.meas_fiber (initState x))).aestronglyMeasurable) (Real.exp (w * ((A : ℝ) * ‖z‖ *
        M_f))) (Filter.Eventually.of_forall fun y ↦ by
          by_cases hy : y ∈ S
          · simp only [hy, Set.indicator_of_mem, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp,
              g]; exact mul_le_mul_of_nonneg_left (tilted_le hreg.eps_pos hreg.cost_nonneg
              (norm_nonneg _) hMf le_rfl x y) hw
          · simp [hy, (Real.exp_pos _).le])
    have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
      (Real.holderConjugate_iff.mpr ⟨(one_lt_inv₀ ha_pos).mpr (by linarith), by simp [hab]⟩)
      (Filter.Eventually.of_forall fun y ↦ Set.indicator_nonneg (fun _ _ ↦ (exp_pos _).le) y)
      (Filter.Eventually.of_forall fun y ↦ Set.indicator_nonneg (fun _ _ ↦ (exp_pos _).le) y)
      (hmlp a ha z₁) (hmlp b hb z₂)
    have hprod : (∫ y, S.indicator (g a z₁) y * S.indicator (g b z₂) y ∂μ₂) = condPartition
        initState μ₂ c f ε (fun i ↦ ε * (a • z₁ + b • z₂) i) x := by
      rw [← ftm_one hreg]; simp only [ftm, mul_one]; refine integral_congr_ae
        (Filter.Eventually.of_forall fun y ↦ ?_); by_cases hy : y ∈ S
      · simp only [g, hy, Set.indicator_of_mem, S, ← Real.exp_add]; congr 1; simp only
          [dualTilt_rescaled c f ε hε, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; linear_combination -(ε⁻¹ * c (x, y)
          * hab)
      · simp [hy, S]
    have hpow (w : ℝ) (hw : 0 < w) (z : Fin A → ℝ) : (∫ y, S.indicator (g w z) y ^ w⁻¹ ∂μ₂) =
        condPartition initState μ₂ c f ε (fun i ↦ ε * z i) x := by
      rw [← ftm_one hreg]; simp only [ftm, mul_one]; refine integral_congr_ae
        (Filter.Eventually.of_forall fun y ↦ ?_); by_cases hy : y ∈ S
      · simp only [g, hy, Set.indicator_of_mem, S, ← Real.exp_mul]; congr 1
        rw [mul_assoc, mul_comm (ε⁻¹ * _), ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]
      · simp [hy, S, Real.zero_rpow (inv_ne_zero hw.ne')]
    rw [hprod, hpow a ha_pos z₁, hpow b hb_pos z₂] at hholder; simp only [one_div] at hholder
    have hZ1 := condZ_pos hreg z₁ hx; have hZ2 := condZ_pos hreg z₂ hx; have hl := Real.log_le_log
      (condZ_pos hreg (a • z₁ + b • z₂) hx) hholder
    rw [Real.log_mul (Real.rpow_pos_of_pos hZ1 _).ne' (Real.rpow_pos_of_pos hZ2 _).ne',
      Real.log_rpow hZ1, Real.log_rpow hZ2] at hl; simpa using hl
  by_cases hi1 : Integrable (B z₁) μ₁
  · have hi2 := regLogMGF_shift_int hreg hMf0 hMf (w₂ := z₂) hi1; change _ ≤ a * ∫ x, B z₁ x ∂μ₁
      + b * ∫ x, B z₂ x ∂μ₁; rw [← integral_const_mul a, ← integral_const_mul b, ← integral_add
      (hi1.const_mul a) (hi2.const_mul b)]; exact integral_mono_ae (regLogMGF_shift_int hreg hMf0
      hMf hi1) ((hi1.const_mul a).add (hi2.const_mul b)) (hreg.ae_fiber_pos.mono h_pt)
  · simp only [rescaledDualIntegral]; rw [integral_undef fun h ↦ hi1 (regLogMGF_shift_int hreg
      hMf0 hMf h), integral_undef hi1, integral_undef fun h ↦ hi1 (regLogMGF_shift_int hreg hMf0
      hMf h)]; simp

/-- First derivative of `\mathcal{J}(\zeta)`. -/
theorem hasFDerivAt_rescaledDualIntegral (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hlog : Integrable (fun x ↦ Real.log (μ₂.real {y' | initState y' = initState x})) μ₁)
    (zeta : Fin A → ℝ) : HasFDerivAt (rescaledDualIntegral initState μ₁ μ₂ c f ε)
      (rescaledDualGrad initState μ₁ μ₂ c f ε zeta) zeta := by
  have := hreg.prob_fst; obtain ⟨M_f, hMf0, hMf⟩ := hreg.feat_bdd; set M_c := hreg.cost_bdd.choose
  have h0 : Integrable (fun x ↦ ε⁻¹ * regLogMGF initState μ₂ c f ε (fun a ↦ ε * (0 : Fin A → ℝ)
      a) x) μ₁ := ((integrable_const (ε⁻¹ * M_c)).add hlog.norm).mono' (measurable_const.mul
    (regLogMGF_measurable hreg _)).aestronglyMeasurable (hreg.ae_fiber_pos.mono fun x hx ↦ by
    have hb := condPartition_bounds hreg (fun a ↦ ε * (0 : Fin A → ℝ) a) x
    simp only [Pi.zero_apply, mul_zero, abs_zero, Finset.sum_const_zero, zero_mul, zero_add] at hb
    rw [Real.norm_eq_abs, regLogMGF_eq_log hreg]
    have hhi := (Real.log_le_log (by simpa using condZ_pos hreg 0 hx) hb.2.2).trans_eq
      (Real.log_exp _)
    have hlo := (Real.log_le_log (mul_pos (Real.exp_pos _) hx) hb.2.1).trans'
      (by rw [Real.log_mul (Real.exp_pos _).ne' hx.ne', Real.log_exp])
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_le]; simpa only [Pi.zero_apply, mul_zero]
      using ⟨by linarith [neg_abs_le (Real.log (μ₂.real {y' | initState y' = initState x}))],
        by linarith [abs_nonneg (Real.log (μ₂.real {y' | initState y' = initState x}))]⟩)
  have hdiff := hasFDerivAt_integral_of_dominated_loc_of_lip' (F := fun z x ↦ ε⁻¹ * regLogMGF
    initState μ₂ c f ε (fun a ↦ ε * z a) x) (F' := fun x ↦ linFun fun a ↦ -cea hreg zeta (fun y' ↦
    f y' a) x) Filter.univ_mem (fun z _ ↦ (measurable_const.mul (regLogMGF_measurable hreg
    _)).aestronglyMeasurable) (regLogMGF_shift_int hreg hMf0 hMf (w₂ := zeta) h0) (linFun_meas
    fun a ↦ (cea_meas hreg zeta (f_meas hreg a)).neg) (hreg.ae_fiber_pos.mono fun x hx z _ ↦
    (Real.norm_eq_abs _).symm.trans_le (regLogMGF_lip hreg hMf0 hMf zeta z hx)) (integrable_const
    ((A : ℝ) * M_f)) (hreg.ae_fiber_pos.mono fun x hx ↦ hasFDerivAt_regLogMGF_x hreg zeta hx)
  refine hdiff.2.congr_fderiv ?_; ext v; refine (integral_linFun_neg_apply (fun a ↦ cea_int_x hreg
    zeta (f_meas hreg a) (fun y ↦ hMf y a)) hdiff.1 v).trans ?_; simp only [rescaledDualGrad,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]; exact Finset.sum_congr rfl fun a _ ↦ by
    rw [integral_gibbsMarginal_eq hreg zeta a]; ring

/-- Evaluation formula for `rescaledDualHessianCLM` matching `rescaledDualHessian`. -/
@[simp] theorem rescaledDualHessianCLM_apply (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (zeta u v : Fin A → ℝ) : (rescaledDualHessianCLM initState μ₁ μ₂ c f ε zeta v) u =
      rescaledDualHessian initState μ₁ μ₂ c f ε zeta u v := by
  have := hreg.prob_snd; obtain ⟨M_f, hMf0, hMf⟩ := hreg.feat_bdd
  have hin (a : Fin A) : v a * ∑ b, (∫ x, cca hreg zeta (fun y' ↦ f y' a) (fun y' ↦ f y' b) x
      ∂μ₁) * u b = ∫ x, ∑ b, (v a * u b) * cca hreg zeta (fun y' ↦ f y' a) (fun y' ↦ f y' b) x
      ∂μ₁ := by rw [integral_finsetSum _ fun b _ ↦ (cca_int_x hreg zeta a b).const_mul _,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by rw [integral_const_mul]; ring
  simp only [rescaledDualHessianCLM, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, rescaledDualHessian_single hreg]
  rw [Finset.sum_congr rfl fun a _ ↦ hin a, ← integral_finsetSum _ fun a _ ↦
    integrable_finsetSum _ fun b _ ↦ (cca_int_x hreg zeta a b).const_mul _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hi_ff (a b : Fin A) : Integrable (ceInd initState μ₂ c f ε zeta (fun y' ↦ f y' a * f y' b)
      x) μ₂ := cea_int_y hreg zeta ((f_meas hreg a).mul (f_meas hreg b)) (f_prod_b hMf0 hMf a b) x
  have hlin (w : Fin A → ℝ) : cea hreg zeta (fun y' ↦ ∑ a, w a * f y' a) x = ∑ a, w a * cea hreg
      zeta (fun y' ↦ f y' a) x := cea_sum Finset.univ hreg zeta w (fun a _ ↦ f_meas hreg a)
    (fun a _ y ↦ hMf y a) x
  have hbil : (∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator (fun y' ↦ Real.exp
      (gibbsLogRatio initState μ₂ c f ε (fun a ↦ ε * zeta a) x y') * (∑ a, u a * f y' a) *
      ∑ a, v a * f y' a)) y ∂μ₂) = ∑ a, ∑ b, (u a * v b) * cea hreg zeta (fun y' ↦ f y' a * f y'
      b) x := by
    simp only [cea, ← integral_const_mul]; simp_rw [← integral_finsetSum _ fun b _ ↦
      (hi_ff _ b).const_mul _]; rw [← integral_finsetSum _ fun a _ ↦ integrable_finsetSum _
      fun b _ ↦ (hi_ff a b).const_mul _]; refine integral_congr_ae (Filter.Eventually.of_forall
      fun y ↦ ?_); by_cases hy : initState y = initState x
    · simp only [ceInd, Set.mem_ofPred_eq, hy, Set.indicator_of_mem, Finset.mul_sum,
        Finset.sum_mul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun b _ ↦ by ring
    · simp [ceInd, Set.mem_ofPred_eq, hy]
  change ∑ a, ∑ b, v a * u b * cca hreg zeta (fun y' ↦ f y' a) (fun y' ↦ f y' b) x = _ - cea hreg
    zeta (fun y' ↦ ∑ a, u a * f y' a) x * cea hreg zeta (fun y' ↦ ∑ b, v b * f y' b) x
  rw [hbil, hlin u, hlin v, Finset.sum_mul]; simp only [cca, Finset.mul_sum,
    ← Finset.sum_sub_distrib]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun a _ ↦ by simp only [cea, ceInd, mul_comm (f _ a) (f _ b)]; ring

/-- Second Fréchet derivative of `\mathcal{J}(\zeta)`: `\nabla^2 \mathcal{J}(\zeta)` equals
`rescaledDualHessianCLM` (`\label{t:RegDualCalculus}`, Eq. `\eqref{e:GradHessRegCov}`). -/
theorem hasFDerivAt_rescaledDualGrad (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (zeta : Fin A → ℝ) : HasFDerivAt (rescaledDualGrad initState μ₁ μ₂ c f ε)
      (rescaledDualHessianCLM initState μ₁ μ₂ c f ε zeta) zeta := by
  have := hreg.prob_fst; obtain ⟨M_f, hMf0, hMf⟩ := hreg.feat_bdd
  have hcoord (b : Fin A) : HasFDerivAt (fun z ↦ -∫ y, f y b ∂(gibbsMarginal initState μ₁ μ₂ c f
      ε (fun a ↦ ε * z a))) (∑ a, (∫ x, cca hreg zeta (fun y' ↦ f y' a) (fun y' ↦ f y' b) x
      ∂μ₁) • (ContinuousLinearMap.proj (R := ℝ) a : (Fin A → ℝ) →L[ℝ] ℝ)) zeta := by
    rw [show (fun z : Fin A → ℝ ↦ -∫ y, f y b ∂(gibbsMarginal initState μ₁ μ₂ c f ε (fun a ↦
        ε * z a))) = fun z ↦ -∫ x, cea hreg z (fun y' ↦ f y' b) x ∂μ₁ by
      ext z; congr 1; exact integral_gibbsMarginal_eq hreg z b]
    let H' (z : Fin A → ℝ) (x : 𝒳) := linFun fun a ↦ -cca hreg z (fun y' ↦ f y' b) (fun y' ↦ f
      y' a) x
    have hH'_m (z : Fin A → ℝ) : AEStronglyMeasurable (H' z) μ₁ := linFun_meas fun a ↦
      ((cea_meas hreg z ((f_meas hreg b).mul (f_meas hreg a))).sub ((cea_meas hreg z
        (f_meas hreg b)).mul (cea_meas hreg z (f_meas hreg a)))).neg
    have hbd (x : 𝒳) (hx : 0 < μ₂.real {y' | initState y' = initState x}) (w : Fin A → ℝ) :
        ‖H' w x‖ ≤ (A : ℝ) * (2 * M_f * M_f) := linFun_norm_le
      (by positivity) fun a ↦ (abs_neg _).trans_le (abs_cca_le hreg w hMf0 hMf b a hx)
    have hdiff := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun z x ↦ cea hreg z
      (fun y' ↦ f y' b) x) (F' := H') Filter.univ_mem (Filter.Eventually.of_forall fun z ↦
      (cea_meas hreg z (f_meas hreg b)).aestronglyMeasurable) (cea_int_x hreg zeta (f_meas hreg b)
      (fun y ↦ hMf y b)) (hH'_m zeta) (hreg.ae_fiber_pos.mono fun x hx w _ ↦ hbd x hx w)
      (integrable_const ((A : ℝ) * (2 * M_f * M_f))) (hreg.ae_fiber_pos.mono fun x hx w _ ↦ by
        have hZpos := condZ_pos hreg w hx; refine ((((hasDerivAt_inv (by simpa [ftm_one] using
          hZpos.ne')).comp_hasFDerivAt w (hasFDerivAt_ftm hreg w (g := fun _ ↦ 1) measurable_const
          zero_le_one (fun _ ↦ abs_one.le) x)).mul (hasFDerivAt_ftm hreg w (f_meas hreg b) hMf0
          (fun y ↦ hMf y b) x)).congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall
          fun z ↦ by dsimp only [Pi.mul_apply, Function.comp_apply]; rw [ftm_one,
          cea_eq_inv_mul hreg _ _ hx]); ext v; simp only [H', add_apply, smul_apply, linFun_apply,
          smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Function.comp_apply, cca, ftm_one,
          cea_eq_inv_mul hreg _ _ hx, one_mul]; exact Finset.sum_congr rfl fun a _ ↦ by
          field_simp [hZpos.ne']; ring)
    refine hdiff.neg.congr_fderiv ?_; ext v; rw [neg_apply]; refine (congrArg Neg.neg
      (integral_linFun_neg_apply (fun a ↦ cca_int_x hreg zeta b a) ((integrable_const _).mono'
      (hH'_m zeta) (hreg.ae_fiber_pos.mono fun x hx ↦ hbd x hx zeta)) v)).trans ?_; simp only
      [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, ← Finset.sum_neg_distrib]; exact
      Finset.sum_congr rfl fun a _ ↦ by
        simp_rw [cca_comm hreg zeta (fun y' ↦ f y' b) (fun y' ↦ f y' a)]; ring
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun b _ ↦ (hcoord b).smul_const
    (ContinuousLinearMap.proj (R := ℝ) b : (Fin A → ℝ) →L[ℝ] ℝ)
  rw [show (∑ b : Fin A, fun z : Fin A → ℝ ↦ _) = rescaledDualGrad initState μ₁ μ₂ c f ε by
    ext z v; simp [rescaledDualGrad]] at hsum
  refine hsum.congr_fderiv ?_; ext v u; simp only [rescaledDualHessianCLM, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
    rescaledDualHessian_single hreg]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun b _ ↦ by ring

/-- Continuity of `\zeta \mapsto \nabla \mathcal{J}(\zeta)` (`\mathcal{J}` is `C^1`). -/
theorem continuous_rescaledDualGrad (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) :
    Continuous (rescaledDualGrad initState μ₁ μ₂ c f ε) :=
  continuous_iff_continuousAt.mpr fun zeta ↦ (hasFDerivAt_rescaledDualGrad hreg zeta).continuousAt

/-- Positive semidefiniteness of the conditional-covariance Hessian:
`0 \le \nabla^2 \mathcal{J}(\zeta)(v, v)`. -/
theorem rescaledDualHessian_diag_nonneg (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (zeta v : Fin A → ℝ) : 0 ≤ rescaledDualHessian initState μ₁ μ₂ c f ε zeta v v := by
  obtain ⟨M_f, hMf0, hMf⟩ := hreg.feat_bdd; unfold rescaledDualHessian
  refine integral_nonneg_of_ae (hreg.ae_fiber_pos.mono fun x hx ↦ ?_)
  dsimp only [Pi.zero_apply]; let V (y' : 𝒳) := ∑ a, v a * f y' a
  let m := cea hreg zeta V x; let I := ceInd initState μ₂ c f ε zeta; have hVm : Measurable V :=
    Finset.measurable_sum _ fun a _ ↦ measurable_const.mul (f_meas hreg a)
  let M_V := (∑ a, |v a|) * M_f; have hMV0 : 0 ≤ M_V := mul_nonneg (by positivity) hMf0
  have hVb (y : 𝒳) : |V y| ≤ M_V := (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun
    a _ ↦ (abs_mul (v a) (f y a)).symm ▸ mul_le_mul_of_nonneg_left (hMf y a)
    (abs_nonneg _)).trans_eq (Finset.sum_mul _ _ _).symm)
  have ht0 := cea_int_y hreg zeta (g := fun _ ↦ 1) measurable_const (fun _ ↦ abs_one.le) x
  have ht1 := cea_int_y hreg zeta hVm hVb x; have ht2 := cea_int_y hreg zeta (g := fun y' ↦ V y' *
    V y') (hVm.mul hVm) (fun y ↦ (abs_mul (V y) (V y)).symm ▸ mul_le_mul (hVb y) (hVb y)
    (abs_nonneg _) hMV0) x
  have hlin : ∫ y, I (fun y' ↦ (V y' - m) ^ 2) x y ∂μ₂ = ∫ y, I (fun y' ↦ V y' * V y') x y ∂μ₂ -
      2 * m * m + m ^ 2 := by
    rw [show (fun y ↦ I (fun y' ↦ (V y' - m) ^ 2) x y) = fun y ↦ (I (fun y' ↦ V y' * V y') x y -
        (2 * m) * I V x y) + m ^ 2 * I (fun _ ↦ 1) x y from funext fun y ↦ by
      by_cases hy : initState y = initState x <;> simp [I, ceInd, Set.mem_ofPred_eq, hy]; ring,
      show ∫ y, ((I (fun y' ↦ V y' * V y') x y - (2 * m) * I V x y) + m ^ 2 * I (fun _ ↦ 1) x y)
        ∂μ₂ = (∫ y, (I (fun y' ↦ V y' * V y') x y - (2 * m) * I V x y) ∂μ₂) + ∫ y, m ^ 2 * I
        (fun _ ↦ 1) x y ∂μ₂ from integral_add (ht2.sub (ht1.const_mul (2 * m)))
        (ht0.const_mul (m ^ 2)), integral_sub (ht2 : Integrable (I (fun y' ↦ V y' * V y') x) μ₂)
        ((ht1 : Integrable (I V x) μ₂).const_mul (2 * m)), integral_const_mul, integral_const_mul,
      show ∫ y, I (fun _ ↦ 1) x y ∂μ₂ = 1 from cea_one hreg zeta hx]; change _ - (2 * m) * m +
        m ^ 2 * 1 = _; ring
  have heq : ∫ y, I (fun y' ↦ V y' * V y') x y ∂μ₂ = ∫ y, ({y' : 𝒳 | initState y' = initState
      x}.indicator (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε (fun a ↦ ε * zeta a) x y')
      * V y' * V y')) y ∂μ₂ := integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
    by_cases hy : initState y = initState x <;> simp [I, ceInd, Set.mem_ofPred_eq, hy, mul_assoc])
  have hsq : 0 ≤ ∫ y, I (fun y' ↦ (V y' - m) ^ 2) x y ∂μ₂ := integral_nonneg fun y ↦
    Set.indicator_nonneg (fun _ _ ↦ by positivity) y; change _ ≤ _ - m * m; rw [← heq]; linarith

/-- Strict convexity of `\mathcal{J}(\zeta)` on `\mathbb{R}_{\ge 0}^A` under conditional
feature-covariance non-degeneracy (`CovNonDegenerate`, Proposition 2). -/
theorem rescaledDualIntegral_strictConvexOn_nonneg (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hlog : Integrable (fun x ↦ Real.log (μ₂.real {y' | initState y' = initState x})) μ₁)
    (hcov : CovNonDegenerate initState μ₁ μ₂ c f ε) : StrictConvexOn ℝ {zeta : Fin A → ℝ |
      ∀ a, 0 ≤ zeta a} (rescaledDualIntegral initState μ₁ μ₂ c f ε) := by
  refine ⟨fun _ h1 _ h2 _ _ ha hb _ i ↦ add_nonneg (mul_nonneg ha (h1 i)) (mul_nonneg hb (h2 i)),
    fun zeta₁ h1 zeta₂ h2 hne a b ha hb hab ↦ ?_⟩
  let v := zeta₂ - zeta₁; let path (t : ℝ) := zeta₁ + t • v; let g (t : ℝ) :=
    rescaledDualIntegral initState μ₁ μ₂ c f ε (path t)
  have hpd (t : ℝ) : HasDerivAt path v t := by
    simpa [path] using ((hasDerivAt_id t).smul_const v).const_add zeta₁
  have hgd (t : ℝ) : HasDerivAt g ((rescaledDualGrad initState μ₁ μ₂ c f ε (path t)) v) t :=
    (hasFDerivAt_rescaledDualIntegral hreg hlog (path t)).comp_hasDerivAt t (hpd t)
  have hg' (t : ℝ) : HasDerivAt (fun s ↦ (rescaledDualGrad initState μ₁ μ₂ c f ε (path s)) v)
      ((rescaledDualHessianCLM initState μ₁ μ₂ c f ε (path t) v) v) t := by
    simpa using ((hasFDerivAt_rescaledDualGrad hreg (path t)).comp_hasDerivAt t (hpd t)).clm_apply
      (hasDerivAt_const t v)
  have hstrict : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) g := by
    refine strictConvexOn_of_deriv2_pos' (convex_Icc 0 1) (continuous_iff_continuousAt.mpr fun t ↦
      (hgd t).continuousAt).continuousOn fun t ht ↦ ?_
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, show deriv g = fun t ↦
        (rescaledDualGrad initState μ₁ μ₂ c f ε (path t)) v from funext fun s ↦ (hgd s).deriv,
      (hg' t).deriv, rescaledDualHessianCLM_apply hreg]
    have hmem (i : Fin A) : 0 ≤ path t i := by
      rw [show path t i = (1 - t) * zeta₁ i + t * zeta₂ i by
        simp only [path, v, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (h1 i)) (mul_nonneg ht.1 (h2 i))
    simpa only [rescaledDualHessian, sq, mul_assoc] using hcov (path t) hmem v
      (sub_ne_zero.mpr hne.symm)
  have hlhs : path (a * 0 + b * 1) = a • zeta₁ + b • zeta₂ := by
    ext i; simp only [path, v, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_zero,
      mul_one, zero_add, show a = 1 - b by linarith]; ring
  simpa only [g, hlhs, show path 1 = zeta₂ from by ext i; simp [path, v], smul_eq_mul, path,
    zero_smul, add_zero] using hstrict.2 (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_ne_one ha hb hab

end Papers.arxiv_2508_20059
