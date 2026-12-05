module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Bernardi, Alberto Lanconelli, "A
   note on Tricomi-type partial differential equations with white noise initial condition",
   arXiv:2509.11753v1, https://arxiv.org/abs/2509.11753v1, DOI:
   https://doi.org/10.1016/j.jde.2026.114176. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Compactness.Compact
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-! # Deterministic Tricomi Cauchy Problem and Probabilistic Representation

Formalization of Theorem 1.1 and Section 2 of Bernardi and Lanconelli (arXiv:2509.11753),
covering the deterministic Tricomi-type Cauchy problem
`u_tt(t, x) = t ^ α * u_xx(t, x)` with `u(0, x) = 0` and `u_t(0, x) = φ(x)`, its probabilistic
representation via Rademacher and symmetric beta laws, the integral kernel representation and
`L^2`/`L^1` regularity, classical uniqueness via characteristic-cone energy, and disproofs of
two source discrepancies (the missing factor of `2` in `c_γ` and the nonuniqueness /
non-contraction of the Section 2 Volterra equation and operator). Uses standard Lean axioms only.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2509_11753

section ParametersAndDensities

/-- Characteristic speed primitive `ξ(t) = (max t 0) ^ (α / 2 + 1) / (α / 2 + 1)`, extended by
`0` for `t ≤ 0` to avoid fractional powers of negative reals. -/
noncomputable def xi (α t : ℝ) : ℝ := (max t 0) ^ (α / 2 + 1) / (α / 2 + 1)
theorem xi_def : xi = fun α t ↦ (max t 0) ^ (α / 2 + 1) / (α / 2 + 1) := by rfl
@[simp] theorem xi_apply (α t : ℝ) : xi α t = (max t 0) ^ (α / 2 + 1) / (α / 2 + 1) := by rfl

theorem xi_nonneg {α : ℝ} (hα : 0 ≤ α) (t : ℝ) : 0 ≤ xi α t :=
  div_nonneg (Real.rpow_nonneg (le_max_right t 0) _) (by linarith)
theorem xi_pos {α t : ℝ} (hα : 0 ≤ α) (ht : 0 < t) : 0 < xi α t := by
  rw [xi_apply, max_eq_left ht.le]; exact div_pos (Real.rpow_pos_of_pos ht _) (by linarith)
theorem xi_of_nonpos {α t : ℝ} (hα : 0 ≤ α) (ht : t ≤ 0) : xi α t = 0 := by
  rw [xi_apply, max_eq_right ht, Real.zero_rpow (by linarith), zero_div]
theorem xi_zero {α : ℝ} (hα : 0 ≤ α) : xi α 0 = 0 := xi_of_nonpos hα le_rfl
theorem xi_zero_alpha {t : ℝ} (ht : 0 ≤ t) : xi 0 t = t := by
  rw [xi_apply, max_eq_left ht]; norm_num
theorem xi_eq_rpow {α t : ℝ} (ht : 0 ≤ t) : xi α t = t ^ (α / 2 + 1) / (α / 2 + 1) := by
  rw [xi_apply, max_eq_left ht]
private theorem hasDerivAt_xi_pow {α t : ℝ} (hα : 0 ≤ α) :
    HasDerivAt (fun s : ℝ ↦ s ^ (α / 2 + 1) / (α / 2 + 1)) (t ^ (α / 2)) t := by
  simpa [add_sub_cancel_right, mul_div_cancel_left₀ _ (by linarith : α / 2 + 1 ≠ 0)] using
    (Real.hasDerivAt_rpow_const (x := t) (p := α / 2 + 1)
      (Or.inr (by linarith))).div_const (α / 2 + 1)
theorem hasDerivAt_xi_of_pos {α t : ℝ} (hα : 0 ≤ α) (ht : 0 < t) :
    HasDerivAt (xi α) (t ^ (α / 2)) t :=
  (hasDerivAt_xi_pow hα).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun _ (hs : 0 < _) ↦ xi_eq_rpow hs.le)
theorem hasDerivWithinAt_xi {α t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t) :
    HasDerivWithinAt (xi α) (t ^ (α / 2)) (Set.Ici 0) t :=
  (hasDerivAt_xi_pow hα).hasDerivWithinAt.congr_of_mem (fun _ hs ↦ xi_eq_rpow hs) ht
theorem hasDerivAt_xi {α : ℝ} (hα : 0 < α) (t : ℝ) :
    HasDerivAt (xi α) ((max t 0) ^ (α / 2)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_right ht.le, Real.zero_rpow (by linarith)]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds ht) fun _ hs ↦ xi_of_nonpos hα.le hs.le)
  · rw [max_self, Real.zero_rpow (by linarith), hasDerivAt_iff_tendsto_slope]
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds 0 (Real.rpow_pos_of_pos hε (2 / α)))] with s hs
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, sub_zero,
      slope_def_field, xi_zero hα.le] at hs ⊢
    rcases le_or_gt s 0 with hs0 | hs0
    · rw [xi_of_nonpos hα.le hs0, zero_div, abs_zero]; exact hε
    · rw [xi_eq_rpow hs0.le, Real.rpow_add hs0, Real.rpow_one,
        show s ^ (α / 2) * s / (α / 2 + 1) / s = s ^ (α / 2) / (α / 2 + 1) by
          field_simp [hs0.ne'],
        abs_of_pos (div_pos (Real.rpow_pos_of_pos hs0 _) (by linarith))]
      have hlt := Real.rpow_lt_rpow hs0.le (abs_lt.1 hs).2 (by linarith : 0 < α / 2)
      rw [← Real.rpow_mul hε.le, show (2 / α) * (α / 2) = 1 by field_simp [hα.ne'],
        Real.rpow_one] at hlt
      exact (div_lt_self (Real.rpow_pos_of_pos hs0 _) (by linarith)).trans hlt
  · rw [max_eq_left ht.le]; exact hasDerivAt_xi_of_pos hα.le ht

/-- Beta kernel exponent `γ = α / (2 * (α + 2))`. -/
noncomputable def gamma (α : ℝ) : ℝ := α / (2 * (α + 2))
theorem gamma_def : gamma = fun α ↦ α / (2 * (α + 2)) := by rfl
@[simp] theorem gamma_apply (α : ℝ) : gamma α = α / (2 * (α + 2)) := by rfl
theorem gamma_zero : gamma 0 = 0 := by simp
theorem gamma_nonneg {α : ℝ} (hα : 0 ≤ α) : 0 ≤ gamma α := div_nonneg hα (by linarith)
theorem gamma_lt_half {α : ℝ} (hα : 0 ≤ α) : gamma α < 1 / 2 := by
  rw [gamma_apply, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
theorem one_sub_gamma_pos {α : ℝ} (hα : 0 ≤ α) : 0 < 1 - gamma α := by linarith [gamma_lt_half hα]

/-- Paper normalizing constant `Γ(3/2 - γ) / (√π * Γ(1 - γ))`, which misses a factor of `2`. -/
noncomputable def cGammaPaper (γ : ℝ) : ℝ :=
  Real.Gamma (3 / 2 - γ) / (Real.sqrt Real.pi * Real.Gamma (1 - γ))
theorem cGammaPaper_def : cGammaPaper =
    fun γ ↦ Real.Gamma (3 / 2 - γ) / (Real.sqrt Real.pi * Real.Gamma (1 - γ)) := by rfl
@[simp] theorem cGammaPaper_apply (γ : ℝ) : cGammaPaper γ =
    Real.Gamma (3 / 2 - γ) / (Real.sqrt Real.pi * Real.Gamma (1 - γ)) := by rfl
theorem cGammaPaper_pos {γ : ℝ} (hγ : γ < 1) : 0 < cGammaPaper γ :=
  div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.sqrt_pos.2 Real.pi_pos) (Real.Gamma_pos_of_pos (by linarith)))
theorem cGammaPaper_zero : cGammaPaper 0 = 1 / 2 := by
  rw [cGammaPaper_apply, sub_zero, sub_zero, Real.Gamma_one,
    show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]; field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne']

/-- Repaired normalizing constant `2 * cGammaPaper γ` making `tricomiBetaDensity` a genuine
probability density on `(0, 1)`. -/
noncomputable def cGamma (γ : ℝ) : ℝ := 2 * cGammaPaper γ
theorem cGamma_def : cGamma = fun γ ↦ 2 * cGammaPaper γ := by rfl
@[simp] theorem cGamma_apply (γ : ℝ) : cGamma γ = 2 * cGammaPaper γ := by rfl
theorem cGamma_pos {γ : ℝ} (hγ : γ < 1) : 0 < cGamma γ := mul_pos zero_lt_two (cGammaPaper_pos hγ)
theorem cGamma_zero : cGamma 0 = 1 := by rw [cGamma_apply, cGammaPaper_zero]; norm_num
theorem cGamma_eq_two_div_beta {γ : ℝ} (hγ : γ < 1) :
    cGamma γ = 2 / ProbabilityTheory.beta (1 / 2) (1 - γ) := by
  rw [cGamma_apply, cGammaPaper_apply, ProbabilityTheory.beta, Real.Gamma_one_half_eq,
    show (1 / 2 : ℝ) + (1 - γ) = 3 / 2 - γ by ring]
  field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < 1 - γ)).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < 3 / 2 - γ)).ne']
theorem cGamma_gamma_eq_beta {α : ℝ} (hα : 0 ≤ α) :
    cGamma (gamma α) = 2 / ProbabilityTheory.beta (1 / 2) (1 - gamma α) :=
  cGamma_eq_two_div_beta (by linarith [gamma_lt_half hα])
theorem cGamma_mul_integral_one_sub_sq_rpow {γ : ℝ} (hγ : γ < 1) :
    cGamma γ * ∫ y in Set.Ioo (0 : ℝ) 1, (1 - y ^ 2) ^ (-γ) = 1 := by
  have hval : ∫ y in Set.Ioo (0 : ℝ) 1, (1 - y ^ 2) ^ (-γ) =
      ProbabilityTheory.beta (1 / 2) (1 - γ) / 2 := by
    rw [integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le zero_le_one,
      show (∫ y in (0 : ℝ)..1, (1 - y ^ 2) ^ (-γ)) =
        ∫ t in (0 : ℝ)..1, (1 - t ^ (2 : ℝ)) ^ (1 - γ - 1) from
        intervalIntegral.integral_congr fun y _ ↦ by
          rw [Real.rpow_two, show 1 - γ - 1 = -γ by ring]]
    simpa [one_div] using
      TauCeti.integral_one_sub_rpow_rpow (p := (2 : ℝ)) (b := 1 - γ) (by norm_num) (by linarith)
  rw [hval, cGamma_eq_two_div_beta hγ, div_mul_div_comm, mul_comm 2, div_self (mul_ne_zero
    (ProbabilityTheory.beta_pos (by norm_num) (by linarith)).ne' two_ne_zero)]

/-- Density `p_Y(y) = c * (1 - y ^ 2) ^ (-γ)` on `(0, 1)` and `0` elsewhere. -/
noncomputable def tricomiBetaDensity (c γ y : ℝ) : ℝ :=
  if y ∈ Set.Ioo (0 : ℝ) 1 then c * (1 - y ^ 2) ^ (-γ) else 0
theorem tricomiBetaDensity_def : tricomiBetaDensity = fun c γ y ↦
    if y ∈ Set.Ioo (0 : ℝ) 1 then c * (1 - y ^ 2) ^ (-γ) else 0 := by rfl
@[simp] theorem tricomiBetaDensity_apply (c γ y : ℝ) : tricomiBetaDensity c γ y =
    if y ∈ Set.Ioo (0 : ℝ) 1 then c * (1 - y ^ 2) ^ (-γ) else 0 := by rfl
private theorem tricomiBetaDensity_nonneg {c γ : ℝ} (hc : 0 ≤ c) (y : ℝ) :
    0 ≤ tricomiBetaDensity c γ y := by
  rw [tricomiBetaDensity_apply]; split_ifs with hy
  exacts [mul_nonneg hc (Real.rpow_nonneg (by nlinarith [hy.1, hy.2]) _), le_rfl]
private theorem measurable_tricomiBetaDensity (c γ : ℝ) :
    Measurable (tricomiBetaDensity c γ) := by
  rw [tricomiBetaDensity_def]; exact Measurable.ite measurableSet_Ioo (measurable_const.mul
    ((measurable_const.sub (measurable_id.pow_const 2)).pow_const (-γ))) measurable_const
private theorem integrableOn_Ioo_zero_one_one_sub_sq_rpow {γ : ℝ} (hγ : γ < 1) :
    IntegrableOn (fun y : ℝ ↦ (1 - y ^ 2) ^ (-γ)) (Set.Ioo 0 1) :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (TauCeti.intervalIntegrable_one_sub_rpow_rpow (p := (2 : ℝ)) (b := 1 - γ)
      (by norm_num) (by linarith))).congr_fun
    (fun _ _ ↦ by dsimp only; rw [Real.rpow_two, show 1 - γ - 1 = -γ by ring]) measurableSet_Ioo
private theorem tricomiBetaDensity_eq_indicator (c γ : ℝ) :
    tricomiBetaDensity c γ = (Set.Ioo (0 : ℝ) 1).indicator (fun y ↦ c * (1 - y ^ 2) ^ (-γ)) :=
  funext fun y ↦ by simp [tricomiBetaDensity_apply, Set.indicator_apply]
private theorem integral_tricomiBetaDensity (c γ : ℝ) :
    ∫ y : ℝ, tricomiBetaDensity c γ y = c * ∫ y in Set.Ioo (0 : ℝ) 1, (1 - y ^ 2) ^ (-γ) := by
  rw [tricomiBetaDensity_eq_indicator, integral_indicator measurableSet_Ioo, integral_const_mul]

/-- Beta probability measure on `ℝ` with repaired density `tricomiBetaDensity (cGamma γ) γ`. -/
noncomputable def tricomiBetaMeasure (α : ℝ) : Measure ℝ :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (tricomiBetaDensity (cGamma (gamma α)) (gamma α) y))
theorem tricomiBetaMeasure_def : tricomiBetaMeasure = fun α ↦ volume.withDensity
    (fun y ↦ ENNReal.ofReal (tricomiBetaDensity (cGamma (gamma α)) (gamma α) y)) := by rfl
@[simp] theorem tricomiBetaMeasure_apply (α : ℝ) : tricomiBetaMeasure α = volume.withDensity
    (fun y ↦ ENNReal.ofReal (tricomiBetaDensity (cGamma (gamma α)) (gamma α) y)) := by rfl
theorem isProbabilityMeasure_tricomiBetaMeasure {α : ℝ} (hα : 0 ≤ α) :
    IsProbabilityMeasure (tricomiBetaMeasure α) := by
  have hγ : gamma α < 1 := by linarith [gamma_lt_half hα]
  have hint : Integrable (tricomiBetaDensity (cGamma (gamma α)) (gamma α)) volume :=
    tricomiBetaDensity_eq_indicator _ _ ▸ IntegrableOn.integrable_indicator
      ((integrableOn_Ioo_zero_one_one_sub_sq_rpow hγ).const_mul _) measurableSet_Ioo
  refine ⟨?_⟩
  rw [tricomiBetaMeasure_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall (tricomiBetaDensity_nonneg (cGamma_pos hγ).le)),
    integral_tricomiBetaDensity, cGamma_mul_integral_one_sub_sq_rpow hγ, ENNReal.ofReal_one]

/-- Product law of the Rademacher variable `Z` and the repaired beta variable `Y`. -/
noncomputable def rademacherBetaMeasure (α : ℝ) : Measure (ℝ × ℝ) :=
  TauCeti.Probability.rademacherMeasure.prod (tricomiBetaMeasure α)
theorem rademacherBetaMeasure_def : rademacherBetaMeasure =
    fun α ↦ TauCeti.Probability.rademacherMeasure.prod (tricomiBetaMeasure α) := by rfl
@[simp] theorem rademacherBetaMeasure_apply (α : ℝ) : rademacherBetaMeasure α =
    TauCeti.Probability.rademacherMeasure.prod (tricomiBetaMeasure α) := by rfl
theorem isProbabilityMeasure_rademacherBetaMeasure {α : ℝ} (hα : 0 ≤ α) :
    IsProbabilityMeasure (rademacherBetaMeasure α) := by
  have := isProbabilityMeasure_tricomiBetaMeasure hα
  rw [rademacherBetaMeasure_apply]; infer_instance
theorem indepFun_rademacherBetaMeasure {α : ℝ} (hα : 0 ≤ α) :
    ProbabilityTheory.IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (rademacherBetaMeasure α) := by
  have := isProbabilityMeasure_tricomiBetaMeasure hα; rw [rademacherBetaMeasure_apply]
  exact ProbabilityTheory.indepFun_prod measurable_id measurable_id
private theorem ae_mem_rademacherBetaMeasure {α : ℝ} (hα : 0 ≤ α) :
    ∀ᵐ z ∂(rademacherBetaMeasure α), z ∈ ({(-1 : ℝ), 1} : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 1 := by
  have := isProbabilityMeasure_tricomiBetaMeasure hα
  have hbeta : ∀ᵐ y ∂(tricomiBetaMeasure α), y ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_iff]; change (tricomiBetaMeasure α) (Set.Ioo (0 : ℝ) 1)ᶜ = 0
    rw [tricomiBetaMeasure_apply, withDensity_apply _ measurableSet_Ioo.compl]
    exact setLIntegral_eq_zero measurableSet_Ioo.compl fun y hy ↦ by
      rw [tricomiBetaDensity_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hy,
        ENNReal.ofReal_zero]; rfl
  have hrad : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, x ∈ ({(-1 : ℝ), 1} : Set ℝ) :=
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id).mono
      fun x hx ↦ by rcases hx with rfl | rfl <;> simp
  rw [rademacherBetaMeasure_apply, Measure.ae_prod_mem_iff_ae_ae_mem
    ((by simp : MeasurableSet ({(-1 : ℝ), 1} : Set ℝ)).prod measurableSet_Ioo)]
  exact hrad.mono fun _ hx ↦ hbeta.mono fun _ hy ↦ ⟨hx, hy⟩
private theorem integrable_of_continuous_normed {α : ℝ} (hα : 0 ≤ α) {E : Type*}
    [NormedAddCommGroup E] {f : ℝ × ℝ → E} (hf : Continuous f) :
    Integrable f (rademacherBetaMeasure α) := by
  have := isProbabilityMeasure_rademacherBetaMeasure hα
  have hK : IsCompact (({(-1 : ℝ), 1} : Set ℝ) ×ˢ Set.Icc (0 : ℝ) 1) :=
    (by simp : IsCompact ({(-1 : ℝ), 1} : Set ℝ)).prod isCompact_Icc
  obtain ⟨z₀, -, hz₀⟩ := hK.exists_isMaxOn ⟨(1, 0), by simp, by simp⟩ hf.norm.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable ‖f z₀‖
    ((ae_mem_rademacherBetaMeasure hα).mono fun z hz ↦ hz₀ ⟨hz.1, hz.2.1.le, hz.2.2.le⟩)
private theorem integral_tricomiBetaMeasure {α : ℝ} (hα : 0 ≤ α) (g : ℝ → ℝ) :
    ∫ y, g y ∂(tricomiBetaMeasure α) =
      cGamma (gamma α) * ∫ y in (0 : ℝ)..1, g y * (1 - y ^ 2) ^ (-gamma α) := by
  have hγ : gamma α < 1 := by linarith [gamma_lt_half hα]
  rw [tricomiBetaMeasure_apply, integral_withDensity_eq_integral_toReal_smul
    ((measurable_tricomiBetaDensity _ _).ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun y ↦ (ENNReal.ofReal (tricomiBetaDensity (cGamma (gamma α)) (gamma α) y)).toReal •
        g y) = (Set.Ioo (0 : ℝ) 1).indicator (fun y ↦ cGamma (gamma α) *
          (g y * (1 - y ^ 2) ^ (-gamma α))) from funext fun y ↦ by
      rw [ENNReal.toReal_ofReal (tricomiBetaDensity_nonneg (cGamma_pos hγ).le y), smul_eq_mul,
        tricomiBetaDensity_apply, Set.indicator_apply]; split_ifs <;> ring,
    integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]
private theorem integral_rademacherBetaMeasure {α : ℝ} (hα : 0 ≤ α) {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) :
    ∫ z : ℝ × ℝ, f z ∂(rademacherBetaMeasure α) = (cGamma (gamma α) / 2) *
      ((∫ y in (0 : ℝ)..1, f (-1, y) * (1 - y ^ 2) ^ (-gamma α)) +
       (∫ y in (0 : ℝ)..1, f (1, y) * (1 - y ^ 2) ^ (-gamma α))) := by
  have := isProbabilityMeasure_tricomiBetaMeasure hα
  rw [rademacherBetaMeasure_apply, MeasureTheory.integral_prod f
      (integrable_of_continuous_normed hα hf), TauCeti.Probability.integral_rademacherMeasure]
  simp only [smul_eq_mul, integral_tricomiBetaMeasure hα]; ring

end ParametersAndDensities

section CoreDefinitions

/-- Probabilistic representation formula `u(t, x) = t * E[φ(x + ξ(t) Z Y)]`. -/
noncomputable def tricomiSol (α : ℝ) (φ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  t * ∫ z : ℝ × ℝ, φ (x + xi α t * z.1 * z.2) ∂(rademacherBetaMeasure α)
theorem tricomiSol_def : tricomiSol = fun α φ t x ↦
    t * ∫ z : ℝ × ℝ, φ (x + xi α t * z.1 * z.2) ∂(rademacherBetaMeasure α) := by rfl
@[simp] theorem tricomiSol_apply (α : ℝ) (φ : ℝ → ℝ) (t x : ℝ) : tricomiSol α φ t x =
    t * ∫ z : ℝ × ℝ, φ (x + xi α t * z.1 * z.2) ∂(rademacherBetaMeasure α) := by rfl

/-- Deterministic Tricomi integral kernel on `[x - ξ(t), x + ξ(t)]` for `t > 0`, extended by `0`
for `t ≤ 0`. -/
noncomputable def tricomiKernel (α t x y : ℝ) : ℝ :=
  if 0 < t then Set.indicator (Set.Icc (x - xi α t) (x + xi α t))
    (fun y ↦ (t / (2 * xi α t)) * cGamma (gamma α) * (1 - ((x - y) / xi α t) ^ 2) ^ (-gamma α)) y
  else 0
theorem tricomiKernel_def : tricomiKernel = fun α t x y ↦
    if 0 < t then Set.indicator (Set.Icc (x - xi α t) (x + xi α t)) (fun y ↦
      (t / (2 * xi α t)) * cGamma (gamma α) * (1 - ((x - y) / xi α t) ^ 2) ^ (-gamma α)) y
    else 0 := by rfl
@[simp] theorem tricomiKernel_apply (α t x y : ℝ) : tricomiKernel α t x y =
    if 0 < t then Set.indicator (Set.Icc (x - xi α t) (x + xi α t)) (fun y ↦
      (t / (2 * xi α t)) * cGamma (gamma α) * (1 - ((x - y) / xi α t) ^ 2) ^ (-gamma α)) y
    else 0 := by rfl

/-- Predicate stating that `u` is a classical `C^2([0, ∞) × ℝ)` solution of the Tricomi Cauchy
problem `u_tt = t ^ α * u_xx` (`t > 0`), `u(0, x) = 0`, `u_t(0, x) = φ(x)`. -/
def IsClassicalTricomiSol (α : ℝ) (φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry u) (Set.Ici 0 ×ˢ Set.univ) ∧
    (∀ x, u 0 x = 0 ∧ HasDerivWithinAt (fun s ↦ u s x) (φ x) (Set.Ici 0) 0) ∧
    (∀ t > 0, ∀ x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t =
      t ^ α * deriv (fun y ↦ deriv (fun z ↦ u t z) y) x)
theorem isClassicalTricomiSol_def (α : ℝ) (φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsClassicalTricomiSol α φ u = (ContDiffOn ℝ 2 (Function.uncurry u) (Set.Ici 0 ×ˢ Set.univ) ∧
      (∀ x, u 0 x = 0 ∧ HasDerivWithinAt (fun s ↦ u s x) (φ x) (Set.Ici 0) 0) ∧
      (∀ t > 0, ∀ x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t =
        t ^ α * deriv (fun y ↦ deriv (fun z ↦ u t z) y) x)) := by rfl
@[simp] theorem isClassicalTricomiSol_iff (α : ℝ) (φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsClassicalTricomiSol α φ u ↔ (ContDiffOn ℝ 2 (Function.uncurry u) (Set.Ici 0 ×ˢ Set.univ) ∧
      (∀ x, u 0 x = 0 ∧ HasDerivWithinAt (fun s ↦ u s x) (φ x) (Set.Ici 0) 0) ∧
      (∀ t > 0, ∀ x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t =
        t ^ α * deriv (fun y ↦ deriv (fun z ↦ u t z) y) x)) := Iff.rfl

/-- Section 2 ODE system `\eqref{ODE}` for the characteristic speed primitive `ξ`. -/
def SolvesXiODE (α : ℝ) (ξ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 ξ (Set.Ioi 0) ∧ ContinuousOn ξ (Set.Ici 0) ∧ ξ 0 = 0 ∧
    (∀ t > 0, (2 * deriv ξ t + t * deriv (deriv ξ) t) * ξ t / (2 * (1 - gamma α)) = t ^ (α + 1)) ∧
    (∀ t > 0, t * (deriv ξ t) ^ 2 -
      (2 * deriv ξ t + t * deriv (deriv ξ) t) * ξ t / (2 * (1 - gamma α)) = 0)
theorem solvesXiODE_def (α : ℝ) (ξ : ℝ → ℝ) : SolvesXiODE α ξ = (ContDiffOn ℝ 2 ξ (Set.Ioi 0) ∧
    ContinuousOn ξ (Set.Ici 0) ∧ ξ 0 = 0 ∧ (∀ t > 0, (2 * deriv ξ t + t * deriv (deriv ξ) t) *
      ξ t / (2 * (1 - gamma α)) = t ^ (α + 1)) ∧ (∀ t > 0, t * (deriv ξ t) ^ 2 -
        (2 * deriv ξ t + t * deriv (deriv ξ) t) * ξ t / (2 * (1 - gamma α)) = 0)) := by rfl
@[simp] theorem solvesXiODE_iff (α : ℝ) (ξ : ℝ → ℝ) : SolvesXiODE α ξ ↔
    (ContDiffOn ℝ 2 ξ (Set.Ioi 0) ∧ ContinuousOn ξ (Set.Ici 0) ∧ ξ 0 = 0 ∧
      (∀ t > 0, (2 * deriv ξ t + t * deriv (deriv ξ) t) * ξ t / (2 * (1 - gamma α)) =
        t ^ (α + 1)) ∧ (∀ t > 0, t * (deriv ξ t) ^ 2 -
          (2 * deriv ξ t + t * deriv (deriv ξ) t) * ξ t / (2 * (1 - gamma α)) = 0)) := Iff.rfl

end CoreDefinitions

section Errata

/-- **Erratum 1 (density normalization)**: for all `α ≥ 0`, the literal paper density `p_Y` with
constant `cGammaPaper` integrates to `1 / 2` over `ℝ` rather than `1`. -/
theorem tricomiBetaDensity_paper_integral_eq_half {α : ℝ} (hα : 0 ≤ α) :
    ∫ y : ℝ, tricomiBetaDensity (cGammaPaper (gamma α)) (gamma α) y = 1 / 2 := by
  have hγ : gamma α < 1 := by linarith [gamma_lt_half hα]
  rw [integral_tricomiBetaDensity (cGammaPaper (gamma α)) (gamma α),
    show cGammaPaper (gamma α) = (1 / 2) * cGamma (gamma α) by rw [cGamma_apply]; ring,
    mul_assoc, cGamma_mul_integral_one_sub_sq_rpow hγ, mul_one]
theorem tricomiBetaDensity_paper_integral_ne_one {α : ℝ} (hα : 0 ≤ α) :
    ∫ y : ℝ, tricomiBetaDensity (cGammaPaper (gamma α)) (gamma α) y ≠ 1 := by
  rw [tricomiBetaDensity_paper_integral_eq_half hα]; norm_num

/-- **Erratum 1 (integral representation)**: for `α = 0` and `φ ≡ 1`, the literal paper formula
`\eqref{integral rep}` using `cGammaPaper` evaluates to `t / 2` for `t ≥ 0`, hence has initial
`t`-derivative `1 / 2 ≠ 1 = φ 0` and fails to solve the Tricomi Cauchy problem. -/
theorem tricomi_integral_rep_paper_fails_ic :
    let uPaper : ℝ → ℝ → ℝ := fun t x ↦ (t / (2 * xi 0 t)) * ∫ y in (x - xi 0 t)..(x + xi 0 t),
      (1 : ℝ) * cGammaPaper (gamma 0) * (1 - ((x - y) / xi 0 t) ^ 2) ^ (-gamma 0)
    (∀ t ≥ 0, ∀ x, uPaper t x = t / 2) ∧
      (∀ x, HasDerivWithinAt (fun s ↦ uPaper s x) (1 / 2) (Set.Ici 0) 0) ∧
      ¬ IsClassicalTricomiSol 0 (fun _ ↦ (1 : ℝ)) uPaper := by
  intro uPaper
  have heval : ∀ t ≥ 0, ∀ x, uPaper t x = t / 2 := fun t ht x ↦ by
    dsimp only [uPaper]; rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · rw [xi_zero_alpha ht, gamma_zero, neg_zero]
      simp only [one_mul, Real.rpow_zero, mul_one, intervalIntegral.integral_const, smul_eq_mul,
        cGammaPaper_zero]
      field_simp [ht_pos.ne']; ring
  have hderiv : ∀ x, HasDerivWithinAt (fun s ↦ uPaper s x) (1 / 2) (Set.Ici 0) 0 := fun x ↦
    ((by simpa using (hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ) :
      HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) 0).hasDerivWithinAt).congr_of_mem
      (fun s (hs : 0 ≤ s) ↦ heval s hs x) le_rfl
  refine ⟨heval, hderiv, fun hsol ↦ ?_⟩
  exact absurd (((hsol.2.1 0).2.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)).symm.trans
    ((hderiv 0).derivWithin (uniqueDiffOn_Ici 0 0 le_rfl))) (by dsimp; norm_num)

/-- **Erratum 2 (Volterra equation nonuniqueness)**: for every `α ≥ 0`, `T > 0`, and scalar
`c : ℝ`, `g(t) = c * (max t 0) ^ (α / 2 + 1)` belongs to `C^1([0, T])`, vanishes at `0`, and
solves `\eqref{eq:20}`; in particular `0` and `t ↦ (max t 0) ^ (α / 2 + 1)` are distinct
solutions. -/
theorem section2_volterra_nonunique {α T : ℝ} (hα : 0 ≤ α) (hT : 0 < T) :
    (∀ c : ℝ,
      let g : ℝ → ℝ := fun t ↦ c * (max t 0) ^ (α / 2 + 1)
      ContDiffOn ℝ 1 g (Set.Icc 0 T) ∧ g 0 = 0 ∧
        ∀ t ∈ Set.Icc 0 T,
          t * g t ^ 2 = 2 * (3 - 2 * gamma α) *
            ∫ s in (0 : ℝ)..t, (t - s) * s * (derivWithin g (Set.Icc 0 T) s) ^ 2) ∧
    (∃ g₁ g₂ : ℝ → ℝ,
      ContDiffOn ℝ 1 g₁ (Set.Icc 0 T) ∧ g₁ 0 = 0 ∧
      ContDiffOn ℝ 1 g₂ (Set.Icc 0 T) ∧ g₂ 0 = 0 ∧
      (∀ t ∈ Set.Icc 0 T,
        t * g₁ t ^ 2 = 2 * (3 - 2 * gamma α) *
          ∫ s in (0 : ℝ)..t, (t - s) * s * (derivWithin g₁ (Set.Icc 0 T) s) ^ 2) ∧
      (∀ t ∈ Set.Icc 0 T,
        t * g₂ t ^ 2 = 2 * (3 - 2 * gamma α) *
          ∫ s in (0 : ℝ)..t, (t - s) * s * (derivWithin g₂ (Set.Icc 0 T) s) ^ 2) ∧
      g₁ T ≠ g₂ T) := by
  suffices hforall : _ from ⟨hforall, by
    rcases hforall 0 with ⟨hc0, hz0, heq0⟩; rcases hforall 1 with ⟨hc1, hz1, heq1⟩
    refine ⟨_, _, hc0, hz0, hc1, hz1, heq0, heq1, ?_⟩
    simp only [zero_mul, one_mul, max_eq_left hT.le]; exact ne_of_lt (Real.rpow_pos_of_pos hT _)⟩
  intro c g
  have hg0 : g 0 = 0 := by simp [g, Real.zero_rpow (by linarith : α / 2 + 1 ≠ 0)]
  have hderiv : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt g (c * (α / 2 + 1) * s ^ (α / 2)) (Set.Icc 0 T) s := fun s hs ↦ by
    have hr := (Real.hasDerivAt_rpow_const (x := s) (p := α / 2 + 1)
      (Or.inr (by linarith))).const_mul c
    rw [add_sub_cancel_right, ← mul_assoc] at hr
    exact hr.hasDerivWithinAt.congr_of_mem
      (fun x (hx : x ∈ Set.Icc 0 T) ↦ by simp [g, max_eq_left hx.1]) hs
  have hc1 : ContDiffOn ℝ 1 g (Set.Icc 0 T) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by norm_num,
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (uniqueDiffOn_Icc hT)]
    refine ⟨fun h ↦ by simp at h,
      fun s ↦ (c * (α / 2 + 1) * s ^ (α / 2)) • ContinuousLinearMap.id ℝ ℝ,
      by rw [contDiffOn_zero]; exact (continuousOn_const.mul (Continuous.continuousOn
        (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)))).smul continuousOn_const,
      fun s hs ↦ by convert (hderiv s hs).hasFDerivWithinAt using 1; ext; simp [mul_comm]⟩
  refine ⟨hc1, hg0, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [hg0]
  · have hcongr : Set.EqOn (fun s ↦ (t - s) * s * (derivWithin g (Set.Icc 0 T) s) ^ 2)
        (fun s ↦ c ^ 2 * (α / 2 + 1) ^ 2 * (t * s ^ (α + 1) - s ^ (α + 2)))
        (Set.uIcc 0 t) := fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs; dsimp only
      rw [(hderiv s ⟨hs.1, hs.2.trans ht.2⟩).derivWithin
        (uniqueDiffOn_Icc hT s ⟨hs.1, hs.2.trans ht.2⟩)]
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simp [Real.zero_rpow (by linarith : α + 1 ≠ 0), Real.zero_rpow (by linarith : α + 2 ≠ 0)]
      · rw [mul_pow, show (s ^ (α / 2)) ^ 2 = s ^ α by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hs.1]; norm_num,
          show (t - s) * s * ((c * (α / 2 + 1)) ^ 2 * s ^ α) =
            c ^ 2 * (α / 2 + 1) ^ 2 * (t * (s * s ^ α) - s ^ 2 * s ^ α) by ring,
          show s * s ^ α = s ^ (α + 1) by rw [Real.rpow_add hs_pos, Real.rpow_one, mul_comm],
          show s ^ 2 * s ^ α = s ^ (α + 2) by
            rw [← Real.rpow_two s, ← Real.rpow_add hs_pos, add_comm (2 : ℝ) α]]
    have hpow1 : (t ^ (α / 2 + 1)) ^ 2 = t ^ (α + 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.1]; congr 1; ring
    have hpow2 : t * t ^ (α + 2) = t ^ (α + 3) := by
      rw [← Real.rpow_one_add' ht.1 (by linarith : 1 + (α + 2) ≠ 0)]; congr 1; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((intervalIntegral.intervalIntegrable_rpow
        (Or.inl (by linarith))).const_mul t)
        (intervalIntegral.intervalIntegrable_rpow (Or.inl (by linarith))),
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith : α + 1 + 1 ≠ 0),
      Real.zero_rpow (by linarith : α + 2 + 1 ≠ 0), sub_zero, sub_zero]
    simp only [g, max_eq_left ht.1, show α + 1 + 1 = α + 2 by ring,
      show α + 2 + 1 = α + 3 by ring]
    rw [mul_pow, hpow1, ← mul_assoc, mul_comm t (c ^ 2), mul_assoc, hpow2, gamma_apply,
      show t * (t ^ (α + 2) / (α + 2)) = t ^ (α + 3) / (α + 2) by rw [← mul_div_assoc, hpow2]]
    field_simp [(by linarith : α + 2 ≠ 0), (by linarith : α + 3 ≠ 0)]; ring

/-- Section 2 Volterra operator `T(g)(t)` from `\eqref{eq:20}`, extended by `0` for `t ≤ 0`. -/
noncomputable def volterraOp (α : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else Real.sqrt (2 * (3 - 2 * gamma α) / t * ∫ s in (0 : ℝ)..t, (t - s) * s * (deriv g s) ^ 2)
theorem volterraOp_def :
    volterraOp = fun α g t ↦ if t ≤ 0 then 0 else Real.sqrt
      (2 * (3 - 2 * gamma α) / t * ∫ s in (0 : ℝ)..t, (t - s) * s * (deriv g s) ^ 2) := by rfl
@[simp] theorem volterraOp_apply (α : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    volterraOp α g t = if t ≤ 0 then 0 else Real.sqrt
      (2 * (3 - 2 * gamma α) / t * ∫ s in (0 : ℝ)..t, (t - s) * s * (deriv g s) ^ 2) := by rfl

/-- **Erratum 2 (non-contraction)**: for EVERY `α ≥ 0` and EVERY `T > 0`, there exist `g₁, g₂`
in `C^1(ℝ)` vanishing at `0` whose images under `volterraOp α` lie in `C^1([0, T])` and vanish
at `0`, while `|deriv (volterraOp α g₁) T - deriv (volterraOp α g₂) T|` strictly exceeds
`sup_{t ∈ [0, T]} |deriv g₁ t - deriv g₂ t|`. -/
theorem section2_volterra_operator_not_contraction {α T : ℝ} (hα : 0 ≤ α) (hT : 0 < T) :
    ∃ g₁ g₂ : ℝ → ℝ,
      ContDiff ℝ 1 g₁ ∧ g₁ 0 = 0 ∧
      ContDiff ℝ 1 g₂ ∧ g₂ 0 = 0 ∧
      ContDiffOn ℝ 1 (volterraOp α g₁) (Set.Icc 0 T) ∧ volterraOp α g₁ 0 = 0 ∧
      ContDiffOn ℝ 1 (volterraOp α g₂) (Set.Icc 0 T) ∧ volterraOp α g₂ 0 = 0 ∧
      0 < |deriv g₁ T - deriv g₂ T| ∧
      (∀ t ∈ Set.Icc 0 T, |deriv g₁ t - deriv g₂ t| ≤ |deriv g₁ T - deriv g₂ T|) ∧
      |deriv g₁ T - deriv g₂ T| < |deriv (volterraOp α g₁) T - deriv (volterraOp α g₂) T| := by
  set L : ℝ := 3 - 2 * gamma α
  have hL2_pos : 0 < L - 2 := by
    rw [show L - 2 = 2 / (α + 2) by dsimp only [L]; rw [gamma_apply]; field_simp; ring]
    positivity
  set p : ℕ := Nat.floor (1 / (L - 2)) + 1; have hL_pos : 0 < L := by linarith
  have hp_mul : 1 < (L - 2) * ((p : ℝ) + 1) := by
    have h1 : 1 < (L - 2) * (p : ℝ) :=
      (div_lt_iff₀' hL2_pos).1 (by dsimp only [p]; push_cast; exact Nat.lt_floor_add_one _)
    nlinarith
  set C : ℝ := Real.sqrt (L / (((p : ℝ) + 1) * (2 * (p : ℝ) + 3)))
  have hC_nonneg : 0 ≤ C := Real.sqrt_nonneg _
  set g₁ : ℝ → ℝ := fun t ↦ t ^ (p + 1) / ((p : ℝ) + 1); set g₂ : ℝ → ℝ := fun _ ↦ 0
  have hg₁_deriv : ∀ s : ℝ, deriv g₁ s = s ^ p := fun s ↦ by
    rw [(by simpa [g₁] using (hasDerivAt_pow (p + 1) s).div_const ((p : ℝ) + 1) :
      HasDerivAt g₁ (((p + 1 : ℕ) : ℝ) * s ^ p / ((p : ℝ) + 1)) s).deriv]
    push_cast; field_simp [(by positivity : (p : ℝ) + 1 ≠ 0)]
  have hg₂_deriv : ∀ s : ℝ, deriv g₂ s = 0 := fun s ↦ deriv_const s 0
  have hT_eval : ∀ t : ℝ, 0 ≤ t → volterraOp α g₁ t = C * t ^ (p + 1) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [volterraOp_apply]
    · rw [volterraOp_apply, ite_eq_right_iff.mpr (fun h ↦ absurd ht_pos h.not_gt)]
      have hint : (∫ s in (0 : ℝ)..t, (t - s) * s * (deriv g₁ s) ^ 2) =
          t ^ (2 * p + 3) / ((2 * (p : ℝ) + 2) * (2 * (p : ℝ) + 3)) := by
        rw [show (fun s : ℝ ↦ (t - s) * s * (deriv g₁ s) ^ 2) = fun s ↦ t * s ^ (2 * p + 1) -
            s ^ (2 * p + 2) from funext fun s ↦ by rw [hg₁_deriv s]; ring,
          intervalIntegral.integral_sub ((intervalIntegral.intervalIntegrable_pow _).const_mul t)
            (intervalIntegral.intervalIntegrable_pow _), intervalIntegral.integral_const_mul,
          integral_pow, integral_pow, zero_pow (by positivity), zero_pow (by positivity),
          sub_zero, sub_zero]
        push_cast; field_simp [(by positivity : (2 * (p : ℝ) + 1 + 1) ≠ 0),
          (by positivity : (2 * (p : ℝ) + 2 + 1) ≠ 0)]; ring
      rw [hint, show 2 * (3 - 2 * gamma α) / t * (t ^ (2 * p + 3) /
          ((2 * (p : ℝ) + 2) * (2 * (p : ℝ) + 3))) = (C * t ^ (p + 1)) ^ 2 by
        change 2 * L / t * _ = _
        rw [mul_pow, Real.sq_sqrt (div_nonneg hL_pos.le (by positivity)),
          show (t ^ (p + 1)) ^ 2 = t ^ (2 * p + 2) by ring,
          show t ^ (2 * p + 3) = t ^ (2 * p + 2) * t by ring]
        field_simp [ht_pos.ne', (by positivity : (p : ℝ) + 1 ≠ 0),
          (by positivity : 2 * (p : ℝ) + 3 ≠ 0)],
        Real.sqrt_sq (mul_nonneg hC_nonneg (pow_nonneg ht _))]
  have hT2_eval : ∀ t : ℝ, volterraOp α g₂ t = 0 := fun t ↦ by
    rw [volterraOp_apply]; split_ifs <;> simp [hg₂_deriv]
  have hT1_deriv : deriv (volterraOp α g₁) T = C * ((p : ℝ) + 1) * T ^ p := by
    rw [(((hasDerivAt_pow (p + 1) T).const_mul C).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hT) fun s (hs : 0 < s) ↦ hT_eval s hs.le)).deriv]
    push_cast; ring
  have hT2_deriv : deriv (volterraOp α g₂) T = 0 := by
    rw [show volterraOp α g₂ = fun _ ↦ 0 from funext hT2_eval, deriv_const]
  refine ⟨g₁, g₂, ((contDiff_id.pow (p + 1)).div_const _).of_le le_top, by simp [g₁],
    contDiff_const, rfl, ((contDiff_const.mul (contDiff_id.pow (p + 1))).contDiffOn.of_le
      le_top).congr fun t ht ↦ hT_eval t ht.1, (hT_eval 0 le_rfl).trans (by simp),
    contDiff_const.contDiffOn.congr fun t _ ↦ hT2_eval t, hT2_eval 0, ?_, ?_, ?_⟩
  · simpa [hg₁_deriv T, hg₂_deriv T, abs_of_pos (pow_pos hT p)] using pow_pos hT p
  · intro t ht; simpa [hg₁_deriv, hg₂_deriv, abs_of_nonneg (pow_nonneg ht.1 p),
      abs_of_pos (pow_pos hT p)] using pow_le_pow_left₀ ht.1 ht.2 p
  rw [hg₁_deriv T, hg₂_deriv T, hT1_deriv, hT2_deriv, sub_zero, sub_zero,
    abs_of_pos (pow_pos hT p)]
  have hcoeff_gt : 1 < C * ((p : ℝ) + 1) := by
    have hratio : 1 < L * ((p : ℝ) + 1) / (2 * (p : ℝ) + 3) :=
      (one_lt_div (by positivity)).2 (by linarith)
    have hsq : (C * ((p : ℝ) + 1)) ^ 2 = L * ((p : ℝ) + 1) / (2 * (p : ℝ) + 3) := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hL_pos.le (by positivity))]
      field_simp [(by positivity : (p : ℝ) + 1 ≠ 0)]
    nlinarith [mul_nonneg hC_nonneg (by positivity : 0 ≤ (p : ℝ) + 1),
      sq_nonneg (C * ((p : ℝ) + 1) - 1)]
  rw [abs_of_pos (mul_pos (by linarith) (pow_pos hT p))]; nlinarith [pow_pos hT p]

end Errata

section KernelAndIntegralRep

theorem tricomiKernel_hasCompactSupport (α t x : ℝ) :
    HasCompactSupport (tricomiKernel α t x) := by
  refine HasCompactSupport.intro isCompact_Icc (K := Set.Icc (x - xi α t) (x + xi α t))
    fun y hy ↦ ?_
  rw [tricomiKernel_apply]; split_ifs; exacts [Set.indicator_of_notMem hy _, rfl]
theorem tricomiKernel_memLp_two {α : ℝ} (hα : 0 ≤ α) (t x : ℝ) :
    MemLp (tricomiKernel α t x) 2 volume := by
  rcases le_or_gt t 0 with ht | ht
  · exact (funext fun y ↦ by
      rw [tricomiKernel_apply, ite_eq_right_iff.mpr fun h ↦ absurd h ht.not_gt]; rfl :
      tricomiKernel α t x = 0) ▸ MemLp.zero
  · have hξ : 0 < xi α t := xi_pos hα ht
    set C : ℝ := (t / (2 * xi α t)) * cGamma (gamma α)
    have hmeas : Measurable (tricomiKernel α t x) := by
      rw [tricomiKernel_def]; exact Measurable.ite (MeasurableSet.const _) (Measurable.indicator
        (measurable_const.mul ((measurable_const.sub (((measurable_const.sub
          measurable_id).div_const _).pow_const 2)).pow_const (-gamma α)))
        measurableSet_Icc) measurable_const
    rw [MeasureTheory.memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
    have hII1 : IntervalIntegrable (fun u : ℝ ↦ (1 - u ^ 2) ^ (-(2 * gamma α))) volume (-1) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 <|
        (TauCeti.integrableOn_Ioo_one_sub_sq_rpow (by linarith [gamma_lt_half hα] :
          0 < 1 - 2 * gamma α)).congr_fun (fun _ _ ↦ by
            dsimp only; rw [show 1 - 2 * gamma α - 1 = -(2 * gamma α) by ring]) measurableSet_Ioo
    have hII3 : IntervalIntegrable (fun y : ℝ ↦ (1 - ((xi α t)⁻¹ * (y - x)) ^ 2) ^
        (-(2 * gamma α))) volume (x - xi α t) (x + xi α t) := by
      have h2 := hII1.comp_mul_left (c := (xi α t)⁻¹)
      simp only [div_eq_mul_inv] at h2; simpa [sub_eq_add_neg, add_comm] using h2.comp_sub_right x
    have hIcc : IntegrableOn (fun y : ℝ ↦ C ^ 2 * ((1 - ((x - y) / xi α t) ^ 2) ^ (-gamma α)) ^ 2)
        (Set.Icc (x - xi α t) (x + xi α t)) volume := by
      refine IntegrableOn.congr_fun
        (((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).1 hII3).const_mul (C ^ 2))
        (fun y hy ↦ ?_) measurableSet_Icc
      rw [show ((x - y) / xi α t) ^ 2 = ((xi α t)⁻¹ * (y - x)) ^ 2 by
        rw [div_eq_mul_inv, mul_comm (x - y), ← neg_sub y x, mul_neg, neg_sq]]
      set u : ℝ := 1 - ((xi α t)⁻¹ * (y - x)) ^ 2
      have hu_nonneg : 0 ≤ u := by
        have hbd : |(xi α t)⁻¹ * (y - x)| ≤ 1 := by
          rw [abs_mul, abs_of_pos (inv_pos.2 hξ), inv_mul_le_iff₀ hξ, mul_one, abs_le]
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        nlinarith [sq_abs ((xi α t)⁻¹ * (y - x)), abs_nonneg ((xi α t)⁻¹ * (y - x))]
      congr 1; rcases eq_or_lt_of_le hu_nonneg with hu0 | hu_pos
      · rw [← hu0]; rcases eq_or_lt_of_le (gamma_nonneg hα) with hg0 | hg_pos
        · rw [← hg0, mul_zero, neg_zero, Real.rpow_zero, one_pow]
        · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), zero_pow (by norm_num)]
      · rw [← Real.rpow_natCast (u ^ (-gamma α)) 2, ← Real.rpow_mul hu_pos.le]; congr 1; ring
    have heq : (fun y : ℝ ↦ (tricomiKernel α t x y) ^ 2) =
        (Set.Icc (x - xi α t) (x + xi α t)).indicator
          (fun y ↦ C ^ 2 * ((1 - ((x - y) / xi α t) ^ 2) ^ (-gamma α)) ^ 2) := funext fun y ↦ by
      rw [tricomiKernel_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ht h),
        Set.indicator_apply, Set.indicator_apply]
      split_ifs with hmem <;> [simp only [C]; simp]; ring
    exact heq ▸ hIcc.integrable_indicator measurableSet_Icc
theorem tricomiKernel_memLp_one {α : ℝ} (hα : 0 ≤ α) (t x : ℝ) :
    MemLp (tricomiKernel α t x) 1 volume := by
  refine (tricomiKernel_memLp_two hα t x).mono_exponent_of_measure_support_ne_top
    (s := Set.Icc (x - xi α t) (x + xi α t)) (fun y hy ↦ ?_)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (by norm_num)
  rw [tricomiKernel_apply]; split_ifs; exacts [Set.indicator_of_notMem hy _, rfl]
theorem tricomiKernel_integrable {α : ℝ} (hα : 0 ≤ α) (t x : ℝ) :
    Integrable (tricomiKernel α t x) volume :=
  MeasureTheory.memLp_one_iff_integrable.1 (tricomiKernel_memLp_one hα t x)
theorem tricomiSol_eq_integral_of_continuous {α : ℝ} (hα : 0 ≤ α) {t : ℝ} (ht : 0 < t)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (x : ℝ) :
    tricomiSol α φ t x =
      ∫ y in (x - xi α t)..(x + xi α t), φ y * tricomiKernel α t x y := by
  have hξ : 0 < xi α t := xi_pos hα ht
  have hγ : gamma α < 1 := by linarith [gamma_lt_half hα]
  set ξ : ℝ := xi α t; set γ : ℝ := gamma α
  set g : ℝ → ℝ := fun u ↦ φ u * (1 - ((x - u) / ξ) ^ 2) ^ (-γ)
  have hg_sub : ∀ ε y : ℝ, ε ^ 2 = 1 →
      g (x + ε * ξ * y) = φ (x + ε * ξ * y) * (1 - y ^ 2) ^ (-γ) := fun ε y hε ↦ by
    dsimp only [g]; rw [show ((x - (x + ε * ξ * y)) / ξ) ^ 2 = y ^ 2 by
      rw [show x - (x + ε * ξ * y) = -(ε * y * ξ) by ring, neg_div, neg_sq,
        mul_div_cancel_right₀ _ hξ.ne', mul_pow, hε, one_mul]]
  have hkern_sgn : ∀ ε : ℝ, ε ^ 2 = 1 → IntervalIntegrable g volume x (x + ε * ξ) := fun ε hε ↦ by
    have hε0 : ε ≠ 0 := fun h ↦ by simp [h] at hε
    have hint : IntervalIntegrable (fun y ↦ g (x + ε * ξ * y)) volume 0 1 :=
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
        (integrableOn_Ioo_zero_one_one_sub_sq_rpow hγ)).continuousOn_mul
        ((hφ.comp (continuous_const.add
          (continuous_const.mul continuous_id))).continuousOn)).congr
        (fun y _ ↦ (hg_sub ε y hε).symm)
    have heq : (fun u ↦ g (x + ε * ξ * (ξ⁻¹ * ε⁻¹ * (u - x)))) = g := funext fun u ↦ by
      rw [← mul_assoc, show ε * ξ * (ξ⁻¹ * ε⁻¹) = 1 by field_simp, one_mul, add_sub_cancel]
    simpa [div_eq_mul_inv, inv_inv, add_comm, heq] using
      (hint.comp_mul_left (c := (ε * ξ)⁻¹)).comp_sub_right x
  have hI_sgn : ∀ ε : ℝ, ε ^ 2 = 1 →
      (∫ y in (0 : ℝ)..1, φ (x + ξ * ε * y) * (1 - y ^ 2) ^ (-γ)) =
        (ε * ξ)⁻¹ * ∫ u in x..(x + ε * ξ), g u := fun ε hε ↦ by
    have hε0 : ε ≠ 0 := fun h ↦ by simp [h] at hε
    have h1 := intervalIntegral.integral_comp_mul_left
      (fun s : ℝ ↦ g (x + s)) (mul_ne_zero hε0 hξ.ne') (a := 0) (b := 1)
    have h2 := intervalIntegral.integral_comp_add_left g x (a := 0) (b := ε * ξ)
    simp only [mul_zero, mul_one, smul_eq_mul, add_zero] at h1 h2
    rw [← h2, ← h1]
    exact intervalIntegral.integral_congr fun y _ ↦ by rw [mul_comm ξ ε, ← hg_sub ε y hε]
  have hf_cont : Continuous fun z : ℝ × ℝ ↦ φ (x + xi α t * z.1 * z.2) :=
    hφ.comp (continuous_const.add ((continuous_const.mul continuous_fst).mul continuous_snd))
  rw [tricomiSol_apply, integral_rademacherBetaMeasure hα hf_cont,
    hI_sgn (-1) (by norm_num), show (-1 : ℝ) * ξ = -ξ by ring, intervalIntegral.integral_symm,
    show x + -ξ = x - ξ by ring, inv_neg, neg_mul_neg,
    show (∫ y in (0 : ℝ)..1, φ (x + ξ * 1 * y) * (1 - y ^ 2) ^ (-γ)) =
      ξ⁻¹ * ∫ u in x..(x + ξ), g u by simpa [one_mul] using hI_sgn 1 (one_pow 2), ← mul_add,
    intervalIntegral.integral_add_adjacent_intervals
      (by simpa [sub_eq_add_neg] using (hkern_sgn (-1) (by norm_num)).symm)
      (by simpa [one_mul] using hkern_sgn 1 (one_pow 2)),
    ← mul_assoc t, ← mul_assoc (t * (cGamma γ / 2)), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le (by linarith)] at hu
  rw [tricomiKernel_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ht h), Set.indicator_of_mem hu]
  dsimp only [g]; ring
theorem tricomiSol_eq_integral {α : ℝ} (hα : 0 ≤ α) {t : ℝ} (ht : 0 < t)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (x : ℝ) :
    tricomiSol α φ t x = ∫ y in (x - xi α t)..(x + xi α t), φ y * tricomiKernel α t x y :=
  tricomiSol_eq_integral_of_continuous hα ht hφ.continuous x

end KernelAndIntegralRep

section Section2ODEAndIBP

private theorem integral_deriv_mul_id_one_sub_sq_rpow {γ : ℝ} (hγ : γ < 1)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (s x : ℝ) :
    ∫ y in (0 : ℝ)..1, deriv φ (x + s * y) * y * (1 - y ^ 2) ^ (-γ) =
      deriv φ x / (2 * (1 - γ)) + (s / (2 * (1 - γ))) *
        ∫ y in (0 : ℝ)..1, deriv (deriv φ) (x + s * y) * (1 - y ^ 2) ^ (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hφ1 : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.1 (hφ.of_le (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num))).2.2
  let u : ℝ → ℝ := fun y ↦ deriv φ (x + s * y)
  let u' : ℝ → ℝ := fun y ↦ s * deriv (deriv φ) (x + s * y)
  let v : ℝ → ℝ := fun y ↦ -((1 - y ^ 2) ^ (1 - γ)) / (2 * (1 - γ))
  let v' : ℝ → ℝ := fun y ↦ y * (1 - y ^ 2) ^ (-γ)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (u := u) (v := v)
    (u' := u') (v' := v')
    (((hφ.continuous_deriv (by norm_num)).comp
      (continuous_const.add (continuous_const.mul continuous_id))).continuousOn)
    ((((continuous_const.sub (continuous_id.pow 2)).rpow_const
      fun _ ↦ Or.inr h1γ.le).neg.div_const _).continuousOn)
    (fun y _ ↦ by
      simpa [u, u', Function.comp_def, mul_comm] using
        ((hφ1.differentiable (by norm_num) _).hasDerivAt).comp y
          (by simpa using ((hasDerivAt_id y).const_mul s).const_add x))
    (fun y hy ↦ by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hy
      have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      refine (((Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl hpos.ne')).comp y (by
        simpa [Pi.sub_def] using
          (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow 2 y))).neg.div_const
        (2 * (1 - γ))).congr_deriv ?_
      rw [show 1 - γ - 1 = -γ by ring]; dsimp only [v']; field_simp [h1γ.ne'])
    ((((hφ1.continuous_deriv (by norm_num)).comp (continuous_const.add
      (continuous_const.mul continuous_id))).const_mul s).intervalIntegrable 0 1)
    (by simpa [v', mul_comm] using ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      (integrableOn_Ioo_zero_one_one_sub_sq_rpow hγ)).continuousOn_mul continuous_id.continuousOn)
  rw [show (∫ y in (0 : ℝ)..1, deriv φ (x + s * y) * y * (1 - y ^ 2) ^ (-γ)) =
        ∫ y in (0 : ℝ)..1, u y * v' y from intervalIntegral.integral_congr fun _ _ ↦ by ring,
    hibp, show v 1 = 0 by simp [v, Real.zero_rpow h1γ.ne'], mul_zero, zero_sub,
    show v 0 = -1 / (2 * (1 - γ)) by simp [v], show u 0 = deriv φ x by simp [u],
    show (∫ y in (0 : ℝ)..1, u' y * v y) = -(s / (2 * (1 - γ))) *
      ∫ y in (0 : ℝ)..1, deriv (deriv φ) (x + s * y) * (1 - y ^ 2) ^ (1 - γ) from by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [u', v]; ring]; ring

theorem tricomi_expectation_ibp {α : ℝ} (hα : 0 ≤ α) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (ξ x : ℝ) :
    ∫ z : ℝ × ℝ, deriv φ (x + ξ * z.1 * z.2) * z.1 * z.2 ∂(rademacherBetaMeasure α) =
      (ξ / (2 * (1 - gamma α))) *
        ∫ z : ℝ × ℝ, deriv (deriv φ) (x + ξ * z.1 * z.2) * (1 - z.2 ^ 2)
          ∂(rademacherBetaMeasure α) := by
  have hγ : gamma α < 1 := by linarith [gamma_lt_half hα]
  have hφ1 : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.1 (hφ.of_le (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num))).2.2
  have harg : Continuous (fun z : ℝ × ℝ ↦ x + ξ * z.1 * z.2) :=
    continuous_const.add ((continuous_const.mul continuous_fst).mul continuous_snd)
  have hL : ∀ ε : ℝ, (∫ y in (0 : ℝ)..1,
      deriv φ (x + ξ * ε * y) * ε * y * (1 - y ^ 2) ^ (-gamma α)) =
      ε * ∫ y in (0 : ℝ)..1, deriv φ (x + (ε * ξ) * y) * y * (1 - y ^ 2) ^ (-gamma α) :=
    fun ε ↦ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring_nf
  have hR : ∀ ε : ℝ, (∫ y in (0 : ℝ)..1,
      deriv (deriv φ) (x + ξ * ε * y) * (1 - y ^ 2) * (1 - y ^ 2) ^ (-gamma α)) =
      ∫ y in (0 : ℝ)..1, deriv (deriv φ) (x + (ε * ξ) * y) * (1 - y ^ 2) ^ (1 - gamma α) :=
    fun ε ↦ intervalIntegral.integral_congr fun y hy ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hy
      rcases eq_or_lt_of_le (by nlinarith [hy.1, hy.2] : 0 ≤ 1 - y ^ 2) with hu0 | hu_pos
      · rw [← hu0, mul_zero, zero_mul, Real.zero_rpow (one_sub_gamma_pos hα).ne', mul_zero]
      · rw [mul_assoc, ← Real.rpow_one_add' hu_pos.le (one_sub_gamma_pos hα).ne',
          show (1 : ℝ) + -gamma α = 1 - gamma α by ring, mul_comm ξ ε, mul_assoc]
  have hf1 : Continuous fun z : ℝ × ℝ ↦ deriv φ (x + ξ * z.1 * z.2) * z.1 * z.2 :=
    (((hφ.continuous_deriv (by norm_num)).comp harg).mul continuous_fst).mul continuous_snd
  have hf2 : Continuous fun z : ℝ × ℝ ↦ deriv (deriv φ) (x + ξ * z.1 * z.2) * (1 - z.2 ^ 2) :=
    ((hφ1.continuous_deriv (by norm_num)).comp harg).mul
      (continuous_const.sub (continuous_snd.pow 2))
  rw [integral_rademacherBetaMeasure hα hf1, integral_rademacherBetaMeasure hα hf2,
    hL (-1), hL 1, hR (-1), hR 1, integral_deriv_mul_id_one_sub_sq_rpow hγ hφ (-1 * ξ) x,
    integral_deriv_mul_id_one_sub_sq_rpow hγ hφ (1 * ξ) x]; ring

private theorem xi_ode_coeff_eq {α : ℝ} (hα : 0 ≤ α) :
    (α / 2 + 2) / ((α / 2 + 1) * (2 * (1 - gamma α))) = 1 := by
  rw [gamma_apply, show 2 * (1 - α / (2 * (α + 2))) = (α + 4) / (α + 2) by
    field_simp [(by linarith : α + 2 ≠ 0)]; ring]
  field_simp [(by linarith : α / 2 + 1 ≠ 0), (by linarith : α + 4 ≠ 0)]; ring
private theorem xi_ode_lhs_eq {α t : ℝ} (hα : 0 ≤ α) (ht : 0 < t) :
    (2 * deriv (xi α) t + t * deriv (deriv (xi α)) t) * xi α t / (2 * (1 - gamma α)) =
      t ^ (α + 1) := by
  have hd1 : deriv (xi α) t = t ^ (α / 2) := (hasDerivAt_xi_of_pos hα ht).deriv
  have hd2 : deriv (deriv (xi α)) t = (α / 2) * t ^ (α / 2 - 1) :=
    ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦
        (hasDerivAt_xi_of_pos hα hs).deriv)).deriv
  have hmul1 : t * t ^ (α / 2 - 1) = t ^ (α / 2) := by
    rw [show t * t ^ (α / 2 - 1) = t ^ (1 : ℝ) * t ^ (α / 2 - 1) by simp, ← Real.rpow_add ht]
    ring_nf
  have hmul2 : t ^ (α / 2) * t ^ (α / 2 + 1) = t ^ (α + 1) := by rw [← Real.rpow_add ht]; ring_nf
  rw [hd1, hd2, xi_eq_rpow ht.le, show (2 * t ^ (α / 2) + t * ((α / 2) * t ^ (α / 2 - 1))) *
      (t ^ (α / 2 + 1) / (α / 2 + 1)) / (2 * (1 - gamma α)) =
      ((α / 2 + 2) / ((α / 2 + 1) * (2 * (1 - gamma α)))) * (t ^ (α / 2) * t ^ (α / 2 + 1)) by
    rw [← mul_assoc, mul_comm t (α / 2), mul_assoc, hmul1]
    field_simp [(by linarith : α / 2 + 1 ≠ 0), (one_sub_gamma_pos hα).ne']; ring,
    xi_ode_coeff_eq hα, one_mul, hmul2]

theorem solvesXiODE_xi {α : ℝ} (hα : 0 ≤ α) : SolvesXiODE α (xi α) := by
  rw [solvesXiODE_iff]
  refine ⟨(show ContDiffOn ℝ 2 (fun s : ℝ ↦ s ^ (α / 2 + 1) / (α / 2 + 1)) (Set.Ioi 0) from
      fun t (ht : 0 < t) ↦ ((Real.contDiffAt_rpow_const (n := 2) (p := α / 2 + 1)
        (Or.inl ht.ne')).div_const _).contDiffWithinAt.of_le le_rfl).congr
      fun _ (ht : 0 < _) ↦ xi_eq_rpow ht.le,
    by rw [xi_def]; exact (((continuous_id.max continuous_const).rpow_const
      (fun _ ↦ Or.inr (by linarith))).div_const _).continuousOn,
    xi_zero hα, fun t ht ↦ xi_ode_lhs_eq hα ht, fun t ht ↦ ?_⟩
  rw [xi_ode_lhs_eq hα ht, (hasDerivAt_xi_of_pos hα ht).deriv,
    ← Real.rpow_natCast (t ^ (α / 2)) 2, ← Real.rpow_mul ht.le,
    show α / 2 * (2 : ℕ) = α by norm_num, ← Real.rpow_one_add' ht.le (by linarith),
    add_comm 1 α, sub_self]

theorem solvesXiODE_unique_or_neg {α : ℝ} (hα : 0 ≤ α) {ξ : ℝ → ℝ} (hξ : SolvesXiODE α ξ) :
    (∀ t ≥ 0, ξ t = xi α t) ∨ (∀ t ≥ 0, ξ t = -xi α t) := by
  rcases solvesXiODE_iff α ξ |>.1 hξ with ⟨hc2, hcont, h0, he1, he2⟩
  have hsq : ∀ t > 0, (deriv ξ t) ^ 2 = (t ^ (α / 2)) ^ 2 := fun t ht ↦ by
    have h1 := he1 t ht; have h2 := he2 t ht
    have hp : t ^ (α + 1) = t * (t ^ (α / 2)) ^ 2 := by
      rw [Real.rpow_add ht, Real.rpow_one, mul_comm, ← Real.rpow_natCast (t ^ (α / 2)) 2,
        ← Real.rpow_mul ht.le]; norm_num
    exact mul_left_cancel₀ ht.ne' (by linarith)
  have hd_cont : ContinuousOn (deriv ξ) (Set.Ioi 0) :=
    (hc2.continuousOn_derivWithin isOpen_Ioi.uniqueDiffOn (by norm_num)).congr
      fun t ht ↦ (derivWithin_of_isOpen isOpen_Ioi ht).symm
  have hopen : ∀ S₀ : Set ℝ, IsOpen S₀ → IsOpen (Set.Ioi 0 ∩ deriv ξ ⁻¹' S₀) := fun S₀ hS₀ ↦
    isOpen_iff_mem_nhds.2 fun t ht ↦ Filter.inter_mem (isOpen_Ioi.mem_nhds ht.1)
      ((hd_cont.continuousAt (isOpen_Ioi.mem_nhds ht.1)).preimage_mem_nhds (hS₀.mem_nhds ht.2))
  set U : Set ℝ := Set.Ioi 0 ∩ deriv ξ ⁻¹' Set.Ioi 0
  set V : Set ℝ := Set.Ioi 0 ∩ deriv ξ ⁻¹' Set.Iio 0
  have hUV_disj : Disjoint U V := Set.disjoint_left.2 fun _ htU htV ↦ lt_asymm htU.2 htV.2
  have hcov : Set.Ioi 0 ⊆ U ∪ V := fun t (ht : 0 < t) ↦ by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hsq t ht) with hp | hn
    · exact Or.inl ⟨ht, show deriv ξ t ∈ Set.Ioi 0 by rw [hp]; exact Real.rpow_pos_of_pos ht _⟩
    · exact Or.inr ⟨ht, show deriv ξ t ∈ Set.Iio 0 by
        rw [hn]; exact neg_lt_zero.2 (Real.rpow_pos_of_pos ht _)⟩
  have hξ_eq_on : ∀ c : ℝ, (∀ t > 0, deriv ξ t = c * t ^ (α / 2)) →
      ∀ t ≥ 0, ξ t = c * xi α t := fun c hdc t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [h0, xi_zero hα, mul_zero]
    · obtain ⟨_, _, hu⟩ := exists_hasDerivAt_eq_slope (fun r ↦ ξ r - c * xi α r) (fun _ ↦ 0)
        ht_pos ((hcont.mono Set.Icc_subset_Ici_self).sub (continuousOn_const.mul
          ((solvesXiODE_iff α (xi α) |>.1 (solvesXiODE_xi hα)).2.1.mono Set.Icc_subset_Ici_self)))
        fun s hs ↦ by
          simpa [hdc s hs.1, Pi.sub_def] using
            (((hc2.contDiffAt (isOpen_Ioi.mem_nhds hs.1)).differentiableAt
              (by norm_num)).hasDerivAt).sub ((hasDerivAt_xi_of_pos hα hs.1).const_mul c)
      rw [h0, xi_zero hα, mul_zero, sub_zero, sub_zero, sub_zero, eq_comm, div_eq_zero_iff] at hu
      linarith [hu.resolve_right ht_pos.ne']
  have hconst : (∀ s > 0, deriv ξ s = 1 * s ^ (α / 2)) ∨
      (∀ s > 0, deriv ξ s = -1 * s ^ (α / 2)) := by
    by_cases hU : (Set.Ioi 0 ∩ U).Nonempty
    · have hsub := isPreconnected_Ioi.subset_left_of_subset_union
        (hopen _ isOpen_Ioi) (hopen _ isOpen_Iio) hUV_disj hcov hU
      exact Or.inl fun s hs ↦ ((sq_eq_sq_iff_eq_or_eq_neg.1 (hsq s hs)).resolve_right fun hn ↦
        not_le_of_gt (hsub hs).2 (hn ▸ neg_nonpos.2 (Real.rpow_nonneg hs.le _))).trans
        (one_mul _).symm
    · have hsub := isPreconnected_Ioi.subset_right_of_subset_union
        (hopen _ isOpen_Ioi) (hopen _ isOpen_Iio) hUV_disj hcov
        ⟨1, by norm_num, (hcov (by norm_num)).resolve_left fun h1U ↦ hU ⟨1, by norm_num, h1U⟩⟩
      exact Or.inr fun s hs ↦ ((sq_eq_sq_iff_eq_or_eq_neg.1 (hsq s hs)).resolve_left fun hp ↦
        not_le_of_gt (hsub hs).2 (hp ▸ Real.rpow_nonneg hs.le _)).trans (neg_one_mul _).symm
  exact hconst.imp (fun h t ht ↦ by simpa using hξ_eq_on 1 h t ht)
    (fun h t ht ↦ by simpa using hξ_eq_on (-1) h t ht)

theorem solvesXiODE_unique {α : ℝ} (hα : 0 ≤ α) {ξ : ℝ → ℝ} (hξ : SolvesXiODE α ξ)
    (hnn : ∀ t ≥ 0, 0 ≤ ξ t) : ∀ t ≥ 0, ξ t = xi α t := by
  rcases solvesXiODE_unique_or_neg hα hξ with hpos | hneg
  · exact hpos
  · exfalso; linarith [hneg 1 zero_le_one, xi_pos hα zero_lt_one, hnn 1 zero_le_one]

end Section2ODEAndIBP

section ClassicalExistence

private noncomputable def ξExt (α t : ℝ) : ℝ := if α = 0 then t else xi α t
private noncomputable def dξExt (α t : ℝ) : ℝ := if α = 0 then 1 else (max t 0) ^ (α / 2)

private theorem ξExt_eq_xi {α t : ℝ} (ht : 0 ≤ t) : ξExt α t = xi α t := by
  dsimp only [ξExt]; split_ifs with h0 <;> [exact h0 ▸ (xi_zero_alpha ht).symm; rfl]
private theorem dξExt_eq_rpow {α t : ℝ} (ht : 0 ≤ t) : dξExt α t = t ^ (α / 2) := by
  by_cases h0 : α = 0 <;> simp [dξExt, h0, max_eq_left ht]
private theorem hasDerivAt_ξExt {α : ℝ} (hα : 0 ≤ α) (t : ℝ) :
    HasDerivAt (ξExt α) (dξExt α t) t := by
  by_cases h0 : α = 0
  · subst h0; exact ((hasDerivAt_id t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [ξExt])).congr_deriv (by simp [dξExt])
  · exact ((hasDerivAt_xi (lt_of_le_of_ne hα (Ne.symm h0)) t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [ξExt, h0])).congr_deriv (by simp [dξExt, h0])
private theorem continuous_dξExt {α : ℝ} (hα : 0 ≤ α) : Continuous (dξExt α) := by
  by_cases h0 : α = 0
  · exact (continuous_const (y := (1 : ℝ))).congr fun _ ↦ by simp [dξExt, h0]
  · have hc : Continuous fun t : ℝ ↦ (max t 0) ^ (α / 2) :=
      (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by linarith)
    exact hc.congr fun _ ↦ by simp [dξExt, h0]
private theorem continuous_ξExt {α : ℝ} (hα : 0 ≤ α) : Continuous (ξExt α) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_ξExt hα t).continuousAt
private theorem contDiff_one_ξExt {α : ℝ} (hα : 0 ≤ α) : ContDiff ℝ 1 (ξExt α) :=
  contDiff_one_iff_deriv.2 ⟨fun t ↦ (hasDerivAt_ξExt hα t).differentiableAt,
    (continuous_dξExt hα).congr fun t ↦ (hasDerivAt_ξExt hα t).deriv.symm⟩
private theorem continuous_rademacherBeta_compact_bound {α : ℝ} (hα : 0 ≤ α) {E : Type*}
    [NormedAddCommGroup E] {g : ℝ × ℝ → ℝ × ℝ → E} (hg : Continuous (Function.uncurry g))
    (p₀ : ℝ × ℝ) :
    ∃ B : ℝ, ∀ᵐ z ∂(rademacherBetaMeasure α), ∀ p ∈ Metric.closedBall p₀ 1, ‖g p z‖ ≤ B := by
  have hK : IsCompact (Metric.closedBall p₀ 1 ×ˢ
      (({(-1 : ℝ), 1} : Set ℝ) ×ˢ Set.Icc (0 : ℝ) 1)) :=
    (isCompact_closedBall p₀ 1).prod
      ((by simp : IsCompact ({(-1 : ℝ), 1} : Set ℝ)).prod isCompact_Icc)
  obtain ⟨q, -, hmax⟩ := hK.exists_isMaxOn
    ⟨(p₀, (1, 0)), Metric.mem_closedBall_self zero_le_one, by simp, by simp⟩ hg.norm.continuousOn
  exact ⟨‖g q.1 q.2‖, (ae_mem_rademacherBetaMeasure hα).mono fun z hz p hp ↦
    hmax (Set.mk_mem_prod hp (Set.mk_mem_prod hz.1 ⟨hz.2.1.le, hz.2.2.le⟩))⟩

private noncomputable def IradExt (α : ℝ) (ψ : ℝ → ℝ) (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, ψ (p.2 + ξExt α p.1 * z.1 * z.2) * w z ∂(rademacherBetaMeasure α)
private theorem continuous_IradExt {α : ℝ} (hα : 0 ≤ α) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    {w : ℝ × ℝ → ℝ} (hw : Continuous w) : Continuous (IradExt α ψ w) := by
  have := isProbabilityMeasure_rademacherBetaMeasure hα
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  set F : ℝ × ℝ → ℝ × ℝ → ℝ := fun p z ↦ ψ (p.2 + ξExt α p.1 * z.1 * z.2) * w z
  have hF_cont : Continuous (Function.uncurry F) :=
    (hψ.comp (continuous_fst.snd.add (((continuous_ξExt hα).comp continuous_fst.fst).mul
      continuous_snd.fst |>.mul continuous_snd.snd))).mul (hw.comp continuous_snd)
  obtain ⟨B, hB⟩ := continuous_rademacherBeta_compact_bound hα hF_cont p₀
  exact MeasureTheory.continuousAt_of_dominated
    (Filter.Eventually.of_forall fun _ ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.closedBall_mem_nhds p₀ zero_lt_one) fun p hp ↦
      hB.mono fun z hz ↦ hz p hp) (integrable_const B)
    (Filter.Eventually.of_forall fun _ ↦
      (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousAt)
private theorem hasFDerivAt_IradExt {α : ℝ} (hα : 0 ≤ α) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {w : ℝ × ℝ → ℝ} (hw : Continuous w) (p₀ : ℝ × ℝ) :
    HasFDerivAt (IradExt α ψ w)
      ((dξExt α p₀.1 * IradExt α (deriv ψ) (fun z ↦ w z * (z.1 * z.2)) p₀) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (IradExt α (deriv ψ) w p₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
  have := isProbabilityMeasure_rademacherBetaMeasure hα
  set μ := rademacherBetaMeasure α
  set fstL := ContinuousLinearMap.fst ℝ ℝ ℝ; set sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  set F : ℝ × ℝ → ℝ × ℝ → ℝ := fun p z ↦ ψ (p.2 + ξExt α p.1 * z.1 * z.2) * w z
  set F' : ℝ × ℝ → ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p z ↦
    (deriv ψ (p.2 + ξExt α p.1 * z.1 * z.2) * w z * (dξExt α p.1 * (z.1 * z.2))) • fstL +
    (deriv ψ (p.2 + ξExt α p.1 * z.1 * z.2) * w z) • sndL
  have hq : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ q.1.2 + ξExt α q.1.1 * q.2.1 * q.2.2) :=
    continuous_fst.snd.add (((continuous_ξExt hα).comp continuous_fst.fst).mul
      continuous_snd.fst |>.mul continuous_snd.snd)
  have hF_cont : Continuous (Function.uncurry F) :=
    (hψ.continuous.comp hq).mul (hw.comp continuous_snd)
  have harg_cont : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      deriv ψ (q.1.2 + ξExt α q.1.1 * q.2.1 * q.2.2) * w q.2) :=
    ((hψ.continuous_deriv le_rfl).comp hq).mul (hw.comp continuous_snd)
  have hF'_cont : Continuous (Function.uncurry F') :=
    ((harg_cont.mul (((continuous_dξExt hα).comp continuous_fst.fst).mul
      (continuous_snd.fst.mul continuous_snd.snd))).smul continuous_const).add
      (harg_cont.smul continuous_const)
  obtain ⟨B, hB⟩ := continuous_rademacherBeta_compact_bound hα hF'_cont p₀
  have hdiff : ∀ z (p : ℝ × ℝ), HasFDerivAt (fun p ↦ F p z) (F' p z) p := fun z p ↦ by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ ξExt α p.1 * (z.1 * z.2))
        ((dξExt α p.1 * (z.1 * z.2)) • fstL) p := by
      simpa [Function.comp_def, smul_eq_mul] using (((hasDerivAt_ξExt hα p.1).mul_const
        (z.1 * z.2)).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)))
    have harg : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 + ξExt α p.1 * z.1 * z.2)
        (sndL + (dξExt α p.1 * (z.1 * z.2)) • fstL) p := by
      convert (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).add h1 using 1
      ext q; simp only [Pi.add_apply]; ring
    refine (((((hψ.differentiable (by norm_num) _).hasDerivAt).comp_hasFDerivAt p
        harg)).mul_const (w z)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [F', add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', fstL, sndL, smul_eq_mul]; ring
  have hint_deriv := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (Metric.closedBall_mem_nhds p₀ zero_lt_one)
    (Filter.Eventually.of_forall fun _ ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (integrable_of_continuous_normed hα (hF_cont.comp (continuous_const.prodMk continuous_id)))
    ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    hB (integrable_const B) (Filter.Eventually.of_forall fun z p _ ↦ hdiff z p)
  have hint_eq : (∫ z : ℝ × ℝ, F' p₀ z ∂μ) =
      (dξExt α p₀.1 * IradExt α (deriv ψ) (fun z ↦ w z * (z.1 * z.2)) p₀) • fstL +
        (IradExt α (deriv ψ) w p₀) • sndL := by
    have hc0 : Continuous fun z : ℝ × ℝ ↦ deriv ψ (p₀.2 + ξExt α p₀.1 * z.1 * z.2) * w z :=
      harg_cont.comp ((continuous_const : Continuous fun _ : ℝ × ℝ ↦ p₀).prodMk continuous_id)
    have hi1 : Integrable (fun z : ℝ × ℝ ↦
        (deriv ψ (p₀.2 + ξExt α p₀.1 * z.1 * z.2) * w z *
          (dξExt α p₀.1 * (z.1 * z.2))) • fstL) μ :=
      (integrable_of_continuous_normed hα (hc0.mul (continuous_const.mul
        (continuous_fst.mul continuous_snd)))).smul_const fstL
    have hi2 : Integrable (fun z : ℝ × ℝ ↦
        (deriv ψ (p₀.2 + ξExt α p₀.1 * z.1 * z.2) * w z) • sndL) μ :=
      (integrable_of_continuous_normed hα hc0).smul_const sndL
    dsimp only [F']
    rw [MeasureTheory.integral_add hi1 hi2, integral_smul_const, integral_smul_const]
    congr 1; congr 1; dsimp only [IradExt]; rw [← integral_const_mul]; congr 1; ext z; ring
  exact hint_eq ▸ hint_deriv
private theorem contDiff_one_IradExt {α : ℝ} (hα : 0 ≤ α) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {w : ℝ × ℝ → ℝ} (hw : Continuous w) : ContDiff ℝ 1 (IradExt α ψ w) := by
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by norm_num, contDiff_succ_iff_fderiv]
  have hdψ : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
  refine ⟨fun p ↦ (hasFDerivAt_IradExt hα hψ hw p).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [contDiff_zero, show fderiv ℝ (IradExt α ψ w) = fun p ↦ (dξExt α p.1 * IradExt α (deriv ψ)
      (fun z ↦ w z * (z.1 * z.2)) p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (IradExt α (deriv ψ) w p) • ContinuousLinearMap.snd ℝ ℝ ℝ from
    funext fun p ↦ (hasFDerivAt_IradExt hα hψ hw p).fderiv]
  exact (((((continuous_dξExt hα).comp continuous_fst).mul (continuous_IradExt hα hdψ
    (hw.mul (continuous_fst.mul continuous_snd)))).smul continuous_const).add
    ((continuous_IradExt hα hdψ hw).smul continuous_const))
private theorem hasDerivAt_pair_left (t x : ℝ) : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
private theorem hasDerivAt_pair_right (t x : ℝ) : HasDerivAt (fun z : ℝ ↦ (t, z)) (0, 1) x :=
  (hasDerivAt_const x t).prodMk (hasDerivAt_id x)

theorem tricomiSol_isClassicalTricomiSol {α : ℝ} (hα : 0 ≤ α) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    IsClassicalTricomiSol α φ (tricomiSol α φ) := by
  have := isProbabilityMeasure_rademacherBetaMeasure hα
  have hφ1 : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.1 (hφ.of_le (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num))).2.2
  have hφ1_base : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hφ2 : Continuous (deriv (deriv φ)) := hφ1.continuous_deriv le_rfl
  set S : Set (ℝ × ℝ) := Set.Ici 0 ×ˢ Set.univ
  set fstL := ContinuousLinearMap.fst ℝ ℝ ℝ; set sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  set uExt : ℝ × ℝ → ℝ := fun p ↦ p.1 * IradExt α φ 1 p
  set utExt : ℝ × ℝ → ℝ := fun p ↦
    IradExt α φ 1 p + (α / 2 + 1) * ξExt α p.1 * IradExt α (deriv φ) (fun z ↦ z.1 * z.2) p
  set uxExt : ℝ × ℝ → ℝ := fun p ↦ p.1 * IradExt α (deriv φ) 1 p
  set DuExt : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p ↦ (utExt p) • fstL + (uxExt p) • sndL
  have hu_eq : ∀ p ∈ S, uExt p = Function.uncurry (tricomiSol α φ) p := fun p hp ↦ by
    dsimp only [uExt, IradExt]
    rw [Function.uncurry_apply_pair, tricomiSol_apply, ξExt_eq_xi hp.1]; simp
  have hpdξ : ∀ t : ℝ, 0 ≤ t → t * dξExt α t = (α / 2 + 1) * ξExt α t := fun t ht ↦ by
    rw [dξExt_eq_rpow ht, ξExt_eq_xi ht, xi_eq_rpow ht]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [Real.zero_rpow (by linarith : α / 2 + 1 ≠ 0)]
    · rw [← Real.rpow_one_add' ht_pos.le (by linarith : (1 : ℝ) + α / 2 ≠ 0), add_comm 1 (α / 2)]
      field_simp [(by linarith : α / 2 + 1 ≠ 0)]
  have huExt_fderiv : ∀ p ∈ S, HasFDerivAt uExt (DuExt p) p := fun p hp ↦ by
    refine ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).mul
      (hasFDerivAt_IradExt hα hφ1_base (w := 1) continuous_const p)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [DuExt, utExt, uxExt, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', fstL, sndL, smul_eq_mul, Pi.one_apply, one_mul]
    rw [mul_add, ← mul_assoc, ← mul_assoc p.1 (dξExt α p.1), hpdξ p.1 hp.1]; ring
  have hut_c1 : ContDiff ℝ 1 utExt := (contDiff_one_IradExt hα hφ1_base continuous_const).add
    ((contDiff_const.mul ((contDiff_one_ξExt hα).comp contDiff_fst)).mul
      (contDiff_one_IradExt hα hφ1 (continuous_fst.mul continuous_snd)))
  have hDu_c1 : ContDiffOn ℝ 1 DuExt S := ((hut_c1.smul contDiff_const).add
    ((contDiff_fst.mul (contDiff_one_IradExt hα hφ1 continuous_const)).smul
      contDiff_const)).contDiffOn
  have hu_c2 : ContDiffOn ℝ 2 (Function.uncurry (tricomiSol α φ)) S := by
    refine ContDiffOn.congr ?_ fun p hp ↦ (hu_eq p hp).symm
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by norm_num,
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
        ((uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ)]
    exact ⟨fun h ↦ by simp at h, DuExt, hDu_c1, fun p hp ↦ (huExt_fderiv p hp).hasFDerivWithinAt⟩
  refine ⟨hu_c2, fun x ↦ ⟨by simp [tricomiSol_apply], ?_⟩, fun t ht x ↦ ?_⟩
  · have hcomp := (huExt_fderiv (0, x) ⟨le_rfl, trivial⟩).comp_hasDerivAt 0
      (hasDerivAt_pair_left 0 x)
    have h0 : ξExt α 0 = 0 := by rw [ξExt_eq_xi le_rfl, xi_zero hα]
    have hval : DuExt (0, x) (1, 0) = φ x := by
      simp only [DuExt, utExt, uxExt, fstL, sndL, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one,
        mul_zero, add_zero, h0, zero_mul, IradExt, Pi.one_apply, integral_const,
        MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one, one_mul]
    rw [hval] at hcomp; exact hcomp.hasDerivWithinAt.congr_of_mem
      (fun s hs ↦ (hu_eq (s, x) ⟨hs, trivial⟩).symm) le_rfl
  · have hut_eq : ∀ r > 0, deriv (fun s ↦ tricomiSol α φ s x) r = utExt (r, x) := fun r hr ↦ by
      rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds hr) fun s
        (hs : 0 < s) ↦ (Function.uncurry_apply_pair (tricomiSol α φ) s x).symm.trans
          (hu_eq (s, x) ⟨hs.le, trivial⟩).symm)]
      exact ((huExt_fderiv (r, x) ⟨hr.le, trivial⟩).comp_hasDerivAt r
        (hasDerivAt_pair_left r x)).deriv.trans
        (by simp [DuExt, fstL, sndL] : DuExt (r, x) (1, 0) = utExt (r, x))
    have hd_ut : HasDerivAt (fun s ↦ utExt (s, x))
        ((α / 2 + 2) * t ^ (α / 2) * IradExt α (deriv φ) (fun z ↦ z.1 * z.2) (t, x) +
          t ^ (α / 2 + 1) * t ^ (α / 2) *
            IradExt α (deriv (deriv φ)) (fun z ↦ (z.1 * z.2) * (z.1 * z.2)) (t, x)) t := by
      have hd1 := (hasFDerivAt_IradExt hα hφ1_base (w := 1) continuous_const
        (t, x)).comp_hasDerivAt t (hasDerivAt_pair_left t x)
      have hd3 := (hasFDerivAt_IradExt hα hφ1 (w := fun z : ℝ × ℝ ↦ z.1 * z.2)
        (continuous_fst.mul continuous_snd) (t, x)).comp_hasDerivAt t (hasDerivAt_pair_left t x)
      refine ((hd1.add (((hasDerivAt_ξExt hα t).const_mul (α / 2 + 1)).mul
        hd3)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      have hcoeff : (α / 2 + 1) * xi α t = t ^ (α / 2 + 1) := by
        rw [xi_eq_rpow ht.le]; field_simp [(by linarith : α / 2 + 1 ≠ 0)]
      simp only [Function.comp_def, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero,
        show IradExt α (deriv φ) (fun z ↦ (1 : ℝ × ℝ → ℝ) z * (z.1 * z.2)) (t, x) =
          IradExt α (deriv φ) (fun z ↦ z.1 * z.2) (t, x) from by simp [IradExt],
        dξExt_eq_rpow ht.le, ξExt_eq_xi ht.le, hcoeff]; ring
    have hLHS : deriv (fun s ↦ deriv (fun r ↦ tricomiSol α φ r x) s) t =
        (α / 2 + 2) * t ^ (α / 2) * IradExt α (deriv φ) (fun z ↦ z.1 * z.2) (t, x) +
          t ^ (α / 2 + 1) * t ^ (α / 2) *
            IradExt α (deriv (deriv φ)) (fun z ↦ (z.1 * z.2) * (z.1 * z.2)) (t, x) := by
      rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds ht) hut_eq),
        hd_ut.deriv]
    have hux_eq : ∀ y : ℝ, deriv (fun z ↦ tricomiSol α φ t z) y = uxExt (t, y) := fun y ↦ by
      rw [show (fun z ↦ tricomiSol α φ t z) = fun z ↦ uExt (t, z) from
        funext fun z ↦ (hu_eq (t, z) ⟨ht.le, trivial⟩).symm]
      exact ((huExt_fderiv (t, y) ⟨ht.le, trivial⟩).comp_hasDerivAt y
        (hasDerivAt_pair_right t y)).deriv.trans
        (by simp [DuExt, fstL, sndL] : DuExt (t, y) (0, 1) = uxExt (t, y))
    have hRHS : deriv (fun y ↦ deriv (fun z ↦ tricomiSol α φ t z) y) x =
        t * IradExt α (deriv (deriv φ)) 1 (t, x) := by
      have hd := (hasFDerivAt_IradExt hα hφ1 (w := 1) continuous_const
        (t, x)).comp_hasDerivAt x (hasDerivAt_pair_right t x)
      rw [funext hux_eq]; change deriv (fun y ↦ t * (IradExt α (deriv φ) 1 ∘ Prod.mk t) y) x = _
      rw [(hd.const_mul t).deriv]; simp [add_apply, smul_apply]
    have hI1 : IradExt α (deriv φ) (fun z ↦ z.1 * z.2) (t, x) = (xi α t / (2 * (1 - gamma α))) *
        ∫ z : ℝ × ℝ, deriv (deriv φ) (x + xi α t * z.1 * z.2) * (1 - z.2 ^ 2)
          ∂(rademacherBetaMeasure α) := by
      simpa [IradExt, ξExt_eq_xi ht.le, mul_assoc] using tricomi_expectation_ibp hα hφ (xi α t) x
    have hI2 : IradExt α (deriv (deriv φ)) (fun z ↦ (z.1 * z.2) * (z.1 * z.2)) (t, x) =
        ∫ z : ℝ × ℝ, deriv (deriv φ) (x + xi α t * z.1 * z.2) * z.2 ^ 2
          ∂(rademacherBetaMeasure α) := by
      refine integral_congr_ae ((ae_mem_rademacherBetaMeasure hα).mono fun z hz ↦ ?_)
      simp only [Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      dsimp only; rw [ξExt_eq_xi ht.le]; rcases hz.1 with hz1 | hz1 <;> rw [hz1] <;> ring
    have hc_arg : Continuous (fun z : ℝ × ℝ ↦ deriv (deriv φ) (x + xi α t * z.1 * z.2)) :=
      hφ2.comp (continuous_const.add ((continuous_const.mul continuous_fst).mul continuous_snd))
    have hI3 : IradExt α (deriv (deriv φ)) 1 (t, x) =
        (∫ z : ℝ × ℝ, deriv (deriv φ) (x + xi α t * z.1 * z.2) * (1 - z.2 ^ 2)
          ∂(rademacherBetaMeasure α)) +
        ∫ z : ℝ × ℝ, deriv (deriv φ) (x + xi α t * z.1 * z.2) * z.2 ^ 2
          ∂(rademacherBetaMeasure α) :=
      (integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        simp only [ξExt_eq_xi ht.le, Pi.one_apply, mul_one]; ring)).trans (integral_add
          (integrable_of_continuous_normed hα
            (hc_arg.mul (continuous_const.sub (continuous_snd.pow 2))))
          (integrable_of_continuous_normed hα (hc_arg.mul (continuous_snd.pow 2))))
    have hp1 : t ^ (α / 2 + 1) * t ^ (α / 2) = t ^ (α + 1) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have hcoef : (α / 2 + 2) * t ^ (α / 2) * (xi α t / (2 * (1 - gamma α))) = t ^ (α + 1) := by
      rw [xi_eq_rpow ht.le, show (α / 2 + 2) * t ^ (α / 2) * (t ^ (α / 2 + 1) / (α / 2 + 1) /
          (2 * (1 - gamma α))) = ((α / 2 + 2) / ((α / 2 + 1) * (2 * (1 - gamma α)))) *
            (t ^ (α / 2 + 1) * t ^ (α / 2)) by
          field_simp [(by linarith : α / 2 + 1 ≠ 0), (one_sub_gamma_pos hα).ne'],
        xi_ode_coeff_eq hα, one_mul, hp1]
    rw [hLHS, hRHS, hI1, hI2, hI3, hp1, ← mul_assoc, ← mul_assoc (t ^ α),
      ← Real.rpow_add_one ht.ne', hcoef]; ring

end ClassicalExistence

section ClassicalUniquenessAndMainTheorem

private theorem xi_strictMono {α : ℝ} (hα : 0 ≤ α) : StrictMonoOn (xi α) (Set.Ici 0) :=
  fun _ ha _ hb hab ↦ by
    rw [xi_eq_rpow ha, xi_eq_rpow hb]
    exact div_lt_div_of_pos_right (Real.rpow_lt_rpow ha hab (by linarith)) (by linarith)
private theorem diff_deriv_of_contDiffOn {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) :
    ∀ ⦃t : ℝ⦄, t ∈ U → DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t := fun t ht ↦
  ⟨(hf.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num),
    (((hf.derivWithin hU.uniqueDiffOn (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).contDiffAt
      (hU.mem_nhds ht)).differentiableAt (by norm_num)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds ht) fun s hs ↦ (derivWithin_of_isOpen hU hs).symm)⟩

/-- Uniqueness of classical solutions to the Tricomi Cauchy problem on `[0, ∞) × ℝ`, proved
via the characteristic-cone energy `E(t) = (1/2) ∫_{x₀ - (ξ(t₀) - ξ(t))}^{x₀ + (ξ(t₀) - ξ(t))}
(t ^ (-α) w_t^2 + w_x^2) dx`. -/
theorem isClassicalTricomiSol_unique {α : ℝ} (hα : 0 ≤ α) {φ : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsClassicalTricomiSol α φ u₁) (hu₂ : IsClassicalTricomiSol α φ u₂) :
    ∀ t ≥ 0, ∀ x, u₁ t x = u₂ t x := by
  intro t₀ ht₀ x₀
  rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
  · rw [(hu₁.2.1 x₀).1, (hu₂.2.1 x₀).1]
  set w : ℝ → ℝ → ℝ := fun t x ↦ u₁ t x - u₂ t x; set W : ℝ × ℝ → ℝ := Function.uncurry w
  set S : Set (ℝ × ℝ) := Set.Ici 0 ×ˢ Set.univ
  have hS_ud : UniqueDiffOn ℝ S := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hW_c2 : ContDiffOn ℝ 2 W S :=
    (show W = Function.uncurry u₁ - Function.uncurry u₂ from rfl) ▸ hu₁.1.sub hu₂.1
  obtain ⟨-, DW, hDW_c1, hW_fd⟩ :=
    (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hS_ud).1
      (show ContDiffOn ℝ ((1 : ℕ∞ω) + 1) W S by rw [one_add_one_eq_two]; exact hW_c2)
  obtain ⟨-, D2W, hD2W_c0, hDW_fd⟩ :=
    (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hS_ud).1
      (show ContDiffOn ℝ ((0 : ℕ∞ω) + 1) DW S by simpa using hDW_c1)
  rw [contDiffOn_zero] at hD2W_c0
  set wt : ℝ → ℝ → ℝ := fun t x ↦ DW (t, x) (1, 0)
  set wx : ℝ → ℝ → ℝ := fun t x ↦ DW (t, x) (0, 1)
  set wtt : ℝ → ℝ → ℝ := fun t x ↦ D2W (t, x) (1, 0) (1, 0)
  set wtx : ℝ → ℝ → ℝ := fun t x ↦ D2W (t, x) (0, 1) (1, 0)
  set wxt : ℝ → ℝ → ℝ := fun t x ↦ D2W (t, x) (1, 0) (0, 1)
  set wxx : ℝ → ℝ → ℝ := fun t x ↦ D2W (t, x) (0, 1) (0, 1)
  have hc1 : ∀ v : ℝ × ℝ, ContinuousOn (fun p : ℝ × ℝ ↦ DW p v) S := fun v ↦
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn hDW_c1.continuousOn
  have hc2 : ∀ v₁ v₂ : ℝ × ℝ, ContinuousOn (fun p : ℝ × ℝ ↦ D2W p v₁ v₂) S := fun v₁ v₂ ↦
    (ContinuousLinearMap.apply ℝ ℝ v₂).continuous.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] ℝ) v₁).continuous.comp_continuousOn hD2W_c0)
  have hc_y : ∀ t ≥ 0, ∀ v : ℝ × ℝ, Continuous (fun y ↦ DW (t, y) v) := fun t ht v ↦
    (hc1 v).comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩
  have hc2_y : ∀ t ≥ 0, ∀ v₁ v₂ : ℝ × ℝ, Continuous (fun y ↦ D2W (t, y) v₁ v₂) :=
    fun t ht v₁ v₂ ↦ (hc2 v₁ v₂).comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨ht, trivial⟩
  have hw_dt : ∀ x, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ w s x) (wt t x) (Set.Ici 0) t :=
    fun x t ht ↦ HasFDerivWithinAt.comp_hasDerivWithinAt (l := W) (t := S) t
      (hW_fd (t, x) ⟨ht, trivial⟩) ((hasDerivAt_pair_left t x).hasDerivWithinAt (s := Set.Ici 0))
      fun _ (hs : _ ∈ Set.Ici 0) ↦ ⟨hs, trivial⟩
  have hw_dx : ∀ t ≥ 0, ∀ x, HasDerivAt (fun y ↦ w t y) (wx t x) x := fun t ht x ↦
    hasDerivWithinAt_univ.1 ((hW_fd (t, x) ⟨ht, trivial⟩).comp_hasDerivWithinAt x (t := S)
      ((hasDerivAt_pair_right t x).hasDerivWithinAt (s := Set.univ)) fun _ _ ↦ ⟨ht, trivial⟩)
  have hD_dt : ∀ v x, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ DW (s, x) v) (D2W (t, x) (1, 0) v) (Set.Ici 0) t :=
    fun v x t ht ↦ by
      simpa [Function.comp_def, ContinuousLinearMap.flip_apply] using
        ((hDW_fd (t, x) ⟨ht, trivial⟩).clm_apply
          (hasFDerivWithinAt_const v (t, x) S)).comp_hasDerivWithinAt (t := S) t
          ((hasDerivAt_pair_left t x).hasDerivWithinAt (s := Set.Ici 0))
          fun _ (hs : _ ∈ Set.Ici 0) ↦ ⟨hs, trivial⟩
  have hD_dx : ∀ v, ∀ t ≥ 0, ∀ x,
      HasDerivAt (fun y ↦ DW (t, y) v) (D2W (t, x) (0, 1) v) x := fun v t ht x ↦ by
    simpa [Function.comp_def, ContinuousLinearMap.flip_apply] using hasDerivWithinAt_univ.1
      (((hDW_fd (t, x) ⟨ht, trivial⟩).clm_apply
        (hasFDerivWithinAt_const v (t, x) S)).comp_hasDerivWithinAt (t := S) x
        ((hasDerivAt_pair_right t x).hasDerivWithinAt (s := Set.univ)) fun _ _ ↦ ⟨ht, trivial⟩)
  have hw0 : ∀ x, w 0 x = 0 := fun x ↦ by simp [w, (hu₁.2.1 x).1, (hu₂.2.1 x).1]
  have hwt0 : ∀ x, wt 0 x = 0 := fun x ↦
    ((hw_dt x 0 le_rfl).derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)).symm.trans
      ((by simpa [w, Pi.sub_def, sub_self] using (hu₁.2.1 x).2.sub (hu₂.2.1 x).2 :
        HasDerivWithinAt (fun s ↦ w s x) 0 (Set.Ici 0) 0).derivWithin
        (uniqueDiffOn_Ici 0 0 le_rfl))
  have hwx0 : ∀ x, wx 0 x = 0 := fun x ↦ (hw_dx 0 le_rfl x).deriv.symm.trans
    ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hw0)).deriv
  have hS_nhds : ∀ q : ℝ × ℝ, 0 < q.1 → S ∈ 𝓝 q := fun q hq ↦ Filter.mem_of_superset
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hq, trivial⟩) fun _ h ↦ ⟨h.1.le, trivial⟩
  have hw_symm : ∀ t > 0, ∀ x, wtx t x = wxt t x := fun t ht x ↦ by
    have heq : fderiv ℝ W =ᶠ[𝓝 (t, x)] DW :=
      Filter.eventually_of_mem ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩) fun q hq ↦
        ((hW_fd q ⟨hq.1.le, trivial⟩).hasFDerivAt (hS_nhds q hq.1)).fderiv
    have hfd2 : fderiv ℝ (fderiv ℝ W) (t, x) = D2W (t, x) := heq.fderiv_eq.trans
      ((hDW_fd (t, x) ⟨ht.le, trivial⟩).hasFDerivAt (hS_nhds (t, x) ht)).fderiv
    simpa [hfd2] using ((hW_c2.contDiffAt (hS_nhds (t, x) ht)).isSymmSndFDerivAt
      (by norm_num)).eq (0, 1) (1, 0)
  have hw_pde : ∀ t > 0, ∀ x, wtt t x = t ^ α * wxx t x := fun t ht x ↦ by
    have hdt_u : ∀ u, ContDiffOn ℝ 2 (Function.uncurry u) S → ∀ ⦃s : ℝ⦄, s ∈ Set.Ioi 0 →
        DifferentiableAt ℝ (fun r ↦ u r x) s ∧ DifferentiableAt ℝ (deriv fun r ↦ u r x) s :=
      fun _ hu ↦ diff_deriv_of_contDiffOn isOpen_Ioi (hu.comp
        (contDiff_id.prodMk (contDiff_const (c := x))).contDiffOn fun _ hs ↦ ⟨hs.le, trivial⟩)
    have hdx_u : ∀ u, ContDiffOn ℝ 2 (Function.uncurry u) S → ∀ ⦃y : ℝ⦄, y ∈ Set.univ →
        DifferentiableAt ℝ (fun z ↦ u t z) y ∧ DifferentiableAt ℝ (deriv fun z ↦ u t z) y :=
      fun _ hu ↦ diff_deriv_of_contDiffOn isOpen_univ (hu.comp
        ((contDiff_const (c := t)).prodMk contDiff_id).contDiffOn fun _ _ ↦ ⟨ht.le, trivial⟩)
    have hut₁ := hdt_u u₁ hu₁.1; have hut₂ := hdt_u u₂ hu₂.1
    have hux₁ := hdx_u u₁ hu₁.1; have hux₂ := hdx_u u₂ hu₂.1
    have hdt : wtt t x = deriv (fun s ↦ deriv (fun r ↦ u₁ r x) s) t -
        deriv (fun s ↦ deriv (fun r ↦ u₂ r x) s) t := by
      have hd1 : (fun s ↦ deriv (fun r ↦ w r x) s) =ᶠ[𝓝 t] fun s ↦ wt s x :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦
          ((hw_dt x s hs.le).hasDerivAt (Ici_mem_nhds hs)).deriv
      have hd2 : (fun s ↦ deriv (fun r ↦ w r x) s) =ᶠ[𝓝 t]
          fun s ↦ deriv (fun r ↦ u₁ r x) s - deriv (fun r ↦ u₂ r x) s :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
          simpa [w, Pi.sub_def] using deriv_sub (hut₁ hs).1 (hut₂ hs).1
      rw [show wtt t x = deriv (fun s ↦ wt s x) t from
          ((hD_dt (1, 0) x t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv.symm,
        ← hd1.deriv_eq, hd2.deriv_eq]
      exact deriv_sub (hut₁ ht).2 (hut₂ ht).2
    have hdx : wxx t x = deriv (fun y ↦ deriv (fun z ↦ u₁ t z) y) x -
        deriv (fun y ↦ deriv (fun z ↦ u₂ t z) y) x := by
      rw [show wxx t x = deriv (fun y ↦ wx t y) x from (hD_dx (0, 1) t ht.le x).deriv.symm,
        show (fun y ↦ wx t y) = fun y ↦ deriv (fun z ↦ u₁ t z) y -
          deriv (fun z ↦ u₂ t z) y from funext fun y ↦ by
            rw [← (hw_dx t ht.le y).deriv]
            simpa [w, Pi.sub_def] using deriv_sub (hux₁ trivial).1 (hux₂ trivial).1]
      exact deriv_sub (hux₁ trivial).2 (hux₂ trivial).2
    rw [hdt, hdx, hu₁.2.2 t ht x, hu₂.2.2 t ht x]; ring
  set A : ℝ := x₀ - xi α t₀; set B : ℝ := x₀ + xi α t₀
  set r : ℝ → ℝ := fun t ↦ x₀ - (xi α t₀ - xi α t)
  set s : ℝ → ℝ := fun t ↦ x₀ + (xi α t₀ - xi α t)
  set F : ℝ → ℝ → ℝ := fun x t ↦ t ^ (-α) * (wt t x) ^ 2 + (wx t x) ^ 2
  set E : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ∫ x in r t..s t, F x t
  have hcF_y : ∀ t ≥ 0, Continuous (fun x ↦ F x t) := fun t ht ↦
    (continuous_const.mul ((hc_y t ht (1, 0)).pow 2)).add ((hc_y t ht (0, 1)).pow 2)
  have hrs_mem : ∀ t ∈ Set.Icc 0 t₀, r t ∈ Set.Icc A B ∧ s t ∈ Set.Icc A B ∧ r t ≤ s t :=
    fun t ht ↦ by
      have := xi_nonneg hα t; have := (xi_strictMono hα).monotoneOn ht.1 ht₀ ht.2
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
  have hE_anti : ∀ ε : ℝ, 0 < ε → ε < t₀ → AntitoneOn E (Set.Icc ε t₀) := fun ε hε _ ↦ by
    set R := Set.Icc A B ×ˢ Set.Icc ε t₀
    set Ft : ℝ → ℝ → ℝ := fun x t ↦ (-α) * t ^ (-α - 1) * (wt t x) ^ 2 +
      t ^ (-α) * (2 * wt t x * wtt t x) + 2 * wx t x * wxt t x
    have hc_sw : ∀ v, ContinuousOn (fun p : ℝ × ℝ ↦ DW p.swap v) R := fun v ↦
      (hc1 v).comp continuous_swap.continuousOn fun _ hp ↦ ⟨hε.le.trans hp.2.1, trivial⟩
    have hc2_sw : ∀ v₁ v₂, ContinuousOn (fun p : ℝ × ℝ ↦ D2W p.swap v₁ v₂) R := fun v₁ v₂ ↦
      (hc2 v₁ v₂).comp continuous_swap.continuousOn fun _ hp ↦ ⟨hε.le.trans hp.2.1, trivial⟩
    have hp_pow : ∀ p : ℝ, ContinuousOn (fun q : ℝ × ℝ ↦ q.2 ^ p) R := fun _ ↦
      continuousOn_snd.rpow_const fun _ hp ↦ Or.inl (hε.trans_le hp.2.1).ne'
    have hF_c : ContinuousOn (Function.uncurry F) R :=
      ((hp_pow (-α)).mul ((hc_sw (1, 0)).pow 2)).add ((hc_sw (0, 1)).pow 2)
    have hFt_c : ContinuousOn (Function.uncurry Ft) R :=
      (((continuousOn_const.mul (hp_pow (-α - 1))).mul ((hc_sw (1, 0)).pow 2)).add
        ((hp_pow (-α)).mul ((continuousOn_const.mul (hc_sw (1, 0))).mul
          (hc2_sw (1, 0) (1, 0))))).add
        ((continuousOn_const.mul (hc_sw (0, 1))).mul (hc2_sw (1, 0) (0, 1)))
    have hF_dt : ∀ x ∈ Set.Icc A B, ∀ t ∈ Set.Icc ε t₀,
        HasDerivWithinAt (fun τ ↦ F x τ) (Ft x t) (Set.Icc ε t₀) t := fun x _ t ht ↦ by
      have hsub : Set.Icc ε t₀ ⊆ Set.Ici 0 := fun _ h ↦ hε.le.trans h.1
      refine (((Real.hasDerivAt_rpow_const (Or.inl (hε.trans_le ht.1).ne')).hasDerivWithinAt.mul
        (((hD_dt (1, 0) x t (hε.le.trans ht.1)).mono hsub).pow 2)).add
        (((hD_dt (0, 1) x t (hε.le.trans ht.1)).mono hsub).pow 2)).congr_deriv ?_
      simp only [Pi.pow_apply]; dsimp only [Ft]; ring
    have hE_deriv : ∀ t ∈ Set.Icc ε t₀, HasDerivWithinAt E ((1 / 2 : ℝ) * (F (s t) t *
        (-(t ^ (α / 2))) - F (r t) t * (t ^ (α / 2)) + ∫ x in r t..s t, Ft x t))
        (Set.Icc ε t₀) t := fun t ht ↦
      (intervalIntegral.hasDerivWithinAt_integral_of_continuousOn hF_c hFt_c hF_dt ht
        (eventually_mem_nhdsWithin.mono fun _ h ↦ (hrs_mem _ ⟨hε.le.trans h.1, h.2⟩).1)
        (eventually_mem_nhdsWithin.mono fun _ h ↦ (hrs_mem _ ⟨hε.le.trans h.1, h.2⟩).2.1)
        ((((hasDerivAt_xi_of_pos hα (hε.trans_le ht.1)).const_sub (xi α t₀)).const_sub
          x₀).congr_deriv (by ring)).hasDerivWithinAt
        ((((hasDerivAt_xi_of_pos hα (hε.trans_le ht.1)).const_sub (xi α t₀)).const_add
          x₀).congr_deriv (by ring)).hasDerivWithinAt).const_mul (1 / 2 : ℝ)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ε t₀)
      (fun t ht ↦ (hE_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hE_deriv t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
    have ht' := interior_subset ht; have ht_pos : 0 < t := hε.trans_le ht'.1
    have hcG : Continuous (fun y ↦ 2 * wt t y * wxx t y + 2 * wx t y * wtx t y) :=
      ((continuous_const.mul (hc_y t ht_pos.le (1, 0))).mul (hc2_y t ht_pos.le (0, 1) (0, 1))).add
        ((continuous_const.mul (hc_y t ht_pos.le (0, 1))).mul (hc2_y t ht_pos.le (0, 1) (1, 0)))
    have hftc : (∫ x in r t..s t, 2 * wt t x * wxx t x + 2 * wx t x * wtx t x) =
        2 * wt t (s t) * wx t (s t) - 2 * wt t (r t) * wx t (r t) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ by
        simpa [Pi.mul_def] using (((hD_dx (1, 0) t ht_pos.le x).const_mul 2).mul
          (hD_dx (0, 1) t ht_pos.le x)).congr_deriv (by ring)) (hcG.intervalIntegrable _ _)
    have hint1 : IntervalIntegrable (fun x ↦ (-α) * t ^ (-α - 1) * (wt t x) ^ 2)
        volume (r t) (s t) :=
      (continuous_const.mul ((hc_y t ht_pos.le (1, 0)).pow 2)).intervalIntegrable _ _
    have hint_neg : ∫ x in r t..s t, (-α) * t ^ (-α - 1) * (wt t x) ^ 2 ≤ 0 := by
      simpa using intervalIntegral.integral_mono_on (hrs_mem t ⟨ht_pos.le, ht'.2⟩).2.2
        hint1 intervalIntegrable_const fun x _ ↦ mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hα) (Real.rpow_nonneg ht_pos.le _))
          (sq_nonneg _)
    have hint_split : (∫ x in r t..s t, Ft x t) =
        (∫ x in r t..s t, (-α) * t ^ (-α - 1) * (wt t x) ^ 2) +
          (2 * wt t (s t) * wx t (s t) - 2 * wt t (r t) * wx t (r t)) := by
      have hpow : t ^ (-α) * t ^ α = 1 := by
        rw [Real.rpow_neg ht_pos.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos ht_pos α).ne']
      rw [intervalIntegral.integral_congr fun x _ ↦ show Ft x t = (-α) * t ^ (-α - 1) *
          (wt t x) ^ 2 + (2 * wt t x * wxx t x + 2 * wx t x * wtx t x) by
        dsimp only [Ft]; rw [hw_pde t ht_pos x, ← hw_symm t ht_pos x,
          show t ^ (-α) * (2 * wt t x * (t ^ α * wxx t x)) =
            2 * wt t x * wxx t x * (t ^ (-α) * t ^ α) by ring, hpow, mul_one]; ring,
        intervalIntegral.integral_add hint1 (hcG.intervalIntegrable _ _), hftc]
    have hsq_bnd : ∀ a b sgn : ℝ, sgn ^ 2 = 1 →
        -(t ^ (α / 2) * (t ^ (-α) * a ^ 2 + b ^ 2)) + 2 * sgn * a * b ≤ 0 := fun a b sgn hsgn ↦ by
      have h_p2 : (t ^ (-α / 2)) ^ 2 = t ^ (-α) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht_pos.le]; norm_num
      have h_p3 : t ^ (α / 2) * t ^ (-α / 2) = 1 := by
        rw [← Real.rpow_add ht_pos, show α / 2 + -α / 2 = 0 by ring, Real.rpow_zero]
      rw [show -(t ^ (α / 2) * (t ^ (-α) * a ^ 2 + b ^ 2)) + 2 * sgn * a * b =
          -(t ^ (α / 2) * (t ^ (-α / 2) * a - sgn * b) ^ 2) by
        rw [sub_sq, mul_pow, mul_pow, hsgn, h_p2, mul_add, mul_add, mul_sub,
          show t ^ (α / 2) * (2 * (t ^ (-α / 2) * a) * (sgn * b)) =
            2 * (t ^ (α / 2) * t ^ (-α / 2)) * sgn * a * b by ring, h_p3]; ring]
      exact neg_nonpos.2 (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (sq_nonneg _))
    rw [hint_split]; dsimp only [F]
    linarith [hsq_bnd (wt t (s t)) (wx t (s t)) 1 (one_pow 2),
      hsq_bnd (wt t (r t)) (wx t (r t)) (-1) (by norm_num)]
  set K : Set (ℝ × ℝ) := Set.Icc 0 t₀ ×ˢ Set.Icc A B
  obtain ⟨q₀, -, hq₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, x₀), ⟨le_rfl, ht₀⟩, ⟨by linarith [xi_nonneg hα t₀], by linarith [xi_nonneg hα t₀]⟩⟩
    (hD2W_c0.mono (show K ⊆ S from fun _ hp ↦ ⟨hp.1.1, trivial⟩)).norm
  set M : ℝ := ‖D2W q₀‖; have hM_nonneg : 0 ≤ M := norm_nonneg _
  have hD2W_bd : ∀ v₁ v₂ : ℝ × ℝ, ‖v₁‖ = 1 → ‖v₂‖ = 1 → ∀ t ∈ Set.Icc 0 t₀, ∀ x ∈ Set.Icc A B,
      |D2W (t, x) v₁ v₂| ≤ M := fun v₁ v₂ hv₁ hv₂ t ht x hx ↦
    ((D2W (t, x) v₁).le_opNorm v₂).trans ((mul_le_mul_of_nonneg_right
      ((D2W (t, x)).le_opNorm v₁) (norm_nonneg _)).trans
      (by rw [hv₁, hv₂, mul_one, mul_one]; exact hq₀ ⟨ht, hx⟩))
  have hwx_bd : ∀ τ ∈ Set.Ioo 0 t₀, ∀ x ∈ Set.Icc A B, |wx τ x| ≤ M * τ := fun τ hτ x hx ↦ by
    simpa [hwx0 x, Real.norm_eq_abs, abs_of_pos hτ.1] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s ↦ wx s x)
        (f' := fun s ↦ wxt s x) (s := Set.Icc 0 τ)
        (fun s hs ↦ (hD_dt (0, 1) x s hs.1).mono fun _ h ↦ h.1)
        (fun s hs ↦ (Real.norm_eq_abs _).le.trans
          (hD2W_bd (1, 0) (0, 1) (by simp) (by simp) s ⟨hs.1, hs.2.trans hτ.2.le⟩ x hx))
        (convex_Icc 0 τ) ⟨le_rfl, hτ.1.le⟩ ⟨hτ.1.le, le_rfl⟩
  have hwt_bd : ∀ τ ∈ Set.Ioo 0 t₀, ∀ x ∈ Set.Icc A B, |wt τ x| ≤ M * τ ^ (α + 1) :=
    fun τ hτ x hx ↦ by
      have hwtt_bd : ∀ s ∈ Set.Ioc 0 τ, ‖wtt s x‖ ≤ τ ^ α * M := fun s hs ↦ by
        rw [Real.norm_eq_abs, hw_pde s hs.1 x, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg hs.1.le _)]
        exact mul_le_mul (Real.rpow_le_rpow hs.1.le hs.2 hα)
          (hD2W_bd (0, 1) (0, 1) (by simp) (by simp) s ⟨hs.1.le, hs.2.trans hτ.2.le⟩ x hx)
          (abs_nonneg _) (Real.rpow_nonneg hτ.1.le _)
      have hsub : ∀ δ ∈ Set.Ioo 0 τ, |wt τ x - wt δ x| ≤ M * τ ^ (α + 1) := fun δ hδ ↦ by
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s ↦ wt s x)
          (f' := fun s ↦ wtt s x) (s := Set.Icc δ τ)
          (fun s hs ↦ (hD_dt (1, 0) x s (hδ.1.le.trans hs.1)).mono fun _ h ↦ hδ.1.le.trans h.1)
          (fun s hs ↦ hwtt_bd s ⟨hδ.1.trans_le hs.1, hs.2⟩) (convex_Icc δ τ)
          ⟨le_rfl, hδ.2.le⟩ ⟨hδ.2.le, le_rfl⟩
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hδ.2.le)] at hmv
        exact hmv.trans ((mul_le_mul_of_nonneg_left (by linarith [hδ.1] : τ - δ ≤ τ)
          (mul_nonneg (Real.rpow_nonneg hτ.1.le _) hM_nonneg)).trans_eq
          (by rw [Real.rpow_add hτ.1, Real.rpow_one]; ring))
      have hwt_c : Tendsto (fun δ ↦ wt δ x) (𝓝[>] 0) (𝓝 (wt 0 x)) :=
        ((hD_dt (1, 0) x 0 le_rfl).continuousWithinAt).mono_left
          (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      exact le_of_tendsto (by simpa [hwt0 x] using (tendsto_const_nhds.sub hwt_c).abs)
        (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hτ.1))) hsub)
  have hE_bd : ∀ τ ∈ Set.Ioo 0 t₀, E τ ≤ xi α t₀ * M ^ 2 * (τ ^ (α + 2) + τ ^ 2) := fun τ hτ ↦ by
    have hmem := hrs_mem τ ⟨hτ.1.le, hτ.2.le⟩
    have hp_eq : τ ^ (-α) * (τ ^ (α + 1)) ^ 2 = τ ^ (α + 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hτ.1.le, ← Real.rpow_add hτ.1]; congr 1; ring
    have hF_bd : ∀ x ∈ Set.Icc (r τ) (s τ), F x τ ≤ M ^ 2 * (τ ^ (α + 2) + τ ^ 2) := fun x hx ↦ by
      have hxAB : x ∈ Set.Icc A B := ⟨hmem.1.1.trans hx.1, hx.2.trans hmem.2.1.2⟩
      have h1 : (wt τ x) ^ 2 ≤ (M * τ ^ (α + 1)) ^ 2 := sq_le_sq.2 <|
        (hwt_bd τ hτ x hxAB).trans_eq
          (abs_of_nonneg (mul_nonneg hM_nonneg (Real.rpow_nonneg hτ.1.le _))).symm
      have h2 : (wx τ x) ^ 2 ≤ (M * τ) ^ 2 := sq_le_sq.2 <|
        (hwx_bd τ hτ x hxAB).trans_eq (abs_of_nonneg (mul_nonneg hM_nonneg hτ.1.le)).symm
      dsimp only [F]
      exact (add_le_add (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hτ.1.le (-α)))
        h2).trans_eq (by rw [show τ ^ (-α) * (M * τ ^ (α + 1)) ^ 2 =
          M ^ 2 * (τ ^ (-α) * (τ ^ (α + 1)) ^ 2) by ring, hp_eq]; ring)
    have hint_bd : ∫ x in r τ..s τ, F x τ ≤ (s τ - r τ) * (M ^ 2 * (τ ^ (α + 2) + τ ^ 2)) :=
      (intervalIntegral.integral_mono_on hmem.2.2 ((hcF_y τ hτ.1.le).intervalIntegrable _ _)
        intervalIntegrable_const hF_bd).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul])
    dsimp only [E]
    exact (mul_le_mul_of_nonneg_left (hint_bd.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [s, r]; linarith [xi_nonneg hα τ] : s τ - r τ ≤ 2 * xi α t₀)
      (mul_nonneg (sq_nonneg _) (add_nonneg (Real.rpow_nonneg hτ.1.le _) (sq_nonneg _)))))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)
  have hE_zero : ∀ t ∈ Set.Ioo 0 t₀, E t = 0 := fun t ht ↦ by
    have ht1 : Tendsto (fun τ : ℝ ↦ τ ^ (α + 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : α + 2 ≠ 0)] using ((Real.continuous_rpow_const
        (by linarith : 0 ≤ α + 2)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have ht2 : Tendsto (fun τ : ℝ ↦ τ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hlim0 : Tendsto (fun τ : ℝ ↦ xi α t₀ * M ^ 2 * (τ ^ (α + 2) + τ ^ 2)) (𝓝[>] 0) (𝓝 0) :=
      by simpa only [add_zero, mul_zero] using
        (tendsto_const_nhds (x := xi α t₀ * M ^ 2)).mul (ht1.add ht2)
    have hle : E t ≤ 0 := ge_of_tendsto hlim0 <| by
      filter_upwards [inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.1))] with τ hτ
      exact ((hE_anti τ hτ.1 (hτ.2.trans ht.2)) ⟨le_rfl, (hτ.2.trans ht.2).le⟩
        ⟨hτ.2.le, ht.2.le⟩ hτ.2.le).trans (hE_bd τ ⟨hτ.1, hτ.2.trans ht.2⟩)
    have hge : 0 ≤ E t := mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg (hrs_mem t ⟨ht.1.le, ht.2.le⟩).2.2 fun x _ ↦
        add_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (sq_nonneg _)) (sq_nonneg _))
    linarith
  have hwt_x0 : ∀ t ∈ Set.Ioo 0 t₀, wt t x₀ = 0 := fun t ht ↦ by
    by_contra hne
    have hlt : xi α t < xi α t₀ := xi_strictMono hα ht.1.le ht₀ ht.2
    have hpos : 0 < ∫ x in r t..s t, F x t := intervalIntegral.integral_pos
      (by dsimp only [r, s]; linarith) (hcF_y t ht.1.le).continuousOn
      (fun x _ ↦ add_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (sq_nonneg _)) (sq_nonneg _))
      ⟨x₀, ⟨by dsimp only [r]; linarith, by dsimp only [s]; linarith⟩,
        add_pos_of_pos_of_nonneg (mul_pos (Real.rpow_pos_of_pos ht.1 _) (sq_pos_of_ne_zero hne))
          (sq_nonneg _)⟩
    have hE0 := hE_zero t ht; dsimp only [E] at hE0
    linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hpos]
  obtain ⟨c, -, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ w t x₀) (fun _ ↦ 0) ht₀_pos
    (hW_c2.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht ↦ ⟨ht.1, trivial⟩)
    fun t ht ↦ by simpa [hwt_x0 t ht] using (hw_dt x₀ t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
  rw [hw0 x₀, sub_zero, sub_zero, eq_comm, div_eq_zero_iff] at hslope
  linarith [hslope.resolve_right ht₀_pos.ne']

/-- **Theorem 1.1 (repaired)**: for `α ≥ 0` and `φ ∈ C^2(ℝ)`, `tricomiSol α φ` is the unique
classical solution of the Tricomi Cauchy problem on `[0, ∞) × ℝ` under the independent
Rademacher--beta probability law `rademacherBetaMeasure α` (with repaired normalization
`cGamma (gamma α)`), and for `t > 0` it equals the integral against `tricomiKernel α t x`. -/
theorem theorem_1_1_representation {α : ℝ} (hα : 0 ≤ α) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    IsClassicalTricomiSol α φ (tricomiSol α φ) ∧
      (∀ u, IsClassicalTricomiSol α φ u → ∀ t ≥ 0, ∀ x, u t x = tricomiSol α φ t x) ∧
      (∀ t > 0, ∀ x, tricomiSol α φ t x =
        ∫ y in (x - xi α t)..(x + xi α t), φ y * tricomiKernel α t x y) ∧
      IsProbabilityMeasure (rademacherBetaMeasure α) ∧
      ProbabilityTheory.IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (rademacherBetaMeasure α) :=
  ⟨tricomiSol_isClassicalTricomiSol hα hφ, fun _ hu t ht x ↦
    isClassicalTricomiSol_unique hα hu (tricomiSol_isClassicalTricomiSol hα hφ) t ht x,
    fun _ ht x ↦ tricomiSol_eq_integral hα ht hφ x,
    isProbabilityMeasure_rademacherBetaMeasure hα, indepFun_rademacherBetaMeasure hα⟩

end ClassicalUniquenessAndMainTheorem

end Papers.arxiv_2509_11753
