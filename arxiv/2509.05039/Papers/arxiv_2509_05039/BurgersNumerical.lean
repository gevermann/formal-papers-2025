module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Huang, Christian Rohde, "Numerical
   approximations to statistical conservation laws for scalar hyperbolic equations",
   arXiv:2509.05039, https://arxiv.org/abs/2509.05039. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Basic
public import Papers.arxiv_2509_05039.BurgersCases
public import Papers.arxiv_2509_05039.ParametricMonotonicity
public import Papers.arxiv_2509_05039.SamplingEstimator
public import TauCeti.Probability.Cdf.Density
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Gamma.PDF
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Section 6 Numerical Benchmarks for 1D Viscous Burgers

Formalization of Section 6 (, lines 657–835) of Qian Huang and Christian
Rohde, *Numerical approximations to statistical conservation laws for scalar hyperbolic equations*
(`arXiv:2509.05039`, `SPP_scalar.tex`).

## Main declarations

* **Case I**:
  `case1Viscosity`, `case1Sigma`, `case1Bandwidth`, `case1InitProfile`, `case1Params_pos`,
  `ensembleMean`, `ensembleStdDev`, `ensembleMean_eq_integral_density`,
  `ensembleMean_galilean_of_mean_zero`, `tendsto_case1_long_time_limits`,
  `tendsto_case1_analyticParamPDF_atTop`, `samplingDriftEstimator_zero_samples`,
  `monteCarlo_rate_le_scle_rate`.
* **Case II**: `case2Viscosity`, `case2GammaShape`,
  `case2GammaScale`, `case2Bandwidth`, `case2ProbeX`, `case2Params_pos`, `case2GammaInitCDF`,
  `isCdf_case2GammaInitCDF`, `FS0Case2`, `fS0Case2`, `hasDerivAt_FS0Case2`,
  `fS0Case2_nonneg_and_pos`.

## Source correspondence & errata

* `SPP_scalar.tex`, Section 6 (,
  lines 657–835). No source discrepancies in the Section 6 analytical formulas.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_05039

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

section NumericalBenchmarks

/-- Case I viscosity parameter $\varepsilon = 0.1$ (`line 663`). -/
@[expose] def case1Viscosity : ℝ := 1 / 10

/-- Case I Gaussian standard deviation $\sigma = 0.5$ (`line 663`). -/
@[expose] def case1Sigma : ℝ := 1 / 2

/-- Case I kernel bandwidth $h_v = 0.01$ (`line 684`). -/
@[expose] def case1Bandwidth : ℝ := 1 / 100

/-- Case I sinusoidal initial perturbation $s(x) = \sin x$ (`line 663`). -/
@[expose] def case1InitProfile (x : ℝ) : ℝ := Real.sin x

lemma case1Params_pos :
    0 < case1Viscosity ∧ 0 < case1Sigma ∧ 0 < case1Bandwidth := by
  dsimp [case1Viscosity, case1Sigma, case1Bandwidth]; norm_num

/-- Ensemble mean $\mathbb{E}_\xi[u](t, x) = \int u(t, x, \xi(\omega))\,dP(\omega)$. -/
@[expose] def ensembleMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (u : ℝ → ℝ → ℝ → ℝ) (ξ : Ω → ℝ) (t x : ℝ) : ℝ :=
  ∫ ω, u t x (ξ ω) ∂P

lemma ensembleMean_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (u : ℝ → ℝ → ℝ → ℝ) (ξ : Ω → ℝ) :
    ensembleMean P u ξ = fun t x ↦ ∫ ω, u t x (ξ ω) ∂P := rfl

/-- Ensemble standard deviation
$SD_\xi[u](t, x) = \sqrt{\mathbb{E}_\xi[u^2] - (\mathbb{E}_\xi[u])^2}$. -/
@[expose] def ensembleStdDev {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (u : ℝ → ℝ → ℝ → ℝ) (ξ : Ω → ℝ) (t x : ℝ) : ℝ :=
  Real.sqrt (∫ ω, (u t x (ξ ω)) ^ 2 ∂P - (ensembleMean P u ξ t x) ^ 2)

lemma ensembleStdDev_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (u : ℝ → ℝ → ℝ → ℝ) (ξ : Ω → ℝ) :
    ensembleStdDev P u ξ = fun t x ↦
      Real.sqrt (∫ ω, (u t x (ξ ω)) ^ 2 ∂P - (ensembleMean P u ξ t x) ^ 2) := rfl

lemma ensembleStdDev_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (u : ℝ → ℝ → ℝ → ℝ) (ξ : Ω → ℝ) (t x : ℝ) :
    0 ≤ ensembleStdDev P u ξ t x :=
  Real.sqrt_nonneg _

/-- Density integral formula for `ensembleMean` when `ξ` has density `p`. -/
theorem ensembleMean_eq_integral_density {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {u : ℝ → ℝ → ℝ → ℝ} {ξ : Ω → ℝ} {p : ℝ → ℝ} (hp_meas : AEMeasurable p volume)
    (hp_nn : 0 ≤ᵐ[volume] p)
    (hξ : HasLaw ξ (volume.withDensity fun z ↦ ENNReal.ofReal (p z)) P)
    {t x : ℝ} (hu_meas : AEStronglyMeasurable (fun z ↦ u t x z)
      (volume.withDensity fun z ↦ ENNReal.ofReal (p z))) :
    ensembleMean P u ξ t x = ∫ z, p z * u t x z := by
  have hu_map : AEStronglyMeasurable (fun z ↦ u t x z) (P.map ξ) := by
    rw [hξ.map_eq]; exact hu_meas
  rw [ensembleMean, ← integral_map hξ.aemeasurable hu_map, hξ.map_eq,
    TauCeti.Probability.integral_withDensity_ofReal hp_meas hp_nn]; rfl

/-- Under Case I Galilean invariance `u(t, x, η) = u(t, x - η t, 0) + η` and zero-mean `ξ`,
`ensembleMean P u ξ t x = ∫ ω, u t (x - ξ ω * t) 0 ∂P`. -/
theorem ensembleMean_galilean_of_mean_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {u : ℝ → ℝ → ℝ → ℝ} {ξ : Ω → ℝ} {t x : ℝ}
    (hgal : ∀ η, u t x η = u t (x - η * t) 0 + η)
    (hint0 : Integrable (fun ω ↦ u t (x - ξ ω * t) 0) P) (hintξ : Integrable ξ P)
    (hmean : ∫ ω, ξ ω ∂P = 0) :
    ensembleMean P u ξ t x = ∫ ω, u t (x - ξ ω * t) 0 ∂P := by
  rw [ensembleMean, show (fun ω ↦ u t x (ξ ω)) = fun ω ↦ u t (x - ξ ω * t) 0 + ξ ω from
    funext fun ω ↦ hgal (ξ ω), integral_add hint0 hintξ, hmean, add_zero]

/-- **Long-time dissipation limits in Case I (`line 668`)**:
under Galilean invariance `u(t, x, η) = u(t, x - η t, 0) + η` and exponential spatial decay
`|u(t, y, 0)| ≤ C₀ * exp(-ε * t)` (`ε > 0`), as `t → ∞` we have `u(t, x, η) → η`,
`ensembleMean P u ξ t x → 0`, `ensembleStdDev P u ξ t x → σ`, and
`analyticParamCDF P (u t x) ξ v → cdf (gaussianReal 0 v₀) v`. -/
theorem tendsto_case1_long_time_limits {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {u : ℝ → ℝ → ℝ → ℝ} {ε C₀ σ : ℝ} (hε : 0 < ε) (_hC₀ : 0 ≤ C₀)
    (hσ : 0 ≤ σ)
    (hgal : ∀ t x η, u t x η = u t (x - η * t) 0 + η)
    (hdecay : ∀ t ≥ 0, ∀ y, |u t y 0| ≤ C₀ * Real.exp (-ε * t))
    {ξ : Ω → ℝ} (hξ_mem2 : MemLp ξ 2 P) (hmean : ∫ ω, ξ ω ∂P = 0)
    (hvar : ∫ ω, (ξ ω) ^ 2 ∂P = σ ^ 2)
    (hu_meas : ∀ t x, AEStronglyMeasurable (fun ω ↦ u t x (ξ ω)) P) :
    (∀ x η, Tendsto (fun t ↦ u t x η) atTop (𝓝 η)) ∧
      (∀ x, Tendsto (fun t ↦ ensembleMean P u ξ t x) atTop (𝓝 0)) ∧
      (∀ x, Tendsto (fun t ↦ ensembleStdDev P u ξ t x) atTop (𝓝 σ)) ∧
      (∀ {v₀ : ℝ≥0}, v₀ ≠ 0 → HasLaw ξ (gaussianReal 0 v₀) P →
        ∀ x v, Tendsto (fun t ↦ analyticParamCDF P (u t x) ξ v) atTop
          (𝓝 (cdf (gaussianReal 0 v₀) v))) := by
  have hexp_lim : Tendsto (fun t : ℝ ↦ C₀ * Real.exp (-ε * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hε) tendsto_id)).const_mul C₀
  have hpoint : ∀ x η, Tendsto (fun t ↦ u t x η) atTop (𝓝 η) := fun x η ↦ by
    have hdiff : Tendsto (fun t ↦ u t x η - η) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hexp_lim
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [hgal t x η, add_sub_cancel_right, Real.norm_eq_abs]; exact hdecay t ht (x - η * t)
    simpa using hdiff.add_const η
  have hξ_int : Integrable ξ P := hξ_mem2.integrable one_le_two
  have hξ_sq_int : Integrable (fun ω ↦ (ξ ω) ^ 2) P := hξ_mem2.integrable_sq
  have hm_lim : ∀ x, Tendsto (fun t ↦ ensembleMean P u ξ t x) atTop (𝓝 0) := fun x ↦ by
    refine squeeze_zero_norm' ?_ hexp_lim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hint0 : Integrable (fun ω ↦ u t (x - ξ ω * t) 0) P := by
      rw [show (fun ω ↦ u t (x - ξ ω * t) 0) = fun ω ↦ u t x (ξ ω) - ξ ω from
        funext fun ω ↦ by rw [hgal t x (ξ ω)]; ring]
      exact ⟨(hu_meas t x).sub hξ_int.1,
        (hasFiniteIntegral_const (C₀ * Real.exp (-ε * t))).mono' (Eventually.of_forall fun ω ↦ by
          change ‖u t x (ξ ω) - ξ ω‖ ≤ C₀ * Real.exp (-ε * t)
          rw [show u t x (ξ ω) - ξ ω = u t (x - ξ ω * t) 0 by rw [hgal t x (ξ ω)]; ring,
            Real.norm_eq_abs]; exact hdecay t ht _)⟩
    rw [Real.norm_eq_abs, ensembleMean_galilean_of_mean_zero P (hgal t x) hint0 hξ_int hmean]
    calc |∫ ω, u t (x - ξ ω * t) 0 ∂P|
        = ‖∫ ω, u t (x - ξ ω * t) 0 ∂P‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω, ‖u t (x - ξ ω * t) 0‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ _, C₀ * Real.exp (-ε * t) ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Eventually.of_forall fun ω ↦ by
            change ‖u t (x - ξ ω * t) 0‖ ≤ C₀ * Real.exp (-ε * t)
            rw [Real.norm_eq_abs]; exact hdecay t ht _)
      _ = C₀ * Real.exp (-ε * t) := by simp
  have hsd_lim : ∀ x, Tendsto (fun t ↦ ensembleStdDev P u ξ t x) atTop (𝓝 σ) := fun x ↦ by
    let B : ℝ := ∫ ω, ‖ξ ω‖ ∂P
    have hsq_diff : Tendsto
        (fun t ↦ ∫ ω, (u t x (ξ ω)) ^ 2 ∂P - ∫ ω, (ξ ω) ^ 2 ∂P) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t ↦ (C₀ * Real.exp (-ε * t)) *
          (C₀ * Real.exp (-ε * t) + 2 * B)) ?_
        (by simpa using hexp_lim.mul (hexp_lim.add_const (2 * B)))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      let r : Ω → ℝ := fun ω ↦ u t (x - ξ ω * t) 0
      have hr_bd : ∀ ω, |r ω| ≤ C₀ * Real.exp (-ε * t) := fun ω ↦ hdecay t ht _
      have hu_int2 : Integrable (fun ω ↦ (u t x (ξ ω)) ^ 2) P := by
        have hr_meas : AEStronglyMeasurable r P := by
          rw [show r = fun ω ↦ u t x (ξ ω) - ξ ω from
            funext fun ω ↦ by dsimp [r]; rw [hgal t x (ξ ω)]; ring]
          exact (hu_meas t x).sub hξ_int.1
        exact (hξ_mem2.add (MemLp.of_bound hr_meas (C₀ * Real.exp (-ε * t))
          (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hr_bd ω)) |>.ae_eq
          (Eventually.of_forall fun ω ↦ by dsimp [r]; rw [hgal t x (ξ ω)]; ring)).integrable_sq
      rw [Real.norm_eq_abs, ← integral_sub hu_int2 hξ_sq_int]
      calc |∫ ω, ((u t x (ξ ω)) ^ 2 - (ξ ω) ^ 2) ∂P|
          = ‖∫ ω, ((u t x (ξ ω)) ^ 2 - (ξ ω) ^ 2) ∂P‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ ω, ‖(u t x (ξ ω)) ^ 2 - (ξ ω) ^ 2‖ ∂P := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, (C₀ * Real.exp (-ε * t)) * (C₀ * Real.exp (-ε * t) + 2 * ‖ξ ω‖) ∂P := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((integrable_const _).add (hξ_int.norm.const_mul 2) |>.const_mul _)
            (Eventually.of_forall fun ω ↦ ?_)
          change ‖(u t x (ξ ω)) ^ 2 - (ξ ω) ^ 2‖ ≤
            (C₀ * Real.exp (-ε * t)) * (C₀ * Real.exp (-ε * t) + 2 * ‖ξ ω‖)
          rw [Real.norm_eq_abs,
            show (u t x (ξ ω)) ^ 2 - (ξ ω) ^ 2 = r ω * (r ω + 2 * ξ ω) by
              dsimp [r]; rw [hgal t x (ξ ω)]; ring, abs_mul]
          refine mul_le_mul (hr_bd ω) ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by positivity)
          rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), ← Real.norm_eq_abs]
          exact add_le_add (hr_bd ω) le_rfl
        _ = (C₀ * Real.exp (-ε * t)) * (C₀ * Real.exp (-ε * t) + 2 * B) := by
          rw [integral_const_mul, integral_add (integrable_const _) (hξ_int.norm.const_mul 2),
            integral_const, integral_const_mul]; simp [B]
    have hvar_lim : Tendsto
        (fun t ↦ ∫ ω, (u t x (ξ ω)) ^ 2 ∂P - (ensembleMean P u ξ t x) ^ 2) atTop (𝓝 (σ ^ 2)) := by
      have h1 := hsq_diff.add_const (∫ ω, (ξ ω) ^ 2 ∂P)
      rw [zero_add, hvar] at h1
      simpa using (h1.congr fun t ↦ by ring).sub ((hm_lim x).pow 2)
    have hsqrt := (Real.continuous_sqrt.tendsto (σ ^ 2)).comp hvar_lim
    rwa [Real.sqrt_sq hσ] at hsqrt
  refine ⟨hpoint, hm_lim, hsd_lim, fun {v₀} hv₀ hlaw x v ↦ ?_⟩
  let Φ : ℝ → ℝ := fun z ↦ cdf (gaussianReal 0 v₀) z
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun z ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 hv₀ z).continuousAt
  rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hΦ_cont.continuousAt (x := v)) η hη
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hexp_lim (δ / 2) (half_pos hδ_pos)
  refine ⟨max T₀ 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T₀ 0).trans ht
  have hC_lt : C₀ * Real.exp (-ε * t) < δ / 2 := by
    have h1 := hT₀ t ((le_max_left T₀ 0).trans ht)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  have hlo : Φ (v - δ / 2) ≤ analyticParamCDF P (u t x) ξ v := by
    have hΦ_eq : Φ (v - δ / 2) = P.real {ω | ξ ω ≤ v - δ / 2} := by
      dsimp only [Φ]
      rw [cdf_eq_real, ← hlaw.map_eq, measureReal_def,
        Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic, ← measureReal_def]
      rfl
    rw [hΦ_eq, analyticParamCDF_apply]
    refine measureReal_mono fun ω (hω : ξ ω ≤ v - δ / 2) ↦ ?_
    change u t x (ξ ω) ≤ v; rw [hgal t x (ξ ω)]
    linarith [(abs_le.mp (hdecay t ht0 (x - ξ ω * t))).2, hC_lt]
  have hhi : analyticParamCDF P (u t x) ξ v ≤ Φ (v + δ / 2) := by
    have hΦ_eq : Φ (v + δ / 2) = P.real {ω | ξ ω ≤ v + δ / 2} := by
      dsimp only [Φ]
      rw [cdf_eq_real, ← hlaw.map_eq, measureReal_def,
        Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic, ← measureReal_def]
      rfl
    rw [hΦ_eq, analyticParamCDF_apply]
    refine measureReal_mono fun ω (hω : u t x (ξ ω) ≤ v) ↦ ?_
    change ξ ω ≤ v + δ / 2; rw [hgal t x (ξ ω)] at hω
    linarith [(abs_le.mp (hdecay t ht0 (x - ξ ω * t))).1, hC_lt]
  have h1 := hδ (by
    rw [Real.dist_eq, show v - δ / 2 - v = -(δ / 2) by ring, abs_neg,
      abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos)
  have h2 := hδ (by
    rw [Real.dist_eq, show v + δ / 2 - v = δ / 2 by ring, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos)
  rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
  exact ⟨by linarith [h1.1, hlo], by linarith [h2.2, hhi]⟩

/-- Long-time pointwise PDF limit `f(t, x, v) → gaussianPDFReal 0 v₀ v` as `t → ∞` (`line 668`)
when `|u(t, y, 0)| ≤ C₀ exp(-ε t)` and `|∂_x u(t, y, 0)| ≤ C₁ exp(-ε t)` (`ε > 0`). -/
theorem tendsto_case1_analyticParamPDF_atTop {u : ℝ → ℝ → ℝ → ℝ} {ε C₀ C₁ : ℝ} (hε : 0 < ε)
    (_hC₀ : 0 ≤ C₀) (_hC₁ : 0 ≤ C₁)
    (hgal : ∀ t x η, u t x η = u t (x - η * t) 0 + η)
    (hu_cont : ∀ t, Continuous (fun y ↦ u t y 0))
    (hu_diff : ∀ t y, DifferentiableAt ℝ (fun z ↦ u t z 0) y)
    (hdecay0 : ∀ t ≥ 0, ∀ y, |u t y 0| ≤ C₀ * Real.exp (-ε * t))
    (hdecay1 : ∀ t ≥ 0, ∀ y, |deriv (fun z ↦ u t z 0) y| ≤ C₁ * Real.exp (-ε * t))
    (v₀ : ℝ≥0) (x v : ℝ) :
    Tendsto (fun t ↦ analyticParamPDF (gaussianPDFReal 0 v₀) (fun η ↦ u t x η) v) atTop
      (𝓝 (gaussianPDFReal 0 v₀ v)) := by
  have hexp0 : Tendsto (fun t : ℝ ↦ C₀ * Real.exp (-ε * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hε) tendsto_id)).const_mul C₀
  have htexp : Tendsto (fun t : ℝ ↦ t * (C₁ * Real.exp (-ε * t))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ s * Real.exp (-s)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 : Tendsto (fun t : ℝ ↦ (C₁ / ε) * ((ε * t) * Real.exp (-(ε * t)))) atTop (𝓝 0) := by
      simpa using (h1.comp (tendsto_id.const_mul_atTop hε)).const_mul (C₁ / ε)
    refine h2.congr fun t ↦ ?_
    rw [show -(ε * t) = -ε * t by ring]; field_simp [hε.ne']
  have hev_bij : ∀ᶠ t in atTop,
      (∀ η, (1 : ℝ) / 2 ≤ deriv (fun η' ↦ u t x η') η) ∧
        Function.Bijective (fun η ↦ u t x η) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      htexp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with t ht0 hlt
    have hsl : ∀ η, (1 : ℝ) / 2 ≤ deriv (fun η' ↦ u t x η') η := fun η ↦ by
      rw [(deriv_param_case1_burgers (hgal t x) (hu_diff t (x - η * t))).2]
      linarith [mul_le_mul_of_nonneg_left ((abs_le.mp (hdecay1 t ht0 (x - η * t))).2) ht0]
    exact ⟨hsl, (case1_burgers_strictMono_and_bijective (hgal t x) (hu_cont t)
      (fun η ↦ by linarith [hsl η]) ⟨C₀ * Real.exp (-ε * t), hdecay0 t ht0⟩).2⟩
  let ξt : ℝ → ℝ := fun t ↦ Function.invFun (fun η ↦ u t x η) v
  have hξ_lim : Tendsto ξt atTop (𝓝 v) := by
    have hdiff : Tendsto (fun t ↦ ξt t - v) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hexp0
      filter_upwards [eventually_ge_atTop (0 : ℝ), hev_bij] with t ht0 ⟨_, hbij⟩
      have hv_eq : u t x (ξt t) = v := Function.rightInverse_invFun hbij.surjective v
      rw [hgal t x (ξt t)] at hv_eq
      rw [Real.norm_eq_abs, show ξt t - v = -u t (x - ξt t * t) 0 by linarith, abs_neg]
      exact hdecay0 t ht0 _
    simpa using hdiff.add_const v
  have hden_lim : Tendsto (fun t ↦ |deriv (fun η ↦ u t x η) (ξt t)|) atTop (𝓝 1) := by
    have hdiff : Tendsto (fun t ↦ deriv (fun η ↦ u t x η) (ξt t) - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ htexp
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
      rw [(deriv_param_case1_burgers (hgal t x) (hu_diff t (x - ξt t * t))).2,
        Real.norm_eq_abs, show 1 - t * deriv (fun z ↦ u t z 0) (x - ξt t * t) - 1 =
          -(t * deriv (fun z ↦ u t z 0) (x - ξt t * t)) by ring, abs_neg, abs_mul,
        abs_of_nonneg ht0]
      exact mul_le_mul_of_nonneg_left (hdecay1 t ht0 _) ht0
    simpa using (hdiff.add_const 1).abs
  have hp_cont : Continuous (gaussianPDFReal 0 v₀) :=
    (TauCeti.Probability.contDiff_gaussianPDFReal 0 v₀ (n := 1)).continuous
  have hquot := ((hp_cont.tendsto v).comp hξ_lim).div hden_lim one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [hev_bij] with t ⟨_, hbij⟩
  have hmem : v ∈ Set.range (fun η ↦ u t x η) := hbij.surjective v
  dsimp only [ξt]; rw [analyticParamPDF_def]; dsimp only
  split_ifs; rfl

/-- **Zero-sample $N = 0$ reduction (`line 684`)**: when $N = 0$, `samplingDriftEstimator` and
`scleEstimatorFromSamples` vanish identically, reducing `eq:Fappr` to `eq:F_eq_noeps`. -/
theorem samplingDriftEstimator_zero_samples (ε h_v v : ℝ) (uSamples lapSamples : Fin 0 → ℝ) :
    samplingDriftEstimator ε h_v uSamples lapSamples v = 0 :=
  samplingDriftEstimator_of_denom_eq_zero ε h_v uSamples lapSamples
    (Finset.sum_empty)

/-- **Asymptotic Monte Carlo vs SCLE convergence rate (`line 688`)**:
for every sample size $N \ge 1$, the Monte Carlo rate $N^{-1/2}$ is bounded by the statistical
conservation law rate $N^{-2/5}$. -/
theorem monteCarlo_rate_le_scle_rate {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (N : ℝ) ^ (-(2 / 5 : ℝ)) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)

/-- Case II viscosity parameter $\varepsilon = 0.1$ (`line 774`). -/
@[expose] def case2Viscosity : ℝ := 1 / 10

/-- Case II Gamma shape parameter $k = 2.8$ (`line 774`). -/
@[expose] def case2GammaShape : ℝ := 14 / 5

/-- Case II Gamma scale parameter $\theta = 0.18$ (`line 774`). -/
@[expose] def case2GammaScale : ℝ := 9 / 50

/-- Case II kernel bandwidth $h_v = 0.01$ (`line 810`). -/
@[expose] def case2Bandwidth : ℝ := 1 / 100

/-- Case II numerical probe point $x = 0.95 \pi \in (0, \pi)$ (`line 810`). -/
@[expose] def case2ProbeX : ℝ := (19 / 20) * Real.pi

lemma case2Params_pos :
    0 < case2Viscosity ∧ 0 < case2GammaShape ∧ 0 < case2GammaScale ∧
      0 < case2Bandwidth ∧ case2ProbeX ∈ Ioo 0 Real.pi := by
  dsimp [case2Viscosity, case2GammaShape, case2GammaScale, case2Bandwidth, case2ProbeX]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by positivity, ?_⟩
  linarith [Real.pi_pos]

/-- Initial CDF $G(x, v) = \Phi(v / \sin x)$ for Case II (`line 774`) where $\Phi$ is the
$\mathrm{Gamma}(k, \theta)$ CDF (`gammaMeasure k θ⁻¹`). -/
@[expose] def case2GammaInitCDF (k θ x v : ℝ) : ℝ :=
  cdf (gammaMeasure k θ⁻¹) (v / Real.sin x)

lemma case2GammaInitCDF_def (k θ x : ℝ) :
    case2GammaInitCDF k θ x = fun v ↦ cdf (gammaMeasure k θ⁻¹) (v / Real.sin x) :=
  rfl

@[simp]
lemma case2GammaInitCDF_apply (k θ x v : ℝ) :
    case2GammaInitCDF k θ x v = cdf (gammaMeasure k θ⁻¹) (v / Real.sin x) := rfl

/-- For every `x ∈ (0, π)`, `case2GammaInitCDF k θ x` is a genuine cumulative distribution
function (`ProbabilityTheory.IsCdf`). -/
theorem isCdf_case2GammaInitCDF (k θ : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 Real.pi) :
    ProbabilityTheory.IsCdf (case2GammaInitCDF k θ x) := by
  have h := (isCdf_cdf (gammaMeasure k θ⁻¹)).comp_sub_div 0
    (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
  simpa only [case2GammaInitCDF_def, sub_zero] using h

/-- Zero-sample CDF $F_{S0}(t, x, v) = G(x - v t, v) = \Phi(v / \sin(x - v t))$ in Case II. -/
@[expose] def FS0Case2 (k θ t x v : ℝ) : ℝ :=
  case2GammaInitCDF k θ (x - v * t) v

lemma FS0Case2_def (k θ t x : ℝ) :
    FS0Case2 k θ t x = fun v ↦ case2GammaInitCDF k θ (x - v * t) v := rfl

@[simp]
lemma FS0Case2_apply (k θ t x v : ℝ) :
    FS0Case2 k θ t x v = cdf (gammaMeasure k θ⁻¹) (v / Real.sin (x - v * t)) :=
  rfl

/-- Zero-sample PDF $f_{S0}(t, x, v) = p(v / \sin(x - v t)) \partial_v (v / \sin(x - v t))$
in Case II. -/
@[expose] def fS0Case2 (k θ t x v : ℝ) : ℝ :=
  gammaPDFReal k θ⁻¹ (v / Real.sin (x - v * t)) *
    ((Real.sin (x - v * t) + v * t * Real.cos (x - v * t)) / (Real.sin (x - v * t)) ^ 2)

lemma fS0Case2_def (k θ t x : ℝ) :
    fS0Case2 k θ t x = fun v ↦ gammaPDFReal k θ⁻¹ (v / Real.sin (x - v * t)) *
      ((Real.sin (x - v * t) + v * t * Real.cos (x - v * t)) / (Real.sin (x - v * t)) ^ 2) := rfl

/-- Exact `v`-derivative identity `∂_v F_{S0}(t, x, v) = f_{S0}(t, x, v)`
for `k > 0`, `θ > 0`, `sin(x - v t) ≠ 0`, and `v ≠ 0`. -/
theorem hasDerivAt_FS0Case2 {k θ t x v : ℝ} (hk : 0 < k) (hθ : 0 < θ)
    (hsin : Real.sin (x - v * t) ≠ 0) (hv : v ≠ 0) :
    HasDerivAt (fun w ↦ FS0Case2 k θ t x w) (fS0Case2 k θ t x v) v := by
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  have : IsProbabilityMeasure (gammaMeasure k θ⁻¹) := isProbabilityMeasure_gammaMeasure hk hr
  have harg : HasDerivAt (fun w ↦ w / Real.sin (x - w * t))
      ((Real.sin (x - v * t) + v * t * Real.cos (x - v * t)) / (Real.sin (x - v * t)) ^ 2) v := by
    have hlin : HasDerivAt (fun w : ℝ ↦ x - w * t) (-t) v :=
      ((hasDerivAt_const v x).sub ((hasDerivAt_id v).mul_const t)).congr_deriv (by ring)
    have hs : HasDerivAt (fun w ↦ Real.sin (x - w * t)) (-t * Real.cos (x - v * t)) v :=
      hlin.sin.congr_deriv (by ring)
    exact ((hasDerivAt_id v).fun_div hs hsin).congr_deriv (by simp only [id_eq]; ring)
  let y₀ : ℝ := v / Real.sin (x - v * t)
  have hy₀ : y₀ ≠ 0 := div_ne_zero hv hsin
  have hcdf_d : HasDerivAt (cdf (gammaMeasure k θ⁻¹)) (gammaPDFReal k θ⁻¹ y₀) y₀ := by
    have hcont_y : ContinuousAt (gammaPDFReal k θ⁻¹) y₀ := by
      rcases hy₀.lt_or_gt with hy_neg | hy_pos
      · exact continuousAt_const.congr_of_eventuallyEq (Filter.Eventually.mono
          (Iio_mem_nhds hy_neg) fun z (hz : z < 0) ↦ by
            rw [gammaPDFReal, ite_eq_right_iff]; exact fun hge ↦ absurd hz (not_lt.mpr hge))
      · exact (TauCeti.Probability.continuousOn_gammaPDFReal k θ⁻¹).continuousAt
          (Ioi_mem_nhds hy_pos)
    exact TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity
      (by rw [gammaMeasure]; rfl) (measurable_gammaPDFReal k θ⁻¹).aemeasurable
      (ae_of_all _ (gammaPDFReal_nonneg hk hr)) hcont_y
  exact (hcdf_d.comp v harg).congr_deriv (by dsimp [fS0Case2, y₀])

private lemma sin_sub_mul_cos_pos_of_Ioo {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi / 2) :
    0 < Real.sin α - α * Real.cos α := by
  let g : ℝ → ℝ := fun z ↦ Real.sin z - z * Real.cos z
  have hgd : ∀ z, HasDerivAt g (z * Real.sin z) z := fun z ↦
    ((Real.hasDerivAt_sin z).sub ((hasDerivAt_id z).mul (Real.hasDerivAt_cos z))).congr_deriv
      (by simp only [id_eq]; ring)
  have hmono : StrictMonoOn g (Icc 0 (Real.pi / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      (fun z _ ↦ (hgd z).differentiableAt.continuousAt.continuousWithinAt) fun z hz ↦ by
        rw [interior_Icc] at hz; rw [(hgd z).deriv]
        exact mul_pos hz.1 (Real.sin_pos_of_pos_of_lt_pi hz.1 (by linarith [hz.2, Real.pi_pos]))
  have hlt := hmono ⟨le_rfl, by positivity⟩ ⟨hα0.le, hαpi.le⟩ hα0
  simpa [g] using hlt

private lemma sin_add_mul_cos_pos {θ a : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (ha0 : 0 ≤ a) (ha : a ≤ Real.pi - θ) :
    0 < Real.sin θ + a * Real.cos θ := by
  rcases le_or_gt θ (Real.pi / 2) with hle | hgt
  · nlinarith [Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi,
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩]
  · let α : ℝ := Real.pi - θ
    have hα0 : 0 < α := sub_pos.mpr hθpi
    have hαpi : α < Real.pi / 2 := by dsimp [α]; linarith
    have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hαpi⟩
    rw [show Real.sin θ + a * Real.cos θ = Real.sin α - a * Real.cos α by
      dsimp [α]; rw [Real.sin_pi_sub, Real.cos_pi_sub]; ring]
    linarith [mul_le_mul_of_nonneg_right ha hcos_pos.le, sin_sub_mul_cos_pos_of_Ioo hα0 hαpi]

/-- **Positivity of zero-sample PDF $f_{S0}$ in Case II (`line 783`)**:
for all `k > 0`, `θ > 0`, `t > 0`, `x ∈ (0, π)`, and `0 ≤ v < x / t`, `0 ≤ fS0Case2 k θ t x v`,
and for `0 < v < x / t`, `0 < fS0Case2 k θ t x v` strictly. -/
theorem fS0Case2_nonneg_and_pos {k θ t x v : ℝ} (hk : 0 < k) (hθ : 0 < θ) (ht : 0 < t)
    (hx : x ∈ Ioo 0 Real.pi) (hv_lt : v < x / t) :
    (0 ≤ v → 0 ≤ fS0Case2 k θ t x v) ∧ (0 < v → 0 < fS0Case2 k θ t x v) := by
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  have hvt_lt : v * t < x := (lt_div_iff₀ ht).mp hv_lt
  refine ⟨fun hv0 ↦ ?_, fun hv0 ↦ ?_⟩
  · have hjac := sin_add_mul_cos_pos (sub_pos.mpr hvt_lt)
      (by linarith [hx.2, mul_nonneg hv0 ht.le]) (mul_nonneg hv0 ht.le) (by linarith [hx.2])
    exact mul_nonneg (gammaPDFReal_nonneg hk hr _) (div_nonneg hjac.le (sq_nonneg _))
  · have hθ0 : 0 < x - v * t := sub_pos.mpr hvt_lt
    have hθpi : x - v * t < Real.pi := by linarith [hx.2, mul_pos hv0 ht]
    have hsin : 0 < Real.sin (x - v * t) := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
    have hjac := sin_add_mul_cos_pos hθ0 hθpi (mul_pos hv0 ht).le (by linarith [hx.2])
    exact mul_pos (gammaPDFReal_pos hk hr (div_pos hv0 hsin)) (div_pos hjac (sq_pos_of_pos hsin))

end NumericalBenchmarks

end Papers.arxiv_2509_05039

end
