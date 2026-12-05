module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Ramponi, Sergio Scarlatti,
   "Credit risk for large portfolios of green and brown loans: extending the ASRF model",
   arXiv:2506.12510 (v1), https://arxiv.org/abs/2506.12510. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Papers.arxiv_2506_12510.Defs
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Density
public import TauCeti.Probability.Distributions.FoldedNormal.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import TauCeti.Probability.Distributions.SkewNormal.Construction
public import TauCeti.Probability.Distributions.SkewNormal.Quantile
public import TauCeti.Probability.Quantile.Map

/-!
# Limiting Loss Distribution, Value-at-Risk Linearity, and Comparative Statics

This module establishes the analytic, distributional, and quantile properties of the asymptotic
mixed green–brown portfolio loss under a common systematic skewness parameter, derives its
semi-analytical probability density, proves the boundary counterexample at zero segment asset
correlation, and establishes Value-at-Risk linearity, homogeneous reductions, and comparative
statics.

## Main declarations

* `Papers.arxiv_2506_12510.hasDerivAt_commonLimitCurve`,
  `Papers.arxiv_2506_12510.strictAnti_commonLimitCurve`,
  `Papers.arxiv_2506_12510.range_commonLimitCurve`: strict antitonicity and `(0, 1)` range of
  `commonLimitCurve`.
* `Papers.arxiv_2506_12510.existsUnique_root_commonLimitCurve`,
  `Papers.arxiv_2506_12510.hasDerivAt_commonLimitInv`: unique root `x*(ℓ)` and smooth inverse
  derivative of `commonLimitInv`.
* `Papers.arxiv_2506_12510.hasLaw_systematicFactor`,
  `Papers.arxiv_2506_12510.cdf_map_commonLimitCurve`,
  `Papers.arxiv_2506_12510.map_commonLimitCurve_eq_withDensity`,
  `Papers.arxiv_2506_12510.hasPDF_mixedLimitLoss`,
  `Papers.arxiv_2506_12510.pdf_mixedLimitLoss_ae_eq`: skew-normal factor law, CDF, and
  semi-analytical Lebesgue density `mixedLimitDensity`.
* `Papers.arxiv_2506_12510.commonLimitCurve_no_root_of_zero_rho_counterexample`: boundary
  counterexample at `ρ_g = 0` under positive segment weight.
* `Papers.arxiv_2506_12510.rvValueAtRisk_commonLimitCurve`,
  `Papers.arxiv_2506_12510.rvValueAtRisk_mixedLimitLoss`,
  `Papers.arxiv_2506_12510.commonLimitInv_homog`,
  `Papers.arxiv_2506_12510.mixedLimitDensity_homog`,
  `Papers.arxiv_2506_12510.pdf_mixedLimitLoss_homog_ae_eq`,
  `Papers.arxiv_2506_12510.rvValueAtRisk_homog_gaussian`,
  `Papers.arxiv_2506_12510.homogLimitDensity_zero`: Value-at-Risk linearity, homogeneous
  skew-Vasicek density and quantile reductions, and classical Gaussian Vasicek specializations.
* `Papers.arxiv_2506_12510.strictMonoOn_valueAtRisk_greenDefaultProb`,
  `Papers.arxiv_2506_12510.antitoneOn_valueAtRisk_greenWeight`,
  `Papers.arxiv_2506_12510.strictAntiOn_valueAtRisk_greenWeight_scenario3`,
  `Papers.arxiv_2506_12510.strictAntiOn_valueAtRisk_greenWeight_scenario1_gaussian`: analytical
  comparative statics of portfolio Value-at-Risk.

## Source correspondence

* `arXiv:2506.12510v1` (`green_skewVas_LHP_v1_GEN_2025.tex`),
  Section 2 (lines 331–407, labels `Limit-distrib`, `asymp2`, `dens`, `rem1`, `asympSN`) and
  Section 3.2 (lines 655–658).

## Formalization Notes

* Under the standing assumption $\rho_a \in [0, 1)$ (line 267), if a segment with positive
  exposure share $\omega_a > 0$ has $\rho_a = 0$, the loss curve $v_{\omega_b, \omega_g}$ has
  positive infimum or supremum below $1$ and misses values in $(0, 1)$
  (`commonLimitCurve_no_root_of_zero_rho_counterexample`). The root, inverse, and density
  results require $\omega_a = 0 \vee 0 < \rho_a$ for each $a \in \{b, g\}$.
-/

public section

namespace Papers.arxiv_2506_12510

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Analytic Properties of the Common-Factor Loss Curve and Factor Law -/

private lemma hasDerivAt_condDefaultThreshold (K ρ x : ℝ) :
    HasDerivAt (condDefaultThreshold K ρ) (-ρ / √(1 - ρ ^ 2)) x := by
  rw [condDefaultThreshold_def]
  have h :=
    ((hasDerivAt_const x K).fun_sub ((hasDerivAt_id x).const_mul ρ)).div_const √(1 - ρ ^ 2)
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

/-- Pointwise derivative of `condLossCurve K ρ` at every `x : ℝ`. -/
theorem hasDerivAt_condLossCurve (K ρ x : ℝ) :
    HasDerivAt (condLossCurve K ρ)
      (-(ρ / √(1 - ρ ^ 2)) * gaussianPDFReal 0 1 (condDefaultThreshold K ρ x)) x := by
  rw [condLossCurve_def]
  exact ((hasDerivAt_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    (condDefaultThreshold K ρ x)).scomp x (hasDerivAt_condDefaultThreshold K ρ x)).congr_deriv
    (by ring)

/-- Pointwise derivative of `commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g` at every `x : ℝ`. -/
theorem hasDerivAt_commonLimitCurve (ω_b ω_g K_b K_g ρ_b ρ_g x : ℝ) :
    HasDerivAt (commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g)
      (-((ω_b * ρ_b / √(1 - ρ_b ^ 2)) * gaussianPDFReal 0 1 (condDefaultThreshold K_b ρ_b x) +
        (ω_g * ρ_g / √(1 - ρ_g ^ 2)) * gaussianPDFReal 0 1 (condDefaultThreshold K_g ρ_g x)))
      x := by
  rw [commonLimitCurve_def]
  exact (((hasDerivAt_condLossCurve K_b ρ_b x).const_mul ω_b).fun_add
    ((hasDerivAt_condLossCurve K_g ρ_g x).const_mul ω_g)).congr_deriv (by ring)

/-- `commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g` is continuous on `ℝ`. -/
theorem continuous_commonLimitCurve (ω_b ω_g K_b K_g ρ_b ρ_g : ℝ) :
    Continuous (commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g x).continuousAt

/-- `commonLimitCurve` is antitone whenever `0 ≤ ω_b`, `0 ≤ ω_g`, `0 ≤ ρ_b`, and `0 ≤ ρ_g`. -/
theorem antitone_commonLimitCurve {ω_b ω_g ρ_b ρ_g : ℝ} (hωb : 0 ≤ ω_b) (hωg : 0 ≤ ω_g)
    (hρb : 0 ≤ ρ_b) (hρg : 0 ≤ ρ_g) (K_b K_g : ℝ) :
    Antitone (commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g) := by
  have hmono_cdf := (strictMono_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)).monotone
  have hseg : ∀ K {ρ : ℝ}, 0 ≤ ρ → Antitone (condLossCurve K ρ) := fun K ρ hρ x₁ x₂ hx ↦ by
    simp only [condLossCurve_apply]
    exact hmono_cdf (div_le_div_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _))
  intro x₁ x₂ hx; rw [commonLimitCurve_def]
  exact add_le_add (mul_le_mul_of_nonneg_left (hseg K_b hρb hx) hωb)
    (mul_le_mul_of_nonneg_left (hseg K_g hρg hx) hωg)

private lemma condDefaultThreshold_eq_linear (K ρ : ℝ) :
    condDefaultThreshold K ρ = fun x ↦ K / √(1 - ρ ^ 2) + (-ρ / √(1 - ρ ^ 2)) * x := by
  ext x; rw [condDefaultThreshold_apply]; ring

private lemma tendsto_condDefaultThreshold_atTop {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (K : ℝ) :
    Tendsto (condDefaultThreshold K ρ) atTop atBot := by
  have hc : -ρ / √(1 - ρ ^ 2) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hρ0) (Real.sqrt_pos.mpr (by nlinarith))
  exact condDefaultThreshold_eq_linear K ρ ▸
    tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atTop_of_neg hc)

private lemma tendsto_condDefaultThreshold_atBot {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (K : ℝ) :
    Tendsto (condDefaultThreshold K ρ) atBot atTop := by
  have hc : -ρ / √(1 - ρ ^ 2) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hρ0) (Real.sqrt_pos.mpr (by nlinarith))
  exact condDefaultThreshold_eq_linear K ρ ▸
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atBot_of_neg hc)

/-- As `x → +∞`, `commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g x` tends to `0`. -/
theorem tendsto_commonLimitCurve_atTop {ω_b ω_g ρ_b ρ_g : ℝ}
    (hρb : ρ_b ∈ Set.Ico (0 : ℝ) 1) (hρg : ρ_g ∈ Set.Ico (0 : ℝ) 1)
    (hρb_pos : ω_b = 0 ∨ 0 < ρ_b) (hρg_pos : ω_g = 0 ∨ 0 < ρ_g) (K_b K_g : ℝ) :
    Tendsto (commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g) atTop (𝓝 0) := by
  have hseg {ω ρ : ℝ} (K : ℝ) (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (hpos : ω = 0 ∨ 0 < ρ) :
      Tendsto (fun x ↦ ω * condLossCurve K ρ x) atTop (𝓝 0) := by
    rcases hpos with rfl | hρ0; · simp
    simpa only [condLossCurve_def, Function.comp_def, mul_zero] using
      ((@tendsto_cdf_atBot (gaussianReal 0 1)).comp
        (tendsto_condDefaultThreshold_atTop hρ0 hρ.2 K)).const_mul ω
  rw [commonLimitCurve_def, ← add_zero (0 : ℝ)]
  exact (hseg K_b hρb hρb_pos).add (hseg K_g hρg hρg_pos)

/-- As `x → -∞`, `commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g x` tends to `1` under
`ω_b + ω_g = 1`. -/
theorem tendsto_commonLimitCurve_atBot {ω_b ω_g ρ_b ρ_g : ℝ} (hω : ω_b + ω_g = 1)
    (hρb : ρ_b ∈ Set.Ico (0 : ℝ) 1) (hρg : ρ_g ∈ Set.Ico (0 : ℝ) 1)
    (hρb_pos : ω_b = 0 ∨ 0 < ρ_b) (hρg_pos : ω_g = 0 ∨ 0 < ρ_g) (K_b K_g : ℝ) :
    Tendsto (commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g) atBot (𝓝 1) := by
  have hseg {ω ρ : ℝ} (K : ℝ) (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (hpos : ω = 0 ∨ 0 < ρ) :
      Tendsto (fun x ↦ ω * condLossCurve K ρ x) atBot (𝓝 ω) := by
    rcases hpos with rfl | hρ0; · simp
    simpa only [condLossCurve_def, Function.comp_def, mul_one] using
      ((@tendsto_cdf_atTop (gaussianReal 0 1)).comp
        (tendsto_condDefaultThreshold_atBot hρ0 hρ.2 K)).const_mul ω
  rw [commonLimitCurve_def, ← hω]
  exact (hseg K_b hρb hρb_pos).add (hseg K_g hρg hρg_pos)

/-- Calibrating `defaultThreshold ρ δ p` at `p ∈ (0, 1)` recovers default probability `p` under
the marginal skew-normal borrower return law. -/
theorem cdf_defaultThreshold (ρ δ : ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    cdf (skewNormalMeasure 0 1 (marginalSkewShape ρ δ)) (defaultThreshold ρ δ p) = p := by
  rw [defaultThreshold_def]
  exact Measure.cdf_quantile _ (continuous_cdf_skewNormalMeasure one_pos 0 _) hp.1 hp.2

/-- For `p ∈ (0, 1)`, `defaultThreshold ρ δ p = K` if and only if the marginal skew-normal CDF
evaluates to `p` at `K`. -/
theorem defaultThreshold_eq_iff (ρ δ : ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (K : ℝ) :
    defaultThreshold ρ δ p = K ↔
      cdf (skewNormalMeasure 0 1 (marginalSkewShape ρ δ)) K = p := by
  rw [defaultThreshold_def, quantile_skewNormalMeasure_eq_iff one_pos 0 _ hp K,
    cdf_skewNormalMeasure_eq one_pos 0 _ K]

/-- When `δ ∈ (-1, 1)` and `X₁ ~ N(0, 1)` is independent of `X₂ ~ |N(0, 1)|`, the composite
factor `systematicFactor δ X₁ X₂` has law `skewNormalMeasure 0 1 (factorSkewShape δ)`. -/
theorem hasLaw_systematicFactor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (-1 : ℝ) 1) {X₁ X₂ : Ω → ℝ}
    (hX₁ : HasLaw X₁ (gaussianReal 0 1) P) (hX₂ : HasLaw X₂ (foldedNormalMeasure 0 1) P)
    (hindep : X₁ ⟂ᵢ[P] X₂) :
    HasLaw (systematicFactor δ X₁ X₂) (skewNormalMeasure 0 1 (factorSkewShape δ)) P := by
  have _ : IsProbabilityMeasure P := hX₁.isProbabilityMeasure
  set α := factorSkewShape δ
  have h1δ : 0 < 1 - δ ^ 2 := by nlinarith [hδ.1, hδ.2]
  have h1α : 1 + α ^ 2 = (1 - δ ^ 2)⁻¹ := by
    dsimp only [α]; rw [factorSkewShape_apply, div_pow, Real.sq_sqrt h1δ.le]; field_simp; ring
  have hα_div : α / √(1 + α ^ 2) = δ := by
    rw [h1α, Real.sqrt_inv]; dsimp only [α]
    rw [factorSkewShape_apply, div_inv_eq_mul, div_mul_cancel₀ _ (Real.sqrt_pos.mpr h1δ).ne']
  have hprod : HasLaw (fun ω ↦ (X₂ ω, X₁ ω)) ((foldedNormalMeasure 0 1).prod (gaussianReal 0 1))
      P := (indepFun_iff_hasLaw_prodMk_prod hX₂ hX₁).mp hindep.symm
  have hfold : (foldedNormalMeasure 0 1).prod (gaussianReal 0 1) =
      ((gaussianReal 0 1).map (|·|)).prod ((gaussianReal 0 1).map id) := by
    rw [foldedNormalMeasure_of_scale_pos one_pos, Measure.map_id]; simp
  have hmap_prod : ((foldedNormalMeasure 0 1).prod (gaussianReal 0 1)).map
      (fun z : ℝ × ℝ ↦ √(1 - δ ^ 2) * z.2 + δ * z.1) = skewNormalMeasure 0 1 α := by
    rw [hfold, Measure.map_prod_map _ _ continuous_abs.measurable measurable_id,
      Measure.map_map (by fun_prop) (by fun_prop),
      ← map_prod_gaussianReal_eq_skewNormalMeasure one_pos 0 α]
    congr 1; ext z; simp only [Function.comp_apply, Prod.map, id_eq, hα_div]; ring
  simpa only [Function.comp_def, systematicFactor_def] using
    (HasLaw.mk (by fun_prop) hmap_prod).fun_comp hprod

private lemma map_commonLimitCurve_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ω_b ω_g K_b K_g ρ_b ρ_g : ℝ) {ν : Measure ℝ} {X : Ω → ℝ} (hX : HasLaw X ν P) :
    P.map (fun ω ↦ commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g (X ω)) =
      ν.map (commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g) := by
  have hv := (continuous_commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g).measurable
  rw [← hX.map_eq, AEMeasurable.map_map_of_aemeasurable (hX.map_eq ▸ hv.aemeasurable)
    hX.aemeasurable]; rfl

/-- Measure-level Value-at-Risk formula for the pushforward of `skewNormalMeasure 0 1 γ` by
`commonLimitCurve`: `VaR_β(ν.map v) = v(VaR_{1 - β}(ν))` for `β ∈ (0, 1)`. -/
theorem valueAtRisk_map_commonLimitCurve {ω_b ω_g ρ_b ρ_g : ℝ} (hωb : 0 ≤ ω_b) (hωg : 0 ≤ ω_g)
    (hρb : 0 ≤ ρ_b) (hρg : 0 ≤ ρ_g) (K_b K_g γ : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    let ν := skewNormalMeasure 0 1 γ
    valueAtRisk (ν.map (commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g)) β =
      commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g (valueAtRisk ν (1 - β)) := by
  intro ν
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_skewNormalMeasure one_pos 0 γ
  have h1β : 1 - β ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  have hcont : ContinuousWithinAt ν.quantile (Set.Ioi (1 - β)) (1 - β) :=
    ((continuousOn_quantile_skewNormalMeasure one_pos 0 γ).continuousAt
      (Ioo_mem_nhds h1β.1 h1β.2)).continuousWithinAt
  rw [valueAtRisk_apply, valueAtRisk_apply,
    Measure.quantile_map_of_antitone (antitone_commonLimitCurve hωb hωg hρb hρg K_b K_g)
      (continuous_commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g) hβ.1 hβ.2,
    Measure.upperQuantile_eq_quantile_of_continuousWithinAt ν hcont]

/-- Random-variable Value-at-Risk formula `VaR_β(v(X)) = v(VaR_{1 - β}(X))` for `β ∈ (0, 1)`
under `X ~ SN(0, 1, factorSkewShape δ)`. -/
theorem rvValueAtRisk_commonLimitCurve {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω_b ω_g ρ_b ρ_g δ : ℝ} (hωb : 0 ≤ ω_b) (hωg : 0 ≤ ω_g) (hρb : 0 ≤ ρ_b) (hρg : 0 ≤ ρ_g)
    (K_b K_g : ℝ) {X : Ω → ℝ} (hX : HasLaw X (skewNormalMeasure 0 1 (factorSkewShape δ)) P)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    rvValueAtRisk P β (fun ω ↦ commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g (X ω)) =
      commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g (rvValueAtRisk P (1 - β) X) := by
  rw [rvValueAtRisk_apply, rvValueAtRisk_apply, map_commonLimitCurve_eq _ _ _ _ _ _ hX, hX.map_eq]
  exact valueAtRisk_map_commonLimitCurve hωb hωg hρb hρg K_b K_g (factorSkewShape δ) hβ

/-! ### Unique Root, Smooth Inverse, and Semi-Analytical Density -/

section CommonFactorLimit

variable {ω_b ω_g ρ_b ρ_g : ℝ} (hωb : 0 ≤ ω_b) (hωg : 0 ≤ ω_g) (hω : ω_b + ω_g = 1)
  (hρb : ρ_b ∈ Set.Ico (0 : ℝ) 1) (hρg : ρ_g ∈ Set.Ico (0 : ℝ) 1)
  (hρb_pos : ω_b = 0 ∨ 0 < ρ_b) (hρg_pos : ω_g = 0 ∨ 0 < ρ_g)
include hωb hωg hω hρb hρg hρb_pos hρg_pos

private lemma commonLimitDenom_pos (K_b K_g x : ℝ) :
    0 < (ω_b * ρ_b / √(1 - ρ_b ^ 2)) * gaussianPDFReal 0 1 (condDefaultThreshold K_b ρ_b x) +
      (ω_g * ρ_g / √(1 - ρ_g ^ 2)) * gaussianPDFReal 0 1 (condDefaultThreshold K_g ρ_g x) := by
  have hnn {ω ρ : ℝ} (hω0 : 0 ≤ ω) (hρ0 : 0 ≤ ρ) (K : ℝ) := mul_nonneg
    (div_nonneg (mul_nonneg hω0 hρ0) (Real.sqrt_nonneg (1 - ρ ^ 2)))
    (gaussianPDFReal_nonneg 0 1 (condDefaultThreshold K ρ x))
  have hpos {ω ρ : ℝ} (hω0 : 0 < ω) (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (h0 : ω = 0 ∨ 0 < ρ) (K : ℝ) :
      0 < (ω * ρ / √(1 - ρ ^ 2)) * gaussianPDFReal 0 1 (condDefaultThreshold K ρ x) := by
    rcases h0 with rfl | hgt; · exact absurd rfl hω0.ne'
    exact mul_pos (div_pos (mul_pos hω0 hgt) (Real.sqrt_pos.mpr (by nlinarith [hρ.1, hρ.2])))
      (gaussianPDFReal_pos 0 1 _ (one_ne_zero : (1 : ℝ≥0) ≠ 0))
  rcases (by by_contra! h; linarith : 0 < ω_b ∨ 0 < ω_g) with hb | hg
  · linarith [hpos hb hρb hρb_pos K_b, hnn hωg hρg.1 K_g]
  · linarith [hnn hωb hρb.1 K_b, hpos hg hρg hρg_pos K_g]

/-- The derivative of `commonLimitCurve` is strictly negative everywhere when each positive-weight
segment has positive asset correlation. -/
theorem deriv_commonLimitCurve_lt_zero (K_b K_g x : ℝ) :
    deriv (commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g) x < 0 := by
  rw [(hasDerivAt_commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g x).deriv]
  exact neg_lt_zero.mpr (commonLimitDenom_pos hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g x)

/-- `commonLimitCurve` is strictly decreasing on `ℝ` when `0 ≤ ω_b`, `0 ≤ ω_g`,
`ω_b + ω_g = 1`, `ρ_b, ρ_g ∈ [0, 1)`, and each positive-weight segment has `0 < ρ_a`. -/
theorem strictAnti_commonLimitCurve (K_b K_g : ℝ) :
    StrictAnti (commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g) :=
  strictAnti_of_deriv_neg
    (deriv_commonLimitCurve_lt_zero hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g)

/-- The range of `commonLimitCurve` on `ℝ` is the open unit interval `(0, 1)`. -/
theorem range_commonLimitCurve (K_b K_g : ℝ) :
    Set.range (commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g) = Set.Ioo (0 : ℝ) 1 := by
  have hanti := strictAnti_commonLimitCurve hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g
  have htop := tendsto_commonLimitCurve_atTop hρb hρg hρb_pos hρg_pos K_b K_g
  have hbot := tendsto_commonLimitCurve_atBot hω hρb hρg hρb_pos hρg_pos K_b K_g
  ext ℓ; refine ⟨?_, fun hℓ ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    have h0 := le_of_tendsto htop
      ((eventually_ge_atTop (x + 1)).mono fun _ hy ↦ hanti.antitone hy)
    have h1 := ge_of_tendsto hbot
      ((eventually_le_atBot (x - 1)).mono fun _ hy ↦ hanti.antitone hy)
    exact ⟨h0.trans_lt (hanti (by linarith)), (hanti (by linarith)).trans_le h1⟩
  · obtain ⟨b, hb⟩ := (htop.eventually (gt_mem_nhds hℓ.1)).exists
    obtain ⟨a, ha⟩ := (hbot.eventually (lt_mem_nhds hℓ.2)).exists
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc' ((min_le_left a b).trans (le_max_left a b))
      (continuous_commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g).continuousOn
      ⟨(hanti.antitone (le_max_right a b)).trans hb.le,
        ha.le.trans (hanti.antitone (min_le_left a b))⟩
    exact ⟨x, hx⟩

/-- Every loss level `ℓ ∈ (0, 1)` admits a unique root `x : ℝ` of `commonLimitCurve ... x = ℓ`. -/
theorem existsUnique_root_commonLimitCurve (K_b K_g : ℝ) {ℓ : ℝ} (hℓ : ℓ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! x : ℝ, commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g x = ℓ := by
  have hanti := strictAnti_commonLimitCurve hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g
  obtain ⟨x, hx⟩ := (range_commonLimitCurve hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g) ▸ hℓ
  exact ⟨x, hx, fun _ hy ↦ hanti.injective (hy.trans hx.symm)⟩

/-- Direct specialization of `existsUnique_root_commonLimitCurve` to quantile-calibrated default
thresholds `defaultThreshold ρ_b δ p_b` and `defaultThreshold ρ_g δ p_g`. -/
theorem existsUnique_root_commonLimitCurve_defaultThreshold (δ p_b p_g : ℝ)
    {ℓ : ℝ} (hℓ : ℓ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! x : ℝ, commonLimitCurve ω_b ω_g (defaultThreshold ρ_b δ p_b)
      (defaultThreshold ρ_g δ p_g) ρ_b ρ_g x = ℓ :=
  existsUnique_root_commonLimitCurve hωb hωg hω hρb hρg hρb_pos hρg_pos _ _ hℓ

/-- Under marginal default-probability calibration `F_{Y^{(a)}}(K_a) = p_a` with
`p_b, p_g ∈ (0, 1)`, the thresholds equal `defaultThreshold ρ_a δ p_a` and every `ℓ ∈ (0, 1)`
admits a unique root of the calibrated loss equation. -/
theorem existsUnique_calibrated_root_commonLimitCurve {δ p_b p_g K_b K_g : ℝ}
    (hp_b : p_b ∈ Set.Ioo (0 : ℝ) 1) (hp_g : p_g ∈ Set.Ioo (0 : ℝ) 1)
    (hKb : cdf (skewNormalMeasure 0 1 (marginalSkewShape ρ_b δ)) K_b = p_b)
    (hKg : cdf (skewNormalMeasure 0 1 (marginalSkewShape ρ_g δ)) K_g = p_g)
    {ℓ : ℝ} (hℓ : ℓ ∈ Set.Ioo (0 : ℝ) 1) :
    K_b = defaultThreshold ρ_b δ p_b ∧ K_g = defaultThreshold ρ_g δ p_g ∧
      ∃! x : ℝ, commonLimitCurve ω_b ω_g (defaultThreshold ρ_b δ p_b)
        (defaultThreshold ρ_g δ p_g) ρ_b ρ_g x = ℓ :=
  ⟨((defaultThreshold_eq_iff ρ_b δ hp_b K_b).mpr hKb).symm,
    ((defaultThreshold_eq_iff ρ_g δ hp_g K_g).mpr hKg).symm,
    existsUnique_root_commonLimitCurve_defaultThreshold hωb hωg hω hρb hρg hρb_pos hρg_pos
      δ p_b p_g hℓ⟩

/-- Right-inverse identity `v(x*(ℓ)) = ℓ` for every `ℓ ∈ (0, 1)`. -/
theorem commonLimitCurve_commonLimitInv (K_b K_g : ℝ) {ℓ : ℝ} (hℓ : ℓ ∈ Set.Ioo (0 : ℝ) 1) :
    commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g (commonLimitInv ω_b ω_g K_b K_g ρ_b ρ_g ℓ) = ℓ :=
  commonLimitInv_apply ω_b ω_g K_b K_g ρ_b ρ_g ℓ ▸ Function.invFun_eq
    ((range_commonLimitCurve hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g).symm ▸ hℓ : ℓ ∈ range _)

/-- Left-inverse identity `x*(v(x)) = x` for every `x : ℝ`. -/
theorem commonLimitInv_commonLimitCurve (K_b K_g x : ℝ) :
    commonLimitInv ω_b ω_g K_b K_g ρ_b ρ_g (commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g x) = x :=
  commonLimitInv_apply ω_b ω_g K_b K_g ρ_b ρ_g _ ▸ Function.leftInverse_invFun
    (strictAnti_commonLimitCurve hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g).injective x

/-- Sublevel inversion equivalence `v(x) ≤ ℓ ↔ x*(ℓ) ≤ x` for `ℓ ∈ (0, 1)`. -/
theorem commonLimitCurve_le_iff (K_b K_g x : ℝ) {ℓ : ℝ} (hℓ : ℓ ∈ Set.Ioo (0 : ℝ) 1) :
    commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g x ≤ ℓ ↔
      commonLimitInv ω_b ω_g K_b K_g ρ_b ρ_g ℓ ≤ x := by
  conv_lhs =>
    rw [← commonLimitCurve_commonLimitInv hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g hℓ]
  exact (strictAnti_commonLimitCurve hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g).le_iff_ge

/-- `commonLimitInv` is strictly decreasing on `(0, 1)`. -/
theorem strictAntiOn_commonLimitInv (K_b K_g : ℝ) :
    StrictAntiOn (commonLimitInv ω_b ω_g K_b K_g ρ_b ρ_g) (Set.Ioo 0 1) := by
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hlt
  rw [← commonLimitCurve_commonLimitInv hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g hℓ₁,
    ← commonLimitCurve_commonLimitInv hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g hℓ₂] at hlt
  exact (strictAnti_commonLimitCurve hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g).lt_iff_gt.mp hlt

private lemma continuousAt_commonLimitInv (K_b K_g : ℝ) {ℓ : ℝ} (hℓ : ℓ ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousAt (commonLimitInv ω_b ω_g K_b K_g ρ_b ρ_g) ℓ := by
  have hv_anti := strictAnti_commonLimitCurve hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g
  have hg_anti := strictAntiOn_commonLimitInv hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g
  have hv_mem (z : ℝ) : commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g z ∈ Set.Ioo (0 : ℝ) 1 :=
    (range_commonLimitCurve hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g) ▸ Set.mem_range_self z
  have hvg := commonLimitCurve_commonLimitInv hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g hℓ
  rw [ContinuousAt, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhds hℓ.1 (hvg ▸ hv_anti ha)] with y hy
    exact (commonLimitInv_commonLimitCurve hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g a) ▸
      hg_anti ⟨hy.1, hy.2.trans (hv_mem a).2⟩ (hv_mem a) hy.2
  · filter_upwards [Ioo_mem_nhds (hvg ▸ hv_anti hb) hℓ.2] with y hy
    exact (commonLimitInv_commonLimitCurve hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g b) ▸
      hg_anti (hv_mem b) ⟨(hv_mem b).1.trans hy.1, hy.2⟩ hy.1

/-- `commonLimitInv` is continuous on `(0, 1)`. -/
theorem continuousOn_commonLimitInv (K_b K_g : ℝ) :
    ContinuousOn (commonLimitInv ω_b ω_g K_b K_g ρ_b ρ_g) (Set.Ioo 0 1) :=
  fun _ hℓ ↦ (continuousAt_commonLimitInv hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g
    hℓ).continuousWithinAt

/-- Inverse-function derivative of `commonLimitInv` at any interior loss level `ℓ ∈ (0, 1)`. -/
theorem hasDerivAt_commonLimitInv (K_b K_g : ℝ) {ℓ : ℝ} (hℓ : ℓ ∈ Set.Ioo (0 : ℝ) 1) :
    let x := commonLimitInv ω_b ω_g K_b K_g ρ_b ρ_g ℓ
    HasDerivAt (commonLimitInv ω_b ω_g K_b K_g ρ_b ρ_g)
      (-((ω_b * ρ_b / √(1 - ρ_b ^ 2)) * gaussianPDFReal 0 1 (condDefaultThreshold K_b ρ_b x) +
        (ω_g * ρ_g / √(1 - ρ_g ^ 2)) *
          gaussianPDFReal 0 1 (condDefaultThreshold K_g ρ_g x))⁻¹) ℓ := by
  intro x
  have hpos := commonLimitDenom_pos hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g x
  have hfg : ∀ᶠ y in 𝓝 ℓ, commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g
      (commonLimitInv ω_b ω_g K_b K_g ρ_b ρ_g y) = y :=
    mem_of_superset (Ioo_mem_nhds hℓ.1 hℓ.2) fun _ hy ↦
      commonLimitCurve_commonLimitInv hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g hy
  simpa only [inv_neg] using HasDerivAt.of_local_left_inverse
    (continuousAt_commonLimitInv hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g hℓ)
    (hasDerivAt_commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g x) (neg_ne_zero.mpr hpos.ne') hfg

/-- CDF formula `F_v(ℓ) = 1 - F_X(x*(ℓ))` on `(0, 1)` for `commonLimitCurve ... (X ω)` under
`X ~ SN(0, 1, factorSkewShape δ)`. -/
theorem cdf_map_commonLimitCurve {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {δ : ℝ}
    (K_b K_g : ℝ) {X : Ω → ℝ} (hX : HasLaw X (skewNormalMeasure 0 1 (factorSkewShape δ)) P)
    {ℓ : ℝ} (hℓ : ℓ ∈ Set.Ioo (0 : ℝ) 1) :
    cdf (P.map (fun ω ↦ commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g (X ω))) ℓ =
      1 - cdf (skewNormalMeasure 0 1 (factorSkewShape δ))
        (commonLimitInv ω_b ω_g K_b K_g ρ_b ρ_g ℓ) := by
  set ν := skewNormalMeasure 0 1 (factorSkewShape δ)
  set x := commonLimitInv ω_b ω_g K_b K_g ρ_b ρ_g ℓ
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_skewNormalMeasure one_pos 0 _
  have hpre : commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g ⁻¹' Set.Iic ℓ = Set.Ici x :=
    Set.ext fun y ↦ commonLimitCurve_le_iff hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g y hℓ
  have hsing : ν {x} = 0 := (Measure.continuousAt_cdf_iff ν x).mp
    (continuous_cdf_skewNormalMeasure one_pos 0 _).continuousAt
  have hIci : ν.real (Set.Ici x) = ν.real (Set.Ioi x) := by
    rw [measureReal_def, measureReal_def, ← Set.Ioi_union_left,
      measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl x))
        (measurableSet_singleton x), hsing, add_zero]
  rw [map_commonLimitCurve_eq _ _ _ _ _ _ hX, Measure.cdf_map ν _
    (continuous_commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g).measurable.aemeasurable ℓ,
    hpre, hIci, Measure.measureReal_Ioi_eq_one_sub_cdf ν x]

/-- On `ℓ ∈ (0, 1)`, the CDF of `commonLimitCurve ... (X ω)` has derivative
`mixedLimitDensity ω_b ω_g K_b K_g ρ_b ρ_g δ ℓ`. -/
theorem hasDerivAt_cdf_map_commonLimitCurve {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {δ : ℝ} (K_b K_g : ℝ) {X : Ω → ℝ}
    (hX : HasLaw X (skewNormalMeasure 0 1 (factorSkewShape δ)) P)
    {ℓ : ℝ} (hℓ : ℓ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (cdf (P.map (fun ω ↦ commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g (X ω))))
      (mixedLimitDensity ω_b ω_g K_b K_g ρ_b ρ_g δ ℓ) ℓ := by
  have h_eq : cdf (P.map (fun ω ↦ commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g (X ω))) =ᶠ[𝓝 ℓ]
      fun y ↦ 1 - cdf (skewNormalMeasure 0 1 (factorSkewShape δ))
        (commonLimitInv ω_b ω_g K_b K_g ρ_b ρ_g y) :=
    mem_of_superset (Ioo_mem_nhds hℓ.1 hℓ.2) fun _ hy ↦
      cdf_map_commonLimitCurve hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g hX hy
  have h_inv := hasDerivAt_commonLimitInv hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g hℓ
  have h_cdf := (hasDerivAt_cdf_skewNormalMeasure one_pos 0 (factorSkewShape δ) _).comp ℓ h_inv
  refine ((hasDerivAt_const ℓ (1 : ℝ)).sub h_cdf).congr_of_eventuallyEq h_eq |>.congr_deriv ?_
  rw [mixedLimitDensity_of_mem_Ioo _ _ _ _ _ _ _ hℓ, skewNormalPDFReal_of_pos one_pos]
  simp only [condDefaultThreshold_apply, factorSkewShape_apply, sub_zero, div_one]; ring

private lemma aemeasurable_mixedLimitDensity (K_b K_g δ : ℝ) :
    AEMeasurable (mixedLimitDensity ω_b ω_g K_b K_g ρ_b ρ_g δ) volume := by
  set g : ℝ → ℝ := fun x ↦
    2 * cdf (gaussianReal 0 1) (factorSkewShape δ * x) * gaussianPDFReal 0 1 x /
      ((ω_b * ρ_b / √(1 - ρ_b ^ 2)) * gaussianPDFReal 0 1 (condDefaultThreshold K_b ρ_b x) +
        (ω_g * ρ_g / √(1 - ρ_g ^ 2)) * gaussianPDFReal 0 1 (condDefaultThreshold K_g ρ_g x))
  have hcdf : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr fun y ↦
    (hasDerivAt_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) y).continuousAt
  have hpdf : Continuous (gaussianPDFReal 0 1) := continuous_iff_continuousAt.mpr fun y ↦
    (hasDerivAt_gaussianPDFReal 0 1 y).continuousAt
  have hthr (K ρ : ℝ) : Continuous (condDefaultThreshold K ρ) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_condDefaultThreshold K ρ y).continuousAt
  have hg : Continuous g := Continuous.div
    ((continuous_const.mul (hcdf.comp (continuous_const.mul continuous_id))).mul hpdf)
    ((continuous_const.mul (hpdf.comp (hthr K_b ρ_b))).add
      (continuous_const.mul (hpdf.comp (hthr K_g ρ_g))))
    fun x ↦ (commonLimitDenom_pos hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g x).ne'
  have heq : mixedLimitDensity ω_b ω_g K_b K_g ρ_b ρ_g δ =
      (Set.Ioo (0 : ℝ) 1).indicator (fun ℓ ↦ g (commonLimitInv ω_b ω_g K_b K_g ρ_b ρ_g ℓ)) := by
    ext ℓ; rw [mixedLimitDensity_def]; simp [g, Set.indicator_apply]
  rw [heq, aemeasurable_indicator_iff measurableSet_Ioo]
  exact (hg.comp_continuousOn
    (continuousOn_commonLimitInv hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g)).aemeasurable
    measurableSet_Ioo

/-- Pushforward law identity: under `X ~ SN(0, 1, factorSkewShape δ)`, the law of
`commonLimitCurve ... (X ω)` equals `volume.withDensity` of `mixedLimitDensity`. -/
theorem map_commonLimitCurve_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {δ : ℝ} (K_b K_g : ℝ) {X : Ω → ℝ}
    (hX : HasLaw X (skewNormalMeasure 0 1 (factorSkewShape δ)) P) :
    P.map (fun ω ↦ commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g (X ω)) =
      volume.withDensity
        (fun ℓ ↦ ENNReal.ofReal (mixedLimitDensity ω_b ω_g K_b K_g ρ_b ρ_g δ ℓ)) := by
  set v := commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g
  set D : ℝ → ℝ := fun x ↦
    (ω_b * ρ_b / √(1 - ρ_b ^ 2)) * gaussianPDFReal 0 1 (condDefaultThreshold K_b ρ_b x) +
      (ω_g * ρ_g / √(1 - ρ_g ^ 2)) * gaussianPDFReal 0 1 (condDefaultThreshold K_g ρ_g x)
  have hv_meas := (continuous_commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g).measurable
  have hv_anti := strictAnti_commonLimitCurve hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g
  have hv_range := range_commonLimitCurve hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g
  rw [map_commonLimitCurve_eq _ _ _ _ _ _ hX]; ext A hA
  rw [Measure.map_apply hv_meas hA, skewNormalMeasure_eq_withDensity,
    withDensity_apply _ (hv_meas hA), withDensity_apply _ hA]
  have hzero : ∫⁻ ℓ in A \ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (mixedLimitDensity ω_b ω_g K_b K_g ρ_b ρ_g δ ℓ) = 0 :=
    setLIntegral_eq_zero (hA.diff measurableSet_Ioo) fun ℓ hℓ ↦ by
      simp [mixedLimitDensity_of_not_mem_Ioo _ _ _ _ _ _ _ hℓ.2]
  have hsplit : ∫⁻ ℓ in A, ENNReal.ofReal (mixedLimitDensity ω_b ω_g K_b K_g ρ_b ρ_g δ ℓ) =
      ∫⁻ ℓ in v '' (v ⁻¹' A), ENNReal.ofReal (mixedLimitDensity ω_b ω_g K_b K_g ρ_b ρ_g δ ℓ) := by
    rw [Set.image_preimage_eq_inter_range, hv_range]
    conv_lhs => rw [(Set.inter_union_sdiff A (Set.Ioo (0 : ℝ) 1)).symm]
    rw [lintegral_union (hA.diff measurableSet_Ioo) Set.disjoint_sdiff_inter.symm,
      hzero, add_zero]
  rw [hsplit, lintegral_image_eq_lintegral_abs_deriv_mul (hv_meas hA)
    (fun x _ ↦ (hasDerivAt_commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g x).hasDerivWithinAt)
    hv_anti.injective.injOn]
  refine setLIntegral_congr_fun (hv_meas hA) fun x _ ↦ ?_
  have hvx : v x ∈ Set.Ioo (0 : ℝ) 1 := hv_range ▸ Set.mem_range_self x
  have hDpos : 0 < D x := commonLimitDenom_pos hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g x
  have hD0 : (ω_b * ρ_b / √(1 - ρ_b ^ 2)) *
        gaussianPDFReal 0 1 ((K_b - ρ_b * x) / √(1 - ρ_b ^ 2)) +
      (ω_g * ρ_g / √(1 - ρ_g ^ 2)) *
        gaussianPDFReal 0 1 ((K_g - ρ_g * x) / √(1 - ρ_g ^ 2)) ≠ 0 := by
    simpa only [D, condDefaultThreshold_apply] using hDpos.ne'
  rw [skewNormalPDF_apply, mixedLimitDensity_of_mem_Ioo _ _ _ _ _ _ _ hvx,
    commonLimitInv_commonLimitCurve hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g x,
    abs_neg, abs_of_pos hDpos, ← ENNReal.ofReal_mul hDpos.le]
  congr 1; simp only [D, condDefaultThreshold_apply, factorSkewShape_apply, sub_zero, div_one]
  rw [mul_div_cancel₀ _ hD0]; ring

private lemma hasLaw_mixedLimitLoss_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (-1 : ℝ) 1) (K_b K_g : ℝ) {X₁ X₂ : Ω → ℝ}
    (hX₁ : HasLaw X₁ (gaussianReal 0 1) P) (hX₂ : HasLaw X₂ (foldedNormalMeasure 0 1) P)
    (hindep : X₁ ⟂ᵢ[P] X₂) :
    HasLaw (mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ δ X₁ X₂)
      (volume.withDensity
        (fun ℓ ↦ ENNReal.ofReal (mixedLimitDensity ω_b ω_g K_b K_g ρ_b ρ_g δ ℓ))) P := by
  have hsys := hasLaw_systematicFactor hδ hX₁ hX₂ hindep
  have hl : mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ δ X₁ X₂ =
      fun ω ↦ commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g (systematicFactor δ X₁ X₂ ω) :=
    funext (mixedLimitLoss_same_skew ω_b ω_g K_b K_g ρ_b ρ_g δ X₁ X₂)
  exact hl ▸ ⟨(continuous_commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g).measurable.comp_aemeasurable
      hsys.aemeasurable,
    map_commonLimitCurve_eq_withDensity hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g hsys⟩

/-- Under `X₁ ~ N(0, 1)`, `X₂ ~ |N(0, 1)|`, `X₁ ⟂ᵢ[P] X₂`, and `δ ∈ (-1, 1)`, the asymptotic
mixed portfolio loss `mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ δ X₁ X₂` has a Lebesgue PDF. -/
theorem hasPDF_mixedLimitLoss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (-1 : ℝ) 1) (K_b K_g : ℝ) {X₁ X₂ : Ω → ℝ}
    (hX₁ : HasLaw X₁ (gaussianReal 0 1) P) (hX₂ : HasLaw X₂ (foldedNormalMeasure 0 1) P)
    (hindep : X₁ ⟂ᵢ[P] X₂) :
    HasPDF (mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ δ X₁ X₂) P volume :=
  hasPDF_of_hasLaw_withDensity (ENNReal.measurable_ofReal.comp_aemeasurable
    (aemeasurable_mixedLimitDensity hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g δ))
    (hasLaw_mixedLimitLoss_withDensity hωb hωg hω hρb hρg hρb_pos hρg_pos hδ K_b K_g
      hX₁ hX₂ hindep)

/-- The Lebesgue PDF of `mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ δ X₁ X₂` equals
`fun ℓ ↦ ENNReal.ofReal (mixedLimitDensity ω_b ω_g K_b K_g ρ_b ρ_g δ ℓ)` almost everywhere. -/
theorem pdf_mixedLimitLoss_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (-1 : ℝ) 1) (K_b K_g : ℝ) {X₁ X₂ : Ω → ℝ}
    (hX₁ : HasLaw X₁ (gaussianReal 0 1) P) (hX₂ : HasLaw X₂ (foldedNormalMeasure 0 1) P)
    (hindep : X₁ ⟂ᵢ[P] X₂) :
    pdf (mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ δ X₁ X₂) P volume =ᵐ[volume]
      fun ℓ ↦ ENNReal.ofReal (mixedLimitDensity ω_b ω_g K_b K_g ρ_b ρ_g δ ℓ) :=
  pdf_eq_of_hasLaw_withDensity (ENNReal.measurable_ofReal.comp_aemeasurable
    (aemeasurable_mixedLimitDensity hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g δ))
    (hasLaw_mixedLimitLoss_withDensity hωb hωg hω hρb hρg hρb_pos hρg_pos hδ K_b K_g
      hX₁ hX₂ hindep)

/-- Inverse Value-at-Risk relation `x*(VaR_β(v(X))) = VaR_{1 - β}(X)` for `β ∈ (0, 1)`. -/
theorem commonLimitInv_rvValueAtRisk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {δ : ℝ}
    (K_b K_g : ℝ) {X : Ω → ℝ} (hX : HasLaw X (skewNormalMeasure 0 1 (factorSkewShape δ)) P)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    commonLimitInv ω_b ω_g K_b K_g ρ_b ρ_g
        (rvValueAtRisk P β (fun ω ↦ commonLimitCurve ω_b ω_g K_b K_g ρ_b ρ_g (X ω))) =
      rvValueAtRisk P (1 - β) X := by
  rw [rvValueAtRisk_commonLimitCurve hωb hωg hρb.1 hρg.1 K_b K_g hX hβ,
    commonLimitInv_commonLimitCurve hωb hωg hω hρb hρg hρb_pos hρg_pos K_b K_g]

end CommonFactorLimit

/-! ### Boundary Counterexample at Zero Segment Correlation -/

/-- Under the standing parameter domain (`0 < ω_b`, `0 < ω_g`, `ω_b + ω_g = 1`,
`ρ_b, ρ_g ∈ [0, 1)`, `p_b, p_g ∈ (0, 1)`, `δ ∈ (-1, 1)`), taking `ω_b = 3 / 4`, `ω_g = 1 / 4`,
`ρ_b = 1 / 2`, `ρ_g = 0`, `p_b = p_g = 1 / 2`, and `δ = 0` yields `defaultThreshold 0 0 (1/2) = 0`
and `condLossCurve 0 0 x = 1 / 2`, bounding `commonLimitCurve` strictly above `1 / 8` everywhere
so that `ℓ = 1 / 16 ∈ (0, 1)` has no root. -/
theorem commonLimitCurve_no_root_of_zero_rho_counterexample :
    (0 : ℝ) < 3 / 4 ∧ (0 : ℝ) < 1 / 4 ∧ (3 / 4 : ℝ) + 1 / 4 = 1 ∧
      (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 ∧
      defaultThreshold 0 0 (1 / 2) = 0 ∧ (∀ x : ℝ, condLossCurve 0 0 x = 1 / 2) ∧
      (∀ x : ℝ, 1 / 8 < commonLimitCurve (3 / 4) (1 / 4)
        (defaultThreshold (1 / 2) 0 (1 / 2)) (defaultThreshold 0 0 (1 / 2)) (1 / 2) 0 x) ∧
      (1 / 16 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ¬ ∃ x : ℝ, commonLimitCurve (3 / 4) (1 / 4)
        (defaultThreshold (1 / 2) 0 (1 / 2)) (defaultThreshold 0 0 (1 / 2)) (1 / 2) 0 x =
          1 / 16 := by
  have hdt0 : defaultThreshold 0 0 (1 / 2) = 0 := by
    rw [defaultThreshold_apply]; norm_num
    rw [show skewNormalMeasure 0 1 (0 : ℝ) = gaussianReal 0 1 by
      simpa using skewNormalMeasure_zero_shape one_pos 0]
    exact Measure.quantile_eq_of_cdf_eq (gaussianReal 0 1)
      ((strictMono_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)).strictMonoOn _)
      (cdf_gaussianReal_self 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)) (by constructor <;> norm_num)
  have hclc0 (x : ℝ) : condLossCurve 0 0 x = 1 / 2 := by rw [condLossCurve_apply]; norm_num
  have hgt (x : ℝ) : 1 / 8 < commonLimitCurve (3 / 4) (1 / 4)
      (defaultThreshold (1 / 2) 0 (1 / 2)) (defaultThreshold 0 0 (1 / 2)) (1 / 2) 0 x := by
    rw [commonLimitCurve_def]; dsimp only; rw [hdt0, hclc0 x, condLossCurve_apply]
    linarith [cdf_gaussianReal_pos 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
      ((defaultThreshold (1 / 2) 0 (1 / 2) - 1 / 2 * x) / √(1 - (1 / 2) ^ 2))]
  refine ⟨by norm_num, by norm_num, by norm_num, by constructor <;> norm_num,
    by constructor <;> norm_num, by constructor <;> norm_num, by constructor <;> norm_num,
    hdt0, hclc0, hgt, by constructor <;> norm_num, fun ⟨x, hx⟩ ↦ by linarith [hgt x]⟩

/-! ### Value-at-Risk Linearity, Special Cases, and Comparative Statics -/

/-- Value-at-Risk linearity in segment weights `ω_b, ω_g` for `mixedLimitLoss` under common
skewness parameter `δ ∈ (-1, 1)` and `β ∈ (0, 1)`. -/
theorem rvValueAtRisk_mixedLimitLoss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω_b ω_g ρ_b ρ_g δ : ℝ} (hωb : 0 ≤ ω_b) (hωg : 0 ≤ ω_g) (hρb : 0 ≤ ρ_b) (hρg : 0 ≤ ρ_g)
    (hδ : δ ∈ Set.Ioo (-1 : ℝ) 1) (K_b K_g : ℝ) {X₁ X₂ : Ω → ℝ}
    (hX₁ : HasLaw X₁ (gaussianReal 0 1) P) (hX₂ : HasLaw X₂ (foldedNormalMeasure 0 1) P)
    (hindep : X₁ ⟂ᵢ[P] X₂) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    rvValueAtRisk P β (mixedLimitLoss ω_b ω_g K_b K_g ρ_b ρ_g δ δ X₁ X₂) =
      ω_b * condLossCurve K_b ρ_b (rvValueAtRisk P (1 - β) (systematicFactor δ X₁ X₂)) +
        ω_g * condLossCurve K_g ρ_g (rvValueAtRisk P (1 - β) (systematicFactor δ X₁ X₂)) := by
  rw [funext (mixedLimitLoss_same_skew ω_b ω_g K_b K_g ρ_b ρ_g δ X₁ X₂),
    rvValueAtRisk_commonLimitCurve hωb hωg hρb hρg K_b K_g
      (hasLaw_systematicFactor hδ hX₁ hX₂ hindep) hβ, commonLimitCurve_def]

/-- At `δ = 0`, `factorSkewShape 0` vanishes. -/
theorem factorSkewShape_zero : factorSkewShape 0 = 0 := by
  simp

/-- At `δ = 0`, the systematic factor law `skewNormalMeasure 0 1 (factorSkewShape 0)` reduces to
the standard normal law `gaussianReal 0 1`. -/
theorem skewNormalMeasure_factorSkewShape_zero :
    skewNormalMeasure 0 1 (factorSkewShape 0) = gaussianReal 0 1 := by
  rw [factorSkewShape_zero]; simpa using skewNormalMeasure_zero_shape one_pos 0

/-- At `δ = 0`, `systematicFactor 0 X₁ X₂` reduces to the Gaussian factor `X₁`. -/
@[simp]
theorem systematicFactor_zero {Ω : Type*} (X₁ X₂ : Ω → ℝ) :
    systematicFactor 0 X₁ X₂ = X₁ := by
  ext ω; simp

/-- For a homogeneous portfolio (`K_b = K_g = K`, `ρ_b = ρ_g = ρ`, `ω_b + ω_g = 1`),
`commonLimitCurve` reduces to the single-segment loss curve `condLossCurve K ρ`. -/
theorem commonLimitCurve_homog {ω_b ω_g : ℝ} (hω : ω_b + ω_g = 1) (K ρ x : ℝ) :
    commonLimitCurve ω_b ω_g K K ρ ρ x = condLossCurve K ρ x := by
  rw [commonLimitCurve_def]; linear_combination condLossCurve K ρ x * hω

/-- For a homogeneous portfolio (`ω_b + ω_g = 1`, `ρ ∈ (0, 1)`), the inverse loss curve
`commonLimitInv ω_b ω_g K K ρ ρ` agrees on `(0, 1)` with the closed-form `homogLimitInv K ρ`. -/
theorem commonLimitInv_homog {ω_b ω_g ρ : ℝ} (hω : ω_b + ω_g = 1)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (K : ℝ) {ℓ : ℝ} (hℓ : ℓ ∈ Set.Ioo (0 : ℝ) 1) :
    commonLimitInv ω_b ω_g K K ρ ρ ℓ = homogLimitInv K ρ ℓ := by
  have hcurve_eq : commonLimitCurve ω_b ω_g K K ρ ρ = commonLimitCurve 1 0 K K ρ ρ := by
    ext x; rw [commonLimitCurve_homog hω, commonLimitCurve_homog (add_zero 1)]
  have hsq : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hρ.1, hρ.2])
  have hval : commonLimitCurve 1 0 K K ρ ρ (homogLimitInv K ρ ℓ) = ℓ := by
    rw [commonLimitCurve_homog (add_zero 1), condLossCurve_def]; dsimp only
    rw [show condDefaultThreshold K ρ (homogLimitInv K ρ ℓ) = (gaussianReal 0 1).quantile ℓ by
      rw [condDefaultThreshold_apply, homogLimitInv_apply]; field_simp [hρ.1.ne', hsq.ne']; ring]
    exact Measure.cdf_quantile (gaussianReal 0 1) (continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) y).continuousAt) hℓ.1 hℓ.2
  rw [commonLimitInv_apply, hcurve_eq, ← commonLimitInv_apply]
  conv_lhs => rw [← hval]
  exact commonLimitInv_commonLimitCurve zero_le_one le_rfl (add_zero 1)
    ⟨hρ.1.le, hρ.2⟩ ⟨hρ.1.le, hρ.2⟩ (Or.inr hρ.1) (Or.inl rfl) K K (homogLimitInv K ρ ℓ)

/-- Closed-form Value-at-Risk of a homogeneous skew-Vasicek portfolio (`K_b = K_g = K`,
`ρ_b = ρ_g = ρ ∈ (0, 1)`, `ω_b + ω_g = 1`) at confidence level `β ∈ (0, 1)`. -/
theorem rvValueAtRisk_commonLimitCurve_homog {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω_b ω_g ρ δ : ℝ} (hω : ω_b + ω_g = 1) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (K : ℝ)
    {X : Ω → ℝ} (hX : HasLaw X (skewNormalMeasure 0 1 (factorSkewShape δ)) P)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    rvValueAtRisk P β (fun ω ↦ commonLimitCurve ω_b ω_g K K ρ ρ (X ω)) =
      cdf (gaussianReal 0 1) ((K - ρ * rvValueAtRisk P (1 - β) X) / √(1 - ρ ^ 2)) := by
  have hfun : (fun ω ↦ commonLimitCurve ω_b ω_g K K ρ ρ (X ω)) =
      fun ω ↦ commonLimitCurve 1 0 K K ρ ρ (X ω) := by
    ext ω; rw [commonLimitCurve_homog hω, commonLimitCurve_homog (add_zero 1)]
  rw [hfun, rvValueAtRisk_commonLimitCurve zero_le_one le_rfl hρ.1.le hρ.1.le K K hX hβ,
    commonLimitCurve_homog (add_zero 1), condLossCurve_apply]

/-- For a homogeneous portfolio (`ω_b + ω_g = 1`, `ρ ∈ (0, 1)`), the semi-analytical density
`mixedLimitDensity ω_b ω_g K K ρ ρ δ` reduces to `homogLimitDensity K ρ (factorSkewShape δ)`. -/
theorem mixedLimitDensity_homog {ω_b ω_g ρ : ℝ} (hω : ω_b + ω_g = 1)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (K δ ℓ : ℝ) :
    mixedLimitDensity ω_b ω_g K K ρ ρ δ ℓ = homogLimitDensity K ρ (factorSkewShape δ) ℓ := by
  by_cases hℓ : ℓ ∈ Set.Ioo (0 : ℝ) 1
  · set x := homogLimitInv K ρ ℓ; set q := (gaussianReal 0 1).quantile ℓ
    have hsq : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hρ.1, hρ.2])
    have hthresh : (K - ρ * x) / √(1 - ρ ^ 2) = q := by
      simp only [x, q, homogLimitInv_apply]; field_simp [hρ.1.ne', hsq.ne']; ring
    have hdenom : (ω_b * ρ / √(1 - ρ ^ 2)) * gaussianPDFReal 0 1 q + (ω_g * ρ / √(1 - ρ ^ 2)) *
        gaussianPDFReal 0 1 q = (ρ / √(1 - ρ ^ 2)) * gaussianPDFReal 0 1 q := by
      linear_combination (ρ / √(1 - ρ ^ 2)) * gaussianPDFReal 0 1 q * hω
    have hc : (√(2 * Real.pi))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [mixedLimitDensity_of_mem_Ioo _ _ _ _ _ _ _ hℓ,
      homogLimitDensity_of_mem_Ioo _ _ _ hℓ, factorSkewShape_apply]
    dsimp only; rw [commonLimitInv_homog hω hρ K hℓ, hthresh, hdenom,
      gaussianPDFReal_zero_one x, gaussianPDFReal_zero_one q,
      show -(1 / 2 : ℝ) * (x ^ 2 - q ^ 2) = -(x ^ 2 / 2) - -(q ^ 2 / 2) by ring, Real.exp_sub]
    field_simp [hρ.1.ne', hsq.ne', hc, (Real.exp_pos (-(q ^ 2 / 2))).ne']
  · rw [mixedLimitDensity_of_not_mem_Ioo _ _ _ _ _ _ _ hℓ,
      homogLimitDensity_of_not_mem_Ioo _ _ _ hℓ]

/-- For a homogeneous skew-Vasicek portfolio (`K_b = K_g = K`, `ρ_b = ρ_g = ρ ∈ (0, 1)`,
`0 ≤ ω_b`, `0 ≤ ω_g`, `ω_b + ω_g = 1`, `δ ∈ (-1, 1)`), the Lebesgue PDF of `mixedLimitLoss`
equals `homogLimitDensity K ρ (factorSkewShape δ)` almost everywhere. -/
theorem pdf_mixedLimitLoss_homog_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω_b ω_g ρ δ : ℝ} (hωb : 0 ≤ ω_b) (hωg : 0 ≤ ω_g) (hω : ω_b + ω_g = 1)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (-1 : ℝ) 1) (K : ℝ) {X₁ X₂ : Ω → ℝ}
    (hX₁ : HasLaw X₁ (gaussianReal 0 1) P) (hX₂ : HasLaw X₂ (foldedNormalMeasure 0 1) P)
    (hindep : X₁ ⟂ᵢ[P] X₂) :
    pdf (mixedLimitLoss ω_b ω_g K K ρ ρ δ δ X₁ X₂) P volume =ᵐ[volume]
      fun ℓ ↦ ENNReal.ofReal (homogLimitDensity K ρ (factorSkewShape δ) ℓ) := by
  have hpdf := pdf_mixedLimitLoss_ae_eq hωb hωg hω ⟨hρ.1.le, hρ.2⟩ ⟨hρ.1.le, hρ.2⟩
    (Or.inr hρ.1) (Or.inr hρ.1) hδ K K hX₁ hX₂ hindep
  filter_upwards [hpdf] with ℓ hℓ
  rw [hℓ, mixedLimitDensity_homog hω hρ K δ ℓ]

/-- Classical Gaussian Vasicek reduction: for a homogeneous portfolio (`ω_b + ω_g = 1`,
`ρ ∈ (0, 1)`) driven by a standard normal factor `X ~ N(0, 1)`, the level-`β` Value-at-Risk
reduces to `Φ((K - ρ * Φ⁻¹(1 - β)) / √(1 - ρ²))`. -/
theorem rvValueAtRisk_homog_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω_b ω_g ρ : ℝ} (hω : ω_b + ω_g = 1) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (K : ℝ)
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    rvValueAtRisk P β (fun ω ↦ commonLimitCurve ω_b ω_g K K ρ ρ (X ω)) =
      cdf (gaussianReal 0 1)
        ((K - ρ * (gaussianReal 0 1).quantile (1 - β)) / √(1 - ρ ^ 2)) := by
  have hX' : HasLaw X (skewNormalMeasure 0 1 (factorSkewShape 0)) P := by
    rwa [skewNormalMeasure_factorSkewShape_zero]
  rw [rvValueAtRisk_commonLimitCurve_homog hω hρ K hX' hβ,
    rvValueAtRisk_apply, hX.map_eq, valueAtRisk_apply]

/-- At zero skewness (`α = 0`), the homogeneous skew-Vasicek density `homogLimitDensity K ρ 0`
reduces on `(0, 1)` to the classical Gaussian Vasicek limiting loss density. -/
theorem homogLimitDensity_zero (K ρ : ℝ) {ℓ : ℝ} (hℓ : ℓ ∈ Set.Ioo (0 : ℝ) 1) :
    homogLimitDensity K ρ 0 ℓ =
      (√(1 - ρ ^ 2) / ρ) *
        Real.exp (-(1 / 2) *
          ((homogLimitInv K ρ ℓ) ^ 2 - ((gaussianReal 0 1).quantile ℓ) ^ 2)) := by
  rw [homogLimitDensity_of_mem_Ioo K ρ 0 hℓ, zero_mul,
    cdf_gaussianReal_self 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
  ring

private lemma condLossCurve_strictMono_threshold {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (x : ℝ) :
    StrictMono (fun K ↦ condLossCurve K ρ x) := by
  have hsq : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hρ.1, hρ.2])
  intro K₁ K₂ hK; simp only [condLossCurve_apply]
  exact strictMono_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    (div_lt_div_of_pos_right (by linarith) hsq)

/-- When `0 < ω_g` and `ρ_g ∈ [0, 1)`, the limiting mixed portfolio Value-at-Risk at confidence
level `β ∈ (0, 1)` is strictly increasing in the green default probability `p_g ∈ (0, 1)`. -/
theorem strictMonoOn_valueAtRisk_greenDefaultProb {ω_b ω_g ρ_b ρ_g : ℝ}
    (hωb : 0 ≤ ω_b) (hωg : 0 < ω_g) (hρb : 0 ≤ ρ_b) (hρg : ρ_g ∈ Set.Ico (0 : ℝ) 1)
    (K_b δ : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    let ν := skewNormalMeasure 0 1 (factorSkewShape δ)
    StrictMonoOn (fun p_g ↦ valueAtRisk
      (ν.map (commonLimitCurve ω_b ω_g K_b (defaultThreshold ρ_g δ p_g) ρ_b ρ_g)) β)
      (Set.Ioo 0 1) := by
  intro ν p₁ hp₁ p₂ hp₂ hp; dsimp only
  rw [valueAtRisk_map_commonLimitCurve hωb hωg.le hρb hρg.1 K_b _ _ hβ,
    valueAtRisk_map_commonLimitCurve hωb hωg.le hρb hρg.1 K_b _ _ hβ,
    commonLimitCurve_def, commonLimitCurve_def]
  have hdt : defaultThreshold ρ_g δ p₁ < defaultThreshold ρ_g δ p₂ := by
    rw [defaultThreshold_def]
    exact strictMonoOn_quantile_skewNormalMeasure one_pos 0 _ hp₁ hp₂ hp
  exact add_lt_add_right
    (mul_lt_mul_of_pos_left (condLossCurve_strictMono_threshold hρg _ hdt) hωg) _

/-- As a function of the green exposure share `ω_g ∈ [0, 1]` (with `ω_b = 1 - ω_g`), the
limiting mixed portfolio Value-at-Risk is nonincreasing whenever the green conditional loss does
not exceed the brown conditional loss at `VaR_{1 - β}(X)`. -/
theorem antitoneOn_valueAtRisk_greenWeight {ρ_b ρ_g K_b K_g δ : ℝ}
    (hρb : 0 ≤ ρ_b) (hρg : 0 ≤ ρ_g) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hle : condLossCurve K_g ρ_g
        (valueAtRisk (skewNormalMeasure 0 1 (factorSkewShape δ)) (1 - β)) ≤
      condLossCurve K_b ρ_b
        (valueAtRisk (skewNormalMeasure 0 1 (factorSkewShape δ)) (1 - β))) :
    let ν := skewNormalMeasure 0 1 (factorSkewShape δ)
    AntitoneOn (fun ω_g ↦
      valueAtRisk (ν.map (commonLimitCurve (1 - ω_g) ω_g K_b K_g ρ_b ρ_g)) β) (Set.Icc 0 1) := by
  intro ν w₁ hw₁ w₂ hw₂ hw; dsimp only
  rw [valueAtRisk_map_commonLimitCurve (sub_nonneg.mpr hw₂.2) hw₂.1 hρb hρg K_b K_g _ hβ,
    valueAtRisk_map_commonLimitCurve (sub_nonneg.mpr hw₁.2) hw₁.1 hρb hρg K_b K_g _ hβ,
    commonLimitCurve_def, commonLimitCurve_def]
  nlinarith

/-- Under equal asset correlation `ρ ∈ [0, 1)` and lower green default probability
`p_g < p_b` (`p_g, p_b ∈ (0, 1)`), the limiting mixed portfolio Value-at-Risk is strictly
decreasing in the green exposure share `ω_g ∈ [0, 1]` (with `ω_b = 1 - ω_g`). -/
theorem strictAntiOn_valueAtRisk_greenWeight_scenario3 {ρ p_b p_g δ : ℝ}
    (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (hp_b : p_b ∈ Set.Ioo (0 : ℝ) 1)
    (hp_g : p_g ∈ Set.Ioo (0 : ℝ) 1) (hpg_lt : p_g < p_b)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    let ν := skewNormalMeasure 0 1 (factorSkewShape δ)
    StrictAntiOn (fun ω_g ↦ valueAtRisk
      (ν.map (commonLimitCurve (1 - ω_g) ω_g (defaultThreshold ρ δ p_b)
        (defaultThreshold ρ δ p_g) ρ ρ)) β) (Set.Icc 0 1) := by
  intro ν w₁ hw₁ w₂ hw₂ hw; dsimp only
  rw [valueAtRisk_map_commonLimitCurve (sub_nonneg.mpr hw₂.2) hw₂.1 hρ.1 hρ.1 _ _ _ hβ,
    valueAtRisk_map_commonLimitCurve (sub_nonneg.mpr hw₁.2) hw₁.1 hρ.1 hρ.1 _ _ _ hβ,
    commonLimitCurve_def, commonLimitCurve_def]
  have hdt : defaultThreshold ρ δ p_g < defaultThreshold ρ δ p_b := by
    rw [defaultThreshold_def]
    exact strictMonoOn_quantile_skewNormalMeasure one_pos 0 _ hp_g hp_b hpg_lt
  have hlt := condLossCurve_strictMono_threshold hρ (valueAtRisk ν (1 - β)) hdt
  nlinarith

private lemma hasDerivAt_condDefaultThreshold_rho (K x : ℝ) {r : ℝ} (hr : 0 < 1 - r ^ 2) :
    HasDerivAt (fun ρ ↦ (K - ρ * x) / √(1 - ρ ^ 2))
      ((r * K - x) / ((1 - r ^ 2) * √(1 - r ^ 2))) r := by
  have hsq : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr hr
  have hnum : HasDerivAt (fun ρ ↦ K - ρ * x) (-x) r :=
    ((hasDerivAt_const r K).fun_sub ((hasDerivAt_id r).mul_const x)).congr_deriv (by ring)
  have hsub : HasDerivAt (fun ρ ↦ 1 - ρ ^ 2) (-2 * r) r :=
    ((hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_pow 2 r)).congr_deriv (by ring)
  have hden : HasDerivAt (fun ρ ↦ √(1 - ρ ^ 2)) (-r / √(1 - r ^ 2)) r := by
    have hpow := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hr.ne')).comp r hsub
    refine (hpow.congr_of_eventuallyEq (Eventually.of_forall fun ρ ↦
      Real.sqrt_eq_rpow (1 - ρ ^ 2))).congr_deriv ?_
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
    ring
  refine (hnum.div hden hsq.ne').congr_deriv ?_
  have hmul : √(1 - r ^ 2) * √(1 - r ^ 2) = 1 - r ^ 2 := Real.mul_self_sqrt hr.le
  rw [Real.sq_sqrt hr.le]
  field_simp [hr.ne', hsq.ne']
  linear_combination -x * hmul

/-- Under equal default probability, zero skewness (`δ = 0`), lower green factor loading
`0 ≤ ρ_g < ρ_b < 1`, and a confidence level `β ∈ (0, 1)` in the tail regime
`Φ⁻¹(1 - β) < ρ_g * Φ⁻¹(p)` and `Φ⁻¹(1 - β) < ρ_b * Φ⁻¹(p)`, the limiting Gaussian portfolio
Value-at-Risk is strictly decreasing in the green exposure share `ω_g ∈ [0, 1]`
(with `ω_b = 1 - ω_g`). -/
theorem strictAntiOn_valueAtRisk_greenWeight_scenario1_gaussian {ρ_b ρ_g p : ℝ}
    (hρg0 : 0 ≤ ρ_g) (hρ_lt : ρ_g < ρ_b) (hρb1 : ρ_b < 1) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hxg : (gaussianReal 0 1).quantile (1 - β) < ρ_g * (gaussianReal 0 1).quantile p)
    (hxb : (gaussianReal 0 1).quantile (1 - β) < ρ_b * (gaussianReal 0 1).quantile p) :
    StrictAntiOn (fun ω_g ↦ valueAtRisk
      ((gaussianReal 0 1).map (commonLimitCurve (1 - ω_g) ω_g
        (defaultThreshold ρ_b 0 p) (defaultThreshold ρ_g 0 p) ρ_b ρ_g)) β) (Set.Icc 0 1) := by
  set K := (gaussianReal 0 1).quantile p
  set x := (gaussianReal 0 1).quantile (1 - β)
  have hgauss : gaussianReal 0 1 = skewNormalMeasure 0 1 0 := by
    simpa using (skewNormalMeasure_zero_shape one_pos 0).symm
  have hdt (ρ : ℝ) : defaultThreshold ρ 0 p = K := by
    rw [defaultThreshold_apply]; simp [K, ← hgauss]
  set g : ℝ → ℝ := fun ρ ↦ (K - ρ * x) / √(1 - ρ ^ 2)
  have h1sq {r : ℝ} (hr : r ∈ Set.Icc ρ_g ρ_b) : 0 < 1 - r ^ 2 := by
    have hr0 : 0 ≤ r := hρg0.trans hr.1
    have hr1 : r < 1 := hr.2.trans_lt hρb1
    nlinarith
  have hg_cont : ContinuousOn g (Set.Icc ρ_g ρ_b) := fun r hr ↦
    (hasDerivAt_condDefaultThreshold_rho K x (h1sq hr)).continuousAt.continuousWithinAt
  have hg_pos : ∀ r ∈ interior (Set.Icc ρ_g ρ_b), 0 < deriv g r := by
    intro r hr
    rw [interior_Icc] at hr
    have h1 : 0 < 1 - r ^ 2 := h1sq ⟨hr.1.le, hr.2.le⟩
    rw [(hasDerivAt_condDefaultThreshold_rho K x h1).deriv]
    have hnum : 0 < r * K - x := by
      rcases le_total K 0 with hK | hK <;> nlinarith [hr.1, hr.2, hxg, hxb]
    exact div_pos hnum (mul_pos h1 (Real.sqrt_pos.mpr h1))
  have hg_lt : g ρ_g < g ρ_b :=
    strictMonoOn_of_deriv_pos (convex_Icc ρ_g ρ_b) hg_cont hg_pos
      (Set.left_mem_Icc.mpr hρ_lt.le) (Set.right_mem_Icc.mpr hρ_lt.le) hρ_lt
  have hclc_lt : condLossCurve K ρ_g x < condLossCurve K ρ_b x := by
    simp only [condLossCurve_apply]
    exact strictMono_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) hg_lt
  intro w₁ hw₁ w₂ hw₂ hw; dsimp only
  rw [hdt ρ_b, hdt ρ_g, hgauss,
    valueAtRisk_map_commonLimitCurve (sub_nonneg.mpr hw₂.2) hw₂.1 (hρg0.trans hρ_lt.le) hρg0
      K K 0 hβ,
    valueAtRisk_map_commonLimitCurve (sub_nonneg.mpr hw₁.2) hw₁.1 (hρg0.trans hρ_lt.le) hρg0
      K K 0 hβ,
    ← hgauss, valueAtRisk_apply, commonLimitCurve_def, commonLimitCurve_def]
  change (1 - w₂) * condLossCurve K ρ_b x + w₂ * condLossCurve K ρ_g x <
    (1 - w₁) * condLossCurve K ρ_b x + w₁ * condLossCurve K ρ_g x
  nlinarith

end Papers.arxiv_2506_12510
