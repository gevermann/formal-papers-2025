module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Andric, "An Exact Quantile-Energy
   Equality for Terminal Halfspaces in Linear-Gaussian Control with a Discrete-Time Companion,
   KL/Schrodinger Links, and High-Precision Validation", arXiv:2510.17945 (v1),
   https://arxiv.org/abs/2510.17945v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17945.ContinuousControl
import PaperLib.Probability.Gaussian.Isoperimetry.ShiftInequality
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Halfspace Extremality and General-Event Control-Energy Lower Bounds

This module formalizes Lemma 1 and the Section 5 Gaussian chance
constraint lower bound of `arXiv:2510.17945v1` under standard Lean axioms:
1. Standard normal probability density function (`stdNormalPdf`), closed form, positivity,
   evenness, continuity, and derivative relation $\Phi'(x) = \phi(x)$ (`hasDerivAt_stdNormalCdf`),
   together with 1D Gaussian likelihood-ratio monotonicity under mean shifts.
2. 1D Borell–Sudakov–Tsirelson / Neyman–Pearson halfspace extremality (`halfspaceThreshold`,
   `gaussianReal_shift_prob_le_halfspace`, `gaussianReal_shift_prob_le_stdNormalCdf`,
   `gaussianReal_shift_prob_le_stdNormalCdf_abs`,
   `abs_stdNormalQuantile_sub_le_of_gaussianReal_shift`,
   `gaussianReal_shift_prob_lt_halfspace_of_diff_pos`, `gaussianReal_shift_prob_eq_halfspace_iff`,
   `lt_shift_of_gaussianReal_shift_prob_ge_of_diff_pos`).
3. Full multivariate Borell–Sudakov–Tsirelson / Li–Kuelbs halfspace extremality for arbitrary
   measurable sets $A \subseteq \mathbb{R}^n$ under nondegenerate Gaussian laws
   $\mathcal{N}(m_0, V_T)$ (`multivariateGaussian_add_mean_real_le_stdNormalCdf`,
   `stdNormalCdf_le_multivariateGaussian_add_mean_real`,
   `multivariateGaussian_add_mean_real_eq_stdNormalCdf_iff`,
   `multivariateGaussian_add_mean_real_lt_stdNormalCdf_of_not_ae_halfspace`, isotropic
   specialization, and control-energy lower bounds
   `minControlEnergyFormula_le_controlEnergy_of_measurableSet` and
   `minControlEnergyFormula_lt_controlEnergy_of_not_ae_halfspace`).
4. Multivariate directional projection events (`terminalProjectionEvent`) and projection-event
   energy lower bounds (`minControlEnergyFormula_le_controlEnergy_of_generalProjectionEvent`,
   `minControlEnergyFormula_lt_controlEnergy_of_nonHalfspaceProjectionEvent`).

## Main declarations

* `Papers.arxiv_2510_17945.stdNormalPdf`, `Papers.arxiv_2510_17945.hasDerivAt_stdNormalCdf`
* `Papers.arxiv_2510_17945.halfspaceThreshold`
* `Papers.arxiv_2510_17945.gaussianReal_shift_prob_le_halfspace`
* `Papers.arxiv_2510_17945.gaussianReal_shift_prob_le_stdNormalCdf`
* `Papers.arxiv_2510_17945.gaussianReal_shift_prob_eq_halfspace_iff`
* `Papers.arxiv_2510_17945.multivariateGaussian_add_mean_real_le_stdNormalCdf`
* `Papers.arxiv_2510_17945.stdNormalCdf_le_multivariateGaussian_add_mean_real`
* `Papers.arxiv_2510_17945.multivariateGaussian_add_mean_real_eq_stdNormalCdf_iff`
* `Papers.arxiv_2510_17945.multivariateGaussian_add_mean_real_lt_stdNormalCdf_of_not_ae_halfspace`
* `Papers.arxiv_2510_17945.multivariateGaussian_isotropic_add_mean_real_eq_stdNormalCdf_iff`
* `Papers.arxiv_2510_17945.minControlEnergyFormula_le_controlEnergy_of_measurableSet`
* `Papers.arxiv_2510_17945.minControlEnergyFormula_lt_controlEnergy_of_not_ae_halfspace`
* `Papers.arxiv_2510_17945.terminalProjectionEvent`
* `Papers.arxiv_2510_17945.minControlEnergyFormula_le_controlEnergy_of_generalProjectionEvent`
* `Papers.arxiv_2510_17945`
  `.minControlEnergyFormula_lt_controlEnergy_of_nonHalfspaceProjectionEvent`

## Source correspondence

* Section 3, Lemma 1 & Section 5 ("Gaussian chance constraints"):
  `multivariateGaussian_add_mean_real_le_stdNormalCdf`,
  `stdNormalCdf_le_multivariateGaussian_add_mean_real`,
  `multivariateGaussian_add_mean_real_eq_stdNormalCdf_iff`,
  `multivariateGaussian_add_mean_real_lt_stdNormalCdf_of_not_ae_halfspace`,
  `multivariateGaussian_isotropic_add_mean_real_le_stdNormalCdf`,
  `multivariateGaussian_isotropic_add_mean_real_eq_stdNormalCdf_iff`,
  `minControlEnergyFormula_le_controlEnergy_of_measurableSet_singular`,
  `minControlEnergyFormula_le_controlEnergy_of_measurableSet`,
  `minControlEnergyFormula_lt_controlEnergy_of_not_ae_halfspace_singular`,
  `minControlEnergyFormula_lt_controlEnergy_of_not_ae_halfspace`,
  `gaussianReal_shift_prob_le_halfspace`, `gaussianReal_shift_prob_le_stdNormalCdf`,
  `terminalProjectionEvent`,
  `minControlEnergyFormula_le_controlEnergy_of_generalProjectionEvent`,
  `minControlEnergyFormula_lt_controlEnergy_of_nonHalfspaceProjectionEvent`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real Matrix TauCeti.Real
open scoped Topology NNReal RealInnerProductSpace MatrixOrder Pointwise

namespace Papers.arxiv_2510_17945

/-! ## Section 1: Standard Normal Density and Likelihood-Ratio Monotonicity -/

/-- The standard normal probability density function $\phi(x) = (2\pi)^{-1/2} e^{-x^2 / 2}$. -/
@[expose] def stdNormalPdf (x : ℝ) : ℝ := ProbabilityTheory.gaussianPDFReal 0 1 x

/-- Unfolding lemma for `stdNormalPdf`. -/
theorem stdNormalPdf_def (x : ℝ) :
    stdNormalPdf x = ProbabilityTheory.gaussianPDFReal 0 1 x := rfl

/-- Closed-form expression for the standard normal density $\phi(x)$. -/
theorem stdNormalPdf_eq (x : ℝ) :
    stdNormalPdf x = (√(2 * π))⁻¹ * rexp (-(x ^ 2 / 2)) :=
  TauCeti.Probability.gaussianPDFReal_zero_one x

/-- The standard normal density is strictly positive everywhere on $\mathbb{R}$. -/
theorem stdNormalPdf_pos (x : ℝ) : 0 < stdNormalPdf x :=
  ProbabilityTheory.gaussianPDFReal_pos 0 1 x one_ne_zero

/-- The standard normal density is nonnegative everywhere on $\mathbb{R}$. -/
theorem stdNormalPdf_nonneg (x : ℝ) : 0 ≤ stdNormalPdf x :=
  ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x

/-- Evenness of the standard normal density: $\phi(-x) = \phi(x)$. -/
@[simp, grind =] theorem stdNormalPdf_neg (x : ℝ) : stdNormalPdf (-x) = stdNormalPdf x :=
  TauCeti.Probability.gaussianPDFReal_zero_neg 1 x

/-- The standard normal density is continuous on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_stdNormalPdf : Continuous stdNormalPdf := by
  have h : stdNormalPdf = fun x ↦ (√(2 * π))⁻¹ * rexp (-(x ^ 2 / 2)) := funext stdNormalPdf_eq
  rw [h]; fun_prop

/-- The derivative of the standard normal CDF $\Phi$ at $x$ is the standard normal PDF $\phi(x)$. -/
theorem hasDerivAt_stdNormalCdf (x : ℝ) : HasDerivAt stdNormalCdf (stdNormalPdf x) x :=
  TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x

/-- The derivative of the standard normal density $\phi$ at $x$ is $-x \phi(x)$. -/
theorem hasDerivAt_stdNormalPdf (x : ℝ) : HasDerivAt stdNormalPdf (-x * stdNormalPdf x) x := by
  have h := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x
  simp only [sub_zero, NNReal.coe_one, div_one] at h
  exact h

/-- Standardization of a general 1D Gaussian density `gaussianPDFReal m₀ v` in terms of
  `stdNormalPdf`. -/
theorem gaussianPDFReal_eq_stdNormalPdf (m₀ : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal m₀ v x = stdNormalPdf ((x - m₀) / √(v : ℝ)) / √(v : ℝ) :=
  TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one m₀ v x

/-- **Pointwise Gaussian likelihood-ratio identity under a mean shift**:
  for $v \ne 0$, shifting the mean of a 1D Gaussian density from $m_0$ to $m_0 + \delta$ multiplies
  the density at $x$ by $\exp((\delta (x - m_0) - \delta^2 / 2) / v)$. -/
theorem gaussianPDFReal_add_mean_eq_exp_mul (m₀ δ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal (m₀ + δ) v x =
      rexp ((δ * (x - m₀) - δ ^ 2 / 2) / (v : ℝ)) * gaussianPDFReal m₀ v x := by
  have hv_ne : (v : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)).ne'
  rw [gaussianPDFReal, gaussianPDFReal, ← mul_left_comm, ← Real.exp_add]
  congr 2; field_simp [hv_ne]; ring

/-- For a nonnegative mean shift $\delta \ge 0$ and any point $x \le a$, the shifted Gaussian
  density is bounded above by the threshold likelihood-ratio multiple of the baseline density. -/
theorem gaussianPDFReal_add_mean_le_of_le (m₀ : ℝ) {δ a x : ℝ} (v : ℝ≥0)
    (hδ : 0 ≤ δ) (hx : x ≤ a) :
    gaussianPDFReal (m₀ + δ) v x ≤
      rexp ((δ * (a - m₀) - δ ^ 2 / 2) / (v : ℝ)) * gaussianPDFReal m₀ v x := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianPDFReal_zero_var]
  · rw [gaussianPDFReal_add_mean_eq_exp_mul m₀ δ hv x]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (gaussianPDFReal_nonneg m₀ v x)
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hx m₀) hδ) _)
      (NNReal.coe_nonneg v)

/-- For a strictly positive mean shift $\delta > 0$ and any point $x < a$, the shifted Gaussian
  density is strictly less than the threshold likelihood-ratio multiple of the baseline density. -/
theorem gaussianPDFReal_add_mean_lt_of_lt (m₀ : ℝ) {δ a x : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hδ : 0 < δ) (hx : x < a) :
    gaussianPDFReal (m₀ + δ) v x <
      rexp ((δ * (a - m₀) - δ ^ 2 / 2) / (v : ℝ)) * gaussianPDFReal m₀ v x := by
  rw [gaussianPDFReal_add_mean_eq_exp_mul m₀ δ hv x]
  refine mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr ?_) (gaussianPDFReal_pos m₀ v x hv)
  exact div_lt_div_of_pos_right
    (sub_lt_sub_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hx m₀) hδ) _)
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))

/-- For a nonnegative mean shift $\delta \ge 0$ and any point $x \ge a$, the shifted Gaussian
  density is bounded below by the threshold likelihood-ratio multiple of the baseline density. -/
theorem exp_mul_gaussianPDFReal_le_add_mean_of_le (m₀ : ℝ) {δ a x : ℝ} (v : ℝ≥0)
    (hδ : 0 ≤ δ) (hx : a ≤ x) :
    rexp ((δ * (a - m₀) - δ ^ 2 / 2) / (v : ℝ)) * gaussianPDFReal m₀ v x ≤
      gaussianPDFReal (m₀ + δ) v x := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianPDFReal_zero_var]
  · rw [gaussianPDFReal_add_mean_eq_exp_mul m₀ δ hv x]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (gaussianPDFReal_nonneg m₀ v x)
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hx m₀) hδ) _)
      (NNReal.coe_nonneg v)

/-- For a strictly positive mean shift $\delta > 0$ and any point $x > a$, the shifted Gaussian
  density is strictly greater than the threshold likelihood-ratio multiple of the baseline
  density. -/
theorem exp_mul_gaussianPDFReal_lt_add_mean_of_lt (m₀ : ℝ) {δ a x : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hδ : 0 < δ) (hx : a < x) :
    rexp ((δ * (a - m₀) - δ ^ 2 / 2) / (v : ℝ)) * gaussianPDFReal m₀ v x <
      gaussianPDFReal (m₀ + δ) v x := by
  rw [gaussianPDFReal_add_mean_eq_exp_mul m₀ δ hv x]
  refine mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr ?_) (gaussianPDFReal_pos m₀ v x hv)
  exact div_lt_div_of_pos_right
    (sub_lt_sub_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hx m₀) hδ) _)
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))

/-! ## Section 2: 1D Borell–Sudakov–Tsirelson / Neyman–Pearson Halfspace Extremality -/

/-- The real measure of a set under `gaussianReal μ v` ($v \ne 0$) equals the Lebesgue set
  integral of `gaussianPDFReal μ v`. -/
theorem measureReal_gaussianReal_eq_setIntegral (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (s : Set ℝ) :
    (gaussianReal μ v).real s = ∫ x in s, gaussianPDFReal μ v x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral μ hv s,
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ gaussianPDFReal_nonneg μ v x)]

/-- Closed-form probability of a right halfspace $[a, \infty)$ under `gaussianReal m₀ v`
  ($v \ne 0$) in terms of `stdNormalCdf`. -/
theorem measureReal_gaussianReal_Ici (m₀ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    (gaussianReal m₀ v).real (Ici a) = stdNormalCdf ((m₀ - a) / √(v : ℝ)) := by
  have : NullSingletonClass (gaussianReal m₀ v) := nullSingletonClass_gaussianReal (μ := m₀) hv
  rw [measureReal_congr Ioi_ae_eq_Ici.symm,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf m₀ hv a, ← stdNormalCdf_def]

/-- The calibrated halfspace threshold $a = m_0 - \sqrt{v} \, \Phi^{-1}(p_0)$ matching baseline
  probability $p_0$ under $\mathcal{N}(m_0, v)$. -/
@[expose] def halfspaceThreshold (m₀ : ℝ) (v : ℝ≥0) (p₀ : ℝ) : ℝ :=
  m₀ - √(v : ℝ) * stdNormalQuantile p₀

/-- Unfolding lemma for `halfspaceThreshold`. -/
theorem halfspaceThreshold_def (m₀ : ℝ) (v : ℝ≥0) (p₀ : ℝ) :
    halfspaceThreshold m₀ v p₀ = m₀ - √(v : ℝ) * stdNormalQuantile p₀ := rfl

/-- Under $\mathcal{N}(m_0, v)$ ($v \ne 0$), the right halfspace starting at
  `halfspaceThreshold m₀ v p₀` has exact probability $p_0 \in (0, 1)$. -/
@[simp, grind =] theorem measureReal_gaussianReal_Ici_halfspaceThreshold
    (m₀ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo 0 1) :
    (gaussianReal m₀ v).real (Ici (halfspaceThreshold m₀ v p₀)) = p₀ := by
  have hsqrt : √(v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))).ne'
  rw [measureReal_gaussianReal_Ici m₀ hv, halfspaceThreshold_def]
  have harg : (m₀ - (m₀ - √(v : ℝ) * stdNormalQuantile p₀)) / √(v : ℝ) = stdNormalQuantile p₀ := by
    field_simp [hsqrt]; ring
  rw [harg, stdNormalCdf_stdNormalQuantile hp₀]

/-- Under the shifted law $\mathcal{N}(m_0 + \delta, v)$ ($v \ne 0$), the right halfspace starting
  at `halfspaceThreshold m₀ v p₀` has probability $\Phi(\Phi^{-1}(p_0) + \delta / \sqrt{v})$. -/
theorem measureReal_gaussianReal_add_Ici_halfspaceThreshold
    (m₀ δ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (p₀ : ℝ) :
    (gaussianReal (m₀ + δ) v).real (Ici (halfspaceThreshold m₀ v p₀)) =
      stdNormalCdf (stdNormalQuantile p₀ + δ / √(v : ℝ)) := by
  have hsqrt : √(v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))).ne'
  rw [measureReal_gaussianReal_Ici (m₀ + δ) hv, halfspaceThreshold_def]
  congr 1; field_simp [hsqrt]; ring

private theorem measureReal_sub_measureReal_eq_sdiff_sub_sdiff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {A B : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.real A - μ.real B = μ.real (A \ B) - μ.real (B \ A) := by
  have h1 := measureReal_inter_add_sdiff (μ := μ) (s := A) (t := B) hB
  have h2 := measureReal_inter_add_sdiff (μ := μ) (s := B) (t := A) hA
  rw [Set.inter_comm B A] at h2; linarith

private theorem measureReal_sdiff_eq_of_measureReal_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {A B : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : μ.real A = μ.real B) :
    μ.real (A \ B) = μ.real (B \ A) := by
  linarith [measureReal_sub_measureReal_eq_sdiff_sub_sdiff (μ := μ) hA hB]

private theorem setIntegral_lt_setIntegral_of_lt {μ : Measure ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) {f g : ℝ → ℝ} (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ)
    (hfg : ∀ x ∈ s, f x < g x) (hμ : μ s ≠ 0) :
    ∫ x in s, f x ∂μ < ∫ x in s, g x ∂μ := by
  rw [← sub_pos, ← integral_sub hg hf, setIntegral_pos_iff_support_of_nonneg_ae]
  · rw [Set.inter_eq_self_of_subset_right (fun x hx ↦ (sub_pos.mpr (hfg x hx)).ne')]
    exact pos_iff_ne_zero.mpr hμ
  · exact (ae_restrict_iff' hs).mpr (Filter.Eventually.of_forall fun x hx ↦
      sub_nonneg.mpr (hfg x hx).le)
  · exact hg.sub hf

/-- **1D Neyman–Pearson halfspace extremality (threshold form)**. -/
theorem gaussianReal_shift_prob_le_Ici_of_measureReal_eq (m₀ : ℝ) {δ a : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hδ : 0 ≤ δ) {A : Set ℝ} (hA : MeasurableSet A)
    (hbase : (gaussianReal m₀ v).real A = (gaussianReal m₀ v).real (Ici a)) :
    (gaussianReal (m₀ + δ) v).real A ≤ (gaussianReal (m₀ + δ) v).real (Ici a) := by
  let c := rexp ((δ * (a - m₀) - δ ^ 2 / 2) / (v : ℝ))
  have hsdiff₀ : (gaussianReal m₀ v).real (A \ Ici a) = (gaussianReal m₀ v).real (Ici a \ A) :=
    measureReal_sdiff_eq_of_measureReal_eq hA measurableSet_Ici hbase
  have h1 : (gaussianReal (m₀ + δ) v).real (A \ Ici a) ≤
      c * (gaussianReal m₀ v).real (Ici a \ A) := by
    rw [← hsdiff₀, measureReal_gaussianReal_eq_setIntegral (m₀ + δ) hv,
      measureReal_gaussianReal_eq_setIntegral m₀ hv, ← integral_const_mul]
    refine setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
      ((integrable_gaussianPDFReal _ _).const_mul c).integrableOn
      (hA.diff measurableSet_Ici) fun x hx ↦
        gaussianPDFReal_add_mean_le_of_le m₀ v hδ (le_of_lt (not_le.mp hx.2))
  have h2 : c * (gaussianReal m₀ v).real (Ici a \ A) ≤
      (gaussianReal (m₀ + δ) v).real (Ici a \ A) := by
    rw [measureReal_gaussianReal_eq_setIntegral m₀ hv,
      measureReal_gaussianReal_eq_setIntegral (m₀ + δ) hv, ← integral_const_mul]
    refine setIntegral_mono_on ((integrable_gaussianPDFReal _ _).const_mul c).integrableOn
      (integrable_gaussianPDFReal _ _).integrableOn
      (measurableSet_Ici.diff hA) fun x hx ↦
        exp_mul_gaussianPDFReal_le_add_mean_of_le m₀ v hδ hx.1
  linarith [measureReal_sub_measureReal_eq_sdiff_sub_sdiff
    (μ := gaussianReal (m₀ + δ) v) hA (measurableSet_Ici (a := a))]

/-- **1D Neyman–Pearson halfspace extremality**. -/
theorem gaussianReal_shift_prob_le_halfspace (m₀ : ℝ) {δ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hδ : 0 ≤ δ) {A : Set ℝ} (hA : MeasurableSet A)
    (hp₀ : (gaussianReal m₀ v).real A ∈ Ioo 0 1) :
    (gaussianReal (m₀ + δ) v).real A ≤
      (gaussianReal (m₀ + δ) v).real
        (Ici (halfspaceThreshold m₀ v ((gaussianReal m₀ v).real A))) :=
  gaussianReal_shift_prob_le_Ici_of_measureReal_eq m₀ hv hδ hA
    (measureReal_gaussianReal_Ici_halfspaceThreshold m₀ hv hp₀).symm

/-- **1D Neyman–Pearson halfspace quantile-shift upper bound ($\delta \ge 0$)**. -/
theorem gaussianReal_shift_prob_le_stdNormalCdf (m₀ : ℝ) {δ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hδ : 0 ≤ δ) {A : Set ℝ} (hA : MeasurableSet A)
    (hp₀ : (gaussianReal m₀ v).real A ∈ Ioo 0 1) :
    (gaussianReal (m₀ + δ) v).real A ≤
      stdNormalCdf (stdNormalQuantile ((gaussianReal m₀ v).real A) + δ / √(v : ℝ)) := by
  rw [← measureReal_gaussianReal_add_Ici_halfspaceThreshold m₀ δ hv]
  exact gaussianReal_shift_prob_le_halfspace m₀ hv hδ hA hp₀

/-- **Two-sided 1D Neyman–Pearson quantile-shift upper bound ($\delta \in \mathbb{R}$)**. -/
theorem gaussianReal_shift_prob_le_stdNormalCdf_abs (m₀ δ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {A : Set ℝ} (hA : MeasurableSet A) (hp₀ : (gaussianReal m₀ v).real A ∈ Ioo 0 1) :
    (gaussianReal (m₀ + δ) v).real A ≤
      stdNormalCdf (stdNormalQuantile ((gaussianReal m₀ v).real A) + |δ| / √(v : ℝ)) := by
  rcases le_or_gt 0 δ with hδ | hδ
  · rw [abs_of_nonneg hδ]; exact gaussianReal_shift_prob_le_stdNormalCdf m₀ hv hδ hA hp₀
  · rw [abs_of_neg hδ]
    let A' : Set ℝ := (fun x : ℝ ↦ -x) ⁻¹' A
    have hA' : MeasurableSet A' := hA.preimage measurable_neg
    have hneg_prob : ∀ μ : ℝ, (gaussianReal (-μ) v).real A' = (gaussianReal μ v).real A := by
      intro μ
      rw [← gaussianReal_map_neg, map_measureReal_apply measurable_neg hA']
      congr 1; ext x; simp [A']
    have hbound := gaussianReal_shift_prob_le_stdNormalCdf (-m₀) hv
      (neg_nonneg.mpr hδ.le) hA' (by rw [hneg_prob]; exact hp₀)
    have hmean : -m₀ + -δ = -(m₀ + δ) := by ring
    rwa [hmean, hneg_prob (m₀ + δ), hneg_prob m₀] at hbound

/-- **Two-sided quantile gap bound under a 1D Gaussian mean shift**. -/
theorem abs_stdNormalQuantile_sub_le_of_gaussianReal_shift (m₀ δ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {A : Set ℝ} (hA : MeasurableSet A)
    (hp₀ : (gaussianReal m₀ v).real A ∈ Ioo 0 1)
    (hp₁ : (gaussianReal (m₀ + δ) v).real A ∈ Ioo 0 1) :
    |stdNormalQuantile ((gaussianReal (m₀ + δ) v).real A) -
      stdNormalQuantile ((gaussianReal m₀ v).real A)| ≤ |δ| / √(v : ℝ) := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h1 := gaussianReal_shift_prob_le_stdNormalCdf_abs m₀ δ hv hA hp₀
    rw [← stdNormalCdf_stdNormalQuantile hp₁, strictMono_stdNormalCdf.le_iff_le] at h1; linarith
  · have h2 := gaussianReal_shift_prob_le_stdNormalCdf_abs (m₀ + δ) (-δ) hv hA hp₁
    rw [show m₀ + δ + -δ = m₀ by ring, abs_neg, ← stdNormalCdf_stdNormalQuantile hp₀,
      strictMono_stdNormalCdf.le_iff_le] at h2
    linarith

/-- **Strict 1D Neyman–Pearson inequality (threshold form)**. -/
theorem gaussianReal_shift_prob_lt_Ici_of_measureReal_eq (m₀ : ℝ) {δ a : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hδ : 0 < δ) {A : Set ℝ} (hA : MeasurableSet A)
    (hbase : (gaussianReal m₀ v).real A = (gaussianReal m₀ v).real (Ici a))
    (hdiff : gaussianReal m₀ v (A \ Ici a) ≠ 0) :
    (gaussianReal (m₀ + δ) v).real A < (gaussianReal (m₀ + δ) v).real (Ici a) := by
  let c := rexp ((δ * (a - m₀) - δ ^ 2 / 2) / (v : ℝ))
  have hsdiff₀ : (gaussianReal m₀ v).real (A \ Ici a) = (gaussianReal m₀ v).real (Ici a \ A) :=
    measureReal_sdiff_eq_of_measureReal_eq hA measurableSet_Ici hbase
  have hvol : volume (A \ Ici a) ≠ 0 :=
    fun h0 ↦ hdiff (gaussianReal_absolutelyContinuous m₀ hv h0)
  have h1 : (gaussianReal (m₀ + δ) v).real (A \ Ici a) <
      c * (gaussianReal m₀ v).real (Ici a \ A) := by
    rw [← hsdiff₀, measureReal_gaussianReal_eq_setIntegral (m₀ + δ) hv,
      measureReal_gaussianReal_eq_setIntegral m₀ hv, ← integral_const_mul]
    exact setIntegral_lt_setIntegral_of_lt (hA.diff measurableSet_Ici)
      (integrable_gaussianPDFReal _ _).integrableOn
      ((integrable_gaussianPDFReal _ _).const_mul c).integrableOn
      (fun x hx ↦ gaussianPDFReal_add_mean_lt_of_lt m₀ hv hδ (not_le.mp hx.2)) hvol
  have h2 : c * (gaussianReal m₀ v).real (Ici a \ A) ≤
      (gaussianReal (m₀ + δ) v).real (Ici a \ A) := by
    rw [measureReal_gaussianReal_eq_setIntegral m₀ hv,
      measureReal_gaussianReal_eq_setIntegral (m₀ + δ) hv, ← integral_const_mul]
    refine setIntegral_mono_on ((integrable_gaussianPDFReal _ _).const_mul c).integrableOn
      (integrable_gaussianPDFReal _ _).integrableOn
      (measurableSet_Ici.diff hA) fun x hx ↦
        exp_mul_gaussianPDFReal_le_add_mean_of_le m₀ v hδ.le hx.1
  linarith [measureReal_sub_measureReal_eq_sdiff_sub_sdiff
    (μ := gaussianReal (m₀ + δ) v) hA (measurableSet_Ici (a := a))]

/-- **Strict 1D Neyman–Pearson halfspace extremality**. -/
theorem gaussianReal_shift_prob_lt_halfspace_of_diff_pos (m₀ : ℝ) {δ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hδ : 0 < δ) {A : Set ℝ} (hA : MeasurableSet A)
    (hp₀ : (gaussianReal m₀ v).real A ∈ Ioo 0 1)
    (hdiff : gaussianReal m₀ v
      (A \ Ici (halfspaceThreshold m₀ v ((gaussianReal m₀ v).real A))) ≠ 0) :
    (gaussianReal (m₀ + δ) v).real A <
      (gaussianReal (m₀ + δ) v).real
        (Ici (halfspaceThreshold m₀ v ((gaussianReal m₀ v).real A))) :=
  gaussianReal_shift_prob_lt_Ici_of_measureReal_eq m₀ hv hδ hA
    (measureReal_gaussianReal_Ici_halfspaceThreshold m₀ hv hp₀).symm hdiff

/-- **Strict 1D Neyman–Pearson quantile-shift upper bound**. -/
theorem gaussianReal_shift_prob_lt_stdNormalCdf_of_diff_pos (m₀ : ℝ) {δ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hδ : 0 < δ) {A : Set ℝ} (hA : MeasurableSet A)
    (hp₀ : (gaussianReal m₀ v).real A ∈ Ioo 0 1)
    (hdiff : gaussianReal m₀ v
      (A \ Ici (halfspaceThreshold m₀ v ((gaussianReal m₀ v).real A))) ≠ 0) :
    (gaussianReal (m₀ + δ) v).real A <
      stdNormalCdf (stdNormalQuantile ((gaussianReal m₀ v).real A) + δ / √(v : ℝ)) := by
  rw [← measureReal_gaussianReal_add_Ici_halfspaceThreshold m₀ δ hv]
  exact gaussianReal_shift_prob_lt_halfspace_of_diff_pos m₀ hv hδ hA hp₀ hdiff

/-- **Necessary and sufficient condition for equality in 1D halfspace extremality**. -/
theorem gaussianReal_shift_prob_eq_halfspace_iff (m₀ : ℝ) {δ a : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hδ : 0 < δ) {A : Set ℝ} (hA : MeasurableSet A)
    (hbase : (gaussianReal m₀ v).real A = (gaussianReal m₀ v).real (Ici a)) :
    (gaussianReal (m₀ + δ) v).real A = (gaussianReal (m₀ + δ) v).real (Ici a) ↔
      gaussianReal m₀ v (A \ Ici a) = 0 ∧ gaussianReal m₀ v (Ici a \ A) = 0 := by
  have hsdiff₀ : (gaussianReal m₀ v).real (A \ Ici a) = (gaussianReal m₀ v).real (Ici a \ A) :=
    measureReal_sdiff_eq_of_measureReal_eq hA measurableSet_Ici hbase
  constructor
  · intro heq
    have h1 : gaussianReal m₀ v (A \ Ici a) = 0 := by
      by_contra hne
      exact (gaussianReal_shift_prob_lt_Ici_of_measureReal_eq m₀ hv hδ hA hbase hne).ne heq
    have h2r : (gaussianReal m₀ v).real (Ici a \ A) = 0 := by
      rw [← hsdiff₀, measureReal_def, h1, ENNReal.toReal_zero]
    exact ⟨h1, (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h2r⟩
  · rintro ⟨h1, h2⟩
    have hac : gaussianReal (m₀ + δ) v ≪ gaussianReal m₀ v :=
      (gaussianReal_absolutelyContinuous (m₀ + δ) hv).trans
        (gaussianReal_absolutelyContinuous' m₀ hv)
    have h1' : (gaussianReal (m₀ + δ) v).real (A \ Ici a) = 0 := by
      simp [measureReal_def, hac h1]
    have h2' : (gaussianReal (m₀ + δ) v).real (Ici a \ A) = 0 := by
      simp [measureReal_def, hac h2]
    linarith [measureReal_sub_measureReal_eq_sdiff_sub_sdiff
      (μ := gaussianReal (m₀ + δ) v) hA (measurableSet_Ici (a := a))]

/-- **Strict mean-shift lower bound for non-halfspace events**. -/
theorem lt_shift_of_gaussianReal_shift_prob_ge_of_diff_pos (m₀ : ℝ) {δ p₀ p₁ : ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (hδ : 0 ≤ δ) {A : Set ℝ} (hA : MeasurableSet A)
    (hp₀ : p₀ ∈ Ioo 0 1) (hp₁ : p₁ ∈ Ioo 0 1) (hp₀₁ : p₀ < p₁)
    (hbase : (gaussianReal m₀ v).real A = p₀)
    (hdiff : gaussianReal m₀ v (A \ Ici (halfspaceThreshold m₀ v p₀)) ≠ 0)
    (hshift : p₁ ≤ (gaussianReal (m₀ + δ) v).real A) :
    √(v : ℝ) * (stdNormalQuantile p₁ - stdNormalQuantile p₀) < δ := by
  have hδ_pos : 0 < δ := by
    rcases eq_or_lt_of_le hδ with rfl | hpos
    · simp only [add_zero, hbase] at hshift; linarith
    · exact hpos
  have hlt := gaussianReal_shift_prob_lt_stdNormalCdf_of_diff_pos m₀ hv hδ_pos hA
    (hbase.symm ▸ hp₀) (by rwa [hbase])
  rw [hbase] at hlt
  have hcdf_lt : stdNormalCdf (stdNormalQuantile p₁) <
      stdNormalCdf (stdNormalQuantile p₀ + δ / √(v : ℝ)) := by
    rw [stdNormalCdf_stdNormalQuantile hp₁]; exact hshift.trans_lt hlt
  have hq_lt := strictMono_stdNormalCdf.lt_iff_lt.mp hcdf_lt
  have hsqrt_pos : 0 < √(v : ℝ) :=
    Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  calc √(v : ℝ) * (stdNormalQuantile p₁ - stdNormalQuantile p₀)
      < √(v : ℝ) * (δ / √(v : ℝ)) := mul_lt_mul_of_pos_left (by linarith) hsqrt_pos
    _ = δ := mul_div_cancel₀ δ hsqrt_pos.ne'

private theorem posDef_gramian_bridge {n m : Type*} [Fintype n]
    [Fintype m] [DecidableEq m] (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ)
    {M : Matrix m m ℝ} (hM : M.PosDef) (T : ℝ) :
    B * moorePenrosePseudoInv M * M = B ∧
      pseudoControllabilityGramian Ψ B M T = controllabilityGramian Ψ B M T := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  refine ⟨?_, pseudoControllabilityGramian_eq_controllabilityGramian Ψ B hdet T⟩
  rw [moorePenrosePseudoInv_eq_inv hdet, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-! ## Section 3: Full Multivariate Halfspace Extremality (Lemma 1) -/

section MultivariateBorell
variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- For an invertible matrix factorization $C C^\top = V_T$, the inverse satisfies
  $V_T^{-1} = (C^{-1})^\top C^{-1}$. -/
private theorem inv_eq_inv_transpose_mul_inv {VT : Matrix n n ℝ}
    (C : Matrix.GeneralLinearGroup n ℝ) (hC : (C : Matrix n n ℝ) * (C : Matrix n n ℝ)ᵀ = VT) :
    VT⁻¹ = (C : Matrix n n ℝ)⁻¹ᵀ * (C : Matrix n n ℝ)⁻¹ := by
  have hunit : IsUnit (C : Matrix n n ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp C.isUnit
  have hmul : (C : Matrix n n ℝ)⁻¹ᵀ * (C : Matrix n n ℝ)⁻¹ * VT = 1 := by
    calc (C : Matrix n n ℝ)⁻¹ᵀ * (C : Matrix n n ℝ)⁻¹ * VT
        = (C : Matrix n n ℝ)⁻¹ᵀ * ((C : Matrix n n ℝ)⁻¹ * (C : Matrix n n ℝ)) *
            (C : Matrix n n ℝ)ᵀ := by rw [← hC]; simp only [Matrix.mul_assoc]
      _ = (C : Matrix n n ℝ)⁻¹ᵀ * (C : Matrix n n ℝ)ᵀ := by
            rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
      _ = ((C : Matrix n n ℝ) * (C : Matrix n n ℝ)⁻¹)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = 1 := by
            rw [Matrix.mul_nonsing_inv _ hunit, Matrix.transpose_one]
  exact Matrix.inv_eq_left_inv hmul

/-- Whitening representation: if $C C^\top = V_T$, then $\mathcal{N}(m, V_T)$ is the pushforward
  of `stdGaussian (EuclideanSpace ℝ n)` under $z \mapsto C z + m$. -/
private theorem multivariateGaussian_eq_map_stdGaussian_affine (m : EuclideanSpace ℝ n)
    {VT : Matrix n n ℝ} (C : Matrix.GeneralLinearGroup n ℝ)
    (hC : (C : Matrix n n ℝ) * (C : Matrix n n ℝ)ᵀ = VT) :
    multivariateGaussian m VT =
      (stdGaussian (EuclideanSpace ℝ n)).map (fun z ↦ (C : Matrix n n ℝ).toEuclideanLin z + m) := by
  have h := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ n) Matrix.PosSemidef.one (C : Matrix n n ℝ) m
  rw [multivariateGaussian_zero_one, map_zero, zero_add, Matrix.mul_one, hC] at h
  exact h.symm

/-- Pulling back a set along a shifted whitening map shifts its preimage by $-C^{-1}\mu$. -/
private theorem preimage_affine_add_eq_vadd (C : Matrix.GeneralLinearGroup n ℝ)
    (m₀ μ : EuclideanSpace ℝ n) (A : Set (EuclideanSpace ℝ n)) :
    (fun z ↦ (C : Matrix n n ℝ).toEuclideanLin z + (m₀ + μ)) ⁻¹' A =
      (-(C : Matrix n n ℝ)⁻¹.toEuclideanLin μ) +ᵥ
        ((fun z ↦ (C : Matrix n n ℝ).toEuclideanLin z + m₀) ⁻¹' A) := by
  have hunit : IsUnit (C : Matrix n n ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp C.isUnit
  have hCC : (C : Matrix n n ℝ) * (C : Matrix n n ℝ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have hCinv : (C : Matrix n n ℝ).toEuclideanLin ((C : Matrix n n ℝ)⁻¹.toEuclideanLin μ) = μ := by
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul, hCC,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
    rfl
  ext z
  simp only [mem_preimage, mem_vadd_set, vadd_eq_add]
  refine ⟨fun hz ↦ ⟨z + (C : Matrix n n ℝ)⁻¹.toEuclideanLin μ, ?_, by abel⟩, ?_⟩
  · simpa [map_add, hCinv, add_assoc, add_left_comm, add_comm] using hz
  · rintro ⟨y, hy, rfl⟩
    simpa [map_neg, map_add, hCinv, add_assoc, add_left_comm, add_comm] using hy

/-- The Euclidean norm of the whitened mean shift $C^{-1}\mu$ equals
  $\sqrt{\langle \mu, V_T^{-1} \mu \rangle}$. -/
private theorem norm_whiten_eq_sqrt_inv_quadForm {VT : Matrix n n ℝ}
    (C : Matrix.GeneralLinearGroup n ℝ) (hC : (C : Matrix n n ℝ) * (C : Matrix n n ℝ)ᵀ = VT)
    (μ : EuclideanSpace ℝ n) :
    ‖(C : Matrix n n ℝ)⁻¹.toEuclideanLin μ‖ = √⟪μ, VT⁻¹.toEuclideanLin μ⟫ := by
  have hsq : ‖(C : Matrix n n ℝ)⁻¹.toEuclideanLin μ‖ ^ 2 = ⟪μ, VT⁻¹.toEuclideanLin μ⟫ := by
    rw [← real_inner_self_eq_norm_sq, inv_eq_inv_transpose_mul_inv C hC, toEuclideanLin_mul,
      LinearMap.comp_apply]
    have hadj : (C : Matrix n n ℝ)⁻¹ᵀ.toEuclideanLin =
        (C : Matrix n n ℝ)⁻¹.toEuclideanLin.adjoint := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rw [hadj, LinearMap.adjoint_inner_right]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Strict positive-definiteness gives strict positivity of $\langle \mu, V_T^{-1} \mu \rangle$ for
  $\mu \ne 0$. -/
private theorem inner_inv_pos_of_posDef {VT : Matrix n n ℝ} (hVT : VT.PosDef)
    {μ : EuclideanSpace ℝ n} (hμ : μ ≠ 0) : 0 < ⟪μ, VT⁻¹.toEuclideanLin μ⟫ := by
  have hμ' : μ.ofLp ≠ 0 := fun h ↦ hμ (by ext i; exact congrFun h i)
  rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  exact hVT.inv.dotProduct_mulVec_pos hμ'

/-- For a measurable map $f$, two measurable sets agree a.e. under $\mu.\mathrm{map}\,f$ iff
  their preimages agree a.e. under $\mu$. -/
private theorem ae_eq_set_map_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : Measurable f) {A B : Set β}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    A =ᵐ[μ.map f] B ↔ f ⁻¹' A =ᵐ[μ] f ⁻¹' B := by
  rw [ae_eq_set, ae_eq_set, Measure.map_apply hf (hA.diff hB), Measure.map_apply hf (hB.diff hA)]
  rfl

/-- Under a nondegenerate multivariate Gaussian $\mathcal{N}(m_0, V_T)$ ($V_T \succ 0$), the strict
  open halfspace $\{x \mid a < \langle w, x \rangle\}$ ($w \ne 0$) agrees a.e. with
  `terminalHalfspace w a`. -/
private theorem setOf_lt_inner_ae_eq_terminalHalfspace {VT : Matrix n n ℝ} (hVT : VT.PosDef)
    (m₀ : EuclideanSpace ℝ n) {w : EuclideanSpace ℝ n} (hw : w ≠ 0) (a : ℝ) :
    {x : EuclideanSpace ℝ n | a < ⟪w, x⟫} =ᵐ[multivariateGaussian m₀ VT] terminalHalfspace w a := by
  have hwV : 0 < ⟪w, VT.toEuclideanLin w⟫ := by
    have hw' : w.ofLp ≠ 0 := fun h ↦ hw (by ext i; exact congrFun h i)
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    exact hVT.dotProduct_mulVec_pos hw'
  let v : ℝ≥0 := (⟪w, VT.toEuclideanLin w⟫).toNNReal
  have hv : v ≠ 0 := by simp only [v, ne_eq, Real.toNNReal_eq_zero, not_le]; exact hwV
  have : NullSingletonClass (gaussianReal ⟪w, m₀⟫ v) :=
    nullSingletonClass_gaussianReal (μ := ⟪w, m₀⟫) hv
  have hmap := TauCeti.Probability.map_inner_multivariateGaussian m₀ w hVT.posSemidef
  have h1 : (Ioi a : Set ℝ) =ᵐ[(multivariateGaussian m₀ VT).map (fun x ↦ ⟪w, x⟫)] Ici a := by
    rw [hmap]; exact Ioi_ae_eq_Ici
  exact (ae_eq_set_map_iff (by fun_prop) measurableSet_Ioi measurableSet_Ici).mp h1

private theorem multivariateGaussian_whiten_shift_setup
    {VT : Matrix n n ℝ} (hVT : VT.PosDef) (m₀ : EuclideanSpace ℝ n)
    {μ : EuclideanSpace ℝ n} (hμ : μ ≠ 0)
    {A : Set (EuclideanSpace ℝ n)} (hA : MeasurableSet A)
    (hp₀ : (multivariateGaussian m₀ VT).real A ∈ Ioo 0 1)
    (C : Matrix.GeneralLinearGroup n ℝ) (hC : (C : Matrix n n ℝ) * (C : Matrix n n ℝ)ᵀ = VT) :
    let f : EuclideanSpace ℝ n → EuclideanSpace ℝ n :=
      fun z ↦ (C : Matrix n n ℝ).toEuclideanLin z + m₀
    let B : Set (EuclideanSpace ℝ n) := f ⁻¹' A
    let v : EuclideanSpace ℝ n := (C : Matrix n n ℝ)⁻¹.toEuclideanLin μ
    let ν : EuclideanSpace ℝ n := -(‖v‖⁻¹ • v)
    Measurable f ∧ MeasurableSet B ∧
      (stdGaussian (EuclideanSpace ℝ n)).real B =
        cdf (gaussianReal 0 1) (stdNormalQuantile ((multivariateGaussian m₀ VT).real A)) ∧
      ‖v‖ = √⟪μ, VT⁻¹.toEuclideanLin μ⟫ ∧ 0 < ‖v‖ ∧ ‖ν‖ = 1 ∧
      (multivariateGaussian (m₀ + μ) VT).real A =
        (stdGaussian (EuclideanSpace ℝ n)).real ((‖v‖ • ν) +ᵥ B) := by
  intro f B v ν
  let fμ : EuclideanSpace ℝ n → EuclideanSpace ℝ n :=
    fun z ↦ (C : Matrix n n ℝ).toEuclideanLin z + (m₀ + μ)
  have hf : Measurable f := by fun_prop
  have hfμ : Measurable fμ := by fun_prop
  have hB : MeasurableSet B := hA.preimage hf
  have hbase : (stdGaussian (EuclideanSpace ℝ n)).real B =
      cdf (gaussianReal 0 1) (stdNormalQuantile ((multivariateGaussian m₀ VT).real A)) := by
    rw [← stdNormalCdf_def, stdNormalCdf_stdNormalQuantile hp₀,
      multivariateGaussian_eq_map_stdGaussian_affine m₀ C hC, map_measureReal_apply hf hA]
  have hv_norm : ‖v‖ = √⟪μ, VT⁻¹.toEuclideanLin μ⟫ := norm_whiten_eq_sqrt_inv_quadForm C hC μ
  have hv_pos : 0 < ‖v‖ := by
    rw [hv_norm]; exact Real.sqrt_pos.mpr (inner_inv_pos_of_posDef hVT hμ)
  have hν : ‖ν‖ = 1 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne']
  have hshift_vec : ‖v‖ • ν = -v := by
    simp only [ν, smul_neg, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
  have hmeas_shift : (multivariateGaussian (m₀ + μ) VT).real A =
      (stdGaussian (EuclideanSpace ℝ n)).real ((‖v‖ • ν) +ᵥ B) := by
    rw [multivariateGaussian_eq_map_stdGaussian_affine (m₀ + μ) C hC,
      map_measureReal_apply hfμ hA, hshift_vec]
    exact congrArg (stdGaussian (EuclideanSpace ℝ n)).real (preimage_affine_add_eq_vadd C m₀ μ A)
  exact ⟨hf, hB, hbase, hv_norm, hv_pos, hν, hmeas_shift⟩

/-- **Full Multivariate Lemma 1 (upper shift bound)**:
  for any positive-definite covariance $V_T \succ 0$, measurable event $A \subseteq \mathbb{R}^n$
  with baseline probability $p_0 = \mathbb{P}_{m_0}(A) \in (0, 1)$, and any mean shift
  $\mu \in \mathbb{R}^n$,
  $\mathbb{P}_{m_0 + \mu}(A) \le
  \Phi(\Phi^{-1}(p_0) + \sqrt{\langle \mu, V_T^{-1} \mu \rangle})$. -/
theorem multivariateGaussian_add_mean_real_le_stdNormalCdf
    {VT : Matrix n n ℝ} (hVT : VT.PosDef) (m₀ μ : EuclideanSpace ℝ n)
    {A : Set (EuclideanSpace ℝ n)} (hA : MeasurableSet A)
    (hp₀ : (multivariateGaussian m₀ VT).real A ∈ Ioo 0 1) :
    (multivariateGaussian (m₀ + μ) VT).real A ≤
      stdNormalCdf (stdNormalQuantile ((multivariateGaussian m₀ VT).real A) +
        √⟪μ, VT⁻¹.toEuclideanLin μ⟫) := by
  by_cases hμ : μ = 0
  · subst hμ
    simp only [add_zero, map_zero, inner_zero_right, Real.sqrt_zero, add_zero,
      stdNormalCdf_stdNormalQuantile hp₀, le_refl]
  · obtain ⟨C, hC⟩ := hVT.exists_generalLinearGroup_mul_transpose_eq
    obtain ⟨_, hB, hbase, hv_norm, hv_pos, hν, hmeas_shift⟩ :=
      multivariateGaussian_whiten_shift_setup hVT m₀ hμ hA hp₀ C hC
    rw [hmeas_shift, stdNormalCdf_def, ← hv_norm]
    conv_rhs => rw [← abs_of_pos hv_pos]
    exact PaperLib.ProbabilityTheory.stdGaussian_vadd_le_cdf_add_abs hν hB hbase _

/-- **Full Multivariate Lemma 1 (lower shift bound)**:
  for any positive-definite covariance $V_T \succ 0$, measurable event $A \subseteq \mathbb{R}^n$
  with baseline probability $p_0 = \mathbb{P}_{m_0}(A) \in (0, 1)$, and any mean shift
  $\mu \in \mathbb{R}^n$,
  $\Phi(\Phi^{-1}(p_0) - \sqrt{\langle \mu, V_T^{-1} \mu \rangle}) \le
  \mathbb{P}_{m_0 + \mu}(A)$. -/
theorem stdNormalCdf_le_multivariateGaussian_add_mean_real
    {VT : Matrix n n ℝ} (hVT : VT.PosDef) (m₀ μ : EuclideanSpace ℝ n)
    {A : Set (EuclideanSpace ℝ n)} (hA : MeasurableSet A)
    (hp₀ : (multivariateGaussian m₀ VT).real A ∈ Ioo 0 1) :
    stdNormalCdf (stdNormalQuantile ((multivariateGaussian m₀ VT).real A) -
        √⟪μ, VT⁻¹.toEuclideanLin μ⟫) ≤
      (multivariateGaussian (m₀ + μ) VT).real A := by
  by_cases hμ : μ = 0
  · subst hμ
    simp only [add_zero, map_zero, inner_zero_right, Real.sqrt_zero, sub_zero,
      stdNormalCdf_stdNormalQuantile hp₀, le_refl]
  · obtain ⟨C, hC⟩ := hVT.exists_generalLinearGroup_mul_transpose_eq
    obtain ⟨_, hB, hbase, hv_norm, hv_pos, hν, hmeas_shift⟩ :=
      multivariateGaussian_whiten_shift_setup hVT m₀ hμ hA hp₀ C hC
    rw [hmeas_shift, stdNormalCdf_def, ← hv_norm]
    conv_lhs => rw [← abs_of_pos hv_pos]
    exact PaperLib.ProbabilityTheory.cdf_sub_abs_le_stdGaussian_vadd hν hB hbase _

/-- **Two-sided multivariate quantile gap bound under a Gaussian mean shift**:
  for $V_T \succ 0$ and measurable $A$ with baseline probability $p_0 \in (0, 1)$ and shifted
  probability $p_1 \in (0, 1)$,
  $|\Phi^{-1}(p_1) - \Phi^{-1}(p_0)| \le \sqrt{\langle \mu, V_T^{-1} \mu \rangle}$. -/
theorem abs_stdNormalQuantile_sub_le_of_multivariateGaussian_shift
    {VT : Matrix n n ℝ} (hVT : VT.PosDef) (m₀ μ : EuclideanSpace ℝ n)
    {A : Set (EuclideanSpace ℝ n)} (hA : MeasurableSet A)
    (hp₀ : (multivariateGaussian m₀ VT).real A ∈ Ioo 0 1)
    (hp₁ : (multivariateGaussian (m₀ + μ) VT).real A ∈ Ioo 0 1) :
    |stdNormalQuantile ((multivariateGaussian (m₀ + μ) VT).real A) -
      stdNormalQuantile ((multivariateGaussian m₀ VT).real A)| ≤
        √⟪μ, VT⁻¹.toEuclideanLin μ⟫ := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h1 := multivariateGaussian_add_mean_real_le_stdNormalCdf hVT m₀ μ hA hp₀
    rw [← stdNormalCdf_stdNormalQuantile hp₁, strictMono_stdNormalCdf.le_iff_le] at h1; linarith
  · have h2 := stdNormalCdf_le_multivariateGaussian_add_mean_real hVT m₀ μ hA hp₀
    rw [← stdNormalCdf_stdNormalQuantile hp₁, strictMono_stdNormalCdf.le_iff_le] at h2; linarith

/-- **Full Multivariate Lemma 1 (exact a.e. halfspace equality characterization)**:
  for $V_T \succ 0$, $\mu \ne 0$, and measurable $A \subseteq \mathbb{R}^n$ with baseline
  probability $p_0 = \mathbb{P}_{m_0}(A) \in (0, 1)$, equality holds in
  `multivariateGaussian_add_mean_real_le_stdNormalCdf` if and only if $A$ agrees a.e. under
  $\mathcal{N}(m_0, V_T)$ with the aligned halfspace
  $\{x \mid \langle V_T^{-1} \mu, x \rangle \ge \langle V_T^{-1} \mu, m_0 \rangle -
  \Phi^{-1}(p_0) \sqrt{\langle \mu, V_T^{-1} \mu \rangle}\}$. -/
theorem multivariateGaussian_add_mean_real_eq_stdNormalCdf_iff
    {VT : Matrix n n ℝ} (hVT : VT.PosDef) (m₀ : EuclideanSpace ℝ n)
    {μ : EuclideanSpace ℝ n} (hμ : μ ≠ 0)
    {A : Set (EuclideanSpace ℝ n)} (hA : MeasurableSet A)
    (hp₀ : (multivariateGaussian m₀ VT).real A ∈ Ioo 0 1) :
    (multivariateGaussian (m₀ + μ) VT).real A =
        stdNormalCdf (stdNormalQuantile ((multivariateGaussian m₀ VT).real A) +
          √⟪μ, VT⁻¹.toEuclideanLin μ⟫) ↔
      A =ᵐ[multivariateGaussian m₀ VT]
        terminalHalfspace (VT⁻¹.toEuclideanLin μ)
          (⟪VT⁻¹.toEuclideanLin μ, m₀⟫ -
            stdNormalQuantile ((multivariateGaussian m₀ VT).real A) *
              √⟪μ, VT⁻¹.toEuclideanLin μ⟫) := by
  obtain ⟨C, hC⟩ := hVT.exists_generalLinearGroup_mul_transpose_eq
  obtain ⟨hf, hB, hbase, hv_norm, hv_pos, hν, hmeas_shift⟩ :=
    multivariateGaussian_whiten_shift_setup hVT m₀ hμ hA hp₀ C hC
  let f : EuclideanSpace ℝ n → EuclideanSpace ℝ n :=
    fun z ↦ (C : Matrix n n ℝ).toEuclideanLin z + m₀
  let B : Set (EuclideanSpace ℝ n) := f ⁻¹' A
  let t : ℝ := stdNormalQuantile ((multivariateGaussian m₀ VT).real A)
  let v : EuclideanSpace ℝ n := (C : Matrix n n ℝ)⁻¹.toEuclideanLin μ
  let ν : EuclideanSpace ℝ n := -(‖v‖⁻¹ • v)
  let w : EuclideanSpace ℝ n := VT⁻¹.toEuclideanLin μ
  let a : ℝ := ⟪w, m₀⟫ - t * √⟪μ, VT⁻¹.toEuclideanLin μ⟫
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hpos := inner_inv_pos_of_posDef hVT hμ
    rw [show VT⁻¹.toEuclideanLin μ = 0 from hw0, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  have hinner_w : ∀ z : EuclideanSpace ℝ n, ⟪w, (C : Matrix n n ℝ).toEuclideanLin z⟫ = ⟪z, v⟫ := by
    intro z
    have hinv := inv_eq_inv_transpose_mul_inv C hC
    have hunit : IsUnit (C : Matrix n n ℝ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp C.isUnit
    have hCC : (C : Matrix n n ℝ)⁻¹ * (C : Matrix n n ℝ) = 1 := Matrix.nonsing_inv_mul _ hunit
    have hadj : (C : Matrix n n ℝ)⁻¹ᵀ.toEuclideanLin =
        (C : Matrix n n ℝ)⁻¹.toEuclideanLin.adjoint := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    calc ⟪w, (C : Matrix n n ℝ).toEuclideanLin z⟫
        = ⟪(C : Matrix n n ℝ)⁻¹ᵀ.toEuclideanLin v, (C : Matrix n n ℝ).toEuclideanLin z⟫ := by
            simp only [w, v, hinv, toEuclideanLin_mul, LinearMap.comp_apply]
      _ = ⟪v, (C : Matrix n n ℝ)⁻¹.toEuclideanLin ((C : Matrix n n ℝ).toEuclideanLin z)⟫ := by
            rw [hadj, LinearMap.adjoint_inner_left]
      _ = ⟪v, z⟫ := by
            rw [← LinearMap.comp_apply, ← toEuclideanLin_mul, hCC,
              Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
            rfl
      _ = ⟪z, v⟫ := real_inner_comm _ _
  have hv_ne : ‖v‖ ≠ 0 := hv_pos.ne'
  have hpre_half : f ⁻¹' {x : EuclideanSpace ℝ n | a < ⟪w, x⟫} =
      {z : EuclideanSpace ℝ n | ⟪z, ν⟫ < t} := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, f, inner_add_right, hinner_w, ν, inner_neg_right,
      real_inner_smul_right, a, ← hv_norm]
    constructor <;> intro h
    · have h1 : -t * ‖v‖ < ⟪z, v⟫ := by linarith
      have h2 : -t < ‖v‖⁻¹ * ⟪z, v⟫ := by
        calc -t = ‖v‖⁻¹ * (-t * ‖v‖) := by field_simp [hv_ne]
          _ < ‖v‖⁻¹ * ⟪z, v⟫ := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hv_pos)
      linarith
    · have h1 : -t < ‖v‖⁻¹ * ⟪z, v⟫ := by linarith
      have h2 : -t * ‖v‖ < ⟪z, v⟫ := by
        calc -t * ‖v‖ < (‖v‖⁻¹ * ⟪z, v⟫) * ‖v‖ := mul_lt_mul_of_pos_right h1 hv_pos
          _ = ⟪z, v⟫ := by field_simp [hv_ne]
      linarith
  have hH_meas : MeasurableSet {x : EuclideanSpace ℝ n | a < ⟪w, x⟫} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hae_half : A =ᵐ[multivariateGaussian m₀ VT] terminalHalfspace w a ↔
      B =ᵐ[stdGaussian (EuclideanSpace ℝ n)] {z : EuclideanSpace ℝ n | ⟪z, ν⟫ < t} := by
    have hstrict := setOf_lt_inner_ae_eq_terminalHalfspace hVT m₀ hw_ne a
    rw [show (A =ᵐ[multivariateGaussian m₀ VT] terminalHalfspace w a ↔
          A =ᵐ[multivariateGaussian m₀ VT] {x : EuclideanSpace ℝ n | a < ⟪w, x⟫}) from
        ⟨fun h ↦ h.trans hstrict.symm, fun h ↦ h.trans hstrict⟩,
      multivariateGaussian_eq_map_stdGaussian_affine m₀ C hC,
      ae_eq_set_map_iff hf hA hH_meas, hpre_half]
  rw [hmeas_shift, stdNormalCdf_def, hae_half, ← hv_norm]
  exact PaperLib.ProbabilityTheory.stdGaussian_vadd_eq_cdf_add_iff_of_pos hν hB hbase hv_pos

/-- **Full Multivariate Lemma 1 (strict inequality for non-halfspaces)**:
  for $V_T \succ 0$, $\mu \ne 0$, and measurable $A \subseteq \mathbb{R}^n$ with baseline
  probability $p_0 = \mathbb{P}_{m_0}(A) \in (0, 1)$ that is not a.e. equal to any halfspace
  aligned with $V_T^{-1} \mu$,
  $\mathbb{P}_{m_0 + \mu}(A) < \Phi(\Phi^{-1}(p_0) + \sqrt{\langle \mu, V_T^{-1} \mu \rangle})$. -/
theorem multivariateGaussian_add_mean_real_lt_stdNormalCdf_of_not_ae_halfspace
    {VT : Matrix n n ℝ} (hVT : VT.PosDef) (m₀ : EuclideanSpace ℝ n)
    {μ : EuclideanSpace ℝ n} (hμ : μ ≠ 0)
    {A : Set (EuclideanSpace ℝ n)} (hA : MeasurableSet A)
    (hp₀ : (multivariateGaussian m₀ VT).real A ∈ Ioo 0 1)
    (hnot : ∀ a : ℝ, ¬ A =ᵐ[multivariateGaussian m₀ VT]
      terminalHalfspace (VT⁻¹.toEuclideanLin μ) a) :
    (multivariateGaussian (m₀ + μ) VT).real A <
      stdNormalCdf (stdNormalQuantile ((multivariateGaussian m₀ VT).real A) +
        √⟪μ, VT⁻¹.toEuclideanLin μ⟫) := by
  refine lt_of_le_of_ne (multivariateGaussian_add_mean_real_le_stdNormalCdf hVT m₀ μ hA hp₀) ?_
  intro heq
  exact hnot _ ((multivariateGaussian_add_mean_real_eq_stdNormalCdf_iff hVT m₀ hμ hA hp₀).mp heq)

/-! ### Isotropic Specialization ($V_T = \sigma^2 I$) -/

omit [Fintype n] in
private theorem posDef_sq_smul_one {σ : ℝ} (hσ : σ ≠ 0) :
    (σ ^ 2 • (1 : Matrix n n ℝ)).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)

private theorem inv_sq_smul_one {σ : ℝ} (hσ : σ ≠ 0) :
    (σ ^ 2 • (1 : Matrix n n ℝ))⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix n n ℝ) := by
  have hmul : ((σ ^ 2)⁻¹ • (1 : Matrix n n ℝ)) * (σ ^ 2 • (1 : Matrix n n ℝ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 hσ), one_smul]
  exact Matrix.inv_eq_left_inv hmul

private theorem sqrt_inner_inv_sq_smul_one {σ : ℝ} (hσ : σ ≠ 0) (μ : EuclideanSpace ℝ n) :
    √⟪μ, (σ ^ 2 • (1 : Matrix n n ℝ))⁻¹.toEuclideanLin μ⟫ = ‖μ‖ / |σ| := by
  rw [inv_sq_smul_one hσ, map_smul, LinearMap.smul_apply,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply,
    real_inner_smul_right, real_inner_self_eq_norm_sq,
    Real.sqrt_mul (inv_nonneg.mpr (sq_nonneg σ)), Real.sqrt_inv, Real.sqrt_sq_eq_abs,
    Real.sqrt_sq (norm_nonneg μ), div_eq_inv_mul]

/-- **Isotropic Multivariate Lemma 1 (upper bound)**:
  for $V_T = \sigma^2 I$ ($\sigma \ne 0$),
  $\mathbb{P}_{m_0 + \mu}(A) \le \Phi(\Phi^{-1}(p_0) + \|\mu\| / |\sigma|)$. -/
theorem multivariateGaussian_isotropic_add_mean_real_le_stdNormalCdf
    {σ : ℝ} (hσ : σ ≠ 0) (m₀ μ : EuclideanSpace ℝ n)
    {A : Set (EuclideanSpace ℝ n)} (hA : MeasurableSet A)
    (hp₀ : (multivariateGaussian m₀ (σ ^ 2 • (1 : Matrix n n ℝ))).real A ∈ Ioo 0 1) :
    (multivariateGaussian (m₀ + μ) (σ ^ 2 • (1 : Matrix n n ℝ))).real A ≤
      stdNormalCdf
        (stdNormalQuantile ((multivariateGaussian m₀ (σ ^ 2 • (1 : Matrix n n ℝ))).real A) +
          ‖μ‖ / |σ|) := by
  simpa only [sqrt_inner_inv_sq_smul_one hσ μ] using
    multivariateGaussian_add_mean_real_le_stdNormalCdf (posDef_sq_smul_one hσ) m₀ μ hA hp₀

/-- **Isotropic Multivariate Lemma 1 (equality characterization)**:
  for $V_T = \sigma^2 I$ ($\sigma \ne 0$) and $\mu \ne 0$, equality holds if and only if $A$ agrees
  a.e. with the halfspace whose normal is $\mu$ itself. -/
theorem multivariateGaussian_isotropic_add_mean_real_eq_stdNormalCdf_iff
    {σ : ℝ} (hσ : σ ≠ 0) (m₀ : EuclideanSpace ℝ n) {μ : EuclideanSpace ℝ n} (hμ : μ ≠ 0)
    {A : Set (EuclideanSpace ℝ n)} (hA : MeasurableSet A)
    (hp₀ : (multivariateGaussian m₀ (σ ^ 2 • (1 : Matrix n n ℝ))).real A ∈ Ioo 0 1) :
    (multivariateGaussian (m₀ + μ) (σ ^ 2 • (1 : Matrix n n ℝ))).real A =
        stdNormalCdf
          (stdNormalQuantile ((multivariateGaussian m₀ (σ ^ 2 • (1 : Matrix n n ℝ))).real A) +
            ‖μ‖ / |σ|) ↔
      A =ᵐ[multivariateGaussian m₀ (σ ^ 2 • (1 : Matrix n n ℝ))]
        terminalHalfspace μ
          (⟪μ, m₀⟫ -
            stdNormalQuantile ((multivariateGaussian m₀ (σ ^ 2 • (1 : Matrix n n ℝ))).real A) *
              (|σ| * ‖μ‖)) := by
  have hiff := multivariateGaussian_add_mean_real_eq_stdNormalCdf_iff
    (posDef_sq_smul_one hσ) m₀ hμ hA hp₀
  rw [sqrt_inner_inv_sq_smul_one hσ μ] at hiff
  have hhalf : terminalHalfspace ((σ ^ 2 • (1 : Matrix n n ℝ))⁻¹.toEuclideanLin μ)
        (⟪(σ ^ 2 • (1 : Matrix n n ℝ))⁻¹.toEuclideanLin μ, m₀⟫ -
          stdNormalQuantile ((multivariateGaussian m₀ (σ ^ 2 • (1 : Matrix n n ℝ))).real A) *
            (‖μ‖ / |σ|)) =
      terminalHalfspace μ
        (⟪μ, m₀⟫ -
          stdNormalQuantile ((multivariateGaussian m₀ (σ ^ 2 • (1 : Matrix n n ℝ))).real A) *
            (|σ| * ‖μ‖)) := by
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    have habs : σ ^ 2 * (‖μ‖ / |σ|) = |σ| * ‖μ‖ := by
      rw [← sq_abs σ]; field_simp [abs_ne_zero.mpr hσ]
    have habs' : (σ ^ 2)⁻¹ * (|σ| * ‖μ‖) = ‖μ‖ / |σ| := by
      rw [← sq_abs σ]; field_simp [abs_ne_zero.mpr hσ]
    ext x
    simp only [mem_terminalHalfspace_iff, inv_sq_smul_one hσ, map_smul, LinearMap.smul_apply,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply,
      real_inner_smul_left]
    let q := stdNormalQuantile ((multivariateGaussian m₀ (σ ^ 2 • (1 : Matrix n n ℝ))).real A)
    change (σ ^ 2)⁻¹ * ⟪μ, m₀⟫ - q * (‖μ‖ / |σ|) ≤ (σ ^ 2)⁻¹ * ⟪μ, x⟫ ↔
      ⟪μ, m₀⟫ - q * (|σ| * ‖μ‖) ≤ ⟪μ, x⟫
    constructor <;> intro h
    · have h1 := mul_le_mul_of_nonneg_left h hσ2.le
      calc ⟪μ, m₀⟫ - q * (|σ| * ‖μ‖)
          = σ ^ 2 * ((σ ^ 2)⁻¹ * ⟪μ, m₀⟫ - q * (‖μ‖ / |σ|)) := by
            rw [mul_sub, mul_inv_cancel_left₀ hσ2.ne',
              show σ ^ 2 * (q * (‖μ‖ / |σ|)) = q * (σ ^ 2 * (‖μ‖ / |σ|)) by ring, habs]
        _ ≤ σ ^ 2 * ((σ ^ 2)⁻¹ * ⟪μ, x⟫) := h1
        _ = ⟪μ, x⟫ := mul_inv_cancel_left₀ hσ2.ne' _
    · have h1 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hσ2.le)
      calc (σ ^ 2)⁻¹ * ⟪μ, m₀⟫ - q * (‖μ‖ / |σ|)
          = (σ ^ 2)⁻¹ * (⟪μ, m₀⟫ - q * (|σ| * ‖μ‖)) := by
            rw [mul_sub,
              show (σ ^ 2)⁻¹ * (q * (|σ| * ‖μ‖)) = q * ((σ ^ 2)⁻¹ * (|σ| * ‖μ‖)) by ring, habs']
        _ ≤ (σ ^ 2)⁻¹ * ⟪μ, x⟫ := h1
  rwa [hhalf] at hiff

/-- **Isotropic Multivariate Lemma 1 (strict inequality for non-halfspaces)**. -/
theorem multivariateGaussian_isotropic_add_mean_real_lt_stdNormalCdf_of_not_ae_halfspace
    {σ : ℝ} (hσ : σ ≠ 0) (m₀ : EuclideanSpace ℝ n) {μ : EuclideanSpace ℝ n} (hμ : μ ≠ 0)
    {A : Set (EuclideanSpace ℝ n)} (hA : MeasurableSet A)
    (hp₀ : (multivariateGaussian m₀ (σ ^ 2 • (1 : Matrix n n ℝ))).real A ∈ Ioo 0 1)
    (hnot : ∀ a : ℝ, ¬ A =ᵐ[multivariateGaussian m₀ (σ ^ 2 • (1 : Matrix n n ℝ))]
      terminalHalfspace μ a) :
    (multivariateGaussian (m₀ + μ) (σ ^ 2 • (1 : Matrix n n ℝ))).real A <
      stdNormalCdf
        (stdNormalQuantile ((multivariateGaussian m₀ (σ ^ 2 • (1 : Matrix n n ℝ))).real A) +
          ‖μ‖ / |σ|) := by
  refine lt_of_le_of_ne
    (multivariateGaussian_isotropic_add_mean_real_le_stdNormalCdf hσ m₀ μ hA hp₀) ?_
  intro heq
  exact hnot _
    ((multivariateGaussian_isotropic_add_mean_real_eq_stdNormalCdf_iff hσ m₀ hμ hA hp₀).mp heq)

/-! ### General Measurable-Set Control-Energy Lower Bounds -/

section GeneralMeasurableControl
variable [Fintype m] [DecidableEq m]

/-- For $V_T \succ 0$ and $w = V_T^{-1} \mu$, $\langle w, V_T w \rangle = \langle w, \mu \rangle =
  \langle \mu, V_T^{-1} \mu \rangle$. -/
private theorem inner_inv_quadForm_identities {VT : Matrix n n ℝ} (hVT : VT.PosDef)
    (μ : EuclideanSpace ℝ n) :
    ⟪VT⁻¹.toEuclideanLin μ, VT.toEuclideanLin (VT⁻¹.toEuclideanLin μ)⟫ =
        ⟪μ, VT⁻¹.toEuclideanLin μ⟫ ∧
      ⟪VT⁻¹.toEuclideanLin μ, μ⟫ = ⟪μ, VT⁻¹.toEuclideanLin μ⟫ := by
  have hunit : IsUnit VT.det := (Matrix.isUnit_iff_isUnit_det VT).mp hVT.isUnit
  have hcancel : VT.toEuclideanLin (VT⁻¹.toEuclideanLin μ) = μ := by
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul, Matrix.mul_nonsing_inv VT hunit,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
    rfl
  have hcomm : ⟪VT⁻¹.toEuclideanLin μ, μ⟫ = ⟪μ, VT⁻¹.toEuclideanLin μ⟫ := real_inner_comm _ _
  exact ⟨by rw [hcancel, hcomm], hcomm⟩

/-- **Multivariate control-energy lower bound for general measurable sets $A \subseteq \mathbb{R}^n$
  (singular-$M$ Moore–Penrose form)**:
  for any measurable event $A \subseteq \mathbb{R}^n$ with baseline probability $p_0 \in (0, 1)$,
  positive-definite $V_T$, and $u \in L^2([0, T]; \mathbb{R}^m)$ achieving probability
  $p_1 \in (0, 1)$, letting $w = V_T^{-1} \mu$ for $\mu = \mathrm{terminalMeanShift}\,u$,
  `minControlEnergyFormula Wc VT w p₀ p₁ ≤ controlEnergy M T u`. -/
theorem minControlEnergyFormula_le_controlEnergy_of_measurableSet_singular
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : M.PosSemidef) (hBM : B * moorePenrosePseudoInv M * M = B)
    {T : ℝ} (hT : 0 ≤ T) (hΨ : Continuous (fun s ↦ Ψ T s))
    (x₀ : EuclideanSpace ℝ n) {A : Set (EuclideanSpace ℝ n)} (hA : MeasurableSet A)
    {p₀ p₁ : ℝ} (hp₀ : p₀ ∈ Ioo 0 1) (hp₁ : p₁ ∈ Ioo 0 1)
    (hVT : (terminalCovariance Ψ S T).PosDef)
    {u : ℝ → EuclideanSpace ℝ m} (hu : MemLp u 2 (volume.restrict (Icc 0 T)))
    (hwW : 0 < ⟪(terminalCovariance Ψ S T)⁻¹.toEuclideanLin (terminalMeanShift Ψ B T u),
      (pseudoControllabilityGramian Ψ B M T).toEuclideanLin
        ((terminalCovariance Ψ S T)⁻¹.toEuclideanLin (terminalMeanShift Ψ B T u))⟫)
    (hbase : (terminalStateLaw Ψ B S T x₀ 0).real A = p₀)
    (hprob : (terminalStateLaw Ψ B S T x₀ u).real A = p₁) :
    minControlEnergyFormula (pseudoControllabilityGramian Ψ B M T) (terminalCovariance Ψ S T)
      ((terminalCovariance Ψ S T)⁻¹.toEuclideanLin (terminalMeanShift Ψ B T u)) p₀ p₁ ≤
        controlEnergy M T u := by
  let VT := terminalCovariance Ψ S T
  let m₀ := (Ψ T 0).toEuclideanLin x₀
  let μ := terminalMeanShift Ψ B T u
  let w := VT⁻¹.toEuclideanLin μ
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have hw0 : w = 0 := by simp [w, h0]
    have hzero : ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ = 0 := by
      rw [hw0, inner_zero_left]
    linarith
  have hd_pos : 0 < ⟪μ, VT⁻¹.toEuclideanLin μ⟫ := inner_inv_pos_of_posDef hVT hμ_ne
  obtain ⟨hwV_eq, hwμ_eq⟩ := inner_inv_quadForm_identities hVT μ
  have hbase' : (multivariateGaussian m₀ VT).real A = p₀ := by
    simpa [terminalStateLaw_def, terminalMeanShift_zero, m₀, VT] using hbase
  have hprob' : (multivariateGaussian (m₀ + μ) VT).real A = p₁ := by
    simpa [terminalStateLaw_def, m₀, μ, VT] using hprob
  have hgap : |stdNormalQuantile p₁ - stdNormalQuantile p₀| ≤ √⟪μ, VT⁻¹.toEuclideanLin μ⟫ := by
    rw [← hbase', ← hprob']
    exact abs_stdNormalQuantile_sub_le_of_multivariateGaussian_shift hVT m₀ μ hA
      (hbase'.symm ▸ hp₀) (hprob'.symm ▸ hp₁)
  have hsq : (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2 ≤ ⟪μ, VT⁻¹.toEuclideanLin μ⟫ := by
    have hmul := mul_self_le_mul_self (abs_nonneg _) hgap
    rwa [← sq, sq_abs, Real.mul_self_sqrt hd_pos.le] at hmul
  have hcs := sq_directionalMeanShift_le_pseudoControllabilityGramian Ψ B hM hBM hT hΨ w
    (integrableOn_of_memLp_two hu) (integrableOn_quadForm_of_memLp_two M hu)
  have hδ_eq : directionalMeanShift Ψ B T w u = ⟪μ, VT⁻¹.toEuclideanLin μ⟫ := by
    rw [directionalMeanShift_def]; exact hwμ_eq
  rw [hδ_eq] at hcs
  have hcomb : (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2 * ⟪w, VT.toEuclideanLin w⟫ ≤
      2 * controlEnergy M T u * ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ := by
    calc (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2 * ⟪w, VT.toEuclideanLin w⟫
        = (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2 * ⟪μ, VT⁻¹.toEuclideanLin μ⟫ := by
            rw [hwV_eq]
      _ ≤ ⟪μ, VT⁻¹.toEuclideanLin μ⟫ * ⟪μ, VT⁻¹.toEuclideanLin μ⟫ :=
            mul_le_mul_of_nonneg_right hsq hd_pos.le
      _ = ⟪μ, VT⁻¹.toEuclideanLin μ⟫ ^ 2 := (sq _).symm
      _ ≤ 2 * controlEnergy M T u *
            ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ := hcs
  have hwV_pos : 0 < ⟪w, VT.toEuclideanLin w⟫ := hwV_eq.symm ▸ hd_pos
  have hsnr_pos : 0 < 2 * (⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ /
      ⟪w, VT.toEuclideanLin w⟫) := by positivity
  rw [minControlEnergyFormula_def, reachabilitySNR_def, div_le_iff₀ hsnr_pos]
  calc (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2
      = (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2 * ⟪w, VT.toEuclideanLin w⟫ /
          ⟪w, VT.toEuclideanLin w⟫ := (mul_div_cancel_right₀ _ hwV_pos.ne').symm
    _ ≤ 2 * controlEnergy M T u * ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ /
          ⟪w, VT.toEuclideanLin w⟫ := by gcongr
    _ = controlEnergy M T u * (2 * (⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ /
          ⟪w, VT.toEuclideanLin w⟫)) := by ring

/-- **Multivariate control-energy lower bound for general measurable sets $A \subseteq \mathbb{R}^n$
  (nonsingular $M \succ 0$ form)**. -/
theorem minControlEnergyFormula_le_controlEnergy_of_measurableSet
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : M.PosDef) {T : ℝ} (hT : 0 ≤ T) (hΨ : Continuous (fun s ↦ Ψ T s))
    (x₀ : EuclideanSpace ℝ n) {A : Set (EuclideanSpace ℝ n)} (hA : MeasurableSet A)
    {p₀ p₁ : ℝ} (hp₀ : p₀ ∈ Ioo 0 1) (hp₁ : p₁ ∈ Ioo 0 1)
    (hVT : (terminalCovariance Ψ S T).PosDef)
    {u : ℝ → EuclideanSpace ℝ m} (hu : MemLp u 2 (volume.restrict (Icc 0 T)))
    (hwW : 0 < ⟪(terminalCovariance Ψ S T)⁻¹.toEuclideanLin (terminalMeanShift Ψ B T u),
      (controllabilityGramian Ψ B M T).toEuclideanLin
        ((terminalCovariance Ψ S T)⁻¹.toEuclideanLin (terminalMeanShift Ψ B T u))⟫)
    (hbase : (terminalStateLaw Ψ B S T x₀ 0).real A = p₀)
    (hprob : (terminalStateLaw Ψ B S T x₀ u).real A = p₁) :
    minControlEnergyFormula (controllabilityGramian Ψ B M T) (terminalCovariance Ψ S T)
      ((terminalCovariance Ψ S T)⁻¹.toEuclideanLin (terminalMeanShift Ψ B T u)) p₀ p₁ ≤
        controlEnergy M T u := by
  obtain ⟨hBM, hW⟩ := posDef_gramian_bridge Ψ B hM T
  rw [← hW] at hwW ⊢
  exact minControlEnergyFormula_le_controlEnergy_of_measurableSet_singular
    Ψ B S hM.posSemidef hBM hT hΨ x₀ hA hp₀ hp₁ hVT hu hwW hbase hprob

/-- **Strict multivariate control-energy lower bound for non-halfspace measurable sets
  $A \subseteq \mathbb{R}^n$ (singular-$M$ Moore–Penrose form)**:
  when $p_0 < p_1$ and $A$ is not a.e. equal to any halfspace aligned with $w = V_T^{-1} \mu$,
  any control $u \in L^2([0, T]; \mathbb{R}^m)$ achieving probability $\ge p_1$ requires strictly
  greater control energy than the halfspace minimum `minControlEnergyFormula`. -/
theorem minControlEnergyFormula_lt_controlEnergy_of_not_ae_halfspace_singular
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : M.PosSemidef) (hBM : B * moorePenrosePseudoInv M * M = B)
    {T : ℝ} (hT : 0 ≤ T) (hΨ : Continuous (fun s ↦ Ψ T s))
    (x₀ : EuclideanSpace ℝ n) {A : Set (EuclideanSpace ℝ n)} (hA : MeasurableSet A)
    {p₀ p₁ : ℝ} (hp₀ : p₀ ∈ Ioo 0 1) (hp₁ : p₁ ∈ Ioo 0 1) (hp₀₁ : p₀ < p₁)
    (hVT : (terminalCovariance Ψ S T).PosDef)
    {u : ℝ → EuclideanSpace ℝ m} (hu : MemLp u 2 (volume.restrict (Icc 0 T)))
    (hwW : 0 < ⟪(terminalCovariance Ψ S T)⁻¹.toEuclideanLin (terminalMeanShift Ψ B T u),
      (pseudoControllabilityGramian Ψ B M T).toEuclideanLin
        ((terminalCovariance Ψ S T)⁻¹.toEuclideanLin (terminalMeanShift Ψ B T u))⟫)
    (hbase : (terminalStateLaw Ψ B S T x₀ 0).real A = p₀)
    (hprob : p₁ ≤ (terminalStateLaw Ψ B S T x₀ u).real A)
    (hnot : ∀ a : ℝ, ¬ A =ᵐ[terminalStateLaw Ψ B S T x₀ 0]
      terminalHalfspace
        ((terminalCovariance Ψ S T)⁻¹.toEuclideanLin (terminalMeanShift Ψ B T u)) a) :
    minControlEnergyFormula (pseudoControllabilityGramian Ψ B M T) (terminalCovariance Ψ S T)
      ((terminalCovariance Ψ S T)⁻¹.toEuclideanLin (terminalMeanShift Ψ B T u)) p₀ p₁ <
        controlEnergy M T u := by
  let VT := terminalCovariance Ψ S T
  let m₀ := (Ψ T 0).toEuclideanLin x₀
  let μ := terminalMeanShift Ψ B T u
  let w := VT⁻¹.toEuclideanLin μ
  have hbase' : (multivariateGaussian m₀ VT).real A = p₀ := by
    simpa [terminalStateLaw_def, terminalMeanShift_zero, m₀, VT] using hbase
  have hprob' : p₁ ≤ (multivariateGaussian (m₀ + μ) VT).real A := by
    simpa [terminalStateLaw_def, m₀, μ, VT] using hprob
  have hμ_ne : μ ≠ 0 := by
    intro h0
    have heq : (multivariateGaussian (m₀ + μ) VT).real A = p₀ := by
      rw [h0, add_zero]; exact hbase'
    linarith
  have hnot' : ∀ a : ℝ, ¬ A =ᵐ[multivariateGaussian m₀ VT] terminalHalfspace w a := by
    intro a; simpa [terminalStateLaw_def, terminalMeanShift_zero, m₀, VT, w] using hnot a
  have hlt := multivariateGaussian_add_mean_real_lt_stdNormalCdf_of_not_ae_halfspace
    hVT m₀ hμ_ne hA (hbase'.symm ▸ hp₀) hnot'
  rw [hbase'] at hlt
  have hcdf_lt : stdNormalCdf (stdNormalQuantile p₁) <
      stdNormalCdf (stdNormalQuantile p₀ + √⟪μ, VT⁻¹.toEuclideanLin μ⟫) := by
    rw [stdNormalCdf_stdNormalQuantile hp₁]; exact hprob'.trans_lt hlt
  have hq_lt : stdNormalQuantile p₁ - stdNormalQuantile p₀ < √⟪μ, VT⁻¹.toEuclideanLin μ⟫ := by
    linarith [strictMono_stdNormalCdf.lt_iff_lt.mp hcdf_lt]
  have hq_pos : 0 < stdNormalQuantile p₁ - stdNormalQuantile p₀ :=
    sub_pos.mpr (strictMonoOn_stdNormalQuantile hp₀ hp₁ hp₀₁)
  have hd_pos : 0 < ⟪μ, VT⁻¹.toEuclideanLin μ⟫ := inner_inv_pos_of_posDef hVT hμ_ne
  have hsq_lt : (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2 < ⟪μ, VT⁻¹.toEuclideanLin μ⟫ := by
    have hmul := mul_self_lt_mul_self hq_pos.le hq_lt
    rwa [← sq, Real.mul_self_sqrt hd_pos.le] at hmul
  obtain ⟨hwV_eq, hwμ_eq⟩ := inner_inv_quadForm_identities hVT μ
  have hcs := sq_directionalMeanShift_le_pseudoControllabilityGramian Ψ B hM hBM hT hΨ w
    (integrableOn_of_memLp_two hu) (integrableOn_quadForm_of_memLp_two M hu)
  rw [directionalMeanShift_def, hwμ_eq] at hcs
  have hcomb : (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2 * ⟪w, VT.toEuclideanLin w⟫ <
      2 * controlEnergy M T u * ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ := by
    calc (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2 * ⟪w, VT.toEuclideanLin w⟫
        = (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2 * ⟪μ, VT⁻¹.toEuclideanLin μ⟫ := by
            rw [hwV_eq]
      _ < ⟪μ, VT⁻¹.toEuclideanLin μ⟫ * ⟪μ, VT⁻¹.toEuclideanLin μ⟫ :=
            mul_lt_mul_of_pos_right hsq_lt hd_pos
      _ = ⟪μ, VT⁻¹.toEuclideanLin μ⟫ ^ 2 := (sq _).symm
      _ ≤ 2 * controlEnergy M T u *
            ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ := hcs
  have hwV_pos : 0 < ⟪w, VT.toEuclideanLin w⟫ := hwV_eq.symm ▸ hd_pos
  have hsnr_pos : 0 < 2 * (⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ /
      ⟪w, VT.toEuclideanLin w⟫) := by positivity
  rw [minControlEnergyFormula_def, reachabilitySNR_def, div_lt_iff₀ hsnr_pos]
  calc (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2
      = (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2 * ⟪w, VT.toEuclideanLin w⟫ /
          ⟪w, VT.toEuclideanLin w⟫ := (mul_div_cancel_right₀ _ hwV_pos.ne').symm
    _ < 2 * controlEnergy M T u * ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ /
          ⟪w, VT.toEuclideanLin w⟫ := div_lt_div_of_pos_right hcomb hwV_pos
    _ = controlEnergy M T u * (2 * (⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ /
          ⟪w, VT.toEuclideanLin w⟫)) := by ring

/-- **Strict multivariate control-energy lower bound for non-halfspace measurable sets
  $A \subseteq \mathbb{R}^n$ (nonsingular $M \succ 0$ form)**. -/
theorem minControlEnergyFormula_lt_controlEnergy_of_not_ae_halfspace
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : M.PosDef) {T : ℝ} (hT : 0 ≤ T) (hΨ : Continuous (fun s ↦ Ψ T s))
    (x₀ : EuclideanSpace ℝ n) {A : Set (EuclideanSpace ℝ n)} (hA : MeasurableSet A)
    {p₀ p₁ : ℝ} (hp₀ : p₀ ∈ Ioo 0 1) (hp₁ : p₁ ∈ Ioo 0 1) (hp₀₁ : p₀ < p₁)
    (hVT : (terminalCovariance Ψ S T).PosDef)
    {u : ℝ → EuclideanSpace ℝ m} (hu : MemLp u 2 (volume.restrict (Icc 0 T)))
    (hwW : 0 < ⟪(terminalCovariance Ψ S T)⁻¹.toEuclideanLin (terminalMeanShift Ψ B T u),
      (controllabilityGramian Ψ B M T).toEuclideanLin
        ((terminalCovariance Ψ S T)⁻¹.toEuclideanLin (terminalMeanShift Ψ B T u))⟫)
    (hbase : (terminalStateLaw Ψ B S T x₀ 0).real A = p₀)
    (hprob : p₁ ≤ (terminalStateLaw Ψ B S T x₀ u).real A)
    (hnot : ∀ a : ℝ, ¬ A =ᵐ[terminalStateLaw Ψ B S T x₀ 0]
      terminalHalfspace
        ((terminalCovariance Ψ S T)⁻¹.toEuclideanLin (terminalMeanShift Ψ B T u)) a) :
    minControlEnergyFormula (controllabilityGramian Ψ B M T) (terminalCovariance Ψ S T)
      ((terminalCovariance Ψ S T)⁻¹.toEuclideanLin (terminalMeanShift Ψ B T u)) p₀ p₁ <
        controlEnergy M T u := by
  obtain ⟨hBM, hW⟩ := posDef_gramian_bridge Ψ B hM T
  rw [← hW] at hwW ⊢
  exact minControlEnergyFormula_lt_controlEnergy_of_not_ae_halfspace_singular
    Ψ B S hM.posSemidef hBM hT hΨ x₀ hA hp₀ hp₁ hp₀₁ hVT hu hwW hbase hprob hnot

end GeneralMeasurableControl
end MultivariateBorell

/-! ## Section 4: Multivariate Terminal Projection Events and Energy Lower Bounds -/

section MultivariateExtremality
variable {n m : Type*} [Fintype n]

/-- The terminal directional projection event
  $A = \{x \in \mathbb{R}^n \mid \langle w, x \rangle \in E\}$. -/
@[expose] def terminalProjectionEvent (w : EuclideanSpace ℝ n) (E : Set ℝ) :
    Set (EuclideanSpace ℝ n) :=
  {x | ⟪w, x⟫ ∈ E}

/-- Unfolding lemma for `terminalProjectionEvent`. -/
theorem terminalProjectionEvent_def (w : EuclideanSpace ℝ n) (E : Set ℝ) :
    terminalProjectionEvent w E = {x | ⟪w, x⟫ ∈ E} := rfl

/-- Membership in `terminalProjectionEvent`. -/
@[simp, grind =] theorem mem_terminalProjectionEvent_iff
    {w x : EuclideanSpace ℝ n} {E : Set ℝ} :
    x ∈ terminalProjectionEvent w E ↔ ⟪w, x⟫ ∈ E := Iff.rfl

/-- For $E = \mathrm{Ici}\,a$, `terminalProjectionEvent w (Ici a)` coincides with
  `terminalHalfspace w a`. -/
@[simp, grind =] theorem terminalProjectionEvent_Ici (w : EuclideanSpace ℝ n) (a : ℝ) :
    terminalProjectionEvent w (Ici a) = terminalHalfspace w a := by
  ext x; simp [terminalProjectionEvent_def, terminalHalfspace_def]

variable [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Under `terminalStateLaw Ψ B S T x₀ u` with $V_T \succeq 0$, the probability of
  `terminalProjectionEvent w E` equals the 1D Gaussian probability of $E$. -/
theorem terminalStateLaw_real_terminalProjectionEvent
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) (T : ℝ)
    (x₀ w : EuclideanSpace ℝ n) {E : Set ℝ} (hE : MeasurableSet E)
    (u : ℝ → EuclideanSpace ℝ m) (hV : (terminalCovariance Ψ S T).PosSemidef) :
    (terminalStateLaw Ψ B S T x₀ u).real (terminalProjectionEvent w E) =
      (gaussianReal (⟪w, (Ψ T 0).toEuclideanLin x₀⟫ + directionalMeanShift Ψ B T w u)
        (⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫).toNNReal).real E := by
  let m_u := (Ψ T 0).toEuclideanLin x₀ + terminalMeanShift Ψ B T u
  let VT := terminalCovariance Ψ S T
  have hpre : terminalProjectionEvent w E = (fun x : EuclideanSpace ℝ n ↦ ⟪w, x⟫) ⁻¹' E := rfl
  have hmap : ((multivariateGaussian m_u VT).map (fun x ↦ ⟪w, x⟫)).real E =
      (terminalStateLaw Ψ B S T x₀ u).real (terminalProjectionEvent w E) := by
    rw [terminalStateLaw_def, hpre, MeasureTheory.map_measureReal_apply (by fun_prop) hE]
  rw [← hmap, TauCeti.Probability.map_inner_multivariateGaussian m_u w hV]
  simp [m_u, inner_add_right, directionalMeanShift_def]

/-- At zero control $u \equiv 0$, the probability of `terminalProjectionEvent w E` equals the
  baseline 1D Gaussian probability of $E$. -/
theorem terminalStateLaw_zero_real_terminalProjectionEvent
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) (T : ℝ)
    (x₀ w : EuclideanSpace ℝ n) {E : Set ℝ} (hE : MeasurableSet E)
    (hV : (terminalCovariance Ψ S T).PosSemidef) :
    (terminalStateLaw Ψ B S T x₀ 0).real (terminalProjectionEvent w E) =
      (gaussianReal ⟪w, (Ψ T 0).toEuclideanLin x₀⟫
        (⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫).toNNReal).real E := by
  rw [terminalStateLaw_real_terminalProjectionEvent Ψ B S T x₀ w hE 0 hV,
    directionalMeanShift_zero, add_zero]

/-- **General projection-event energy lower bound (singular-$M$ Moore–Penrose form)**. -/
theorem minControlEnergyFormula_le_controlEnergy_of_generalProjectionEvent_singular
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : M.PosSemidef) (hBM : B * moorePenrosePseudoInv M * M = B)
    {T : ℝ} (hT : 0 ≤ T) (hΨ : Continuous (fun s ↦ Ψ T s))
    (x₀ w : EuclideanSpace ℝ n) {E : Set ℝ} (hE : MeasurableSet E)
    {p₀ p₁ : ℝ} (hp₀ : p₀ ∈ Ioo 0 1) (hp₁ : p₁ ∈ Ioo 0 1)
    (hV : (terminalCovariance Ψ S T).PosSemidef)
    (hwV : 0 < ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫)
    {u : ℝ → EuclideanSpace ℝ m} (hu : IntegrableOn u (Icc 0 T))
    (huM : IntegrableOn (fun s ↦ ⟪u s, M.toEuclideanLin (u s)⟫) (Icc 0 T))
    (hbase : (terminalStateLaw Ψ B S T x₀ 0).real (terminalProjectionEvent w E) = p₀)
    (hprob : (terminalStateLaw Ψ B S T x₀ u).real (terminalProjectionEvent w E) = p₁) :
    minControlEnergyFormula (pseudoControllabilityGramian Ψ B M T)
      (terminalCovariance Ψ S T) w p₀ p₁ ≤ controlEnergy M T u := by
  let m₀ := ⟪w, (Ψ T 0).toEuclideanLin x₀⟫
  let δ := directionalMeanShift Ψ B T w u
  let VT := terminalCovariance Ψ S T
  let v : ℝ≥0 := (⟪w, VT.toEuclideanLin w⟫).toNNReal
  have hv : v ≠ 0 := by simp only [v, ne_eq, Real.toNNReal_eq_zero, not_le]; exact hwV
  have hv_coe : (v : ℝ) = ⟪w, VT.toEuclideanLin w⟫ := Real.coe_toNNReal _ hwV.le
  have hbase1 : (gaussianReal m₀ v).real E = p₀ := by
    rw [← terminalStateLaw_zero_real_terminalProjectionEvent Ψ B S T x₀ w hE hV, hbase]
  have hprob1 : (gaussianReal (m₀ + δ) v).real E = p₁ := by
    rw [← terminalStateLaw_real_terminalProjectionEvent Ψ B S T x₀ w hE u hV, hprob]
  have hq_abs : |stdNormalQuantile p₁ - stdNormalQuantile p₀| ≤ |δ| / √(v : ℝ) := by
    rw [← hbase1, ← hprob1]
    exact abs_stdNormalQuantile_sub_le_of_gaussianReal_shift m₀ δ hv hE
      (hbase1.symm ▸ hp₀) (hprob1.symm ▸ hp₁)
  have hsqrt_pos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr (hv_coe ▸ hwV)
  have hq_sq : (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2 * ⟪w, VT.toEuclideanLin w⟫ ≤
      δ ^ 2 := by
    have hsq := mul_self_le_mul_self (by positivity) ((le_div_iff₀ hsqrt_pos).mp hq_abs)
    calc (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2 * ⟪w, VT.toEuclideanLin w⟫
        = (|stdNormalQuantile p₁ - stdNormalQuantile p₀| * √(v : ℝ)) *
            (|stdNormalQuantile p₁ - stdNormalQuantile p₀| * √(v : ℝ)) := by
          rw [← sq, mul_pow, sq_abs, Real.sq_sqrt (hv_coe ▸ hwV.le), hv_coe]
      _ ≤ |δ| * |δ| := hsq
      _ = δ ^ 2 := by rw [← sq, sq_abs]
  have hcomb : (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2 * ⟪w, VT.toEuclideanLin w⟫ ≤
      2 * controlEnergy M T u *
        ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ :=
    hq_sq.trans (sq_directionalMeanShift_le_pseudoControllabilityGramian Ψ B hM hBM hT hΨ w hu huM)
  rw [minControlEnergyFormula_def, reachabilitySNR_def]
  have hsnr_pos : 0 < 2 * (⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ /
      ⟪w, VT.toEuclideanLin w⟫) := by positivity
  rw [div_le_iff₀ hsnr_pos]
  calc (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2
      = (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2 *
          ⟪w, VT.toEuclideanLin w⟫ / ⟪w, VT.toEuclideanLin w⟫ :=
        (mul_div_cancel_right₀ _ hwV.ne').symm
    _ ≤ 2 * controlEnergy M T u *
          ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ /
          ⟪w, VT.toEuclideanLin w⟫ := by gcongr
    _ = controlEnergy M T u *
          (2 * (⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ /
            ⟪w, VT.toEuclideanLin w⟫)) := by ring

/-- **General projection-event energy lower bound (nonsingular $M \succ 0$ form)**. -/
theorem minControlEnergyFormula_le_controlEnergy_of_generalProjectionEvent
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : M.PosDef) {T : ℝ} (hT : 0 ≤ T) (hΨ : Continuous (fun s ↦ Ψ T s))
    (x₀ w : EuclideanSpace ℝ n) {E : Set ℝ} (hE : MeasurableSet E)
    {p₀ p₁ : ℝ} (hp₀ : p₀ ∈ Ioo 0 1) (hp₁ : p₁ ∈ Ioo 0 1)
    (hV : (terminalCovariance Ψ S T).PosSemidef)
    (hwV : 0 < ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (controllabilityGramian Ψ B M T).toEuclideanLin w⟫)
    {u : ℝ → EuclideanSpace ℝ m} (hu : IntegrableOn u (Icc 0 T))
    (huM : IntegrableOn (fun s ↦ ⟪u s, M.toEuclideanLin (u s)⟫) (Icc 0 T))
    (hbase : (terminalStateLaw Ψ B S T x₀ 0).real (terminalProjectionEvent w E) = p₀)
    (hprob : (terminalStateLaw Ψ B S T x₀ u).real (terminalProjectionEvent w E) = p₁) :
    minControlEnergyFormula (controllabilityGramian Ψ B M T)
      (terminalCovariance Ψ S T) w p₀ p₁ ≤ controlEnergy M T u := by
  obtain ⟨hBM, hW⟩ := posDef_gramian_bridge Ψ B hM T
  rw [← hW] at hwW ⊢
  exact minControlEnergyFormula_le_controlEnergy_of_generalProjectionEvent_singular
    Ψ B S hM.posSemidef hBM hT hΨ x₀ w hE hp₀ hp₁ hV hwV hwW hu huM hbase hprob

/-- **Strict energy lower bound for non-halfspace projection events (singular-$M$ form)**. -/
theorem minControlEnergyFormula_lt_controlEnergy_of_nonHalfspaceProjectionEvent_singular
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : M.PosSemidef) (hBM : B * moorePenrosePseudoInv M * M = B)
    {T : ℝ} (hT : 0 ≤ T) (hΨ : Continuous (fun s ↦ Ψ T s))
    (x₀ w : EuclideanSpace ℝ n) {E : Set ℝ} (hE : MeasurableSet E)
    {p₀ p₁ : ℝ} (hp₀ : p₀ ∈ Ioo 0 1) (hp₁ : p₁ ∈ Ioo 0 1) (hp₀₁ : p₀ < p₁)
    (hV : (terminalCovariance Ψ S T).PosSemidef)
    (hwV : 0 < ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫)
    {u : ℝ → EuclideanSpace ℝ m} (hu : IntegrableOn u (Icc 0 T))
    (huM : IntegrableOn (fun s ↦ ⟪u s, M.toEuclideanLin (u s)⟫) (Icc 0 T))
    (hδ : 0 ≤ directionalMeanShift Ψ B T w u)
    (hbase : (terminalStateLaw Ψ B S T x₀ 0).real (terminalProjectionEvent w E) = p₀)
    (hdiff : gaussianReal ⟪w, (Ψ T 0).toEuclideanLin x₀⟫
      (⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫).toNNReal
      (E \ Ici (halfspaceThreshold ⟪w, (Ψ T 0).toEuclideanLin x₀⟫
        (⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫).toNNReal p₀)) ≠ 0)
    (hprob : p₁ ≤ (terminalStateLaw Ψ B S T x₀ u).real (terminalProjectionEvent w E)) :
    minControlEnergyFormula (pseudoControllabilityGramian Ψ B M T)
      (terminalCovariance Ψ S T) w p₀ p₁ < controlEnergy M T u := by
  let m₀ := ⟪w, (Ψ T 0).toEuclideanLin x₀⟫
  let δ := directionalMeanShift Ψ B T w u
  let VT := terminalCovariance Ψ S T
  let v : ℝ≥0 := (⟪w, VT.toEuclideanLin w⟫).toNNReal
  have hv : v ≠ 0 := by simp only [v, ne_eq, Real.toNNReal_eq_zero, not_le]; exact hwV
  have hv_coe : (v : ℝ) = ⟪w, VT.toEuclideanLin w⟫ := Real.coe_toNNReal _ hwV.le
  have hbase1 : (gaussianReal m₀ v).real E = p₀ := by
    rw [← terminalStateLaw_zero_real_terminalProjectionEvent Ψ B S T x₀ w hE hV, hbase]
  have hprob1 : p₁ ≤ (gaussianReal (m₀ + δ) v).real E := by
    rw [← terminalStateLaw_real_terminalProjectionEvent Ψ B S T x₀ w hE u hV]; exact hprob
  have hlt_shift := lt_shift_of_gaussianReal_shift_prob_ge_of_diff_pos m₀ hv hδ hE hp₀ hp₁ hp₀₁
    hbase1 hdiff hprob1
  have hq_pos : 0 < stdNormalQuantile p₁ - stdNormalQuantile p₀ :=
    sub_pos.mpr (strictMonoOn_stdNormalQuantile hp₀ hp₁ hp₀₁)
  have hsqrt_pos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr (hv_coe ▸ hwV)
  have hsq_lt : (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2 * ⟪w, VT.toEuclideanLin w⟫ <
      δ ^ 2 := by
    have hmul := mul_self_lt_mul_self (by positivity) hlt_shift
    calc (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2 * ⟪w, VT.toEuclideanLin w⟫
        = (√(v : ℝ) * (stdNormalQuantile p₁ - stdNormalQuantile p₀)) *
            (√(v : ℝ) * (stdNormalQuantile p₁ - stdNormalQuantile p₀)) := by
          rw [← sq, mul_pow, Real.sq_sqrt (hv_coe ▸ hwV.le), hv_coe, mul_comm]
      _ < δ * δ := hmul
      _ = δ ^ 2 := (sq δ).symm
  have hcomb : (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2 * ⟪w, VT.toEuclideanLin w⟫ <
      2 * controlEnergy M T u *
        ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ :=
    hsq_lt.trans_le
      (sq_directionalMeanShift_le_pseudoControllabilityGramian Ψ B hM hBM hT hΨ w hu huM)
  rw [minControlEnergyFormula_def, reachabilitySNR_def]
  have hsnr_pos : 0 < 2 * (⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ /
      ⟪w, VT.toEuclideanLin w⟫) := by positivity
  rw [div_lt_iff₀ hsnr_pos]
  calc (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2
      = (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2 *
          ⟪w, VT.toEuclideanLin w⟫ / ⟪w, VT.toEuclideanLin w⟫ :=
        (mul_div_cancel_right₀ _ hwV.ne').symm
    _ < 2 * controlEnergy M T u *
          ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ /
          ⟪w, VT.toEuclideanLin w⟫ := div_lt_div_of_pos_right hcomb hwV
    _ = controlEnergy M T u *
          (2 * (⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ /
            ⟪w, VT.toEuclideanLin w⟫)) := by ring

/-- **Strict energy lower bound for non-halfspace projection events (nonsingular $M \succ 0$
  form)**. -/
theorem minControlEnergyFormula_lt_controlEnergy_of_nonHalfspaceProjectionEvent
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : M.PosDef) {T : ℝ} (hT : 0 ≤ T) (hΨ : Continuous (fun s ↦ Ψ T s))
    (x₀ w : EuclideanSpace ℝ n) {E : Set ℝ} (hE : MeasurableSet E)
    {p₀ p₁ : ℝ} (hp₀ : p₀ ∈ Ioo 0 1) (hp₁ : p₁ ∈ Ioo 0 1) (hp₀₁ : p₀ < p₁)
    (hV : (terminalCovariance Ψ S T).PosSemidef)
    (hwV : 0 < ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (controllabilityGramian Ψ B M T).toEuclideanLin w⟫)
    {u : ℝ → EuclideanSpace ℝ m} (hu : IntegrableOn u (Icc 0 T))
    (huM : IntegrableOn (fun s ↦ ⟪u s, M.toEuclideanLin (u s)⟫) (Icc 0 T))
    (hδ : 0 ≤ directionalMeanShift Ψ B T w u)
    (hbase : (terminalStateLaw Ψ B S T x₀ 0).real (terminalProjectionEvent w E) = p₀)
    (hdiff : gaussianReal ⟪w, (Ψ T 0).toEuclideanLin x₀⟫
      (⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫).toNNReal
      (E \ Ici (halfspaceThreshold ⟪w, (Ψ T 0).toEuclideanLin x₀⟫
        (⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫).toNNReal p₀)) ≠ 0)
    (hprob : p₁ ≤ (terminalStateLaw Ψ B S T x₀ u).real (terminalProjectionEvent w E)) :
    minControlEnergyFormula (controllabilityGramian Ψ B M T)
      (terminalCovariance Ψ S T) w p₀ p₁ < controlEnergy M T u := by
  obtain ⟨hBM, hW⟩ := posDef_gramian_bridge Ψ B hM T
  rw [← hW] at hwW ⊢
  exact minControlEnergyFormula_lt_controlEnergy_of_nonHalfspaceProjectionEvent_singular
    Ψ B S hM.posSemidef hBM hT hΨ x₀ w hE hp₀ hp₁ hp₀₁ hV hwV hwW hu huM hδ hbase hdiff hprob

end MultivariateExtremality

end Papers.arxiv_2510_17945
