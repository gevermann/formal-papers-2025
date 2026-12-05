module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiming Guo, Ayush Bhandari, "USF Spectral
   Estimation: Prevalence of Gaussian Cramér-Rao Bounds Despite Modulo Folding",
   arXiv:2505.03098 (v1), https://arxiv.org/abs/2505.03098. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Basic
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Statistical Modelling of Modulo Residue and Hybrid Gaussian-Bernoulli Noise

This module formalizes Proof Boxes 1–2 of Theorem 1 from `arXiv:2505.03098v1`
("USF Spectral Estimation: Prevalence of Gaussian Cramér-Rao Bounds Despite Modulo Folding" by
Ruiming Guo and Ayush Bhandari, Section III, lines 499–572):

1. **Impulsive Residue & Hybrid Gaussian-Bernoulli Mixture (`\eqref{eq:Bernoulli}`, Proof
   Boxes 1–2, lines 526–564)**:
   - Differenced thermal noise variance `noiseDiffVar σ = 2 * σ ^ 2`, probabilistic derivation
     `hasLaw_sub_gaussianReal` of `\overline{w}[n] = w[n+1] - w[n] \sim \mathcal{N}(0, 2\sigma^2)`
     for independent `w[n], w[n+1] \sim \mathcal{N}(0, \sigma^2)`, PDF `noiseDiffPDF`, and CDF
     `noiseDiffCDF`.
   - Three-point Bernoulli impulsive residue PMF `impulsePMF`, CDF `impulseCDF`, measure
     `impulseMeasure` on `{-2\lambda, 0, 2\lambda}` with weights `(q, 1 - p - q, p)`, and
     measure-theoretic CDF identification `impulseMeasure_real_Iic`.
   - Canonical three-component Gaussian mixture carrier `hybridNoiseMeasure` via
     `TauCeti.Probability.gaussianMixtureMeasure`, measure-theoretic convolution law
     `hasLaw_add_eq_hybridNoiseMeasure`, measure-theoretic CDF law `prob_add_le_eq_hybridNoiseCDF`,
     pointwise identification with `hybridNoisePDF` and `hybridNoiseCDF`, convolution identity
     `(p_{\overline{w}} * \mathsf{F}_{\overline{\varepsilon}_g})(v) = \mathsf{F}_V(v)`, and
     derivative identity `d\mathsf{F}_V / dv = \mathsf{p}_V(v)`.
2. **Closed-Form `L^2(\mathbb{R})` PDF Approximation Error (`\eqref{eq:MSE}`, Proof Box 2,
   lines 565–572)**: exact closed form for `\EuScript{E}_2(p_v, p_X)` when `p = q`,
   nonnegativity, boundary values, and global bound `6 p^2 / (2\sqrt{2\pi}\sigma)`.
-/

@[expose] public section

namespace Papers.arxiv_2505_03098

open MeasureTheory ProbabilityTheory Filter Asymptotics Set Real
open scoped Topology NNReal

/-! ### Proof Boxes 1 & 2: Impulsive Residue and Hybrid Gaussian-Bernoulli Noise -/

/-- Variance `2\sigma^2` of the first-order differenced thermal noise
`\overline{w}[n] = w[n+1] - w[n] \sim \mathcal{N}(0, 2\sigma^2)` for IID
`w[n] \sim \mathcal{N}(0, \sigma^2)` (Proof Box 2, line 543). -/
noncomputable def noiseDiffVar (σ : ℝ) : ℝ≥0 := ⟨2 * σ ^ 2, by positivity⟩

@[simp]
theorem coe_noiseDiffVar (σ : ℝ) : ((noiseDiffVar σ : ℝ≥0) : ℝ) = 2 * σ ^ 2 := rfl

theorem noiseDiffVar_ne_zero {σ : ℝ} (hσ : σ ≠ 0) : noiseDiffVar σ ≠ 0 :=
  fun h ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 hσ)
    (by simpa [coe_noiseDiffVar] using congrArg NNReal.toReal h)

/-- Probabilistic derivation of `\overline{w}[n] = w[n+1] - w[n] \sim \mathcal{N}(0, 2\sigma^2)`
for independent `w[n], w[n+1] \sim \mathcal{N}(0, \sigma^2)` (Proof Box 2, line 543). -/
theorem hasLaw_sub_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} {W₁ W₂ : Ω → ℝ}
    (hIndep : IndepFun W₂ W₁ P)
    (hW₁ : HasLaw W₁ (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hW₂ : HasLaw W₂ (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ W₂ ω - W₁ ω) (gaussianReal 0 (noiseDiffVar σ)) P := by
  have hNeg : HasLaw (-W₁) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
    simpa only [neg_zero] using ProbabilityTheory.gaussianReal_neg hW₁
  have hIndepNeg : IndepFun W₂ (-W₁) P := hIndep.comp measurable_id measurable_neg
  have hMap := ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun hIndepNeg hW₂ hNeg
  have hVar : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) + (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) = noiseDiffVar σ := by
    apply NNReal.eq; change σ ^ 2 + σ ^ 2 = 2 * σ ^ 2; ring
  have hEq : (W₂ + -W₁) = fun ω ↦ W₂ ω - W₁ ω := funext fun ω ↦ (sub_eq_add_neg _ _).symm
  rw [hEq, add_zero] at hMap
  exact ⟨hW₂.aemeasurable.sub hW₁.aemeasurable, hMap.trans (congrArg (gaussianReal 0) hVar)⟩

/-- Probability density function `\mathsf{p}_X(v)` of the differenced Gaussian thermal noise
`\overline{w}[n] \sim \mathcal{N}(0, 2\sigma^2)` (Proof Box 2, line 543). -/
noncomputable def noiseDiffPDF (σ v : ℝ) : ℝ := gaussianPDFReal 0 (noiseDiffVar σ) v

/-- Explicit closed form of `\mathsf{p}_X(v)` for `0 < \sigma`:
`\mathsf{p}_X(v) = (2\sqrt{\pi}\sigma)^{-1} \exp(-v^2 / (4\sigma^2))` (Proof Box 2, line 543
and line 591). -/
theorem noiseDiffPDF_eq {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    noiseDiffPDF σ v = (2 * Real.sqrt Real.pi * σ)⁻¹ * Real.exp (-v ^ 2 / (4 * σ ^ 2)) := by
  unfold noiseDiffPDF gaussianPDFReal
  rw [coe_noiseDiffVar, sub_zero,
    show 2 * Real.pi * (2 * σ ^ 2) = (2 * σ) ^ 2 * Real.pi by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
    show -v ^ 2 / (2 * (2 * σ ^ 2)) = -v ^ 2 / (4 * σ ^ 2) by ring]
  ring_nf

theorem noiseDiffPDF_nonneg (σ v : ℝ) : 0 ≤ noiseDiffPDF σ v :=
  gaussianPDFReal_nonneg 0 (noiseDiffVar σ) v

theorem noiseDiffPDF_pos {σ : ℝ} (hσ : 0 < σ) (v : ℝ) : 0 < noiseDiffPDF σ v :=
  gaussianPDFReal_pos 0 (noiseDiffVar σ) v (noiseDiffVar_ne_zero hσ.ne')

theorem noiseDiffPDF_neg (σ v : ℝ) : noiseDiffPDF σ (-v) = noiseDiffPDF σ v :=
  TauCeti.Probability.gaussianPDFReal_zero_neg (noiseDiffVar σ) v

theorem continuous_noiseDiffPDF (σ : ℝ) : Continuous (noiseDiffPDF σ) := by
  unfold noiseDiffPDF gaussianPDFReal; fun_prop

theorem integrable_noiseDiffPDF (σ : ℝ) : Integrable (noiseDiffPDF σ) :=
  integrable_gaussianPDFReal 0 (noiseDiffVar σ)

theorem integral_noiseDiffPDF_eq_one {σ : ℝ} (hσ : 0 < σ) :
    (∫ v : ℝ, noiseDiffPDF σ v) = 1 :=
  integral_gaussianPDFReal_eq_one 0 (noiseDiffVar_ne_zero hσ.ne')

/-- Cumulative distribution function `\mathsf{F}_X(v) = \int_{-\infty}^v \mathsf{p}_X(t) \, dt`
of the differenced Gaussian thermal noise `\overline{w}[n] \sim \mathcal{N}(0, 2\sigma^2)`
(Proof Box 2, lines 545–557). -/
noncomputable def noiseDiffCDF (σ v : ℝ) : ℝ := ∫ t in Set.Iic v, noiseDiffPDF σ t

/-- Closed-form expression of `\mathsf{F}_X(v)` in terms of `\mathrm{erf}` for `0 < \sigma`. -/
theorem noiseDiffCDF_eq_erf {σ : ℝ} (hσ : 0 < σ) (v : ℝ) :
    noiseDiffCDF σ v = (1 + TauCeti.Real.erf (v / (2 * σ))) / 2 := by
  unfold noiseDiffCDF noiseDiffPDF
  rw [TauCeti.Probability.integral_Iic_gaussianPDFReal 0 (noiseDiffVar_ne_zero hσ.ne') v,
    sub_zero, coe_noiseDiffVar, show (2 : ℝ) * (2 * σ ^ 2) = (2 * σ) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

/-- Heaviside unit step function `u(z) = \mathbf{1}_{[0, \infty)}(z)` used in the CDF of the
impulsive modulo residue (Proof Box 2, line 553). -/
noncomputable def unitStep (z : ℝ) : ℝ := if 0 ≤ z then 1 else 0

theorem unitStep_nonneg (z : ℝ) : 0 ≤ unitStep z := by
  unfold unitStep; split_ifs <;> norm_num

/-- Three-point impulsive residue PMF `\mathbb{P}(\overline{\varepsilon}_g[n] = z)` from
`\eqref{eq:Bernoulli}` (Proof Box 1, line 535), taking values `p` at `2\lambda`, `q` at
`-2\lambda`, and `1 - (p + q)` at `0` when `\lambda > 0`. -/
noncomputable def impulsePMF (lam p q z : ℝ) : ℝ :=
  (if z = 2 * lam then p else 0) +
    (if z = -2 * lam then q else 0) +
    (if z = 0 then 1 - (p + q) else 0)

/-- The three-point impulsive residue weights sum to `1` across `{-2\lambda, 0, 2\lambda}`
for `\lambda \ne 0` (`\eqref{eq:Bernoulli}`, line 535). -/
theorem impulsePMF_sum_support {lam : ℝ} (hlam : lam ≠ 0) (p q : ℝ) :
    impulsePMF lam p q (-2 * lam) + impulsePMF lam p q 0 + impulsePMF lam p q (2 * lam) = 1 := by
  have h1 : (-2 * lam : ℝ) ≠ 2 * lam := fun h ↦ hlam (by linarith)
  have h2 : (-2 * lam : ℝ) ≠ 0 := fun h ↦ hlam (by linarith)
  have h3 : (2 * lam : ℝ) ≠ 0 := fun h ↦ hlam (by linarith)
  simp only [impulsePMF, h1, h1.symm, h2, h2.symm, h3, h3.symm, ↓reduceIte]
  ring

/-- Cumulative distribution function `\mathsf{F}_{\overline{\varepsilon}_g}(z)` of the impulsive
residue `\overline{\varepsilon}_g[n]` (Proof Box 2, line 553):
`\mathsf{F}_{\overline{\varepsilon}_g}(z) = q u(z + 2\lambda) + (1 - p - q) u(z) +
  p u(z - 2\lambda)`. -/
noncomputable def impulseCDF (lam p q z : ℝ) : ℝ :=
  q * unitStep (z + 2 * lam) + (1 - p - q) * unitStep z + p * unitStep (z - 2 * lam)

/-- Cumulative distribution function `\mathsf{F}_V(v)` of the hybrid Gaussian-Bernoulli noise
`v[n] = \overline{\varepsilon}_g[n] + \overline{w}[n]` (Proof Box 2, line 557). -/
noncomputable def hybridNoiseCDF (lam σ p q v : ℝ) : ℝ :=
  q * noiseDiffCDF σ (v + 2 * lam) + (1 - p - q) * noiseDiffCDF σ v +
    p * noiseDiffCDF σ (v - 2 * lam)

/-- Probability density function `\mathsf{p}_V(v)` of the hybrid Gaussian-Bernoulli noise
`v[n] = \overline{\varepsilon}_g[n] + \overline{w}[n]` (Proof Box 2, line 561). -/
noncomputable def hybridNoisePDF (lam σ p q v : ℝ) : ℝ :=
  q * noiseDiffPDF σ (v + 2 * lam) + (1 - p - q) * noiseDiffPDF σ v +
    p * noiseDiffPDF σ (v - 2 * lam)

private theorem noiseDiffPDF_mul_unitStep_sub_eq_indicator (σ w : ℝ) :
    (fun x : ℝ ↦ noiseDiffPDF σ x * unitStep (w - x)) =
      (Set.Iic w).indicator (noiseDiffPDF σ) := by
  ext x
  simp only [unitStep, sub_nonneg, Set.indicator, Set.mem_Iic]
  split_ifs <;> ring

private theorem integrable_noiseDiffPDF_mul_unitStep_sub (σ w : ℝ) :
    Integrable (fun x : ℝ ↦ noiseDiffPDF σ x * unitStep (w - x)) := by
  rw [noiseDiffPDF_mul_unitStep_sub_eq_indicator]
  exact (integrable_noiseDiffPDF σ).indicator measurableSet_Iic

private theorem integral_noiseDiffPDF_mul_unitStep_sub (σ w : ℝ) :
    (∫ x : ℝ, noiseDiffPDF σ x * unitStep (w - x)) = noiseDiffCDF σ w := by
  rw [noiseDiffPDF_mul_unitStep_sub_eq_indicator,
    MeasureTheory.integral_indicator measurableSet_Iic]
  rfl

/-- Convolution identity `(p_{\overline{w}} * \mathsf{F}_{\overline{\varepsilon}_g})(v) =
\mathsf{F}_V(v)` deriving the hybrid noise CDF from the convolution of the differenced Gaussian
PDF and the impulsive residue step CDF (Proof Box 2, lines 549–558). -/
theorem convolution_noiseDiffPDF_impulseCDF (lam σ p q v : ℝ) :
    (∫ x : ℝ, noiseDiffPDF σ x * impulseCDF lam p q (v - x)) =
      hybridNoiseCDF lam σ p q v := by
  have h_expand : (fun x : ℝ ↦ noiseDiffPDF σ x * impulseCDF lam p q (v - x)) =
      fun x : ℝ ↦
        (q * (noiseDiffPDF σ x * unitStep ((v + 2 * lam) - x)) +
          (1 - p - q) * (noiseDiffPDF σ x * unitStep (v - x))) +
        p * (noiseDiffPDF σ x * unitStep ((v - 2 * lam) - x)) := by
    ext x
    unfold impulseCDF
    rw [show v - x + 2 * lam = (v + 2 * lam) - x by ring,
      show v - x - 2 * lam = (v - 2 * lam) - x by ring]
    ring
  have hi1 := (integrable_noiseDiffPDF_mul_unitStep_sub σ (v + 2 * lam)).const_mul q
  have hi2 := (integrable_noiseDiffPDF_mul_unitStep_sub σ v).const_mul (1 - p - q)
  have hi12 : Integrable (fun x : ℝ ↦
      q * (noiseDiffPDF σ x * unitStep ((v + 2 * lam) - x)) +
      (1 - p - q) * (noiseDiffPDF σ x * unitStep (v - x))) := hi1.add hi2
  have hi3 := (integrable_noiseDiffPDF_mul_unitStep_sub σ (v - 2 * lam)).const_mul p
  rw [h_expand, integral_add hi12 hi3, integral_add hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_noiseDiffPDF_mul_unitStep_sub, integral_noiseDiffPDF_mul_unitStep_sub,
    integral_noiseDiffPDF_mul_unitStep_sub]
  rfl

/-- Increment identity for the differenced Gaussian CDF:
`\int_a^b \mathsf{p}_X(v) \, dv = \mathsf{F}_X(b) - \mathsf{F}_X(a)`. -/
theorem intervalIntegral_noiseDiffPDF (σ a b : ℝ) :
    (∫ v in a..b, noiseDiffPDF σ v) = noiseDiffCDF σ b - noiseDiffCDF σ a := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, this b a (le_of_not_ge hab)]; ring
  rw [intervalIntegral.integral_of_le hab]
  unfold noiseDiffCDF
  rw [← Set.Iic_union_Ioc_eq_Iic hab,
    MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc (le_refl a)) measurableSet_Ioc
      (integrable_noiseDiffPDF σ).integrableOn (integrable_noiseDiffPDF σ).integrableOn]
  ring

/-- The derivative of the differenced Gaussian CDF `\mathsf{F}_X` is `\mathsf{p}_X` everywhere
on `\mathbb{R}`. -/
theorem hasDerivAt_noiseDiffCDF (σ v : ℝ) :
    HasDerivAt (noiseDiffCDF σ) (noiseDiffPDF σ v) v := by
  have h_eq : noiseDiffCDF σ =
      fun s : ℝ ↦ noiseDiffCDF σ 0 + ∫ t in (0 : ℝ)..s, noiseDiffPDF σ t := by
    ext s; rw [intervalIntegral_noiseDiffPDF]; ring
  rw [h_eq]
  have hint := integrable_noiseDiffPDF σ
  exact (intervalIntegral.integral_hasDerivAt_right hint.intervalIntegrable
    hint.aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_noiseDiffPDF σ).continuousAt).const_add (noiseDiffCDF σ 0)

/-- Derivative identity `\frac{d\mathsf{F}_V}{dv}(v) = \mathsf{p}_V(v)` for the hybrid
Gaussian-Bernoulli noise distribution (Proof Box 2, line 561). -/
theorem hasDerivAt_hybridNoiseCDF (lam σ p q v : ℝ) :
    HasDerivAt (hybridNoiseCDF lam σ p q) (hybridNoisePDF lam σ p q v) v := by
  unfold hybridNoiseCDF hybridNoisePDF
  have h1 : HasDerivAt (fun x : ℝ ↦ noiseDiffCDF σ (x + 2 * lam))
      (noiseDiffPDF σ (v + 2 * lam)) v := by
    have h := HasDerivAt.comp v (hasDerivAt_noiseDiffCDF σ (v + 2 * lam))
      ((hasDerivAt_id' v).add_const (2 * lam))
    rw [mul_one] at h; exact h
  have h3 : HasDerivAt (fun x : ℝ ↦ noiseDiffCDF σ (x - 2 * lam))
      (noiseDiffPDF σ (v - 2 * lam)) v := by
    have h := HasDerivAt.comp v (hasDerivAt_noiseDiffCDF σ (v - 2 * lam))
      ((hasDerivAt_id' v).sub_const (2 * lam))
    rw [mul_one] at h; exact h
  exact ((h1.const_mul q).add ((hasDerivAt_noiseDiffCDF σ v).const_mul (1 - p - q))).add
    (h3.const_mul p)

/-- Fundamental theorem of calculus for the hybrid noise PDF and CDF:
`\int_a^b \mathsf{p}_V(v) \, dv = \mathsf{F}_V(b) - \mathsf{F}_V(a)` (Proof Box 2, line 561). -/
theorem intervalIntegral_hybridNoisePDF (lam σ p q a b : ℝ) :
    (∫ v in a..b, hybridNoisePDF lam σ p q v) =
      hybridNoiseCDF lam σ p q b - hybridNoiseCDF lam σ p q a := by
  have hcont : Continuous (hybridNoisePDF lam σ p q) := by
    unfold hybridNoisePDF
    have hc := continuous_noiseDiffPDF σ
    exact ((continuous_const.mul (hc.comp (continuous_id.add continuous_const))).add
      (continuous_const.mul hc)).add
      (continuous_const.mul (hc.comp (continuous_id.sub continuous_const)))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ ↦ hasDerivAt_hybridNoiseCDF lam σ p q v) (hcont.intervalIntegrable a b)

/-- The hybrid Gaussian-Bernoulli mixture PDF `\mathsf{p}_V(v)` is nonnegative whenever
`0 \le p`, `0 \le q`, and `p + q \le 1` (Proof Box 1 & 2, lines 535–563). -/
theorem hybridNoisePDF_nonneg (lam σ : ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) (v : ℝ) :
    0 ≤ hybridNoisePDF lam σ p q v := by
  unfold hybridNoisePDF
  have : 0 ≤ 1 - p - q := by linarith
  have := noiseDiffPDF_nonneg σ (v + 2 * lam)
  have := noiseDiffPDF_nonneg σ v
  have := noiseDiffPDF_nonneg σ (v - 2 * lam)
  positivity

/-- The hybrid Gaussian-Bernoulli mixture PDF `\mathsf{p}_V(v)` integrates to `1` over `\mathbb{R}`
for `0 < \sigma` (Proof Box 2, lines 561–564). -/
theorem integral_hybridNoisePDF_eq_one (lam : ℝ) {σ : ℝ} (hσ : 0 < σ) (p q : ℝ) :
    (∫ v : ℝ, hybridNoisePDF lam σ p q v) = 1 := by
  unfold hybridNoisePDF
  have hi1 := ((integrable_noiseDiffPDF σ).comp_add_right (2 * lam)).const_mul q
  have hi2 := (integrable_noiseDiffPDF σ).const_mul (1 - p - q)
  have hi12 : Integrable (fun v : ℝ ↦
      q * noiseDiffPDF σ (v + 2 * lam) + (1 - p - q) * noiseDiffPDF σ v) := hi1.add hi2
  have hi3 := ((integrable_noiseDiffPDF σ).comp_sub_right (2 * lam)).const_mul p
  rw [integral_add hi12 hi3, integral_add hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add_right_eq_self (noiseDiffPDF σ) (2 * lam),
    integral_sub_right_eq_self (noiseDiffPDF σ) (2 * lam),
    integral_noiseDiffPDF_eq_one hσ]
  ring

/-! ### Canonical Gaussian Mixture Carrier and Measure-Theoretic Convolution Law -/

/-- Three-component standard simplex weights `(q, 1 - p - q, p)` on `Fin 3` for the impulsive
modulo residue `\overline{\varepsilon}_g[n]` (`\eqref{eq:Bernoulli}`, Proof Box 1, line 535). -/
noncomputable def impulseSimplex (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    Convexity.StdSimplex ℝ≥0 (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![⟨q, hq⟩, ⟨1 - p - q, by linarith⟩, ⟨p, hp⟩]
  nonneg := fun _ ↦ zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
    apply NNReal.eq; change q + (1 - p - q) + p = 1; ring

@[simp]
theorem impulseSimplex_weights_zero (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    (impulseSimplex p q hp hq hpq).weights 0 = ⟨q, hq⟩ := rfl

@[simp]
theorem impulseSimplex_weights_one (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    (impulseSimplex p q hp hq hpq).weights 1 = ⟨1 - p - q, by linarith⟩ := rfl

@[simp]
theorem impulseSimplex_weights_two (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    (impulseSimplex p q hp hq hpq).weights 2 = ⟨p, hp⟩ := rfl

/-- Component means `(-2\lambda, 0, 2\lambda)` of the three-component hybrid Gaussian-Bernoulli
noise mixture (Proof Box 2, line 561). -/
noncomputable def hybridNoiseMeans (lam : ℝ) : Fin 3 → ℝ := ![-2 * lam, 0, 2 * lam]

/-- Canonical three-component Gaussian mixture measure for the hybrid Gaussian-Bernoulli noise
`v[n] = \overline{\varepsilon}_g[n] + \overline{w}[n]` (Proof Box 2, lines 557–564). -/
noncomputable def hybridNoiseMeasure (lam σ p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) : Measure ℝ :=
  TauCeti.Probability.gaussianMixtureMeasure (impulseSimplex p q hp hq hpq)
    (hybridNoiseMeans lam) (fun _ ↦ noiseDiffVar σ)

/-- The hybrid noise PDF `\mathsf{p}_V(v)` coincides pointwise with the canonical
`TauCeti.Probability.gaussianMixturePDFReal` of `hybridNoiseMeasure` (Proof Box 2,
lines 561–564). -/
theorem hybridNoisePDF_eq_gaussianMixturePDFReal (lam σ : ℝ) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (v : ℝ) :
    hybridNoisePDF lam σ p q v =
      TauCeti.Probability.gaussianMixturePDFReal (impulseSimplex p q hp hq hpq)
        (hybridNoiseMeans lam) (fun _ ↦ noiseDiffVar σ) v := by
  rw [TauCeti.Probability.gaussianMixturePDFReal_def, Fin.sum_univ_three]
  simp only [impulseSimplex_weights_zero, impulseSimplex_weights_one,
    impulseSimplex_weights_two, hybridNoiseMeans, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, hybridNoisePDF, noiseDiffPDF]
  have hneg : gaussianPDFReal 0 (noiseDiffVar σ) (v + 2 * lam) =
      gaussianPDFReal (-2 * lam) (noiseDiffVar σ) v := by
    simpa [sub_neg_eq_add] using gaussianPDFReal_sub (μ := 0) (v := noiseDiffVar σ) v (-2 * lam)
  have hpos : gaussianPDFReal 0 (noiseDiffVar σ) (v - 2 * lam) =
      gaussianPDFReal (2 * lam) (noiseDiffVar σ) v := by
    simpa using gaussianPDFReal_sub (μ := 0) (v := noiseDiffVar σ) v (2 * lam)
  rw [hneg, hpos]; rfl

/-- For `0 < \sigma`, the distribution function of `hybridNoiseMeasure` on `(-\infty, v]` equals
`ENNReal.ofReal (hybridNoiseCDF lam σ p q v)` (Proof Box 2, line 557). -/
theorem hybridNoiseMeasure_Iic_eq_ofReal_hybridNoiseCDF (lam : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) (v : ℝ) :
    hybridNoiseMeasure lam σ p q hp hq hpq (Set.Iic v) =
      ENNReal.ofReal (hybridNoiseCDF lam σ p q v) := by
  have hcomp (m : ℝ) :
      gaussianReal m (noiseDiffVar σ) (Set.Iic v) = ENNReal.ofReal (noiseDiffCDF σ (v - m)) := by
    rw [show gaussianReal m (noiseDiffVar σ) = (gaussianReal 0 (noiseDiffVar σ)).map (m + ·) by
        rw [gaussianReal_map_const_add, zero_add],
      Measure.map_apply (measurable_const_add m) measurableSet_Iic,
      show (m + ·) ⁻¹' Set.Iic v = Set.Iic (v - m) by ext x; simp [le_sub_iff_add_le'],
      gaussianReal_apply_eq_integral 0 (noiseDiffVar_ne_zero hσ.ne') (Set.Iic (v - m))]
    rfl
  have hcdf_nn (w : ℝ) : 0 ≤ noiseDiffCDF σ w :=
    setIntegral_nonneg measurableSet_Iic fun x _ ↦ noiseDiffPDF_nonneg σ x
  unfold hybridNoiseMeasure hybridNoiseCDF
  rw [TauCeti.Probability.gaussianMixtureMeasure_def, Fin.sum_univ_three]
  simp only [add_apply, smul_apply, smul_eq_mul, impulseSimplex_weights_zero,
    impulseSimplex_weights_one, impulseSimplex_weights_two, hybridNoiseMeans,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hcomp, sub_zero]
  have h1pq : 0 ≤ 1 - p - q := by linarith
  rw [show v - -2 * lam = v + 2 * lam by ring]
  change ENNReal.ofNNReal (NNReal.mk q hq) * ENNReal.ofReal (noiseDiffCDF σ (v + 2 * lam)) +
      ENNReal.ofNNReal (NNReal.mk (1 - p - q) h1pq) * ENNReal.ofReal (noiseDiffCDF σ v) +
      ENNReal.ofNNReal (NNReal.mk p hp) * ENNReal.ofReal (noiseDiffCDF σ (v - 2 * lam)) = _
  rw [← ENNReal.ofReal_eq_coe_nnreal hq, ← ENNReal.ofReal_eq_coe_nnreal h1pq,
    ← ENNReal.ofReal_eq_coe_nnreal hp, ← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_mul h1pq,
    ← ENNReal.ofReal_mul hp,
    ← ENNReal.ofReal_add (mul_nonneg hq (hcdf_nn _)) (mul_nonneg h1pq (hcdf_nn _)),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hq (hcdf_nn _))
      (mul_nonneg h1pq (hcdf_nn _))) (mul_nonneg hp (hcdf_nn _))]

/-- Three-point impulsive modulo residue measure on `\{-2\lambda, 0, 2\lambda\}` with weights
`(q, 1 - p - q, p)` (`\eqref{eq:Bernoulli}`, Proof Box 1, line 535). -/
noncomputable def impulseMeasure (lam p q : ℝ) : Measure ℝ :=
  ENNReal.ofReal q • Measure.dirac (-2 * lam) +
    ENNReal.ofReal (1 - p - q) • Measure.dirac 0 +
    ENNReal.ofReal p • Measure.dirac (2 * lam)

/-- The three-point impulsive residue measure `impulseMeasure` is finite. -/
local instance isFiniteMeasure_impulseMeasure (lam p q : ℝ) :
    IsFiniteMeasure (impulseMeasure lam p q) :=
  ⟨by simp [impulseMeasure, ENNReal.add_lt_top]⟩

/-- The real-valued CDF `(impulseMeasure lam p q).real (Set.Iic z)` of the three-point impulsive
residue measure coincides with the step-function formula `impulseCDF lam p q z`
(Proof Box 2, line 553). -/
theorem impulseMeasure_real_Iic (lam : ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) (z : ℝ) :
    (impulseMeasure lam p q).real (Set.Iic z) = impulseCDF lam p q z := by
  have h1pq : 0 ≤ 1 - p - q := by linarith
  have hdirac (a : ℝ) :
      ((Measure.dirac a) (Set.Iic z)).toReal = unitStep (z - a) := by
    simp only [Measure.dirac_apply, Set.indicator_apply, Set.mem_Iic]
    by_cases ha : a ≤ z
    · simp [ha, unitStep, sub_nonneg.mpr ha]
    · simp [ha, unitStep, show ¬(0 ≤ z - a) by linarith]
  have hmul (c a : ℝ) (hc : 0 ≤ c) :
      (ENNReal.ofReal c * Measure.dirac a (Set.Iic z)).toReal = c * unitStep (z - a) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, hdirac]
  have hne (c a : ℝ) : ENNReal.ofReal c * Measure.dirac a (Set.Iic z) ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [Measure.dirac_apply, Set.indicator_apply]
    split_ifs <;> simp
  rw [MeasureTheory.measureReal_def]
  unfold impulseMeasure impulseCDF
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hne _ _, hne _ _⟩) (hne _ _),
    ENNReal.toReal_add (hne _ _) (hne _ _),
    hmul q (-2 * lam) hq, hmul (1 - p - q) 0 h1pq, hmul p (2 * lam) hp,
    show z - -2 * lam = z + 2 * lam by ring, sub_zero]

/-- Measure-theoretic convolution of the three-point impulsive residue measure with
`\mathcal{N}(0, 2\sigma^2)` equals the canonical three-component Gaussian mixture
`hybridNoiseMeasure` (Proof Box 2, lines 545–564). -/
theorem impulseMeasure_conv_gaussianReal (lam σ : ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) :
    (impulseMeasure lam p q).conv (gaussianReal 0 (noiseDiffVar σ)) =
      hybridNoiseMeasure lam σ p q hp hq hpq := by
  have hfin (r a : ℝ) : IsFiniteMeasure (ENNReal.ofReal r • Measure.dirac a) := ⟨by simp⟩
  have := hfin q (-2 * lam); have := hfin (1 - p - q) 0; have := hfin p (2 * lam)
  unfold impulseMeasure hybridNoiseMeasure
  rw [Measure.add_conv, Measure.add_conv,
    Measure.conv_smul_left, Measure.conv_smul_left, Measure.conv_smul_left,
    Measure.dirac_conv, Measure.dirac_conv, Measure.dirac_conv,
    gaussianReal_map_const_add, gaussianReal_map_const_add, gaussianReal_map_const_add,
    zero_add, zero_add, zero_add,
    TauCeti.Probability.gaussianMixtureMeasure_def, Fin.sum_univ_three]
  simp only [impulseSimplex_weights_zero, impulseSimplex_weights_one,
    impulseSimplex_weights_two, hybridNoiseMeans, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [ENNReal.ofReal_eq_coe_nnreal hq, ENNReal.ofReal_eq_coe_nnreal (by linarith : 0 ≤ 1 - p - q),
    ENNReal.ofReal_eq_coe_nnreal hp]
  rfl

/-- Measure-theoretic derivation of the hybrid Gaussian-Bernoulli noise law: if the impulsive
residue `E` has law `impulseMeasure lam p q` and the differenced thermal noise `X` has law
`\mathcal{N}(0, 2\sigma^2)` independently of `E`, then `E + X` has law
`hybridNoiseMeasure lam σ p q hp hq hpq` (Proof Box 2, lines 542–564). -/
theorem hasLaw_add_eq_hybridNoiseMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam σ p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    {E X : Ω → ℝ} (hIndep : IndepFun E X P)
    (hE : HasLaw E (impulseMeasure lam p q) P)
    (hX : HasLaw X (gaussianReal 0 (noiseDiffVar σ)) P) :
    HasLaw (fun ω ↦ E ω + X ω) (hybridNoiseMeasure lam σ p q hp hq hpq) P := by
  have h := IndepFun.hasLaw_add hE hX hIndep
  rwa [impulseMeasure_conv_gaussianReal lam σ hp hq hpq] at h

/-- Measure-theoretic identification of the hybrid Gaussian-Bernoulli noise CDF:
`\mathbb{P}(E + X \le v) = \mathsf{F}_V(v)` for independent `E \sim \mathrm{impulseMeasure}`
and `X \sim \mathcal{N}(0, 2\sigma^2)` with `0 < \sigma` (Proof Box 2, lines 545–558). -/
theorem prob_add_le_eq_hybridNoiseCDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam σ p q : ℝ} (hσ : 0 < σ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    {E X : Ω → ℝ} (hIndep : IndepFun E X P)
    (hE : HasLaw E (impulseMeasure lam p q) P)
    (hX : HasLaw X (gaussianReal 0 (noiseDiffVar σ)) P) (v : ℝ) :
    P.real {ω | E ω + X ω ≤ v} = hybridNoiseCDF lam σ p q v := by
  have hLaw := hasLaw_add_eq_hybridNoiseMeasure hp hq hpq hIndep hE hX
  have hcdf_nn : 0 ≤ hybridNoiseCDF lam σ p q v := by
    have hnn (w : ℝ) : 0 ≤ noiseDiffCDF σ w :=
      setIntegral_nonneg measurableSet_Iic fun x _ ↦ noiseDiffPDF_nonneg σ x
    have h1pq : 0 ≤ 1 - p - q := by linarith
    unfold hybridNoiseCDF
    exact add_nonneg (add_nonneg (mul_nonneg hq (hnn _)) (mul_nonneg h1pq (hnn _)))
      (mul_nonneg hp (hnn _))
  have hset : {ω | E ω + X ω ≤ v} = (fun ω ↦ E ω + X ω) ⁻¹' Set.Iic v := rfl
  rw [MeasureTheory.measureReal_def, hset,
    ← Measure.map_apply_of_aemeasurable hLaw.aemeasurable measurableSet_Iic,
    hLaw.map_eq, hybridNoiseMeasure_Iic_eq_ofReal_hybridNoiseCDF lam hσ hp hq hpq v,
    ENNReal.toReal_ofReal hcdf_nn]

/-- Pointwise decomposition of the PDF approximation residual `\mathsf{p}_V(v) - \mathsf{p}_X(v)`
in the symmetric folding regime `p = q`:
`\mathsf{p}_V(v) - \mathsf{p}_X(v) = p (\mathsf{p}_X(v + 2\lambda) +
  \mathsf{p}_X(v - 2\lambda) - 2\mathsf{p}_X(v))` (Proof Box 1 & 2, lines 538 and 561–567). -/
theorem hybridNoisePDF_sub_noiseDiffPDF (lam σ p v : ℝ) :
    hybridNoisePDF lam σ p p v - noiseDiffPDF σ v =
      p * (noiseDiffPDF σ (v + 2 * lam) + noiseDiffPDF σ (v - 2 * lam) -
        2 * noiseDiffPDF σ v) := by
  unfold hybridNoisePDF
  ring

/-! ### Exact Closed-Form `L^2(\mathbb{R})` PDF Approximation Error (`\eqref{eq:MSE}`) -/

/-- `L^2(\mathbb{R})` mean-square approximation error `\EuScript{E}_2(p_v, p_X)` between the
symmetric (`p = q`) hybrid Gaussian-Bernoulli PDF `\mathsf{p}_V` and the differenced Gaussian
PDF `\mathsf{p}_X` (`\eqref{eq:MSE}`, Proof Box 2, line 567). -/
noncomputable def pdfApproxMSE (lam σ p : ℝ) : ℝ :=
  ∫ v : ℝ, |hybridNoisePDF lam σ p p v - noiseDiffPDF σ v| ^ 2

private theorem noiseDiffPDF_mul_noiseDiffPDF_eq {σ : ℝ} (hσ : 0 < σ) (a b v : ℝ) :
    noiseDiffPDF σ (v - a) * noiseDiffPDF σ (v - b) =
      ((2 * Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(a - b) ^ 2 / (8 * σ ^ 2))) *
        gaussianPDFReal ((a + b) / 2) ⟨σ ^ 2, by positivity⟩ v := by
  rw [noiseDiffPDF_eq hσ (v - a), noiseDiffPDF_eq hσ (v - b)]
  change (2 * Real.sqrt Real.pi * σ)⁻¹ * Real.exp (-(v - a) ^ 2 / (4 * σ ^ 2)) *
      ((2 * Real.sqrt Real.pi * σ)⁻¹ * Real.exp (-(v - b) ^ 2 / (4 * σ ^ 2))) =
    ((2 * Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(a - b) ^ 2 / (8 * σ ^ 2))) *
      ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp (-(v - (a + b) / 2) ^ 2 / (2 * σ ^ 2)))
  have h_pref : (2 * Real.sqrt Real.pi * σ)⁻¹ * (2 * Real.sqrt Real.pi * σ)⁻¹ =
      (2 * Real.sqrt (2 * Real.pi) * σ)⁻¹ * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ := by
    have hs1 : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt 2 * Real.sqrt Real.pi * σ := by
      rw [show 2 * Real.pi * σ ^ 2 = σ ^ 2 * (2 * Real.pi) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le, Real.sqrt_mul (by positivity)]; ring
    rw [hs1, Real.sqrt_mul (by positivity) Real.pi]
    field_simp [hσ.ne']
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by positivity)]
  have h_exp : -(v - a) ^ 2 / (4 * σ ^ 2) + -(v - b) ^ 2 / (4 * σ ^ 2) =
      -(a - b) ^ 2 / (8 * σ ^ 2) + -(v - (a + b) / 2) ^ 2 / (2 * σ ^ 2) := by
    field_simp [hσ.ne']; ring
  have h_re : Real.exp (-(v - a) ^ 2 / (4 * σ ^ 2)) * Real.exp (-(v - b) ^ 2 / (4 * σ ^ 2)) =
      Real.exp (-(a - b) ^ 2 / (8 * σ ^ 2)) *
        Real.exp (-(v - (a + b) / 2) ^ 2 / (2 * σ ^ 2)) := by
    rw [← Real.exp_add, h_exp, Real.exp_add]
  linear_combination (Real.exp (-(v - a) ^ 2 / (4 * σ ^ 2)) *
      Real.exp (-(v - b) ^ 2 / (4 * σ ^ 2))) * h_pref +
    ((2 * Real.sqrt (2 * Real.pi) * σ)⁻¹ * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) * h_re

private theorem integrable_noiseDiffPDF_mul_noiseDiffPDF {σ : ℝ} (hσ : 0 < σ) (a b : ℝ) :
    Integrable (fun v : ℝ ↦ noiseDiffPDF σ (v - a) * noiseDiffPDF σ (v - b)) := by
  have h_eq : (fun v : ℝ ↦ noiseDiffPDF σ (v - a) * noiseDiffPDF σ (v - b)) = _ :=
    funext (noiseDiffPDF_mul_noiseDiffPDF_eq hσ a b)
  rw [h_eq]
  exact (integrable_gaussianPDFReal ((a + b) / 2) ⟨σ ^ 2, by positivity⟩).const_mul _

/-- Exact integral of the product of two shifted differenced-noise Gaussian densities over
`\mathbb{R}`:
`\int_{\mathbb{R}} \mathsf{p}_X(v - a)\mathsf{p}_X(v - b) \, dv =
  (2\sqrt{2\pi}\sigma)^{-1} \exp(-(a - b)^2 / (8\sigma^2))`. -/
theorem integral_noiseDiffPDF_mul_noiseDiffPDF {σ : ℝ} (hσ : 0 < σ) (a b : ℝ) :
    (∫ v : ℝ, noiseDiffPDF σ (v - a) * noiseDiffPDF σ (v - b)) =
      (2 * Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(a - b) ^ 2 / (8 * σ ^ 2)) := by
  have h_eq : (fun v : ℝ ↦ noiseDiffPDF σ (v - a) * noiseDiffPDF σ (v - b)) = _ :=
    funext (noiseDiffPDF_mul_noiseDiffPDF_eq hσ a b)
  have hvar : (⟨σ ^ 2, by positivity⟩ : ℝ≥0) ≠ 0 :=
    fun h ↦ pow_ne_zero 2 hσ.ne' (congrArg NNReal.toReal h)
  rw [h_eq, integral_const_mul, integral_gaussianPDFReal_eq_one ((a + b) / 2) hvar, mul_one]

/-- Exact closed-form evaluation of the `L^2(\mathbb{R})` PDF approximation error
`\EuScript{E}_2(p_v, p_X)` (`\eqref{eq:MSE}`, Proof Box 2, lines 567–568):
`\EuScript{E}_2(p_v, p_X) = \frac{p^2}{2\sqrt{2\pi}\sigma}
  \left(6 + 2 e^{-4\lambda^2/(2\sigma^2)} - 8 e^{-\lambda^2/(2\sigma^2)}\right)`. -/
theorem pdfApproxMSE_eq (lam : ℝ) {σ : ℝ} (hσ : 0 < σ) (p : ℝ) :
    pdfApproxMSE lam σ p =
      (p ^ 2 / (2 * Real.sqrt (2 * Real.pi) * σ)) *
        (6 + 2 * Real.exp (-4 * lam ^ 2 / (2 * σ ^ 2)) -
          8 * Real.exp (-lam ^ 2 / (2 * σ ^ 2))) := by
  unfold pdfApproxMSE
  let f₁ : ℝ → ℝ := fun v ↦ noiseDiffPDF σ (v - (-2 * lam))
  let f₂ : ℝ → ℝ := fun v ↦ noiseDiffPDF σ (v - 2 * lam)
  let f₀ : ℝ → ℝ := fun v ↦ noiseDiffPDF σ (v - 0)
  have h_integrand : (fun v : ℝ ↦ |hybridNoisePDF lam σ p p v - noiseDiffPDF σ v| ^ 2) =
      fun v : ℝ ↦ p ^ 2 *
        ((((f₁ v * f₁ v + f₂ v * f₂ v) + 4 * (f₀ v * f₀ v)) + 2 * (f₁ v * f₂ v)) -
          (4 * (f₁ v * f₀ v) + 4 * (f₂ v * f₀ v))) := by
    ext v
    rw [sq_abs, hybridNoisePDF_sub_noiseDiffPDF]
    dsimp [f₁, f₂, f₀]
    rw [show v - -2 * lam = v + 2 * lam by ring, sub_zero]
    ring
  have hi11 := integrable_noiseDiffPDF_mul_noiseDiffPDF hσ (-2 * lam) (-2 * lam)
  have hi22 := integrable_noiseDiffPDF_mul_noiseDiffPDF hσ (2 * lam) (2 * lam)
  have hi00 := (integrable_noiseDiffPDF_mul_noiseDiffPDF hσ 0 0).const_mul 4
  have hi12 := (integrable_noiseDiffPDF_mul_noiseDiffPDF hσ (-2 * lam) (2 * lam)).const_mul 2
  have hi10 := (integrable_noiseDiffPDF_mul_noiseDiffPDF hσ (-2 * lam) 0).const_mul 4
  have hi20 := (integrable_noiseDiffPDF_mul_noiseDiffPDF hσ (2 * lam) 0).const_mul 4
  have hiA : Integrable (fun v ↦ f₁ v * f₁ v + f₂ v * f₂ v) := hi11.add hi22
  have hiB : Integrable (fun v ↦ (f₁ v * f₁ v + f₂ v * f₂ v) + 4 * (f₀ v * f₀ v)) :=
    hiA.add hi00
  have hiC : Integrable (fun v ↦
      ((f₁ v * f₁ v + f₂ v * f₂ v) + 4 * (f₀ v * f₀ v)) + 2 * (f₁ v * f₂ v)) := hiB.add hi12
  have hiD : Integrable (fun v ↦ 4 * (f₁ v * f₀ v) + 4 * (f₂ v * f₀ v)) := hi10.add hi20
  rw [h_integrand, integral_const_mul, integral_sub hiC hiD, integral_add hiB hi12,
    integral_add hiA hi00, integral_add hi11 hi22, integral_add hi10 hi20,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_noiseDiffPDF_mul_noiseDiffPDF hσ (-2 * lam) (-2 * lam),
    integral_noiseDiffPDF_mul_noiseDiffPDF hσ (2 * lam) (2 * lam),
    integral_noiseDiffPDF_mul_noiseDiffPDF hσ 0 0,
    integral_noiseDiffPDF_mul_noiseDiffPDF hσ (-2 * lam) (2 * lam),
    integral_noiseDiffPDF_mul_noiseDiffPDF hσ (-2 * lam) 0,
    integral_noiseDiffPDF_mul_noiseDiffPDF hσ (2 * lam) 0,
    show -(-2 * lam - -2 * lam) ^ 2 / (8 * σ ^ 2) = 0 by ring,
    show -(2 * lam - 2 * lam) ^ 2 / (8 * σ ^ 2) = 0 by ring,
    show -((0 : ℝ) - 0) ^ 2 / (8 * σ ^ 2) = 0 by ring,
    show -(-2 * lam - 2 * lam) ^ 2 / (8 * σ ^ 2) = -4 * lam ^ 2 / (2 * σ ^ 2) by ring,
    show -(-2 * lam - 0) ^ 2 / (8 * σ ^ 2) = -lam ^ 2 / (2 * σ ^ 2) by ring,
    show -(2 * lam - 0) ^ 2 / (8 * σ ^ 2) = -lam ^ 2 / (2 * σ ^ 2) by ring,
    Real.exp_zero]
  ring

/-- Quadratic scaling of `\EuScript{E}_2(p_v, p_X)` in the folding probability `p`
(Proof Box 2, lines 568–570). -/
theorem pdfApproxMSE_mul_sq (lam σ p : ℝ) :
    pdfApproxMSE lam σ p = p ^ 2 * pdfApproxMSE lam σ 1 := by
  unfold pdfApproxMSE
  rw [← integral_const_mul]
  congr 1; ext v
  rw [sq_abs, sq_abs, hybridNoisePDF_sub_noiseDiffPDF, hybridNoisePDF_sub_noiseDiffPDF]; ring

/-- The `L^2(\mathbb{R})` PDF approximation error `\EuScript{E}_2(p_v, p_X)` is nonnegative. -/
theorem pdfApproxMSE_nonneg (lam σ p : ℝ) : 0 ≤ pdfApproxMSE lam σ p :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- When the folding probability vanishes (`p = 0`), the PDF approximation error is zero. -/
@[simp]
theorem pdfApproxMSE_zero_right (lam σ : ℝ) : pdfApproxMSE lam σ 0 = 0 := by
  rw [pdfApproxMSE_mul_sq]; ring

/-- When the threshold vanishes (`\lambda = 0`), the hybrid PDF coincides with `\mathsf{p}_X`
and the `L^2(\mathbb{R})` approximation error is zero. -/
@[simp]
theorem pdfApproxMSE_zero_left (σ p : ℝ) : pdfApproxMSE 0 σ p = 0 := by
  unfold pdfApproxMSE
  have h_eq : (fun v : ℝ ↦ |hybridNoisePDF 0 σ p p v - noiseDiffPDF σ v| ^ 2) = fun _ ↦ 0 := by
    ext v
    rw [hybridNoisePDF_sub_noiseDiffPDF, mul_zero, add_zero, sub_zero]
    simp [two_mul]
  rw [h_eq, integral_zero]

/-- Global upper bound `\EuScript{E}_2(p_v, p_X) \le \frac{6 p^2}{2\sqrt{2\pi}\sigma}`
for `0 < \sigma`, showing that the error decays as `O(p^2 / \sigma)` in heavy-noise or
sparse-folding regimes (Proof Box 2, lines 568–571). -/
theorem pdfApproxMSE_le (lam : ℝ) {σ : ℝ} (hσ : 0 < σ) (p : ℝ) :
    pdfApproxMSE lam σ p ≤ (6 * p ^ 2) / (2 * Real.sqrt (2 * Real.pi) * σ) := by
  rw [pdfApproxMSE_eq lam hσ p]
  have hexp_le : Real.exp (-4 * lam ^ 2 / (2 * σ ^ 2)) ≤ Real.exp (-lam ^ 2 / (2 * σ ^ 2)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg lam]) (by positivity))
  have hfactor : 6 + 2 * Real.exp (-4 * lam ^ 2 / (2 * σ ^ 2)) -
      8 * Real.exp (-lam ^ 2 / (2 * σ ^ 2)) ≤ 6 := by
    linarith [Real.exp_pos (-lam ^ 2 / (2 * σ ^ 2))]
  calc (p ^ 2 / (2 * Real.sqrt (2 * Real.pi) * σ)) *
          (6 + 2 * Real.exp (-4 * lam ^ 2 / (2 * σ ^ 2)) -
            8 * Real.exp (-lam ^ 2 / (2 * σ ^ 2)))
      ≤ (p ^ 2 / (2 * Real.sqrt (2 * Real.pi) * σ)) * 6 :=
        mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = (6 * p ^ 2) / (2 * Real.sqrt (2 * Real.pi) * σ) := by ring

/-! ### Proof Box 3: Rational Phase-Frequency Sampling & Asymptotic Vanishing of MSE -/

/-- Set of integer index pairs `(n, l) \in \mathbb{Z}^2` solving the sinusoidal peak-attainment
equation `\omega_1 T n + \varphi_1 = \pi / 2 + l \pi` (Proof Box 3, line 574). -/
def peakIndexSolutions (ω₁T φ₁ : ℝ) : Set (ℤ × ℤ) :=
  {nl : ℤ × ℤ | ω₁T * (nl.1 : ℝ) + φ₁ = Real.pi / 2 + (nl.2 : ℝ) * Real.pi}

/-- By the irrationality of `\pi` (`irrational_pi`), when the discrete frequency `\omega_1 T` and
initial phase `\varphi_1` are both rational (`\{\omega_1 T, \varphi_1\} \in \mathbb{Q}^2`),
the peak equation `\omega_1 T n + \varphi_1 = \pi / 2 + l \pi` has no integer solutions
`(n, l) \in \mathbb{Z}^2` (Proof Box 3, line 574). -/
theorem rat_freq_phase_ne_pi_div_two_add_int_mul_pi (ω₁T φ₁ : ℚ) (n l : ℤ) :
    (ω₁T : ℝ) * (n : ℝ) + (φ₁ : ℝ) ≠ Real.pi / 2 + (l : ℝ) * Real.pi := by
  intro h
  have h2l1_real : (2 * (l : ℝ) + 1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : (2 * l + 1 : ℤ) ≠ 0)
  refine irrational_pi ⟨2 * (ω₁T * (n : ℚ) + φ₁) / (2 * (l : ℚ) + 1), ?_⟩
  push_cast
  rw [div_eq_iff h2l1_real]
  linarith

/-- For rational discrete frequency and phase `(\omega_1 T, \varphi_1) \in \mathbb{Q}^2`, the set
of integer solutions to `\omega_1 T n + \varphi_1 = \pi / 2 + l \pi` is empty (Proof Box 3,
line 574). -/
theorem peakIndexSolutions_rat_eq_empty (ω₁T φ₁ : ℚ) :
    peakIndexSolutions (ω₁T : ℝ) (φ₁ : ℝ) = ∅ := by
  ext ⟨n, l⟩
  simp only [peakIndexSolutions, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
  exact rat_freq_phase_ne_pi_div_two_add_int_mul_pi ω₁T φ₁ n l

/-- For any nonzero rational discrete frequency `\omega_1 T \in \mathbb{Q} \setminus \{0\}` and
arbitrary real initial phase `\varphi_1 \in \mathbb{R}`, the equation
`\omega_1 T n + \varphi_1 = \pi / 2 + l \pi` has at most one solution `(n, l) \in \mathbb{Z}^2`
(Proof Box 3, line 574). -/
theorem subsingleton_peakIndexSolutions {ω₁T : ℚ} (hω : ω₁T ≠ 0) (φ₁ : ℝ) :
    (peakIndexSolutions (ω₁T : ℝ) φ₁).Subsingleton := by
  rintro ⟨n₁, l₁⟩ h₁ ⟨n₂, l₂⟩ h₂
  simp only [peakIndexSolutions, Set.mem_ofPred] at h₁ h₂
  have hdiff : (ω₁T : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) = ((l₁ : ℝ) - (l₂ : ℝ)) * Real.pi := by linarith
  have hl : l₁ = l₂ := by
    by_contra hne
    have hl_real : ((l₁ : ℝ) - (l₂ : ℝ)) ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne hne)
    refine irrational_pi ⟨ω₁T * ((n₁ : ℚ) - (n₂ : ℚ)) / ((l₁ : ℚ) - (l₂ : ℚ)), ?_⟩
    push_cast; rw [div_eq_iff hl_real]; linarith
  subst hl
  rw [sub_self, zero_mul] at hdiff
  have hn : n₁ = n₂ := Int.cast_injective <| sub_eq_zero.mp <|
    (mul_eq_zero.mp hdiff).resolve_left (Rat.cast_ne_zero.mpr hω)
  subst hn; rfl

/-- In particular, for `(\omega_1 T, \varphi_1) \in \mathbb{Q}^2`, the set of integer solutions
to `\omega_1 T n + \varphi_1 = \pi / 2 + l \pi` has at most one element (Proof Box 3, line 574). -/
theorem subsingleton_peakIndexSolutions_rat (ω₁T φ₁ : ℚ) :
    (peakIndexSolutions (ω₁T : ℝ) (φ₁ : ℝ)).Subsingleton := by
  rw [peakIndexSolutions_rat_eq_empty]
  exact Set.subsingleton_empty

/-- Under rational discrete frequency and phase `(\omega_1 T, \varphi_1) \in \mathbb{Q}^2`,
every sample phase misses the peaks `\pi / 2 + l \pi`, so
`|\sin(\omega_1 T n + \varphi_1)| < 1` for all `n \in \mathbb{Z}` (Proof Box 3, line 574). -/
theorem abs_sin_rat_freq_phase_lt_one (ω₁T φ₁ : ℚ) (n : ℤ) :
    |Real.sin ((ω₁T : ℝ) * (n : ℝ) + (φ₁ : ℝ))| < 1 := by
  refine lt_of_le_of_ne (Real.abs_sin_le_one _) ?_
  rw [ne_eq, Real.abs_sin_eq_one_iff]
  rintro ⟨l, hl⟩
  exact rat_freq_phase_ne_pi_div_two_add_int_mul_pi ω₁T φ₁ n l hl.symm

private theorem exists_threshold_sub_nonpeak (S : Finset ℤ) (θ : ℤ → ℝ) {a₁ : ℝ} (ha₁ : a₁ ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε < |a₁| ∧
      ∀ n ∈ S, |Real.sin (θ n)| ≠ 1 → |a₁ * Real.sin (θ n)| ≤ |a₁| - ε := by
  have ha₁_pos : 0 < |a₁| := abs_pos.mpr ha₁
  let S' : Finset ℤ := S.filter (fun n ↦ |Real.sin (θ n)| ≠ 1)
  have hgap_pos : ∀ n ∈ S', 0 < |a₁| - |a₁ * Real.sin (θ n)| := fun n hn ↦ by
    rw [abs_mul, sub_pos]
    exact mul_lt_of_lt_one_right ha₁_pos
      (lt_of_le_of_ne (Real.abs_sin_le_one _) (Finset.mem_filter.mp hn).2)
  by_cases hS' : S'.Nonempty
  · let ε := min (|a₁| / 2) (S'.inf' hS' fun n ↦ |a₁| - |a₁ * Real.sin (θ n)|)
    refine ⟨ε, lt_min (half_pos ha₁_pos) ((Finset.lt_inf'_iff hS').mpr hgap_pos),
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self ha₁_pos), fun n hn hne ↦ ?_⟩
    have hle : ε ≤ |a₁| - |a₁ * Real.sin (θ n)| :=
      le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hn, hne⟩))
    linarith
  · exact ⟨|a₁| / 2, half_pos ha₁_pos, half_lt_self ha₁_pos,
      fun n hn hne ↦ absurd ⟨n, Finset.mem_filter.mpr ⟨hn, hne⟩⟩ hS'⟩

/-- Finite-window threshold lemma for rational frequency and phase
`(\omega_1 T, \varphi_1) \in \mathbb{Q}^2` (Proof Box 3, line 574): for any `a_1 \ne 0` and
`N \in \mathbb{N}`, there exists `\varepsilon \in (0, |a_1|)` such that with
`\lambda = |a_1| - \varepsilon`, every sample `n \in \{1, \dots, N\}` satisfies
`|a_1 \sin(\omega_1 T n + \varphi_1)| \le \lambda` (so `|g(nT)| > \lambda` has `0 \le 1`
solutions). -/
theorem exists_threshold_rat_freq_phase (ω₁T φ₁ : ℚ) {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < |a₁| ∧
      (∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        |a₁ * Real.sin ((ω₁T : ℝ) * (n : ℝ) + (φ₁ : ℝ))| ≤ |a₁| - ε) ∧
      ((Finset.Icc (1 : ℤ) (N : ℤ)).filter
        (fun n : ℤ ↦ |a₁| - ε < |a₁ * Real.sin ((ω₁T : ℝ) * (n : ℝ) + (φ₁ : ℝ))|)).card = 0 := by
  obtain ⟨ε, hε_pos, hε_lt, hle⟩ := exists_threshold_sub_nonpeak (Finset.Icc (1 : ℤ) (N : ℤ))
    (fun n : ℤ ↦ (ω₁T : ℝ) * (n : ℝ) + (φ₁ : ℝ)) ha₁
  have hall : ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      |a₁ * Real.sin ((ω₁T : ℝ) * (n : ℝ) + (φ₁ : ℝ))| ≤ |a₁| - ε :=
    fun n hn ↦ hle n hn (abs_sin_rat_freq_phase_lt_one ω₁T φ₁ n).ne
  refine ⟨ε, hε_pos, hε_lt, hall, ?_⟩
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun n hn ↦ not_lt_of_ge (hall n hn)

/-- General finite-window threshold lemma for nonzero rational discrete frequency
`\omega_1 T \in \mathbb{Q} \setminus \{0\}` and arbitrary real phase `\varphi_1 \in \mathbb{R}`
(Proof Box 3, line 574): for any `a_1 \ne 0` and `N \in \mathbb{N}`, there exists
`\varepsilon \in (0, |a_1|)` such that with `\lambda = |a_1| - \varepsilon`, the inequality
`|a_1 \sin(\omega_1 T n + \varphi_1)| > \lambda` has at most one solution in
`n \in \{1, \dots, N\}`. -/
theorem exists_threshold_card_gt_le_one {ω₁T : ℚ} (hω : ω₁T ≠ 0) (φ₁ : ℝ) {a₁ : ℝ}
    (ha₁ : a₁ ≠ 0) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < |a₁| ∧
      ((Finset.Icc (1 : ℤ) (N : ℤ)).filter
        (fun n : ℤ ↦ |a₁| - ε < |a₁ * Real.sin ((ω₁T : ℝ) * (n : ℝ) + φ₁)|)).card ≤ 1 := by
  obtain ⟨ε, hε_pos, hε_lt, hle⟩ := exists_threshold_sub_nonpeak (Finset.Icc (1 : ℤ) (N : ℤ))
    (fun n : ℤ ↦ (ω₁T : ℝ) * (n : ℝ) + φ₁) ha₁
  refine ⟨ε, hε_pos, hε_lt, Finset.card_le_one.mpr fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
  have hpeak (n : ℤ) (hn : n ∈ (Finset.Icc (1 : ℤ) (N : ℤ)).filter
      (fun n : ℤ ↦ |a₁| - ε < |a₁ * Real.sin ((ω₁T : ℝ) * (n : ℝ) + φ₁)|)) :
      ∃ l : ℤ, (n, l) ∈ peakIndexSolutions (ω₁T : ℝ) φ₁ := by
    have h1 : |Real.sin ((ω₁T : ℝ) * (n : ℝ) + φ₁)| = 1 := by
      by_contra hne
      exact not_lt_of_ge (hle n (Finset.mem_filter.mp hn).1 hne) (Finset.mem_filter.mp hn).2
    obtain ⟨l, hl⟩ := Real.abs_sin_eq_one_iff.mp h1
    exact ⟨l, hl.symm⟩
  obtain ⟨l₁, hsol₁⟩ := hpeak n₁ hn₁
  obtain ⟨l₂, hsol₂⟩ := hpeak n₂ hn₂
  exact congrArg Prod.fst (subsingleton_peakIndexSolutions hω φ₁ hsol₁ hsol₂)

/-- If the spike count `M : \mathbb{N} \to \mathbb{R}` satisfies `M(N) = o(N)` as `N \to \infty`,
then the spike density `M(N) / N \to 0` (Proof Box 3, line 576 & Remark (ii), line 661). -/
theorem tendsto_spikeRatio_zero {M : ℕ → ℝ}
    (hM : M =o[Filter.atTop] (fun N : ℕ ↦ (N : ℝ))) :
    Filter.Tendsto (fun N : ℕ ↦ M N / (N : ℝ)) Filter.atTop (nhds 0) :=
  hM.tendsto_div_nhds_zero

/-- Under `M(N) = o(N)` and symmetric folding probability `p(N) = M(N) / (2N)`
(`\eqref{eq:Bernoulli}`, line 538), the `L^2(\mathbb{R})` PDF approximation error
`\EuScript{E}_2(p_v, p_X)` converges to `0` as `N \to \infty` (Proof Box 3, line 576 &
Remark (ii), line 661). -/
theorem tendsto_pdfApproxMSE_zero (lam σ : ℝ) {M : ℕ → ℝ}
    (hM : M =o[Filter.atTop] (fun N : ℕ ↦ (N : ℝ))) :
    Filter.Tendsto (fun N : ℕ ↦ pdfApproxMSE lam σ (M N / (2 * (N : ℝ))))
      Filter.atTop (nhds 0) := by
  have hp : Filter.Tendsto (fun N : ℕ ↦ M N / (2 * (N : ℝ))) Filter.atTop (nhds 0) := by
    simpa [div_div, mul_comm, zero_div] using (tendsto_spikeRatio_zero hM).div_const 2
  have h_eq : (fun N : ℕ ↦ pdfApproxMSE lam σ (M N / (2 * (N : ℝ)))) =
      fun N : ℕ ↦ (M N / (2 * (N : ℝ))) ^ 2 * pdfApproxMSE lam σ 1 :=
    funext fun N ↦ pdfApproxMSE_mul_sq lam σ _
  rw [h_eq]
  simpa using (hp.pow 2).mul_const (pdfApproxMSE lam σ 1)

/-- Little-`o` formulation of the asymptotic vanishing of `\EuScript{E}_2(p_v, p_X)` under
`M(N) = o(N)` (Remark (ii), line 661). -/
theorem isLittleO_pdfApproxMSE_one (lam σ : ℝ) {M : ℕ → ℝ}
    (hM : M =o[Filter.atTop] (fun N : ℕ ↦ (N : ℝ))) :
    (fun N : ℕ ↦ pdfApproxMSE lam σ (M N / (2 * (N : ℝ)))) =o[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_const_iff one_ne_zero]
  exact tendsto_pdfApproxMSE_zero lam σ hM

/-- Any uniformly bounded spike count `|M(N)| \le C` (in particular `M(N) \le 1` from
Proof Box 3, line 574–576) satisfies `M(N) = o(N)`. -/
theorem isLittleO_of_abs_le (M : ℕ → ℝ) (C : ℝ) (hM : ∀ N : ℕ, |M N| ≤ C) :
    M =o[Filter.atTop] (fun N : ℕ ↦ (N : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (|C| / ε)
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  have hCN : |C| ≤ ε * (N : ℝ) := by
    have h1 : |C| / ε ≤ (N : ℝ) := hN₀.trans (Nat.cast_le.mpr hN)
    rwa [div_le_iff₀ hε, mul_comm] at h1
  exact (hM N).trans ((le_abs_self C).trans hCN)

/-- For any uniformly bounded spike count `|M(N)| \le C` (including `0 \le M(N) \le 1` in Proof
Box 3, line 576), the `L^2(\mathbb{R})` PDF approximation error `\EuScript{E}_2(p_v, p_X)`
converges to `0` as `N \to \infty`. -/
theorem tendsto_pdfApproxMSE_zero_of_abs_le (lam σ : ℝ) {M : ℕ → ℝ} {C : ℝ}
    (hM : ∀ N : ℕ, |M N| ≤ C) :
    Filter.Tendsto (fun N : ℕ ↦ pdfApproxMSE lam σ (M N / (2 * (N : ℝ))))
      Filter.atTop (nhds 0) :=
  tendsto_pdfApproxMSE_zero lam σ (isLittleO_of_abs_le M C hM)

end Papers.arxiv_2505_03098
