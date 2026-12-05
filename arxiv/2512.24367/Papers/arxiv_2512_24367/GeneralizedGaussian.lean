module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Alonso-Gutiérrez, Javier Martín
   Goñi, Joscha Prochno, "Limit theorems for the distance between two random points in
   $l_p^n$-balls", arXiv:2512.24367, https://arxiv.org/abs/2512.24367v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24367.Defs

import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

import all Papers.arxiv_2512_24367.Defs

/-!
# Properties of $p$-Generalized Gaussian Random Variables

Normalization constants, probability measure structures, absolute and odd moments, scaling
relationship between `genGaussianV2Measure` and `genGaussianMeasure`, Gamma-ratio identities,
asymptotic mean and variance positivity (including `cltVariance 2 = 1 / 2`), exponential
integrability, and the 5-dimensional joint cumulant-generating function representation for
$p$-generalized Gaussian random variables ($1 \le p < \infty$).

## Main declarations

- `Papers.arxiv_2512_24367.genGaussianConst_pos`,
  `Papers.arxiv_2512_24367.integral_exp_neg_rpow_div`,
  `Papers.arxiv_2512_24367.isProbabilityMeasure_genGaussianMeasure`,
  `Papers.arxiv_2512_24367.genGaussianV2Const_pos`,
  `Papers.arxiv_2512_24367.integral_exp_neg_rpow`,
  `Papers.arxiv_2512_24367.isProbabilityMeasure_genGaussianV2Measure`,
  `Papers.arxiv_2512_24367.genGaussianV2Measure_singleton_zero`,
  `Papers.arxiv_2512_24367.genGaussianV2Measure_map_mul`.
- `Papers.arxiv_2512_24367.integrableOn_Ioi_exp_neg_mul_rpow`,
  `Papers.arxiv_2512_24367.integrable_abs_rpow_genGaussian`,
  `Papers.arxiv_2512_24367.integral_abs_rpow_genGaussian`,
  `Papers.arxiv_2512_24367.integral_odd_mul_abs_rpow_genGaussian`,
  `Papers.arxiv_2512_24367.integrable_abs_rpow_genGaussianV2`,
  `Papers.arxiv_2512_24367.integral_abs_rpow_genGaussianV2`,
  `Papers.arxiv_2512_24367.integral_odd_mul_abs_rpow_genGaussianV2`,
  `Papers.arxiv_2512_24367.momentRatio_self`,
  `Papers.arxiv_2512_24367.momentRatio_two_mul`,
  `Papers.arxiv_2512_24367.momentRatio_add_two`,
  `Papers.arxiv_2512_24367.momentRatio_pos`,
  `Papers.arxiv_2512_24367.cltMean_pos`,
  `Papers.arxiv_2512_24367.cltVariance_pos`,
  `Papers.arxiv_2512_24367.cltVariance_at_two`.
- `Papers.arxiv_2512_24367.integrable_exp_mul_rpow_genGaussian`,
  `Papers.arxiv_2512_24367.integrable_exp_mul_rpow_genGaussianV2`,
  `Papers.arxiv_2512_24367.integral_exp_mul_rpow_genGaussianV2`,
  `Papers.arxiv_2512_24367.zero_mem_interior_mvIntegrableExpSet_lpJointLaw5`,
  `Papers.arxiv_2512_24367.lpJointCgf5_eq_integral`.

## Source correspondence

- `20261026_distance.tex` (`arXiv:2512.24367v2`):
  - Section 1.1 (`EqCLTVariance`, lines 174–195) & Section 2.2 (lines 370–376):
    `genGaussianConst_pos`, `integral_exp_neg_rpow_div`,
    `isProbabilityMeasure_genGaussianMeasure`, `genGaussianV2Const_pos`, `integral_exp_neg_rpow`,
    `isProbabilityMeasure_genGaussianV2Measure`, `genGaussianV2Measure_singleton_zero`,
    `integrable_abs_rpow_genGaussian`, `integral_abs_rpow_genGaussian`,
    `integrable_abs_rpow_genGaussianV2`, `integral_abs_rpow_genGaussianV2`,
    `genGaussianV2Measure_map_mul`, `cltMean_pos`, `cltVariance_pos`, `cltVariance_at_two`.
  - Section 4.1 (`EqGeneratorDensity`, lines 820–915): `integral_odd_mul_abs_rpow_genGaussian`,
    `integral_odd_mul_abs_rpow_genGaussianV2`, `momentRatio_self`, `momentRatio_two_mul`,
    `momentRatio_add_two`, `momentRatio_pos`.
  - Section 1.2 (`EqLogMGFFiveIntro`, lines 228–242) & Section 5.1 (lines 1056–1170):
    `integrableOn_Ioi_exp_neg_mul_rpow`, `integrable_exp_mul_rpow_genGaussian`,
    `integrable_exp_mul_rpow_genGaussianV2`, `integral_exp_mul_rpow_genGaussianV2`,
    `zero_mem_interior_mvIntegrableExpSet_lpJointLaw5`, `lpJointCgf5_eq_integral`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2512_24367

/-! ### 1. Gamma-Type Exponential Power Integrals and Normalization -/

private lemma genGaussianV2Const_def (p : ℝ) :
    genGaussianV2Const p = 2 * Real.Gamma (1 + 1 / p) := by rfl

private lemma genGaussianV2PDF_def (p x : ℝ) :
    genGaussianV2PDF p x = (genGaussianV2Const p)⁻¹ * Real.exp (- |x| ^ p) := by rfl

private lemma genGaussianV2Measure_def (p : ℝ) :
    genGaussianV2Measure p =
      volume.withDensity (fun x ↦ ENNReal.ofReal (genGaussianV2PDF p x)) := by rfl

private lemma lpJointLaw5_def (p : ℝ) :
    lpJointLaw5 p =
      ((genGaussianV2Measure p).prod (genGaussianV2Measure p)).map (lpPairVec5 p) := by rfl

private lemma lpJointCgf5_def (p : ℝ) (t : EuclideanSpace ℝ (Fin 5)) :
    lpJointCgf5 p t = ProbabilityTheory.mvCgf (lpJointLaw5 p) t := by rfl

private lemma measurable_genGaussianPDF (p : ℝ) : Measurable (genGaussianPDF p) := by
  have heq :
      genGaussianPDF p = fun x : ℝ ↦ (genGaussianConst p)⁻¹ * Real.exp (- |x| ^ p / p) :=
    funext (genGaussianPDF_def p)
  rw [heq]
  fun_prop

private lemma aemeasurable_genGaussianPDF (p : ℝ) : AEMeasurable (genGaussianPDF p) volume :=
  (measurable_genGaussianPDF p).aemeasurable

private lemma genGaussianPDF_nonneg_ptwise {p : ℝ} (hp : 1 ≤ p) (x : ℝ) :
    0 ≤ genGaussianPDF p x := by
  have hp0 : 0 < p := by linarith
  rw [genGaussianPDF_def, genGaussianConst_def]
  exact mul_nonneg (inv_nonneg.mpr
    (mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos hp0 _))
      (Real.Gamma_pos_of_pos (by positivity))).le) (Real.exp_pos _).le

private lemma genGaussianPDF_nonneg {p : ℝ} (hp : 1 ≤ p) : 0 ≤ᵐ[volume] genGaussianPDF p :=
  ae_of_all _ (genGaussianPDF_nonneg_ptwise hp)

private lemma measurable_genGaussianV2PDF (p : ℝ) : Measurable (genGaussianV2PDF p) := by
  have heq :
      genGaussianV2PDF p = fun x : ℝ ↦ (genGaussianV2Const p)⁻¹ * Real.exp (- |x| ^ p) :=
    funext (genGaussianV2PDF_def p)
  rw [heq]
  fun_prop

private lemma aemeasurable_genGaussianV2PDF (p : ℝ) : AEMeasurable (genGaussianV2PDF p) volume :=
  (measurable_genGaussianV2PDF p).aemeasurable

private lemma genGaussianV2PDF_nonneg_ptwise {p : ℝ} (hp : 1 ≤ p) (x : ℝ) :
    0 ≤ genGaussianV2PDF p x := by
  rw [genGaussianV2PDF_def, genGaussianV2Const_def]
  exact mul_nonneg (inv_nonneg.mpr
    (mul_pos two_pos (Real.Gamma_pos_of_pos (by positivity))).le) (Real.exp_pos _).le

private lemma genGaussianV2PDF_nonneg {p : ℝ} (hp : 1 ≤ p) : 0 ≤ᵐ[volume] genGaussianV2PDF p :=
  ae_of_all _ (genGaussianV2PDF_nonneg_ptwise hp)

private lemma integrableOn_Ioi_rpow_exp_neg_mul_rpow {p c α : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hα : -1 < α) :
    IntegrableOn (fun x : ℝ ↦ x ^ α * Real.exp (-c * x ^ p)) (Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_mul_rpow hα hp hc).congr_fun
    (fun _ _ ↦ rfl) measurableSet_Ioi

/-- Exponential power integrability on $(0, \infty)$: $x \mapsto e^{-c x^\rho}$ is integrable on
$(0, \infty)$ for all $\rho > 0$ and $c > 0$. -/
theorem integrableOn_Ioi_exp_neg_mul_rpow {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-c * x ^ ρ)) (Ioi 0) := by
  have h := integrableOn_Ioi_rpow_exp_neg_mul_rpow hρ hc (by norm_num : (-1 : ℝ) < 0)
  refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [Real.rpow_zero, one_mul]

private lemma integral_Ioi_rpow_exp_neg_mul_rpow {p c α : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hα : -1 < α) :
    ∫ x in Ioi (0 : ℝ), x ^ α * Real.exp (-c * x ^ p) =
      (1 / p) * c ^ (-((α + 1) / p)) * Real.Gamma ((α + 1) / p) := by
  rw [integral_rpow_mul_exp_neg_mul_rpow hp hα hc, neg_div]
  ring

private lemma integrable_abs_rpow_exp_neg_mul_rpow {p c α : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hα : 0 ≤ α) :
    Integrable (fun x : ℝ ↦ |x| ^ α * Real.exp (-c * |x| ^ p)) := by
  have hα' : -1 < α := by linarith
  have hpos : IntegrableOn (fun x : ℝ ↦ |x| ^ α * Real.exp (-c * |x| ^ p)) (Ioi 0) :=
    (integrableOn_Ioi_rpow_exp_neg_mul_rpow hp hc hα').congr_fun
      (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi
  have hneg_Iio : IntegrableOn (fun x : ℝ ↦ |x| ^ α * Real.exp (-c * |x| ^ p)) (Iio 0) := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iio (0 : ℝ) = Ioi 0 := by ext x; simp
    have hcomp :
        IntegrableOn ((fun x : ℝ ↦ |x| ^ α * Real.exp (-c * |x| ^ p)) ∘ fun x ↦ -x)
          ((fun x : ℝ ↦ -x) ⁻¹' Iio 0) := by
      rw [hpre]
      simpa only [Function.comp_def, abs_neg] using hpos
    exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mp hcomp
  have hneg : IntegrableOn (fun x : ℝ ↦ |x| ^ α * Real.exp (-c * |x| ^ p)) (Ioi 0)ᶜ := by
    rw [compl_Ioi]
    exact hneg_Iio.congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, ← Set.union_compl_self (Ioi (0 : ℝ))]
  exact hpos.union hneg

private lemma integral_abs_rpow_exp_neg_mul_rpow {p c α : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hα : 0 ≤ α) :
    ∫ x : ℝ, |x| ^ α * Real.exp (-c * |x| ^ p) =
      2 * ((1 / p) * c ^ (-((α + 1) / p)) * Real.Gamma ((α + 1) / p)) := by
  have hα' : -1 < α := by linarith
  have hint := integrable_abs_rpow_exp_neg_mul_rpow hp hc hα
  rw [← integral_add_compl (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) hint]
  have hpos : ∫ x in Ioi (0 : ℝ), |x| ^ α * Real.exp (-c * |x| ^ p) =
      (1 / p) * c ^ (-((α + 1) / p)) * Real.Gamma ((α + 1) / p) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [abs_of_pos hx]]
    exact integral_Ioi_rpow_exp_neg_mul_rpow hp hc hα'
  have hneg : ∫ x in (Ioi (0 : ℝ))ᶜ, |x| ^ α * Real.exp (-c * |x| ^ p) =
      (1 / p) * c ^ (-((α + 1) / p)) * Real.Gamma ((α + 1) / p) := by
    rw [compl_Ioi, ← neg_zero, ← integral_comp_neg_Ioi]
    simpa only [abs_neg] using hpos
  rw [hpos, hneg]
  ring

private lemma integrable_genGaussianPDF {p : ℝ} (hp : 1 ≤ p) :
    Integrable (genGaussianPDF p) volume := by
  have hp0 : 0 < p := by linarith
  have hc : 0 < 1 / p := one_div_pos.mpr hp0
  have heq : genGaussianPDF p =
      fun x : ℝ ↦ (genGaussianConst p)⁻¹ * (|x| ^ (0 : ℝ) * Real.exp (-(1 / p) * |x| ^ p)) := by
    ext x
    rw [genGaussianPDF_def, Real.rpow_zero, one_mul]
    congr 2
    ring
  rw [heq]
  exact (integrable_abs_rpow_exp_neg_mul_rpow hp0 hc le_rfl).const_mul _

private lemma integrable_genGaussianV2PDF {p : ℝ} (hp : 1 ≤ p) :
    Integrable (genGaussianV2PDF p) volume := by
  have hp0 : 0 < p := by linarith
  have heq : genGaussianV2PDF p =
      fun x : ℝ ↦ (genGaussianV2Const p)⁻¹ * (|x| ^ (0 : ℝ) * Real.exp (-(1 : ℝ) * |x| ^ p)) := by
    ext x
    rw [genGaussianV2PDF_def, Real.rpow_zero, one_mul, neg_one_mul]
  rw [heq]
  exact (integrable_abs_rpow_exp_neg_mul_rpow hp0 one_pos le_rfl).const_mul _

/-- Positivity of the scaled $p$-generalized Gaussian normalization constant
$C_p = 2 p^{1/p} \Gamma(1 + 1/p)$ for $1 \le p$. -/
theorem genGaussianConst_pos {p : ℝ} (hp : 1 ≤ p) : 0 < genGaussianConst p := by
  have hp0 : 0 < p := by linarith
  rw [genGaussianConst_def]
  exact mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos hp0 _))
    (Real.Gamma_pos_of_pos (by positivity))

/-- Normalization integral $\int_{-\infty}^{\infty} e^{-|x|^p / p} \, dx = C_p$ for $1 \le p$. -/
theorem integral_exp_neg_rpow_div {p : ℝ} (hp : 1 ≤ p) :
    ∫ x : ℝ, Real.exp (- |x| ^ p / p) = genGaussianConst p := by
  have hp0 : 0 < p := by linarith
  have hc : 0 < 1 / p := one_div_pos.mpr hp0
  have heq : (fun x : ℝ ↦ Real.exp (- |x| ^ p / p)) =
      fun x : ℝ ↦ |x| ^ (0 : ℝ) * Real.exp (-(1 / p) * |x| ^ p) := by
    ext x
    rw [Real.rpow_zero, one_mul]
    congr 1
    ring
  rw [heq, integral_abs_rpow_exp_neg_mul_rpow hp0 hc le_rfl, zero_add, one_div,
    Real.inv_rpow hp0.le, Real.rpow_neg hp0.le, inv_inv,
    genGaussianConst_def, add_comm (1 : ℝ) (1 / p), Real.Gamma_add_one hc.ne']
  ring_nf

/-- The scaled $p$-generalized Gaussian measure `genGaussianMeasure p` is a probability measure on
$\mathbb{R}$ for $1 \le p$. -/
theorem isProbabilityMeasure_genGaussianMeasure {p : ℝ} (hp : 1 ≤ p) :
    IsProbabilityMeasure (genGaussianMeasure p) := by
  rw [genGaussianMeasure_def]
  have hint : ∫ x : ℝ, genGaussianPDF p x = 1 := by
    simp only [genGaussianPDF_def, integral_const_mul, integral_exp_neg_rpow_div hp]
    exact inv_mul_cancel₀ (genGaussianConst_pos hp).ne'
  refine MeasureTheory.isProbabilityMeasure_iff.mpr ?_
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_genGaussianPDF hp) (genGaussianPDF_nonneg hp),
    hint, ENNReal.ofReal_one]

/-- Positivity of the unit-scale $p$-generalized Gaussian normalization constant
$2 \Gamma(1 + 1/p)$ for $1 \le p$. -/
theorem genGaussianV2Const_pos {p : ℝ} (hp : 1 ≤ p) : 0 < genGaussianV2Const p := by
  rw [genGaussianV2Const_def]
  exact mul_pos two_pos (Real.Gamma_pos_of_pos (by positivity))

/-- Normalization integral $\int_{-\infty}^{\infty} e^{-|x|^p} \, dx = 2 \Gamma(1 + 1/p)$ for
$1 \le p$. -/
theorem integral_exp_neg_rpow {p : ℝ} (hp : 1 ≤ p) :
    ∫ x : ℝ, Real.exp (- |x| ^ p) = genGaussianV2Const p := by
  have hp0 : 0 < p := by linarith
  have hc : 0 < 1 / p := one_div_pos.mpr hp0
  have heq : (fun x : ℝ ↦ Real.exp (- |x| ^ p)) =
      fun x : ℝ ↦ |x| ^ (0 : ℝ) * Real.exp (-(1 : ℝ) * |x| ^ p) := by
    ext x
    rw [Real.rpow_zero, one_mul, neg_one_mul]
  rw [heq, integral_abs_rpow_exp_neg_mul_rpow hp0 one_pos le_rfl, zero_add, Real.one_rpow,
    mul_one, genGaussianV2Const_def, add_comm (1 : ℝ) (1 / p), Real.Gamma_add_one hc.ne']

/-- The unit-scale $p$-generalized Gaussian measure `genGaussianV2Measure p` is a probability
measure on $\mathbb{R}$ for $1 \le p$. -/
theorem isProbabilityMeasure_genGaussianV2Measure {p : ℝ} (hp : 1 ≤ p) :
    IsProbabilityMeasure (genGaussianV2Measure p) := by
  rw [genGaussianV2Measure_def]
  have hint : ∫ x : ℝ, genGaussianV2PDF p x = 1 := by
    have hfun : genGaussianV2PDF p = fun x ↦ (genGaussianV2Const p)⁻¹ * Real.exp (- |x| ^ p) :=
      funext (genGaussianV2PDF_def p)
    rw [hfun, integral_const_mul, integral_exp_neg_rpow hp]
    exact inv_mul_cancel₀ (genGaussianV2Const_pos hp).ne'
  refine MeasureTheory.isProbabilityMeasure_iff.mpr ?_
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_genGaussianV2PDF hp)
      (genGaussianV2PDF_nonneg hp),
    hint, ENNReal.ofReal_one]

/-- The unit-scale $p$-generalized Gaussian measure has no atom at $0$. -/
theorem genGaussianV2Measure_singleton_zero (p : ℝ) : genGaussianV2Measure p {0} = 0 := by
  rw [genGaussianV2Measure_def, withDensity_apply _ (measurableSet_singleton 0),
    Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]

/-! ### 2. Absolute Moments, Odd Moments, Scaling, and CLT Constants -/

/-- Integrability of $x \mapsto |x|^\alpha$ under the scaled $p$-generalized Gaussian measure for
$1 \le p$ and $\alpha \ge 0$. -/
theorem integrable_abs_rpow_genGaussian {p : ℝ} (hp : 1 ≤ p) {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun x : ℝ ↦ |x| ^ α) (genGaussianMeasure p) := by
  have hp0 : 0 < p := by linarith
  have hc : 0 < 1 / p := one_div_pos.mpr hp0
  rw [genGaussianMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (aemeasurable_genGaussianPDF p) (genGaussianPDF_nonneg hp)]
  have heq : (fun x : ℝ ↦ genGaussianPDF p x • |x| ^ α) =
      fun x : ℝ ↦ (genGaussianConst p)⁻¹ * (|x| ^ α * Real.exp (-(1 / p) * |x| ^ p)) := by
    ext x
    rw [genGaussianPDF_def, smul_eq_mul]
    have harg : - |x| ^ p / p = -(1 / p) * |x| ^ p := by ring
    rw [harg]
    ring
  rw [heq]
  exact (integrable_abs_rpow_exp_neg_mul_rpow hp0 hc hα).const_mul _

/-- Absolute moment formula $\mathbb{E}[|g|^\alpha] = p^{\alpha/p} M_p(\alpha)$ for a scaled
$p$-generalized Gaussian random variable ($1 \le p$, $\alpha \ge 0$). -/
theorem integral_abs_rpow_genGaussian {p : ℝ} (hp : 1 ≤ p) {α : ℝ} (hα : 0 ≤ α) :
    ∫ x : ℝ, |x| ^ α ∂(genGaussianMeasure p) = p ^ (α / p) * momentRatio p α := by
  have hp0 : 0 < p := by linarith
  have hc : 0 < 1 / p := one_div_pos.mpr hp0
  rw [genGaussianMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    (aemeasurable_genGaussianPDF p) (genGaussianPDF_nonneg hp)]
  have heq : (fun x : ℝ ↦ genGaussianPDF p x • |x| ^ α) =
      fun x : ℝ ↦ (genGaussianConst p)⁻¹ * (|x| ^ α * Real.exp (-(1 / p) * |x| ^ p)) := by
    ext x
    rw [genGaussianPDF_def, smul_eq_mul]
    have harg : - |x| ^ p / p = -(1 / p) * |x| ^ p := by ring
    rw [harg]
    ring
  rw [heq, integral_const_mul, integral_abs_rpow_exp_neg_mul_rpow hp0 hc hα,
    genGaussianConst_def, momentRatio_def, add_comm (1 : ℝ) (1 / p),
    Real.Gamma_add_one hc.ne']
  have hpow : (1 / p) ^ (-((α + 1) / p)) = p ^ (α / p) * p ^ (1 / p) := by
    rw [one_div, Real.inv_rpow hp0.le, Real.rpow_neg hp0.le, inv_inv,
      ← Real.rpow_add hp0]
    congr 1
    ring
  rw [hpow]
  have hne_c : (2 * p ^ (1 / p) * ((1 / p) * Real.Gamma (1 / p))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos hp0 _).ne')
      (mul_ne_zero hc.ne' (Real.Gamma_pos_of_pos hc).ne')
  field_simp [hne_c]

/-- Odd signed moments $\mathbb{E}[g |g|^\alpha] = 0$ vanish by symmetry for the scaled
$p$-generalized Gaussian measure ($1 \le p$, $\alpha \ge 0$). -/
theorem integral_odd_mul_abs_rpow_genGaussian {p : ℝ} (hp : 1 ≤ p) {α : ℝ} (_hα : 0 ≤ α) :
    ∫ x : ℝ, x * |x| ^ α ∂(genGaussianMeasure p) = 0 := by
  rw [genGaussianMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    (aemeasurable_genGaussianPDF p) (genGaussianPDF_nonneg hp)]
  let φ : ℝ → ℝ := fun x ↦ genGaussianPDF p x • (x * |x| ^ α)
  have hodd : ∀ x : ℝ, φ (-x) = -φ x := fun x ↦ by
    simp only [φ, genGaussianPDF_def, abs_neg, smul_eq_mul]
    ring
  have hneg : ∫ x : ℝ, φ (-x) = ∫ x : ℝ, φ x := by
    have hcomp := Measure.integral_comp_mul_left φ (-1)
    simpa only [neg_one_mul, inv_neg_one, abs_neg, abs_one, one_smul] using hcomp
  have hneg2 : ∫ x : ℝ, φ (-x) = -(∫ x : ℝ, φ x) := by
    simp_rw [hodd]
    exact integral_neg φ
  linarith

/-- Integrability of $x \mapsto |x|^\alpha$ under the unit-scale $p$-generalized Gaussian measure
for $1 \le p$ and $\alpha \ge 0$. -/
theorem integrable_abs_rpow_genGaussianV2 {p : ℝ} (hp : 1 ≤ p) {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun x : ℝ ↦ |x| ^ α) (genGaussianV2Measure p) := by
  have hp0 : 0 < p := by linarith
  rw [genGaussianV2Measure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (aemeasurable_genGaussianV2PDF p) (genGaussianV2PDF_nonneg hp)]
  have heq : (fun x : ℝ ↦ genGaussianV2PDF p x • |x| ^ α) =
      fun x : ℝ ↦ (genGaussianV2Const p)⁻¹ * (|x| ^ α * Real.exp (-(1 : ℝ) * |x| ^ p)) := by
    ext x
    rw [genGaussianV2PDF_def, smul_eq_mul, neg_one_mul]
    ring
  rw [heq]
  exact (integrable_abs_rpow_exp_neg_mul_rpow hp0 one_pos hα).const_mul _

/-- Absolute moment formula $\mathbb{E}[|g|^\alpha] = M_p(\alpha)$ for a unit-scale
$p$-generalized Gaussian random variable ($1 \le p$, $\alpha \ge 0$). -/
theorem integral_abs_rpow_genGaussianV2 {p : ℝ} (hp : 1 ≤ p) {α : ℝ} (hα : 0 ≤ α) :
    ∫ x : ℝ, |x| ^ α ∂(genGaussianV2Measure p) = momentRatio p α := by
  have hp0 : 0 < p := by linarith
  have hc : 0 < 1 / p := one_div_pos.mpr hp0
  rw [genGaussianV2Measure_def, TauCeti.Probability.integral_withDensity_ofReal
    (aemeasurable_genGaussianV2PDF p) (genGaussianV2PDF_nonneg hp)]
  have heq : (fun x : ℝ ↦ genGaussianV2PDF p x • |x| ^ α) =
      fun x : ℝ ↦ (genGaussianV2Const p)⁻¹ * (|x| ^ α * Real.exp (-(1 : ℝ) * |x| ^ p)) := by
    ext x
    rw [genGaussianV2PDF_def, smul_eq_mul, neg_one_mul]
    ring
  rw [heq, integral_const_mul, integral_abs_rpow_exp_neg_mul_rpow hp0 one_pos hα,
    Real.one_rpow, mul_one, genGaussianV2Const_def, momentRatio_def,
    add_comm (1 : ℝ) (1 / p), Real.Gamma_add_one hc.ne']
  have hne : (2 * ((1 / p) * Real.Gamma (1 / p))) ≠ 0 :=
    mul_ne_zero two_ne_zero (mul_ne_zero hc.ne' (Real.Gamma_pos_of_pos hc).ne')
  field_simp [hne]

/-- Odd signed moments $\mathbb{E}[g |g|^\alpha] = 0$ vanish by symmetry for the unit-scale
$p$-generalized Gaussian measure ($1 \le p$, $\alpha \ge 0$). -/
theorem integral_odd_mul_abs_rpow_genGaussianV2 {p : ℝ} (hp : 1 ≤ p) {α : ℝ} (_hα : 0 ≤ α) :
    ∫ x : ℝ, x * |x| ^ α ∂(genGaussianV2Measure p) = 0 := by
  rw [genGaussianV2Measure_def, TauCeti.Probability.integral_withDensity_ofReal
    (aemeasurable_genGaussianV2PDF p) (genGaussianV2PDF_nonneg hp)]
  let φ : ℝ → ℝ := fun x ↦ genGaussianV2PDF p x • (x * |x| ^ α)
  have hodd : ∀ x : ℝ, φ (-x) = -φ x := fun x ↦ by
    simp only [φ, genGaussianV2PDF_def, abs_neg, smul_eq_mul]
    ring
  have hneg : ∫ x : ℝ, φ (-x) = ∫ x : ℝ, φ x := by
    have hcomp := Measure.integral_comp_mul_left φ (-1)
    simpa only [neg_one_mul, inv_neg_one, abs_neg, abs_one, one_smul] using hcomp
  have hneg2 : ∫ x : ℝ, φ (-x) = -(∫ x : ℝ, φ x) := by
    simp_rw [hodd]
    exact integral_neg φ
  linarith

/-- Scaling bridge between the unit-scale and scaled $p$-generalized Gaussian measures: if $g$ has
law `genGaussianV2Measure p`, then $p^{1/p} g$ has law `genGaussianMeasure p`. -/
theorem genGaussianV2Measure_map_mul {p : ℝ} (hp : 1 ≤ p) :
    (genGaussianV2Measure p).map (fun x ↦ p ^ (1 / p) * x) = genGaussianMeasure p := by
  have hp0 : 0 < p := by linarith
  let c : ℝ := p ^ (1 / p)
  have hc : 0 < c := Real.rpow_pos_of_pos hp0 _
  have hscale : ∀ y : ℝ, c⁻¹ * genGaussianV2PDF p (c⁻¹ * y) = genGaussianPDF p y := by
    intro y
    rw [genGaussianV2PDF_def, genGaussianPDF_def, genGaussianV2Const_def, genGaussianConst_def]
    have habs : |c⁻¹ * y| ^ p = |y| ^ p / p := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hc),
        Real.mul_rpow (inv_pos.mpr hc).le (abs_nonneg y), Real.inv_rpow hc.le,
        ← Real.rpow_neg hc.le, show c = p ^ (1 / p) from rfl, ← Real.rpow_mul hp0.le,
        show (1 / p) * (-p) = (-1 : ℝ) by rw [mul_neg, one_div_mul_cancel hp0.ne'],
        Real.rpow_neg_one, div_eq_inv_mul]
    rw [habs, neg_div]
    have hconst : c⁻¹ * (2 * Real.Gamma (1 + 1 / p))⁻¹ =
        (2 * p ^ (1 / p) * Real.Gamma (1 + 1 / p))⁻¹ := by
      rw [← mul_inv]
      congr 1
      dsimp only [c]
      ring
    rw [← mul_assoc, hconst]
  refine Measure.ext fun s hs ↦ ?_
  have hmeas_pre : MeasurableSet ((fun x : ℝ ↦ c * x) ⁻¹' s) :=
    (measurable_const_mul c) hs
  have hint_y : Integrable (s.indicator (fun y : ℝ ↦ genGaussianV2PDF p (c⁻¹ * y))) volume :=
    ((integrable_genGaussianV2PDF hp).comp_mul_left' (inv_ne_zero hc.ne')).indicator hs
  have hint_x :
      Integrable (fun x : ℝ ↦ s.indicator (fun y : ℝ ↦ genGaussianV2PDF p (c⁻¹ * y)) (c * x))
        volume :=
    hint_y.comp_mul_left' hc.ne'
  have hint_s : Integrable (s.indicator (genGaussianPDF p)) volume :=
    (integrable_genGaussianPDF hp).indicator hs
  have hnn_x :
      0 ≤ᵐ[volume] fun x : ℝ ↦
        s.indicator (fun y : ℝ ↦ genGaussianV2PDF p (c⁻¹ * y)) (c * x) :=
    ae_of_all _ fun x ↦ Set.indicator_nonneg (fun y _ ↦ genGaussianV2PDF_nonneg_ptwise hp _) _
  have hnn_s : 0 ≤ᵐ[volume] s.indicator (genGaussianPDF p) :=
    ae_of_all _ fun y ↦ Set.indicator_nonneg (fun _ _ ↦ genGaussianPDF_nonneg_ptwise hp _) _
  have hfun_eq :
      ((fun x : ℝ ↦ c * x) ⁻¹' s).indicator (fun x : ℝ ↦ ENNReal.ofReal (genGaussianV2PDF p x)) =
        fun x : ℝ ↦ ENNReal.ofReal
          (s.indicator (fun y : ℝ ↦ genGaussianV2PDF p (c⁻¹ * y)) (c * x)) := by
    ext x
    by_cases hx : c * x ∈ s
    · have hx' : x ∈ (fun x : ℝ ↦ c * x) ⁻¹' s := hx
      simp only [Set.indicator_of_mem hx', Set.indicator_of_mem hx, inv_mul_cancel_left₀ hc.ne']
    · have hx' : x ∉ (fun x : ℝ ↦ c * x) ⁻¹' s := hx
      simp only [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
  have hind_s :
      s.indicator (fun y : ℝ ↦ ENNReal.ofReal (genGaussianPDF p y)) =
        fun y : ℝ ↦ ENNReal.ofReal (s.indicator (genGaussianPDF p) y) := by
    ext y
    by_cases hy : y ∈ s
    · simp only [Set.indicator_of_mem hy]
    · simp only [Set.indicator_of_notMem hy, ENNReal.ofReal_zero]
  rw [Measure.map_apply (measurable_const_mul c) hs, genGaussianV2Measure_def,
    withDensity_apply _ hmeas_pre, ← lintegral_indicator hmeas_pre, hfun_eq,
    ← ofReal_integral_eq_lintegral_ofReal hint_x hnn_x,
    Measure.integral_comp_mul_left (s.indicator (fun y : ℝ ↦ genGaussianV2PDF p (c⁻¹ * y))) c,
    abs_of_pos (inv_pos.mpr hc), smul_eq_mul, ← integral_const_mul]
  have hcongr :
      ∫ y : ℝ, c⁻¹ * s.indicator (fun y : ℝ ↦ genGaussianV2PDF p (c⁻¹ * y)) y =
        ∫ y : ℝ, s.indicator (genGaussianPDF p) y := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ s
    · simp only [Set.indicator_of_mem hy, hscale]
    · simp only [Set.indicator_of_notMem hy, mul_zero]
  rw [hcongr, ofReal_integral_eq_lintegral_ofReal hint_s hnn_s, ← hind_s,
    lintegral_indicator hs, ← withDensity_apply _ hs, ← genGaussianMeasure_def]

/-- Gamma ratio identity $M_p(p) = 1 / p$ for $1 \le p$. -/
theorem momentRatio_self {p : ℝ} (hp : 1 ≤ p) : momentRatio p p = 1 / p := by
  have hp0 : 0 < p := by linarith
  have hc : 0 < 1 / p := one_div_pos.mpr hp0
  have harg : (p + 1) / p = 1 / p + 1 := by field_simp [hp0.ne']; ring
  rw [momentRatio_def, harg, Real.Gamma_add_one hc.ne',
    mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hc).ne']

/-- Gamma ratio identity $M_p(2p) = (p + 1) / p^2$ for $1 \le p$. -/
theorem momentRatio_two_mul {p : ℝ} (hp : 1 ≤ p) : momentRatio p (2 * p) = (p + 1) / p ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hc : 0 < 1 / p := one_div_pos.mpr hp0
  have h1p : 1 / p + 1 ≠ 0 := by positivity
  have harg : (2 * p + 1) / p = (1 / p + 1) + 1 := by field_simp [hp0.ne']; ring
  rw [momentRatio_def, harg, Real.Gamma_add_one h1p, Real.Gamma_add_one hc.ne',
    ← mul_assoc, mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hc).ne']
  field_simp [hp0.ne']
  ring

/-- Gamma ratio identity $M_p(p + 2) = (3 / p) M_p(2)$ for $1 \le p$. -/
theorem momentRatio_add_two {p : ℝ} (hp : 1 ≤ p) :
    momentRatio p (p + 2) = (3 / p) * momentRatio p 2 := by
  have hp0 : 0 < p := by linarith
  have h3p : 3 / p ≠ 0 := by positivity
  have harg1 : (p + 2 + 1) / p = 3 / p + 1 := by field_simp [hp0.ne']; ring
  have harg2 : (2 + 1) / p = 3 / p := by ring
  rw [momentRatio_def, momentRatio_def, harg1, harg2, Real.Gamma_add_one h3p]
  ring

/-- Positivity of $M_p(\alpha)$ for $1 \le p$ and $\alpha \ge 0$. -/
theorem momentRatio_pos {p : ℝ} (hp : 1 ≤ p) {α : ℝ} (hα : 0 ≤ α) : 0 < momentRatio p α := by
  rw [momentRatio_def]
  exact div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity))

/-- Positivity of the asymptotic central-limit mean $\sqrt{2 M_p(2)} p^{1/p}$ for $1 \le p$. -/
theorem cltMean_pos {p : ℝ} (hp : 1 ≤ p) : 0 < cltMean p := by
  have hp0 : 0 < p := by linarith
  rw [cltMean_def]
  exact mul_pos
    (mul_pos (Real.sqrt_pos.mpr two_pos)
      (Real.sqrt_pos.mpr (div_pos (Real.Gamma_pos_of_pos (by positivity))
        (Real.Gamma_pos_of_pos (by positivity)))))
    (Real.rpow_pos_of_pos hp0 _)

private lemma quad_cs_alg {p a m2 m4 p4 : ℝ} (hp0 : 0 < p) (hp4 : 0 < p4)
    (ha_sq : a ^ 2 = p4 * m2 ^ 2)
    (hnonneg : 0 ≤ p ^ 2 * (p4 * m4) - 4 * p * a * (3 * a) + 4 * a ^ 2 * (p + 1) +
      (4 * p * a - 2 * p ^ 2 * a) * a + (4 * p * a ^ 2 - 8 * a ^ 2) * 1 +
      (p ^ 2 * a ^ 2 - 4 * p * a ^ 2 + 4 * a ^ 2)) :
    (1 + 4 / p) * m2 ^ 2 ≤ m4 := by
  have h1 : p ^ 2 * (p4 * m4) - 4 * p * a * (3 * a) + 4 * a ^ 2 * (p + 1) +
      (4 * p * a - 2 * p ^ 2 * a) * a + (4 * p * a ^ 2 - 8 * a ^ 2) * 1 +
      (p ^ 2 * a ^ 2 - 4 * p * a ^ 2 + 4 * a ^ 2) =
      p ^ 2 * p4 * m4 - (p ^ 2 + 4 * p) * a ^ 2 := by ring
  rw [h1, ha_sq] at hnonneg
  have h2 : p ^ 2 * p4 * m4 - (p ^ 2 + 4 * p) * (p4 * m2 ^ 2) =
      (p ^ 2 * p4) * (m4 - (1 + 4 / p) * m2 ^ 2) := by
    field_simp [hp0.ne']
  rw [h2] at hnonneg
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnonneg (mul_pos (pow_pos hp0 2) hp4))

private lemma momentRatio_four_ge {p : ℝ} (hp : 1 ≤ p) :
    (1 + 4 / p) * (momentRatio p 2) ^ 2 ≤ momentRatio p 4 := by
  have hp0 : 0 < p := by linarith
  have : IsProbabilityMeasure (genGaussianMeasure p) := isProbabilityMeasure_genGaussianMeasure hp
  let a : ℝ := p ^ (2 / p) * momentRatio p 2
  let μ := genGaussianMeasure p
  have h1 : Integrable (fun x : ℝ ↦ p ^ 2 * |x| ^ (4 : ℝ)) μ :=
    (integrable_abs_rpow_genGaussian hp (by norm_num)).const_mul _
  have h2 : Integrable (fun x : ℝ ↦ 4 * p * a * |x| ^ (p + 2)) μ :=
    (integrable_abs_rpow_genGaussian hp (by linarith)).const_mul _
  have h3 : Integrable (fun x : ℝ ↦ 4 * a ^ 2 * |x| ^ (2 * p)) μ :=
    (integrable_abs_rpow_genGaussian hp (by linarith)).const_mul _
  have h4 : Integrable (fun x : ℝ ↦ (4 * p * a - 2 * p ^ 2 * a) * |x| ^ (2 : ℝ)) μ :=
    (integrable_abs_rpow_genGaussian hp (by norm_num)).const_mul _
  have h5 : Integrable (fun x : ℝ ↦ (4 * p * a ^ 2 - 8 * a ^ 2) * |x| ^ p) μ :=
    (integrable_abs_rpow_genGaussian hp hp0.le).const_mul _
  have h6 : Integrable (fun _ : ℝ ↦ p ^ 2 * a ^ 2 - 4 * p * a ^ 2 + 4 * a ^ 2) μ :=
    integrable_const _
  have hi1 : ∫ x, p ^ 2 * |x| ^ (4 : ℝ) ∂μ = p ^ 2 * (p ^ (4 / p) * momentRatio p 4) := by
    rw [integral_const_mul, integral_abs_rpow_genGaussian hp (by norm_num)]
  have hi2 : ∫ x, 4 * p * a * |x| ^ (p + 2) ∂μ = 4 * p * a * (3 * a) := by
    have hp_add : p ^ ((p + 2) / p) = p * p ^ (2 / p) := by
      have hdiv : (p + 2) / p = 1 + 2 / p := by field_simp [hp0.ne']
      rw [hdiv, Real.rpow_add hp0, Real.rpow_one]
    rw [integral_const_mul, integral_abs_rpow_genGaussian hp (by linarith),
      momentRatio_add_two hp, hp_add]
    congr 1; simp only [a]; field_simp [hp0.ne']
  have hi3 : ∫ x, 4 * a ^ 2 * |x| ^ (2 * p) ∂μ = 4 * a ^ 2 * (p + 1) := by
    rw [integral_const_mul, integral_abs_rpow_genGaussian hp (by linarith),
      momentRatio_two_mul hp, mul_div_cancel_right₀ _ hp0.ne', Real.rpow_two]
    congr 1; field_simp [hp0.ne']
  have hi4 : ∫ x, (4 * p * a - 2 * p ^ 2 * a) * |x| ^ (2 : ℝ) ∂μ =
      (4 * p * a - 2 * p ^ 2 * a) * a := by
    rw [integral_const_mul, integral_abs_rpow_genGaussian hp (by norm_num)]
  have hi5 : ∫ x, (4 * p * a ^ 2 - 8 * a ^ 2) * |x| ^ p ∂μ =
      (4 * p * a ^ 2 - 8 * a ^ 2) * 1 := by
    rw [integral_const_mul, integral_abs_rpow_genGaussian hp hp0.le, momentRatio_self hp,
      div_self hp0.ne', Real.rpow_one, mul_one_div_cancel hp0.ne']
  have hi6 : ∫ _ : ℝ, p ^ 2 * a ^ 2 - 4 * p * a ^ 2 + 4 * a ^ 2 ∂μ =
      p ^ 2 * a ^ 2 - 4 * p * a ^ 2 + 4 * a ^ 2 := by
    rw [integral_const, probReal_univ, one_smul]
  have hf_eq : (fun x : ℝ ↦ (p * (|x| ^ 2 - a) - 2 * a * (|x| ^ p - 1)) ^ 2) = fun x : ℝ ↦
      ((((p ^ 2 * |x| ^ (4 : ℝ) - 4 * p * a * |x| ^ (p + 2)) + 4 * a ^ 2 * |x| ^ (2 * p)) +
        (4 * p * a - 2 * p ^ 2 * a) * |x| ^ (2 : ℝ)) +
        (4 * p * a ^ 2 - 8 * a ^ 2) * |x| ^ p) +
        (p ^ 2 * a ^ 2 - 4 * p * a ^ 2 + 4 * a ^ 2) := by
    ext x
    have hx4 : |x| ^ (4 : ℝ) = (|x| ^ 2) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℕ) + (2 : ℕ) by norm_num,
        Real.rpow_add' (abs_nonneg x) (by norm_num), Real.rpow_natCast]
      ring
    have hxp2 : |x| ^ (p + 2) = |x| ^ 2 * |x| ^ p := by
      rw [add_comm, Real.rpow_add' (abs_nonneg x) (by linarith), Real.rpow_two]
    have hx2p : |x| ^ (2 * p) = (|x| ^ p) ^ 2 := by
      rw [mul_comm, Real.rpow_mul (abs_nonneg x), Real.rpow_two]
    rw [hx4, hxp2, hx2p, Real.rpow_two]; ring
  have h12 :
      Integrable (fun x : ℝ ↦ p ^ 2 * |x| ^ (4 : ℝ) - 4 * p * a * |x| ^ (p + 2)) μ := h1.sub h2
  have h123 : Integrable (fun x : ℝ ↦
      (p ^ 2 * |x| ^ (4 : ℝ) - 4 * p * a * |x| ^ (p + 2)) + 4 * a ^ 2 * |x| ^ (2 * p)) μ :=
    h12.add h3
  have h1234 : Integrable (fun x : ℝ ↦
      ((p ^ 2 * |x| ^ (4 : ℝ) - 4 * p * a * |x| ^ (p + 2)) + 4 * a ^ 2 * |x| ^ (2 * p)) +
      (4 * p * a - 2 * p ^ 2 * a) * |x| ^ (2 : ℝ)) μ := h123.add h4
  have h12345 : Integrable (fun x : ℝ ↦
      (((p ^ 2 * |x| ^ (4 : ℝ) - 4 * p * a * |x| ^ (p + 2)) + 4 * a ^ 2 * |x| ^ (2 * p)) +
      (4 * p * a - 2 * p ^ 2 * a) * |x| ^ (2 : ℝ)) +
      (4 * p * a ^ 2 - 8 * a ^ 2) * |x| ^ p) μ := h1234.add h5
  have hi12 : ∫ x, (p ^ 2 * |x| ^ (4 : ℝ) - 4 * p * a * |x| ^ (p + 2)) ∂μ =
      p ^ 2 * (p ^ (4 / p) * momentRatio p 4) - 4 * p * a * (3 * a) := by
    rw [integral_sub h1 h2, hi1, hi2]
  have hi123 : ∫ x, ((p ^ 2 * |x| ^ (4 : ℝ) - 4 * p * a * |x| ^ (p + 2)) +
      4 * a ^ 2 * |x| ^ (2 * p)) ∂μ =
      (p ^ 2 * (p ^ (4 / p) * momentRatio p 4) - 4 * p * a * (3 * a)) +
        4 * a ^ 2 * (p + 1) := by
    rw [integral_add h12 h3, hi12, hi3]
  have hi1234 : ∫ x, (((p ^ 2 * |x| ^ (4 : ℝ) - 4 * p * a * |x| ^ (p + 2)) +
      4 * a ^ 2 * |x| ^ (2 * p)) + (4 * p * a - 2 * p ^ 2 * a) * |x| ^ (2 : ℝ)) ∂μ =
      ((p ^ 2 * (p ^ (4 / p) * momentRatio p 4) - 4 * p * a * (3 * a)) +
        4 * a ^ 2 * (p + 1)) +
      (4 * p * a - 2 * p ^ 2 * a) * a := by
    rw [integral_add h123 h4, hi123, hi4]
  have hi12345 : ∫ x, ((((p ^ 2 * |x| ^ (4 : ℝ) - 4 * p * a * |x| ^ (p + 2)) +
      4 * a ^ 2 * |x| ^ (2 * p)) + (4 * p * a - 2 * p ^ 2 * a) * |x| ^ (2 : ℝ)) +
      (4 * p * a ^ 2 - 8 * a ^ 2) * |x| ^ p) ∂μ =
      (((p ^ 2 * (p ^ (4 / p) * momentRatio p 4) - 4 * p * a * (3 * a)) +
        4 * a ^ 2 * (p + 1)) +
      (4 * p * a - 2 * p ^ 2 * a) * a) + (4 * p * a ^ 2 - 8 * a ^ 2) * 1 := by
    rw [integral_add h1234 h5, hi1234, hi5]
  have hnonneg : 0 ≤ ∫ x, (p * (|x| ^ 2 - a) - 2 * a * (|x| ^ p - 1)) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [hf_eq, integral_add h12345 h6, hi12345, hi6] at hnonneg
  have ha_sq : a ^ 2 = p ^ (4 / p) * (momentRatio p 2) ^ 2 := by
    simp only [a]; rw [mul_pow, ← Real.rpow_natCast (p ^ (2 / p)) 2, ← Real.rpow_mul hp0.le]
    congr 2; push_cast; ring
  exact quad_cs_alg hp0 (Real.rpow_pos_of_pos hp0 _) ha_sq hnonneg

/-- Positivity of the limiting central-limit variance $\sigma_p^2$ (`EqCLTVariance`) for all
$1 \le p$. -/
theorem cltVariance_pos {p : ℝ} (hp : 1 ≤ p) : 0 < cltVariance p := by
  have hp0 : 0 < p := by linarith
  have hm2 : 0 < momentRatio p 2 := momentRatio_pos hp (by norm_num)
  have hm4 : (1 + 4 / p) * (momentRatio p 2) ^ 2 ≤ momentRatio p 4 := momentRatio_four_ge hp
  have hnum_pos : 0 < momentRatio p 4 + (1 - 4 / p) * (momentRatio p 2) ^ 2 := by
    nlinarith [sq_pos_of_pos hm2]
  rw [cltVariance_def]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hp0 _) hnum_pos) (mul_pos (by norm_num) hm2)

/-- At $p = 2$, the limiting central-limit variance `cltVariance 2` equals $1 / 2$, matching
Hammersley's Euclidean hypersphere CLT. -/
theorem cltVariance_at_two : cltVariance 2 = 1 / 2 := by
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  have hGamma_ne : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
  have hm2 : momentRatio 2 2 = 1 / 2 := by
    have harg : ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
    rw [momentRatio_def, harg, Real.Gamma_add_one hc.ne', mul_div_cancel_right₀ _ hGamma_ne]
  have hm4 : momentRatio 2 4 = 3 / 4 := by
    have harg1 : ((4 : ℝ) + 1) / 2 = 3 / 2 + 1 := by norm_num
    have harg2 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
    rw [momentRatio_def, harg1, Real.Gamma_add_one (by norm_num),
      harg2, Real.Gamma_add_one hc.ne']
    field_simp [hGamma_ne]; ring
  rw [cltVariance_def, hm2, hm4]; norm_num

/-! ### 3. Exponential Integrability and 5D Joint Cumulant-Generating Function -/

/-- Exponential integrability $\mathbb{E}[\exp(t |g|^p)] < \infty$ under `genGaussianMeasure p`
for $1 \le p$ and $t < 1 / p$. -/
theorem integrable_exp_mul_rpow_genGaussian {p : ℝ} (hp : 1 ≤ p) {t : ℝ} (ht : t < 1 / p) :
    Integrable (fun x : ℝ ↦ Real.exp (t * |x| ^ p)) (genGaussianMeasure p) := by
  have hp0 : 0 < p := by linarith
  have hc : 0 < 1 / p - t := sub_pos.mpr ht
  rw [genGaussianMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (aemeasurable_genGaussianPDF p) (genGaussianPDF_nonneg hp)]
  have heq : (fun x : ℝ ↦ genGaussianPDF p x • Real.exp (t * |x| ^ p)) =
      fun x : ℝ ↦ (genGaussianConst p)⁻¹ *
        (|x| ^ (0 : ℝ) * Real.exp (-(1 / p - t) * |x| ^ p)) := by
    ext x
    rw [genGaussianPDF_def, smul_eq_mul, Real.rpow_zero, one_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq]
  exact (integrable_abs_rpow_exp_neg_mul_rpow hp0 hc le_rfl).const_mul _

/-- Exponential integrability $\mathbb{E}[\exp(t |g|^p)] < \infty$ under the unit-scale
`genGaussianV2Measure p` for $1 \le p$ and $t < 1$. -/
theorem integrable_exp_mul_rpow_genGaussianV2 {p : ℝ} (hp : 1 ≤ p) {t : ℝ} (ht : t < 1) :
    Integrable (fun x : ℝ ↦ Real.exp (t * |x| ^ p)) (genGaussianV2Measure p) := by
  have hp0 : 0 < p := by linarith
  have hc : 0 < 1 - t := sub_pos.mpr ht
  rw [genGaussianV2Measure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (aemeasurable_genGaussianV2PDF p) (genGaussianV2PDF_nonneg hp)]
  have heq : (fun x : ℝ ↦ genGaussianV2PDF p x • Real.exp (t * |x| ^ p)) =
      fun x : ℝ ↦ (genGaussianV2Const p)⁻¹ *
        (|x| ^ (0 : ℝ) * Real.exp (-(1 - t) * |x| ^ p)) := by
    ext x
    rw [genGaussianV2PDF_def, smul_eq_mul, Real.rpow_zero, one_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq]
  exact (integrable_abs_rpow_exp_neg_mul_rpow hp0 hc le_rfl).const_mul _

/-- Exact moment generating function $\mathbb{E}[\exp(t |g|^p)] = (1 - t)^{-1/p}$ under the
unit-scale `genGaussianV2Measure p` for $1 \le p$ and $t < 1$. -/
theorem integral_exp_mul_rpow_genGaussianV2 {p : ℝ} (hp : 1 ≤ p) {t : ℝ} (ht : t < 1) :
    ∫ x : ℝ, Real.exp (t * |x| ^ p) ∂(genGaussianV2Measure p) = (1 - t) ^ (-(1 / p)) := by
  have hp0 : 0 < p := by linarith
  have hc : 0 < 1 / p := one_div_pos.mpr hp0
  rw [genGaussianV2Measure_def, TauCeti.Probability.integral_withDensity_ofReal
    (aemeasurable_genGaussianV2PDF p) (genGaussianV2PDF_nonneg hp)]
  have heq : (fun x : ℝ ↦ genGaussianV2PDF p x • Real.exp (t * |x| ^ p)) =
      fun x : ℝ ↦ (genGaussianV2Const p)⁻¹ *
        (|x| ^ (0 : ℝ) * Real.exp (-(1 - t) * |x| ^ p)) := by
    ext x
    rw [genGaussianV2PDF_def, smul_eq_mul, Real.rpow_zero, one_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq, integral_const_mul,
    integral_abs_rpow_exp_neg_mul_rpow hp0 (sub_pos.mpr ht) le_rfl,
    zero_add, genGaussianV2Const_def, add_comm (1 : ℝ) (1 / p), Real.Gamma_add_one hc.ne']
  have hne : (2 * ((1 / p) * Real.Gamma (1 / p))) ≠ 0 :=
    mul_ne_zero two_ne_zero (mul_ne_zero hc.ne' (Real.Gamma_pos_of_pos hc).ne')
  field_simp [hne]

private lemma rpow_two_le_one_add_rpow {p u : ℝ} (hp : 2 ≤ p) (hu : 0 ≤ u) :
    u ^ (2 : ℝ) ≤ 1 + u ^ p := by
  rcases le_or_gt u 1 with hu1 | hu1
  · have h1 : u ^ (2 : ℝ) ≤ (1 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow hu hu1 zero_le_two
    rw [Real.one_rpow] at h1
    linarith [Real.rpow_nonneg hu p]
  · have h1 : u ^ (2 : ℝ) ≤ u ^ p := Real.rpow_le_rpow_of_exponent_le hu1.le hp
    linarith

private lemma inner_lpPairVec5 (p : ℝ) (t : EuclideanSpace ℝ (Fin 5)) (q : ℝ × ℝ) :
    ⟪t, lpPairVec5 p q⟫_ℝ =
      t 0 * q.1 ^ 2 + t 1 * q.2 ^ 2 + t 2 * q.1 * q.2 +
        t 3 * |q.1| ^ p + t 4 * |q.2| ^ p := by
  rw [PiLp.inner_apply, Fin.sum_univ_five]
  simp only [RCLike.inner_apply, conj_trivial, lpPairVec5_0, lpPairVec5_1, lpPairVec5_2,
    lpPairVec5_3, lpPairVec5_4, sq_abs]
  ring

/-- The origin $0 \in \mathbb{R}^5$ lies in the interior of the multivariate exponential
integrability domain of `lpJointLaw5 p` for every $p \ge 2$ (`20261026_distance.tex`, lines
1075–1086). -/
theorem zero_mem_interior_mvIntegrableExpSet_lpJointLaw5 {p : ℝ} (hp : 2 ≤ p) :
    (0 : EuclideanSpace ℝ (Fin 5)) ∈
      interior (ProbabilityTheory.mvIntegrableExpSet (lpJointLaw5 p)) := by
  have hp1 : 1 ≤ p := by linarith
  have : IsProbabilityMeasure (genGaussianV2Measure p) :=
    isProbabilityMeasure_genGaussianV2Measure hp1
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1 / 5, by norm_num, fun t ht ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at ht
  have ht_coord (i : Fin 5) : |t i| < 1 / 5 :=
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le t i) ht
  rw [ProbabilityTheory.mem_mvIntegrableExpSet_iff, lpJointLaw5_def]
  have hfn_meas :
      AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 5) ↦ Real.exp ⟪t, z⟫_ℝ)
        (((genGaussianV2Measure p).prod (genGaussianV2Measure p)).map (lpPairVec5 p)) :=
    (Real.continuous_exp.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
  rw [integrable_map_measure hfn_meas (measurable_lpPairVec5 p).aemeasurable]
  have hprod :
      Integrable (fun q : ℝ × ℝ ↦
        (Real.exp (3 / 5) * Real.exp ((1 / 2 : ℝ) * |q.1| ^ p)) *
          Real.exp ((1 / 2 : ℝ) * |q.2| ^ p))
        ((genGaussianV2Measure p).prod (genGaussianV2Measure p)) :=
    ((integrable_exp_mul_rpow_genGaussianV2 hp1
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul _).mul_prod
      (integrable_exp_mul_rpow_genGaussianV2 hp1 (by norm_num : (1 / 2 : ℝ) < 1))
  have hcomp_meas :
      AEStronglyMeasurable
        ((fun z : EuclideanSpace ℝ (Fin 5) ↦ Real.exp ⟪t, z⟫_ℝ) ∘ lpPairVec5 p)
        ((genGaussianV2Measure p).prod (genGaussianV2Measure p)) :=
    ((Real.continuous_exp.comp (continuous_const.inner continuous_id)).measurable.comp
      (measurable_lpPairVec5 p)).aestronglyMeasurable
  refine hprod.mono' hcomp_meas (ae_of_all _ fun q ↦ ?_)
  rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [inner_lpPairVec5]
  have hxy : |q.1 * q.2| ≤ (q.1 ^ 2 + q.2 ^ 2) / 2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (q.1 + q.2)], by nlinarith [sq_nonneg (q.1 - q.2)]⟩
  have hx2 : q.1 ^ 2 ≤ 1 + |q.1| ^ p := by
    simpa only [sq_abs, Real.rpow_two] using rpow_two_le_one_add_rpow hp (abs_nonneg q.1)
  have hy2 : q.2 ^ 2 ≤ 1 + |q.2| ^ p := by
    simpa only [sq_abs, Real.rpow_two] using rpow_two_le_one_add_rpow hp (abs_nonneg q.2)
  have h0 : t 0 * q.1 ^ 2 ≤ (1 / 5 : ℝ) * q.1 ^ 2 :=
    mul_le_mul_of_nonneg_right ((le_abs_self (t 0)).trans (ht_coord 0).le) (sq_nonneg _)
  have h1 : t 1 * q.2 ^ 2 ≤ (1 / 5 : ℝ) * q.2 ^ 2 :=
    mul_le_mul_of_nonneg_right ((le_abs_self (t 1)).trans (ht_coord 1).le) (sq_nonneg _)
  have h2 : t 2 * q.1 * q.2 ≤ (1 / 5 : ℝ) * ((q.1 ^ 2 + q.2 ^ 2) / 2) := by
    calc t 2 * q.1 * q.2 = t 2 * (q.1 * q.2) := by ring
      _ ≤ |t 2 * (q.1 * q.2)| := le_abs_self _
      _ = |t 2| * |q.1 * q.2| := abs_mul _ _
      _ ≤ (1 / 5 : ℝ) * ((q.1 ^ 2 + q.2 ^ 2) / 2) :=
        mul_le_mul (ht_coord 2).le hxy (abs_nonneg _) (by norm_num)
  have h3 : t 3 * |q.1| ^ p ≤ (1 / 5 : ℝ) * |q.1| ^ p :=
    mul_le_mul_of_nonneg_right ((le_abs_self (t 3)).trans (ht_coord 3).le)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have h4 : t 4 * |q.2| ^ p ≤ (1 / 5 : ℝ) * |q.2| ^ p :=
    mul_le_mul_of_nonneg_right ((le_abs_self (t 4)).trans (ht_coord 4).le)
      (Real.rpow_nonneg (abs_nonneg _) _)
  linarith

/-- Integral formula for the 5-dimensional joint cumulant-generating function
$\widetilde{\Lambda}_p(t)$ of $(g_1^2, (g_1')^2, g_1 g_1', |g_1|^p, |g_1'|^p)$ for $p \ge 2$
(`EqLogMGFFiveIntro`, lines 231–241 and lines 1064–1071). -/
theorem lpJointCgf5_eq_integral {p : ℝ} (hp : 2 ≤ p) (t : EuclideanSpace ℝ (Fin 5))
    (ht : t ∈ ProbabilityTheory.mvIntegrableExpSet (lpJointLaw5 p)) :
    lpJointCgf5 p t =
      Real.log ((4 * Real.Gamma (1 + 1 / p) ^ 2)⁻¹ *
        ∫ q : ℝ × ℝ, Real.exp (t 0 * q.1 ^ 2 + t 1 * q.2 ^ 2 + t 2 * q.1 * q.2 +
          (t 3 - 1) * |q.1| ^ p + (t 4 - 1) * |q.2| ^ p)) := by
  have hp1 : 1 ≤ p := by linarith
  have : IsProbabilityMeasure (genGaussianV2Measure p) :=
    isProbabilityMeasure_genGaussianV2Measure hp1
  have : IsProbabilityMeasure (lpJointLaw5 p) := by
    rw [lpJointLaw5_def]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_lpPairVec5 p).aemeasurable).mpr
      inferInstance
  rw [lpJointCgf5_def, ← Real.log_exp (ProbabilityTheory.mvCgf (lpJointLaw5 p) t),
    ProbabilityTheory.exp_mvCgf ht, lpJointLaw5_def]
  have hfn_meas :
      AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 5) ↦ Real.exp ⟪t, z⟫_ℝ)
        (((genGaussianV2Measure p).prod (genGaussianV2Measure p)).map (lpPairVec5 p)) :=
    (Real.continuous_exp.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
  rw [MeasureTheory.integral_map (measurable_lpPairVec5 p).aemeasurable hfn_meas]
  have hpdf_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (genGaussianV2PDF p x)) :=
    ENNReal.measurable_ofReal.comp (measurable_genGaussianV2PDF p)
  have hprod_dens :
      (genGaussianV2Measure p).prod (genGaussianV2Measure p) =
        volume.withDensity (fun q : ℝ × ℝ ↦
          ENNReal.ofReal (genGaussianV2PDF p q.1 * genGaussianV2PDF p q.2)) := by
    rw [genGaussianV2Measure_def, MeasureTheory.prod_withDensity hpdf_meas hpdf_meas,
      ← Measure.volume_eq_prod]
    congr 1
    ext q
    rw [ENNReal.ofReal_mul (genGaussianV2PDF_nonneg_ptwise hp1 q.1)]
  have hprod_meas :
      AEMeasurable (fun q : ℝ × ℝ ↦ genGaussianV2PDF p q.1 * genGaussianV2PDF p q.2) volume :=
    (((measurable_genGaussianV2PDF p).comp measurable_fst).mul
      ((measurable_genGaussianV2PDF p).comp measurable_snd)).aemeasurable
  have hprod_nn :
      0 ≤ᵐ[volume] fun q : ℝ × ℝ ↦ genGaussianV2PDF p q.1 * genGaussianV2PDF p q.2 :=
    ae_of_all _ fun q ↦
      mul_nonneg (genGaussianV2PDF_nonneg_ptwise hp1 q.1) (genGaussianV2PDF_nonneg_ptwise hp1 q.2)
  rw [hprod_dens, TauCeti.Probability.integral_withDensity_ofReal hprod_meas hprod_nn]
  have hcongr :
      ∫ q : ℝ × ℝ,
          (genGaussianV2PDF p q.1 * genGaussianV2PDF p q.2) • Real.exp ⟪t, lpPairVec5 p q⟫_ℝ =
        ∫ q : ℝ × ℝ, (4 * Real.Gamma (1 + 1 / p) ^ 2)⁻¹ *
          Real.exp (t 0 * q.1 ^ 2 + t 1 * q.2 ^ 2 + t 2 * q.1 * q.2 +
            (t 3 - 1) * |q.1| ^ p + (t 4 - 1) * |q.2| ^ p) := by
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only
    rw [smul_eq_mul, genGaussianV2PDF_def, genGaussianV2PDF_def, genGaussianV2Const_def,
      inner_lpPairVec5]
    have hconst : (2 * Real.Gamma (1 + 1 / p))⁻¹ * (2 * Real.Gamma (1 + 1 / p))⁻¹ =
        (4 * Real.Gamma (1 + 1 / p) ^ 2)⁻¹ := by
      rw [← mul_inv]
      congr 1
      ring
    have hexp :
        Real.exp (- |q.1| ^ p) * Real.exp (- |q.2| ^ p) *
            Real.exp (t 0 * q.1 ^ 2 + t 1 * q.2 ^ 2 + t 2 * q.1 * q.2 +
              t 3 * |q.1| ^ p + t 4 * |q.2| ^ p) =
          Real.exp (t 0 * q.1 ^ 2 + t 1 * q.2 ^ 2 + t 2 * q.1 * q.2 +
            (t 3 - 1) * |q.1| ^ p + (t 4 - 1) * |q.2| ^ p) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc ((2 * Real.Gamma (1 + 1 / p))⁻¹ * Real.exp (- |q.1| ^ p) *
            ((2 * Real.Gamma (1 + 1 / p))⁻¹ * Real.exp (- |q.2| ^ p))) *
          Real.exp (t 0 * q.1 ^ 2 + t 1 * q.2 ^ 2 + t 2 * q.1 * q.2 +
            t 3 * |q.1| ^ p + t 4 * |q.2| ^ p)
        = ((2 * Real.Gamma (1 + 1 / p))⁻¹ * (2 * Real.Gamma (1 + 1 / p))⁻¹) *
            (Real.exp (- |q.1| ^ p) * Real.exp (- |q.2| ^ p) *
              Real.exp (t 0 * q.1 ^ 2 + t 1 * q.2 ^ 2 + t 2 * q.1 * q.2 +
                t 3 * |q.1| ^ p + t 4 * |q.2| ^ p)) := by ring
      _ = (4 * Real.Gamma (1 + 1 / p) ^ 2)⁻¹ *
            Real.exp (t 0 * q.1 ^ 2 + t 1 * q.2 ^ 2 + t 2 * q.1 * q.2 +
              (t 3 - 1) * |q.1| ^ p + (t 4 - 1) * |q.2| ^ p) := by rw [hconst, hexp]
  rw [hcongr, integral_const_mul]

end Papers.arxiv_2512_24367
