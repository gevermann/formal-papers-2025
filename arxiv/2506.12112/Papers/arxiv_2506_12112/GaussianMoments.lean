module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong, "A
   Unifying Integral Representation of the Gamma Function and Its Reciprocal", arXiv:2506.12112,
   https://arxiv.org/abs/2506.12112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12112.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Analysis.SpecialFunctions.CotangentIntegral
import PaperLib.Analysis.SpecialFunctions.ExpPolyBound
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Right Half-Plane Identity via Gaussian Absolute Moments

This module establishes the Hansen–Tong integral representation
$\Gamma(z)^{-1} = G_\sigma(z) / \pi$ in the open right half-plane $\mathrm{Re}(z) > 1/2$ (which
corresponds to $\mathrm{Re}(y) > 0$ under $y = 2z - 1$) using complex absolute moments of the
standard normal distribution $X \sim \mathcal{N}(0, 1)$.

## Main declarations

* `Papers.arxiv_2506_12112.integrable_abs_cpow_gaussianReal`: integrability of
  $x \mapsto |x|^{y - 1}$ with respect to `ProbabilityTheory.gaussianReal 0 1` for
  $\mathrm{Re}(y) > 0$.
* `Papers.arxiv_2506_12112.stdGaussian_abs_moment_eq_gamma`: evaluation of
  $\mathbb{E}|X|^{y - 1} = 2^{(y - 1) / 2} \Gamma(y / 2) / \sqrt{\pi}$ for $\mathrm{Re}(y) > 0$.
* `Papers.arxiv_2506_12112.integrable_Gtilde_half_integrand`: global Lebesgue integrability on
  $\mathbb{R}$ of $t \mapsto (\sigma + i t)^{-y} e^{(\sigma + i t)^2 / 2}$ for $\sigma > 0$.
* `Papers.arxiv_2506_12112.stdGaussian_abs_moment_eq_contour`: Fubini-based proof of the
  Gaussian moment contour formula
  $\mathbb{E}|X|^{y - 1} = \frac{\Gamma(y)}{\pi}
  \int_{-\infty}^{\infty} (\sigma + i t)^{-y} e^{(\sigma + i t)^2 / 2}\,\mathrm{d}t$.
* `Papers.arxiv_2506_12112.integral_Gtilde_half_eq`: scaling identity relating the
  $e^{w^2 / 2}$ contour integral to $2^{(1 - y) / 2} \tilde{G}_\sigma(y)$.
* `Papers.arxiv_2506_12112.Gtilde_eq_pi_div_Gamma_of_re_pos`: proof of
  $\tilde{G}_\sigma(y) / \pi = \Gamma((y + 1) / 2)^{-1}$ for $\mathrm{Re}(y) > 0$.
* `Papers.arxiv_2506_12112.inv_Gamma_eq_G_div_pi_of_half_lt_re`: proof of
  $\Gamma(z)^{-1} = G_\sigma(z) / \pi$ for $\mathrm{Re}(z) > 1 / 2$.

## Source correspondence

* `RecipGamma.tex`:
  - Section 2, first part of the proof of `\label{Theorem:NewRecipGammaIntegralExp}` (the region
    $\mathrm{Re}(z) > 1/2$): standard Gaussian absolute moment formula,
    vertical-line contour representation of $\mathbb{E}|X|^{y - 1}$, scaling of the exponent
    $w^2 / 2$ to $w^2$, and application of Legendre's duplication formula.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_12112

open Complex Filter MeasureTheory
open scoped Real Topology

private lemma gaussianPDFReal_std_eq (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 1 x =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
  rw [ProbabilityTheory.gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  congr 2
  ring

private lemma integrableOn_Ioi_gaussian_abs_cpow {y : ℂ} (hy : 0 < y.re) :
    IntegrableOn
      (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 x • ((|x| : ℝ) : ℂ) ^ (y - 1))
      (Set.Ioi 0) := by
  have hdom :
      IntegrableOn
        (fun x : ℝ ↦
          (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ (y.re - 1) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)))
        (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith : -1 < y.re - 1)).const_mul _
  have hcont :
      ContinuousOn
        (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 x • ((|x| : ℝ) : ℂ) ^ (y - 1))
        (Set.Ioi 0) := by
    have hpdf : Continuous (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 x) := by
      simp_rw [gaussianPDFReal_std_eq]
      fun_prop
    have hpow : ContinuousOn (fun x : ℝ ↦ ((|x| : ℝ) : ℂ) ^ (y - 1)) (Set.Ioi 0) :=
      ContinuousOn.cpow_const (Complex.continuous_ofReal.comp continuous_abs).continuousOn
        fun x (hx : 0 < x) ↦ Or.inl (by simpa [abs_of_pos hx] using hx)
    exact hpdf.continuousOn.smul hpow
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [norm_smul, Real.norm_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x),
    gaussianPDFReal_std_eq, abs_of_pos hx, Complex.norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re]
  have hle :
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) * x ^ (y.re - 1) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ (y.re - 1) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    ring_nf
    exact le_rfl
  exact hle

/-- For $\mathrm{Re}(y) > 0$, the complex absolute power $x \mapsto |x|^{y - 1}$ is integrable
with respect to the standard Gaussian measure $\mathcal{N}(0, 1)$. -/
theorem integrable_abs_cpow_gaussianReal {y : ℂ} (hy : 0 < y.re) :
    MeasureTheory.Integrable (fun x : ℝ ↦ ((|x| : ℝ) : ℂ) ^ (y - 1))
      (ProbabilityTheory.gaussianReal 0 1) := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (ProbabilityTheory.measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)]
  simp_rw [ProbabilityTheory.toReal_gaussianPDF]
  have hIoi := integrableOn_Ioi_gaussian_abs_cpow hy
  have hIio :
      IntegrableOn
        (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 x • ((|x| : ℝ) : ℂ) ^ (y - 1))
        (Set.Iio 0) := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi 0 := by
      ext x
      simp
    rw [hpre]
    refine hIoi.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    simp only [Function.comp_apply, gaussianPDFReal_std_eq, neg_sq, abs_neg]
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨hIio, hIoi⟩

private lemma stdGaussian_abs_moment_eq_const_mul_Ioi {y : ℂ} (hy : 0 < y.re) :
    (∫ x : ℝ, ((|x| : ℝ) : ℂ) ^ (y - 1) ∂(ProbabilityTheory.gaussianReal 0 1)) =
      (2 : ℂ) / (Real.sqrt (2 * Real.pi) : ℂ) *
        ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (y - 1) * Complex.exp (-((x : ℂ) ^ 2 / 2)) := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hint :
      Integrable
        (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 x • ((|x| : ℝ) : ℂ) ^ (y - 1)) := by
    have h := integrable_abs_cpow_gaussianReal hy
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (ProbabilityTheory.measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)] at h
    simpa only [ProbabilityTheory.toReal_gaussianPDF] using h
  let f : ℝ → ℂ := fun x ↦ ProbabilityTheory.gaussianPDFReal 0 1 x • ((|x| : ℝ) : ℂ) ^ (y - 1)
  have hsplit := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint
  rw [Set.compl_Ioi] at hsplit
  have hneg : ∫ x in Set.Iic (0 : ℝ), f x = ∫ x in Set.Ioi (0 : ℝ), f x := by
    have hcomp := integral_comp_neg_Ioi (0 : ℝ) f
    rw [neg_zero] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp [f, gaussianPDFReal_std_eq]
  have hdouble :
      ∫ x : ℝ, f x = 2 * ∫ x in Set.Ioi (0 : ℝ), f x := by
    rw [← hsplit, hneg, two_mul]
  rw [show (∫ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 x • ((|x| : ℝ) : ℂ) ^ (y - 1)) =
      ∫ x : ℝ, f x from rfl, hdouble]
  have hIoi :
      ∫ x in Set.Ioi (0 : ℝ), f x =
        (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
          ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (y - 1) * Complex.exp (-((x : ℂ) ^ 2 / 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    simp only [f, Complex.real_smul, gaussianPDFReal_std_eq, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_pow, abs_of_pos hx]
    ring_nf
  rw [hIoi]
  ring

private lemma integral_Ioi_cpow_mul_exp_neg_half_sq {y : ℂ} (hy : 0 < y.re) :
    ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (y - 1) * Complex.exp (-((x : ℂ) ^ 2 / 2)) =
      (2 : ℂ) ^ (y / 2 - 1) * Complex.Gamma (y / 2) := by
  have h := Complex.integral_cpow_mul_exp_neg_rpow_mul_Ioi (α := 2) (s := y) (z := 1 / 2)
    two_pos hy (by norm_num)
  have h_eq :
      ∫ u in Set.Ioi (0 : ℝ),
        (u : ℂ) ^ (y - 1) * Complex.exp (-((u : ℂ) ^ ((2 : ℝ) : ℂ)) * (1 / 2 : ℂ)) =
      ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (y - 1) * Complex.exp (-((x : ℂ) ^ 2 / 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have hpow : (x : ℂ) ^ ((2 : ℝ) : ℂ) = (x : ℂ) ^ 2 := by
      rw [Complex.ofReal_ofNat]
      exact Complex.cpow_natCast (x : ℂ) 2
    rw [hpow]
    congr 2
    ring
  rw [h_eq] at h
  simp only [Complex.ofReal_ofNat] at h
  rw [h]
  have hinv : ((1 / 2 : ℂ)) ^ (-y / 2) = (2 : ℂ) ^ (y / 2) := by
    have hhalf : (1 / 2 : ℂ) = ((2 : ℝ) : ℂ)⁻¹ := by norm_num
    rw [hhalf, Complex.inv_cpow_ofReal_nonneg zero_le_two (-y / 2), Complex.ofReal_ofNat,
      ← Complex.cpow_neg, neg_div, neg_neg]
  have h2pow : ((2 : ℂ)⁻¹) * (2 : ℂ) ^ (y / 2) = (2 : ℂ) ^ (y / 2 - 1) := by
    rw [← Complex.cpow_neg_one (2 : ℂ), ← Complex.cpow_add _ _ (by norm_num)]
    congr 1
    ring
  calc
    (2 : ℂ)⁻¹ * Complex.Gamma (y / 2) * (1 / 2 : ℂ) ^ (-y / 2)
        = ((2 : ℂ)⁻¹ * (2 : ℂ) ^ (y / 2)) * Complex.Gamma (y / 2) := by
          rw [hinv]
          ring
    _ = (2 : ℂ) ^ (y / 2 - 1) * Complex.Gamma (y / 2) := by rw [h2pow]

/-- For $\mathrm{Re}(y) > 0$, the absolute $(y - 1)$-st moment of a standard normal random
variable equals $2^{(y - 1)/2} \Gamma(y / 2) / \sqrt{\pi}$. -/
theorem stdGaussian_abs_moment_eq_gamma {y : ℂ} (hy : 0 < y.re) :
    (∫ x : ℝ, ((|x| : ℝ) : ℂ) ^ (y - 1) ∂(ProbabilityTheory.gaussianReal 0 1)) =
      (2 : ℂ) ^ ((y - 1) / 2) / (Real.sqrt Real.pi : ℂ) * Complex.Gamma (y / 2) := by
  rw [stdGaussian_abs_moment_eq_const_mul_Ioi hy, integral_Ioi_cpow_mul_exp_neg_half_sq hy]
  have hsqrt_mul : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul zero_le_two Real.pi
  have hsqrt2_cpow : (Real.sqrt 2 : ℂ) = (2 : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow zero_le_two]
    norm_num
  have hsqrt2_ne : (2 : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]
    exact Complex.exp_ne_zero _
  have hsqrtpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2_eq : (2 : ℂ) = (2 : ℂ) ^ (1 / 2 : ℂ) * (2 : ℂ) ^ (1 / 2 : ℂ) := by
    rw [← Complex.cpow_add _ _ (by norm_num)]
    norm_num
  have hpref :
      (2 : ℂ) / (Real.sqrt (2 * Real.pi) : ℂ) =
        (2 : ℂ) ^ (1 / 2 : ℂ) / (Real.sqrt Real.pi : ℂ) := by
    rw [hsqrt_mul, Complex.ofReal_mul, hsqrt2_cpow,
      div_eq_div_iff (mul_ne_zero hsqrt2_ne hsqrtpi_ne) hsqrtpi_ne]
    calc
      (2 : ℂ) * (Real.sqrt Real.pi : ℂ)
          = ((2 : ℂ) ^ (1 / 2 : ℂ) * (2 : ℂ) ^ (1 / 2 : ℂ)) * (Real.sqrt Real.pi : ℂ) := by
            rw [← h2_eq]
      _ = (2 : ℂ) ^ (1 / 2 : ℂ) * ((2 : ℂ) ^ (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ)) := by ring
  have hpow : (2 : ℂ) ^ (1 / 2 : ℂ) * (2 : ℂ) ^ (y / 2 - 1) = (2 : ℂ) ^ ((y - 1) / 2) := by
    rw [← Complex.cpow_add _ _ (by norm_num)]
    congr 1
    ring
  calc
    (2 : ℂ) / (Real.sqrt (2 * Real.pi) : ℂ) * ((2 : ℂ) ^ (y / 2 - 1) * Complex.Gamma (y / 2))
        = ((2 : ℂ) ^ (1 / 2 : ℂ) * (2 : ℂ) ^ (y / 2 - 1)) / (Real.sqrt Real.pi : ℂ) *
            Complex.Gamma (y / 2) := by
          rw [hpref]
          ring
    _ = (2 : ℂ) ^ ((y - 1) / 2) / (Real.sqrt Real.pi : ℂ) * Complex.Gamma (y / 2) := by
          rw [hpow]

private lemma add_mul_I_mem_slitPlane_half {σ t : ℝ} (hσ : 0 < σ) :
    (σ : ℂ) + t * Complex.I ∈ Complex.slitPlane :=
  Or.inl (by simp [hσ])

private lemma norm_cpow_le_half {σ L K M : ℝ} (hσ : 0 < σ) (hL : L ≤ 0) (hK : 0 ≤ K)
    {s : ℂ} (hsL : L ≤ s.re) (hsK : s.re ≤ K) (hsM : |s.im| ≤ M) (t : ℝ) :
    ‖((σ : ℂ) + t * Complex.I) ^ s‖ ≤
      ((σ ^ L + max σ 1 ^ K) * Real.exp (Real.pi / 2 * M)) * (1 + |t|) ^ K := by
  let w : ℂ := (σ : ℂ) + t * Complex.I
  have hw_re : w.re = σ := by simp [w]
  have hw_im : w.im = t := by simp [w]
  have hw_re_pos : 0 < w.re := by simpa [hw_re] using hσ
  have hw_ne : w ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hw_re_pos
    exact lt_irrefl 0 hw_re_pos
  rw [show ((σ : ℂ) + t * Complex.I) = w from rfl, Complex.norm_cpow_of_ne_zero hw_ne s,
    div_eq_mul_inv, ← Real.exp_neg]
  have harg : |w.arg| ≤ Real.pi / 2 :=
    (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re_pos)).le
  have hexp_arg : Real.exp (-(w.arg * s.im)) ≤ Real.exp (Real.pi / 2 * M) := by
    refine Real.exp_le_exp.mpr ?_
    calc
      -(w.arg * s.im) ≤ |-(w.arg * s.im)| := le_abs_self _
      _ = |w.arg| * |s.im| := by rw [abs_neg, abs_mul]
      _ ≤ Real.pi / 2 * M := mul_le_mul harg hsM (abs_nonneg _) (by positivity)
  have hw_ge : σ ≤ ‖w‖ := hw_re ▸ Complex.re_le_norm w
  have hw_le_norm : ‖w‖ ≤ max σ 1 * (1 + |t|) := by
    have hsplit : ‖w‖ ≤ ‖(σ : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le (σ : ℂ) ((t : ℂ) * I)
    have h1 : ‖(σ : ℂ)‖ = σ := by rw [Complex.norm_real, Real.norm_of_nonneg hσ.le]
    have h2 : ‖(t : ℂ) * Complex.I‖ = |t| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h3 : σ ≤ max σ 1 := le_max_left σ 1
    have h4 : 1 ≤ max σ 1 := le_max_right σ 1
    nlinarith [abs_nonneg t]
  have hnorm_pow : ‖w‖ ^ s.re ≤ (σ ^ L + max σ 1 ^ K) * (1 + |t|) ^ K := by
    have hone_le_t : 1 ≤ (1 + |t|) ^ K := Real.one_le_rpow (by linarith [abs_nonneg t]) hK
    rcases le_or_gt ‖w‖ 1 with hle1 | hgt1
    · have h1 : ‖w‖ ^ s.re ≤ ‖w‖ ^ L :=
        Real.rpow_le_rpow_of_exponent_ge (lt_of_lt_of_le hσ hw_ge) hle1 hsL
      have h2 : ‖w‖ ^ L ≤ σ ^ L := Real.rpow_le_rpow_of_nonpos hσ hw_ge hL
      have h3 : σ ^ L ≤ σ ^ L * (1 + |t|) ^ K :=
        le_mul_of_one_le_right (Real.rpow_nonneg hσ.le L) hone_le_t
      have h4 : σ ^ L * (1 + |t|) ^ K ≤ (σ ^ L + max σ 1 ^ K) * (1 + |t|) ^ K :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) K))
          (by positivity)
      exact h1.trans (h2.trans (h3.trans h4))
    · have h1 : ‖w‖ ^ s.re ≤ ‖w‖ ^ K := Real.rpow_le_rpow_of_exponent_le hgt1.le hsK
      have h2 : ‖w‖ ^ K ≤ (max σ 1 * (1 + |t|)) ^ K :=
        Real.rpow_le_rpow (norm_nonneg w) hw_le_norm hK
      have h3 : (max σ 1 * (1 + |t|)) ^ K = max σ 1 ^ K * (1 + |t|) ^ K :=
        Real.mul_rpow (by positivity) (by positivity)
      have h4 : max σ 1 ^ K * (1 + |t|) ^ K ≤ (σ ^ L + max σ 1 ^ K) * (1 + |t|) ^ K :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.rpow_nonneg hσ.le L))
          (by positivity)
      exact h1.trans (h2.trans (h3.le.trans h4))
  calc
    ‖w‖ ^ s.re * Real.exp (-(w.arg * s.im))
        ≤ ((σ ^ L + max σ 1 ^ K) * (1 + |t|) ^ K) * Real.exp (Real.pi / 2 * M) :=
          mul_le_mul hnorm_pow hexp_arg (Real.exp_pos _).le (by positivity)
    _ = ((σ ^ L + max σ 1 ^ K) * Real.exp (Real.pi / 2 * M)) * (1 + |t|) ^ K := by ring

private lemma one_add_abs_rpow_mul_exp_neg_quarter_sq_le {K : ℝ} (hK : 0 < K) (t : ℝ) :
    (1 + |t|) ^ K * Real.exp (-(1 / 4 : ℝ) * t ^ 2) ≤
      Real.exp (1 / 4) * (K / ((1 / 4 : ℝ) * Real.exp 1)) ^ (K / 2) := by
  have hsq : -(1 / 4 : ℝ) * t ^ 2 ≤ 1 / 4 + -(1 / 8 : ℝ) * (1 + |t|) ^ 2 := by
    nlinarith [sq_abs t, sq_nonneg (1 - |t|)]
  have hexp :
      Real.exp (-(1 / 4 : ℝ) * t ^ 2) ≤
        Real.exp (1 / 4) * Real.exp (-(1 / 8 : ℝ) * (1 + |t|) ^ (2 : ℝ)) := by
    rw [Real.rpow_two, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hsq
  have hpoly :
      (1 + |t|) ^ K * Real.exp (-(1 / 8 : ℝ) * (1 + |t|) ^ (2 : ℝ)) ≤
        (K / ((1 / 8 : ℝ) * 2 * Real.exp 1)) ^ (K / 2) :=
    Real.rpow_mul_exp_neg_mul_rpow_le (by norm_num) (by norm_num) hK (by positivity)
  have hconst : (K / ((1 / 8 : ℝ) * 2 * Real.exp 1)) ^ (K / 2) =
      (K / ((1 / 4 : ℝ) * Real.exp 1)) ^ (K / 2) := by
    norm_num
  calc
    (1 + |t|) ^ K * Real.exp (-(1 / 4 : ℝ) * t ^ 2)
        ≤ (1 + |t|) ^ K * (Real.exp (1 / 4) * Real.exp (-(1 / 8 : ℝ) * (1 + |t|) ^ (2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = Real.exp (1 / 4) * ((1 + |t|) ^ K * Real.exp (-(1 / 8 : ℝ) * (1 + |t|) ^ (2 : ℝ))) := by
          ring
    _ ≤ Real.exp (1 / 4) * (K / ((1 / 4 : ℝ) * Real.exp 1)) ^ (K / 2) :=
          mul_le_mul_of_nonneg_left (hconst ▸ hpoly) (Real.exp_pos _).le

/-- For every $\sigma > 0$ and $y \in \mathbb{C}$, the integrand
$t \mapsto (\sigma + i t)^{-y} e^{(\sigma + i t)^2 / 2}$ is Lebesgue integrable on
$\mathbb{R}$. -/
theorem integrable_Gtilde_half_integrand {σ : ℝ} (hσ : 0 < σ) (y : ℂ) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦
        ((σ : ℂ) + t * Complex.I) ^ (-y) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2 / 2)) := by
  let L : ℝ := min (-y).re 0
  let K : ℝ := max (-y).re 1
  let C : ℝ := (σ ^ L + max σ 1 ^ K) * Real.exp (Real.pi / 2 * |(-y).im|) * Real.exp (σ ^ 2 / 2)
  let M : ℝ := C * (Real.exp (1 / 4) * (K / ((1 / 4 : ℝ) * Real.exp 1)) ^ (K / 2))
  have hcont :
      Continuous
        (fun t : ℝ ↦
          ((σ : ℂ) + t * Complex.I) ^ (-y) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2 / 2)) := by
    have hw : Continuous (fun t : ℝ ↦ (σ : ℂ) + t * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hpow : Continuous (fun t : ℝ ↦ ((σ : ℂ) + t * Complex.I) ^ (-y)) :=
      hw.cpow continuous_const fun t ↦ add_mul_I_mem_slitPlane_half hσ
    have hexp : Continuous (fun t : ℝ ↦ Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2 / 2)) :=
      ((hw.pow 2).div_const 2).cexp
    exact hpow.mul hexp
  have hdom : Integrable (fun t : ℝ ↦ M * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul M
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  have h1 := norm_cpow_le_half hσ (s := -y) (min_le_right _ _) (by positivity)
    (min_le_left _ _) ((le_max_left _ _).trans (le_refl K)) le_rfl t
  have h2 :
      ‖Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2 / 2)‖ =
        Real.exp (σ ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    congr 1
    have hre : ((((σ : ℂ) + t * Complex.I) ^ 2) / 2).re = (σ ^ 2 - t ^ 2) / 2 := by
      simp [sq, Complex.mul_re]
    rw [hre]
    ring
  have hexp_split :
      Real.exp (-(1 / 2 : ℝ) * t ^ 2) =
        Real.exp (-(1 / 4 : ℝ) * t ^ 2) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpoly := one_add_abs_rpow_mul_exp_neg_quarter_sq_le (by positivity : 0 < K) t
  rw [norm_mul, h2, hexp_split]
  calc
    ‖((σ : ℂ) + t * Complex.I) ^ (-y)‖ *
        (Real.exp (σ ^ 2 / 2) *
          (Real.exp (-(1 / 4 : ℝ) * t ^ 2) * Real.exp (-(1 / 4 : ℝ) * t ^ 2)))
        ≤ (((σ ^ L + max σ 1 ^ K) * Real.exp (Real.pi / 2 * |(-y).im|)) * (1 + |t|) ^ K) *
            (Real.exp (σ ^ 2 / 2) *
              (Real.exp (-(1 / 4 : ℝ) * t ^ 2) * Real.exp (-(1 / 4 : ℝ) * t ^ 2))) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = C * ((1 + |t|) ^ K * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) *
          Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by ring
    _ ≤ M * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hpoly (by positivity)

private lemma integrable_prod_contour_moment {σ : ℝ} (hσ : 0 < σ) {y : ℂ} (hy : 0 < y.re) :
    Integrable
      (Function.uncurry fun t s : ℝ ↦
        (s : ℂ) ^ (y - 1) * Complex.exp (-((s : ℂ) * ((σ : ℂ) + t * Complex.I))) *
          Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2 / 2))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))) := by
  let F : ℝ × ℝ → ℂ :=
    Function.uncurry fun t s : ℝ ↦
      (s : ℂ) ^ (y - 1) * Complex.exp (-((s : ℂ) * ((σ : ℂ) + t * Complex.I))) *
        Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2 / 2)
  have hrest :
      (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) =
        (volume : Measure (ℝ × ℝ)).restrict ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hmeas :
      AEStronglyMeasurable F
        ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))) := by
    rw [hrest]
    refine ContinuousOn.aestronglyMeasurable ?_ (MeasurableSet.univ.prod measurableSet_Ioi)
    have hpow :
        ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 : ℂ) ^ (y - 1))
          ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
      ContinuousOn.cpow_const (Complex.continuous_ofReal.comp continuous_snd).continuousOn
        fun p hp ↦ Or.inl (by simpa using hp.2)
    have hexp1 :
        Continuous (fun p : ℝ × ℝ ↦
          Complex.exp (-((p.2 : ℂ) * ((σ : ℂ) + p.1 * Complex.I)))) := by
      have hw : Continuous (fun p : ℝ × ℝ ↦ (σ : ℂ) + p.1 * Complex.I) :=
        continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
      exact ((Complex.continuous_ofReal.comp continuous_snd).mul hw).neg.cexp
    have hexp2 :
        Continuous (fun p : ℝ × ℝ ↦ Complex.exp (((σ : ℂ) + p.1 * Complex.I) ^ 2 / 2)) := by
      have hw : Continuous (fun p : ℝ × ℝ ↦ (σ : ℂ) + p.1 * Complex.I) :=
        continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
      exact ((hw.pow 2).div_const 2).cexp
    exact (hpow.mul hexp1.continuousOn).mul hexp2.continuousOn
  have ht_int : Integrable (fun t : ℝ ↦ Real.exp (σ ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  have hs_int :
      Integrable (fun s : ℝ ↦ s ^ (y.re - 1) * Real.exp (-σ * s))
        ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := y.re - 1) (b := σ)
      (by linarith) one_pos hσ
    refine h.congr_fun (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_one]
  have hprod_dom := ht_int.mul_prod hs_int
  refine hprod_dom.mono' hmeas ?_
  rw [hrest]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
  rcases hp with ⟨_, hs : 0 < p.2⟩
  dsimp only [F, Function.uncurry]
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs, Complex.sub_re,
    Complex.one_re, Complex.norm_exp, Complex.norm_exp]
  have hre1 : (-((p.2 : ℂ) * ((σ : ℂ) + p.1 * Complex.I))).re = -σ * p.2 := by
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    ring
  have hre2 : ((((σ : ℂ) + p.1 * Complex.I) ^ 2) / 2).re = σ ^ 2 / 2 + -(1 / 2 : ℝ) * p.1 ^ 2 := by
    simp only [sq, Complex.div_ofNat_re, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre1, hre2, Real.exp_add]
  have heq :
      p.2 ^ (y.re - 1) * Real.exp (-σ * p.2) *
          (Real.exp (σ ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2)) =
        Real.exp (σ ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) *
          (p.2 ^ (y.re - 1) * Real.exp (-σ * p.2)) := by
    ring
  exact heq.le

/-- For $\sigma > 0$ and $\mathrm{Re}(y) > 0$, the absolute $(y - 1)$-st moment of a standard
Gaussian satisfies the contour representation
$\mathbb{E}|X|^{y - 1} = \frac{\Gamma(y)}{\pi}
\int_{-\infty}^{\infty} (\sigma + i t)^{-y} e^{(\sigma + i t)^2 / 2}\,\mathrm{d}t$. -/
theorem stdGaussian_abs_moment_eq_contour {σ : ℝ} (hσ : 0 < σ) {y : ℂ} (hy : 0 < y.re) :
    (∫ x : ℝ, ((|x| : ℝ) : ℂ) ^ (y - 1) ∂(ProbabilityTheory.gaussianReal 0 1)) =
      Complex.Gamma y / (Real.pi : ℂ) *
        ∫ t : ℝ,
          ((σ : ℂ) + t * Complex.I) ^ (-y) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2 / 2) := by
  let F : ℝ → ℝ → ℂ := fun t s ↦
    (s : ℂ) ^ (y - 1) * Complex.exp (-((s : ℂ) * ((σ : ℂ) + t * Complex.I))) *
      Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2 / 2)
  have hpoint : ∀ t : ℝ,
      ((σ : ℂ) + t * Complex.I) ^ (-y) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2 / 2) *
        Complex.Gamma y = ∫ s in Set.Ioi (0 : ℝ), F t s := by
    intro t
    have hre : 0 < ((σ : ℂ) + t * Complex.I).re := by simp [hσ]
    have hm := Complex.integral_cpow_mul_exp_neg_rpow_mul_Ioi (α := 1) one_pos hy hre
    have hm_simp :
        ∫ s in Set.Ioi (0 : ℝ),
            (s : ℂ) ^ (y - 1) * Complex.exp (-((s : ℂ) * ((σ : ℂ) + t * Complex.I))) =
          ((σ : ℂ) + t * Complex.I) ^ (-y) * Complex.Gamma y := by
      have hlhs :
          (∫ s in Set.Ioi (0 : ℝ),
            (s : ℂ) ^ (y - 1) *
              Complex.exp (-((s : ℂ) ^ ((1 : ℝ) : ℂ)) * ((σ : ℂ) + t * Complex.I))) =
          ∫ s in Set.Ioi (0 : ℝ),
            (s : ℂ) ^ (y - 1) * Complex.exp (-((s : ℂ) * ((σ : ℂ) + t * Complex.I))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        rw [Complex.ofReal_one, Complex.cpow_one, neg_mul]
      rw [hlhs] at hm
      simpa only [Complex.ofReal_one, inv_one, one_mul, div_one,
        mul_comm (Complex.Gamma y)] using hm
    calc
      ((σ : ℂ) + t * Complex.I) ^ (-y) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2 / 2) *
          Complex.Gamma y
          = (((σ : ℂ) + t * Complex.I) ^ (-y) * Complex.Gamma y) *
              Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2 / 2) := by ring
      _ = (∫ s in Set.Ioi (0 : ℝ),
            (s : ℂ) ^ (y - 1) * Complex.exp (-((s : ℂ) * ((σ : ℂ) + t * Complex.I)))) *
            Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2 / 2) := by rw [hm_simp]
      _ = ∫ s in Set.Ioi (0 : ℝ), F t s := by
          rw [← integral_mul_const]
  have hF_int : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    integrable_prod_contour_moment hσ hy
  have hswap := integral_integral_swap hF_int
  have hinner : ∀ s : ℝ,
      ∫ t : ℝ, F t s =
        (s : ℂ) ^ (y - 1) * Complex.exp (-((s : ℂ) ^ 2 / 2)) * (Real.sqrt (2 * Real.pi) : ℂ) := by
    intro s
    have hcomp_sq : ∀ t : ℝ,
        -((s : ℂ) * ((σ : ℂ) + t * Complex.I)) + ((σ : ℂ) + t * Complex.I) ^ 2 / 2 =
          -(1 / 2 : ℂ) * ((t : ℂ) + ((-(σ - s) : ℝ) : ℂ) * Complex.I) ^ 2 +
            (-((s : ℂ) ^ 2 / 2)) := by
      intro t
      push_cast
      ring_nf
      simp only [Complex.I_sq]
      ring
    have hrew :
        (fun t : ℝ ↦ F t s) = fun t : ℝ ↦
          ((s : ℂ) ^ (y - 1) * Complex.exp (-((s : ℂ) ^ 2 / 2))) *
            Complex.exp (-(1 / 2 : ℂ) * ((t : ℂ) + ((-(σ - s) : ℝ) : ℂ) * Complex.I) ^ 2) := by
      ext t
      dsimp only [F]
      rw [mul_assoc, ← Complex.exp_add, hcomp_sq t, Complex.exp_add]
      ring
    rw [hrew, integral_const_mul]
    have hg := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I (b := (1 / 2 : ℂ))
      (by norm_num) (-(σ - s))
    have hconst : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) := by
      have hdiv : (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hdiv, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      norm_num
    rw [hg, hconst]
  have htotal :
      (∫ t : ℝ,
          ((σ : ℂ) + t * Complex.I) ^ (-y) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2 / 2)) *
        Complex.Gamma y =
      (Real.sqrt (2 * Real.pi) : ℂ) *
        ∫ s in Set.Ioi (0 : ℝ), (s : ℂ) ^ (y - 1) * Complex.exp (-((s : ℂ) ^ 2 / 2)) := by
    rw [← integral_mul_const]
    simp_rw [hpoint, hswap, hinner, integral_mul_const, mul_comm _ (Real.sqrt (2 * Real.pi) : ℂ)]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hratio :
      (Real.sqrt (2 * Real.pi) : ℂ) / (Real.pi : ℂ) = (2 : ℂ) / (Real.sqrt (2 * Real.pi) : ℂ) := by
    rw [div_eq_div_iff hpi_ne hsqrt_ne, ← Complex.ofReal_mul, ← sq,
      Real.sq_sqrt (by positivity)]
    push_cast
    ring
  calc
    (∫ x : ℝ, ((|x| : ℝ) : ℂ) ^ (y - 1) ∂(ProbabilityTheory.gaussianReal 0 1))
        = (2 : ℂ) / (Real.sqrt (2 * Real.pi) : ℂ) *
            ∫ s in Set.Ioi (0 : ℝ), (s : ℂ) ^ (y - 1) * Complex.exp (-((s : ℂ) ^ 2 / 2)) :=
          stdGaussian_abs_moment_eq_const_mul_Ioi hy
    _ = ((Real.sqrt (2 * Real.pi) : ℂ) / (Real.pi : ℂ)) *
          ∫ s in Set.Ioi (0 : ℝ), (s : ℂ) ^ (y - 1) * Complex.exp (-((s : ℂ) ^ 2 / 2)) := by
          rw [hratio]
    _ = ((Real.sqrt (2 * Real.pi) : ℂ) *
          ∫ s in Set.Ioi (0 : ℝ), (s : ℂ) ^ (y - 1) * Complex.exp (-((s : ℂ) ^ 2 / 2))) /
            (Real.pi : ℂ) := by ring
    _ = ((∫ t : ℝ,
            ((σ : ℂ) + t * Complex.I) ^ (-y) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2 / 2)) *
          Complex.Gamma y) / (Real.pi : ℂ) := by rw [htotal]
    _ = Complex.Gamma y / (Real.pi : ℂ) *
          ∫ t : ℝ,
            ((σ : ℂ) + t * Complex.I) ^ (-y) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2 / 2) := by
          ring

private lemma ofReal_pos_mul_cpow {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) (s : ℂ) :
    ((r : ℂ) * w) ^ s = (r : ℂ) ^ s * w ^ s := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hrC hw), Complex.log_ofReal_mul hr hw,
    Complex.ofReal_log hr.le, add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero hrC,
    ← Complex.cpow_def_of_ne_zero hw]

/-- Scaling the variable $t = \sqrt{2}\,u$ relates the half-variance contour integral to
$\tilde{G}_\sigma(y)$ by the factor $2^{(1 - y) / 2}$. -/
theorem integral_Gtilde_half_eq {σ : ℝ} (hσ : 0 < σ) (y : ℂ) :
    (∫ t : ℝ,
      ((σ : ℂ) + t * Complex.I) ^ (-y) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2 / 2)) =
      (2 : ℂ) ^ ((1 - y) / 2) * Gtilde σ y := by
  let g : ℝ → ℂ := fun t ↦
    ((σ : ℂ) + t * Complex.I) ^ (-y) * Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2 / 2)
  have hcomp := Measure.integral_comp_mul_left g (Real.sqrt 2)
  have hrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrt_pos.ne'
  rw [abs_of_pos (inv_pos.mpr hrt_pos), Complex.real_smul, Complex.ofReal_inv] at hcomp
  have hscaled :
      ∫ t : ℝ, g t = (Real.sqrt 2 : ℂ) * ∫ u : ℝ, g (Real.sqrt 2 * u) := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hrt_ne, one_mul]
  let σ' : ℝ := σ / Real.sqrt 2
  have hσ' : 0 < σ' := div_pos hσ hrt_pos
  have hint_eq : ∀ u : ℝ,
      g (Real.sqrt 2 * u) =
        (Real.sqrt 2 : ℂ) ^ (-y) *
          (((σ' : ℂ) + u * Complex.I) ^ (-y) * Complex.exp (((σ' : ℂ) + u * Complex.I) ^ 2)) := by
    intro u
    dsimp only [g]
    have hw_eq :
        (σ : ℂ) + ((Real.sqrt 2 * u : ℝ) : ℂ) * Complex.I =
          (Real.sqrt 2 : ℂ) * ((σ' : ℂ) + u * Complex.I) := by
      simp only [σ', Complex.ofReal_mul, Complex.ofReal_div]
      rw [mul_add, mul_div_cancel₀ _ hrt_ne, mul_assoc]
    have hw_ne : (σ' : ℂ) + u * Complex.I ≠ 0 := by
      intro h
      have hre := congr_arg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, Complex.zero_re] at hre
      linarith
    have hexp_eq :
        ((σ : ℂ) + ((Real.sqrt 2 * u : ℝ) : ℂ) * Complex.I) ^ 2 / 2 =
          ((σ' : ℂ) + u * Complex.I) ^ 2 := by
      rw [hw_eq, mul_pow]
      have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
      rw [hsq, mul_div_cancel_left₀ _ (by norm_num)]
    rw [hexp_eq, hw_eq, ofReal_pos_mul_cpow hrt_pos hw_ne (-y)]
    ring
  have hGtilde_eq :
      ∫ u : ℝ, g (Real.sqrt 2 * u) = (Real.sqrt 2 : ℂ) ^ (-y) * Gtilde σ' y := by
    simp_rw [hint_eq, integral_const_mul, Gtilde_def]
  rw [show (∫ t : ℝ, ((σ : ℂ) + t * Complex.I) ^ (-y) *
      Complex.exp (((σ : ℂ) + t * Complex.I) ^ 2 / 2)) = ∫ t : ℝ, g t from rfl,
    hscaled, hGtilde_eq, Gtilde_sigma_indep hσ' hσ y]
  have hrt_cpow : (Real.sqrt 2 : ℂ) = (2 : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow zero_le_two]
    norm_num
  have hrt_pow_neg : (Real.sqrt 2 : ℂ) ^ (-y) = (2 : ℂ) ^ (-y / 2) := by
    rw [Complex.cpow_def_of_ne_zero hrt_ne, Complex.cpow_def_of_ne_zero (by norm_num)]
    congr 1
    have hlog : Complex.log (Real.sqrt 2 : ℂ) = (1 / 2 : ℂ) * Complex.log 2 := by
      rw [← Complex.ofReal_log hrt_pos.le, Real.log_sqrt zero_le_two, Complex.ofReal_div,
        Complex.ofReal_ofNat, Complex.ofReal_log zero_le_two, Complex.ofReal_ofNat]
      ring
    rw [hlog]
    ring
  rw [hrt_pow_neg, hrt_cpow, ← mul_assoc, ← Complex.cpow_add _ _ (by norm_num)]
  congr 2
  ring

/-- For $\sigma > 0$ and $\mathrm{Re}(y) > 0$, $\tilde{G}_\sigma(y) / \pi = \Gamma((y + 1)/2)^{-1}$.
-/
theorem Gtilde_eq_pi_div_Gamma_of_re_pos {σ : ℝ} (hσ : 0 < σ) {y : ℂ} (hy : 0 < y.re) :
    Gtilde σ y / (Real.pi : ℂ) = (Complex.Gamma ((y + 1) / 2))⁻¹ := by
  have h1 := stdGaussian_abs_moment_eq_gamma hy
  have h2 := stdGaussian_abs_moment_eq_contour hσ hy
  rw [integral_Gtilde_half_eq hσ y] at h2
  have heq :
      (2 : ℂ) ^ ((y - 1) / 2) / (Real.sqrt Real.pi : ℂ) * Complex.Gamma (y / 2) =
        Complex.Gamma y / (Real.pi : ℂ) * ((2 : ℂ) ^ ((1 - y) / 2) * Gtilde σ y) :=
    h1.symm.trans h2
  have hdup := Complex.Gamma_mul_Gamma_add_half (y / 2)
  have hdup' :
      Complex.Gamma (y / 2) * Complex.Gamma ((y + 1) / 2) =
        Complex.Gamma y * (2 : ℂ) ^ (1 - y) * (Real.sqrt Real.pi : ℂ) := by
    have ha : y / 2 + 1 / 2 = (y + 1) / 2 := by ring
    have hb : 2 * (y / 2) = y := by ring
    have hc : 1 - 2 * (y / 2) = 1 - y := by ring
    simpa only [ha, hb, hc] using hdup
  have hGy_ne : Complex.Gamma y ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hy
  have hsqrtpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2ne : ∀ w : ℂ, (2 : ℂ) ^ w ≠ 0 := fun w ↦ by
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]
    exact Complex.exp_ne_zero _
  have hpow_comb :
      (2 : ℂ) ^ ((y - 1) / 2) * ((2 : ℂ) ^ ((1 - y) / 2))⁻¹ * (2 : ℂ) ^ (1 - y) = 1 := by
    rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ (by norm_num),
      ← Complex.cpow_add _ _ (by norm_num)]
    have hexp : (y - 1) / 2 + -((1 - y) / 2) + (1 - y) = 0 := by ring
    rw [hexp, Complex.cpow_zero]
  have hstep : Complex.Gamma y * (Gtilde σ y / (Real.pi : ℂ)) * Complex.Gamma ((y + 1) / 2) =
      Complex.Gamma y := by
    calc
      Complex.Gamma y * (Gtilde σ y / (Real.pi : ℂ)) * Complex.Gamma ((y + 1) / 2)
          = (Complex.Gamma y / (Real.pi : ℂ) * ((2 : ℂ) ^ ((1 - y) / 2) * Gtilde σ y)) *
              ((2 : ℂ) ^ ((1 - y) / 2))⁻¹ * Complex.Gamma ((y + 1) / 2) := by
            rw [mul_assoc (Complex.Gamma y / (Real.pi : ℂ)),
              mul_assoc _ _ (((2 : ℂ) ^ ((1 - y) / 2))⁻¹),
              mul_comm (Gtilde σ y) (((2 : ℂ) ^ ((1 - y) / 2))⁻¹),
              ← mul_assoc ((2 : ℂ) ^ ((1 - y) / 2)), mul_inv_cancel₀ (h2ne _), one_mul]
            ring
      _ = ((2 : ℂ) ^ ((y - 1) / 2) / (Real.sqrt Real.pi : ℂ) * Complex.Gamma (y / 2)) *
            ((2 : ℂ) ^ ((1 - y) / 2))⁻¹ * Complex.Gamma ((y + 1) / 2) := by rw [← heq]
      _ = ((2 : ℂ) ^ ((y - 1) / 2) * ((2 : ℂ) ^ ((1 - y) / 2))⁻¹) / (Real.sqrt Real.pi : ℂ) *
            (Complex.Gamma (y / 2) * Complex.Gamma ((y + 1) / 2)) := by ring
      _ = ((2 : ℂ) ^ ((y - 1) / 2) * ((2 : ℂ) ^ ((1 - y) / 2))⁻¹) / (Real.sqrt Real.pi : ℂ) *
            (Complex.Gamma y * (2 : ℂ) ^ (1 - y) * (Real.sqrt Real.pi : ℂ)) := by rw [hdup']
      _ = Complex.Gamma y *
            ((2 : ℂ) ^ ((y - 1) / 2) * ((2 : ℂ) ^ ((1 - y) / 2))⁻¹ * (2 : ℂ) ^ (1 - y)) *
            ((Real.sqrt Real.pi : ℂ) / (Real.sqrt Real.pi : ℂ)) := by ring
      _ = Complex.Gamma y := by rw [hpow_comb, div_self hsqrtpi_ne, mul_one, mul_one]
  have hmul_one : (Gtilde σ y / (Real.pi : ℂ)) * Complex.Gamma ((y + 1) / 2) = 1 := by
    apply mul_left_cancel₀ hGy_ne
    rw [mul_one, ← mul_assoc]
    exact hstep
  exact eq_inv_of_mul_eq_one_left hmul_one

/-- For $\sigma > 0$ and $\mathrm{Re}(z) > 1 / 2$, the reciprocal gamma function satisfies
$\Gamma(z)^{-1} = G_\sigma(z) / \pi$. -/
theorem inv_Gamma_eq_G_div_pi_of_half_lt_re {σ : ℝ} (hσ : 0 < σ) {z : ℂ}
    (hz : (1 / 2 : ℝ) < z.re) :
    (Complex.Gamma z)⁻¹ = G σ z / (Real.pi : ℂ) := by
  have hy : 0 < (2 * z - 1).re := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, Complex.one_re]
    linarith
  have h := Gtilde_eq_pi_div_Gamma_of_re_pos hσ hy
  have hz_eq : (2 * z - 1 + 1) / 2 = z := by ring
  rw [hz_eq, ← G_eq_Gtilde] at h
  exact h.symm

end Papers.arxiv_2506_12112
