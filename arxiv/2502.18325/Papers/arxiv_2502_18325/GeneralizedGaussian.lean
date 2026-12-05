module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leszek Szczecinski, Jacob Benesty, Eduardo
   Vinicius Kuhn, "A Unified Bayesian Perspective for Conventional and Robust Adaptive Filters",
   arXiv:2502.18325 (v1), https://arxiv.org/abs/2502.18325v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18325.Defs
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Generalized Gaussian Noise, Quadratic Minorization, and Robust Adaptive Filters

Formalizes Section 3, Appendix A, and the evaluation identities of Section 4 of
Szczecinski, Benesty, and Kuhn (`arXiv:2502.18325v1`) under standard Lean axioms.

## Main results

- `ggdPDFReal_pos`, `ggdPDFReal_even`, `ggdPDFReal_integrable`, `integral_ggdPDFReal_eq_one`,
  `integral_sq_mul_ggdPDFReal`: positivity, symmetry, unit normalization, and variance
  $v_\eta = (c / \kappa(\beta))^2$ of the generalized Gaussian noise density.
- `ggdScaleRatio_one`, `ggdPDFReal_one`, `ggdRegParam_one`, `ggdScaleRatio_two`,
  `ggdVariance_two`, `ggdPDFReal_two`, `ggdCurvature_two`: Laplace ($\beta = 1$) and Gaussian
  ($\beta = 2$) specializations (`\eqref{tau.beta=1}`, `\eqref{h_t.Gaussian}`).
- `ggdMinorizerConst`, `quadMinorizer_ggd_self`, `quadMinorizer_ggd_neg_self`,
  `hasDerivAt_quadMinorizer_eq_ggdLogLik`, `appendixA_tangent_sandwich`,
  `quadMinorizer_le_ggdLogLik`, `quadMinorizer_lt_ggdLogLik`: Appendix A quadratic minorization
  theorem (`\label{App:Minorization}`, `\eqref{u(x).p(x)}`).
- `sgWeightUpdate_ggd`, `fkfWeightUpdate_ggd`, `skfWeightUpdate_ggd`, `skfVarUpdate_ggd`,
  `gainMultiplier_ggd`, and their $\beta = 1$ sign-error Laplace specializations, plus
  `laplace_sign_error_factor_counterexample` (`\label{Sec:Algorithms.General_case}`,
  `\eqref{SG.Gen.Gaussian}`–`\eqref{a.t.KF.beta=1}`).
- `noiseVar_of_outputSNRdB`, `misalignment_nonneg`, `misalignment_eq_zero_iff`,
  `regParam_div_asymptoticCoordVar`: output SNR inversion, misalignment bounds, and asymptotic
  regularization scaling (`\eqref{SNR.definition}`, `\eqref{Misalignement.def}`, Footnote 2).

## Source correspondence

- `\label{Sec:Generalized.Gaussian}` (`main.tex`,
  `arXiv:2502.18325v1`): generalized Gaussian PDF, variance, and robust/sign-error filter
  specializations (`\eqref{ell.Gen.Gaussian}`–`\eqref{a.t.KF.beta=1}`).
- `\label{App:Minorization}`: global quadratic minorization of $-\lvert e / c\rvert^\beta$ for
  $\beta \in (0, 2]$ (`\eqref{u(x).p(x)}`).
- `\label{Sec:Numerical.examples}`: output SNR, normalized misalignment, and asymptotic
  per-coordinate variance (`\eqref{SNR.definition}`, `\eqref{Misalignement.def}`).

## Formalization Notes

- `\eqref{signed.LMS}` and `\eqref{tau.beta=1}` (`main.tex`,
  `arXiv:2502.18325v1`): factor-of-2 inversion of $\kappa(1) = 1 / \sqrt{2}$ in the Laplace
  ($\beta = 1$) step size $\mu = \sqrt{2}\overline{v}/\sigma_\eta$ and regularization parameter
  $\tau = \sigma_\eta / \sqrt{2}$; see `laplace_sign_error_factor_counterexample` and
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_18325

open Real Set MeasureTheory

section GeneralizedGaussianDistribution

private lemma integrable_of_even_Ioi {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (hIoi : IntegrableOn f (Ioi 0)) : Integrable f := by
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hIoi⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def, heven, neg_preimage, neg_Iio, neg_zero] using hIoi

private lemma integral_of_even_Ioi {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (hIoi : IntegrableOn f (Ioi 0)) :
    ∫ x : ℝ, f x = 2 * ∫ x in Ioi (0 : ℝ), f x := by
  have hint : Integrable f := integrable_of_even_Ioi heven hIoi
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hint, compl_Ioi,
    ← neg_zero (G := ℝ), ← integral_comp_neg_Ioi (0 : ℝ) f]
  simp_rw [heven]
  ring

/-- Positivity of the generalized Gaussian PDF $f_{\eta_t}(e) > 0$ for $\beta > 0$ and $c > 0$. -/
theorem ggdPDFReal_pos {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (e : ℝ) :
    0 < ggdPDFReal β c e := by
  rw [ggdPDFReal_def]
  have hΓ : 0 < Real.Gamma (1 / β) := Real.Gamma_pos_of_pos (div_pos one_pos hβ)
  positivity

/-- Even symmetry $f_{\eta_t}(-e) = f_{\eta_t}(e)$ of the generalized Gaussian PDF. -/
theorem ggdPDFReal_even (β c e : ℝ) : ggdPDFReal β c (-e) = ggdPDFReal β c e := by
  simp [ggdPDFReal_def, abs_neg]

private lemma integrableOn_ggdPDFReal_Ioi {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    IntegrableOn (ggdPDFReal β c) (Ioi 0) := by
  have hbase := integrableOn_rpow_mul_exp_neg_mul_rpow (p := β) (s := 0) (b := 1 / c ^ β)
    (by norm_num) hβ (by positivity)
  refine IntegrableOn.congr_fun (hbase.const_mul (β / (2 * c * Real.Gamma (1 / β))))
    (fun x hx ↦ ?_) measurableSet_Ioi
  have hx0 : 0 < x := mem_Ioi.mp hx
  rw [ggdPDFReal_def, rpow_zero, one_mul, abs_of_pos hx0, div_rpow hx0.le hc.le, one_div,
    div_eq_inv_mul, neg_mul]
  ring

/-- Lebesgue integrability of the generalized Gaussian PDF on $\mathbb{R}$. -/
theorem ggdPDFReal_integrable {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    Integrable (ggdPDFReal β c) :=
  integrable_of_even_Ioi (ggdPDFReal_even β c) (integrableOn_ggdPDFReal_Ioi hβ hc)

/-- Unit normalization $\int_{-\infty}^{\infty} f_{\eta_t}(e)\,de = 1$ of the generalized Gaussian
density for $\beta > 0$ and $c > 0$. -/
theorem integral_ggdPDFReal_eq_one {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    ∫ e : ℝ, ggdPDFReal β c e = 1 := by
  rw [integral_of_even_Ioi (ggdPDFReal_even β c) (integrableOn_ggdPDFReal_Ioi hβ hc)]
  have hcongr : ∫ e in Ioi (0 : ℝ), ggdPDFReal β c e =
      (β / (2 * c * Real.Gamma (1 / β))) *
        ∫ e in Ioi (0 : ℝ), e ^ (0 : ℝ) * Real.exp (-(1 / c ^ β) * e ^ β) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun e he ↦ ?_
    have he0 : 0 < e := mem_Ioi.mp he
    rw [ggdPDFReal_def, rpow_zero, one_mul, abs_of_pos he0, div_rpow he0.le hc.le, one_div,
      div_eq_inv_mul, neg_mul]
    ring
  rw [hcongr, integral_rpow_mul_exp_neg_mul_rpow hβ (by norm_num : (-1 : ℝ) < 0)
    (by positivity : 0 < 1 / c ^ β)]
  have hpow : (1 / c ^ β) ^ (-(0 + 1) / β) = c := by
    rw [one_div, ← rpow_neg hc.le, ← rpow_mul hc.le]
    have hexp : -β * (-(0 + 1) / β) = 1 := by
      field_simp [hβ.ne']
      ring
    rw [hexp, rpow_one]
  have hΓ : Real.Gamma (1 / β) ≠ 0 := (Real.Gamma_pos_of_pos (div_pos one_pos hβ)).ne'
  rw [hpow, zero_add]
  field_simp [hβ.ne', hc.ne', hΓ]

private lemma integrableOn_sq_mul_ggdPDFReal_Ioi {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    IntegrableOn (fun e ↦ e ^ 2 * ggdPDFReal β c e) (Ioi 0) := by
  have hbase := integrableOn_rpow_mul_exp_neg_mul_rpow (p := β) (s := 2) (b := 1 / c ^ β)
    (by norm_num) hβ (by positivity)
  refine IntegrableOn.congr_fun (hbase.const_mul (β / (2 * c * Real.Gamma (1 / β))))
    (fun x hx ↦ ?_) measurableSet_Ioi
  have hx0 : 0 < x := mem_Ioi.mp hx
  rw [ggdPDFReal_def, rpow_two, abs_of_pos hx0, div_rpow hx0.le hc.le, one_div,
    div_eq_inv_mul, neg_mul]
  ring

/-- Second moment (variance) $\mathbb{E}[\eta_t^2] = (c / \kappa(\beta))^2$ of a zero-mean
generalized Gaussian random variable. -/
theorem integral_sq_mul_ggdPDFReal {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    ∫ e : ℝ, e ^ 2 * ggdPDFReal β c e = (c / ggdScaleRatio β) ^ 2 := by
  have heven : ∀ e : ℝ, (-e) ^ 2 * ggdPDFReal β c (-e) = e ^ 2 * ggdPDFReal β c e := fun e ↦ by
    rw [neg_sq, ggdPDFReal_even]
  rw [integral_of_even_Ioi heven (integrableOn_sq_mul_ggdPDFReal_Ioi hβ hc)]
  have hcongr : ∫ e in Ioi (0 : ℝ), e ^ 2 * ggdPDFReal β c e =
      (β / (2 * c * Real.Gamma (1 / β))) *
        ∫ e in Ioi (0 : ℝ), e ^ (2 : ℝ) * Real.exp (-(1 / c ^ β) * e ^ β) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun e he ↦ ?_
    have he0 : 0 < e := mem_Ioi.mp he
    rw [ggdPDFReal_def, rpow_two, abs_of_pos he0, div_rpow he0.le hc.le, one_div,
      div_eq_inv_mul, neg_mul]
    ring
  rw [hcongr, integral_rpow_mul_exp_neg_mul_rpow hβ (by norm_num : (-1 : ℝ) < 2)
    (by positivity : 0 < 1 / c ^ β)]
  have hpow : (1 / c ^ β) ^ (-(2 + 1) / β) = c ^ 3 := by
    rw [one_div, ← rpow_neg hc.le, ← rpow_mul hc.le]
    have hexp : -β * (-(2 + 1) / β) = 3 := by
      field_simp [hβ.ne']
      ring
    rw [hexp, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have hΓ1 : 0 < Real.Gamma (1 / β) := Real.Gamma_pos_of_pos (div_pos one_pos hβ)
  have hΓ3 : 0 < Real.Gamma (3 / β) := Real.Gamma_pos_of_pos (div_pos (by norm_num) hβ)
  rw [hpow, show (2 + 1 : ℝ) = 3 by norm_num, ggdScaleRatio_def, div_pow,
    Real.sq_sqrt (div_nonneg hΓ1.le hΓ3.le)]
  field_simp [hβ.ne', hc.ne', hΓ1.ne', hΓ3.ne']

/-- Laplace scale ratio $\kappa(1) = 1 / \sqrt{2}$. -/
theorem ggdScaleRatio_one : ggdScaleRatio 1 = 1 / Real.sqrt 2 := by
  have hΓ3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]
    norm_num
  rw [ggdScaleRatio_def, div_one, div_one, Real.Gamma_one, hΓ3, Real.sqrt_div zero_le_one,
    Real.sqrt_one]

/-- Laplace ($\beta = 1$) PDF specialization $f_{\eta_t}(e) = \frac{1}{2c} \exp(-|e|/c)$. -/
theorem ggdPDFReal_one (c e : ℝ) :
    ggdPDFReal 1 c e = (1 / (2 * c)) * Real.exp (-|e| / c) := by
  rw [ggdPDFReal_def, div_one, Real.Gamma_one, mul_one, rpow_one, neg_div]

/-- Laplace ($\beta = 1$) regularization parameter $\tau = \sigma_\eta / \sqrt{2}$. -/
theorem ggdRegParam_one (σ_η : ℝ) :
    ggdRegParam σ_η 1 = σ_η / Real.sqrt 2 := by
  rw [ggdRegParam_def, ggdScaleRatio_one, rpow_one, div_one, mul_one_div]

/-- Gaussian scale ratio $\kappa(2) = \sqrt{2}$. -/
theorem ggdScaleRatio_two : ggdScaleRatio 2 = Real.sqrt 2 := by
  have hΓ32 : Real.Gamma (3 / 2) = (1 / 2) * Real.Gamma (1 / 2) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hΓ12 : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [ggdScaleRatio_def, hΓ32]
  have hratio : Real.Gamma (1 / 2) / ((1 / 2) * Real.Gamma (1 / 2)) = 2 := by
    field_simp [hΓ12]
  rw [hratio]

/-- Gaussian ($\beta = 2$) noise variance $v_\eta = (c / \kappa(2))^2 = c^2 / 2$. -/
theorem ggdVariance_two (c : ℝ) :
    (c / ggdScaleRatio 2) ^ 2 = c ^ 2 / 2 := by
  rw [ggdScaleRatio_two, div_pow, Real.sq_sqrt (by norm_num)]

/-- Gaussian ($\beta = 2$) PDF specialization
$f_{\eta_t}(e) = \frac{1}{c \sqrt{\pi}} \exp(-e^2 / c^2)$. -/
theorem ggdPDFReal_two (c e : ℝ) :
    ggdPDFReal 2 c e = (1 / (c * Real.sqrt Real.pi)) * Real.exp (-e ^ 2 / c ^ 2) := by
  rw [ggdPDFReal_def, Real.Gamma_one_half_eq, rpow_two, div_pow, sq_abs, neg_div]
  ring

/-- Gaussian ($\beta = 2$) minorization curvature $h(e_t) = 2 / c^2$ (`\eqref{h_t.Gaussian}`). -/
theorem ggdCurvature_two (c e_t : ℝ) :
    ggdCurvature 2 c e_t = 2 / c ^ 2 := by
  rw [ggdCurvature_def, rpow_two, sub_self, rpow_zero, mul_one]

end GeneralizedGaussianDistribution

section QuadraticMinorization

/-- Constant offset $C_q = (|e_t| / c)^\beta (\frac{1}{2}\beta - 1)$ of the quadratic minorizer
in Appendix A. -/
@[expose] def ggdMinorizerConst (β c e_t : ℝ) : ℝ :=
  (|e_t| / c) ^ β * ((1 / 2) * β - 1)

/-- Definitional unfolding of `ggdMinorizerConst`. -/
lemma ggdMinorizerConst_def (β c e_t : ℝ) :
    ggdMinorizerConst β c e_t = (|e_t| / c) ^ β * ((1 / 2) * β - 1) := rfl

/-- Tangency $q(e_t) = \ell(e_t)$ of the quadratic minorizer at $e = e_t$. -/
theorem quadMinorizer_ggd_self {β c e_t : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    quadMinorizer (ggdCurvature β c e_t) (ggdMinorizerConst β c e_t) e_t =
      ggdLogLik β c e_t := by
  rw [quadMinorizer_def, ggdCurvature_def, ggdMinorizerConst_def, ggdLogLik_def]
  rcases eq_or_ne e_t 0 with rfl | he_t
  · simp [hβ.ne']
  · have habs : 0 < |e_t| := abs_pos.mpr he_t
    have hrpow : |e_t| ^ (β - 2) * e_t ^ 2 = |e_t| ^ β := by
      rw [← sq_abs, ← rpow_two, ← rpow_add habs, sub_add_cancel]
    calc
      -(1 / 2) * ((β / c ^ β) * |e_t| ^ (β - 2)) * e_t ^ 2 +
          (|e_t| / c) ^ β * ((1 / 2) * β - 1)
        = -(1 / 2) * (β / c ^ β) * (|e_t| ^ (β - 2) * e_t ^ 2) +
            (|e_t| ^ β / c ^ β) * ((1 / 2) * β - 1) := by
          rw [div_rpow (abs_nonneg e_t) hc.le]
          ring
      _ = -(|e_t| / c) ^ β := by
          rw [hrpow, div_rpow (abs_nonneg e_t) hc.le]
          ring

/-- Tangency $q(-e_t) = \ell(-e_t)$ at the reflected point $e = -e_t$ by even symmetry. -/
theorem quadMinorizer_ggd_neg_self {β c e_t : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    quadMinorizer (ggdCurvature β c e_t) (ggdMinorizerConst β c e_t) (-e_t) =
      ggdLogLik β c (-e_t) := by
  have hq : quadMinorizer (ggdCurvature β c e_t) (ggdMinorizerConst β c e_t) (-e_t) =
      quadMinorizer (ggdCurvature β c e_t) (ggdMinorizerConst β c e_t) e_t := by
    simp [quadMinorizer_def]
  have hl : ggdLogLik β c (-e_t) = ggdLogLik β c e_t := by
    simp [ggdLogLik_def, abs_neg]
  rw [hq, hl, quadMinorizer_ggd_self hβ hc]

/-- First-order tangency $q'(e_t) = \ell'(e_t) = -h(e_t) e_t$ at every $e_t \ne 0$. -/
theorem hasDerivAt_quadMinorizer_eq_ggdLogLik {β c e_t : ℝ} (hc : 0 < c) (he_t : e_t ≠ 0) :
    HasDerivAt (quadMinorizer (ggdCurvature β c e_t) (ggdMinorizerConst β c e_t))
      (-(ggdCurvature β c e_t * e_t)) e_t ∧
    HasDerivAt (ggdLogLik β c) (-(ggdCurvature β c e_t * e_t)) e_t := by
  refine ⟨?_, ?_⟩
  · have h1 := ((hasDerivAt_pow 2 e_t).const_mul (-(1 / 2) * ggdCurvature β c e_t)).add_const
      (ggdMinorizerConst β c e_t)
    refine h1.congr_deriv ?_
    ring
  · rcases lt_or_gt_of_ne he_t with hneg | hpos
    · have habs : 0 < -e_t := neg_pos.mpr hneg
      have hsub : HasDerivAt (fun e : ℝ ↦ -e / c) (-1 / c) e_t := by
        simpa [neg_div] using ((hasDerivAt_id e_t).neg.div_const c)
      have hrpow : HasDerivAt (fun e : ℝ ↦ -((-e / c) ^ β))
          (-((-1 / c) * β * (-e_t / c) ^ (β - 1))) e_t :=
        (hsub.rpow_const (p := β) (Or.inl (div_pos habs hc).ne')).neg
      have hcongr : (fun e : ℝ ↦ -((-e / c) ^ β)) =ᶠ[nhds e_t] ggdLogLik β c := by
        filter_upwards [eventually_lt_nhds hneg] with e he
        simp [ggdLogLik_def, abs_of_neg he]
      refine (hrpow.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
      have hpow_e : (-e_t) ^ (β - 1) = (-e_t) ^ (β - 2) * (-e_t) := by
        rw [show β - 1 = (β - 2) + 1 by ring, rpow_add habs, rpow_one]
      have hpow_c : c * c ^ (β - 1) = c ^ β := by
        calc
          c * c ^ (β - 1) = c ^ (1 : ℝ) * c ^ (β - 1) := by rw [rpow_one]
          _ = c ^ (1 + (β - 1)) := (rpow_add hc _ _).symm
          _ = c ^ β := by ring_nf
      rw [ggdCurvature_def, abs_of_neg hneg, div_rpow habs.le hc.le, hpow_e]
      calc
        -((-1 / c) * β * ((-e_t) ^ (β - 2) * -e_t / c ^ (β - 1)))
          = -(β / (c * c ^ (β - 1)) * (-e_t) ^ (β - 2) * e_t) := by ring
        _ = -(β / c ^ β * (-e_t) ^ (β - 2) * e_t) := by rw [hpow_c]
    · have hsub : HasDerivAt (fun e : ℝ ↦ e / c) (1 / c) e_t := by
        simpa using (hasDerivAt_id e_t).div_const c
      have hrpow : HasDerivAt (fun e : ℝ ↦ -((e / c) ^ β))
          (-((1 / c) * β * (e_t / c) ^ (β - 1))) e_t :=
        (hsub.rpow_const (p := β) (Or.inl (div_pos hpos hc).ne')).neg
      have hcongr : (fun e : ℝ ↦ -((e / c) ^ β)) =ᶠ[nhds e_t] ggdLogLik β c := by
        filter_upwards [eventually_gt_nhds hpos] with e he
        simp [ggdLogLik_def, abs_of_pos he]
      refine (hrpow.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
      have hpow_e : e_t ^ (β - 1) = e_t ^ (β - 2) * e_t := by
        rw [show β - 1 = (β - 2) + 1 by ring, rpow_add hpos, rpow_one]
      have hpow_c : c * c ^ (β - 1) = c ^ β := by
        calc
          c * c ^ (β - 1) = c ^ (1 : ℝ) * c ^ (β - 1) := by rw [rpow_one]
          _ = c ^ (1 + (β - 1)) := (rpow_add hc _ _).symm
          _ = c ^ β := by ring_nf
      rw [ggdCurvature_def, abs_of_pos hpos, div_rpow hpos.le hc.le, hpow_e]
      calc
        -((1 / c) * β * (e_t ^ (β - 2) * e_t / c ^ (β - 1)))
          = -(β / (c * c ^ (β - 1)) * e_t ^ (β - 2) * e_t) := by ring
        _ = -(β / c ^ β * e_t ^ (β - 2) * e_t) := by rw [hpow_c]

private def appendixAGap (β x : ℝ) : ℝ :=
  (1 / 2) * β * x ^ (β - 2) - 1 - x ^ β * ((1 / 2) * β - 1)

private lemma hasDerivAt_appendixAGap {β x : ℝ} (hx : 0 < x) :
    HasDerivAt (appendixAGap β)
      (β * (1 - (1 / 2) * β) * x ^ (β - 3) * (x ^ 2 - 1)) x := by
  have hp1 := (((hasDerivAt_id x).rpow_const (p := β - 2)
    (Or.inl hx.ne')).const_mul ((1 / 2) * β)).sub_const 1
  have hp2 := ((hasDerivAt_id x).rpow_const (p := β)
    (Or.inl hx.ne')).mul_const ((1 / 2) * β - 1)
  refine (hp1.sub hp2).congr_deriv ?_
  simp only [id_eq]
  have h1 : x ^ ((β - 2) - 1) = x ^ (β - 3) := by
    congr 1; ring
  have h2 : x ^ (β - 1) = x ^ (β - 3) * x ^ 2 := by
    rw [show β - 1 = (β - 3) + 2 by ring, rpow_add hx, rpow_two]
  rw [h1, h2]
  ring

private lemma appendixAGap_pos {β x : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2) (hx0 : 0 < x)
    (hx1 : x ≠ 1) : 0 < appendixAGap β x := by
  have h1 : appendixAGap β 1 = 0 := by
    simp [appendixAGap]
  have hc : 0 < β * (1 - (1 / 2) * β) := by nlinarith
  rcases lt_or_gt_of_ne hx1 with hlt | hgt
  · have hanti : StrictAntiOn (appendixAGap β) (Ioc 0 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · exact (hasDerivAt_appendixAGap ht.1).continuousAt.continuousWithinAt
      · rw [interior_Ioc] at ht
        rw [(hasDerivAt_appendixAGap ht.1).deriv]
        have hp : 0 < t ^ (β - 3) := rpow_pos_of_pos ht.1 _
        have hsq : t ^ 2 - 1 < 0 := by nlinarith [ht.1, ht.2]
        nlinarith [mul_pos hc hp]
    rw [← h1]
    exact hanti ⟨hx0, hlt.le⟩ ⟨zero_lt_one, le_rfl⟩ hlt
  · have hmono : StrictMonoOn (appendixAGap β) (Ici 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 1) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
        exact (hasDerivAt_appendixAGap ht0).continuousAt.continuousWithinAt
      · rw [interior_Ici] at ht
        have ht1 : 1 < t := ht
        have ht0 : 0 < t := lt_trans zero_lt_one ht1
        rw [(hasDerivAt_appendixAGap ht0).deriv]
        have hp : 0 < t ^ (β - 3) := rpow_pos_of_pos ht0 _
        have hsq : 0 < t ^ 2 - 1 := by nlinarith [ht1]
        nlinarith [mul_pos hc hp]
    rw [← h1]
    exact hmono le_rfl hgt.le hgt

/-- Appendix A tangent-line sandwich (`\eqref{u(x).p(x)}`): for $1 < \beta < 2$ and $x \ge 1$,
$u(x) = x^\beta (\frac{1}{2}\beta - 1) \le (\frac{1}{2}\beta - 1) +
\beta(\frac{1}{2}\beta - 1)(x - 1) \le \frac{1}{2}\beta x^{\beta - 2} - 1 = p(x)$. -/
theorem appendixA_tangent_sandwich {β x : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) (hx : 1 ≤ x) :
    x ^ β * ((1 / 2) * β - 1) ≤ ((1 / 2) * β - 1) + β * ((1 / 2) * β - 1) * (x - 1) ∧
    ((1 / 2) * β - 1) + β * ((1 / 2) * β - 1) * (x - 1) ≤ (1 / 2) * β * x ^ (β - 2) - 1 := by
  rcases eq_or_lt_of_le hx with rfl | hgt
  · simp
  · have hu_deriv : ∀ t : ℝ, 0 < t →
        HasDerivAt (fun s : ℝ ↦ s ^ β * ((1 / 2) * β - 1))
          (β * ((1 / 2) * β - 1) * t ^ (β - 1)) t := fun t ht ↦ by
      refine (((hasDerivAt_id t).rpow_const (p := β) (Or.inl ht.ne')).mul_const
        ((1 / 2) * β - 1)).congr_deriv ?_
      simp only [id_eq]
      ring
    have hp_deriv : ∀ t : ℝ, 0 < t →
        HasDerivAt (fun s : ℝ ↦ (1 / 2) * β * s ^ (β - 2) - 1)
          (β * ((1 / 2) * β - 1) * t ^ (β - 3)) t := fun t ht ↦ by
      refine ((((hasDerivAt_id t).rpow_const (p := β - 2) (Or.inl ht.ne')).const_mul
        ((1 / 2) * β)).sub_const 1).congr_deriv ?_
      simp only [id_eq]
      rw [show (β - 2) - 1 = β - 3 by ring]
      ring
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope (fun s : ℝ ↦ s ^ β * ((1 / 2) * β - 1)) hgt
      (fun t ht ↦ (hu_deriv t (lt_of_lt_of_le zero_lt_one ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hu_deriv t (lt_trans zero_lt_one ht.1)).differentiableAt.differentiableWithinAt)
    obtain ⟨η, hη, hη_eq⟩ := exists_deriv_eq_slope (fun s : ℝ ↦ (1 / 2) * β * s ^ (β - 2) - 1) hgt
      (fun t ht ↦ (hp_deriv t (lt_of_lt_of_le zero_lt_one ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hp_deriv t (lt_trans zero_lt_one ht.1)).differentiableAt.differentiableWithinAt)
    have hcoeff : β * ((1 / 2) * β - 1) < 0 := by nlinarith
    have hξ_pow : 1 < ξ ^ (β - 1) := one_lt_rpow hξ.1 (by linarith)
    have hη_pow : η ^ (β - 3) < 1 := rpow_lt_one_of_one_lt_of_neg hη.1 (by linarith)
    have hξ_d := (hu_deriv ξ (lt_trans zero_lt_one hξ.1)).deriv
    have hη_d := (hp_deriv η (lt_trans zero_lt_one hη.1)).deriv
    rw [hξ_d, eq_div_iff (sub_pos.mpr hgt).ne'] at hξ_eq
    rw [hη_d, eq_div_iff (sub_pos.mpr hgt).ne'] at hη_eq
    simp only [one_rpow, one_mul] at hξ_eq hη_eq
    refine ⟨?_, ?_⟩
    · have h1 : β * ((1 / 2) * β - 1) * (ξ ^ (β - 1) - 1) * (x - 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hcoeff.le (by linarith)) (sub_nonneg.mpr hx)
      linarith
    · have h2 : β * ((1 / 2) * β - 1) * (1 - η ^ (β - 3)) * (x - 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hcoeff.le (by linarith)) (sub_nonneg.mpr hx)
      linarith

/-- Global quadratic minorization $q(e) \le \ell(e)$ for all $e \in \mathbb{R}$, $c > 0$,
$\beta \in (0, 2]$, and $e_t \ne 0$. -/
theorem quadMinorizer_le_ggdLogLik {β c e_t : ℝ} (hβ0 : 0 < β) (hβ2 : β ≤ 2) (hc : 0 < c)
    (he_t : e_t ≠ 0) (e : ℝ) :
    quadMinorizer (ggdCurvature β c e_t) (ggdMinorizerConst β c e_t) e ≤
      ggdLogLik β c e := by
  rw [quadMinorizer_def, ggdCurvature_def, ggdMinorizerConst_def, ggdLogLik_def]
  have hcβ : 0 < c ^ β := rpow_pos_of_pos hc β
  have hr0 : 0 < |e_t| := abs_pos.mpr he_t
  rw [div_rpow (abs_nonneg e_t) hc.le, div_rpow (abs_nonneg e) hc.le]
  rw [← mul_le_mul_iff_of_pos_left hcβ]
  have hrewrite :
      c ^ β * (-(1 / 2) * ((β / c ^ β) * |e_t| ^ (β - 2)) * e ^ 2 +
        (|e_t| ^ β / c ^ β) * ((1 / 2) * β - 1)) ≤ c ^ β * -(|e| ^ β / c ^ β) ↔
      -(1 / 2) * β * |e_t| ^ (β - 2) * |e| ^ 2 + |e_t| ^ β * ((1 / 2) * β - 1) ≤ -|e| ^ β := by
    rw [← sq_abs e]
    have hl : c ^ β * (-(1 / 2) * ((β / c ^ β) * |e_t| ^ (β - 2)) * |e| ^ 2 +
        (|e_t| ^ β / c ^ β) * ((1 / 2) * β - 1)) =
        -(1 / 2) * β * |e_t| ^ (β - 2) * |e| ^ 2 + |e_t| ^ β * ((1 / 2) * β - 1) := by
      field_simp [hcβ.ne']
    have hr : c ^ β * -(|e| ^ β / c ^ β) = -|e| ^ β := by
      field_simp [hcβ.ne']
    rw [hl, hr]
  rw [hrewrite]
  rcases eq_or_lt_of_le hβ2 with rfl | hβlt2
  · simp
  · rcases eq_or_ne e 0 with rfl | he0
    · simp only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add, hβ0.ne', zero_rpow, neg_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (rpow_nonneg hr0.le _) (by linarith)
    · have hr : 0 < |e| := abs_pos.mpr he0
      have hrβ : 0 < |e| ^ β := rpow_pos_of_pos hr β
      rcases eq_or_ne |e| |e_t| with heq | hne
      · rw [heq, mul_assoc (-(1 / 2) * β), ← rpow_two, ← rpow_add hr0, sub_add_cancel]
        linarith
      · set x : ℝ := |e_t| / |e|
        have hx0 : 0 < x := div_pos hr0 hr
        have hx1 : x ≠ 1 := by
          intro h
          exact hne ((div_eq_one_iff_eq hr.ne').mp h).symm
        have hgap := (appendixAGap_pos hβ0 hβlt2 hx0 hx1).le
        dsimp only [appendixAGap] at hgap
        have hmul := mul_le_mul_of_nonneg_left hgap hrβ.le
        rw [mul_zero] at hmul
        have hident : |e| ^ β * ((1 / 2) * β * x ^ (β - 2) - 1 - x ^ β * ((1 / 2) * β - 1)) =
            -|e| ^ β - (-(1 / 2) * β * |e_t| ^ (β - 2) * |e| ^ 2 +
              |e_t| ^ β * ((1 / 2) * β - 1)) := by
          have hxβ : |e| ^ β * x ^ β = |e_t| ^ β := by
            rw [← mul_rpow hr.le hx0.le, mul_div_cancel₀ _ hr.ne']
          have hxβ2 : |e| ^ β * x ^ (β - 2) = |e_t| ^ (β - 2) * |e| ^ 2 := by
            rw [div_rpow hr0.le hr.le, ← rpow_two, ← mul_div_assoc, mul_div_right_comm,
              ← rpow_sub hr, show β - (β - 2) = 2 by ring, mul_comm]
          calc
            |e| ^ β * ((1 / 2) * β * x ^ (β - 2) - 1 - x ^ β * ((1 / 2) * β - 1))
              = (1 / 2) * β * (|e| ^ β * x ^ (β - 2)) - |e| ^ β -
                  (|e| ^ β * x ^ β) * ((1 / 2) * β - 1) := by ring
            _ = -|e| ^ β - (-(1 / 2) * β * |e_t| ^ (β - 2) * |e| ^ 2 +
                  |e_t| ^ β * ((1 / 2) * β - 1)) := by
                rw [hxβ, hxβ2]
                ring
        linarith [hident]

/-- Strict quadratic minorization $q(e) < \ell(e)$ whenever $\beta \in (0, 2)$ and
$|e| \ne |e_t|$. -/
theorem quadMinorizer_lt_ggdLogLik {β c e_t : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2) (hc : 0 < c)
    (he_t : e_t ≠ 0) {e : ℝ} (hne : |e| ≠ |e_t|) :
    quadMinorizer (ggdCurvature β c e_t) (ggdMinorizerConst β c e_t) e <
      ggdLogLik β c e := by
  rw [quadMinorizer_def, ggdCurvature_def, ggdMinorizerConst_def, ggdLogLik_def]
  have hcβ : 0 < c ^ β := rpow_pos_of_pos hc β
  have hr0 : 0 < |e_t| := abs_pos.mpr he_t
  rw [div_rpow (abs_nonneg e_t) hc.le, div_rpow (abs_nonneg e) hc.le]
  rw [← mul_lt_mul_iff_of_pos_left hcβ]
  have hrewrite :
      c ^ β * (-(1 / 2) * ((β / c ^ β) * |e_t| ^ (β - 2)) * e ^ 2 +
        (|e_t| ^ β / c ^ β) * ((1 / 2) * β - 1)) < c ^ β * -(|e| ^ β / c ^ β) ↔
      -(1 / 2) * β * |e_t| ^ (β - 2) * |e| ^ 2 + |e_t| ^ β * ((1 / 2) * β - 1) < -|e| ^ β := by
    rw [← sq_abs e]
    have hl : c ^ β * (-(1 / 2) * ((β / c ^ β) * |e_t| ^ (β - 2)) * |e| ^ 2 +
        (|e_t| ^ β / c ^ β) * ((1 / 2) * β - 1)) =
        -(1 / 2) * β * |e_t| ^ (β - 2) * |e| ^ 2 + |e_t| ^ β * ((1 / 2) * β - 1) := by
      field_simp [hcβ.ne']
    have hr : c ^ β * -(|e| ^ β / c ^ β) = -|e| ^ β := by
      field_simp [hcβ.ne']
    rw [hl, hr]
  rw [hrewrite]
  rcases eq_or_ne e 0 with rfl | he0
  · simp only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add, hβ0.ne', zero_rpow, neg_zero]
    exact mul_neg_of_pos_of_neg (rpow_pos_of_pos hr0 β) (by linarith)
  · have hr : 0 < |e| := abs_pos.mpr he0
    have hrβ : 0 < |e| ^ β := rpow_pos_of_pos hr β
    set x : ℝ := |e_t| / |e|
    have hx0 : 0 < x := div_pos hr0 hr
    have hx1 : x ≠ 1 := by
      intro h
      exact hne ((div_eq_one_iff_eq hr.ne').mp h).symm
    have hgap := appendixAGap_pos hβ0 hβ2 hx0 hx1
    dsimp only [appendixAGap] at hgap
    have hmul := mul_lt_mul_of_pos_left hgap hrβ
    rw [mul_zero] at hmul
    have hident : |e| ^ β * ((1 / 2) * β * x ^ (β - 2) - 1 - x ^ β * ((1 / 2) * β - 1)) =
        -|e| ^ β - (-(1 / 2) * β * |e_t| ^ (β - 2) * |e| ^ 2 +
          |e_t| ^ β * ((1 / 2) * β - 1)) := by
      have hxβ : |e| ^ β * x ^ β = |e_t| ^ β := by
        rw [← mul_rpow hr.le hx0.le, mul_div_cancel₀ _ hr.ne']
      have hxβ2 : |e| ^ β * x ^ (β - 2) = |e_t| ^ (β - 2) * |e| ^ 2 := by
        rw [div_rpow hr0.le hr.le, ← rpow_two, ← mul_div_assoc, mul_div_right_comm,
          ← rpow_sub hr, show β - (β - 2) = 2 by ring, mul_comm]
      calc
        |e| ^ β * ((1 / 2) * β * x ^ (β - 2) - 1 - x ^ β * ((1 / 2) * β - 1))
          = (1 / 2) * β * (|e| ^ β * x ^ (β - 2)) - |e| ^ β -
              (|e| ^ β * x ^ β) * ((1 / 2) * β - 1) := by ring
        _ = -|e| ^ β - (-(1 / 2) * β * |e_t| ^ (β - 2) * |e| ^ 2 +
              |e_t| ^ β * ((1 / 2) * β - 1)) := by
            rw [hxβ, hxβ2]
            ring
    linarith [hident]

end QuadraticMinorization

section RobustAdaptiveFilters

private lemma rpow_sub_two_mul_self (β e_t : ℝ) :
    |e_t| ^ (β - 2) * e_t = |e_t| ^ (β - 1) * Real.sign e_t := by
  rcases lt_trichotomy e_t 0 with hneg | rfl | hpos
  · have habs : 0 < -e_t := neg_pos.mpr hneg
    calc
      |e_t| ^ (β - 2) * e_t
        = (-e_t) ^ (β - 2) * -((-e_t) ^ (1 : ℝ)) := by
          rw [abs_of_neg hneg, rpow_one, neg_neg]
      _ = -((-e_t) ^ ((β - 2) + 1)) := by
          rw [rpow_add habs]
          ring
      _ = |e_t| ^ (β - 1) * Real.sign e_t := by
          rw [abs_of_neg hneg, Real.sign_of_neg hneg, show β - 1 = (β - 2) + 1 by ring]
          ring
  · simp
  · calc
      |e_t| ^ (β - 2) * e_t
        = e_t ^ (β - 2) * e_t ^ (1 : ℝ) := by
          rw [abs_of_pos hpos, rpow_one]
      _ = e_t ^ ((β - 2) + 1) := by
          rw [← rpow_add hpos]
      _ = |e_t| ^ (β - 1) * Real.sign e_t := by
          rw [abs_of_pos hpos, Real.sign_of_pos hpos, show β - 1 = (β - 2) + 1 by ring, mul_one]

private lemma ggdScaleRatio_pos {β : ℝ} (hβ : 0 < β) : 0 < ggdScaleRatio β := by
  rw [ggdScaleRatio_def]
  exact Real.sqrt_pos.mpr (div_pos (Real.Gamma_pos_of_pos (div_pos one_pos hβ))
    (Real.Gamma_pos_of_pos (div_pos (by norm_num) hβ)))

private lemma ggdRegParam_pos {σ_η β : ℝ} (hβ : 0 < β) (hσ : 0 < σ_η) :
    0 < ggdRegParam σ_η β := by
  rw [ggdRegParam_def]
  exact div_pos (rpow_pos_of_pos (mul_pos hσ (ggdScaleRatio_pos hβ)) β) hβ

private lemma abs_rpow_sub_two_mul_two_sub (β : ℝ) {e_t : ℝ} (he_t : e_t ≠ 0) :
    |e_t| ^ (β - 2) * |e_t| ^ (2 - β) = 1 := by
  have habs : 0 < |e_t| := abs_pos.mpr he_t
  rw [← rpow_add habs, show (β - 2) + (2 - β) = 0 by ring, rpow_zero]

private lemma ggdCurvature_eq_inv_regParam {σ_η β : ℝ} (hβ : 0 < β) (hσ : 0 < σ_η) (e_t : ℝ) :
    ggdCurvature β (σ_η * ggdScaleRatio β) e_t =
      (1 / ggdRegParam σ_η β) * |e_t| ^ (β - 2) := by
  have hc0 : (σ_η * ggdScaleRatio β) ^ β ≠ 0 :=
    (rpow_pos_of_pos (mul_pos hσ (ggdScaleRatio_pos hβ)) β).ne'
  rw [ggdCurvature_def, ggdRegParam_def]
  congr 1
  field_simp [hβ.ne', hc0]

/-- Generalized Gaussian stochastic-gradient (`SG`) weight update (`\eqref{SG.Gen.Gaussian}`):
$w_t = w_{t-1} + \mu x_t |e_t|^{\beta - 1} \mathrm{sign}(e_t)$ with
$\mu = \frac{\beta \overline{v}}{[\sigma_\eta \kappa(\beta)]^\beta}$. -/
theorem sgWeightUpdate_ggd {ι : Type*} (w_prev x : EuclideanSpace ℝ ι)
    (v_bar σ_η β e_t : ℝ) :
    sgWeightUpdate w_prev x v_bar (ggdCurvature β (σ_η * ggdScaleRatio β) e_t) e_t =
      w_prev +
        ((β * v_bar / (σ_η * ggdScaleRatio β) ^ β) *
          (|e_t| ^ (β - 1) * Real.sign e_t)) • x := by
  rw [sgWeightUpdate_def, ggdCurvature_def]
  congr 2
  calc
    v_bar * ((β / (σ_η * ggdScaleRatio β) ^ β) * |e_t| ^ (β - 2)) * e_t
      = (β * v_bar / (σ_η * ggdScaleRatio β) ^ β) * (|e_t| ^ (β - 2) * e_t) := by ring
    _ = (β * v_bar / (σ_η * ggdScaleRatio β) ^ β) *
          (|e_t| ^ (β - 1) * Real.sign e_t) := by rw [rpow_sub_two_mul_self]

/-- Generalized Gaussian fixed-variance Kalman filter (`fKF`) weight update in numerically stable
form (`\eqref{fixed.variance.Gen.Gaussian.stable}`):
$w_t = w_{t-1} + x_t \frac{e_t}{|e_t|^{2 - \beta}\tau/\overline{v} + \|x_t\|^2}$. -/
theorem fkfWeightUpdate_ggd {ι : Type*} [Fintype ι] (w_prev x : EuclideanSpace ℝ ι)
    {v_bar σ_η β e_t : ℝ} (hβ : 0 < β) (hσ : 0 < σ_η) (hv : 0 < v_bar) (he_t : e_t ≠ 0) :
    fkfWeightUpdate w_prev x v_bar (ggdCurvature β (σ_η * ggdScaleRatio β) e_t) e_t =
      w_prev +
        (e_t / (|e_t| ^ (2 - β) * ggdRegParam σ_η β / v_bar + ‖x‖ ^ 2)) • x := by
  have hτ : 0 < ggdRegParam σ_η β := ggdRegParam_pos hβ hσ
  have habs : 0 < |e_t| := abs_pos.mpr he_t
  have hprod := abs_rpow_sub_two_mul_two_sub β he_t
  have hden1 : 1 + v_bar * ((1 / ggdRegParam σ_η β) * |e_t| ^ (β - 2)) * ‖x‖ ^ 2 ≠ 0 := by
    positivity
  have hden2 : |e_t| ^ (2 - β) * ggdRegParam σ_η β / v_bar + ‖x‖ ^ 2 ≠ 0 := by
    positivity
  rw [fkfWeightUpdate_def, ggdCurvature_eq_inv_regParam hβ hσ]
  congr 2
  rw [div_eq_div_iff hden1 hden2]
  calc
    v_bar * ((1 / ggdRegParam σ_η β) * |e_t| ^ (β - 2)) * e_t *
        (|e_t| ^ (2 - β) * ggdRegParam σ_η β / v_bar + ‖x‖ ^ 2)
      = e_t * (|e_t| ^ (β - 2) * |e_t| ^ (2 - β)) +
          v_bar * (1 / ggdRegParam σ_η β) * |e_t| ^ (β - 2) * e_t * ‖x‖ ^ 2 := by
        field_simp [hτ.ne', hv.ne']
    _ = e_t * (1 + v_bar * ((1 / ggdRegParam σ_η β) * |e_t| ^ (β - 2)) * ‖x‖ ^ 2) := by
        rw [hprod]
        ring

/-- Generalized Gaussian fixed-variance Kalman filter (`fKF`) weight update in singular form
(`\eqref{fixed.variance.Gen.Gaussian}`):
$w_t = w_{t-1} + x_t \frac{|e_t|^{\beta - 1}\mathrm{sign}(e_t)}{\tau/\overline{v} +
\|x_t\|^2 / |e_t|^{2 - \beta}}$. -/
theorem fkfWeightUpdate_ggd_singular {ι : Type*} [Fintype ι] (w_prev x : EuclideanSpace ℝ ι)
    {v_bar σ_η β e_t : ℝ} (hβ : 0 < β) (hσ : 0 < σ_η) (hv : 0 < v_bar) (he_t : e_t ≠ 0) :
    fkfWeightUpdate w_prev x v_bar (ggdCurvature β (σ_η * ggdScaleRatio β) e_t) e_t =
      w_prev +
        ((|e_t| ^ (β - 1) * Real.sign e_t) /
          (ggdRegParam σ_η β / v_bar + ‖x‖ ^ 2 / |e_t| ^ (2 - β))) • x := by
  rw [fkfWeightUpdate_ggd w_prev x hβ hσ hv he_t]
  have hp2 : 0 < |e_t| ^ (2 - β) := rpow_pos_of_pos (abs_pos.mpr he_t) _
  have hprod := abs_rpow_sub_two_mul_two_sub β he_t
  congr 2
  rw [← rpow_sub_two_mul_self]
  calc
    e_t / (|e_t| ^ (2 - β) * ggdRegParam σ_η β / v_bar + ‖x‖ ^ 2)
      = (e_t / |e_t| ^ (2 - β)) /
          ((|e_t| ^ (2 - β) * ggdRegParam σ_η β / v_bar + ‖x‖ ^ 2) / |e_t| ^ (2 - β)) := by
        rw [div_div_div_cancel_right₀ hp2.ne']
    _ = (|e_t| ^ (β - 2) * e_t) /
          (ggdRegParam σ_η β / v_bar + ‖x‖ ^ 2 / |e_t| ^ (2 - β)) := by
        have hnum : e_t / |e_t| ^ (2 - β) = |e_t| ^ (β - 2) * e_t := by
          rw [div_eq_iff hp2.ne']
          calc
            e_t = 1 * e_t := (one_mul e_t).symm
            _ = |e_t| ^ (β - 2) * e_t * |e_t| ^ (2 - β) := by rw [← hprod]; ring
        have hden : (|e_t| ^ (2 - β) * ggdRegParam σ_η β / v_bar + ‖x‖ ^ 2) / |e_t| ^ (2 - β) =
            ggdRegParam σ_η β / v_bar + ‖x‖ ^ 2 / |e_t| ^ (2 - β) := by
          rw [add_div, mul_div_assoc, mul_div_cancel_left₀ _ hp2.ne']
        rw [hnum, hden]

/-- Generalized Gaussian scalar-variance Kalman filter (`sKF`) weight update
(`\eqref{v_bar.t.sKF.Gen.Gaussian}`). -/
theorem skfWeightUpdate_ggd {ι : Type*} [Fintype ι] (w_prev x : EuclideanSpace ℝ ι)
    {v_prev ε σ_η β e_t : ℝ} (hβ : 0 < β) (hσ : 0 < σ_η)
    (hv : 0 < skfPredVar v_prev ε) (he_t : e_t ≠ 0) :
    akfWeightUpdate w_prev (skfPrelimGain (skfPredVar v_prev ε) x)
      (gainMultiplier (ggdCurvature β (σ_η * ggdScaleRatio β) e_t)
        (skfSecondMoment (skfPredVar v_prev ε) x)) e_t =
      w_prev +
        (e_t / (|e_t| ^ (2 - β) * ggdRegParam σ_η β / skfPredVar v_prev ε + ‖x‖ ^ 2)) • x := by
  have hakf : akfWeightUpdate w_prev (skfPrelimGain (skfPredVar v_prev ε) x)
      (gainMultiplier (ggdCurvature β (σ_η * ggdScaleRatio β) e_t)
        (skfSecondMoment (skfPredVar v_prev ε) x)) e_t =
      fkfWeightUpdate w_prev x (skfPredVar v_prev ε)
        (ggdCurvature β (σ_η * ggdScaleRatio β) e_t) e_t := by
    ext i
    simp [akfWeightUpdate_apply, skfPrelimGain_apply, gainMultiplier_def, skfSecondMoment_def,
      fkfWeightUpdate_def]
    ring
  rw [hakf, fkfWeightUpdate_ggd w_prev x hβ hσ hv he_t]

/-- Generalized Gaussian scalar-variance Kalman filter (`sKF`) posterior variance update
(`\eqref{v.t.sKF.Gen.Gaussian}`):
$v_t = \overline{v}_t \left(1 - \frac{1}{M}
\frac{\|x_t\|^2}{|e_t|^{2 - \beta}\tau/\overline{v}_t + \|x_t\|^2}\right)$. -/
theorem skfVarUpdate_ggd {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι)
    {v_prev ε σ_η β e_t : ℝ} (hβ : 0 < β) (hσ : 0 < σ_η)
    (hv : 0 < skfPredVar v_prev ε) (he_t : e_t ≠ 0) (M : ℕ) :
    skfVarUpdate (skfPredVar v_prev ε) (skfSecondMoment (skfPredVar v_prev ε) x)
      (gainMultiplier (ggdCurvature β (σ_η * ggdScaleRatio β) e_t)
        (skfSecondMoment (skfPredVar v_prev ε) x)) M =
      skfPredVar v_prev ε *
        (1 - (1 / (M : ℝ)) *
          (‖x‖ ^ 2 / (|e_t| ^ (2 - β) * ggdRegParam σ_η β / skfPredVar v_prev ε + ‖x‖ ^ 2))) := by
  have hτ : 0 < ggdRegParam σ_η β := ggdRegParam_pos hβ hσ
  have habs : 0 < |e_t| := abs_pos.mpr he_t
  have hprod := abs_rpow_sub_two_mul_two_sub β he_t
  have hden1 : 1 + (1 / ggdRegParam σ_η β) * |e_t| ^ (β - 2) *
      (skfPredVar v_prev ε * ‖x‖ ^ 2) ≠ 0 := by positivity
  have hden2 : |e_t| ^ (2 - β) * ggdRegParam σ_η β / skfPredVar v_prev ε + ‖x‖ ^ 2 ≠ 0 := by
    positivity
  rw [skfVarUpdate_def, skfSecondMoment_def, gainMultiplier_def,
    ggdCurvature_eq_inv_regParam hβ hσ]
  congr 1
  have hfrac : skfPredVar v_prev ε * ‖x‖ ^ 2 *
      ((1 / ggdRegParam σ_η β) * |e_t| ^ (β - 2) /
        (1 + (1 / ggdRegParam σ_η β) * |e_t| ^ (β - 2) * (skfPredVar v_prev ε * ‖x‖ ^ 2))) /
        (M : ℝ) =
      (1 / (M : ℝ)) *
        (‖x‖ ^ 2 / (|e_t| ^ (2 - β) * ggdRegParam σ_η β / skfPredVar v_prev ε + ‖x‖ ^ 2)) := by
    have hcore : skfPredVar v_prev ε * ‖x‖ ^ 2 *
        ((1 / ggdRegParam σ_η β) * |e_t| ^ (β - 2) /
          (1 + (1 / ggdRegParam σ_η β) * |e_t| ^ (β - 2) * (skfPredVar v_prev ε * ‖x‖ ^ 2))) =
        ‖x‖ ^ 2 / (|e_t| ^ (2 - β) * ggdRegParam σ_η β / skfPredVar v_prev ε + ‖x‖ ^ 2) := by
      rw [mul_div_assoc', div_eq_div_iff hden1 hden2]
      calc
        skfPredVar v_prev ε * ‖x‖ ^ 2 * ((1 / ggdRegParam σ_η β) * |e_t| ^ (β - 2)) *
            (|e_t| ^ (2 - β) * ggdRegParam σ_η β / skfPredVar v_prev ε + ‖x‖ ^ 2)
          = ‖x‖ ^ 2 * (|e_t| ^ (β - 2) * |e_t| ^ (2 - β)) +
              skfPredVar v_prev ε * (1 / ggdRegParam σ_η β) * |e_t| ^ (β - 2) *
                ‖x‖ ^ 2 * ‖x‖ ^ 2 := by
            field_simp [hτ.ne', hv.ne']
        _ = ‖x‖ ^ 2 * (1 + (1 / ggdRegParam σ_η β) * |e_t| ^ (β - 2) *
              (skfPredVar v_prev ε * ‖x‖ ^ 2)) := by
            rw [hprod]
            ring
    rw [hcore]
    ring
  rw [hfrac]

/-- Generalized Gaussian gain multiplier $\alpha_t = \frac{|e_t|^{\beta - 2}}{\tau +
|e_t|^{\beta - 2} s_t}$ (`\eqref{a.t.KF}`, first form). -/
theorem gainMultiplier_ggd_ratio {σ_η β e_t s_t : ℝ} (hβ : 0 < β) (hσ : 0 < σ_η) :
    gainMultiplier (ggdCurvature β (σ_η * ggdScaleRatio β) e_t) s_t =
      |e_t| ^ (β - 2) / (ggdRegParam σ_η β + |e_t| ^ (β - 2) * s_t) := by
  have hτ : 0 < ggdRegParam σ_η β := ggdRegParam_pos hβ hσ
  rw [gainMultiplier_def, ggdCurvature_eq_inv_regParam hβ hσ]
  field_simp [hτ.ne']

/-- Generalized Gaussian gain multiplier $\alpha_t = \frac{1}{\tau |e_t|^{2 - \beta} + s_t}$
(`\eqref{a.t.KF}`, second form). -/
theorem gainMultiplier_ggd {σ_η β e_t s_t : ℝ} (hβ : 0 < β) (hσ : 0 < σ_η) (he_t : e_t ≠ 0) :
    gainMultiplier (ggdCurvature β (σ_η * ggdScaleRatio β) e_t) s_t =
      1 / (ggdRegParam σ_η β * |e_t| ^ (2 - β) + s_t) := by
  rw [gainMultiplier_ggd_ratio hβ hσ]
  have hp2 : 0 < |e_t| ^ (2 - β) := rpow_pos_of_pos (abs_pos.mpr he_t) _
  have hprod := abs_rpow_sub_two_mul_two_sub β he_t
  calc
    |e_t| ^ (β - 2) / (ggdRegParam σ_η β + |e_t| ^ (β - 2) * s_t)
      = (|e_t| ^ (β - 2) * |e_t| ^ (2 - β)) /
          ((ggdRegParam σ_η β + |e_t| ^ (β - 2) * s_t) * |e_t| ^ (2 - β)) := by
        rw [mul_div_mul_right _ _ hp2.ne']
    _ = 1 / (ggdRegParam σ_η β * |e_t| ^ (2 - β) + s_t) := by
        rw [hprod]
        congr 1
        calc
          (ggdRegParam σ_η β + |e_t| ^ (β - 2) * s_t) * |e_t| ^ (2 - β)
            = ggdRegParam σ_η β * |e_t| ^ (2 - β) +
                (|e_t| ^ (β - 2) * |e_t| ^ (2 - β)) * s_t := by ring
          _ = ggdRegParam σ_η β * |e_t| ^ (2 - β) + s_t := by rw [hprod, one_mul]

/-- Sign-error LMS specialization ($\beta = 1$) of the `SG` weight update (`\eqref{signed.LMS}`):
$w_t = w_{t-1} + \frac{\sqrt{2}\overline{v}}{\sigma_\eta} x_t \mathrm{sign}(e_t)$. -/
theorem sgWeightUpdate_laplace {ι : Type*} (w_prev x : EuclideanSpace ℝ ι)
    (v_bar σ_η e_t : ℝ) :
    sgWeightUpdate w_prev x v_bar (ggdCurvature 1 (σ_η * ggdScaleRatio 1) e_t) e_t =
      w_prev + ((Real.sqrt 2 * v_bar / σ_η) * Real.sign e_t) • x := by
  rw [sgWeightUpdate_ggd, sub_self, rpow_zero, one_mul, ggdScaleRatio_one, rpow_one, one_mul]
  congr 2
  have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp [hsq]

/-- Laplace ($\beta = 1$) specialization of the `fKF` weight update in numerically stable form
(`\eqref{fixed.variance.Laplace}`). -/
theorem fkfWeightUpdate_laplace {ι : Type*} [Fintype ι] (w_prev x : EuclideanSpace ℝ ι)
    {v_bar σ_η e_t : ℝ} (hσ : 0 < σ_η) (hv : 0 < v_bar) (he_t : e_t ≠ 0) :
    fkfWeightUpdate w_prev x v_bar (ggdCurvature 1 (σ_η * ggdScaleRatio 1) e_t) e_t =
      w_prev + (e_t / (|e_t| * ggdRegParam σ_η 1 / v_bar + ‖x‖ ^ 2)) • x := by
  rw [fkfWeightUpdate_ggd w_prev x zero_lt_one hσ hv he_t, show (2 - 1 : ℝ) = 1 by norm_num,
    rpow_one]

/-- Laplace ($\beta = 1$) specialization of the `fKF` weight update in singular form
(`\eqref{fixed.variance.Laplace}`). -/
theorem fkfWeightUpdate_laplace_singular {ι : Type*} [Fintype ι] (w_prev x : EuclideanSpace ℝ ι)
    {v_bar σ_η e_t : ℝ} (hσ : 0 < σ_η) (hv : 0 < v_bar) (he_t : e_t ≠ 0) :
    fkfWeightUpdate w_prev x v_bar (ggdCurvature 1 (σ_η * ggdScaleRatio 1) e_t) e_t =
      w_prev + (Real.sign e_t / (ggdRegParam σ_η 1 / v_bar + ‖x‖ ^ 2 / |e_t|)) • x := by
  rw [fkfWeightUpdate_ggd_singular w_prev x zero_lt_one hσ hv he_t, sub_self, rpow_zero, one_mul,
    show (2 - 1 : ℝ) = 1 by norm_num, rpow_one]

/-- Laplace ($\beta = 1$) specialization of the `sKF` weight update
(`\eqref{v_bar.t.sKF.Gen.Gaussian.beta=1}`). -/
theorem skfWeightUpdate_laplace {ι : Type*} [Fintype ι] (w_prev x : EuclideanSpace ℝ ι)
    {v_prev ε σ_η e_t : ℝ} (hσ : 0 < σ_η) (hv : 0 < skfPredVar v_prev ε) (he_t : e_t ≠ 0) :
    akfWeightUpdate w_prev (skfPrelimGain (skfPredVar v_prev ε) x)
      (gainMultiplier (ggdCurvature 1 (σ_η * ggdScaleRatio 1) e_t)
        (skfSecondMoment (skfPredVar v_prev ε) x)) e_t =
      w_prev +
        (e_t / (|e_t| * ggdRegParam σ_η 1 / skfPredVar v_prev ε + ‖x‖ ^ 2)) • x := by
  rw [skfWeightUpdate_ggd w_prev x zero_lt_one hσ hv he_t, show (2 - 1 : ℝ) = 1 by norm_num,
    rpow_one]

/-- Laplace ($\beta = 1$) specialization of the `sKF` posterior variance update
(`\eqref{v.t.sKF.Gen.Gaussian.beta=1}`). -/
theorem skfVarUpdate_laplace {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι)
    {v_prev ε σ_η e_t : ℝ} (hσ : 0 < σ_η) (hv : 0 < skfPredVar v_prev ε) (he_t : e_t ≠ 0)
    (M : ℕ) :
    skfVarUpdate (skfPredVar v_prev ε) (skfSecondMoment (skfPredVar v_prev ε) x)
      (gainMultiplier (ggdCurvature 1 (σ_η * ggdScaleRatio 1) e_t)
        (skfSecondMoment (skfPredVar v_prev ε) x)) M =
      skfPredVar v_prev ε *
        (1 - (1 / (M : ℝ)) *
          (‖x‖ ^ 2 / (|e_t| * ggdRegParam σ_η 1 / skfPredVar v_prev ε + ‖x‖ ^ 2))) := by
  rw [skfVarUpdate_ggd x zero_lt_one hσ hv he_t M, show (2 - 1 : ℝ) = 1 by norm_num, rpow_one]

/-- Laplace ($\beta = 1$) gain multiplier $\alpha_t = \frac{1}{\tau |e_t| + s_t}$
(`\eqref{a.t.KF.beta=1}`). -/
theorem gainMultiplier_laplace {σ_η e_t s_t : ℝ} (hσ : 0 < σ_η) (he_t : e_t ≠ 0) :
    gainMultiplier (ggdCurvature 1 (σ_η * ggdScaleRatio 1) e_t) s_t =
      1 / (ggdRegParam σ_η 1 * |e_t| + s_t) := by
  rw [gainMultiplier_ggd zero_lt_one hσ he_t, show (2 - 1 : ℝ) = 1 by norm_num, rpow_one]

/-- Concrete witness ($\sigma_\eta = 1$, $\overline{v} = 1$, $x = (1) \in \mathbb{R}^1$,
$e_t = 1$) showing $\tau = 1 / \sqrt{2} \ne \sqrt{2}$ (`\eqref{tau.beta=1}`) and the
sign-error `SG` step size $\sqrt{2} \ne 1 / \sqrt{2}$ (`\eqref{signed.LMS}`). -/
theorem laplace_sign_error_factor_counterexample :
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    ggdRegParam 1 1 = 1 / Real.sqrt 2 ∧
    ggdRegParam 1 1 ≠ 1 * Real.sqrt 2 ∧
    sgWeightUpdate 0 x 1 (ggdCurvature 1 (1 * ggdScaleRatio 1) 1) 1 =
      (Real.sqrt 2) • x ∧
    sgWeightUpdate 0 x 1 (ggdCurvature 1 (1 * ggdScaleRatio 1) 1) 1 ≠
      (1 / Real.sqrt 2) • x := by
  intro x
  have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hneq : (1 / Real.sqrt 2 : ℝ) ≠ Real.sqrt 2 := by
    intro h
    have hmul : (1 / Real.sqrt 2) * Real.sqrt 2 = Real.sqrt 2 * Real.sqrt 2 :=
      congrArg (· * Real.sqrt 2) h
    rw [one_div_mul_cancel hsq_pos.ne', Real.mul_self_sqrt (by norm_num)] at hmul
    norm_num at hmul
  have hτ : ggdRegParam 1 1 = 1 / Real.sqrt 2 := ggdRegParam_one 1
  have hsg : sgWeightUpdate 0 x 1 (ggdCurvature 1 (1 * ggdScaleRatio 1) 1) 1 =
      (Real.sqrt 2) • x := by
    rw [sgWeightUpdate_laplace, zero_add, mul_one, div_one, Real.sign_one, mul_one]
  refine ⟨hτ, ?_, hsg, ?_⟩
  · rw [hτ, one_mul]
    exact hneq
  · rw [hsg]
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp [x] at h0
    exact hneq (by simpa [one_div] using h0.symm)

end RobustAdaptiveFilters

section EvaluationIdentities

/-- Noise variance $v^*_\eta = P_{\mathrm{sig}} / 10^{\mathrm{SNR}/10}$ recovered from output
SNR in decibels (`\eqref{SNR.definition}`). -/
theorem noiseVar_of_outputSNRdB {signalPower noiseVar snr : ℝ}
    (hP : 0 < signalPower) (hv : 0 < noiseVar)
    (hsnr : outputSNRdB signalPower noiseVar = snr) :
    noiseVar = signalPower / (10 : ℝ) ^ (snr / 10) := by
  rw [outputSNRdB_def] at hsnr
  have hlog : Real.logb 10 (signalPower / noiseVar) = snr / 10 := by linarith
  have hrpow : (10 : ℝ) ^ (snr / 10) = signalPower / noiseVar := by
    rw [← hlog]
    exact Real.rpow_logb (by norm_num) (by norm_num) (div_pos hP hv)
  rw [hrpow, div_div_cancel₀ hP.ne']

/-- Nonnegativity $\mathfrak{m}_t \ge 0$ of normalized misalignment
(`\eqref{Misalignement.def}`). -/
theorem misalignment_nonneg {ι : Type*} [Fintype ι] (w h : EuclideanSpace ℝ ι) :
    0 ≤ misalignment w h := by
  rw [misalignment_def]
  positivity

/-- Exact recovery characterization $\mathfrak{m}_t = 0 \iff w_t = h$ for $h \ne 0$
(`\eqref{Misalignement.def}`). -/
theorem misalignment_eq_zero_iff {ι : Type*} [Fintype ι] {w h : EuclideanSpace ℝ ι}
    (hh : h ≠ 0) :
    misalignment w h = 0 ↔ w = h := by
  rw [misalignment_def, div_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero,
    sq_eq_zero_iff, norm_eq_zero, or_iff_left hh]

/-- Asymptotic regularization factor $\tau / \overline{v}_\infty = \frac{M \tau}
{\overline{\mathfrak{m}}_\infty \|h\|^2}$ from Footnote 2 (`\eqref{Avg.Misalignement.def}`). -/
theorem regParam_div_asymptoticCoordVar {ι : Type*} [Fintype ι] (τ m_inf : ℝ)
    (h : EuclideanSpace ℝ ι) (M : ℕ) :
    τ / asymptoticCoordVar m_inf h M = (M : ℝ) * τ / (m_inf * ‖h‖ ^ 2) := by
  rw [asymptoticCoordVar_def, div_div_eq_mul_div, mul_comm τ (M : ℝ)]

end EvaluationIdentities

end Papers.arxiv_2502_18325
