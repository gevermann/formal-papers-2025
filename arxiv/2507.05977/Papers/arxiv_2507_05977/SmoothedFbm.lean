module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baruch Meerson, Pavel V. Sasorov,
   "Fractional Brownian Motion with Negative Hurst Exponent", arXiv:2507.05977 (v1),
   https://arxiv.org/abs/2507.05977. Original paper copyright (c) 2025-2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_05977.Basic
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Spectral and Convolution Representation of Gaussian-Smoothed Extended fBm

This module formalizes the core spectral and double-convolution identities in Section 2.2
(`\label{smoothfBm}`, Eqs. (11)–(15)) of Meerson and Sasorov (`arXiv:2507.05977v1`) for Hurst
exponent `-1 / 2 < H < 0`:

1. Double Gaussian-filter Fourier transform `integral_gaussianFilter_double_fourier` (Section 2.2,
   line 196 corrected, together with explicit counterexamples to the literal printed integrand
   `e^{-i\omega(t_1 - t_2)}`).
2. Lebesgue integrability `integrable_smoothedFbmSpectralDensity` and inverse Fourier transform
   `inverse_fourier_smoothedFbmSpectralDensity` into Kummer's confluent hypergeometric function
   `Real.kummerM` (Eqs. (13)–(15), `\label{Komega}`, `\label{kappaDelta1}`, `\label{KDeltaomega}`).
3. Positive semidefiniteness `isCovarianceKernel_smoothedFbmAutocorr` via
   `ProbabilityTheory.IsCovarianceKernel`.
4. Direct equivalence `integral_gaussianFilter_double_bareFbmAutocorr` between the double
   Gaussian-filter convolution of `bareFbmAutocorr` and `smoothedFbmAutocorr` (Eq. (11) = Eq. (14)).

## Main declarations

* `integral_gaussianFilter_double_fourier`: corrected double Gaussian-filter Fourier identity.
* `gaussianFilter_double_fourier_literal_lhs_ne_rhs`,
  `gaussianFilter_double_fourier_literal_counterexample`: counterexamples to the printed slip on
  line 196 of `MS_JSTAT_revision2.tex`.
* `integrable_smoothedFbmSpectralDensity`, `inverse_fourier_smoothedFbmSpectralDensity`:
  integrability and Kummer inverse Fourier transform of `K_\Delta(\omega)`.
* `isCovarianceKernel_smoothedFbmAutocorr`: positive-semidefinite covariance kernel property.
* `integral_gaussianFilter_double_bareFbmAutocorr`: equality of double filter convolution and
  Kummer autocorrelation formula.

## Source correspondence

* `MS_JSTAT_revision2.tex` (`arXiv:2507.05977v1`): Section 2.2
  (`\label{smoothfBm}`, Eqs. (11)–(15), lines 174–208).

## Formalization notes

* Line 196 of `MS_JSTAT_revision2.tex` prints
  `e^{-i\omega(t_1 - t_2)}` instead of `e^{-i\omega(\tau_1 - \tau_2)}` inside the double
  integral over `\tau_1, \tau_2`; `integral_gaussianFilter_double_fourier` proves the intended
  identity while `gaussianFilter_double_fourier_literal_lhs_ne_rhs` and
  `gaussianFilter_double_fourier_literal_counterexample` record the counterexample.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_05977

open Complex Filter MeasureTheory Real Topology
open scoped NNReal Interval Nat Pointwise

/-! ### Double Gaussian-Filter Fourier Transform and Erratum Counterexample -/

/-- Double Fourier integral of the Gaussian filter product
`\iint g_\Delta(t_1 - \tau_1) g_\Delta(t_2 - \tau_2)`
`e^{-i\omega(\tau_1 - \tau_2)}\,d\tau_1\,d\tau_2 = e^{-\Delta^2 \omega^2 - i\omega(t_1 - t_2)}`
for `\Delta > 0` (Section 2.2, line 196 corrected). -/
theorem integral_gaussianFilter_double_fourier {Δ : ℝ} (hΔ : 0 < Δ) (t₁ t₂ ω : ℝ) :
    ∫ τ₁ : ℝ, ∫ τ₂ : ℝ,
      (gaussianFilter Δ (t₁ - τ₁) : ℂ) * (gaussianFilter Δ (t₂ - τ₂) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * ((τ₁ : ℂ) - (τ₂ : ℂ))) =
      Complex.exp (-((Δ : ℂ) ^ 2) * ((ω : ℂ) ^ 2) -
        Complex.I * (ω : ℂ) * ((t₁ : ℂ) - (t₂ : ℂ))) := by
  have hfactor : ∀ τ₁ τ₂ : ℝ,
      (gaussianFilter Δ (t₁ - τ₁) : ℂ) * (gaussianFilter Δ (t₂ - τ₂) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * ((τ₁ : ℂ) - (τ₂ : ℂ))) =
      (Complex.exp (-Complex.I * (ω : ℂ) * ((t₁ : ℂ) - (t₂ : ℂ))) *
        (Complex.exp (-Complex.I * ((-ω : ℝ) : ℂ) * ((t₁ - τ₁ : ℝ) : ℂ)) *
          (gaussianFilter Δ (t₁ - τ₁) : ℂ))) *
        (Complex.exp (-Complex.I * (ω : ℂ) * ((t₂ - τ₂ : ℝ) : ℂ)) *
          (gaussianFilter Δ (t₂ - τ₂) : ℂ)) := by
    intro τ₁ τ₂
    have hexp :
        Complex.exp (-Complex.I * (ω : ℂ) * ((t₁ : ℂ) - (t₂ : ℂ))) *
          Complex.exp (-Complex.I * ((-ω : ℝ) : ℂ) * ((t₁ - τ₁ : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (ω : ℂ) * ((t₂ - τ₂ : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (ω : ℂ) * ((τ₁ : ℂ) - (τ₂ : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc (gaussianFilter Δ (t₁ - τ₁) : ℂ) * (gaussianFilter Δ (t₂ - τ₂) : ℂ) *
          Complex.exp (-Complex.I * (ω : ℂ) * ((τ₁ : ℂ) - (τ₂ : ℂ)))
        = (gaussianFilter Δ (t₁ - τ₁) : ℂ) * (gaussianFilter Δ (t₂ - τ₂) : ℂ) *
            (Complex.exp (-Complex.I * (ω : ℂ) * ((t₁ : ℂ) - (t₂ : ℂ))) *
              Complex.exp (-Complex.I * ((-ω : ℝ) : ℂ) * ((t₁ - τ₁ : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (ω : ℂ) * ((t₂ - τ₂ : ℝ) : ℂ))) := by rw [hexp]
      _ = _ := by ring
  simp_rw [hfactor, integral_const_mul]
  have hshift₂ :
      (∫ τ₂ : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * ((t₂ - τ₂ : ℝ) : ℂ)) *
        (gaussianFilter Δ (t₂ - τ₂) : ℂ)) =
      ∫ u₂ : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (u₂ : ℂ)) * (gaussianFilter Δ u₂ : ℂ) :=
    integral_sub_left_eq_self
      (fun u₂ : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (u₂ : ℂ)) * (gaussianFilter Δ u₂ : ℂ))
      volume t₂
  rw [hshift₂, fourier_gaussianFilter hΔ ω]
  have hpull :
      (∫ τ₁ : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * ((t₁ : ℂ) - (t₂ : ℂ))) *
        (Complex.exp (-Complex.I * ((-ω : ℝ) : ℂ) * ((t₁ - τ₁ : ℝ) : ℂ)) *
          (gaussianFilter Δ (t₁ - τ₁) : ℂ)) *
        Complex.exp (-((Δ : ℂ) ^ 2) * ((ω : ℂ) ^ 2) / 2)) =
      (Complex.exp (-Complex.I * (ω : ℂ) * ((t₁ : ℂ) - (t₂ : ℂ))) *
        Complex.exp (-((Δ : ℂ) ^ 2) * ((ω : ℂ) ^ 2) / 2)) *
        ∫ τ₁ : ℝ, Complex.exp (-Complex.I * ((-ω : ℝ) : ℂ) * ((t₁ - τ₁ : ℝ) : ℂ)) *
          (gaussianFilter Δ (t₁ - τ₁) : ℂ) := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun τ₁ ↦ by ring)
  rw [hpull]
  have hshift₁ :
      (∫ τ₁ : ℝ, Complex.exp (-Complex.I * ((-ω : ℝ) : ℂ) * ((t₁ - τ₁ : ℝ) : ℂ)) *
        (gaussianFilter Δ (t₁ - τ₁) : ℂ)) =
      ∫ u₁ : ℝ, Complex.exp (-Complex.I * ((-ω : ℝ) : ℂ) * (u₁ : ℂ)) *
        (gaussianFilter Δ u₁ : ℂ) :=
    integral_sub_left_eq_self
      (fun u₁ : ℝ ↦ Complex.exp (-Complex.I * ((-ω : ℝ) : ℂ) * (u₁ : ℂ)) *
        (gaussianFilter Δ u₁ : ℂ))
      volume t₁
  rw [hshift₁, fourier_gaussianFilter hΔ (-ω), ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Counterexample to the literal printed integrand on line 196 of
`MS_JSTAT_revision2.tex`: because `e^{-i\omega(t_1 - t_2)}` is
independent of `\tau_1, \tau_2`, the literal double integral equals `e^{-i\omega(t_1 - t_2)}` and
differs from `e^{-\Delta^2 \omega^2 - i\omega(t_1 - t_2)}` for every `\Delta > 0` and
`\omega \neq 0`. -/
theorem gaussianFilter_double_fourier_literal_lhs_ne_rhs {Δ : ℝ} (hΔ : 0 < Δ)
    (t₁ t₂ : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    (∫ τ₁ : ℝ, ∫ τ₂ : ℝ,
      (gaussianFilter Δ (t₁ - τ₁) : ℂ) * (gaussianFilter Δ (t₂ - τ₂) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * ((t₁ : ℂ) - (t₂ : ℂ)))) ≠
      Complex.exp (-((Δ : ℂ) ^ 2) * ((ω : ℂ) ^ 2) -
        Complex.I * (ω : ℂ) * ((t₁ : ℂ) - (t₂ : ℂ))) := by
  have hlhs :
      (∫ τ₁ : ℝ, ∫ τ₂ : ℝ,
        (gaussianFilter Δ (t₁ - τ₁) : ℂ) * (gaussianFilter Δ (t₂ - τ₂) : ℂ) *
          Complex.exp (-Complex.I * (ω : ℂ) * ((t₁ : ℂ) - (t₂ : ℂ)))) =
        Complex.exp (-Complex.I * (ω : ℂ) * ((t₁ : ℂ) - (t₂ : ℂ))) := by
    have hint1 : (∫ u : ℝ, (gaussianFilter Δ u : ℂ)) = 1 := by
      simpa using fourier_gaussianFilter hΔ 0
    have hinner (τ₁ : ℝ) :
        (∫ τ₂ : ℝ,
          (gaussianFilter Δ (t₁ - τ₁) : ℂ) * (gaussianFilter Δ (t₂ - τ₂) : ℂ) *
            Complex.exp (-Complex.I * (ω : ℂ) * ((t₁ : ℂ) - (t₂ : ℂ)))) =
          (gaussianFilter Δ (t₁ - τ₁) : ℂ) *
            Complex.exp (-Complex.I * (ω : ℂ) * ((t₁ : ℂ) - (t₂ : ℂ))) := by
      have hpull :
          (fun τ₂ : ℝ ↦
            (gaussianFilter Δ (t₁ - τ₁) : ℂ) * (gaussianFilter Δ (t₂ - τ₂) : ℂ) *
              Complex.exp (-Complex.I * (ω : ℂ) * ((t₁ : ℂ) - (t₂ : ℂ)))) =
            fun τ₂ : ℝ ↦
              ((gaussianFilter Δ (t₁ - τ₁) : ℂ) *
                Complex.exp (-Complex.I * (ω : ℂ) * ((t₁ : ℂ) - (t₂ : ℂ)))) *
                (gaussianFilter Δ (t₂ - τ₂) : ℂ) := by
        ext τ₂; ring
      rw [hpull, integral_const_mul,
        integral_sub_left_eq_self (fun u : ℝ ↦ (gaussianFilter Δ u : ℂ)) volume t₂,
        hint1, mul_one]
    simp_rw [hinner, integral_mul_const]
    rw [integral_sub_left_eq_self (fun u : ℝ ↦ (gaussianFilter Δ u : ℂ)) volume t₁,
      hint1, one_mul]
  rw [hlhs]
  intro heq
  have hnorm := congrArg norm heq
  rw [Complex.norm_exp, Complex.norm_exp] at hnorm
  have hre₁ : (-Complex.I * (ω : ℂ) * ((t₁ : ℂ) - (t₂ : ℂ))).re = 0 := by simp
  have hre₂ :
      (-((Δ : ℂ) ^ 2) * ((ω : ℂ) ^ 2) - Complex.I * (ω : ℂ) * ((t₁ : ℂ) - (t₂ : ℂ))).re =
        -Δ ^ 2 * ω ^ 2 := by
    simp [sq]
  rw [hre₁, hre₂, Real.exp_zero] at hnorm
  have hlt : Real.exp (-Δ ^ 2 * ω ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hΔ, sq_pos_of_ne_zero hω])
  linarith

/-- Concrete witness at `\Delta = 1`, `t_1 = t_2 = 0`, `\omega = 1` for the typographical slip on
line 196 of `MS_JSTAT_revision2.tex`. -/
theorem gaussianFilter_double_fourier_literal_counterexample :
    (∫ τ₁ : ℝ, ∫ τ₂ : ℝ,
      (gaussianFilter 1 (0 - τ₁) : ℂ) * (gaussianFilter 1 (0 - τ₂) : ℂ) *
        Complex.exp (-Complex.I * (1 : ℂ) * ((0 : ℂ) - (0 : ℂ)))) ≠
      Complex.exp (-((1 : ℂ) ^ 2) * ((1 : ℂ) ^ 2) -
        Complex.I * (1 : ℂ) * ((0 : ℂ) - (0 : ℂ))) :=
  gaussianFilter_double_fourier_literal_lhs_ne_rhs zero_lt_one 0 0 one_ne_zero

/-! ### Spectral Integrability, Kummer Inverse Fourier Transform, and Covariance Positivity -/

private lemma integrable_abs_rpow_mul_exp_neg_mul_sq {p b : ℝ} (hp1 : -1 < p) (hp2 : p ≤ 0)
    (hb : 0 < b) :
    Integrable (fun ω : ℝ ↦ |ω| ^ p * Real.exp (-b * ω ^ 2)) := by
  have hmeas : Measurable (fun ω : ℝ ↦ |ω| ^ p * Real.exp (-b * ω ^ 2)) := by fun_prop
  rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-1 : ℝ) 1)]
  refine IntegrableOn.union ?_ ?_
  · have hIcc : IntegrableOn (fun ω : ℝ ↦ |ω| ^ p) (Set.Icc (-1 : ℝ) 1) := by
      have hpos : IntegrableOn (fun ω : ℝ ↦ |ω| ^ p) (Set.Ioc (0 : ℝ) 1) :=
        (((intervalIntegral.integrableOn_Ioo_rpow_iff (s := p) (t := 1) zero_lt_one).mpr
          hp1).congr_set_ae Ioo_ae_eq_Ioc.symm).congr_fun
          (fun ω hω ↦ by rw [abs_of_pos hω.1]) measurableSet_Ioc
      have hneg : IntegrableOn (fun ω : ℝ ↦ |ω| ^ p) (Set.Ioc (-1 : ℝ) 0) := by
        have hcomp :=
          ((intervalIntegral.integrableOn_Ioo_rpow_iff
            (s := p) (t := 1) zero_lt_one).mpr hp1).comp_neg
        have himg : -Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 0 := by ext x; simp [and_comm]
        rw [himg] at hcomp
        exact (hcomp.congr_set_ae Ioo_ae_eq_Ioc.symm).congr_fun
          (fun ω hω ↦ by rw [abs_of_nonpos hω.2]) measurableSet_Ioc
      have hjoin : IntegrableOn (fun ω : ℝ ↦ |ω| ^ p) (Set.Ioc (-1 : ℝ) 1) := by
        rw [← Set.Ioc_union_Ioc_eq_Ioc (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one]
        exact hneg.union hpos
      exact hjoin.congr_set_ae Ioc_ae_eq_Icc.symm
    refine hIcc.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ω _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg ω) p) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg ω) p)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ω]))
  · refine (integrable_exp_neg_mul_sq hb).integrableOn.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with ω hω
    have h1le : 1 ≤ |ω| := by
      rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hω
      rcases hω with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg ω) p) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (Real.rpow_le_one_of_one_le_of_nonpos h1le hp2)

/-- Integrability of the Gaussian-smoothed extended fBm spectral density
`K_\Delta(\omega) = K(\omega) e^{-\Delta^2 \omega^2}` on `\mathbb{R}` for `-1 / 2 < H < 0` and
`\Delta > 0` (Eq. (15), `\label{KDeltaomega}`). -/
theorem integrable_smoothedFbmSpectralDensity {D H Δ : ℝ}
    (_hD : 0 < D) (hH₁ : -1 / 2 < H) (hH₀ : H < 0) (hΔ : 0 < Δ) :
    Integrable (smoothedFbmSpectralDensity D H Δ) := by
  have hint := integrable_abs_rpow_mul_exp_neg_mul_sq
    (p := -2 * H - 1) (b := Δ ^ 2) (by linarith) (by linarith) (sq_pos_of_pos hΔ)
  have heq : smoothedFbmSpectralDensity D H Δ =
      fun ω : ℝ ↦ (-2 * D * Real.sin (Real.pi * H) * Real.Gamma (2 * H + 1)) *
        (|ω| ^ (-2 * H - 1) * Real.exp (-Δ ^ 2 * ω ^ 2)) := by
    ext ω; simp only [smoothedFbmSpectralDensity_apply, bareFbmSpectralDensity_apply]; ring
  rw [heq]; exact hint.const_mul _

private lemma two_mul_factorial_eq_ascPochhammer_half (n : ℕ) :
    ((2 * n)! : ℝ) = (ascPochhammer ℝ n).eval (1 / 2) * (n ! : ℝ) * (4 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, pow_succ]
    push_cast; rw [ih]; ring

private lemma integral_abs_rpow_mul_exp_neg_mul_sq_mul_pow {H Δ : ℝ}
    (hH₁ : -1 / 2 < H) (hH₀ : H < 0) (hΔ : 0 < Δ) (n : ℕ) :
    ∫ ω : ℝ, |ω| ^ (-2 * H - 1) * Real.exp (-Δ ^ 2 * ω ^ 2) * ω ^ (2 * n) =
      Δ ^ (2 * H - 2 * (n : ℝ)) * (ascPochhammer ℝ n).eval (-H) * Real.Gamma (-H) := by
  have heven :
      (fun ω : ℝ ↦ |ω| ^ (-2 * H - 1) * Real.exp (-Δ ^ 2 * ω ^ 2) * ω ^ (2 * n)) =
        fun ω : ℝ ↦ |ω| ^ (-2 * H - 1 + 2 * (n : ℝ)) * Real.exp (-Δ ^ 2 * |ω| ^ 2) := by
    ext ω; by_cases hω : ω = 0
    · subst hω
      have hne : -2 * H - 1 + 2 * (n : ℝ) ≠ 0 := by
        rcases n with _ | k
        · simp; linarith
        · have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; push_cast; linarith
      have hp1 : -2 * H - 1 ≠ 0 := by linarith
      rw [abs_zero, Real.zero_rpow hp1, zero_mul, zero_mul, Real.zero_rpow hne, zero_mul]
    · have habs_pos : 0 < |ω| := abs_pos.mpr hω
      have hpow2n : ω ^ (2 * n) = |ω| ^ (2 * (n : ℝ)) := by
        rw [pow_mul, ← sq_abs, ← pow_mul, ← Real.rpow_natCast |ω| (2 * n),
          Nat.cast_mul, Nat.cast_ofNat]
      rw [hpow2n, sq_abs, mul_right_comm, ← Real.rpow_add habs_pos]
  rw [heven, integral_comp_abs (f := fun x : ℝ ↦ x ^ (-2 * H - 1 + 2 * (n : ℝ)) *
    Real.exp (-Δ ^ 2 * x ^ 2))]
  have hgam := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := -2 * H - 1 + 2 * (n : ℝ))
    (b := Δ ^ 2) zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) n]) (sq_pos_of_pos hΔ)
  have hcongr : Set.EqOn
      (fun x : ℝ ↦ x ^ (-2 * H - 1 + 2 * (n : ℝ)) * Real.exp (-Δ ^ 2 * x ^ 2))
      (fun x : ℝ ↦ x ^ (-2 * H - 1 + 2 * (n : ℝ)) * Real.exp (-(Δ ^ 2) * x ^ (2 : ℝ)))
      (Set.Ioi (0 : ℝ)) := fun x _ ↦ by dsimp only; rw [Real.rpow_two]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hgam,
    show (-2 * H - 1 + 2 * (n : ℝ) + 1) / 2 = -H + (n : ℝ) by ring,
    ← Real.rpow_natCast Δ 2, ← Real.rpow_mul hΔ.le]
  have hG_ne : Real.Gamma (-H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGn : Real.Gamma (-H + (n : ℝ)) = (ascPochhammer ℝ n).eval (-H) * Real.Gamma (-H) := by
    have hdiv := Real.Gamma_add_nat_div_Gamma_eq (-H) (n := n) fun k hHk ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (div_eq_iff hG_ne).mp hdiv
  rw [Nat.cast_ofNat,
    show (2 : ℝ) * (-(-2 * H - 1 + 2 * (n : ℝ) + 1) / 2) = 2 * H - 2 * (n : ℝ) by ring,
    hGn]; ring

private lemma real_hasSum_kummerM {a b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    HasSum (fun n : ℕ ↦
      (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * x ^ n)
      (Real.kummerM a b x) := by
  have hbC : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hb n
  have hre := Complex.reCLM.hasSum (Complex.hasSum_kummerM (a : ℂ) hbC (x : ℂ))
  simp only [Complex.reCLM_apply] at hre
  rw [← Real.kummerM_def] at hre
  refine hre.congr_fun fun n ↦ ?_
  have hpoch (c : ℝ) :
      (ascPochhammer ℂ n).eval (c : ℂ) = (((ascPochhammer ℝ n).eval c : ℝ) : ℂ) := by
    induction n with
    | zero => simp
    | succ k ih => simp [ascPochhammer_succ_eval, ih]
  rw [hpoch a, hpoch b]; norm_cast

/-- Exact inverse Fourier transform of `smoothedFbmSpectralDensity`:
`(2\pi)^{-1} \int_{-\infty}^\infty K_\Delta(\omega) \cos(\omega\tau)\,d\omega = \kappa_\Delta(\tau)`
for `D > 0`, `-1 / 2 < H < 0`, and `\Delta > 0` (Eqs. (13)–(15), `\label{Komega}`,
`\label{kappaDelta1}`, `\label{KDeltaomega}`). -/
theorem inverse_fourier_smoothedFbmSpectralDensity {D H Δ : ℝ}
    (_hD : 0 < D) (hH₁ : -1 / 2 < H) (hH₀ : H < 0) (hΔ : 0 < Δ) (τ : ℝ) :
    (1 / (2 * Real.pi)) *
        ∫ ω : ℝ, smoothedFbmSpectralDensity D H Δ ω * Real.cos (ω * τ) =
      smoothedFbmAutocorr D H Δ τ := by
  let w : ℝ → ℝ := fun ω ↦ |ω| ^ (-2 * H - 1) * Real.exp (-Δ ^ 2 * ω ^ 2)
  let F : ℕ → ℝ → ℝ := fun n ω ↦ w ω * ((-1 : ℝ) ^ n * (ω * τ) ^ (2 * n) / ((2 * n)! : ℝ))
  let B : ℕ → ℝ → ℝ := fun n ω ↦ w ω * ((|ω| * |τ|) ^ (2 * n) / ((2 * n)! : ℝ))
  have hw_nn (ω : ℝ) : 0 ≤ w ω :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg ω) _) (Real.exp_pos _).le
  have hw_meas : Measurable w := by fun_prop
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    (hw_meas.mul (by fun_prop)).aestronglyMeasurable
  have h_bound (n : ℕ) : ∀ᵐ ω ∂volume, ‖F n ω‖ ≤ B n ω := .of_forall fun ω ↦ by
    dsimp only [F, B]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn ω), abs_div, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_mul, Nat.abs_cast]
  have h_sum_B : ∀ᵐ ω ∂volume, Summable (fun n : ℕ ↦ B n ω) := .of_forall fun ω ↦ by
    have hcosh : Summable (fun n : ℕ ↦ (|ω| * |τ|) ^ (2 * n) / ((2 * n)! : ℝ)) :=
      (Real.hasSum_cosh (|ω| * |τ|)).summable
    exact hcosh.mul_left (w ω)
  have h_int_B : Integrable (fun ω : ℝ ↦ ∑' n : ℕ, B n ω) := by
    have heq : (fun ω : ℝ ↦ ∑' n : ℕ, B n ω) = fun ω : ℝ ↦ w ω * Real.cosh (|ω| * |τ|) := by
      ext ω; dsimp only [B]; rw [tsum_mul_left, (Real.hasSum_cosh (|ω| * |τ|)).tsum_eq]
    rw [heq]
    have hdom := (integrable_abs_rpow_mul_exp_neg_mul_sq (p := -2 * H - 1) (b := Δ ^ 2 / 2)
      (by linarith) (by linarith) (by positivity)).const_mul (Real.exp (τ ^ 2 / (2 * Δ ^ 2)))
    refine hdom.mono' (hw_meas.mul (Real.continuous_cosh.comp (by fun_prop)).measurable
      |>.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw_nn ω) (Real.cosh_pos _).le)]
    have hcosh_le : Real.cosh (|ω| * |τ|) ≤ Real.exp (|ω| * |τ|) := by
      rw [Real.cosh_eq]
      have hle : Real.exp (-(|ω| * |τ|)) ≤ Real.exp (|ω| * |τ|) :=
        Real.exp_le_exp.mpr (by linarith [mul_nonneg (abs_nonneg ω) (abs_nonneg τ)])
      linarith
    have hquad : -Δ ^ 2 * ω ^ 2 + |ω| * |τ| ≤ τ ^ 2 / (2 * Δ ^ 2) + -(Δ ^ 2 / 2) * ω ^ 2 := by
      have hsq : 0 ≤ (Δ * |ω| - |τ| / Δ) ^ 2 / 2 := by positivity
      have hexp : (Δ * |ω| - |τ| / Δ) ^ 2 / 2 =
          Δ ^ 2 / 2 * |ω| ^ 2 - |ω| * |τ| + |τ| ^ 2 / (2 * Δ ^ 2) := by
        field_simp [hΔ.ne']; ring
      rw [hexp, sq_abs, sq_abs] at hsq; linarith
    calc w ω * Real.cosh (|ω| * |τ|)
        ≤ w ω * Real.exp (|ω| * |τ|) := mul_le_mul_of_nonneg_left hcosh_le (hw_nn ω)
      _ = |ω| ^ (-2 * H - 1) * Real.exp (-Δ ^ 2 * ω ^ 2 + |ω| * |τ|) := by
          dsimp only [w]; rw [mul_assoc, ← Real.exp_add]
      _ ≤ |ω| ^ (-2 * H - 1) * Real.exp (τ ^ 2 / (2 * Δ ^ 2) + -(Δ ^ 2 / 2) * ω ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (Real.rpow_nonneg (abs_nonneg ω) _)
      _ = Real.exp (τ ^ 2 / (2 * Δ ^ 2)) *
            (|ω| ^ (-2 * H - 1) * Real.exp (-(Δ ^ 2 / 2) * ω ^ 2)) := by
          rw [Real.exp_add]; ring
  have hsum_int := hasSum_integral_of_dominated_convergence B hF_meas h_bound h_sum_B h_int_B
    (.of_forall fun ω ↦ (Real.hasSum_cos (ω * τ)).mul_left (w ω))
  have hterm (n : ℕ) :
      (∫ ω : ℝ, F n ω) =
        Δ ^ (2 * H) * Real.Gamma (-H) *
          ((ascPochhammer ℝ n).eval (-H) / ((ascPochhammer ℝ n).eval (1 / 2) * (n ! : ℝ)) *
            (-τ ^ 2 / (4 * Δ ^ 2)) ^ n) := by
    have hpull : (fun ω : ℝ ↦ F n ω) = fun ω : ℝ ↦
        ((-1 : ℝ) ^ n * τ ^ (2 * n) / ((2 * n)! : ℝ)) * (w ω * ω ^ (2 * n)) := by
      ext ω; dsimp only [F]; rw [mul_pow]; ring
    rw [hpull, integral_const_mul,
      integral_abs_rpow_mul_exp_neg_mul_sq_mul_pow hH₁ hH₀ hΔ n,
      two_mul_factorial_eq_ascPochhammer_half n]
    have hΔ_pow : Δ ^ (2 * H - 2 * (n : ℝ)) = Δ ^ (2 * H) * ((Δ ^ 2)⁻¹) ^ n := by
      have h2n : (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
      rw [Real.rpow_sub hΔ, div_eq_mul_inv, h2n, Real.rpow_natCast, pow_mul, inv_pow]
    have hneg_pow : (-τ ^ 2 / (4 * Δ ^ 2)) ^ n =
        (-1 : ℝ) ^ n * τ ^ (2 * n) * ((4 : ℝ) ^ n)⁻¹ * ((Δ ^ 2)⁻¹) ^ n := by
      have : -τ ^ 2 / (4 * Δ ^ 2) = (-1 : ℝ) * τ ^ 2 * (4 : ℝ)⁻¹ * (Δ ^ 2)⁻¹ := by ring
      rw [this, mul_pow, mul_pow, mul_pow, ← pow_mul, inv_pow]
    rw [hΔ_pow, hneg_pow]; ring
  have hsum_kummer := real_hasSum_kummerM (a := -H) (b := 1 / 2)
    (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) (-τ ^ 2 / (4 * Δ ^ 2))
  have htotal_int :
      (∫ ω : ℝ, w ω * Real.cos (ω * τ)) =
        Δ ^ (2 * H) * Real.Gamma (-H) * Real.kummerM (-H) (1 / 2) (-τ ^ 2 / (4 * Δ ^ 2)) :=
    (hsum_int.congr_fun fun n ↦ (hterm n).symm).unique
      (hsum_kummer.mul_left (Δ ^ (2 * H) * Real.Gamma (-H)))
  have hspec : (fun ω : ℝ ↦ smoothedFbmSpectralDensity D H Δ ω * Real.cos (ω * τ)) =
      fun ω : ℝ ↦ (-2 * D * Real.sin (Real.pi * H) * Real.Gamma (2 * H + 1)) *
        (w ω * Real.cos (ω * τ)) := by
    ext ω; simp only [smoothedFbmSpectralDensity_apply, bareFbmSpectralDensity_apply, w]; ring
  rw [hspec, integral_const_mul, htotal_int, smoothedFbmAutocorr_apply,
    Real.mul_rpow zero_le_two hΔ.le]
  calc (1 / (2 * Real.pi)) * ((-2 * D * Real.sin (Real.pi * H) * Real.Gamma (2 * H + 1)) *
        (Δ ^ (2 * H) * Real.Gamma (-H) * Real.kummerM (-H) (1 / 2) (-τ ^ 2 / (4 * Δ ^ 2))))
      = ((-2 * Real.sin (Real.pi * H) * Real.Gamma (2 * H + 1) * Real.Gamma (-H)) / (2 * Real.pi)) *
          D * Δ ^ (2 * H) * Real.kummerM (-H) (1 / 2) (-τ ^ 2 / (4 * Δ ^ 2)) := by ring
    _ = ((2 : ℝ) ^ (2 * H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi) *
          D * Δ ^ (2 * H) * Real.kummerM (-H) (1 / 2) (-τ ^ 2 / (4 * Δ ^ 2)) := by
          rw [gamma_reflection_duplication_bridge hH₁ hH₀]
    _ = D * ((2 : ℝ) ^ (2 * H) * Δ ^ (2 * H)) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi *
          Real.kummerM (-H) (1 / 2) (-τ ^ 2 / (4 * Δ ^ 2)) := by ring

/-- Positive semidefiniteness of the Gaussian-smoothed extended fBm covariance kernel
`(t_1, t_2) \mapsto \kappa_\Delta(t_1 - t_2)` for `0 \le D`, `-1 / 2 < H < 0`, and `\Delta > 0`
(Section 2.2, `\label{smoothfBm}`). -/
theorem isCovarianceKernel_smoothedFbmAutocorr {D H Δ : ℝ}
    (hD : 0 ≤ D) (hH₁ : -1 / 2 < H) (hH₀ : H < 0) (hΔ : 0 < Δ) :
    ProbabilityTheory.IsCovarianceKernel (fun t₁ t₂ ↦ smoothedFbmAutocorr D H Δ (t₁ - t₂)) := by
  rcases hD.eq_or_lt with rfl | hD_pos
  · have hzero : (fun t₁ t₂ : ℝ ↦ smoothedFbmAutocorr 0 H Δ (t₁ - t₂)) = fun _ _ ↦ 0 := by
      ext t₁ t₂; simp [smoothedFbmAutocorr_apply]
    rw [hzero]; exact ProbabilityTheory.isCovarianceKernel_zero
  · let w : ℝ → ℝ := smoothedFbmSpectralDensity D H Δ
    have hw_nn (ω : ℝ) : 0 ≤ w ω :=
      smoothedFbmSpectralDensity_nonneg hD_pos.le hH₁ hH₀.le ω
    have hw_meas : Measurable w := by
      simp only [w, smoothedFbmSpectralDensity_def, bareFbmSpectralDensity_def]; fun_prop
    have hw_int : Integrable w := integrable_smoothedFbmSpectralDensity hD_pos hH₁ hH₀ hΔ
    let s : ℝ → ℝ := fun ω ↦ Real.sqrt (w ω)
    have hs_meas : Measurable s := Real.continuous_sqrt.measurable.comp hw_meas
    let f₁ : ℝ → ℝ → ℝ := fun t ω ↦ s ω * Real.cos (ω * t)
    let f₂ : ℝ → ℝ → ℝ := fun t ω ↦ s ω * Real.sin (ω * t)
    have hf₁_meas (t : ℝ) : Measurable (f₁ t) :=
      hs_meas.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const)).measurable
    have hf₂_meas (t : ℝ) : Measurable (f₂ t) :=
      hs_meas.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const)).measurable
    have hf₁_memLp (t : ℝ) : MemLp (f₁ t) 2 volume := by
      rw [memLp_two_iff_integrable_sq (hf₁_meas t).aestronglyMeasurable]
      refine hw_int.mono'
        ((hf₁_meas t).pow measurable_const).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      have hsq : f₁ t ω ^ 2 = w ω * Real.cos (ω * t) ^ 2 := by
        dsimp only [f₁, s]; rw [mul_pow, Real.sq_sqrt (hw_nn ω)]
      rw [Real.norm_of_nonneg (sq_nonneg _), hsq]
      exact mul_le_of_le_one_right (hw_nn ω) (Real.cos_sq_le_one _)
    have hf₂_memLp (t : ℝ) : MemLp (f₂ t) 2 volume := by
      rw [memLp_two_iff_integrable_sq (hf₂_meas t).aestronglyMeasurable]
      refine hw_int.mono'
        ((hf₂_meas t).pow measurable_const).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      have hsq : f₂ t ω ^ 2 = w ω * Real.sin (ω * t) ^ 2 := by
        dsimp only [f₂, s]; rw [mul_pow, Real.sq_sqrt (hw_nn ω)]
      rw [Real.norm_of_nonneg (sq_nonneg _), hsq]
      exact mul_le_of_le_one_right (hw_nn ω) (Real.sin_sq_le_one _)
    let φ₁ : ℝ → Lp ℝ 2 volume := fun t ↦ (hf₁_memLp t).toLp (f₁ t)
    let φ₂ : ℝ → Lp ℝ 2 volume := fun t ↦ (hf₂_memLp t).toLp (f₂ t)
    have hinner₁ (t₁ t₂ : ℝ) : inner ℝ (φ₁ t₁) (φ₁ t₂) = ∫ ω : ℝ, f₁ t₁ ω * f₁ t₂ ω := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(hf₁_memLp t₁).coeFn_toLp, (hf₁_memLp t₂).coeFn_toLp] with ω h1 h2
      rw [h1, h2, RCLike.inner_apply (𝕜 := ℝ), conj_trivial, mul_comm]
    have hinner₂ (t₁ t₂ : ℝ) : inner ℝ (φ₂ t₁) (φ₂ t₂) = ∫ ω : ℝ, f₂ t₁ ω * f₂ t₂ ω := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(hf₂_memLp t₁).coeFn_toLp, (hf₂_memLp t₂).coeFn_toLp] with ω h1 h2
      rw [h1, h2, RCLike.inner_apply (𝕜 := ℝ), conj_trivial, mul_comm]
    have hker_eq : (fun t₁ t₂ : ℝ ↦ smoothedFbmAutocorr D H Δ (t₁ - t₂)) =
        fun t₁ t₂ : ℝ ↦ (1 / (2 * Real.pi)) *
          (inner ℝ (φ₁ t₁) (φ₁ t₂) + inner ℝ (φ₂ t₁) (φ₂ t₂)) := by
      ext t₁ t₂
      have hsum_int :
          (∫ ω : ℝ, f₁ t₁ ω * f₁ t₂ ω) + (∫ ω : ℝ, f₂ t₁ ω * f₂ t₂ ω) =
            ∫ ω : ℝ, (f₁ t₁ ω * f₁ t₂ ω + f₂ t₁ ω * f₂ t₂ ω) :=
        (integral_add ((hf₁_memLp t₁).integrable_mul (hf₁_memLp t₂))
          ((hf₂_memLp t₁).integrable_mul (hf₂_memLp t₂))).symm
      rw [← inverse_fourier_smoothedFbmSpectralDensity hD_pos hH₁ hH₀ hΔ (t₁ - t₂),
        hinner₁ t₁ t₂, hinner₂ t₁ t₂, hsum_int]
      congr 1; refine integral_congr_ae (.of_forall fun ω ↦ ?_); dsimp only [f₁, f₂, s, w]
      have hsq : Real.sqrt (w ω) * Real.sqrt (w ω) = w ω := Real.mul_self_sqrt (hw_nn ω)
      have hcos : Real.cos (ω * (t₁ - t₂)) =
          Real.cos (ω * t₁) * Real.cos (ω * t₂) + Real.sin (ω * t₁) * Real.sin (ω * t₂) := by
        rw [mul_sub, Real.cos_sub]
      rw [hcos]
      calc w ω * (Real.cos (ω * t₁) * Real.cos (ω * t₂) + Real.sin (ω * t₁) * Real.sin (ω * t₂))
          = (Real.sqrt (w ω) * Real.sqrt (w ω)) *
              (Real.cos (ω * t₁) * Real.cos (ω * t₂) + Real.sin (ω * t₁) * Real.sin (ω * t₂)) := by
              rw [hsq]
        _ = Real.sqrt (w ω) * Real.cos (ω * t₁) * (Real.sqrt (w ω) * Real.cos (ω * t₂)) +
              Real.sqrt (w ω) * Real.sin (ω * t₁) * (Real.sqrt (w ω) * Real.sin (ω * t₂)) := by
              ring
    rw [hker_eq]
    exact ((ProbabilityTheory.isCovarianceKernel_inner φ₁).add
      (ProbabilityTheory.isCovarianceKernel_inner φ₂)).smul (by positivity)

/-! ### Direct Double Gaussian-Filter Convolution Identity -/

private lemma integral_gaussianFilter_mul_exp_neg_mul_sq {Δ s c : ℝ} (hΔ : 0 < Δ) (hs : 0 ≤ s) :
    ∫ u : ℝ, gaussianFilter Δ u * Real.exp (-s * (u - c) ^ 2) =
      (1 + 2 * Δ ^ 2 * s) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-s * c ^ 2 / (1 + 2 * Δ ^ 2 * s)) := by
  let α : ℝ := 1 / (2 * Δ ^ 2) + s
  have hα : 0 < α := by dsimp only [α]; positivity
  let μ : ℝ := s * c / α
  have h1s : 0 < 1 + 2 * Δ ^ 2 * s := by positivity
  have hα_eq : α = (1 + 2 * Δ ^ 2 * s) / (2 * Δ ^ 2) := by
    dsimp only [α]; field_simp [hΔ.ne']
  have hquad (u : ℝ) :
      -u ^ 2 / (2 * Δ ^ 2) + (-s * (u - c) ^ 2) =
        -s * c ^ 2 / (1 + 2 * Δ ^ 2 * s) + (-α * (u - μ) ^ 2) := by
    dsimp only [μ]; rw [hα_eq]; field_simp [hΔ.ne', h1s.ne']; ring
  have hcongr :
      (fun u : ℝ ↦ gaussianFilter Δ u * Real.exp (-s * (u - c) ^ 2)) =
        fun u : ℝ ↦
          ((Real.sqrt (2 * Real.pi * Δ ^ 2))⁻¹ * Real.exp (-s * c ^ 2 / (1 + 2 * Δ ^ 2 * s))) *
            Real.exp (-α * (u - μ) ^ 2) := by
    ext u
    rw [gaussianFilter_apply, div_eq_inv_mul, mul_assoc, ← Real.exp_add, hquad u, Real.exp_add]
    ring
  rw [hcongr, integral_const_mul,
    integral_sub_right_eq_self (fun v : ℝ ↦ Real.exp (-α * v ^ 2)) μ,
    integral_gaussian α]
  have hsqrt_prod :
      (Real.sqrt (2 * Real.pi * Δ ^ 2))⁻¹ * Real.sqrt (Real.pi / α) =
        (1 + 2 * Δ ^ 2 * s) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
      Real.rpow_neg h1s.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
    congr 1; rw [hα_eq]; field_simp [hΔ.ne', h1s.ne', Real.pi_ne_zero]
  calc (Real.sqrt (2 * Real.pi * Δ ^ 2))⁻¹ * Real.exp (-s * c ^ 2 / (1 + 2 * Δ ^ 2 * s)) *
        Real.sqrt (Real.pi / α)
      = ((Real.sqrt (2 * Real.pi * Δ ^ 2))⁻¹ * Real.sqrt (Real.pi / α)) *
          Real.exp (-s * c ^ 2 / (1 + 2 * Δ ^ 2 * s)) := by ring
    _ = _ := by rw [hsqrt_prod]

private lemma integrable_gaussianFilter_mul_exp_neg_mul_sq {Δ s c : ℝ} (hΔ : 0 < Δ) (hs : 0 ≤ s) :
    Integrable (fun u : ℝ ↦ gaussianFilter Δ u * Real.exp (-s * (u - c) ^ 2)) := by
  have hint : Integrable (fun u : ℝ ↦
      (Real.sqrt (2 * Real.pi * Δ ^ 2))⁻¹ * Real.exp (-(1 / (2 * Δ ^ 2)) * u ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hmeas : Measurable (fun u : ℝ ↦ gaussianFilter Δ u * Real.exp (-s * (u - c) ^ 2)) := by
    simp only [gaussianFilter_def]; fun_prop
  refine hint.mono' hmeas.aestronglyMeasurable (.of_forall fun u ↦ ?_)
  have hexp_le : Real.exp (-s * (u - c) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (sq_nonneg _))
  rw [Real.norm_of_nonneg (mul_nonneg (gaussianFilter_pos hΔ u).le (Real.exp_pos _).le),
    gaussianFilter_apply, div_eq_inv_mul,
    show -u ^ 2 / (2 * Δ ^ 2) = -(1 / (2 * Δ ^ 2)) * u ^ 2 by ring]
  exact mul_le_of_le_one_right (by positivity) hexp_le

private lemma rpow_two_mul_eq_laplace_integral {H a : ℝ} (hH₀ : H < 0) (ha : a ≠ 0) :
    |a| ^ (2 * H) =
      (Real.Gamma (-H))⁻¹ * ∫ s in Set.Ioi (0 : ℝ), s ^ (-H - 1) * Real.exp (-s * a ^ 2) := by
  have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := -H) (r := a ^ 2)
    (by linarith) (sq_pos_of_ne_zero ha)
  have hcongr : Set.EqOn
      (fun s : ℝ ↦ s ^ (-H - 1) * Real.exp (-s * a ^ 2))
      (fun s : ℝ ↦ s ^ (-H - 1) * Real.exp (-(a ^ 2 * s)))
      (Set.Ioi (0 : ℝ)) := fun s _ ↦ by ring_nf
  have hG_ne : Real.Gamma (-H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpow : (1 / a ^ 2) ^ (-H) = |a| ^ (2 * H) := by
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    rw [one_div, Real.inv_rpow ha2.le, ← Real.rpow_neg ha2.le, neg_neg, ← sq_abs,
      ← Real.rpow_natCast |a| 2, ← Real.rpow_mul (abs_nonneg a)]
    congr 1
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hgam, hpow,
    mul_comm (|a| ^ (2 * H)), inv_mul_cancel_left₀ hG_ne]

private lemma integral_rpow_mul_one_add_rpow_mul_exp {H c : ℝ}
    (hH₁ : -1 / 2 < H) (hH₀ : H < 0) (hc : 0 ≤ c) :
    (∫ u in Set.Ioi (0 : ℝ),
        u ^ (-H - 1) * (1 + u) ^ (-(1 / 2 : ℝ)) * Real.exp (-c * (u / (1 + u)))) =
      (Real.Gamma (-H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi) *
        Real.kummerM (-H) (1 / 2) (-c) := by
  let ψ : ℝ → ℝ := fun t ↦ t / (1 - t)
  let g : ℝ → ℝ := fun u ↦ u ^ (-H - 1) * (1 + u) ^ (-(1 / 2 : ℝ)) * Real.exp (-c * (u / (1 + u)))
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt ψ (((1 - t) ^ 2)⁻¹) (Set.Ioo (0 : ℝ) 1) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
    refine ((hasDerivAt_id t).div
      ((hasDerivAt_id t).const_sub 1) h1t).hasDerivWithinAt.congr_deriv ?_
    simp only [id_eq]; field_simp [h1t]; ring
  have hinj : Set.InjOn ψ (Set.Ioo (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ heq; dsimp only [ψ] at heq
    rw [div_eq_div_iff (sub_ne_zero.mpr ht₁.2.ne') (sub_ne_zero.mpr ht₂.2.ne')] at heq; linarith
  have himg : ψ '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi, ψ]; constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; exact div_pos ht0 (sub_pos.mpr ht1)
    · intro hu
      refine ⟨u / (1 + u),
        ⟨div_pos hu (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      field_simp [(by linarith : 1 + u ≠ 0)]; ring
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj g
  rw [himg] at hchg
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ |((1 - t) ^ 2)⁻¹| • g (ψ t))
      (fun t : ℝ ↦ Real.exp (-c * t) * t ^ (-H - 1) * (1 - t) ^ ((1 / 2 - (-H)) - 1))
      (Set.Ioo (0 : ℝ) 1) := by
    intro t ht
    have h1t_ne : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    have hdiv : ψ t / (1 + ψ t) = t := by dsimp only [ψ]; field_simp [h1t_ne]; ring
    have hbeta := TauCeti.abs_deriv_smul_one_add_rpow (a := -H) (b := H + 1 / 2) ht.2
    rw [show -(-H + (H + 1 / 2)) = -(1 / 2 : ℝ) by ring,
      show H + 1 / 2 - 1 = (1 / 2 - (-H)) - 1 by ring] at hbeta
    dsimp only [g]; rw [hdiv]
    calc |((1 - t) ^ 2)⁻¹| •
          ((ψ t) ^ (-H - 1) * (1 + ψ t) ^ (-(1 / 2 : ℝ)) * Real.exp (-c * t))
        = (|((1 - t) ^ 2)⁻¹| • ((ψ t) ^ (-H - 1) * (1 + ψ t) ^ (-(1 / 2 : ℝ)))) *
            Real.exp (-c * t) := by simp [smul_eq_mul]; ring
      _ = (t ^ (-H - 1) * (1 - t) ^ ((1 / 2 - (-H)) - 1)) * Real.exp (-c * t) := by rw [hbeta]
      _ = Real.exp (-c * t) * t ^ (-H - 1) * (1 - t) ^ ((1 / 2 - (-H)) - 1) := by ring
  rw [hchg, setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have heuler := Real.kummerM_eq_euler_integral (a := -H) (b := 1 / 2)
    (by linarith) (by linarith) (-c)
  have hG_ne : Real.Gamma (-H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2_ne : Real.Gamma (H + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hden : (H * 2 + 1) / 2 ≠ 0 := by linarith
  have _ := hc
  rw [heuler, Real.Gamma_one_half_eq, show (1 / 2 : ℝ) - (-H) = H + 1 / 2 by ring,
    show (H + 1 / 2) - 1 = H - 1 / 2 by ring]
  have hG_half_ne : Real.Gamma ((H * 2 + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hG_ne, hG2_ne, hG_half_ne, Real.sqrt_ne_zero'.mpr Real.pi_pos, hden]

/-- Equivalence between the double Gaussian-filter convolution of `bareFbmAutocorr` and
`smoothedFbmAutocorr D H \Delta (t_1 - t_2)` for `D > 0`, `-1 / 2 < H < 0`, and `\Delta > 0`
(Eq. (11) = Eq. (14), `\label{kappaDelta}`, `\label{kappaDelta1}`). -/
theorem integral_gaussianFilter_double_bareFbmAutocorr {D H Δ : ℝ}
    (_hD : 0 < D) (hH₁ : -1 / 2 < H) (hH₀ : H < 0) (hΔ : 0 < Δ) (t₁ t₂ : ℝ) :
    ∫ τ₁ : ℝ, ∫ τ₂ : ℝ,
      gaussianFilter Δ (t₁ - τ₁) * gaussianFilter Δ (t₂ - τ₂) * bareFbmAutocorr D H τ₁ τ₂ =
    smoothedFbmAutocorr D H Δ (t₁ - t₂) := by
  let τ : ℝ := t₁ - t₂
  have hshift :
      (∫ τ₁ : ℝ, ∫ τ₂ : ℝ,
        gaussianFilter Δ (t₁ - τ₁) * gaussianFilter Δ (t₂ - τ₂) * bareFbmAutocorr D H τ₁ τ₂) =
      D * ∫ u₁ : ℝ, ∫ u₂ : ℝ,
        gaussianFilter Δ u₁ * gaussianFilter Δ u₂ * |τ - (u₁ - u₂)| ^ (2 * H) := by
    have h1 :
        (∫ τ₁ : ℝ, ∫ τ₂ : ℝ,
          gaussianFilter Δ (t₁ - τ₁) * gaussianFilter Δ (t₂ - τ₂) * bareFbmAutocorr D H τ₁ τ₂) =
        ∫ u₁ : ℝ, ∫ u₂ : ℝ,
          gaussianFilter Δ u₁ * gaussianFilter Δ u₂ *
            bareFbmAutocorr D H (t₁ - u₁) (t₂ - u₂) := by
      have hshift₁ := integral_sub_left_eq_self
        (fun u₁ : ℝ ↦ ∫ τ₂ : ℝ, gaussianFilter Δ u₁ * gaussianFilter Δ (t₂ - τ₂) *
          bareFbmAutocorr D H (t₁ - u₁) τ₂)
        volume t₁
      simp only [sub_sub_cancel] at hshift₁
      refine hshift₁.trans (integral_congr_ae (.of_forall fun u₁ ↦ ?_))
      have hinner := integral_sub_left_eq_self
        (fun u₂ : ℝ ↦ gaussianFilter Δ u₁ * gaussianFilter Δ u₂ *
          bareFbmAutocorr D H (t₁ - u₁) (t₂ - u₂))
        volume t₂
      simp only [sub_sub_cancel] at hinner; exact hinner
    have h2 :
        (∫ u₁ : ℝ, ∫ u₂ : ℝ,
          gaussianFilter Δ u₁ * gaussianFilter Δ u₂ *
            bareFbmAutocorr D H (t₁ - u₁) (t₂ - u₂)) =
        ∫ u₁ : ℝ, D * ∫ u₂ : ℝ,
          gaussianFilter Δ u₁ * gaussianFilter Δ u₂ * |τ - (u₁ - u₂)| ^ (2 * H) := by
      refine integral_congr_ae (.of_forall fun u₁ ↦ ?_); dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun u₂ ↦ ?_); dsimp only
      rw [bareFbmAutocorr_apply,
        show |(t₁ - u₁) - (t₂ - u₂)| = |τ - (u₁ - u₂)| by dsimp only [τ]; congr 1; ring]
      ring
    rw [h1, h2, integral_const_mul]
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p s ↦ gaussianFilter Δ p.1 * gaussianFilter Δ p.2 *
    (s ^ (-H - 1) * Real.exp (-s * (τ - (p.1 - p.2)) ^ 2))
  have hF_meas : Measurable (Function.uncurry F) := by
    simp only [F, gaussianFilter_def]; fun_prop
  have hF_pos_nn {p : ℝ × ℝ} {s : ℝ} (hs : 0 < s) : 0 ≤ F p s :=
    mul_nonneg (mul_nonneg (gaussianFilter_pos hΔ p.1).le (gaussianFilter_pos hΔ p.2).le)
      (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)
  let g : ℝ → ℝ := fun s ↦
    s ^ (-H - 1) * (1 + 4 * Δ ^ 2 * s) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-s * τ ^ 2 / (1 + 4 * Δ ^ 2 * s))
  have h_inner_p (s : ℝ) (hs : 0 < s) :
      Integrable (fun p : ℝ × ℝ ↦ F p s) μ ∧ ∫ p : ℝ × ℝ, F p s ∂μ = g s := by
    have hinner_u₁ (u₁ : ℝ) :
        Integrable (fun u₂ : ℝ ↦ F (u₁, u₂) s) volume ∧
          (∫ u₂ : ℝ, F (u₁, u₂) s) =
            gaussianFilter Δ u₁ *
              (s ^ (-H - 1) * (1 + 2 * Δ ^ 2 * s) ^ (-(1 / 2 : ℝ)) *
                Real.exp (-s * (u₁ - τ) ^ 2 / (1 + 2 * Δ ^ 2 * s))) := by
      have heq : (fun u₂ : ℝ ↦ F (u₁, u₂) s) = fun u₂ : ℝ ↦
          (gaussianFilter Δ u₁ * s ^ (-H - 1)) *
            (gaussianFilter Δ u₂ * Real.exp (-s * (u₂ - (u₁ - τ)) ^ 2)) := by
        ext u₂; dsimp only [F]; rw [show (τ - (u₁ - u₂)) ^ 2 = (u₂ - (u₁ - τ)) ^ 2 by ring]; ring
      rw [heq]
      refine ⟨(integrable_gaussianFilter_mul_exp_neg_mul_sq hΔ hs.le).const_mul _, ?_⟩
      rw [integral_const_mul, integral_gaussianFilter_mul_exp_neg_mul_sq hΔ hs.le]; ring
    let s' : ℝ := s / (1 + 2 * Δ ^ 2 * s)
    have h1_2s : 0 < 1 + 2 * Δ ^ 2 * s := by positivity
    have h1_4s : 0 < 1 + 4 * Δ ^ 2 * s := by positivity
    have hs' : 0 ≤ s' := div_nonneg hs.le h1_2s.le
    have h1_2s' : 1 + 2 * Δ ^ 2 * s' = (1 + 4 * Δ ^ 2 * s) / (1 + 2 * Δ ^ 2 * s) := by
      dsimp only [s']; field_simp [h1_2s.ne']; ring
    have hs'_term : s' * τ ^ 2 / (1 + 2 * Δ ^ 2 * s') = s * τ ^ 2 / (1 + 4 * Δ ^ 2 * s) := by
      rw [h1_2s']; dsimp only [s']; field_simp [h1_2s.ne', h1_4s.ne']
    have hpow_prod :
        (1 + 2 * Δ ^ 2 * s) ^ (-(1 / 2 : ℝ)) * (1 + 2 * Δ ^ 2 * s') ^ (-(1 / 2 : ℝ)) =
          (1 + 4 * Δ ^ 2 * s) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.mul_rpow h1_2s.le (by positivity), h1_2s', mul_div_cancel₀ _ h1_2s.ne']
    have houter_u₁ :
        Integrable (fun u₁ : ℝ ↦ ∫ u₂ : ℝ, F (u₁, u₂) s) volume ∧
          (∫ u₁ : ℝ, ∫ u₂ : ℝ, F (u₁, u₂) s) = g s := by
      have heq : (fun u₁ : ℝ ↦ ∫ u₂ : ℝ, F (u₁, u₂) s) = fun u₁ : ℝ ↦
          (s ^ (-H - 1) * (1 + 2 * Δ ^ 2 * s) ^ (-(1 / 2 : ℝ))) *
            (gaussianFilter Δ u₁ * Real.exp (-s' * (u₁ - τ) ^ 2)) := by
        ext u₁; rw [(hinner_u₁ u₁).2]; dsimp only [s']; ring_nf
      rw [heq]
      refine ⟨(integrable_gaussianFilter_mul_exp_neg_mul_sq hΔ hs').const_mul _, ?_⟩
      rw [integral_const_mul, integral_gaussianFilter_mul_exp_neg_mul_sq hΔ hs']
      calc s ^ (-H - 1) * (1 + 2 * Δ ^ 2 * s) ^ (-(1 / 2 : ℝ)) *
            ((1 + 2 * Δ ^ 2 * s') ^ (-(1 / 2 : ℝ)) * Real.exp (-s' * τ ^ 2 / (1 + 2 * Δ ^ 2 * s')))
          = s ^ (-H - 1) *
              ((1 + 2 * Δ ^ 2 * s) ^ (-(1 / 2 : ℝ)) * (1 + 2 * Δ ^ 2 * s') ^ (-(1 / 2 : ℝ))) *
              Real.exp (-s' * τ ^ 2 / (1 + 2 * Δ ^ 2 * s')) := by ring
        _ = g s := by
              rw [hpow_prod, show -s' * τ ^ 2 / (1 + 2 * Δ ^ 2 * s') =
                s' * τ ^ 2 / (1 + 2 * Δ ^ 2 * s') * (-1) by ring, hs'_term]
              dsimp only [g]; ring_nf
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦ F p s) μ := by
      have hmeas_s : Measurable (Function.uncurry fun u₁ u₂ : ℝ ↦ F (u₁, u₂) s) := by
        simp only [F, gaussianFilter_def]; fun_prop
      rw [show (fun p : ℝ × ℝ ↦ F p s) = Function.uncurry fun u₁ u₂ : ℝ ↦ F (u₁, u₂) s by rfl,
        integrable_prod_iff hmeas_s.aestronglyMeasurable]
      refine ⟨.of_forall fun u₁ ↦ (hinner_u₁ u₁).1, ?_⟩
      refine houter_u₁.1.congr (.of_forall fun u₁ ↦ ?_)
      dsimp only [Function.uncurry]
      exact integral_congr_ae (.of_forall fun u₂ ↦ (Real.norm_of_nonneg (hF_pos_nn hs)).symm)
    exact ⟨hint_prod, (integral_prod (fun p : ℝ × ℝ ↦ F p s) hint_prod).trans houter_u₁.2⟩
  have hg_int : Integrable g ν := by
    have hg_meas : Measurable g := by dsimp only [g]; fun_prop
    have hdom_Ioc : IntegrableOn (fun s : ℝ ↦ s ^ (-H - 1)) (Set.Ioc (0 : ℝ) 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := -H - 1) (t := 1) zero_lt_one).mpr
        (by linarith)).congr_set_ae Ioo_ae_eq_Ioc.symm
    have hdom_Ioi : IntegrableOn
        (fun s : ℝ ↦ (4 * Δ ^ 2) ^ (-(1 / 2 : ℝ)) * s ^ (-H - 3 / 2)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -H - 3 / 2 < -1) zero_lt_one).const_mul _
    have hdom : IntegrableOn
        (fun s : ℝ ↦ if s ≤ 1 then s ^ (-H - 1)
          else (4 * Δ ^ 2) ^ (-(1 / 2 : ℝ)) * s ^ (-H - 3 / 2))
        (Set.Ioi (0 : ℝ)) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact IntegrableOn.union
        (hdom_Ioc.congr_fun (fun s hs ↦ by simp [hs.2]) measurableSet_Ioc)
        (hdom_Ioi.congr_fun (fun s hs ↦ by simp [not_le.mpr hs]) measurableSet_Ioi)
    refine hdom.mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs_pos : 0 < s := hs
    have h1_4s : 0 < 1 + 4 * Δ ^ 2 * s := by positivity
    rw [Real.norm_of_nonneg (by dsimp only [g]; positivity)]
    have hexp_le : Real.exp (-s * τ ^ 2 / (1 + 4 * Δ ^ 2 * s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg τ]) h1_4s.le)
    have hg_le1 : g s ≤ s ^ (-H - 1) * (1 + 4 * Δ ^ 2 * s) ^ (-(1 / 2 : ℝ)) :=
      mul_le_of_le_one_right (by positivity) hexp_le
    by_cases hs1 : s ≤ 1
    · simp only [hs1, ↓reduceIte]
      exact hg_le1.trans (mul_le_of_le_one_right (Real.rpow_nonneg hs_pos.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos
          (by linarith [mul_pos (by positivity : 0 < 4 * Δ ^ 2) hs_pos]) (by norm_num)))
    · simp only [hs1, ↓reduceIte]
      have hrpow_le : (1 + 4 * Δ ^ 2 * s) ^ (-(1 / 2 : ℝ)) ≤
          (4 * Δ ^ 2) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.mul_rpow (by positivity) hs_pos.le]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      calc g s ≤ s ^ (-H - 1) * (1 + 4 * Δ ^ 2 * s) ^ (-(1 / 2 : ℝ)) := hg_le1
        _ ≤ s ^ (-H - 1) * ((4 * Δ ^ 2) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg hs_pos.le _)
        _ = (4 * Δ ^ 2) ^ (-(1 / 2 : ℝ)) * (s ^ (-H - 1) * s ^ (-(1 / 2 : ℝ))) := by ring
        _ = (4 * Δ ^ 2) ^ (-(1 / 2 : ℝ)) * s ^ (-H - 3 / 2) := by
            rw [← Real.rpow_add hs_pos]; congr 2; ring
  have hF_swap_meas : Measurable (Function.uncurry (Function.swap F)) := by
    simp only [F, gaussianFilter_def]; fun_prop
  have hF_int : Integrable (Function.uncurry F) (μ.prod ν) := by
    rw [← integrable_swap_iff,
      show Function.uncurry F ∘ Prod.swap = Function.uncurry (Function.swap F) by
        ext ⟨s, p⟩; rfl,
      integrable_prod_iff hF_swap_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (h_inner_p s hs).1
    · refine hg_int.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      dsimp only [Function.uncurry, Function.swap]
      have hnorm : (∫ p : ℝ × ℝ, ‖F p s‖ ∂μ) = ∫ p : ℝ × ℝ, F p s ∂μ :=
        integral_congr_ae (.of_forall fun p ↦ Real.norm_of_nonneg (hF_pos_nn hs))
      rw [hnorm, (h_inner_p s hs).2]
  have hae_ne : ∀ᵐ p : ℝ × ℝ ∂μ, p.1 - p.2 ≠ τ := by
    rw [ae_iff]
    have hset : {p : ℝ × ℝ | ¬ p.1 - p.2 ≠ τ} = {p : ℝ × ℝ | p.1 - p.2 = τ} := by ext p; simp
    rw [hset, Measure.prod_apply (measurableSet_eq_fun (by fun_prop) measurable_const)]
    refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun u₁ ↦ ?_)
    have hslice : Prod.mk u₁ ⁻¹' {p : ℝ × ℝ | p.1 - p.2 = τ} = {u₁ - τ} := by
      ext u₂
      change u₁ - u₂ = τ ↔ u₂ = u₁ - τ
      constructor <;> intro h <;> linarith
    change volume (Prod.mk u₁ ⁻¹' {p : ℝ × ℝ | p.1 - p.2 = τ}) = 0
    rw [hslice, volume_singleton]
  have h_inner_s : ∀ᵐ p : ℝ × ℝ ∂μ, (∫ s : ℝ, F p s ∂ν) =
      Real.Gamma (-H) *
        (gaussianFilter Δ p.1 * gaussianFilter Δ p.2 * |τ - (p.1 - p.2)| ^ (2 * H)) := by
    filter_upwards [hae_ne] with p hp
    have ha_ne : τ - (p.1 - p.2) ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
    have hpull : (fun s : ℝ ↦ F p s) = fun s : ℝ ↦
        (gaussianFilter Δ p.1 * gaussianFilter Δ p.2) *
          (s ^ (-H - 1) * Real.exp (-s * (τ - (p.1 - p.2)) ^ 2)) := by
      ext s; dsimp only [F]
    rw [hpull, integral_const_mul]
    have hG_ne : Real.Gamma (-H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hlap :
        (∫ s : ℝ, s ^ (-H - 1) * Real.exp (-s * (τ - (p.1 - p.2)) ^ 2) ∂ν) =
          Real.Gamma (-H) * |τ - (p.1 - p.2)| ^ (2 * H) := by
      rw [rpow_two_mul_eq_laplace_integral hH₀ ha_ne, mul_inv_cancel_left₀ hG_ne]
    rw [hlap]; ring
  have hswap := integral_integral_swap hF_int
  have hleft_eq :
      (∫ p : ℝ × ℝ, ∫ s : ℝ, F p s ∂ν ∂μ) =
        Real.Gamma (-H) *
          ∫ u₁ : ℝ, ∫ u₂ : ℝ,
            gaussianFilter Δ u₁ * gaussianFilter Δ u₂ * |τ - (u₁ - u₂)| ^ (2 * H) := by
    rw [integral_congr_ae h_inner_s, integral_const_mul]; congr 1
    have hint_p : Integrable
        (fun p : ℝ × ℝ ↦ gaussianFilter Δ p.1 * gaussianFilter Δ p.2 * |τ - (p.1 - p.2)| ^ (2 * H))
        μ := by
      refine (hF_int.integral_prod_left.const_mul (Real.Gamma (-H))⁻¹).congr ?_
      filter_upwards [h_inner_s] with p hp
      dsimp only [Function.uncurry]
      rw [hp, ← mul_assoc, inv_mul_cancel₀ (Real.Gamma_pos_of_pos (by linarith)).ne', one_mul]
    exact integral_prod _ hint_p
  have hright_eq :
      (∫ s : ℝ, ∫ p : ℝ × ℝ, F p s ∂μ ∂ν) =
        (4 * Δ ^ 2) ^ H * (Real.Gamma (-H) * Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi) *
          Real.kummerM (-H) (1 / 2) (-τ ^ 2 / (4 * Δ ^ 2)) := by
    have hcongr : (∫ s : ℝ, ∫ p : ℝ × ℝ, F p s ∂μ ∂ν) = ∫ s in Set.Ioi (0 : ℝ), g s := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (h_inner_p s hs).2
    rw [hcongr]
    let c : ℝ := τ ^ 2 / (4 * Δ ^ 2)
    have h4Δ : 0 < 4 * Δ ^ 2 := by positivity
    have hcomp := integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ u ^ (-H - 1) * (1 + u) ^ (-(1 / 2 : ℝ)) * Real.exp (-c * (u / (1 + u))))
      0 h4Δ
    rw [mul_zero, smul_eq_mul] at hcomp
    have hscale_fn : Set.EqOn
        (fun s : ℝ ↦
          (4 * Δ ^ 2 * s) ^ (-H - 1) * (1 + 4 * Δ ^ 2 * s) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-c * (4 * Δ ^ 2 * s / (1 + 4 * Δ ^ 2 * s))))
        (fun s : ℝ ↦ (4 * Δ ^ 2) ^ (-H - 1) * g s)
        (Set.Ioi (0 : ℝ)) := by
      intro s hs; dsimp only; rw [Real.mul_rpow h4Δ.le (le_of_lt hs)]
      have harg : -c * (4 * Δ ^ 2 * s / (1 + 4 * Δ ^ 2 * s)) =
          -s * τ ^ 2 / (1 + 4 * Δ ^ 2 * s) := by dsimp only [c]; field_simp [h4Δ.ne']
      rw [harg]; dsimp only [g]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hscale_fn, integral_const_mul] at hcomp
    have hmul := congrArg ((4 * Δ ^ 2) * ·) hcomp
    field_simp [h4Δ.ne'] at hmul
    have hpowH : (4 * Δ ^ 2) * (4 * Δ ^ 2) ^ (-H - 1) = (4 * Δ ^ 2) ^ (-H) := by
      rw [← Real.rpow_one_add' h4Δ.le (by linarith : (1 : ℝ) + (-H - 1) ≠ 0)]; congr 2; ring
    rw [hpowH] at hmul
    have hinvH : ((4 * Δ ^ 2) ^ (-H))⁻¹ = (4 * Δ ^ 2) ^ H := by rw [Real.rpow_neg h4Δ.le, inv_inv]
    have hg_eq : (∫ s in Set.Ioi (0 : ℝ), g s) =
        (4 * Δ ^ 2) ^ H *
          ∫ u in Set.Ioi (0 : ℝ),
            u ^ (-H - 1) * (1 + u) ^ (-(1 / 2 : ℝ)) * Real.exp (-c * (u / (1 + u))) := by
      rw [← hinvH]; field_simp [(Real.rpow_pos_of_pos h4Δ (-H)).ne'] at hmul ⊢
      convert hmul using 2; ext x; ring_nf
    rw [hg_eq, integral_rpow_mul_one_add_rpow_mul_exp hH₁ hH₀ (by dsimp only [c]; positivity)]
    dsimp only [c]; rw [neg_div]; ring
  rw [hleft_eq, hright_eq] at hswap
  have hG_ne : Real.Gamma (-H) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hdbl :
      (∫ u₁ : ℝ, ∫ u₂ : ℝ,
        gaussianFilter Δ u₁ * gaussianFilter Δ u₂ * |τ - (u₁ - u₂)| ^ (2 * H)) =
      (4 * Δ ^ 2) ^ H * (Real.Gamma (H + 1 / 2) / Real.sqrt Real.pi) *
        Real.kummerM (-H) (1 / 2) (-τ ^ 2 / (4 * Δ ^ 2)) := by
    field_simp [hG_ne] at hswap ⊢; linarith
  have h4pow : (4 * Δ ^ 2) ^ H = (2 * Δ) ^ (2 * H) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [Real.mul_rpow (by norm_num) (sq_nonneg Δ), h4,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast Δ 2, ← Real.rpow_mul hΔ.le,
      Real.mul_rpow zero_le_two hΔ.le]
    congr 2
  rw [hshift, hdbl, h4pow, smoothedFbmAutocorr_apply]; dsimp only [τ]; ring

end Papers.arxiv_2507_05977

end
