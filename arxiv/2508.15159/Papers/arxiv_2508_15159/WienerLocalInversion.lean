module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Ramabadran, Johannes van Vliet,
   "Spectrality of Product Sets with a Perturbed Interval Factor", arXiv:2508.15159,
   https://arxiv.org/abs/2508.15159. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2508_15159.NearIntervalOverlap

import PaperLib.Analysis.Convolution.Titchmarsh.InitialZero
import PaperLib.Analysis.Fourier.WienerAlgebra
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Tent Functions, Wiener Algebra Localization, and Spectral `sinc²` Identity

Formalizes the Wiener local inversion argument used in `[KL02]` (Theorem 1.2(b) of
Ramabadran and van Vliet (2025), `arXiv:2508.15159`):

1. **Tent functions (`tentFun`)**: exact Fourier transform (`fourier_tentFun`), `L¹` integrability
   of the Fourier transform (`integrable_fourier_tentFun`), and trapezoidal Wiener cutoff functions.
2. **Wiener algebra localization (`wiener_sinc_sq_spectral_sum`)**: for any measurable near-interval
   `E ⊆ [0, 3/2 - ε]` (`ε > 0`) of measure `1` admitting a spectrum `Λ ⊆ ℝ`, applying Wiener's
   $1/f$ theorem (`AddCircle.HasAbsSummableFourier.inv`) on `AddCircle 4` to the autocorrelation
   `K = χ_E * χ_{-E}` yields `∑' l : Λ, r * sinc (π * r * l)^2 = 1` for every `0 < r < 1`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2508_15159

open Filter Function MeasureTheory Set
open scoped BigOperators Convolution ENNReal Pointwise Real FourierTransform Topology

/-! ### 1. Tent Functions and Their Fourier Transform -/

section TentFunction

/-- Symmetric tent function of half-width `s`: `t ↦ max (1 - |t| / s) 0`. -/
def tentFun (s t : ℝ) : ℝ := max (1 - |t| / s) 0

/-- Definitional equality for `tentFun`. -/
theorem tentFun_def (s t : ℝ) : tentFun s t = max (1 - |t| / s) 0 := by rfl

@[simp]
theorem tentFun_zero (s : ℝ) : tentFun s 0 = 1 := by
  simp [tentFun_def]

theorem tentFun_nonneg (s t : ℝ) : 0 ≤ tentFun s t :=
  le_max_right _ _

theorem tentFun_le_one {s : ℝ} (hs : 0 < s) (t : ℝ) : tentFun s t ≤ 1 := by
  rw [tentFun_def]
  exact max_le (sub_le_self 1 (div_nonneg (abs_nonneg t) hs.le)) zero_le_one

theorem tentFun_even (s t : ℝ) : tentFun s (-t) = tentFun s t := by
  simp [tentFun_def, abs_neg]

theorem tentFun_eq_zero_of_le_abs {s t : ℝ} (hs : 0 < s) (ht : s ≤ |t|) :
    tentFun s t = 0 := by
  rw [tentFun_def]
  exact max_eq_right (sub_nonpos.mpr ((one_le_div hs).mpr ht))

theorem continuous_tentFun (s : ℝ) : Continuous (tentFun s) := by
  unfold tentFun
  fun_prop

theorem integrable_tentFun {s : ℝ} (hs : 0 < s) :
    Integrable (fun t : ℝ ↦ (tentFun s t : ℂ)) volume := by
  have hcont : Continuous (fun t : ℝ ↦ (tentFun s t : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_tentFun s)
  have hsupp : Function.support (fun t : ℝ ↦ (tentFun s t : ℂ)) ⊆ Set.Icc (-s) s := by
    intro t ht
    rw [Function.mem_support] at ht
    by_contra hnot
    apply ht
    have hle : s ≤ |t| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    simp [tentFun_eq_zero_of_le_abs hs hle]
  exact hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp)

private lemma intervalIntegral_one_sub_div_mul_cexp {s : ℝ} (hs : 0 < s) {c : ℂ} (hc : c ≠ 0) :
    ∫ t in (0 : ℝ)..s, ((1 - (t : ℂ) / (s : ℂ)) * Complex.exp (c * (t : ℂ))) =
      ((1 : ℂ) / ((s : ℂ) * c ^ 2)) * Complex.exp (c * (s : ℂ)) -
        (1 / c + 1 / ((s : ℂ) * c ^ 2)) := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  let F : ℝ → ℂ := fun t ↦
    ((1 - (t : ℂ) / (s : ℂ)) / c + 1 / ((s : ℂ) * c ^ 2)) * Complex.exp (c * (t : ℂ))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) s, HasDerivAt F
      ((1 - (t : ℂ) / (s : ℂ)) * Complex.exp (c * (t : ℂ))) t := fun t _ ↦ by
    have ht : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 - (x : ℂ) / (s : ℂ)) / c + 1 / ((s : ℂ) * c ^ 2))
        (-((1 : ℂ) / ((s : ℂ) * c))) t := by
      have hsub := ((hasDerivAt_const t (1 : ℂ)).sub (ht.div_const (s : ℂ))).div_const c
      have hadd := hsub.add (hasDerivAt_const t (1 / ((s : ℂ) * c ^ 2)))
      convert hadd using 1
      simp only [zero_sub, add_zero]
      field_simp
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)))
        (c * Complex.exp (c * (t : ℂ))) t := by
      have hlin := (ht.const_mul c).cexp
      convert hlin using 1
      ring
    have hmul := h1.mul h2
    convert hmul using 1
    field_simp
    ring
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (1 - (t : ℂ) / (s : ℂ)) * Complex.exp (c * (t : ℂ))) volume 0 s :=
    (by fun_prop : Continuous fun t : ℝ ↦
      (1 - (t : ℂ) / (s : ℂ)) * Complex.exp (c * (t : ℂ))).intervalIntegrable 0 s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, Complex.ofReal_zero, zero_div, sub_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [div_self hsC, sub_self, zero_div, zero_add]

/-- Exact Fourier transform of the symmetric tent function `tentFun s`:
`𝓕 (fun t ↦ (tentFun s t : ℂ)) ξ = s * Real.sinc (π * s * ξ) ^ 2`. -/
theorem fourier_tentFun {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦ (tentFun s t : ℂ)) ξ =
      ((s * (Real.sinc (Real.pi * s * ξ)) ^ 2 : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hcomp0 : ∀ t ∉ Set.Ioc (-s) s,
      Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) • (tentFun s t : ℂ) = 0 := by
    intro t ht
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    have hle : s ≤ |t| := by
      rcases ht with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [tentFun_eq_zero_of_le_abs hs hle]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp0,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hexp_cont : Continuous (fun t : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I)) :=
    Continuous.cexp ((Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const)
  have hint_pos : IntervalIntegrable (fun t : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) • (tentFun s t : ℂ)) volume 0 s :=
    (hexp_cont.smul (Complex.continuous_ofReal.comp (continuous_tentFun s))).intervalIntegrable 0 s
  have hint_neg : IntervalIntegrable (fun t : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) • (tentFun s t : ℂ)) volume (-s) 0 :=
    (hexp_cont.smul (Complex.continuous_ofReal.comp (continuous_tentFun s))).intervalIntegrable
      (-s) 0
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos]
  have hneg_swap : (∫ t in (-s)..0,
      Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) • (tentFun s t : ℂ)) =
      ∫ t in (0 : ℝ)..s,
        Complex.exp (↑(2 * Real.pi * t * ξ) * Complex.I) • (tentFun s t : ℂ) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := s)
      (f := fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) • (tentFun s t : ℂ))
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [tentFun_even]
    congr 2
    push_cast
    ring
  rw [hneg_swap]
  have hcongr_pos : (∫ t in (0 : ℝ)..s,
      Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) • (tentFun s t : ℂ)) =
      ∫ t in (0 : ℝ)..s,
        ((1 - (t : ℂ) / (s : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ)) * (t : ℂ))) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hs.le] at ht
    have ht_nn : 0 ≤ t := ht.1
    have ht_le : t ≤ s := ht.2
    have hval : tentFun s t = 1 - t / s := by
      rw [tentFun_def, abs_of_nonneg ht_nn]
      exact max_eq_left (sub_nonneg.mpr ((div_le_one hs).mpr ht_le))
    rw [hval, smul_eq_mul]
    push_cast
    ring_nf
  have hcongr_neg : (∫ t in (0 : ℝ)..s,
      Complex.exp (↑(2 * Real.pi * t * ξ) * Complex.I) • (tentFun s t : ℂ)) =
      ∫ t in (0 : ℝ)..s,
        ((1 - (t : ℂ) / (s : ℂ)) *
          Complex.exp ((2 * Real.pi * Complex.I * (ξ : ℂ)) * (t : ℂ))) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hs.le] at ht
    have ht_nn : 0 ≤ t := ht.1
    have ht_le : t ≤ s := ht.2
    have hval : tentFun s t = 1 - t / s := by
      rw [tentFun_def, abs_of_nonneg ht_nn]
      exact max_eq_left (sub_nonneg.mpr ((div_le_one hs).mpr ht_le))
    rw [hval, smul_eq_mul]
    push_cast
    ring_nf
  rw [hcongr_pos, hcongr_neg]
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one,
      Real.sinc_zero, one_pow]
    have hsub_int : (∫ t in (0 : ℝ)..s, (1 - (t : ℂ) / (s : ℂ))) = (s : ℂ) / 2 := by
      have h := intervalIntegral.integral_sub
        (intervalIntegrable_const (μ := volume) (c := (1 : ℂ)))
        ((Complex.continuous_ofReal.div_const (s : ℂ)).intervalIntegrable 0 s)
      have h1 : (∫ _ in (0 : ℝ)..s, (1 : ℂ)) = (s : ℂ) := by simp
      have h2 : (∫ t in (0 : ℝ)..s, (t : ℂ) / (s : ℂ)) = (s : ℂ) / 2 := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_ofReal]
        simp only [integral_id, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
        have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
        push_cast
        field_simp
      rw [h, h1, h2]
      ring
    rw [hsub_int]
    ring
  · let c : ℂ := -(2 * Real.pi * Complex.I * (ξ : ℂ))
    have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hξ]
    have hnc : -c ≠ 0 := neg_ne_zero.mpr hc
    have h1 : (∫ t in (0 : ℝ)..s,
        (1 - (t : ℂ) / (s : ℂ)) * Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ)) * (t : ℂ))) =
        ((1 : ℂ) / ((s : ℂ) * c ^ 2)) * Complex.exp (c * (s : ℂ)) -
          (1 / c + 1 / ((s : ℂ) * c ^ 2)) :=
      intervalIntegral_one_sub_div_mul_cexp hs hc
    have h2 : (∫ t in (0 : ℝ)..s,
        (1 - (t : ℂ) / (s : ℂ)) * Complex.exp ((2 * Real.pi * Complex.I * (ξ : ℂ)) * (t : ℂ))) =
        ((1 : ℂ) / ((s : ℂ) * (-c) ^ 2)) * Complex.exp ((-c) * (s : ℂ)) -
          (1 / (-c) + 1 / ((s : ℂ) * (-c) ^ 2)) := by
      simpa only [c, neg_neg] using intervalIntegral_one_sub_div_mul_cexp hs hnc
    rw [h2, h1]
    have hsq_neg : (-c) ^ 2 = c ^ 2 := neg_sq c
    have hcs_neg : (-c) * (s : ℂ) = ((2 * Real.pi * s * ξ : ℝ) : ℂ) * Complex.I := by
      dsimp only [c]; push_cast; ring
    have hcs_pos : c * (s : ℂ) = -(((2 * Real.pi * s * ξ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [c]; push_cast; ring
    have hexp_sum : Complex.exp (c * (s : ℂ)) + Complex.exp ((-c) * (s : ℂ)) - 2 =
        ((-4 * Real.sin (Real.pi * s * ξ) ^ 2 : ℝ) : ℂ) := by
      rw [hcs_pos, hcs_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg]
      have hcos : Complex.cos ((2 * Real.pi * s * ξ : ℝ) : ℂ) =
          ((1 - 2 * Real.sin (Real.pi * s * ξ) ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_cos, show 2 * Real.pi * s * ξ = 2 * (Real.pi * s * ξ) by ring,
          Real.cos_two_mul, ← Real.sin_sq_add_cos_sq (Real.pi * s * ξ)]
        push_cast; ring
      rw [hcos]
      push_cast; ring
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hden : (s : ℂ) * c ^ 2 = ((-4 * Real.pi ^ 2 * s * ξ ^ 2 : ℝ) : ℂ) := by
      dsimp only [c]
      rw [neg_sq]
      push_cast
      rw [show (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ 2 =
        4 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2 * Complex.I ^ 2 by ring, Complex.I_sq]
      ring
    have hcomb :
        (((1 : ℂ) / ((s : ℂ) * (-c) ^ 2)) * Complex.exp ((-c) * (s : ℂ)) -
          (1 / (-c) + 1 / ((s : ℂ) * (-c) ^ 2))) +
        (((1 : ℂ) / ((s : ℂ) * c ^ 2)) * Complex.exp (c * (s : ℂ)) -
          (1 / c + 1 / ((s : ℂ) * c ^ 2))) =
        (Complex.exp (c * (s : ℂ)) + Complex.exp ((-c) * (s : ℂ)) - 2) / ((s : ℂ) * c ^ 2) := by
      rw [hsq_neg]
      have hinv : 1 / (-c) + 1 / c = 0 := by field_simp; ring
      linear_combination -hinv
    rw [hcomb, hexp_sum, hden,
      Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hs.ne') hξ)]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hξC : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
    push_cast
    field_simp

private lemma sinc_sq_le_two_div_one_add_sq (u : ℝ) :
    (Real.sinc u) ^ 2 ≤ 2 * (1 + u ^ 2)⁻¹ := by
  have hden : 0 < 1 + u ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hden]
  by_cases hu : |u| ≤ 1
  · have husq : u ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg u]
    have hs1 : (Real.sinc u) ^ 2 ≤ 1 := by
      rw [← sq_abs (Real.sinc u)]
      nlinarith [Real.abs_sinc_le_one u, abs_nonneg (Real.sinc u)]
    nlinarith
  · push Not at hu
    have hu0 : u ≠ 0 := by
      intro h; rw [h] at hu; norm_num at hu
    have husq : 1 ≤ u ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg u]
    rw [Real.sinc_of_ne_zero hu0, div_pow]
    have hsin : (Real.sin u) ^ 2 ≤ 1 := Real.sin_sq_le_one u
    calc (Real.sin u) ^ 2 / u ^ 2 * (1 + u ^ 2)
        ≤ 1 / u ^ 2 * (1 + u ^ 2) := by gcongr
      _ = 1 / u ^ 2 + 1 := by field_simp
      _ ≤ 1 / 1 + 1 := by gcongr
      _ = 2 := by norm_num

/-- Integrability of the Fourier transform of the symmetric tent function `tentFun s`. -/
theorem integrable_fourier_tentFun {s : ℝ} (hs : 0 < s) :
    Integrable (𝓕 (fun t : ℝ ↦ (tentFun s t : ℂ))) volume := by
  have hfn : 𝓕 (fun t : ℝ ↦ (tentFun s t : ℂ)) =
      fun ξ : ℝ ↦ ((s * (Real.sinc (Real.pi * s * ξ)) ^ 2 : ℝ) : ℂ) :=
    funext (fourier_tentFun hs)
  rw [hfn]
  have hcont : Continuous (fun ξ : ℝ ↦ ((s * (Real.sinc (Real.pi * s * ξ)) ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp <| continuous_const.mul <|
      (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2
  have hbound : Integrable (fun ξ : ℝ ↦ (2 * s) * (1 + (Real.pi * s * ξ) ^ 2)⁻¹) volume := by
    have hscale := integrable_inv_one_add_sq.comp_mul_left' (mul_ne_zero Real.pi_ne_zero hs.ne')
    exact hscale.const_mul (2 * s)
  refine hbound.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hs.le (sq_nonneg _))]
  have hle := mul_le_mul_of_nonneg_left (sinc_sq_le_two_div_one_add_sq (Real.pi * s * ξ)) hs.le
  linarith

end TentFunction

/-! ### 2. `L¹ ∩ L²` Plancherel Identity on `ℝ` and Periodization on `AddCircle 4` -/

section CircleWienerHelpers

private lemma integrable_norm_sq_and_fourier_eq {f : ℝ → ℂ}
    (hf_int : Integrable f volume) (hf_mem : MemLp f 2 volume) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) volume ∧
      Integrable (fun η ↦ ‖𝓕 f η‖ ^ 2) volume ∧
      ∫ η, ‖𝓕 f η‖ ^ 2 ∂volume = ∫ x, ‖f x‖ ^ 2 ∂volume := by
  have hmem_int : ∀ {g : ℝ → ℂ}, MemLp g 2 volume → Integrable (fun x ↦ ‖g x‖ ^ 2) volume :=
    fun {g} hg ↦ by
      have hlt : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂volume < ⊤ := by
        have he := hg.eLpNorm_lt_top
        rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hg.aestronglyMeasurable,
          eLpNorm'_eq_lintegral_eNorm] at he
        have hpow := ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) he.ne
        simp only [ENNReal.toReal_ofNat, one_div] at hpow
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one] at hpow
        simpa using hpow
      refine ⟨hg.aestronglyMeasurable.norm.pow 2, ?_⟩
      refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hlt
      rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h1 := hmem_int hf_mem
  have h2 := hmem_int (hf_int.memLp_fourier_two hf_mem)
  refine ⟨h1, h2, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) h2.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) h1.aestronglyMeasurable]
  congr 1
  have hl : ∫⁻ η, ‖𝓕 f η‖ₑ ^ (2 : ℝ) ∂volume = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂volume := by
    have he := hf_int.eLpNorm_fourier_two_eq hf_mem
    rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top
        (hf_int.memLp_fourier_two hf_mem).aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hf_mem.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm] at he
    have hp := congrArg (fun z : ℝ≥0∞ ↦ z ^ (2 : ℝ)) he
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hp
    simpa [ENNReal.toReal_ofNat] using hp
  have hpow : ∫⁻ η, ‖𝓕 f η‖ₑ ^ (2 : ℕ) ∂volume = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂volume := by
    simpa only [ENNReal.rpow_two] using hl
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using hpow

private instance instFactPosFour : Fact ((0 : ℝ) < 4) := ⟨by norm_num⟩

private lemma exists_mem_Ioc_coe_eq (x : AddCircle (4 : ℝ)) :
    ∃ t ∈ Set.Ioc (-2 : ℝ) 2, (t : AddCircle (4 : ℝ)) = x := by
  let y := AddCircle.equivIoc (4 : ℝ) (-2) x
  exact ⟨y.1, ⟨y.2.1, by linarith [y.2.2]⟩, AddCircle.coe_equivIoc⟩

private def liftFour (h : ℝ → ℂ) (hc : Continuous h)
    (hsupp : ∀ t : ℝ, 2 ≤ |t| → h t = 0) : C(AddCircle (4 : ℝ), ℂ) where
  toFun := AddCircle.liftIoc (4 : ℝ) (-2) h
  continuous_toFun := AddCircle.liftIoc_continuous
    (by
      have hm2 : h (-2) = 0 := hsupp (-2) (by norm_num)
      have hp2 : h (-2 + 4) = 0 := hsupp (-2 + 4) (by norm_num)
      exact hm2.trans hp2.symm)
    hc.continuousOn

private lemma liftFour_coe_apply {h : ℝ → ℂ} {hc : Continuous h}
    {hsupp : ∀ t : ℝ, 2 ≤ |t| → h t = 0} {t : ℝ} (ht : |t| < 2) :
    liftFour h hc hsupp (t : AddCircle (4 : ℝ)) = h t :=
  AddCircle.liftIoc_coe_apply ⟨(abs_lt.mp ht).1, by linarith [(abs_lt.mp ht).2]⟩

private lemma liftFour_coe_apply_Ioc {h : ℝ → ℂ} {hc : Continuous h}
    {hsupp : ∀ t : ℝ, 2 ≤ |t| → h t = 0} {t : ℝ} (ht : t ∈ Set.Ioc (-2 : ℝ) 2) :
    liftFour h hc hsupp (t : AddCircle (4 : ℝ)) = h t :=
  AddCircle.liftIoc_coe_apply ⟨ht.1, by linarith [ht.2]⟩

private lemma fourierCoeff_liftFour {h : ℝ → ℂ} {hc : Continuous h}
    {hsupp : ∀ t : ℝ, 2 ≤ |t| → h t = 0} (n : ℤ) :
    fourierCoeff (liftFour h hc hsupp : AddCircle (4 : ℝ) → ℂ) n =
      (1 / 4 : ℂ) * 𝓕 h ((n : ℝ) / 4) := by
  change fourierCoeff (AddCircle.liftIoc (4 : ℝ) (-2) h) n = _
  rw [fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral]
  have h4 : (-2 + 4 : ℝ) - (-2) = 4 := by norm_num
  rw [h4, Complex.real_smul]
  have hc4 : (((1 / 4 : ℝ) : ℂ)) = (1 / 4 : ℂ) := by push_cast; norm_num
  rw [hc4]
  congr 1
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hcomp0 : ∀ x ∉ Set.Ioc (-2 : ℝ) (-2 + 4),
      Complex.exp (↑(-2 * Real.pi * x * ((n : ℝ) / 4)) * Complex.I) • h x = 0 := by
    intro x hx
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    have hle : (2 : ℝ) ≤ |x| := by
      rcases hx with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [hsupp x hle]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp0,
    ← intervalIntegral.integral_of_le (by norm_num)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [fourier_coe_apply, smul_eq_mul, smul_eq_mul]
  congr 2
  push_cast
  ring

private lemma liftFour_tentFun_mem_wiener {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    liftFour (fun t : ℝ ↦ (tentFun s t : ℂ))
      (Complex.continuous_ofReal.comp (continuous_tentFun s))
      (fun _ ht ↦ by simp [tentFun_eq_zero_of_le_abs hs0 (hs2.le.trans ht)]) ∈
        AddCircle.wienerSubalgebra (4 : ℝ) := by
  rw [AddCircle.mem_wienerSubalgebra_iff, AddCircle.hasAbsSummableFourier_iff]
  have hnorm : ∀ n : ℤ,
      ‖fourierCoeff (liftFour (fun t : ℝ ↦ (tentFun s t : ℂ))
        (Complex.continuous_ofReal.comp (continuous_tentFun s))
        (fun _ ht ↦ by simp [tentFun_eq_zero_of_le_abs hs0 (hs2.le.trans ht)]) :
          AddCircle (4 : ℝ) → ℂ) n‖ ≤
        (s / 2) * (1 + (Real.pi * s * ((n : ℝ) / 4)) ^ 2)⁻¹ := fun n ↦ by
    rw [fourierCoeff_liftFour, fourier_tentFun hs0]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hs0.le (sq_nonneg _)),
      show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hle := sinc_sq_le_two_div_one_add_sq (Real.pi * s * ((n : ℝ) / 4))
    nlinarith [mul_le_mul_of_nonneg_left hle hs0.le]
  have hcomp : ∀ n : ℤ,
      (s / 2) * (1 + (Real.pi * s * ((n : ℝ) / 4)) ^ 2)⁻¹ ≤
        (8 : ℝ) / (Real.pi ^ 2 * s) * (1 / (n : ℝ) ^ 2) +
          (if n = 0 then s / 2 else 0) := fun n ↦ by
    by_cases hn : n = 0
    · simp only [hn, Int.cast_zero, zero_div, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, inv_one, mul_one, div_zero, ↓reduceIte]
      linarith
    · simp only [hn, ↓reduceIte, add_zero]
      have hn0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
      have hsq_pos : 0 < (Real.pi * s * ((n : ℝ) / 4)) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hs0.ne') (by positivity))
      have hden_le : (Real.pi * s * ((n : ℝ) / 4)) ^ 2 ≤ 1 + (Real.pi * s * ((n : ℝ) / 4)) ^ 2 :=
        le_add_of_nonneg_left zero_le_one
      have hinv : (1 + (Real.pi * s * ((n : ℝ) / 4)) ^ 2)⁻¹ ≤
          ((Real.pi * s * ((n : ℝ) / 4)) ^ 2)⁻¹ :=
        inv_anti₀ hsq_pos hden_le
      calc (s / 2) * (1 + (Real.pi * s * ((n : ℝ) / 4)) ^ 2)⁻¹
          ≤ (s / 2) * ((Real.pi * s * ((n : ℝ) / 4)) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (8 : ℝ) / (Real.pi ^ 2 * s) * (1 / (n : ℝ) ^ 2) := by
            field_simp; ring
  have hsum_dom : Summable fun n : ℤ ↦
      (8 : ℝ) / (Real.pi ^ 2 * s) * (1 / (n : ℝ) ^ 2) +
        (if n = 0 then s / 2 else 0) := by
    have hbase : Summable fun n : ℤ ↦ (8 : ℝ) / (Real.pi ^ 2 * s) * (1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_int_pow.mpr (by norm_num)).mul_left _
    have hfin : Summable fun n : ℤ ↦ (if n = 0 then s / 2 else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp only [Finset.mem_singleton] at hn; simp [hn]
    exact hbase.add hfin
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ (hnorm n).trans (hcomp n)) hsum_dom

end CircleWienerHelpers

/-! ### 3. Wiener Local Inversion `sinc²` Identity -/

section WienerLocalInversion

private lemma trapFun_bounds {r r₁ : ℝ} (hr0 : 0 < r) (hr1 : r < r₁) (t : ℝ) :
    let trap : ℝ → ℝ := fun u ↦ (r₁ * tentFun r₁ u - r * tentFun r u) / (r₁ - r)
    0 ≤ trap t ∧ trap t ≤ 1 ∧ (|t| ≤ r → trap t = 1) ∧ (r₁ ≤ |t| → trap t = 0) := by
  intro trap
  have hr₁0 : 0 < r₁ := hr0.trans hr1
  have hdiff : 0 < r₁ - r := sub_pos.mpr hr1
  have hle_r : |t| ≤ r → trap t = 1 := fun ht ↦ by
    have h1 : tentFun r t = 1 - |t| / r := by
      rw [tentFun_def]; exact max_eq_left (sub_nonneg.mpr ((div_le_one hr0).mpr ht))
    have h2 : tentFun r₁ t = 1 - |t| / r₁ := by
      rw [tentFun_def]
      exact max_eq_left (sub_nonneg.mpr ((div_le_one hr₁0).mpr (ht.trans hr1.le)))
    dsimp only [trap]
    rw [h1, h2]
    field_simp
    ring
  have hge_r₁ : r₁ ≤ |t| → trap t = 0 := fun ht ↦ by
    dsimp only [trap]
    rw [tentFun_eq_zero_of_le_abs hr₁0 ht, tentFun_eq_zero_of_le_abs hr0 (hr1.le.trans ht)]
    simp
  refine ⟨?_, ?_, hle_r, hge_r₁⟩
  · rcases le_or_gt |t| r with h1 | h1
    · rw [hle_r h1]; exact zero_le_one
    · rcases le_or_gt r₁ |t| with h2 | h2
      · rw [hge_r₁ h2]
      · have hzero : tentFun r t = 0 := tentFun_eq_zero_of_le_abs hr0 h1.le
        have hval : tentFun r₁ t = 1 - |t| / r₁ := by
          rw [tentFun_def]
          exact max_eq_left (sub_nonneg.mpr ((div_le_one hr₁0).mpr h2.le))
        dsimp only [trap]
        rw [hzero, hval, mul_zero, sub_zero,
          show r₁ * (1 - |t| / r₁) = r₁ - |t| by field_simp]
        exact div_nonneg (sub_nonneg.mpr h2.le) hdiff.le
  · rcases le_or_gt |t| r with h1 | h1
    · rw [hle_r h1]
    · rcases le_or_gt r₁ |t| with h2 | h2
      · rw [hge_r₁ h2]; exact zero_le_one
      · have hzero : tentFun r t = 0 := tentFun_eq_zero_of_le_abs hr0 h1.le
        have hval : tentFun r₁ t = 1 - |t| / r₁ := by
          rw [tentFun_def]
          exact max_eq_left (sub_nonneg.mpr ((div_le_one hr₁0).mpr h2.le))
        dsimp only [trap]
        rw [hzero, hval, mul_zero, sub_zero,
          show r₁ * (1 - |t| / r₁) = r₁ - |t| by field_simp]
        exact (div_le_one hdiff).mpr (by linarith)

/-- **Wiener local inversion `sinc²` spectral sum**: if `E ⊆ [0, L]` (`L = 3/2 - ε`, `ε > 0`)
is measurable with Lebesgue measure `1` and admits `Λ ⊆ ℝ` as a spectrum (`IsSpectrumOfReal E Λ`),
then for every `0 < r < 1`,
`Summable (fun l : Λ ↦ r * (Real.sinc (Real.pi * r * l.1)) ^ 2)` and
`∑' l : Λ, r * (Real.sinc (Real.pi * r * l.1)) ^ 2 = 1`. -/
theorem wiener_sinc_sq_spectral_sum {E Λ : Set ℝ} {L ε r : ℝ}
    (hL : L = 3 / 2 - ε) (hε : 0 < ε) (hmeas : MeasurableSet E)
    (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1) (hspec : IsSpectrumOfReal E Λ)
    (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun l : Λ ↦ r * (Real.sinc (Real.pi * r * l.1)) ^ 2) ∧
      (∑' l : Λ, r * (Real.sinc (Real.pi * r * l.1)) ^ 2) = 1 := by
  have hE_fin : volume E < ⊤ := by rw [hvol]; exact ENNReal.one_lt_top
  let χR : ℝ → ℝ := E.indicator (1 : ℝ → ℝ)
  let χ : ℝ → ℂ := E.indicator (fun _ ↦ (1 : ℂ))
  let χneg : ℝ → ℂ := fun x ↦ χ (-x)
  let Kreal : ℝ → ℝ := (χR ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun x ↦ χR (-x)))
  let K : ℝ → ℂ := fun t ↦ (Kreal t : ℂ)
  have hχR_int : Integrable χR volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := hE_fin.ne)).integrable_indicator hmeas
  have hχ_int : Integrable χ volume :=
    (integrableOn_const (C := (1 : ℂ)) (hs := hE_fin.ne)).integrable_indicator hmeas
  have hχneg_int : Integrable χneg volume := hχ_int.comp_neg
  have hχ_mem2 : MemLp χ 2 volume :=
    (memLp_two_iff_integrable_sq_norm hχ_int.aestronglyMeasurable).mpr
      (hχR_int.congr (ae_of_all _ fun x ↦ by by_cases hx : x ∈ E <;> simp [χ, χR, hx]))
  have hKreal_eq : ∀ t : ℝ, Kreal t = volume.real (E ∩ (t +ᵥ E)) := fun t ↦ by
    dsimp only [Kreal, convolution_def]
    have hfun : (fun y : ℝ ↦ (ContinuousLinearMap.mul ℝ ℝ) (χR y) (χR (-(t - y)))) =
        (E ∩ (t +ᵥ E)).indicator (1 : ℝ → ℝ) := by
      ext y
      simp only [ContinuousLinearMap.mul_apply', neg_sub, χR]
      by_cases hy : y ∈ E <;> by_cases hyt : y - t ∈ E
      · have htv : y ∈ t +ᵥ E := by
          simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hyt
        simp [hy, hyt, htv]
      · have htv : y ∉ t +ᵥ E := by
          simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hyt
        simp [hy, hyt, htv]
      · simp [hy, hyt]
      · simp [hy, hyt]
    rw [hfun, integral_indicator (hmeas.inter (hmeas.const_vadd t))]
    simp [Measure.real_def]
  have hKreal_cont : Continuous Kreal :=
    MeasureTheory.continuous_convolution_mul_of_integrable_of_bdd (M := 1) hχR_int
      hχR_int.comp_neg.aestronglyMeasurable fun x ↦ by
        by_cases hx : -x ∈ E <;> simp [χR, hx]
  have hK_cont : Continuous K := Complex.continuous_ofReal.comp hKreal_cont
  have hKreal_nn : ∀ t : ℝ, 0 ≤ Kreal t := fun t ↦ by
    rw [hKreal_eq t]; exact measureReal_nonneg
  have hKreal_zero_out : ∀ t : ℝ, 3 / 2 ≤ |t| → Kreal t = 0 := fun t ht ↦ by
    rw [hKreal_eq t]
    have hem : E ∩ (t +ᵥ E) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x ⟨hxE, hxt⟩
      have hx_sub : x - t ∈ E := by
        simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hxt
      have hx1 := hsub hxE
      have hx2 := hsub hx_sub
      have htab : |t| ≤ L := abs_le.mpr ⟨by linarith [hx1.1, hx1.2, hx2.1, hx2.2],
        by linarith [hx1.1, hx1.2, hx2.1, hx2.2]⟩
      linarith
    simp [hem]
  have hKreal_pos : ∀ t : ℝ, |t| < 1 → 0 < Kreal t := fun t ht ↦ by
    rw [hKreal_eq t]
    have hlt_top : volume (E ∩ (t +ᵥ E)) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt hE_fin).ne
    rcases le_total 0 t with ht0 | ht0
    · have hpos := lemma_2_1 hL hε hmeas hsub hvol ht0 (abs_lt.mp ht).2
      exact ENNReal.toReal_pos hpos.ne' hlt_top
    · have hpos := lemma_2_1 hL hε hmeas hsub hvol (neg_nonneg.mpr ht0)
        (by linarith [(abs_lt.mp ht).1])
      have hshift : (-t) +ᵥ (E ∩ (t +ᵥ E)) = E ∩ ((-t) +ᵥ E) := by
        ext y
        simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg,
          Set.mem_inter_iff, neg_add_eq_sub]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by convert h2 using 1; ring, h1⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h2, by convert h1 using 1; ring⟩⟩
      have hpos' : 0 < volume (E ∩ (t +ᵥ E)) := by
        rwa [← measure_vadd volume (-t) (E ∩ (t +ᵥ E)), hshift]
      exact ENNReal.toReal_pos hpos'.ne' hlt_top
  have hKreal_zero_val : Kreal 0 = 1 := by
    rw [hKreal_eq 0, zero_vadd, Set.inter_self, Measure.real_def, hvol, ENNReal.toReal_one]
  have hK_eq_conv : K = (χ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] χneg) := by
    ext t
    have hfun : (fun y : ℝ ↦ (ContinuousLinearMap.mul ℂ ℂ) (χ y) (χneg (t - y))) =
        fun y : ℝ ↦ (((ContinuousLinearMap.mul ℝ ℝ) (χR y) (χR (-(t - y))) : ℝ) : ℂ) := by
      ext y
      simp only [ContinuousLinearMap.mul_apply', neg_sub, χ, χneg, χR]
      by_cases hy : y ∈ E <;> by_cases hyt : y - t ∈ E <;> simp [hy, hyt]
    change (Kreal t : ℂ) = ∫ y : ℝ, (ContinuousLinearMap.mul ℂ ℂ) (χ y) (χneg (t - y)) ∂volume
    rw [hfun, integral_complex_ofReal]
    rfl
  have hK_int : Integrable K volume :=
    hK_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(2 : ℝ)) (b := 2))
        fun t ht ↦ by
          by_contra hnot
          apply ht
          have hle : 3 / 2 ≤ |t| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
            rcases hnot with h1 | h2
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_nonneg (by linarith)]; linarith
          simp [K, hKreal_zero_out t hle])
  have h𝓕_χneg : ∀ ξ : ℝ, 𝓕 χneg ξ = star (𝓕 χ ξ) := fun ξ ↦ by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      Complex.star_def, ← integral_conj]
    have hcomp := MeasureTheory.integral_neg_eq_self
      (fun x : ℝ ↦ starRingEnd ℂ (Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) • χ x))
      volume
    rw [← hcomp]
    congr 1; ext x
    rw [smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj]
    have hstar_χ : starRingEnd ℂ (χ (-x)) = χ (-x) := by
      by_cases hx : -x ∈ E <;> simp [χ, hx]
    rw [show starRingEnd ℂ (χ (-x)) = χ (-x) from hstar_χ]
    congr 2
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have h𝓕_K : ∀ ξ : ℝ, 𝓕 K ξ = ((‖𝓕 χ ξ‖ ^ 2 : ℝ) : ℂ) := fun ξ ↦ by
    rw [hK_eq_conv, Real.fourier_mul_convolution_eq hχ_int hχneg_int, h𝓕_χneg ξ]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hPlanch := integrable_norm_sq_and_fourier_eq hχ_int hχ_mem2
  have hχ_sq_one : ∫ x : ℝ, ‖χ x‖ ^ 2 ∂volume = 1 := by
    have hfun : (fun x : ℝ ↦ ‖χ x‖ ^ 2) = χR := by
      ext x; by_cases hx : x ∈ E <;> simp [χ, χR, hx]
    rw [hfun]
    simp only [χR, integral_indicator hmeas, Pi.one_apply, setIntegral_const, smul_eq_mul,
      mul_one, Measure.real_def, hvol, ENNReal.toReal_one]
  have h𝓕_K_int : Integrable (𝓕 K) volume := by
    rw [show 𝓕 K = fun ξ : ℝ ↦ ((‖𝓕 χ ξ‖ ^ 2 : ℝ) : ℂ) from funext h𝓕_K]
    exact hPlanch.2.1.ofReal
  have h𝓕inv_K : 𝓕⁻ (𝓕 K) = K :=
    Continuous.fourierInv_fourier_eq hK_cont hK_int h𝓕_K_int
  have hχ_norm_le : ∀ ξ : ℝ, ‖𝓕 χ ξ‖ ≤ 1 := fun ξ ↦ by
    refine (Real.norm_fourier_le_integral_norm χ ξ).trans_eq ?_
    have hfun : (fun x : ℝ ↦ ‖χ x‖) = χR := by
      ext x; by_cases hx : x ∈ E <;> simp [χ, χR, hx]
    rw [hfun]
    simp only [χR, integral_indicator hmeas, Pi.one_apply, setIntegral_const, smul_eq_mul,
      mul_one, Measure.real_def, hvol, ENNReal.toReal_one]
  have hK_fourier_summable :
      Summable (fun n : ℤ ↦ ‖(1 / 4 : ℂ) * 𝓕 K ((n : ℝ) / 4)‖) := by
    have hab : (-2 : ℝ) < 2 := by norm_num
    let g : ℝ → ℂ := E.indicator (fun _ ↦ (1 : ℂ))
    have hg_memLp : MemLp g 2 (volume.restrict (Set.Ioc (-2 : ℝ) 2)) :=
      MemLp.of_bound hχ_int.aestronglyMeasurable.restrict 1
        (ae_of_all _ fun x ↦ by by_cases hx : x ∈ E <;> simp [g, hx])
    have htsum := tsum_sq_fourierCoeffOn hab hg_memLp
    have hE_Ioc : E ⊆ Set.Ioc (-2 : ℝ) 2 := fun x hx ↦ by
      have hxI := hsub hx
      exact ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
    have hmatch : ∀ n : ℤ, fourierCoeffOn hab g n = (1 / 4 : ℂ) * 𝓕 χ ((n : ℝ) / 4) :=
      fun n ↦ by
        rw [fourierCoeffOn_eq_integral, Real.fourier_real_eq_integral_exp_smul]
        rw [show (2 : ℝ) - (-2) = 4 by norm_num, Complex.real_smul,
          show ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) by push_cast; norm_num]
        congr 1
        have hcomp0 : ∀ x ∉ Set.Ioc (-2 : ℝ) 2,
            Complex.exp (↑(-2 * Real.pi * x * ((n : ℝ) / 4)) * Complex.I) • g x = 0 :=
          fun x hx ↦ by
            have hxE : x ∉ E := fun h ↦ hx (hE_Ioc h)
            simp [g, hxE]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp0,
          ← intervalIntegral.integral_of_le (by norm_num)]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [fourier_coe_apply, smul_eq_mul, smul_eq_mul]
        congr 2
        push_cast
        ring
    have hrhs_val : (2 - (-2 : ℝ))⁻¹ • ∫ x in (-2 : ℝ)..2, ‖g x‖ ^ 2 = (1 / 4 : ℝ) := by
      have hfun : (fun x : ℝ ↦ ‖g x‖ ^ 2) = χR := by
        ext x; by_cases hx : x ∈ E <;> simp [g, χR, hx]
      have hint_eq : ∫ x in Set.Ioc (-2 : ℝ) 2, χR x ∂volume = ∫ x : ℝ, χR x ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have hxE : x ∉ E := fun h ↦ hx (hE_Ioc h)
          simp [χR, hxE]
      rw [hfun, intervalIntegral.integral_of_le (by norm_num), hint_eq,
        show (∫ x : ℝ, χR x ∂volume) = 1 by
          simp [χR, integral_indicator hmeas, Measure.real_def, hvol]]
      norm_num
    rw [hrhs_val] at htsum
    have hsum_coeff : Summable (fun n : ℤ ↦ ‖fourierCoeffOn hab g n‖ ^ 2) := by
      by_contra hns
      rw [tsum_eq_zero_of_not_summable hns] at htsum
      norm_num at htsum
    refine (hsum_coeff.mul_left 4).congr fun n ↦ ?_
    have h14 : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
    rw [hmatch n, norm_mul, mul_pow, h𝓕_K, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _), h14]
    ring
  let Kc : C(AddCircle (4 : ℝ), ℂ) :=
    liftFour K hK_cont (fun t ht ↦ by simp [K, hKreal_zero_out t (by linarith)])
  have hKc_mem : Kc ∈ AddCircle.wienerSubalgebra (4 : ℝ) := by
    rw [AddCircle.mem_wienerSubalgebra_iff, AddCircle.hasAbsSummableFourier_iff]
    refine hK_fourier_summable.congr fun n ↦ ?_
    symm
    dsimp only [Kc]
    exact congrArg norm (fourierCoeff_liftFour n)
  let r₁ : ℝ := (r + 1) / 2
  have hr_r₁ : r < r₁ := by dsimp only [r₁]; linarith
  have hr₁_1 : r₁ < 1 := by dsimp only [r₁]; linarith
  have hr₁_0 : 0 < r₁ := hr0.trans hr_r₁
  let trap : ℝ → ℝ := fun u ↦ (r₁ * tentFun r₁ u - r * tentFun r u) / (r₁ - r)
  let trapC : ℝ → ℂ := fun u ↦ (trap u : ℂ)
  let tentrC : ℝ → ℂ := fun u ↦ (tentFun r u : ℂ)
  have htentrC_cont : Continuous tentrC := Complex.continuous_ofReal.comp (continuous_tentFun r)
  have htentrC_supp : ∀ t : ℝ, 2 ≤ |t| → tentrC t = 0 := fun t ht ↦ by
    simp [tentrC, tentFun_eq_zero_of_le_abs hr0 (by linarith)]
  let tentrCirc : C(AddCircle (4 : ℝ), ℂ) := liftFour tentrC htentrC_cont htentrC_supp
  have htentrCirc_mem : tentrCirc ∈ AddCircle.wienerSubalgebra (4 : ℝ) :=
    liftFour_tentFun_mem_wiener hr0 (by linarith)
  have htrap_cont : Continuous trap :=
    ((continuous_const.mul (continuous_tentFun r₁)).sub
      (continuous_const.mul (continuous_tentFun r))).div_const (r₁ - r)
  have htrapC_cont : Continuous trapC := Complex.continuous_ofReal.comp htrap_cont
  have htrapC_supp : ∀ t : ℝ, 2 ≤ |t| → trapC t = 0 := fun t ht ↦ by
    have h0 := (trapFun_bounds hr0 hr_r₁ t).2.2.2 (by linarith)
    dsimp only [trapC]
    rw [show trap t = 0 from h0, Complex.ofReal_zero]
  let trapCirc : C(AddCircle (4 : ℝ), ℂ) := liftFour trapC htrapC_cont htrapC_supp
  have htrapCirc_mem : trapCirc ∈ AddCircle.wienerSubalgebra (4 : ℝ) := by
    let t1 := liftFour (fun t : ℝ ↦ (tentFun r₁ t : ℂ))
      (Complex.continuous_ofReal.comp (continuous_tentFun r₁))
      (fun _ ht ↦ by simp [tentFun_eq_zero_of_le_abs hr₁_0 (by linarith)])
    have ht1_mem := liftFour_tentFun_mem_wiener hr₁_0 (by linarith : r₁ < 2)
    let c1 : ℂ := ((r₁ / (r₁ - r) : ℝ) : ℂ)
    let c2 : ℂ := ((r / (r₁ - r) : ℝ) : ℂ)
    have htrap_eq : trapCirc = algebraMap ℂ _ c1 * t1 - algebraMap ℂ _ c2 * tentrCirc := by
      ext x
      obtain ⟨t, ht, rfl⟩ := exists_mem_Ioc_coe_eq x
      have halg : ∀ (z : ℂ) (y : AddCircle (4 : ℝ)),
          (algebraMap ℂ C(AddCircle (4 : ℝ), ℂ) z) y = z := fun _ _ ↦ by
        simp [Algebra.algebraMap_eq_smul_one]
      simp only [ContinuousMap.sub_apply, ContinuousMap.mul_apply, halg, trapCirc, t1, tentrCirc]
      rw [liftFour_coe_apply_Ioc ht, liftFour_coe_apply_Ioc ht, liftFour_coe_apply_Ioc ht]
      simp only [trapC, trap, tentrC, c1, c2]
      push_cast
      ring
    rw [htrap_eq]
    exact sub_mem (mul_mem (algebraMap_mem _ _) ht1_mem)
      (mul_mem (algebraMap_mem _ _) htentrCirc_mem)
  let ΦC : C(AddCircle (4 : ℝ), ℂ) := Kc + (1 - trapCirc)
  have hΦ_mem : ΦC ∈ AddCircle.wienerSubalgebra (4 : ℝ) :=
    add_mem hKc_mem (sub_mem (one_mem _) htrapCirc_mem)
  have hΦ_ne : ∀ x : AddCircle (4 : ℝ), ΦC x ≠ 0 := fun x ↦ by
    obtain ⟨t, ht, rfl⟩ := exists_mem_Ioc_coe_eq x
    dsimp only [ΦC, Kc, trapCirc]
    rw [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply,
      liftFour_coe_apply_Ioc ht, liftFour_coe_apply_Ioc ht]
    have hpos_re : 0 < Kreal t + (1 - trap t) := by
      have hb := trapFun_bounds hr0 hr_r₁ t
      rcases lt_or_ge |t| 1 with hlt | hge
      · linarith [hKreal_pos t hlt, hb.2.1]
      · have h0 := hb.2.2.2 (hr₁_1.le.trans hge)
        linarith [hKreal_nn t]
    intro h0
    have hre := congrArg Complex.re h0
    simp only [K, trapC, Complex.add_re, Complex.ofReal_re, Complex.sub_re,
      Complex.one_re, Complex.zero_re] at hre
    linarith
  have hΦ_abs : AddCircle.HasAbsSummableFourier (ΦC : AddCircle (4 : ℝ) → ℂ) :=
    (AddCircle.mem_wienerSubalgebra_iff ΦC).mp hΦ_mem
  have hinv_abs : AddCircle.HasAbsSummableFourier (fun x : AddCircle (4 : ℝ) ↦ (ΦC x)⁻¹) :=
    hΦ_abs.inv hΦ_ne
  let invΦC : C(AddCircle (4 : ℝ), ℂ) :=
    ⟨fun x ↦ (ΦC x)⁻¹, ΦC.continuous.inv₀ hΦ_ne⟩
  have hinv_mem : invΦC ∈ AddCircle.wienerSubalgebra (4 : ℝ) :=
    (AddCircle.mem_wienerSubalgebra_iff invΦC).mpr hinv_abs
  let ΨC : C(AddCircle (4 : ℝ), ℂ) := tentrCirc * invΦC
  have hΨ_mem : ΨC ∈ AddCircle.wienerSubalgebra (4 : ℝ) := mul_mem htentrCirc_mem hinv_mem
  let Ψ : AddCircle.wienerSubalgebra (4 : ℝ) := ⟨ΨC, hΨ_mem⟩
  let a := (AddCircle.fourierSynthesisStarAlgEquiv (4 : ℝ)).symm Ψ
  let c : ℤ → ℂ := a.ofConv
  have hc_summ : Summable fun n : ℤ ↦ ‖c n‖ := a.summable_norm_ofConv
  have hΨ_eq : ∀ x : AddCircle (4 : ℝ), ΨC x = ∑' n : ℤ, c n * fourier (T := (4 : ℝ)) n x :=
    fun x ↦ by
      have hsyn : AddCircle.fourierSynthesis (4 : ℝ) a = ΨC := by
        have hcoe := AddCircle.coe_fourierSynthesisStarAlgEquiv_apply (T := (4 : ℝ)) a
        rw [(AddCircle.fourierSynthesisStarAlgEquiv (4 : ℝ)).apply_symm_apply Ψ] at hcoe
        exact hcoe.symm
      rw [← hsyn, AddCircle.fourierSynthesis_apply]
  have hsum_c_one : (∑' n : ℤ, c n) = 1 := by
    have h0 := (hΨ_eq (0 : AddCircle (4 : ℝ))).symm
    have hzero : ((0 : ℝ) : AddCircle (4 : ℝ)) = 0 := QuotientAddGroup.mk_zero _
    have hf0 : ∀ n : ℤ, c n * fourier (T := (4 : ℝ)) n (0 : AddCircle (4 : ℝ)) = c n := fun n ↦ by
      rw [← hzero, fourier_coe_apply]
      simp
    simp_rw [hf0] at h0
    rw [h0]
    have h0_mem : (0 : ℝ) ∈ Set.Ioc (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    change (tentrCirc 0) * (ΦC 0)⁻¹ = 1
    rw [← hzero]
    dsimp only [tentrCirc, ΦC, Kc, trapCirc]
    rw [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply,
      liftFour_coe_apply_Ioc h0_mem, liftFour_coe_apply_Ioc h0_mem, liftFour_coe_apply_Ioc h0_mem]
    have htrap0 : trap 0 = 1 := (trapFun_bounds hr0 hr_r₁ 0).2.2.1 (by simpa using hr0.le)
    simp [tentrC, K, hKreal_zero_val, trapC, htrap0]
  have hΨ_mul_K : ∀ t : ℝ, ΨC (t : AddCircle (4 : ℝ)) * K t = tentrC t := fun t ↦ by
    rcases le_or_gt (3 / 2 : ℝ) |t| with hfar | hnear
    · have hK0 : K t = 0 := by simp [K, hKreal_zero_out t hfar]
      have ht0 : tentrC t = 0 := by
        simp [tentrC, tentFun_eq_zero_of_le_abs hr0 (by linarith)]
      rw [hK0, ht0, mul_zero]
    · have ht_lt2 : |t| < 2 := by linarith
      dsimp only [ΨC, invΦC]
      rw [ContinuousMap.mul_apply]
      change (tentrCirc (t : AddCircle (4 : ℝ)) * (ΦC (t : AddCircle (4 : ℝ)))⁻¹) * K t = tentrC t
      dsimp only [tentrCirc]
      rw [liftFour_coe_apply ht_lt2]
      rcases le_or_gt |t| r with hin | hout
      · have htrap1 : trap t = 1 := (trapFun_bounds hr0 hr_r₁ t).2.2.1 hin
        have hΦ_eq : ΦC (t : AddCircle (4 : ℝ)) = K t := by
          dsimp only [ΦC, Kc, trapCirc]
          rw [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply,
            liftFour_coe_apply ht_lt2, liftFour_coe_apply ht_lt2]
          simp [trapC, htrap1]
        have hKt_ne : K t ≠ 0 := by
          have hpos := hKreal_pos t (hin.trans_lt hr1)
          intro h0
          have hre := congrArg Complex.re h0
          simp only [K, Complex.ofReal_re, Complex.zero_re] at hre
          linarith
        rw [hΦ_eq]
        field_simp
      · have ht0 : tentrC t = 0 := by
          simp [tentrC, tentFun_eq_zero_of_le_abs hr0 hout.le]
        rw [ht0, zero_mul, zero_mul]
  let G : ℝ → ℂ := fun η ↦ ∑' n : ℤ, c n * 𝓕 K (η - (n : ℝ) / 4)
  have hG_bound : ∀ (n : ℤ) (η : ℝ), ‖c n * 𝓕 K (η - (n : ℝ) / 4)‖ ≤ ‖c n‖ := fun n η ↦ by
    rw [norm_mul, h𝓕_K, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsq1 : ‖𝓕 χ (η - (n : ℝ) / 4)‖ ^ 2 ≤ 1 := by
      have h1 := hχ_norm_le (η - (n : ℝ) / 4)
      nlinarith [norm_nonneg (𝓕 χ (η - (n : ℝ) / 4))]
    exact mul_le_of_le_one_right (norm_nonneg _) hsq1
  have hG_cont : Continuous G := by
    refine continuous_tsum (fun n ↦ (continuous_const.mul
      (hK_int.continuous_fourier.comp (continuous_id.sub continuous_const))))
      hc_summ hG_bound
  have hfn_int : ∀ n : ℤ, Integrable (fun η : ℝ ↦ c n * 𝓕 K (η - (n : ℝ) / 4)) volume :=
    fun n ↦ (h𝓕_K_int.comp_sub_right ((n : ℝ) / 4)).const_mul (c n)
  have hfn_norm_int : ∀ n : ℤ,
      ∫ η : ℝ, ‖c n * 𝓕 K (η - (n : ℝ) / 4)‖ ∂volume = ‖c n‖ := fun n ↦ by
    have hfun : (fun η : ℝ ↦ ‖c n * 𝓕 K (η - (n : ℝ) / 4)‖) =
        fun η ↦ ‖c n‖ * ‖𝓕 χ (η - (n : ℝ) / 4)‖ ^ 2 := by
      ext η
      rw [norm_mul, h𝓕_K, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hfun, integral_const_mul, integral_sub_right_eq_self (fun η ↦ ‖𝓕 χ η‖ ^ 2) ((n : ℝ) / 4),
      hPlanch.2.2, hχ_sq_one, mul_one]
  have hG_int : Integrable G volume := by
    refine ⟨hG_cont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have hle_sum : ∀ η : ℝ, ‖G η‖ₑ ≤ ∑' n : ℤ, ‖c n * 𝓕 K (η - (n : ℝ) / 4)‖ₑ := fun η ↦ by
      have hsumm_η : Summable fun n : ℤ ↦ c n * 𝓕 K (η - (n : ℝ) / 4) :=
        Summable.of_norm_bounded hc_summ (fun n ↦ hG_bound n η)
      exact eNorm_tsum_le_tsum_eNorm
    have hlt_top : (∫⁻ η : ℝ, ∑' n : ℤ, ‖c n * 𝓕 K (η - (n : ℝ) / 4)‖ₑ ∂volume) < ⊤ := by
      rw [lintegral_tsum fun n ↦ (hfn_int n).aestronglyMeasurable.eNorm]
      have hterm : ∀ n : ℤ,
          (∫⁻ η : ℝ, ‖c n * 𝓕 K (η - (n : ℝ) / 4)‖ₑ ∂volume) = ENNReal.ofReal ‖c n‖ := fun n ↦ by
        rw [← ofReal_integral_norm_eq_lintegral_eNorm (hfn_int n), hfn_norm_int n]
      simp_rw [hterm]
      exact ENNReal.tsum_coe_ne_top_iff_summable.mpr
        (NNReal.summable_coe.mp (hc_summ.congr fun n ↦ by simp)) |>.lt_top
    exact (lintegral_mono hle_sum).trans_lt hlt_top
  have h𝓕inv_G : 𝓕⁻ G = tentrC := by
    ext t
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    have hpt : ∀ η : ℝ,
        Complex.exp (↑(-2 * Real.pi * η * (-t)) * Complex.I) • G η =
          ∑' n : ℤ, Complex.exp (↑(2 * Real.pi * t * η) * Complex.I) *
            (c n * 𝓕 K (η - (n : ℝ) / 4)) := fun η ↦ by
      have hsumm_η : Summable fun n : ℤ ↦ c n * 𝓕 K (η - (n : ℝ) / 4) :=
        Summable.of_norm_bounded hc_summ (fun n ↦ hG_bound n η)
      rw [smul_eq_mul, show (-2 * Real.pi * η * (-t) : ℝ) = 2 * Real.pi * t * η by ring,
        ← hsumm_η.tsum_mul_left]
    simp_rw [hpt]
    let H : ℤ → ℝ → ℂ := fun n η ↦
      Complex.exp (↑(2 * Real.pi * t * η) * Complex.I) * (c n * 𝓕 K (η - (n : ℝ) / 4))
    have hexp_norm : ∀ η : ℝ, ‖Complex.exp (↑(2 * Real.pi * t * η) * Complex.I)‖ = 1 :=
      fun η ↦ Complex.norm_exp_ofReal_mul_I _
    have hexp_cont : Continuous (fun η : ℝ ↦ Complex.exp (↑(2 * Real.pi * t * η) * Complex.I)) :=
      Continuous.cexp ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const)
    have hH_int : ∀ n : ℤ, Integrable (H n) volume := fun n ↦ by
      refine (hfn_int n).norm.mono' ?_ (ae_of_all _ fun η ↦ ?_)
      · exact hexp_cont.aestronglyMeasurable.mul (hfn_int n).aestronglyMeasurable
      · dsimp only [H]
        rw [norm_mul, hexp_norm η, one_mul]
    have hH_norm_sum : Summable fun n : ℤ ↦ ∫ η : ℝ, ‖H n η‖ ∂volume := by
      refine hc_summ.congr fun n ↦ ?_
      have hfun : (fun η : ℝ ↦ ‖H n η‖) = fun η ↦ ‖c n * 𝓕 K (η - (n : ℝ) / 4)‖ := by
        ext η
        dsimp only [H]
        rw [norm_mul, hexp_norm η, one_mul]
      rw [hfun, hfn_norm_int n]
    rw [← integral_tsum_of_summable_integral_norm hH_int hH_norm_sum]
    have hterm_int : ∀ n : ℤ,
        (∫ η : ℝ, H n η ∂volume) =
          c n * fourier (T := (4 : ℝ)) n (t : AddCircle (4 : ℝ)) * K t := by
      intro n
      have hcomp :=
        integral_sub_right_eq_self (μ := volume) (fun η : ℝ ↦ H n η) (-((n : ℝ) / 4))
      rw [← hcomp]
      have hf_val : (fourier (T := (4 : ℝ)) n (t : AddCircle (4 : ℝ)) : ℂ) =
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ) / 4) := by
        rw [fourier_coe_apply]
        congr 1
      have heq_fn : (fun η : ℝ ↦ H n (η - -((n : ℝ) / 4))) =
          fun u : ℝ ↦ (c n * fourier (T := (4 : ℝ)) n (t : AddCircle (4 : ℝ))) *
            (Complex.exp (↑(2 * Real.pi * t * u) * Complex.I) * 𝓕 K u) := by
        ext u
        dsimp only [H]
        rw [sub_neg_eq_add, add_sub_cancel_right, hf_val]
        have hexp_split :
            Complex.exp (↑(2 * Real.pi * t * (u + (n : ℝ) / 4)) * Complex.I) =
              Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ) / 4) *
                Complex.exp (↑(2 * Real.pi * t * u) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [hexp_split]
        ring
      rw [heq_fn, integral_const_mul]
      have hinv_t : (∫ u : ℝ, Complex.exp (↑(2 * Real.pi * t * u) * Complex.I) * 𝓕 K u ∂volume) =
          K t := by
        have h := congrFun h𝓕inv_K t
        rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at h
        refine Eq.trans ?_ h
        congr 1; ext u
        rw [smul_eq_mul]
        congr 2
        push_cast; ring
      rw [hinv_t]
    simp_rw [hterm_int]
    have hsumm_t : Summable fun n : ℤ ↦ c n * fourier (T := (4 : ℝ)) n (t : AddCircle (4 : ℝ)) :=
      Summable.of_norm_bounded hc_summ fun n ↦ by
        rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
    rw [tsum_mul_right, ← hΨ_eq (t : AddCircle (4 : ℝ)), hΨ_mul_K t]
  have h𝓕_G_int : Integrable (𝓕 G) volume := by
    have heq : 𝓕 G = fun η : ℝ ↦ tentrC (-η) := by
      ext η
      have h := congrFun h𝓕inv_G (-η)
      rw [Real.fourierInv_eq_fourier_neg, neg_neg] at h
      exact h
    rw [heq]
    exact (integrable_tentFun hr0).comp_neg
  have hG_eq : G = 𝓕 tentrC := by
    have hinv := Continuous.fourier_fourierInv_eq hG_cont hG_int h𝓕_G_int
    rw [h𝓕inv_G] at hinv
    exact hinv.symm
  have hG_sinc : ∀ η : ℝ, G η = ((r * (Real.sinc (Real.pi * r * η)) ^ 2 : ℝ) : ℂ) := fun η ↦ by
    rw [congrFun hG_eq η]
    exact fourier_tentFun hr0 η
  have hspec_sum := (isSpectrumOfReal_iff_spectralSum hmeas hvol).mp hspec
  have hfib_sum : ∀ n : ℤ,
      Summable (fun l : Λ ↦ ‖𝓕 χ (l.1 - (n : ℝ) / 4)‖ ^ 2) ∧
        (∑' l : Λ, ‖𝓕 χ (l.1 - (n : ℝ) / 4)‖ ^ 2) = 1 := fun n ↦ by
    have h1 := hspec_sum (-((n : ℝ) / 4))
    have hneg : (fun l : Λ ↦ ‖𝓕 χ (-((n : ℝ) / 4) + l.1)‖ ^ 2) =
        fun l : Λ ↦ ‖𝓕 χ (l.1 - (n : ℝ) / 4)‖ ^ 2 := by
      ext l; rw [sub_eq_neg_add]
    rw [hneg] at h1
    refine ⟨?_, h1⟩
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at h1
    norm_num at h1
  have hprod_nn : Summable fun p : ℤ × Λ ↦ ‖c p.1‖ * ‖𝓕 χ (p.2.1 - (p.1 : ℝ) / 4)‖ ^ 2 := by
    refine (summable_prod_of_nonneg fun p ↦ by positivity).mpr ⟨?_, ?_⟩
    · exact fun n ↦ (hfib_sum n).1.mul_left ‖c n‖
    · refine hc_summ.congr fun n ↦ ?_
      dsimp only
      rw [tsum_mul_left, (hfib_sum n).2, mul_one]
  have hprod_C : Summable fun p : ℤ × Λ ↦ c p.1 * 𝓕 K (p.2.1 - (p.1 : ℝ) / 4) := by
    refine Summable.of_norm ?_
    refine hprod_nn.congr fun p ↦ ?_
    rw [norm_mul, h𝓕_K, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hprod_swap : Summable fun p : Λ × ℤ ↦ c p.2 * 𝓕 K (p.1.1 - (p.2 : ℝ) / 4) :=
    (Equiv.prodComm Λ ℤ).summable_iff.mpr hprod_C
  have hG_summ_Λ : Summable fun l : Λ ↦ G l.1 := by
    have h := hprod_swap.hasSum.prod_fiberwise fun l : Λ ↦
      (Summable.of_norm_bounded hc_summ (fun n ↦ hG_bound n l.1)).hasSum
    exact h.summable
  have hG_tsum_one : (∑' l : Λ, G l.1) = 1 := by
    calc ∑' l : Λ, G l.1
        = ∑' l : Λ, ∑' n : ℤ, c n * 𝓕 K (l.1 - (n : ℝ) / 4) := rfl
      _ = ∑' p : Λ × ℤ, c p.2 * 𝓕 K (p.1.1 - (p.2 : ℝ) / 4) :=
          (hprod_swap.tsum_prod' fun l ↦
            Summable.of_norm_bounded hc_summ (fun n ↦ hG_bound n l.1)).symm
      _ = ∑' p : ℤ × Λ, c p.1 * 𝓕 K (p.2.1 - (p.1 : ℝ) / 4) :=
          (Equiv.prodComm Λ ℤ).tsum_eq
            (fun p : ℤ × Λ ↦ c p.1 * 𝓕 K (p.2.1 - (p.1 : ℝ) / 4))
      _ = ∑' n : ℤ, ∑' l : Λ, c n * 𝓕 K (l.1 - (n : ℝ) / 4) :=
          hprod_C.tsum_prod' fun n ↦ by
            have heq : (fun l : Λ ↦ c n * 𝓕 K (l.1 - (n : ℝ) / 4)) =
                fun l : Λ ↦ c n * ((‖𝓕 χ (l.1 - (n : ℝ) / 4)‖ ^ 2 : ℝ) : ℂ) := by
              ext l; rw [h𝓕_K]
            rw [heq]
            exact (Complex.summable_ofReal.mpr (hfib_sum n).1).mul_left (c n)
      _ = ∑' n : ℤ, c n * ∑' l : Λ, ((‖𝓕 χ (l.1 - (n : ℝ) / 4)‖ ^ 2 : ℝ) : ℂ) := by
          congr 1; ext n
          have heq : (fun l : Λ ↦ c n * 𝓕 K (l.1 - (n : ℝ) / 4)) =
              fun l : Λ ↦ c n * ((‖𝓕 χ (l.1 - (n : ℝ) / 4)‖ ^ 2 : ℝ) : ℂ) := by
            ext l; rw [h𝓕_K]
          rw [heq, tsum_mul_left]
      _ = ∑' n : ℤ, c n := by
          congr 1; ext n
          have heq : (∑' l : Λ, ((‖𝓕 χ (l.1 - (n : ℝ) / 4)‖ ^ 2 : ℝ) : ℂ)) =
              (((∑' l : Λ, ‖𝓕 χ (l.1 - (n : ℝ) / 4)‖ ^ 2 : ℝ) : ℝ) : ℂ) := by
            exact ((Complex.ofRealCLM.map_tsum (hfib_sum n).1)).symm
          rw [heq, (hfib_sum n).2, Complex.ofReal_one, mul_one]
      _ = 1 := hsum_c_one
  have hsinc_summ : Summable fun l : Λ ↦ r * (Real.sinc (Real.pi * r * l.1)) ^ 2 := by
    have h := (hG_summ_Λ.hasSum.mapL Complex.reCLM).summable
    refine h.congr fun l ↦ ?_
    simp only [Complex.reCLM_apply, hG_sinc l.1, Complex.ofReal_re]
  have hsinc_one : (∑' l : Λ, r * (Real.sinc (Real.pi * r * l.1)) ^ 2) = 1 := by
    have h := (hG_summ_Λ.hasSum.mapL Complex.reCLM).tsum_eq
    have hre_fun : (fun l : Λ ↦ Complex.reCLM (G l.1)) =
        fun l : Λ ↦ r * (Real.sinc (Real.pi * r * l.1)) ^ 2 := by
      ext l; simp only [Complex.reCLM_apply, hG_sinc l.1, Complex.ofReal_re]
    rw [hre_fun, hG_tsum_one, Complex.reCLM_apply, Complex.one_re] at h
    exact h
  exact ⟨hsinc_summ, hsinc_one⟩

end WienerLocalInversion

end Papers.arxiv_2508_15159
