module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Pirjol, "Error bound for the asymptotic
   expansion of the Hartman-Watson integral", arXiv:2504.04992,
   https://arxiv.org/abs/2504.04992. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04992.RhoOneSmallTau

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Six-Term Small-`τ` and Small-`t` Asymptotic Expansions at `ρ = 1`

This module derives the six-term small-`τ` expansion of `Im g(ξ(τ), 1)` (Section 3.1,
lines 308–312 of `ErrorBound.tex`) and integrates it term by term via Watson's lemma to obtain
the six-term small-`t` asymptotic expansion `\eqref{HWexprho1}` of `θ(1 / t, t)` (lines 315–319).
It also formalizes counterexamples refuting the printed sixth-term coefficients in lines 311 and
318 (`-96,439,937,879 / (5,734,608,285,656,250,000 √6)` and
`-96,439,937,879 / 582,563,381,400,000,000`), whose exact rational values are
`-136,866,795,413 / (7,532,521,605,984,375,000 √6)` and
`-136,866,795,413 / 765,208,544,100,000,000`.

## Main declarations

- `im_hwRationalIntegrand_one_smallTau_six`: six-term small-`τ` expansion of `Im g(ξ(τ), 1)` up to
  `O(τ^{11/2})`.
- `not_isBigO_im_hwRationalIntegrand_one_six_paper`: refutation of the `O(τ^{11/2})` remainder
  with the printed sixth coefficient of line 311.
- `delta_one_smallTau_five`: five-term small-`τ` expansion of `δ(τ, 1)` up to `O(τ^6)`.
- `vartheta_one_smallT_five`: five-term small-`t` expansion of `ϑ(t, 1)` up to `O(t^6)`.
- `hartmanWatsonTheta_one_smallT_six`: six-term small-`t` asymptotic expansion `\eqref{HWexprho1}`
  of `θ(1 / t, t)`.
- `not_isBigO_hartmanWatsonTheta_one_six_paper`: refutation of the `O(t^6)` remainder in
  `\eqref{HWexprho1}` with the printed `t^5` coefficient of line 318.

## Source correspondence

Formalizes equations (21)–(22) (`\eqref{HWexprho1}`, lines 305–321) of Section 3.1 in Dan Pirjol,
*Error bound for the asymptotic expansion of the Hartman-Watson integral* (`arXiv:2504.04992`).

## Formalization Notes

In lines 311 and 318 of `ErrorBound.tex`, the sixth term of the `ρ = 1` series for `Im g(τ, 1)`
and `\eqref{HWexprho1}` for `θ(1/t, t)` is printed with coefficient
`-96,439,937,879 / (5,734,608,285,656,250,000 √6)` and `-96,439,937,879 / 582,563,381,400,000,000`
respectively. Evaluating the exact `w^{10}` Taylor coefficient
`psiCoeff 10 = 136,866,795,413 / 179,935,911,960,989,184,000,000,000` gives
`-72 * (-24)^4 * psiCoeff 10 = -136,866,795,413 / 7,532,521,605,984,375,000` for `Im g(τ, 1)`
and `(103,95 / 32) * (-136,866,795,413 / (3 * 7,532,521,605,984,375,000)) =`
`-136,866,795,413 / 765,208,544,100,000,000` for `θ(1/t, t)`. Both the exact six-term expansions
(`im_hwRationalIntegrand_one_smallTau_six`, `hartmanWatsonTheta_one_smallT_six`) and formal
counterexamples refuting the printed sixth-term remainders
(`not_isBigO_im_hwRationalIntegrand_one_six_paper`,
`not_isBigO_hartmanWatsonTheta_one_six_paper`) are proved below.
-/

namespace Papers.arxiv_2504_04992

open Filter MeasureTheory Topology

@[expose] public section

/-! ### Six-Term Small-`τ` Expansion of `Im g(ξ(τ), 1)` -/

/-- Six-term small-`τ` expansion of `Im g(ξ(τ), 1)` up to `O(τ^{11/2})` (Section 3.1,
lines 308–312 of `ErrorBound.tex`, with exact rational coefficient at `τ^{9/2}`). -/
theorem im_hwRationalIntegrand_one_smallTau_six :
    (fun τ : ℝ ↦
      (hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im -
        (Real.sqrt (3 / 2) / Real.sqrt τ -
          (1 / 35) * Real.sqrt (3 / 2) * Real.sqrt τ +
          (7 / (2750 * Real.sqrt 6)) * τ ^ (3 / 2 : ℝ) -
          (44081 / (656906250 * Real.sqrt 6)) * τ ^ (5 / 2 : ℝ) +
          (1495665023 / (1039685521875000 * Real.sqrt 6)) * τ ^ (7 / 2 : ℝ) -
          (136866795413 / (7532521605984375000 * Real.sqrt 6)) * τ ^ (9 / 2 : ℝ))) =O[𝓝[>] 0]
      fun τ ↦ τ ^ (11 / 2 : ℝ) := by
  have hrhs : (fun τ : ℝ ↦ ‖wOfTau τ‖ ^ 11) =O[𝓝[>] 0] fun τ ↦ τ ^ (11 / 2 : ℝ) := by
    refine (norm_wOfTau_pow_odd_isBigO 5).congr' EventuallyEq.rfl (Eventually.of_forall fun τ ↦ ?_)
    dsimp only; norm_num
  have hO := (psiFun_div_w_sub_partialSum_isBigO 11).trans hrhs
  have him_O : (fun τ : ℝ ↦
      (hwRationalIntegrand 1 (steepestDescentPath 1 τ) -
        ∑ k ∈ Finset.range 12,
          (6 : ℂ) * (psiCoeff k : ℂ) * wOfTau τ ^ k / wOfTau τ).im) =O[𝓝[>] 0]
      fun τ ↦ τ ^ (11 / 2 : ℝ) := by
    obtain ⟨C, hC⟩ := hO.bound
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [hC] with τ hbd
    rw [Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans hbd
  refine him_O.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  rw [Complex.sub_im]
  congr 1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    psiCoeff_zero, psiCoeff_one, psiCoeff_two, psiCoeff_three, psiCoeff_four, psiCoeff_five,
    psiCoeff_six, psiCoeff_seven, psiCoeff_eight, psiCoeff_nine, psiCoeff_ten, Complex.add_im]
  have ht0 := wOfTau_term_zero_im hτ
  have ht1 : ((6 : ℂ) * ((2 / 15 : ℝ) : ℂ) * wOfTau τ ^ 1 / wOfTau τ).im = 0 := by
    simpa using wOfTau_term_odd_im hτ (2 / 15) 0
  have ht2 : ((6 : ℂ) * ((1 / 840 : ℝ) : ℂ) * wOfTau τ ^ 2 / wOfTau τ).im =
      -6 * (1 / 840) * (-24 : ℝ) ^ 0 * Real.sqrt 24 * τ ^ ((2 * ((0 : ℕ) : ℝ) + 1) / 2) := by
    simpa using wOfTau_term_even_im hτ (1 / 840) 0
  have ht3 : ((6 : ℂ) * ((-1 / 23625 : ℝ) : ℂ) * wOfTau τ ^ 3 / wOfTau τ).im = 0 := by
    simpa using wOfTau_term_odd_im hτ (-1 / 23625) 1
  have ht4 : ((6 : ℂ) * ((7 / 4752000 : ℝ) : ℂ) * wOfTau τ ^ 4 / wOfTau τ).im =
      -6 * (7 / 4752000) * (-24 : ℝ) ^ 1 * Real.sqrt 24 * τ ^ ((2 * ((1 : ℕ) : ℝ) + 1) / 2) := by
    simpa using wOfTau_term_even_im hτ (7 / 4752000) 1
  have ht5 : ((6 : ℂ) * ((-353 / 7094587500 : ℝ) : ℂ) * wOfTau τ ^ 5 / wOfTau τ).im = 0 := by
    simpa using wOfTau_term_odd_im hτ (-353 / 7094587500) 2
  have ht6 : ((6 : ℂ) * ((44081 / 27243216000000 : ℝ) : ℂ) * wOfTau τ ^ 6 / wOfTau τ).im =
      -6 * (44081 / 27243216000000) * (-24 : ℝ) ^ 2 * Real.sqrt 24 *
        τ ^ ((2 * ((2 : ℕ) : ℝ) + 1) / 2) := by
    simpa using wOfTau_term_even_im hτ (44081 / 27243216000000) 2
  have ht7 : ((6 : ℂ) * ((-761 / 15196606425000 : ℝ) : ℂ) * wOfTau τ ^ 7 / wOfTau τ).im = 0 := by
    simpa using wOfTau_term_odd_im hτ (-761 / 15196606425000) 3
  have ht8 :
      ((6 : ℂ) * ((1495665023 / 1034828111116800000000 : ℝ) : ℂ) *
        wOfTau τ ^ 8 / wOfTau τ).im =
      -6 * (1495665023 / 1034828111116800000000) * (-24 : ℝ) ^ 3 * Real.sqrt 24 *
        τ ^ ((2 * ((3 : ℕ) : ℝ) + 1) / 2) := by
    simpa using wOfTau_term_even_im hτ (1495665023 / 1034828111116800000000) 3
  have ht9 :
      ((6 : ℂ) * ((-3196177 / 85754450056275000000 : ℝ) : ℂ) * wOfTau τ ^ 9 / wOfTau τ).im = 0 := by
    simpa using wOfTau_term_odd_im hτ (-3196177 / 85754450056275000000) 4
  have ht10 :
      ((6 : ℂ) * ((136866795413 / 179935911960989184000000000 : ℝ) : ℂ) *
        wOfTau τ ^ 10 / wOfTau τ).im =
      -6 * (136866795413 / 179935911960989184000000000) * (-24 : ℝ) ^ 4 * Real.sqrt 24 *
        τ ^ ((2 * ((4 : ℕ) : ℝ) + 1) / 2) := by
    simpa using wOfTau_term_even_im hτ (136866795413 / 179935911960989184000000000) 4
  have ht11 : ((6 : ℂ) * (psiCoeff 11 : ℂ) * wOfTau τ ^ 11 / wOfTau τ).im = 0 := by
    simpa using wOfTau_term_odd_im hτ (psiCoeff 11) 5
  rw [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11]
  have hs24_32 : Real.sqrt 24 = 4 * Real.sqrt (3 / 2) := by
    rw [show (24 : ℝ) = 4 ^ 2 * (3 / 2) by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hs24_6 : Real.sqrt 24 = 2 * Real.sqrt 6 := by
    rw [show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hs6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs6_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrpow1 : τ ^ ((2 * ((0 : ℕ) : ℝ) + 1) / 2) = Real.sqrt τ := by
    norm_num [Real.sqrt_eq_rpow]
  have hrpow3 : τ ^ ((2 * ((1 : ℕ) : ℝ) + 1) / 2) = τ ^ (3 / 2 : ℝ) := by norm_num
  have hrpow5 : τ ^ ((2 * ((2 : ℕ) : ℝ) + 1) / 2) = τ ^ (5 / 2 : ℝ) := by norm_num
  have hrpow7 : τ ^ ((2 * ((3 : ℕ) : ℝ) + 1) / 2) = τ ^ (7 / 2 : ℝ) := by norm_num
  have hrpow9 : τ ^ ((2 * ((4 : ℕ) : ℝ) + 1) / 2) = τ ^ (9 / 2 : ℝ) := by norm_num
  rw [hrpow1, hrpow3, hrpow5, hrpow7, hrpow9]
  have hc1 : -6 * (1 / 840 : ℝ) * (-24 : ℝ) ^ (0 : ℕ) * Real.sqrt 24 =
      -(1 / 35) * Real.sqrt (3 / 2) := by
    rw [hs24_32]; ring
  have hc2 : -6 * (7 / 4752000 : ℝ) * (-24 : ℝ) ^ (1 : ℕ) * Real.sqrt 24 =
      7 / (2750 * Real.sqrt 6) := by
    rw [hs24_6]; field_simp [hs6_ne]; rw [hs6_sq]; ring
  have hc3 : -6 * (44081 / 27243216000000 : ℝ) * (-24 : ℝ) ^ (2 : ℕ) * Real.sqrt 24 =
      -(44081 / (656906250 * Real.sqrt 6)) := by
    rw [hs24_6]; field_simp [hs6_ne]; rw [hs6_sq]; ring
  have hc4 : -6 * (1495665023 / 1034828111116800000000 : ℝ) * (-24 : ℝ) ^ (3 : ℕ) * Real.sqrt 24 =
      1495665023 / (1039685521875000 * Real.sqrt 6) := by
    rw [hs24_6]; field_simp [hs6_ne]; rw [hs6_sq]; ring
  have hc5 :
      -6 * (136866795413 / 179935911960989184000000000 : ℝ) * (-24 : ℝ) ^ (4 : ℕ) * Real.sqrt 24 =
      -(136866795413 / (7532521605984375000 * Real.sqrt 6)) := by
    rw [hs24_6]; field_simp [hs6_ne]; rw [hs6_sq]; ring
  rw [hc1, hc2, hc3, hc4, hc5]
  ring

private lemma not_isBigO_rpow_nine_half_eleven_half {c : ℝ} (hc : c ≠ 0) :
    ¬ (fun τ : ℝ ↦ c * τ ^ (9 / 2 : ℝ)) =O[𝓝[>] 0] fun τ ↦ τ ^ (11 / 2 : ℝ) := by
  intro hO
  obtain ⟨C, hC⟩ := hO.bound
  set K := max C 1 + 1
  set δ := min (1 : ℝ) (|c| / K)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (abs_pos.mpr hc) (by positivity))
  have hmem : Set.Ioi (0 : ℝ) ∩ Metric.ball 0 δ ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos))
  obtain ⟨τ, ⟨hτ_pos, hτ_lt⟩, hbd⟩ := (Filter.Eventually.and hmem hC).exists
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ_pos] at hτ_lt
  have hpow : τ ^ (11 / 2 : ℝ) = τ * τ ^ (9 / 2 : ℝ) := by
    rw [← Real.rpow_one_add' hτ_pos.le (by norm_num)]
    norm_num
  have hrpow_pos : 0 < τ ^ (9 / 2 : ℝ) := Real.rpow_pos_of_pos hτ_pos _
  rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (Real.rpow_nonneg hτ_pos.le _),
    abs_of_pos hrpow_pos, hpow] at hbd
  have h1 : |c| ≤ C * τ := by
    have hmul : |c| * τ ^ (9 / 2 : ℝ) ≤ (C * τ) * τ ^ (9 / 2 : ℝ) := by
      calc |c| * τ ^ (9 / 2 : ℝ) ≤ C * (τ * τ ^ (9 / 2 : ℝ)) := hbd
        _ = (C * τ) * τ ^ (9 / 2 : ℝ) := by ring
    exact le_of_mul_le_mul_right hmul hrpow_pos
  have hτ_lt_bound : τ < |c| / K := hτ_lt.trans_le (min_le_right _ _)
  have h2 : C * τ ≤ K * τ := mul_le_mul_of_nonneg_right
    ((le_max_left C 1).trans (le_add_of_nonneg_right zero_le_one)) hτ_pos.le
  have h3 : K * τ < |c| := (lt_div_iff₀' (by positivity : 0 < K)).mp hτ_lt_bound
  linarith

/-- Counterexample refuting the `O(τ^{11/2})` remainder in line 311 of `ErrorBound.tex` when the
sixth coefficient `-136,866,795,413 / (7,532,521,605,984,375,000 √6)` is replaced by the printed
value `-96,439,937,879 / (5,734,608,285,656,250,000 √6)`. -/
theorem not_isBigO_im_hwRationalIntegrand_one_six_paper :
    ¬ (fun τ : ℝ ↦
      (hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im -
        (Real.sqrt (3 / 2) / Real.sqrt τ -
          (1 / 35) * Real.sqrt (3 / 2) * Real.sqrt τ +
          (7 / (2750 * Real.sqrt 6)) * τ ^ (3 / 2 : ℝ) -
          (44081 / (656906250 * Real.sqrt 6)) * τ ^ (5 / 2 : ℝ) +
          (1495665023 / (1039685521875000 * Real.sqrt 6)) * τ ^ (7 / 2 : ℝ) -
          (96439937879 / (5734608285656250000 * Real.sqrt 6)) * τ ^ (9 / 2 : ℝ))) =O[𝓝[>] 0]
      fun τ ↦ τ ^ (11 / 2 : ℝ) := by
  intro hO
  set cDiff : ℝ :=
    96439937879 / (5734608285656250000 * Real.sqrt 6) -
      136866795413 / (7532521605984375000 * Real.sqrt 6)
  have hc_ne : cDiff ≠ 0 := by
    have hs6_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    dsimp [cDiff]
    intro h0
    have hmul : (96439937879 / 5734608285656250000 -
        136866795413 / 7532521605984375000 : ℝ) / Real.sqrt 6 = 0 := by
      convert h0 using 1; ring
    have hnum := (div_eq_zero_iff.mp hmul).resolve_right hs6_ne
    norm_num at hnum
  have hdiff : (fun τ : ℝ ↦ cDiff * τ ^ (9 / 2 : ℝ)) =O[𝓝[>] 0] fun τ ↦ τ ^ (11 / 2 : ℝ) := by
    refine (hO.sub im_hwRationalIntegrand_one_smallTau_six).congr'
      (Eventually.of_forall fun τ ↦ ?_) EventuallyEq.rfl
    dsimp only [cDiff]; ring
  exact not_isBigO_rpow_nine_half_eleven_half hc_ne hdiff

/-! ### Five-Term Small-`τ` Expansion of `δ(τ, 1)` -/

/-- Five-term small-`τ` expansion of `δ(τ, 1)` up to `O(τ^6)`. -/
theorem delta_one_smallTau_five :
    (fun τ : ℝ ↦
      delta τ 1 -
        (-(1 / 35) * τ +
          (7 / 8250) * τ ^ 2 -
          (44081 / 1970718750) * τ ^ 3 +
          (1495665023 / 3119056565625000) * τ ^ 4 -
          (136866795413 / 22597564817953125000) * τ ^ 5)) =O[𝓝[>] 0]
      fun τ ↦ τ ^ 6 := by
  have hmul : (fun τ : ℝ ↦
      Real.sqrt (2 / 3) * Real.sqrt τ *
        ((hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im -
          (Real.sqrt (3 / 2) / Real.sqrt τ -
            (1 / 35) * Real.sqrt (3 / 2) * Real.sqrt τ +
            (7 / (2750 * Real.sqrt 6)) * τ ^ (3 / 2 : ℝ) -
            (44081 / (656906250 * Real.sqrt 6)) * τ ^ (5 / 2 : ℝ) +
            (1495665023 / (1039685521875000 * Real.sqrt 6)) * τ ^ (7 / 2 : ℝ) -
            (136866795413 / (7532521605984375000 * Real.sqrt 6)) * τ ^ (9 / 2 : ℝ)))) =O[𝓝[>] 0]
      fun τ ↦ τ ^ 6 := by
    obtain ⟨C, hC⟩ := im_hwRationalIntegrand_one_smallTau_six.bound
    refine Asymptotics.isBigO_iff.mpr ⟨Real.sqrt (2 / 3) * max C 0, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hC] with τ (hτ : 0 < τ) hbd
    have hpow : Real.sqrt τ * τ ^ (11 / 2 : ℝ) = τ ^ 6 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hτ, show (1 / 2 : ℝ) + 11 / 2 = (6 : ℕ) by norm_num,
        Real.rpow_natCast]
    have hrpow_nn : 0 ≤ τ ^ (11 / 2 : ℝ) := Real.rpow_nonneg hτ.le _
    rw [Real.norm_of_nonneg hrpow_nn] at hbd
    have hbd' : ‖(hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im -
        (Real.sqrt (3 / 2) / Real.sqrt τ -
          (1 / 35) * Real.sqrt (3 / 2) * Real.sqrt τ +
          (7 / (2750 * Real.sqrt 6)) * τ ^ (3 / 2 : ℝ) -
          (44081 / (656906250 * Real.sqrt 6)) * τ ^ (5 / 2 : ℝ) +
          (1495665023 / (1039685521875000 * Real.sqrt 6)) * τ ^ (7 / 2 : ℝ) -
          (136866795413 / (7532521605984375000 * Real.sqrt 6)) * τ ^ (9 / 2 : ℝ))‖ ≤
        max C 0 * τ ^ (11 / 2 : ℝ) :=
      hbd.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hrpow_nn)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (pow_nonneg hτ.le 6)]
    calc Real.sqrt (2 / 3) * Real.sqrt τ *
          ‖(hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im -
            (Real.sqrt (3 / 2) / Real.sqrt τ -
              (1 / 35) * Real.sqrt (3 / 2) * Real.sqrt τ +
              (7 / (2750 * Real.sqrt 6)) * τ ^ (3 / 2 : ℝ) -
              (44081 / (656906250 * Real.sqrt 6)) * τ ^ (5 / 2 : ℝ) +
              (1495665023 / (1039685521875000 * Real.sqrt 6)) * τ ^ (7 / 2 : ℝ) -
              (136866795413 / (7532521605984375000 * Real.sqrt 6)) * τ ^ (9 / 2 : ℝ))‖
      _ ≤ Real.sqrt (2 / 3) * Real.sqrt τ * (max C 0 * τ ^ (11 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hbd' (by positivity)
      _ = (Real.sqrt (2 / 3) * max C 0) * (Real.sqrt τ * τ ^ (11 / 2 : ℝ)) := by ring
      _ = (Real.sqrt (2 / 3) * max C 0) * τ ^ 6 := by rw [hpow]
  refine hmul.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  have hsτ_ne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  have hsτ_sq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ.le
  have hs_prod : Real.sqrt (2 / 3) * Real.sqrt (3 / 2) = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hs_div : Real.sqrt (2 / 3) / Real.sqrt 6 = 1 / 3 := by
    have h1 : Real.sqrt (2 / 3) * 3 = Real.sqrt 6 := by
      have h3 : Real.sqrt 9 = (3 : ℝ) := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc Real.sqrt (2 / 3) * 3 = Real.sqrt (2 / 3) * Real.sqrt 9 := by rw [h3]
        _ = Real.sqrt 6 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have hs6_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [div_eq_div_iff hs6_ne (by norm_num)]
    linarith
  have hp2 : Real.sqrt τ * τ ^ (3 / 2 : ℝ) = τ ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hτ, show (1 / 2 : ℝ) + 3 / 2 = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hp3 : Real.sqrt τ * τ ^ (5 / 2 : ℝ) = τ ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hτ, show (1 / 2 : ℝ) + 5 / 2 = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hp4 : Real.sqrt τ * τ ^ (7 / 2 : ℝ) = τ ^ 4 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hτ, show (1 / 2 : ℝ) + 7 / 2 = (4 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hp5 : Real.sqrt τ * τ ^ (9 / 2 : ℝ) = τ ^ 5 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hτ, show (1 / 2 : ℝ) + 9 / 2 = (5 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hdelta : delta τ 1 + 1 =
      Real.sqrt (2 / 3) * Real.sqrt τ *
        (hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im := by
    rw [delta_def, leadingCoeff_one, sub_add_cancel,
      div_eq_iff (Real.sqrt_pos.mpr (by norm_num)).ne']
    calc (hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im * Real.sqrt τ
      _ = 1 * Real.sqrt τ * (hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im := by ring
      _ = (Real.sqrt (2 / 3) * Real.sqrt (3 / 2)) * Real.sqrt τ *
            (hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im := by rw [hs_prod]
      _ = Real.sqrt (2 / 3) * Real.sqrt τ *
            (hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im * Real.sqrt (3 / 2) := by ring
  have ht0 : Real.sqrt (2 / 3) * Real.sqrt τ * (Real.sqrt (3 / 2) / Real.sqrt τ) = 1 := by
    calc Real.sqrt (2 / 3) * Real.sqrt τ * (Real.sqrt (3 / 2) / Real.sqrt τ)
      _ = (Real.sqrt (2 / 3) * Real.sqrt (3 / 2)) * (Real.sqrt τ / Real.sqrt τ) := by ring
      _ = 1 := by rw [hs_prod, div_self hsτ_ne, mul_one]
  have ht1 : Real.sqrt (2 / 3) * Real.sqrt τ * ((1 / 35) * Real.sqrt (3 / 2) * Real.sqrt τ) =
      (1 / 35) * τ := by
    calc Real.sqrt (2 / 3) * Real.sqrt τ * ((1 / 35) * Real.sqrt (3 / 2) * Real.sqrt τ)
      _ = (1 / 35) * (Real.sqrt (2 / 3) * Real.sqrt (3 / 2)) * (Real.sqrt τ * Real.sqrt τ) := by
          ring
      _ = (1 / 35) * τ := by rw [hs_prod, hsτ_sq, mul_one]
  have ht2 : Real.sqrt (2 / 3) * Real.sqrt τ * ((7 / (2750 * Real.sqrt 6)) * τ ^ (3 / 2 : ℝ)) =
      (7 / 8250) * τ ^ 2 := by
    calc Real.sqrt (2 / 3) * Real.sqrt τ * ((7 / (2750 * Real.sqrt 6)) * τ ^ (3 / 2 : ℝ))
      _ = (7 / 2750) * (Real.sqrt (2 / 3) / Real.sqrt 6) * (Real.sqrt τ * τ ^ (3 / 2 : ℝ)) := by
          ring
      _ = (7 / 8250) * τ ^ 2 := by rw [hs_div, hp2]; ring
  have ht3 :
      Real.sqrt (2 / 3) * Real.sqrt τ * ((44081 / (656906250 * Real.sqrt 6)) * τ ^ (5 / 2 : ℝ)) =
      (44081 / 1970718750) * τ ^ 3 := by
    calc Real.sqrt (2 / 3) * Real.sqrt τ *
          ((44081 / (656906250 * Real.sqrt 6)) * τ ^ (5 / 2 : ℝ))
      _ = (44081 / 656906250) * (Real.sqrt (2 / 3) / Real.sqrt 6) *
            (Real.sqrt τ * τ ^ (5 / 2 : ℝ)) := by ring
      _ = (44081 / 1970718750) * τ ^ 3 := by rw [hs_div, hp3]; ring
  have ht4 :
      Real.sqrt (2 / 3) * Real.sqrt τ *
        ((1495665023 / (1039685521875000 * Real.sqrt 6)) * τ ^ (7 / 2 : ℝ)) =
      (1495665023 / 3119056565625000) * τ ^ 4 := by
    calc Real.sqrt (2 / 3) * Real.sqrt τ *
          ((1495665023 / (1039685521875000 * Real.sqrt 6)) * τ ^ (7 / 2 : ℝ))
      _ = (1495665023 / 1039685521875000) * (Real.sqrt (2 / 3) / Real.sqrt 6) *
            (Real.sqrt τ * τ ^ (7 / 2 : ℝ)) := by ring
      _ = (1495665023 / 3119056565625000) * τ ^ 4 := by rw [hs_div, hp4]; ring
  have ht5 :
      Real.sqrt (2 / 3) * Real.sqrt τ *
        ((136866795413 / (7532521605984375000 * Real.sqrt 6)) * τ ^ (9 / 2 : ℝ)) =
      (136866795413 / 22597564817953125000) * τ ^ 5 := by
    calc Real.sqrt (2 / 3) * Real.sqrt τ *
          ((136866795413 / (7532521605984375000 * Real.sqrt 6)) * τ ^ (9 / 2 : ℝ))
      _ = (136866795413 / 7532521605984375000) * (Real.sqrt (2 / 3) / Real.sqrt 6) *
            (Real.sqrt τ * τ ^ (9 / 2 : ℝ)) := by ring
      _ = (136866795413 / 22597564817953125000) * τ ^ 5 := by rw [hs_div, hp5]; ring
  calc Real.sqrt (2 / 3) * Real.sqrt τ *
        ((hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im -
          (Real.sqrt (3 / 2) / Real.sqrt τ -
            (1 / 35) * Real.sqrt (3 / 2) * Real.sqrt τ +
            (7 / (2750 * Real.sqrt 6)) * τ ^ (3 / 2 : ℝ) -
            (44081 / (656906250 * Real.sqrt 6)) * τ ^ (5 / 2 : ℝ) +
            (1495665023 / (1039685521875000 * Real.sqrt 6)) * τ ^ (7 / 2 : ℝ) -
            (136866795413 / (7532521605984375000 * Real.sqrt 6)) * τ ^ (9 / 2 : ℝ)))
    _ = Real.sqrt (2 / 3) * Real.sqrt τ *
          (hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im -
        Real.sqrt (2 / 3) * Real.sqrt τ * (Real.sqrt (3 / 2) / Real.sqrt τ) +
        Real.sqrt (2 / 3) * Real.sqrt τ * ((1 / 35) * Real.sqrt (3 / 2) * Real.sqrt τ) -
        Real.sqrt (2 / 3) * Real.sqrt τ * ((7 / (2750 * Real.sqrt 6)) * τ ^ (3 / 2 : ℝ)) +
        Real.sqrt (2 / 3) * Real.sqrt τ * ((44081 / (656906250 * Real.sqrt 6)) * τ ^ (5 / 2 : ℝ)) -
        Real.sqrt (2 / 3) * Real.sqrt τ *
          ((1495665023 / (1039685521875000 * Real.sqrt 6)) * τ ^ (7 / 2 : ℝ)) +
        Real.sqrt (2 / 3) * Real.sqrt τ *
          ((136866795413 / (7532521605984375000 * Real.sqrt 6)) * τ ^ (9 / 2 : ℝ)) := by ring
    _ = (delta τ 1 + 1) - 1 + (1 / 35) * τ - (7 / 8250) * τ ^ 2 +
          (44081 / 1970718750) * τ ^ 3 - (1495665023 / 3119056565625000) * τ ^ 4 +
          (136866795413 / 22597564817953125000) * τ ^ 5 := by
        rw [← hdelta, ht0, ht1, ht2, ht3, ht4, ht5]
    _ = delta τ 1 -
          (-(1 / 35) * τ + (7 / 8250) * τ ^ 2 - (44081 / 1970718750) * τ ^ 3 +
            (1495665023 / 3119056565625000) * τ ^ 4 -
            (136866795413 / 22597564817953125000) * τ ^ 5) := by ring

/-! ### Watson's Lemma Integration and Six-Term Expansion `\eqref{HWexprho1}` -/

private lemma integrableOn_exp_neg_div_mul_rpow_half {t : ℝ} (ht : 0 < t) (m : ℕ) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ / t) * τ ^ ((m : ℝ) + 1 / 2)) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (by linarith [Nat.cast_nonneg (α := ℝ) m] : (-1 : ℝ) < (m : ℝ) + 1 / 2) one_pos
    (one_div_pos.mpr ht)
  refine h.congr (ae_of_all _ fun τ ↦ ?_)
  change τ ^ ((m : ℝ) + 1 / 2) * Real.exp (-(1 / t) * τ ^ (1 : ℝ)) =
    Real.exp (-τ / t) * τ ^ ((m : ℝ) + 1 / 2)
  rw [Real.rpow_one, show -(1 / t) * τ = -τ / t by ring, mul_comm]

private lemma integral_Ioi_exp_neg_div_mul_rpow_half {t : ℝ} (ht : 0 < t) :
    ∀ m : ℕ,
      ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / t) * τ ^ ((m : ℝ) + 1 / 2) =
        (∏ j ∈ Finset.range (m + 1), ((j : ℝ) + 1 / 2)) * t ^ (m + 1) *
          Real.sqrt (Real.pi * t)
  | 0 => by
      have h0 : ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / t) * τ ^ (((0 : ℕ) : ℝ) + 1 / 2) =
          ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / t) * Real.sqrt τ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
        rw [Nat.cast_zero, zero_add, Real.sqrt_eq_rpow]
      rw [h0]
      have hint0 : ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / t) * Real.sqrt τ =
          (1 / 2) * t * Real.sqrt (Real.pi * t) := by
        have hsub := integral_comp_rpow_Ioi_of_pos'
          (g := fun τ : ℝ ↦ Real.exp (-τ / t) * Real.sqrt τ) zero_lt_two le_rfl
        have hcongr :
            ∫ y in Set.Ioi (0 : ℝ),
                ((2 : ℝ) * y ^ ((2 : ℝ) - 1)) •
                  (Real.exp (-(y ^ (2 : ℝ)) / t) * Real.sqrt (y ^ (2 : ℝ))) =
              2 * ∫ y in Set.Ioi (0 : ℝ), y ^ 2 * Real.exp (-(1 / t) * y ^ 2) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
          have hy_pos : 0 < y := hy
          rw [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
            Real.sqrt_sq hy_pos.le, show -(y ^ 2) / t = -(1 / t) * y ^ 2 by ring]
          ring
        have hint_sq :
            IntegrableOn (fun y : ℝ ↦ y ^ 2 * Real.exp (-(1 / t) * y ^ 2)) (Set.Ioi 0) := by
          have hb : (fun y : ℝ ↦ y ^ 2 * Real.exp (-(1 / t) * y ^ 2)) =O[atTop]
              fun y : ℝ ↦ Real.exp (-(1 / (2 * t)) * y) := by
            rw [Asymptotics.isBigO_iff]
            refine ⟨1, ?_⟩
            have hge :=
              (tendsto_exp_mul_div_rpow_atTop
                (2 : ℝ) (1 / (2 * t)) (by positivity)).eventually_ge_atTop 1
            filter_upwards [eventually_ge_atTop (1 : ℝ), hge] with y hy1 hy_exp
            have hy_pos : 0 < y := zero_lt_one.trans_le hy1
            have hy2_le : y ^ 2 ≤ Real.exp ((1 / (2 * t)) * y) := by
              rw [← Real.rpow_ofNat]
              exact (one_le_div (Real.rpow_pos_of_pos hy_pos 2)).mp hy_exp
            have hexp_le : Real.exp (-(1 / t) * y ^ 2) ≤ Real.exp (-(1 / t) * y) := by
              apply Real.exp_le_exp.mpr
              have hysq : y ≤ y ^ 2 := by nlinarith
              have hpos : 0 < 1 / t := one_div_pos.mpr ht
              nlinarith
            rw [one_mul, Real.norm_of_nonneg (by positivity),
              Real.norm_of_nonneg (Real.exp_pos _).le]
            calc y ^ 2 * Real.exp (-(1 / t) * y ^ 2)
              _ ≤ Real.exp ((1 / (2 * t)) * y) * Real.exp (-(1 / t) * y) :=
                  mul_le_mul hy2_le hexp_le (Real.exp_pos _).le (Real.exp_pos _).le
              _ = Real.exp (-(1 / (2 * t)) * y) := by rw [← Real.exp_add]; congr 1; ring
          refine integrable_of_isBigO_exp_neg (by positivity : (0 : ℝ) < 1 / (2 * t)) ?_ hb
          fun_prop
        have hint_g : IntegrableOn (fun y : ℝ ↦ Real.exp (-(1 / t) * y ^ 2)) (Set.Ioi 0) :=
          (integrable_exp_neg_mul_sq (one_div_pos.mpr ht)).integrableOn
        have hibp_sq :
            ∫ y in Set.Ioi (0 : ℝ), y ^ 2 * Real.exp (-(1 / t) * y ^ 2) =
              (t / 2) * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(1 / t) * y ^ 2) := by
          let G : ℝ → ℝ := fun y ↦ -(t / 2) * y * Real.exp (-(1 / t) * y ^ 2)
          have hGc : ContinuousWithinAt G (Set.Ici 0) 0 :=
            (by dsimp [G]; fun_prop : Continuous G).continuousWithinAt
          have hGd : ∀ y ∈ Set.Ioi (0 : ℝ),
              HasDerivAt G (y ^ 2 * Real.exp (-(1 / t) * y ^ 2) -
                (t / 2) * Real.exp (-(1 / t) * y ^ 2)) y := by
            intro y _
            have h1 : HasDerivAt (fun x : ℝ ↦ -(t / 2) * x) (-(t / 2)) y := by
              simpa using (hasDerivAt_id y).const_mul (-(t / 2))
            have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(1 / t) * x ^ 2))
                ((-(1 / t) * (2 * y)) * Real.exp (-(1 / t) * y ^ 2)) y := by
              have hp : HasDerivAt (fun x : ℝ ↦ -(1 / t) * x ^ 2) (-(1 / t) * (2 * y)) y := by
                simpa using ((hasDerivAt_pow 2 y).const_mul (-(1 / t)))
              simpa [mul_comm] using hp.exp
            refine (h1.mul h2).congr_deriv ?_
            field_simp [ht.ne']
            ring
          have hGlim : Tendsto G atTop (𝓝 0) := by
            have h0 :
                Tendsto (fun y : ℝ ↦ -(t / 2) * (Real.exp ((1 / t) * y) / y)⁻¹) atTop (𝓝 0) := by
              simpa using
                ((tendsto_exp_mul_div_rpow_atTop
                  (1 : ℝ) (1 / t) (one_div_pos.mpr ht)).inv_tendsto_atTop).const_mul (-(t / 2))
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
            · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy1
              dsimp [G]
              have hy_pos : 0 < y := zero_lt_one.trans_le hy1
              have hysq : y ≤ y ^ 2 := by nlinarith
              have hexp_le : Real.exp (-(1 / t) * y ^ 2) ≤ Real.exp (-(1 / t) * y) := by
                apply Real.exp_le_exp.mpr
                have hpos : 0 < 1 / t := one_div_pos.mpr ht
                nlinarith
              have heq_rhs :
                  -(t / 2) * (Real.exp ((1 / t) * y) / y)⁻¹ =
                    -(t / 2) * y * Real.exp (-(1 / t) * y) := by
                rw [inv_div, div_eq_mul_inv, show -(1 / t) * y = -(1 / t * y) by ring,
                  Real.exp_neg]
                ring
              rw [heq_rhs]
              have hneg : -(t / 2) * y ≤ 0 := by nlinarith
              exact mul_le_mul_of_nonpos_left hexp_le hneg
            · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy1
              dsimp [G]
              have hy_pos : 0 < y := zero_lt_one.trans_le hy1
              have hneg : -(t / 2) * y ≤ 0 := by nlinarith
              exact mul_nonpos_of_nonpos_of_nonneg hneg (Real.exp_pos _).le
          have hftc0 := integral_Ioi_of_hasDerivAt_of_tendsto hGc hGd
            (hint_sq.sub (hint_g.const_mul (t / 2))) hGlim
          have hG0 : G 0 = 0 := by dsimp [G]; ring
          rw [hG0, sub_zero, integral_sub hint_sq (hint_g.const_mul (t / 2)),
            integral_const_mul, sub_eq_zero] at hftc0
          exact hftc0
        rw [← hsub, Real.zero_rpow (inv_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0)), hcongr, hibp_sq,
          integral_gaussian_Ioi (1 / t), Real.sqrt_div Real.pi_pos.le]
        have hsq_t : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
        rw [Real.sqrt_mul Real.pi_pos.le t]
        field_simp [hsq_t]
        rw [one_div, Real.sqrt_inv, inv_mul_cancel₀ hsq_t]
      rw [hint0, Finset.range_one, Finset.prod_singleton, Nat.cast_zero, zero_add, pow_one]
  | m + 1 => by
      let F : ℝ → ℝ := fun τ ↦ -t * τ ^ ((m + 1 : ℕ) + 1 / 2 : ℝ) * Real.exp (-τ / t)
      have hcont : ContinuousWithinAt F (Set.Ici 0) 0 := by
        have hc : Continuous F := by
          dsimp [F]
          fun_prop (disch := positivity)
        exact hc.continuousWithinAt
      have hderiv : ∀ τ ∈ Set.Ioi (0 : ℝ),
          HasDerivAt F (Real.exp (-τ / t) * τ ^ (((m + 1 : ℕ) : ℝ) + 1 / 2) -
            (((m : ℝ) + 1 + 1 / 2) * t) * (Real.exp (-τ / t) * τ ^ ((m : ℝ) + 1 / 2))) τ := by
        intro τ (hτ : 0 < τ)
        have hp : HasDerivAt (fun x : ℝ ↦ x ^ (((m + 1 : ℕ) : ℝ) + 1 / 2))
            ((((m + 1 : ℕ) : ℝ) + 1 / 2) * τ ^ (((m + 1 : ℕ) : ℝ) + 1 / 2 - 1)) τ :=
          Real.hasDerivAt_rpow_const (Or.inl hτ.ne')
        have hexp :
            HasDerivAt (fun x : ℝ ↦ Real.exp (-x / t)) ((-1 / t) * Real.exp (-τ / t)) τ := by
          have hlin : HasDerivAt (fun x : ℝ ↦ -x / t) (-1 / t) τ := by
            simpa [neg_div, div_eq_mul_inv] using (hasDerivAt_id τ).neg.mul_const (1 / t)
          simpa [mul_comm] using hlin.exp
        have hmul := (hp.const_mul (-t)).mul hexp
        refine hmul.congr_deriv ?_
        have hexp_eq : (((m + 1 : ℕ) : ℝ) + 1 / 2 - 1) = (m : ℝ) + 1 / 2 := by
          push_cast; ring
        have hexp_eq2 : (((m + 1 : ℕ) : ℝ) + 1 / 2) = (m : ℝ) + 1 + 1 / 2 := by
          push_cast; ring
        rw [hexp_eq, hexp_eq2]
        field_simp [ht.ne']
        ring
      have hint_diff : IntegrableOn
          (fun τ : ℝ ↦ Real.exp (-τ / t) * τ ^ (((m + 1 : ℕ) : ℝ) + 1 / 2) -
            (((m : ℝ) + 1 + 1 / 2) * t) * (Real.exp (-τ / t) * τ ^ ((m : ℝ) + 1 / 2)))
          (Set.Ioi 0) :=
        (integrableOn_exp_neg_div_mul_rpow_half ht (m + 1)).sub
          ((integrableOn_exp_neg_div_mul_rpow_half ht m).const_mul _)
      have hlim : Tendsto F atTop (𝓝 0) := by
        have hev : F =ᶠ[atTop] fun τ : ℝ ↦
            -t * (Real.exp ((1 / t) * τ) / τ ^ (((m + 1 : ℕ) : ℝ) + 1 / 2))⁻¹ := by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ _
          dsimp [F]
          rw [inv_div, show -τ / t = -((1 / t) * τ) by ring, Real.exp_neg, ← div_eq_mul_inv]
          ring
        rw [tendsto_congr' hev]
        have h0 := ((tendsto_exp_mul_div_rpow_atTop
          (((m + 1 : ℕ) : ℝ) + 1 / 2) (1 / t) (one_div_pos.mpr ht)).inv_tendsto_atTop).const_mul
          (-t)
        simpa using h0
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint_diff hlim
      have hF0 : F 0 = 0 := by
        dsimp [F]
        have hexp_ne : (((m + 1 : ℕ) : ℝ) + 1 / 2) ≠ 0 := by positivity
        rw [Real.zero_rpow hexp_ne, mul_zero, zero_mul]
      rw [hF0, sub_zero,
        integral_sub (integrableOn_exp_neg_div_mul_rpow_half ht (m + 1))
          ((integrableOn_exp_neg_div_mul_rpow_half ht m).const_mul _),
        integral_const_mul, sub_eq_zero] at hftc
      rw [hftc, integral_Ioi_exp_neg_div_mul_rpow_half ht m]
      simp only [Finset.prod_range_succ, pow_succ, Nat.cast_add, Nat.cast_one]
      ring

private lemma tendsto_exp_neg_div_mul_pow_zero_right {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (k : ℕ) :
    Tendsto (fun t : ℝ ↦ t * Real.exp (-τ₀ / (2 * t)) / t ^ k) (𝓝[>] 0) (𝓝 0) := by
  have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-τ₀ / (2 * t)) / t ^ k) (𝓝[>] 0) (𝓝 0) := by
    have h0 :=
      ((tendsto_exp_mul_div_rpow_atTop
        (k : ℝ) (τ₀ / 2) (by positivity)).inv_tendsto_atTop).comp hinv
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [Function.comp_def, Pi.inv_apply]
    rw [inv_div, Real.rpow_natCast, inv_pow, div_eq_mul_inv, ← Real.exp_neg, mul_comm]
    congr 1; congr 1; ring
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hmul := hid.mul hexp_lim
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  ring

private lemma delta_one_bounded_on_Ici {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ M₀ > (0 : ℝ), ∀ τ : ℝ, τ₀ ≤ τ → |delta τ 1| ≤ M₀ := by
  have hlim := Metric.tendsto_atTop.mp (tendsto_delta_atTop zero_lt_one) 1 zero_lt_one
  obtain ⟨T₁, hT₁⟩ := hlim
  set T := max τ₀ T₁
  have hcont : ContinuousOn (fun τ : ℝ ↦ delta τ 1) (Set.Icc τ₀ T) := by
    have hpath : ContinuousOn (steepestDescentPath 1) (Set.Icc τ₀ T) :=
      (continuousOn_steepestDescentPath zero_lt_one).mono
        (fun τ hτ ↦ (hτ₀.trans_le hτ.1).le)
    have hsinh : ContinuousOn (fun τ : ℝ ↦ Complex.sinh (steepestDescentPath 1 τ)) (Set.Icc τ₀ T) :=
      Complex.continuous_sinh.comp_continuousOn hpath
    have hden : ∀ τ ∈ Set.Icc τ₀ T,
        steepestDescentPath 1 τ + (1 : ℂ) * Complex.sinh (steepestDescentPath 1 τ) -
          Complex.I * Real.pi ≠ 0 := by
      intro τ hτ
      rw [← Complex.ofReal_one, ← deriv_hwPhase]
      exact deriv_hwPhase_steepestDescentPath_ne_zero zero_lt_one (hτ₀.trans_le hτ.1)
    have hg : ContinuousOn (fun τ : ℝ ↦ hwRationalIntegrand 1 (steepestDescentPath 1 τ))
        (Set.Icc τ₀ T) :=
      hsinh.div ((hpath.add (continuousOn_const.mul hsinh)).sub continuousOn_const) hden
    have him : ContinuousOn (fun τ : ℝ ↦ (hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im)
        (Set.Icc τ₀ T) :=
      Complex.continuous_im.comp_continuousOn hg
    have hsqrt : ContinuousOn Real.sqrt (Set.Icc τ₀ T) := Real.continuous_sqrt.continuousOn
    have hdiv : ContinuousOn
        (fun τ : ℝ ↦ ((hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im * Real.sqrt τ) /
          leadingCoeff 1 - 1) (Set.Icc τ₀ T) :=
      ((him.mul hsqrt).div_const _).sub continuousOn_const
    exact hdiv
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max (max B₁ 2) 1, by positivity, fun τ hτ ↦ ?_⟩
  rcases le_or_gt τ T with hle | hgt
  · have hb := hB₁ τ ⟨hτ, hle⟩
    rw [Real.norm_eq_abs] at hb
    exact hb.trans ((le_max_left B₁ 2).trans (le_max_left _ 1))
  · have hT1_le : T₁ ≤ τ := (le_max_right τ₀ T₁).trans hgt.le
    have hd := hT₁ τ hT1_le
    rw [Real.dist_eq, sub_neg_eq_add] at hd
    have habs : |delta τ 1| ≤ 2 := by
      have h1 := abs_sub_abs_le_abs_sub (delta τ 1) (-1)
      rw [sub_neg_eq_add, abs_neg, abs_one] at h1
      linarith
    exact habs.trans ((le_max_right B₁ 2).trans (le_max_left _ 1))

private lemma exp_neg_half_mul_one_add_pow_five_bdd :
    ∃ B > (0 : ℝ), ∀ τ : ℝ, 0 ≤ τ → Real.exp (-τ / 2) * (1 + τ ^ 5) ≤ B := by
  have hlim : Tendsto (fun τ : ℝ ↦ Real.exp (-τ / 2) * (1 + τ ^ 5)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ ↦ Real.exp (-τ / 2)) atTop (𝓝 0) := by
      have hev : (fun τ : ℝ ↦ Real.exp (-τ / 2)) =ᶠ[atTop]
          fun τ : ℝ ↦ (Real.exp ((1 / 2) * τ))⁻¹ := by
        filter_upwards with τ
        rw [show -τ / 2 = -((1 / 2) * τ) by ring, Real.exp_neg]
      rw [tendsto_congr' hev]
      exact (Real.tendsto_exp_atTop.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).inv_tendsto_atTop
    have h2 : Tendsto (fun τ : ℝ ↦ Real.exp (-τ / 2) * τ ^ 5) atTop (𝓝 0) := by
      have hev : (fun τ : ℝ ↦ Real.exp (-τ / 2) * τ ^ 5) =ᶠ[atTop]
          fun τ : ℝ ↦ (Real.exp ((1 / 2) * τ) / τ ^ (5 : ℝ))⁻¹ := by
        filter_upwards with τ
        rw [Real.rpow_ofNat, inv_div, show -τ / 2 = -((1 / 2) * τ) by ring, Real.exp_neg,
          div_eq_mul_inv]
        ring
      rw [tendsto_congr' hev]
      exact (tendsto_exp_mul_div_rpow_atTop 5 (1 / 2) (by norm_num)).inv_tendsto_atTop
    simpa [mul_add] using h1.add h2
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hlim 1 zero_lt_one)
  set T₀ := max T 0
  have hcont : ContinuousOn (fun τ : ℝ ↦ Real.exp (-τ / 2) * (1 + τ ^ 5)) (Set.Icc 0 T₀) := by
    have hc : Continuous (fun τ : ℝ ↦ Real.exp (-τ / 2) * (1 + τ ^ 5)) := by fun_prop
    exact hc.continuousOn
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max (max B₀ 1) 1, by positivity, fun τ hτ ↦ ?_⟩
  rcases le_or_gt τ T₀ with hle | hgt
  · have hb := hB₀ τ ⟨hτ, hle⟩
    rw [Real.norm_eq_abs] at hb
    exact (le_abs_self _).trans (hb.trans ((le_max_left B₀ 1).trans (le_max_left _ 1)))
  · have hd := hT τ ((le_max_left T 0).trans hgt.le)
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans (hd.le.trans ((le_max_right B₀ 1).trans (le_max_left _ 1)))

private lemma integral_Ioi_exp_neg_div_two_mul {t τ₀ : ℝ} (ht : 0 < t) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ / (2 * t))) (Set.Ioi τ₀) ∧
      ∫ τ in Set.Ioi τ₀, Real.exp (-τ / (2 * t)) = 2 * t * Real.exp (-τ₀ / (2 * t)) := by
  let F : ℝ → ℝ := fun τ ↦ -2 * t * Real.exp (-τ / (2 * t))
  have hcont : ContinuousWithinAt F (Set.Ici τ₀) τ₀ := by
    have hc : Continuous F := by dsimp [F]; fun_prop
    exact hc.continuousWithinAt
  have hderiv : ∀ τ ∈ Set.Ioi τ₀, HasDerivAt F (Real.exp (-τ / (2 * t))) τ := by
    intro τ _
    have hlin : HasDerivAt (fun x : ℝ ↦ -x / (2 * t)) (-1 / (2 * t)) τ := by
      simpa [neg_div, div_eq_mul_inv] using (hasDerivAt_id τ).neg.mul_const (1 / (2 * t))
    have hexp := hlin.exp.const_mul (-2 * t)
    refine hexp.congr_deriv ?_
    field_simp [ht.ne']
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hev : F =ᶠ[atTop] fun τ : ℝ ↦ -2 * t * (Real.exp ((1 / (2 * t)) * τ))⁻¹ := by
      filter_upwards with τ
      dsimp [F]
      rw [show -τ / (2 * t) = -((1 / (2 * t)) * τ) by ring, Real.exp_neg]
    rw [tendsto_congr' hev]
    have h0 :=
      ((Real.tendsto_exp_atTop.comp
        (tendsto_id.const_mul_atTop
          (by positivity : (0 : ℝ) < 1 / (2 * t)))).inv_tendsto_atTop).const_mul (-2 * t)
    simpa using h0
  have hint : IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ / (2 * t))) (Set.Ioi τ₀) :=
    integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun τ _ ↦ (Real.exp_pos _).le) hlim
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim
  refine ⟨hint, ?_⟩
  dsimp [F] at hftc
  linarith

/-- Five-term small-`t` expansion of `ϑ(t, 1)` up to `O(t^6)` as `t → 0⁺`. -/
theorem vartheta_one_smallT_five :
    (fun t : ℝ ↦
      vartheta t 1 -
        (-(1 / 70) * t +
          (7 / 11000) * t ^ 2 -
          (44081 / 1051050000) * t ^ 3 +
          (1495665023 / 475284810000000) * t ^ 4 -
          (136866795413 / 765208544100000000) * t ^ 5)) =O[𝓝[>] 0]
      fun t ↦ t ^ 6 := by
  let P5 : ℝ → ℝ := fun τ ↦
    -(1 / 35) * τ +
      (7 / 8250) * τ ^ 2 -
      (44081 / 1970718750) * τ ^ 3 +
      (1495665023 / 3119056565625000) * τ ^ 4 -
      (136866795413 / 22597564817953125000) * τ ^ 5
  let Q5 : ℝ → ℝ := fun τ ↦
    -(1 / 35) * τ ^ (1 / 2 : ℝ) +
      (7 / 8250) * τ ^ (3 / 2 : ℝ) -
      (44081 / 1970718750) * τ ^ (5 / 2 : ℝ) +
      (1495665023 / 3119056565625000) * τ ^ (7 / 2 : ℝ) -
      (136866795413 / 22597564817953125000) * τ ^ (9 / 2 : ℝ)
  have hQ5_eq : ∀ {τ : ℝ}, 0 < τ → Q5 τ = P5 τ / Real.sqrt τ := by
    intro τ hτ
    have hs_ne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
    have h1 : τ ^ (1 / 2 : ℝ) * Real.sqrt τ = τ := by
      rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hτ.le]
    have h2 : τ ^ (3 / 2 : ℝ) * Real.sqrt τ = τ ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hτ, show (3 / 2 : ℝ) + 1 / 2 = (2 : ℕ) by norm_num,
        Real.rpow_natCast]
    have h3 : τ ^ (5 / 2 : ℝ) * Real.sqrt τ = τ ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hτ, show (5 / 2 : ℝ) + 1 / 2 = (3 : ℕ) by norm_num,
        Real.rpow_natCast]
    have h4 : τ ^ (7 / 2 : ℝ) * Real.sqrt τ = τ ^ 4 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hτ, show (7 / 2 : ℝ) + 1 / 2 = (4 : ℕ) by norm_num,
        Real.rpow_natCast]
    have h5 : τ ^ (9 / 2 : ℝ) * Real.sqrt τ = τ ^ 5 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hτ, show (9 / 2 : ℝ) + 1 / 2 = (5 : ℕ) by norm_num,
        Real.rpow_natCast]
    dsimp [Q5, P5]
    rw [eq_div_iff hs_ne]
    calc (-(1 / 35) * τ ^ (1 / 2 : ℝ) + (7 / 8250) * τ ^ (3 / 2 : ℝ) -
            (44081 / 1970718750) * τ ^ (5 / 2 : ℝ) +
            (1495665023 / 3119056565625000) * τ ^ (7 / 2 : ℝ) -
            (136866795413 / 22597564817953125000) * τ ^ (9 / 2 : ℝ)) * Real.sqrt τ
      _ = -(1 / 35) * (τ ^ (1 / 2 : ℝ) * Real.sqrt τ) +
            (7 / 8250) * (τ ^ (3 / 2 : ℝ) * Real.sqrt τ) -
            (44081 / 1970718750) * (τ ^ (5 / 2 : ℝ) * Real.sqrt τ) +
            (1495665023 / 3119056565625000) * (τ ^ (7 / 2 : ℝ) * Real.sqrt τ) -
            (136866795413 / 22597564817953125000) * (τ ^ (9 / 2 : ℝ) * Real.sqrt τ) := by ring
      _ = -(1 / 35) * τ + (7 / 8250) * τ ^ 2 - (44081 / 1970718750) * τ ^ 3 +
            (1495665023 / 3119056565625000) * τ ^ 4 -
            (136866795413 / 22597564817953125000) * τ ^ 5 := by
          rw [h1, h2, h3, h4, h5]
  obtain ⟨C₀, hC₀⟩ := delta_one_smallTau_five.bound
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hC₀)
  set τ₀ := min (r₀ / 2) 1
  have hτ₀_pos : 0 < τ₀ := lt_min (half_pos hr₀_pos) zero_lt_one
  have hsmall_bd : ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      |delta τ 1 / Real.sqrt τ - Q5 τ| ≤ max C₀ 0 * τ ^ (11 / 2 : ℝ) := by
    intro τ hτ hτ_le
    have hdist : dist τ 0 < r₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hτ]
      exact lt_of_le_of_lt hτ_le ((min_le_left _ _).trans_lt (half_lt_self hr₀_pos))
    have hbd := hr₀ hdist hτ
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hτ.le 6)] at hbd
    have hbd' : |delta τ 1 - P5 τ| ≤ max C₀ 0 * τ ^ 6 :=
      hbd.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (pow_nonneg hτ.le 6))
    have hs_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
    rw [hQ5_eq hτ, ← sub_div, abs_div, abs_of_pos hs_pos]
    calc |delta τ 1 - P5 τ| / Real.sqrt τ
      _ ≤ (max C₀ 0 * τ ^ 6) / Real.sqrt τ := div_le_div_of_nonneg_right hbd' hs_pos.le
      _ = max C₀ 0 * τ ^ (11 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hτ.le, ← Real.rpow_natCast τ 6,
            mul_assoc, ← Real.rpow_add hτ]
          congr 2; norm_num
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := delta_one_bounded_on_Ici hτ₀_pos
  obtain ⟨B, hB_pos, hB⟩ := exp_neg_half_mul_one_add_pow_five_bdd
  set C_tail : ℝ :=
    M₀ / Real.sqrt τ₀ + (1 / 35 + 7 / 8250 + 44081 / 1970718750 +
      1495665023 / 3119056565625000 + 136866795413 / 22597564817953125000)
  have htail_bd : ∀ τ : ℝ, τ₀ ≤ τ →
      |delta τ 1 / Real.sqrt τ - Q5 τ| ≤ C_tail * (1 + τ ^ 5) := by
    intro τ hτ
    have hτ_pos : 0 < τ := hτ₀_pos.trans_le hτ
    have hs_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ_pos
    have hs_ge : Real.sqrt τ₀ ≤ Real.sqrt τ := Real.sqrt_le_sqrt hτ
    have hdiv_le : |delta τ 1| / Real.sqrt τ ≤ M₀ / Real.sqrt τ₀ := by
      calc |delta τ 1| / Real.sqrt τ
        _ ≤ M₀ / Real.sqrt τ := div_le_div_of_nonneg_right (hM₀ τ hτ) hs_pos.le
        _ ≤ M₀ / Real.sqrt τ₀ :=
            div_le_div_of_nonneg_left hM₀_pos.le (Real.sqrt_pos.mpr hτ₀_pos) hs_ge
    have hrpow_le : ∀ r : ℝ, 0 ≤ r → r ≤ 5 → τ ^ r ≤ 1 + τ ^ 5 := by
      intro r hr0 hr5
      rcases le_or_gt τ 1 with hle1 | hgt1
      · exact (Real.rpow_le_one hτ_pos.le hle1 hr0).trans
          (le_add_of_nonneg_right (pow_nonneg hτ_pos.le 5))
      · calc τ ^ r ≤ τ ^ (5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hgt1.le hr5
          _ = τ ^ 5 := Real.rpow_natCast τ 5
          _ ≤ 1 + τ ^ 5 := le_add_of_nonneg_left zero_le_one
    have h1_le : (1 : ℝ) ≤ 1 + τ ^ 5 := le_add_of_nonneg_right (pow_nonneg hτ_pos.le 5)
    have hq_abs : |Q5 τ| ≤
        (1 / 35 + 7 / 8250 + 44081 / 1970718750 +
          1495665023 / 3119056565625000 + 136866795413 / 22597564817953125000) * (1 + τ ^ 5) := by
      dsimp [Q5]
      have ha1 := abs_sub (-(1 / 35) * τ ^ (1 / 2 : ℝ) + (7 / 8250) * τ ^ (3 / 2 : ℝ) -
        (44081 / 1970718750) * τ ^ (5 / 2 : ℝ) +
        (1495665023 / 3119056565625000) * τ ^ (7 / 2 : ℝ))
        ((136866795413 / 22597564817953125000) * τ ^ (9 / 2 : ℝ))
      have ha2 := abs_add_le (-(1 / 35) * τ ^ (1 / 2 : ℝ) + (7 / 8250) * τ ^ (3 / 2 : ℝ) -
        (44081 / 1970718750) * τ ^ (5 / 2 : ℝ))
        ((1495665023 / 3119056565625000) * τ ^ (7 / 2 : ℝ))
      have ha3 := abs_sub (-(1 / 35) * τ ^ (1 / 2 : ℝ) + (7 / 8250) * τ ^ (3 / 2 : ℝ))
        ((44081 / 1970718750) * τ ^ (5 / 2 : ℝ))
      have ha4 := abs_add_le (-(1 / 35) * τ ^ (1 / 2 : ℝ)) ((7 / 8250) * τ ^ (3 / 2 : ℝ))
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 35),
        abs_of_nonneg (Real.rpow_nonneg hτ_pos.le _)] at ha4
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 8250),
        abs_of_nonneg (Real.rpow_nonneg hτ_pos.le _)] at ha4
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 44081 / 1970718750),
        abs_of_nonneg (Real.rpow_nonneg hτ_pos.le _)] at ha3
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1495665023 / 3119056565625000),
        abs_of_nonneg (Real.rpow_nonneg hτ_pos.le _)] at ha2
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 136866795413 / 22597564817953125000),
        abs_of_nonneg (Real.rpow_nonneg hτ_pos.le _)] at ha1
      have hp1 := hrpow_le (1 / 2) (by norm_num) (by norm_num)
      have hp2 := hrpow_le (3 / 2) (by norm_num) (by norm_num)
      have hp3 := hrpow_le (5 / 2) (by norm_num) (by norm_num)
      have hp4 := hrpow_le (7 / 2) (by norm_num) (by norm_num)
      have hp5 := hrpow_le (9 / 2) (by norm_num) (by norm_num)
      nlinarith
    have htri := abs_sub (delta τ 1 / Real.sqrt τ) (Q5 τ)
    rw [abs_div, abs_of_pos hs_pos] at htri
    have hm_le : M₀ / Real.sqrt τ₀ ≤ (M₀ / Real.sqrt τ₀) * (1 + τ ^ 5) :=
      le_mul_of_one_le_right (by positivity) h1_le
    dsimp [C_tail]
    nlinarith
  obtain ⟨K_tail, hK_tail_pos, hK_tail⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp
      ((tendsto_exp_neg_div_mul_pow_zero_right hτ₀_pos 7).eventually
        (Metric.ball_mem_nhds 0 zero_lt_one)))
  set C_final : ℝ := max C₀ 0 * (10395 / 64) + 2 * C_tail * B / Real.sqrt Real.pi
  refine Asymptotics.isBigO_iff.mpr ⟨C_final, ?_⟩
  have hmem : Set.Ioi (0 : ℝ) ∩ Metric.ball 0 (min K_tail 1) ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min hK_tail_pos zero_lt_one)))
  filter_upwards [hmem] with t ⟨(ht_pos : 0 < t), ht_ball⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_ball
  have ht_lt_K : t < K_tail := ht_ball.trans_le (min_le_left _ _)
  have ht_le_one : t ≤ 1 := (ht_ball.trans_le (min_le_right _ _)).le
  have hint_Q5 : IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ / t) * Q5 τ) (Set.Ioi 0) := by
    dsimp [Q5]
    have i0 := (integrableOn_exp_neg_div_mul_rpow_half ht_pos 0).const_mul (-(1 / 35 : ℝ))
    have i1 := (integrableOn_exp_neg_div_mul_rpow_half ht_pos 1).const_mul (7 / 8250 : ℝ)
    have i2 := (integrableOn_exp_neg_div_mul_rpow_half ht_pos 2).const_mul
      (-(44081 / 1970718750 : ℝ))
    have i3 := (integrableOn_exp_neg_div_mul_rpow_half ht_pos 3).const_mul
      (1495665023 / 3119056565625000 : ℝ)
    have i4 := (integrableOn_exp_neg_div_mul_rpow_half ht_pos 4).const_mul
      (-(136866795413 / 22597564817953125000 : ℝ))
    have hsum := (((i0.add i1).add i2).add i3).add i4
    refine hsum.congr (ae_of_all _ fun τ ↦ ?_)
    dsimp only [Pi.add_apply]
    norm_num
    ring
  have hval_Q5 :
      (1 / Real.sqrt (Real.pi * t)) *
        ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / t) * Q5 τ =
      -(1 / 70) * t +
        (7 / 11000) * t ^ 2 -
        (44081 / 1051050000) * t ^ 3 +
        (1495665023 / 475284810000000) * t ^ 4 -
        (136866795413 / 765208544100000000) * t ^ 5 := by
    have i0 := (integrableOn_exp_neg_div_mul_rpow_half ht_pos 0).const_mul (-(1 / 35 : ℝ))
    have i1 := (integrableOn_exp_neg_div_mul_rpow_half ht_pos 1).const_mul (7 / 8250 : ℝ)
    have i2 := (integrableOn_exp_neg_div_mul_rpow_half ht_pos 2).const_mul
      (-(44081 / 1970718750 : ℝ))
    have i3 := (integrableOn_exp_neg_div_mul_rpow_half ht_pos 3).const_mul
      (1495665023 / 3119056565625000 : ℝ)
    have i4 := (integrableOn_exp_neg_div_mul_rpow_half ht_pos 4).const_mul
      (-(136866795413 / 22597564817953125000 : ℝ))
    have hcongr :
        ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / t) * Q5 τ =
          ∫ τ in Set.Ioi (0 : ℝ),
            ((-(1 / 35 : ℝ)) * (Real.exp (-τ / t) * τ ^ (((0 : ℕ) : ℝ) + 1 / 2)) +
              (7 / 8250 : ℝ) * (Real.exp (-τ / t) * τ ^ (((1 : ℕ) : ℝ) + 1 / 2)) +
              (-(44081 / 1970718750 : ℝ)) * (Real.exp (-τ / t) * τ ^ (((2 : ℕ) : ℝ) + 1 / 2)) +
              (1495665023 / 3119056565625000 : ℝ) *
                (Real.exp (-τ / t) * τ ^ (((3 : ℕ) : ℝ) + 1 / 2)) +
              (-(136866795413 / 22597564817953125000 : ℝ)) *
                (Real.exp (-τ / t) * τ ^ (((4 : ℕ) : ℝ) + 1 / 2))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
      dsimp only [Q5]
      norm_num
      ring
    have had1 :
        ∫ τ in Set.Ioi (0 : ℝ),
          ((-(1 / 35 : ℝ)) * (Real.exp (-τ / t) * τ ^ (((0 : ℕ) : ℝ) + 1 / 2)) +
            (7 / 8250 : ℝ) * (Real.exp (-τ / t) * τ ^ (((1 : ℕ) : ℝ) + 1 / 2))) =
          (∫ τ in Set.Ioi (0 : ℝ),
            (-(1 / 35 : ℝ)) * (Real.exp (-τ / t) * τ ^ (((0 : ℕ) : ℝ) + 1 / 2))) +
            ∫ τ in Set.Ioi (0 : ℝ),
              (7 / 8250 : ℝ) * (Real.exp (-τ / t) * τ ^ (((1 : ℕ) : ℝ) + 1 / 2)) :=
      integral_add i0 i1
    have had2 :
        ∫ τ in Set.Ioi (0 : ℝ),
          ((-(1 / 35 : ℝ)) * (Real.exp (-τ / t) * τ ^ (((0 : ℕ) : ℝ) + 1 / 2)) +
            (7 / 8250 : ℝ) * (Real.exp (-τ / t) * τ ^ (((1 : ℕ) : ℝ) + 1 / 2)) +
            (-(44081 / 1970718750 : ℝ)) * (Real.exp (-τ / t) * τ ^ (((2 : ℕ) : ℝ) + 1 / 2))) =
          (∫ τ in Set.Ioi (0 : ℝ),
            ((-(1 / 35 : ℝ)) * (Real.exp (-τ / t) * τ ^ (((0 : ℕ) : ℝ) + 1 / 2)) +
              (7 / 8250 : ℝ) * (Real.exp (-τ / t) * τ ^ (((1 : ℕ) : ℝ) + 1 / 2)))) +
            ∫ τ in Set.Ioi (0 : ℝ),
              (-(44081 / 1970718750 : ℝ)) * (Real.exp (-τ / t) * τ ^ (((2 : ℕ) : ℝ) + 1 / 2)) :=
      integral_add (i0.add i1) i2
    have had3 :
        ∫ τ in Set.Ioi (0 : ℝ),
          ((-(1 / 35 : ℝ)) * (Real.exp (-τ / t) * τ ^ (((0 : ℕ) : ℝ) + 1 / 2)) +
            (7 / 8250 : ℝ) * (Real.exp (-τ / t) * τ ^ (((1 : ℕ) : ℝ) + 1 / 2)) +
            (-(44081 / 1970718750 : ℝ)) * (Real.exp (-τ / t) * τ ^ (((2 : ℕ) : ℝ) + 1 / 2)) +
            (1495665023 / 3119056565625000 : ℝ) *
              (Real.exp (-τ / t) * τ ^ (((3 : ℕ) : ℝ) + 1 / 2))) =
          (∫ τ in Set.Ioi (0 : ℝ),
            ((-(1 / 35 : ℝ)) * (Real.exp (-τ / t) * τ ^ (((0 : ℕ) : ℝ) + 1 / 2)) +
              (7 / 8250 : ℝ) * (Real.exp (-τ / t) * τ ^ (((1 : ℕ) : ℝ) + 1 / 2)) +
              (-(44081 / 1970718750 : ℝ)) * (Real.exp (-τ / t) * τ ^ (((2 : ℕ) : ℝ) + 1 / 2)))) +
            ∫ τ in Set.Ioi (0 : ℝ),
              (1495665023 / 3119056565625000 : ℝ) *
                (Real.exp (-τ / t) * τ ^ (((3 : ℕ) : ℝ) + 1 / 2)) :=
      integral_add ((i0.add i1).add i2) i3
    have had4 :
        ∫ τ in Set.Ioi (0 : ℝ),
          ((-(1 / 35 : ℝ)) * (Real.exp (-τ / t) * τ ^ (((0 : ℕ) : ℝ) + 1 / 2)) +
            (7 / 8250 : ℝ) * (Real.exp (-τ / t) * τ ^ (((1 : ℕ) : ℝ) + 1 / 2)) +
            (-(44081 / 1970718750 : ℝ)) * (Real.exp (-τ / t) * τ ^ (((2 : ℕ) : ℝ) + 1 / 2)) +
            (1495665023 / 3119056565625000 : ℝ) *
              (Real.exp (-τ / t) * τ ^ (((3 : ℕ) : ℝ) + 1 / 2)) +
            (-(136866795413 / 22597564817953125000 : ℝ)) *
              (Real.exp (-τ / t) * τ ^ (((4 : ℕ) : ℝ) + 1 / 2))) =
          (∫ τ in Set.Ioi (0 : ℝ),
            ((-(1 / 35 : ℝ)) * (Real.exp (-τ / t) * τ ^ (((0 : ℕ) : ℝ) + 1 / 2)) +
              (7 / 8250 : ℝ) * (Real.exp (-τ / t) * τ ^ (((1 : ℕ) : ℝ) + 1 / 2)) +
              (-(44081 / 1970718750 : ℝ)) * (Real.exp (-τ / t) * τ ^ (((2 : ℕ) : ℝ) + 1 / 2)) +
              (1495665023 / 3119056565625000 : ℝ) *
                (Real.exp (-τ / t) * τ ^ (((3 : ℕ) : ℝ) + 1 / 2)))) +
            ∫ τ in Set.Ioi (0 : ℝ),
              (-(136866795413 / 22597564817953125000 : ℝ)) *
                (Real.exp (-τ / t) * τ ^ (((4 : ℕ) : ℝ) + 1 / 2)) :=
      integral_add (((i0.add i1).add i2).add i3) i4
    rw [hcongr, had4, had3, had2, had1,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul,
      integral_Ioi_exp_neg_div_mul_rpow_half ht_pos 0,
      integral_Ioi_exp_neg_div_mul_rpow_half ht_pos 1,
      integral_Ioi_exp_neg_div_mul_rpow_half ht_pos 2,
      integral_Ioi_exp_neg_div_mul_rpow_half ht_pos 3,
      integral_Ioi_exp_neg_div_mul_rpow_half ht_pos 4]
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat]
    have hspi_ne : Real.sqrt (Real.pi * t) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht_pos)).ne'
    field_simp [hspi_ne]
    ring
  have hdiff_int :
      vartheta t 1 -
          (-(1 / 70) * t +
            (7 / 11000) * t ^ 2 -
            (44081 / 1051050000) * t ^ 3 +
            (1495665023 / 475284810000000) * t ^ 4 -
            (136866795413 / 765208544100000000) * t ^ 5) =
        (1 / Real.sqrt (Real.pi * t)) *
          ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / t) * (delta τ 1 / Real.sqrt τ - Q5 τ) := by
    rw [vartheta_eq_integral_delta zero_lt_one ht_pos, ← hval_Q5, ← mul_sub,
      ← integral_sub (integrableOn_exp_mul_delta_div_sqrt zero_lt_one ht_pos) hint_Q5]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    ring
  let gRem : ℝ → ℝ := fun τ ↦ Real.exp (-τ / t) * |delta τ 1 / Real.sqrt τ - Q5 τ|
  let gTail : ℝ → ℝ :=
    (Set.Ioi τ₀).indicator fun τ : ℝ ↦ (C_tail * B) * Real.exp (-τ / (2 * t))
  let gMaj : ℝ → ℝ := fun τ ↦
    (max C₀ 0) * (Real.exp (-τ / t) * τ ^ (((5 : ℕ) : ℝ) + 1 / 2)) + gTail τ
  have hint_tail_ind : IntegrableOn gTail (Set.Ioi 0) := by
    have hinter : Set.Ioi τ₀ ∩ Set.Ioi (0 : ℝ) = Set.Ioi τ₀ :=
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hτ₀_pos.le)
    rw [integrableOn_indicator_iff
        (measurableSet_Ioi : MeasurableSet (Set.Ioi τ₀)).nullMeasurableSet, hinter]
    exact (integral_Ioi_exp_neg_div_two_mul ht_pos).1.const_mul (C_tail * B)
  have hint_maj : IntegrableOn gMaj (Set.Ioi 0) :=
    ((integrableOn_exp_neg_div_mul_rpow_half ht_pos 5).const_mul (max C₀ 0)).add hint_tail_ind
  have hgRem_int : IntegrableOn gRem (Set.Ioi 0) := by
    have hsub := (integrableOn_exp_mul_delta_div_sqrt zero_lt_one ht_pos).sub hint_Q5
    refine hsub.norm.congr (ae_of_all _ fun τ ↦ ?_)
    dsimp only [Pi.sub_apply, gRem]
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hpoint : ∀ τ ∈ Set.Ioi (0 : ℝ), gRem τ ≤ gMaj τ := by
    intro τ (hτ : 0 < τ)
    dsimp [gRem, gMaj, gTail]
    have h1_nn : 0 ≤ max C₀ 0 * (Real.exp (-τ / t) * τ ^ ((5 : ℝ) + 1 / 2)) := by positivity
    rcases le_or_gt τ τ₀ with hle | hgt
    · have hs := hsmall_bd τ hτ hle
      have hexp_eq : τ ^ ((5 : ℝ) + 1 / 2) = τ ^ (11 / 2 : ℝ) := by norm_num
      have hnot_mem : τ ∉ Set.Ioi τ₀ := not_lt.mpr hle
      rw [hexp_eq, Set.indicator_of_notMem hnot_mem, add_zero]
      calc Real.exp (-τ / t) * |delta τ 1 / Real.sqrt τ - Q5 τ|
        _ ≤ Real.exp (-τ / t) * (max C₀ 0 * τ ^ (11 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
        _ = max C₀ 0 * (Real.exp (-τ / t) * τ ^ (11 / 2 : ℝ)) := by ring
    · have ht := htail_bd τ hgt.le
      have hexp_split : Real.exp (-τ / t) = Real.exp (-τ / (2 * t)) * Real.exp (-τ / (2 * t)) := by
        rw [← Real.exp_add]
        congr 1; ring
      have hexp_mono : Real.exp (-τ / (2 * t)) ≤ Real.exp (-τ / 2) := by
        apply Real.exp_le_exp.mpr
        have hdiv : τ / 2 ≤ τ / (2 * t) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith
        rw [neg_div, neg_div]
        linarith
      rw [Set.indicator_of_mem hgt]
      calc Real.exp (-τ / t) * |delta τ 1 / Real.sqrt τ - Q5 τ|
        _ ≤ Real.exp (-τ / t) * (C_tail * (1 + τ ^ 5)) :=
            mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
        _ = C_tail * Real.exp (-τ / (2 * t)) * (Real.exp (-τ / (2 * t)) * (1 + τ ^ 5)) := by
            rw [hexp_split]; ring
        _ ≤ C_tail * Real.exp (-τ / (2 * t)) * (Real.exp (-τ / 2) * (1 + τ ^ 5)) := by
            gcongr
        _ ≤ C_tail * Real.exp (-τ / (2 * t)) * B := by
            gcongr
            exact hB τ hτ.le
        _ = (C_tail * B) * Real.exp (-τ / (2 * t)) := by ring
        _ ≤ max C₀ 0 * (Real.exp (-τ / t) * τ ^ ((5 : ℝ) + 1 / 2)) +
              (C_tail * B) * Real.exp (-τ / (2 * t)) := le_add_of_nonneg_left h1_nn
  have hnorm_le :
      ‖∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / t) * (delta τ 1 / Real.sqrt τ - Q5 τ)‖ ≤
        ∫ τ in Set.Ioi (0 : ℝ), gRem τ := by
    refine norm_integral_le_of_norm_le hgRem_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hint_mono : ∫ τ in Set.Ioi (0 : ℝ), gRem τ ≤ ∫ τ in Set.Ioi (0 : ℝ), gMaj τ :=
    setIntegral_mono_on hgRem_int hint_maj measurableSet_Ioi hpoint
  have htail_int_eval :
      ∫ τ in Set.Ioi (0 : ℝ), gTail τ =
        (C_tail * B) * (2 * t * Real.exp (-τ₀ / (2 * t))) := by
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioi τ₀ = Set.Ioi τ₀ :=
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hτ₀_pos.le)
    dsimp only [gTail]
    rw [setIntegral_indicator measurableSet_Ioi, hinter,
      integral_const_mul, (integral_Ioi_exp_neg_div_two_mul ht_pos).2]
  have hmaj_eval :
      ∫ τ in Set.Ioi (0 : ℝ), gMaj τ =
        max C₀ 0 * ((10395 / 64 : ℝ) * t ^ 6 * Real.sqrt (Real.pi * t)) +
          (C_tail * B) * (2 * t * Real.exp (-τ₀ / (2 * t))) := by
    have h1 := (integrableOn_exp_neg_div_mul_rpow_half ht_pos 5).const_mul (max C₀ 0)
    dsimp only [gMaj]
    rw [integral_add h1 hint_tail_ind, integral_const_mul,
      integral_Ioi_exp_neg_div_mul_rpow_half ht_pos 5, htail_int_eval]
    congr 2
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat]
    norm_num
  have htail_exp_le : t * Real.exp (-τ₀ / (2 * t)) ≤ t ^ 7 := by
    have hdist : dist t 0 < K_tail := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact ht_lt_K
    have hd := hK_tail hdist ht_pos
    rw [Real.dist_eq, sub_zero, abs_div,
      abs_of_pos (by positivity : 0 < t * Real.exp (-τ₀ / (2 * t))),
      abs_of_pos (pow_pos ht_pos 7), div_lt_one (pow_pos ht_pos 7)] at hd
    exact hd.le
  have hspi_pos : 0 < Real.sqrt (Real.pi * t) := Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht_pos)
  have ht7_le : t ^ 7 ≤ (1 / Real.sqrt Real.pi) * t ^ 6 * Real.sqrt (Real.pi * t) := by
    have ht_le_sqrt : t ≤ Real.sqrt t := by
      calc t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht_pos.le).symm
        _ ≤ Real.sqrt t * 1 := mul_le_mul_of_nonneg_left
            (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht_le_one) (Real.sqrt_nonneg _)
        _ = Real.sqrt t := mul_one _
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    calc t ^ 7 = t ^ 6 * t := by ring
      _ ≤ t ^ 6 * Real.sqrt t := mul_le_mul_of_nonneg_left ht_le_sqrt (pow_nonneg ht_pos.le 6)
      _ = (1 / Real.sqrt Real.pi) * t ^ 6 * (Real.sqrt Real.pi * Real.sqrt t) := by
          field_simp [hpi_ne]
      _ = (1 / Real.sqrt Real.pi) * t ^ 6 * Real.sqrt (Real.pi * t) := by
          rw [← Real.sqrt_mul Real.pi_pos.le t]
  have htail_scale :
      (C_tail * B) * (2 * t * Real.exp (-τ₀ / (2 * t))) ≤
        (2 * C_tail * B / Real.sqrt Real.pi) * t ^ 6 * Real.sqrt (Real.pi * t) := by
    calc (C_tail * B) * (2 * t * Real.exp (-τ₀ / (2 * t)))
      _ = (2 * C_tail * B) * (t * Real.exp (-τ₀ / (2 * t))) := by ring
      _ ≤ (2 * C_tail * B) * t ^ 7 := mul_le_mul_of_nonneg_left htail_exp_le (by positivity)
      _ ≤ (2 * C_tail * B) * ((1 / Real.sqrt Real.pi) * t ^ 6 * Real.sqrt (Real.pi * t)) :=
          mul_le_mul_of_nonneg_left ht7_le (by positivity)
      _ = (2 * C_tail * B / Real.sqrt Real.pi) * t ^ 6 * Real.sqrt (Real.pi * t) := by ring
  rw [hdiff_int, Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hspi_pos),
    Real.norm_of_nonneg (pow_nonneg ht_pos.le 6)]
  have hint_abs :
      |∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / t) * (delta τ 1 / Real.sqrt τ - Q5 τ)| ≤
        C_final * t ^ 6 * Real.sqrt (Real.pi * t) := by
    calc |∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / t) * (delta τ 1 / Real.sqrt τ - Q5 τ)|
      _ ≤ ∫ τ in Set.Ioi (0 : ℝ), gRem τ := hnorm_le
      _ ≤ ∫ τ in Set.Ioi (0 : ℝ), gMaj τ := hint_mono
      _ = max C₀ 0 * ((10395 / 64 : ℝ) * t ^ 6 * Real.sqrt (Real.pi * t)) +
            (C_tail * B) * (2 * t * Real.exp (-τ₀ / (2 * t))) := hmaj_eval
      _ ≤ max C₀ 0 * ((10395 / 64 : ℝ) * t ^ 6 * Real.sqrt (Real.pi * t)) +
            (2 * C_tail * B / Real.sqrt Real.pi) * t ^ 6 * Real.sqrt (Real.pi * t) :=
          add_le_add_right htail_scale _
      _ = C_final * t ^ 6 * Real.sqrt (Real.pi * t) := by dsimp [C_final]; ring
  calc (1 / Real.sqrt (Real.pi * t)) *
        |∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / t) * (delta τ 1 / Real.sqrt τ - Q5 τ)|
    _ ≤ (1 / Real.sqrt (Real.pi * t)) * (C_final * t ^ 6 * Real.sqrt (Real.pi * t)) :=
        mul_le_mul_of_nonneg_left hint_abs (one_div_nonneg.mpr hspi_pos.le)
    _ = C_final * t ^ 6 := by field_simp [hspi_pos.ne']

/-- Six-term small-`t` asymptotic expansion `\eqref{HWexprho1}` of `θ(1 / t, t)` (Section 3.1,
lines 315–319 of `ErrorBound.tex`, with exact rational coefficient at `t^5`). -/
theorem hartmanWatsonTheta_one_smallT_six :
    (fun t : ℝ ↦
      hartmanWatsonTheta (1 / t) t -
        (Real.sqrt 3 / (2 * Real.pi * t)) * Real.exp (1 / t) *
          (1 - (1 / 70) * t +
            (7 / 11000) * t ^ 2 -
            (44081 / 1051050000) * t ^ 3 +
            (1495665023 / 475284810000000) * t ^ 4 -
            (136866795413 / 765208544100000000) * t ^ 5)) =O[𝓝[>] 0]
      fun t ↦ t ^ 5 * Real.exp (1 / t) := by
  obtain ⟨C, hC⟩ := vartheta_one_smallT_five.bound
  refine Asymptotics.isBigO_iff.mpr ⟨(Real.sqrt 3 / (2 * Real.pi)) * max C 0, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hC] with t (ht : 0 < t) hbd
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg ht.le 6)] at hbd
  have hbd' :
      |vartheta t 1 -
        (-(1 / 70) * t +
          (7 / 11000) * t ^ 2 -
          (44081 / 1051050000) * t ^ 3 +
          (1495665023 / 475284810000000) * t ^ 4 -
          (136866795413 / 765208544100000000) * t ^ 5)| ≤ max C 0 * t ^ 6 :=
    hbd.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg ht.le 6))
  have hth : hartmanWatsonTheta (1 / t) t =
      (Real.sqrt 3 / (2 * Real.pi * t)) * Real.exp (1 / t) * (1 + vartheta t 1) := by
    have h := hartmanWatsonTheta_eq_vartheta zero_lt_one ht
    rw [leadingExponent_one, leadingAmplitude_one] at h
    have hexp : -(Real.pi ^ 2 / 2 - 1 - Real.pi ^ 2 / 2) / t = 1 / t := by ring
    rw [hexp] at h
    convert h using 1
    ring
  have hdiff :
      hartmanWatsonTheta (1 / t) t -
          (Real.sqrt 3 / (2 * Real.pi * t)) * Real.exp (1 / t) *
            (1 - (1 / 70) * t +
              (7 / 11000) * t ^ 2 -
              (44081 / 1051050000) * t ^ 3 +
              (1495665023 / 475284810000000) * t ^ 4 -
              (136866795413 / 765208544100000000) * t ^ 5) =
        ((Real.sqrt 3 / (2 * Real.pi * t)) * Real.exp (1 / t)) *
          (vartheta t 1 -
            (-(1 / 70) * t +
              (7 / 11000) * t ^ 2 -
              (44081 / 1051050000) * t ^ 3 +
              (1495665023 / 475284810000000) * t ^ 4 -
              (136866795413 / 765208544100000000) * t ^ 5)) := by
    rw [hth]; ring
  rw [hdiff, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < (Real.sqrt 3 / (2 * Real.pi * t)) * Real.exp (1 / t)),
    Real.norm_of_nonneg (by positivity : 0 ≤ t ^ 5 * Real.exp (1 / t))]
  calc (Real.sqrt 3 / (2 * Real.pi * t)) * Real.exp (1 / t) *
        |vartheta t 1 -
          (-(1 / 70) * t +
            (7 / 11000) * t ^ 2 -
            (44081 / 1051050000) * t ^ 3 +
            (1495665023 / 475284810000000) * t ^ 4 -
            (136866795413 / 765208544100000000) * t ^ 5)|
    _ ≤ (Real.sqrt 3 / (2 * Real.pi * t)) * Real.exp (1 / t) * (max C 0 * t ^ 6) :=
        mul_le_mul_of_nonneg_left hbd' (by positivity)
    _ = ((Real.sqrt 3 / (2 * Real.pi)) * max C 0) * (t ^ 5 * Real.exp (1 / t)) := by
        field_simp [ht.ne']

/-- Counterexample refuting the `O(t^6)` remainder in `\eqref{HWexprho1}` (line 318 of
`ErrorBound.tex`) when the `t^5` coefficient `-136,866,795,413 / 765,208,544,100,000,000` is
replaced by the printed value `-96,439,937,879 / 582,563,381,400,000,000`. -/
theorem not_isBigO_hartmanWatsonTheta_one_six_paper :
    ¬ (fun t : ℝ ↦
      hartmanWatsonTheta (1 / t) t -
        (Real.sqrt 3 / (2 * Real.pi * t)) * Real.exp (1 / t) *
          (1 - (1 / 70) * t +
            (7 / 11000) * t ^ 2 -
            (44081 / 1051050000) * t ^ 3 +
            (1495665023 / 475284810000000) * t ^ 4 -
            (96439937879 / 582563381400000000) * t ^ 5)) =O[𝓝[>] 0]
      fun t ↦ t ^ 5 * Real.exp (1 / t) := by
  intro hO
  set cDiff : ℝ :=
    96439937879 / 582563381400000000 - 136866795413 / 765208544100000000
  have hc_ne : cDiff ≠ 0 := by dsimp [cDiff]; norm_num
  have hdiff :
      (fun t : ℝ ↦
        (Real.sqrt 3 / (2 * Real.pi * t)) * Real.exp (1 / t) * (cDiff * t ^ 5)) =O[𝓝[>] 0]
      fun t ↦ t ^ 5 * Real.exp (1 / t) := by
    refine (hO.sub hartmanWatsonTheta_one_smallT_six).congr'
      (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only [cDiff]; ring
  obtain ⟨C, hC⟩ := hdiff.bound
  set cPref : ℝ := Real.sqrt 3 * |cDiff| / (2 * Real.pi)
  have hpref_pos : 0 < cPref := by
    dsimp [cPref]
    exact div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (abs_pos.mpr hc_ne))
      (mul_pos two_pos Real.pi_pos)
  set K := max C 1 + 1
  set δ := cPref / K
  have hδ_pos : 0 < δ := div_pos hpref_pos (by positivity)
  have hmem : Set.Ioi (0 : ℝ) ∩ Metric.ball 0 δ ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos))
  obtain ⟨t, ⟨(ht_pos : 0 < t), ht_lt⟩, hbd⟩ := (Filter.Eventually.and hmem hC).exists
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_lt
  have hfac_pos : 0 < t ^ 5 * Real.exp (1 / t) := by positivity
  have hlhs_eq :
      ‖(Real.sqrt 3 / (2 * Real.pi * t)) * Real.exp (1 / t) * (cDiff * t ^ 5)‖ =
        (cPref / t) * (t ^ 5 * Real.exp (1 / t)) := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < Real.sqrt 3 / (2 * Real.pi * t)),
      abs_of_pos (Real.exp_pos _), abs_of_pos (pow_pos ht_pos 5)]
    dsimp [cPref]
    field_simp [ht_pos.ne']
  rw [hlhs_eq, Real.norm_of_nonneg hfac_pos.le] at hbd
  have h1 : cPref / t ≤ C := le_of_mul_le_mul_right hbd hfac_pos
  have h2 : cPref ≤ C * t := (div_le_iff₀ ht_pos).mp h1
  have h3 : C * t ≤ K * t := mul_le_mul_of_nonneg_right
    ((le_max_left C 1).trans (le_add_of_nonneg_right zero_le_one)) ht_pos.le
  have h4 : K * t < cPref := (lt_div_iff₀' (by positivity : 0 < K)).mp ht_lt
  linarith

end

end Papers.arxiv_2504_04992
