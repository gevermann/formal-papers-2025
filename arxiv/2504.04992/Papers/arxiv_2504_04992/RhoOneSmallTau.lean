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

public import Papers.arxiv_2504_04992.ErrorBounds
public import Papers.arxiv_2504_04992.SmallTauSeries

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Small-`τ` Asymptotics and Proposition 2 at `ρ = 1`

This module connects the steepest-descent contour `ξ(τ) = i π + ζ(τ)` at `ρ = 1` for small
`τ > 0` to the analytic uniformizing coordinate `w = -i √(24 τ)` (`u = ζ(τ)^2 = vMap w`),
deriving:

1. The local series inversion `\eqref{zetaeq}` (`zeta_sq_smallTau`), the rational integrand
   expansion (`hwRationalIntegrand_one_smallTau`) together with the counterexample
   `not_isBigO_hwRationalIntegrand_one_paper` for the omitted `+(16 / 2625) τ` term in the
   unnumbered display of Section 3.1, the three-term imaginary-part expansion `\eqref{img2}`
   (`im_hwRationalIntegrand_one_smallTau_three`), and the quadratic expansion `\eqref{deltasol}`
   of `δ(τ, 1)` (`delta_one_smallTau`).
2. Real analyticity of `δ(·, 1)` on `(0, τ₀)` via the convergent even power series `deltaEvenFun`,
   completing the proof of Proposition 2 (`tendsto_delta_one_zero`,
   `tendsto_deriv_delta_one_zero`, `tendsto_iteratedDeriv_two_delta_one_zero`) and the small-`τ`
   monotonicity, convexity, and slope bounds (`eventually_deriv_and_secondDeriv_delta_one`).

## Main declarations

- `wOfTau`, `eventually_uMap_zeta_sq`, `eventually_zeta_sq_eq_vMap`,
  `eventually_hwRationalIntegrand_one_eq_psiFun`, `psiFun_div_w_sub_partialSum_isBigO`
- `zeta_sq_smallTau`, `hwRationalIntegrand_one_smallTau`,
  `not_isBigO_hwRationalIntegrand_one_paper`
- `im_hwRationalIntegrand_one_smallTau_three`, `delta_one_smallTau`
- `deltaEvenCoeff`, `deltaEvenSeries`, `deltaEvenFun`, `hasFPowerSeriesAt_deltaEvenFun`,
  `eventually_delta_one_eq_deltaEvenFun`, `eventually_analyticAt_delta_one`
- `tendsto_delta_one_zero`, `tendsto_deriv_delta_one_zero`,
  `tendsto_iteratedDeriv_two_delta_one_zero`, `proposition_two_rho_one`,
  `eventually_deriv_and_secondDeriv_delta_one`

## Source correspondence

Formalizes Proposition 2 and equations (15)–(20) (`\eqref{zetaeq}`, `\eqref{gzeta}`,
`\eqref{deltasol}`, `\eqref{img2}`) of Section 3.1 in Dan Pirjol,
*Error bound for the asymptotic expansion of the Hartman-Watson integral* (`arXiv:2504.04992`).

## Formalization Notes

In the unnumbered display for `g(τ)` (line 289 of `ErrorBound.tex`), the expansion is written as
`√(3 / 2) / √(-τ) + 4 / 5 + (1 / 35) √(3 / 2) √(-τ) + O(τ^{3/2})`, omitting the real linear term
`+(16 / 2625) τ` coming from `(6 / w) * psiCoeff 3 * w^3 = 6 * (-1 / 23625) * (-24 τ)`
(`w = -i √(24 τ)`). Both the sharp expansion (`hwRationalIntegrand_one_smallTau`) and the
refutation of the `O(τ^{3/2})` remainder without `+(16 / 2625) τ`
(`not_isBigO_hwRationalIntegrand_one_paper`) are proved below; because `+(16 / 2625) τ` is purely
real, `\eqref{img2}` (`im_hwRationalIntegrand_one_smallTau_three`) and `\eqref{deltasol}`
(`delta_one_smallTau`) are unaffected.
-/

namespace Papers.arxiv_2504_04992

open Filter Topology
open scoped NNReal ENNReal

@[expose] public section

/-! ### Uniformizing Coordinate Identification Along the Steepest-Descent Path -/

/-- Uniformizing coordinate `w(τ) = -i √(24 τ)` for `τ ≥ 0` at `ρ = 1`. -/
noncomputable def wOfTau (τ : ℝ) : ℂ :=
  -Complex.I * (Real.sqrt (24 * τ) : ℂ)

/-- Unfolding lemma for `wOfTau`. -/
theorem wOfTau_def (τ : ℝ) : wOfTau τ = -Complex.I * (Real.sqrt (24 * τ) : ℂ) := rfl

/-- Norm identity `‖wOfTau τ‖ = √(24 τ)` for `τ ≥ 0`. -/
theorem norm_wOfTau {τ : ℝ} (_hτ : 0 ≤ τ) : ‖wOfTau τ‖ = Real.sqrt (24 * τ) := by
  rw [wOfTau_def, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Square identity `wOfTau τ ^ 2 = -24 * τ` for `τ ≥ 0`. -/
theorem wOfTau_sq {τ : ℝ} (hτ : 0 ≤ τ) : wOfTau τ ^ 2 = -(24 : ℂ) * (τ : ℂ) := by
  rw [wOfTau_def, mul_pow, neg_sq, Complex.I_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (by positivity)]
  push_cast
  ring

/-- Limit `wOfTau τ → 0` as `τ → 0⁺`. -/
theorem tendsto_wOfTau_zero_right : Tendsto wOfTau (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hcont : Continuous wOfTau := by unfold wOfTau; fun_prop
  have h0 : wOfTau 0 = 0 := by simp [wOfTau_def]
  exact h0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_zeta_zero_right :
    Tendsto (fun τ : ℝ ↦ steepestDescentPath 1 τ - Complex.I * Real.pi)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hcont := (continuousOn_steepestDescentPath zero_lt_one).continuousWithinAt
    (Set.self_mem_Ici : (0 : ℝ) ∈ Set.Ici 0)
  have htend : Tendsto (steepestDescentPath 1) (𝓝[>] (0 : ℝ)) (𝓝 (Complex.I * Real.pi)) := by
    have h0 : steepestDescentPath 1 0 = Complex.I * Real.pi := by
      rw [steepestDescentPath_zero, saddlePoint_one]
    exact h0 ▸ hcont.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  simpa using htend.sub (tendsto_const_nhds (x := Complex.I * (Real.pi : ℂ)))

private lemma tendsto_zeta_sq_zero_right :
    Tendsto (fun τ : ℝ ↦ (steepestDescentPath 1 τ - Complex.I * Real.pi) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa using tendsto_zeta_zero_right.pow 2

/-- For sufficiently small `τ > 0`, `uMap ((ξ(τ) - i π)^2) = -i √(24 τ)`. -/
theorem eventually_uMap_zeta_sq :
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
      uMap ((steepestDescentPath 1 τ - Complex.I * Real.pi) ^ 2) = wOfTau τ := by
  let u : ℝ → ℂ := fun τ ↦ (steepestDescentPath 1 τ - Complex.I * Real.pi) ^ 2
  have hu_tend : Tendsto u (𝓝[>] 0) (𝓝 0) := tendsto_zeta_sq_zero_right
  have hb_tend : Tendsto (fun τ : ℝ ↦ bSeries (u τ)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_bSeries_zero.comp hu_tend
  have hbinv_re : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < ((bSeries (u τ))⁻¹).re := by
    have hinv : Tendsto (fun τ : ℝ ↦ (bSeries (u τ))⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa using hb_tend.inv₀ one_ne_zero
    have hlim : Tendsto (fun τ : ℝ ↦ ((bSeries (u τ))⁻¹).re) (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def] using (Complex.continuous_re.continuousAt.tendsto.comp hinv)
    exact hlim.eventually (eventually_gt_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hu_tend.eventually eventually_bSeries_sq, hbinv_re]
    with τ (hτ : 0 < τ) hbsq hre_pos
  have hphase := steepestDescentPath_one_sub_eq hτ.le
  set ζ := steepestDescentPath 1 τ - Complex.I * Real.pi
  have hcosh := cosh_eq_series ζ
  have hu_eq : u τ ^ 2 * aSeries (u τ) = -(24 : ℂ) * (τ : ℂ) := by
    have h1 : ζ ^ 2 / 2 - (1 + ζ ^ 2 / 2 + (ζ ^ 4 / 24) * aSeries (ζ ^ 2)) + 1 = (τ : ℂ) := by
      rw [← hcosh]; exact hphase
    dsimp [u]
    linear_combination -24 * h1
  have humap_sq : uMap (u τ) ^ 2 = wOfTau τ ^ 2 := by
    rw [uMap_def, mul_pow, hbsq, hu_eq, wOfTau_sq hτ.le]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp humap_sq with hpos | hneg
  · exact hpos
  · exfalso
    have hb_ne : bSeries (u τ) ≠ 0 := by
      intro h0
      rw [h0, Complex.inv_zero, Complex.zero_re] at hre_pos
      exact lt_irrefl 0 hre_pos
    have hu_val : u τ = (Complex.I * (Real.sqrt (24 * τ) : ℂ)) * (bSeries (u τ))⁻¹ := by
      rw [uMap_def, wOfTau_def, neg_mul, neg_neg] at hneg
      calc u τ = (u τ * bSeries (u τ)) * (bSeries (u τ))⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hb_ne, mul_one]
        _ = (Complex.I * (Real.sqrt (24 * τ) : ℂ)) * (bSeries (u τ))⁻¹ := by rw [hneg]
    have hu_im_pos : 0 < (u τ).im := by
      rw [hu_val, Complex.mul_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      have hs : 0 < Real.sqrt (24 * τ) := Real.sqrt_pos.mpr (by positivity)
      nlinarith
    have hq := steepestDescentPath_one_sub_quadrant hτ
    have hu_im_neg : (u τ).im < 0 := by
      dsimp [u]
      rw [sq, Complex.mul_im]
      nlinarith [hq.1, hq.2.2]
    linarith

/-- For sufficiently small `τ > 0`, `(ξ(τ) - i π)^2 = vMap (-i √(24 τ))`. -/
theorem eventually_zeta_sq_eq_vMap :
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
      (steepestDescentPath 1 τ - Complex.I * Real.pi) ^ 2 = vMap (wOfTau τ) := by
  filter_upwards [eventually_uMap_zeta_sq,
    tendsto_zeta_sq_zero_right.eventually eventually_vMap_uMap] with τ hu hv
  rw [← hu, hv]

/-- Exact representation `g(ξ(τ), 1) = (6 / wOfTau τ) * psiFun (wOfTau τ)` for small `τ > 0`. -/
theorem eventually_hwRationalIntegrand_one_eq_psiFun :
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
      hwRationalIntegrand 1 (steepestDescentPath 1 τ) =
        (6 / wOfTau τ) * psiFun (wOfTau τ) := by
  have hs3_ne : ∀ᶠ u : ℂ in 𝓝 0, s3Series u ≠ 0 :=
    continuousAt_s3Series_zero.eventually_ne (by simp)
  have hb_ne : ∀ᶠ u : ℂ in 𝓝 0, bSeries u ≠ 0 :=
    tendsto_bSeries_zero.eventually_ne one_ne_zero
  filter_upwards [self_mem_nhdsWithin, eventually_uMap_zeta_sq,
    tendsto_zeta_sq_zero_right.eventually eventually_psiFun_uMap,
    tendsto_zeta_sq_zero_right.eventually hs3_ne,
    tendsto_zeta_sq_zero_right.eventually hb_ne]
    with τ (hτ : 0 < τ) humap hpsi hs3 hb
  set ζ := steepestDescentPath 1 τ - Complex.I * Real.pi
  have hζ_ne : ζ ≠ 0 := by
    have hq := steepestDescentPath_one_sub_quadrant hτ
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.zero_re] at hre
    linarith [hq.1]
  have hu_ne : ζ ^ 2 ≠ 0 := pow_ne_zero 2 hζ_ne
  have hg : hwRationalIntegrand 1 (steepestDescentPath 1 τ) =
      s1Series (ζ ^ 2) / (ζ ^ 2 * s3Series (ζ ^ 2)) := by
    have hadd : steepestDescentPath 1 τ = ζ + Complex.I * Real.pi := (sub_add_cancel _ _).symm
    rw [hadd, hwRationalIntegrand_one_add_I_mul_pi, sinh_sub_eq_series, sinh_eq_series]
    have hpow : ζ ^ 3 * s3Series (ζ ^ 2) = ζ * (ζ ^ 2 * s3Series (ζ ^ 2)) := by ring
    rw [hpow, mul_div_mul_left _ _ hζ_ne]
  rw [hg, ← humap, hpsi, uMap_def]
  field_simp [hu_ne, hb, hs3]

/-! ### Small-`τ` Asymptotic Inversion and Source Erratum on `g(τ)` -/

/-- Even-power norm bound `‖wOfTau τ‖ ^ (2 * m) =O[𝓝[>] 0] τ ^ m`. -/
theorem norm_wOfTau_pow_even_isBigO (m : ℕ) :
    (fun τ : ℝ ↦ ‖wOfTau τ‖ ^ (2 * m)) =O[𝓝[>] 0] fun τ ↦ τ ^ m := by
  refine Asymptotics.isBigO_iff.mpr ⟨24 ^ m, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  rw [norm_wOfTau hτ.le, pow_mul, Real.sq_sqrt (by positivity), mul_pow,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

/-- Odd-power norm bound `‖wOfTau τ‖ ^ (2 * m + 1) =O[𝓝[>] 0] τ ^ ((2 * m + 1) / 2)`. -/
theorem norm_wOfTau_pow_odd_isBigO (m : ℕ) :
    (fun τ : ℝ ↦ ‖wOfTau τ‖ ^ (2 * m + 1)) =O[𝓝[>] 0]
      fun τ ↦ τ ^ ((2 * (m : ℝ) + 1) / 2) := by
  refine Asymptotics.isBigO_iff.mpr ⟨24 ^ m * Real.sqrt 24, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  have h1 : ‖wOfTau τ‖ ^ (2 * m + 1) =
      (24 ^ m * Real.sqrt 24) * (τ ^ (m : ℝ) * τ ^ (1 / 2 : ℝ)) := by
    rw [norm_wOfTau hτ.le, pow_succ, pow_mul, Real.sq_sqrt (by positivity), mul_pow,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24), Real.sqrt_eq_rpow τ, Real.rpow_natCast]
    ring
  have h2 : τ ^ (m : ℝ) * τ ^ (1 / 2 : ℝ) = τ ^ ((2 * (m : ℝ) + 1) / 2) := by
    rw [← Real.rpow_add hτ]
    congr 1; ring
  rw [h1, h2, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg hτ.le _)]

/-- Small-`τ` series inversion `(ξ(τ) - i π)^2` matching line 285 of `ErrorBound.tex` with the
fourth-quadrant branch `√(-τ) = -i √τ`. -/
theorem zeta_sq_smallTau :
    (fun τ : ℝ ↦
      (steepestDescentPath 1 τ - Complex.I * Real.pi) ^ 2 -
        (2 * (Real.sqrt 6 : ℂ) * (-Complex.I * (Real.sqrt τ : ℂ)) +
          (2 / 5 : ℂ) * (τ : ℂ) +
          (2 / 35 : ℂ) * (Real.sqrt (2 / 3) : ℂ) *
            (-Complex.I * (Real.sqrt τ : ℂ)) ^ 3)) =O[𝓝[>] 0]
      fun τ ↦ τ ^ 2 := by
  have hcomp := (vMap_sub_cubic_isBigO.comp_tendsto tendsto_wOfTau_zero_right).trans
    (norm_wOfTau_pow_even_isBigO 2)
  refine hcomp.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, eventually_zeta_sq_eq_vMap] with τ (hτ : 0 < τ) hζ
  change vMap (wOfTau τ) -
      (wOfTau τ - (1 / 60 : ℂ) * wOfTau τ ^ 2 + (1 / 2520 : ℂ) * wOfTau τ ^ 3) =
    (steepestDescentPath 1 τ - Complex.I * Real.pi) ^ 2 -
      (2 * (Real.sqrt 6 : ℂ) * (-Complex.I * (Real.sqrt τ : ℂ)) +
        (2 / 5 : ℂ) * (τ : ℂ) +
        (2 / 35 : ℂ) * (Real.sqrt (2 / 3) : ℂ) * (-Complex.I * (Real.sqrt τ : ℂ)) ^ 3)
  rw [← hζ]
  congr 1
  have hs24 : Real.sqrt (24 * τ) = 2 * Real.sqrt 6 * Real.sqrt τ := by
    rw [Real.sqrt_mul (by norm_num), show (24 : ℝ) = 2 ^ 2 * 6 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hs6_sq : (Real.sqrt 6 : ℂ) ^ 2 = 6 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hs6_eq : (Real.sqrt 6 : ℂ) = 3 * (Real.sqrt (2 / 3) : ℂ) := by
    have hreal : Real.sqrt 6 = 3 * Real.sqrt (2 / 3) := by
      have h1 : Real.sqrt 9 = (3 : ℝ) := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc Real.sqrt 6 = Real.sqrt 9 * Real.sqrt (2 / 3) := by
            rw [← Real.sqrt_mul (by norm_num), show (9 : ℝ) * (2 / 3) = 6 by norm_num]
        _ = 3 * Real.sqrt (2 / 3) := by rw [h1]
    exact_mod_cast hreal
  have hτ_sq : (Real.sqrt τ : ℂ) ^ 2 = (τ : ℂ) := by
    exact_mod_cast Real.sq_sqrt hτ.le
  rw [wOfTau_def, hs24]
  push_cast
  have hterm1 : -(1 / 60 : ℂ) * (-Complex.I * (2 * (Real.sqrt 6 : ℂ) * (Real.sqrt τ : ℂ))) ^ 2 =
      (2 / 5 : ℂ) * (τ : ℂ) := by
    calc -(1 / 60 : ℂ) * (-Complex.I * (2 * (Real.sqrt 6 : ℂ) * (Real.sqrt τ : ℂ))) ^ 2
      _ = -(1 / 15 : ℂ) * Complex.I ^ 2 * (Real.sqrt 6 : ℂ) ^ 2 * (Real.sqrt τ : ℂ) ^ 2 := by ring
      _ = (2 / 5 : ℂ) * (τ : ℂ) := by rw [Complex.I_sq, hs6_sq, hτ_sq]; ring
  have hterm2 : (1 / 2520 : ℂ) * (-Complex.I * (2 * (Real.sqrt 6 : ℂ) * (Real.sqrt τ : ℂ))) ^ 3 =
      (2 / 35 : ℂ) * (Real.sqrt (2 / 3) : ℂ) * (-Complex.I * (Real.sqrt τ : ℂ)) ^ 3 := by
    calc (1 / 2520 : ℂ) * (-Complex.I * (2 * (Real.sqrt 6 : ℂ) * (Real.sqrt τ : ℂ))) ^ 3
      _ = (1 / 315 : ℂ) * (Real.sqrt 6 : ℂ) ^ 2 * (Real.sqrt 6 : ℂ) *
            (-Complex.I * (Real.sqrt τ : ℂ)) ^ 3 := by ring
      _ = (2 / 35 : ℂ) * (Real.sqrt (2 / 3) : ℂ) * (-Complex.I * (Real.sqrt τ : ℂ)) ^ 3 := by
          rw [hs6_sq, hs6_eq]; ring
  linear_combination hterm1 + hterm2

/-- General partial-sum remainder bound for `g(ξ(τ), 1) = (6 / w(τ)) * Ψ(w(τ))` as `τ → 0⁺`. -/
theorem psiFun_div_w_sub_partialSum_isBigO (N : ℕ) :
    (fun τ : ℝ ↦
      hwRationalIntegrand 1 (steepestDescentPath 1 τ) -
        ∑ k ∈ Finset.range (N + 1),
          (6 : ℂ) * (psiCoeff k : ℂ) * wOfTau τ ^ k / wOfTau τ) =O[𝓝[>] 0]
      fun τ ↦ ‖wOfTau τ‖ ^ N := by
  have hO := (hasFPowerSeriesAt_psiFun.isBigO_sub_partialSum_pow (N + 1)).comp_tendsto
    tendsto_wOfTau_zero_right
  obtain ⟨C, hC⟩ := hO.bound
  refine Asymptotics.isBigO_iff.mpr ⟨6 * max C 0, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_hwRationalIntegrand_one_eq_psiFun, hC]
    with τ (hτ : 0 < τ) hg hbd
  have hw_pos : 0 < ‖wOfTau τ‖ := by
    rw [norm_wOfTau hτ.le]
    exact Real.sqrt_pos.mpr (by positivity)
  change ‖psiFun (0 + wOfTau τ) - psiSeries.partialSum (N + 1) (wOfTau τ)‖ ≤
      C * ‖‖wOfTau τ‖ ^ (N + 1)‖ at hbd
  rw [zero_add, psiSeries_partialSum_eq, Real.norm_of_nonneg (by positivity)] at hbd
  have hdiff : hwRationalIntegrand 1 (steepestDescentPath 1 τ) -
      ∑ k ∈ Finset.range (N + 1), (6 : ℂ) * (psiCoeff k : ℂ) * wOfTau τ ^ k / wOfTau τ =
      (6 / wOfTau τ) *
        (psiFun (wOfTau τ) - ∑ k ∈ Finset.range (N + 1), (psiCoeff k : ℂ) * wOfTau τ ^ k) := by
    rw [hg, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hdiff, norm_mul, norm_div, Complex.norm_ofNat,
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) N)]
  have hbd' : ‖psiFun (wOfTau τ) -
      ∑ k ∈ Finset.range (N + 1), (psiCoeff k : ℂ) * wOfTau τ ^ k‖ ≤
      max C 0 * ‖wOfTau τ‖ ^ (N + 1) :=
    hbd.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  calc (6 / ‖wOfTau τ‖) *
        ‖psiFun (wOfTau τ) - ∑ k ∈ Finset.range (N + 1), (psiCoeff k : ℂ) * wOfTau τ ^ k‖
    _ ≤ (6 / ‖wOfTau τ‖) * (max C 0 * ‖wOfTau τ‖ ^ (N + 1)) :=
        mul_le_mul_of_nonneg_left hbd' (by positivity)
    _ = (6 * max C 0) * ‖wOfTau τ‖ ^ N := by
        rw [pow_succ']
        field_simp [hw_pos.ne']

/-- Imaginary part of `(6 : ℂ) * c * wOfTau τ ^ (2 * m + 1) / wOfTau τ` vanishes for real `c`. -/
theorem wOfTau_term_odd_im {τ : ℝ} (hτ : 0 < τ) (c : ℝ) (m : ℕ) :
    ((6 : ℂ) * (c : ℂ) * wOfTau τ ^ (2 * m + 1) / wOfTau τ).im = 0 := by
  have hs : 0 < Real.sqrt (24 * τ) := Real.sqrt_pos.mpr (by positivity)
  have hw_ne : wOfTau τ ≠ 0 := by
    rw [wOfTau_def]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hs.ne')
  have hpow : wOfTau τ ^ (2 * m + 1) / wOfTau τ = (-(24 : ℂ) * (τ : ℂ)) ^ m := by
    rw [pow_succ, mul_div_cancel_right₀ _ hw_ne, pow_mul, wOfTau_sq hτ.le]
  rw [mul_div_assoc, hpow]
  have hreal : (6 : ℂ) * (c : ℂ) * (-(24 : ℂ) * (τ : ℂ)) ^ m =
      ((6 * c * (-24 * τ) ^ m : ℝ) : ℂ) := by push_cast; ring
  rw [hreal, Complex.ofReal_im]

/-- Imaginary part of `(6 : ℂ) * c * wOfTau τ ^ (2 * m + 2) / wOfTau τ` for real `c`. -/
theorem wOfTau_term_even_im {τ : ℝ} (hτ : 0 < τ) (c : ℝ) (m : ℕ) :
    ((6 : ℂ) * (c : ℂ) * wOfTau τ ^ (2 * m + 2) / wOfTau τ).im =
      -6 * c * (-24 : ℝ) ^ m * Real.sqrt 24 * τ ^ ((2 * (m : ℝ) + 1) / 2) := by
  have hs : 0 < Real.sqrt (24 * τ) := Real.sqrt_pos.mpr (by positivity)
  have hw_ne : wOfTau τ ≠ 0 := by
    rw [wOfTau_def]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hs.ne')
  have hpow : wOfTau τ ^ (2 * m + 2) / wOfTau τ = (-(24 : ℂ) * (τ : ℂ)) ^ m * wOfTau τ := by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ, mul_div_cancel_right₀ _ hw_ne,
      pow_succ, pow_mul, wOfTau_sq hτ.le]
  rw [mul_div_assoc, hpow, wOfTau_def]
  have hval : (6 : ℂ) * (c : ℂ) * ((-(24 : ℂ) * (τ : ℂ)) ^ m *
      (-Complex.I * (Real.sqrt (24 * τ) : ℂ))) =
      Complex.I * ((-6 * c * (-24 * τ) ^ m * Real.sqrt (24 * τ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hval, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, zero_add, mul_pow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24),
    Real.sqrt_eq_rpow τ, ← Real.rpow_natCast τ m]
  have hrpow : τ ^ (m : ℝ) * τ ^ (1 / 2 : ℝ) = τ ^ ((2 * (m : ℝ) + 1) / 2) := by
    rw [← Real.rpow_add hτ]
    congr 1; ring
  calc -6 * c * ((-24) ^ m * τ ^ (m : ℝ)) * (Real.sqrt 24 * τ ^ (1 / 2 : ℝ))
    _ = -6 * c * (-24) ^ m * Real.sqrt 24 * (τ ^ (m : ℝ) * τ ^ (1 / 2 : ℝ)) := by ring
    _ = -6 * c * (-24) ^ m * Real.sqrt 24 * τ ^ ((2 * (m : ℝ) + 1) / 2) := by rw [hrpow]

/-- Imaginary part of the leading `k = 0` term `(6 : ℂ) * 1 * wOfTau τ ^ 0 / wOfTau τ`. -/
theorem wOfTau_term_zero_im {τ : ℝ} (hτ : 0 < τ) :
    ((6 : ℂ) * ((1 : ℝ) : ℂ) * wOfTau τ ^ 0 / wOfTau τ).im =
      Real.sqrt (3 / 2) / Real.sqrt τ := by
  have hs : 0 < Real.sqrt (24 * τ) := Real.sqrt_pos.mpr (by positivity)
  have hsC : (Real.sqrt (24 * τ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hdiv : (6 : ℂ) * ((1 : ℝ) : ℂ) * wOfTau τ ^ 0 / wOfTau τ =
      Complex.I * ((6 / Real.sqrt (24 * τ) : ℝ) : ℂ) := by
    rw [pow_zero, mul_one, Complex.ofReal_one, mul_one, wOfTau_def]
    push_cast
    rw [div_eq_iff (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hsC)]
    have hmul : (6 / (Real.sqrt (24 * τ) : ℂ)) * (Real.sqrt (24 * τ) : ℂ) = 6 :=
      div_mul_cancel₀ 6 hsC
    calc (6 : ℂ) = -((6 : ℂ) * Complex.I ^ 2) := by rw [Complex.I_sq]; ring
      _ = -((6 / (Real.sqrt (24 * τ) : ℂ)) * (Real.sqrt (24 * τ) : ℂ) * Complex.I ^ 2) := by
          rw [hmul]
      _ = (Complex.I * (6 / (Real.sqrt (24 * τ) : ℂ))) *
            (-Complex.I * (Real.sqrt (24 * τ) : ℂ)) := by ring
  rw [hdiv, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, zero_add, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24)]
  have h6 : 6 / Real.sqrt 24 = Real.sqrt (3 / 2) := by
    have h24 : Real.sqrt 24 = 4 * Real.sqrt (3 / 2) := by
      rw [show (24 : ℝ) = 4 ^ 2 * (3 / 2) by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h24]
    have hsq : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt (3 / 2) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]
    linarith
  rw [← div_div, h6]

/-- Sharp small-`τ` expansion of `g(ξ(τ), 1)` up to `O(τ^{3/2})`, including the real linear term
`+(16 / 2625) τ` omitted from the unnumbered display in line 289 of `ErrorBound.tex`. -/
theorem hwRationalIntegrand_one_smallTau :
    (fun τ : ℝ ↦
      hwRationalIntegrand 1 (steepestDescentPath 1 τ) -
        ((Real.sqrt (3 / 2) : ℂ) / (-Complex.I * (Real.sqrt τ : ℂ)) +
          (4 / 5 : ℂ) +
          (1 / 35 : ℂ) * (Real.sqrt (3 / 2) : ℂ) * (-Complex.I * (Real.sqrt τ : ℂ)) +
          (16 / 2625 : ℂ) * (τ : ℂ))) =O[𝓝[>] 0]
      fun τ ↦ τ ^ (3 / 2 : ℝ) := by
  have hrhs : (fun τ : ℝ ↦ ‖wOfTau τ‖ ^ 3) =O[𝓝[>] 0] fun τ ↦ τ ^ (3 / 2 : ℝ) := by
    refine (norm_wOfTau_pow_odd_isBigO 1).congr' EventuallyEq.rfl (Eventually.of_forall fun τ ↦ ?_)
    dsimp only; norm_num
  have hO := (psiFun_div_w_sub_partialSum_isBigO 3).trans hrhs
  refine hO.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  congr 1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    psiCoeff_zero, psiCoeff_one, psiCoeff_two, psiCoeff_three]
  have hsτ_ne : (Real.sqrt τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hτ).ne'
  have hw_ne : wOfTau τ ≠ 0 := by
    rw [wOfTau_def]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  have hs_ne : -Complex.I * (Real.sqrt τ : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hsτ_ne
  have hs24 : (Real.sqrt (24 * τ) : ℂ) = 4 * (Real.sqrt (3 / 2) : ℂ) * (Real.sqrt τ : ℂ) := by
    have hreal : Real.sqrt (24 * τ) = 4 * Real.sqrt (3 / 2) * Real.sqrt τ := by
      rw [Real.sqrt_mul (by norm_num), show (24 : ℝ) = 4 ^ 2 * (3 / 2) by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    exact_mod_cast hreal
  have hs32_sq : (Real.sqrt (3 / 2) : ℂ) ^ 2 = 3 / 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs24_ne : -Complex.I * (4 * (Real.sqrt (3 / 2) : ℂ) * (Real.sqrt τ : ℂ)) ≠ 0 := by
    rw [← hs24, ← wOfTau_def]
    exact hw_ne
  have ht0 : (6 : ℂ) * ((1 : ℝ) : ℂ) * wOfTau τ ^ 0 / wOfTau τ =
      (Real.sqrt (3 / 2) : ℂ) / (-Complex.I * (Real.sqrt τ : ℂ)) := by
    rw [pow_zero, mul_one, wOfTau_def, hs24]
    push_cast
    rw [div_eq_div_iff hs24_ne hs_ne]
    linear_combination -4 * (-Complex.I * (Real.sqrt τ : ℂ)) * hs32_sq
  have ht1 : (6 : ℂ) * ((2 / 15 : ℝ) : ℂ) * wOfTau τ ^ 1 / wOfTau τ = (4 / 5 : ℂ) := by
    rw [pow_one, mul_div_cancel_right₀ _ hw_ne]
    push_cast; norm_num
  have ht2 : (6 : ℂ) * ((1 / 840 : ℝ) : ℂ) * wOfTau τ ^ 2 / wOfTau τ =
      (1 / 35 : ℂ) * (Real.sqrt (3 / 2) : ℂ) * (-Complex.I * (Real.sqrt τ : ℂ)) := by
    calc (6 : ℂ) * ((1 / 840 : ℝ) : ℂ) * wOfTau τ ^ 2 / wOfTau τ
      _ = (6 : ℂ) * ((1 / 840 : ℝ) : ℂ) * (wOfTau τ ^ 2 / wOfTau τ) := by ring
      _ = (6 : ℂ) * ((1 / 840 : ℝ) : ℂ) * wOfTau τ := by
          rw [sq, mul_div_cancel_right₀ _ hw_ne]
      _ = (1 / 35 : ℂ) * (Real.sqrt (3 / 2) : ℂ) * (-Complex.I * (Real.sqrt τ : ℂ)) := by
          rw [wOfTau_def, hs24]; push_cast; ring
  have ht3 : (6 : ℂ) * ((-1 / 23625 : ℝ) : ℂ) * wOfTau τ ^ 3 / wOfTau τ =
      (16 / 2625 : ℂ) * (τ : ℂ) := by
    calc (6 : ℂ) * ((-1 / 23625 : ℝ) : ℂ) * wOfTau τ ^ 3 / wOfTau τ
      _ = (6 : ℂ) * ((-1 / 23625 : ℝ) : ℂ) * (wOfTau τ ^ 2 * (wOfTau τ / wOfTau τ)) := by ring
      _ = (6 : ℂ) * ((-1 / 23625 : ℝ) : ℂ) * (-(24 : ℂ) * (τ : ℂ)) := by
          rw [div_self hw_ne, mul_one, wOfTau_sq hτ.le]
      _ = (16 / 2625 : ℂ) * (τ : ℂ) := by push_cast; ring
  rw [ht0, ht1, ht2, ht3]

/-- Counterexample refuting the `O(τ^{3/2})` remainder printed in line 289 of `ErrorBound.tex`
when the real linear term `+(16 / 2625) τ` is omitted. -/
theorem not_isBigO_hwRationalIntegrand_one_paper :
    ¬ (fun τ : ℝ ↦
      hwRationalIntegrand 1 (steepestDescentPath 1 τ) -
        ((Real.sqrt (3 / 2) : ℂ) / (-Complex.I * (Real.sqrt τ : ℂ)) +
          (4 / 5 : ℂ) +
          (1 / 35 : ℂ) * (Real.sqrt (3 / 2) : ℂ) *
            (-Complex.I * (Real.sqrt τ : ℂ)))) =O[𝓝[>] 0]
      fun τ ↦ τ ^ (3 / 2 : ℝ) := by
  intro hO
  have hlin : (fun τ : ℝ ↦ (16 / 2625 : ℂ) * (τ : ℂ)) =O[𝓝[>] 0]
      fun τ ↦ τ ^ (3 / 2 : ℝ) := by
    refine (hO.sub hwRationalIntegrand_one_smallTau).congr'
      (Eventually.of_forall fun τ ↦ ?_) EventuallyEq.rfl
    dsimp only; ring
  obtain ⟨C, hC⟩ := hlin.bound
  set δ := (16 / (2625 * (max C 1 + 1))) ^ 2
  have hδ_pos : 0 < δ := by positivity
  have hmem : Set.Ioi (0 : ℝ) ∩ Metric.ball 0 δ ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos))
  obtain ⟨τ, ⟨hτ_pos, hτ_lt⟩, hbd⟩ := (Filter.Eventually.and hmem hC).exists
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ_pos] at hτ_lt
  have hpow : τ ^ (3 / 2 : ℝ) = τ * Real.sqrt τ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hτ_pos.le (by norm_num)]
    norm_num
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ_pos.le,
    Real.norm_of_nonneg (Real.rpow_nonneg hτ_pos.le _), hpow] at hbd
  have hnorm_c : ‖(16 / 2625 : ℂ)‖ = 16 / 2625 := by norm_num
  rw [hnorm_c] at hbd
  have h1 : (16 / 2625 : ℝ) ≤ C * Real.sqrt τ := by
    have hmul : (16 / 2625 : ℝ) * τ ≤ (C * Real.sqrt τ) * τ := by
      calc (16 / 2625 : ℝ) * τ ≤ C * (τ * Real.sqrt τ) := hbd
        _ = (C * Real.sqrt τ) * τ := by ring
    exact le_of_mul_le_mul_right hmul hτ_pos
  have hsτ_lt : Real.sqrt τ < 16 / (2625 * (max C 1 + 1)) := by
    have hsq := Real.sqrt_lt_sqrt hτ_pos.le hτ_lt
    rwa [Real.sqrt_sq (by positivity)] at hsq
  have h2 : C * Real.sqrt τ ≤ (max C 1) * Real.sqrt τ :=
    mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.sqrt_nonneg τ)
  have h3 : (max C 1) * Real.sqrt τ < (max C 1) * (16 / (2625 * (max C 1 + 1))) :=
    mul_lt_mul_of_pos_left hsτ_lt (lt_of_lt_of_le zero_lt_one (le_max_right C 1))
  have h4 : (max C 1) * (16 / (2625 * (max C 1 + 1))) < 16 / 2625 := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- Three-term small-`τ` expansion of `Im g(ξ(τ), 1)` (`\eqref{img2}`, line 294 of
`ErrorBound.tex`). -/
theorem im_hwRationalIntegrand_one_smallTau_three :
    (fun τ : ℝ ↦
      (hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im -
        (Real.sqrt (3 / 2) / Real.sqrt τ -
          (1 / 35) * Real.sqrt (3 / 2) * Real.sqrt τ +
          (7 / (2750 * Real.sqrt 6)) * τ ^ (3 / 2 : ℝ))) =O[𝓝[>] 0]
      fun τ ↦ τ ^ (5 / 2 : ℝ) := by
  have hrhs : (fun τ : ℝ ↦ ‖wOfTau τ‖ ^ 5) =O[𝓝[>] 0] fun τ ↦ τ ^ (5 / 2 : ℝ) := by
    refine (norm_wOfTau_pow_odd_isBigO 2).congr' EventuallyEq.rfl (Eventually.of_forall fun τ ↦ ?_)
    dsimp only; norm_num
  have hO := (psiFun_div_w_sub_partialSum_isBigO 5).trans hrhs
  have him_O : (fun τ : ℝ ↦
      (hwRationalIntegrand 1 (steepestDescentPath 1 τ) -
        ∑ k ∈ Finset.range 6, (6 : ℂ) * (psiCoeff k : ℂ) * wOfTau τ ^ k / wOfTau τ).im) =O[𝓝[>] 0]
      fun τ ↦ τ ^ (5 / 2 : ℝ) := by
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
    Complex.add_im]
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
  rw [ht0, ht1, ht2, ht3, ht4, ht5]
  have hs24_32 : Real.sqrt 24 = 4 * Real.sqrt (3 / 2) := by
    rw [show (24 : ℝ) = 4 ^ 2 * (3 / 2) by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hs24_6 : Real.sqrt 24 = 2 * Real.sqrt 6 := by
    rw [show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hs6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs6_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrpow12 : τ ^ ((2 * ((0 : ℕ) : ℝ) + 1) / 2) = Real.sqrt τ := by
    norm_num [Real.sqrt_eq_rpow]
  have hrpow32 : τ ^ ((2 * ((1 : ℕ) : ℝ) + 1) / 2) = τ ^ (3 / 2 : ℝ) := by norm_num
  rw [hrpow12, hrpow32]
  have hc1 : -6 * (1 / 840 : ℝ) * (-24 : ℝ) ^ (0 : ℕ) * Real.sqrt 24 =
      -(1 / 35) * Real.sqrt (3 / 2) := by
    rw [hs24_32]; ring
  have hc2 : -6 * (7 / 4752000 : ℝ) * (-24 : ℝ) ^ (1 : ℕ) * Real.sqrt 24 =
      7 / (2750 * Real.sqrt 6) := by
    rw [hs24_6]
    field_simp [hs6_ne]
    rw [hs6_sq]
    ring
  rw [hc1, hc2]
  ring

/-- Quadratic small-`τ` expansion of `δ(τ, 1)` (`\eqref{deltasol}`, line 278 of `ErrorBound.tex`):
`δ(τ, 1) = -(1 / 35) τ + (7 / 8250) τ^2 + O(τ^3)` as `τ → 0⁺`. -/
theorem delta_one_smallTau :
    (fun τ : ℝ ↦ delta τ 1 - (-(1 / 35) * τ + (7 / 8250) * τ ^ 2)) =O[𝓝[>] 0]
      fun τ ↦ τ ^ 3 := by
  have hmul : (fun τ : ℝ ↦
      Real.sqrt (2 / 3) * Real.sqrt τ *
        ((hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im -
          (Real.sqrt (3 / 2) / Real.sqrt τ -
            (1 / 35) * Real.sqrt (3 / 2) * Real.sqrt τ +
            (7 / (2750 * Real.sqrt 6)) * τ ^ (3 / 2 : ℝ)))) =O[𝓝[>] 0]
      fun τ ↦ τ ^ 3 := by
    obtain ⟨C, hC⟩ := im_hwRationalIntegrand_one_smallTau_three.bound
    refine Asymptotics.isBigO_iff.mpr ⟨Real.sqrt (2 / 3) * max C 0, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hC] with τ (hτ : 0 < τ) hbd
    have hpow : Real.sqrt τ * τ ^ (5 / 2 : ℝ) = τ ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hτ, show (1 / 2 : ℝ) + 5 / 2 = (3 : ℕ) by norm_num,
        Real.rpow_natCast]
    have hrpow_nn : 0 ≤ τ ^ (5 / 2 : ℝ) := Real.rpow_nonneg hτ.le _
    rw [Real.norm_of_nonneg hrpow_nn] at hbd
    have hbd' : ‖(hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im -
        (Real.sqrt (3 / 2) / Real.sqrt τ - (1 / 35) * Real.sqrt (3 / 2) * Real.sqrt τ +
          (7 / (2750 * Real.sqrt 6)) * τ ^ (3 / 2 : ℝ))‖ ≤ max C 0 * τ ^ (5 / 2 : ℝ) :=
      hbd.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hrpow_nn)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (pow_nonneg hτ.le 3)]
    calc Real.sqrt (2 / 3) * Real.sqrt τ *
          ‖(hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im -
            (Real.sqrt (3 / 2) / Real.sqrt τ - (1 / 35) * Real.sqrt (3 / 2) * Real.sqrt τ +
              (7 / (2750 * Real.sqrt 6)) * τ ^ (3 / 2 : ℝ))‖
      _ ≤ Real.sqrt (2 / 3) * Real.sqrt τ * (max C 0 * τ ^ (5 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hbd' (by positivity)
      _ = (Real.sqrt (2 / 3) * max C 0) * (Real.sqrt τ * τ ^ (5 / 2 : ℝ)) := by ring
      _ = (Real.sqrt (2 / 3) * max C 0) * τ ^ 3 := by rw [hpow]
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
  have hpow_tau2 : Real.sqrt τ * τ ^ (3 / 2 : ℝ) = τ ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hτ, show (1 / 2 : ℝ) + 3 / 2 = (2 : ℕ) by norm_num,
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
      _ = (7 / 8250) * τ ^ 2 := by rw [hs_div, hpow_tau2]; ring
  calc Real.sqrt (2 / 3) * Real.sqrt τ *
        ((hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im -
          (Real.sqrt (3 / 2) / Real.sqrt τ - (1 / 35) * Real.sqrt (3 / 2) * Real.sqrt τ +
            (7 / (2750 * Real.sqrt 6)) * τ ^ (3 / 2 : ℝ)))
    _ = Real.sqrt (2 / 3) * Real.sqrt τ *
          (hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im -
        Real.sqrt (2 / 3) * Real.sqrt τ *
          (Real.sqrt (3 / 2) / Real.sqrt τ - (1 / 35) * Real.sqrt (3 / 2) * Real.sqrt τ +
            (7 / (2750 * Real.sqrt 6)) * τ ^ (3 / 2 : ℝ)) := by ring
    _ = (delta τ 1 + 1) - Real.sqrt (2 / 3) * Real.sqrt τ * (Real.sqrt (3 / 2) / Real.sqrt τ) +
          Real.sqrt (2 / 3) * Real.sqrt τ * ((1 / 35) * Real.sqrt (3 / 2) * Real.sqrt τ) -
          Real.sqrt (2 / 3) * Real.sqrt τ * ((7 / (2750 * Real.sqrt 6)) * τ ^ (3 / 2 : ℝ)) := by
        rw [← hdelta]; ring
    _ = delta τ 1 - (-(1 / 35) * τ + (7 / 8250) * τ ^ 2) := by
        rw [ht0, ht1, ht2]; ring

/-! ### Real Analyticity of `δ(·, 1)` Near `0` and Proof of Proposition 2 -/

/-- Real Taylor coefficients of the even extension of `δ(·, 1)` around `τ = 0`:
`0` at `m = 0` and `psiCoeff (2 * m) * (-24)^m` for `m ≥ 1`. -/
noncomputable def deltaEvenCoeff (m : ℕ) : ℝ :=
  if m = 0 then 0 else psiCoeff (2 * m) * (-24 : ℝ) ^ m

/-- Unfolding lemma for `deltaEvenCoeff`. -/
theorem deltaEvenCoeff_def (m : ℕ) :
    deltaEvenCoeff m = if m = 0 then 0 else psiCoeff (2 * m) * (-24 : ℝ) ^ m := rfl

@[simp] theorem deltaEvenCoeff_zero : deltaEvenCoeff 0 = 0 := rfl

@[simp] theorem deltaEvenCoeff_succ (m : ℕ) :
    deltaEvenCoeff (m + 1) = psiCoeff (2 * (m + 1)) * (-24 : ℝ) ^ (m + 1) := rfl

/-- Formal power series `∑_{m ≥ 1} psiCoeff(2 m) (-24)^m τ^m` over `ℝ`. -/
noncomputable def deltaEvenSeries : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ deltaEvenCoeff

/-- Real-analytic extension `deltaEvenFun` of `δ(·, 1)` across `τ = 0`. -/
noncomputable def deltaEvenFun (τ : ℝ) : ℝ :=
  deltaEvenSeries.sum τ

/-- Positive convergence radius `0 < deltaEvenSeries.radius`. -/
theorem deltaEvenSeries_radius_pos : 0 < deltaEvenSeries.radius := by
  obtain ⟨r, hr_pos, hr_lt⟩ :=
    ENNReal.lt_iff_exists_nnreal_btwn.mp hasFPowerSeriesAt_psiFun.radius_pos
  obtain ⟨C, _hC_pos, hbd⟩ := psiSeries.norm_mul_pow_le_of_lt_radius hr_lt
  have hr_nn_pos : (0 : ℝ≥0) < r := mod_cast hr_pos
  have hr_real_pos : (0 : ℝ) < (r : ℝ) := mod_cast hr_pos
  set ρ : ℝ≥0 := r ^ 2 / 24
  have hρ_nn_pos : (0 : ℝ≥0) < ρ := by
    dsimp [ρ]
    exact div_pos (pow_pos hr_nn_pos 2) (by norm_num)
  have hρ_pos : (0 : ℝ≥0∞) < (ρ : ℝ≥0∞) := ENNReal.coe_pos.mpr hρ_nn_pos
  refine lt_of_lt_of_le hρ_pos (deltaEvenSeries.le_radius_of_bound C fun m ↦ ?_)
  rw [deltaEvenSeries, FormalMultilinearSeries.ofScalars_norm]
  rcases eq_or_ne m 0 with rfl | hm
  · simp [_hC_pos.le]
  · rw [deltaEvenCoeff_def, ite_eq_right hm, Real.norm_eq_abs, abs_mul, abs_pow,
      show |(-24 : ℝ)| = 24 by norm_num]
    have hcoeff_norm : |psiCoeff (2 * m)| ≤ ‖psiSeries (2 * m)‖ := by
      have h1 : ‖psiSeries.coeff (2 * m)‖ ≤ ‖psiSeries (2 * m)‖ := by
        have hop := (psiSeries (2 * m)).le_opNorm (fun _ : Fin (2 * m) ↦ (1 : ℂ))
        have hprod : (∏ _i : Fin (2 * m), ‖(1 : ℂ)‖) = 1 := by simp
        rw [hprod, mul_one] at hop
        exact hop
      rwa [psiSeries_coeff_eq, Complex.norm_real, Real.norm_eq_abs] at h1
    have hρ_pow : 24 ^ m * (ρ : ℝ) ^ m = (r : ℝ) ^ (2 * m) := by
      have hρ_coe : (ρ : ℝ) = (r : ℝ) ^ 2 / 24 := by
        dsimp [ρ]
      rw [hρ_coe, div_pow, mul_div_cancel₀ _ (by positivity), pow_mul]
    calc |psiCoeff (2 * m)| * 24 ^ m * (ρ : ℝ) ^ m
      _ = |psiCoeff (2 * m)| * (24 ^ m * (ρ : ℝ) ^ m) := by ring
      _ = |psiCoeff (2 * m)| * (r : ℝ) ^ (2 * m) := by rw [hρ_pow]
      _ ≤ ‖psiSeries (2 * m)‖ * (r : ℝ) ^ (2 * m) :=
          mul_le_mul_of_nonneg_right hcoeff_norm (by positivity)
      _ ≤ C := hbd (2 * m)

/-- `deltaEvenFun` admits `deltaEvenSeries` as its convergent power series on the disk of radius
`deltaEvenSeries.radius` around `0`. -/
theorem hasFPowerSeriesOnBall_deltaEvenFun :
    HasFPowerSeriesOnBall deltaEvenFun deltaEvenSeries 0 deltaEvenSeries.radius :=
  deltaEvenSeries.hasFPowerSeriesOnBall deltaEvenSeries_radius_pos

/-- `deltaEvenFun` has `deltaEvenSeries` as its power series at `0`. -/
theorem hasFPowerSeriesAt_deltaEvenFun :
    HasFPowerSeriesAt deltaEvenFun deltaEvenSeries 0 :=
  hasFPowerSeriesOnBall_deltaEvenFun.hasFPowerSeriesAt

/-- Analyticity of `deltaEvenFun` at `0`. -/
theorem analyticAt_deltaEvenFun_zero : AnalyticAt ℝ deltaEvenFun 0 :=
  hasFPowerSeriesAt_deltaEvenFun.analyticAt

@[simp] theorem deltaEvenFun_zero : deltaEvenFun 0 = 0 := by
  have h0 := (hasFPowerSeriesOnBall_deltaEvenFun.coeff_zero 1).symm
  simpa [deltaEvenSeries] using h0

/-- Exact value `deriv deltaEvenFun 0 = -1 / 35`. -/
theorem deriv_deltaEvenFun_zero : deriv deltaEvenFun 0 = -1 / 35 := by
  have h1 := hasFPowerSeriesOnBall_deltaEvenFun.factorial_smul (1 : ℝ) 1
  rw [Nat.factorial_one, one_smul, ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_one,
    deltaEvenSeries, FormalMultilinearSeries.ofScalars_apply_eq] at h1
  rw [← h1]
  simp [psiCoeff_two]
  norm_num

/-- Exact value `iteratedDeriv 2 deltaEvenFun 0 = 7 / 4125`. -/
theorem iteratedDeriv_two_deltaEvenFun_zero : iteratedDeriv 2 deltaEvenFun 0 = 7 / 4125 := by
  have h2 := hasFPowerSeriesOnBall_deltaEvenFun.factorial_smul (1 : ℝ) 2
  rw [show Nat.factorial 2 = 2 by rfl, ← iteratedDeriv_eq_iteratedFDeriv,
    deltaEvenSeries, FormalMultilinearSeries.ofScalars_apply_eq] at h2
  rw [← h2]
  simp [nsmul_eq_mul, psiCoeff_four]
  norm_num

/-- On `(0, τ₀)` for sufficiently small `τ₀ > 0`, `delta τ 1` coincides with the real-analytic
power series `deltaEvenFun τ`. -/
theorem eventually_delta_one_eq_deltaEvenFun :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, delta τ 1 = deltaEvenFun τ := by
  obtain ⟨r, hr_pos, hr_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp deltaEvenSeries_radius_pos
  have hr_real_pos : (0 : ℝ) < (r : ℝ) := mod_cast hr_pos
  have hball_nhds : Metric.ball (0 : ℝ) (r : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr_real_pos)
  filter_upwards [self_mem_nhdsWithin, hball_nhds,
    eventually_hwRationalIntegrand_one_eq_psiFun,
    tendsto_wOfTau_zero_right.eventually eventually_hasSum_psiFun]
    with τ (hτ : 0 < τ) hτ_ball hg hsum_psi
  have hs24 : 0 < Real.sqrt (24 * τ) := Real.sqrt_pos.mpr (by positivity)
  have hs24_eq : Real.sqrt (24 * τ) = 4 * Real.sqrt (3 / 2) * Real.sqrt τ := by
    rw [Real.sqrt_mul (by norm_num), show (24 : ℝ) = 4 ^ 2 * (3 / 2) by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have him_g : (hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im =
      (Real.sqrt (3 / 2) / Real.sqrt τ) * (psiFun (wOfTau τ)).re := by
    rw [hg]
    have h6w : (6 : ℂ) / wOfTau τ = Complex.I * ((6 / Real.sqrt (24 * τ) : ℝ) : ℂ) := by
      have hsC : (Real.sqrt (24 * τ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs24.ne'
      rw [wOfTau_def]
      push_cast
      rw [div_eq_iff (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hsC)]
      have hmul : (6 / (Real.sqrt (24 * τ) : ℂ)) * (Real.sqrt (24 * τ) : ℂ) = 6 :=
        div_mul_cancel₀ 6 hsC
      calc (6 : ℂ) = -((6 : ℂ) * Complex.I ^ 2) := by rw [Complex.I_sq]; ring
        _ = -((6 / (Real.sqrt (24 * τ) : ℂ)) * (Real.sqrt (24 * τ) : ℂ) * Complex.I ^ 2) := by
            rw [hmul]
        _ = (Complex.I * (6 / (Real.sqrt (24 * τ) : ℂ))) *
              (-Complex.I * (Real.sqrt (24 * τ) : ℂ)) := by ring
    rw [h6w, Complex.mul_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, hs24_eq]
    have hs32_sq : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
    have hs32_ne : Real.sqrt (3 / 2) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsτ_ne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
    field_simp [hs32_ne, hsτ_ne]
    linear_combination -4 * (psiFun (wOfTau τ)).re * hs32_sq
  have hdelta_re : delta τ 1 = (psiFun (wOfTau τ)).re - 1 := by
    rw [delta_def, leadingCoeff_one, him_g]
    have hs32_ne : Real.sqrt (3 / 2) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsτ_ne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
    field_simp [hs32_ne, hsτ_ne]
  let fTerm : ℕ → ℝ := fun n ↦ ((psiCoeff n : ℂ) * wOfTau τ ^ n).re
  have hre_sum : HasSum fTerm (psiFun (wOfTau τ)).re :=
    Complex.reCLM.hasSum hsum_psi
  have hτ_eball : τ ∈ Metric.eball (0 : ℝ) deltaEvenSeries.radius := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hτ_ball
    rw [Metric.mem_eball, edist_zero_right]
    have hlt : ‖τ‖ₑ < (r : ℝ≥0∞) := by
      rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_real_pos).mpr hτ_ball
    exact hlt.trans hr_lt
  have hsum_even_series : HasSum (fun m : ℕ ↦ deltaEvenCoeff m * τ ^ m) (deltaEvenFun τ) := by
    have hs := hasFPowerSeriesOnBall_deltaEvenFun.hasSum hτ_eball
    rw [zero_add] at hs
    refine hs.congr_fun fun m ↦ ?_
    rw [deltaEvenSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hterm_even : ∀ m : ℕ, fTerm (2 * m) = psiCoeff (2 * m) * (-24 : ℝ) ^ m * τ ^ m := by
    intro m
    dsimp [fTerm]
    rw [pow_mul, wOfTau_sq hτ.le]
    have hreal : (psiCoeff (2 * m) : ℂ) * (-(24 : ℂ) * (τ : ℂ)) ^ m =
        ((psiCoeff (2 * m) * (-24 : ℝ) ^ m * τ ^ m : ℝ) : ℂ) := by
      push_cast; ring
    rw [hreal, Complex.ofReal_re]
  have hterm_odd : ∀ m : ℕ, fTerm (2 * m + 1) = 0 := by
    intro m
    dsimp [fTerm]
    rw [pow_succ, pow_mul, wOfTau_sq hτ.le, wOfTau_def]
    have himag : (psiCoeff (2 * m + 1) : ℂ) *
        ((-(24 : ℂ) * (τ : ℂ)) ^ m * (-Complex.I * (Real.sqrt (24 * τ) : ℂ))) =
        Complex.I * ((-psiCoeff (2 * m + 1) * (-24 * τ) ^ m * Real.sqrt (24 * τ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [himag, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hsum_split : HasSum fTerm (1 + deltaEvenFun τ) := by
    have hev : HasSum (fun m : ℕ ↦ fTerm (2 * m)) (1 + deltaEvenFun τ) := by
      have h1 : HasSum (fun m : ℕ ↦ deltaEvenCoeff m * τ ^ m + (if m = 0 then 1 else 0))
          (deltaEvenFun τ + 1) :=
        hsum_even_series.add (hasSum_ite_eq (0 : ℕ) (1 : ℝ))
      rw [add_comm] at h1
      refine h1.congr_fun fun m ↦ ?_
      rw [hterm_even m]
      rcases eq_or_ne m 0 with rfl | hm
      · simp [psiCoeff_zero]
      · simp [deltaEvenCoeff_def, hm, mul_assoc]
    have hodd : HasSum (fun m : ℕ ↦ fTerm (2 * m + 1)) 0 := by
      convert hasSum_zero with m
      exact hterm_odd m
    have hsumm : Summable fTerm := hre_sum.summable
    have htsum_eq := tsum_even_add_odd (f := fTerm) hev.summable hodd.summable
    rw [hev.tsum_eq, hodd.tsum_eq, add_zero] at htsum_eq
    have hsum_f : HasSum fTerm (∑' n, fTerm n) := hsumm.hasSum
    rwa [← htsum_eq] at hsum_f
  have hre_val : (psiFun (wOfTau τ)).re = 1 + deltaEvenFun τ :=
    hre_sum.unique hsum_split
  rw [hdelta_re, hre_val]
  ring

private lemma exists_pos_delta_one_eq_deltaEvenFun :
    ∃ ε > (0 : ℝ), ∀ τ ∈ Set.Ioo (0 : ℝ) ε, delta τ 1 = deltaEvenFun τ := by
  have hnhds : {x : ℝ | x ∈ Set.Ioi (0 : ℝ) → delta x 1 = deltaEvenFun x} ∈ 𝓝 (0 : ℝ) :=
    eventually_nhdsWithin_iff.mp eventually_delta_one_eq_deltaEvenFun
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hnhds
  refine ⟨ε, hε_pos, fun τ hτ ↦ hε ?_ hτ.1⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]
  exact hτ.2

/-- Real analyticity of `δ(·, 1)` at every sufficiently small `τ > 0`. -/
theorem eventually_analyticAt_delta_one :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, AnalyticAt ℝ (fun s ↦ delta s 1) τ := by
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.eventually_nhds_iff.mp
    analyticAt_deltaEvenFun_zero.eventually_analyticAt
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := exists_pos_delta_one_eq_deltaEvenFun
  set ε := min ε₁ ε₂
  have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hε_pos)] with τ (hτ_pos : 0 < τ) hτ_ball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ_pos] at hτ_ball
  have han : AnalyticAt ℝ deltaEvenFun τ :=
    hε₁ (by rw [Real.dist_eq, sub_zero, abs_of_pos hτ_pos];
            exact hτ_ball.trans_le (min_le_left _ _))
  have heq : deltaEvenFun =ᶠ[𝓝 τ] fun s ↦ delta s 1 := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hτ_pos, hτ_ball⟩] with y hy
    exact (hε₂ y ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩).symm
  exact han.congr heq

private lemma eventually_deriv_delta_one_eq :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, deriv (fun s ↦ delta s 1) τ = deriv deltaEvenFun τ := by
  obtain ⟨ε, hε_pos, hε⟩ := exists_pos_delta_one_eq_deltaEvenFun
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hε_pos)] with τ (hτ_pos : 0 < τ) hτ_ball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ_pos] at hτ_ball
  have heq : (fun s ↦ delta s 1) =ᶠ[𝓝 τ] deltaEvenFun := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hτ_pos, hτ_ball⟩] with y hy
    exact hε y hy
  exact heq.deriv_eq

private lemma eventually_iteratedDeriv_two_delta_one_eq :
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
      iteratedDeriv 2 (fun s ↦ delta s 1) τ = iteratedDeriv 2 deltaEvenFun τ := by
  obtain ⟨ε, hε_pos, hε⟩ := exists_pos_delta_one_eq_deltaEvenFun
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hε_pos)] with τ (hτ_pos : 0 < τ) hτ_ball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ_pos] at hτ_ball
  have heq : (fun s ↦ delta s 1) =ᶠ[𝓝 τ] deltaEvenFun := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hτ_pos, hτ_ball⟩] with y hy
    exact hε y hy
  exact (heq.iteratedDeriv 2).self_of_nhds

/-- Proposition 2 (part 1): `lim_{τ → 0⁺} δ(τ, 1) = 0`. -/
theorem tendsto_delta_one_zero :
    Tendsto (fun τ : ℝ ↦ delta τ 1) (𝓝[>] 0) (𝓝 0) :=
  tendsto_delta_zero_right zero_lt_one

/-- Proposition 2 (part 2): `lim_{τ → 0⁺} δ'(τ, 1) = -1 / 35`. -/
theorem tendsto_deriv_delta_one_zero :
    Tendsto (deriv (fun τ : ℝ ↦ delta τ 1)) (𝓝[>] 0) (𝓝 (-1 / 35)) := by
  have hcont : ContinuousAt (deriv deltaEvenFun) 0 :=
    analyticAt_deltaEvenFun_zero.deriv.continuousAt
  have htend : Tendsto (deriv deltaEvenFun) (𝓝[>] 0) (𝓝 (-1 / 35)) :=
    deriv_deltaEvenFun_zero ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact htend.congr' (eventually_deriv_delta_one_eq.mono fun _ h ↦ h.symm)

/-- Proposition 2 (part 3): `lim_{τ → 0⁺} δ''(τ, 1) = 7 / 4125`. -/
theorem tendsto_iteratedDeriv_two_delta_one_zero :
    Tendsto (iteratedDeriv 2 (fun τ : ℝ ↦ delta τ 1)) (𝓝[>] 0) (𝓝 (7 / 4125)) := by
  have hcont : ContinuousAt (iteratedDeriv 2 deltaEvenFun) 0 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact analyticAt_deltaEvenFun_zero.deriv.deriv.continuousAt
  have htend : Tendsto (iteratedDeriv 2 deltaEvenFun) (𝓝[>] 0) (𝓝 (7 / 4125)) :=
    iteratedDeriv_two_deltaEvenFun_zero ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact htend.congr' (eventually_iteratedDeriv_two_delta_one_eq.mono fun _ h ↦ h.symm)

/-- Combined statement of Proposition 2 (`ErrorBound.tex`, lines 244–251) giving all three
small-`τ` limits for `δ(τ, 1)`, `δ'(τ, 1)`, and `δ''(τ, 1)`. -/
theorem proposition_two_rho_one :
    Tendsto (fun τ : ℝ ↦ delta τ 1) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (deriv (fun τ : ℝ ↦ delta τ 1)) (𝓝[>] 0) (𝓝 (-1 / 35)) ∧
      Tendsto (iteratedDeriv 2 (fun τ : ℝ ↦ delta τ 1)) (𝓝[>] 0) (𝓝 (7 / 4125)) :=
  ⟨tendsto_delta_one_zero, tendsto_deriv_delta_one_zero, tendsto_iteratedDeriv_two_delta_one_zero⟩

/-- Corollary of Proposition 2 (`ErrorBound.tex`, lines 253–255): for sufficiently small `τ > 0`,
`δ(·, 1)` has strictly positive second derivative (`δ''(τ, 1) > 0`, hence locally convex) and
strictly negative slope bounded in absolute value by `1 / 35` (`-1 / 35 < δ'(τ, 1) < 0`, hence
locally decreasing with `|δ'(τ, 1)| < 1 / 35` and `|δ(τ, 1)| < τ / 35`). -/
theorem eventually_deriv_and_secondDeriv_delta_one :
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
      0 < iteratedDeriv 2 (fun s ↦ delta s 1) τ ∧
        -1 / 35 < deriv (fun s ↦ delta s 1) τ ∧
        deriv (fun s ↦ delta s 1) τ < 0 ∧
        |delta τ 1| < (1 / 35) * τ := by
  have hcont_d2 : ContinuousAt (iteratedDeriv 2 deltaEvenFun) 0 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact analyticAt_deltaEvenFun_zero.deriv.deriv.continuousAt
  have hd2_pos_nhds : ∀ᶠ y : ℝ in 𝓝 0, 0 < iteratedDeriv 2 deltaEvenFun y :=
    hcont_d2.eventually (eventually_gt_nhds
      (by rw [iteratedDeriv_two_deltaEvenFun_zero]; norm_num))
  have hd1_neg_nhds : ∀ᶠ y : ℝ in 𝓝 0, deriv deltaEvenFun y < 0 :=
    analyticAt_deltaEvenFun_zero.deriv.continuousAt.eventually
      (eventually_lt_nhds (by rw [deriv_deltaEvenFun_zero]; norm_num))
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp hd2_pos_nhds
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp hd1_neg_nhds
  obtain ⟨r₃, hr₃_pos, hr₃⟩ := Metric.eventually_nhds_iff.mp
    analyticAt_deltaEvenFun_zero.eventually_analyticAt
  obtain ⟨r₄, hr₄_pos, hr₄⟩ := exists_pos_delta_one_eq_deltaEvenFun
  set r := min (min r₁ r₂) (min r₃ r₄)
  have hr_pos : 0 < r := lt_min (lt_min hr₁_pos hr₂_pos) (lt_min hr₃_pos hr₄_pos)
  have hr_le1 : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr_le2 : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hr_le3 : r ≤ r₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hr_le4 : r ≤ r₄ := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr_pos),
    eventually_deriv_delta_one_eq,
    eventually_iteratedDeriv_two_delta_one_eq]
    with τ (hτ_pos : 0 < τ) hτ_ball hd1_eq hd2_eq
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ_pos] at hτ_ball
  have hball_sub : ∀ {y : ℝ}, 0 ≤ y → y ≤ τ → ∀ {R : ℝ}, r ≤ R → y ∈ Metric.ball (0 : ℝ) R := by
    intro y hy0 hyτ R hR
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hy0]
    exact lt_of_le_of_lt hyτ (lt_of_lt_of_le hτ_ball hR)
  have hd2_pos : 0 < iteratedDeriv 2 deltaEvenFun τ :=
    hr₁ (hball_sub hτ_pos.le le_rfl hr_le1)
  have hd1_neg : deriv deltaEvenFun τ < 0 :=
    hr₂ (hball_sub hτ_pos.le le_rfl hr_le2)
  have hd1_gt : -1 / 35 < deriv deltaEvenFun τ := by
    have hcont_on : ContinuousOn (deriv deltaEvenFun) (Set.Icc 0 τ) :=
      fun y hy ↦ (hr₃ (hball_sub hy.1 hy.2 hr_le3)).deriv.continuousAt.continuousWithinAt
    have hdiff_on : DifferentiableOn ℝ (deriv deltaEvenFun) (Set.Ioo 0 τ) :=
      fun y hy ↦
        (hr₃ (hball_sub hy.1.le hy.2.le hr_le3)).deriv.differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (deriv deltaEvenFun) hτ_pos hcont_on hdiff_on
    have hc_pos : 0 < deriv (deriv deltaEvenFun) c := by
      have hc2 : 0 < iteratedDeriv 2 deltaEvenFun c := hr₁ (hball_sub hc.1.le hc.2.le hr_le1)
      rwa [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one] at hc2
    rw [sub_zero, deriv_deltaEvenFun_zero, eq_div_iff hτ_pos.ne'] at hslope
    linarith [mul_pos hc_pos hτ_pos]
  have hdelta_abs : |delta τ 1| < (1 / 35) * τ := by
    have hcont_f : ContinuousOn deltaEvenFun (Set.Icc 0 τ) :=
      fun y hy ↦ (hr₃ (hball_sub hy.1 hy.2 hr_le3)).continuousAt.continuousWithinAt
    have hdiff_f : DifferentiableOn ℝ deltaEvenFun (Set.Ioo 0 τ) :=
      fun y hy ↦ (hr₃ (hball_sub hy.1.le hy.2.le hr_le3)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope deltaEvenFun hτ_pos hcont_f hdiff_f
    rw [deltaEvenFun_zero, sub_zero, sub_zero, eq_div_iff hτ_pos.ne'] at hslope
    have hc_neg : deriv deltaEvenFun c < 0 := hr₂ (hball_sub hc.1.le hc.2.le hr_le2)
    have hc_gt : -1 / 35 < deriv deltaEvenFun c := by
      have hcont_c : ContinuousOn (deriv deltaEvenFun) (Set.Icc 0 c) :=
        fun y hy ↦ (hr₃ (hball_sub hy.1 (hy.2.trans hc.2.le)
          hr_le3)).deriv.continuousAt.continuousWithinAt
      have hdiff_c : DifferentiableOn ℝ (deriv deltaEvenFun) (Set.Ioo 0 c) :=
        fun y hy ↦ (hr₃ (hball_sub hy.1.le (hy.2.le.trans hc.2.le)
          hr_le3)).deriv.differentiableAt.differentiableWithinAt
      obtain ⟨d, hd, hslopec⟩ := exists_deriv_eq_slope (deriv deltaEvenFun) hc.1 hcont_c hdiff_c
      have hd_pos : 0 < deriv (deriv deltaEvenFun) d := by
        have hd2 : 0 < iteratedDeriv 2 deltaEvenFun d :=
          hr₁ (hball_sub hd.1.le (hd.2.le.trans hc.2.le) hr_le1)
        rwa [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one] at hd2
      rw [sub_zero, deriv_deltaEvenFun_zero, eq_div_iff hc.1.ne'] at hslopec
      linarith [mul_pos hd_pos hc.1]
    have hval_eq : delta τ 1 = deltaEvenFun τ :=
      hr₄ τ ⟨hτ_pos, lt_of_lt_of_le hτ_ball hr_le4⟩
    rw [hval_eq, ← hslope, abs_mul, abs_of_pos hτ_pos]
    have habs_c : |deriv deltaEvenFun c| < 1 / 35 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact mul_lt_mul_of_pos_right habs_c hτ_pos
  rw [hd2_eq, hd1_eq]
  exact ⟨hd2_pos, hd1_gt, hd1_neg, hdelta_abs⟩

end

end Papers.arxiv_2504_04992
