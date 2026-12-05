module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionissios T. Hristopulos, Anastassia
   Baxevani, Giorgio Kaniadakis, "Stochastic Processes with Modified Lognormal Distribution
   Featuring Flexible Upper Tail", arXiv:2505.14713 (v1), https://arxiv.org/abs/2505.14713.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.KaniadakisDeformation
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Interval.Finset.Defs
public import Papers.arxiv_2505_14713.Defs

import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Properties of the κ-Deformed Exponential and Logarithm

This module formalizes all properties, monotonicity and convexity results, asymptotics, power
series expansions, and coefficient recurrences for `Real.kappaExp` and `Real.kappaLog` from
Section 2.2 and Supplementary Section S1 of `arXiv:2505.14713v1`, using standard Lean axioms
only.

## Main declarations

* Section 2.2 ($\kappa$-exponential):
  * `Papers.arxiv_2505_14713.tendsto_kappaExp_div_rpow_atTop`,
    `Papers.arxiv_2505_14713.tendsto_kappaExp_neg_mul_rpow_atTop`: power-law tail asymptotics
    (Eqs. 3–4).
  * `Papers.arxiv_2505_14713.deriv2_kappaExp_pos`,
    `Papers.arxiv_2505_14713.strictConvexOn_kappaExp`,
    `Papers.arxiv_2505_14713.convexOn_kappaExp`: positivity of the second derivative and
    convexity of `Real.kappaExp κ` for `0 ≤ κ ≤ 1` (Eqs. 5–6).
  * `Papers.arxiv_2505_14713.kappaExp_param_hasDerivAt`,
    `Papers.arxiv_2505_14713.antitoneOn_kappaExp_param`,
    `Papers.arxiv_2505_14713.monotoneOn_kappaExp_param`,
    `Papers.arxiv_2505_14713.kappaExp_le_exp_of_nonneg`,
    `exp_le_kappaExp_of_nonpos`: Proposition 1, monotonicity in `κ ≥ 0` and exponential bounds
    (Eqs. 7–8).
* Section 2.2 ($\kappa$-logarithm):
  * `Papers.arxiv_2505_14713.kappaLog_le_log_of_le_one`,
    `Papers.arxiv_2505_14713.log_lt_kappaLog_of_one_lt`,
    `Papers.arxiv_2505_14713.kappaLog_taylor_remainder_bound`: comparison with `Real.log` and
    fifth-order small-`κ` remainder bound (Eq. 10).
  * `Papers.arxiv_2505_14713.tendsto_kappaLog_div_rpow_atTop`,
    `Papers.arxiv_2505_14713.hasDerivAt_kappaLog_param`: asymptotic growth and parameter
    derivative (Eqs. 11–12).
  * `Papers.arxiv_2505_14713.kappaLogRateDiff`,
    `Papers.arxiv_2505_14713.deriv_log_le_deriv_kappaLog`,
    `Papers.arxiv_2505_14713.deriv_log_lt_deriv_kappaLog`,
    `Papers.arxiv_2505_14713.deriv_kappaLog_one_eq_deriv_log`,
    `Papers.arxiv_2505_14713.hasDerivAt_kappaLogRateDiff_param`,
    `monotoneOn_kappaLogRateDiff`: Proposition 2, including the counterexample at `x = 1` where
    strict
    inequality fails and the sharp `x ≠ 1, κ ≠ 0` repair.
  * `Papers.arxiv_2505_14713.kappaLogInflection`,
    `Papers.arxiv_2505_14713.concaveOn_kappaLog_of_le_one`,
    `Papers.arxiv_2505_14713.concaveOn_kappaLog_Ioc`,
    `Papers.arxiv_2505_14713.concaveOn_kappaLog_Ioo`,
    `convexOn_kappaLog_Ici`: Proposition 3, concavity for `0 ≤ κ ≤ 1` and inflection point `x_+` for
    `1 < κ`.
* Section S1 (Supplement):
  * `Papers.arxiv_2505_14713.kappaExp_taylor_series`,
    `Papers.arxiv_2505_14713.kappaExpPoly_eval_le_six`,
    `Papers.arxiv_2505_14713.kappaExp_sub_exp_series`,
    `Papers.arxiv_2505_14713.kappaExp_eq_exp_sub`: Taylor series and exponential difference
    series (Eqs. S1.1–S1.4).
  * `Papers.arxiv_2505_14713.kappaExpCorrection`,
    `Papers.arxiv_2505_14713.kappaExpCorrection_add_two`,
    `Papers.arxiv_2505_14713.kappaExpPoly_ratio`,
    `Papers.arxiv_2505_14713.kappaExpCorrectionLeadingCoeff`,
    `Papers.arxiv_2505_14713.kappaExpCorrectionLeadingCoeff_even`,
    `Papers.arxiv_2505_14713.kappaExpCorrectionLeadingCoeff_odd`,
    `Papers.arxiv_2505_14713.kappaExpCorrection_eq_leading_add_bigO`: Proposition S1
    (`\label{propo:expk-corrections-recurrence}`, Eqs. S1.5–S1.6) and integral/hyperbolic
    relations for `Real.kappaLog` (Eqs. S1.7–S1.8).

## Source correspondence

* `Main_and_Supplement_IEEE_arxiv.tex` (`arXiv:2505.14713v1`):
  * Section 2.2 (L328–494): Eqs. (3)–(14), `\label{propo:kpl-convexity}`.
  * Supplement S1 (L2710–2808): Eqs. (S1.1)–(S1.8),
    `\label{propo:expk-corrections-recurrence}`.

## Formalization Notes

* In Proposition 2(i) (`\label{propo:kpl-increase}`, L468, L474), the proof asserts the strict
  inequality `deriv (Real.kappaLog κ) x > deriv Real.log x` for all `x > 0`. This fails at
  `x = 1` (and for `κ = 0`), where `deriv (Real.kappaLog κ) 1 = 1 = deriv Real.log 1`
  (`deriv_kappaLog_one_eq_deriv_log`). Adding `κ ≠ 0` and `x ≠ 1` repairs strict inequality
  (`deriv_log_lt_deriv_kappaLog`), while non-strict inequality holds on all of `(0, ∞)`
  (`deriv_log_le_deriv_kappaLog`).
-/

public section

noncomputable section

open Filter Set
open scoped Topology Nat

namespace Papers.arxiv_2505_14713

/-! ### 1. Section 2.2: κ-Exponential Asymptotics, Convexity, and Proposition 1 -/

private lemma one_add_sq_mul_sq_pos (κ y : ℝ) : 0 < 1 + κ ^ 2 * y ^ 2 := by
  positivity

private lemma sqrt_one_add_sq_add_pos (κ y : ℝ) : 0 < √(1 + κ ^ 2 * y ^ 2) + κ * y := by
  have hsq : (κ * y) ^ 2 < √(1 + κ ^ 2 * y ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (one_add_sq_mul_sq_pos κ y).le]
    linarith [sq_nonneg (κ * y)]
  have habs := abs_lt_of_sq_lt_sq' hsq (Real.sqrt_nonneg _)
  linarith [habs.1]

/-- Power-law right-tail asymptotic for `Real.kappaExp`:
`kappaExp κ y / (2 * κ * y) ^ (1 / κ) → 1` as `y → +∞` for `0 < κ` (Eq. 3). -/
theorem tendsto_kappaExp_div_rpow_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun y : ℝ ↦ Real.kappaExp κ y / (2 * κ * y) ^ (1 / κ)) atTop (𝓝 1) := by
  have hbase : Tendsto (fun y : ℝ ↦ (√(1 + κ ^ 2 * y ^ 2) + κ * y) / (2 * κ * y))
      atTop (𝓝 1) := by
    have hmul : Tendsto (fun y : ℝ ↦ κ * y) atTop atTop :=
      tendsto_id.const_mul_atTop hκ
    have hsq_top : Tendsto (fun y : ℝ ↦ (κ * y) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hmul
    have hinv : Tendsto (fun y : ℝ ↦ 1 / (κ * y) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsq_top
    have hrad : Tendsto (fun y : ℝ ↦ √(1 / (κ * y) ^ 2 + 1)) atTop (𝓝 1) := by
      simpa using (hinv.add_const (1 : ℝ)).sqrt
    have havg : Tendsto (fun y : ℝ ↦ (√(1 / (κ * y) ^ 2 + 1) + 1) / 2) atTop (𝓝 1) := by
      convert (hrad.add_const (1 : ℝ)).div_const (2 : ℝ)
      norm_num
    refine havg.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hky : 0 < κ * y := mul_pos hκ hy
    have hsqrt_eq : √(1 + κ ^ 2 * y ^ 2) = (κ * y) * √(1 / (κ * y) ^ 2 + 1) := by
      calc
        √(1 + κ ^ 2 * y ^ 2) = √((κ * y) ^ 2 * (1 / (κ * y) ^ 2 + 1)) := by
          congr 1
          field_simp [hky.ne']
        _ = √((κ * y) ^ 2) * √(1 / (κ * y) ^ 2 + 1) :=
          Real.sqrt_mul (sq_nonneg _) _
        _ = (κ * y) * √(1 / (κ * y) ^ 2 + 1) := by
          rw [Real.sqrt_sq hky.le]
    rw [hsqrt_eq]
    field_simp [hky.ne']
  have hpow : Tendsto (fun y : ℝ ↦ ((√(1 + κ ^ 2 * y ^ 2) + κ * y) / (2 * κ * y)) ^ (1 / κ))
      atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / κ)) 1 :=
      Real.continuousAt_rpow_const 1 (1 / κ) (Or.inl one_ne_zero)
    have hcomp : Tendsto ((fun t : ℝ ↦ t ^ (1 / κ)) ∘
        fun y : ℝ ↦ (√(1 + κ ^ 2 * y ^ 2) + κ * y) / (2 * κ * y)) atTop (𝓝 ((1 : ℝ) ^ (1 / κ))) :=
      hcont.tendsto.comp hbase
    simpa [Function.comp_def, Real.one_rpow] using hcomp
  refine hpow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hden : 0 ≤ 2 * κ * y := by positivity
  rw [Real.kappaExp_of_ne_zero hκ.ne', Real.div_rpow (sqrt_one_add_sq_add_pos κ y).le hden]

/-- Power-law left-tail asymptotic for `Real.kappaExp`:
`kappaExp κ (-y) * (2 * κ * y) ^ (1 / κ) → 1` as `y → +∞` for `0 < κ` (Eq. 4). -/
theorem tendsto_kappaExp_neg_mul_rpow_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun y : ℝ ↦ Real.kappaExp κ (-y) * (2 * κ * y) ^ (1 / κ)) atTop (𝓝 1) := by
  have hinv := (tendsto_kappaExp_div_rpow_atTop hκ).inv₀ (by norm_num)
  simp only [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y _
  rw [Real.kappaExp_neg, inv_div, div_eq_mul_inv, mul_comm]

/-- Equivalent ratio form of Eq. (4):
`kappaExp κ (-y) / (2 * κ * y) ^ (-1 / κ) → 1` as `y → +∞` for `0 < κ`. -/
theorem tendsto_kappaExp_neg_div_rpow_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun y : ℝ ↦ Real.kappaExp κ (-y) / (2 * κ * y) ^ (-1 / κ)) atTop (𝓝 1) := by
  refine (tendsto_kappaExp_neg_mul_rpow_atTop hκ).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hpos : 0 ≤ 2 * κ * y := by positivity
  rw [show -1 / κ = -(1 / κ) by ring, Real.rpow_neg hpos, div_inv_eq_mul]

/-- Power-law asymptotic as `y → -∞`:
`kappaExp κ y / |2 * κ * y| ^ (-1 / κ) → 1` as `y → -∞` for `0 < κ` (Eq. 3). -/
theorem tendsto_kappaExp_div_abs_rpow_atBot {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun y : ℝ ↦ Real.kappaExp κ y / |2 * κ * y| ^ (-1 / κ)) atBot (𝓝 1) := by
  have h := (tendsto_kappaExp_neg_div_rpow_atTop hκ).comp tendsto_neg_atBot_atTop
  refine h.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
  have hneg : 2 * κ * (-y) = |2 * κ * y| := by
    have hmul : 2 * κ * y < 0 := mul_neg_of_pos_of_neg (by positivity) hy
    rw [abs_of_neg hmul]
    ring
  simp [Function.comp_apply, neg_neg, hneg]

/-- `Real.kappaExp κ` is strictly increasing on `ℝ` for every `κ : ℝ`. -/
theorem strictMono_kappaExp_paper (κ : ℝ) : StrictMono (Real.kappaExp κ) :=
  Real.strictMono_kappaExp κ

/-- The first derivative of `Real.kappaExp κ` is strictly positive everywhere on `ℝ` (Eq. 5). -/
theorem deriv_kappaExp_pos (κ y : ℝ) : 0 < deriv (Real.kappaExp κ) y := by
  rw [Real.deriv_kappaExp]
  exact div_pos (Real.kappaExp_pos κ y) (Real.sqrt_pos.mpr (one_add_sq_mul_sq_pos κ y))

/-- Closed-form expression for the second derivative of `Real.kappaExp κ` (Eq. 6). -/
theorem deriv2_kappaExp_eq (κ y : ℝ) :
    deriv (deriv (Real.kappaExp κ)) y =
      Real.kappaExp κ y * (√(1 + κ ^ 2 * y ^ 2) - κ ^ 2 * y) /
        (1 + κ ^ 2 * y ^ 2) ^ ((3 : ℝ) / 2) := by
  have hfun : deriv (Real.kappaExp κ) = fun t ↦ Real.kappaExp κ t / √(1 + κ ^ 2 * t ^ 2) :=
    funext (Real.deriv_kappaExp κ)
  rw [hfun]
  exact (Real.hasDerivAt_deriv_kappaExp κ y).deriv

/-- For `0 ≤ κ ≤ 1`, the second derivative of `Real.kappaExp κ` is strictly positive on `ℝ`
(L370–373). -/
theorem deriv2_kappaExp_pos {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (y : ℝ) :
    0 < deriv (deriv (Real.kappaExp κ)) y := by
  rw [deriv2_kappaExp_eq]
  have hnum : 0 < √(1 + κ ^ 2 * y ^ 2) - κ ^ 2 * y := by
    rcases le_or_gt y 0 with hy | hy
    · have hsqrt : 0 < √(1 + κ ^ 2 * y ^ 2) := Real.sqrt_pos.mpr (one_add_sq_mul_sq_pos κ y)
      have hky : κ ^ 2 * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg κ) hy
      linarith
    · have hκsq : κ ^ 2 ≤ 1 := by nlinarith
      have hsq : (κ ^ 2 * y) ^ 2 < √(1 + κ ^ 2 * y ^ 2) ^ 2 := by
        rw [Real.sq_sqrt (one_add_sq_mul_sq_pos κ y).le]
        have hle : κ ^ 4 * y ^ 2 ≤ κ ^ 2 * y ^ 2 := by
          calc
            κ ^ 4 * y ^ 2 = κ ^ 2 * (κ ^ 2 * y ^ 2) := by ring
            _ ≤ 1 * (κ ^ 2 * y ^ 2) :=
              mul_le_mul_of_nonneg_right hκsq (mul_nonneg (sq_nonneg κ) (sq_nonneg y))
            _ = κ ^ 2 * y ^ 2 := one_mul _
        linarith
      have habs := abs_lt_of_sq_lt_sq' hsq (Real.sqrt_nonneg _)
      linarith [habs.2]
  have hden : 0 < (1 + κ ^ 2 * y ^ 2) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (one_add_sq_mul_sq_pos κ y) _
  exact div_pos (mul_pos (Real.kappaExp_pos κ y) hnum) hden

/-- For `0 ≤ κ ≤ 1`, `Real.kappaExp κ` is strictly convex on `ℝ`. -/
theorem strictConvexOn_kappaExp {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    StrictConvexOn ℝ Set.univ (Real.kappaExp κ) := by
  refine strictConvexOn_of_deriv2_pos convex_univ (Real.continuous_kappaExp κ).continuousOn ?_
  intro y _
  exact deriv2_kappaExp_pos hκ0 hκ1 y

/-- For `0 ≤ κ ≤ 1`, `Real.kappaExp κ` is convex on `ℝ` (L371–373). -/
theorem convexOn_kappaExp {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ConvexOn ℝ Set.univ (Real.kappaExp κ) :=
  (strictConvexOn_kappaExp hκ0 hκ1).convexOn

/-- Auxiliary sign factor `g(u) = -√(1 + u^2) log(√(1 + u^2) + u) + u` appearing in the
`κ`-derivative of `Real.kappaExp κ y` (Eqs. 7–8). -/
def kappaExpParamFactor (u : ℝ) : ℝ :=
  -√(1 + u ^ 2) * Real.log (√(1 + u ^ 2) + u) + u

/-- Definitional unfolding of `kappaExpParamFactor`. -/
theorem kappaExpParamFactor_def (u : ℝ) :
    kappaExpParamFactor u = -√(1 + u ^ 2) * Real.log (√(1 + u ^ 2) + u) + u := by
  rfl

/-- Evaluation `kappaExpParamFactor 0 = 0`. -/
@[simp, grind =]
theorem kappaExpParamFactor_zero : kappaExpParamFactor 0 = 0 := by
  simp [kappaExpParamFactor_def]

private lemma kappaExpParamFactor_eq_sqrt_mul (u : ℝ) :
    kappaExpParamFactor u = √(1 + u ^ 2) * (u / √(1 + u ^ 2) - Real.arsinh u) := by
  have hsqrt : √(1 + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hlog : Real.log (√(1 + u ^ 2) + u) = Real.arsinh u := by
    rw [add_comm, ← Real.exp_arsinh, Real.log_exp]
  rw [kappaExpParamFactor_def, hlog]
  field_simp [hsqrt]
  ring

private lemma antitone_aux_arsinh_diff :
    Antitone (fun u : ℝ ↦ u / √(1 + u ^ 2) - Real.arsinh u) := by
  let h : ℝ → ℝ := fun u ↦ u / √(1 + u ^ 2) - Real.arsinh u
  have hd : ∀ u : ℝ, HasDerivAt h (-(u ^ 2) / (1 + u ^ 2) ^ ((3 : ℝ) / 2)) u := by
    intro u
    have hpos : 0 < 1 + u ^ 2 := by positivity
    have hrpos : 0 < √(1 + u ^ 2) := Real.sqrt_pos.mpr hpos
    have hrad : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * u) u := by
      refine ((hasDerivAt_pow 2 u).const_add 1).congr_deriv ?_
      simp
    have hsqrt : HasDerivAt (fun t : ℝ ↦ √(1 + t ^ 2)) (2 * u / (2 * √(1 + u ^ 2))) u := by
      refine ((Real.hasDerivAt_sqrt hpos.ne').comp u hrad).congr_deriv ?_
      ring
    have hquot : HasDerivAt (fun t : ℝ ↦ t / √(1 + t ^ 2))
        ((1 * √(1 + u ^ 2) - u * (2 * u / (2 * √(1 + u ^ 2)))) / √(1 + u ^ 2) ^ 2) u :=
      (hasDerivAt_id' u).div hsqrt hrpos.ne'
    have hars : HasDerivAt Real.arsinh (√(1 + u ^ 2))⁻¹ u := by
      simpa using Real.hasDerivAt_arsinh u
    refine (hquot.sub hars).congr_deriv ?_
    have hcube : (1 + u ^ 2) ^ ((3 : ℝ) / 2) = √(1 + u ^ 2) ^ 3 := by
      rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) * (3 : ℕ) by norm_num, Real.rpow_mul hpos.le,
        ← Real.sqrt_eq_rpow, Real.rpow_natCast]
    have hsq : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt hpos.le
    rw [hcube]
    field_simp [hrpos.ne']
    nlinarith [hsq]
  refine antitone_of_deriv_nonpos (fun u ↦ (hd u).differentiableAt) fun u ↦ ?_
  rw [(hd u).deriv]
  have hden : 0 < (1 + u ^ 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u)) hden.le

/-- `kappaExpParamFactor u ≤ 0` whenever `0 ≤ u`. -/
theorem kappaExpParamFactor_nonpos {u : ℝ} (hu : 0 ≤ u) : kappaExpParamFactor u ≤ 0 := by
  rw [kappaExpParamFactor_eq_sqrt_mul]
  have hle : u / √(1 + u ^ 2) - Real.arsinh u ≤ 0 := by
    simpa using antitone_aux_arsinh_diff hu
  exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hle

/-- `0 ≤ kappaExpParamFactor u` whenever `u ≤ 0`. -/
theorem kappaExpParamFactor_nonneg {u : ℝ} (hu : u ≤ 0) : 0 ≤ kappaExpParamFactor u := by
  rw [kappaExpParamFactor_eq_sqrt_mul]
  have hge : 0 ≤ u / √(1 + u ^ 2) - Real.arsinh u := by
    simpa using antitone_aux_arsinh_diff hu
  exact mul_nonneg (Real.sqrt_nonneg _) hge

/-- Partial derivative of `Real.kappaExp κ y` with respect to `κ` for `κ ≠ 0` (Eqs. 7–8). -/
theorem kappaExp_param_hasDerivAt {κ : ℝ} (hκ : κ ≠ 0) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.kappaExp t y)
      (kappaExpParamFactor (κ * y) * Real.kappaExp κ y /
        (κ ^ 2 * √(1 + κ ^ 2 * y ^ 2))) κ := by
  have hev : (fun t : ℝ ↦ Real.kappaExp t y) =ᶠ[𝓝 κ]
      fun t : ℝ ↦ Real.exp (Real.arsinh (t * y) / t) := by
    filter_upwards [isOpen_ne.mem_nhds hκ] with t ht
    exact Real.kappaExp_eq_exp_arsinh_div ht y
  have hlin : HasDerivAt (fun t : ℝ ↦ t * y) y κ := by
    simpa using (hasDerivAt_id' κ).mul_const y
  have hars : HasDerivAt (fun t : ℝ ↦ Real.arsinh (t * y))
      (y / √(1 + (κ * y) ^ 2)) κ := by
    refine (hlin.arsinh).congr_deriv ?_
    ring
  have hquot : HasDerivAt (fun t : ℝ ↦ Real.arsinh (t * y) / t)
      ((y / √(1 + (κ * y) ^ 2) * κ - Real.arsinh (κ * y) * 1) / κ ^ 2) κ :=
    hars.div (hasDerivAt_id' κ) hκ
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (Real.arsinh (t * y) / t))
      (Real.exp (Real.arsinh (κ * y) / κ) *
        ((y / √(1 + (κ * y) ^ 2) * κ - Real.arsinh (κ * y) * 1) / κ ^ 2)) κ :=
    hquot.exp
  refine (hexp.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [← Real.kappaExp_eq_exp_arsinh_div hκ y]
  have hpos : 0 < √(1 + κ ^ 2 * y ^ 2) := Real.sqrt_pos.mpr (one_add_sq_mul_sq_pos κ y)
  have hsq : 1 + (κ * y) ^ 2 = 1 + κ ^ 2 * y ^ 2 := by ring
  have hars_log : Real.arsinh (κ * y) = Real.log (√(1 + κ ^ 2 * y ^ 2) + κ * y) := by
    rw [add_comm (√(1 + κ ^ 2 * y ^ 2)) (κ * y), hsq.symm, ← Real.exp_arsinh, Real.log_exp]
  rw [hsq, kappaExpParamFactor_def, hars_log]
  field_simp [hκ, hpos.ne']
  ring

/-- Continuity of `κ ↦ Real.kappaExp κ y` on `ℝ`. -/
theorem continuous_kappaExp_param (y : ℝ) : Continuous (fun κ : ℝ ↦ Real.kappaExp κ y) := by
  rw [continuous_iff_continuousAt]
  intro κ
  rcases eq_or_ne κ 0 with rfl | hκ
  · simpa [ContinuousAt, Real.kappaExp_zero_left] using Real.tendsto_kappaExp_param_zero y
  · exact (kappaExp_param_hasDerivAt hκ y).continuousAt

/-- Partial derivative of `κ ↦ Real.kappaExp κ y` vanishes at `κ = 0` (L406). -/
theorem kappaExp_param_hasDerivAt_zero (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.kappaExp t y) 0 0 := by
  have hars_bound : ∀ u : ℝ, |Real.arsinh u - u| ≤ |u| ^ 3 / 2 := by
    intro u
    let F : ℝ → ℝ := fun t ↦ Real.arsinh t - t
    have hFd : ∀ t : ℝ, HasDerivAt F ((√(1 + t ^ 2))⁻¹ - 1) t := fun t ↦
      (Real.hasDerivAt_arsinh t).sub (hasDerivAt_id' t)
    have hF_lip : ∀ t : ℝ, |t| ≤ |u| → ‖(√(1 + t ^ 2))⁻¹ - 1‖ ≤ |u| ^ 2 / 2 := by
      intro t ht
      have hsq_ge : 1 ≤ √(1 + t ^ 2) :=
        Real.one_le_sqrt.mpr (by linarith [sq_nonneg t])
      have hpos : 0 < √(1 + t ^ 2) := by linarith
      have hnonpos : (√(1 + t ^ 2))⁻¹ - 1 ≤ 0 := by
        have hinv : (√(1 + t ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq_ge
        linarith
      rw [Real.norm_eq_abs, abs_of_nonpos hnonpos]
      have hdiff : -((√(1 + t ^ 2))⁻¹ - 1) =
          t ^ 2 / (√(1 + t ^ 2) * (√(1 + t ^ 2) + 1)) := by
        have hsum : √(1 + t ^ 2) + 1 ≠ 0 := by positivity
        have hsq' : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
        field_simp [hpos.ne', hsum]
        nlinarith [hsq']
      rw [hdiff]
      have hden : 2 ≤ √(1 + t ^ 2) * (√(1 + t ^ 2) + 1) := by nlinarith
      calc
        t ^ 2 / (√(1 + t ^ 2) * (√(1 + t ^ 2) + 1)) ≤ t ^ 2 / 2 :=
          div_le_div_of_nonneg_left (sq_nonneg t) (by norm_num) hden
        _ ≤ |u| ^ 2 / 2 := by
          have hsq_tu : t ^ 2 ≤ |u| ^ 2 := by
            rw [← sq_abs t]
            exact sq_le_sq' (by linarith [abs_nonneg t]) ht
          exact div_le_div_of_nonneg_right hsq_tu (by norm_num)
    have hball : ∀ t ∈ Metric.closedBall (0 : ℝ) |u|,
        HasDerivAt F ((√(1 + t ^ 2))⁻¹ - 1) t := fun t _ ↦ hFd t
    have hlip : ∀ t ∈ Metric.closedBall (0 : ℝ) |u|,
        ‖(√(1 + t ^ 2))⁻¹ - 1‖ ≤ |u| ^ 2 / 2 := by
      intro t ht
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
      exact hF_lip t ht
    have hmvt := (convex_closedBall (0 : ℝ) |u|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hball t ht).hasDerivWithinAt) hlip
      (Metric.mem_closedBall_self (abs_nonneg u))
      (show u ∈ Metric.closedBall (0 : ℝ) |u| by
        simp [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs])
    rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at hmvt
    simpa [F] using hmvt.trans_eq (by ring)
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
  have hbound_exp : ∀ a b : ℝ, |a| ≤ |y| + 1 → |b| ≤ |y| + 1 →
      |Real.exp a - Real.exp b| ≤ Real.exp (|y| + 1) * |a - b| := by
    intro a b ha hb
    have hconv : Convex ℝ (Metric.closedBall (0 : ℝ) (|y| + 1)) := convex_closedBall 0 _
    have hderiv : ∀ t ∈ Metric.closedBall (0 : ℝ) (|y| + 1),
        HasDerivWithinAt Real.exp (Real.exp t) (Metric.closedBall (0 : ℝ) (|y| + 1)) t :=
      fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt
    have hnorm : ∀ t ∈ Metric.closedBall (0 : ℝ) (|y| + 1),
        ‖Real.exp t‖ ≤ Real.exp (|y| + 1) := by
      intro t ht
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
      exact Real.exp_le_exp.mpr (le_trans (le_abs_self t) ht)
    have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hnorm
      (show b ∈ Metric.closedBall (0 : ℝ) (|y| + 1) by
        simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hb)
      (show a ∈ Metric.closedBall (0 : ℝ) (|y| + 1) by
        simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using ha)
    simpa [Real.norm_eq_abs] using hmvt
  have hzero :
      Tendsto (fun t : ℝ ↦ Real.exp (|y| + 1) * (|y| ^ 3 / 2) * |t|) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ Real.exp (|y| + 1) * (|y| ^ 3 / 2) * |t|) := by
      fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t _
    exact norm_nonneg _
  · rw [eventually_nhdsWithin_iff]
    let δ : ℝ := min 1 (2 / (|y| ^ 3 + 1))
    have hδ : 0 < δ := lt_min one_pos (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht ht0
    have ht_ne : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht0
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have ht1 : |t| < 1 := lt_of_lt_of_le ht (min_le_left _ _)
    have hars_div : |Real.arsinh (t * y) / t - y| ≤ |t| ^ 2 * |y| ^ 3 / 2 := by
      have hmul_abs : |Real.arsinh (t * y) - t * y| ≤ |t| ^ 3 * |y| ^ 3 / 2 := by
        simpa [abs_mul, mul_pow] using hars_bound (t * y)
      calc
        |Real.arsinh (t * y) / t - y|
          = |(Real.arsinh (t * y) - t * y) / t| := by
            congr 1
            field_simp [ht_ne]
        _ = |Real.arsinh (t * y) - t * y| / |t| := abs_div _ _
        _ ≤ (|t| ^ 3 * |y| ^ 3 / 2) / |t| :=
          div_le_div_of_nonneg_right hmul_abs (abs_nonneg t)
        _ = |t| ^ 2 * |y| ^ 3 / 2 := by
          have htabs : |t| ≠ 0 := abs_ne_zero.mpr ht_ne
          field_simp [htabs]
    have hars_le1 : |Real.arsinh (t * y) / t - y| ≤ 1 := by
      have ht2 : |t| < 2 / (|y| ^ 3 + 1) := lt_of_lt_of_le ht (min_le_right _ _)
      have hsq_le : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
      calc
        |Real.arsinh (t * y) / t - y| ≤ |t| ^ 2 * |y| ^ 3 / 2 := hars_div
        _ ≤ |t| * |y| ^ 3 / 2 := by gcongr
        _ ≤ (2 / (|y| ^ 3 + 1)) * |y| ^ 3 / 2 := by gcongr
        _ = |y| ^ 3 / (|y| ^ 3 + 1) := by ring
        _ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have ha_abs : |Real.arsinh (t * y) / t| ≤ |y| + 1 := by
      calc
        |Real.arsinh (t * y) / t| = |(Real.arsinh (t * y) / t - y) + y| := by ring_nf
        _ ≤ |Real.arsinh (t * y) / t - y| + |y| := abs_add_le _ _
        _ ≤ 1 + |y| := by linarith
        _ = |y| + 1 := add_comm _ _
    have hb_abs : |y| ≤ |y| + 1 := by linarith
    have hexp_diff := hbound_exp (Real.arsinh (t * y) / t) y ha_abs hb_abs
    have hslope_eq : ‖t⁻¹ • (Real.kappaExp (0 + t) y - Real.kappaExp 0 y)‖ =
        |Real.exp (Real.arsinh (t * y) / t) - Real.exp y| / |t| := by
      rw [zero_add, Real.kappaExp_eq_exp_arsinh_div ht_ne, Real.kappaExp_zero_left, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_inv, inv_mul_eq_div]
    rw [hslope_eq]
    calc
      |Real.exp (Real.arsinh (t * y) / t) - Real.exp y| / |t|
        ≤ (Real.exp (|y| + 1) * |Real.arsinh (t * y) / t - y|) / |t| :=
          div_le_div_of_nonneg_right hexp_diff (abs_nonneg t)
      _ ≤ (Real.exp (|y| + 1) * (|t| ^ 2 * |y| ^ 3 / 2)) / |t| := by
          gcongr
      _ = Real.exp (|y| + 1) * (|y| ^ 3 / 2) * |t| := by
          have htabs : |t| ≠ 0 := abs_ne_zero.mpr ht_ne
          field_simp [htabs]

/-- Proposition 1 (`propo:bounds-kpe`), part 1: for `y ≥ 0`, `κ ↦ Real.kappaExp κ y` is
monotonically decreasing on `[0, ∞)`. -/
theorem antitoneOn_kappaExp_param {y : ℝ} (hy : 0 ≤ y) :
    AntitoneOn (fun κ : ℝ ↦ Real.kappaExp κ y) (Set.Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (continuous_kappaExp_param y).continuousOn
    (fun κ hκ ↦ ?_) (fun κ hκ ↦ ?_)
  · rw [interior_Ici] at hκ
    exact (kappaExp_param_hasDerivAt (ne_of_gt hκ) y).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hκ
    have hκ0 : 0 < κ := hκ
    rw [(kappaExp_param_hasDerivAt hκ0.ne' y).deriv]
    have hg : kappaExpParamFactor (κ * y) ≤ 0 :=
      kappaExpParamFactor_nonpos (mul_nonneg hκ0.le hy)
    have hnum : kappaExpParamFactor (κ * y) * Real.kappaExp κ y ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hg (Real.kappaExp_pos κ y).le
    have hden : 0 ≤ κ ^ 2 * √(1 + κ ^ 2 * y ^ 2) := by positivity
    exact div_nonpos_of_nonpos_of_nonneg hnum hden

/-- Proposition 1 (`propo:bounds-kpe`), part 2: for `y ≤ 0`, `κ ↦ Real.kappaExp κ y` is
monotonically increasing on `[0, ∞)`. -/
theorem monotoneOn_kappaExp_param {y : ℝ} (hy : y ≤ 0) :
    MonotoneOn (fun κ : ℝ ↦ Real.kappaExp κ y) (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuous_kappaExp_param y).continuousOn
    (fun κ hκ ↦ ?_) (fun κ hκ ↦ ?_)
  · rw [interior_Ici] at hκ
    exact (kappaExp_param_hasDerivAt (ne_of_gt hκ) y).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hκ
    have hκ0 : 0 < κ := hκ
    rw [(kappaExp_param_hasDerivAt hκ0.ne' y).deriv]
    have hg : 0 ≤ kappaExpParamFactor (κ * y) :=
      kappaExpParamFactor_nonneg (mul_nonpos_of_nonneg_of_nonpos hκ0.le hy)
    have hnum : 0 ≤ kappaExpParamFactor (κ * y) * Real.kappaExp κ y :=
      mul_nonneg hg (Real.kappaExp_pos κ y).le
    have hden : 0 ≤ κ ^ 2 * √(1 + κ ^ 2 * y ^ 2) := by positivity
    exact div_nonneg hnum hden

/-- Proposition 1 (`propo:bounds-kpe`), exponential upper bound: for `κ ≥ 0` and `y ≥ 0`,
`Real.kappaExp κ y ≤ Real.exp y`. -/
theorem kappaExp_le_exp_of_nonneg {κ : ℝ} (hκ : 0 ≤ κ) {y : ℝ} (hy : 0 ≤ y) :
    Real.kappaExp κ y ≤ Real.exp y := by
  simpa [Real.kappaExp_zero_left] using
    (antitoneOn_kappaExp_param hy) (Set.mem_Ici.mpr le_rfl) hκ hκ

/-- Proposition 1 (`propo:bounds-kpe`), exponential lower bound: for `κ ≥ 0` and `y ≤ 0`,
`Real.exp y ≤ Real.kappaExp κ y`. -/
theorem exp_le_kappaExp_of_nonpos {κ : ℝ} (hκ : 0 ≤ κ) {y : ℝ} (hy : y ≤ 0) :
    Real.exp y ≤ Real.kappaExp κ y := by
  simpa [Real.kappaExp_zero_left] using
    (monotoneOn_kappaExp_param hy) (Set.mem_Ici.mpr le_rfl) hκ hκ

/-! ### 2. Section 2.2: κ-Logarithm Properties, Propositions 2 and 3 -/

private lemma lt_sinh_of_pos {u : ℝ} (hu : 0 < u) : u < Real.sinh u := by
  let f : ℝ → ℝ := fun t ↦ Real.sinh t - t
  have hderiv : ∀ t : ℝ, HasDerivAt f (Real.cosh t - 1) t := fun t ↦
    (Real.hasDerivAt_sinh t).sub (hasDerivAt_id' t)
  have hf_strict : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hderiv t).deriv]
    have hsq : 1 < Real.cosh t ^ 2 := by
      have hcs := Real.cosh_sq t
      have hsinh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
      nlinarith [sq_pos_of_pos hsinh]
    have hcosh : 1 < Real.cosh t := by
      nlinarith [Real.cosh_pos t]
    linarith
  have hf0 : f 0 < f u := hf_strict (Set.mem_Ici.mpr le_rfl) hu.le hu
  simpa [f] using hf0

private lemma sinh_le_of_nonpos {u : ℝ} (hu : u ≤ 0) : Real.sinh u ≤ u := by
  rcases eq_or_lt_of_le hu with rfl | hu0
  · simp
  · have hpos : -u < Real.sinh (-u) := lt_sinh_of_pos (neg_pos.mpr hu0)
    rw [Real.sinh_neg] at hpos
    linarith

/-- Small-`κ` comparison with the natural logarithm on `(0, 1]`:
`Real.kappaLog κ x ≤ Real.log x` for `κ ≥ 0` and `0 < x ≤ 1` (L435). -/
theorem kappaLog_le_log_of_le_one {κ : ℝ} (hκ : 0 ≤ κ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Real.kappaLog κ x ≤ Real.log x := by
  rcases eq_or_lt_of_le hκ with rfl | hκ0
  · simp [Real.kappaLog_zero_left]
  · rw [Real.kappaLog_eq_sinh_log_div hκ0.ne' hx0]
    have hlog : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
    have hsinh : Real.sinh (κ * Real.log x) ≤ κ * Real.log x :=
      sinh_le_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hκ hlog)
    calc
      Real.sinh (κ * Real.log x) / κ ≤ (κ * Real.log x) / κ :=
        div_le_div_of_nonneg_right hsinh hκ
      _ = Real.log x := mul_div_cancel_left₀ _ hκ0.ne'

/-- Small-`κ` comparison with the natural logarithm on `(1, ∞)`:
`Real.log x < Real.kappaLog κ x` for `0 < κ` and `1 < x` (L435). -/
theorem log_lt_kappaLog_of_one_lt {κ : ℝ} (hκ : 0 < κ) {x : ℝ} (hx : 1 < x) :
    Real.log x < Real.kappaLog κ x := by
  rw [Real.kappaLog_eq_sinh_log_div hκ.ne' (one_pos.trans hx)]
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hsinh : κ * Real.log x < Real.sinh (κ * Real.log x) :=
    lt_sinh_of_pos (mul_pos hκ hlog)
  calc
    Real.log x = (κ * Real.log x) / κ := (mul_div_cancel_left₀ _ hκ.ne').symm
    _ < Real.sinh (κ * Real.log x) / κ := div_lt_div_of_pos_right hsinh hκ

/-- Explicit fifth-order Taylor remainder bound for `Real.kappaLog κ x` around `κ = 0` when
`|κ * Real.log x| ≤ 1` (Eq. 10). -/
theorem kappaLog_taylor_remainder_bound {κ x : ℝ} (hx : 0 < x) (hκx : |κ * Real.log x| ≤ 1) :
    |Real.kappaLog κ x -
        (Real.log x + 1 / 6 * κ ^ 2 * Real.log x ^ 3 +
          1 / 120 * κ ^ 4 * Real.log x ^ 5)| ≤
      (8 / ((Nat.factorial 7 : ℝ) * 7)) * |κ| ^ 6 * |Real.log x| ^ 7 := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · simp [Real.kappaLog_zero_left]
  · set u : ℝ := κ * Real.log x
    have hb1 := Real.exp_bound hκx (by decide : 0 < 7)
    have hneg : |-u| ≤ 1 := by simpa [abs_neg] using hκx
    have hb2 := Real.exp_bound hneg (by decide : 0 < 7)
    have hsum1 :
        (∑ m ∈ Finset.range 7, u ^ m / (m.factorial : ℝ)) =
          1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    have hsum2 :
        (∑ m ∈ Finset.range 7, (-u) ^ m / (m.factorial : ℝ)) =
          1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 + u ^ 6 / 720 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      ring
    rw [hsum1] at hb1
    rw [hsum2, abs_neg] at hb2
    have hsinh_eq :
        Real.sinh u - (u + u ^ 3 / 6 + u ^ 5 / 120) =
          ((Real.exp u -
              (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720)) -
            (Real.exp (-u) -
              (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 + u ^ 6 / 720))) / 2 := by
      rw [Real.sinh_eq]
      ring
    have hsinh_bound :
        |Real.sinh u - (u + u ^ 3 / 6 + u ^ 5 / 120)| ≤
          |u| ^ 7 * (8 / ((Nat.factorial 7 : ℝ) * 7)) := by
      rw [hsinh_eq, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      have htri := abs_sub
        (Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720))
        (Real.exp (-u) -
          (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 + u ^ 6 / 720))
      have hadd := add_le_add hb1 hb2
      have hnorm : ((Nat.succ 7 : ℕ) : ℝ) / ((Nat.factorial 7 : ℝ) * (7 : ℕ)) =
          8 / ((Nat.factorial 7 : ℝ) * 7) := by norm_num
      rw [hnorm] at hadd
      linarith
    have hdiv_eq :
        Real.kappaLog κ x -
            (Real.log x + 1 / 6 * κ ^ 2 * Real.log x ^ 3 +
              1 / 120 * κ ^ 4 * Real.log x ^ 5) =
          (Real.sinh u - (u + u ^ 3 / 6 + u ^ 5 / 120)) / κ := by
      rw [Real.kappaLog_eq_sinh_log_div hκ hx]
      dsimp only [u]
      field_simp [hκ]
    rw [hdiv_eq, abs_div]
    calc
      |Real.sinh u - (u + u ^ 3 / 6 + u ^ 5 / 120)| / |κ|
        ≤ (|u| ^ 7 * (8 / ((Nat.factorial 7 : ℝ) * 7))) / |κ| :=
          div_le_div_of_nonneg_right hsinh_bound (abs_nonneg κ)
      _ = (8 / ((Nat.factorial 7 : ℝ) * 7)) * |κ| ^ 6 * |Real.log x| ^ 7 := by
          have htabs : |κ| ≠ 0 := abs_ne_zero.mpr hκ
          dsimp only [u]
          rw [abs_mul, mul_pow]
          field_simp [htabs]

/-- Asymptotic growth of `Real.kappaLog`:
`kappaLog κ x / (x ^ κ / (2 * κ)) → 1` as `x → +∞` for `0 < κ` (Eq. 11). -/
theorem tendsto_kappaLog_div_rpow_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun x : ℝ ↦ Real.kappaLog κ x / (x ^ κ / (2 * κ))) atTop (𝓝 1) := by
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (2 * κ)) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  have hinv : Tendsto (fun x : ℝ ↦ (x ^ (2 * κ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpow
  have hlim : Tendsto (fun x : ℝ ↦ 1 - (x ^ (2 * κ))⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinv
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.kappaLog_of_ne_zero hκ.ne']
  have hxp : 0 < x ^ κ := Real.rpow_pos_of_pos hx κ
  have h2κ : x ^ (2 * κ) = x ^ κ * x ^ κ := by
    rw [two_mul, Real.rpow_add hx]
  have hneg : x ^ (-κ) = (x ^ κ)⁻¹ := Real.rpow_neg hx.le κ
  rw [h2κ, hneg]
  field_simp [hκ.ne', hxp.ne']

/-- Partial derivative of `Real.kappaLog κ x` with respect to `κ` for `κ ≠ 0` and `0 < x`
(Eq. 12). -/
theorem hasDerivAt_kappaLog_param {κ : ℝ} (hκ : κ ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.kappaLog t x)
      (Real.log x * (x ^ κ + x ^ (-κ)) / (2 * κ) - Real.kappaLog κ x / κ) κ := by
  have hev : (fun t : ℝ ↦ Real.kappaLog t x) =ᶠ[𝓝 κ]
      fun t : ℝ ↦ Real.sinh (t * Real.log x) / t := by
    filter_upwards [isOpen_ne.mem_nhds hκ] with t ht
    exact Real.kappaLog_eq_sinh_log_div ht hx
  have hlin : HasDerivAt (fun t : ℝ ↦ t * Real.log x) (Real.log x) κ := by
    simpa using (hasDerivAt_id' κ).mul_const (Real.log x)
  have hsinh : HasDerivAt (fun t : ℝ ↦ Real.sinh (t * Real.log x))
      (Real.cosh (κ * Real.log x) * Real.log x) κ := hlin.sinh
  have hquot : HasDerivAt (fun t : ℝ ↦ Real.sinh (t * Real.log x) / t)
      ((Real.cosh (κ * Real.log x) * Real.log x * κ - Real.sinh (κ * Real.log x) * 1) /
        κ ^ 2) κ :=
    hsinh.div (hasDerivAt_id' κ) hκ
  refine (hquot.congr_of_eventuallyEq hev).congr_deriv ?_
  have hcosh : Real.cosh (κ * Real.log x) = (x ^ κ + x ^ (-κ)) / 2 := by
    rw [Real.cosh_eq, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx, mul_comm (Real.log x) κ,
      mul_comm (Real.log x) (-κ), neg_mul]
  rw [Real.kappaLog_eq_sinh_log_div hκ hx, hcosh]
  field_simp [hκ]

/-- The first derivative of `Real.kappaLog κ` is strictly positive on `(0, ∞)` (L461). -/
theorem deriv_kappaLog_pos (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < deriv (Real.kappaLog κ) x := by
  rw [Real.deriv_kappaLog κ hx]
  have h1 : 0 < x ^ κ := Real.rpow_pos_of_pos hx κ
  have h2 : 0 < x ^ (-κ) := Real.rpow_pos_of_pos hx (-κ)
  positivity

/-- `Real.kappaLog κ` is strictly increasing on `(0, ∞)` (L462). -/
theorem strictMonoOn_kappaLog_paper (κ : ℝ) : StrictMonoOn (Real.kappaLog κ) (Set.Ioi 0) :=
  Real.strictMonoOn_kappaLog κ

/-- Closed-form second derivative of `Real.kappaLog κ` on `(0, ∞)` (Eq. 14). -/
theorem deriv2_kappaLog_eq (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (Real.kappaLog κ)) x =
      ((κ - 1) * x ^ κ - (κ + 1) * x ^ (-κ)) / (2 * x ^ 2) := by
  have hev : deriv (Real.kappaLog κ) =ᶠ[𝓝 x]
      fun t : ℝ ↦ (t ^ κ + t ^ (-κ)) / (2 * t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    exact Real.deriv_kappaLog κ ht
  exact ((Real.hasDerivAt_deriv_kappaLog κ hx).congr_of_eventuallyEq hev).deriv

/-- Rate difference `d_ln(x, κ) = ∂ ln_κ(x)/∂x - d ln(x)/dx` comparing the growth rates of
`Real.kappaLog κ` and `Real.log` (Proposition 2). -/
def kappaLogRateDiff (x κ : ℝ) : ℝ :=
  deriv (Real.kappaLog κ) x - deriv Real.log x

/-- Definitional unfolding of `kappaLogRateDiff`. -/
theorem kappaLogRateDiff_def (x κ : ℝ) :
    kappaLogRateDiff x κ = deriv (Real.kappaLog κ) x - deriv Real.log x := by
  rfl

/-- Explicit formula for `kappaLogRateDiff x κ` when `0 < x`. -/
theorem kappaLogRateDiff_eq {x : ℝ} (hx : 0 < x) (κ : ℝ) :
    kappaLogRateDiff x κ = (x ^ κ + x ^ (-κ)) / (2 * x) - x⁻¹ := by
  rw [kappaLogRateDiff_def, Real.deriv_kappaLog κ hx, Real.deriv_log']

/-- Proposition 2 (`propo:kpl-increase`), non-strict part (i):
`deriv Real.log x ≤ deriv (Real.kappaLog κ) x` for all `κ : ℝ` and `0 < x`. -/
theorem deriv_log_le_deriv_kappaLog (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv Real.log x ≤ deriv (Real.kappaLog κ) x := by
  rw [Real.deriv_log', Real.deriv_kappaLog κ hx]
  have h1 : 0 < x ^ κ := Real.rpow_pos_of_pos hx κ
  have hneg : x ^ (-κ) = (x ^ κ)⁻¹ := Real.rpow_neg hx.le κ
  have hsum : 2 ≤ x ^ κ + x ^ (-κ) := by
    rw [hneg]
    have hsq : 0 ≤ (x ^ κ - 1) ^ 2 := sq_nonneg _
    have hmul : 2 * x ^ κ ≤ x ^ κ * x ^ κ + 1 := by linarith
    calc
      2 = (2 * x ^ κ) / x ^ κ := (mul_div_cancel_right₀ 2 h1.ne').symm
      _ ≤ (x ^ κ * x ^ κ + 1) / x ^ κ := div_le_div_of_nonneg_right hmul h1.le
      _ = x ^ κ + (x ^ κ)⁻¹ := by
        field_simp [h1.ne']
  calc
    x⁻¹ = 2 / (2 * x) := by
      field_simp [hx.ne']
    _ ≤ (x ^ κ + x ^ (-κ)) / (2 * x) := div_le_div_of_nonneg_right hsum (by positivity)

/-- Proposition 2 (`propo:kpl-increase`), repaired strict part (i'):
for `κ ≠ 0`, `0 < x`, and `x ≠ 1`, `deriv Real.log x < deriv (Real.kappaLog κ) x`. -/
theorem deriv_log_lt_deriv_kappaLog {κ : ℝ} (hκ : κ ≠ 0) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1) :
    deriv Real.log x < deriv (Real.kappaLog κ) x := by
  rw [Real.deriv_log', Real.deriv_kappaLog κ hx0]
  have h1 : 0 < x ^ κ := Real.rpow_pos_of_pos hx0 κ
  have hne1 : x ^ κ ≠ 1 := by
    intro heq
    have hlog : Real.log (x ^ κ) = Real.log 1 := congrArg Real.log heq
    rw [Real.log_rpow hx0, Real.log_one] at hlog
    rcases mul_eq_zero.mp hlog with hκ0 | hxlog
    · exact hκ hκ0
    · rcases Real.log_eq_zero.mp hxlog with rfl | rfl | rfl
      · exact hx0.ne' rfl
      · exact hx1 rfl
      · exact absurd hx0 (by norm_num)
  have hneg : x ^ (-κ) = (x ^ κ)⁻¹ := Real.rpow_neg hx0.le κ
  have hsum : 2 < x ^ κ + x ^ (-κ) := by
    rw [hneg]
    have hsq : 0 < (x ^ κ - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne1)
    have hmul : 2 * x ^ κ < x ^ κ * x ^ κ + 1 := by linarith
    calc
      2 = (2 * x ^ κ) / x ^ κ := (mul_div_cancel_right₀ 2 h1.ne').symm
      _ < (x ^ κ * x ^ κ + 1) / x ^ κ := div_lt_div_of_pos_right hmul h1
      _ = x ^ κ + (x ^ κ)⁻¹ := by
        field_simp [h1.ne']
  calc
    x⁻¹ = 2 / (2 * x) := by
      field_simp [hx0.ne']
    _ < (x ^ κ + x ^ (-κ)) / (2 * x) := div_lt_div_of_pos_right hsum (by positivity)

/-- Erratum counterexample for Proposition 2(i) at `x = 1`:
`deriv (Real.kappaLog κ) 1 = deriv Real.log 1` for every `κ : ℝ`, so strict inequality fails
at `x = 1` even when `κ > 0`. -/
theorem deriv_kappaLog_one_eq_deriv_log (κ : ℝ) :
    deriv (Real.kappaLog κ) 1 = deriv Real.log 1 := by
  rw [Real.deriv_kappaLog κ one_pos, Real.deriv_log']
  norm_num

/-- Explicit refutation of the paper's unguarded strict inequality claim in Proposition 2(i)
for all `x > 0`. -/
theorem not_strict_deriv_kappaLog_forall_pos :
    ¬ (∀ κ : ℝ, 0 < κ → ∀ x : ℝ, 0 < x → deriv Real.log x < deriv (Real.kappaLog κ) x) := by
  intro h
  have h1 := h 1 one_pos 1 one_pos
  rw [deriv_kappaLog_one_eq_deriv_log] at h1
  exact lt_irrefl _ h1

/-- Derivative of `kappaLogRateDiff x κ` with respect to `κ` for `0 < x` (L477). -/
theorem hasDerivAt_kappaLogRateDiff_param {x : ℝ} (hx : 0 < x) (κ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ kappaLogRateDiff x t)
      (Real.log x / (2 * x) * (x ^ κ - x ^ (-κ))) κ := by
  have heq : (fun t : ℝ ↦ kappaLogRateDiff x t) =
      fun t : ℝ ↦ (x ^ t + x ^ (-t)) / (2 * x) - x⁻¹ :=
    funext (kappaLogRateDiff_eq hx)
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ ↦ x ^ t) (Real.log x * 1 * x ^ κ) κ :=
    HasDerivAt.const_rpow hx (hasDerivAt_id' κ)
  have h2 : HasDerivAt (fun t : ℝ ↦ x ^ (-t)) (Real.log x * (-1) * x ^ (-κ)) κ :=
    HasDerivAt.const_rpow hx (hasDerivAt_neg κ)
  refine (((h1.add h2).div_const (2 * x)).sub_const x⁻¹).congr_deriv ?_
  ring

/-- Proposition 2 (`propo:kpl-increase`), part (ii): for `0 < x`, `κ ↦ kappaLogRateDiff x κ`
is monotonically increasing on `[0, ∞)`. -/
theorem monotoneOn_kappaLogRateDiff {x : ℝ} (hx : 0 < x) :
    MonotoneOn (fun κ : ℝ ↦ kappaLogRateDiff x κ) (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun κ _ ↦ (hasDerivAt_kappaLogRateDiff_param hx κ).continuousAt.continuousWithinAt)
    (fun κ _ ↦ (hasDerivAt_kappaLogRateDiff_param hx κ).differentiableAt.differentiableWithinAt)
    (fun κ hκ ↦ ?_)
  rw [interior_Ici] at hκ
  rw [(hasDerivAt_kappaLogRateDiff_param hx κ).deriv]
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · have hlog : Real.log x ≤ 0 := Real.log_nonpos hx.le hx1.le
    have hle : x ^ κ ≤ x ^ (-κ) := by
      rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx]
      exact Real.exp_le_exp.mpr (by nlinarith [hκ.le])
    have hsub : x ^ κ - x ^ (-κ) ≤ 0 := sub_nonpos.mpr hle
    exact mul_nonneg_of_nonpos_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg hlog (by positivity)) hsub
  · simp
  · have hlog : 0 ≤ Real.log x := (Real.log_pos hx1).le
    have hle : x ^ (-κ) ≤ x ^ κ := by
      rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx]
      exact Real.exp_le_exp.mpr (by nlinarith [hκ.le])
    have hsub : 0 ≤ x ^ κ - x ^ (-κ) := sub_nonneg.mpr hle
    exact mul_nonneg (div_nonneg hlog (by positivity)) hsub

/-- Inflection point `x_+ = ((κ + 1) / (κ - 1)) ^ (1 / (2 * κ))` of `Real.kappaLog κ` for
`1 < κ` (Proposition 3). -/
def kappaLogInflection (κ : ℝ) : ℝ :=
  ((κ + 1) / (κ - 1)) ^ (1 / (2 * κ))

/-- Definitional unfolding of `kappaLogInflection`. -/
theorem kappaLogInflection_def (κ : ℝ) :
    kappaLogInflection κ = ((κ + 1) / (κ - 1)) ^ (1 / (2 * κ)) := by
  rfl

/-- For `1 < κ`, `1 < kappaLogInflection κ` (and in particular `0 < kappaLogInflection κ`). -/
theorem one_lt_kappaLogInflection {κ : ℝ} (hκ : 1 < κ) : 1 < kappaLogInflection κ := by
  rw [kappaLogInflection_def]
  have hbase : 1 < (κ + 1) / (κ - 1) := (one_lt_div (sub_pos.mpr hκ)).mpr (by linarith)
  have hexp : 0 < 1 / (2 * κ) := by positivity
  exact Real.one_lt_rpow hbase hexp

/-- Positivity of `kappaLogInflection κ` for `1 < κ`. -/
theorem kappaLogInflection_pos {κ : ℝ} (hκ : 1 < κ) : 0 < kappaLogInflection κ :=
  one_pos.trans (one_lt_kappaLogInflection hκ)

private lemma kappaLogInflection_rpow_two_mul {κ : ℝ} (hκ : 1 < κ) :
    kappaLogInflection κ ^ (2 * κ) = (κ + 1) / (κ - 1) := by
  have hbase : 0 ≤ (κ + 1) / (κ - 1) := by
    have : 0 < κ - 1 := sub_pos.mpr hκ
    positivity
  have h2κ : (2 * κ) ≠ 0 := by positivity
  rw [kappaLogInflection_def, ← Real.rpow_mul hbase, one_div_mul_cancel h2κ, Real.rpow_one]

/-- For `0 ≤ κ ≤ 1`, the second derivative of `Real.kappaLog κ` is strictly negative on
`(0, ∞)` (Proposition 3(i)). -/
theorem deriv2_kappaLog_neg_of_le_one {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) {x : ℝ}
    (hx : 0 < x) : deriv (deriv (Real.kappaLog κ)) x < 0 := by
  rw [deriv2_kappaLog_eq κ hx]
  have h1 : (κ - 1) * x ^ κ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hκ1) (Real.rpow_nonneg hx.le κ)
  have h2 : 0 < (κ + 1) * x ^ (-κ) :=
    mul_pos (by linarith) (Real.rpow_pos_of_pos hx (-κ))
  have hden : 0 < 2 * x ^ 2 := by positivity
  exact div_neg_of_neg_of_pos (by linarith) hden

/-- Proposition 3 (`propo:kpl-convexity`), part (i): for `0 ≤ κ ≤ 1`, `Real.kappaLog κ` is
strictly concave on `(0, ∞)`. -/
theorem strictConcaveOn_kappaLog_of_le_one {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    StrictConcaveOn ℝ (Set.Ioi 0) (Real.kappaLog κ) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ioi 0) (Real.continuousOn_kappaLog κ) ?_
  intro x hx
  rw [isOpen_Ioi.interior_eq] at hx
  exact deriv2_kappaLog_neg_of_le_one hκ0 hκ1 hx

/-- Proposition 3 (`propo:kpl-convexity`), part (i): for `0 ≤ κ ≤ 1`, `Real.kappaLog κ` is
concave on `(0, ∞)`. -/
theorem concaveOn_kappaLog_of_le_one {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ConcaveOn ℝ (Set.Ioi 0) (Real.kappaLog κ) :=
  (strictConcaveOn_kappaLog_of_le_one hκ0 hκ1).concaveOn

private lemma deriv2_kappaLog_factor {κ : ℝ} (hκ : 1 < κ) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (Real.kappaLog κ)) x =
      (κ - 1) * x ^ (-κ) * (x ^ (2 * κ) - (κ + 1) / (κ - 1)) / (2 * x ^ 2) := by
  rw [deriv2_kappaLog_eq κ hx]
  have hκ1 : κ - 1 ≠ 0 := (sub_pos.mpr hκ).ne'
  have hmul : x ^ (-κ) * x ^ (2 * κ) = x ^ κ := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  calc
    ((κ - 1) * x ^ κ - (κ + 1) * x ^ (-κ)) / (2 * x ^ 2)
      = ((κ - 1) * (x ^ (-κ) * x ^ (2 * κ)) - (κ + 1) * x ^ (-κ)) / (2 * x ^ 2) := by
        rw [hmul]
    _ = (κ - 1) * x ^ (-κ) * (x ^ (2 * κ) - (κ + 1) / (κ - 1)) / (2 * x ^ 2) := by
        field_simp [hκ1]

/-- For `1 < κ` and `0 < x < kappaLogInflection κ`, `deriv (deriv (Real.kappaLog κ)) x < 0`
(Proposition 3(ii)). -/
theorem deriv2_kappaLog_neg_of_lt_inflection {κ : ℝ} (hκ : 1 < κ) {x : ℝ} (hx0 : 0 < x)
    (hx : x < kappaLogInflection κ) : deriv (deriv (Real.kappaLog κ)) x < 0 := by
  rw [deriv2_kappaLog_factor hκ hx0]
  have hpow : x ^ (2 * κ) < (κ + 1) / (κ - 1) := by
    rw [← kappaLogInflection_rpow_two_mul hκ]
    exact Real.rpow_lt_rpow hx0.le hx (by positivity)
  have h1 : 0 < (κ - 1) * x ^ (-κ) :=
    mul_pos (sub_pos.mpr hκ) (Real.rpow_pos_of_pos hx0 (-κ))
  have hnum : (κ - 1) * x ^ (-κ) * (x ^ (2 * κ) - (κ + 1) / (κ - 1)) < 0 :=
    mul_neg_of_pos_of_neg h1 (sub_neg.mpr hpow)
  exact div_neg_of_neg_of_pos hnum (by positivity)

/-- For `1 < κ`, the second derivative of `Real.kappaLog κ` vanishes at `kappaLogInflection κ`
(Proposition 3(ii)). -/
theorem deriv2_kappaLog_inflection {κ : ℝ} (hκ : 1 < κ) :
    deriv (deriv (Real.kappaLog κ)) (kappaLogInflection κ) = 0 := by
  rw [deriv2_kappaLog_factor hκ (kappaLogInflection_pos hκ), kappaLogInflection_rpow_two_mul hκ]
  simp

/-- For `1 < κ` and `kappaLogInflection κ < x`, `0 < deriv (deriv (Real.kappaLog κ)) x`
(Proposition 3(ii)). -/
theorem deriv2_kappaLog_pos_of_inflection_lt {κ : ℝ} (hκ : 1 < κ) {x : ℝ}
    (hx : kappaLogInflection κ < x) : 0 < deriv (deriv (Real.kappaLog κ)) x := by
  have hx0 : 0 < x := (kappaLogInflection_pos hκ).trans hx
  rw [deriv2_kappaLog_factor hκ hx0]
  have hpow : (κ + 1) / (κ - 1) < x ^ (2 * κ) := by
    rw [← kappaLogInflection_rpow_two_mul hκ]
    exact Real.rpow_lt_rpow (kappaLogInflection_pos hκ).le hx (by positivity)
  have h1 : 0 < (κ - 1) * x ^ (-κ) :=
    mul_pos (sub_pos.mpr hκ) (Real.rpow_pos_of_pos hx0 (-κ))
  have hnum : 0 < (κ - 1) * x ^ (-κ) * (x ^ (2 * κ) - (κ + 1) / (κ - 1)) :=
    mul_pos h1 (sub_pos.mpr hpow)
  exact div_pos hnum (by positivity)

/-- Proposition 3 (`propo:kpl-convexity`), part (ii): for `1 < κ`, `Real.kappaLog κ` is
strictly concave on `(0, x_+]`. -/
theorem strictConcaveOn_kappaLog_Ioc {κ : ℝ} (hκ : 1 < κ) :
    StrictConcaveOn ℝ (Set.Ioc 0 (kappaLogInflection κ)) (Real.kappaLog κ) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ioc 0 _)
    ((Real.continuousOn_kappaLog κ).mono Set.Ioc_subset_Ioi_self) ?_
  intro x hx
  rw [interior_Ioc] at hx
  exact deriv2_kappaLog_neg_of_lt_inflection hκ hx.1 hx.2

/-- Proposition 3 (`propo:kpl-convexity`), part (ii): for `1 < κ`, `Real.kappaLog κ` is
concave on `(0, x_+]`. -/
theorem concaveOn_kappaLog_Ioc {κ : ℝ} (hκ : 1 < κ) :
    ConcaveOn ℝ (Set.Ioc 0 (kappaLogInflection κ)) (Real.kappaLog κ) :=
  (strictConcaveOn_kappaLog_Ioc hκ).concaveOn

/-- Proposition 3 (`propo:kpl-convexity`), part (ii): for `1 < κ`, `Real.kappaLog κ` is
concave on `(0, x_+)`. -/
theorem concaveOn_kappaLog_Ioo {κ : ℝ} (hκ : 1 < κ) :
    ConcaveOn ℝ (Set.Ioo 0 (kappaLogInflection κ)) (Real.kappaLog κ) :=
  (concaveOn_kappaLog_Ioc hκ).subset Set.Ioo_subset_Ioc_self (convex_Ioo 0 _)

/-- Proposition 3 (`propo:kpl-convexity`), part (ii): for `1 < κ`, `Real.kappaLog κ` is
strictly convex on `[x_+, ∞)`. -/
theorem strictConvexOn_kappaLog_Ici {κ : ℝ} (hκ : 1 < κ) :
    StrictConvexOn ℝ (Set.Ici (kappaLogInflection κ)) (Real.kappaLog κ) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici _)
    ((Real.continuousOn_kappaLog κ).mono fun x hx ↦
      (kappaLogInflection_pos hκ).trans_le hx) ?_
  intro x hx
  rw [interior_Ici] at hx
  exact deriv2_kappaLog_pos_of_inflection_lt hκ hx

/-- Proposition 3 (`propo:kpl-convexity`), part (ii): for `1 < κ`, `Real.kappaLog κ` is
convex on `[x_+, ∞)`. -/
theorem convexOn_kappaLog_Ici {κ : ℝ} (hκ : 1 < κ) :
    ConvexOn ℝ (Set.Ici (kappaLogInflection κ)) (Real.kappaLog κ) :=
  (strictConvexOn_kappaLog_Ici hκ).convexOn

/-! ### 3. Section S1 (Supplement): Taylor Series, Proposition S1, and Logarithm Identities -/

/-- Taylor power series expansion of `Real.kappaExp κ y` for `(κ * y) ^ 2 < 1` (Eq. S1.1). -/
theorem kappaExp_taylor_series {κ y : ℝ} (h : (κ * y) ^ 2 < 1) :
    HasSum (fun n : ℕ ↦ Real.kappaExpPoly n κ * y ^ n / (n ! : ℝ)) (Real.kappaExp κ y) :=
  Real.hasSum_kappaExp h

/-- Series identity `Real.kappaExp κ y = ∑' n, Real.kappaExpPoly n κ * y ^ n / n!` for
`(κ * y) ^ 2 < 1` (Eq. S1.1). -/
theorem kappaExp_eq_tsum {κ y : ℝ} (h : (κ * y) ^ 2 < 1) :
    Real.kappaExp κ y = ∑' n : ℕ, Real.kappaExpPoly n κ * y ^ n / (n ! : ℝ) :=
  (Real.hasSum_kappaExp h).tsum_eq.symm

/-- Explicit evaluation `Real.kappaExpPoly 3 κ = 1 - κ ^ 2` (L2733). -/
theorem kappaExpPoly_three (κ : ℝ) : Real.kappaExpPoly 3 κ = 1 - κ ^ 2 := by
  rw [show (3 : ℕ) = 1 + 2 by rfl, Real.kappaExpPoly_add_two, Real.kappaExpPoly_one]
  norm_num

/-- Explicit evaluation `Real.kappaExpPoly 4 κ = 1 - 4 * κ ^ 2` (L2733). -/
theorem kappaExpPoly_four (κ : ℝ) : Real.kappaExpPoly 4 κ = 1 - 4 * κ ^ 2 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, Real.kappaExpPoly_add_two, Real.kappaExpPoly_two]
  norm_num

/-- Explicit evaluation `Real.kappaExpPoly 5 κ = (1 - κ ^ 2) * (1 - 9 * κ ^ 2)` (L2733). -/
theorem kappaExpPoly_five (κ : ℝ) :
    Real.kappaExpPoly 5 κ = (1 - κ ^ 2) * (1 - 9 * κ ^ 2) := by
  rw [show (5 : ℕ) = 3 + 2 by rfl, Real.kappaExpPoly_add_two, kappaExpPoly_three]
  norm_num
  ring

/-- Explicit evaluation `Real.kappaExpPoly 6 κ = (1 - 4 * κ ^ 2) * (1 - 16 * κ ^ 2)` (L2733). -/
theorem kappaExpPoly_six (κ : ℝ) :
    Real.kappaExpPoly 6 κ = (1 - 4 * κ ^ 2) * (1 - 16 * κ ^ 2) := by
  rw [show (6 : ℕ) = 4 + 2 by rfl, Real.kappaExpPoly_add_two, kappaExpPoly_four]
  norm_num
  ring

/-- Combined explicit formulas for the first seven Taylor polynomials `ξ_0, ..., ξ_6` (L2733). -/
theorem kappaExpPoly_eval_le_six (κ : ℝ) :
    Real.kappaExpPoly 0 κ = 1 ∧
      Real.kappaExpPoly 1 κ = 1 ∧
      Real.kappaExpPoly 2 κ = 1 ∧
      Real.kappaExpPoly 3 κ = 1 - κ ^ 2 ∧
      Real.kappaExpPoly 4 κ = 1 - 4 * κ ^ 2 ∧
      Real.kappaExpPoly 5 κ = (1 - κ ^ 2) * (1 - 9 * κ ^ 2) ∧
      Real.kappaExpPoly 6 κ = (1 - 4 * κ ^ 2) * (1 - 16 * κ ^ 2) :=
  ⟨Real.kappaExpPoly_zero κ, Real.kappaExpPoly_one κ, Real.kappaExpPoly_two κ,
    kappaExpPoly_three κ, kappaExpPoly_four κ, kappaExpPoly_five κ, kappaExpPoly_six κ⟩

/-- `HasSum` version of the deviation series between `Real.kappaExp κ y` and `Real.exp y` for
`(κ * y) ^ 2 < 1` (Eq. S1.4). -/
theorem kappaExp_sub_exp_hasSum {κ y : ℝ} (h : (κ * y) ^ 2 < 1) :
    HasSum (fun n : ℕ ↦ (Real.kappaExpPoly (n + 3) κ - 1) * y ^ (n + 3) / ((n + 3)! : ℝ))
      (Real.kappaExp κ y - Real.exp y) := by
  have h1 : HasSum (fun n : ℕ ↦ Real.kappaExpPoly n κ * y ^ n / (n ! : ℝ))
      (Real.kappaExp κ y) := Real.hasSum_kappaExp h
  have h2 : HasSum (fun n : ℕ ↦ y ^ n / (n ! : ℝ)) (Real.exp y) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp y
  have hsub : HasSum (fun n : ℕ ↦ (Real.kappaExpPoly n κ - 1) * y ^ n / (n ! : ℝ))
      (Real.kappaExp κ y - Real.exp y) := by
    refine (h1.sub h2).congr_fun fun n ↦ ?_
    ring
  have hhead :
      (∑ i ∈ Finset.range 3, (Real.kappaExpPoly i κ - 1) * y ^ i / (i ! : ℝ)) = 0 := by
    simp [Finset.sum_range_succ, Real.kappaExpPoly_zero, Real.kappaExpPoly_one,
      Real.kappaExpPoly_two]
  rw [← sub_zero (Real.kappaExp κ y - Real.exp y), ← hhead]
  exact (hasSum_nat_add_iff'
    (f := fun n : ℕ ↦ (Real.kappaExpPoly n κ - 1) * y ^ n / (n ! : ℝ)) 3).mpr hsub

/-- Series expansion of `Real.kappaExp κ y - Real.exp y` starting at order `n = 3` for
`(κ * y) ^ 2 < 1` (Eq. S1.4). -/
theorem kappaExp_sub_exp_series {κ y : ℝ} (h : (κ * y) ^ 2 < 1) :
    Real.kappaExp κ y - Real.exp y =
      ∑' n : ℕ, (Real.kappaExpPoly (n + 3) κ - 1) * y ^ (n + 3) / ((n + 3)! : ℝ) :=
  (kappaExp_sub_exp_hasSum h).tsum_eq.symm

/-- Equivalent additive series representation `Real.kappaExp κ y = Real.exp y + ∑' n, ...` for
`(κ * y) ^ 2 < 1` (Eq. S1.4). -/
theorem kappaExp_eq_exp_sub {κ y : ℝ} (h : (κ * y) ^ 2 < 1) :
    Real.kappaExp κ y =
      Real.exp y +
        ∑' n : ℕ, (Real.kappaExpPoly (n + 3) κ - 1) * y ^ (n + 3) / ((n + 3)! : ℝ) :=
  eq_add_of_sub_eq' (kappaExp_sub_exp_series h)

/-- Difference `ξ'_n(κ) = 1 - ξ_n(κ)` between the `n`-th Taylor coefficient of `Real.kappaExp`
and that of `Real.exp` (Proposition S1). -/
def kappaExpCorrection (n : ℕ) (κ : ℝ) : ℝ :=
  1 - Real.kappaExpPoly n κ

/-- Definitional unfolding of `kappaExpCorrection`. -/
theorem kappaExpCorrection_def (n : ℕ) (κ : ℝ) :
    kappaExpCorrection n κ = 1 - Real.kappaExpPoly n κ := by
  rfl

/-- Base evaluation `kappaExpCorrection 0 κ = 0` (Eq. S1.5a). -/
@[simp, grind =]
theorem kappaExpCorrection_zero (κ : ℝ) : kappaExpCorrection 0 κ = 0 := by
  simp [kappaExpCorrection_def, Real.kappaExpPoly_zero]

/-- Base evaluation `kappaExpCorrection 1 κ = 0` (Eq. S1.5a). -/
@[simp, grind =]
theorem kappaExpCorrection_one (κ : ℝ) : kappaExpCorrection 1 κ = 0 := by
  simp [kappaExpCorrection_def, Real.kappaExpPoly_one]

/-- Base evaluation `kappaExpCorrection 2 κ = 0` (Eq. S1.5a). -/
@[simp, grind =]
theorem kappaExpCorrection_two (κ : ℝ) : kappaExpCorrection 2 κ = 0 := by
  simp [kappaExpCorrection_def, Real.kappaExpPoly_two]

/-- Two-step recurrence for `kappaExpCorrection` (Eq. S1.5b):
`ξ'_{n+2}(κ) = ξ'_n(κ) + n^2 κ^2 (1 - ξ'_n(κ))`. -/
theorem kappaExpCorrection_add_two (n : ℕ) (κ : ℝ) :
    kappaExpCorrection (n + 2) κ =
      kappaExpCorrection n κ + (n : ℝ) ^ 2 * κ ^ 2 * (1 - kappaExpCorrection n κ) := by
  simp only [kappaExpCorrection_def, Real.kappaExpPoly_add_two]
  ring

/-- Two-step product recurrence `Real.kappaExpPoly (n + 2) κ = (1 - n^2 κ^2) * kappaExpPoly n κ`
(Eq. S1.6). -/
theorem kappaExpPoly_ratio (n : ℕ) (κ : ℝ) :
    Real.kappaExpPoly (n + 2) κ = (1 - (n : ℝ) ^ 2 * κ ^ 2) * Real.kappaExpPoly n κ :=
  Real.kappaExpPoly_add_two n κ

/-- Division form of Eq. (S1.6) when `Real.kappaExpPoly n κ ≠ 0`. -/
theorem kappaExpPoly_div_eq {n : ℕ} {κ : ℝ} (h : Real.kappaExpPoly n κ ≠ 0) :
    Real.kappaExpPoly (n + 2) κ / Real.kappaExpPoly n κ = 1 - (n : ℝ) ^ 2 * κ ^ 2 := by
  rw [kappaExpPoly_ratio, mul_div_cancel_right₀ _ h]

/-- Leading `κ^2` coefficient `c_n` of `kappaExpCorrection n κ`, defined recursively by
`c_0 = c_1 = 0` and `c_{n+2} = c_n + n^2` (Proposition S1). -/
def kappaExpCorrectionLeadingCoeff : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n + 2 => kappaExpCorrectionLeadingCoeff n + (n : ℝ) ^ 2

/-- Base value `kappaExpCorrectionLeadingCoeff 0 = 0`. -/
@[simp, grind =]
theorem kappaExpCorrectionLeadingCoeff_zero : kappaExpCorrectionLeadingCoeff 0 = 0 := by
  rfl

/-- Base value `kappaExpCorrectionLeadingCoeff 1 = 0`. -/
@[simp, grind =]
theorem kappaExpCorrectionLeadingCoeff_one : kappaExpCorrectionLeadingCoeff 1 = 0 := by
  rfl

/-- Base value `kappaExpCorrectionLeadingCoeff 2 = 0`. -/
@[simp, grind =]
theorem kappaExpCorrectionLeadingCoeff_two : kappaExpCorrectionLeadingCoeff 2 = 0 := by
  simp [kappaExpCorrectionLeadingCoeff]

/-- Recurrence `c_{n+2} = c_n + n^2` for `kappaExpCorrectionLeadingCoeff`. -/
theorem kappaExpCorrectionLeadingCoeff_add_two (n : ℕ) :
    kappaExpCorrectionLeadingCoeff (n + 2) = kappaExpCorrectionLeadingCoeff n + (n : ℝ) ^ 2 := by
  rfl

/-- Closed-form even parity formula for the leading `κ^2` coefficient (Eq. S1.5c, `n = 2k`). -/
theorem kappaExpCorrectionLeadingCoeff_even (k : ℕ) :
    kappaExpCorrectionLeadingCoeff (2 * k + 2) = ∑ j ∈ Finset.Icc 1 k, ((2 * (j : ℝ)) ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega,
      kappaExpCorrectionLeadingCoeff_add_two, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    push_cast
    ring

/-- Closed-form odd parity formula for the leading `κ^2` coefficient (Eq. S1.5c, `n = 2k + 1`). -/
theorem kappaExpCorrectionLeadingCoeff_odd (k : ℕ) :
    kappaExpCorrectionLeadingCoeff (2 * k + 3) =
      ∑ j ∈ Finset.range (k + 1), ((2 * (j : ℝ) + 1) ^ 2) := by
  induction k with
  | zero =>
    rw [show 2 * 0 + 3 = 1 + 2 by omega, kappaExpCorrectionLeadingCoeff_add_two]
    simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 3 = (2 * k + 3) + 2 by omega,
      kappaExpCorrectionLeadingCoeff_add_two, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    push_cast
    ring

/-- Quantitative `O(κ^4)` remainder bound on `|κ| ≤ 1` for the leading `κ^2` approximation of
`kappaExpCorrection n κ` (Proposition S1). -/
theorem kappaExpCorrection_eq_leading_add_bigO (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ κ : ℝ, |κ| ≤ 1 →
        |kappaExpCorrection n κ - kappaExpCorrectionLeadingCoeff n * κ ^ 2| ≤ C * κ ^ 4 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨0, le_rfl, fun κ _ ↦ by simp⟩
  | one =>
    refine ⟨0, le_rfl, fun κ _ ↦ by simp⟩
  | more n ih0 _ =>
    rcases ih0 with ⟨C, hC0, hC⟩
    refine ⟨C + (n : ℝ) ^ 2 * (|kappaExpCorrectionLeadingCoeff n| + C), by positivity,
      fun κ hκ ↦ ?_⟩
    have hrem := hC κ hκ
    have hκsq_le : κ ^ 2 ≤ 1 := by
      have : |κ| ^ 2 ≤ 1 ^ 2 := by gcongr
      simpa [sq_abs] using this
    have hxi_bound :
        |kappaExpCorrection n κ| ≤ (|kappaExpCorrectionLeadingCoeff n| + C) * κ ^ 2 := by
      calc
        |kappaExpCorrection n κ|
          = |(kappaExpCorrection n κ - kappaExpCorrectionLeadingCoeff n * κ ^ 2) +
              kappaExpCorrectionLeadingCoeff n * κ ^ 2| := by ring_nf
        _ ≤ |kappaExpCorrection n κ - kappaExpCorrectionLeadingCoeff n * κ ^ 2| +
              |kappaExpCorrectionLeadingCoeff n * κ ^ 2| := abs_add_le _ _
        _ ≤ C * κ ^ 4 + |kappaExpCorrectionLeadingCoeff n| * κ ^ 2 := by
            gcongr
            rw [abs_mul, abs_sq]
        _ ≤ C * κ ^ 2 + |kappaExpCorrectionLeadingCoeff n| * κ ^ 2 := by
            have hκ4 : κ ^ 4 ≤ κ ^ 2 := by nlinarith [sq_nonneg κ]
            gcongr
        _ = (|kappaExpCorrectionLeadingCoeff n| + C) * κ ^ 2 := by ring
    have hdiff :
        kappaExpCorrection (n + 2) κ - kappaExpCorrectionLeadingCoeff (n + 2) * κ ^ 2 =
          (kappaExpCorrection n κ - kappaExpCorrectionLeadingCoeff n * κ ^ 2) -
            (n : ℝ) ^ 2 * κ ^ 2 * kappaExpCorrection n κ := by
      rw [kappaExpCorrection_add_two, kappaExpCorrectionLeadingCoeff_add_two]
      ring
    rw [hdiff]
    calc
      |(kappaExpCorrection n κ - kappaExpCorrectionLeadingCoeff n * κ ^ 2) -
          (n : ℝ) ^ 2 * κ ^ 2 * kappaExpCorrection n κ|
        ≤ |kappaExpCorrection n κ - kappaExpCorrectionLeadingCoeff n * κ ^ 2| +
            |(n : ℝ) ^ 2 * κ ^ 2 * kappaExpCorrection n κ| := abs_sub _ _
      _ ≤ C * κ ^ 4 + (n : ℝ) ^ 2 * κ ^ 2 * |kappaExpCorrection n κ| := by
          gcongr
          rw [abs_mul, abs_mul, abs_sq, abs_sq]
      _ ≤ C * κ ^ 4 +
            (n : ℝ) ^ 2 * κ ^ 2 * ((|kappaExpCorrectionLeadingCoeff n| + C) * κ ^ 2) := by
          gcongr
      _ = (C + (n : ℝ) ^ 2 * (|kappaExpCorrectionLeadingCoeff n| + C)) * κ ^ 4 := by ring

/-- Asymptotic `IsBigO` formulation `ξ'_n(κ) - c_n κ^2 = O(κ^4)` as `κ → 0` (Proposition S1). -/
theorem kappaExpCorrection_sub_leading_isBigO (n : ℕ) :
    (fun κ : ℝ ↦ kappaExpCorrection n κ - kappaExpCorrectionLeadingCoeff n * κ ^ 2)
      =O[𝓝 0] (fun κ : ℝ ↦ κ ^ 4) := by
  rcases kappaExpCorrection_eq_leading_add_bigO n with ⟨C, hC0, hC⟩
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with κ hκ
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hκ
  have hbound := hC κ hκ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ κ ^ 4)]
  exact hbound

/-- Symmetric reciprocal integral representation of `Real.kappaLog` for `0 < x` (Eq. S1.7):
`ln_κ(x) = (1 / 2) * ∫ t in x⁻¹..x, 1 / t ^ (κ + 1)`. -/
theorem kappaLog_eq_half_integral (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    Real.kappaLog κ x = (1 / 2) * ∫ t in x⁻¹..x, 1 / t ^ (κ + 1) := by
  rw [Real.kappaLog_eq_half_integral κ hx]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hmin : 0 < min x⁻¹ x := lt_min (inv_pos.mpr hx) hx
  have ht_pos : 0 < t := hmin.trans_le ht.1
  rw [one_div, ← Real.rpow_neg ht_pos.le]
  congr 1
  ring

/-- Hyperbolic sine representation of `Real.kappaLog` for `κ ≠ 0` and `0 < x` (Eq. S1.8):
`ln_κ(x) = (1 / κ) * sinh(κ * ln x)`. -/
theorem kappaLog_eq_sinh_log_div {κ : ℝ} (hκ : κ ≠ 0) {x : ℝ} (hx : 0 < x) :
    Real.kappaLog κ x = (1 / κ) * Real.sinh (κ * Real.log x) := by
  rw [Real.kappaLog_eq_sinh_log_div hκ hx, one_div_mul_eq_div]

end Papers.arxiv_2505_14713
