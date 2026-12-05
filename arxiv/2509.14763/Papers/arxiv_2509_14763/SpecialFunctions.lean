module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Papers.arxiv_2509_14763.ErfcBounds

/-!
# Real Special Functions for Large-Order Eigenvalue Asymptotics

Real exponential integral (`expIntegral`) and real Gaussian and Dawson iterated boundary-layer
integrals, together with their differential, logarithmic-singularity, and real-axis Stokes
large-argument asymptotic properties across `arXiv:2509.14763` (for complex continuations and
cut-plane / quadrant Stokes asymptotics, see `ComplexSpecialFunctions.lean`).

## Main declarations

- `expIntegral`: real exponential integral `Ei(x) = log |x| + ∫₀ˣ (e^t - 1)/t dt` (with continuous
  removable-singularity extension `1` at `t = 0`), satisfying `d/dx Ei(x) = e^x / x` for `x ≠ 0`
  (`hasDerivAt_expIntegral`), `Ei(2ξ) - log ξ → log 2` as `ξ → 0⁺`
  (`tendsto_expIntegral_two_mul_sub_log`), and `Ei(x) / (e^x / x) → 1` as `x → +∞`
  (`tendsto_expIntegral_div_exp_div_self`).
- `aoComplementary`, `aoParticular`: real Gaussian error and iterated particular integrals solving
  `3ξ H' + H'' - 3 = 0` (`aoBoundaryLayer_ode`).
- `rwComplementary`, `rwParticular`: Dawson-type error and iterated particular integrals solving
  `H'' - 2ξ H' = 1` (`rwBoundaryLayer_ode`) and satisfying the `ξ → ±∞` Stokes asymptotic limits
  (`tendsto_rwComplementary_div_atTop`, `tendsto_rwComplementary_div_atBot`,
  `tendsto_rwParticular_div_atTop`, `tendsto_rwParticular_div_atBot`,
  `tendsto_deriv_rwBoundaryLayer_matched_mul_atTop`).

## Source correspondence

* `DivergentEigenvaluesRevision.tex`:
  - Section 2.4 (`\label{ex2:sec2.4}`, `\eqref{ex2inner0}`, lines 411–438): `expIntegral`,
    `hasDerivAt_expIntegral`, `tendsto_expIntegral_two_mul_sub_log`,
    `tendsto_expIntegral_div_exp_div_self`.
  - Section 3.4 (`\eqref{ex3H}`, lines 755–760): `aoComplementary`, `aoParticular`,
    `aoBoundaryLayer_ode`.
  - Section 4.3 & Section 4.4 (lines 1005–1010, 1035–1051): `expIntegral`, `rwComplementary`,
    `rwParticular`, `rwBoundaryLayer_ode`, `tendsto_rwComplementary_div_atTop`,
    `tendsto_rwComplementary_div_atBot`, `tendsto_rwParticular_div_atTop`,
    `tendsto_rwParticular_div_atBot`, `tendsto_deriv_rwBoundaryLayer_matched_mul_atTop`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set MeasureTheory intervalIntegral
open scoped Topology Real

namespace Papers.arxiv_2509_14763

/-! ### Real exponential integral `Ei(x)` -/

/-- Continuous integrand `(e^t - 1) / t` extended by `1` at `t = 0`. -/
def expIntegralKernel (t : ℝ) : ℝ :=
  if t = 0 then 1 else (Real.exp t - 1) / t

@[simp]
theorem expIntegralKernel_zero : expIntegralKernel 0 = 1 := by
  simp [expIntegralKernel]

theorem expIntegralKernel_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    expIntegralKernel t = (Real.exp t - 1) / t := by
  simp [expIntegralKernel, ht]

/-- Continuity of `expIntegralKernel` everywhere on `ℝ`. -/
theorem continuous_expIntegralKernel : Continuous expIntegralKernel := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [ContinuousAt, expIntegralKernel_zero]
    have hd : Tendsto (slope Real.exp 0) (𝓝[≠] 0) (𝓝 (Real.exp 0)) :=
      hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_exp 0)
    rw [Metric.tendsto_nhdsWithin_nhds] at hd
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hd ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    by_cases hs0 : s = 0
    · subst hs0; simpa using hε
    · rw [expIntegralKernel_of_ne_zero hs0]
      have hslope : slope Real.exp 0 s = (Real.exp s - 1) / s := by
        simp [slope_def_field]
      rw [← hslope]
      have hb := hball hs0 hs
      rwa [Real.exp_zero] at hb
  · have hcont_ne : ContinuousAt (fun s : ℝ ↦ (Real.exp s - 1) / s) t := by
      fun_prop (disch := exact ht)
    refine hcont_ne.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds ht] with s hs
    exact expIntegralKernel_of_ne_zero hs

/-- Real exponential integral `Ei(x)` defined via `log |x| + ∫₀ˣ (e^t - 1)/t dt` (up to an
additive Euler–Mascheroni constant absorbed into boundary-layer constants). -/
def expIntegral (x : ℝ) : ℝ :=
  Real.log |x| + ∫ t in (0 : ℝ)..x, expIntegralKernel t

/-- Derivative identity `d/dx Ei(x) = e^x / x` for every `x ≠ 0`. -/
theorem hasDerivAt_expIntegral {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt expIntegral (Real.exp x / x) x := by
  have hint : HasDerivAt (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, expIntegralKernel t)
      (expIntegralKernel x) x :=
    integral_hasDerivAt_right (continuous_expIntegralKernel.intervalIntegrable 0 x)
      (continuous_expIntegralKernel.stronglyMeasurableAtFilter volume (𝓝 x))
      continuous_expIntegralKernel.continuousAt
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log |y|) x⁻¹ x := by
    refine (Real.hasDerivAt_log hx).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hx] with y hy
    simp [Real.log_abs]
  have hsum := hlog.add hint
  rw [expIntegralKernel_of_ne_zero hx] at hsum
  have heq : x⁻¹ + (Real.exp x - 1) / x = Real.exp x / x := by
    field_simp [hx]
    ring
  rw [heq] at hsum
  exact hsum

/-- Logarithmic singularity behavior `Ei(2ξ) - log ξ → log 2` as `ξ → 0⁺`. -/
theorem tendsto_expIntegral_two_mul_sub_log :
    Tendsto (fun ξ : ℝ ↦ expIntegral (2 * ξ) - Real.log ξ) (𝓝[>] 0) (𝓝 (Real.log 2)) := by
  have hint_cont : Continuous (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, expIntegralKernel t) :=
    continuous_primitive (fun a b ↦ continuous_expIntegralKernel.intervalIntegrable a b) 0
  have hint_lim : Tendsto (fun ξ : ℝ ↦ ∫ t in (0 : ℝ)..(2 * ξ), expIntegralKernel t)
      (𝓝[>] 0) (𝓝 0) := by
    have hcomp : Tendsto (fun ξ : ℝ ↦ ∫ t in (0 : ℝ)..(2 * ξ), expIntegralKernel t)
        (𝓝 0) (𝓝 (∫ t in (0 : ℝ)..(2 * (0 : ℝ)), expIntegralKernel t)) :=
      (hint_cont.comp (continuous_const.mul continuous_id)).tendsto 0
    rw [mul_zero, integral_same] at hcomp
    exact hcomp.mono_left nhdsWithin_le_nhds
  have hconst : Tendsto (fun ξ : ℝ ↦ Real.log 2 + ∫ t in (0 : ℝ)..(2 * ξ), expIntegralKernel t)
      (𝓝[>] 0) (𝓝 (Real.log 2 + 0)) :=
    tendsto_const_nhds.add hint_lim
  rw [add_zero] at hconst
  refine hconst.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ (hξ : 0 < ξ)
  have h2ξ : 0 < 2 * ξ := by positivity
  unfold expIntegral
  rw [abs_of_pos h2ξ, Real.log_mul (by norm_num) hξ.ne']
  ring

/-- Regularity at `ξ = 0⁺` selects `α₂ = -1` in `H(ξ) = α₁ + α₂ Ei(2ξ) + log ξ`: if `H(ξ)`
converges to a finite limit `L` as `ξ → 0⁺`, then `α₂ = -1`. -/
theorem blackHole_boundaryLayer_regularity_iff (α₁ α₂ : ℝ) :
    (∃ L : ℝ, Tendsto (fun ξ : ℝ ↦ α₁ + α₂ * expIntegral (2 * ξ) + Real.log ξ)
      (𝓝[>] 0) (𝓝 L)) ↔ α₂ = -1 := by
  constructor
  · rintro ⟨L, hL⟩
    have hdiff := hL.sub (tendsto_expIntegral_two_mul_sub_log.const_mul α₂)
    have hrem : Tendsto (fun ξ : ℝ ↦ α₁ + (α₂ + 1) * Real.log ξ) (𝓝[>] 0)
        (𝓝 (L - α₂ * Real.log 2)) := by
      refine hdiff.congr fun ξ ↦ ?_
      ring
    have hrem2 : Tendsto (fun ξ : ℝ ↦ (α₂ + 1) * Real.log ξ) (𝓝[>] 0)
        (𝓝 (L - α₂ * Real.log 2 - α₁)) := by
      refine (hrem.sub (tendsto_const_nhds (x := α₁))).congr fun ξ ↦ ?_
      ring
    by_contra hne
    have hne' : α₂ + 1 ≠ 0 := fun h ↦ hne (by linarith)
    have hlog := hrem2.const_mul (α₂ + 1)⁻¹
    have hlog' : Tendsto Real.log (𝓝[>] 0)
        (𝓝 ((α₂ + 1)⁻¹ * (L - α₂ * Real.log 2 - α₁))) := by
      refine hlog.congr fun ξ ↦ ?_
      field_simp [hne']
    exact not_tendsto_nhds_of_tendsto_atBot Real.tendsto_log_nhdsGT_zero _ hlog'
  · rintro rfl
    refine ⟨α₁ - Real.log 2, ?_⟩
    have h := tendsto_expIntegral_two_mul_sub_log.neg.const_add α₁
    refine h.congr fun ξ ↦ ?_
    ring

/-- Leading large-`x` asymptotic `Ei(x) / (e^x / x) → 1` as `x → +∞`. -/
theorem tendsto_expIntegral_div_exp_div_self :
    Tendsto (fun x : ℝ ↦ expIntegral x / (Real.exp x / x)) atTop (𝓝 1) := by
  have hibp : ∀ x : ℝ, 1 ≤ x →
      expIntegral x - expIntegral 1 =
        Real.exp x / x - Real.exp 1 + ∫ t in (1 : ℝ)..x, Real.exp t / t ^ 2 := by
    intro x hx
    have h_antideriv : ∀ t ∈ uIcc (1 : ℝ) x,
        HasDerivAt (fun s : ℝ ↦ expIntegral s - Real.exp s / s) (Real.exp t / t ^ 2) t := by
      intro t ht
      rw [uIcc_of_le hx] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h1 := hasDerivAt_expIntegral ht0
      have h2 := (Real.hasDerivAt_exp t).div (hasDerivAt_id t) ht0
      have hsub := h1.sub h2
      have hval : Real.exp t / t - (Real.exp t * id t - Real.exp t * 1) / id t ^ 2 =
          Real.exp t / t ^ 2 := by
        simp only [id_eq]
        field_simp [ht0]
        ring
      rwa [hval] at hsub
    have hint_cont : ContinuousOn (fun t : ℝ ↦ Real.exp t / t ^ 2) (uIcc (1 : ℝ) x) := by
      refine ContinuousOn.div Real.continuous_exp.continuousOn
        (continuous_id.pow 2).continuousOn fun t ht ↦ ?_
      rw [uIcc_of_le hx] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      positivity
    have hftc := integral_eq_sub_of_hasDerivAt h_antideriv hint_cont.intervalIntegrable
    simp only [div_one] at hftc
    linarith
  have hrem_bound : ∀ x : ℝ, 2 ≤ x →
      |∫ t in (1 : ℝ)..x, Real.exp t / t ^ 2| ≤
        (Real.exp (x / 2) - Real.exp 1) + 4 * Real.exp x / x ^ 2 := by
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hx_half1 : (1 : ℝ) ≤ x / 2 := by linarith
    have hx_half2 : x / 2 ≤ x := by linarith
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp t / t ^ 2) (Icc (1 : ℝ) x) :=
      ContinuousOn.div Real.continuous_exp.continuousOn (continuous_id.pow 2).continuousOn
        fun t ht ↦ by
          have ht0 : t ≠ 0 := by linarith [ht.1]
          positivity
    have hcont1 : ContinuousOn (fun t : ℝ ↦ Real.exp t / t ^ 2) (uIcc (1 : ℝ) (x / 2)) := by
      rw [uIcc_of_le hx_half1]
      exact hcont.mono (Icc_subset_Icc le_rfl hx_half2)
    have hcont2 : ContinuousOn (fun t : ℝ ↦ Real.exp t / t ^ 2) (uIcc (x / 2) x) := by
      rw [uIcc_of_le hx_half2]
      exact hcont.mono (Icc_subset_Icc hx_half1 le_rfl)
    have hsplit : (∫ t in (1 : ℝ)..x, Real.exp t / t ^ 2) =
        (∫ t in (1 : ℝ)..(x / 2), Real.exp t / t ^ 2) +
        (∫ t in (x / 2)..x, Real.exp t / t ^ 2) :=
      (integral_add_adjacent_intervals hcont1.intervalIntegrable hcont2.intervalIntegrable).symm
    have hpos_int : 0 ≤ ∫ t in (1 : ℝ)..x, Real.exp t / t ^ 2 :=
      integral_nonneg hx1 fun t _ ↦ by positivity
    rw [abs_of_nonneg hpos_int, hsplit]
    have hb1 : (∫ t in (1 : ℝ)..(x / 2), Real.exp t / t ^ 2) ≤
        ∫ t in (1 : ℝ)..(x / 2), Real.exp t := by
      refine integral_mono_on hx_half1 hcont1.intervalIntegrable
        (Real.continuous_exp.intervalIntegrable 1 (x / 2)) fun t ht ↦ ?_
      have ht1 : (1 : ℝ) ≤ t ^ 2 := by nlinarith [ht.1]
      exact div_le_self (Real.exp_nonneg t) ht1
    rw [integral_eq_sub_of_hasDerivAt (fun t _ ↦ Real.hasDerivAt_exp t)
      (Real.continuous_exp.intervalIntegrable 1 (x / 2))] at hb1
    have hb2 : (∫ t in (x / 2)..x, Real.exp t / t ^ 2) ≤
        ∫ t in (x / 2)..x, (4 / x ^ 2) * Real.exp t := by
      refine integral_mono_on hx_half2 hcont2.intervalIntegrable
        ((Real.continuous_exp.const_mul (4 / x ^ 2)).intervalIntegrable (x / 2) x) fun t ht ↦ ?_
      have hx_pos : 0 < x := by linarith
      have ht_sq : x ^ 2 / 4 ≤ t ^ 2 := by nlinarith [ht.1]
      calc
        Real.exp t / t ^ 2 ≤ Real.exp t / (x ^ 2 / 4) :=
          div_le_div_of_nonneg_left (Real.exp_nonneg t) (by positivity) ht_sq
        _ = (4 / x ^ 2) * Real.exp t := by ring
    rw [intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ Real.hasDerivAt_exp t) (Real.continuous_exp.intervalIntegrable (x / 2) x)] at hb2
    have hexp_pos : 0 < Real.exp (x / 2) := Real.exp_pos _
    have hx_sq_pos : 0 < x ^ 2 := by positivity
    have hb2' : (4 / x ^ 2) * (Real.exp x - Real.exp (x / 2)) ≤ 4 * Real.exp x / x ^ 2 := by
      have : (4 / x ^ 2) * Real.exp (x / 2) > 0 := by positivity
      linarith [show (4 / x ^ 2) * Real.exp x = 4 * Real.exp x / x ^ 2 by ring]
    linarith
  have hrem_zero : Tendsto (fun x : ℝ ↦
      (expIntegral 1 - Real.exp 1 + ∫ t in (1 : ℝ)..x, Real.exp t / t ^ 2) / (Real.exp x / x))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    refine squeeze_zero'
      (g := fun x : ℝ ↦
        (|expIntegral 1 - Real.exp 1| - Real.exp 1) * (x * Real.exp (-x)) +
          2 * ((x / 2) * Real.exp (-(x / 2))) + 4 * x⁻¹)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hexp_pos : 0 < Real.exp x := Real.exp_pos x
      rw [abs_div, abs_of_pos (div_pos hexp_pos hx_pos)]
      have htri : |expIntegral 1 - Real.exp 1 + ∫ t in (1 : ℝ)..x, Real.exp t / t ^ 2| ≤
          |expIntegral 1 - Real.exp 1| +
            ((Real.exp (x / 2) - Real.exp 1) + 4 * Real.exp x / x ^ 2) := by
        linarith [abs_add_le (expIntegral 1 - Real.exp 1) (∫ t in (1 : ℝ)..x, Real.exp t / t ^ 2),
          hrem_bound x hx]
      refine (div_le_div_of_nonneg_right htri (div_pos hexp_pos hx_pos).le).trans_eq ?_
      have hhalf : Real.exp (x / 2) / Real.exp x = Real.exp (-(x / 2)) := by
        rw [← Real.exp_sub]; ring_nf
      calc
        (|expIntegral 1 - Real.exp 1| + (Real.exp (x / 2) - Real.exp 1 + 4 * Real.exp x / x ^ 2)) /
            (Real.exp x / x)
          = (|expIntegral 1 - Real.exp 1| - Real.exp 1) * (x * Real.exp (-x)) +
              x * (Real.exp (x / 2) / Real.exp x) + 4 * x⁻¹ := by
            rw [Real.exp_neg]
            field_simp [hx_pos.ne', hexp_pos.ne']
            ring
        _ = (|expIntegral 1 - Real.exp 1| - Real.exp 1) * (x * Real.exp (-x)) +
              2 * ((x / 2) * Real.exp (-(x / 2))) + 4 * x⁻¹ := by
            rw [hhalf]; ring
    · have h1 : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).congr fun x ↦ by simp
      have h2 : Tendsto (fun x : ℝ ↦ (x / 2) * Real.exp (-(x / 2))) atTop (𝓝 0) :=
        h1.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
      have h3 : Tendsto (fun x : ℝ ↦ (4 : ℝ) * x⁻¹) atTop (𝓝 (4 * 0)) :=
        tendsto_const_nhds.mul tendsto_inv_atTop_zero
      simpa using ((h1.const_mul (|expIntegral 1 - Real.exp 1| - Real.exp 1)).add
        (h2.const_mul 2)).add h3
  have htot := hrem_zero.const_add 1
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx_pos : 0 < x := by linarith
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hden : Real.exp x / x ≠ 0 := (div_pos hexp_pos hx_pos).ne'
  have hdiff := hibp x (by linarith)
  calc
    1 + (expIntegral 1 - Real.exp 1 + ∫ t in (1 : ℝ)..x, Real.exp t / t ^ 2) / (Real.exp x / x)
      = (Real.exp x / x + (expIntegral 1 - Real.exp 1 + ∫ t in (1 : ℝ)..x, Real.exp t / t ^ 2)) /
          (Real.exp x / x) := by field_simp [hden]
    _ = expIntegral x / (Real.exp x / x) := by congr 1; linarith

/-! ### Gaussian and Dawson boundary-layer integrals (Examples 2 and 3) -/

/-- Complementary Gaussian integral `∫₀^ξ exp(-3u²/2) du` from Section 3.4. -/
def aoComplementary (ξ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..ξ, Real.exp (-(3 * u ^ 2 / 2))

/-- Particular iterated Gaussian integral `3 ∫₀^ξ exp(-3t²/2) (∫₀^t exp(3u²/2) du) dt`
from Section 3.4. -/
def aoParticular (ξ : ℝ) : ℝ :=
  3 * ∫ t in (0 : ℝ)..ξ, Real.exp (-(3 * t ^ 2 / 2)) * ∫ u in (0 : ℝ)..t, Real.exp (3 * u ^ 2 / 2)

@[simp]
theorem aoComplementary_zero : aoComplementary 0 = 0 := by
  simp [aoComplementary]

@[simp]
theorem aoParticular_zero : aoParticular 0 = 0 := by
  simp [aoParticular]

theorem hasDerivAt_aoComplementary (ξ : ℝ) :
    HasDerivAt aoComplementary (Real.exp (-(3 * ξ ^ 2 / 2))) ξ := by
  have hcont : Continuous (fun u : ℝ ↦ Real.exp (-(3 * u ^ 2 / 2))) := by fun_prop
  exact integral_hasDerivAt_right (hcont.intervalIntegrable 0 ξ)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 ξ)) hcont.continuousAt

theorem hasDerivAt_aoParticular (ξ : ℝ) :
    HasDerivAt aoParticular
      (3 * Real.exp (-(3 * ξ ^ 2 / 2)) * ∫ u in (0 : ℝ)..ξ, Real.exp (3 * u ^ 2 / 2)) ξ := by
  have hinner_cont : Continuous (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, Real.exp (3 * u ^ 2 / 2)) :=
    continuous_primitive (fun a b ↦ (by fun_prop : Continuous fun u : ℝ ↦
      Real.exp (3 * u ^ 2 / 2)).intervalIntegrable a b) 0
  have hcont : Continuous (fun t : ℝ ↦
      Real.exp (-(3 * t ^ 2 / 2)) * ∫ u in (0 : ℝ)..t, Real.exp (3 * u ^ 2 / 2)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(3 * t ^ 2 / 2))).mul hinner_cont
  have hd := (integral_hasDerivAt_right (hcont.intervalIntegrable 0 ξ)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 ξ)) hcont.continuousAt).const_mul 3
  have hval : 3 * (Real.exp (-(3 * ξ ^ 2 / 2)) * ∫ u in (0 : ℝ)..ξ, Real.exp (3 * u ^ 2 / 2)) =
      3 * Real.exp (-(3 * ξ ^ 2 / 2)) * ∫ u in (0 : ℝ)..ξ, Real.exp (3 * u ^ 2 / 2) := by ring
  rwa [hval] at hd

/-- General solution `H(ξ) = α₁ + α₂ aoComplementary ξ + aoParticular ξ` solves the anharmonic
oscillator boundary-layer ODE `3ξ H'(ξ) + H''(ξ) - 3 = 0` everywhere on `ℝ`. -/
theorem aoBoundaryLayer_ode (α₁ α₂ ξ : ℝ) :
    let H : ℝ → ℝ := fun x ↦ α₁ + α₂ * aoComplementary x + aoParticular x
    3 * ξ * deriv H ξ + deriv (deriv H) ξ - 3 = 0 := by
  intro H
  have hH' : ∀ x : ℝ, HasDerivAt H
      (α₂ * Real.exp (-(3 * x ^ 2 / 2)) +
        3 * Real.exp (-(3 * x ^ 2 / 2)) * ∫ u in (0 : ℝ)..x, Real.exp (3 * u ^ 2 / 2)) x := by
    intro x
    exact (((hasDerivAt_const x α₁).add ((hasDerivAt_aoComplementary x).const_mul α₂)).add
      (hasDerivAt_aoParticular x)).congr_deriv (by ring)
  have hderiv_eq : deriv H = fun x : ℝ ↦
      α₂ * Real.exp (-(3 * x ^ 2 / 2)) +
        3 * Real.exp (-(3 * x ^ 2 / 2)) * ∫ u in (0 : ℝ)..x, Real.exp (3 * u ^ 2 / 2) := by
    ext x; exact (hH' x).deriv
  have hexp_deriv : HasDerivAt (fun x : ℝ ↦ Real.exp (-(3 * x ^ 2 / 2)))
      (-3 * ξ * Real.exp (-(3 * ξ ^ 2 / 2))) ξ := by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ξ) ξ := by
      have h0 := hasDerivAt_pow 2 ξ
      norm_num at h0
      exact h0
    have hp : HasDerivAt (fun x : ℝ ↦ -(3 * x ^ 2 / 2)) (-3 * ξ) ξ :=
      ((hpow.const_mul 3).div_const 2).neg.congr_deriv (by ring)
    have hcomp := (Real.hasDerivAt_exp (-(3 * ξ ^ 2 / 2))).comp ξ hp
    rwa [mul_comm] at hcomp
  have hinner_cont : Continuous (fun u : ℝ ↦ Real.exp (3 * u ^ 2 / 2)) := by fun_prop
  have hinner_deriv : HasDerivAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, Real.exp (3 * u ^ 2 / 2))
      (Real.exp (3 * ξ ^ 2 / 2)) ξ :=
    integral_hasDerivAt_right (hinner_cont.intervalIntegrable 0 ξ)
      (hinner_cont.stronglyMeasurableAtFilter volume (𝓝 ξ)) hinner_cont.continuousAt
  set I := ∫ u in (0 : ℝ)..ξ, Real.exp (3 * u ^ 2 / 2)
  have hH'' : HasDerivAt (deriv H)
      (α₂ * (-3 * ξ * Real.exp (-(3 * ξ ^ 2 / 2))) +
        3 * (-3 * ξ * Real.exp (-(3 * ξ ^ 2 / 2))) * I +
        3 * Real.exp (-(3 * ξ ^ 2 / 2)) * Real.exp (3 * ξ ^ 2 / 2)) ξ := by
    rw [hderiv_eq]
    have hprod := (hexp_deriv.const_mul 3).mul hinner_deriv
    have hsum := (hexp_deriv.const_mul α₂).add hprod
    refine hsum.congr_deriv ?_
    dsimp only [I]
    ring
  rw [hH''.deriv, (hH' ξ).deriv]
  have hexp_cancel : Real.exp (-(3 * ξ ^ 2 / 2)) * Real.exp (3 * ξ ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc
    3 * ξ * (α₂ * Real.exp (-(3 * ξ ^ 2 / 2)) +
        3 * Real.exp (-(3 * ξ ^ 2 / 2)) * I) +
      (α₂ * (-3 * ξ * Real.exp (-(3 * ξ ^ 2 / 2))) +
        3 * (-3 * ξ * Real.exp (-(3 * ξ ^ 2 / 2))) * I +
        3 * Real.exp (-(3 * ξ ^ 2 / 2)) * Real.exp (3 * ξ ^ 2 / 2)) - 3
      = 3 * (Real.exp (-(3 * ξ ^ 2 / 2)) * Real.exp (3 * ξ ^ 2 / 2)) - 3 := by ring
    _ = 0 := by rw [hexp_cancel]; ring

/-- Complementary Dawson-type integral `∫₀^ξ exp(t²) dt` from Section 4.4. -/
def rwComplementary (ξ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..ξ, Real.exp (t ^ 2)

/-- Particular iterated Dawson-type integral `∫₀^ξ exp(t²) (∫₀^t exp(-p²) dp) dt` from
Section 4.4. -/
def rwParticular (ξ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..ξ, Real.exp (t ^ 2) * ∫ p in (0 : ℝ)..t, Real.exp (-(p ^ 2))

theorem hasDerivAt_rwComplementary (ξ : ℝ) :
    HasDerivAt rwComplementary (Real.exp (ξ ^ 2)) ξ := by
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (t ^ 2)) := by fun_prop
  exact integral_hasDerivAt_right (hcont.intervalIntegrable 0 ξ)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 ξ)) hcont.continuousAt

theorem hasDerivAt_rwParticular (ξ : ℝ) :
    HasDerivAt rwParticular (Real.exp (ξ ^ 2) * ∫ p in (0 : ℝ)..ξ, Real.exp (-(p ^ 2))) ξ := by
  have hinner_cont : Continuous (fun t : ℝ ↦ ∫ p in (0 : ℝ)..t, Real.exp (-(p ^ 2))) :=
    continuous_primitive (fun a b ↦ (by fun_prop : Continuous fun p : ℝ ↦
      Real.exp (-(p ^ 2))).intervalIntegrable a b) 0
  have hcont : Continuous (fun t : ℝ ↦
      Real.exp (t ^ 2) * ∫ p in (0 : ℝ)..t, Real.exp (-(p ^ 2))) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (t ^ 2)).mul hinner_cont
  exact integral_hasDerivAt_right (hcont.intervalIntegrable 0 ξ)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 ξ)) hcont.continuousAt

/-- General solution `H(ξ) = α₁ + α₂ rwComplementary ξ + rwParticular ξ` solves the simplified
Rossby-wave boundary-layer ODE `H''(ξ) - 2ξ H'(ξ) = 1` everywhere on `ℝ`. -/
theorem rwBoundaryLayer_ode (α₁ α₂ ξ : ℝ) :
    let H : ℝ → ℝ := fun x ↦ α₁ + α₂ * rwComplementary x + rwParticular x
    deriv (deriv H) ξ - 2 * ξ * deriv H ξ = 1 := by
  intro H
  have hH' : ∀ x : ℝ, HasDerivAt H
      (α₂ * Real.exp (x ^ 2) +
        Real.exp (x ^ 2) * ∫ p in (0 : ℝ)..x, Real.exp (-(p ^ 2))) x := by
    intro x
    exact (((hasDerivAt_const x α₁).add ((hasDerivAt_rwComplementary x).const_mul α₂)).add
      (hasDerivAt_rwParticular x)).congr_deriv (by ring)
  have hderiv_eq : deriv H = fun x : ℝ ↦
      α₂ * Real.exp (x ^ 2) +
        Real.exp (x ^ 2) * ∫ p in (0 : ℝ)..x, Real.exp (-(p ^ 2)) := by
    ext x; exact (hH' x).deriv
  have hexp_deriv : HasDerivAt (fun x : ℝ ↦ Real.exp (x ^ 2)) (2 * ξ * Real.exp (ξ ^ 2)) ξ := by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ξ) ξ := by
      have h0 := hasDerivAt_pow 2 ξ
      norm_num at h0
      exact h0
    have hcomp := (Real.hasDerivAt_exp (ξ ^ 2)).comp ξ hpow
    rwa [mul_comm] at hcomp
  have hinner_cont : Continuous (fun p : ℝ ↦ Real.exp (-(p ^ 2))) := by fun_prop
  have hinner_deriv : HasDerivAt (fun x : ℝ ↦ ∫ p in (0 : ℝ)..x, Real.exp (-(p ^ 2)))
      (Real.exp (-(ξ ^ 2))) ξ :=
    integral_hasDerivAt_right (hinner_cont.intervalIntegrable 0 ξ)
      (hinner_cont.stronglyMeasurableAtFilter volume (𝓝 ξ)) hinner_cont.continuousAt
  set I := ∫ p in (0 : ℝ)..ξ, Real.exp (-(p ^ 2))
  have hH'' : HasDerivAt (deriv H)
      (α₂ * (2 * ξ * Real.exp (ξ ^ 2)) +
        2 * ξ * Real.exp (ξ ^ 2) * I +
        Real.exp (ξ ^ 2) * Real.exp (-(ξ ^ 2))) ξ := by
    rw [hderiv_eq]
    have hsum := (hexp_deriv.const_mul α₂).add (hexp_deriv.mul hinner_deriv)
    refine hsum.congr_deriv ?_
    dsimp only [I]
    ring
  rw [hH''.deriv, (hH' ξ).deriv]
  have hexp_cancel : Real.exp (ξ ^ 2) * Real.exp (-(ξ ^ 2)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc
    α₂ * (2 * ξ * Real.exp (ξ ^ 2)) +
        2 * ξ * Real.exp (ξ ^ 2) * I + Real.exp (ξ ^ 2) * Real.exp (-(ξ ^ 2)) -
      2 * ξ * (α₂ * Real.exp (ξ ^ 2) + Real.exp (ξ ^ 2) * I)
      = Real.exp (ξ ^ 2) * Real.exp (-(ξ ^ 2)) := by ring
    _ = 1 := hexp_cancel

/-! ### Real-axis Stokes asymptotics for Rossby-wave boundary-layer integrals (Section 4.4) -/

/-- Odd symmetry `rwComplementary (-ξ) = -rwComplementary ξ`. -/
theorem rwComplementary_neg (ξ : ℝ) : rwComplementary (-ξ) = -rwComplementary ξ := by
  unfold rwComplementary
  have hcomp := intervalIntegral.integral_comp_neg (fun t : ℝ ↦ Real.exp (t ^ 2)) (a := 0) (b := ξ)
  simp only [neg_zero, neg_sq] at hcomp
  rw [intervalIntegral.integral_symm, ← hcomp]

/-- Even symmetry `rwParticular (-ξ) = rwParticular ξ`. -/
theorem rwParticular_neg (ξ : ℝ) : rwParticular (-ξ) = rwParticular ξ := by
  unfold rwParticular
  have hinner : ∀ t : ℝ, (∫ p in (0 : ℝ)..(-t), Real.exp (-(p ^ 2))) =
      -(∫ p in (0 : ℝ)..t, Real.exp (-(p ^ 2))) := by
    intro t
    have hc := intervalIntegral.integral_comp_neg
      (fun p : ℝ ↦ Real.exp (-(p ^ 2))) (a := 0) (b := t)
    simp only [neg_zero, neg_sq] at hc
    rw [intervalIntegral.integral_symm, ← hc]
  have houter := intervalIntegral.integral_comp_neg
    (fun t : ℝ ↦ Real.exp (t ^ 2) * ∫ p in (0 : ℝ)..t, Real.exp (-(p ^ 2))) (a := 0) (b := ξ)
  simp only [neg_zero, neg_sq, hinner, mul_neg] at houter
  rw [intervalIntegral.integral_neg] at houter
  rw [intervalIntegral.integral_symm (-ξ) 0]
  linarith

/-- Large-`ξ` asymptotic `rwComplementary ξ / (e^{ξ²} / ξ) → 1 / 2` as `ξ → +∞` (line 1050). -/
theorem tendsto_rwComplementary_div_atTop :
    Tendsto (fun ξ : ℝ ↦ rwComplementary ξ / (Real.exp (ξ ^ 2) / ξ)) atTop (𝓝 (1 / 2)) := by
  have hibp : ∀ x : ℝ, 1 ≤ x →
      rwComplementary x - rwComplementary 1 =
        Real.exp (x ^ 2) / (2 * x) - Real.exp 1 / 2 +
          ∫ t in (1 : ℝ)..x, Real.exp (t ^ 2) / (2 * t ^ 2) := by
    intro x hx
    have hantideriv : ∀ t ∈ uIcc (1 : ℝ) x,
        HasDerivAt (fun s : ℝ ↦ rwComplementary s - Real.exp (s ^ 2) / (2 * s))
          (Real.exp (t ^ 2) / (2 * t ^ 2)) t := by
      intro t ht
      rw [uIcc_of_le hx] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h2t0 : 2 * t ≠ 0 := by positivity
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s ^ 2)) (Real.exp (t ^ 2) * (2 * t)) t :=
        hpow.exp
      have hdiv := hexp.div ((hasDerivAt_id t).const_mul 2) h2t0
      refine ((hasDerivAt_rwComplementary t).sub hdiv).congr_deriv ?_
      simp only [id_eq]
      field_simp [ht0]
      ring
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (t ^ 2) / (2 * t ^ 2)) (uIcc (1 : ℝ) x) := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
      rw [uIcc_of_le hx] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      positivity
    have hftc := integral_eq_sub_of_hasDerivAt hantideriv hcont.intervalIntegrable
    norm_num at hftc
    linarith
  have hrem_bound : ∀ x : ℝ, 2 ≤ x →
      |∫ t in (1 : ℝ)..x, Real.exp (t ^ 2) / (2 * t ^ 2)| ≤
        x * Real.exp ((x / 2) ^ 2) + 2 * Real.exp (x ^ 2) / x ^ 3 := by
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hxh1 : (1 : ℝ) ≤ x / 2 := by linarith
    have hxh2 : x / 2 ≤ x := by linarith
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (t ^ 2) / (2 * t ^ 2)) (Icc (1 : ℝ) x) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ by
        have ht0 : 0 < t := by linarith [ht.1]
        positivity
    have hcont1 : ContinuousOn (fun t : ℝ ↦ Real.exp (t ^ 2) / (2 * t ^ 2))
        (uIcc (1 : ℝ) (x / 2)) := by
      rw [uIcc_of_le hxh1]; exact hcont.mono (Icc_subset_Icc le_rfl hxh2)
    have hcont2 : ContinuousOn (fun t : ℝ ↦ Real.exp (t ^ 2) / (2 * t ^ 2))
        (uIcc (x / 2) x) := by
      rw [uIcc_of_le hxh2]; exact hcont.mono (Icc_subset_Icc hxh1 le_rfl)
    have hsplit : (∫ t in (1 : ℝ)..x, Real.exp (t ^ 2) / (2 * t ^ 2)) =
        (∫ t in (1 : ℝ)..(x / 2), Real.exp (t ^ 2) / (2 * t ^ 2)) +
          (∫ t in (x / 2)..x, Real.exp (t ^ 2) / (2 * t ^ 2)) :=
      (integral_add_adjacent_intervals hcont1.intervalIntegrable hcont2.intervalIntegrable).symm
    have hpos_int : 0 ≤ ∫ t in (1 : ℝ)..x, Real.exp (t ^ 2) / (2 * t ^ 2) :=
      integral_nonneg hx1 fun t _ ↦ by positivity
    rw [abs_of_nonneg hpos_int, hsplit]
    have hb1 : (∫ t in (1 : ℝ)..(x / 2), Real.exp (t ^ 2) / (2 * t ^ 2)) ≤
        ∫ t in (1 : ℝ)..(x / 2), Real.exp ((x / 2) ^ 2) := by
      refine integral_mono_on hxh1 hcont1.intervalIntegrable
        (continuous_const.intervalIntegrable 1 (x / 2)) fun t ht ↦ ?_
      have ht_sq : t ^ 2 ≤ (x / 2) ^ 2 := by nlinarith [ht.1, ht.2]
      have hden : (1 : ℝ) ≤ 2 * t ^ 2 := by nlinarith [ht.1]
      exact (div_le_self (Real.exp_nonneg _) hden).trans (Real.exp_le_exp.mpr ht_sq)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hb1
    have hb1' : (x / 2 - 1) * Real.exp ((x / 2) ^ 2) ≤ x * Real.exp ((x / 2) ^ 2) := by
      nlinarith [Real.exp_pos ((x / 2) ^ 2)]
    have hb2 : (∫ t in (x / 2)..x, Real.exp (t ^ 2) / (2 * t ^ 2)) ≤
        ∫ t in (x / 2)..x, (2 / x ^ 3) * (2 * t * Real.exp (t ^ 2)) := by
      refine integral_mono_on hxh2 hcont2.intervalIntegrable
        ((by fun_prop : Continuous fun t : ℝ ↦
          (2 / x ^ 3) * (2 * t * Real.exp (t ^ 2))).intervalIntegrable (x / 2) x) fun t ht ↦ ?_
      have hx_pos : 0 < x := by linarith
      have ht_pos : 0 < t := by linarith [ht.1]
      have hcube : x ^ 3 ≤ 8 * t ^ 3 := by
        have h2t : x ≤ 2 * t := by linarith [ht.1]
        have hc := pow_le_pow_left₀ hx_pos.le h2t 3
        linarith [show (2 * t) ^ 3 = 8 * t ^ 3 by ring]
      rw [show (2 / x ^ 3) * (2 * t * Real.exp (t ^ 2)) =
          (4 * t / x ^ 3) * Real.exp (t ^ 2) by ring]
      rw [div_eq_mul_inv, mul_comm (Real.exp (t ^ 2))]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      rw [le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    have hprim : ∀ t ∈ uIcc (x / 2) x,
        HasDerivAt (fun s : ℝ ↦ Real.exp (s ^ 2)) (2 * t * Real.exp (t ^ 2)) t := by
      intro t _
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact hp.exp.congr_deriv (by ring)
    rw [intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt hprim
      ((by fun_prop : Continuous fun t : ℝ ↦ 2 * t * Real.exp (t ^ 2)).intervalIntegrable
        (x / 2) x)] at hb2
    have hb2' : (2 / x ^ 3) * (Real.exp (x ^ 2) - Real.exp ((x / 2) ^ 2)) ≤
        2 * Real.exp (x ^ 2) / x ^ 3 := by
      have hx3 : 0 < 2 / x ^ 3 := by positivity
      have hexp_pos : 0 < Real.exp ((x / 2) ^ 2) := Real.exp_pos _
      linarith [mul_pos hx3 hexp_pos,
        show (2 / x ^ 3) * Real.exp (x ^ 2) = 2 * Real.exp (x ^ 2) / x ^ 3 by ring]
    linarith
  have hrem_zero : Tendsto (fun x : ℝ ↦
      (rwComplementary 1 - Real.exp 1 / 2 +
        ∫ t in (1 : ℝ)..x, Real.exp (t ^ 2) / (2 * t ^ 2)) / (Real.exp (x ^ 2) / x))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    refine squeeze_zero'
      (g := fun x : ℝ ↦
        |rwComplementary 1 - Real.exp 1 / 2| * (x * Real.exp (-x)) +
          x ^ 2 * Real.exp (-x) + 2 * (x ^ 2)⁻¹)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hexp_pos : 0 < Real.exp (x ^ 2) := Real.exp_pos _
      rw [abs_div, abs_of_pos (div_pos hexp_pos hx_pos)]
      have htri : |rwComplementary 1 - Real.exp 1 / 2 +
          ∫ t in (1 : ℝ)..x, Real.exp (t ^ 2) / (2 * t ^ 2)| ≤
          |rwComplementary 1 - Real.exp 1 / 2| +
            (x * Real.exp ((x / 2) ^ 2) + 2 * Real.exp (x ^ 2) / x ^ 3) := by
        linarith [abs_add_le (rwComplementary 1 - Real.exp 1 / 2)
          (∫ t in (1 : ℝ)..x, Real.exp (t ^ 2) / (2 * t ^ 2)), hrem_bound x hx]
      refine (div_le_div_of_nonneg_right htri (div_pos hexp_pos hx_pos).le).trans ?_
      have he1 : Real.exp (-x ^ 2) ≤ Real.exp (-x) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have he2 : Real.exp ((x / 2) ^ 2) / Real.exp (x ^ 2) ≤ Real.exp (-x) := by
        rw [← Real.exp_sub]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hsplit_alg :
          (|rwComplementary 1 - Real.exp 1 / 2| +
              (x * Real.exp ((x / 2) ^ 2) + 2 * Real.exp (x ^ 2) / x ^ 3)) /
            (Real.exp (x ^ 2) / x) =
          |rwComplementary 1 - Real.exp 1 / 2| * (x * Real.exp (-x ^ 2)) +
            x ^ 2 * (Real.exp ((x / 2) ^ 2) / Real.exp (x ^ 2)) + 2 * (x ^ 2)⁻¹ := by
        rw [Real.exp_neg]
        field_simp [hx_pos.ne', hexp_pos.ne']
        ring
      rw [hsplit_alg]
      gcongr
    · have h1 : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
        simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
      have h3 : Tendsto (fun x : ℝ ↦ 2 * (x ^ 2)⁻¹) atTop (𝓝 (2 * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
      simpa using ((h1.const_mul |rwComplementary 1 - Real.exp 1 / 2|).add h2).add h3
  have htot := hrem_zero.const_add (1 / 2 : ℝ)
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx_pos : 0 < x := by linarith
  have hexp_pos : 0 < Real.exp (x ^ 2) := Real.exp_pos _
  have hden : Real.exp (x ^ 2) / x ≠ 0 := (div_pos hexp_pos hx_pos).ne'
  have hdiff := hibp x (by linarith)
  calc
    (1 / 2 : ℝ) + (rwComplementary 1 - Real.exp 1 / 2 +
        ∫ t in (1 : ℝ)..x, Real.exp (t ^ 2) / (2 * t ^ 2)) / (Real.exp (x ^ 2) / x)
      = (Real.exp (x ^ 2) / (2 * x) + (rwComplementary 1 - Real.exp 1 / 2 +
          ∫ t in (1 : ℝ)..x, Real.exp (t ^ 2) / (2 * t ^ 2))) / (Real.exp (x ^ 2) / x) := by
        field_simp [hden]
    _ = rwComplementary x / (Real.exp (x ^ 2) / x) := by congr 1; linarith

/-- Negative-axis Stokes asymptotic `rwComplementary ξ / (e^{ξ²} / ξ) → 1 / 2` as `ξ → -∞`
(line 1047). -/
theorem tendsto_rwComplementary_div_atBot :
    Tendsto (fun ξ : ℝ ↦ rwComplementary ξ / (Real.exp (ξ ^ 2) / ξ)) atBot (𝓝 (1 / 2)) := by
  have h := tendsto_rwComplementary_div_atTop.comp tendsto_neg_atBot_atTop
  refine h.congr fun ξ ↦ ?_
  simp only [Function.comp_apply, rwComplementary_neg, neg_sq]
  ring

private lemma integral_zero_to_exp_neg_sq (t : ℝ) :
    ∫ p in (0 : ℝ)..t, Real.exp (-(p ^ 2)) =
      (Real.sqrt Real.pi / 2) * (1 - TauCeti.Real.erfc t) := by
  have hderiv : ∀ p ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun s : ℝ ↦ (Real.sqrt Real.pi / 2) * (1 - TauCeti.Real.erfc s))
        (Real.exp (-(p ^ 2))) p := by
    intro p _
    have hd := ((TauCeti.Real.hasDerivAt_erfc p).const_sub 1).const_mul (Real.sqrt Real.pi / 2)
    refine hd.congr_deriv ?_
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hpi]
  have hftc := integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun p : ℝ ↦ Real.exp (-(p ^ 2))).intervalIntegrable 0 t)
  rw [hftc]
  simp [TauCeti.Real.erfc_zero]

/-- Positive-axis Stokes asymptotic `rwParticular ξ / (e^{ξ²} / ξ) → √π / 4` as `ξ → +∞`
(line 1050). -/
theorem tendsto_rwParticular_div_atTop :
    Tendsto (fun ξ : ℝ ↦ rwParticular ξ / (Real.exp (ξ ^ 2) / ξ))
      atTop (𝓝 (Real.sqrt Real.pi / 4)) := by
  set g : ℝ → ℝ := fun t ↦ (Real.sqrt Real.pi / 2) * Real.exp (t ^ 2) * TauCeti.Real.erfc t
  have hg_cont : Continuous g := by
    dsimp only [g]
    exact (continuous_const.mul (by fun_prop)).mul TauCeti.Real.continuous_erfc
  have hdecomp : ∀ ξ : ℝ,
      rwParticular ξ = (Real.sqrt Real.pi / 2) * rwComplementary ξ - ∫ t in (0 : ℝ)..ξ, g t := by
    intro ξ
    have hfun : (fun t : ℝ ↦ Real.exp (t ^ 2) * ∫ p in (0 : ℝ)..t, Real.exp (-(p ^ 2))) =
        fun t : ℝ ↦ (Real.sqrt Real.pi / 2) * Real.exp (t ^ 2) - g t := by
      ext t
      rw [integral_zero_to_exp_neg_sq t]
      dsimp only [g]
      ring
    unfold rwParticular rwComplementary
    rw [hfun, intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable 0 ξ) (hg_cont.intervalIntegrable 0 ξ),
      intervalIntegral.integral_const_mul]
  have hg_bound : ∀ t : ℝ, 1 ≤ t → 0 ≤ g t ∧ g t ≤ (2 * t)⁻¹ := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have herfc_nonneg : 0 ≤ TauCeti.Real.erfc t := (TauCeti.Real.erfc_pos t).le
    have herfc_lt := real_erfc_lt_asymp ht_pos
    refine ⟨by dsimp only [g]; positivity, ?_⟩
    calc
      g t ≤ (Real.sqrt Real.pi / 2) * Real.exp (t ^ 2) *
          (Real.exp (-t ^ 2) / (Real.sqrt Real.pi * t)) :=
        mul_le_mul_of_nonneg_left herfc_lt.le (by positivity)
      _ = (2 * t)⁻¹ := by
        have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have hexp : Real.exp (t ^ 2) * Real.exp (-t ^ 2) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        calc
          (Real.sqrt Real.pi / 2) * Real.exp (t ^ 2) *
              (Real.exp (-t ^ 2) / (Real.sqrt Real.pi * t))
            = (Real.exp (t ^ 2) * Real.exp (-t ^ 2)) * Real.sqrt Real.pi /
                (2 * Real.sqrt Real.pi * t) := by ring
          _ = (2 * t)⁻¹ := by rw [hexp]; field_simp [hpi, ht_pos.ne']
  have htail_zero : Tendsto (fun ξ : ℝ ↦ (∫ t in (0 : ℝ)..ξ, g t) / (Real.exp (ξ ^ 2) / ξ))
      atTop (𝓝 0) := by
    set C₀ := |∫ t in (0 : ℝ)..1, g t|
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    refine squeeze_zero'
      (g := fun ξ : ℝ ↦ C₀ * (ξ * Real.exp (-ξ)) + (1 / 2) * (ξ ^ 2 * Real.exp (-ξ)))
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with ξ hξ
      have hξ_pos : 0 < ξ := by linarith
      have hexp_pos : 0 < Real.exp (ξ ^ 2) := Real.exp_pos _
      rw [abs_div, abs_of_pos (div_pos hexp_pos hξ_pos)]
      have hsplit : (∫ t in (0 : ℝ)..ξ, g t) =
          (∫ t in (0 : ℝ)..1, g t) + (∫ t in (1 : ℝ)..ξ, g t) :=
        (integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable (0 : ℝ) 1) (hg_cont.intervalIntegrable (1 : ℝ) ξ)).symm
      have hint_1ξ_nonneg : 0 ≤ ∫ t in (1 : ℝ)..ξ, g t :=
        integral_nonneg hξ fun t ht ↦ (hg_bound t ht.1).1
      have hint_1ξ_le : (∫ t in (1 : ℝ)..ξ, g t) ≤ (1 / 2) * ξ := by
        have hle_const : (∫ t in (1 : ℝ)..ξ, g t) ≤ ∫ t in (1 : ℝ)..ξ, (1 / 2 : ℝ) := by
          refine integral_mono_on hξ (hg_cont.intervalIntegrable (1 : ℝ) ξ)
            (continuous_const.intervalIntegrable (1 : ℝ) ξ) fun t ht ↦ ?_
          have ht1 : (2 : ℝ) ≤ 2 * t := by linarith [ht.1]
          exact (hg_bound t ht.1).2.trans (by
            rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith)
        simp only [intervalIntegral.integral_const, smul_eq_mul] at hle_const
        linarith
      have htri : |∫ t in (0 : ℝ)..ξ, g t| ≤ C₀ + (1 / 2) * ξ := by
        rw [hsplit]
        linarith [abs_add_le (∫ t in (0 : ℝ)..1, g t) (∫ t in (1 : ℝ)..ξ, g t),
          abs_of_nonneg hint_1ξ_nonneg, hint_1ξ_le]
      refine (div_le_div_of_nonneg_right htri (div_pos hexp_pos hξ_pos).le).trans ?_
      have he1 : Real.exp (-ξ ^ 2) ≤ Real.exp (-ξ) := Real.exp_le_exp.mpr (by nlinarith)
      have halg : (C₀ + (1 / 2) * ξ) / (Real.exp (ξ ^ 2) / ξ) =
          C₀ * (ξ * Real.exp (-ξ ^ 2)) + (1 / 2) * (ξ ^ 2 * Real.exp (-ξ ^ 2)) := by
        rw [Real.exp_neg]
        field_simp [hξ_pos.ne', hexp_pos.ne']
      rw [halg]
      have hC₀_nonneg : 0 ≤ C₀ := abs_nonneg _
      gcongr
    · have h1 : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
        simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
      have hsum := (h1.const_mul C₀).add (h2.const_mul (1 / 2))
      simpa [one_div] using hsum
  have hmain := (tendsto_rwComplementary_div_atTop.const_mul (Real.sqrt Real.pi / 2)).sub htail_zero
  have hlim : (Real.sqrt Real.pi / 2) * (1 / 2) - 0 = Real.sqrt Real.pi / 4 := by ring
  rw [hlim] at hmain
  refine hmain.congr fun ξ ↦ ?_
  rw [hdecomp ξ]
  ring

/-- Negative-axis Stokes asymptotic `rwParticular ξ / (e^{ξ²} / ξ) → -√π / 4` as `ξ → -∞`
(line 1047). -/
theorem tendsto_rwParticular_div_atBot :
    Tendsto (fun ξ : ℝ ↦ rwParticular ξ / (Real.exp (ξ ^ 2) / ξ))
      atBot (𝓝 (-(Real.sqrt Real.pi / 4))) := by
  have h := (tendsto_rwParticular_div_atTop.comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun ξ ↦ ?_
  simp only [Function.comp_apply, rwParticular_neg, neg_sq]
  ring

/-- Matched positive-axis algebraic tail: when `α₂ = -√π / 2` cancels the `e^{ξ²} / ξ` growth as
`ξ → +∞`, the derivative of `H(ξ) = α₁ - (√π / 2) rwComplementary ξ + rwParticular ξ` satisfies
`H'(ξ) / (-1 / (2ξ)) → 1` as `ξ → +∞` (corresponding to the `-1/2 log ξ` logarithmic tail in
line 1050). -/
theorem tendsto_deriv_rwBoundaryLayer_matched_mul_atTop (α₁ : ℝ) :
    Tendsto
      (fun ξ : ℝ ↦
        deriv (fun x ↦ α₁ - (Real.sqrt Real.pi / 2) * rwComplementary x + rwParticular x) ξ /
          (-(1 / (2 * ξ))))
      atTop (𝓝 1) := by
  set H : ℝ → ℝ := fun x ↦ α₁ - (Real.sqrt Real.pi / 2) * rwComplementary x + rwParticular x
  have hderiv : ∀ ξ : ℝ, deriv H ξ =
      -(Real.sqrt Real.pi / 2) * Real.exp (ξ ^ 2) * TauCeti.Real.erfc ξ := by
    intro ξ
    have hd : HasDerivAt H
        (-(Real.sqrt Real.pi / 2) * Real.exp (ξ ^ 2) +
          Real.exp (ξ ^ 2) * ∫ p in (0 : ℝ)..ξ, Real.exp (-(p ^ 2))) ξ := by
      dsimp only [H]
      have h1 := (hasDerivAt_rwComplementary ξ).const_mul (Real.sqrt Real.pi / 2)
      exact (((hasDerivAt_const ξ α₁).sub h1).add (hasDerivAt_rwParticular ξ)).congr_deriv (by ring)
    rw [hd.deriv, integral_zero_to_exp_neg_sq ξ]
    ring
  have hlow : Tendsto (fun ξ : ℝ ↦ 1 - (2 * ξ ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
    rw [hderiv ξ]
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hgt := real_asymp_sub_lt_erfc hξ
    have hmul := mul_lt_mul_of_pos_left hgt
      (by positivity : 0 < Real.sqrt Real.pi * ξ * Real.exp (ξ ^ 2))
    have hexp : Real.exp (ξ ^ 2) * Real.exp (-ξ ^ 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hlhs : Real.sqrt Real.pi * ξ * Real.exp (ξ ^ 2) *
        (Real.exp (-ξ ^ 2) / (Real.sqrt Real.pi * ξ) * (1 - (2 * ξ ^ 2)⁻¹)) =
        1 - (2 * ξ ^ 2)⁻¹ := by
      calc
        Real.sqrt Real.pi * ξ * Real.exp (ξ ^ 2) *
            (Real.exp (-ξ ^ 2) / (Real.sqrt Real.pi * ξ) * (1 - (2 * ξ ^ 2)⁻¹))
          = (Real.exp (ξ ^ 2) * Real.exp (-ξ ^ 2)) * (Real.sqrt Real.pi * ξ) /
              (Real.sqrt Real.pi * ξ) * (1 - (2 * ξ ^ 2)⁻¹) := by ring
        _ = 1 - (2 * ξ ^ 2)⁻¹ := by rw [hexp]; field_simp [hpi.ne', hξ.ne']
    have hrhs : Real.sqrt Real.pi * ξ * Real.exp (ξ ^ 2) * TauCeti.Real.erfc ξ =
        (-(Real.sqrt Real.pi / 2) * Real.exp (ξ ^ 2) * TauCeti.Real.erfc ξ) /
          (-(1 / (2 * ξ))) := by
      field_simp [hξ.ne']
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
    rw [hderiv ξ]
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hlt := real_erfc_lt_asymp hξ
    have hmul := mul_lt_mul_of_pos_left hlt
      (by positivity : 0 < Real.sqrt Real.pi * ξ * Real.exp (ξ ^ 2))
    have hexp : Real.exp (ξ ^ 2) * Real.exp (-ξ ^ 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hrhs : Real.sqrt Real.pi * ξ * Real.exp (ξ ^ 2) *
        (Real.exp (-ξ ^ 2) / (Real.sqrt Real.pi * ξ)) = 1 := by
      calc
        Real.sqrt Real.pi * ξ * Real.exp (ξ ^ 2) *
            (Real.exp (-ξ ^ 2) / (Real.sqrt Real.pi * ξ))
          = (Real.exp (ξ ^ 2) * Real.exp (-ξ ^ 2)) * (Real.sqrt Real.pi * ξ) /
              (Real.sqrt Real.pi * ξ) := by ring
        _ = 1 := by rw [hexp]; field_simp [hpi.ne', hξ.ne']
    have hlhs : Real.sqrt Real.pi * ξ * Real.exp (ξ ^ 2) * TauCeti.Real.erfc ξ =
        (-(Real.sqrt Real.pi / 2) * Real.exp (ξ ^ 2) * TauCeti.Real.erfc ξ) /
          (-(1 / (2 * ξ))) := by
      field_simp [hξ.ne']
    linarith

end Papers.arxiv_2509_14763

end
