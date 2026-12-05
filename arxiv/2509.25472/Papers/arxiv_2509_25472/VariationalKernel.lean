module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Dolinsky, "Exponential hedging for the
   Ornstein–Uhlenbeck process in the presence of linear price impact", arXiv:2509.25472,
   https://arxiv.org/abs/2509.25472, DOI: https://doi.org/10.1017/jpr.2026.10124. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hyperbolic Value Kernel, Feedback Coefficients, and Asymptotic Regimes

This module formalizes in Lean with standard axioms the explicit hyperbolic value kernel, time
derivative identities, monotonicity bounds, market-depth and long-horizon asymptotic limits, and
feedback trading-rate coefficients for exponential utility maximization of an Ornstein–Uhlenbeck
asset under linear temporary price impact.

## Main declarations

* `Papers.«arxiv-2509.25472».hedgingValueKernel`: the explicit hyperbolic value kernel
  $\mathcal{V}(\delta, t)$ governing the optimal certainty equivalent, together with denominator
  `hedgingValueKernelDenom` and derivative auxiliary components `hedgingValueAuxA` and
  `hedgingValueAuxB`.
* `Papers.«arxiv-2509.25472».tendsto_hedgingValueKernel_nhdsWithin_zero`,
  `tendsto_hedgingValueKernel_atTop_left`, `tendsto_hedgingValueKernel_atTop_right`,
  `tendsto_certaintyEquivalentRate_atTop`: the vanishing-depth ($\delta \downarrow 0$),
  frictionless ($\delta \to \infty$), and long-horizon ($T \to \infty$) asymptotic limits.
* `Papers.«arxiv-2509.25472».feedbackNumerCoeff`, `feedbackDenomCoeff`, `feedbackRate`:
  the time-to-maturity feedback numerator, denominator, and trading rate coefficients, together
  with positivity, smoothness, hyperbolic denominator clearing identities, and frictionless limits.

## Source correspondence

* Value kernel $\mathcal{V}(t)$ and optimal feedback coefficients: `arxiv.tex`, Theorem 1.1,
  equations (1.4)–(1.5), lines 131–150.
* Derivative formula $\dot{\mathcal{V}}(t)$, auxiliary functions $A(t), B(t)$, strict monotonicity,
  and positivity: `arxiv.tex`, Section 1, lines 153–170.
* Market-depth asymptotics ($\delta \downarrow 0$ and $\delta \to \infty$) and long-horizon
  certainty-equivalent limit (equation (1.6)): `arxiv.tex`, Section 1, lines 171–208.
-/

public section

namespace Papers.arxiv_2509_25472

open Filter MeasureTheory Set
open scoped Topology

/-! ### Elementary Hyperbolic Identities and Inequalities -/

private lemma tanh_half_mul_sinh (x : ℝ) :
    Real.tanh (x / 2) * Real.sinh x = Real.cosh x - 1 := by
  have hx : x = 2 * (x / 2) := by ring
  conv_lhs => rw [hx, Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh]
  conv_rhs => rw [hx, Real.cosh_two_mul, Real.cosh_sq]
  have hc : Real.cosh (x / 2) ≠ 0 := (Real.cosh_pos (x / 2)).ne'
  field_simp [hc]
  ring

private lemma tanh_half_eq_div {x : ℝ} (hx : x ≠ 0) :
    Real.tanh (x / 2) = (Real.cosh x - 1) / Real.sinh x := by
  have hs : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx
  rw [eq_div_iff hs]
  exact tanh_half_mul_sinh x

private lemma tanh_half_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh (x / 2) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) (Real.cosh_pos _).le

private lemma one_add_sq_div_two_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  suffices h : ∀ y : ℝ, 0 ≤ y → 1 + y ^ 2 / 2 ≤ Real.cosh y by
    have habs := h |x| (abs_nonneg x)
    rwa [sq_abs, Real.cosh_abs] at habs
  intro y hy
  let f : ℝ → ℝ := fun u ↦ Real.cosh u - (1 + u ^ 2 / 2)
  have hdiff_f : ∀ u : ℝ, HasDerivAt f (Real.sinh u - u) u := by
    intro u
    have hsq : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u ^ (2 - 1) * 1) u :=
      (hasDerivAt_id u).pow 2
    have hquad : HasDerivAt (fun v : ℝ ↦ 1 + v ^ 2 / 2) (0 + 2 * u ^ (2 - 1) * 1 / 2) u :=
      (hasDerivAt_const u 1).add (hsq.div_const 2)
    convert (Real.hasDerivAt_cosh u).sub hquad using 1
    ring
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · intro u _
      exact (hdiff_f u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici, mem_Ioi] at hu
      rw [(hdiff_f u).deriv, sub_nonneg, Real.self_le_sinh_iff]
      exact hu.le
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hy hy
  simp only [f, Real.cosh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero, sub_self, sub_nonneg] at h0
  exact h0

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(2 * x))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hfrac : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))))
      atTop (𝓝 ((1 - 0) / (1 + 0))) :=
    (tendsto_const_nhds.sub hexp).div (tendsto_const_nhds.add hexp) (by norm_num)
  norm_num at hfrac
  refine hfrac.congr fun x ↦ ?_
  rw [Real.tanh_eq]
  have he : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have hneg : Real.exp (-(2 * x)) = Real.exp (-x) / Real.exp x := by
    rw [← Real.exp_sub]
    ring_nf
  rw [hneg]
  field_simp [he]

private lemma tendsto_inv_cosh_atTop : Tendsto (fun x : ℝ ↦ (Real.cosh x)⁻¹) atTop (𝓝 0) := by
  have hge : ∀ x : ℝ, 0 ≤ x → Real.exp x / 2 ≤ Real.cosh x := by
    intro x _
    rw [Real.cosh_eq]
    have hpos : 0 < Real.exp (-x) := Real.exp_pos (-x)
    linarith
  have htop : Tendsto Real.cosh atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (Real.tendsto_exp_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx using hge x hx
  exact tendsto_inv_atTop_zero.comp htop

private lemma tendsto_integral_div_atTop {g : ℝ → ℝ} {L : ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_lim : Tendsto g atTop (𝓝 L)) :
    Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, g t) / T) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  rw [Metric.tendsto_atTop] at hg_lim
  obtain ⟨M₀, hM₀⟩ := hg_lim (ε / 2) hε2
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hM_lim : ∀ t ≥ M, |g t - L| < ε / 2 := fun t ht ↦ hM₀ t ((le_max_left M₀ 0).trans ht)
  let I₀ : ℝ := |∫ t in (0 : ℝ)..M, (g t - L)|
  rw [Filter.eventually_atTop]
  refine ⟨max (M + 1) (2 * (I₀ + 1) / ε), fun T hT ↦ ?_⟩
  have hTM : M < T := by linarith [le_max_left (M + 1) (2 * (I₀ + 1) / ε)]
  have hT_pos : 0 < T := lt_of_le_of_lt hM_nonneg hTM
  have hT_eps : 2 * (I₀ + 1) / ε ≤ T := (le_max_right (M + 1) (2 * (I₀ + 1) / ε)).trans hT
  have hInt_diff : (∫ t in (0 : ℝ)..T, g t) / T - L =
      (∫ t in (0 : ℝ)..T, (g t - L)) / T := by
    have hint : IntervalIntegrable g volume 0 T :=
      (hg_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT_pos.le
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, sub_div,
      mul_div_cancel_left₀ L hT_pos.ne']
  rw [Real.dist_eq, hInt_diff, abs_div, abs_of_pos hT_pos]
  have hint0M : IntervalIntegrable (fun t ↦ g t - L) volume 0 M :=
    ((hg_cont.mono Icc_subset_Ici_self).sub continuousOn_const).intervalIntegrable_of_Icc
      hM_nonneg
  have hsubMT : Icc M T ⊆ Ici 0 := fun x hx ↦ hM_nonneg.trans hx.1
  have hintMT : IntervalIntegrable (fun t ↦ g t - L) volume M T :=
    ((hg_cont.mono hsubMT).sub continuousOn_const).intervalIntegrable_of_Icc hTM.le
  rw [← intervalIntegral.integral_add_adjacent_intervals hint0M hintMT]
  have htri : |(∫ t in (0 : ℝ)..M, (g t - L)) + ∫ t in M..T, (g t - L)| ≤
      I₀ + |∫ t in M..T, (g t - L)| := abs_add_le _ _
  have htail : |∫ t in M..T, (g t - L)| ≤ (ε / 2) * (T - M) := by
    calc |∫ t in M..T, (g t - L)|
        ≤ ∫ t in M..T, |g t - L| := intervalIntegral.abs_integral_le_integral_abs hTM.le
      _ ≤ ∫ _ in M..T, (ε / 2) := by
          refine intervalIntegral.integral_mono_on hTM.le hintMT.abs intervalIntegrable_const ?_
          intro t ht
          exact (hM_lim t ht.1).le
      _ = (ε / 2) * (T - M) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hI₀_lt : I₀ / T < ε / 2 := by
    rw [div_lt_iff₀ hT_pos]
    have hmul : 2 * (I₀ + 1) ≤ ε * T := by
      have := (div_le_iff₀ hε).mp hT_eps
      linarith
    linarith
  have htail_le : |∫ t in M..T, (g t - L)| / T ≤ ε / 2 := by
    rw [div_le_iff₀ hT_pos]
    have : (ε / 2) * (T - M) ≤ (ε / 2) * T := by nlinarith
    linarith
  calc |(∫ t in (0 : ℝ)..M, (g t - L)) + ∫ t in M..T, (g t - L)| / T
      ≤ (I₀ + |∫ t in M..T, (g t - L)|) / T := div_le_div_of_nonneg_right htri hT_pos.le
    _ = I₀ / T + |∫ t in M..T, (g t - L)| / T := add_div _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hI₀_lt htail_le
    _ = ε := add_halves ε

/-! ### Part A: Value Kernel $\mathcal{V}(t)$, Feedback Coefficients, and Asymptotics -/

/-- The hyperbolic denominator of the exponential hedging value kernel $\mathcal{V}(t)$ for market
depth parameter $\delta$ and horizon $t$:
$$\sqrt{1+\delta}(1+\delta+\delta t)\sinh(\sqrt{1+\delta}\,t)
  + (1+\delta^2)\cosh(\sqrt{1+\delta}\,t) + 2\delta.$$ -/
noncomputable def hedgingValueKernelDenom (δ t : ℝ) : ℝ :=
  Real.sqrt (1 + δ) * (1 + δ + δ * t) * Real.sinh (Real.sqrt (1 + δ) * t) +
    (1 + δ ^ 2) * Real.cosh (Real.sqrt (1 + δ) * t) + 2 * δ

/-- Unfolding equation for `hedgingValueKernelDenom`. -/
theorem hedgingValueKernelDenom_def (δ t : ℝ) :
    hedgingValueKernelDenom δ t =
      Real.sqrt (1 + δ) * (1 + δ + δ * t) * Real.sinh (Real.sqrt (1 + δ) * t) +
        (1 + δ ^ 2) * Real.cosh (Real.sqrt (1 + δ) * t) + 2 * δ := by
  rfl

/-- Pointwise evaluation rule for `hedgingValueKernelDenom`. -/
@[simp, grind =]
theorem hedgingValueKernelDenom_apply (δ t : ℝ) :
    hedgingValueKernelDenom δ t =
      Real.sqrt (1 + δ) * (1 + δ + δ * t) * Real.sinh (Real.sqrt (1 + δ) * t) +
        (1 + δ ^ 2) * Real.cosh (Real.sqrt (1 + δ) * t) + 2 * δ := by
  rfl

/-- At horizon $t = 0$, `hedgingValueKernelDenom δ 0 = (1 + δ) ^ 2`. -/
theorem hedgingValueKernelDenom_zero (δ : ℝ) :
    hedgingValueKernelDenom δ 0 = (1 + δ) ^ 2 := by
  simp [hedgingValueKernelDenom]
  ring

/-- Smoothness of `hedgingValueKernelDenom δ` on all of `ℝ`. -/
theorem contDiff_hedgingValueKernelDenom (δ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (hedgingValueKernelDenom δ) := by
  unfold hedgingValueKernelDenom
  fun_prop

/-- Lower bound `(1 + δ) ^ 2 ≤ hedgingValueKernelDenom δ t` for `0 ≤ δ` and `0 ≤ t`. -/
theorem one_add_sq_le_hedgingValueKernelDenom {δ t : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ t) :
    (1 + δ) ^ 2 ≤ hedgingValueKernelDenom δ t := by
  rw [hedgingValueKernelDenom_def]
  have ha : 0 ≤ Real.sqrt (1 + δ) := Real.sqrt_nonneg _
  have hs : 0 ≤ Real.sinh (Real.sqrt (1 + δ) * t) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg ha ht)
  have h1 : 0 ≤ Real.sqrt (1 + δ) * (1 + δ + δ * t) * Real.sinh (Real.sqrt (1 + δ) * t) :=
    mul_nonneg (mul_nonneg ha (by positivity)) hs
  have hc : 1 ≤ Real.cosh (Real.sqrt (1 + δ) * t) := Real.one_le_cosh _
  have h2 : 1 + δ ^ 2 ≤ (1 + δ ^ 2) * Real.cosh (Real.sqrt (1 + δ) * t) :=
    le_mul_of_one_le_right (by positivity) hc
  nlinarith

/-- Strict positivity of `hedgingValueKernelDenom δ t` for `0 < δ` and `0 ≤ t`. -/
theorem hedgingValueKernelDenom_pos {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    0 < hedgingValueKernelDenom δ t :=
  lt_of_lt_of_le (by positivity) (one_add_sq_le_hedgingValueKernelDenom hδ.le ht)

/-- Nonvanishing of `hedgingValueKernelDenom δ t` for `0 < δ` and `0 ≤ t`. -/
theorem hedgingValueKernelDenom_ne_zero {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    hedgingValueKernelDenom δ t ≠ 0 :=
  (hedgingValueKernelDenom_pos hδ ht).ne'

/-- Time derivative of `hedgingValueKernelDenom δ` at any `t : ℝ`. -/
theorem hasDerivAt_hedgingValueKernelDenom (δ t : ℝ) :
    HasDerivAt (hedgingValueKernelDenom δ)
      (Real.sqrt (1 + δ) * ((1 + δ + δ ^ 2) * Real.sinh (Real.sqrt (1 + δ) * t) +
        Real.sqrt (1 + δ) * (1 + δ + δ * t) * Real.cosh (Real.sqrt (1 + δ) * t))) t := by
  unfold hedgingValueKernelDenom
  set a := Real.sqrt (1 + δ)
  have hlin : HasDerivAt (fun s ↦ a * (1 + δ + δ * s)) (a * δ) t := by
    have h1 : HasDerivAt (fun s ↦ 1 + δ + δ * s) (0 + δ * 1) t :=
      (hasDerivAt_const t (1 + δ)).add ((hasDerivAt_id t).const_mul δ)
    convert h1.const_mul a using 1
    ring
  have harg : HasDerivAt (fun s ↦ a * s) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have hsinh : HasDerivAt (fun s ↦ Real.sinh (a * s)) (Real.cosh (a * t) * a) t := harg.sinh
  have hcosh : HasDerivAt (fun s ↦ Real.cosh (a * s)) (Real.sinh (a * t) * a) t := harg.cosh
  have hprod : HasDerivAt (fun s ↦ a * (1 + δ + δ * s) * Real.sinh (a * s))
      (a * δ * Real.sinh (a * t) + a * (1 + δ + δ * t) * (Real.cosh (a * t) * a)) t :=
    hlin.mul hsinh
  have hterm2 := hcosh.const_mul (1 + δ ^ 2)
  have hsum := (hprod.add hterm2).add (hasDerivAt_const t (2 * δ))
  convert hsum using 1
  ring

/-- The exponential hedging value kernel $\mathcal{V}(t)$ governing the optimal certainty
equivalent under market depth $\delta > 0$ at time horizon $t \ge 0$. -/
noncomputable def hedgingValueKernel (δ t : ℝ) : ℝ :=
  Real.sqrt (1 + δ) *
      (Real.sinh (Real.sqrt (1 + δ) * t) +
        Real.sqrt (1 + δ) * (1 + δ + δ * t) * Real.cosh (Real.sqrt (1 + δ) * t)) /
    hedgingValueKernelDenom δ t - 1

/-- Unfolding equation for `hedgingValueKernel`. -/
theorem hedgingValueKernel_def (δ t : ℝ) :
    hedgingValueKernel δ t =
      Real.sqrt (1 + δ) *
          (Real.sinh (Real.sqrt (1 + δ) * t) +
            Real.sqrt (1 + δ) * (1 + δ + δ * t) * Real.cosh (Real.sqrt (1 + δ) * t)) /
        hedgingValueKernelDenom δ t - 1 := by
  rfl

/-- Pointwise evaluation rule for `hedgingValueKernel`. -/
@[simp, grind =]
theorem hedgingValueKernel_apply (δ t : ℝ) :
    hedgingValueKernel δ t =
      Real.sqrt (1 + δ) *
          (Real.sinh (Real.sqrt (1 + δ) * t) +
            Real.sqrt (1 + δ) * (1 + δ + δ * t) * Real.cosh (Real.sqrt (1 + δ) * t)) /
        hedgingValueKernelDenom δ t - 1 := by
  rfl

/-- At horizon $t = 0$, the value kernel vanishes: `hedgingValueKernel δ 0 = 0` for `0 ≤ δ`. -/
theorem hedgingValueKernel_zero {δ : ℝ} (hδ : 0 ≤ δ) :
    hedgingValueKernel δ 0 = 0 := by
  rw [hedgingValueKernel_def, hedgingValueKernelDenom_zero]
  simp only [mul_zero, Real.sinh_zero, add_zero, Real.cosh_zero, mul_one, zero_add]
  have h1 : 0 ≤ 1 + δ := by linarith
  have hsq : Real.sqrt (1 + δ) * (Real.sqrt (1 + δ) * (1 + δ)) = (1 + δ) ^ 2 := by
    calc Real.sqrt (1 + δ) * (Real.sqrt (1 + δ) * (1 + δ))
        = (Real.sqrt (1 + δ) ^ 2) * (1 + δ) := by ring
      _ = (1 + δ) * (1 + δ) := by rw [Real.sq_sqrt h1]
      _ = (1 + δ) ^ 2 := by ring
  rw [hsq, div_self (by positivity), sub_self]

/-- Smoothness (`C^∞`) of `hedgingValueKernel δ` at any `t` with `0 < δ` and `0 ≤ t`. -/
theorem contDiffAt_hedgingValueKernel {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t)
    {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (hedgingValueKernel δ) t := by
  unfold hedgingValueKernel
  have hnum : ContDiffAt ℝ n (fun s ↦ Real.sqrt (1 + δ) *
      (Real.sinh (Real.sqrt (1 + δ) * s) +
        Real.sqrt (1 + δ) * (1 + δ + δ * s) * Real.cosh (Real.sqrt (1 + δ) * s))) t := by
    fun_prop
  have hden : ContDiffAt ℝ n (hedgingValueKernelDenom δ) t :=
    (contDiff_hedgingValueKernelDenom δ).contDiffAt
  exact (hnum.div hden (hedgingValueKernelDenom_ne_zero hδ ht)).sub contDiffAt_const

/-- Smoothness (`C^∞`) of `hedgingValueKernel δ` on `[0, ∞)` for `0 < δ`. -/
theorem contDiffOn_hedgingValueKernel {δ : ℝ} (hδ : 0 < δ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (hedgingValueKernel δ) (Ici 0) :=
  fun _ ht ↦ (contDiffAt_hedgingValueKernel hδ ht).contDiffWithinAt

/-- Continuity of `hedgingValueKernel δ` on `[0, ∞)` for `0 < δ`. -/
theorem continuousOn_hedgingValueKernel {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (hedgingValueKernel δ) (Ici 0) :=
  (contDiffOn_hedgingValueKernel hδ (n := 0)).continuousOn

/-- First nonnegative auxiliary function $A(t)$ in the numerator of the time derivative of the
value kernel. -/
noncomputable def hedgingValueAuxA (δ t : ℝ) : ℝ :=
  2 * (1 + δ + δ * t) * Real.sqrt (1 + δ) * Real.sinh (Real.sqrt (1 + δ) * t) -
    2 * (1 + δ) ^ 2 * t

/-- Unfolding equation for `hedgingValueAuxA`. -/
theorem hedgingValueAuxA_def (δ t : ℝ) :
    hedgingValueAuxA δ t =
      2 * (1 + δ + δ * t) * Real.sqrt (1 + δ) * Real.sinh (Real.sqrt (1 + δ) * t) -
        2 * (1 + δ) ^ 2 * t := by
  rfl

/-- Pointwise evaluation rule for `hedgingValueAuxA`. -/
@[simp, grind =]
theorem hedgingValueAuxA_apply (δ t : ℝ) :
    hedgingValueAuxA δ t =
      2 * (1 + δ + δ * t) * Real.sqrt (1 + δ) * Real.sinh (Real.sqrt (1 + δ) * t) -
        2 * (1 + δ) ^ 2 * t := by
  rfl

/-- At horizon $t = 0$, `hedgingValueAuxA δ 0 = 0`. -/
theorem hedgingValueAuxA_zero (δ : ℝ) : hedgingValueAuxA δ 0 = 0 := by
  simp [hedgingValueAuxA]

/-- Second nonnegative auxiliary function $B(t)$ in the numerator of the time derivative of the
value kernel. -/
noncomputable def hedgingValueAuxB (δ t : ℝ) : ℝ :=
  2 * (1 + δ) * Real.cosh (Real.sqrt (1 + δ) * t) - 2 * (1 + δ) - (δ + δ ^ 2) * t ^ 2

/-- Unfolding equation for `hedgingValueAuxB`. -/
theorem hedgingValueAuxB_def (δ t : ℝ) :
    hedgingValueAuxB δ t =
      2 * (1 + δ) * Real.cosh (Real.sqrt (1 + δ) * t) - 2 * (1 + δ) - (δ + δ ^ 2) * t ^ 2 := by
  rfl

/-- Pointwise evaluation rule for `hedgingValueAuxB`. -/
@[simp, grind =]
theorem hedgingValueAuxB_apply (δ t : ℝ) :
    hedgingValueAuxB δ t =
      2 * (1 + δ) * Real.cosh (Real.sqrt (1 + δ) * t) - 2 * (1 + δ) - (δ + δ ^ 2) * t ^ 2 := by
  rfl

/-- At horizon $t = 0$, `hedgingValueAuxB δ 0 = 0`. -/
theorem hedgingValueAuxB_zero (δ : ℝ) : hedgingValueAuxB δ 0 = 0 := by
  simp [hedgingValueAuxB]

/-- Nonnegativity of `hedgingValueAuxA δ t` for `0 < δ` and `0 ≤ t`. -/
theorem hedgingValueAuxA_nonneg {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    0 ≤ hedgingValueAuxA δ t := by
  rw [hedgingValueAuxA_def]
  have h1 : 0 ≤ 1 + δ := by linarith
  have ha : 0 ≤ Real.sqrt (1 + δ) := Real.sqrt_nonneg _
  have hsinh : Real.sqrt (1 + δ) * t ≤ Real.sinh (Real.sqrt (1 + δ) * t) :=
    Real.self_le_sinh_iff.mpr (mul_nonneg ha ht)
  have hmul : 2 * (1 + δ + δ * t) * Real.sqrt (1 + δ) * (Real.sqrt (1 + δ) * t) ≤
      2 * (1 + δ + δ * t) * Real.sqrt (1 + δ) * Real.sinh (Real.sqrt (1 + δ) * t) :=
    mul_le_mul_of_nonneg_left hsinh (by positivity)
  have hsq : Real.sqrt (1 + δ) * Real.sqrt (1 + δ) = 1 + δ := Real.mul_self_sqrt h1
  have hbase : 2 * (1 + δ) ^ 2 * t ≤
      2 * (1 + δ + δ * t) * Real.sqrt (1 + δ) * (Real.sqrt (1 + δ) * t) := by
    have heq : 2 * (1 + δ + δ * t) * Real.sqrt (1 + δ) * (Real.sqrt (1 + δ) * t) -
        2 * (1 + δ) ^ 2 * t = 2 * δ * (1 + δ) * t ^ 2 := by
      calc 2 * (1 + δ + δ * t) * Real.sqrt (1 + δ) * (Real.sqrt (1 + δ) * t) -
            2 * (1 + δ) ^ 2 * t
          = 2 * (1 + δ + δ * t) * (Real.sqrt (1 + δ) * Real.sqrt (1 + δ)) * t -
              2 * (1 + δ) ^ 2 * t := by ring
        _ = 2 * (1 + δ + δ * t) * (1 + δ) * t - 2 * (1 + δ) ^ 2 * t := by rw [hsq]
        _ = 2 * δ * (1 + δ) * t ^ 2 := by ring
    have hnn : 0 ≤ 2 * δ * (1 + δ) * t ^ 2 := by positivity
    linarith
  linarith

/-- Nonnegativity of `hedgingValueAuxB δ t` for `0 < δ` and all `t : ℝ`. -/
theorem hedgingValueAuxB_nonneg {δ t : ℝ} (hδ : 0 < δ) :
    0 ≤ hedgingValueAuxB δ t := by
  rw [hedgingValueAuxB_def]
  have h1 : 0 ≤ 1 + δ := by linarith
  have hcosh := one_add_sq_div_two_le_cosh (Real.sqrt (1 + δ) * t)
  have hsq : (Real.sqrt (1 + δ) * t) ^ 2 = (1 + δ) * t ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1]
  rw [hsq] at hcosh
  have hmul : 2 * (1 + δ) * (1 + (1 + δ) * t ^ 2 / 2) ≤
      2 * (1 + δ) * Real.cosh (Real.sqrt (1 + δ) * t) :=
    mul_le_mul_of_nonneg_left hcosh (by positivity)
  nlinarith

/-- Exact time derivative formula for `hedgingValueKernel δ` at `t ≥ 0` (`0 < δ`). -/
theorem hasDerivAt_hedgingValueKernel {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    HasDerivAt (hedgingValueKernel δ)
      (δ * (1 + δ) *
          (hedgingValueAuxA δ t + hedgingValueAuxB δ t +
            δ ^ 2 * Real.sinh (Real.sqrt (1 + δ) * t) ^ 2) /
        hedgingValueKernelDenom δ t ^ 2) t := by
  have h1 : 0 ≤ 1 + δ := by linarith
  set a := Real.sqrt (1 + δ)
  have ha2 : a ^ 2 = 1 + δ := Real.sq_sqrt h1
  have harg : HasDerivAt (fun s ↦ a * s) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have hsinh : HasDerivAt (fun s ↦ Real.sinh (a * s)) (Real.cosh (a * t) * a) t := harg.sinh
  have hcosh : HasDerivAt (fun s ↦ Real.cosh (a * s)) (Real.sinh (a * t) * a) t := harg.cosh
  have hlin : HasDerivAt (fun s ↦ a * (1 + δ + δ * s)) (a * δ) t := by
    have h0 : HasDerivAt (fun s ↦ 1 + δ + δ * s) (0 + δ * 1) t :=
      (hasDerivAt_const t (1 + δ)).add ((hasDerivAt_id t).const_mul δ)
    convert h0.const_mul a using 1
    ring
  have hprod_num : HasDerivAt (fun s ↦ a * (1 + δ + δ * s) * Real.cosh (a * s))
      (a * δ * Real.cosh (a * t) + a * (1 + δ + δ * t) * (Real.sinh (a * t) * a)) t :=
    hlin.mul hcosh
  have hnum_inner : HasDerivAt
      (fun s ↦ Real.sinh (a * s) + a * (1 + δ + δ * s) * Real.cosh (a * s))
      (Real.cosh (a * t) * a +
        (a * δ * Real.cosh (a * t) + a * (1 + δ + δ * t) * (Real.sinh (a * t) * a))) t :=
    hsinh.add hprod_num
  have hnum : HasDerivAt
      (fun s ↦ a * (Real.sinh (a * s) + a * (1 + δ + δ * s) * Real.cosh (a * s)))
      (a * (Real.cosh (a * t) * a +
        (a * δ * Real.cosh (a * t) + a * (1 + δ + δ * t) * (Real.sinh (a * t) * a)))) t :=
    hnum_inner.const_mul a
  have hden := hasDerivAt_hedgingValueKernelDenom δ t
  have hden_ne := hedgingValueKernelDenom_ne_zero hδ ht
  have hquot := (hnum.div hden hden_ne).sub (hasDerivAt_const t (1 : ℝ))
  unfold hedgingValueKernel
  convert hquot using 1
  rw [sub_zero]
  congr 1
  rw [hedgingValueAuxA_def, hedgingValueAuxB_def, hedgingValueKernelDenom_def]
  change
    δ * (1 + δ) *
        (2 * (1 + δ + δ * t) * a * Real.sinh (a * t) - 2 * (1 + δ) ^ 2 * t +
          (2 * (1 + δ) * Real.cosh (a * t) - 2 * (1 + δ) - (δ + δ ^ 2) * t ^ 2) +
          δ ^ 2 * Real.sinh (a * t) ^ 2) =
      a * (Real.cosh (a * t) * a + (a * δ * Real.cosh (a * t) +
          a * (1 + δ + δ * t) * (Real.sinh (a * t) * a))) *
        (a * (1 + δ + δ * t) * Real.sinh (a * t) + (1 + δ ^ 2) * Real.cosh (a * t) + 2 * δ) -
      a * (Real.sinh (a * t) + a * (1 + δ + δ * t) * Real.cosh (a * t)) *
        (a * ((1 + δ + δ ^ 2) * Real.sinh (a * t) + a * (1 + δ + δ * t) * Real.cosh (a * t)))
  set S := Real.sinh (a * t)
  set C := Real.cosh (a * t)
  have hcs : C ^ 2 - S ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (a * t)
  symm
  linear_combination
    ((1 + δ + δ * t) ^ 2 * (S ^ 2 - C ^ 2) * (a ^ 2 + 1 + δ) +
      2 * δ * (1 + δ + δ * t) * a * S +
      (1 + δ) * (1 + δ ^ 2) * C ^ 2 +
      2 * δ * (1 + δ) * C -
      (1 + δ + δ ^ 2) * S ^ 2) * ha2 +
    (1 + δ) ^ 2 * ((1 + δ ^ 2) - (1 + δ + δ * t) ^ 2) * hcs

/-- Pointwise formula for `deriv (hedgingValueKernel δ) t` when `0 < δ` and `0 ≤ t`. -/
theorem deriv_hedgingValueKernel {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    deriv (hedgingValueKernel δ) t =
      δ * (1 + δ) *
          (hedgingValueAuxA δ t + hedgingValueAuxB δ t +
            δ ^ 2 * Real.sinh (Real.sqrt (1 + δ) * t) ^ 2) /
        hedgingValueKernelDenom δ t ^ 2 :=
  (hasDerivAt_hedgingValueKernel hδ ht).deriv

/-- Strict positivity of `deriv (hedgingValueKernel δ) t` for `0 < δ` and `0 < t`. -/
theorem deriv_hedgingValueKernel_pos {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    0 < deriv (hedgingValueKernel δ) t := by
  rw [deriv_hedgingValueKernel hδ ht.le]
  have hA := hedgingValueAuxA_nonneg hδ ht.le
  have hB := hedgingValueAuxB_nonneg hδ (t := t)
  have ha : 0 < Real.sqrt (1 + δ) := Real.sqrt_pos.mpr (by linarith)
  have hs : 0 < Real.sinh (Real.sqrt (1 + δ) * t) :=
    Real.sinh_pos_iff.mpr (mul_pos ha ht)
  have hterm3 : 0 < δ ^ 2 * Real.sinh (Real.sqrt (1 + δ) * t) ^ 2 := by positivity
  have hden : 0 < hedgingValueKernelDenom δ t := hedgingValueKernelDenom_pos hδ ht.le
  exact div_pos (mul_pos (by positivity) (by linarith)) (pow_pos hden 2)

/-- Upper bound `deriv (hedgingValueKernel δ) t ≤ 1` for `0 < δ` and `0 ≤ t`. -/
theorem deriv_hedgingValueKernel_le_one {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    deriv (hedgingValueKernel δ) t ≤ 1 := by
  rw [deriv_hedgingValueKernel hδ ht]
  have hden : 0 < hedgingValueKernelDenom δ t := hedgingValueKernelDenom_pos hδ ht
  rw [div_le_one (pow_pos hden 2)]
  rw [hedgingValueAuxA_def, hedgingValueAuxB_def, hedgingValueKernelDenom_def]
  set a := Real.sqrt (1 + δ)
  set S := Real.sinh (a * t)
  set C := Real.cosh (a * t)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = 1 + δ := Real.sq_sqrt (by linarith)
  have hcs : C ^ 2 - S ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (a * t)
  have hS : 0 ≤ S := Real.sinh_nonneg_iff.mpr (mul_nonneg ha ht)
  have hC : 1 ≤ C := Real.one_le_cosh (a * t)
  have hdiff :
      (a * (1 + δ + δ * t) * S + (1 + δ ^ 2) * C + 2 * δ) ^ 2 -
        δ * (1 + δ) * (2 * (1 + δ + δ * t) * a * S - 2 * (1 + δ) ^ 2 * t +
          (2 * (1 + δ) * C - 2 * (1 + δ) - (δ + δ ^ 2) * t ^ 2) + δ ^ 2 * S ^ 2) =
      (2 + 3 * δ + 5 * δ ^ 2 + (1 + δ) * (2 * δ * (1 + δ) * t + δ ^ 2 * t ^ 2)) * S ^ 2 +
        2 * a * (1 + δ + δ * t) * ((1 + δ ^ 2) * C + δ * (1 - δ)) * S +
        ((1 + δ ^ 2) ^ 2 + 4 * δ ^ 2 + 2 * δ * (1 + δ) ^ 2 + 2 * δ * (1 + δ) ^ 3 * t +
          δ ^ 2 * (1 + δ) ^ 2 * t ^ 2 + 2 * δ * (1 - δ) ^ 2 * C) := by
    linear_combination (1 + δ + δ * t) ^ 2 * S ^ 2 * ha2 + (1 + δ ^ 2) ^ 2 * hcs
  have hc1 : 0 ≤ (1 + δ ^ 2) * C + δ * (1 - δ) := by
    have : 1 + δ ^ 2 ≤ (1 + δ ^ 2) * C := le_mul_of_one_le_right (by positivity) hC
    nlinarith
  have ht1 : 0 ≤ (2 + 3 * δ + 5 * δ ^ 2 +
      (1 + δ) * (2 * δ * (1 + δ) * t + δ ^ 2 * t ^ 2)) * S ^ 2 := by positivity
  have ht2 : 0 ≤ 2 * a * (1 + δ + δ * t) * ((1 + δ ^ 2) * C + δ * (1 - δ)) * S :=
    mul_nonneg (mul_nonneg (by positivity) hc1) hS
  have ht3 : 0 ≤ (1 + δ ^ 2) ^ 2 + 4 * δ ^ 2 + 2 * δ * (1 + δ) ^ 2 +
      2 * δ * (1 + δ) ^ 3 * t + δ ^ 2 * (1 + δ) ^ 2 * t ^ 2 + 2 * δ * (1 - δ) ^ 2 * C := by
    have : 0 ≤ 2 * δ * (1 - δ) ^ 2 * C := mul_nonneg (by positivity) (by linarith)
    positivity
  linarith

/-- Strict monotonicity of `hedgingValueKernel δ` on `[0, ∞)` for `0 < δ`. -/
theorem strictMonoOn_hedgingValueKernel {δ : ℝ} (hδ : 0 < δ) :
    StrictMonoOn (hedgingValueKernel δ) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) (continuousOn_hedgingValueKernel hδ)
  intro t ht
  rw [interior_Ici, mem_Ioi] at ht
  exact deriv_hedgingValueKernel_pos hδ ht

/-- Strict positivity `0 < hedgingValueKernel δ t` for `0 < δ` and `0 < t`. -/
theorem hedgingValueKernel_pos {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    0 < hedgingValueKernel δ t := by
  rw [← hedgingValueKernel_zero hδ.le]
  exact strictMonoOn_hedgingValueKernel hδ (le_rfl : (0 : ℝ) ∈ Ici 0) ht.le ht

/-- Nonnegativity `0 ≤ hedgingValueKernel δ t` for `0 < δ` and `0 ≤ t`. -/
theorem hedgingValueKernel_nonneg {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    0 ≤ hedgingValueKernel δ t := by
  rcases ht.eq_or_lt with rfl | hpos
  · rw [hedgingValueKernel_zero hδ.le]
  · exact (hedgingValueKernel_pos hδ hpos).le

/-- Linear upper bound `hedgingValueKernel δ t ≤ t` for `0 < δ` and `0 ≤ t`. -/
theorem hedgingValueKernel_le_self {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    hedgingValueKernel δ t ≤ t := by
  let f : ℝ → ℝ := fun s ↦ s - hedgingValueKernel δ s
  have hcont : ContinuousOn f (Ici 0) :=
    continuousOn_id.sub (continuousOn_hedgingValueKernel hδ)
  have hdiff : DifferentiableOn ℝ f (interior (Ici 0)) := by
    rw [interior_Ici]
    intro s hs
    exact (differentiableAt_id.sub
      (hasDerivAt_hedgingValueKernel hδ hs.le).differentiableAt).differentiableWithinAt
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff
    intro s hs
    rw [interior_Ici, mem_Ioi] at hs
    have hd : HasDerivAt f (1 - deriv (hedgingValueKernel δ) s) s := by
      rw [deriv_hedgingValueKernel hδ hs.le]
      exact (hasDerivAt_id s).sub (hasDerivAt_hedgingValueKernel hδ hs.le)
    rw [hd.deriv, sub_nonneg]
    exact deriv_hedgingValueKernel_le_one hδ hs.le
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  simp only [f, hedgingValueKernel_zero hδ.le, sub_self, sub_nonneg] at h0
  exact h0

/-! ### Market-Depth and Long-Horizon Asymptotics -/

private lemma tanh_le_one (x : ℝ) : Real.tanh x ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos x)]
  rw [Real.sinh_eq, Real.cosh_eq]
  have hneg : 0 < Real.exp (-x) := Real.exp_pos (-x)
  linarith

private lemma tendsto_sqrt_one_add_atTop :
    Tendsto (fun δ : ℝ ↦ Real.sqrt (1 + δ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id)

private lemma tendsto_sqrt_one_add_div_self_atTop :
    Tendsto (fun δ : ℝ ↦ Real.sqrt (1 + δ) / δ) atTop (𝓝 0) := by
  have hlim : Tendsto (fun δ : ℝ ↦ Real.sqrt (δ⁻¹ ^ 2 + δ⁻¹)) atTop (𝓝 (Real.sqrt (0 ^ 2 + 0))) :=
    (Real.continuous_sqrt.tendsto _).comp
      ((tendsto_inv_atTop_zero.pow 2).add tendsto_inv_atTop_zero)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
  have h1 : 0 ≤ 1 + δ := by linarith
  have hd2 : δ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq hδ.le).symm
  calc Real.sqrt (δ⁻¹ ^ 2 + δ⁻¹)
      = Real.sqrt ((1 + δ) / δ ^ 2) := by
          congr 1
          field_simp [hδ.ne']
    _ = Real.sqrt (1 + δ) / Real.sqrt (δ ^ 2) := Real.sqrt_div h1 (δ ^ 2)
    _ = Real.sqrt (1 + δ) / δ := by rw [← hd2]

/-- At vanishing market depth $\delta = 0$, the denominator equals $e^t$. -/
theorem hedgingValueKernelDenom_zero_left (t : ℝ) :
    hedgingValueKernelDenom 0 t = Real.exp t := by
  rw [hedgingValueKernelDenom_def]
  simp only [add_zero, Real.sqrt_one, mul_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  rw [Real.sinh_eq, Real.cosh_eq]
  ring

/-- At vanishing market depth $\delta = 0$, the value kernel vanishes identically. -/
theorem hedgingValueKernel_zero_left (t : ℝ) :
    hedgingValueKernel 0 t = 0 := by
  rw [hedgingValueKernel_def, hedgingValueKernelDenom_zero_left]
  simp only [add_zero, Real.sqrt_one, zero_mul, one_mul]
  have hsum : Real.sinh t + Real.cosh t = Real.exp t := by
    rw [Real.sinh_eq, Real.cosh_eq]
    ring
  rw [hsum, div_self (Real.exp_pos t).ne', sub_self]

/-- As market depth $\delta$ approaches $0$ from above, the value kernel $\mathcal{V}(\delta, t)$
converges to $0$. -/
theorem tendsto_hedgingValueKernel_nhdsWithin_zero (t : ℝ) :
    Tendsto (fun δ ↦ hedgingValueKernel δ t) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  have hnum : ContinuousAt
      (fun δ : ℝ ↦ Real.sqrt (1 + δ) *
        (Real.sinh (Real.sqrt (1 + δ) * t) +
          Real.sqrt (1 + δ) * (1 + δ + δ * t) * Real.cosh (Real.sqrt (1 + δ) * t))) 0 := by
    fun_prop
  have hden : ContinuousAt (fun δ : ℝ ↦ hedgingValueKernelDenom δ t) 0 := by
    unfold hedgingValueKernelDenom
    fun_prop
  have hden_ne : hedgingValueKernelDenom 0 t ≠ 0 := by
    rw [hedgingValueKernelDenom_zero_left]
    exact (Real.exp_pos t).ne'
  have hcont : ContinuousAt (fun δ : ℝ ↦ hedgingValueKernel δ t) 0 :=
    (hnum.div hden hden_ne).sub continuousAt_const
  simpa [hedgingValueKernel_zero_left] using hcont.tendsto

/-- As market depth $\delta \downarrow 0$, the integrated value kernel
$\int_0^T \mathcal{V}(\delta, s)\,ds$ converges to $0$ for $0 \le T$. -/
theorem tendsto_integral_hedgingValueKernel_nhdsWithin_zero {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun δ ↦ ∫ s in (0 : ℝ)..T, hedgingValueKernel δ s) (𝓝[>] 0) (𝓝 0) := by
  have hupper : Tendsto (fun δ : ℝ ↦ T * hedgingValueKernel δ T) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_hedgingValueKernel_nhdsWithin_zero T)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [mem_Ioi] at hδ
    exact intervalIntegral.integral_nonneg hT fun s hs ↦ hedgingValueKernel_nonneg hδ hs.1
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [mem_Ioi] at hδ
    have hint : IntervalIntegrable (hedgingValueKernel δ) volume 0 T :=
      ((continuousOn_hedgingValueKernel hδ).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
    calc ∫ s in (0 : ℝ)..T, hedgingValueKernel δ s
        ≤ ∫ _ in (0 : ℝ)..T, hedgingValueKernel δ T := by
            refine intervalIntegral.integral_mono_on hT hint intervalIntegrable_const fun s hs ↦ ?_
            exact (strictMonoOn_hedgingValueKernel hδ).monotoneOn hs.1 hT hs.2
      _ = T * hedgingValueKernel δ T := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- In the frictionless limit $\delta \to \infty$, the value kernel $\mathcal{V}(\delta, t)$
converges pointwise to $t$ for every $0 \le t$. -/
theorem tendsto_hedgingValueKernel_atTop_left {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun δ ↦ hedgingValueKernel δ t) atTop (𝓝 t) := by
  have h_sqrt_tanh :
      Tendsto (fun δ : ℝ ↦ Real.sqrt (1 + δ) / δ * Real.tanh (Real.sqrt (1 + δ) * t))
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_sqrt_one_add_div_self_atTop ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
      have hth : 0 ≤ Real.tanh (Real.sqrt (1 + δ) * t) := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg (Real.sqrt_nonneg _) ht))
          (Real.cosh_pos _).le
      exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hδ.le) hth
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
      calc Real.sqrt (1 + δ) / δ * Real.tanh (Real.sqrt (1 + δ) * t)
          ≤ Real.sqrt (1 + δ) / δ * 1 :=
            mul_le_mul_of_nonneg_left (tanh_le_one _) (div_nonneg (Real.sqrt_nonneg _) hδ.le)
        _ = Real.sqrt (1 + δ) / δ := mul_one _
  have h_inv_cosh :
      Tendsto (fun δ : ℝ ↦ 2 * δ⁻¹ * (Real.cosh (Real.sqrt (1 + δ) * t))⁻¹) atTop (𝓝 0) := by
    have h2 : Tendsto (fun δ : ℝ ↦ 2 * δ⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
      positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
      have hcinv : (Real.cosh (Real.sqrt (1 + δ) * t))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (Real.one_le_cosh _)
      calc 2 * δ⁻¹ * (Real.cosh (Real.sqrt (1 + δ) * t))⁻¹
          ≤ 2 * δ⁻¹ * 1 := mul_le_mul_of_nonneg_left hcinv (by positivity)
        _ = 2 * δ⁻¹ := mul_one _
  have hnum : Tendsto
      (fun δ : ℝ ↦ t + (2 + t) * δ⁻¹ -
        (1 + t) * (Real.sqrt (1 + δ) / δ * Real.tanh (Real.sqrt (1 + δ) * t)) -
        2 * δ⁻¹ * (Real.cosh (Real.sqrt (1 + δ) * t))⁻¹)
      atTop (𝓝 (t + (2 + t) * 0 - (1 + t) * 0 - 0)) :=
    (((tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).sub
      (tendsto_const_nhds.mul h_sqrt_tanh)).sub h_inv_cosh)
  have hden : Tendsto
      (fun δ : ℝ ↦ (δ⁻¹ + (1 + t)) *
          (Real.sqrt (1 + δ) / δ * Real.tanh (Real.sqrt (1 + δ) * t)) +
        (1 + (δ ^ 2)⁻¹) + 2 * δ⁻¹ * (Real.cosh (Real.sqrt (1 + δ) * t))⁻¹)
      atTop (𝓝 ((0 + (1 + t)) * 0 + (1 + 0) + 0)) := by
    have hsq : Tendsto (fun δ : ℝ ↦ (δ ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa [inv_pow] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
    exact (((tendsto_inv_atTop_zero.add tendsto_const_nhds).mul h_sqrt_tanh).add
      (tendsto_const_nhds.add hsq)).add h_inv_cosh
  have hquot := hnum.div hden (by norm_num)
  have hlim_val : (t + (2 + t) * 0 - (1 + t) * 0 - 0) / ((0 + (1 + t)) * 0 + (1 + 0) + 0) = t := by
    ring
  rw [hlim_val] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
  dsimp only [Pi.div_apply]
  have hden_pos : 0 < hedgingValueKernelDenom δ t := hedgingValueKernelDenom_pos hδ ht
  rw [hedgingValueKernel_def, Real.tanh_eq_sinh_div_cosh]
  set D := hedgingValueKernelDenom δ t
  have hD_def : D = Real.sqrt (1 + δ) * (1 + δ + δ * t) * Real.sinh (Real.sqrt (1 + δ) * t) +
      (1 + δ ^ 2) * Real.cosh (Real.sqrt (1 + δ) * t) + 2 * δ := rfl
  set a := Real.sqrt (1 + δ)
  set x := a * t
  set S := Real.sinh x
  set C := Real.cosh x
  have hC : 0 < C := Real.cosh_pos x
  have ha2 : a ^ 2 = 1 + δ := Real.sq_sqrt (by linarith)
  have hnum_eq :
      (a * (S + a * (1 + δ + δ * t) * C) - D) / (δ ^ 2 * C) =
        t + (2 + t) * δ⁻¹ - (1 + t) * (a / δ * (S / C)) - 2 * δ⁻¹ * C⁻¹ := by
    rw [hD_def]
    field_simp [hδ.ne', hC.ne']
    linear_combination (1 + δ + δ * t) * C * ha2
  have hden_eq :
      D / (δ ^ 2 * C) =
        (δ⁻¹ + (1 + t)) * (a / δ * (S / C)) + (1 + (δ ^ 2)⁻¹) + 2 * δ⁻¹ * C⁻¹ := by
    rw [hD_def]
    field_simp [hδ.ne', hC.ne']
    ring
  rw [← hnum_eq, ← hden_eq]
  have hdc_ne : δ ^ 2 * C ≠ 0 := by positivity
  field_simp [hden_pos.ne', hdc_ne]

/-- In the frictionless limit $\delta \to \infty$, the integrated value kernel
$\int_0^T \mathcal{V}(\delta, s)\,ds$ converges to $T^2 / 2$ for $0 \le T$. -/
theorem tendsto_integral_hedgingValueKernel_atTop_left {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun δ ↦ ∫ s in (0 : ℝ)..T, hedgingValueKernel δ s) atTop (𝓝 (T ^ 2 / 2)) := by
  have hid_int : ∫ s in (0 : ℝ)..T, s = T ^ 2 / 2 := by
    have hderiv : ∀ s ∈ uIcc 0 T, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
      intro s _
      exact ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuous_id.intervalIntegrable 0 T)]
    ring
  rw [← hid_int]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun s : ℝ ↦ s)
    ?_ ?_ (continuous_id.intervalIntegrable 0 T) ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
    have hsub : uIoc 0 T ⊆ Ici 0 := by
      rw [uIoc_of_le hT]
      exact fun s hs ↦ hs.1.le
    exact ((continuousOn_hedgingValueKernel hδ).mono hsub).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
    refine Filter.Eventually.of_forall fun s hs ↦ ?_
    rw [uIoc_of_le hT] at hs
    rw [Real.norm_eq_abs, abs_of_nonneg (hedgingValueKernel_nonneg hδ hs.1.le)]
    exact hedgingValueKernel_le_self hδ hs.1.le
  · refine Filter.Eventually.of_forall fun s hs ↦ ?_
    rw [uIoc_of_le hT] at hs
    exact tendsto_hedgingValueKernel_atTop_left hs.1.le

/-- Long-horizon limit $\lim_{t \to \infty} \mathcal{V}(\delta, t) = \sqrt{1 + \delta} - 1$ for
fixed market depth $\delta > 0$. -/
theorem tendsto_hedgingValueKernel_atTop_right {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (hedgingValueKernel δ) atTop (𝓝 (Real.sqrt (1 + δ) - 1)) := by
  set a := Real.sqrt (1 + δ)
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hat : Tendsto (fun t : ℝ ↦ a * t) atTop atTop := tendsto_id.const_mul_atTop ha
  have hlin_top : Tendsto (fun t : ℝ ↦ 1 + δ + δ * t) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop hδ)
  have hlin_inv : Tendsto (fun t : ℝ ↦ (1 + δ + δ * t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlin_top
  have halin_inv : Tendsto (fun t : ℝ ↦ (a * (1 + δ + δ * t))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hlin_top.const_mul_atTop ha)
  have htanh : Tendsto (fun t : ℝ ↦ Real.tanh (a * t)) atTop (𝓝 1) :=
    tendsto_tanh_atTop.comp hat
  have hcosh_inv : Tendsto (fun t : ℝ ↦ (Real.cosh (a * t))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_cosh_atTop.comp hat
  have hnum : Tendsto
      (fun t : ℝ ↦ Real.tanh (a * t) * (1 + δ + δ * t)⁻¹ + a)
      atTop (𝓝 (1 * 0 + a)) :=
    (htanh.mul hlin_inv).add tendsto_const_nhds
  have hden : Tendsto
      (fun t : ℝ ↦ Real.tanh (a * t) + (1 + δ ^ 2) * (a * (1 + δ + δ * t))⁻¹ +
        2 * δ * (a * (1 + δ + δ * t))⁻¹ * (Real.cosh (a * t))⁻¹)
      atTop (𝓝 (1 + (1 + δ ^ 2) * 0 + 2 * δ * 0 * 0)) :=
    (htanh.add (tendsto_const_nhds.mul halin_inv)).add
      ((tendsto_const_nhds.mul halin_inv).mul hcosh_inv)
  have hquot := (hnum.div hden (by norm_num)).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hlim_val : (1 * 0 + a) / (1 + (1 + δ ^ 2) * 0 + 2 * δ * 0 * 0) - 1 = a - 1 := by ring
  rw [hlim_val] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [Pi.div_apply]
  rw [hedgingValueKernel_def, Real.tanh_eq_sinh_div_cosh]
  set D := hedgingValueKernelDenom δ t
  have hD_def : D = a * (1 + δ + δ * t) * Real.sinh (a * t) +
      (1 + δ ^ 2) * Real.cosh (a * t) + 2 * δ := rfl
  set x := a * t
  set S := Real.sinh x
  set C := Real.cosh x
  have hC : 0 < C := Real.cosh_pos x
  have hlin_pos : 0 < 1 + δ + δ * t := by positivity
  have hscale_ne : a * (1 + δ + δ * t) * C ≠ 0 := by positivity
  have hnum_eq :
      a * (S + a * (1 + δ + δ * t) * C) / (a * (1 + δ + δ * t) * C) =
        S / C * (1 + δ + δ * t)⁻¹ + a := by
    field_simp [ha.ne', hlin_pos.ne', hC.ne']
  have hden_eq :
      D / (a * (1 + δ + δ * t) * C) =
        S / C + (1 + δ ^ 2) * (a * (1 + δ + δ * t))⁻¹ +
          2 * δ * (a * (1 + δ + δ * t))⁻¹ * C⁻¹ := by
    rw [hD_def]
    field_simp [ha.ne', hlin_pos.ne', hC.ne']
  rw [← hnum_eq, ← hden_eq, div_div_div_cancel_right₀ hscale_ne]

/-- Long-horizon asymptotic growth rate of the optimal certainty equivalent: for $\delta > 0$ and
any initial mispricing $\theta \in \mathbb{R}$,
$$\lim_{T \to \infty} \frac{\frac{1}{2}\mathcal{V}(\delta, T)\theta^2 +
  \frac{1}{2}\int_0^T \mathcal{V}(\delta, t)\,dt}{T} = \frac{\sqrt{1 + \delta} - 1}{2}.$$ -/
theorem tendsto_certaintyEquivalentRate_atTop {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) :
    Tendsto
      (fun T ↦ ((1 / 2 : ℝ) * hedgingValueKernel δ T * θ ^ 2 +
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, hedgingValueKernel δ t) / T)
      atTop (𝓝 ((Real.sqrt (1 + δ) - 1) / 2)) := by
  have hterm1 : Tendsto (fun T : ℝ ↦ (1 / 2 : ℝ) * hedgingValueKernel δ T * θ ^ 2 * T⁻¹)
      atTop (𝓝 ((1 / 2 : ℝ) * (Real.sqrt (1 + δ) - 1) * θ ^ 2 * 0)) :=
    (((tendsto_const_nhds.mul (tendsto_hedgingValueKernel_atTop_right hδ)).mul
      tendsto_const_nhds).mul tendsto_inv_atTop_zero)
  have hterm2 : Tendsto
      (fun T : ℝ ↦ (1 / 2 : ℝ) * ((∫ t in (0 : ℝ)..T, hedgingValueKernel δ t) / T))
      atTop (𝓝 ((1 / 2 : ℝ) * (Real.sqrt (1 + δ) - 1))) :=
    tendsto_const_nhds.mul
      (tendsto_integral_div_atTop (continuousOn_hedgingValueKernel hδ)
        (tendsto_hedgingValueKernel_atTop_right hδ))
  have hsum := hterm1.add hterm2
  have hlim_val : (1 / 2 : ℝ) * (Real.sqrt (1 + δ) - 1) * θ ^ 2 * 0 +
      (1 / 2 : ℝ) * (Real.sqrt (1 + δ) - 1) = (Real.sqrt (1 + δ) - 1) / 2 := by
    ring
  rw [hlim_val] at hsum
  refine hsum.congr fun T ↦ ?_
  ring

/-! ### Feedback Trading-Rate Coefficients and Asymptotics -/

/-- Identity $x^{3/2} = x \sqrt{x}$ for $x \ge 0$. -/
theorem rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | hpos
  · rw [Real.zero_rpow (by norm_num), zero_mul]
  · have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [h32, Real.rpow_add hpos, Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- Identity $(1 + \delta)^{3/2} = (1 + \delta)\sqrt{1 + \delta}$ for $0 \le 1 + \delta$. -/
theorem one_add_rpow_three_halves {δ : ℝ} (hδ : 0 ≤ 1 + δ) :
    (1 + δ) ^ (3 / 2 : ℝ) = (1 + δ) * Real.sqrt (1 + δ) :=
  rpow_three_halves_eq_mul_sqrt hδ

/-- Numerator coefficient of the optimal feedback target position at remaining time $u = T - t$:
$$1 + \frac{1 - \delta}{(1 + \delta)^{3/2}} \tanh\!\left(\frac{\sqrt{1 + \delta}\,u}{2}\right)
  + \frac{\delta u}{1 + \delta}.$$ -/
noncomputable def feedbackNumerCoeff (δ u : ℝ) : ℝ :=
  1 + (1 - δ) / (1 + δ) ^ (3 / 2 : ℝ) * Real.tanh (Real.sqrt (1 + δ) * u / 2) +
    δ * u / (1 + δ)

/-- Unfolding equation for `feedbackNumerCoeff`. -/
theorem feedbackNumerCoeff_def (δ u : ℝ) :
    feedbackNumerCoeff δ u =
      1 + (1 - δ) / (1 + δ) ^ (3 / 2 : ℝ) * Real.tanh (Real.sqrt (1 + δ) * u / 2) +
        δ * u / (1 + δ) := by
  rfl

/-- Pointwise evaluation rule for `feedbackNumerCoeff`. -/
@[simp, grind =]
theorem feedbackNumerCoeff_apply (δ u : ℝ) :
    feedbackNumerCoeff δ u =
      1 + (1 - δ) / (1 + δ) ^ (3 / 2 : ℝ) * Real.tanh (Real.sqrt (1 + δ) * u / 2) +
        δ * u / (1 + δ) := by
  rfl

/-- At maturity ($u = 0$), `feedbackNumerCoeff δ 0 = 1`. -/
theorem feedbackNumerCoeff_zero (δ : ℝ) :
    feedbackNumerCoeff δ 0 = 1 := by
  simp [feedbackNumerCoeff]

/-- Denominator coefficient of the optimal feedback trading rate at remaining time $u = T - t$:
$$1 + \frac{\delta u}{1 + \delta} + \frac{\sqrt{1 + \delta}}{\sinh(\sqrt{1 + \delta}\,u)}
  + \frac{1 + \delta^2}{(1 + \delta)^{3/2}} \tanh\!\left(\frac{\sqrt{1 + \delta}\,u}{2}\right).$$ -/
noncomputable def feedbackDenomCoeff (δ u : ℝ) : ℝ :=
  1 + δ * u / (1 + δ) + Real.sqrt (1 + δ) / Real.sinh (Real.sqrt (1 + δ) * u) +
    (1 + δ ^ 2) / (1 + δ) ^ (3 / 2 : ℝ) * Real.tanh (Real.sqrt (1 + δ) * u / 2)

/-- Unfolding equation for `feedbackDenomCoeff`. -/
theorem feedbackDenomCoeff_def (δ u : ℝ) :
    feedbackDenomCoeff δ u =
      1 + δ * u / (1 + δ) + Real.sqrt (1 + δ) / Real.sinh (Real.sqrt (1 + δ) * u) +
        (1 + δ ^ 2) / (1 + δ) ^ (3 / 2 : ℝ) * Real.tanh (Real.sqrt (1 + δ) * u / 2) := by
  rfl

/-- Pointwise evaluation rule for `feedbackDenomCoeff`. -/
@[simp, grind =]
theorem feedbackDenomCoeff_apply (δ u : ℝ) :
    feedbackDenomCoeff δ u =
      1 + δ * u / (1 + δ) + Real.sqrt (1 + δ) / Real.sinh (Real.sqrt (1 + δ) * u) +
        (1 + δ ^ 2) / (1 + δ) ^ (3 / 2 : ℝ) * Real.tanh (Real.sqrt (1 + δ) * u / 2) := by
  rfl

/-- Optimal feedback trading rate at remaining horizon $u = T - t$, mispricing $y = \mu - S_t$,
and current share position $\Phi$. -/
noncomputable def feedbackRate (δ u y Φ : ℝ) : ℝ :=
  δ * (feedbackNumerCoeff δ u * y - Φ) / feedbackDenomCoeff δ u

/-- Unfolding equation for `feedbackRate`. -/
theorem feedbackRate_def (δ u y Φ : ℝ) :
    feedbackRate δ u y Φ = δ * (feedbackNumerCoeff δ u * y - Φ) / feedbackDenomCoeff δ u := by
  rfl

/-- Pointwise evaluation rule for `feedbackRate`. -/
@[simp, grind =]
theorem feedbackRate_apply (δ u y Φ : ℝ) :
    feedbackRate δ u y Φ = δ * (feedbackNumerCoeff δ u * y - Φ) / feedbackDenomCoeff δ u := by
  rfl

/-- Hyperbolic denominator-clearing identity for `feedbackNumerCoeff` (`0 < δ`). -/
theorem feedbackNumerCoeff_mul_sinh {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    feedbackNumerCoeff δ u * ((1 + δ) * Real.sqrt (1 + δ) * Real.sinh (Real.sqrt (1 + δ) * u)) =
      (1 + δ + δ * u) * Real.sqrt (1 + δ) * Real.sinh (Real.sqrt (1 + δ) * u) +
        (1 - δ) * (Real.cosh (Real.sqrt (1 + δ) * u) - 1) := by
  have h1 : 0 < 1 + δ := by linarith
  have ha : 0 < Real.sqrt (1 + δ) := Real.sqrt_pos.mpr h1
  rw [feedbackNumerCoeff_def, one_add_rpow_three_halves h1.le]
  have hth := tanh_half_mul_sinh (Real.sqrt (1 + δ) * u)
  field_simp [h1.ne', ha.ne']
  linear_combination (1 - δ) * hth

/-- Exact hyperbolic denominator-clearing identity relating `feedbackDenomCoeff` and
`hedgingValueKernelDenom` for `0 < δ` and `u ≠ 0`. -/
theorem feedbackDenomCoeff_mul_sinh {δ u : ℝ} (hδ : 0 < δ) (hu : u ≠ 0) :
    feedbackDenomCoeff δ u * ((1 + δ) * Real.sqrt (1 + δ) * Real.sinh (Real.sqrt (1 + δ) * u)) =
      hedgingValueKernelDenom δ u := by
  have h1 : 0 < 1 + δ := by linarith
  rw [feedbackDenomCoeff_def, hedgingValueKernelDenom_def, one_add_rpow_three_halves h1.le]
  set a := Real.sqrt (1 + δ)
  set x := a * u
  have ha : 0 < a := Real.sqrt_pos.mpr h1
  have ha2 : a ^ 2 = 1 + δ := Real.sq_sqrt h1.le
  have hth := tanh_half_mul_sinh x
  set S := Real.sinh x
  set C := Real.cosh x
  set Th := Real.tanh (x / 2)
  have hs : S ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero ha.ne' hu)
  field_simp [h1.ne', ha.ne', hs]
  linear_combination (1 + δ) * ha2 + (1 + δ ^ 2) * hth

/-- Strict positivity of `feedbackDenomCoeff δ u` for `0 < δ` and `0 < u`. -/
theorem feedbackDenomCoeff_pos {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u) :
    0 < feedbackDenomCoeff δ u := by
  have h1 : 0 < 1 + δ := by linarith
  have ha : 0 < Real.sqrt (1 + δ) := Real.sqrt_pos.mpr h1
  have hs : 0 < Real.sinh (Real.sqrt (1 + δ) * u) :=
    Real.sinh_pos_iff.mpr (mul_pos ha hu)
  have hfac : 0 < (1 + δ) * Real.sqrt (1 + δ) * Real.sinh (Real.sqrt (1 + δ) * u) := by positivity
  have hprod : 0 < feedbackDenomCoeff δ u *
      ((1 + δ) * Real.sqrt (1 + δ) * Real.sinh (Real.sqrt (1 + δ) * u)) := by
    rw [feedbackDenomCoeff_mul_sinh hδ hu.ne']
    exact hedgingValueKernelDenom_pos hδ hu.le
  exact pos_of_mul_pos_left hprod hfac.le

/-- Nonvanishing of `feedbackDenomCoeff δ u` for `0 < δ` and `0 < u`. -/
theorem feedbackDenomCoeff_ne_zero {δ u : ℝ} (hδ : 0 < δ) (hu : 0 < u) :
    feedbackDenomCoeff δ u ≠ 0 :=
  (feedbackDenomCoeff_pos hδ hu).ne'

/-- Smoothness (`C^∞`) of `feedbackNumerCoeff δ` on all of `ℝ`. -/
theorem contDiff_feedbackNumerCoeff (δ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (feedbackNumerCoeff δ) := by
  unfold feedbackNumerCoeff
  have hth : ContDiff ℝ n (fun u : ℝ ↦ Real.tanh (Real.sqrt (1 + δ) * u / 2)) := by
    have hsinh : ContDiff ℝ n (fun u : ℝ ↦ Real.sinh (Real.sqrt (1 + δ) * u / 2)) := by fun_prop
    have hcosh : ContDiff ℝ n (fun u : ℝ ↦ Real.cosh (Real.sqrt (1 + δ) * u / 2)) := by fun_prop
    have heq : (fun u : ℝ ↦ Real.tanh (Real.sqrt (1 + δ) * u / 2)) =
        fun u : ℝ ↦ Real.sinh (Real.sqrt (1 + δ) * u / 2) /
          Real.cosh (Real.sqrt (1 + δ) * u / 2) := by
      ext u
      exact Real.tanh_eq_sinh_div_cosh _
    rw [heq]
    exact hsinh.div hcosh fun u ↦ (Real.cosh_pos _).ne'
  have hlin : ContDiff ℝ n (fun u : ℝ ↦ δ * u / (1 + δ)) := by fun_prop
  exact (contDiff_const.add (contDiff_const.mul hth)).add hlin

/-- Continuity of `feedbackNumerCoeff δ` on `(0, ∞)`. -/
theorem continuousOn_feedbackNumerCoeff (δ : ℝ) :
    ContinuousOn (feedbackNumerCoeff δ) (Ioi 0) :=
  (contDiff_feedbackNumerCoeff δ (n := 0)).continuous.continuousOn

/-- Smoothness (`C^∞`) of `feedbackDenomCoeff δ` on `(0, ∞)` for `0 < δ`. -/
theorem contDiffOn_feedbackDenomCoeff {δ : ℝ} (hδ : 0 < δ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (feedbackDenomCoeff δ) (Ioi 0) := by
  intro u hu
  rw [mem_Ioi] at hu
  unfold feedbackDenomCoeff
  have ha : 0 < Real.sqrt (1 + δ) := Real.sqrt_pos.mpr (by linarith)
  have hs_ne : Real.sinh (Real.sqrt (1 + δ) * u) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos ha hu)).ne'
  have hlin : ContDiffAt ℝ n (fun v : ℝ ↦ 1 + δ * v / (1 + δ)) u := by fun_prop
  have hinv_sinh : ContDiffAt ℝ n
      (fun v : ℝ ↦ Real.sqrt (1 + δ) / Real.sinh (Real.sqrt (1 + δ) * v)) u :=
    contDiffAt_const.div (by fun_prop) hs_ne
  have hth : ContDiffAt ℝ n (fun v : ℝ ↦ Real.tanh (Real.sqrt (1 + δ) * v / 2)) u := by
    have heq : (fun v : ℝ ↦ Real.tanh (Real.sqrt (1 + δ) * v / 2)) =
        fun v : ℝ ↦ Real.sinh (Real.sqrt (1 + δ) * v / 2) /
          Real.cosh (Real.sqrt (1 + δ) * v / 2) := by
      ext v
      exact Real.tanh_eq_sinh_div_cosh _
    rw [heq]
    exact ContDiffAt.div (by fun_prop) (by fun_prop) (Real.cosh_pos _).ne'
  exact ((hlin.add hinv_sinh).add (contDiffAt_const.mul hth)).contDiffWithinAt

/-- Continuity of `feedbackDenomCoeff δ` on `(0, ∞)` for `0 < δ`. -/
theorem continuousOn_feedbackDenomCoeff {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (feedbackDenomCoeff δ) (Ioi 0) :=
  (contDiffOn_feedbackDenomCoeff hδ (n := 0)).continuousOn

/-- In the frictionless limit $\delta \to \infty$, the target-position numerator coefficient
`feedbackNumerCoeff δ u` converges to $1 + u$ for $0 \le u$. -/
theorem tendsto_feedbackNumerCoeff_atTop_left {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun δ ↦ feedbackNumerCoeff δ u) atTop (𝓝 (1 + u)) := by
  have hmid : Tendsto
      (fun δ : ℝ ↦ (1 - δ) / (1 + δ) ^ (3 / 2 : ℝ) * Real.tanh (Real.sqrt (1 + δ) * u / 2))
      atTop (𝓝 0) := by
    have hinv_sqrt : Tendsto (fun δ : ℝ ↦ (Real.sqrt (1 + δ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_sqrt_one_add_atTop
    have hneg_inv_sqrt : Tendsto (fun δ : ℝ ↦ -(Real.sqrt (1 + δ))⁻¹) atTop (𝓝 0) := by
      simpa using hinv_sqrt.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg_inv_sqrt hinv_sqrt ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with δ hδ
      have h1 : 0 < 1 + δ := by linarith
      have ha : 0 < Real.sqrt (1 + δ) := Real.sqrt_pos.mpr h1
      rw [one_add_rpow_three_halves h1.le]
      have hth_le : Real.tanh (Real.sqrt (1 + δ) * u / 2) ≤ 1 := tanh_le_one _
      have hcoef_neg : (1 - δ) / ((1 + δ) * Real.sqrt (1 + δ)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have h1_le : -1 ≤ (1 - δ) / (1 + δ) := by
        rw [le_div_iff₀ h1]
        linarith
      calc -(Real.sqrt (1 + δ))⁻¹
          = -1 / Real.sqrt (1 + δ) := by ring
        _ ≤ ((1 - δ) / (1 + δ)) / Real.sqrt (1 + δ) :=
            div_le_div_of_nonneg_right h1_le ha.le
        _ = (1 - δ) / ((1 + δ) * Real.sqrt (1 + δ)) * 1 := by
            rw [div_div, mul_one]
        _ ≤ (1 - δ) / ((1 + δ) * Real.sqrt (1 + δ)) * Real.tanh (Real.sqrt (1 + δ) * u / 2) :=
            mul_le_mul_of_nonpos_left hth_le hcoef_neg
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with δ hδ
      have h1 : 0 < 1 + δ := by linarith
      rw [one_add_rpow_three_halves h1.le]
      have hth_nn : 0 ≤ Real.tanh (Real.sqrt (1 + δ) * u / 2) :=
        tanh_half_nonneg (mul_nonneg (Real.sqrt_nonneg _) hu)
      have hcoef_neg : (1 - δ) / ((1 + δ) * Real.sqrt (1 + δ)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have hprod_le : (1 - δ) / ((1 + δ) * Real.sqrt (1 + δ)) *
          Real.tanh (Real.sqrt (1 + δ) * u / 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hcoef_neg hth_nn
      exact hprod_le.trans (by positivity)
  have hlin : Tendsto (fun δ : ℝ ↦ δ * u / (1 + δ)) atTop (𝓝 u) := by
    have hlim : Tendsto (fun δ : ℝ ↦ u / (δ⁻¹ + 1)) atTop (𝓝 (u / (0 + 1))) :=
      tendsto_const_nhds.div (tendsto_inv_atTop_zero.add tendsto_const_nhds) (by norm_num)
    simp only [zero_add, div_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
    have h1 : 1 + δ ≠ 0 := by linarith
    field_simp [hδ.ne', h1]
  have hsum := ((tendsto_const_nhds (x := (1 : ℝ))).add hmid).add hlin
  simpa [feedbackNumerCoeff_def] using hsum

/-- Asymptotic $\sqrt{\delta}$ scaling of `feedbackDenomCoeff δ u` as $\delta \to \infty$ for
remaining horizon $0 < u$. -/
theorem tendsto_feedbackDenomCoeff_div_sqrt_atTop_left {u : ℝ} (hu : 0 < u) :
    Tendsto (fun δ ↦ feedbackDenomCoeff δ u / Real.sqrt δ) atTop (𝓝 1) := by
  have hinv_sqrt : Tendsto (fun δ : ℝ ↦ (Real.sqrt δ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hlin : Tendsto (fun δ : ℝ ↦ (1 + δ * u / (1 + δ)) / Real.sqrt δ) atTop (𝓝 0) := by
    have hnum : Tendsto (fun δ : ℝ ↦ 1 + δ * u / (1 + δ)) atTop (𝓝 (1 + u)) := by
      have hu0 : Tendsto (fun δ : ℝ ↦ u / (δ⁻¹ + 1)) atTop (𝓝 (u / (0 + 1))) :=
        tendsto_const_nhds.div (tendsto_inv_atTop_zero.add tendsto_const_nhds) (by norm_num)
      simp only [zero_add, div_one] at hu0
      refine tendsto_const_nhds.add (hu0.congr' ?_)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
      have h1 : 1 + δ ≠ 0 := by linarith
      field_simp [hδ.ne', h1]
    simpa [div_eq_mul_inv] using hnum.mul hinv_sqrt
  have hsinh_term : Tendsto
      (fun δ : ℝ ↦ Real.sqrt (1 + δ) / Real.sinh (Real.sqrt (1 + δ) * u) / Real.sqrt δ)
      atTop (𝓝 0) := by
    have hub : Tendsto (fun δ : ℝ ↦ (u * Real.sqrt δ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.const_mul_atTop hu)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
      have hs : 0 < Real.sinh (Real.sqrt (1 + δ) * u) :=
        Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr (by linarith)) hu)
      positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
      have ha : 0 < Real.sqrt (1 + δ) := Real.sqrt_pos.mpr (by linarith)
      have hs_ge : Real.sqrt (1 + δ) * u ≤ Real.sinh (Real.sqrt (1 + δ) * u) :=
        Real.self_le_sinh_iff.mpr (mul_pos ha hu).le
      have hquot_le : Real.sqrt (1 + δ) / Real.sinh (Real.sqrt (1 + δ) * u) ≤ u⁻¹ := by
        rw [div_le_iff₀ (Real.sinh_pos_iff.mpr (mul_pos ha hu))]
        calc Real.sqrt (1 + δ)
            = u⁻¹ * (Real.sqrt (1 + δ) * u) := by field_simp [hu.ne']
          _ ≤ u⁻¹ * Real.sinh (Real.sqrt (1 + δ) * u) :=
              mul_le_mul_of_nonneg_left hs_ge (inv_nonneg.mpr hu.le)
      calc Real.sqrt (1 + δ) / Real.sinh (Real.sqrt (1 + δ) * u) / Real.sqrt δ
          ≤ u⁻¹ / Real.sqrt δ := div_le_div_of_nonneg_right hquot_le (Real.sqrt_nonneg _)
        _ = (u * Real.sqrt δ)⁻¹ := by rw [div_eq_mul_inv, mul_inv]
  have htanh_arg : Tendsto (fun δ : ℝ ↦ Real.sqrt (1 + δ) * u / 2) atTop atTop :=
    (tendsto_sqrt_one_add_atTop.atTop_mul_const hu).atTop_div_const (by norm_num)
  have htanh : Tendsto (fun δ : ℝ ↦ Real.tanh (Real.sqrt (1 + δ) * u / 2)) atTop (𝓝 1) :=
    tendsto_tanh_atTop.comp htanh_arg
  have hrat : Tendsto (fun δ : ℝ ↦ (1 + δ ^ 2) / ((1 + δ) ^ (3 / 2 : ℝ) * Real.sqrt δ))
      atTop (𝓝 1) := by
    have hzi : Tendsto (fun δ : ℝ ↦ δ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hzi1 : Tendsto (fun δ : ℝ ↦ δ⁻¹ + 1) atTop (𝓝 (0 + 1)) := hzi.add tendsto_const_nhds
    have haux : Tendsto (fun δ : ℝ ↦ ((δ ^ 2)⁻¹ + 1) / ((δ⁻¹ + 1) * Real.sqrt (δ⁻¹ + 1)))
        atTop (𝓝 ((0 + 1) / ((0 + 1) * Real.sqrt (0 + 1)))) := by
      have hsq : Tendsto (fun δ : ℝ ↦ (δ ^ 2)⁻¹) atTop (𝓝 0) := by
        simpa [inv_pow] using hzi.pow 2
      exact (hsq.add tendsto_const_nhds).div
        (hzi1.mul ((Real.continuous_sqrt.tendsto _).comp hzi1)) (by simp)
    simp only [zero_add, Real.sqrt_one, mul_one, div_one] at haux
    refine haux.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
    have h1 : 0 < 1 + δ := by linarith
    have hsqrt_prod : (1 + δ) * Real.sqrt (1 + δ) * Real.sqrt δ =
        (1 + δ) * Real.sqrt (δ⁻¹ + 1) * δ := by
      have hp : Real.sqrt (δ⁻¹ + 1) * Real.sqrt δ = Real.sqrt (1 + δ) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp [hδ.ne']
      calc (1 + δ) * Real.sqrt (1 + δ) * Real.sqrt δ
          = (1 + δ) * (Real.sqrt (δ⁻¹ + 1) * Real.sqrt δ) * Real.sqrt δ := by rw [hp]
        _ = (1 + δ) * Real.sqrt (δ⁻¹ + 1) * (Real.sqrt δ * Real.sqrt δ) := by ring
        _ = (1 + δ) * Real.sqrt (δ⁻¹ + 1) * δ := by rw [Real.mul_self_sqrt hδ.le]
    rw [one_add_rpow_three_halves h1.le, hsqrt_prod]
    set s := Real.sqrt (δ⁻¹ + 1)
    have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hd_inv : δ⁻¹ + 1 ≠ 0 := by positivity
    field_simp [hδ.ne', h1.ne', hd_inv, hs_ne]
  have hmain := ((hlin.add hsinh_term).add (hrat.mul htanh))
  have hlim_val : (0 : ℝ) + 0 + 1 * 1 = 1 := by ring
  rw [hlim_val] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
  rw [feedbackDenomCoeff_def]
  have hsq_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  have hrp_ne : (1 + δ) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
  field_simp [hsq_ne, hrp_ne]

end Papers.arxiv_2509_25472
