module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Al Zareef, Ahmad El Hajj, Hassan
   Ibrahim, Antoine Zurek, "Convergence of a semi-explicit scheme for a one dimensional periodic
   nonlocal eikonal equation modeling dislocation dynamics", arXiv:2501.18428,
   https://arxiv.org/abs/2501.18428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Truncated Entropy Density and Discrete Entropy Scaling Inequalities

This module formalizes the raw entropy density `rawEntropyG` (`x ↦ x * log x`) and the truncated
nonnegative entropy density `entropyF` (`x ↦ x * log x + e⁻¹` for `x ≥ e⁻¹`, `0` otherwise),
together with the scaling and weighted finite-sum convexity inequalities used in the discrete
gradient entropy estimate.

## Main declarations

* `rawEntropyG`: raw entropy density `x ↦ x * log x` (`\label{1.defg}`).
* `entropyF`: truncated nonnegative entropy density (`\label{1.deff}`), with
  `continuous_entropyF`, `monotone_entropyF`, `monotoneOn_entropyF`, `convexOn_entropyF`, and
  `entropyF_mul_le`.
* `entropyScalingG`: explicit nonnegative scaling function for `entropyF`, with
  `entropyScalingG_nonneg`, `entropyF_div_ge`, `abs_sub_entropyScalingG_le`, and
  `exists_entropyScaling_bounds` (`\label{technical}`).
* `entropyF_sum_mul_le`: weighted finite-sum convexity inequality for `entropyF`
  (`\label{convexity inequality of f}`).

## Source correspondence

`main.tex` (`arXiv:2501.18428`):
* `\label{1.defg}`: `rawEntropyG`, `rawEntropyG_def`.
* `\label{1.deff}`: `entropyF`, `entropyF_def`, `entropyF_nonneg`, `continuous_entropyF`,
  `monotone_entropyF`, `monotoneOn_entropyF`, `convexOn_entropyF`.
* `\label{lem.fpartial}` (multiplicative scaling step): `entropyF_mul_le`.
* `\label{technical}`: `entropyScalingG`, `entropyScalingG_nonneg`, `entropyF_div_ge`,
  `abs_sub_entropyScalingG_le`, `exists_entropyScaling_bounds`.
* `\label{convexity inequality of f}`: `entropyF_sum_mul_le`.

## Formalization notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2501_18428

/-- Raw entropy density `g(x) = x * log x` (`\label{1.defg}`). -/
noncomputable def rawEntropyG (x : ℝ) : ℝ := x * Real.log x

/-- Definitional unfolding of `rawEntropyG`. -/
theorem rawEntropyG_def : rawEntropyG = fun x : ℝ ↦ x * Real.log x := by rfl

@[simp, grind =]
theorem rawEntropyG_apply (x : ℝ) : rawEntropyG x = x * Real.log x := by rfl

/-! ### Truncated entropy density `entropyF` -/

/-- Truncated nonnegative entropy density `f(x) = x log x + e⁻¹` for `x ≥ e⁻¹` and `0` otherwise. -/
noncomputable def entropyF (x : ℝ) : ℝ :=
  if (Real.exp 1)⁻¹ ≤ x then x * Real.log x + (Real.exp 1)⁻¹ else 0

/-- Definitional unfolding of `entropyF`. -/
theorem entropyF_def : entropyF =
    fun x : ℝ ↦ if (Real.exp 1)⁻¹ ≤ x then x * Real.log x + (Real.exp 1)⁻¹ else 0 := by
  rfl

@[simp, grind =]
theorem entropyF_of_ge {x : ℝ} (hx : (Real.exp 1)⁻¹ ≤ x) :
    entropyF x = x * Real.log x + (Real.exp 1)⁻¹ := by
  simp [entropyF, hx]

theorem entropyF_of_le {x : ℝ} (hx : x ≤ (Real.exp 1)⁻¹) : entropyF x = 0 := by
  rcases hx.eq_or_lt with rfl | hlt
  · simp [entropyF, Real.log_inv, Real.log_exp]
  · simp [entropyF, not_le.2 hlt]

@[simp, grind =]
theorem entropyF_zero : entropyF 0 = 0 :=
  entropyF_of_le (inv_nonneg.2 (Real.exp_pos 1).le)

@[grind =]
theorem entropyF_inv_exp : entropyF (Real.exp 1)⁻¹ = 0 :=
  entropyF_of_le le_rfl

@[simp, grind =]
theorem entropyF_one : entropyF 1 = (Real.exp 1)⁻¹ := by
  have hle : (Real.exp 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one)
  simp [entropyF_of_ge hle]

/-- Nonnegativity of `entropyF` on all of `ℝ`. -/
theorem entropyF_nonneg (x : ℝ) : 0 ≤ entropyF x := by
  by_cases hx : (Real.exp 1)⁻¹ ≤ x
  · rw [entropyF_of_ge hx]
    have hxpos : 0 < x := (inv_pos.2 (Real.exp_pos 1)).trans_le hx
    have hex : 0 < Real.exp 1 * x := mul_pos (Real.exp_pos 1) hxpos
    have hineq : 1 - (Real.exp 1 * x)⁻¹ ≤ Real.log (Real.exp 1 * x) := by
      have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 hex)
      rw [Real.log_inv] at h2
      linarith
    have hmul := mul_le_mul_of_nonneg_left hineq hxpos.le
    rw [Real.log_mul (Real.exp_ne_zero 1) hxpos.ne', Real.log_exp] at hmul
    have hcancel : x * (Real.exp 1 * x)⁻¹ = (Real.exp 1)⁻¹ := by
      field_simp [hxpos.ne', Real.exp_ne_zero 1]
    linarith
  · rw [entropyF_of_le (not_le.1 hx).le]

private lemma entropyF_deriv_on_Ici {x : ℝ} (hx : (Real.exp 1)⁻¹ < x) :
    HasDerivAt entropyF (Real.log x + 1) x := by
  have hx0 : 0 < x := (inv_pos.2 (Real.exp_pos 1)).trans hx
  have hev : entropyF =ᶠ[𝓝 x] fun t ↦ t * Real.log t + (Real.exp 1)⁻¹ := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact entropyF_of_ge ht.le
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hd := ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')).add_const (Real.exp 1)⁻¹
  simpa [mul_inv_cancel₀ hx0.ne', add_comm] using hd

private lemma entropyF_deriv_on_Iio {x : ℝ} (hx : x < (Real.exp 1)⁻¹) :
    HasDerivAt entropyF 0 x := by
  have hev : entropyF =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hx] with t ht
    exact entropyF_of_le ht.le
  exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

/-- Global continuity of `entropyF`. -/
@[fun_prop]
theorem continuous_entropyF : Continuous entropyF := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x (Real.exp 1)⁻¹ with hlt | rfl | hgt
  · exact (entropyF_deriv_on_Iio hlt).continuousAt
  · rw [ContinuousAt, entropyF_inv_exp]
    have hcont_r : ContinuousAt (fun t ↦ t * Real.log t + (Real.exp 1)⁻¹) (Real.exp 1)⁻¹ := by
      have hpos : (Real.exp 1)⁻¹ ≠ 0 := inv_ne_zero (Real.exp_ne_zero 1)
      exact (continuousAt_id.mul (Real.continuousAt_log hpos)).add continuousAt_const
    have hval : (Real.exp 1)⁻¹ * Real.log (Real.exp 1)⁻¹ + (Real.exp 1)⁻¹ = 0 := by
      simp [Real.log_inv, Real.log_exp]
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhds_nhds.1 hcont_r ε hε
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    by_cases hle : (Real.exp 1)⁻¹ ≤ t
    · rw [entropyF_of_ge hle, ← hval]
      exact hclose ht
    · rw [entropyF_of_le (not_le.1 hle).le, dist_self]
      exact hε
  · exact (entropyF_deriv_on_Ici hgt).continuousAt

/-- Monotonicity of `entropyF` on all of `ℝ`. -/
theorem monotone_entropyF : Monotone entropyF := by
  intro a b hab
  by_cases ha : (Real.exp 1)⁻¹ ≤ a
  · have hmono : MonotoneOn entropyF (Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b) continuous_entropyF.continuousOn ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (entropyF_deriv_on_Ici (ha.trans_lt hx.1)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hgt : (Real.exp 1)⁻¹ < x := ha.trans_lt hx.1
        rw [(entropyF_deriv_on_Ici hgt).deriv]
        have hlog : -1 ≤ Real.log x := by
          rw [← Real.log_exp (-1), Real.exp_neg]
          exact Real.log_le_log (inv_pos.2 (Real.exp_pos 1)) hgt.le
        linarith
    exact hmono (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  · rw [entropyF_of_le (not_le.1 ha).le]
    exact entropyF_nonneg b

/-- Monotonicity of `entropyF` on `[0, ∞)`. -/
theorem monotoneOn_entropyF : MonotoneOn entropyF (Ici 0) :=
  monotone_entropyF.monotoneOn _

private lemma hasDerivAt_entropyF_all (x : ℝ) :
    HasDerivAt entropyF (if (Real.exp 1)⁻¹ ≤ x then Real.log x + 1 else 0) x := by
  rcases lt_trichotomy x (Real.exp 1)⁻¹ with hlt | rfl | hgt
  · simp only [not_le.2 hlt, ↓reduceIte]
    exact entropyF_deriv_on_Iio hlt
  · simp only [le_rfl, ↓reduceIte, Real.log_inv, Real.log_exp, neg_add_cancel]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hd_r : HasDerivAt (fun t ↦ t * Real.log t + (Real.exp 1)⁻¹) 0 (Real.exp 1)⁻¹ := by
      have hpos : (Real.exp 1)⁻¹ ≠ 0 := inv_ne_zero (Real.exp_ne_zero 1)
      have h := ((hasDerivAt_id (Real.exp 1)⁻¹).mul (Real.hasDerivAt_log hpos)).add_const
        (Real.exp 1)⁻¹
      simpa [Real.log_inv, Real.log_exp, mul_inv_cancel₀ hpos] using h
    have ht_r := hasDerivAt_iff_tendsto_slope_zero.1 hd_r
    rw [Metric.tendsto_nhdsWithin_nhds] at ht_r ⊢
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := ht_r ε hε
    refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
    by_cases hle : (Real.exp 1)⁻¹ ≤ (Real.exp 1)⁻¹ + t
    · have hval : (Real.exp 1)⁻¹ * Real.log (Real.exp 1)⁻¹ + (Real.exp 1)⁻¹ = 0 := by
        simp [Real.log_inv, Real.log_exp]
      rw [entropyF_of_ge hle, entropyF_inv_exp]
      simpa only [hval] using hclose ht hdist
    · rw [entropyF_of_le (not_le.1 hle).le, entropyF_inv_exp, sub_self, smul_zero, dist_self]
      exact hε
  · simp only [hgt.le, ↓reduceIte]
    exact entropyF_deriv_on_Ici hgt

/-- Global convexity of `entropyF` on `ℝ`. -/
theorem convexOn_univ_entropyF : ConvexOn ℝ univ entropyF := by
  refine Monotone.convexOn_univ_of_deriv (fun x ↦ (hasDerivAt_entropyF_all x).differentiableAt) ?_
  intro a b hab
  rw [(hasDerivAt_entropyF_all a).deriv, (hasDerivAt_entropyF_all b).deriv]
  by_cases ha : (Real.exp 1)⁻¹ ≤ a
  · have hb : (Real.exp 1)⁻¹ ≤ b := ha.trans hab
    simp only [ha, hb, ↓reduceIte]
    have ha0 : 0 < a := (inv_pos.2 (Real.exp_pos 1)).trans_le ha
    linarith [Real.log_le_log ha0 hab]
  · simp only [ha, ↓reduceIte]
    by_cases hb : (Real.exp 1)⁻¹ ≤ b
    · simp only [hb, ↓reduceIte]
      have hlog : -1 ≤ Real.log b := by
        rw [← Real.log_exp (-1), Real.exp_neg]
        exact Real.log_le_log (inv_pos.2 (Real.exp_pos 1)) hb
      linarith
    · simp only [hb, ↓reduceIte, le_rfl]

/-- Convexity of `entropyF` on `[0, ∞)`. -/
theorem convexOn_entropyF : ConvexOn ℝ (Ici 0) entropyF :=
  convexOn_univ_entropyF.subset (subset_univ _) (convex_Ici 0)

/-- Submultiplicative-type upper bound `f(γ θ) ≤ γ f(θ) + θ f(γ)` for `γ ≥ 1` and `θ ≥ 0`. -/
theorem entropyF_mul_le {γ θ : ℝ} (hγ : 1 ≤ γ) (hθ : 0 ≤ θ) :
    entropyF (γ * θ) ≤ γ * entropyF θ + θ * entropyF γ := by
  have hγpos : 0 < γ := zero_lt_one.trans_le hγ
  have heinv_le1 : (Real.exp 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one)
  have hγe : (Real.exp 1)⁻¹ ≤ γ := heinv_le1.trans hγ
  by_cases hgt : (Real.exp 1)⁻¹ ≤ γ * θ
  · have hθpos : 0 < θ := by
      by_contra! hle
      have h0 : γ * θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hγpos.le hle
      linarith [inv_pos.2 (Real.exp_pos 1)]
    rw [entropyF_of_ge hgt, entropyF_of_ge hγe, Real.log_mul hγpos.ne' hθpos.ne']
    by_cases hθe : (Real.exp 1)⁻¹ ≤ θ
    · rw [entropyF_of_ge hθe]
      have h1 : (Real.exp 1)⁻¹ ≤ γ * (Real.exp 1)⁻¹ :=
        le_mul_of_one_le_left (inv_nonneg.2 (Real.exp_pos 1).le) hγ
      have h2 : 0 ≤ θ * (Real.exp 1)⁻¹ := mul_nonneg hθ (inv_nonneg.2 (Real.exp_pos 1).le)
      linarith
    · rw [entropyF_of_le (not_le.1 hθe).le, mul_zero, zero_add]
      have hlogθ : Real.log θ ≤ -1 := by
        rw [← Real.log_exp (-1), Real.exp_neg]
        exact Real.log_le_log hθpos (not_le.1 hθe).le
      have h1 : γ * θ * Real.log θ ≤ γ * θ * (-1) :=
        mul_le_mul_of_nonneg_left hlogθ (mul_nonneg hγpos.le hθ)
      have h2 : 0 ≤ θ * (Real.exp 1)⁻¹ := mul_nonneg hθ (inv_nonneg.2 (Real.exp_pos 1).le)
      linarith
  · rw [entropyF_of_le (not_le.1 hgt).le]
    exact add_nonneg (mul_nonneg hγpos.le (entropyF_nonneg θ))
      (mul_nonneg hθ (entropyF_nonneg γ))

/-! ### Scaling function `entropyScalingG` and Lemmas 3–4 -/

/-- Explicit nonnegative scaling function `g(θ, γ)` for the entropy scaling inequality
`f(θ / γ) ≥ (1 / γ) f(θ) - (1 / γ) g(θ, γ) log γ`. -/
noncomputable def entropyScalingG (θ γ : ℝ) : ℝ :=
  if γ = 1 then
    max θ 0
  else if 1 < γ then
    if (Real.exp 1)⁻¹ * γ ≤ θ then θ
    else if (Real.exp 1)⁻¹ ≤ θ then (θ * Real.log θ + (Real.exp 1)⁻¹) / Real.log γ
    else 0
  else if 0 < γ then
    if (Real.exp 1)⁻¹ ≤ θ then θ - (1 - γ) / (Real.exp 1 * (-Real.log γ))
    else if (Real.exp 1)⁻¹ * γ ≤ θ then (γ * entropyF (θ / γ)) / (-Real.log γ)
    else 0
  else 0

/-- Definitional unfolding of `entropyScalingG`. -/
theorem entropyScalingG_def : entropyScalingG = fun θ γ : ℝ ↦
    if γ = 1 then max θ 0
    else if 1 < γ then
      if (Real.exp 1)⁻¹ * γ ≤ θ then θ
      else if (Real.exp 1)⁻¹ ≤ θ then (θ * Real.log θ + (Real.exp 1)⁻¹) / Real.log γ
      else 0
    else if 0 < γ then
      if (Real.exp 1)⁻¹ ≤ θ then θ - (1 - γ) / (Real.exp 1 * (-Real.log γ))
      else if (Real.exp 1)⁻¹ * γ ≤ θ then (γ * entropyF (θ / γ)) / (-Real.log γ)
      else 0
    else 0 := by
  rfl

private lemma one_sub_lt_neg_log {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    1 - γ < -Real.log γ := by
  have h := Real.log_lt_sub_one_of_pos hγ0 hγ1.ne
  linarith

private lemma sub_one_div_log_mono {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (a - 1) / Real.log a ≤ (b - 1) / Real.log b := by
  have hfun : MonotoneOn (fun x : ℝ ↦ (x - 1) / Real.log x) (Ioi 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 1) ?_ ?_ ?_
    · intro x hx
      have hx1 : 1 < x := hx
      have hx0 : 0 < x := zero_lt_one.trans hx1
      have hlog : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
      exact ((continuousAt_id.sub continuousAt_const).div (Real.continuousAt_log hx0.ne')
        hlog).continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
      have hd : HasDerivAt (fun t ↦ (t - 1) / Real.log t)
          ((1 * Real.log x - (x - 1) * x⁻¹) / Real.log x ^ 2) x :=
        ((hasDerivAt_id' x).sub_const 1).div (Real.hasDerivAt_log hx0.ne') hlog
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
      have hd : HasDerivAt (fun t ↦ (t - 1) / Real.log t)
          ((1 * Real.log x - (x - 1) * x⁻¹) / Real.log x ^ 2) x :=
        ((hasDerivAt_id' x).sub_const 1).div (Real.hasDerivAt_log hx0.ne') hlog
      rw [hd.deriv]
      refine div_nonneg ?_ (sq_nonneg _)
      have hineq : 1 - x⁻¹ ≤ Real.log x := by
        have h := Real.log_le_sub_one_of_pos (inv_pos.2 hx0)
        rw [Real.log_inv] at h
        linarith
      have heq : (x - 1) * x⁻¹ = 1 - x⁻¹ := by field_simp [hx0.ne']
      linarith
  exact hfun ha (ha.trans_le hab) hab

private lemma one_lt_sub_one_div_log {γ : ℝ} (hγ : 1 < γ) : 1 < (γ - 1) / Real.log γ := by
  have hlog_pos : 0 < Real.log γ := Real.log_pos hγ
  rw [one_lt_div hlog_pos]
  exact Real.log_lt_sub_one_of_pos (zero_lt_one.trans hγ) hγ.ne'

/-- Nonnegativity of `entropyScalingG θ γ` for `θ ≥ 0` and `γ > 0`. -/
theorem entropyScalingG_nonneg {θ γ : ℝ} (hθ : 0 ≤ θ) (hγ : 0 < γ) :
    0 ≤ entropyScalingG θ γ := by
  dsimp only [entropyScalingG]
  split_ifs with h1 hgt hge1 hge2 hpos hge3
  · exact le_max_right θ 0
  · exact hθ
  · have hlog : 0 < Real.log γ := Real.log_pos hgt
    have hf : 0 ≤ θ * Real.log θ + (Real.exp 1)⁻¹ := by
      rw [← entropyF_of_ge hge2]; exact entropyF_nonneg θ
    exact div_nonneg hf hlog.le
  · exact le_rfl
  · have hγ1 : γ < 1 := lt_of_le_of_ne (not_lt.1 hgt) h1
    have hneg : 0 < -Real.log γ := neg_pos.2 (Real.log_neg hγ hγ1)
    have hlt := one_sub_lt_neg_log hγ hγ1
    have hdiv : (1 - γ) / (Real.exp 1 * (-Real.log γ)) < (Real.exp 1)⁻¹ := by
      rw [div_lt_iff₀ (mul_pos (Real.exp_pos 1) hneg)]
      have : (Real.exp 1)⁻¹ * (Real.exp 1 * (-Real.log γ)) = -Real.log γ := by
        field_simp [Real.exp_ne_zero 1]
      linarith
    linarith
  · have hγ1 : γ < 1 := lt_of_le_of_ne (not_lt.1 hgt) h1
    have hneg : 0 < -Real.log γ := neg_pos.2 (Real.log_neg hγ hγ1)
    exact div_nonneg (mul_nonneg hγ.le (entropyF_nonneg _)) hneg.le
  · exact le_rfl

/-- Entropy scaling lower bound:
`f(θ / γ) ≥ (1 / γ) f(θ) - (1 / γ) g(θ, γ) log γ` for all `θ : ℝ` and `γ > 0`. -/
theorem entropyF_div_ge {θ γ : ℝ} (hγ : 0 < γ) :
    entropyF (θ / γ) ≥ (1 / γ) * entropyF θ - (1 / γ) * entropyScalingG θ γ * Real.log γ := by
  suffices h : γ * entropyF (θ / γ) ≥ entropyF θ - entropyScalingG θ γ * Real.log γ by
    have h1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hγ.le)
    rw [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul] at h1
    linarith [show (1 / γ) * entropyF θ - (1 / γ) * entropyScalingG θ γ * Real.log γ =
      γ⁻¹ * (entropyF θ - entropyScalingG θ γ * Real.log γ) by ring]
  dsimp only [entropyScalingG]
  rcases lt_trichotomy γ 1 with hγ1 | rfl | hγ1
  · -- Case `0 < γ < 1`
    have hne : γ ≠ 1 := hγ1.ne
    have hnotgt : ¬ 1 < γ := not_lt.2 hγ1.le
    simp only [hne, hnotgt, hγ, ↓reduceIte]
    by_cases hθe : (Real.exp 1)⁻¹ ≤ θ
    · simp only [hθe, ↓reduceIte]
      have hdiv_ge : (Real.exp 1)⁻¹ ≤ θ / γ := by
        rw [le_div_iff₀ hγ]
        have : (Real.exp 1)⁻¹ * γ ≤ (Real.exp 1)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hγ1.le (inv_nonneg.2 (Real.exp_pos 1).le)
        linarith
      have hθpos : 0 < θ := (inv_pos.2 (Real.exp_pos 1)).trans_le hθe
      rw [entropyF_of_ge hdiv_ge, entropyF_of_ge hθe, Real.log_div hθpos.ne' hγ.ne']
      have hcalc : (1 - γ) / (Real.exp 1 * (-Real.log γ)) * Real.log γ =
          -(1 - γ) * (Real.exp 1)⁻¹ := by
        have hlogne : Real.log γ ≠ 0 := (Real.log_neg hγ hγ1).ne
        field_simp [hlogne, Real.exp_ne_zero 1]
      have hmul : γ * (θ / γ * (Real.log θ - Real.log γ) + (Real.exp 1)⁻¹) =
          θ * Real.log θ - θ * Real.log γ + γ * (Real.exp 1)⁻¹ := by
        field_simp [hγ.ne']
      linarith
    · simp only [hθe, ↓reduceIte, entropyF_of_le (not_le.1 hθe).le]
      by_cases hθeγ : (Real.exp 1)⁻¹ * γ ≤ θ
      · simp only [hθeγ, ↓reduceIte]
        have hlogne : Real.log γ ≠ 0 := (Real.log_neg hγ hγ1).ne
        have heq : (γ * entropyF (θ / γ)) / (-Real.log γ) * Real.log γ =
            -(γ * entropyF (θ / γ)) := by
          field_simp [hlogne]
        linarith
      · simp only [hθeγ, ↓reduceIte, zero_mul, sub_zero]
        exact mul_nonneg hγ.le (entropyF_nonneg _)
  · -- Case `γ = 1`
    simp
  · -- Case `1 < γ`
    have hne : γ ≠ 1 := hγ1.ne'
    simp only [hne, hγ1, ↓reduceIte]
    have hlog_pos : 0 < Real.log γ := Real.log_pos hγ1
    by_cases hθeγ : (Real.exp 1)⁻¹ * γ ≤ θ
    · simp only [hθeγ, ↓reduceIte]
      have hdiv_ge : (Real.exp 1)⁻¹ ≤ θ / γ := (le_div_iff₀ hγ).2 hθeγ
      have hθe : (Real.exp 1)⁻¹ ≤ θ := by
        have : (Real.exp 1)⁻¹ * 1 ≤ (Real.exp 1)⁻¹ * γ :=
          mul_le_mul_of_nonneg_left hγ1.le (inv_nonneg.2 (Real.exp_pos 1).le)
        linarith
      have hθpos : 0 < θ := (inv_pos.2 (Real.exp_pos 1)).trans_le hθe
      rw [entropyF_of_ge hdiv_ge, entropyF_of_ge hθe, Real.log_div hθpos.ne' hγ.ne']
      have hmul : γ * (θ / γ * (Real.log θ - Real.log γ) + (Real.exp 1)⁻¹) =
          θ * Real.log θ - θ * Real.log γ + γ * (Real.exp 1)⁻¹ := by
        field_simp [hγ.ne']
      have hγge : (Real.exp 1)⁻¹ ≤ γ * (Real.exp 1)⁻¹ :=
        le_mul_of_one_le_left (inv_nonneg.2 (Real.exp_pos 1).le) hγ1.le
      linarith
    · simp only [hθeγ, ↓reduceIte]
      by_cases hθe : (Real.exp 1)⁻¹ ≤ θ
      · simp only [hθe, ↓reduceIte, entropyF_of_ge hθe]
        rw [div_mul_cancel₀ _ hlog_pos.ne', sub_self]
        exact mul_nonneg hγ.le (entropyF_nonneg _)
      · simp only [hθe, ↓reduceIte, entropyF_of_le (not_le.1 hθe).le, zero_mul, sub_zero]
        exact mul_nonneg hγ.le (entropyF_nonneg _)

private lemma abs_sub_entropyScalingG_mid_lt_one {θ γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hθeγ : (Real.exp 1)⁻¹ * γ ≤ θ) (hθ_lt : θ < (Real.exp 1)⁻¹) :
    |θ - (γ * entropyF (θ / γ)) / (-Real.log γ)| ≤
      (1 - γ) / (Real.exp 1 * (-Real.log γ)) := by
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have hneg : 0 < -Real.log γ := neg_pos.2 (Real.log_neg hγ0 hγ1)
  let h : ℝ → ℝ := fun x ↦ x - (γ * (x / γ * Real.log (x / γ) + (Real.exp 1)⁻¹)) / (-Real.log γ)
  have h_eq : θ - (γ * entropyF (θ / γ)) / (-Real.log γ) = h θ := by
    have hdiv : (Real.exp 1)⁻¹ ≤ θ / γ := (le_div_iff₀ hγ0).2 hθeγ
    simp only [h, entropyF_of_ge hdiv]
  have hh_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt h (1 - (Real.log (x / γ) + 1) / (-Real.log γ)) x := fun x hxpos ↦ by
    have hdiv_ne : x / γ ≠ 0 := (div_pos hxpos hγ0).ne'
    have hd0 : HasDerivAt (fun t ↦ t / γ) (1 / γ) x := by
      simpa only [one_div] using (hasDerivAt_id' x).div_const γ
    have hlogd : HasDerivAt (fun t ↦ Real.log (t / γ)) ((1 / γ) / (x / γ)) x :=
      hd0.log hdiv_ne
    have hm : HasDerivAt (fun t ↦ t / γ * Real.log (t / γ) + (Real.exp 1)⁻¹)
        ((1 / γ) * Real.log (x / γ) + (x / γ) * ((1 / γ) / (x / γ))) x :=
      (hd0.mul hlogd).add_const (Real.exp 1)⁻¹
    have h_simp1 : (1 / γ) * Real.log (x / γ) + (x / γ) * ((1 / γ) / (x / γ)) =
        (Real.log (x / γ) + 1) / γ := by
      field_simp [hxpos.ne', hγ0.ne']
    rw [h_simp1] at hm
    have h2 : HasDerivAt h
        (1 - γ * ((Real.log (x / γ) + 1) / γ) / (-Real.log γ)) x :=
      (hasDerivAt_id' x).sub ((hm.const_mul γ).div_const (-Real.log γ))
    have h_simp2 : 1 - γ * ((Real.log (x / γ) + 1) / γ) / (-Real.log γ) =
        1 - (Real.log (x / γ) + 1) / (-Real.log γ) := by
      rw [mul_div_cancel₀ _ hγ0.ne']
    rwa [h_simp2] at h2
  have h_mono : MonotoneOn h (Icc ((Real.exp 1)⁻¹ * γ) (Real.exp 1)⁻¹) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · intro x hx
      have hxpos : 0 < x := (mul_pos (inv_pos.2 hepos) hγ0).trans_le hx.1
      exact (hh_deriv x hxpos).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxpos : 0 < x := (mul_pos (inv_pos.2 hepos) hγ0).trans hx.1
      exact (hh_deriv x hxpos).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxpos : 0 < x := (mul_pos (inv_pos.2 hepos) hγ0).trans hx.1
      rw [(hh_deriv x hxpos).deriv]
      have hlogx : Real.log x ≤ -1 := by
        rw [← Real.log_exp (-1), Real.exp_neg]
        exact Real.log_le_log hxpos hx.2.le
      rw [Real.log_div hxpos.ne' hγ0.ne', sub_nonneg, div_le_one hneg]
      linarith
  have hlo : h ((Real.exp 1)⁻¹ * γ) = (Real.exp 1)⁻¹ * γ := by
    have hdiv : (Real.exp 1)⁻¹ * γ / γ = (Real.exp 1)⁻¹ := mul_div_cancel_right₀ _ hγ0.ne'
    simp [h, hdiv, Real.log_inv, Real.log_exp]
  have hhi : h (Real.exp 1)⁻¹ = (1 - γ) / (Real.exp 1 * (-Real.log γ)) := by
    simp only [h]
    have hdiv : (Real.exp 1)⁻¹ / γ = (Real.exp 1 * γ)⁻¹ := by
      field_simp [hepos.ne', hγ0.ne']
    rw [hdiv, Real.log_inv, Real.log_mul hepos.ne' hγ0.ne', Real.log_exp]
    have hlogne : Real.log γ ≠ 0 := (Real.log_neg hγ0 hγ1).ne
    field_simp [hepos.ne', hγ0.ne', hlogne]
    ring
  have hle_hi : h θ ≤ h (Real.exp 1)⁻¹ :=
    h_mono ⟨hθeγ, hθ_lt.le⟩ ⟨by nlinarith [inv_pos.2 hepos], le_rfl⟩ hθ_lt.le
  have hge_lo : h ((Real.exp 1)⁻¹ * γ) ≤ h θ :=
    h_mono ⟨le_rfl, by nlinarith [inv_pos.2 hepos]⟩ ⟨hθeγ, hθ_lt.le⟩ hθeγ
  rw [h_eq, abs_of_nonneg (by linarith [mul_pos (inv_pos.2 hepos) hγ0])]
  linarith

private lemma abs_sub_entropyScalingG_mid_gt_one {γm θ γ : ℝ}
    (hγm : 1 < γm) (hγ1 : 1 < γ) (hγ : γ < γm)
    (hθe : (Real.exp 1)⁻¹ ≤ θ) (hθ_lt : θ < (Real.exp 1)⁻¹ * γ) :
    |θ - (θ * Real.log θ + (Real.exp 1)⁻¹) / Real.log γ| ≤
      (γm - 1) / (Real.exp 1 * Real.log γm) := by
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have hγ0 : 0 < γ := zero_lt_one.trans hγ1
  have hlog_pos : 0 < Real.log γ := Real.log_pos hγ1
  have hlogm_pos : 0 < Real.log γm := Real.log_pos hγm
  let h : ℝ → ℝ := fun x ↦ x - (x * Real.log x + (Real.exp 1)⁻¹) / Real.log γ
  have h_mono : MonotoneOn h (Icc (Real.exp 1)⁻¹ ((Real.exp 1)⁻¹ * γ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · intro x hx
      have hxpos : 0 < x := (inv_pos.2 hepos).trans_le hx.1
      exact (continuousAt_id.sub
        (((continuousAt_id.mul (Real.continuousAt_log hxpos.ne')).add
          continuousAt_const).div_const _)).continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxpos : 0 < x := (inv_pos.2 hepos).trans hx.1
      have hd1 : HasDerivAt (fun t ↦ t * Real.log t + (Real.exp 1)⁻¹) (Real.log x + 1) x := by
        have hm := ((hasDerivAt_id x).mul (Real.hasDerivAt_log hxpos.ne')).add_const (Real.exp 1)⁻¹
        simpa [mul_inv_cancel₀ hxpos.ne', add_comm] using hm
      exact ((hasDerivAt_id x).sub
        (hd1.div_const (Real.log γ))).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxpos : 0 < x := (inv_pos.2 hepos).trans hx.1
      have hd1 : HasDerivAt (fun t ↦ t * Real.log t + (Real.exp 1)⁻¹) (Real.log x + 1) x := by
        have hm := ((hasDerivAt_id x).mul (Real.hasDerivAt_log hxpos.ne')).add_const (Real.exp 1)⁻¹
        simpa [mul_inv_cancel₀ hxpos.ne', add_comm] using hm
      have hd : HasDerivAt h (1 - (Real.log x + 1) / Real.log γ) x :=
        (hasDerivAt_id x).sub (hd1.div_const (Real.log γ))
      rw [hd.deriv, sub_nonneg, div_le_one hlog_pos]
      have hlogx : Real.log x ≤ Real.log ((Real.exp 1)⁻¹ * γ) := Real.log_le_log hxpos hx.2.le
      rw [Real.log_mul (inv_ne_zero hepos.ne') hγ0.ne', Real.log_inv, Real.log_exp] at hlogx
      linarith
  have hlo : h (Real.exp 1)⁻¹ = (Real.exp 1)⁻¹ := by
    simp [h, Real.log_inv, Real.log_exp]
  have hhi : h ((Real.exp 1)⁻¹ * γ) = (γ - 1) / (Real.exp 1 * Real.log γ) := by
    simp only [h]
    rw [Real.log_mul (inv_ne_zero hepos.ne') hγ0.ne', Real.log_inv, Real.log_exp]
    field_simp [hepos.ne', hlog_pos.ne']
    ring
  have hbounds_lo : (Real.exp 1)⁻¹ ≤ (Real.exp 1)⁻¹ * γ :=
    le_mul_of_one_le_right (inv_nonneg.2 hepos.le) hγ1.le
  have hge_lo : h (Real.exp 1)⁻¹ ≤ h θ := h_mono ⟨le_rfl, hbounds_lo⟩ ⟨hθe, hθ_lt.le⟩ hθe
  have hle_hi : h θ ≤ h ((Real.exp 1)⁻¹ * γ) := h_mono ⟨hθe, hθ_lt.le⟩ ⟨hbounds_lo, le_rfl⟩ hθ_lt.le
  have hC_mono : (γ - 1) / (Real.exp 1 * Real.log γ) ≤
      (γm - 1) / (Real.exp 1 * Real.log γm) := by
    have h1 := sub_one_div_log_mono hγ1 hγ.le
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hepos.le)
    have hl : (Real.exp 1)⁻¹ * ((γ - 1) / Real.log γ) =
        (γ - 1) / (Real.exp 1 * Real.log γ) := by field_simp [hepos.ne', hlog_pos.ne']
    have hr : (Real.exp 1)⁻¹ * ((γm - 1) / Real.log γm) =
        (γm - 1) / (Real.exp 1 * Real.log γm) := by field_simp [hepos.ne', hlogm_pos.ne']
    linarith
  change |h θ| ≤ _
  rw [abs_of_nonneg (by linarith [inv_pos.2 hepos])]
  linarith

/-- Deviation bound `|θ - g(θ, γ)| ≤ (γ_m - 1) / (e log γ_m)` for `1 < γ_m`, `θ ≥ 0`,
and `0 < γ < γ_m`. -/
theorem abs_sub_entropyScalingG_le {γm θ γ : ℝ} (hγm : 1 < γm) (hθ : 0 ≤ θ)
    (hγ0 : 0 < γ) (hγ : γ < γm) :
    |θ - entropyScalingG θ γ| ≤ (γm - 1) / (Real.exp 1 * Real.log γm) := by
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have hlogm_pos : 0 < Real.log γm := Real.log_pos hγm
  have heinv_lt_C : (Real.exp 1)⁻¹ < (γm - 1) / (Real.exp 1 * Real.log γm) := by
    have h1 := one_lt_sub_one_div_log hγm
    have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.2 hepos)
    have hrhs : (Real.exp 1)⁻¹ * ((γm - 1) / Real.log γm) =
        (γm - 1) / (Real.exp 1 * Real.log γm) := by
      field_simp [hepos.ne', hlogm_pos.ne']
    linarith
  dsimp only [entropyScalingG]
  rcases lt_trichotomy γ 1 with hγ1 | rfl | hγ1
  · have hne : γ ≠ 1 := hγ1.ne
    have hnotgt : ¬ 1 < γ := not_lt.2 hγ1.le
    simp only [hne, hnotgt, hγ0, ↓reduceIte]
    have hneg : 0 < -Real.log γ := neg_pos.2 (Real.log_neg hγ0 hγ1)
    have hratio_lt : (1 - γ) / (Real.exp 1 * (-Real.log γ)) < (Real.exp 1)⁻¹ := by
      rw [div_lt_iff₀ (mul_pos hepos hneg)]
      have h := one_sub_lt_neg_log hγ0 hγ1
      have : (Real.exp 1)⁻¹ * (Real.exp 1 * (-Real.log γ)) = -Real.log γ := by
        field_simp [hepos.ne']
      linarith
    by_cases hθe : (Real.exp 1)⁻¹ ≤ θ
    · simp only [hθe, ↓reduceIte]
      have hsub : θ - (θ - (1 - γ) / (Real.exp 1 * (-Real.log γ))) =
          (1 - γ) / (Real.exp 1 * (-Real.log γ)) := by ring
      rw [hsub, abs_of_nonneg (div_nonneg (by linarith) (mul_pos hepos hneg).le)]
      exact (hratio_lt.trans heinv_lt_C).le
    · simp only [hθe, ↓reduceIte]
      by_cases hθeγ : (Real.exp 1)⁻¹ * γ ≤ θ
      · simp only [hθeγ, ↓reduceIte]
        exact (abs_sub_entropyScalingG_mid_lt_one hγ0 hγ1 hθeγ (not_le.1 hθe)).trans
          (hratio_lt.trans heinv_lt_C).le
      · simp only [hθeγ, ↓reduceIte, sub_zero, abs_of_nonneg hθ]
        exact ((not_le.1 hθe).trans heinv_lt_C).le
  · simp only [↓reduceIte, max_eq_left hθ, sub_self, abs_zero]
    exact div_nonneg (by linarith) (mul_pos hepos hlogm_pos).le
  · have hne : γ ≠ 1 := hγ1.ne'
    simp only [hne, hγ1, ↓reduceIte]
    by_cases hθeγ : (Real.exp 1)⁻¹ * γ ≤ θ
    · simp only [hθeγ, ↓reduceIte, sub_self, abs_zero]
      exact div_nonneg (by linarith) (mul_pos hepos hlogm_pos).le
    · simp only [hθeγ, ↓reduceIte]
      by_cases hθe : (Real.exp 1)⁻¹ ≤ θ
      · simp only [hθe, ↓reduceIte]
        exact abs_sub_entropyScalingG_mid_gt_one hγm hγ1 hγ hθe (not_le.1 hθeγ)
      · simp only [hθe, ↓reduceIte, sub_zero, abs_of_nonneg hθ]
        exact ((not_le.1 hθe).trans heinv_lt_C).le

/-- Packaged form of the entropy scaling bounds: for every `γ_m > 1`, there exists a nonnegative
function `g` and `C = (γ_m - 1) / (e log γ_m) > 0` satisfying both the entropy scaling inequality
and the deviation bound for all `θ > 0` and `γ ∈ (0, γ_m)`. -/
theorem exists_entropyScaling_bounds {γm : ℝ} (hγm : 1 < γm) :
    ∃ g : ℝ → ℝ → ℝ,
      (∀ θ γ, 0 ≤ θ → 0 < γ → 0 ≤ g θ γ) ∧
      0 < (γm - 1) / (Real.exp 1 * Real.log γm) ∧
      ∀ θ γ, 0 < θ → 0 < γ → γ < γm →
        entropyF (θ / γ) ≥ (1 / γ) * entropyF θ - (1 / γ) * g θ γ * Real.log γ ∧
        |θ - g θ γ| ≤ (γm - 1) / (Real.exp 1 * Real.log γm) :=
  ⟨entropyScalingG, fun _ _ hθ hγ ↦ entropyScalingG_nonneg hθ hγ,
    div_pos (by linarith) (mul_pos (Real.exp_pos 1) (Real.log_pos hγm)),
    fun _ _ hθ hγ0 hγ ↦ ⟨entropyF_div_ge hγ0, abs_sub_entropyScalingG_le hγm hθ.le hγ0 hγ⟩⟩

/-- Weighted finite-sum convexity inequality for `entropyF`: for nonnegative weights `a` with
`0 < ∑ k ∈ s, a k` and nonnegative values `θ`,
`f (∑ a_k θ_k) ≤ ∑ a_k f(θ_k) + g(∑ a_k θ_k, ∑ a_k) log (∑ a_k)`. -/
theorem entropyF_sum_mul_le {ι : Type*} (s : Finset ι) (a θ : ι → ℝ)
    (ha : ∀ k ∈ s, 0 ≤ a k) (hθ : ∀ k ∈ s, 0 ≤ θ k)
    (hsum0 : 0 < ∑ k ∈ s, a k) :
    entropyF (∑ k ∈ s, a k * θ k) ≤
      (∑ k ∈ s, a k * entropyF (θ k)) +
        entropyScalingG (∑ k ∈ s, a k * θ k) (∑ k ∈ s, a k) * Real.log (∑ k ∈ s, a k) := by
  set γ : ℝ := ∑ k ∈ s, a k
  set Θ : ℝ := ∑ k ∈ s, a k * θ k
  have hΘ : 0 ≤ Θ := Finset.sum_nonneg fun k hk ↦ mul_nonneg (ha k hk) (hθ k hk)
  have hw_nonneg : ∀ k ∈ s, 0 ≤ a k / γ := fun k hk ↦ div_nonneg (ha k hk) hsum0.le
  have hw_sum : ∑ k ∈ s, a k / γ = 1 := by
    rw [← Finset.sum_div, div_self hsum0.ne']
  have hjensen := convexOn_entropyF.map_sum_le hw_nonneg hw_sum (fun k hk ↦ hθ k hk)
  have havg : ∑ k ∈ s, (a k / γ) • θ k = Θ / γ := by
    dsimp only [Θ]
    simp only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div]
  have hrhs : ∑ k ∈ s, (a k / γ) • entropyF (θ k) = (∑ k ∈ s, a k * entropyF (θ k)) / γ := by
    simp only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [havg, hrhs] at hjensen
  have hscale := entropyF_div_ge (θ := Θ) hsum0
  have hcomb : (1 / γ) * entropyF Θ - (1 / γ) * entropyScalingG Θ γ * Real.log γ ≤
      (∑ k ∈ s, a k * entropyF (θ k)) / γ := hscale.trans hjensen
  have hmul := mul_le_mul_of_nonneg_left hcomb hsum0.le
  have hlhs : γ * ((1 / γ) * entropyF Θ - (1 / γ) * entropyScalingG Θ γ * Real.log γ) =
      entropyF Θ - entropyScalingG Θ γ * Real.log γ := by
    field_simp [hsum0.ne']
  have hrhs' : γ * ((∑ k ∈ s, a k * entropyF (θ k)) / γ) = ∑ k ∈ s, a k * entropyF (θ k) := by
    field_simp [hsum0.ne']
  linarith


end Papers.arxiv_2501_18428
