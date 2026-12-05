module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nishant Jain, Tong Zhang, "A Sharp
   KL-Convergence Analysis for Diffusion Models under Minimal Assumptions", arXiv:2508.16306
   (v1), https://arxiv.org/abs/2508.16306v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2508_16306.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Step-Size Utility Calculus and Grid Monotonicity (`arXiv:2508.16306v1`)

This module establishes the step-size utility calculus (`Lemma A.19` and its factor-of-two
companion), strict monotonicity and Mean Value Theorem bounds on `(0, 1)`, and discretization grid
monotonicity, step-size ratios, and Ornstein–Uhlenbeck variance comparisons under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2508_16306.utilityF`, `Papers.arxiv_2508_16306.utilityG`,
  `Papers.arxiv_2508_16306.strictMonoOn_utilityF`,
  `Papers.arxiv_2508_16306.strictMonoOn_utilityG`,
  `Papers.arxiv_2508_16306.utility_bounds_explicit`,
  `Papers.arxiv_2508_16306.utility_lemma`: step-size utility functions `f, g` (`Lemma A.19`).
* `Papers.arxiv_2508_16306.utilityF2`, `Papers.arxiv_2508_16306.utilityG2`,
  `Papers.arxiv_2508_16306.strictMonoOn_utilityF2`,
  `Papers.arxiv_2508_16306.strictMonoOn_utilityG2`,
  `Papers.arxiv_2508_16306.utility_two_bounds_explicit`,
  `Papers.arxiv_2508_16306.utility_lemma_two`: factor-of-two companion utility functions.
* `Papers.arxiv_2508_16306.IsValidGrid.t_pos`, `Papers.arxiv_2508_16306.stepSize_mono`,
  `Papers.arxiv_2508_16306.stepSize_le_four_mul_ouVariance_sub_two`: grid monotonicity and
  step-to-variance comparison bounds.

## Source correspondence

* `main.tex`, Lemma A.19 (, lines 1002–1080)
  and Section A.4 (, lines 1108–1133).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2508_16306

/-! ### Elementary Exponential Inequalities -/

/-- Elementary lower bound `u ≤ e^u - 1` for all `u : ℝ`. -/
private lemma exp_sub_one_ge (u : ℝ) : u ≤ Real.exp u - 1 := by
  linarith [Real.add_one_le_exp u]

/-- Positivity of `e^u - 1` for `u > 0`. -/
private lemma exp_sub_one_pos {u : ℝ} (hu : 0 < u) : 0 < Real.exp u - 1 := by
  linarith [exp_sub_one_ge u]

/-- Linear upper bound `e^u - 1 ≤ 2 * u` for `0 ≤ u ≤ 1`. -/
theorem exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u - 1 ≤ 2 * u := by
  have h := Real.exp_bound' hu0 hu1 (by norm_num : 0 < 1)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_one, Nat.factorial_one, mul_one] at h
  linarith

/-- Positivity of `1 - e^{-u}` for `u > 0`. -/
theorem one_sub_exp_neg_pos {u : ℝ} (hu : 0 < u) : 0 < 1 - Real.exp (-u) := by
  rw [sub_pos, Real.exp_lt_one_iff]
  linarith

private lemma one_sub_exp_neg_ge_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ 1 - Real.exp (-u) := by
  have hexp : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
  have hu_pos : 0 < u + 1 := by linarith
  have hinv : Real.exp (-u) ≤ 1 / (u + 1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hu_pos hexp
  have hrat : u / 2 ≤ 1 - 1 / (u + 1) := by
    rw [le_sub_iff_add_le, div_add_div _ _ (by norm_num) hu_pos.ne', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

private lemma div_one_sub_exp_neg_mono {β y x : ℝ} (hβ : 0 < β) (hy : 0 < y) (hyx : y ≤ x) :
    y / (1 - Real.exp (-β * y)) ≤ x / (1 - Real.exp (-β * x)) := by
  let ψ : ℝ → ℝ := fun u ↦ u / (1 - Real.exp (-u))
  suffices hmono : MonotoneOn ψ (Ioi 0) by
    have h1 : 0 < β * y := mul_pos hβ hy
    have h2 : 0 < β * x := mul_pos hβ (hy.trans_le hyx)
    have hle := hmono h1 h2 (mul_le_mul_of_nonneg_left hyx hβ.le)
    have hEq : ∀ z, ψ (β * z) / β = z / (1 - Real.exp (-β * z)) := fun z ↦ by
      simp only [ψ, neg_mul]
      rw [div_div, mul_comm (1 - _), ← div_div, mul_div_cancel_left₀ z hβ.ne']
    rw [← hEq y, ← hEq x]
    exact div_le_div_of_nonneg_right hle hβ.le
  let dψ : ℝ → ℝ := fun u ↦ (1 - Real.exp (-u) - u * Real.exp (-u)) / (1 - Real.exp (-u)) ^ 2
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt ψ (dψ u) u := by
    intro u (hu : 0 < u)
    have hd_num : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
    have hd_den : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-u)) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id u).neg.exp)
    simpa [ψ, dψ, one_mul] using hd_num.fun_div hd_den (one_sub_exp_neg_pos hu).ne'
  have hcont : ContinuousOn ψ (Ioi 0) := fun u hu ↦
    (hderiv u hu).continuousAt.continuousWithinAt
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := dψ) (convex_Ioi 0) hcont ?_ ?_
  · rw [interior_Ioi]
    exact fun u hu ↦ (hderiv u hu).hasDerivWithinAt
  · rw [interior_Ioi]
    intro u (hu : 0 < u)
    dsimp [dψ]
    apply div_nonneg _ (sq_nonneg _)
    have hexp : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
    have hprod : Real.exp (-u) * Real.exp u = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hpos : 0 < Real.exp (-u) := Real.exp_pos (-u)
    nlinarith

/-! ### Parameterized Utility Calculus -/

private def utilityCoreF (c α x : ℝ) : ℝ :=
  (2 - c) ^ 3 * x ^ 3 * Real.exp ((2 - c) * x) / (Real.exp (α * x) - 1)

private def utilityCoreG (c α β x : ℝ) : ℝ :=
  utilityCoreF c α x / (1 - Real.exp (-β * x))

private lemma utilityCoreF_pos {c α x : ℝ} (hc : c < 2) (hα : 0 < α) (hx : 0 < x) :
    0 < utilityCoreF c α x := by
  unfold utilityCoreF
  refine div_pos ?_ (exp_sub_one_pos (mul_pos hα hx))
  have hb : 0 < 2 - c := by linarith
  positivity

private lemma utilityCoreF_le {c α x : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) (hα : 0 < α)
    (hx0 : 0 < x) (hx1 : x < 1) :
    utilityCoreF c α x ≤ (8 * Real.exp 2 / α) * x ^ 2 := by
  unfold utilityCoreF
  have hb_cube : (2 - c) ^ 3 ≤ 8 := by
    calc (2 - c) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      _ = 8 := by norm_num
  have hexp : Real.exp ((2 - c) * x) ≤ Real.exp 2 :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hden : α * x ≤ Real.exp (α * x) - 1 := exp_sub_one_ge (α * x)
  have hnum : (2 - c) ^ 3 * x ^ 3 * Real.exp ((2 - c) * x) ≤ 8 * x ^ 3 * Real.exp 2 := by
    have hx3 : 0 ≤ x ^ 3 := by positivity
    have hepos : 0 ≤ Real.exp ((2 - c) * x) := (Real.exp_pos _).le
    exact mul_le_mul (mul_le_mul_of_nonneg_right hb_cube hx3) hexp hepos (by positivity)
  calc (2 - c) ^ 3 * x ^ 3 * Real.exp ((2 - c) * x) / (Real.exp (α * x) - 1)
      ≤ (8 * x ^ 3 * Real.exp 2) / (α * x) := by
        exact div_le_div₀ (by positivity) hnum (mul_pos hα hx0) hden
    _ = (8 * Real.exp 2 / α) * x ^ 2 := by
        field_simp [hα.ne', hx0.ne']

private lemma hasDerivAt_utilityCoreF {c α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    HasDerivAt (utilityCoreF c α)
      (utilityCoreF c α x *
        (3 / x + (2 - c) - α * Real.exp (α * x) / (Real.exp (α * x) - 1))) x := by
  unfold utilityCoreF
  have hden_ne : Real.exp (α * x) - 1 ≠ 0 := (exp_sub_one_pos (mul_pos hα hx)).ne'
  have hd_pow : HasDerivAt (fun t : ℝ ↦ (2 - c) ^ 3 * t ^ 3)
      ((2 - c) ^ 3 * (3 * x ^ 2)) x := by
    simpa using ((hasDerivAt_pow 3 x).const_mul ((2 - c) ^ 3))
  have hd_expb : HasDerivAt (fun t : ℝ ↦ Real.exp ((2 - c) * t))
      (Real.exp ((2 - c) * x) * (2 - c)) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 - c)).exp
  have hd_num := hd_pow.fun_mul hd_expb
  have hd_den : HasDerivAt (fun t : ℝ ↦ Real.exp (α * t) - 1)
      (Real.exp (α * x) * α) x := by
    simpa using (((hasDerivAt_id x).const_mul α).exp).sub_const 1
  refine (hd_num.fun_div hd_den hden_ne).congr_deriv ?_
  have hx_ne : x ≠ 0 := hx.ne'
  field

private lemma hasDerivAt_utilityCoreG {c α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    HasDerivAt (utilityCoreG c α β)
      (utilityCoreG c α β x *
        (3 / x + (2 - c) - α * Real.exp (α * x) / (Real.exp (α * x) - 1) -
          β * Real.exp (-β * x) / (1 - Real.exp (-β * x)))) x := by
  unfold utilityCoreG
  have hdF := hasDerivAt_utilityCoreF (c := c) hα hx
  have hdD : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-β * t))
      (β * Real.exp (-β * x)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -β * t) (-β) x := by
      simpa using (hasDerivAt_id x).const_mul (-β)
    refine ((hasDerivAt_const x (1 : ℝ)).fun_sub h1.exp).congr_deriv ?_
    ring
  have hD_ne : 1 - Real.exp (-β * x) ≠ 0 := by
    rw [neg_mul]
    exact (one_sub_exp_neg_pos (mul_pos hβ hx)).ne'
  refine (hdF.fun_div hdD hD_ne).congr_deriv ?_
  field

private lemma log_deriv_lower_F {c α x : ℝ} (hα : 0 < α) (hαb : α ≤ 2 - c) (hx : 0 < x) :
    0 < 3 / x + (2 - c) - α * Real.exp (α * x) / (Real.exp (α * x) - 1) := by
  have hden_pos : 0 < Real.exp (α * x) - 1 := exp_sub_one_pos (mul_pos hα hx)
  have hden_ge : α * x ≤ Real.exp (α * x) - 1 := exp_sub_one_ge (α * x)
  have hfrac : α / (Real.exp (α * x) - 1) ≤ 1 / x := by
    calc α / (Real.exp (α * x) - 1) ≤ α / (α * x) :=
          div_le_div_of_nonneg_left hα.le (mul_pos hα hx) hden_ge
      _ = 1 / x := by field_simp [hα.ne']
  have hsplit : α * Real.exp (α * x) / (Real.exp (α * x) - 1) =
      α + α / (Real.exp (α * x) - 1) := by
    field_simp [hden_pos.ne']
    ring
  have hxinv : 0 < 1 / x := div_pos zero_lt_one hx
  rw [hsplit, show 3 / x = 3 * (1 / x) by ring]
  linarith

private lemma log_deriv_lower_G {c α β x : ℝ} (hα : 0 < α) (hαb : α ≤ 2 - c) (hβ : 0 < β)
    (hx : 0 < x) :
    0 < 3 / x + (2 - c) - α * Real.exp (α * x) / (Real.exp (α * x) - 1) -
      β * Real.exp (-β * x) / (1 - Real.exp (-β * x)) := by
  have hden_pos : 0 < Real.exp (α * x) - 1 := exp_sub_one_pos (mul_pos hα hx)
  have hfrac1 : α / (Real.exp (α * x) - 1) ≤ 1 / x := by
    calc α / (Real.exp (α * x) - 1) ≤ α / (α * x) :=
          div_le_div_of_nonneg_left hα.le (mul_pos hα hx) (exp_sub_one_ge (α * x))
      _ = 1 / x := by field_simp [hα.ne']
  have hsplit1 : α * Real.exp (α * x) / (Real.exp (α * x) - 1) =
      α + α / (Real.exp (α * x) - 1) := by
    field_simp [hden_pos.ne']
    ring
  have hD_pos : 0 < 1 - Real.exp (-β * x) := by
    rw [neg_mul]
    exact one_sub_exp_neg_pos (mul_pos hβ hx)
  have hD2_pos : 0 < Real.exp (β * x) - 1 := exp_sub_one_pos (mul_pos hβ hx)
  have hident : β * Real.exp (-β * x) / (1 - Real.exp (-β * x)) =
      β / (Real.exp (β * x) - 1) := by
    rw [div_eq_div_iff hD_pos.ne' hD2_pos.ne']
    have hprod : Real.exp (-β * x) * Real.exp (β * x) = 1 := by
      rw [← Real.exp_add]
      have h0 : -β * x + β * x = 0 := by ring
      rw [h0, Real.exp_zero]
    nlinarith
  have hfrac2 : β / (Real.exp (β * x) - 1) ≤ 1 / x := by
    calc β / (Real.exp (β * x) - 1) ≤ β / (β * x) :=
          div_le_div_of_nonneg_left hβ.le (mul_pos hβ hx) (exp_sub_one_ge (β * x))
      _ = 1 / x := by field_simp [hβ.ne']
  have hxinv : 0 < 1 / x := div_pos zero_lt_one hx
  rw [hsplit1, hident, show 3 / x = 3 * (1 / x) by ring]
  linarith

private lemma strictMonoOn_utilityCoreF {c α : ℝ} (hc : c < 2) (hα : 0 < α) (hαb : α ≤ 2 - c) :
    StrictMonoOn (utilityCoreF c α) (Ioi 0) := by
  let df : ℝ → ℝ := fun x ↦ utilityCoreF c α x *
    (3 / x + (2 - c) - α * Real.exp (α * x) / (Real.exp (α * x) - 1))
  have hcont : ContinuousOn (utilityCoreF c α) (Ioi 0) := fun x hx ↦
    (hasDerivAt_utilityCoreF hα hx).continuousAt.continuousWithinAt
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := df) (convex_Ioi 0) hcont ?_ ?_
  · rw [interior_Ioi]
    exact fun x hx ↦ (hasDerivAt_utilityCoreF hα hx).hasDerivWithinAt
  · rw [interior_Ioi]
    intro x hx
    exact mul_pos (utilityCoreF_pos hc hα hx) (log_deriv_lower_F hα hαb hx)

private lemma strictMonoOn_utilityCoreG {c α β : ℝ} (hc : c < 2) (hα : 0 < α) (hαb : α ≤ 2 - c)
    (hβ : 0 < β) :
    StrictMonoOn (utilityCoreG c α β) (Ioi 0) := by
  let dg : ℝ → ℝ := fun x ↦ utilityCoreG c α β x *
    (3 / x + (2 - c) - α * Real.exp (α * x) / (Real.exp (α * x) - 1) -
      β * Real.exp (-β * x) / (1 - Real.exp (-β * x)))
  have hcont : ContinuousOn (utilityCoreG c α β) (Ioi 0) := fun x hx ↦
    (hasDerivAt_utilityCoreG hα hβ hx).continuousAt.continuousWithinAt
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := dg) (convex_Ioi 0) hcont ?_ ?_
  · rw [interior_Ioi]
    exact fun x hx ↦ (hasDerivAt_utilityCoreG hα hβ hx).hasDerivWithinAt
  · rw [interior_Ioi]
    intro x hx
    have hD_pos : 0 < 1 - Real.exp (-β * x) := by
      rw [neg_mul]
      exact one_sub_exp_neg_pos (mul_pos hβ hx)
    have hG_pos : 0 < utilityCoreG c α β x :=
      div_pos (utilityCoreF_pos hc hα hx) hD_pos
    exact mul_pos hG_pos (log_deriv_lower_G hα hαb hβ hx)

private lemma utilityCoreF_mvt_bound {c α x : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hα : 0 < α) (hαb : α ≤ 2 - c) (hx0 : 0 < x) (hx1 : x < 1) :
    0 ≤ utilityCoreF c α x - utilityCoreF c α ((1 - c) ^ 2 * x) ∧
      utilityCoreF c α x - utilityCoreF c α ((1 - c) ^ 2 * x) ≤
        (80 * Real.exp 2 / α) * c * x ^ 2 := by
  set y := (1 - c) ^ 2 * x
  have hy_pos : 0 < y := by
    have : 0 < 1 - c := by linarith
    positivity
  have hy_lt_x : y < x := by
    have : (1 - c) ^ 2 < 1 := by nlinarith
    nlinarith
  have hmono := strictMonoOn_utilityCoreF (by linarith) hα hαb
  have hnonneg : 0 ≤ utilityCoreF c α x - utilityCoreF c α y :=
    sub_nonneg.mpr (hmono hy_pos hx0 hy_lt_x).le
  have hcont : ContinuousOn (utilityCoreF c α) (Icc y x) := fun z hz ↦
    (hasDerivAt_utilityCoreF hα (hy_pos.trans_le hz.1)).continuousAt.continuousWithinAt
  let df : ℝ → ℝ := fun z ↦ utilityCoreF c α z *
    (3 / z + (2 - c) - α * Real.exp (α * z) / (Real.exp (α * z) - 1))
  have hdiff : ∀ z ∈ Ioo y x, HasDerivAt (utilityCoreF c α) (df z) z :=
    fun z hz ↦ hasDerivAt_utilityCoreF hα (hy_pos.trans hz.1)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (utilityCoreF c α) df hy_lt_x hcont hdiff
  have hξ0 : 0 < ξ := hy_pos.trans hξ.1
  have hξ1 : ξ < 1 := hξ.2.trans hx1
  have hFξ_pos : 0 < utilityCoreF c α ξ := utilityCoreF_pos (by linarith) hα hξ0
  have hFξ_le : utilityCoreF c α ξ ≤ (8 * Real.exp 2 / α) * ξ ^ 2 :=
    utilityCoreF_le hc0 hc1 hα hξ0 hξ1
  have hterm_nonneg : 0 ≤ α * Real.exp (α * ξ) / (Real.exp (α * ξ) - 1) :=
    div_nonneg (by positivity) (exp_sub_one_pos (mul_pos hα hξ0)).le
  have hderiv_le : utilityCoreF c α ξ *
      (3 / ξ + (2 - c) - α * Real.exp (α * ξ) / (Real.exp (α * ξ) - 1)) ≤
      (40 * Real.exp 2 / α) * x := by
    calc utilityCoreF c α ξ *
          (3 / ξ + (2 - c) - α * Real.exp (α * ξ) / (Real.exp (α * ξ) - 1))
        ≤ utilityCoreF c α ξ * (3 / ξ + 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hFξ_pos.le
          linarith
      _ ≤ ((8 * Real.exp 2 / α) * ξ ^ 2) * (3 / ξ + 2) :=
          mul_le_mul_of_nonneg_right hFξ_le (by positivity)
      _ = (8 * Real.exp 2 / α) * (3 * ξ + 2 * ξ ^ 2) := by
          field_simp [hξ0.ne', hα.ne']
      _ ≤ (8 * Real.exp 2 / α) * (5 * x) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hξ_sq : ξ ^ 2 ≤ ξ := by nlinarith
          have hξx : ξ ≤ x := hξ.2.le
          linarith
      _ = (40 * Real.exp 2 / α) * x := by ring
  have hxy_pos : 0 < x - y := sub_pos.mpr hy_lt_x
  have hxy_le : x - y ≤ 2 * c * x := by
    change x - (1 - c) ^ 2 * x ≤ 2 * c * x
    nlinarith
  have hdiff_eq : utilityCoreF c α x - utilityCoreF c α y =
      utilityCoreF c α ξ *
        (3 / ξ + (2 - c) - α * Real.exp (α * ξ) / (Real.exp (α * ξ) - 1)) * (x - y) := by
    exact ((eq_div_iff hxy_pos.ne').mp hslope).symm
  refine ⟨hnonneg, ?_⟩
  rw [hdiff_eq]
  calc utilityCoreF c α ξ *
        (3 / ξ + (2 - c) - α * Real.exp (α * ξ) / (Real.exp (α * ξ) - 1)) * (x - y)
      ≤ ((40 * Real.exp 2 / α) * x) * (2 * c * x) := by
        have hpos_slope : 0 ≤ utilityCoreF c α ξ *
            (3 / ξ + (2 - c) - α * Real.exp (α * ξ) / (Real.exp (α * ξ) - 1)) := by
          exact mul_nonneg hFξ_pos.le (log_deriv_lower_F hα hαb hξ0).le
        exact mul_le_mul hderiv_le hxy_le hxy_pos.le (by positivity)
    _ = (80 * Real.exp 2 / α) * c * x ^ 2 := by ring

private lemma utilityCoreG_mvt_bound {c α β x : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hα : 0 < α) (hαb : α ≤ 2 - c) (hβ : 0 < β) (hx0 : 0 < x) (hx1 : x < 1) :
    0 ≤ utilityCoreG c α β x - utilityCoreG c α β ((1 - c) ^ 2 * x) ∧
      utilityCoreG c α β x - utilityCoreG c α β ((1 - c) ^ 2 * x) ≤
        (80 * Real.exp 2 / α) * (c / (1 - Real.exp (-β * x))) * x ^ 2 := by
  set y := (1 - c) ^ 2 * x
  have hy_pos : 0 < y := by
    have : 0 < 1 - c := by linarith
    positivity
  have hy_lt_x : y < x := by
    have : (1 - c) ^ 2 < 1 := by nlinarith
    nlinarith
  have hmono := strictMonoOn_utilityCoreG (by linarith) hα hαb hβ
  have hnonneg : 0 ≤ utilityCoreG c α β x - utilityCoreG c α β y :=
    sub_nonneg.mpr (hmono hy_pos hx0 hy_lt_x).le
  have hcont : ContinuousOn (utilityCoreG c α β) (Icc y x) := fun z hz ↦
    (hasDerivAt_utilityCoreG hα hβ (hy_pos.trans_le hz.1)).continuousAt.continuousWithinAt
  let dg : ℝ → ℝ := fun z ↦ utilityCoreG c α β z *
    (3 / z + (2 - c) - α * Real.exp (α * z) / (Real.exp (α * z) - 1) -
      β * Real.exp (-β * z) / (1 - Real.exp (-β * z)))
  have hdiff : ∀ z ∈ Ioo y x, HasDerivAt (utilityCoreG c α β) (dg z) z :=
    fun z hz ↦ hasDerivAt_utilityCoreG hα hβ (hy_pos.trans hz.1)
  obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (utilityCoreG c α β) dg hy_lt_x hcont hdiff
  have hη0 : 0 < η := hy_pos.trans hη.1
  have hη1 : η < 1 := hη.2.trans hx1
  have hDη_pos : 0 < 1 - Real.exp (-β * η) := by
    rw [neg_mul]
    exact one_sub_exp_neg_pos (mul_pos hβ hη0)
  have hGη_pos : 0 < utilityCoreG c α β η :=
    div_pos (utilityCoreF_pos (by linarith) hα hη0) hDη_pos
  have hFη_le : utilityCoreF c α η ≤ (8 * Real.exp 2 / α) * η ^ 2 :=
    utilityCoreF_le hc0 hc1 hα hη0 hη1
  have h1_nonneg : 0 ≤ α * Real.exp (α * η) / (Real.exp (α * η) - 1) :=
    div_nonneg (by positivity) (exp_sub_one_pos (mul_pos hα hη0)).le
  have h2_nonneg : 0 ≤ β * Real.exp (-β * η) / (1 - Real.exp (-β * η)) :=
    div_nonneg (by positivity) hDη_pos.le
  have hderiv_le : utilityCoreG c α β η *
      (3 / η + (2 - c) - α * Real.exp (α * η) / (Real.exp (α * η) - 1) -
        β * Real.exp (-β * η) / (1 - Real.exp (-β * η))) ≤
      (40 * Real.exp 2 / α) * (x / (1 - Real.exp (-β * x))) := by
    calc utilityCoreG c α β η *
          (3 / η + (2 - c) - α * Real.exp (α * η) / (Real.exp (α * η) - 1) -
            β * Real.exp (-β * η) / (1 - Real.exp (-β * η)))
        ≤ utilityCoreG c α β η * (3 / η + 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hGη_pos.le
          linarith
      _ = (utilityCoreF c α η * (3 / η + 2)) / (1 - Real.exp (-β * η)) := by
          unfold utilityCoreG
          ring
      _ ≤ (((8 * Real.exp 2 / α) * η ^ 2) * (3 / η + 2)) / (1 - Real.exp (-β * η)) := by
          refine div_le_div_of_nonneg_right ?_ hDη_pos.le
          exact mul_le_mul_of_nonneg_right hFη_le (by positivity)
      _ = (8 * Real.exp 2 / α) * ((3 * η + 2 * η ^ 2) / (1 - Real.exp (-β * η))) := by
          field_simp [hη0.ne', hα.ne', hDη_pos.ne']
      _ ≤ (8 * Real.exp 2 / α) * ((5 * η) / (1 - Real.exp (-β * η))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine div_le_div_of_nonneg_right ?_ hDη_pos.le
          nlinarith
      _ = (40 * Real.exp 2 / α) * (η / (1 - Real.exp (-β * η))) := by ring
      _ ≤ (40 * Real.exp 2 / α) * (x / (1 - Real.exp (-β * x))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_one_sub_exp_neg_mono hβ hη0 hη.2.le
  have hxy_pos : 0 < x - y := sub_pos.mpr hy_lt_x
  have hxy_le : x - y ≤ 2 * c * x := by
    change x - (1 - c) ^ 2 * x ≤ 2 * c * x
    nlinarith
  have hdiff_eq : utilityCoreG c α β x - utilityCoreG c α β y =
      utilityCoreG c α β η *
        (3 / η + (2 - c) - α * Real.exp (α * η) / (Real.exp (α * η) - 1) -
          β * Real.exp (-β * η) / (1 - Real.exp (-β * η))) * (x - y) := by
    exact ((eq_div_iff hxy_pos.ne').mp hslope).symm
  refine ⟨hnonneg, ?_⟩
  rw [hdiff_eq]
  have hDx_pos : 0 < 1 - Real.exp (-β * x) := by
    rw [neg_mul]
    exact one_sub_exp_neg_pos (mul_pos hβ hx0)
  calc utilityCoreG c α β η *
        (3 / η + (2 - c) - α * Real.exp (α * η) / (Real.exp (α * η) - 1) -
          β * Real.exp (-β * η) / (1 - Real.exp (-β * η))) * (x - y)
      ≤ ((40 * Real.exp 2 / α) * (x / (1 - Real.exp (-β * x)))) * (2 * c * x) := by
        have hpos_slope : 0 ≤ utilityCoreG c α β η *
            (3 / η + (2 - c) - α * Real.exp (α * η) / (Real.exp (α * η) - 1) -
              β * Real.exp (-β * η) / (1 - Real.exp (-β * η))) :=
          mul_nonneg hGη_pos.le (log_deriv_lower_G hα hαb hβ hη0).le
        exact mul_le_mul hderiv_le hxy_le hxy_pos.le (by positivity)
    _ = (80 * Real.exp 2 / α) * (c / (1 - Real.exp (-β * x))) * x ^ 2 := by
        field_simp [hα.ne', hDx_pos.ne']
        ring

/-! ### Step-Size Utility Functions and Companion Functions -/

/-- Auxiliary calculus function `f(x) = (2 - c)^3 x^3 e^{(2 - c) x} / (e^{(1 - c) x} - 1)` for
bounding telescoping discretization weights in the exponentially decaying step-size regime. -/
def utilityF (c x : ℝ) : ℝ :=
  (2 - c) ^ 3 * x ^ 3 * Real.exp ((2 - c) * x) / (Real.exp ((1 - c) * x) - 1)

theorem utilityF_def (c x : ℝ) :
    utilityF c x =
      (2 - c) ^ 3 * x ^ 3 * Real.exp ((2 - c) * x) / (Real.exp ((1 - c) * x) - 1) := by
  rfl

/-- Auxiliary calculus function
`g(x) = f(x) / (1 - e^{-((1 - c)^2 / c) x})` pairing `utilityF` with the Ornstein–Uhlenbeck
variance factor. -/
def utilityG (c x : ℝ) : ℝ :=
  utilityF c x / (1 - Real.exp (-((1 - c) ^ 2 / c) * x))

theorem utilityG_def (c x : ℝ) :
    utilityG c x = utilityF c x / (1 - Real.exp (-((1 - c) ^ 2 / c) * x)) := by
  rfl

private lemma utilityF_eq_core (c : ℝ) : utilityF c = utilityCoreF c (1 - c) := by
  rfl

private lemma utilityG_eq_core (c : ℝ) :
    utilityG c = utilityCoreG c (1 - c) ((1 - c) ^ 2 / c) := by
  rfl

/-- For `c ∈ (0, 1 / 2)`, `utilityF c` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_utilityF {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) :
    StrictMonoOn (utilityF c) (Ioo (0 : ℝ) 1) := by
  rw [utilityF_eq_core]
  exact (strictMonoOn_utilityCoreF (by linarith [hc.2]) (by linarith [hc.2])
    (by linarith)).mono Ioo_subset_Ioi_self

/-- For `c ∈ (0, 1 / 2)`, `utilityG c` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_utilityG {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) :
    StrictMonoOn (utilityG c) (Ioo (0 : ℝ) 1) := by
  rw [utilityG_eq_core]
  have hc0 := hc.1
  have h1c : 0 < 1 - c := by linarith [hc.2]
  exact (strictMonoOn_utilityCoreG (by linarith [hc.2]) h1c (by linarith)
    (by positivity)).mono Ioo_subset_Ioi_self

/-- Explicit Mean Value Theorem difference bounds for `utilityF` and `utilityG` with constant
`160 * e^2` on `c ∈ (0, 1 / 2)` and `x ∈ (0, 1)`. -/
theorem utility_bounds_explicit {c x : ℝ} (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    (0 ≤ utilityF c x - utilityF c ((1 - c) ^ 2 * x) ∧
      utilityF c x - utilityF c ((1 - c) ^ 2 * x) ≤ 160 * Real.exp 2 * c * x ^ 2) ∧
    (0 ≤ utilityG c x - utilityG c ((1 - c) ^ 2 * x) ∧
      utilityG c x - utilityG c ((1 - c) ^ 2 * x) ≤
        160 * Real.exp 2 * (c / (1 - Real.exp (-((1 - c) ^ 2 / c) * x))) * x ^ 2) := by
  have hc0 := hc.1
  have hc1 := hc.2
  have h1c : 1 / 2 < 1 - c := by linarith
  have hF := utilityCoreF_mvt_bound hc0 hc1 (α := 1 - c) (by linarith) (by linarith) hx.1 hx.2
  have hG := utilityCoreG_mvt_bound hc0 hc1 (α := 1 - c) (β := (1 - c) ^ 2 / c)
    (by linarith) (by linarith) (by positivity) hx.1 hx.2
  have hconst : 80 * Real.exp 2 / (1 - c) ≤ 160 * Real.exp 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.exp_pos (2 : ℝ)]
  refine ⟨⟨hF.1, hF.2.trans ?_⟩, ⟨hG.1, hG.2.trans ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hc0.le) (sq_nonneg x)
  · have hx0 : 0 < x := hx.1
    have hD : 0 < 1 - Real.exp (-((1 - c) ^ 2 / c) * x) := by
      rw [neg_mul]
      exact one_sub_exp_neg_pos (u := ((1 - c) ^ 2 / c) * x) (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hconst (div_nonneg hc0.le hD.le)) (sq_nonneg x)

/-- Uniform absolute-constant difference bounds for `utilityF` and `utilityG` across all
`c ∈ (0, 1 / 2)` and `x ∈ (0, 1)`. -/
theorem utility_lemma :
    ∃ C_f > 0, ∃ C_g > 0, ∀ c ∈ Ioo (0 : ℝ) (1 / 2), ∀ x ∈ Ioo (0 : ℝ) 1,
      (0 ≤ utilityF c x - utilityF c ((1 - c) ^ 2 * x) ∧
        utilityF c x - utilityF c ((1 - c) ^ 2 * x) ≤ C_f * c * x ^ 2) ∧
      (0 ≤ utilityG c x - utilityG c ((1 - c) ^ 2 * x) ∧
        utilityG c x - utilityG c ((1 - c) ^ 2 * x) ≤
          C_g * (c / (1 - Real.exp (-((1 - c) ^ 2 / c) * x))) * x ^ 2) :=
  ⟨160 * Real.exp 2, by positivity, 160 * Real.exp 2, by positivity,
    fun _ hc _ hx ↦ utility_bounds_explicit hc hx⟩

/-- Factor-of-two companion function
`f_2(x) = (2 - c)^3 x^3 e^{(2 - c) x} / (e^{2 (1 - c) x} - 1)` matching the exact denominator
`e^{2 h_{k+1}} - 1` of the rescaled discretization telescoping sum when `t_{k+2} ≤ 1`. -/
def utilityF2 (c x : ℝ) : ℝ :=
  (2 - c) ^ 3 * x ^ 3 * Real.exp ((2 - c) * x) / (Real.exp (2 * (1 - c) * x) - 1)

theorem utilityF2_def (c x : ℝ) :
    utilityF2 c x =
      (2 - c) ^ 3 * x ^ 3 * Real.exp ((2 - c) * x) / (Real.exp (2 * (1 - c) * x) - 1) := by
  rfl

/-- Factor-of-two companion function
`g_2(x) = f_2(x) / (1 - e^{-2 ((1 - c)^2 / c) x})` matching the exact denominator
`(e^{2 h_{k+1}} - 1)(1 - e^{-2 t_k})` when `t_{k+2} ≤ 1`. -/
def utilityG2 (c x : ℝ) : ℝ :=
  utilityF2 c x / (1 - Real.exp (-2 * ((1 - c) ^ 2 / c) * x))

theorem utilityG2_def (c x : ℝ) :
    utilityG2 c x = utilityF2 c x / (1 - Real.exp (-2 * ((1 - c) ^ 2 / c) * x)) := by
  rfl

private lemma utilityF2_eq_core (c : ℝ) : utilityF2 c = utilityCoreF c (2 * (1 - c)) := by
  rfl

private lemma utilityG2_eq_core (c : ℝ) :
    utilityG2 c = utilityCoreG c (2 * (1 - c)) (2 * ((1 - c) ^ 2 / c)) := by
  ext x
  simp only [utilityG2, utilityF2_eq_core, utilityCoreG]
  ring_nf

/-- For `c ∈ (0, 1 / 2)`, `utilityF2 c` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_utilityF2 {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) :
    StrictMonoOn (utilityF2 c) (Ioo (0 : ℝ) 1) := by
  rw [utilityF2_eq_core]
  exact (strictMonoOn_utilityCoreF (by linarith [hc.2]) (by linarith [hc.2])
    (by linarith [hc.1])).mono Ioo_subset_Ioi_self

/-- For `c ∈ (0, 1 / 2)`, `utilityG2 c` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_utilityG2 {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (1 / 2)) :
    StrictMonoOn (utilityG2 c) (Ioo (0 : ℝ) 1) := by
  rw [utilityG2_eq_core]
  have hc0 := hc.1
  have h1c : 0 < 1 - c := by linarith [hc.2]
  exact (strictMonoOn_utilityCoreG (by linarith [hc.2]) (by linarith [hc.2])
    (by linarith [hc.1]) (by positivity)).mono Ioo_subset_Ioi_self

/-- Explicit Mean Value Theorem difference bounds for `utilityF2` and `utilityG2` with constant
`80 * e^2` on `c ∈ (0, 1 / 2)` and `x ∈ (0, 1)`. -/
theorem utility_two_bounds_explicit {c x : ℝ} (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    (0 ≤ utilityF2 c x - utilityF2 c ((1 - c) ^ 2 * x) ∧
      utilityF2 c x - utilityF2 c ((1 - c) ^ 2 * x) ≤ 80 * Real.exp 2 * c * x ^ 2) ∧
    (0 ≤ utilityG2 c x - utilityG2 c ((1 - c) ^ 2 * x) ∧
      utilityG2 c x - utilityG2 c ((1 - c) ^ 2 * x) ≤
        80 * Real.exp 2 * (c / (1 - Real.exp (-2 * ((1 - c) ^ 2 / c) * x))) * x ^ 2) := by
  have hc0 := hc.1
  have hc1 := hc.2
  have h1c : 0 < 1 - c := by linarith
  have hα1 : 1 < 2 * (1 - c) := by linarith
  have hF := utilityCoreF_mvt_bound hc0 hc1 (α := 2 * (1 - c)) (by linarith) (by linarith)
    hx.1 hx.2
  have hG := utilityCoreG_mvt_bound hc0 hc1 (α := 2 * (1 - c)) (β := 2 * ((1 - c) ^ 2 / c))
    (by linarith) (by linarith) (by positivity) hx.1 hx.2
  have hconst : 80 * Real.exp 2 / (2 * (1 - c)) ≤ 80 * Real.exp 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.exp_pos (2 : ℝ)]
  have hG_eq : ∀ z, utilityG2 c z = utilityCoreG c (2 * (1 - c)) (2 * ((1 - c) ^ 2 / c)) z := by
    intro z
    rw [utilityG2_eq_core]
  have hexp_eq : -2 * ((1 - c) ^ 2 / c) * x = -(2 * ((1 - c) ^ 2 / c)) * x := by ring
  refine ⟨⟨hF.1, hF.2.trans ?_⟩, ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hc0.le) (sq_nonneg x)
  · rw [hG_eq x, hG_eq ((1 - c) ^ 2 * x), hexp_eq]
    refine ⟨hG.1, hG.2.trans ?_⟩
    have hx0 : 0 < x := hx.1
    have hD : 0 < 1 - Real.exp (-(2 * ((1 - c) ^ 2 / c)) * x) := by
      rw [neg_mul]
      exact one_sub_exp_neg_pos (u := 2 * ((1 - c) ^ 2 / c) * x) (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hconst (div_nonneg hc0.le hD.le)) (sq_nonneg x)

/-- Uniform absolute-constant difference bounds for `utilityF2` and `utilityG2` across all
`c ∈ (0, 1 / 2)` and `x ∈ (0, 1)`. -/
theorem utility_lemma_two :
    ∃ C_f > 0, ∃ C_g > 0, ∀ c ∈ Ioo (0 : ℝ) (1 / 2), ∀ x ∈ Ioo (0 : ℝ) 1,
      (0 ≤ utilityF2 c x - utilityF2 c ((1 - c) ^ 2 * x) ∧
        utilityF2 c x - utilityF2 c ((1 - c) ^ 2 * x) ≤ C_f * c * x ^ 2) ∧
      (0 ≤ utilityG2 c x - utilityG2 c ((1 - c) ^ 2 * x) ∧
        utilityG2 c x - utilityG2 c ((1 - c) ^ 2 * x) ≤
          C_g * (c / (1 - Real.exp (-2 * ((1 - c) ^ 2 / c) * x))) * x ^ 2) :=
  ⟨80 * Real.exp 2, by positivity, 80 * Real.exp 2, by positivity,
    fun _ hc _ hx ↦ utility_two_bounds_explicit hc hx⟩

/-! ### Grid Monotonicity, Step Ratios, and Variance Comparisons -/

/-- Every grid point `t j` with `j ≤ K + 1` in a valid grid is strictly positive and at least
`δ`. -/
theorem IsValidGrid.delta_le {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (ht : IsValidGrid t K δ T)
    {j : ℕ} (hj : j ≤ K + 1) : δ ≤ t j := by
  induction j with
  | zero => exact ht.t_zero.symm.le
  | succ n ih =>
    exact (ih (by omega)).trans (ht.strict_mono n (by omega)).le

/-- Every grid point `t j` with `j ≤ K + 1` in a valid grid is strictly positive. -/
theorem IsValidGrid.t_pos {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (ht : IsValidGrid t K δ T)
    {j : ℕ} (hj : j ≤ K + 1) : 0 < t j :=
  ht.delta_pos.trans_le (ht.delta_le hj)

/-- A valid grid is strictly increasing on `{0, ..., K + 1}`. -/
theorem IsValidGrid.lt_of_lt {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (ht : IsValidGrid t K δ T)
    {i j : ℕ} (hij : i < j) (hj : j ≤ K + 1) : t i < t j := by
  induction j with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
    · exact ht.strict_mono i (by omega)
    · exact (ih hlt (by omega)).trans (ht.strict_mono n (by omega))

/-- A valid grid is nondecreasing on `{0, ..., K + 1}`. -/
theorem IsValidGrid.le_of_le {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (ht : IsValidGrid t K δ T)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ K + 1) : t i ≤ t j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (ht.lt_of_lt hlt hj).le

/-- Every step size `stepSize t k` for `1 ≤ k ≤ K + 1` in a valid grid is strictly positive. -/
theorem IsValidGrid.stepSize_pos {t : ℕ → ℝ} {K : ℕ} {δ T : ℝ} (ht : IsValidGrid t K δ T)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K + 1) : 0 < stepSize t k := by
  rw [stepSize_apply, sub_pos]
  exact ht.lt_of_lt (by omega) hkK

/-- Any valid discretization grid satisfying `IsStepSchedule t K c` has `0 < c`. -/
theorem stepSchedule_pos {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ} (ht : IsValidGrid t K δ T)
    (hsched : IsStepSchedule t K c) : 0 < c := by
  rw [isStepSchedule_iff] at hsched
  have h1 : 0 < stepSize t 1 := ht.stepSize_pos le_rfl (by omega)
  rw [hsched 1 le_rfl (by omega)] at h1
  have hm : 0 < min 1 (t 1) := lt_min zero_lt_one (ht.t_pos (by omega))
  exact pos_of_mul_pos_left h1 hm.le

/-- Under `IsStepSchedule t K c`, the step sizes `stepSize t k` are nondecreasing in `k`. -/
theorem stepSize_mono {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ} (ht : IsValidGrid t K δ T)
    (hsched : IsStepSchedule t K c) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ K + 1) :
    stepSize t i ≤ stepSize t j := by
  have hc : 0 ≤ c := (stepSchedule_pos ht hsched).le
  rw [isStepSchedule_iff] at hsched
  rw [hsched i hi (hij.trans hj), hsched j (hi.trans hij) hj]
  exact mul_le_mul_of_nonneg_left (min_le_min_left 1 (ht.le_of_le hij hj)) hc

/-- Under `IsStepSchedule t K c`, every step size is at most `c`. -/
theorem stepSize_le_rate {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ} (ht : IsValidGrid t K δ T)
    (hsched : IsStepSchedule t K c) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K + 1) :
    stepSize t k ≤ c := by
  have hc : 0 ≤ c := (stepSchedule_pos ht hsched).le
  rw [isStepSchedule_iff] at hsched
  rw [hsched k hk1 hkK]
  exact mul_le_of_le_one_right hc (min_le_left 1 (t k))

/-- Under `IsStepSchedule t K c`, when `t k ≤ 1`, `stepSize t k = c * t k` and
`t (k - 1) = (1 - c) * t k`. -/
theorem stepSize_and_pred_of_le_one {t : ℕ → ℝ} {K : ℕ} {c : ℝ}
    (hsched : IsStepSchedule t K c) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K + 1) (htk : t k ≤ 1) :
    stepSize t k = c * t k ∧ t (k - 1) = (1 - c) * t k := by
  rw [isStepSchedule_iff] at hsched
  have hs : stepSize t k = c * t k := by
    rw [hsched k hk1 hkK, min_eq_right htk]
  refine ⟨hs, ?_⟩
  rw [stepSize_apply] at hs
  linarith

/-- Under `IsStepSchedule t K c`, when `1 ≤ t k`, `stepSize t k = c` and `t (k - 1) = t k - c`. -/
theorem stepSize_and_pred_of_one_le {t : ℕ → ℝ} {K : ℕ} {c : ℝ}
    (hsched : IsStepSchedule t K c) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K + 1) (htk : 1 ≤ t k) :
    stepSize t k = c ∧ t (k - 1) = t k - c := by
  rw [isStepSchedule_iff] at hsched
  have hs : stepSize t k = c := by
    rw [hsched k hk1 hkK, min_eq_left htk, mul_one]
  refine ⟨hs, ?_⟩
  rw [stepSize_apply] at hs
  linarith

/-- For every `1 ≤ k ≤ K + 1`, `(1 - c) * t k ≤ t (k - 1)`. -/
theorem one_sub_mul_t_le_pred {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ} (ht : IsValidGrid t K δ T)
    (hsched : IsStepSchedule t K c) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K + 1) :
    (1 - c) * t k ≤ t (k - 1) := by
  have hc : 0 ≤ c := (stepSchedule_pos ht hsched).le
  rw [isStepSchedule_iff] at hsched
  have hs := hsched k hk1 hkK
  rw [stepSize_apply] at hs
  have hmin : c * min 1 (t k) ≤ c * t k := mul_le_mul_of_nonneg_left (min_le_right 1 (t k)) hc
  linarith

/-- For every `2 ≤ k ≤ K + 1` with `c < 1`, `(1 - c) ^ 2 * t k ≤ t (k - 2)`. -/
theorem sq_one_sub_mul_t_le_sub_two {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ} (ht : IsValidGrid t K δ T)
    (hsched : IsStepSchedule t K c) (hc1 : c < 1) {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    (1 - c) ^ 2 * t k ≤ t (k - 2) := by
  have h1 : (1 - c) * t k ≤ t (k - 1) := one_sub_mul_t_le_pred ht hsched (by omega) hkK
  have h2 : (1 - c) * t (k - 1) ≤ t (k - 2) := by
    have := one_sub_mul_t_le_pred ht hsched (k := k - 1) (by omega) (by omega)
    have hidx : k - 1 - 1 = k - 2 := by omega
    rwa [hidx] at this
  have hpos : 0 ≤ 1 - c := by linarith
  calc (1 - c) ^ 2 * t k = (1 - c) * ((1 - c) * t k) := by ring
    _ ≤ (1 - c) * t (k - 1) := mul_le_mul_of_nonneg_left h1 hpos
    _ ≤ t (k - 2) := h2

/-- Consecutive step sizes satisfy `(1 - c) * stepSize t k ≤ stepSize t (k - 1)` for all
`2 ≤ k ≤ K + 1` when `c < 1`. -/
theorem one_sub_mul_stepSize_le_pred {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ} (ht : IsValidGrid t K δ T)
    (hsched : IsStepSchedule t K c) (hc1 : c < 1) {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    (1 - c) * stepSize t k ≤ stepSize t (k - 1) := by
  have hc0 : 0 ≤ c := (stepSchedule_pos ht hsched).le
  rw [isStepSchedule_iff] at hsched
  have hmk_le1 : (1 - c) * min 1 (t k) ≤ 1 := by
    have hm1 : min 1 (t k) ≤ 1 := min_le_left 1 (t k)
    have hm0 : 0 ≤ min 1 (t k) := le_min zero_le_one (ht.t_pos hkK).le
    nlinarith
  have hpred_ge : (1 - c) * min 1 (t k) ≤ t (k - 1) := by
    have hs := hsched k (by omega) hkK
    rw [stepSize_apply] at hs
    have hle : min 1 (t k) ≤ t k := min_le_right 1 (t k)
    linarith
  rw [hsched k (by omega) hkK, hsched (k - 1) (by omega) (by omega)]
  have hmin : (1 - c) * min 1 (t k) ≤ min 1 (t (k - 1)) := le_min hmk_le1 hpred_ge
  calc (1 - c) * (c * min 1 (t k)) = c * ((1 - c) * min 1 (t k)) := by ring
    _ ≤ c * min 1 (t (k - 1)) := mul_le_mul_of_nonneg_left hmin hc0

/-- When `c ∈ (0, 1 / 2)`, consecutive step sizes satisfy `stepSize t k ≤ 2 * stepSize t (k - 1)`
for all `2 ≤ k ≤ K + 1`. -/
theorem stepSize_le_two_mul_pred {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ} (ht : IsValidGrid t K δ T)
    (hsched : IsStepSchedule t K c) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    stepSize t k ≤ 2 * stepSize t (k - 1) := by
  have h1 := one_sub_mul_stepSize_le_pred ht hsched (by linarith [hc.2]) hk2 hkK
  have hs_pos : 0 < stepSize t k := ht.stepSize_pos (by omega) hkK
  have h1c : 1 / 2 ≤ 1 - c := by linarith [hc.2]
  nlinarith

/-- When `c ∈ (0, 1 / 2)`, the Ornstein–Uhlenbeck variances at `t k` and `t (k - 2)` satisfy
`ouVariance (t k) ≤ 4 * ouVariance (t (k - 2))` for all `2 ≤ k ≤ K + 1`. -/
theorem ouVariance_le_four_mul_sub_two {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ}
    (ht : IsValidGrid t K δ T) (hsched : IsStepSchedule t K c) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    ouVariance (t k) ≤ 4 * ouVariance (t (k - 2)) := by
  have htk_pos : 0 < t k := ht.t_pos hkK
  have h1c : 1 / 4 ≤ (1 - c) ^ 2 := by nlinarith [hc.2]
  have ht2 : (1 / 4) * t k ≤ t (k - 2) := by
    calc (1 / 4) * t k ≤ (1 - c) ^ 2 * t k := mul_le_mul_of_nonneg_right h1c htk_pos.le
      _ ≤ t (k - 2) := sq_one_sub_mul_t_le_sub_two ht hsched (by linarith [hc.2]) hk2 hkK
  set w := Real.exp (-t k / 2)
  have hw0 : 0 < w := Real.exp_pos _
  have hw1 : w < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hw4 : w ^ 4 = Real.exp (-2 * t k) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hexp_le : Real.exp (-2 * t (k - 2)) ≤ w :=
    Real.exp_le_exp.mpr (by linarith)
  rw [ouVariance_def, ouVariance_def, ← hw4]
  have hpoly : 1 - w ^ 4 ≤ 4 * (1 - w) := by
    have h1 : 1 - w ^ 4 = (1 - w) * (1 + w + w ^ 2 + w ^ 3) := by ring
    have hsum : 1 + w + w ^ 2 + w ^ 3 ≤ 4 := by
      have hw2 : w ^ 2 ≤ 1 := by nlinarith
      have hw3 : w ^ 3 ≤ 1 := by nlinarith
      linarith
    calc 1 - w ^ 4 = (1 - w) * (1 + w + w ^ 2 + w ^ 3) := h1
      _ ≤ (1 - w) * 4 := mul_le_mul_of_nonneg_left hsum (by linarith)
      _ = 4 * (1 - w) := by ring
  linarith

/-- When `c ∈ (0, 1 / 2)`, every step size satisfies `stepSize t k ≤ 4 * c * ouVariance (t (k - 2))`
for all `2 ≤ k ≤ K + 1`. -/
theorem stepSize_le_four_mul_ouVariance_sub_two {t : ℕ → ℝ} {K : ℕ} {δ T c : ℝ}
    (ht : IsValidGrid t K δ T) (hsched : IsStepSchedule t K c) (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K + 1) :
    stepSize t k ≤ 4 * c * ouVariance (t (k - 2)) := by
  have htk_pos : 0 < t k := ht.t_pos hkK
  have hm_pos : 0 < min 1 (t k) := lt_min zero_lt_one htk_pos
  have hm_le1 : min 1 (t k) ≤ 1 := min_le_left 1 (t k)
  have h1c : 1 / 4 ≤ (1 - c) ^ 2 := by nlinarith [hc.2]
  have ht2 : (1 / 2) * min 1 (t k) ≤ 2 * t (k - 2) := by
    have hsub := sq_one_sub_mul_t_le_sub_two ht hsched (by linarith [hc.2]) hk2 hkK
    have hm_le_t : min 1 (t k) ≤ t k := min_le_right 1 (t k)
    nlinarith
  have hou : min 1 (t k) / 4 ≤ ouVariance (t (k - 2)) := by
    rw [ouVariance_def]
    have h1 := one_sub_exp_neg_ge_half (u := (1 / 2) * min 1 (t k)) (by positivity) (by linarith)
    have h2 : Real.exp (-2 * t (k - 2)) ≤ Real.exp (-((1 / 2) * min 1 (t k))) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  rw [isStepSchedule_iff] at hsched
  calc stepSize t k = c * min 1 (t k) := hsched k (by omega) hkK
    _ ≤ c * (4 * ouVariance (t (k - 2))) :=
        mul_le_mul_of_nonneg_left (by linarith) hc.1.le
    _ = 4 * c * ouVariance (t (k - 2)) := by ring


end Papers.arxiv_2508_16306
