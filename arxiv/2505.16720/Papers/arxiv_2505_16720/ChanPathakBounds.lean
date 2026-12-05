module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magnús M. Halldórsson, Nicolaos Matsakis,
   Pavel Veselý, "Streaming Diameter of High-Dimensional Points", arXiv:2505.16720,
   https://arxiv.org/abs/2505.16720. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Bounds and Abel Summation Helpers for Theorem 7 (Chan–Pathak)

This module contains the calculus, finite Abel summation, and polynomial positivity inequalities
used in the unconditional proof of Theorem 7 (`th:chanPathak`) in `ChanPathak.lean`:

- Elementary logarithm upper bounds (`log_ratio_le_linear`, `neg_log_one_sub_le_poly`).
- Piecewise antiderivatives `phiLower` and `psiLower` and their discrete step inequalities.
- Finite Abel summation identities (`abel_sum_identities`).
- Strict positivity certificates across the three regimes of the tail mass (`regime1Poly_pos`,
  `regime2_pos`, `regime3_poly_pos`).
-/

public section

namespace Papers.arxiv_2505_16720

open scoped BigOperators

/-! ### 1. Elementary Logarithm Bounds -/

/-- `Real.log (2 / 1.22) ≤ 0.4945`. -/
private theorem log_two_div_122_le : Real.log ((2 : ℝ) / (61 / 50)) ≤ 989 / 2000 := by
  have h1 := Real.log_div_le_sum_range_add (x := (39 : ℝ) / 161) (by norm_num) (by norm_num) 3
  have harg : (1 + (39 : ℝ) / 161) / (1 - (39 : ℝ) / 161) = 100 / 61 := by norm_num
  have hrew : (2 : ℝ) / (61 / 50) = 100 / 61 := by norm_num
  rw [harg] at h1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h1
  norm_num at h1
  rw [hrew]
  linarith

/-- Linear upper bound on `Real.log ((2 - 8/5 * e) / (61/50 + e))` for `e ∈ [0, 1/5]`. -/
theorem log_ratio_le_linear {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 5) :
    Real.log ((2 - (8 / 5 : ℝ) * e) / ((61 / 50 : ℝ) + e)) ≤ 989 / 2000 - (323 / 200 : ℝ) * e := by
  let f : ℝ → ℝ := fun x ↦
    (989 / 2000 - (323 / 200 : ℝ) * x) -
      (Real.log (2 - (8 / 5 : ℝ) * x) - Real.log ((61 / 50 : ℝ) + x))
  have hnum_e : (2 - (8 / 5 : ℝ) * e) ≠ 0 := by linarith
  have hden_e : ((61 / 50 : ℝ) + e) ≠ 0 := by linarith
  suffices hmono : MonotoneOn f (Set.Icc 0 (1 / 5)) by
    have h0 : f 0 ≤ f e := hmono ⟨le_rfl, by norm_num⟩ ⟨he0, he1⟩ he0
    have hf0 : 0 ≤ f 0 := by
      simp only [f]
      have hdiv0 : Real.log ((2 : ℝ) / (61 / 50)) = Real.log 2 - Real.log (61 / 50) :=
        Real.log_div (by norm_num) (by norm_num)
      have := log_two_div_122_le
      rw [hdiv0] at this
      norm_num at this ⊢
      linarith
    have hfe : 0 ≤ f e := hf0.trans h0
    simp only [f] at hfe
    rw [Real.log_div hnum_e hden_e]
    linarith
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 5),
      HasDerivAt f
        (-(323 / 200 : ℝ) + (8 / 5 : ℝ) / (2 - (8 / 5 : ℝ) * x) + 1 / ((61 / 50 : ℝ) + x)) x := by
    intro x hx
    have hnum : (2 - (8 / 5 : ℝ) * x) ≠ 0 := by linarith [hx.1, hx.2]
    have hden : ((61 / 50 : ℝ) + x) ≠ 0 := by linarith [hx.1, hx.2]
    have hd1 : HasDerivAt (fun y : ℝ ↦ 989 / 2000 - (323 / 200 : ℝ) * y) (-(323 / 200 : ℝ)) x := by
      simpa using ((hasDerivAt_id x).const_mul (323 / 200 : ℝ)).const_sub (989 / 2000 : ℝ)
    have hd_num : HasDerivAt (fun y : ℝ ↦ 2 - (8 / 5 : ℝ) * y) (-(8 / 5 : ℝ)) x := by
      simpa using ((hasDerivAt_id x).const_mul (8 / 5 : ℝ)).const_sub (2 : ℝ)
    have hd_den : HasDerivAt (fun y : ℝ ↦ (61 / 50 : ℝ) + y) 1 x :=
      (hasDerivAt_id x).const_add (61 / 50 : ℝ)
    have hd_log1 := hd_num.log hnum
    have hd_log2 := hd_den.log hden
    convert hd1.sub (hd_log1.sub hd_log2) using 1
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 5)) ?_ ?_ ?_
  · intro x hx
    exact (hderiv x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hxIcc : x ∈ Set.Icc (0 : ℝ) (1 / 5) := interior_subset hx
    rw [(hderiv x hxIcc).deriv]
    have hnum_pos : 0 < 2 - (8 / 5 : ℝ) * x := by linarith [hxIcc.1, hxIcc.2]
    have hden_pos : 0 < (61 / 50 : ℝ) + x := by linarith [hxIcc.1, hxIcc.2]
    have hprod_pos : 0 < (2 - (8 / 5 : ℝ) * x) * ((61 / 50 : ℝ) + x) :=
      mul_pos hnum_pos hden_pos
    have hnum' : (5 * 2 - 8 * x : ℝ) ≠ 0 := by linarith [hxIcc.1, hxIcc.2]
    have hden' : (61 + x * 50 : ℝ) ≠ 0 := by linarith [hxIcc.1, hxIcc.2]
    have hrew : -(323 / 200 : ℝ) + (8 / 5 : ℝ) / (2 - (8 / 5 : ℝ) * x) +
        1 / ((61 / 50 : ℝ) + x) =
        ((8 / 5 : ℝ) * ((61 / 50 : ℝ) + x) + (2 - (8 / 5 : ℝ) * x) -
          (323 / 200 : ℝ) * ((2 - (8 / 5 : ℝ) * x) * ((61 / 50 : ℝ) + x))) /
          ((2 - (8 / 5 : ℝ) * x) * ((61 / 50 : ℝ) + x)) := by
      field_simp [hnum_pos.ne', hden_pos.ne', hnum', hden']
      ring
    rw [hrew]
    apply div_nonneg _ hprod_pos.le
    nlinarith [sq_nonneg (x - 3 / 200)]

/-- Polynomial upper bound `-Real.log (1 - z) ≤ z + z^2 / 2 + z^3 / 3 + z^4 / 2` for
`z ∈ [0, 1 / 2]`. -/
theorem neg_log_one_sub_le_poly {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    -Real.log (1 - z) ≤ z + z ^ 2 / 2 + z ^ 3 / 3 + z ^ 4 / 2 := by
  let g : ℝ → ℝ := fun x ↦ x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 2 + Real.log (1 - x)
  suffices hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) by
    have h0 : g 0 ≤ g z := hmono ⟨le_rfl, by norm_num⟩ ⟨hz0, hz1⟩ hz0
    have hg0 : g 0 = 0 := by simp [g]
    have hgz : 0 ≤ g z := by linarith
    simp only [g] at hgz
    linarith
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g (1 + x + x ^ 2 + 2 * x ^ 3 - 1 / (1 - x)) x := by
    intro x hx
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have hd_poly : HasDerivAt (fun y : ℝ ↦ y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 2)
        (1 + x + x ^ 2 + 2 * x ^ 3) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
      have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
        simpa [mul_div_cancel_left₀] using ((hasDerivAt_pow 2 x).div_const 2)
      have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (x ^ 2) x := by
        simpa [mul_div_cancel_left₀] using ((hasDerivAt_pow 3 x).div_const 3)
      have h4 : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 2) (2 * x ^ 3) x := by
        convert ((hasDerivAt_pow 4 x).div_const 2) using 1
        ring
      exact ((h1.add h2).add h3).add h4
    have hd_sub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x :=
      (hasDerivAt_id x).const_sub (1 : ℝ)
    have hd_log : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - x)) x :=
      hd_sub.log h1x
    convert hd_poly.add hd_log using 1
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
  · intro x hx
    exact (hderiv x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hxIcc : x ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset hx
    rw [(hderiv x hxIcc).deriv]
    have hpos : 0 < 1 - x := by linarith [hxIcc.2]
    have hrew : 1 + x + x ^ 2 + 2 * x ^ 3 - 1 / (1 - x) =
        x ^ 3 * (1 - 2 * x) / (1 - x) := by
      field_simp [hpos.ne']
      ring
    rw [hrew]
    apply div_nonneg _ hpos.le
    have hx3 : 0 ≤ x ^ 3 := pow_nonneg hxIcc.1 3
    have h12x : 0 ≤ 1 - 2 * x := by linarith [hxIcc.2]
    exact mul_nonneg hx3 h12x

/-! ### 2. Piecewise Antiderivatives `phiLower` and `psiLower` -/

/-- Step inequality on `[a, b]` (`0 < a ≤ b`) for the unconstrained quadratic parabola
antiderivative. -/
private theorem quad_step_mid {A B R a b G : ℝ}
    (hA : 0 < A) (ha : 0 < a) (hab : a ≤ b) :
    (A / 2 * G ^ 2 + B / 2 * G) * (b ^ 2 - a ^ 2) - 2 * R * G * (b - a) ≥
      -(1 / (4 * A)) *
        (4 * R ^ 2 * Real.log (b / a) - 4 * R * B * (b - a) + B ^ 2 / 2 * (b ^ 2 - a ^ 2)) := by
  let H : ℝ → ℝ := fun t ↦
    (A / 2 * G ^ 2 + B / 2 * G) * t ^ 2 - 2 * R * G * t +
      (1 / (4 * A)) * (4 * R ^ 2 * Real.log t - 4 * R * B * t + B ^ 2 / 2 * t ^ 2)
  suffices hmono : MonotoneOn H (Set.Icc a b) by
    have hle := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    have hb_pos : 0 < b := lt_of_lt_of_le ha hab
    have hlog : Real.log (b / a) = Real.log b - Real.log a := Real.log_div hb_pos.ne' ha.ne'
    simp only [H] at hle
    rw [hlog]
    linarith
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt H (A * t * G ^ 2 + (B * t - 2 * R) * G +
        (2 * R - B * t) ^ 2 / (4 * A * t)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have hd1 : HasDerivAt (fun x : ℝ ↦ (A / 2 * G ^ 2 + B / 2 * G) * x ^ 2)
        ((A * G ^ 2 + B * G) * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (A / 2 * G ^ 2 + B / 2 * G) using 1
      ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ 2 * R * G * x) (2 * R * G) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * R * G)
    have hd3 : HasDerivAt (fun x : ℝ ↦ 4 * R ^ 2 * Real.log x) (4 * R ^ 2 * t⁻¹) t :=
      (Real.hasDerivAt_log ht_pos.ne').const_mul (4 * R ^ 2)
    have hd4 : HasDerivAt (fun x : ℝ ↦ 4 * R * B * x) (4 * R * B) t := by
      simpa using (hasDerivAt_id t).const_mul (4 * R * B)
    have hd5 : HasDerivAt (fun x : ℝ ↦ B ^ 2 / 2 * x ^ 2) (B ^ 2 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (B ^ 2 / 2) using 1
      ring
    have hd_all := (hd1.sub hd2).add (((hd3.sub hd4).add hd5).const_mul (1 / (4 * A)))
    convert hd_all using 1
    field_simp [hA.ne', ht_pos.ne']
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
  · intro t ht
    exact (hderiv t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have htIcc : t ∈ Set.Icc a b := interior_subset ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha htIcc.1
    rw [(hderiv t htIcc).deriv]
    have hden : 0 < 4 * A * t := by positivity
    have hrew : A * t * G ^ 2 + (B * t - 2 * R) * G + (2 * R - B * t) ^ 2 / (4 * A * t) =
        (2 * A * t * G + (B * t - 2 * R)) ^ 2 / (4 * A * t) := by
      field_simp [hA.ne', ht_pos.ne']
      ring
    rw [hrew]
    exact div_nonneg (sq_nonneg _) hden.le

/-- Piecewise antiderivative `φ` on `[0, τ]` for the Chan–Pathak quadratic lower bound. -/
noncomputable def phiLower (A B R p t₀ t₁ t : ℝ) : ℝ :=
  if t ≤ t₀ then
    (A / 2 * p ^ 2 + B / 2 * p) * t ^ 2 - 2 * R * p * t
  else if t ≤ t₁ then
    ((A / 2 * p ^ 2 + B / 2 * p) * t₀ ^ 2 - 2 * R * p * t₀) -
      (1 / (4 * A)) *
        (4 * R ^ 2 * Real.log (t / t₀) - 4 * R * B * (t - t₀) + B ^ 2 / 2 * (t ^ 2 - t₀ ^ 2))
  else
    ((A / 2 * p ^ 2 + B / 2 * p) * t₀ ^ 2 - 2 * R * p * t₀) -
      (1 / (4 * A)) *
        (4 * R ^ 2 * Real.log (t₁ / t₀) - 4 * R * B * (t₁ - t₀) + B ^ 2 / 2 * (t₁ ^ 2 - t₀ ^ 2))

/-- Value of `phiLower` at `0` when `0 ≤ t₀`. -/
theorem phiLower_zero {A B R p t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) :
    phiLower A B R p t₀ t₁ 0 = 0 := by
  simp [phiLower, ht₀]

/-- Formula for `phiLower` on the middle branch `t₀ < t ≤ t₁`. -/
theorem phiLower_eq_mid {A B R p t₀ t₁ t : ℝ} (h0 : t₀ < t) (h1 : t ≤ t₁) :
    phiLower A B R p t₀ t₁ t =
      ((A / 2 * p ^ 2 + B / 2 * p) * t₀ ^ 2 - 2 * R * p * t₀) -
        (1 / (4 * A)) *
          (4 * R ^ 2 * Real.log (t / t₀) - 4 * R * B * (t - t₀) +
            B ^ 2 / 2 * (t ^ 2 - t₀ ^ 2)) := by
  simp [phiLower, not_le.mpr h0, h1]

/-- Formula for `phiLower` on the flat branch `t₀ < t` and `t₁ < t`. -/
theorem phiLower_eq_flat {A B R p t₀ t₁ t : ℝ} (h0 : t₀ < t) (h1 : t₁ < t) :
    phiLower A B R p t₀ t₁ t =
      ((A / 2 * p ^ 2 + B / 2 * p) * t₀ ^ 2 - 2 * R * p * t₀) -
        (1 / (4 * A)) *
          (4 * R ^ 2 * Real.log (t₁ / t₀) - 4 * R * B * (t₁ - t₀) +
            B ^ 2 / 2 * (t₁ ^ 2 - t₀ ^ 2)) := by
  simp [phiLower, not_le.mpr h0, not_le.mpr h1]

/-- Step inequality for `phiLower` on any subinterval `[a, b] ⊆ [0, hi]` and any `G ∈ [0, p]`. -/
theorem phiLower_step {A B R p t₀ t₁ hi a b G : ℝ}
    (hA : 0 < A) (hG0 : 0 ≤ G) (hGp : G ≤ p)
    (h2ApB : 2 * A * p + B = 4) (ht₀ : t₀ = R / 2) (hR : 0 < R)
    (ht₀_le_t₁ : t₀ ≤ t₁) (ht₁_cond : ∀ t, t₁ < t → t ≤ hi → 2 * R ≤ B * t)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb_hi : b ≤ hi) :
    phiLower A B R p t₀ t₁ b - phiLower A B R p t₀ t₁ a ≤
      (A / 2 * G ^ 2 + B / 2 * G) * (b ^ 2 - a ^ 2) - 2 * R * G * (b - a) := by
  have ht₀_pos : 0 < t₀ := by rw [ht₀]; linarith
  have hseg1 : ∀ x y, 0 ≤ x → x ≤ y → y ≤ t₀ →
      phiLower A B R p t₀ t₁ y - phiLower A B R p t₀ t₁ x ≤
        (A / 2 * G ^ 2 + B / 2 * G) * (y ^ 2 - x ^ 2) - 2 * R * G * (y - x) := by
    intro x y hx hxy hy
    have hxt0 : x ≤ t₀ := hxy.trans hy
    simp only [phiLower, hxt0, hy, ↓reduceIte]
    have hdiff : ((A / 2 * G ^ 2 + B / 2 * G) * (y ^ 2 - x ^ 2) - 2 * R * G * (y - x)) -
        (((A / 2 * p ^ 2 + B / 2 * p) * y ^ 2 - 2 * R * p * y) -
          ((A / 2 * p ^ 2 + B / 2 * p) * x ^ 2 - 2 * R * p * x)) =
        (y - x) * (p - G) * (2 * R - (x + y) / 2 * (A * (p + G) + B)) := by ring
    have hbound : (x + y) / 2 * (A * (p + G) + B) ≤ 2 * R := by
      have hxy_le : (x + y) / 2 ≤ R / 2 := by linarith
      have hAB : A * (p + G) + B ≤ 4 := by nlinarith
      have hxy_nn : 0 ≤ (x + y) / 2 := by linarith
      nlinarith
    have hprod_nn : 0 ≤ (y - x) * (p - G) * (2 * R - (x + y) / 2 * (A * (p + G) + B)) := by
      have h1 : 0 ≤ y - x := by linarith
      have h2 : 0 ≤ p - G := by linarith
      have h3 : 0 ≤ 2 * R - (x + y) / 2 * (A * (p + G) + B) := by linarith
      positivity
    linarith
  have hseg2 : ∀ x y, t₀ ≤ x → x ≤ y → y ≤ t₁ →
      phiLower A B R p t₀ t₁ y - phiLower A B R p t₀ t₁ x ≤
        (A / 2 * G ^ 2 + B / 2 * G) * (y ^ 2 - x ^ 2) - 2 * R * G * (y - x) := by
    intro x y hx hxy hy
    have hxt1 : x ≤ t₁ := hxy.trans hy
    have hx_pos : 0 < x := lt_of_lt_of_le ht₀_pos hx
    have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
    have hval : ∀ t, t₀ ≤ t → t ≤ t₁ →
        phiLower A B R p t₀ t₁ t =
          ((A / 2 * p ^ 2 + B / 2 * p) * t₀ ^ 2 - 2 * R * p * t₀) -
            (1 / (4 * A)) *
              (4 * R ^ 2 * Real.log (t / t₀) - 4 * R * B * (t - t₀) +
                B ^ 2 / 2 * (t ^ 2 - t₀ ^ 2)) := by
      intro t ht0 ht1
      by_cases heq : t = t₀
      · subst heq
        simp [phiLower, div_self ht₀_pos.ne']
      · have hnot : ¬ t ≤ t₀ := not_le.mpr (lt_of_le_of_ne ht0 (Ne.symm heq))
        simp [phiLower, hnot, ht1]
    rw [hval y (hx.trans hxy) hy, hval x hx hxt1]
    have hlog : Real.log (y / t₀) - Real.log (x / t₀) = Real.log (y / x) := by
      rw [Real.log_div hy_pos.ne' ht₀_pos.ne', Real.log_div hx_pos.ne' ht₀_pos.ne',
        Real.log_div hy_pos.ne' hx_pos.ne']
      ring
    have hsub := quad_step_mid (A := A) (B := B) (R := R) (G := G) hA hx_pos hxy
    have hdiff_eq :
        (((A / 2 * p ^ 2 + B / 2 * p) * t₀ ^ 2 - 2 * R * p * t₀) -
          1 / (4 * A) * (4 * R ^ 2 * Real.log (y / t₀) - 4 * R * B * (y - t₀) +
            B ^ 2 / 2 * (y ^ 2 - t₀ ^ 2))) -
        (((A / 2 * p ^ 2 + B / 2 * p) * t₀ ^ 2 - 2 * R * p * t₀) -
          1 / (4 * A) * (4 * R ^ 2 * Real.log (x / t₀) - 4 * R * B * (x - t₀) +
            B ^ 2 / 2 * (x ^ 2 - t₀ ^ 2))) =
        -(1 / (4 * A)) *
          (4 * R ^ 2 * (Real.log (y / t₀) - Real.log (x / t₀)) - 4 * R * B * (y - x) +
            B ^ 2 / 2 * (y ^ 2 - x ^ 2)) := by ring
    rw [hdiff_eq, hlog]
    linarith
  have hseg3 : ∀ x y, t₁ ≤ x → x ≤ y → y ≤ hi →
      phiLower A B R p t₀ t₁ y - phiLower A B R p t₀ t₁ x ≤
        (A / 2 * G ^ 2 + B / 2 * G) * (y ^ 2 - x ^ 2) - 2 * R * G * (y - x) := by
    intro x y hx hxy hy_hi
    by_cases hxy_eq : x = y
    · subst hxy_eq; simp
    have hxy_lt : x < y := lt_of_le_of_ne hxy hxy_eq
    have hy : t₁ ≤ y := hx.trans hxy
    have hconst : ∀ t, t₁ ≤ t →
        phiLower A B R p t₀ t₁ t =
          ((A / 2 * p ^ 2 + B / 2 * p) * t₀ ^ 2 - 2 * R * p * t₀) -
            (1 / (4 * A)) *
              (4 * R ^ 2 * Real.log (t₁ / t₀) - 4 * R * B * (t₁ - t₀) +
                B ^ 2 / 2 * (t₁ ^ 2 - t₀ ^ 2)) := by
      intro t ht1
      by_cases heq1 : t = t₁
      · subst heq1
        by_cases heq0 : t = t₀
        · subst heq0
          simp [phiLower, div_self ht₀_pos.ne']
        · have hnot : ¬ t ≤ t₀ := not_le.mpr (lt_of_le_of_ne ht₀_le_t₁ (Ne.symm heq0))
          simp [phiLower, hnot]
      · have hnot1 : ¬ t ≤ t₁ := not_le.mpr (lt_of_le_of_ne ht1 (Ne.symm heq1))
        have hnot0 : ¬ t ≤ t₀ := fun h ↦ hnot1 (h.trans ht₀_le_t₁)
        simp [phiLower, hnot0, hnot1]
    rw [hconst y hy, hconst x hx, sub_self]
    have hmid : 2 * R ≤ B * ((x + y) / 2) := ht₁_cond ((x + y) / 2) (by linarith) (by linarith)
    have h1 : 0 ≤ A / 2 * G ^ 2 * (y ^ 2 - x ^ 2) := by
      have hsq : 0 ≤ y ^ 2 - x ^ 2 := by nlinarith [ht₀_pos, ht₀_le_t₁]
      positivity
    have h2 : 0 ≤ G * (y - x) * (B * ((x + y) / 2) - 2 * R) := by
      have hyx : 0 ≤ y - x := by linarith
      have havg : 0 ≤ B * ((x + y) / 2) - 2 * R := by linarith
      positivity
    linarith [show (A / 2 * G ^ 2 + B / 2 * G) * (y ^ 2 - x ^ 2) - 2 * R * G * (y - x) =
      A / 2 * G ^ 2 * (y ^ 2 - x ^ 2) + G * (y - x) * (B * ((x + y) / 2) - 2 * R) by ring]
  have hglue : ∀ m, a ≤ m → m ≤ b →
      (phiLower A B R p t₀ t₁ m - phiLower A B R p t₀ t₁ a ≤
        (A / 2 * G ^ 2 + B / 2 * G) * (m ^ 2 - a ^ 2) - 2 * R * G * (m - a)) →
      (phiLower A B R p t₀ t₁ b - phiLower A B R p t₀ t₁ m ≤
        (A / 2 * G ^ 2 + B / 2 * G) * (b ^ 2 - m ^ 2) - 2 * R * G * (b - m)) →
      phiLower A B R p t₀ t₁ b - phiLower A B R p t₀ t₁ a ≤
        (A / 2 * G ^ 2 + B / 2 * G) * (b ^ 2 - a ^ 2) - 2 * R * G * (b - a) := by
    intro m _ _ h1 h2
    linarith
  by_cases hb0 : b ≤ t₀
  · exact hseg1 a b ha hab hb0
  · push Not at hb0
    by_cases ha0 : a ≤ t₀
    · refine hglue t₀ ha0 hb0.le (hseg1 a t₀ ha ha0 le_rfl) ?_
      by_cases hb1 : b ≤ t₁
      · exact hseg2 t₀ b le_rfl hb0.le hb1
      · push Not at hb1
        have h12 := hseg2 t₀ t₁ le_rfl ht₀_le_t₁ le_rfl
        have h23 := hseg3 t₁ b le_rfl hb1.le hb_hi
        linarith
    · push Not at ha0
      by_cases hb1 : b ≤ t₁
      · exact hseg2 a b ha0.le hab hb1
      · push Not at hb1
        by_cases ha1 : a ≤ t₁
        · exact hglue t₁ ha1 hb1.le (hseg2 a t₁ ha0.le ha1 le_rfl)
            (hseg3 t₁ b le_rfl hb1.le hb_hi)
        · push Not at ha1
          exact hseg3 a b ha1.le hab hb_hi

/-- `phiLower` is antitone on `[0, hi]`. -/
theorem phiLower_antitone {A B R p t₀ t₁ hi a b : ℝ}
    (hA : 0 < A) (hp : 0 ≤ p) (h2ApB : 2 * A * p + B = 4) (ht₀ : t₀ = R / 2) (hR : 0 < R)
    (ht₀_le_t₁ : t₀ ≤ t₁) (ht₁_cond : ∀ t, t₁ < t → t ≤ hi → 2 * R ≤ B * t)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb_hi : b ≤ hi) :
    phiLower A B R p t₀ t₁ b ≤ phiLower A B R p t₀ t₁ a := by
  have h := phiLower_step (G := 0) hA le_rfl hp h2ApB ht₀ hR ht₀_le_t₁ ht₁_cond ha hab hb_hi
  simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add, zero_mul, sub_zero] at h
  linarith

/-- Piecewise antiderivative `ψ` on `[τ, 1]` for the linear tail `(B * t - 2 * R) * F`. -/
noncomputable def psiLower (B R q τ t₂ t : ℝ) : ℝ :=
  if t ≤ t₂ then
    q * (B / 2 * (t ^ 2 - τ ^ 2) - 2 * R * (t - τ))
  else
    q * (B / 2 * (t₂ ^ 2 - τ ^ 2) - 2 * R * (t₂ - τ))

/-- Value of `psiLower` at the anchor `τ` when `τ ≤ t₂`. -/
theorem psiLower_self {B R q τ t₂ : ℝ} (ht : τ ≤ t₂) :
    psiLower B R q τ t₂ τ = 0 := by
  simp [psiLower, ht]

/-- Value of `psiLower` when `t₂ = τ` (clamped at the anchor). -/
theorem psiLower_at_anchor {B R q τ t : ℝ} (hτ : τ ≤ t) :
    psiLower B R q τ τ t = 0 := by
  by_cases h : t ≤ τ
  · have heq : t = τ := le_antisymm h hτ
    simp [psiLower, heq]
  · simp [psiLower, h]

/-- Formula for `psiLower` on the active branch `t ≤ t₂`. -/
theorem psiLower_eq_of_le {B R q τ t₂ t : ℝ} (ht : t ≤ t₂) :
    psiLower B R q τ t₂ t = q * (B / 2 * (t ^ 2 - τ ^ 2) - 2 * R * (t - τ)) := by
  simp [psiLower, ht]

/-- Formula for `psiLower` on the flat branch `t₂ < t`. -/
theorem psiLower_eq_of_gt {B R q τ t₂ t : ℝ} (ht : t₂ < t) :
    psiLower B R q τ t₂ t = q * (B / 2 * (t₂ ^ 2 - τ ^ 2) - 2 * R * (t₂ - τ)) := by
  simp [psiLower, not_le.mpr ht]

/-- Step inequality for `psiLower` on `[a, b] ⊆ [τ, hi]` and `F ∈ [0, q]`. -/
theorem psiLower_step {B R q τ t₂ hi a b F : ℝ}
    (hF0 : 0 ≤ F) (hFq : F ≤ q)
    (hneg : ∀ t, τ ≤ t → t < t₂ → B * t ≤ 2 * R)
    (hpos : ∀ t, t₂ < t → t ≤ hi → 2 * R ≤ B * t)
    (ha_τ : τ ≤ a) (hab : a ≤ b) (hb_hi : b ≤ hi) :
    psiLower B R q τ t₂ b - psiLower B R q τ t₂ a ≤
      B / 2 * F * (b ^ 2 - a ^ 2) - 2 * R * F * (b - a) := by
  have h1 : ∀ x y, τ ≤ x → x ≤ y → y ≤ t₂ →
      psiLower B R q τ t₂ y - psiLower B R q τ t₂ x ≤
        B / 2 * F * (y ^ 2 - x ^ 2) - 2 * R * F * (y - x) := by
    intro x y hx_τ hxy hy
    by_cases hxy_eq : x = y
    · subst hxy_eq; simp
    have hxy_lt : x < y := lt_of_le_of_ne hxy hxy_eq
    have hx : x ≤ t₂ := hxy.trans hy
    simp only [psiLower, hx, hy, ↓reduceIte]
    have hdiff : (B / 2 * F * (y ^ 2 - x ^ 2) - 2 * R * F * (y - x)) -
        (q * (B / 2 * (y ^ 2 - τ ^ 2) - 2 * R * (y - τ)) -
          q * (B / 2 * (x ^ 2 - τ ^ 2) - 2 * R * (x - τ))) =
        (q - F) * (y - x) * (2 * R - B * ((x + y) / 2)) := by ring
    have havg : B * ((x + y) / 2) ≤ 2 * R := hneg ((x + y) / 2) (by linarith) (by linarith)
    have hnn : 0 ≤ (q - F) * (y - x) * (2 * R - B * ((x + y) / 2)) := by
      have h1' : 0 ≤ q - F := by linarith
      have h2' : 0 ≤ y - x := by linarith
      have h3' : 0 ≤ 2 * R - B * ((x + y) / 2) := by linarith
      positivity
    linarith
  have h2 : ∀ x y, t₂ ≤ x → x ≤ y → y ≤ hi →
      psiLower B R q τ t₂ y - psiLower B R q τ t₂ x ≤
        B / 2 * F * (y ^ 2 - x ^ 2) - 2 * R * F * (y - x) := by
    intro x y hx hxy hy_hi
    by_cases hxy_eq : x = y
    · subst hxy_eq; simp
    have hxy_lt : x < y := lt_of_le_of_ne hxy hxy_eq
    have hy : t₂ ≤ y := hx.trans hxy
    have hc : ∀ t, t₂ ≤ t →
        psiLower B R q τ t₂ t = q * (B / 2 * (t₂ ^ 2 - τ ^ 2) - 2 * R * (t₂ - τ)) := by
      intro t ht
      by_cases heq : t = t₂
      · subst heq; simp [psiLower]
      · have hnot : ¬ t ≤ t₂ := not_le.mpr (lt_of_le_of_ne ht (Ne.symm heq))
        simp [psiLower, hnot]
    rw [hc y hy, hc x hx, sub_self]
    have havg : 2 * R ≤ B * ((x + y) / 2) := hpos ((x + y) / 2) (by linarith) (by linarith)
    have hnn : 0 ≤ F * (y - x) * (B * ((x + y) / 2) - 2 * R) := by
      have h1' : 0 ≤ y - x := by linarith
      have h2' : 0 ≤ B * ((x + y) / 2) - 2 * R := by linarith
      positivity
    linarith [show B / 2 * F * (y ^ 2 - x ^ 2) - 2 * R * F * (y - x) =
      F * (y - x) * (B * ((x + y) / 2) - 2 * R) by ring]
  by_cases hb : b ≤ t₂
  · exact h1 a b ha_τ hab hb
  · push Not at hb
    by_cases ha : a ≤ t₂
    · have ha1 := h1 a t₂ ha_τ ha le_rfl
      have hb2 := h2 t₂ b le_rfl hb.le hb_hi
      linarith
    · push Not at ha
      exact h2 a b ha.le hab hb_hi

/-- `psiLower` is antitone on `[τ, hi]`. -/
theorem psiLower_antitone {B R q τ t₂ hi a b : ℝ}
    (hq : 0 ≤ q)
    (hneg : ∀ t, τ ≤ t → t < t₂ → B * t ≤ 2 * R)
    (hpos : ∀ t, t₂ < t → t ≤ hi → 2 * R ≤ B * t)
    (ha_τ : τ ≤ a) (hab : a ≤ b) (hb_hi : b ≤ hi) :
    psiLower B R q τ t₂ b ≤ psiLower B R q τ t₂ a := by
  have h := psiLower_step (F := 0) le_rfl hq hneg hpos ha_τ hab hb_hi
  simp only [mul_zero, zero_mul, sub_zero] at h
  linarith

/-! ### 3. Finite Abel Summation Identities -/

/-- Telescoping identity over `Fin n`: for any `f : ℝ → ℝ`, `a₀ : ℝ`, `a : Fin n → ℝ`, and
`j : Fin n`, summing `f (a k) - f (prev k)` over `k ≤ j` yields `f (a j) - f a₀`. -/
theorem fin_telescoping_le {n : ℕ} (f : ℝ → ℝ) (a₀ : ℝ) (a : Fin n → ℝ) (j : Fin n) :
    let prev : Fin n → ℝ := fun i ↦ if h : 0 < i.val then a ⟨i.val - 1, by omega⟩ else a₀
    ∑ k : Fin n, (if k ≤ j then f (a k) - f (prev k) else 0) = f (a j) - f a₀ := by
  intro prev
  have hrec : ∀ (m : ℕ) (hm : m < n),
      ∑ k : Fin n, (if k.val ≤ m then f (a k) - f (prev k) else 0) =
        f (a ⟨m, hm⟩) - f a₀ := by
    intro m
    induction m with
    | zero =>
      intro hm
      rw [Finset.sum_eq_single ⟨0, hm⟩]
      · simp [prev]
      · intro k _ hk
        have hne : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
        have : ¬ k.val ≤ 0 := by omega
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ m ih =>
      intro hm
      have hm' : m < n := Nat.lt_of_succ_lt hm
      have hsplit : ∀ k : Fin n,
          (if k.val ≤ m + 1 then f (a k) - f (prev k) else 0) =
            (if k.val ≤ m then f (a k) - f (prev k) else 0) +
              (if k = ⟨m + 1, hm⟩ then f (a k) - f (prev k) else 0) := by
        intro k
        by_cases h1 : k.val ≤ m
        · have h2 : k.val ≤ m + 1 := by omega
          have h3 : k ≠ ⟨m + 1, hm⟩ := fun h ↦ by
            have := congrArg Fin.val h
            simp only at this
            omega
          simp [h1, h2, h3]
        · by_cases h2 : k.val = m + 1
          · have h3 : k = ⟨m + 1, hm⟩ := Fin.ext h2
            subst h3
            simp [h1]
          · have h3 : ¬ k.val ≤ m + 1 := by omega
            have h4 : k ≠ ⟨m + 1, hm⟩ := fun h ↦ by
              have := congrArg Fin.val h
              simp only at this
              omega
            simp [h1, h3, h4]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ih hm', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, prev, Nat.succ_pos, ↓reduceDIte,
        Nat.add_sub_cancel]
      ring
  have hfin : ∑ k : Fin n, (if k ≤ j then f (a k) - f (prev k) else 0) =
      ∑ k : Fin n, (if k.val ≤ j.val then f (a k) - f (prev k) else 0) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Fin.le_iff_val_le_val]
  rw [hfin]
  exact hrec j.val j.isLt

/-- For any monotone sequence `a : Fin n → ℝ` with lower anchor `a₀` and weights
`w : Fin n → ℝ`, express `∑ w i * (a i - a₀)`, `∑ w i * (a i ^ 2 - a₀ ^ 2)`, and
`∑ i, ∑ j, w i * w j * (min (a i) (a j) ^ 2 - a₀ ^ 2)` in terms of tail sums
`S i = ∑ j ∈ Finset.univ with i ≤ j, w j`. -/
theorem abel_sum_identities {n : ℕ} (a₀ : ℝ) (a : Fin n → ℝ) (w : Fin n → ℝ)
    (ha_mono : Monotone a) :
    let prev : Fin n → ℝ := fun i ↦ if h : 0 < i.val then a ⟨i.val - 1, by omega⟩ else a₀
    let S : Fin n → ℝ := fun i ↦ ∑ j : Fin n, if i ≤ j then w j else 0
    (∑ i : Fin n, w i * (a i - a₀) = ∑ i : Fin n, S i * (a i - prev i)) ∧
    (∑ i : Fin n, w i * (a i ^ 2 - a₀ ^ 2) = ∑ i : Fin n, S i * (a i ^ 2 - prev i ^ 2)) ∧
    (∑ i : Fin n, ∑ j : Fin n, w i * w j * (min (a i) (a j) ^ 2 - a₀ ^ 2) =
      ∑ k : Fin n, S k ^ 2 * (a k ^ 2 - prev k ^ 2)) := by
  intro prev S
  have hlin : ∀ (f : ℝ → ℝ),
      ∑ i : Fin n, w i * (f (a i) - f a₀) = ∑ k : Fin n, S k * (f (a k) - f (prev k)) := by
    intro f
    calc ∑ i : Fin n, w i * (f (a i) - f a₀)
        = ∑ i : Fin n, w i * ∑ k : Fin n, (if k ≤ i then f (a k) - f (prev k) else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [fin_telescoping_le f a₀ a i]
      _ = ∑ i : Fin n, ∑ k : Fin n,
            (if k ≤ i then w i * (f (a k) - f (prev k)) else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs <;> ring
      _ = ∑ k : Fin n, ∑ i : Fin n,
            (if k ≤ i then w i * (f (a k) - f (prev k)) else 0) := Finset.sum_comm
      _ = ∑ k : Fin n, S k * (f (a k) - f (prev k)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [S, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> ring
  refine ⟨hlin id, hlin (fun x ↦ x ^ 2), ?_⟩
  have hmin_eq : ∀ i j : Fin n, min (a i) (a j) = a (min i j) := fun i j ↦ by
    rcases le_total i j with hij | hji
    · rw [min_eq_left hij, min_eq_left (ha_mono hij)]
    · rw [min_eq_right hji, min_eq_right (ha_mono hji)]
  calc ∑ i : Fin n, ∑ j : Fin n, w i * w j * (min (a i) (a j) ^ 2 - a₀ ^ 2)
      = ∑ i : Fin n, ∑ j : Fin n, w i * w j *
          ∑ k : Fin n, (if k ≤ min i j then a k ^ 2 - prev k ^ 2 else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hmin_eq i j, fin_telescoping_le (fun x ↦ x ^ 2) a₀ a (min i j)]
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          (if k ≤ i ∧ k ≤ j then w i * w j * (a k ^ 2 - prev k ^ 2) else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [le_min_iff]
            split_ifs <;> ring
    _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
          (if k ≤ i ∧ k ≤ j then w i * w j * (a k ^ 2 - prev k ^ 2) else 0) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (if k ≤ i ∧ k ≤ j then w i * w j * (a k ^ 2 - prev k ^ 2) else 0) := Finset.sum_comm
    _ = ∑ k : Fin n, S k ^ 2 * (a k ^ 2 - prev k ^ 2) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hSsq : S k ^ 2 =
                ∑ i : Fin n, ∑ j : Fin n, (if k ≤ i ∧ k ≤ j then w i * w j else 0) := by
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases h1 : k ≤ i <;> by_cases h2 : k ≤ j <;> simp [h1, h2]
            rw [hSsq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> ring

/-! ### 4. Polynomial Positivity Across the Three Regimes on `[0, 1 / 5] × [0, 1]` -/

/-- Monomial decay helper: if `0 ≤ e ≤ c`, then `e ^ (k + 1) ≤ c * e ^ k`. -/
private theorem pow_succ_le_mul_of_le {e c : ℝ} (he0 : 0 ≤ e) (hec : e ≤ c) (k : ℕ) :
    e ^ (k + 1) ≤ c * e ^ k := by
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right hec (pow_nonneg he0 k)

/-- Exact Regime-1 lower bound expression `4 * A₁ * val_R1(e, q)` using the linear log bound. -/
noncomputable def regime1Poly (e q : ℝ) : ℝ :=
  let R := 61 / 50 + e
  let τ := 1 - 4 / 5 * e
  let β := (1 + e) ^ 2
  let A₁ := β + 1
  let p := 1 - q
  let B₁ := 2 * (1 - β * p + q)
  let L := 989 / 2000 - 323 / 200 * e
  let C := (R ^ 2 - 2 * R * q * τ + q * τ ^ 2) - p * β * q * τ ^ 2 - q ^ 2 * (1 - τ ^ 2)
  let t₀ := R / 2
  let int1a := (A₁ / 2 * p ^ 2 + B₁ / 2 * p) * t₀ ^ 2 - 2 * R * p * t₀
  let int1b_4A := -(4 * R ^ 2 * L - 4 * R * B₁ * (τ - t₀) + B₁ ^ 2 / 2 * (τ ^ 2 - t₀ ^ 2))
  let int2 := q * (B₁ / 2 * (1 - τ ^ 2) - 2 * R * (1 - τ))
  4 * A₁ * (C + int1a + int2) + int1b_4A

/-- Algebraic expansion of `regime1Poly e q` in terms of the Chan–Pathak parameters with
`p + q = 1`. -/
theorem regime1Poly_eq_params {e p q : ℝ} (hpq : p + q = 1) :
    let R := 61 / 50 + e
    let τ := 1 - 4 / 5 * e
    let β := (1 + e) ^ 2
    let A₁ := β + 1
    let B₁ := 2 * (1 - β * p + q)
    let C := (R ^ 2 - 2 * R * q * τ + q * τ ^ 2) - p * β * q * τ ^ 2 - q ^ 2 * (1 - τ ^ 2)
    let t₀ := R / 2
    regime1Poly e q =
      4 * A₁ * (C + ((A₁ / 2 * p ^ 2 + B₁ / 2 * p) * t₀ ^ 2 - 2 * R * p * t₀) +
        q * (B₁ / 2 * (1 - τ ^ 2) - 2 * R * (1 - τ))) -
      (4 * R ^ 2 * (989 / 2000 - 323 / 200 * e) - 4 * R * B₁ * (τ - t₀) +
        B₁ ^ 2 / 2 * (τ ^ 2 - t₀ ^ 2)) := by
  have hp : p = 1 - q := by linarith
  simp only [regime1Poly, hp]
  ring

/-- Regime-1 polynomial identity decomposing `regime1Poly e q` as a quadratic in `q`. -/
private theorem regime1Poly_eq_quad (e q : ℝ) :
    regime1Poly e q =
      (e * (104 / 5 + 812 / 25 * e + 584 / 25 * e ^ 2 + 114 / 25 * e ^ 3 -
        48 / 25 * e ^ 4 - 32 / 25 * e ^ 5)) * q ^ 2 +
      (e * (-(1952 / 125) - 6752 / 125 * e - 6096 / 125 * e ^ 2 - 416 / 25 * e ^ 3 +
        96 / 25 * e ^ 4 + 64 / 25 * e ^ 5)) * q +
      (40931 / 1250000 + 256993 / 125000 * e + 11557 / 500 * e ^ 2 + 10407 / 250 * e ^ 3 +
        402 / 25 * e ^ 4 - 48 / 25 * e ^ 5 - 32 / 25 * e ^ 6) := by
  simp only [regime1Poly]
  ring

/-- Helper: strict positivity of the Regime-1 proxy discriminant polynomial on `[0, 1 / 5]`. -/
private theorem regime1_disc_proxy_pos {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 5) :
    0 < 4 * (208 / 10 + 324 / 10 * e + 23 * e ^ 2) *
        (327 / 10000 + 2055 / 1000 * e + 2311 / 100 * e ^ 2 + 4162 / 100 * e ^ 3 + 15 * e ^ 4) -
        e * (1562 / 100 + 5402 / 100 * e + 488 / 10 * e ^ 2 + 167 / 10 * e ^ 3) ^ 2 := by
  have he5 : 0 ≤ e ^ 5 := pow_nonneg he0 5
  have he6 : e ^ 6 ≤ 1 / 5 * e ^ 5 := pow_succ_le_mul_of_le he0 he1 5
  have he7 : e ^ 7 ≤ 1 / 5 * e ^ 6 := pow_succ_le_mul_of_le he0 he1 6
  have htail : 0 ≤ 396833 / 250 * e ^ 5 - 6248 / 25 * e ^ 6 - 27889 / 100 * e ^ 7 := by linarith
  have hquad : 0 < 8502 / 3125 - 859631 / 12500 * e + 1261259 / 2500 * e ^ 2 := by
    nlinarith [sq_nonneg (e - 68 / 1000)]
  have hmid : 0 ≤ 5510569 / 2500 * e ^ 3 + 743503 / 250 * e ^ 4 := by positivity
  have hexp : 4 * (208 / 10 + 324 / 10 * e + 23 * e ^ 2) *
      (327 / 10000 + 2055 / 1000 * e + 2311 / 100 * e ^ 2 + 4162 / 100 * e ^ 3 + 15 * e ^ 4) -
      e * (1562 / 100 + 5402 / 100 * e + 488 / 10 * e ^ 2 + 167 / 10 * e ^ 3) ^ 2 =
      (8502 / 3125 - 859631 / 12500 * e + 1261259 / 2500 * e ^ 2) +
      (5510569 / 2500 * e ^ 3 + 743503 / 250 * e ^ 4) +
      (396833 / 250 * e ^ 5 - 6248 / 25 * e ^ 6 - 27889 / 100 * e ^ 7) := by ring
  linarith

/-- `regime1Poly e q > 0` for all `e ∈ [0, 1 / 5]` and ALL `q : ℝ`. -/
theorem regime1Poly_pos {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 5) (q : ℝ) :
    0 < regime1Poly e q := by
  rw [regime1Poly_eq_quad]
  by_cases he : e = 0
  · subst he; norm_num
  have he_pos : 0 < e := lt_of_le_of_ne he0 (Ne.symm he)
  have he2nn : 0 ≤ e ^ 2 := pow_nonneg he0 2
  have he3nn : 0 ≤ e ^ 3 := pow_nonneg he0 3
  have he4nn : 0 ≤ e ^ 4 := pow_nonneg he0 4
  have he4 : e ^ 4 ≤ 1 / 5 * e ^ 3 := pow_succ_le_mul_of_le he0 he1 3
  have he5 : e ^ 5 ≤ 1 / 5 * e ^ 4 := pow_succ_le_mul_of_le he0 he1 4
  have he6 : e ^ 6 ≤ 1 / 5 * e ^ 5 := pow_succ_le_mul_of_le he0 he1 5
  let P2 : ℝ := 104 / 5 + 812 / 25 * e + 584 / 25 * e ^ 2 + 114 / 25 * e ^ 3 -
    48 / 25 * e ^ 4 - 32 / 25 * e ^ 5
  let P1 : ℝ := -(1952 / 125) - 6752 / 125 * e - 6096 / 125 * e ^ 2 - 416 / 25 * e ^ 3 +
    96 / 25 * e ^ 4 + 64 / 25 * e ^ 5
  let Q0 : ℝ := 40931 / 1250000 + 256993 / 125000 * e + 11557 / 500 * e ^ 2 +
    10407 / 250 * e ^ 3 + 402 / 25 * e ^ 4 - 48 / 25 * e ^ 5 - 32 / 25 * e ^ 6
  have hP2_lb : 208 / 10 + 324 / 10 * e + 23 * e ^ 2 ≤ P2 := by
    simp only [P2]; linarith
  have hP2_pos : 0 < P2 := by linarith
  have hP1_neg : P1 ≤ 0 := by
    simp only [P1]; linarith
  have hP1_abs : -P1 ≤ 1562 / 100 + 5402 / 100 * e + 488 / 10 * e ^ 2 + 167 / 10 * e ^ 3 := by
    have hnn : 0 ≤ 96 / 25 * e ^ 4 + 64 / 25 * e ^ 5 := by positivity
    simp only [P1]; linarith
  have hQ0_lb : 327 / 10000 + 2055 / 1000 * e + 2311 / 100 * e ^ 2 + 4162 / 100 * e ^ 3 +
      15 * e ^ 4 ≤ Q0 := by
    simp only [Q0]; linarith
  have hdisc : 0 < 4 * P2 * Q0 - e * P1 ^ 2 := by
    have hP1sq : P1 ^ 2 ≤
        (1562 / 100 + 5402 / 100 * e + 488 / 10 * e ^ 2 + 167 / 10 * e ^ 3) ^ 2 := by
      have hpos : 0 ≤ 1562 / 100 + 5402 / 100 * e + 488 / 10 * e ^ 2 + 167 / 10 * e ^ 3 := by
        positivity
      have hneg : 0 ≤ -P1 := by linarith
      have hmul := mul_self_le_mul_self hneg hP1_abs
      linarith [show (-P1) * (-P1) = P1 ^ 2 by ring,
        show (1562 / 100 + 5402 / 100 * e + 488 / 10 * e ^ 2 + 167 / 10 * e ^ 3) *
          (1562 / 100 + 5402 / 100 * e + 488 / 10 * e ^ 2 + 167 / 10 * e ^ 3) =
          (1562 / 100 + 5402 / 100 * e + 488 / 10 * e ^ 2 + 167 / 10 * e ^ 3) ^ 2 by ring]
    have h4PQ : 4 * (208 / 10 + 324 / 10 * e + 23 * e ^ 2) *
        (327 / 10000 + 2055 / 1000 * e + 2311 / 100 * e ^ 2 + 4162 / 100 * e ^ 3 + 15 * e ^ 4) ≤
        4 * P2 * Q0 := by
      have h1 : 0 ≤ 208 / 10 + 324 / 10 * e + 23 * e ^ 2 := by positivity
      have h2 : 0 ≤ 327 / 10000 + 2055 / 1000 * e + 2311 / 100 * e ^ 2 +
          4162 / 100 * e ^ 3 + 15 * e ^ 4 := by positivity
      exact mul_le_mul (by linarith) hQ0_lb h2 (by linarith)
    have hpoly := regime1_disc_proxy_pos he0 he1
    have heP1 : e * P1 ^ 2 ≤
        e * (1562 / 100 + 5402 / 100 * e + 488 / 10 * e ^ 2 + 167 / 10 * e ^ 3) ^ 2 :=
      mul_le_mul_of_nonneg_left hP1sq he0
    linarith
  change 0 < (e * P2) * q ^ 2 + (e * P1) * q + Q0
  have hcomplete : 4 * (e * P2) * ((e * P2) * q ^ 2 + (e * P1) * q + Q0) =
      (2 * e * P2 * q + e * P1) ^ 2 + e * (4 * P2 * Q0 - e * P1 ^ 2) := by ring
  have hrhs_pos : 0 < (2 * e * P2 * q + e * P1) ^ 2 + e * (4 * P2 * Q0 - e * P1 ^ 2) := by
    have : 0 < e * (4 * P2 * Q0 - e * P1 ^ 2) := mul_pos he_pos hdisc
    linarith [sq_nonneg (2 * e * P2 * q + e * P1)]
  have hfac_pos : 0 < 4 * (e * P2) := by positivity
  exact pos_of_mul_pos_right (by linarith) hfac_pos.le

/-- Helper: `regime1Poly e (61/100 + 3/4 * e) > 126/10 * e^2` on `[0, 1 / 5]`. -/
private theorem regime2_q0_val_pos {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 5) :
    126 / 10 * e ^ 2 < regime1Poly e (61 / 100 + 3 / 4 * e) := by
  rw [regime1Poly_eq_quad]
  have he6 : 0 ≤ e ^ 6 := pow_nonneg he0 6
  have he7 : e ^ 7 ≤ 1 / 5 * e ^ 6 := pow_succ_le_mul_of_le he0 he1 6
  have he8 : e ^ 8 ≤ 1 / 5 * e ^ 7 := pow_succ_le_mul_of_le he0 he1 7
  have htail : 0 ≤ 436689 / 125000 * e ^ 6 - 207 / 625 * e ^ 7 - 18 / 25 * e ^ 8 := by linarith
  have hmid : 0 ≤ e * (33733 / 125000 - 47343 / 15625 * e + 335609 / 15625 * e ^ 2) := by
    refine mul_nonneg he0 ?_
    nlinarith [sq_nonneg (e - 7 / 100)]
  have hhi : 0 ≤ 1336847 / 125000 * e ^ 4 + 283773 / 62500 * e ^ 5 := by positivity
  have hrew :
      (e * (104 / 5 + 812 / 25 * e + 584 / 25 * e ^ 2 + 114 / 25 * e ^ 3 -
        48 / 25 * e ^ 4 - 32 / 25 * e ^ 5)) * (61 / 100 + 3 / 4 * e) ^ 2 +
      (e * (-(1952 / 125) - 6752 / 125 * e - 6096 / 125 * e ^ 2 - 416 / 25 * e ^ 3 +
        96 / 25 * e ^ 4 + 64 / 25 * e ^ 5)) * (61 / 100 + 3 / 4 * e) +
      (40931 / 1250000 + 256993 / 125000 * e + 11557 / 500 * e ^ 2 + 10407 / 250 * e ^ 3 +
        402 / 25 * e ^ 4 - 48 / 25 * e ^ 5 - 32 / 25 * e ^ 6) - 126 / 10 * e ^ 2 =
      40931 / 1250000 + e * (33733 / 125000 - 47343 / 15625 * e + 335609 / 15625 * e ^ 2) +
      (1336847 / 125000 * e ^ 4 + 283773 / 62500 * e ^ 5) +
      (436689 / 125000 * e ^ 6 - 207 / 625 * e ^ 7 - 18 / 25 * e ^ 8) := by ring
  linarith

/-- Regime-2 positivity: for `e ∈ [0, 1 / 5]` and `61/100 + 3/4 * e ≤ q`,
`regime1Poly e q - 4 * A₁ * R * (4 / 5 * e / τ) ^ 2 > 0`. -/
theorem regime2_pos {e q : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 5)
    (hq_lb : 61 / 100 + 3 / 4 * e ≤ q) :
    let R := 61 / 50 + e
    let τ := 1 - 4 / 5 * e
    let A₁ := (1 + e) ^ 2 + 1
    0 < regime1Poly e q - 4 * A₁ * R * (4 / 5 * e / τ) ^ 2 := by
  intro R τ A₁
  have hτ_lb : 21 / 25 ≤ τ := by simp only [τ]; linarith
  have hτ_pos : 0 < τ := by linarith
  have hA₁_ub : A₁ ≤ 61 / 25 := by simp only [A₁]; nlinarith
  have hR_ub : R ≤ 71 / 50 := by simp only [R]; linarith
  have hsub_ub : 4 * A₁ * R * (4 / 5 * e / τ) ^ 2 ≤ 126 / 10 * e ^ 2 := by
    have hdiv : 4 / 5 * e / τ ≤ 20 / 21 * e := by
      rw [div_le_iff₀ hτ_pos]
      nlinarith
    have hsq : (4 / 5 * e / τ) ^ 2 ≤ (20 / 21 * e) ^ 2 := by
      have : 0 ≤ 4 / 5 * e / τ := by positivity
      nlinarith
    have hA₁R : 4 * A₁ * R ≤ 4 * (61 / 25) * (71 / 50) := by
      have hA₁_nn : 0 ≤ A₁ := by positivity
      have hR_nn : 0 ≤ R := by simp only [R]; linarith
      nlinarith
    have hstep1 : 4 * A₁ * R * (4 / 5 * e / τ) ^ 2 ≤
        4 * (61 / 25) * (71 / 50) * (20 / 21 * e) ^ 2 :=
      mul_le_mul hA₁R hsq (sq_nonneg _) (by positivity)
    have hstep2 : 4 * (61 / 25) * (71 / 50) * (20 / 21 * e) ^ 2 ≤ 126 / 10 * e ^ 2 := by
      nlinarith [sq_nonneg e]
    linarith
  let q₀ : ℝ := 61 / 100 + 3 / 4 * e
  have hmono_q : regime1Poly e q₀ ≤ regime1Poly e q := by
    rw [regime1Poly_eq_quad e q₀, regime1Poly_eq_quad e q]
    have he3nn : 0 ≤ e ^ 3 := pow_nonneg he0 3
    have he4nn : 0 ≤ e ^ 4 := pow_nonneg he0 4
    have he4 : e ^ 4 ≤ 1 / 5 * e ^ 3 := pow_succ_le_mul_of_le he0 he1 3
    have he5 : e ^ 5 ≤ 1 / 5 * e ^ 4 := pow_succ_le_mul_of_le he0 he1 4
    have he6 : e ^ 6 ≤ 1 / 5 * e ^ 5 := pow_succ_le_mul_of_le he0 he1 5
    let P2 : ℝ := 104 / 5 + 812 / 25 * e + 584 / 25 * e ^ 2 + 114 / 25 * e ^ 3 -
      48 / 25 * e ^ 4 - 32 / 25 * e ^ 5
    let P1 : ℝ := -(1952 / 125) - 6752 / 125 * e - 6096 / 125 * e ^ 2 - 416 / 25 * e ^ 3 +
      96 / 25 * e ^ 4 + 64 / 25 * e ^ 5
    have hP2_nn : 0 ≤ P2 := by
      simp only [P2]; linarith [sq_nonneg e]
    have hslope : 0 ≤ 2 * P2 * q₀ + P1 := by
      have hrew : 2 * P2 * q₀ + P1 =
          244 / 25 + 10506 / 625 * e + 17782 / 625 * e ^ 2 + 14977 / 625 * e ^ 3 +
            5211 / 625 * e ^ 4 - 1176 / 625 * e ^ 5 - 48 / 25 * e ^ 6 := by
        simp only [P2, P1, q₀]
        ring
      rw [hrew]
      linarith [sq_nonneg e]
    have hdiff : (e * P2 * q ^ 2 + e * P1 * q) - (e * P2 * q₀ ^ 2 + e * P1 * q₀) =
        e * (q - q₀) * (P2 * (q - q₀) + (2 * P2 * q₀ + P1)) := by ring
    have hqq0 : 0 ≤ q - q₀ := by simp only [q₀]; linarith
    have hnn : 0 ≤ e * (q - q₀) * (P2 * (q - q₀) + (2 * P2 * q₀ + P1)) := by positivity
    change e * P2 * q₀ ^ 2 + e * P1 * q₀ + _ ≤ e * P2 * q ^ 2 + e * P1 * q + _
    linarith
  have hval_q0 : 126 / 10 * e ^ 2 < regime1Poly e q₀ := regime2_q0_val_pos he0 he1
  linarith

/-- Linear bounds on `d3 = -R^2 * A₁^2 / 24` and `d4 = -R^2 * A₁^3 / 32` for `e ∈ [0, 11/100]`. -/
private theorem d3_d4_bounds_lo {e : ℝ} (he0 : 0 ≤ e) (he11 : e ≤ 11 / 100) :
    let R := 61 / 50 + e
    let A₁ := (1 + e) ^ 2 + 1
    let d3 := -(R ^ 2 * A₁ ^ 2 / 24)
    let d4 := -(R ^ 2 * A₁ ^ 3 / 32)
    (-(2481 / 10000 + 11 / 10 * e) ≤ d3) ∧
    (d3 ≤ -(248 / 1000 + 9 / 10 * e)) ∧
    (-(3722 / 10000 + 23 / 10 * e) ≤ d4) ∧
    (d4 ≤ -(372 / 1000 + 17 / 10 * e)) := by
  intro R A₁ d3 d4
  have he2 : e ^ 2 ≤ 11 / 100 * e := by nlinarith
  have he3 : e ^ 3 ≤ 11 / 100 * e ^ 2 := pow_succ_le_mul_of_le he0 he11 2
  have he4 : e ^ 4 ≤ 11 / 100 * e ^ 3 := pow_succ_le_mul_of_le he0 he11 3
  have he5 : e ^ 5 ≤ 11 / 100 * e ^ 4 := pow_succ_le_mul_of_le he0 he11 4
  have he6 : e ^ 6 ≤ 11 / 100 * e ^ 5 := pow_succ_le_mul_of_le he0 he11 5
  have he7 : e ^ 7 ≤ 11 / 100 * e ^ 6 := pow_succ_le_mul_of_le he0 he11 6
  have he8 : e ^ 8 ≤ 11 / 100 * e ^ 7 := pow_succ_le_mul_of_le he0 he11 7
  have hpow_nn : 0 ≤ e ^ 2 ∧ 0 ≤ e ^ 3 ∧ 0 ≤ e ^ 4 ∧ 0 ≤ e ^ 5 ∧ 0 ≤ e ^ 6 ∧
      0 ≤ e ^ 7 ∧ 0 ≤ e ^ 8 :=
    ⟨pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4, pow_nonneg he0 5,
      pow_nonneg he0 6, pow_nonneg he0 7, pow_nonneg he0 8⟩
  have h1eq : R ^ 2 * A₁ ^ 2 =
      3721 / 625 + 13542 / 625 * e + 22142 / 625 * e ^ 2 + 20921 / 625 * e ^ 3 +
        48121 / 2500 * e ^ 4 + 161 / 25 * e ^ 5 + e ^ 6 := by
    simp only [R, A₁]; ring
  have h2eq : R ^ 2 * A₁ ^ 3 =
      7442 / 625 + 34526 / 625 * e + 75089 / 625 * e ^ 2 + 99668 / 625 * e ^ 3 +
        352178 / 2500 * e ^ 4 + 212126 / 2500 * e ^ 5 + 85321 / 2500 * e ^ 6 +
        211 / 25 * e ^ 7 + e ^ 8 := by
    simp only [R, A₁]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [d3]; linarith
  · simp only [d3]; linarith
  · simp only [d4]; linarith
  · simp only [d4]; linarith

/-- Tighter upper bounds on `-d3` and `-d4` for `e ∈ [0, 6/100]`. -/
private theorem d3_d4_lb_tiny {e : ℝ} (he0 : 0 ≤ e) (he6 : e ≤ 6 / 100) :
    let R := 61 / 50 + e
    let A₁ := (1 + e) ^ 2 + 1
    let d3 := -(R ^ 2 * A₁ ^ 2 / 24)
    let d4 := -(R ^ 2 * A₁ ^ 3 / 32)
    (-(2481 / 10000 + e) ≤ d3) ∧ (-(3722 / 10000 + 2 * e) ≤ d4) := by
  intro R A₁ d3 d4
  have he2 : e ^ 2 ≤ 6 / 100 * e := by nlinarith
  have he3 : e ^ 3 ≤ 6 / 100 * e ^ 2 := pow_succ_le_mul_of_le he0 he6 2
  have he4 : e ^ 4 ≤ 6 / 100 * e ^ 3 := pow_succ_le_mul_of_le he0 he6 3
  have he5 : e ^ 5 ≤ 6 / 100 * e ^ 4 := pow_succ_le_mul_of_le he0 he6 4
  have he6p : e ^ 6 ≤ 6 / 100 * e ^ 5 := pow_succ_le_mul_of_le he0 he6 5
  have he7 : e ^ 7 ≤ 6 / 100 * e ^ 6 := pow_succ_le_mul_of_le he0 he6 6
  have he8 : e ^ 8 ≤ 6 / 100 * e ^ 7 := pow_succ_le_mul_of_le he0 he6 7
  have h1eq : R ^ 2 * A₁ ^ 2 =
      3721 / 625 + 13542 / 625 * e + 22142 / 625 * e ^ 2 + 20921 / 625 * e ^ 3 +
        48121 / 2500 * e ^ 4 + 161 / 25 * e ^ 5 + e ^ 6 := by
    simp only [R, A₁]; ring
  have h2eq : R ^ 2 * A₁ ^ 3 =
      7442 / 625 + 34526 / 625 * e + 75089 / 625 * e ^ 2 + 99668 / 625 * e ^ 3 +
        352178 / 2500 * e ^ 4 + 212126 / 2500 * e ^ 5 + 85321 / 2500 * e ^ 6 +
        211 / 25 * e ^ 7 + e ^ 8 := by
    simp only [R, A₁]; ring
  constructor
  · simp only [d3]; linarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4,
      pow_nonneg he0 5, pow_nonneg he0 6]
  · simp only [d4]; linarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4,
      pow_nonneg he0 5, pow_nonneg he0 6, pow_nonneg he0 7, pow_nonneg he0 8]

/-- The quartic lower-bound positivity goal for Regime 3. -/
private def r3QuarticPos (e p : ℝ) : Prop :=
  let R := 61 / 50 + e
  let A₁ := (1 + e) ^ 2 + 1
  let d0 := 121 / 2500 - 101 / 125 * e + 97 / 25 * e ^ 2
  let d1 := -(1521 / 5000) + 807 / 250 * e - 123 / 50 * e ^ 2 + 8 / 25 * e ^ 3 - 16 / 25 * e ^ 4
  let d2 := 6279 / 10000 - 21821 / 10000 * e - 39321 / 20000 * e ^ 2 - 7 / 8 * e ^ 3 +
    103 / 200 * e ^ 4
  let d3 := -(R ^ 2 * A₁ ^ 2 / 24)
  let d4 := -(R ^ 2 * A₁ ^ 3 / 32)
  0 < d0 + d1 * p + d2 * p ^ 2 + d3 * p ^ 3 + d4 * p ^ 4

/-- Case 3C (`11/100 ≤ e ≤ 1/5`): the quartic polynomial is strictly positive. -/
private theorem regime3_case_hi {e p : ℝ} (he_lo : 11 / 100 ≤ e) (he1 : e ≤ 1 / 5)
    (hp0 : 0 ≤ p) (hp_ub : p ≤ 39 / 100 - 13 / 10 * e) :
    r3QuarticPos e p := by
  unfold r3QuarticPos
  intro R A₁ d0 d1 d2 d3 d4
  have he0 : 0 ≤ e := by linarith
  have hd0_pos : 0 < d0 := by
    simp only [d0]; nlinarith [sq_nonneg (e - 101 / 970)]
  have hfactor : d0 + d1 * p + d2 * p ^ 2 + d3 * p ^ 3 + d4 * p ^ 4 =
      d0 + p * (d1 + d2 * p + d3 * p ^ 2 + d4 * p ^ 3) := by ring
  rw [hfactor]
  suffices hslope : 0 ≤ d1 + d2 * p + d3 * p ^ 2 + d4 * p ^ 3 by nlinarith
  have he4 : e ^ 4 ≤ 1 / 5 * e ^ 3 := pow_succ_le_mul_of_le he0 he1 3
  have he3nn : 0 ≤ e ^ 3 := pow_nonneg he0 3
  have he4nn : 0 ≤ e ^ 4 := pow_nonneg he0 4
  by_cases he15 : e ≤ 15 / 100
  · -- Subcase `e ∈ [11/100, 15/100]`: `p ≤ 1/4`, `d1 ≥ 2/100`, `d2 ≥ 1/4`, `d3 ≥ -43/100`.
    have hd1_lb : 2 / 100 ≤ d1 := by
      simp only [d1]
      have hfac : -(1521 / 5000) + 807 / 250 * e - 123 / 50 * e ^ 2 =
          10557 / 500000 + (e - 11 / 100) * (807 / 250 - 123 / 50 * (e + 11 / 100)) := by ring
      have hprod : 0 ≤ (e - 11 / 100) * (807 / 250 - 123 / 50 * (e + 11 / 100)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hd2_lb : 1 / 4 ≤ d2 := by
      simp only [d2]
      have he2u : e ^ 2 ≤ (15 / 100) ^ 2 := by
        have := mul_self_le_mul_self he0 he15; linarith [show e * e = e ^ 2 by ring]
      have he3u : e ^ 3 ≤ 15 / 100 * e ^ 2 := pow_succ_le_mul_of_le he0 he15 2
      linarith
    have hR_ub : R ≤ 137 / 100 := by simp only [R]; linarith
    have hA₁_ub : A₁ ≤ 233 / 100 := by
      simp only [A₁]
      have hsq : (1 + e) * (1 + e) ≤ (23 / 20) * (23 / 20) :=
        mul_self_le_mul_self (by linarith) (by linarith)
      linarith [show (1 + e) * (1 + e) = (1 + e) ^ 2 by ring]
    have hR_nn : 0 ≤ R := by simp only [R]; linarith
    have hA₁_nn : 0 ≤ A₁ := by simp only [A₁]; positivity
    have hR2 : R ^ 2 ≤ (137 / 100) ^ 2 := by
      have := mul_self_le_mul_self hR_nn hR_ub; linarith [show R * R = R ^ 2 by ring]
    have hA2 : A₁ ^ 2 ≤ (233 / 100) ^ 2 := by
      have := mul_self_le_mul_self hA₁_nn hA₁_ub; linarith [show A₁ * A₁ = A₁ ^ 2 by ring]
    have hA3 : A₁ ^ 3 ≤ (233 / 100) ^ 3 := by
      calc A₁ ^ 3 = A₁ ^ 2 * A₁ := by ring
        _ ≤ (233 / 100) ^ 2 * (233 / 100) := mul_le_mul hA2 hA₁_ub hA₁_nn (by positivity)
        _ = (233 / 100) ^ 3 := by ring
    have hd3_lb : -(43 / 100) ≤ d3 := by
      simp only [d3]
      have := mul_le_mul hR2 hA2 (sq_nonneg A₁) (by positivity)
      linarith
    have hd4_lb : -(3 / 4) ≤ d4 := by
      simp only [d4]
      have := mul_le_mul hR2 hA3 (pow_nonneg hA₁_nn 3) (by positivity)
      linarith
    have hp_ub' : p ≤ 1 / 4 := by linarith
    have hp2 : p ^ 2 ≤ 1 / 4 * p := by rw [sq]; exact mul_le_mul_of_nonneg_right hp_ub' hp0
    have hp3 : p ^ 3 ≤ 1 / 4 * p ^ 2 := pow_succ_le_mul_of_le hp0 hp_ub' 2
    have h2 : 1 / 4 * p ≤ d2 * p := mul_le_mul_of_nonneg_right hd2_lb hp0
    have h3 : -(43 / 100) * p ^ 2 ≤ d3 * p ^ 2 := mul_le_mul_of_nonneg_right hd3_lb (sq_nonneg p)
    have h4 : -(3 / 4) * p ^ 3 ≤ d4 * p ^ 3 := mul_le_mul_of_nonneg_right hd4_lb (pow_nonneg hp0 3)
    linarith
  · -- Subcase `e ∈ (15/100, 1/5]`: `p ≤ 1/5`, `d1 ≥ 12/100`, `d2 ≥ 1/10`, `d3 ≥ -51/100`.
    push Not at he15
    have hd1_lb : 12 / 100 ≤ d1 := by
      simp only [d1]
      have hfac : -(1521 / 5000) + 807 / 250 * e - 123 / 50 * e ^ 2 =
          2493 / 20000 + (e - 15 / 100) * (807 / 250 - 123 / 50 * (e + 15 / 100)) := by ring
      have hprod : 0 ≤ (e - 15 / 100) * (807 / 250 - 123 / 50 * (e + 15 / 100)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hd2_lb : 1 / 10 ≤ d2 := by
      simp only [d2]
      have he2u : e ^ 2 ≤ (1 / 5) ^ 2 := by
        have := mul_self_le_mul_self he0 he1; linarith [show e * e = e ^ 2 by ring]
      have he3u : e ^ 3 ≤ 1 / 5 * e ^ 2 := pow_succ_le_mul_of_le he0 he1 2
      linarith
    have hR_ub : R ≤ 71 / 50 := by simp only [R]; linarith
    have hA₁_ub : A₁ ≤ 61 / 25 := by
      simp only [A₁]
      have hsq : (1 + e) * (1 + e) ≤ (6 / 5) * (6 / 5) :=
        mul_self_le_mul_self (by linarith) (by linarith)
      linarith [show (1 + e) * (1 + e) = (1 + e) ^ 2 by ring]
    have hR_nn : 0 ≤ R := by simp only [R]; linarith
    have hA₁_nn : 0 ≤ A₁ := by simp only [A₁]; positivity
    have hR2 : R ^ 2 ≤ (71 / 50) ^ 2 := by
      have := mul_self_le_mul_self hR_nn hR_ub; linarith [show R * R = R ^ 2 by ring]
    have hA2 : A₁ ^ 2 ≤ (61 / 25) ^ 2 := by
      have := mul_self_le_mul_self hA₁_nn hA₁_ub; linarith [show A₁ * A₁ = A₁ ^ 2 by ring]
    have hA3 : A₁ ^ 3 ≤ (61 / 25) ^ 3 := by
      calc A₁ ^ 3 = A₁ ^ 2 * A₁ := by ring
        _ ≤ (61 / 25) ^ 2 * (61 / 25) := mul_le_mul hA2 hA₁_ub hA₁_nn (by positivity)
        _ = (61 / 25) ^ 3 := by ring
    have hd3_lb : -(51 / 100) ≤ d3 := by
      simp only [d3]
      have := mul_le_mul hR2 hA2 (sq_nonneg A₁) (by positivity)
      linarith
    have hd4_lb : -(95 / 100) ≤ d4 := by
      simp only [d4]
      have := mul_le_mul hR2 hA3 (pow_nonneg hA₁_nn 3) (by positivity)
      linarith
    have hp_ub' : p ≤ 1 / 5 := by linarith
    have hp2 : p ^ 2 ≤ 1 / 5 * p := by rw [sq]; exact mul_le_mul_of_nonneg_right hp_ub' hp0
    have hp3 : p ^ 3 ≤ 1 / 5 * p ^ 2 := pow_succ_le_mul_of_le hp0 hp_ub' 2
    have h2 : 1 / 10 * p ≤ d2 * p := mul_le_mul_of_nonneg_right hd2_lb hp0
    have h3 : -(51 / 100) * p ^ 2 ≤ d3 * p ^ 2 := mul_le_mul_of_nonneg_right hd3_lb (sq_nonneg p)
    have h4 : -(95 / 100) * p ^ 3 ≤ d4 * p ^ 3 :=
      mul_le_mul_of_nonneg_right hd4_lb (pow_nonneg hp0 3)
    linarith

/-- Helper: Case 3A proxy discriminant positivity on `[0, 11/100]`. -/
private theorem regime3_3A_disc_pos {e : ℝ} (he0 : 0 ≤ e) (he11 : e ≤ 11 / 100) :
    0 < 4 * (55 / 100 - 295 / 100 * e) *
        (121 / 2500 - 101 / 125 * e + 97 / 25 * e ^ 2) -
        (305 / 1000 - 295 / 100 * e) ^ 2 := by
  have hrew : 4 * (55 / 100 - 295 / 100 * e) *
      (121 / 2500 - 101 / 125 * e + 97 / 25 * e ^ 2) -
      (305 / 1000 - 295 / 100 * e) ^ 2 =
      2691 / 200000 - 27461 / 50000 * e + 93679 / 10000 * e ^ 2 - 5723 / 125 * e ^ 3 := by ring
  rw [hrew]
  by_cases he7 : e ≤ 7 / 100
  · have he3 : e ^ 3 ≤ 7 / 100 * e ^ 2 := pow_succ_le_mul_of_le he0 he7 2
    have hq : 0 < 2691 / 200000 - 27461 / 50000 * e +
        (93679 / 10000 - 5723 / 125 * (7 / 100)) * e ^ 2 := by
      nlinarith [sq_nonneg (e - 45 / 1000)]
    linarith
  · push Not at he7
    have hfac : 2691 / 200000 - 27461 / 50000 * e + 93679 / 10000 * e ^ 2 -
        5723 / 125 * e ^ 3 =
        (2389397 / 500000000 + 15343 / 2500000 * e) +
          (e - 7 / 100) * (11 / 100 - e) * (-(56339 / 50000) + 5723 / 125 * e) := by ring
    rw [hfac]
    have h1 : 0 ≤ e - 7 / 100 := by linarith
    have h2 : 0 ≤ 11 / 100 - e := by linarith
    have h3 : 0 ≤ -(56339 / 50000) + 5723 / 125 * e := by linarith
    have hprod : 0 ≤ (e - 7 / 100) * (11 / 100 - e) * (-(56339 / 50000) + 5723 / 125 * e) := by
      positivity
    linarith

/-- Case 3A (`0 ≤ e < 11/100`, `0 ≤ p ≤ 11/50`): quadratic lower bound via `D2` has positive
discriminant. -/
private theorem regime3_case_3A {e p : ℝ} (he0 : 0 ≤ e) (he11 : e ≤ 11 / 100)
    (hp0 : 0 ≤ p) (hp_lo : p ≤ 11 / 50) :
    r3QuarticPos e p := by
  unfold r3QuarticPos
  intro R A₁ d0 d1 d2 d3 d4
  have hd0_pos : 0 < d0 := by
    simp only [d0]; nlinarith [sq_nonneg (e - 101 / 970)]
  have hd3_neg : d3 ≤ 0 := by simp only [d3]; exact neg_nonpos.mpr (by positivity)
  have hd4_neg : d4 ≤ 0 := by simp only [d4]; exact neg_nonpos.mpr (by positivity)
  let D2 : ℝ := d2 + (11 / 50) * d3 + (11 / 50) ^ 2 * d4
  have hquad_le : d0 + d1 * p + D2 * p ^ 2 ≤
      d0 + d1 * p + d2 * p ^ 2 + d3 * p ^ 3 + d4 * p ^ 4 := by
    have h3 : (11 / 50) * d3 * p ^ 2 ≤ d3 * p ^ 3 := by
      have : p ^ 3 ≤ (11 / 50) * p ^ 2 := pow_succ_le_mul_of_le hp0 hp_lo 2
      have := mul_le_mul_of_nonpos_left this hd3_neg
      linarith
    have h4 : (11 / 50) ^ 2 * d4 * p ^ 2 ≤ d4 * p ^ 4 := by
      have hp2 : p ^ 2 ≤ (11 / 50) ^ 2 := by
        have := mul_self_le_mul_self hp0 hp_lo; linarith [show p * p = p ^ 2 by ring]
      have : p ^ 4 ≤ (11 / 50) ^ 2 * p ^ 2 := by
        calc p ^ 4 = p ^ 2 * p ^ 2 := by ring
          _ ≤ (11 / 50) ^ 2 * p ^ 2 := mul_le_mul_of_nonneg_right hp2 (sq_nonneg p)
      have := mul_le_mul_of_nonpos_left this hd4_neg
      linarith
    simp only [D2]; linarith
  obtain ⟨hd3_lb, _, hd4_lb, _⟩ := d3_d4_bounds_lo he0 he11
  change -(2481 / 10000 + 11 / 10 * e) ≤ d3 at hd3_lb
  change -(3722 / 10000 + 23 / 10 * e) ≤ d4 at hd4_lb
  have he2 : e ^ 2 ≤ 11 / 100 * e := by rw [sq]; exact mul_le_mul_of_nonneg_right he11 he0
  have he3 : e ^ 3 ≤ 11 / 100 * e ^ 2 := pow_succ_le_mul_of_le he0 he11 2
  have he4 : e ^ 4 ≤ 11 / 100 * e ^ 3 := pow_succ_le_mul_of_le he0 he11 3
  have hD2_lb : 55 / 100 - 295 / 100 * e ≤ D2 := by
    simp only [D2, d2]
    linarith [pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4]
  have hD2_pos : 0 < D2 := by linarith
  by_cases hd1_nn : 0 ≤ d1
  · have h1 : 0 ≤ d1 * p := mul_nonneg hd1_nn hp0
    have h2 : 0 ≤ D2 * p ^ 2 := mul_nonneg hD2_pos.le (sq_nonneg p)
    linarith
  · push Not at hd1_nn
    have hd1_lb : -(305 / 1000 - 295 / 100 * e) ≤ d1 := by
      simp only [d1]
      linarith [pow_nonneg he0 2, pow_nonneg he0 3]
    have hd1_sq : d1 ^ 2 ≤ (305 / 1000 - 295 / 100 * e) ^ 2 := by
      have hneg : 0 ≤ -d1 := by linarith
      have hle : -d1 ≤ 305 / 1000 - 295 / 100 * e := by linarith
      have hmul := mul_self_le_mul_self hneg hle
      linarith [show (-d1) * (-d1) = d1 ^ 2 by ring,
        show (305 / 1000 - 295 / 100 * e) * (305 / 1000 - 295 / 100 * e) =
          (305 / 1000 - 295 / 100 * e) ^ 2 by ring]
    have hdisc : 0 < 4 * D2 * d0 - d1 ^ 2 := by
      have h4Dd0 : 4 * (55 / 100 - 295 / 100 * e) * d0 ≤ 4 * D2 * d0 :=
        mul_le_mul_of_nonneg_right (by linarith) hd0_pos.le
      have hpoly := regime3_3A_disc_pos he0 he11
      change 0 < 4 * (55 / 100 - 295 / 100 * e) * d0 - (305 / 1000 - 295 / 100 * e) ^ 2 at hpoly
      linarith
    have hcomp : 4 * D2 * (d0 + d1 * p + D2 * p ^ 2) =
        (2 * D2 * p + d1) ^ 2 + (4 * D2 * d0 - d1 ^ 2) := by ring
    have hrhs_pos : 0 < 4 * D2 * (d0 + d1 * p + D2 * p ^ 2) := by
      linarith [sq_nonneg (2 * D2 * p + d1)]
    have hpos_q : 0 < d0 + d1 * p + D2 * p ^ 2 :=
      pos_of_mul_pos_right hrhs_pos (by linarith)
    linarith

/-- Helper: Case 3B discriminant positivity on `[0, 6/100]`. -/
private theorem regime3_3B_disc_pos {e : ℝ} (he0 : 0 ≤ e) (he6 : e ≤ 6 / 100) :
    0 < 4 * (369 / 1000 - 255 / 100 * e) *
        (121 / 2500 - 101 / 125 * e + 97 / 25 * e ^ 2) -
        (264 / 1000 - 295 / 100 * e) ^ 2 := by
  have he3 : e ^ 3 ≤ 6 / 100 * e ^ 2 := pow_succ_le_mul_of_le he0 he6 2
  have hrew : 4 * (369 / 1000 - 255 / 100 * e) *
      (121 / 2500 - 101 / 125 * e + 97 / 25 * e ^ 2) -
      (264 / 1000 - 295 / 100 * e) ^ 2 =
      1089 / 625000 - 8043 / 62500 * e + 263299 / 50000 * e ^ 2 - 4947 / 125 * e ^ 3 := by ring
  rw [hrew]
  have hq : 0 < 1089 / 625000 - 8043 / 62500 * e +
      (263299 / 50000 - 4947 / 125 * (6 / 100)) * e ^ 2 := by
    nlinarith [sq_nonneg (e - 22 / 1000)]
  linarith

/-- Case 3B (`0 ≤ e < 11/100`, `11/50 < p ≤ 39/100 - 13/10 * e`): secant quadratic lower bound. -/
private theorem regime3_case_3B {e p : ℝ} (he0 : 0 ≤ e) (he11 : e ≤ 11 / 100)
    (hp_lo : 11 / 50 ≤ p) (hp_ub : p ≤ 39 / 100 - 13 / 10 * e) :
    r3QuarticPos e p := by
  unfold r3QuarticPos
  intro R A₁ d0 d1 d2 d3 d4
  have hd0_pos : 0 < d0 := by
    simp only [d0]; nlinarith [sq_nonneg (e - 101 / 970)]
  have hd3_neg : d3 ≤ 0 := by simp only [d3]; exact neg_nonpos.mpr (by positivity)
  have hd4_neg : d4 ≤ 0 := by simp only [d4]; exact neg_nonpos.mpr (by positivity)
  let a : ℝ := 11 / 50
  let b : ℝ := 39 / 100 - 13 / 10 * e
  have hp0 : 0 ≤ p := by linarith
  have hp3_ub : p ^ 3 ≤ (a + b) * p ^ 2 - a * b * p := by
    have h1 : 0 ≤ (p - a) * (b - p) :=
      mul_nonneg (by simp only [a]; linarith) (by simp only [b]; linarith)
    have h2 : 0 ≤ p * ((p - a) * (b - p)) := mul_nonneg hp0 h1
    linarith [show p * ((p - a) * (b - p)) = ((a + b) * p ^ 2 - a * b * p) - p ^ 3 by ring]
  have hp4_ub : p ^ 4 ≤ ((a + b) ^ 2 - a * b) * p ^ 2 - a * b * (a + b) * p := by
    have h1 : 0 ≤ (p - a) * (b - p) :=
      mul_nonneg (by simp only [a]; linarith) (by simp only [b]; linarith)
    have h2 : 0 ≤ p ^ 2 * ((p - a) * (b - p)) := mul_nonneg (sq_nonneg p) h1
    have h3 : p ^ 4 ≤ (a + b) * p ^ 3 - a * b * p ^ 2 := by
      linarith [show p ^ 2 * ((p - a) * (b - p)) =
        ((a + b) * p ^ 3 - a * b * p ^ 2) - p ^ 4 by ring]
    have hab_nn : 0 ≤ a + b := by simp only [a, b]; linarith
    have h4 := mul_le_mul_of_nonneg_left hp3_ub hab_nn
    linarith
  let D1 : ℝ := d1 - d3 * a * b - d4 * a * b * (a + b)
  let D2 : ℝ := d2 + d3 * (a + b) + d4 * ((a + b) ^ 2 - a * b)
  have hquad_le : d0 + D1 * p + D2 * p ^ 2 ≤
      d0 + d1 * p + d2 * p ^ 2 + d3 * p ^ 3 + d4 * p ^ 4 := by
    have h3 := mul_le_mul_of_nonpos_left hp3_ub hd3_neg
    have h4 := mul_le_mul_of_nonpos_left hp4_ub hd4_neg
    simp only [D1, D2]
    linarith
  have hab_nn : 0 ≤ a * b := by simp only [a, b]; nlinarith
  have hapb_nn : 0 ≤ a + b := by simp only [a, b]; linarith
  have habs_nn : 0 ≤ a * b * (a + b) := mul_nonneg hab_nn hapb_nn
  have hsqab_nn : 0 ≤ (a + b) ^ 2 - a * b := by
    simp only [a, b]; nlinarith [sq_nonneg e]
  obtain ⟨hd3_lb, hd3_ub, hd4_lb, hd4_ub⟩ := d3_d4_bounds_lo he0 he11
  change -(2481 / 10000 + 11 / 10 * e) ≤ d3 at hd3_lb
  change d3 ≤ -(248 / 1000 + 9 / 10 * e) at hd3_ub
  change -(3722 / 10000 + 23 / 10 * e) ≤ d4 at hd4_lb
  change d4 ≤ -(372 / 1000 + 17 / 10 * e) at hd4_ub
  have hD1_eq : D1 = d1 - d3 * (a * b) - d4 * (a * b * (a + b)) := by simp only [D1]; ring
  by_cases he6 : e ≤ 6 / 100
  · obtain ⟨hd3_t, hd4_t⟩ := d3_d4_lb_tiny he0 he6
    change -(2481 / 10000 + e) ≤ d3 at hd3_t
    change -(3722 / 10000 + 2 * e) ≤ d4 at hd4_t
    have he2 : e ^ 2 ≤ 6 / 100 * e := by rw [sq]; exact mul_le_mul_of_nonneg_right he6 he0
    have he3 : e ^ 3 ≤ 6 / 100 * e ^ 2 := pow_succ_le_mul_of_le he0 he6 2
    have he4 : e ^ 4 ≤ 6 / 100 * e ^ 3 := pow_succ_le_mul_of_le he0 he6 3
    have hD2_lb : 369 / 1000 - 255 / 100 * e ≤ D2 := by
      have h3 := mul_le_mul_of_nonneg_right hd3_t hapb_nn
      have h4 := mul_le_mul_of_nonneg_right hd4_t hsqab_nn
      have hsub : d2 + (-(2481 / 10000 + e)) * (a + b) +
          (-(3722 / 10000 + 2 * e)) * ((a + b) ^ 2 - a * b) =
          18499907 / 50000000 - 255831 / 100000 * e + 326233 / 250000 * e ^ 2 -
            851 / 200 * e ^ 3 + 103 / 200 * e ^ 4 := by
        simp only [d2, a, b]; ring
      have hquad : 369 / 1000 - 255 / 100 * e ≤
          18499907 / 50000000 - 255831 / 100000 * e +
            (326233 / 250000 - 851 / 200 * (6 / 100)) * e ^ 2 := by
        linarith [sq_nonneg e]
      have hlb : 369 / 1000 - 255 / 100 * e ≤
          d2 + (-(2481 / 10000 + e)) * (a + b) +
            (-(3722 / 10000 + 2 * e)) * ((a + b) ^ 2 - a * b) := by
        rw [hsub]
        linarith only [hquad, he3, pow_nonneg he0 2, pow_nonneg he0 4]
      simp only [D2]
      linarith only [h3, h4, hlb]
    have hD2_pos : 0 < D2 := by linarith only [hD2_lb, he6]
    have hD1_lb : -(264 / 1000) + 295 / 100 * e ≤ D1 := by
      have h3 := mul_le_mul_of_nonneg_right hd3_ub hab_nn
      have h4 := mul_le_mul_of_nonneg_right hd4_ub habs_nn
      have hsub : d1 - (-(248 / 1000 + 9 / 10 * e)) * (a * b) -
          (-(372 / 1000 + 17 / 10 * e)) * (a * b * (a + b)) =
          -(32931483 / 125000000) + 16084373 / 5000000 * e - 3831613 / 1250000 * e ^ 2 +
            47603 / 50000 * e ^ 3 - 16 / 25 * e ^ 4 := by
        simp only [d1, a, b]; ring
      have hlb : -(264 / 1000) + 295 / 100 * e ≤
          d1 - (-(248 / 1000 + 9 / 10 * e)) * (a * b) -
            (-(372 / 1000 + 17 / 10 * e)) * (a * b * (a + b)) := by
        rw [hsub]
        linarith only [he0, he2, he4, pow_nonneg he0 2, pow_nonneg he0 3]
      rw [hD1_eq]
      linarith only [h3, h4, hlb]
    have hD1_ub : D1 ≤ 0 := by
      have h3 := mul_le_mul_of_nonneg_right hd3_t hab_nn
      have h4 := mul_le_mul_of_nonneg_right hd4_t habs_nn
      have hsub : d1 - (-(2481 / 10000 + e)) * (a * b) -
          (-(3722 / 10000 + 2 * e)) * (a * b * (a + b)) =
          -(658582041 / 2500000000) + 16205351 / 5000000 * e -
            79490401 / 25000000 * e ^ 2 + 2659 / 2500 * e ^ 3 - 16 / 25 * e ^ 4 := by
        simp only [d1, a, b]; ring
      have hub : d1 - (-(2481 / 10000 + e)) * (a * b) -
          (-(3722 / 10000 + 2 * e)) * (a * b * (a + b)) ≤ 0 := by
        rw [hsub]
        linarith only [he0, he6, he3, pow_nonneg he0 2, pow_nonneg he0 3, pow_nonneg he0 4]
      rw [hD1_eq]
      exact (sub_le_sub (sub_le_sub_left h3 d1) h4).trans hub
    have hD1_sq : D1 ^ 2 ≤ (264 / 1000 - 295 / 100 * e) ^ 2 := by
      have hneg : 0 ≤ -D1 := by linarith only [hD1_ub]
      have hle : -D1 ≤ 264 / 1000 - 295 / 100 * e := by linarith only [hD1_lb]
      have hmul := mul_self_le_mul_self hneg hle
      linarith only [hmul, show (-D1) * (-D1) = D1 ^ 2 by ring,
        show (264 / 1000 - 295 / 100 * e) * (264 / 1000 - 295 / 100 * e) =
          (264 / 1000 - 295 / 100 * e) ^ 2 by ring]
    have hdisc : 0 < 4 * D2 * d0 - D1 ^ 2 := by
      have h4Dd0 : 4 * (369 / 1000 - 255 / 100 * e) * d0 ≤ 4 * D2 * d0 :=
        mul_le_mul_of_nonneg_right (by linarith only [hD2_lb]) hd0_pos.le
      have hpoly := regime3_3B_disc_pos he0 he6
      change 0 < 4 * (369 / 1000 - 255 / 100 * e) * d0 - (264 / 1000 - 295 / 100 * e) ^ 2 at hpoly
      linarith only [h4Dd0, hpoly, hD1_sq]
    have hcomp : 4 * D2 * (d0 + D1 * p + D2 * p ^ 2) =
        (2 * D2 * p + D1) ^ 2 + (4 * D2 * d0 - D1 ^ 2) := by ring
    have hrhs_pos : 0 < 4 * D2 * (d0 + D1 * p + D2 * p ^ 2) := by
      linarith only [hcomp, hdisc, sq_nonneg (2 * D2 * p + D1)]
    have hpos_q : 0 < d0 + D1 * p + D2 * p ^ 2 :=
      pos_of_mul_pos_right hrhs_pos (by linarith only [hD2_pos])
    linarith only [hquad_le, hpos_q]
  · -- `6/100 < e ≤ 11/100`: `2 * D2 * a + D1 ≥ 0` and `f(a) > 0`.
    push Not at he6
    have he2 : e ^ 2 ≤ 11 / 100 * e := by rw [sq]; exact mul_le_mul_of_nonneg_right he11 he0
    have he2_lb : 6 / 100 * e ≤ e ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right he6.le he0
    have he3 : e ^ 3 ≤ 11 / 100 * e ^ 2 := pow_succ_le_mul_of_le he0 he11 2
    have he4 : e ^ 4 ≤ 11 / 100 * e ^ 3 := pow_succ_le_mul_of_le he0 he11 3
    have hD2_lb : 369 / 1000 - 265 / 100 * e ≤ D2 := by
      have h3 := mul_le_mul_of_nonneg_right hd3_lb hapb_nn
      have h4 := mul_le_mul_of_nonneg_right hd4_lb hsqab_nn
      have hsub : d2 + (-(2481 / 10000 + 11 / 10 * e)) * (a + b) +
          (-(3722 / 10000 + 23 / 10 * e)) * ((a + b) ^ 2 - a * b) =
          18499907 / 50000000 - 6763 / 2500 * e + 456233 / 250000 * e ^ 2 -
            2381 / 500 * e ^ 3 + 103 / 200 * e ^ 4 := by
        simp only [d2, a, b]; ring
      have hlb : 369 / 1000 - 265 / 100 * e ≤
          d2 + (-(2481 / 10000 + 11 / 10 * e)) * (a + b) +
            (-(3722 / 10000 + 23 / 10 * e)) * ((a + b) ^ 2 - a * b) := by
        rw [hsub]
        linarith only [he2_lb, he3, pow_nonneg he0 2, pow_nonneg he0 4]
      simp only [D2]
      linarith only [h3, h4, hlb]
    have hD2_pos : 0 < D2 := by linarith only [hD2_lb, he11]
    have hD1_lb : -(264 / 1000) + 287 / 100 * e ≤ D1 := by
      have h3 := mul_le_mul_of_nonneg_right hd3_ub hab_nn
      have h4 := mul_le_mul_of_nonneg_right hd4_ub habs_nn
      have hsub : d1 - (-(248 / 1000 + 9 / 10 * e)) * (a * b) -
          (-(372 / 1000 + 17 / 10 * e)) * (a * b * (a + b)) =
          -(32931483 / 125000000) + 16084373 / 5000000 * e - 3831613 / 1250000 * e ^ 2 +
            47603 / 50000 * e ^ 3 - 16 / 25 * e ^ 4 := by
        simp only [d1, a, b]; ring
      have hlb : -(264 / 1000) + 287 / 100 * e ≤
          d1 - (-(248 / 1000 + 9 / 10 * e)) * (a * b) -
            (-(372 / 1000 + 17 / 10 * e)) * (a * b * (a + b)) := by
        rw [hsub]
        linarith only [he0, he2, he4, pow_nonneg he0 2, pow_nonneg he0 3]
      rw [hD1_eq]
      linarith only [h3, h4, hlb]
    have hslope_a : 0 ≤ 2 * D2 * a + D1 := by
      simp only [a]; linarith only [hD2_lb, hD1_lb, he6]
    have hva_pos : 0 < d0 + D1 * a + D2 * a ^ 2 := by
      have hrew : (121 / 2500 - 101 / 125 * e + 97 / 25 * e ^ 2) +
          (-(264 / 1000) + 287 / 100 * e) * (11 / 50) +
          (369 / 1000 - 265 / 100 * e) * (11 / 50) ^ 2 =
          97 / 25 * (e - 4 / 100) ^ 2 + 277 / 50000 * e + 4929 / 2500000 := by ring
      have hval : 0 < (121 / 2500 - 101 / 125 * e + 97 / 25 * e ^ 2) +
          (-(264 / 1000) + 287 / 100 * e) * (11 / 50) +
          (369 / 1000 - 265 / 100 * e) * (11 / 50) ^ 2 := by
        rw [hrew]
        linarith only [he0, sq_nonneg (e - 4 / 100)]
      change 0 < d0 + (-(264 / 1000) + 287 / 100 * e) * a +
        (369 / 1000 - 265 / 100 * e) * a ^ 2 at hval
      have h1 : (-(264 / 1000) + 287 / 100 * e) * a ≤ D1 * a :=
        mul_le_mul_of_nonneg_right hD1_lb (by simp only [a]; positivity)
      have h2 : (369 / 1000 - 265 / 100 * e) * a ^ 2 ≤ D2 * a ^ 2 :=
        mul_le_mul_of_nonneg_right hD2_lb (sq_nonneg a)
      exact lt_of_lt_of_le hval (add_le_add (add_le_add le_rfl h1) h2)
    have htaylor : d0 + D1 * p + D2 * p ^ 2 =
        (d0 + D1 * a + D2 * a ^ 2) + (2 * D2 * a + D1) * (p - a) + D2 * (p - a) ^ 2 := by ring
    have hpa : 0 ≤ p - a := by simp only [a]; linarith only [hp_lo]
    have h1 : 0 ≤ (2 * D2 * a + D1) * (p - a) := mul_nonneg hslope_a hpa
    have h2 : 0 ≤ D2 * (p - a) ^ 2 := mul_nonneg hD2_pos.le (sq_nonneg (p - a))
    linarith only [hquad_le, htaylor, hva_pos, h1, h2]

/-- Regime-3 polynomial positivity: for `e ∈ [0, 1 / 5]` and `p ∈ [0, 39/100 - 13/10 * e]`,
the quartic lower bound `C(e, 1 - p) - (R^2 / A₁) * (z + z^2/2 + z^3/3 + z^4/2)` is strictly
positive (where `z = A₁ * p / 2`). -/
theorem regime3_poly_pos {e p : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 5)
    (hp0 : 0 ≤ p) (hp_ub : p ≤ 39 / 100 - 13 / 10 * e) :
    let R := 61 / 50 + e
    let τ := 1 - 4 / 5 * e
    let β := (1 + e) ^ 2
    let A₁ := β + 1
    let q := 1 - p
    let C := (R ^ 2 - 2 * R * q * τ + q * τ ^ 2) - p * β * q * τ ^ 2 - q ^ 2 * (1 - τ ^ 2)
    let z := A₁ * p / 2
    0 < C - (R ^ 2 / A₁) * (z + z ^ 2 / 2 + z ^ 3 / 3 + z ^ 4 / 2) := by
  intro R τ β A₁ q C z
  have hA₁_pos : 0 < A₁ := by simp only [A₁, β]; positivity
  let d0 : ℝ := 121 / 2500 - 101 / 125 * e + 97 / 25 * e ^ 2
  let d1 : ℝ := -(1521 / 5000) + 807 / 250 * e - 123 / 50 * e ^ 2 +
    8 / 25 * e ^ 3 - 16 / 25 * e ^ 4
  let d2 : ℝ := 6279 / 10000 - 21821 / 10000 * e - 39321 / 20000 * e ^ 2 -
    7 / 8 * e ^ 3 + 103 / 200 * e ^ 4
  let d3 : ℝ := -(R ^ 2 * A₁ ^ 2 / 24)
  let d4 : ℝ := -(R ^ 2 * A₁ ^ 3 / 32)
  have hrew : C - (R ^ 2 / A₁) * (z + z ^ 2 / 2 + z ^ 3 / 3 + z ^ 4 / 2) =
      d0 + d1 * p + d2 * p ^ 2 + d3 * p ^ 3 + d4 * p ^ 4 := by
    simp only [C, q, z, d0, d1, d2, d3, d4, R, τ, A₁, β]
    field_simp [hA₁_pos.ne']
    ring
  rw [hrew]
  by_cases he_hi : 11 / 100 ≤ e
  · exact regime3_case_hi he_hi he1 hp0 hp_ub
  · push Not at he_hi
    by_cases hp_lo : p ≤ 11 / 50
    · exact regime3_case_3A he0 he_hi.le hp0 hp_lo
    · push Not at hp_lo
      exact regime3_case_3B he0 he_hi.le hp_lo.le hp_ub

end Papers.arxiv_2505_16720
