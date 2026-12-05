/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shima Shabani, Michael Breuß,
   "Semi-Monotone Goldstein Line Search Strategy with Application in Sparse Recovery",
   arXiv:2503.13099, https://arxiv.org/abs/2503.13099. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13099.Defs
public import PaperLib.Optimization.FirstOrder.ProximalGradient

import Mathlib.Analysis.PSeries

/-!
# Global Convergence of the Semi-Monotone Goldstein Line Search Strategy

Formalization of Sections 3–4 (Subsections 4.1–4.2) of Shabani and Breuß (`arXiv:2503.13099`),
establishing reference objective bounds, sufficient descent from Goldstein step-size brackets,
the quadratic smoothness descent bound, the convex step increment inequality, the bounded-gain
theorem (Theorem 1), and the global convergence theorems (Theorem 3).

## Main declarations

* `Papers.arxiv_2503_13099.self_le_refObj_windowMax`,
  `Papers.arxiv_2503_13099.refObj_windowMax_le_windowMax`: sandwich bounds
  `F_k ≤ R_k ≤ F_{l(k)}` for the convex-combination nonmonotone reference objective.
* `Papers.arxiv_2503_13099.isSemiMonotoneSufficientDescent_of_quot_bounds`,
  `Papers.arxiv_2503_13099.isSemiMonotoneSufficientDescent_of_monotoneBracket`: sufficient
  descent `ν(α) |1 - λ(α)| ≥ θ₁ (1 - θ₂)` from Goldstein quotient bounds and from the monotone
  Goldstein bracket.
* `Papers.arxiv_2503_13099.smooth_descent_le`,
  `Papers.arxiv_2503_13099.convex_step_sub_le`: `L`-smooth quadratic upper bound and convex
  step increment inequality on `α ∈ [0, 1]`.
* `Papers.arxiv_2503_13099.abs_sub_refObj_sub_mul_le`,
  `Papers.arxiv_2503_13099.bounded_gain_of_semiMonotoneGoldstein`,
  `Papers.arxiv_2503_13099.bounded_gain_self`: Theorem 1 establishing the Warth–Werner gain
  bound `(F_k - F(x_k + α'_k d_k)) (‖d_k‖^2 / Δ_k^2) ≥ 2 θ / L`.
* `Papers.arxiv_2503_13099.tendsto_norm_dir_zero_or_tendsto_obj_atBot`,
  `Papers.arxiv_2503_13099.warthWerner_liminf_norm_dir_or_tendsto_obj_atBot`,
  `Papers.arxiv_2503_13099.tendsto_norm_dir_zero_or_tendsto_obj_atBot_of_warthWerner`,
  `Papers.arxiv_2503_13099.global_convergence_semiMonotoneGoldstein`: Theorem 3 establishing
  `‖d_k‖ → 0` or `F_k → -∞` under bounded direction-to-descent ratios or the Warth–Werner
  growth bound.

## Source correspondence

Read against `SSVM2025-Submitted.tex` (`arXiv:2503.13099`):

* `\label{e:nm1}` (lines 313–317): `self_le_refObj_windowMax`, `refObj_windowMax_le_windowMax`.
* `\label{e:golsnm}`, `\label{e:sufdescom}` (lines 322–335):
  `isSemiMonotoneSufficientDescent_of_quot_bounds`,
  `isSemiMonotoneSufficientDescent_of_monotoneBracket`.
* `\label{e:lip1}` (lines 351–353): `smooth_descent_le`.
* Theorem 1, `\label{e:eq1}`
  (lines 361–413): `convex_step_sub_le`, `abs_sub_refObj_sub_mul_le`,
  `bounded_gain_of_semiMonotoneGoldstein`, `bounded_gain_self`.
* Theorem 3, `\label{e:sup}`
  (lines 435–451): `tendsto_norm_dir_zero_or_tendsto_obj_atBot`,
  `warthWerner_liminf_norm_dir_or_tendsto_obj_atBot`,
  `tendsto_norm_dir_zero_or_tendsto_obj_atBot_of_warthWerner`,
  `global_convergence_semiMonotoneGoldstein`.

## Formalization Notes

* Section 3 (`\label{e:golsnm}` vs. `\label{e:sufdescom}`, lines 322–335): when `R_k > F_k`, the
  semi-monotone bracket `F_k + θ₂ α_k Δ_k ≤ F_{k+1} ≤ R_k + θ₁ α_k Δ_k` allows `F_{k+1} = F_k`
  (giving `ν(α_k) = 0`) and `F_{k+1} = R_k + α_k Δ_k` (giving `λ(α_k) = 1`), so `\label{e:golsnm}`
  alone does not imply `ν(α_k) |1 - λ(α_k)| ≥ θ > 0`. In the monotone regime `R_k = F_k`,
  `\label{e:golsnm}` implies `\label{e:sufdescom}` with `θ = θ₁ (1 - θ₂)`.
* Section 4, Theorem 1 (`\label{thm:1}`, lines 361–391): the convexity step in
  `\label{e:mainineq0}` uses `c(x_k + α_k d_k) - c(x_k) ≤ α_k (c(x_k + d_k) - c(x_k))`, which
  requires `α_k ∈ (0, 1]` (implicit in backtracking line search; for `α_k > 1`, convexity gives
  the reverse inequality).
* Section 4, Theorem 3 (`\label{thm:3}`, lines 435–451): under the Warth–Werner growth bound
  `\label{e:th32}` alone (without `\label{e:sup}`), `‖d_k‖` can oscillate between `2^{-m}` and
  `1` with `‖d_k‖^2 / |Δ_k|^2 ≈ 4^m` while `F_k` remains bounded below. Thus `\label{e:th32}`
  implies `liminf_{k → ∞} ‖d_k‖ = 0 ∨ lim_{k → ∞} F_k = -∞` (and full convergence
  `lim_{k → ∞} ‖d_k‖ = 0` when nonzero directions have a positive lower bound), whereas the
  stronger bound `\label{e:sup}` used in lines 448–451 implies `lim_{k → ∞} ‖d_k‖ = 0 ∨
  lim_{k → ∞} F_k = -∞`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2503_13099

section SemiMonotoneStrategy

/-- For `0 ≤ η`, the current objective value `F k` is bounded above by the nonmonotone
reference value `refObj η (windowMaxObj F m k) (F k)`. -/
theorem self_le_refObj_windowMax (F : ℕ → ℝ) {η : ℝ} (hη : 0 ≤ η) (m k : ℕ) :
    F k ≤ refObj η (windowMaxObj F m k) (F k) :=
  self_le_refObj hη (self_le_windowMaxObj F m k)

/-- For `η ≤ 1`, the nonmonotone reference value `refObj η (windowMaxObj F m k) (F k)` is
bounded above by the window maximum `windowMaxObj F m k`. -/
theorem refObj_windowMax_le_windowMax (F : ℕ → ℝ) {η : ℝ} (hη : η ≤ 1) (m k : ℕ) :
    refObj η (windowMaxObj F m k) (F k) ≤ windowMaxObj F m k :=
  refObj_le_max hη (self_le_windowMaxObj F m k)

/-- If the nonsmooth Goldstein quotient satisfies `θ₁ ≤ goldsteinQuot F x d Δ α` and the
relaxed quotient satisfies `relaxedGoldsteinQuot F R x d Δ α ≤ θ₂` with `0 < θ₁` and `θ₂ < 1`,
then `IsSemiMonotoneSufficientDescent F R x d (θ₁ * (1 - θ₂)) α` holds. -/
theorem isSemiMonotoneSufficientDescent_of_quot_bounds
    {H : Type*} [AddCommGroup H] [Module ℝ H] {F : H → ℝ} {R : ℝ} {x d : H}
    {Δ θ₁ θ₂ α : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : θ₂ < 1)
    (hν : θ₁ ≤ goldsteinQuot F x d Δ α)
    (hlam : relaxedGoldsteinQuot F R x d Δ α ≤ θ₂) :
    IsSemiMonotoneSufficientDescent F R x d Δ (θ₁ * (1 - θ₂)) α := by
  rw [isSemiMonotoneSufficientDescent_iff]
  have h1 : 0 ≤ 1 - θ₂ := sub_nonneg.2 hθ₂.le
  have h2 : 1 - θ₂ ≤ |1 - relaxedGoldsteinQuot F R x d Δ α| :=
    (sub_le_sub_left hlam 1).trans (le_abs_self _)
  exact mul_le_mul hν h2 h1 (hθ₁.le.trans hν)

/-- In the monotone regime `R = F x`, the semi-monotone Goldstein bracket
`semiMonotoneGoldsteinBracket F (F x) x d Δ θ₁ θ₂ α` with `0 < θ₁`, `θ₂ < 1`, `0 < α`, and
`Δ < 0` implies `IsSemiMonotoneSufficientDescent F (F x) x d Δ (θ₁ * (1 - θ₂)) α`. -/
theorem isSemiMonotoneSufficientDescent_of_monotoneBracket
    {H : Type*} [AddCommGroup H] [Module ℝ H] {F : H → ℝ} {x d : H}
    {Δ θ₁ θ₂ α : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : θ₂ < 1) (hα : 0 < α) (hΔ : Δ < 0)
    (hbr : semiMonotoneGoldsteinBracket F (F x) x d Δ θ₁ θ₂ α) :
    IsSemiMonotoneSufficientDescent F (F x) x d Δ (θ₁ * (1 - θ₂)) α := by
  obtain ⟨hlo, hhi⟩ := semiMonotoneGoldsteinBracket_iff.1 hbr
  have hαΔ : α * Δ < 0 := mul_neg_of_pos_of_neg hα hΔ
  have hν : θ₁ ≤ goldsteinQuot F x d Δ α := by
    rw [goldsteinQuot_def, le_div_iff_of_neg hαΔ]
    linarith [show θ₁ * (α * Δ) = θ₁ * α * Δ by ring]
  have hlam : relaxedGoldsteinQuot F (F x) x d Δ α ≤ θ₂ := by
    rw [relaxedGoldsteinQuot_def, div_le_iff_of_neg hαΔ]
    linarith [show θ₂ * (α * Δ) = θ₂ * α * Δ by ring]
  exact isSemiMonotoneSufficientDescent_of_quot_bounds hθ₁ hθ₂ hν hlam

end SemiMonotoneStrategy

section DescentAndConvexStep

/-- Quadratic upper bound: if `f : H → ℝ` has Fréchet derivative
`innerSL ℝ (g x)` everywhere and `g` is `L`-Lipschitz, then
`f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2`. -/
theorem smooth_descent_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} {g : H → H} {L : ℝ}
    (hf : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hg : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (x y : H) :
    f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 :=
  TauCeti.apply_le_add_inner_add_div_norm_sq hf hg x y

/-- Convex step increment inequality: for a convex function `c : H → ℝ` on `Set.univ` and
`α ∈ Set.Icc (0 : ℝ) 1`, `c (x + α • d) - c x ≤ α * (c (x + d) - c x)`. -/
theorem convex_step_sub_le {H : Type*} [AddCommGroup H] [Module ℝ H] {c : H → ℝ}
    (hc : ConvexOn ℝ univ c) (x d : H) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    c (x + α • d) - c x ≤ α * (c (x + d) - c x) := by
  have hcomb : (1 - α) • x + α • (x + d) = x + α • d := by
    rw [sub_smul, one_smul, smul_add]
    abel
  have hconv := hc.2 (mem_univ x) (mem_univ (x + d)) (sub_nonneg.2 hα1) hα0 (sub_add_cancel 1 α)
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
  linarith

end DescentAndConvexStep

section BoundedGain

/-- Deviation bound: under `L`-Lipschitz gradient of `f`, convexity of
`c`, `0 ≤ μ`, `0 ≤ α ≤ 1`, `compositeObj f c μ x ≤ R`, and the lower curvature bound
`IsSemiMonotoneCurvatureBound`, we have
`|compositeObj f c μ (x + α • d) - R -`
`α * descentMeasure g c μ x d| ≤ (α ^ 2 / 2) * L * ‖d‖ ^ 2`. -/
theorem abs_sub_refObj_sub_mul_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f c : H → ℝ} {g : H → H} {L μ R α : ℝ} {x d : H}
    (hf_deriv : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg_lip : ∀ u v : H, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hc : ConvexOn ℝ univ c) (hμ : 0 ≤ μ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hR : compositeObj f c μ x ≤ R)
    (hcurv : IsSemiMonotoneCurvatureBound (compositeObj f c μ) R x d
      (descentMeasure g c μ x d) L α) :
    |compositeObj f c μ (x + α • d) - R - α * descentMeasure g c μ x d| ≤
      α ^ 2 / 2 * L * ‖d‖ ^ 2 := by
  rw [isSemiMonotoneCurvatureBound_iff] at hcurv
  have hlo :
      -(α ^ 2 / 2 * L * ‖d‖ ^ 2) ≤
        compositeObj f c μ (x + α • d) - R - α * descentMeasure g c μ x d := by
    linarith [show -(α ^ 2) / 2 * L * ‖d‖ ^ 2 = -(α ^ 2 / 2 * L * ‖d‖ ^ 2) by ring]
  have hf_step := smooth_descent_le hf_deriv hg_lip x (x + α • d)
  rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg hα0, mul_pow] at hf_step
  have hc_step := mul_le_mul_of_nonneg_left (convex_step_sub_le hc x d hα0 hα1) hμ
  have hcomp := compositeObj_sub f c μ x (x + α • d)
  have hhi :
      compositeObj f c μ (x + α • d) - R - α * descentMeasure g c μ x d ≤
        α ^ 2 / 2 * L * ‖d‖ ^ 2 := by
    rw [descentMeasure_def]
    linarith [show L / 2 * (α ^ 2 * ‖d‖ ^ 2) = α ^ 2 / 2 * L * ‖d‖ ^ 2 by ring,
      show α * (⟪g x, d⟫ + μ * (c (x + d) - c x)) =
        α * ⟪g x, d⟫ + α * (μ * (c (x + d) - c x)) by ring]
  exact abs_le.2 ⟨hlo, hhi⟩

/-- Bounded gain theorem (`Theorem 1`): if `α ∈ (0, 1]`
satisfies the semi-monotone sufficient descent condition and the lower
curvature bound relative to `R ≥ F(x)` along a descent direction `d` with
`Δ < 0`, then any step size `α'` with `F(x + α' • d) ≤ F(x + α • d)` satisfies
`(F(x) - F(x + α' • d)) * (‖d‖ ^ 2 / Δ ^ 2) ≥ 2 * θ / L`. -/
theorem bounded_gain_of_semiMonotoneGoldstein {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f c : H → ℝ} {g : H → H} {L μ θ R α α' : ℝ} {x d : H}
    (hL : 0 < L)
    (hf_deriv : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg_lip : ∀ u v : H, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hc : ConvexOn ℝ univ c) (hμ : 0 ≤ μ) (hθ : 0 < θ)
    (hΔ : descentMeasure g c μ x d < 0)
    (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hR : compositeObj f c μ x ≤ R)
    (hsuf : IsSemiMonotoneSufficientDescent (compositeObj f c μ) R x d
      (descentMeasure g c μ x d) θ α)
    (hcurv : IsSemiMonotoneCurvatureBound (compositeObj f c μ) R x d
      (descentMeasure g c μ x d) L α)
    (hα' : compositeObj f c μ (x + α' • d) ≤ compositeObj f c μ (x + α • d)) :
    2 * θ / L ≤ (compositeObj f c μ x - compositeObj f c μ (x + α' • d)) *
      (‖d‖ ^ 2 / (descentMeasure g c μ x d) ^ 2) := by
  set F := compositeObj f c μ
  set Δ := descentMeasure g c μ x d
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hΔ_ne : Δ ≠ 0 := hΔ.ne
  have hαΔ_neg : α * Δ < 0 := mul_neg_of_pos_of_neg hα_pos hΔ
  have hαΔ_ne : α * Δ ≠ 0 := hαΔ_neg.ne
  have hnegΔ_pos : 0 < -Δ := neg_pos.2 hΔ
  have hab := abs_sub_refObj_sub_mul_le hf_deriv hg_lip hc hμ hα_pos.le hα_le hR hcurv
  have hlam_eq :
      |1 - relaxedGoldsteinQuot F R x d Δ α| =
        |F (x + α • d) - R - α * Δ| / (α * (-Δ)) := by
    have h1 : 1 - relaxedGoldsteinQuot F R x d Δ α =
        -(F (x + α • d) - R - α * Δ) / (α * Δ) := by
      rw [relaxedGoldsteinQuot_def]
      field_simp
      ring
    rw [h1, abs_div, abs_neg, abs_of_neg hαΔ_neg]
    ring_nf
  have hlam_le :
      |1 - relaxedGoldsteinQuot F R x d Δ α| ≤ (α * L / 2) * (‖d‖ ^ 2 / (-Δ)) := by
    rw [hlam_eq]
    calc |F (x + α • d) - R - α * Δ| / (α * (-Δ))
        ≤ (α ^ 2 / 2 * L * ‖d‖ ^ 2) / (α * (-Δ)) :=
          div_le_div_of_nonneg_right hab (mul_pos hα_pos hnegΔ_pos).le
      _ = (α * L / 2) * (‖d‖ ^ 2 / (-Δ)) := by
          field_simp
  have hnu_eq : (F x - F (x + α • d)) / (-Δ) = α * goldsteinQuot F x d Δ α := by
    rw [goldsteinQuot_def]
    field_simp
    ring
  have hsuf' := isSemiMonotoneSufficientDescent_iff.1 hsuf
  have hnu_nonneg : 0 ≤ goldsteinQuot F x d Δ α := by
    by_contra hlt
    push Not at hlt
    have hnonpos : goldsteinQuot F x d Δ α * |1 - relaxedGoldsteinQuot F R x d Δ α| ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hlt.le (abs_nonneg _)
    linarith
  have hprod :
      α * (goldsteinQuot F x d Δ α * |1 - relaxedGoldsteinQuot F R x d Δ α|) ≤
        (α * L / 2) * ((F x - F (x + α • d)) * (‖d‖ ^ 2 / Δ ^ 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hlam_le (mul_nonneg hα_pos.le hnu_nonneg)
    calc α * (goldsteinQuot F x d Δ α * |1 - relaxedGoldsteinQuot F R x d Δ α|)
        = (α * goldsteinQuot F x d Δ α) * |1 - relaxedGoldsteinQuot F R x d Δ α| := by ring
      _ ≤ (α * goldsteinQuot F x d Δ α) * ((α * L / 2) * (‖d‖ ^ 2 / (-Δ))) := hmul
      _ = (F x - F (x + α • d)) / (-Δ) * ((α * L / 2) * (‖d‖ ^ 2 / (-Δ))) := by rw [← hnu_eq]
      _ = (α * L / 2) * ((F x - F (x + α • d)) * (‖d‖ ^ 2 / Δ ^ 2)) := by
          field_simp
  have hgain_α : 2 * θ / L ≤ (F x - F (x + α • d)) * (‖d‖ ^ 2 / Δ ^ 2) := by
    have h1 : α * θ ≤ α * (L / 2 * ((F x - F (x + α • d)) * (‖d‖ ^ 2 / Δ ^ 2))) := by
      calc α * θ ≤ α * (goldsteinQuot F x d Δ α * |1 - relaxedGoldsteinQuot F R x d Δ α|) :=
            mul_le_mul_of_nonneg_left hsuf' hα_pos.le
        _ ≤ (α * L / 2) * ((F x - F (x + α • d)) * (‖d‖ ^ 2 / Δ ^ 2)) := hprod
        _ = α * (L / 2 * ((F x - F (x + α • d)) * (‖d‖ ^ 2 / Δ ^ 2))) := by ring
    have h2 : θ ≤ L / 2 * ((F x - F (x + α • d)) * (‖d‖ ^ 2 / Δ ^ 2)) :=
      le_of_mul_le_mul_left h1 hα_pos
    rw [div_le_iff₀ hL]
    linarith
  exact hgain_α.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hα' _) (by positivity))

/-- Specialization of `bounded_gain_of_semiMonotoneGoldstein` to `α' = α`. -/
theorem bounded_gain_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f c : H → ℝ} {g : H → H} {L μ θ R α : ℝ} {x d : H}
    (hL : 0 < L)
    (hf_deriv : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg_lip : ∀ u v : H, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hc : ConvexOn ℝ univ c) (hμ : 0 ≤ μ) (hθ : 0 < θ)
    (hΔ : descentMeasure g c μ x d < 0)
    (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hR : compositeObj f c μ x ≤ R)
    (hsuf : IsSemiMonotoneSufficientDescent (compositeObj f c μ) R x d
      (descentMeasure g c μ x d) θ α)
    (hcurv : IsSemiMonotoneCurvatureBound (compositeObj f c μ) R x d
      (descentMeasure g c μ x d) L α) :
    2 * θ / L ≤ (compositeObj f c μ x - compositeObj f c μ (x + α • d)) *
      (‖d‖ ^ 2 / (descentMeasure g c μ x d) ^ 2) :=
  bounded_gain_of_semiMonotoneGoldstein hL hf_deriv hg_lip hc hμ hθ hΔ hα_pos hα_le hR hsuf
    hcurv le_rfl

end BoundedGain

section GlobalConvergence

private lemma gain_seq_dir_pos {F_seq d_norm Δ : ℕ → ℝ} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hd : ∀ k : ℕ, 0 ≤ d_norm k)
    (hgain : ∀ k : ℕ, c₀ ≤ (F_seq k - F_seq (k + 1)) * (d_norm k ^ 2 / (Δ k) ^ 2)) (k : ℕ) :
    0 < d_norm k := by
  refine lt_of_le_of_ne (hd k) fun h0 ↦ ?_
  have hk := hgain k
  rw [← h0] at hk
  simp at hk
  linarith

private lemma gain_seq_antitone {F_seq d_norm Δ : ℕ → ℝ} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hd : ∀ k : ℕ, 0 ≤ d_norm k) (hΔ : ∀ k : ℕ, Δ k ≠ 0)
    (hgain : ∀ k : ℕ, c₀ ≤ (F_seq k - F_seq (k + 1)) * (d_norm k ^ 2 / (Δ k) ^ 2)) :
    Antitone F_seq := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hd_pos : 0 < d_norm k := gain_seq_dir_pos hc₀ hd hgain k
  have hratio_pos : 0 < d_norm k ^ 2 / (Δ k) ^ 2 :=
    div_pos (sq_pos_of_pos hd_pos) (sq_pos_of_ne_zero (hΔ k))
  have hsub_pos : 0 < F_seq k - F_seq (k + 1) := by
    by_contra hle
    push Not at hle
    have hnonpos : (F_seq k - F_seq (k + 1)) * (d_norm k ^ 2 / (Δ k) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hratio_pos.le
    linarith [hgain k]
  linarith

private lemma gain_seq_sub_tendsto_zero {F_seq d_norm Δ : ℕ → ℝ} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hd : ∀ k : ℕ, 0 ≤ d_norm k) (hΔ : ∀ k : ℕ, Δ k ≠ 0)
    (hgain : ∀ k : ℕ, c₀ ≤ (F_seq k - F_seq (k + 1)) * (d_norm k ^ 2 / (Δ k) ^ 2))
    (hbdd : BddBelow (Set.range F_seq)) :
    Filter.Tendsto (fun k : ℕ ↦ F_seq k - F_seq (k + 1)) Filter.atTop (nhds 0) := by
  have hlim := tendsto_atTop_ciInf (gain_seq_antitone hc₀ hd hΔ hgain) hbdd
  have hlim_succ : Filter.Tendsto (fun k : ℕ ↦ F_seq (k + 1)) Filter.atTop (nhds (⨅ i, F_seq i)) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  simpa using hlim.sub hlim_succ

private lemma gain_seq_div_le_sub {F_seq d_norm Δ : ℕ → ℝ} {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hd : ∀ k : ℕ, 0 ≤ d_norm k) (hΔ : ∀ k : ℕ, Δ k ≠ 0)
    (hgain : ∀ k : ℕ, c₀ ≤ (F_seq k - F_seq (k + 1)) * (d_norm k ^ 2 / (Δ k) ^ 2)) (k : ℕ) :
    (Δ k) ^ 2 / d_norm k ^ 2 ≤ (F_seq k - F_seq (k + 1)) / c₀ := by
  have hd_ne : d_norm k ≠ 0 := (gain_seq_dir_pos hc₀ hd hgain k).ne'
  have hΔ_ne : Δ k ≠ 0 := hΔ k
  have hratio_pos : 0 < d_norm k ^ 2 / (Δ k) ^ 2 := by positivity
  rw [le_div_iff₀ hc₀]
  have hdiv : c₀ / (d_norm k ^ 2 / (Δ k) ^ 2) ≤ F_seq k - F_seq (k + 1) := by
    rw [div_le_iff₀ hratio_pos]
    exact hgain k
  have heq : (Δ k) ^ 2 / d_norm k ^ 2 * c₀ = c₀ / (d_norm k ^ 2 / (Δ k) ^ 2) := by
    field_simp
  rwa [heq]

private lemma not_bddBelow_of_inv_linear_bound {F_seq u : ℕ → ℝ} {c₀ u₀ C : ℝ} {N : ℕ}
    (hc₀ : 0 < c₀) (hu₀ : 0 < u₀)
    (hu_pos : ∀ j : ℕ, 0 < u (N + j))
    (hu_le : ∀ j : ℕ, u (N + j) ≤ u₀ + (j : ℝ) * C)
    (hstep : ∀ k : ℕ, c₀ / u k ≤ F_seq k - F_seq (k + 1)) :
    ¬ BddBelow (Set.range F_seq) := by
  rintro ⟨b, hb⟩
  have hbN : ∀ m : ℕ, b ≤ F_seq (N + m) := fun m ↦ hb ⟨N + m, rfl⟩
  set M := max u₀ C
  have hM : 0 < M := lt_of_lt_of_le hu₀ (le_max_left _ _)
  have hsum_le : ∀ m : ℕ,
      (c₀ / M) * ∑ j ∈ Finset.range m, (1 / ((j : ℝ) + 1)) ≤ F_seq N - F_seq (N + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hterm : (c₀ / M) * (1 / ((m : ℝ) + 1)) ≤ F_seq (N + m) - F_seq (N + (m + 1)) := by
        have hlin : u (N + m) ≤ M * ((m : ℝ) + 1) := by
          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          calc u (N + m) ≤ u₀ + (m : ℝ) * C := hu_le m
            _ ≤ M + (m : ℝ) * M :=
                add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left (le_max_right _ _) hm0)
            _ = M * ((m : ℝ) + 1) := by ring
        calc (c₀ / M) * (1 / ((m : ℝ) + 1))
            = c₀ / (M * ((m : ℝ) + 1)) := by
              rw [mul_one_div, div_div]
          _ ≤ c₀ / u (N + m) :=
              div_le_div_of_nonneg_left hc₀.le (hu_pos m) hlin
          _ ≤ F_seq (N + m) - F_seq (N + m + 1) := hstep (N + m)
          _ = F_seq (N + m) - F_seq (N + (m + 1)) := by ring_nf
      linarith
  have hlim := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (div_pos hc₀ hM)
  obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.1 hlim (F_seq N - b + 1)).exists
  linarith [hsum_le m, hbN m]

/-- Global convergence dichotomy: if each iteration achieves
bounded Warth–Werner gain `c₀ ≤ (F_seq k - F_seq (k + 1)) * (d_norm k ^ 2 / (Δ k) ^ 2)` with
`c₀ > 0`, and `d_norm k ^ 4 / |Δ k| ^ 2 ≤ M`, then either `d_norm k → 0` or `F_seq k → -∞`. -/
theorem tendsto_norm_dir_zero_or_tendsto_obj_atBot {F_seq d_norm Δ : ℕ → ℝ} {c₀ M : ℝ}
    (hc₀ : 0 < c₀) (hM : 0 < M)
    (hd : ∀ k : ℕ, 0 ≤ d_norm k) (hΔ : ∀ k : ℕ, Δ k ≠ 0)
    (hgain : ∀ k : ℕ, c₀ ≤ (F_seq k - F_seq (k + 1)) * (d_norm k ^ 2 / (Δ k) ^ 2))
    (hsup : ∀ k : ℕ, d_norm k ^ 4 / |Δ k| ^ 2 ≤ M) :
    Filter.Tendsto d_norm Filter.atTop (nhds 0) ∨
      Filter.Tendsto F_seq Filter.atTop Filter.atBot := by
  by_cases hbdd : BddBelow (Set.range F_seq)
  · left
    have hsub0 := gain_seq_sub_tendsto_zero hc₀ hd hΔ hgain hbdd
    have hsq_bound : ∀ k : ℕ, d_norm k ^ 2 ≤ (M / c₀) * (F_seq k - F_seq (k + 1)) := by
      intro k
      have hd_ne : d_norm k ≠ 0 := (gain_seq_dir_pos hc₀ hd hgain k).ne'
      have hΔ_ne : Δ k ≠ 0 := hΔ k
      have hsupk : d_norm k ^ 4 / (Δ k) ^ 2 ≤ M := by
        simpa only [sq_abs] using hsup k
      have hdivk := gain_seq_div_le_sub hc₀ hd hΔ hgain k
      have hfac : d_norm k ^ 2 = (d_norm k ^ 4 / (Δ k) ^ 2) * ((Δ k) ^ 2 / d_norm k ^ 2) := by
        field_simp
      rw [hfac]
      calc (d_norm k ^ 4 / (Δ k) ^ 2) * ((Δ k) ^ 2 / d_norm k ^ 2)
          ≤ M * ((F_seq k - F_seq (k + 1)) / c₀) :=
            mul_le_mul hsupk hdivk (by positivity) hM.le
        _ = (M / c₀) * (F_seq k - F_seq (k + 1)) := by ring
    have hsq_tendsto : Filter.Tendsto (fun k : ℕ ↦ d_norm k ^ 2) Filter.atTop (nhds 0) :=
      squeeze_zero (fun k ↦ sq_nonneg _) hsq_bound
        (by simpa using hsub0.const_mul (M / c₀))
    have hsqrt :
        Filter.Tendsto (fun k : ℕ ↦ Real.sqrt (d_norm k ^ 2)) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    simpa only [Real.sqrt_sq (hd _)] using hsqrt
  · right
    refine Filter.tendsto_atTop_atBot_of_antitone (gain_seq_antitone hc₀ hd hΔ hgain) fun b ↦ ?_
    obtain ⟨_, ⟨k, rfl⟩, hkb⟩ := not_bddBelow_iff.1 hbdd b
    exact ⟨k, hkb.le⟩

/-- Warth–Werner liminf dichotomy: under bounded
Warth–Werner gain `c₀ > 0` and the growth bound
`d_norm (k + 1) ^ 2 * (d_norm (k + 1) ^ 2 / |Δ (k + 1)| ^ 2 - d_norm k ^ 2 / |Δ k| ^ 2) ≤ B`,
either `liminf_{k → ∞} d_norm k = 0` (`∀ ε > 0, ∃ᶠ k in Filter.atTop, d_norm k < ε`) or
`F_seq k → -∞`. -/
theorem warthWerner_liminf_norm_dir_or_tendsto_obj_atBot {F_seq d_norm Δ : ℕ → ℝ} {c₀ B : ℝ}
    (hc₀ : 0 < c₀) (hd : ∀ k : ℕ, 0 ≤ d_norm k) (hΔ : ∀ k : ℕ, Δ k ≠ 0)
    (hgain : ∀ k : ℕ, c₀ ≤ (F_seq k - F_seq (k + 1)) * (d_norm k ^ 2 / (Δ k) ^ 2))
    (hww : ∀ k : ℕ, d_norm (k + 1) ^ 2 *
      (d_norm (k + 1) ^ 2 / |Δ (k + 1)| ^ 2 - d_norm k ^ 2 / |Δ k| ^ 2) ≤ B) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ k in Filter.atTop, d_norm k < ε) ∨
      Filter.Tendsto F_seq Filter.atTop Filter.atBot := by
  by_cases hbdd : BddBelow (Set.range F_seq)
  · left
    by_contra hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    rw [Filter.eventually_atTop] at hfreq
    obtain ⟨N, hN⟩ := hfreq
    let u : ℕ → ℝ := fun k ↦ d_norm k ^ 2 / (Δ k) ^ 2
    have hu_pos : ∀ k : ℕ, 0 < u k := fun k ↦
      div_pos (sq_pos_of_pos (gain_seq_dir_pos hc₀ hd hgain k)) (sq_pos_of_ne_zero (hΔ k))
    have hstep : ∀ k : ℕ, c₀ / u k ≤ F_seq k - F_seq (k + 1) := by
      intro k
      rw [div_le_iff₀ (hu_pos k)]
      simpa only [u] using hgain k
    let C : ℝ := max B 0 / ε ^ 2
    have hu_diff : ∀ k : ℕ, N ≤ k → u (k + 1) - u k ≤ C := by
      intro k hk
      have hdk1 : ε ≤ d_norm (k + 1) := hN (k + 1) (Nat.le_succ_of_le hk)
      have hd_sq : ε ^ 2 ≤ d_norm (k + 1) ^ 2 := by nlinarith
      have hwwk : d_norm (k + 1) ^ 2 * (u (k + 1) - u k) ≤ max B 0 := by
        have h1 : d_norm (k + 1) ^ 2 * (u (k + 1) - u k) ≤ B := by
          simpa only [u, sq_abs] using hww k
        exact h1.trans (le_max_left _ _)
      dsimp only [C]
      rw [le_div_iff₀' (sq_pos_of_pos hε)]
      by_cases hdiff : 0 ≤ u (k + 1) - u k
      · exact (mul_le_mul_of_nonneg_right hd_sq hdiff).trans hwwk
      · push Not at hdiff
        exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hdiff.le).trans (le_max_right _ _)
    have hu_le : ∀ j : ℕ, u (N + j) ≤ u N + (j : ℝ) * C := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 := hu_diff (N + j) (Nat.le_add_right N j)
        have h2 : N + (j + 1) = N + j + 1 := Nat.add_assoc N j 1
        rw [h2, Nat.cast_add, Nat.cast_one]
        linarith
    exact not_bddBelow_of_inv_linear_bound hc₀ (hu_pos N)
      (fun j ↦ hu_pos (N + j)) hu_le hstep hbdd
  · right
    refine Filter.tendsto_atTop_atBot_of_antitone (gain_seq_antitone hc₀ hd hΔ hgain) fun b ↦ ?_
    obtain ⟨_, ⟨k, rfl⟩, hkb⟩ := not_bddBelow_iff.1 hbdd b
    exact ⟨k, hkb.le⟩

/-- Warth–Werner global convergence: when nonzero
directions satisfy a uniform floor `∀ k, d_norm k ≠ 0 → rMin ≤ d_norm k` (`rMin > 0`), the
Warth–Werner condition implies `d_norm k → 0` or `F_seq k → -∞`. -/
theorem tendsto_norm_dir_zero_or_tendsto_obj_atBot_of_warthWerner
    {F_seq d_norm Δ : ℕ → ℝ} {c₀ B rMin : ℝ}
    (hc₀ : 0 < c₀) (hrMin : 0 < rMin)
    (hd : ∀ k : ℕ, 0 ≤ d_norm k) (hΔ : ∀ k : ℕ, Δ k ≠ 0)
    (hgain : ∀ k : ℕ, c₀ ≤ (F_seq k - F_seq (k + 1)) * (d_norm k ^ 2 / (Δ k) ^ 2))
    (hww : ∀ k : ℕ, d_norm (k + 1) ^ 2 *
      (d_norm (k + 1) ^ 2 / |Δ (k + 1)| ^ 2 - d_norm k ^ 2 / |Δ k| ^ 2) ≤ B)
    (hfloor : ∀ k : ℕ, d_norm k ≠ 0 → rMin ≤ d_norm k) :
    Filter.Tendsto d_norm Filter.atTop (nhds 0) ∨
      Filter.Tendsto F_seq Filter.atTop Filter.atBot := by
  rcases warthWerner_liminf_norm_dir_or_tendsto_obj_atBot hc₀ hd hΔ hgain hww with hliminf | hbot
  · exfalso
    obtain ⟨k, hk⟩ := (hliminf rMin hrMin).exists
    have hfl := hfloor k (gain_seq_dir_pos hc₀ hd hgain k).ne'
    linarith
  · exact Or.inr hbot

/-- Combined algorithmic global convergence theorem (`Theorem 1` + `Theorem 3`): for an iterate
sequence `x (k + 1) = x k + α k • d k` satisfying the semi-monotone sufficient descent condition,
the lower curvature bound, and bounded direction-to-descent ratios `‖d k‖ ^ 4 / |Δ k| ^ 2 ≤ M`,
either `‖d k‖ → 0` or `F(x k) → -∞`. -/
theorem global_convergence_semiMonotoneGoldstein {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f c : H → ℝ} {g : H → H} {L μ θ M : ℝ}
    (hL : 0 < L)
    (hf_deriv : ∀ z : H, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg_lip : ∀ u v : H, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hc : ConvexOn ℝ univ c) (hμ : 0 ≤ μ) (hθ : 0 < θ) (hM : 0 < M)
    {x d : ℕ → H} {R α : ℕ → ℝ}
    (hstep : ∀ k : ℕ, x (k + 1) = x k + α k • d k)
    (hΔ : ∀ k : ℕ, descentMeasure g c μ (x k) (d k) < 0)
    (hα_pos : ∀ k : ℕ, 0 < α k) (hα_le : ∀ k : ℕ, α k ≤ 1)
    (hR : ∀ k : ℕ, compositeObj f c μ (x k) ≤ R k)
    (hsuf : ∀ k : ℕ, IsSemiMonotoneSufficientDescent (compositeObj f c μ) (R k) (x k) (d k)
      (descentMeasure g c μ (x k) (d k)) θ (α k))
    (hcurv : ∀ k : ℕ, IsSemiMonotoneCurvatureBound (compositeObj f c μ) (R k) (x k) (d k)
      (descentMeasure g c μ (x k) (d k)) L (α k))
    (hsup : ∀ k : ℕ, ‖d k‖ ^ 4 / |descentMeasure g c μ (x k) (d k)| ^ 2 ≤ M) :
    Filter.Tendsto (fun k : ℕ ↦ ‖d k‖) Filter.atTop (nhds 0) ∨
      Filter.Tendsto (fun k : ℕ ↦ compositeObj f c μ (x k)) Filter.atTop Filter.atBot := by
  have hgain : ∀ k : ℕ, 2 * θ / L ≤
      (compositeObj f c μ (x k) - compositeObj f c μ (x (k + 1))) *
        (‖d k‖ ^ 2 / (descentMeasure g c μ (x k) (d k)) ^ 2) := by
    intro k
    rw [hstep k]
    exact bounded_gain_self hL hf_deriv hg_lip hc hμ hθ (hΔ k) (hα_pos k) (hα_le k) (hR k)
      (hsuf k) (hcurv k)
  exact tendsto_norm_dir_zero_or_tendsto_obj_atBot
    (div_pos (mul_pos two_pos hθ) hL) hM (fun k ↦ norm_nonneg (d k))
    (fun k ↦ (hΔ k).ne) hgain hsup

end GlobalConvergence

end Papers.arxiv_2503_13099
