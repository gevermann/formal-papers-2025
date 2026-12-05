module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Ceci, Luca Semerari, "Explicit
   Solution to a government debt reduction problem: a stochastic control approach",
   arXiv:2512.15296 (v1), https://arxiv.org/abs/2512.15296. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15296.SubcriticalRegularity
public import Papers.arxiv_2512_15296.ItoRepresentation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Subcritical Switch Monotonicity and Hamilton–Jacobi–Bellman Verification

This module proves strict monotonicity of the switching function `y ↦ y V'(y)` without assuming
convexity of the value function and verifies the Hamilton–Jacobi–Bellman equation in the
subcritical regime `0 < α < 1` (Section 3, Proposition 3.6, and Remark 3.7 of Ceci and Semerari,
`arXiv:2512.15296v1`, CC BY 4.0):

1. **Switch monotonicity without convexity (`subcritical_switch_at_threshold`,
   `subcritical_second_switch_pos`, `subcritical_switch_strictMonoOn`)**: proves
   `b V'(b) = k / (1 - α)` and strict monotonicity of `y ↦ y V'(y)` on `(0, ∞)` directly from
   the closed-form branches without assuming value-function convexity.
2. **HJB verification (`subcriticalValue_solves_hjb`,
   `subcriticalValue_solves_hjb_of_bounded`, `subcritical_zero_cost_solves_hjb`,
   `subcritical_zero_cost_solves_hjb_of_bounded`)**: verifies the HJB inequality and attainment
   for `subcriticalFeedback` when `k > 0`, as well as the `k = 0` specialization
   (`V(y) = C ζ₂ y^m`, optimal constant control `U₂`).

## Main declarations

* `Papers.arxiv_2512_15296.subcritical_switch_at_threshold`
* `Papers.arxiv_2512_15296.subcritical_second_switch_pos`
* `Papers.arxiv_2512_15296.subcritical_switch_deriv_pos_left`,
  `Papers.arxiv_2512_15296.subcritical_switch_deriv_pos_right`
* `Papers.arxiv_2512_15296.subcritical_switch_strictMonoOn`
* `Papers.arxiv_2512_15296.subcritical_switch_le_of_mem_Ioc`,
  `Papers.arxiv_2512_15296.subcritical_switch_gt_of_mem_Ioi`
* `Papers.arxiv_2512_15296.subcriticalValue_solves_hjb`,
  `Papers.arxiv_2512_15296.subcriticalValue_solves_hjb_of_bounded`
* `Papers.arxiv_2512_15296.subcritical_zero_cost_solves_hjb`,
  `Papers.arxiv_2512_15296.subcritical_zero_cost_solves_hjb_of_bounded`

## Source correspondence

* `main.tex` (`arXiv:2512.15296v1`):
  * Proposition 3.6 (`\label{propvfun}`, lines 639–1043).
  * Remark 3.7 (lines 1219–1221): `subcritical_zero_cost_solves_hjb`.

## Formalization notes

* Uses the repaired particular-solution coefficient `particularCoeff μ σ lam m` (`μ m` instead of
  the printed `μ (m - 1)` typo in Lemma 3.4 / Eq. `\eqref{gamma}`, `main.tex:710`), and proves
  switch monotonicity without Proposition 2.6(iv).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2512_15296

/-! ### 1. Switch monotonicity without convexity -/

private lemma subcritical_switch_at_threshold_of_quad {r g₀ σ U₁ U₂ α C k lam m : ℝ}
    (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα1 : α < 1)
    (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m) (hlam0 : 0 < lam)
    (hquad₁ : (1 / 2) * σ ^ 2 * m * (m - 1) + (r - g₀ + (1 - α) * U₁) * m - lam < 0) :
    let b := subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m
    b * deriv (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) b = k / (1 - α) := by
  intro b
  set μ₁ := r - g₀ + (1 - α) * U₁
  set μ₂ := r - g₀ - (1 - α) * U₂
  set f₁ := subcriticalLeftBranch r g₀ σ U₁ U₂ α C k lam m
  set f₂ := subcriticalRightBranch r g₀ σ U₁ U₂ α C k lam m
  obtain ⟨_, _, _, _, hden₁, hden₂⟩ :=
    subcritical_roots_of_quad hσ hU₁ hU₂ hα1 hm hlam0 hquad₁
  obtain ⟨hb_pos, _⟩ :=
    subcriticalThreshold_pos_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have hp := subcritical_smooth_pasting_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have hode₁ := generalHjbSol_solves_ode (μ := μ₁) (σ := σ) (Ubar := -k * U₁) (C := C)
    (lam := lam) (m := m) (A₁ := 0) (A₂ := subcriticalCoeff₁ r g₀ σ U₁ U₂ α C k lam m)
    hσ.ne' hlam0 hb_pos hden₁.ne
  have hode₂ := generalHjbSol_solves_ode (μ := μ₂) (σ := σ) (Ubar := k * U₂) (C := C)
    (lam := lam) (m := m) (A₁ := subcriticalCoeff₂ r g₀ σ U₁ U₂ α C k lam m) (A₂ := 0)
    hσ.ne' hlam0 hb_pos hden₂.ne
  rw [← subcriticalLeftBranch_def] at hode₁
  rw [← subcriticalRightBranch_def] at hode₂
  dsimp only at hode₁ hode₂
  rw [← hp.1, ← hp.2.1, ← hp.2.2] at hode₂
  have hdiff : (1 - α) * (U₁ + U₂) * (b * deriv f₁ b) = k * (U₁ + U₂) := by
    dsimp [μ₁, μ₂] at hode₁ hode₂; linarith
  rw [deriv_subcriticalValue_left_eq hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁ hb_pos le_rfl]
  have hU_ne : U₁ + U₂ ≠ 0 := by linarith
  have hα_ne : 1 - α ≠ 0 := by linarith
  calc b * deriv f₁ b = ((1 - α) * (U₁ + U₂) * (b * deriv f₁ b)) / ((1 - α) * (U₁ + U₂)) := by
          field_simp
    _ = (k * (U₁ + U₂)) / ((1 - α) * (U₁ + U₂)) := by rw [hdiff]
    _ = k / (1 - α) := by field_simp

/-- At the threshold `b`, the switching quantity equals `b V'(b) = k / (1 - α)`. -/
theorem subcritical_switch_at_threshold {r g₀ σ U₁ U₂ α C k lam m : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hgBar₁ : g₀ - α * U₂ < 0) (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam) :
    let b := subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m
    b * deriv (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) b = k / (1 - α) := by
  obtain ⟨hlam0, hquad₁⟩ := quad_of_standing hr hU₁ hU₂ hα0 hα1 hgBar₁ hm hlam
  exact subcritical_switch_at_threshold_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁

private lemma subcritical_second_switch_alg {σ lam m γ₂ bg₁ C k U₁ U₂ α μ₁ μ₂ : ℝ}
    (hlam : lam ≠ 0) (hγ₂ : γ₂ ≠ 0) (hbg₁ : bg₁ ≠ 0) (hC : C ≠ 0)
    (hU : U₁ + U₂ ≠ 0) (hm : m ≠ 0) (hγm : γ₂ - m ≠ 0)
    (hmbg : m - bg₁ ≠ 0) (hbgm : bg₁ - m ≠ 0) (hγbg : γ₂ - bg₁ ≠ 0)
    (hμ₁ : μ₁ = lam / γ₂ - (1 / 2) * σ ^ 2 * (γ₂ - 1))
    (hμ₂ : μ₂ = lam / bg₁ - (1 / 2) * σ ^ 2 * (bg₁ - 1))
    (h1α : 1 - α = (μ₁ - μ₂) / (U₁ + U₂))
    (hd₁ : (1 / 2) * σ ^ 2 * (m - 1) * m + μ₁ * m - lam ≠ 0)
    (hd₂ : (1 / 2) * σ ^ 2 * (m - 1) * m + μ₂ * m - lam ≠ 0)
    (hμ : μ₁ - μ₂ ≠ 0) :
    let ζ₁ := -(1 / ((1 / 2) * σ ^ 2 * (m - 1) * m + μ₁ * m - lam))
    let ζ₂ := -(1 / ((1 / 2) * σ ^ 2 * (m - 1) * m + μ₂ * m - lam))
    let bm := bg₁ * γ₂ * k * (U₁ + U₂) / (C * lam * (bg₁ - m) * (γ₂ - m) * (ζ₁ - ζ₂))
    let A₁b := -(k * (U₁ + U₂) * (-bg₁) * m) / (lam * (γ₂ - m) * (γ₂ - bg₁))
    let A₂b := -(k * (U₁ + U₂) * γ₂ * m) / (lam * (m - bg₁) * (γ₂ - bg₁))
    γ₂ ^ 2 * A₁b + m ^ 2 * C * ζ₁ * bm =
        (k / (1 - α)) * (-bg₁ * γ₂ * m * σ ^ 2 / (2 * lam)) ∧
      bg₁ ^ 2 * A₂b + m ^ 2 * C * ζ₂ * bm =
        (k / (1 - α)) * (-bg₁ * γ₂ * m * σ ^ 2 / (2 * lam)) := by
  intro ζ₁ ζ₂ bm A₁b A₂b
  set d₁ := (1 / 2) * σ ^ 2 * (m - 1) * m + μ₁ * m - lam
  set d₂ := (1 / 2) * σ ^ 2 * (m - 1) * m + μ₂ * m - lam
  have hd_diff : d₁ - d₂ = (μ₁ - μ₂) * m := by dsimp only [d₁, d₂]; ring
  have hζ_eq : ζ₁ - ζ₂ = (μ₁ - μ₂) * m / (d₁ * d₂) := by
    dsimp only [ζ₁, ζ₂]
    change -(1 / d₁) - -(1 / d₂) = (μ₁ - μ₂) * m / (d₁ * d₂)
    rw [← hd_diff]
    field_simp [hd₁, hd₂]
    ring
  rw [h1α]
  dsimp only [bm, A₁b, A₂b]
  change γ₂ ^ 2 * (-(k * (U₁ + U₂) * (-bg₁) * m) / (lam * (γ₂ - m) * (γ₂ - bg₁))) +
      m ^ 2 * C * -(1 / d₁) *
        (bg₁ * γ₂ * k * (U₁ + U₂) / (C * lam * (bg₁ - m) * (γ₂ - m) * (ζ₁ - ζ₂))) =
      k / ((μ₁ - μ₂) / (U₁ + U₂)) * (-bg₁ * γ₂ * m * σ ^ 2 / (2 * lam)) ∧
    bg₁ ^ 2 * (-(k * (U₁ + U₂) * γ₂ * m) / (lam * (m - bg₁) * (γ₂ - bg₁))) +
      m ^ 2 * C * -(1 / d₂) *
        (bg₁ * γ₂ * k * (U₁ + U₂) / (C * lam * (bg₁ - m) * (γ₂ - m) * (ζ₁ - ζ₂))) =
      k / ((μ₁ - μ₂) / (U₁ + U₂)) * (-bg₁ * γ₂ * m * σ ^ 2 / (2 * lam))
  rw [hζ_eq]
  constructor <;>
    · field_simp [hd₁, hd₂, hμ, hm]
      dsimp only [d₁, d₂]
      rw [hμ₁, hμ₂]
      field_simp
      ring

private lemma subcritical_second_switch_pos_of_quad {r g₀ σ U₁ U₂ α C k lam m : ℝ}
    (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα1 : α < 1)
    (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m) (hlam0 : 0 < lam)
    (hquad₁ : (1 / 2) * σ ^ 2 * m * (m - 1) + (r - g₀ + (1 - α) * U₁) * m - lam < 0) :
    let μ₁ := r - g₀ + (1 - α) * U₁
    let μ₂ := r - g₀ - (1 - α) * U₂
    let γ₂ := charRootPos μ₁ σ lam
    let bg₁ := charRootNeg μ₂ σ lam
    let ζ₁ := particularCoeff μ₁ σ lam m
    let ζ₂ := particularCoeff μ₂ σ lam m
    let b := subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m
    let A₁ := subcriticalCoeff₁ r g₀ σ U₁ U₂ α C k lam m
    let A₂ := subcriticalCoeff₂ r g₀ σ U₁ U₂ α C k lam m
    0 < (k / (1 - α)) * (-bg₁ * γ₂ * m * σ ^ 2 / (2 * lam)) ∧
      γ₂ ^ 2 * A₁ * b ^ γ₂ + m ^ 2 * C * ζ₁ * b ^ m =
        (k / (1 - α)) * (-bg₁ * γ₂ * m * σ ^ 2 / (2 * lam)) ∧
      bg₁ ^ 2 * A₂ * b ^ bg₁ + m ^ 2 * C * ζ₂ * b ^ m =
        (k / (1 - α)) * (-bg₁ * γ₂ * m * σ ^ 2 / (2 * lam)) := by
  intro μ₁ μ₂ γ₂ bg₁ ζ₁ ζ₂ b A₁ A₂
  obtain ⟨hbg₁, hγ₂, _, _, hden₁, hden₂⟩ :=
    subcritical_roots_of_quad hσ hU₁ hU₂ hα1 hm hlam0 hquad₁
  change bg₁ < 0 at hbg₁
  change m < γ₂ at hγ₂
  change (1 / 2) * σ ^ 2 * (m - 1) * m + μ₁ * m - lam < 0 at hden₁
  change (1 / 2) * σ ^ 2 * (m - 1) * m + μ₂ * m - lam < 0 at hden₂
  obtain ⟨_, hb_pow⟩ :=
    subcriticalThreshold_pos_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have h1 := subcriticalCoeff₁_mul_rpow_eq_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have h2 := subcriticalCoeff₂_mul_rpow_eq_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have hm0 : 0 < m := by linarith
  have hγ₂0 : γ₂ ≠ 0 := by linarith
  have hbg₁0 : bg₁ ≠ 0 := hbg₁.ne
  have hU0 : U₁ + U₂ ≠ 0 := by linarith
  have hα_ne : 1 - α ≠ 0 := by linarith
  have hq₁ := charRootPos_quad_eq (μ := μ₁) hσ.ne' hlam0.le
  have hq₂ := charRootNeg_quad_eq (μ := μ₂) hσ.ne' hlam0.le
  have hμ₁_eq : μ₁ = lam / γ₂ - (1 / 2) * σ ^ 2 * (γ₂ - 1) := by
    change (1 / 2) * σ ^ 2 * γ₂ * (γ₂ - 1) + μ₁ * γ₂ - lam = 0 at hq₁; field_simp; linarith
  have hμ₂_eq : μ₂ = lam / bg₁ - (1 / 2) * σ ^ 2 * (bg₁ - 1) := by
    change (1 / 2) * σ ^ 2 * bg₁ * (bg₁ - 1) + μ₂ * bg₁ - lam = 0 at hq₂; field_simp; linarith
  have hdiff : μ₁ - μ₂ = (1 - α) * (U₁ + U₂) := by dsimp [μ₁, μ₂]; ring
  have h1α : 1 - α = (μ₁ - μ₂) / (U₁ + U₂) := by field_simp; linarith
  have hμ_diff : μ₁ - μ₂ ≠ 0 := by rw [hdiff]; exact mul_ne_zero hα_ne hU0
  have halg := subcritical_second_switch_alg (C := C) (k := k) (α := α) hlam0.ne' hγ₂0 hbg₁0
    hC.ne' hU0 hm0.ne' (by linarith) (by linarith) (by linarith) (by linarith)
    hμ₁_eq hμ₂_eq h1α hden₁.ne hden₂.ne hμ_diff
  have hrhs_pos : 0 < (k / (1 - α)) * (-bg₁ * γ₂ * m * σ ^ 2 / (2 * lam)) := by
    have hnum : 0 < -bg₁ * γ₂ * m * σ ^ 2 :=
      mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) hm0) (sq_pos_of_ne_zero hσ.ne')
    exact mul_pos (div_pos hk (sub_pos.mpr hα1)) (div_pos hnum (by positivity))
  have h1' : A₁ * b ^ γ₂ = -(k * (U₁ + U₂) * (-bg₁) * m) / (lam * (γ₂ - m) * (γ₂ - bg₁)) := h1
  have h2' : A₂ * b ^ bg₁ = -(k * (U₁ + U₂) * γ₂ * m) / (lam * (m - bg₁) * (γ₂ - bg₁)) := h2
  have hb_pow' : b ^ m = bg₁ * γ₂ * k * (U₁ + U₂) /
      (C * lam * (bg₁ - m) * (γ₂ - m) * (ζ₁ - ζ₂)) := hb_pow
  refine ⟨hrhs_pos, ?_, ?_⟩
  · rw [show γ₂ ^ 2 * A₁ * b ^ γ₂ = γ₂ ^ 2 * (A₁ * b ^ γ₂) by ring, h1', hb_pow']
    dsimp only [ζ₁, ζ₂]
    simp_rw [particularCoeff_def]
    exact halg.1
  · rw [show bg₁ ^ 2 * A₂ * b ^ bg₁ = bg₁ ^ 2 * (A₂ * b ^ bg₁) by ring, h2', hb_pow']
    dsimp only [ζ₁, ζ₂]
    simp_rw [particularCoeff_def]
    exact halg.2

/-- Positivity and closed-form evaluation of `y (y V'(y))'` on both sides of `b`. -/
theorem subcritical_second_switch_pos {r g₀ σ U₁ U₂ α C k lam m : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hgBar₁ : g₀ - α * U₂ < 0) (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam) :
    let μ₁ := r - g₀ + (1 - α) * U₁
    let μ₂ := r - g₀ - (1 - α) * U₂
    let γ₂ := charRootPos μ₁ σ lam
    let bg₁ := charRootNeg μ₂ σ lam
    let ζ₁ := particularCoeff μ₁ σ lam m
    let ζ₂ := particularCoeff μ₂ σ lam m
    let b := subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m
    let A₁ := subcriticalCoeff₁ r g₀ σ U₁ U₂ α C k lam m
    let A₂ := subcriticalCoeff₂ r g₀ σ U₁ U₂ α C k lam m
    0 < (k / (1 - α)) * (-bg₁ * γ₂ * m * σ ^ 2 / (2 * lam)) ∧
      γ₂ ^ 2 * A₁ * b ^ γ₂ + m ^ 2 * C * ζ₁ * b ^ m =
        (k / (1 - α)) * (-bg₁ * γ₂ * m * σ ^ 2 / (2 * lam)) ∧
      bg₁ ^ 2 * A₂ * b ^ bg₁ + m ^ 2 * C * ζ₂ * b ^ m =
        (k / (1 - α)) * (-bg₁ * γ₂ * m * σ ^ 2 / (2 * lam)) := by
  obtain ⟨hlam0, hquad₁⟩ := quad_of_standing hr hU₁ hU₂ hα0 hα1 hgBar₁ hm hlam
  exact subcritical_second_switch_pos_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁

private lemma mul_rpow_sub_one {z p : ℝ} (hz : 0 < z) : z * z ^ (p - 1) = z ^ p := by
  calc z * z ^ (p - 1) = z ^ (1 : ℝ) * z ^ (p - 1) := by rw [Real.rpow_one]
    _ = z ^ (1 + (p - 1)) := (Real.rpow_add hz 1 (p - 1)).symm
    _ = z ^ p := by ring_nf

private lemma subcritical_switch_deriv_pos_left_of_quad {r g₀ σ U₁ U₂ α C k lam m y : ℝ}
    (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα1 : α < 1)
    (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m) (hlam0 : 0 < lam)
    (hquad₁ : (1 / 2) * σ ^ 2 * m * (m - 1) + (r - g₀ + (1 - α) * U₁) * m - lam < 0)
    (hy : y ∈ Ioo 0 (subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m)) :
    0 < deriv (fun z ↦ z * deriv (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) z) y := by
  set μ₁ := r - g₀ + (1 - α) * U₁
  set γ₂ := charRootPos μ₁ σ lam
  set ζ₁ := particularCoeff μ₁ σ lam m
  set b := subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m
  set A₁ := subcriticalCoeff₁ r g₀ σ U₁ U₂ α C k lam m
  set v := subcriticalValue r g₀ σ U₁ U₂ α C k lam m
  obtain ⟨_, hγ₂, _, _, _, _⟩ := subcritical_roots_of_quad hσ hU₁ hU₂ hα1 hm hlam0 hquad₁
  change m < γ₂ at hγ₂
  obtain ⟨hb_pos, _⟩ :=
    subcriticalThreshold_pos_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have hA₁_neg := (subcriticalCoeffs_neg_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁).1
  obtain ⟨hrhs_pos, hid₁, _⟩ :=
    subcritical_second_switch_pos_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have hev : (fun z ↦ z * deriv v z) =ᶠ[𝓝 y]
      fun z ↦ A₁ * γ₂ * z ^ γ₂ + C * ζ₁ * m * z ^ m := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
    rw [deriv_subcriticalValue_left_eq hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁ hz.1 hz.2.le,
      (hasDerivAt_subcriticalLeftBranch hz.1).deriv]
    change z * (A₁ * γ₂ * z ^ (γ₂ - 1) + C * ζ₁ * m * z ^ (m - 1)) = _
    calc z * (A₁ * γ₂ * z ^ (γ₂ - 1) + C * ζ₁ * m * z ^ (m - 1))
        = A₁ * γ₂ * (z * z ^ (γ₂ - 1)) + C * ζ₁ * m * (z * z ^ (m - 1)) := by ring
      _ = A₁ * γ₂ * z ^ γ₂ + C * ζ₁ * m * z ^ m := by
          rw [mul_rpow_sub_one hz.1, mul_rpow_sub_one hz.1]
  have hd_val : deriv (fun z ↦ z * deriv v z) y =
      γ₂ ^ 2 * A₁ * y ^ (γ₂ - 1) + m ^ 2 * C * ζ₁ * y ^ (m - 1) := by
    have hd := ((hasDerivAt_const_mul_rpow (a := A₁ * γ₂) (p := γ₂) hy.1).fun_add
      (hasDerivAt_const_mul_rpow (a := C * ζ₁ * m) (p := m) hy.1)).congr_of_eventuallyEq hev
    rw [hd.deriv]; ring
  have hy_pow_eq : y ^ (γ₂ - 1) = y ^ (m - 1) * y ^ (γ₂ - m) := by
    rw [← Real.rpow_add hy.1]; congr 1; ring
  have hb_pow_eq : b ^ γ₂ = b ^ m * b ^ (γ₂ - m) := by
    rw [← Real.rpow_add hb_pos]; congr 1; ring
  have hbase_pos : 0 < γ₂ ^ 2 * A₁ * b ^ (γ₂ - m) + m ^ 2 * C * ζ₁ := by
    have hprod : 0 < b ^ m * (γ₂ ^ 2 * A₁ * b ^ (γ₂ - m) + m ^ 2 * C * ζ₁) := by
      rw [show b ^ m * (γ₂ ^ 2 * A₁ * b ^ (γ₂ - m) + m ^ 2 * C * ζ₁) =
        γ₂ ^ 2 * A₁ * b ^ γ₂ + m ^ 2 * C * ζ₁ * b ^ m by rw [hb_pow_eq]; ring]
      exact hrhs_pos.trans_eq hid₁.symm
    exact pos_of_mul_pos_right hprod (Real.rpow_pos_of_pos hb_pos m).le
  have hy_le_b : y ^ (γ₂ - m) ≤ b ^ (γ₂ - m) :=
    Real.rpow_le_rpow hy.1.le hy.2.le (by linarith)
  have hcoeff_neg : γ₂ ^ 2 * A₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg γ₂) hA₁_neg.le
  rw [hd_val, hy_pow_eq, show γ₂ ^ 2 * A₁ * (y ^ (m - 1) * y ^ (γ₂ - m)) +
      m ^ 2 * C * ζ₁ * y ^ (m - 1) =
    y ^ (m - 1) * (γ₂ ^ 2 * A₁ * y ^ (γ₂ - m) + m ^ 2 * C * ζ₁) by ring]
  exact mul_pos (Real.rpow_pos_of_pos hy.1 (m - 1)) (by nlinarith)

private lemma subcritical_switch_deriv_pos_right_of_quad {r g₀ σ U₁ U₂ α C k lam m y : ℝ}
    (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα1 : α < 1)
    (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m) (hlam0 : 0 < lam)
    (hquad₁ : (1 / 2) * σ ^ 2 * m * (m - 1) + (r - g₀ + (1 - α) * U₁) * m - lam < 0)
    (hy : y ∈ Ioi (subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m)) :
    0 < deriv (fun z ↦ z * deriv (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) z) y := by
  set μ₂ := r - g₀ - (1 - α) * U₂
  set bg₁ := charRootNeg μ₂ σ lam
  set ζ₂ := particularCoeff μ₂ σ lam m
  set b := subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m
  set A₂ := subcriticalCoeff₂ r g₀ σ U₁ U₂ α C k lam m
  set v := subcriticalValue r g₀ σ U₁ U₂ α C k lam m
  obtain ⟨hbg₁, _, hζ₂, _, _, _⟩ := subcritical_roots_of_quad hσ hU₁ hU₂ hα1 hm hlam0 hquad₁
  change bg₁ < 0 at hbg₁
  obtain ⟨hb_pos, _⟩ :=
    subcriticalThreshold_pos_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  obtain ⟨hrhs_pos, _, hid₂⟩ :=
    subcritical_second_switch_pos_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have hy0 : 0 < y := hb_pos.trans hy
  have hev : (fun z ↦ z * deriv v z) =ᶠ[𝓝 y]
      fun z ↦ A₂ * bg₁ * z ^ bg₁ + C * ζ₂ * m * z ^ m := by
    filter_upwards [eventually_gt_nhds hy] with z hz
    have hz0 := hb_pos.trans hz
    rw [deriv_subcriticalValue_right_eq hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁ hz.le,
      (hasDerivAt_subcriticalRightBranch hz0).deriv]
    change z * (A₂ * bg₁ * z ^ (bg₁ - 1) + C * ζ₂ * m * z ^ (m - 1)) = _
    calc z * (A₂ * bg₁ * z ^ (bg₁ - 1) + C * ζ₂ * m * z ^ (m - 1))
        = A₂ * bg₁ * (z * z ^ (bg₁ - 1)) + C * ζ₂ * m * (z * z ^ (m - 1)) := by ring
      _ = A₂ * bg₁ * z ^ bg₁ + C * ζ₂ * m * z ^ m := by
          rw [mul_rpow_sub_one hz0, mul_rpow_sub_one hz0]
  have hd_val : deriv (fun z ↦ z * deriv v z) y =
      bg₁ ^ 2 * A₂ * y ^ (bg₁ - 1) + m ^ 2 * C * ζ₂ * y ^ (m - 1) := by
    have hd := ((hasDerivAt_const_mul_rpow (a := A₂ * bg₁) (p := bg₁) hy0).fun_add
      (hasDerivAt_const_mul_rpow (a := C * ζ₂ * m) (p := m) hy0)).congr_of_eventuallyEq hev
    rw [hd.deriv]; ring
  have hy_pow_eq : y ^ (m - 1) = y ^ (bg₁ - 1) * y ^ (m - bg₁) := by
    rw [← Real.rpow_add hy0]; congr 1; ring
  have hb_pow_eq : b ^ m = b ^ bg₁ * b ^ (m - bg₁) := by
    rw [← Real.rpow_add hb_pos]; congr 1; ring
  have hbase_pos : 0 < bg₁ ^ 2 * A₂ + m ^ 2 * C * ζ₂ * b ^ (m - bg₁) := by
    have hprod : 0 < b ^ bg₁ * (bg₁ ^ 2 * A₂ + m ^ 2 * C * ζ₂ * b ^ (m - bg₁)) := by
      rw [show b ^ bg₁ * (bg₁ ^ 2 * A₂ + m ^ 2 * C * ζ₂ * b ^ (m - bg₁)) =
        bg₁ ^ 2 * A₂ * b ^ bg₁ + m ^ 2 * C * ζ₂ * b ^ m by rw [hb_pow_eq]; ring]
      exact hrhs_pos.trans_eq hid₂.symm
    exact pos_of_mul_pos_right hprod (Real.rpow_pos_of_pos hb_pos bg₁).le
  have hb_le_y : b ^ (m - bg₁) ≤ y ^ (m - bg₁) :=
    Real.rpow_le_rpow hb_pos.le hy.le (by linarith)
  have hcoeff_pos : 0 ≤ m ^ 2 * C * ζ₂ := mul_nonneg (mul_nonneg (sq_nonneg m) hC.le) hζ₂.le
  rw [hd_val, hy_pow_eq, show bg₁ ^ 2 * A₂ * y ^ (bg₁ - 1) +
      m ^ 2 * C * ζ₂ * (y ^ (bg₁ - 1) * y ^ (m - bg₁)) =
    y ^ (bg₁ - 1) * (bg₁ ^ 2 * A₂ + m ^ 2 * C * ζ₂ * y ^ (m - bg₁)) by ring]
  exact mul_pos (Real.rpow_pos_of_pos hy0 (bg₁ - 1)) (by nlinarith)

/-- Positivity of the derivative of `y ↦ y V'(y)` on `(0, b)`. -/
theorem subcritical_switch_deriv_pos_left {r g₀ σ U₁ U₂ α C k lam m y : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hgBar₁ : g₀ - α * U₂ < 0) (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam)
    (hy : y ∈ Ioo 0 (subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m)) :
    0 < deriv (fun z ↦ z * deriv (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) z) y := by
  obtain ⟨hlam0, hquad₁⟩ := quad_of_standing hr hU₁ hU₂ hα0 hα1 hgBar₁ hm hlam
  exact subcritical_switch_deriv_pos_left_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁ hy

/-- Positivity of the derivative of `y ↦ y V'(y)` on `(b, ∞)`. -/
theorem subcritical_switch_deriv_pos_right {r g₀ σ U₁ U₂ α C k lam m y : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hgBar₁ : g₀ - α * U₂ < 0) (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam)
    (hy : y ∈ Ioi (subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m)) :
    0 < deriv (fun z ↦ z * deriv (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) z) y := by
  obtain ⟨hlam0, hquad₁⟩ := quad_of_standing hr hU₁ hU₂ hα0 hα1 hgBar₁ hm hlam
  exact subcritical_switch_deriv_pos_right_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁ hy

private lemma subcritical_switch_strictMonoOn_of_quad {r g₀ σ U₁ U₂ α C k lam m : ℝ}
    (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα1 : α < 1)
    (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m) (hlam0 : 0 < lam)
    (hquad₁ : (1 / 2) * σ ^ 2 * m * (m - 1) + (r - g₀ + (1 - α) * U₁) * m - lam < 0) :
    StrictMonoOn (fun z ↦ z * deriv (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) z) (Ioi 0) := by
  set b := subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m
  set s : ℝ → ℝ := fun z ↦ z * deriv (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) z
  obtain ⟨hb_pos, _⟩ :=
    subcriticalThreshold_pos_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have hs_cont : ContinuousOn s (Ioi 0) := fun y hy ↦ (continuousAt_id.mul
    (hasDerivAt_deriv_subcriticalValue_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0
      hquad₁ hy).continuousAt).continuousWithinAt
  have hs_left : StrictMonoOn s (Ioc 0 b) :=
    strictMonoOn_of_deriv_pos (convex_Ioc 0 b) (hs_cont.mono Ioc_subset_Ioi_self)
      fun y hy ↦ by
        rw [interior_Ioc] at hy
        exact subcritical_switch_deriv_pos_left_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁ hy
  have hs_right : StrictMonoOn s (Ici b) :=
    strictMonoOn_of_deriv_pos (convex_Ici b) (hs_cont.mono (Ici_subset_Ioi.mpr hb_pos))
      fun y hy ↦ by
        rw [interior_Ici] at hy
        exact subcritical_switch_deriv_pos_right_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁ hy
  intro x hx y hy hxy
  rcases le_or_gt y b with hyb | hby
  · exact hs_left ⟨hx, hxy.le.trans hyb⟩ ⟨hy, hyb⟩ hxy
  · rcases le_or_gt b x with hbx | hxb
    · exact hs_right hbx (hbx.trans hxy.le) hxy
    · exact (hs_left ⟨hx, hxb.le⟩ ⟨hb_pos, le_rfl⟩ hxb).trans (hs_right le_rfl hby.le hby)

/-- Strict monotonicity of the switching map `y ↦ y V'(y)` on `(0, ∞)` without assuming convexity
of the value function. -/
theorem subcritical_switch_strictMonoOn {r g₀ σ U₁ U₂ α C k lam m : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hgBar₁ : g₀ - α * U₂ < 0) (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam) :
    StrictMonoOn (fun z ↦ z * deriv (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) z) (Ioi 0) := by
  obtain ⟨hlam0, hquad₁⟩ := quad_of_standing hr hU₁ hU₂ hα0 hα1 hgBar₁ hm hlam
  exact subcritical_switch_strictMonoOn_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁

/-- Below and at `b`, `y V'(y) ≤ k / (1 - α)`. -/
theorem subcritical_switch_le_of_mem_Ioc {r g₀ σ U₁ U₂ α C k lam m y : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hgBar₁ : g₀ - α * U₂ < 0) (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam)
    (hy : y ∈ Ioc 0 (subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m)) :
    y * deriv (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) y ≤ k / (1 - α) := by
  obtain ⟨hb_pos, _⟩ := subcriticalThreshold_pos hr hσ hU₁ hU₂ hα0 hα1 hgBar₁ hC hk hm hlam
  exact ((subcritical_switch_strictMonoOn hr hσ hU₁ hU₂ hα0 hα1 hgBar₁ hC hk hm
    hlam).monotoneOn hy.1 hb_pos hy.2).trans_eq
    (subcritical_switch_at_threshold hr hσ hU₁ hU₂ hα0 hα1 hgBar₁ hC hk hm hlam)

/-- Above `b`, `k / (1 - α) < y V'(y)`. -/
theorem subcritical_switch_gt_of_mem_Ioi {r g₀ σ U₁ U₂ α C k lam m y : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hgBar₁ : g₀ - α * U₂ < 0) (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam)
    (hy : y ∈ Ioi (subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m)) :
    k / (1 - α) < y * deriv (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) y := by
  obtain ⟨hb_pos, _⟩ := subcriticalThreshold_pos hr hσ hU₁ hU₂ hα0 hα1 hgBar₁ hC hk hm hlam
  exact (subcritical_switch_at_threshold hr hσ hU₁ hU₂ hα0 hα1 hgBar₁ hC hk hm hlam).symm.trans_lt
    (subcritical_switch_strictMonoOn hr hσ hU₁ hU₂ hα0 hα1 hgBar₁ hC hk hm hlam
      hb_pos (hb_pos.trans hy) hy)

/-! ### 2. Subcritical HJB verification (`k > 0` and `k = 0`) -/

private lemma subcriticalValue_solves_hjb_of_quad {r g₀ σ U₁ U₂ α C k lam m y : ℝ}
    (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα1 : α < 1)
    (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m) (hlam0 : 0 < lam)
    (hquad₁ : (1 / 2) * σ ^ 2 * m * (m - 1) + (r - g₀ + (1 - α) * U₁) * m - lam < 0)
    (hy : 0 < y) :
    (∀ v ∈ Icc (-U₁) U₂,
      0 ≤ markovGenerator r σ (linearGdpGrowth g₀ α) v
          (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) y +
        (C * y ^ m + k * v) - lam * subcriticalValue r g₀ σ U₁ U₂ α C k lam m y) ∧
    (markovGenerator r σ (linearGdpGrowth g₀ α)
        (subcriticalFeedback U₁ U₂ (subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m) y)
        (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) y +
      (C * y ^ m + k * subcriticalFeedback U₁ U₂
        (subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m) y) -
      lam * subcriticalValue r g₀ σ U₁ U₂ α C k lam m y = 0) ∧
    sInf ((fun v ↦ markovGenerator r σ (linearGdpGrowth g₀ α) v
        (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) y +
      (C * y ^ m + k * v) - lam * subcriticalValue r g₀ σ U₁ U₂ α C k lam m y) ''
      Icc (-U₁) U₂) = 0 := by
  set b := subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m
  set V := subcriticalValue r g₀ σ U₁ U₂ α C k lam m
  set μ₁ := r - g₀ + (1 - α) * U₁
  set μ₂ := r - g₀ - (1 - α) * U₂
  set f₁ := subcriticalLeftBranch r g₀ σ U₁ U₂ α C k lam m
  set f₂ := subcriticalRightBranch r g₀ σ U₁ U₂ α C k lam m
  obtain ⟨_, _, _, _, hden₁, hden₂⟩ :=
    subcritical_roots_of_quad hσ hU₁ hU₂ hα1 hm hlam0 hquad₁
  obtain ⟨hb_pos, _⟩ :=
    subcriticalThreshold_pos_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have hmono := subcritical_switch_strictMonoOn_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have hat := subcritical_switch_at_threshold_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have hU_le : -U₁ ≤ U₂ := by linarith
  have hα_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hleft_res (hyb : y ≤ b) (v : ℝ) :
      markovGenerator r σ (linearGdpGrowth g₀ α) v V y + (C * y ^ m + k * v) - lam * V y =
        (v + U₁) * (k - (1 - α) * (y * deriv V y)) := by
    have hV2 : deriv (deriv V) y = deriv (deriv f₁) y := by
      rw [(hasDerivAt_deriv_subcriticalValue_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0
        hquad₁ hy).deriv, ite_eq_left_iff.mpr fun h ↦ absurd hyb h]
    have hode := generalHjbSol_solves_ode (μ := μ₁) (σ := σ) (Ubar := -k * U₁) (C := C)
      (lam := lam) (m := m) (A₁ := 0) (A₂ := subcriticalCoeff₁ r g₀ σ U₁ U₂ α C k lam m)
      hσ.ne' hlam0 hy hden₁.ne
    rw [← subcriticalLeftBranch_def] at hode
    rw [markovGenerator_def, linearGdpGrowth_apply]
    dsimp only [V]
    rw [subcriticalValue_eq_leftBranch_of_le hyb,
      deriv_subcriticalValue_left_eq hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁ hy hyb]
    dsimp only [V] at hV2
    rw [hV2]
    dsimp [μ₁] at hode
    linarith [hode]
  have hright_res (hby : b < y) (v : ℝ) :
      markovGenerator r σ (linearGdpGrowth g₀ α) v V y + (C * y ^ m + k * v) - lam * V y =
        (U₂ - v) * ((1 - α) * (y * deriv V y) - k) := by
    have hV2 : deriv (deriv V) y = deriv (deriv f₂) y := by
      rw [(hasDerivAt_deriv_subcriticalValue_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0
        hquad₁ hy).deriv, ite_eq_right_iff.mpr fun h ↦ absurd h hby.not_ge]
    have hode := generalHjbSol_solves_ode (μ := μ₂) (σ := σ) (Ubar := k * U₂) (C := C)
      (lam := lam) (m := m) (A₁ := subcriticalCoeff₂ r g₀ σ U₁ U₂ α C k lam m) (A₂ := 0)
      hσ.ne' hlam0 hy hden₂.ne
    rw [← subcriticalRightBranch_def] at hode
    rw [markovGenerator_def, linearGdpGrowth_apply]
    dsimp only [V]
    rw [subcriticalValue_eq_rightBranch_of_gt hby,
      deriv_subcriticalValue_right_eq hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁ hby.le]
    dsimp only [V] at hV2
    rw [hV2]
    dsimp [μ₂] at hode
    linarith [hode]
  have hpt : ∀ v ∈ Icc (-U₁) U₂,
      0 ≤ markovGenerator r σ (linearGdpGrowth g₀ α) v V y + (C * y ^ m + k * v) - lam * V y := by
    intro v hv
    by_cases hyb : y ≤ b
    · rw [hleft_res hyb v]
      have hsw : y * deriv V y ≤ k / (1 - α) := (hmono.monotoneOn hy hb_pos hyb).trans_eq hat
      have hmul : (1 - α) * (y * deriv V y) ≤ k := by
        simpa [mul_div_cancel₀ k hα_pos.ne'] using mul_le_mul_of_nonneg_left hsw hα_pos.le
      exact mul_nonneg (by linarith [hv.1]) (by linarith)
    · have hby : b < y := lt_of_not_ge hyb
      rw [hright_res hby v]
      have hsw : k / (1 - α) < y * deriv V y := hat.symm.trans_lt (hmono hb_pos hy hby)
      have hmul : k < (1 - α) * (y * deriv V y) := by
        simpa [mul_div_cancel₀ k hα_pos.ne'] using mul_lt_mul_of_pos_left hsw hα_pos
      exact mul_nonneg (by linarith [hv.2]) (by linarith)
  have hmin : markovGenerator r σ (linearGdpGrowth g₀ α) (subcriticalFeedback U₁ U₂ b y) V y +
      (C * y ^ m + k * subcriticalFeedback U₁ U₂ b y) - lam * V y = 0 := by
    rw [subcriticalFeedback_apply]
    split_ifs with hyb
    · rw [hleft_res hyb (-U₁)]; ring
    · rw [hright_res (lt_of_not_ge hyb) U₂]; ring
  refine ⟨hpt, hmin, le_antisymm ?_ ?_⟩
  · exact csInf_le ⟨0, by rintro _ ⟨v, hv, rfl⟩; exact hpt v hv⟩
      ⟨subcriticalFeedback U₁ U₂ b y, subcriticalFeedback_mem_Icc hU_le b y, hmin⟩
  · exact le_csInf ⟨0, ⟨subcriticalFeedback U₁ U₂ b y,
      subcriticalFeedback_mem_Icc hU_le b y, hmin⟩⟩ (by rintro _ ⟨v, hv, rfl⟩; exact hpt v hv)

/-- **Subcritical HJB verification**: for `0 < α < 1`, `m ≥ 2`, `k > 0`, and `y > 0`,
`V = subcriticalValue` satisfies `ℒ^v V(y) + C y^m + k v - λ V(y) ≥ 0` on `[-U₁, U₂]` with
minimum `0` attained at `v = subcriticalFeedback U₁ U₂ b y`. -/
theorem subcriticalValue_solves_hjb {r g₀ σ U₁ U₂ α C k lam m y : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hgBar₁ : g₀ - α * U₂ < 0) (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam) (hy : 0 < y) :
    (∀ v ∈ Icc (-U₁) U₂,
      0 ≤ markovGenerator r σ (linearGdpGrowth g₀ α) v
          (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) y +
        (C * y ^ m + k * v) - lam * subcriticalValue r g₀ σ U₁ U₂ α C k lam m y) ∧
    (markovGenerator r σ (linearGdpGrowth g₀ α)
        (subcriticalFeedback U₁ U₂ (subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m) y)
        (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) y +
      (C * y ^ m + k * subcriticalFeedback U₁ U₂
        (subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m) y) -
      lam * subcriticalValue r g₀ σ U₁ U₂ α C k lam m y = 0) ∧
    sInf ((fun v ↦ markovGenerator r σ (linearGdpGrowth g₀ α) v
        (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) y +
      (C * y ^ m + k * v) - lam * subcriticalValue r g₀ σ U₁ U₂ α C k lam m y) ''
      Icc (-U₁) U₂) = 0 := by
  obtain ⟨hlam0, hquad₁⟩ := quad_of_standing hr hU₁ hU₂ hα0 hα1 hgBar₁ hm hlam
  exact subcriticalValue_solves_hjb_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁ hy

/-- `IsBoundedGrowthRate` variant of `subcriticalValue_solves_hjb`. -/
theorem subcriticalValue_solves_hjb_of_bounded {r g₀ σ U₁ U₂ α gBar₁ gBar₂ C k lam m y : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hg : IsBoundedGrowthRate U₁ U₂ (linearGdpGrowth g₀ α) gBar₁ gBar₂)
    (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam) (hy : 0 < y) :
    (∀ v ∈ Icc (-U₁) U₂,
      0 ≤ markovGenerator r σ (linearGdpGrowth g₀ α) v
          (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) y +
        (C * y ^ m + k * v) - lam * subcriticalValue r g₀ σ U₁ U₂ α C k lam m y) ∧
    (markovGenerator r σ (linearGdpGrowth g₀ α)
        (subcriticalFeedback U₁ U₂ (subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m) y)
        (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) y +
      (C * y ^ m + k * subcriticalFeedback U₁ U₂
        (subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m) y) -
      lam * subcriticalValue r g₀ σ U₁ U₂ α C k lam m y = 0) ∧
    sInf ((fun v ↦ markovGenerator r σ (linearGdpGrowth g₀ α) v
        (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) y +
      (C * y ^ m + k * v) - lam * subcriticalValue r g₀ σ U₁ U₂ α C k lam m y) ''
      Icc (-U₁) U₂) = 0 := by
  obtain ⟨hlam0, hquad₁⟩ := quad_of_bounded hr hU₁ hU₂ hα0 hα1 hg hm hlam
  exact subcriticalValue_solves_hjb_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁ hy

private lemma subcritical_zero_cost_solves_hjb_of_quad {r g₀ σ U₁ U₂ α C lam m y : ℝ}
    (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα1 : α < 1)
    (hC : 0 < C) (hm : 2 ≤ m) (hlam0 : 0 < lam)
    (hquad₁ : (1 / 2) * σ ^ 2 * m * (m - 1) + (r - g₀ + (1 - α) * U₁) * m - lam < 0)
    (hy : 0 < y) :
    0 < y * deriv (fun z ↦ C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * z ^ m) y ∧
      -(1 - α) * (y * deriv
        (fun z ↦ C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * z ^ m) y) < 0 ∧
      (∀ v ∈ Icc (-U₁) U₂,
        0 ≤ markovGenerator r σ (linearGdpGrowth g₀ α) v
            (fun z ↦ C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * z ^ m) y +
          C * y ^ m -
          lam * (C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * y ^ m)) ∧
      (markovGenerator r σ (linearGdpGrowth g₀ α) U₂
          (fun z ↦ C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * z ^ m) y +
        C * y ^ m -
        lam * (C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * y ^ m) = 0) ∧
      sInf ((fun v ↦ markovGenerator r σ (linearGdpGrowth g₀ α) v
          (fun z ↦ C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * z ^ m) y +
        C * y ^ m -
        lam * (C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * y ^ m)) ''
        Icc (-U₁) U₂) = 0 := by
  set μ₂ := r - g₀ - (1 - α) * U₂
  set V : ℝ → ℝ := fun z ↦ C * particularCoeff μ₂ σ lam m * z ^ m
  set ζ₂ := particularCoeff μ₂ σ lam m
  obtain ⟨_, _, hζ₂, _, _, hden₂⟩ :=
    subcritical_roots_of_quad hσ hU₁ hU₂ hα1 hm hlam0 hquad₁
  have hm0 : 0 < m := by linarith
  have hU_le : -U₁ ≤ U₂ := by linarith
  have hα_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hV_deriv : y * deriv V y = C * ζ₂ * m * y ^ m := by
    rw [(hasDerivAt_const_mul_rpow hy).deriv]
    calc y * (C * ζ₂ * m * y ^ (m - 1)) = C * ζ₂ * m * (y * y ^ (m - 1)) := by ring
      _ = C * ζ₂ * m * y ^ m := by rw [mul_rpow_sub_one hy]
  have hyV' : 0 < y * deriv V y := by
    rw [hV_deriv]
    exact mul_pos (mul_pos (mul_pos hC hζ₂) hm0) (Real.rpow_pos_of_pos hy m)
  have hgen_eq : V = generalHjbSol μ₂ σ 0 C lam m 0 0 := by
    ext z; dsimp [V]; rw [generalHjbSol_def]; ring
  have hode : (1 / 2) * σ ^ 2 * y ^ 2 * deriv (deriv V) y + μ₂ * y * deriv V y -
      lam * V y + C * y ^ m = 0 := by
    have hg := generalHjbSol_solves_ode (μ := μ₂) (σ := σ) (Ubar := 0) (C := C) (lam := lam)
      (m := m) (A₁ := 0) (A₂ := 0) hσ.ne' hlam0 hy hden₂.ne
    dsimp only at hg
    rw [← hgen_eq] at hg
    linarith
  have hid (v : ℝ) :
      markovGenerator r σ (linearGdpGrowth g₀ α) v V y + C * y ^ m - lam * V y =
        (U₂ - v) * ((1 - α) * (y * deriv V y)) := by
    rw [markovGenerator_def, linearGdpGrowth_apply]
    dsimp [μ₂] at hode ⊢
    linarith [hode]
  have hpt : ∀ v ∈ Icc (-U₁) U₂,
      0 ≤ markovGenerator r σ (linearGdpGrowth g₀ α) v V y + C * y ^ m - lam * V y := by
    intro v hv; rw [hid v]; exact mul_nonneg (by linarith [hv.2]) (mul_pos hα_pos hyV').le
  have hmin : markovGenerator r σ (linearGdpGrowth g₀ α) U₂ V y + C * y ^ m - lam * V y = 0 := by
    rw [hid U₂]; ring
  refine ⟨hyV', by nlinarith, hpt, hmin, le_antisymm ?_ ?_⟩
  · exact csInf_le ⟨0, by rintro _ ⟨v, hv, rfl⟩; exact hpt v hv⟩
      ⟨U₂, ⟨hU_le, le_rfl⟩, hmin⟩
  · exact le_csInf ⟨0, ⟨U₂, ⟨hU_le, le_rfl⟩, hmin⟩⟩ (by rintro _ ⟨v, hv, rfl⟩; exact hpt v hv)

/-- **Zero-cost subcritical HJB verification (`k = 0`)**: for `0 < α < 1`, `m ≥ 2`, and `k = 0`,
`V(y) = C ζ₂ y^m` satisfies `y V'(y) > 0`, `-(1 - α) y V'(y) < 0`, and the HJB equation with
constant optimal control `u* ≡ U₂`. -/
theorem subcritical_zero_cost_solves_hjb {r g₀ σ U₁ U₂ α C lam m y : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hgBar₁ : g₀ - α * U₂ < 0) (hC : 0 < C) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam) (hy : 0 < y) :
    0 < y * deriv (fun z ↦ C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * z ^ m) y ∧
      -(1 - α) * (y * deriv
        (fun z ↦ C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * z ^ m) y) < 0 ∧
      (∀ v ∈ Icc (-U₁) U₂,
        0 ≤ markovGenerator r σ (linearGdpGrowth g₀ α) v
            (fun z ↦ C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * z ^ m) y +
          C * y ^ m -
          lam * (C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * y ^ m)) ∧
      (markovGenerator r σ (linearGdpGrowth g₀ α) U₂
          (fun z ↦ C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * z ^ m) y +
        C * y ^ m -
        lam * (C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * y ^ m) = 0) ∧
      sInf ((fun v ↦ markovGenerator r σ (linearGdpGrowth g₀ α) v
          (fun z ↦ C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * z ^ m) y +
        C * y ^ m -
        lam * (C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * y ^ m)) ''
        Icc (-U₁) U₂) = 0 := by
  obtain ⟨hlam0, hquad₁⟩ := quad_of_standing hr hU₁ hU₂ hα0 hα1 hgBar₁ hm hlam
  exact subcritical_zero_cost_solves_hjb_of_quad hσ hU₁ hU₂ hα1 hC hm hlam0 hquad₁ hy

/-- `IsBoundedGrowthRate` variant of `subcritical_zero_cost_solves_hjb`. -/
theorem subcritical_zero_cost_solves_hjb_of_bounded {r g₀ σ U₁ U₂ α gBar₁ gBar₂ C lam m y : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hg : IsBoundedGrowthRate U₁ U₂ (linearGdpGrowth g₀ α) gBar₁ gBar₂)
    (hC : 0 < C) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam) (hy : 0 < y) :
    0 < y * deriv (fun z ↦ C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * z ^ m) y ∧
      -(1 - α) * (y * deriv
        (fun z ↦ C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * z ^ m) y) < 0 ∧
      (∀ v ∈ Icc (-U₁) U₂,
        0 ≤ markovGenerator r σ (linearGdpGrowth g₀ α) v
            (fun z ↦ C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * z ^ m) y +
          C * y ^ m -
          lam * (C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * y ^ m)) ∧
      (markovGenerator r σ (linearGdpGrowth g₀ α) U₂
          (fun z ↦ C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * z ^ m) y +
        C * y ^ m -
        lam * (C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * y ^ m) = 0) ∧
      sInf ((fun v ↦ markovGenerator r σ (linearGdpGrowth g₀ α) v
          (fun z ↦ C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * z ^ m) y +
        C * y ^ m -
        lam * (C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * y ^ m)) ''
        Icc (-U₁) U₂) = 0 := by
  obtain ⟨hlam0, hquad₁⟩ := quad_of_bounded hr hU₁ hU₂ hα0 hα1 hg hm hlam
  exact subcritical_zero_cost_solves_hjb_of_quad hσ hU₁ hU₂ hα1 hC hm hlam0 hquad₁ hy

end Papers.arxiv_2512_15296
