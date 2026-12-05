module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Bajnok, "Report on the 63rd Annual
   International Mathematical Olympiad", arXiv:2509.19303 (v1),
   https://arxiv.org/abs/2509.19303v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# IMO 2022 Problem 2

Formalization under standard Lean axioms of Problem 2 from Béla Bajnok, *Report on the 63rd
Annual International Mathematical Olympiad* (`arXiv:2509.19303v1`, `IMO2022toMathMag.tex`,
lines 92–112).

## Problem Statement

Let `ℝ⁺` denote the set of positive real numbers (`{x : ℝ // 0 < x}`). Find all functions
`f : ℝ⁺ → ℝ⁺` such that for each `x ∈ ℝ⁺`, there is a unique `y ∈ ℝ⁺` satisfying
`x * f y + y * f x ≤ 2`. The unique solution is `f x = 1 / x`.

## Main Declarations

- `Papers.arxiv_2509_19303.inv_partner_iff`: For `x, y ∈ ℝ⁺`,
  `x * (1 / y) + y * (1 / x) ≤ 2 ↔ y = x`.
- `Papers.arxiv_2509_19303.unique_partner_inv`: Sufficiency of `x ↦ 1 / x`.
- `Papers.arxiv_2509_19303.strictAnti_of_unique_partner`: Any solution `f` is strictly
  decreasing (`StrictAnti`).
- `Papers.arxiv_2509_19303.partner_eq_self_of_unique_partner`: Any partner `y` of `x` equals `x`.
- `Papers.arxiv_2509_19303.self_partner_of_unique_partner`: Every `x` is its own partner,
  giving `x * f x ≤ 1`.
- `Papers.arxiv_2509_19303.eq_inv_of_unique_partner`: Necessity `f x = 1 / x` for all `x ∈ ℝ⁺`.
- `Papers.arxiv_2509_19303.imo2022_p2`: Full characterization on `{x : ℝ // 0 < x}`.
- `Papers.arxiv_2509_19303.imo2022_p2_real`: Equivalent formulation for functions `f : ℝ → ℝ`
  positive on `(0, ∞)`.

## Source Correspondence

- `IMO2022toMathMag.tex` (lines 92–96): Problem 2 statement (`imo2022_p2`, `imo2022_p2_real`).
- `IMO2022toMathMag.tex` (lines 101–102): Sufficiency via `(x - y)^2 ≥ 0` (`inv_partner_iff`,
  `unique_partner_inv`).
- `IMO2022toMathMag.tex` (lines 103–106): Symmetry of the partner relation and proof that `f` is
  strictly decreasing (`strictAnti_of_unique_partner`).
- `IMO2022toMathMag.tex` (lines 107–108): Proof that every positive real is its own partner
  (`partner_eq_self_of_unique_partner`, `self_partner_of_unique_partner`).
- `IMO2022toMathMag.tex` (lines 110–112): Indirect proof that `f x = 1 / x` for all `x ∈ ℝ⁺`
  (`eq_inv_of_unique_partner`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_19303

/-- For positive real numbers `x` and `y`, the inequality `x * (1 / y) + y * (1 / x) ≤ 2`
holds if and only if `y = x`. -/
theorem inv_partner_iff (x y : {x : ℝ // 0 < x}) :
    (x : ℝ) * (1 / (y : ℝ)) + (y : ℝ) * (1 / (x : ℝ)) ≤ 2 ↔ y = x := by
  constructor
  · intro hxy
    have hpos : 0 < (x : ℝ) * (y : ℝ) := mul_pos x.2 y.2
    have hmul :
        (x : ℝ) * (y : ℝ) * ((x : ℝ) * (1 / (y : ℝ)) + (y : ℝ) * (1 / (x : ℝ))) ≤
          (x : ℝ) * (y : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left hxy hpos.le
    have hid :
        (x : ℝ) * (y : ℝ) * ((x : ℝ) * (1 / (y : ℝ)) + (y : ℝ) * (1 / (x : ℝ))) =
          (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
      calc
        (x : ℝ) * (y : ℝ) * ((x : ℝ) * (1 / (y : ℝ)) + (y : ℝ) * (1 / (x : ℝ)))
          = (x : ℝ) ^ 2 * ((y : ℝ) * (1 / (y : ℝ))) +
              (y : ℝ) ^ 2 * ((x : ℝ) * (1 / (x : ℝ))) := by ring
        _ = (x : ℝ) ^ 2 * 1 + (y : ℝ) ^ 2 * 1 := by
              rw [mul_one_div_cancel y.2.ne', mul_one_div_cancel x.2.ne']
        _ = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by ring
    have hsq_nonpos : ((x : ℝ) - (y : ℝ)) ^ 2 ≤ 0 := by linarith
    have hsq_zero : ((x : ℝ) - (y : ℝ)) ^ 2 = 0 := le_antisymm hsq_nonpos (sq_nonneg _)
    have hsub : (x : ℝ) - (y : ℝ) = 0 := sq_eq_zero_iff.mp hsq_zero
    exact Subtype.ext (sub_eq_zero.mp hsub).symm
  · rintro rfl
    rw [mul_one_div_cancel y.2.ne']
    norm_num

/-- The reciprocal function `x ↦ 1 / x` on positive real numbers satisfies the unique partner
property, with each `x` having `y = x` as its unique partner. -/
theorem unique_partner_inv (x : {x : ℝ // 0 < x}) :
    ∃! y : {x : ℝ // 0 < x},
      (x : ℝ) * (1 / (y : ℝ)) + (y : ℝ) * (1 / (x : ℝ)) ≤ 2 :=
  ⟨x, (inv_partner_iff x x).mpr rfl, fun y hy => (inv_partner_iff x y).mp hy⟩

private lemma partner_symm_unique
    (f : {x : ℝ // 0 < x} → {x : ℝ // 0 < x})
    (hf : ∀ x : {x : ℝ // 0 < x}, ∃! y : {x : ℝ // 0 < x},
      (x : ℝ) * (f y : ℝ) + (y : ℝ) * (f x : ℝ) ≤ 2)
    {x y z : {x : ℝ // 0 < x}}
    (hxy : (x : ℝ) * (f y : ℝ) + (y : ℝ) * (f x : ℝ) ≤ 2)
    (hyz : (y : ℝ) * (f z : ℝ) + (z : ℝ) * (f y : ℝ) ≤ 2) :
    z = x := by
  obtain ⟨w, _, hw⟩ := hf y
  have hyx : (y : ℝ) * (f x : ℝ) + (x : ℝ) * (f y : ℝ) ≤ 2 := by linarith
  exact (hw z hyz).trans (hw x hyx).symm

/-- Any positive function `f` on `ℝ⁺` satisfying the unique partner condition is strictly
decreasing. -/
theorem strictAnti_of_unique_partner
    (f : {x : ℝ // 0 < x} → {x : ℝ // 0 < x})
    (hf : ∀ x : {x : ℝ // 0 < x}, ∃! y : {x : ℝ // 0 < x},
      (x : ℝ) * (f y : ℝ) + (y : ℝ) * (f x : ℝ) ≤ 2) :
    StrictAnti f := by
  intro x₁ x₂ hx
  obtain ⟨y₂, hy₂, _⟩ := hf x₂
  by_contra hle
  have hfx : (f x₁ : ℝ) ≤ (f x₂ : ℝ) := le_of_not_gt hle
  have hnot : ¬ ((x₁ : ℝ) * (f y₂ : ℝ) + (y₂ : ℝ) * (f x₁ : ℝ) ≤ 2) := by
    intro h1
    have hyx : (y₂ : ℝ) * (f x₁ : ℝ) + (x₁ : ℝ) * (f y₂ : ℝ) ≤ 2 := by linarith
    exact hx.ne (partner_symm_unique f hf hy₂ hyx)
  have hlt1 : (x₁ : ℝ) * (f y₂ : ℝ) < (x₂ : ℝ) * (f y₂ : ℝ) :=
    mul_lt_mul_of_pos_right hx (f y₂).2
  have hle2 : (y₂ : ℝ) * (f x₁ : ℝ) ≤ (y₂ : ℝ) * (f x₂ : ℝ) :=
    mul_le_mul_of_nonneg_left hfx y₂.2.le
  linarith

/-- Any partner `y` of `x` under a function satisfying the unique partner condition must equal
`x`. -/
theorem partner_eq_self_of_unique_partner
    (f : {x : ℝ // 0 < x} → {x : ℝ // 0 < x})
    (hf : ∀ x : {x : ℝ // 0 < x}, ∃! y : {x : ℝ // 0 < x},
      (x : ℝ) * (f y : ℝ) + (y : ℝ) * (f x : ℝ) ≤ 2)
    {x y : {x : ℝ // 0 < x}}
    (hxy : (x : ℝ) * (f y : ℝ) + (y : ℝ) * (f x : ℝ) ≤ 2) :
    y = x := by
  have hanti : StrictAnti f := strictAnti_of_unique_partner f hf
  by_contra hyx
  obtain ⟨z, _, hz⟩ := hf x
  have hnotx : ¬ ((x : ℝ) * (f x : ℝ) + (x : ℝ) * (f x : ℝ) ≤ 2) := by
    intro hxx
    exact hyx ((hz y hxy).trans (hz x hxx).symm)
  have hnoty : ¬ ((y : ℝ) * (f y : ℝ) + (y : ℝ) * (f y : ℝ) ≤ 2) := by
    intro hyy
    exact hyx (partner_symm_unique f hf hxy hyy)
  have hxx : 1 < (x : ℝ) * (f x : ℝ) := by linarith
  have hyy : 1 < (y : ℝ) * (f y : ℝ) := by linarith
  have hprod : 0 < ((x : ℝ) - (y : ℝ)) * ((f y : ℝ) - (f x : ℝ)) := by
    rcases lt_or_gt_of_ne (Ne.symm hyx) with hlt | hgt
    · have hfx : (f y : ℝ) < (f x : ℝ) := hanti hlt
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr hfx)
    · have hfx : (f x : ℝ) < (f y : ℝ) := hanti hgt
      exact mul_pos (sub_pos.mpr hgt) (sub_pos.mpr hfx)
  have hid :
      (x : ℝ) * (f y : ℝ) + (y : ℝ) * (f x : ℝ) =
        ((x : ℝ) - (y : ℝ)) * ((f y : ℝ) - (f x : ℝ)) +
          (x : ℝ) * (f x : ℝ) + (y : ℝ) * (f y : ℝ) := by
    ring
  linarith

/-- For any positive function `f` on `ℝ⁺` satisfying the unique partner condition, every `x` is
its own partner, so `x * f x ≤ 1`. -/
theorem self_partner_of_unique_partner
    (f : {x : ℝ // 0 < x} → {x : ℝ // 0 < x})
    (hf : ∀ x : {x : ℝ // 0 < x}, ∃! y : {x : ℝ // 0 < x},
      (x : ℝ) * (f y : ℝ) + (y : ℝ) * (f x : ℝ) ≤ 2)
    (x : {x : ℝ // 0 < x}) :
    (x : ℝ) * (f x : ℝ) ≤ 1 := by
  obtain ⟨y, hy, _⟩ := hf x
  obtain rfl := partner_eq_self_of_unique_partner f hf hy
  linarith

/-- Any positive function `f` on `ℝ⁺` satisfying the unique partner condition equals
`x ↦ 1 / x`. -/
theorem eq_inv_of_unique_partner
    (f : {x : ℝ // 0 < x} → {x : ℝ // 0 < x})
    (hf : ∀ x : {x : ℝ // 0 < x}, ∃! y : {x : ℝ // 0 < x},
      (x : ℝ) * (f y : ℝ) + (y : ℝ) * (f x : ℝ) ≤ 2)
    (x : {x : ℝ // 0 < x}) :
    (f x : ℝ) = 1 / (x : ℝ) := by
  have hanti : StrictAnti f := strictAnti_of_unique_partner f hf
  have hself : (x : ℝ) * (f x : ℝ) ≤ 1 := self_partner_of_unique_partner f hf x
  have hle : (f x : ℝ) ≤ 1 / (x : ℝ) := (le_div_iff₀' x.2).mpr hself
  refine le_antisymm hle (le_of_not_gt fun hlt => ?_)
  let z : {x : ℝ // 0 < x} := ⟨1 / (f x : ℝ), one_div_pos.mpr (f x).2⟩
  have hxfx : (x : ℝ) * (f x : ℝ) < 1 := (lt_div_iff₀' x.2).mp hlt
  have hxz : x < z := (lt_div_iff₀ (f x).2).mpr hxfx
  have hfz : (f z : ℝ) < (f x : ℝ) := hanti hxz
  have hxfz : (x : ℝ) * (f z : ℝ) < (x : ℝ) * (f x : ℝ) :=
    mul_lt_mul_of_pos_left hfz x.2
  have hzfx : (z : ℝ) * (f x : ℝ) = 1 := one_div_mul_cancel (f x).2.ne'
  have hpartner : (x : ℝ) * (f z : ℝ) + (z : ℝ) * (f x : ℝ) ≤ 2 := by linarith
  exact hxz.ne' (partner_eq_self_of_unique_partner f hf hpartner)

/-- **IMO 2022 Problem 2.** The unique function `f : ℝ⁺ → ℝ⁺` such that every `x ∈ ℝ⁺` has a
unique `y ∈ ℝ⁺` satisfying `x * f y + y * f x ≤ 2` is `f x = 1 / x`. -/
theorem imo2022_p2 (f : {x : ℝ // 0 < x} → {x : ℝ // 0 < x}) :
    (∀ x : {x : ℝ // 0 < x}, ∃! y : {x : ℝ // 0 < x},
      (x : ℝ) * (f y : ℝ) + (y : ℝ) * (f x : ℝ) ≤ 2) ↔
    ∀ x : {x : ℝ // 0 < x}, (f x : ℝ) = 1 / (x : ℝ) := by
  constructor
  · exact eq_inv_of_unique_partner f
  · intro hf x
    simp_rw [hf]
    exact unique_partner_inv x

/-- **IMO 2022 Problem 2 (real-valued formulation).** A function `f : ℝ → ℝ` that is positive on
`(0, ∞)` satisfies `∀ x > 0, ∃! y, 0 < y ∧ x * f y + y * f x ≤ 2` if and only if
`f x = 1 / x` for all `x > 0`. -/
theorem imo2022_p2_real (f : ℝ → ℝ) (hf_pos : ∀ x > 0, 0 < f x) :
    (∀ x > 0, ∃! y, 0 < y ∧ x * f y + y * f x ≤ 2) ↔
    ∀ x > 0, f x = 1 / x := by
  let g : {x : ℝ // 0 < x} → {x : ℝ // 0 < x} := fun x => ⟨f x.1, hf_pos x.1 x.2⟩
  have hequiv :
      (∀ x > 0, ∃! y, 0 < y ∧ x * f y + y * f x ≤ 2) ↔
      (∀ x : {x : ℝ // 0 < x}, ∃! y : {x : ℝ // 0 < x},
        (x : ℝ) * (g y : ℝ) + (y : ℝ) * (g x : ℝ) ≤ 2) := by
    constructor
    · intro h x
      obtain ⟨y, ⟨hy₀, hy⟩, hyu⟩ := h x.1 x.2
      exact ⟨⟨y, hy₀⟩, hy, fun y' hy' => Subtype.ext (hyu y'.1 ⟨y'.2, hy'⟩)⟩
    · intro h x hx
      obtain ⟨y, hy, hyu⟩ := h ⟨x, hx⟩
      refine ⟨y.1, ⟨y.2, hy⟩, fun y' ⟨hy'₀, hy'⟩ => ?_⟩
      exact congrArg Subtype.val (hyu ⟨y', hy'₀⟩ hy')
  have hval :
      (∀ x : {x : ℝ // 0 < x}, (g x : ℝ) = 1 / (x : ℝ)) ↔
      (∀ x > 0, f x = 1 / x) := by
    constructor
    · intro h x hx
      exact h ⟨x, hx⟩
    · intro h x
      exact h x.1 x.2
  exact hequiv.trans ((imo2022_p2 g).trans hval)

end Papers.arxiv_2509_19303

end
