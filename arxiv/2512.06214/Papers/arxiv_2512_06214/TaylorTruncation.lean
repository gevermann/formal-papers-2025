module

/- Source paper attribution (adapted work):
   Title: A Front Fixing Crank-Nicolson Finite Deference for the American Put Options Model
   Creators: Z. I. Ali, M. A. Abebe
   Source: arXiv:2512.06214 (2025-12-05), https://arxiv.org/abs/2512.06214
   Copyright: Copyright © 2025 Z. I. Ali, M. A. Abebe
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Interval.Set.UnorderedInterval

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Difference Taylor Truncation Error Bounds

Lagrange-remainder Taylor expansion lemmas on unordered intervals and finite-difference local
truncation error estimates used in the consistency analysis (Section 4.1) of Z. I. Ali and
M. A. Abebe, *A Front Fixing Crank-Nicolson Finite Deference for the American Put Options Model*
(`arXiv:2512.06214`, `cranck_Minyahil_30_07_2023_Final.tex`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `taylor_order1_uIcc`, `taylor_order2_uIcc`, `taylor_order3_uIcc`: first-, second-, and
  third-order Taylor expansion identities with Lagrange remainder on `uIoo x₀ (x₀ + h)`.
- `centralSecondDiff_sub_iteratedDeriv2_le`: `O(h^2)` central second-difference error bound.
- `centralFirstDiff_sub_deriv_le`: `O(h^2)` central first-difference error bound.
- `forwardDiff_sub_deriv_le`, `backwardDiff_sub_deriv_le`, `timeAvg_sub_eval_le`: `O(h)`
  forward/backward difference and backward time-averaging error bounds.
-/

namespace Papers.arxiv_2512_06214

public section

noncomputable section

open Set

private lemma iteratedDerivWithin_uIcc_left {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f)
    {x₀ h : ℝ} (hh : h ≠ 0) {k : ℕ} (hk : (k : WithTop ℕ∞) ≤ n) :
    iteratedDerivWithin k f (uIcc x₀ (x₀ + h)) x₀ = iteratedDeriv k f x₀ := by
  have hx : x₀ ≠ x₀ + h := fun heq ↦ hh (by linarith)
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
    (hf.contDiffAt.of_le hk) left_mem_uIcc

/-- First-order Taylor expansion with Lagrange remainder on `uIoo x₀ (x₀ + h)`. -/
lemma taylor_order1_uIcc {f : ℝ → ℝ} (x₀ h : ℝ) (hh : h ≠ 0)
    (hf : ContDiff ℝ 2 f) :
    ∃ ξ ∈ uIoo x₀ (x₀ + h),
      f (x₀ + h) - (f x₀ + h * deriv f x₀) = iteratedDeriv 2 f ξ * h ^ 2 / 2 := by
  have hx : x₀ ≠ x₀ + h := fun heq ↦ hh (by linarith)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (x := x₀ + h) (x₀ := x₀) (n := 1) hx
      hf.contDiffOn
  refine ⟨ξ, hξ_mem, ?_⟩
  have hpoly : taylorWithinEval f 1 (uIcc x₀ (x₀ + h)) x₀ (x₀ + h) =
      f x₀ + h * deriv f x₀ := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : iteratedDerivWithin 0 f (uIcc x₀ (x₀ + h)) x₀ = f x₀ := by
      simp [iteratedDerivWithin_zero]
    have h1 : iteratedDerivWithin 1 f (uIcc x₀ (x₀ + h)) x₀ = deriv f x₀ := by
      rw [iteratedDerivWithin_uIcc_left hf hh (by norm_num), iteratedDeriv_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, smul_eq_mul, h0,
      Nat.factorial_one, pow_one, h1]
    have hsub : x₀ + h - x₀ = h := by ring
    rw [hsub]; ring
  rw [hpoly] at hξ_eq
  have hsub : x₀ + h - x₀ = h := by ring
  rw [hξ_eq, hsub]
  have hfact2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hfact2]

/-- Second-order Taylor expansion with Lagrange remainder on `uIoo x₀ (x₀ + h)`. -/
lemma taylor_order2_uIcc {f : ℝ → ℝ} (x₀ h : ℝ) (hh : h ≠ 0)
    (hf : ContDiff ℝ 3 f) :
    ∃ ξ ∈ uIoo x₀ (x₀ + h),
      f (x₀ + h) - (f x₀ + h * deriv f x₀ + (h ^ 2 / 2) * iteratedDeriv 2 f x₀) =
        iteratedDeriv 3 f ξ * h ^ 3 / 6 := by
  have hx : x₀ ≠ x₀ + h := fun heq ↦ hh (by linarith)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (x := x₀ + h) (x₀ := x₀) (n := 2) hx
      hf.contDiffOn
  refine ⟨ξ, hξ_mem, ?_⟩
  have hpoly : taylorWithinEval f 2 (uIcc x₀ (x₀ + h)) x₀ (x₀ + h) =
      f x₀ + h * deriv f x₀ + (h ^ 2 / 2) * iteratedDeriv 2 f x₀ := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : iteratedDerivWithin 0 f (uIcc x₀ (x₀ + h)) x₀ = f x₀ := by
      simp [iteratedDerivWithin_zero]
    have h1 : iteratedDerivWithin 1 f (uIcc x₀ (x₀ + h)) x₀ = deriv f x₀ := by
      rw [iteratedDerivWithin_uIcc_left hf hh (by norm_num), iteratedDeriv_one]
    have h2 : iteratedDerivWithin 2 f (uIcc x₀ (x₀ + h)) x₀ = iteratedDeriv 2 f x₀ :=
      iteratedDerivWithin_uIcc_left hf hh (by norm_num)
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, smul_eq_mul, h0,
      Nat.factorial_one, pow_one, h1, Nat.factorial_two, Nat.cast_ofNat, h2]
    have hsub : x₀ + h - x₀ = h := by ring
    rw [hsub]; ring
  rw [hpoly] at hξ_eq
  have hsub : x₀ + h - x₀ = h := by ring
  rw [hξ_eq, hsub]
  have hfact : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfact]

/-- Third-order Taylor expansion with Lagrange remainder on `uIoo x₀ (x₀ + h)`. -/
lemma taylor_order3_uIcc {f : ℝ → ℝ} (x₀ h : ℝ) (hh : h ≠ 0)
    (hf : ContDiff ℝ 4 f) :
    ∃ ξ ∈ uIoo x₀ (x₀ + h),
      f (x₀ + h) -
          (f x₀ + h * deriv f x₀ + (h ^ 2 / 2) * iteratedDeriv 2 f x₀ +
            (h ^ 3 / 6) * iteratedDeriv 3 f x₀) =
        iteratedDeriv 4 f ξ * h ^ 4 / 24 := by
  have hx : x₀ ≠ x₀ + h := fun heq ↦ hh (by linarith)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (x := x₀ + h) (x₀ := x₀) (n := 3) hx
      hf.contDiffOn
  refine ⟨ξ, hξ_mem, ?_⟩
  have hpoly : taylorWithinEval f 3 (uIcc x₀ (x₀ + h)) x₀ (x₀ + h) =
      f x₀ + h * deriv f x₀ + (h ^ 2 / 2) * iteratedDeriv 2 f x₀ +
        (h ^ 3 / 6) * iteratedDeriv 3 f x₀ := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have h0 : iteratedDerivWithin 0 f (uIcc x₀ (x₀ + h)) x₀ = f x₀ := by
      simp [iteratedDerivWithin_zero]
    have h1 : iteratedDerivWithin 1 f (uIcc x₀ (x₀ + h)) x₀ = deriv f x₀ := by
      rw [iteratedDerivWithin_uIcc_left hf hh (by norm_num), iteratedDeriv_one]
    have h2 : iteratedDerivWithin 2 f (uIcc x₀ (x₀ + h)) x₀ = iteratedDeriv 2 f x₀ :=
      iteratedDerivWithin_uIcc_left hf hh (by norm_num)
    have h3 : iteratedDerivWithin 3 f (uIcc x₀ (x₀ + h)) x₀ = iteratedDeriv 3 f x₀ :=
      iteratedDerivWithin_uIcc_left hf hh (by norm_num)
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, smul_eq_mul, h0,
      Nat.factorial_one, pow_one, h1, Nat.factorial_two, Nat.cast_ofNat, h2, h3]
    have hsub : x₀ + h - x₀ = h := by ring
    have hfact3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hsub, hfact3]; ring
  rw [hpoly] at hξ_eq
  have hsub : x₀ + h - x₀ = h := by ring
  rw [hξ_eq, hsub]
  have hfact4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfact4]

/-- **Second-order central second-difference error bound**: for `h > 0` and `f ∈ C^4` with
`|f''''(ξ)| ≤ M₄` on `[x - h, x + h]`,
`|(f (x + h) - 2 * f x + f (x - h)) / h ^ 2 - iteratedDeriv 2 f x| ≤ (M₄ / 12) * h ^ 2`. -/
theorem centralSecondDiff_sub_iteratedDeriv2_le {f : ℝ → ℝ} {x h M₄ : ℝ}
    (hh : 0 < h) (hf : ContDiff ℝ 4 f)
    (hM₄ : ∀ ξ ∈ Icc (x - h) (x + h), |iteratedDeriv 4 f ξ| ≤ M₄) :
    |(f (x + h) - 2 * f x + f (x - h)) / h ^ 2 - iteratedDeriv 2 f x| ≤ (M₄ / 12) * h ^ 2 := by
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := taylor_order3_uIcc x h hh.ne' hf
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := taylor_order3_uIcc x (-h) (neg_ne_zero.mpr hh.ne') hf
  have hξ₁_icc : ξ₁ ∈ Icc (x - h) (x + h) := by
    rw [uIoo_of_le (by linarith)] at hξ₁_mem
    exact ⟨by linarith [hξ₁_mem.1], by linarith [hξ₁_mem.2]⟩
  have hξ₂_icc : ξ₂ ∈ Icc (x - h) (x + h) := by
    have hx_sub : x + -h ≤ x := by linarith
    rw [uIoo_comm, uIoo_of_le hx_sub] at hξ₂_mem
    exact ⟨by linarith [hξ₂_mem.1], by linarith [hξ₂_mem.2]⟩
  have hxm : x + -h = x - h := by ring
  rw [hxm] at hξ₂_eq
  have hdiff : (f (x + h) - 2 * f x + f (x - h)) / h ^ 2 - iteratedDeriv 2 f x =
      (iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂) * h ^ 2 / 24 := by
    have h1 : f (x + h) =
        f x + h * deriv f x + (h ^ 2 / 2) * iteratedDeriv 2 f x +
          (h ^ 3 / 6) * iteratedDeriv 3 f x +
          iteratedDeriv 4 f ξ₁ * h ^ 4 / 24 := by linarith
    have h2 : f (x - h) =
        f x + (-h) * deriv f x + ((-h) ^ 2 / 2) * iteratedDeriv 2 f x +
          ((-h) ^ 3 / 6) * iteratedDeriv 3 f x +
          iteratedDeriv 4 f ξ₂ * (-h) ^ 4 / 24 := by linarith
    rw [h1, h2]
    field_simp [hh.ne']
    ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hh),
    abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  have hb : |iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂| ≤ 2 * M₄ :=
    (abs_add_le _ _).trans (by linarith [hM₄ ξ₁ hξ₁_icc, hM₄ ξ₂ hξ₂_icc])
  have hmul : |iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂| * h ^ 2 ≤ (2 * M₄) * h ^ 2 :=
    mul_le_mul_of_nonneg_right hb (sq_nonneg h)
  linarith

/-- **Second-order central first-difference error bound**: for `h > 0` and `f ∈ C^3` with
`|f'''(ξ)| ≤ M₃` on `[x - h, x + h]`,
`|(f (x + h) - f (x - h)) / (2 * h) - deriv f x| ≤ (M₃ / 6) * h ^ 2`. -/
theorem centralFirstDiff_sub_deriv_le {f : ℝ → ℝ} {x h M₃ : ℝ}
    (hh : 0 < h) (hf : ContDiff ℝ 3 f)
    (hM₃ : ∀ ξ ∈ Icc (x - h) (x + h), |iteratedDeriv 3 f ξ| ≤ M₃) :
    |(f (x + h) - f (x - h)) / (2 * h) - deriv f x| ≤ (M₃ / 6) * h ^ 2 := by
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := taylor_order2_uIcc x h hh.ne' hf
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := taylor_order2_uIcc x (-h) (neg_ne_zero.mpr hh.ne') hf
  have hξ₁_icc : ξ₁ ∈ Icc (x - h) (x + h) := by
    rw [uIoo_of_le (by linarith)] at hξ₁_mem
    exact ⟨by linarith [hξ₁_mem.1], by linarith [hξ₁_mem.2]⟩
  have hξ₂_icc : ξ₂ ∈ Icc (x - h) (x + h) := by
    have hx_sub : x + -h ≤ x := by linarith
    rw [uIoo_comm, uIoo_of_le hx_sub] at hξ₂_mem
    exact ⟨by linarith [hξ₂_mem.1], by linarith [hξ₂_mem.2]⟩
  have hxm : x + -h = x - h := by ring
  rw [hxm] at hξ₂_eq
  have hdiff : (f (x + h) - f (x - h)) / (2 * h) - deriv f x =
      (iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂) * h ^ 2 / 12 := by
    have h1 : f (x + h) =
        f x + h * deriv f x + (h ^ 2 / 2) * iteratedDeriv 2 f x +
          iteratedDeriv 3 f ξ₁ * h ^ 3 / 6 := by linarith
    have h2 : f (x - h) =
        f x + (-h) * deriv f x + ((-h) ^ 2 / 2) * iteratedDeriv 2 f x +
          iteratedDeriv 3 f ξ₂ * (-h) ^ 3 / 6 := by linarith
    rw [h1, h2]
    field_simp [hh.ne']
    ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hh),
    abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  have hb : |iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂| ≤ 2 * M₃ :=
    (abs_add_le _ _).trans (by linarith [hM₃ ξ₁ hξ₁_icc, hM₃ ξ₂ hξ₂_icc])
  have hmul : |iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂| * h ^ 2 ≤ (2 * M₃) * h ^ 2 :=
    mul_le_mul_of_nonneg_right hb (sq_nonneg h)
  linarith

/-- **First-order forward difference error bound**: for `h > 0` and `f ∈ C^2` with
`|f''(ξ)| ≤ M₂` on `[x, x + h]`,
`|(f (x + h) - f x) / h - deriv f x| ≤ (M₂ / 2) * h`. -/
theorem forwardDiff_sub_deriv_le {f : ℝ → ℝ} {x h M₂ : ℝ}
    (hh : 0 < h) (hf : ContDiff ℝ 2 f)
    (hM₂ : ∀ ξ ∈ Icc x (x + h), |iteratedDeriv 2 f ξ| ≤ M₂) :
    |(f (x + h) - f x) / h - deriv f x| ≤ (M₂ / 2) * h := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_order1_uIcc x h hh.ne' hf
  have hξ_icc : ξ ∈ Icc x (x + h) := by
    rw [uIoo_of_le (by linarith)] at hξ_mem
    exact ⟨hξ_mem.1.le, hξ_mem.2.le⟩
  have hdiff : (f (x + h) - f x) / h - deriv f x = iteratedDeriv 2 f ξ * h / 2 := by
    have h1 : f (x + h) = f x + h * deriv f x + iteratedDeriv 2 f ξ * h ^ 2 / 2 := by linarith
    rw [h1]
    field_simp [hh.ne']
    ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos hh, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmul : |iteratedDeriv 2 f ξ| * h ≤ M₂ * h := mul_le_mul_of_nonneg_right (hM₂ ξ hξ_icc) hh.le
  linarith

/-- **First-order backward difference error bound**: for `h > 0` and `f ∈ C^2` with
`|f''(ξ)| ≤ M₂` on `[x - h, x]`,
`|(f x - f (x - h)) / h - deriv f x| ≤ (M₂ / 2) * h`. -/
theorem backwardDiff_sub_deriv_le {f : ℝ → ℝ} {x h M₂ : ℝ}
    (hh : 0 < h) (hf : ContDiff ℝ 2 f)
    (hM₂ : ∀ ξ ∈ Icc (x - h) x, |iteratedDeriv 2 f ξ| ≤ M₂) :
    |(f x - f (x - h)) / h - deriv f x| ≤ (M₂ / 2) * h := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_order1_uIcc x (-h) (neg_ne_zero.mpr hh.ne') hf
  have hξ_icc : ξ ∈ Icc (x - h) x := by
    have hx_sub : x + -h ≤ x := by linarith
    rw [uIoo_comm, uIoo_of_le hx_sub] at hξ_mem
    exact ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩
  have hxm : x + -h = x - h := by ring
  rw [hxm] at hξ_eq
  have hdiff : (f x - f (x - h)) / h - deriv f x = -(iteratedDeriv 2 f ξ * h / 2) := by
    have h1 : f (x - h) = f x + (-h) * deriv f x + iteratedDeriv 2 f ξ * (-h) ^ 2 / 2 := by
      linarith
    rw [h1]
    field_simp [hh.ne']
    ring
  rw [hdiff, abs_neg, abs_div, abs_mul, abs_of_pos hh, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmul : |iteratedDeriv 2 f ξ| * h ≤ M₂ * h := mul_le_mul_of_nonneg_right (hM₂ ξ hξ_icc) hh.le
  linarith

/-- First-order backward evaluation bound `|(f x + f (x - h)) / 2 - f x| ≤ (M₁ / 2) * h`. -/
theorem timeAvg_sub_eval_le {f : ℝ → ℝ} {x h M₁ : ℝ}
    (hh : 0 < h) (hf : ContDiff ℝ 1 f)
    (hM₁ : ∀ ξ ∈ Icc (x - h) x, |deriv f ξ| ≤ M₁) :
    |(f x + f (x - h)) / 2 - f x| ≤ (M₁ / 2) * h := by
  have hlt : x - h < x := by linarith
  have hc : ContinuousOn f (Icc (x - h) x) := hf.continuous.continuousOn
  have hd : ∀ ξ ∈ Ioo (x - h) x, HasDerivAt f (deriv f ξ) ξ := fun ξ _ ↦
    (hf.differentiable (by norm_num) ξ).hasDerivAt
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt hc hd
  have hsub : x - (x - h) = h := by ring
  rw [hsub] at hξ_eq
  have hdiff : (f x + f (x - h)) / 2 - f x = -(deriv f ξ * h / 2) := by
    have h1 : f x - f (x - h) = deriv f ξ * h := by
      rw [eq_div_iff hh.ne'] at hξ_eq
      exact hξ_eq.symm
    linarith
  rw [hdiff, abs_neg, abs_div, abs_mul, abs_of_pos hh, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmul : |deriv f ξ| * h ≤ M₁ * h :=
    mul_le_mul_of_nonneg_right (hM₁ ξ ⟨hξ_mem.1.le, hξ_mem.2.le⟩) hh.le
  linarith

end

end

end Papers.arxiv_2512_06214
