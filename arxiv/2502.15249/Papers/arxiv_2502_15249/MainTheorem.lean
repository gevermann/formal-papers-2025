module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Three-parameter
   generalizations of formulas due to Guillera", arXiv:2502.15249,
   https://arxiv.org/abs/2502.15249, DOI: https://doi.org/10.1007/s11139-026-01417-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15249.WilfTelescoping

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Proof of Theorem 1 and Guillera's 2011 Identity

This module establishes the single-acceleration theorem of Campbell (`arXiv:2502.15249`,
Section 3): iterating the Wilf--Zeilberger recursion `f(a, b, n) = r₁(a, b, n) + r₂(a, n) *
f(a, b, n + 1)` matches the inhomogeneous terms to `thm1Term a b n j`, proves summability of
`thm1Term a b n` and vanishing of the product remainder, and specializes the result to
Guillera's 2011 identity (`main.tex:575-589`).

## Main declarations

* `Papers.arxiv_2502_15249.r₁_eq_thm1Term_zero`
* `Papers.arxiv_2502_15249.r₂_mul_thm1Term`
* `Papers.arxiv_2502_15249.summable_thm1Term`
* `Papers.arxiv_2502_15249.hasSum_thm1Term`
* `Papers.arxiv_2502_15249.mainTheorem`
* `Papers.arxiv_2502_15249.guillera2011_identity8`

## Source correspondence

* `main.tex` (`arXiv:2502.15249`):
  - Section 3 (`L412-455`): `r₁_eq_thm1Term_zero`, `r₂_mul_thm1Term`,
    `summable_thm1Term`, `hasSum_thm1Term`, `mainTheorem`.
  - Section 3 (`L575-589`): `guillera2011_identity8`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_15249

open Asymptotics Filter
open scoped Topology

private lemma gamma_add_nat_ne_zero {x : ℝ} (hx : Real.Gamma x ≠ 0) (k : ℕ) :
    Real.Gamma (x + (k : ℝ)) ≠ 0 := by
  intro h
  rw [Real.Gamma_eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  apply hx
  rw [Real.Gamma_eq_zero_iff]
  refine ⟨m + k, ?_⟩
  push_cast
  linarith

private lemma gamma_ratio_isEquivalent (s₁ s₂ : ℝ) :
    (fun k : ℕ ↦ Real.Gamma ((k : ℝ) + 1 + s₁) / Real.Gamma ((k : ℝ) + 1 + s₂)) ~[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (s₁ - s₂) := by
  have h1 := Real.isEquivalent_Gamma_natCast_add_one_add s₁
  have h2 := Real.isEquivalent_Gamma_natCast_add_one_add s₂
  refine (h1.div h2).congr_right ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfac : ((Nat.factorial k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [Pi.div_apply, mul_div_mul_right _ _ hfac, ← Real.rpow_sub hk_pos]

private lemma r₁_thm1_alg (B x₁ x₂ x₃ Q : ℝ)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0) :
    -(B * (x₃ ^ 4 * Q)) / (2 * (-x₂) * x₃ ^ 4) =
      1 * ((x₁⁻¹) ^ 5 / ((x₂ / 2)⁻¹ * (x₃⁻¹) ^ 4)) * B *
        (x₁ ^ 5 / (x₂ * x₂ * x₃ ^ 4) * Q) := by
  field_simp

private lemma Q_zero_alg (a b n : ℝ) :
    10 * a ^ 2 - 8 * a * b - 8 * a * 0 - 14 * a * n - 6 * a +
      2 * b ^ 2 + 4 * b * 0 + 6 * b * n + 2 * b +
      2 * 0 ^ 2 + 6 * 0 * n + 2 * 0 + 5 * n ^ 2 + 4 * n + 1 =
      10 * a ^ 2 - 8 * a * b - 14 * a * 0 - 14 * a * n - 6 * a +
        2 * b ^ 2 + 6 * b * 0 + 6 * b * n + 2 * b +
        5 * 0 ^ 2 + 10 * 0 * n + 4 * 0 + 5 * n ^ 2 + 4 * n + 1 := by
  ring

/-- Base-term identification `r₁(a, b, n) = thm1Term(a, b, n, 0)` (`main.tex:449-454`). -/
theorem r₁_eq_thm1Term_zero {a b n : ℝ} (ha : a < (2 * n + 1) / 4)
    (hGna : Real.Gamma (1 + n - a) ≠ 0) :
    r₁ a b n = thm1Term a b n 0 := by
  have hx₁ : n - 2 * a + 1 ≠ 0 := by linarith
  have hx₂ : 2 * n - 4 * a + 1 ≠ 0 := by linarith
  have hx₃ : 1 + n - a ≠ 0 := fun h0 ↦ hGna (by rw [h0, Real.Gamma_zero])
  have hG1 : Real.Gamma (n - 2 * a + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (n - 2 * a + 3 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG3 : Real.Gamma (n - a + 2) ≠ 0 := by
    simpa [show n - a + 2 = (1 + n - a) + (1 : ℕ) by push_cast; ring] using
      gamma_add_nat_ne_zero hGna 1
  rw [r₁_def, G_eq, p₂_def, thm1Term_eq, Rcal_def]
  simp only [Nat.cast_zero, pow_zero, zero_sub]
  rw [pochhammer_neg_one hG1, pochhammer_neg_one hG2, pochhammer_neg_one hG3]
  have h0_1 : (0 : ℝ) + b = b := zero_add b
  have h0_2 : n - a + 0 + 1 = 1 + n - a := by ring
  have h0_3 : n - 2 * a + 2 - 1 = n - 2 * a + 1 := by ring
  have h0_4 : n - 2 * a + 3 / 2 - 1 = (2 * n - 4 * a + 1) / 2 := by ring
  have h0_5 : n - a + 2 - 1 = 1 + n - a := by ring
  have h0_6 : (a - n - 1) ^ 4 = (1 + n - a) ^ 4 := by ring
  have h0_7 : 4 * a - 2 * n - 1 = -(2 * n - 4 * a + 1) := by ring
  have h0_8 : n - a + 1 = 1 + n - a := by ring
  have h0_9 : 2 * n - 4 * a + 2 * (0 : ℝ) + 1 = 2 * n - 4 * a + 1 := by ring
  rw [h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h0_7, h0_8, h0_9, Q_zero_alg]
  exact r₁_thm1_alg ((pochhammer a b) ^ 4 / (pochhammer (1 + n - a) b) ^ 4)
    (n - 2 * a + 1) (2 * n - 4 * a + 1) (1 + n - a) _ hx₁ hx₂ hx₃

private lemma r₂_thm1_alg (w B P₁ P₂ P₃ Q x₁ x₂ x₃ y₁ y₂ y₃ z : ℝ)
    (hP₂ : P₂ ≠ 0) (hP₃ : P₃ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0) (hz : z ≠ 0) :
    (-(-x₁) ^ 5 / (2 * (-x₂) * (-x₃) ^ 4)) *
        (w * (P₁ ^ 5 / (P₂ * P₃ ^ 4)) * B * (y₁ ^ 5 / (y₂ * z * y₃ ^ 4) * Q)) =
      w * (-1 / 4 : ℝ) * ((y₁ * P₁) ^ 5 / ((y₂ / 2 * P₂) * (y₃ * P₃) ^ 4)) * B *
        (x₁ ^ 5 / (x₂ * z * x₃ ^ 4) * Q) := by
  field_simp
  ring

private lemma Q_shift_alg (a b n jr : ℝ) :
    10 * a ^ 2 - 8 * a * b - 14 * a * jr - 14 * a * (n + 1) - 6 * a +
      2 * b ^ 2 + 6 * b * jr + 6 * b * (n + 1) + 2 * b +
      5 * jr ^ 2 + 10 * jr * (n + 1) + 4 * jr + 5 * (n + 1) ^ 2 + 4 * (n + 1) + 1 =
      10 * a ^ 2 - 8 * a * b - 14 * a * (jr + 1) - 14 * a * n - 6 * a +
        2 * b ^ 2 + 6 * b * (jr + 1) + 6 * b * n + 2 * b +
        5 * (jr + 1) ^ 2 + 10 * (jr + 1) * n + 4 * (jr + 1) + 5 * n ^ 2 + 4 * n + 1 := by
  ring

/-- Shift relation `r₂(a, n) * thm1Term(a, b, n + 1, j) = thm1Term(a, b, n, j + 1)`
(`main.tex:450-454`). -/
theorem r₂_mul_thm1Term {a b n : ℝ} (ha : a < (2 * n + 1) / 4)
    (hGna : Real.Gamma (1 + n - a) ≠ 0) (j : ℕ) :
    r₂ a n * thm1Term a b (n + 1) j = thm1Term a b n (j + 1) := by
  have hx₂ : 2 * n - 4 * a + 1 ≠ 0 := by linarith
  have hx₃ : n - a + 1 ≠ 0 := fun h0 ↦
    hGna (by rw [show 1 + n - a = n - a + 1 by ring, h0, Real.Gamma_zero])
  have hy₂ : 2 * n - 4 * a + 3 ≠ 0 := by linarith
  have hy₃ : n - a + 2 ≠ 0 := by
    intro h0
    have heq : 1 + n - a = -((1 : ℕ) : ℝ) := by push_cast; linarith
    exact hGna (heq ▸ Real.Gamma_neg_nat_eq_zero 1)
  have hz : 2 * n - 4 * a + 2 * (j : ℝ) + 3 ≠ 0 := by
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hP₂ : pochhammer (n - 2 * a + 5 / 2) ((j : ℝ) - 1) ≠ 0 := by
    refine (pochhammer_pos (by linarith) ?_).ne'
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hP₃ : pochhammer (n - a + 3) ((j : ℝ) - 1) ≠ 0 := by
    refine pochhammer_ne_zero ?_ ?_
    · simpa [show n - a + 3 = (1 + n - a) + (2 : ℕ) by push_cast; ring] using
        gamma_add_nat_ne_zero hGna 2
    · simpa [show n - a + 3 + ((j : ℝ) - 1) = (1 + n - a) + ((j + 1 : ℕ) : ℝ) by
        push_cast; ring] using gamma_add_nat_ne_zero hGna (j + 1)
  rw [r₂_def, p₁_def, p₂_def, thm1Term_eq, thm1Term_eq, Rcal_def, Rcal_def]
  have h_e1 : (n + 1) - 2 * a + 2 = (n - 2 * a + 2) + 1 := by ring
  have h_e2 : (n + 1) - 2 * a + 3 / 2 = (n - 2 * a + 3 / 2) + 1 := by ring
  have h_e3 : (n + 1) - a + 2 = (n - a + 2) + 1 := by ring
  have h_e4 : (n + 1) - a + (j : ℝ) + 1 = n - a + ((j + 1 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have h_e5 : ((j + 1 : ℕ) : ℝ) - 1 = ((j : ℝ) - 1) + 1 := by push_cast; ring
  have h_p1 : pochhammer (n - 2 * a + 2) (((j : ℝ) - 1) + 1) =
      (n - 2 * a + 2) * pochhammer (n - 2 * a + 3) ((j : ℝ) - 1) := by
    simpa [show (n - 2 * a + 2) + 1 = n - 2 * a + 3 by ring] using
      pochhammer_add_one_left (n - 2 * a + 2) ((j : ℝ) - 1)
  have h_p2 : pochhammer (n - 2 * a + 3 / 2) (((j : ℝ) - 1) + 1) =
      (n - 2 * a + 3 / 2) * pochhammer (n - 2 * a + 5 / 2) ((j : ℝ) - 1) := by
    simpa [show (n - 2 * a + 3 / 2) + 1 = n - 2 * a + 5 / 2 by ring] using
      pochhammer_add_one_left (n - 2 * a + 3 / 2) ((j : ℝ) - 1)
  have h_p3 : pochhammer (n - a + 2) (((j : ℝ) - 1) + 1) =
      (n - a + 2) * pochhammer (n - a + 3) ((j : ℝ) - 1) := by
    simpa [show (n - a + 2) + 1 = n - a + 3 by ring] using
      pochhammer_add_one_left (n - a + 2) ((j : ℝ) - 1)
  rw [h_e1, h_e2, h_e3, h_e4, h_e5, pow_succ, h_p1, h_p2, h_p3]
  have h_a1 : (n - 2 * a + 2) + 1 = n - 2 * a + 3 := by ring
  have h_a2 : (n - 2 * a + 3 / 2) + 1 = n - 2 * a + 5 / 2 := by ring
  have h_a3 : (n - a + 2) + 1 = n - a + 3 := by ring
  have h_a4 : 2 * a - n - 1 = -(n - 2 * a + 1) := by ring
  have h_a5 : 4 * a - 2 * n - 1 = -(2 * n - 4 * a + 1) := by ring
  have h_a6 : a - n - 1 = -(n - a + 1) := by ring
  have h_a7 : (n + 1) - 2 * a + 1 = n - 2 * a + 2 := by ring
  have h_a8 : 2 * (n + 1) - 4 * a + 1 = 2 * n - 4 * a + 3 := by ring
  have h_a9 : 2 * (n + 1) - 4 * a + 2 * (j : ℝ) + 1 = 2 * n - 4 * a + 2 * (j : ℝ) + 3 := by
    ring
  have h_a10 : (n + 1) - a + 1 = n - a + 2 := by ring
  have h_a11 : 2 * n - 4 * a + 2 * ((j + 1 : ℕ) : ℝ) + 1 =
      2 * n - 4 * a + 2 * (j : ℝ) + 3 := by push_cast; ring
  have h_a12 : n - 2 * a + 3 / 2 = (2 * n - 4 * a + 3) / 2 := by ring
  rw [h_a1, h_a2, h_a3, h_a4, h_a5, h_a6, h_a7, h_a8, h_a9, h_a10, h_a11, h_a12]
  rw [show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; ring, Q_shift_alg]
  exact r₂_thm1_alg _ _ _ _ _ _ _ _ _ _ _ _ _ hP₂ hP₃ hx₂ hx₃ hy₂ hy₃ hz

private lemma rcal_isBigO (a b n : ℝ) (ha : a < (2 * n + 1) / 4) :
    (fun j : ℕ ↦ Rcal a b n j) =O[atTop] fun j : ℕ ↦ (j : ℝ) ^ (2 : ℝ) := by
  have h1 : (fun j : ℕ ↦ (j : ℝ)) =O[atTop] fun j : ℕ ↦ (j : ℝ) ^ (2 : ℝ) := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    simpa using show (j : ℝ) ^ (1 : ℝ) ≤ (j : ℝ) ^ (2 : ℝ) from
      Real.rpow_le_rpow_of_exponent_le hj1 (by norm_num)
  have h0 : (fun _ : ℕ ↦ (1 : ℝ)) =O[atTop] fun j : ℕ ↦ (j : ℝ) ^ (2 : ℝ) := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    rw [norm_one, Real.norm_of_nonneg (by positivity), one_mul]
    exact Real.one_le_rpow hj1 (by norm_num)
  have h2 : (fun j : ℕ ↦ (j : ℝ) ^ 2) =O[atTop] fun j : ℕ ↦ (j : ℝ) ^ (2 : ℝ) := by
    refine (isBigO_refl _ _).congr' EventuallyEq.rfl ?_
    filter_upwards with j
    exact (Real.rpow_natCast (j : ℝ) 2).symm
  have hquad : (fun j : ℕ ↦
      10 * a ^ 2 - 8 * a * b - 14 * a * (j : ℝ) - 14 * a * n - 6 * a +
        2 * b ^ 2 + 6 * b * (j : ℝ) + 6 * b * n + 2 * b +
        5 * (j : ℝ) ^ 2 + 10 * (j : ℝ) * n + 4 * (j : ℝ) + 5 * n ^ 2 + 4 * n + 1) =O[atTop]
      fun j : ℕ ↦ (j : ℝ) ^ (2 : ℝ) := by
    have hc : (fun _ : ℕ ↦ 10 * a ^ 2 - 8 * a * b - 14 * a * n - 6 * a + 2 * b ^ 2 +
        6 * b * n + 2 * b + 5 * n ^ 2 + 4 * n + 1) =O[atTop] fun j : ℕ ↦ (j : ℝ) ^ (2 : ℝ) := by
      simpa [mul_one] using h0.const_mul_left _
    refine (((h2.const_mul_left 5).add (h1.const_mul_left
      (-14 * a + 6 * b + 10 * n + 4))).add hc).congr' ?_ EventuallyEq.rfl
    filter_upwards with j
    ring
  have hinv : (fun j : ℕ ↦ (2 * n - 4 * a + 2 * (j : ℝ) + 1)⁻¹) =O[atTop]
      fun _ : ℕ ↦ (1 : ℝ) := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hpos : 0 < 2 * n - 4 * a + 2 * (j : ℝ) + 1 := by linarith
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), norm_one, one_mul]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hprod := (hinv.mul hquad).const_mul_left
    ((n - 2 * a + 1) ^ 5 / ((2 * n - 4 * a + 1) * (n - a + 1) ^ 4))
  refine hprod.congr' ?_ ?_
  · filter_upwards with j
    rw [Rcal_def]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · filter_upwards with j; exact one_mul _

private lemma thm1Term_pow_mul_isBigO (D : ℕ) :
    (fun j : ℕ ↦ (1 / 4 : ℝ) ^ j * (j : ℝ) ^ D) =O[atTop] fun j : ℕ ↦ (1 / 2 : ℝ) ^ j := by
  have hbound : (fun j : ℕ ↦ (j : ℝ) ^ D / (2 : ℝ) ^ j) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
    (tendsto_pow_const_div_const_pow_of_one_lt D (by norm_num : (1 : ℝ) < 2)).isBigO_one ℝ
  refine (hbound.mul (isBigO_refl (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) atTop)).congr' ?_ ?_
  · filter_upwards with j
    rw [div_eq_mul_inv, ← inv_pow, show ((2 : ℝ)⁻¹) = (1 / 2 : ℝ) by norm_num, mul_assoc,
      ← mul_pow, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num, mul_comm]
  · filter_upwards with j; exact one_mul _

/-- Summability of the accelerated series `thm1Term a b n` for `a < (2 * n + 1) / 4` and
`Γ(1 + n - a) ≠ 0` (`main.tex:420-432`). -/
theorem summable_thm1Term {a b n : ℝ} (ha : a < (2 * n + 1) / 4)
    (hGna : Real.Gamma (1 + n - a) ≠ 0) :
    Summable (thm1Term a b n) := by
  have hG1 : Real.Gamma (n - 2 * a + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (n - 2 * a + 3 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG3 : Real.Gamma (n - a + 2) ≠ 0 := by
    simpa [show n - a + 2 = (1 + n - a) + (1 : ℕ) by push_cast; ring] using
      gamma_add_nat_ne_zero hGna 1
  have hr1 : (fun j : ℕ ↦
      Real.Gamma ((j : ℝ) + 1 + (n - 2 * a)) /
        Real.Gamma ((j : ℝ) + 1 + (n - 2 * a - 1 / 2))) =O[atTop]
      fun j : ℕ ↦ (j : ℝ) ^ (1 / 2 : ℝ) := by
    simpa [show n - 2 * a - (n - 2 * a - 1 / 2) = (1 / 2 : ℝ) by ring] using
      (gamma_ratio_isEquivalent (n - 2 * a) (n - 2 * a - 1 / 2)).isBigO
  have hr2 : (fun j : ℕ ↦
      (Real.Gamma ((j : ℝ) + 1 + (n - 2 * a)) /
        Real.Gamma ((j : ℝ) + 1 + (n - a))) ^ 4) =O[atTop]
      fun j : ℕ ↦ ((j : ℝ) ^ (-a)) ^ 4 := by
    simpa [show n - 2 * a - (n - a) = -a by ring] using
      (gamma_ratio_isEquivalent (n - 2 * a) (n - a)).isBigO.pow 4
  have hr3 : (fun j : ℕ ↦
      (Real.Gamma ((j : ℝ) + 1 + (n - a)) /
        Real.Gamma ((j : ℝ) + 1 + (n - a + b))) ^ 4) =O[atTop]
      fun j : ℕ ↦ ((j : ℝ) ^ (-b)) ^ 4 := by
    simpa [show n - a - (n - a + b) = -b by ring] using
      (gamma_ratio_isEquivalent (n - a) (n - a + b)).isBigO.pow 4
  have hC : (fun j : ℕ ↦
      ((Real.Gamma (n - 2 * a + 3 / 2) * Real.Gamma (n - a + 2) ^ 4 /
          Real.Gamma (n - 2 * a + 2) ^ 5) * (pochhammer a b) ^ 4) *
        (Real.Gamma ((j : ℝ) + 1 + (n - 2 * a)) /
          Real.Gamma ((j : ℝ) + 1 + (n - 2 * a - 1 / 2)) *
        (Real.Gamma ((j : ℝ) + 1 + (n - 2 * a)) /
          Real.Gamma ((j : ℝ) + 1 + (n - a))) ^ 4 *
        (Real.Gamma ((j : ℝ) + 1 + (n - a)) /
          Real.Gamma ((j : ℝ) + 1 + (n - a + b))) ^ 4 * Rcal a b n j)) =O[atTop]
      fun j : ℕ ↦
        (j : ℝ) ^ (1 / 2 : ℝ) * ((j : ℝ) ^ (-a)) ^ 4 * ((j : ℝ) ^ (-b)) ^ 4 *
          (j : ℝ) ^ (2 : ℝ) :=
    (((hr1.mul hr2).mul hr3).mul (rcal_isBigO a b n ha)).const_mul_left _
  obtain ⟨J₁, hJ₁⟩ := exists_nat_gt (-(n - a) - 1)
  obtain ⟨J₂, hJ₂⟩ := exists_nat_gt (-(n - a + b) - 1)
  have h_ev : (fun j : ℕ ↦ thm1Term a b n j) =ᶠ[atTop] fun j : ℕ ↦
      (-1 / 4 : ℝ) ^ j *
        (((Real.Gamma (n - 2 * a + 3 / 2) * Real.Gamma (n - a + 2) ^ 4 /
            Real.Gamma (n - 2 * a + 2) ^ 5) * (pochhammer a b) ^ 4) *
          (Real.Gamma ((j : ℝ) + 1 + (n - 2 * a)) /
            Real.Gamma ((j : ℝ) + 1 + (n - 2 * a - 1 / 2)) *
          (Real.Gamma ((j : ℝ) + 1 + (n - 2 * a)) /
            Real.Gamma ((j : ℝ) + 1 + (n - a))) ^ 4 *
          (Real.Gamma ((j : ℝ) + 1 + (n - a)) /
            Real.Gamma ((j : ℝ) + 1 + (n - a + b))) ^ 4 * Rcal a b n j)) := by
    filter_upwards [eventually_ge_atTop (max J₁ J₂)] with j hj
    have hj1 : J₁ ≤ j := le_trans (le_max_left _ _) hj
    have hj2 : J₂ ≤ j := le_trans (le_max_right _ _) hj
    have hGa_pos : 0 < Real.Gamma ((j : ℝ) + 1 + (n - a)) := by
      refine Real.Gamma_pos_of_pos ?_
      have : (J₁ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      linarith
    have hGb_pos : 0 < Real.Gamma ((j : ℝ) + 1 + (n - a + b)) := by
      refine Real.Gamma_pos_of_pos ?_
      have : (J₂ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      linarith
    rw [thm1Term_eq, pochhammer_def (n - 2 * a + 2), pochhammer_def (n - 2 * a + 3 / 2),
      pochhammer_def (n - a + 2), pochhammer_def (n - a + (j : ℝ) + 1)]
    have hs1 : (n - 2 * a + 2) + ((j : ℝ) - 1) = (j : ℝ) + 1 + (n - 2 * a) := by ring
    have hs2 : (n - 2 * a + 3 / 2) + ((j : ℝ) - 1) = (j : ℝ) + 1 + (n - 2 * a - 1 / 2) := by
      ring
    have hs3 : (n - a + 2) + ((j : ℝ) - 1) = (j : ℝ) + 1 + (n - a) := by ring
    have hs4 : n - a + (j : ℝ) + 1 = (j : ℝ) + 1 + (n - a) := by ring
    have hs5 : (n - a + (j : ℝ) + 1) + b = (j : ℝ) + 1 + (n - a + b) := by ring
    rw [hs1, hs2, hs3, hs5, hs4]
    field_simp [hG1, hG2, hG3, hGa_pos.ne', hGb_pos.ne']
  obtain ⟨D, hD⟩ := exists_nat_ge (5 / 2 - 4 * a - 4 * b)
  have h_pow : (fun j : ℕ ↦
      (j : ℝ) ^ (1 / 2 : ℝ) * ((j : ℝ) ^ (-a)) ^ 4 * ((j : ℝ) ^ (-b)) ^ 4 *
        (j : ℝ) ^ (2 : ℝ)) =O[atTop] fun j : ℕ ↦ (j : ℝ) ^ D := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
    have h_eq : (j : ℝ) ^ (1 / 2 : ℝ) * ((j : ℝ) ^ (-a)) ^ 4 * ((j : ℝ) ^ (-b)) ^ 4 *
        (j : ℝ) ^ (2 : ℝ) = (j : ℝ) ^ (5 / 2 - 4 * a - 4 * b) := by
      rw [← Real.rpow_natCast ((j : ℝ) ^ (-a)) 4, ← Real.rpow_mul hj_pos.le,
        ← Real.rpow_natCast ((j : ℝ) ^ (-b)) 4, ← Real.rpow_mul hj_pos.le,
        ← Real.rpow_add hj_pos, ← Real.rpow_add hj_pos, ← Real.rpow_add hj_pos]
      exact congrArg ((j : ℝ) ^ ·) (by ring)
    rw [h_eq, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    calc (j : ℝ) ^ (5 / 2 - 4 * a - 4 * b)
        ≤ (j : ℝ) ^ (D : ℝ) := Real.rpow_le_rpow_of_exponent_le hj1 hD
      _ = (j : ℝ) ^ D := Real.rpow_natCast (j : ℝ) D
  have h_alt : (fun j : ℕ ↦ (-1 / 4 : ℝ) ^ j) =O[atTop] fun j : ℕ ↦ (1 / 4 : ℝ) ^ j := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards with j
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow,
      show |(-1 / 4 : ℝ)| = |(1 / 4 : ℝ)| by norm_num, one_mul]
  have h_full : (fun j : ℕ ↦ thm1Term a b n j) =O[atTop] fun j : ℕ ↦ (1 / 2 : ℝ) ^ j :=
    ((h_alt.mul (hC.trans h_pow)).congr' h_ev.symm EventuallyEq.rfl).trans
      (thm1Term_pow_mul_isBigO D)
  exact summable_of_isBigO_nat (summable_geometric_of_lt_one (by norm_num) (by norm_num)) h_full

private lemma thm1_partial_add_rem {a b : ℝ} (hGab : Real.Gamma (a + b) ≠ 0) :
    ∀ m : ℕ, ∀ n : ℝ, a < (2 * n + 1) / 4 → Real.Gamma (1 + n - a) ≠ 0 →
      f a b n = (∑ j ∈ Finset.range (m + 1), thm1Term a b n j) +
        (∏ i ∈ Finset.range (m + 1), r₂ a (n + (i : ℝ))) * f a b (n + ((m + 1 : ℕ) : ℝ))
  | 0, n, ha, hGna => by
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Finset.prod_singleton,
      Nat.cast_zero, add_zero, Nat.cast_one]
    rw [f_add_one_eq_r₁_add_r₂_mul ha hGab hGna, r₁_eq_thm1Term_zero ha hGna]
  | m + 1, n, ha, hGna => by
    have ha1 : a < (2 * (n + 1) + 1) / 4 := by linarith
    have hGna1 : Real.Gamma (1 + (n + 1) - a) ≠ 0 := by
      simpa [show 1 + (n + 1) - a = (1 + n - a) + (1 : ℕ) by push_cast; ring] using
        gamma_add_nat_ne_zero hGna 1
    have ih := thm1_partial_add_rem hGab m (n + 1) ha1 hGna1
    rw [f_add_one_eq_r₁_add_r₂_mul ha hGab hGna, r₁_eq_thm1Term_zero ha hGna, ih]
    have hsum : r₂ a n * ∑ j ∈ Finset.range (m + 1), thm1Term a b (n + 1) j =
        ∑ j ∈ Finset.range (m + 1), thm1Term a b n (j + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ r₂_mul_thm1Term ha hGna j
    have hsum2 : thm1Term a b n 0 + ∑ j ∈ Finset.range (m + 1), thm1Term a b n (j + 1) =
        ∑ j ∈ Finset.range (m + 2), thm1Term a b n j := by
      conv_rhs => rw [Finset.sum_range_succ']
      exact add_comm _ _
    have hprod : r₂ a n * ∏ i ∈ Finset.range (m + 1), r₂ a (n + 1 + (i : ℝ)) =
        ∏ i ∈ Finset.range (m + 2), r₂ a (n + (i : ℝ)) := by
      conv_rhs => rw [Finset.prod_range_succ', mul_comm]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        congr 1; push_cast; ring
    have harg : (n + 1 + ((m + 1 : ℕ) : ℝ)) = n + ((m + 2 : ℕ) : ℝ) := by
      push_cast; ring
    rw [mul_add, ← mul_assoc, hsum, hprod, harg, ← add_assoc, hsum2]

private lemma r₂_tendsto_neg_quarter (a n : ℝ) :
    Tendsto (fun i : ℕ ↦ r₂ a (n + (i : ℝ))) atTop (𝓝 (-1 / 4 : ℝ)) := by
  have hinv : Tendsto (fun i : ℕ ↦ (i : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun i : ℕ ↦ (1 + (n - 2 * a + 1) * (i : ℝ)⁻¹) ^ 5) atTop
      (𝓝 ((1 + (n - 2 * a + 1) * 0) ^ 5)) :=
    ((tendsto_const_nhds.add (tendsto_const_nhds.mul hinv))).pow 5
  have hden : Tendsto
      (fun i : ℕ ↦ -2 * (2 + (2 * n - 4 * a + 1) * (i : ℝ)⁻¹) *
        (1 + (n - a + 1) * (i : ℝ)⁻¹) ^ 4) atTop
      (𝓝 (-2 * (2 + (2 * n - 4 * a + 1) * 0) * (1 + (n - a + 1) * 0) ^ 4)) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv))).mul
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).pow 4)
  have hq : Tendsto (fun i : ℕ ↦
      (1 + (n - 2 * a + 1) * (i : ℝ)⁻¹) ^ 5 /
        (-2 * (2 + (2 * n - 4 * a + 1) * (i : ℝ)⁻¹) *
          (1 + (n - a + 1) * (i : ℝ)⁻¹) ^ 4)) atTop
      (𝓝 (-1 / 4 : ℝ)) := by
    convert hnum.div hden (by norm_num) using 1
    norm_num
  refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with i hi
  have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi.ne'
  rw [r₂_def, p₁_def, p₂_def]
  have hn : -(2 * a - (n + (i : ℝ)) - 1) ^ 5 =
      (1 + (n - 2 * a + 1) * (i : ℝ)⁻¹) ^ 5 * (i : ℝ) ^ 5 := by
    field_simp [hi_ne]; ring
  have hd : 2 * (4 * a - 2 * (n + (i : ℝ)) - 1) * (a - (n + (i : ℝ)) - 1) ^ 4 =
      (-2 * (2 + (2 * n - 4 * a + 1) * (i : ℝ)⁻¹) *
        (1 + (n - a + 1) * (i : ℝ)⁻¹) ^ 4) * (i : ℝ) ^ 5 := by
    field_simp [hi_ne]; ring
  rw [hn, hd, mul_div_mul_right _ _ (pow_ne_zero 5 hi_ne)]

private lemma prod_r₂_isBigO (a n : ℝ) :
    (fun m : ℕ ↦ ∏ i ∈ Finset.range m, r₂ a (n + (i : ℝ))) =O[atTop]
      fun m : ℕ ↦ (1 / 2 : ℝ) ^ m := by
  obtain ⟨I₀, hI₀⟩ :=
    Metric.tendsto_atTop.mp (r₂_tendsto_neg_quarter a n) (1 / 4) (by norm_num)
  have hle : ∀ i ≥ I₀, |r₂ a (n + (i : ℝ))| ≤ 1 / 2 := by
    intro i hi
    have hdist : |r₂ a (n + (i : ℝ)) - (-1 / 4 : ℝ)| < 1 / 4 := by
      simpa [Real.dist_eq] using hI₀ i hi
    linarith [abs_sub_abs_le_abs_sub (r₂ a (n + (i : ℝ))) (-1 / 4 : ℝ),
      show |(-1 / 4 : ℝ)| = 1 / 4 by norm_num]
  refine isBigO_iff.mpr ⟨∑ k ∈ Finset.range (I₀ + 1),
      |∏ i ∈ Finset.range k, r₂ a (n + (i : ℝ))| * (2 : ℝ) ^ k, ?_⟩
  filter_upwards with m
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  by_cases hm : m ≤ I₀
  · have hsingle := Finset.single_le_sum
      (f := fun k ↦ |∏ i ∈ Finset.range k, r₂ a (n + (i : ℝ))| * (2 : ℝ) ^ k)
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    calc |∏ i ∈ Finset.range m, r₂ a (n + (i : ℝ))|
        = (|∏ i ∈ Finset.range m, r₂ a (n + (i : ℝ))| * (2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ m := by
            rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hsingle (by positivity)
  · have hm_ge : I₀ ≤ m := le_of_not_ge hm
    have hsingle := Finset.single_le_sum
      (f := fun k ↦ |∏ i ∈ Finset.range k, r₂ a (n + (i : ℝ))| * (2 : ℝ) ^ k)
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self I₀))
    have hsplit : (∏ i ∈ Finset.range m, r₂ a (n + (i : ℝ))) =
        (∏ i ∈ Finset.range I₀, r₂ a (n + (i : ℝ))) *
          ∏ i ∈ Finset.Ico I₀ m, r₂ a (n + (i : ℝ)) :=
      (Finset.prod_range_mul_prod_Ico _ hm_ge).symm
    have hico : |∏ i ∈ Finset.Ico I₀ m, r₂ a (n + (i : ℝ))| ≤ (1 / 2 : ℝ) ^ (m - I₀) := by
      rw [Finset.abs_prod]
      calc ∏ i ∈ Finset.Ico I₀ m, |r₂ a (n + (i : ℝ))|
          ≤ ∏ _i ∈ Finset.Ico I₀ m, (1 / 2 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i hi ↦
              hle i (Finset.mem_Ico.mp hi).1
        _ = (1 / 2 : ℝ) ^ (m - I₀) := by simp
    have hpow_eq : (2 : ℝ) ^ I₀ * (1 / 2 : ℝ) ^ m = (1 / 2 : ℝ) ^ (m - I₀) := by
      have hm_eq : m = I₀ + (m - I₀) := (Nat.add_sub_cancel' hm_ge).symm
      conv_lhs => rw [hm_eq, pow_add, ← mul_assoc, ← mul_pow]
      norm_num
    calc |∏ i ∈ Finset.range m, r₂ a (n + (i : ℝ))|
        = |∏ i ∈ Finset.range I₀, r₂ a (n + (i : ℝ))| *
            |∏ i ∈ Finset.Ico I₀ m, r₂ a (n + (i : ℝ))| := by rw [hsplit, abs_mul]
      _ ≤ |∏ i ∈ Finset.range I₀, r₂ a (n + (i : ℝ))| * (1 / 2 : ℝ) ^ (m - I₀) :=
            mul_le_mul_of_nonneg_left hico (abs_nonneg _)
      _ = (|∏ i ∈ Finset.range I₀, r₂ a (n + (i : ℝ))| * (2 : ℝ) ^ I₀) *
            (1 / 2 : ℝ) ^ m := by rw [← hpow_eq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsingle (by positivity)

private lemma gamma_ratio_antitone_nat {c y : ℝ} (hc : 0 < c) (hy : 0 ≤ y) :
    ∀ m : ℕ, Real.Gamma (c + (m : ℝ)) / Real.Gamma (c + (m : ℝ) + y) ≤
      Real.Gamma c / Real.Gamma (c + y)
  | 0 => by simp
  | m + 1 => by
    have hcm_pos : 0 < c + (m : ℝ) := by positivity
    have hcmy_pos : 0 < c + (m : ℝ) + y := by linarith
    have hrec : Real.Gamma (c + ((m + 1 : ℕ) : ℝ)) /
          Real.Gamma (c + ((m + 1 : ℕ) : ℝ) + y) =
        ((c + (m : ℝ)) / (c + (m : ℝ) + y)) *
          (Real.Gamma (c + (m : ℝ)) / Real.Gamma (c + (m : ℝ) + y)) := by
      push_cast
      rw [← add_assoc c _ 1, Real.Gamma_add_one hcm_pos.ne',
        show c + (m : ℝ) + 1 + y = (c + (m : ℝ) + y) + 1 by ring,
        Real.Gamma_add_one hcmy_pos.ne']
      field_simp [hcm_pos.ne', hcmy_pos.ne']
    have hfrac : (c + (m : ℝ)) / (c + (m : ℝ) + y) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) hcmy_pos.le
    have hr_nonneg : 0 ≤ Real.Gamma (c + (m : ℝ)) / Real.Gamma (c + (m : ℝ) + y) :=
      div_nonneg (Real.Gamma_pos_of_pos hcm_pos).le (Real.Gamma_pos_of_pos hcmy_pos).le
    rw [hrec]
    calc ((c + (m : ℝ)) / (c + (m : ℝ) + y)) *
          (Real.Gamma (c + (m : ℝ)) / Real.Gamma (c + (m : ℝ) + y))
        ≤ 1 * (Real.Gamma (c + (m : ℝ)) / Real.Gamma (c + (m : ℝ) + y)) :=
          mul_le_mul_of_nonneg_right hfrac hr_nonneg
      _ ≤ Real.Gamma c / Real.Gamma (c + y) := by
          simpa using gamma_ratio_antitone_nat hc hy m

private lemma F_fixed_k_isBigO (a b n : ℝ) (k D : ℕ) (hDb : -4 * b + 1 ≤ (D : ℝ)) :
    (fun m : ℕ ↦ F a b (n + (m : ℝ)) k) =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ D := by
  have hr : (fun m : ℕ ↦
      (Real.Gamma ((m : ℝ) + 1 + (n - a)) /
        Real.Gamma ((m : ℝ) + 1 + (n - a + (k : ℝ) + b))) ^ 4) =O[atTop]
      fun m : ℕ ↦ ((m : ℝ) ^ (-((k : ℝ) + b))) ^ 4 := by
    simpa [show n - a - (n - a + (k : ℝ) + b) = -((k : ℝ) + b) by ring] using
      (gamma_ratio_isEquivalent (n - a) (n - a + (k : ℝ) + b)).isBigO.pow 4
  have hlin : (fun m : ℕ ↦ n + (m : ℝ) + 2 * (k : ℝ) + 2 * b) =O[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ (1 : ℝ) := by
    refine isBigO_iff.mpr ⟨1 + |n + 2 * (k : ℝ) + 2 * b|, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), Real.rpow_one]
    calc |n + (m : ℝ) + 2 * (k : ℝ) + 2 * b|
        = |(m : ℝ) + (n + 2 * (k : ℝ) + 2 * b)| := by ring_nf
      _ ≤ |(m : ℝ)| + |n + 2 * (k : ℝ) + 2 * b| := abs_add_le _ _
      _ ≤ (m : ℝ) + |n + 2 * (k : ℝ) + 2 * b| * (m : ℝ) := by
          rw [abs_of_nonneg (by positivity)]
          exact add_le_add_right (le_mul_of_one_le_right (abs_nonneg _) hm1) _
      _ = (1 + |n + 2 * (k : ℝ) + 2 * b|) * (m : ℝ) := by ring
  have hprod := (hr.mul hlin).const_mul_left ((pochhammer a ((k : ℝ) + b)) ^ 4)
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (-(1 + n - a))
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (-(1 + n - a + (k : ℝ) + b))
  have h_ev : (fun m : ℕ ↦ F a b (n + (m : ℝ)) k) =ᶠ[atTop] fun m : ℕ ↦
      (pochhammer a ((k : ℝ) + b)) ^ 4 *
        ((Real.Gamma ((m : ℝ) + 1 + (n - a)) /
          Real.Gamma ((m : ℝ) + 1 + (n - a + (k : ℝ) + b))) ^ 4 *
          (n + (m : ℝ) + 2 * (k : ℝ) + 2 * b)) := by
    filter_upwards [eventually_ge_atTop (max M₁ M₂)] with m hm
    have hG1 : 0 < Real.Gamma ((m : ℝ) + 1 + (n - a)) := by
      refine Real.Gamma_pos_of_pos ?_
      have : (M₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hm
      linarith
    have hG2 : 0 < Real.Gamma ((m : ℝ) + 1 + (n - a + (k : ℝ) + b)) := by
      refine Real.Gamma_pos_of_pos ?_
      have : (M₂ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hm
      linarith
    rw [F_eq, pochhammer_def (1 + (n + (m : ℝ)) - a)]
    have hs1 : 1 + (n + (m : ℝ)) - a = (m : ℝ) + 1 + (n - a) := by ring
    have hs2 : 1 + (n + (m : ℝ)) - a + ((k : ℝ) + b) =
        (m : ℝ) + 1 + (n - a + (k : ℝ) + b) := by ring
    rw [hs2, hs1]
    field_simp [hG1.ne', hG2.ne']
  have hpow : (fun m : ℕ ↦ ((m : ℝ) ^ (-((k : ℝ) + b))) ^ 4 * (m : ℝ) ^ (1 : ℝ)) =O[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ D := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hexp : 4 * -((k : ℝ) + b) + 1 ≤ (D : ℝ) := by linarith
    have h_eq : ((m : ℝ) ^ (-((k : ℝ) + b))) ^ 4 * (m : ℝ) ^ (1 : ℝ) =
        (m : ℝ) ^ (4 * -((k : ℝ) + b) + 1) := by
      rw [← Real.rpow_natCast ((m : ℝ) ^ (-((k : ℝ) + b))) 4,
        ← Real.rpow_mul hm_pos.le, ← Real.rpow_add hm_pos]
      exact congrArg ((m : ℝ) ^ ·) (by ring)
    rw [h_eq, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    calc (m : ℝ) ^ (4 * -((k : ℝ) + b) + 1)
        ≤ (m : ℝ) ^ (D : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 hexp
      _ = (m : ℝ) ^ D := Real.rpow_natCast (m : ℝ) D
  exact (hprod.trans hpow).congr' h_ev.symm EventuallyEq.rfl

private lemma abs_F_eq_of_pos {a b s : ℝ} {k : ℕ}
    (hs : 0 < 1 + s - a) (hsy : 0 < 1 + s - a + ((k : ℝ) + b))
    (hlin : 0 < s + 2 * (k : ℝ) + 2 * b) :
    |F a b s k| = (pochhammer a ((k : ℝ) + b)) ^ 4 *
        (Real.Gamma (1 + s - a) / Real.Gamma (1 + s - a + ((k : ℝ) + b))) ^ 4 *
      (s + 2 * (k : ℝ) + 2 * b) := by
  rw [F_eq, pochhammer_def (1 + s - a)]
  have h_eq : (pochhammer a ((k : ℝ) + b) ^ 4 /
      (Real.Gamma (1 + s - a + ((k : ℝ) + b)) / Real.Gamma (1 + s - a)) ^ 4) *
      (s + 2 * (k : ℝ) + 2 * b) =
      pochhammer a ((k : ℝ) + b) ^ 4 *
        (Real.Gamma (1 + s - a) / Real.Gamma (1 + s - a + ((k : ℝ) + b))) ^ 4 *
        (s + 2 * (k : ℝ) + 2 * b) := by
    field_simp [(Real.Gamma_pos_of_pos hs).ne', (Real.Gamma_pos_of_pos hsy).ne']
  rw [h_eq, abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hlin.le)]

private lemma F_tail_le {a b n : ℝ} {M₀ K₀ : ℕ}
    (hM₀ : 0 < 1 + n - a + (M₀ : ℝ))
    (hK₀ : 0 ≤ (K₀ : ℝ) + b) (hlin₀ : 1 ≤ n + (M₀ : ℝ) + 2 * (K₀ : ℝ) + 2 * b)
    {m j : ℕ} (hm : M₀ ≤ m) :
    |F a b (n + (m : ℝ)) (j + K₀)| ≤ ((m : ℝ) + 1) * |F a b (n + (M₀ : ℝ)) (j + K₀)| := by
  have hy : 0 ≤ ((j + K₀ : ℕ) : ℝ) + b := by
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; push_cast; linarith
  have hcm : 0 < 1 + n - a + (m : ℝ) := by
    have : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hcm_y : 0 < 1 + n - a + (m : ℝ) + (((j + K₀ : ℕ) : ℝ) + b) := by linarith
  have hcM_y : 0 < 1 + n - a + (M₀ : ℝ) + (((j + K₀ : ℕ) : ℝ) + b) := by linarith
  have hlin_M : 1 ≤ n + (M₀ : ℝ) + 2 * ((j + K₀ : ℕ) : ℝ) + 2 * b := by
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; push_cast; linarith
  have hlin_m : 0 < n + (m : ℝ) + 2 * ((j + K₀ : ℕ) : ℝ) + 2 * b := by
    have : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hlin_bound : n + (m : ℝ) + 2 * ((j + K₀ : ℕ) : ℝ) + 2 * b ≤
      ((m : ℝ) + 1) * (n + (M₀ : ℝ) + 2 * ((j + K₀ : ℕ) : ℝ) + 2 * b) := by
    have hM_nn : (0 : ℝ) ≤ (M₀ : ℝ) := Nat.cast_nonneg M₀
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have hm_eq : (m : ℝ) = (M₀ : ℝ) + ((m - M₀ : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_sub_cancel' hm).symm
  have hs1 : 1 + n - a + (m : ℝ) = (1 + n - a + (M₀ : ℝ)) + ((m - M₀ : ℕ) : ℝ) := by
    linarith
  have hs2 : 1 + n - a + (m : ℝ) + (((j + K₀ : ℕ) : ℝ) + b) =
      (1 + n - a + (M₀ : ℝ)) + ((m - M₀ : ℕ) : ℝ) + (((j + K₀ : ℕ) : ℝ) + b) := by
    linarith
  have h_gamma : Real.Gamma (1 + n - a + (m : ℝ)) /
        Real.Gamma (1 + n - a + (m : ℝ) + (((j + K₀ : ℕ) : ℝ) + b)) ≤
      Real.Gamma (1 + n - a + (M₀ : ℝ)) /
        Real.Gamma (1 + n - a + (M₀ : ℝ) + (((j + K₀ : ℕ) : ℝ) + b)) := by
    simpa [hs1, hs2] using gamma_ratio_antitone_nat hM₀ hy (m - M₀)
  have hr_m_nn : 0 ≤ Real.Gamma (1 + n - a + (m : ℝ)) /
      Real.Gamma (1 + n - a + (m : ℝ) + (((j + K₀ : ℕ) : ℝ) + b)) :=
    div_nonneg (Real.Gamma_pos_of_pos hcm).le (Real.Gamma_pos_of_pos hcm_y).le
  have hr_pow : (Real.Gamma (1 + n - a + (m : ℝ)) /
        Real.Gamma (1 + n - a + (m : ℝ) + (((j + K₀ : ℕ) : ℝ) + b))) ^ 4 ≤
      (Real.Gamma (1 + n - a + (M₀ : ℝ)) /
        Real.Gamma (1 + n - a + (M₀ : ℝ) + (((j + K₀ : ℕ) : ℝ) + b))) ^ 4 :=
    pow_le_pow_left₀ hr_m_nn h_gamma 4
  rw [abs_F_eq_of_pos (by linarith) (by linarith) hlin_m,
    abs_F_eq_of_pos (by linarith) (by linarith) (by linarith)]
  have hA : (pochhammer a (((j + K₀ : ℕ) : ℝ) + b)) ^ 4 *
        (Real.Gamma (1 + (n + (m : ℝ)) - a) /
          Real.Gamma (1 + (n + (m : ℝ)) - a + (((j + K₀ : ℕ) : ℝ) + b))) ^ 4 ≤
      (pochhammer a (((j + K₀ : ℕ) : ℝ) + b)) ^ 4 *
        (Real.Gamma (1 + (n + (M₀ : ℝ)) - a) /
          Real.Gamma (1 + (n + (M₀ : ℝ)) - a + (((j + K₀ : ℕ) : ℝ) + b))) ^ 4 := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa [show 1 + (n + (m : ℝ)) - a = 1 + n - a + (m : ℝ) by ring,
      show 1 + (n + (M₀ : ℝ)) - a = 1 + n - a + (M₀ : ℝ) by ring] using hr_pow
  have hB := mul_le_mul hA hlin_bound hlin_m.le (by positivity)
  linarith

private lemma f_shift_isBigO {a b n : ℝ} (ha : a < (2 * n + 1) / 4) :
    ∃ D : ℕ, (fun m : ℕ ↦ f a b (n + (m : ℝ))) =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ D := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (-(1 + n - a))
  have hM₀_pos : 0 < 1 + n - a + (M₀ : ℝ) := by linarith
  obtain ⟨K₀, hK₀_bound⟩ := exists_nat_ge (max (-b) ((1 - n - (M₀ : ℝ) - 2 * b) / 2))
  have hK₀ : 0 ≤ (K₀ : ℝ) + b := by
    have : -b ≤ (K₀ : ℝ) := le_trans (le_max_left _ _) hK₀_bound; linarith
  have hlin₀ : 1 ≤ n + (M₀ : ℝ) + 2 * (K₀ : ℝ) + 2 * b := by
    have : (1 - n - (M₀ : ℝ) - 2 * b) / 2 ≤ (K₀ : ℝ) :=
      le_trans (le_max_right _ _) hK₀_bound
    linarith
  obtain ⟨D₀, hD₀⟩ := exists_nat_ge (-4 * b + 1)
  refine ⟨max D₀ 1, ?_⟩
  have hD1 : 1 ≤ max D₀ 1 := le_max_right _ _
  have hDb : -4 * b + 1 ≤ ((max D₀ 1 : ℕ) : ℝ) := by
    have : (D₀ : ℝ) ≤ ((max D₀ 1 : ℕ) : ℝ) := by exact_mod_cast (le_max_left D₀ 1)
    linarith
  have hhead : (fun m : ℕ ↦ ∑ k ∈ Finset.range K₀, F a b (n + (m : ℝ)) k) =O[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ (max D₀ 1) := by
    refine (Asymptotics.IsBigO.sum (s := Finset.range K₀) fun k _ ↦
      F_fixed_k_isBigO a b n k (max D₀ 1) hDb).congr' ?_ EventuallyEq.rfl
    filter_upwards with m
    exact Finset.sum_apply m (Finset.range K₀) (fun k m ↦ F a b (n + (m : ℝ)) k)
  have hsum_M₀ : Summable (fun j : ℕ ↦ |F a b (n + (M₀ : ℝ)) (j + K₀)|) := by
    have haM : a < (2 * (n + (M₀ : ℝ)) + 1) / 4 := by
      have : (0 : ℝ) ≤ (M₀ : ℝ) := Nat.cast_nonneg M₀; linarith
    have hnorm : Summable (fun k : ℕ ↦ |F a b (n + (M₀ : ℝ)) k|) := by
      simpa [Real.norm_eq_abs] using (summable_norm_iff.mpr (summable_F (b := b) haM))
    exact hnorm.comp_injective (add_left_injective K₀)
  have htail : (fun m : ℕ ↦ ∑' j : ℕ, F a b (n + (m : ℝ)) (j + K₀)) =O[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ (max D₀ 1) := by
    refine isBigO_iff.mpr ⟨2 * ∑' j : ℕ, |F a b (n + (M₀ : ℝ)) (j + K₀)|, ?_⟩
    filter_upwards [eventually_ge_atTop (max M₀ 1)] with m hm
    have hm_M₀ : M₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hm
    have ham : a < (2 * (n + (m : ℝ)) + 1) / 4 := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
    have hsum_m : Summable (fun j : ℕ ↦ |F a b (n + (m : ℝ)) (j + K₀)|) := by
      have hnorm : Summable (fun k : ℕ ↦ |F a b (n + (m : ℝ)) k|) := by
        simpa [Real.norm_eq_abs] using (summable_norm_iff.mpr (summable_F (b := b) ham))
      exact hnorm.comp_injective (add_left_injective K₀)
    have htsum_bound : |∑' j : ℕ, F a b (n + (m : ℝ)) (j + K₀)| ≤
        ((m : ℝ) + 1) * ∑' j : ℕ, |F a b (n + (M₀ : ℝ)) (j + K₀)| := by
      calc |∑' j : ℕ, F a b (n + (m : ℝ)) (j + K₀)|
          ≤ ∑' j : ℕ, |F a b (n + (m : ℝ)) (j + K₀)| := by
              simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
                (f := fun j ↦ F a b (n + (m : ℝ)) (j + K₀))
                (by simpa [Real.norm_eq_abs] using hsum_m)
        _ ≤ ∑' j : ℕ, ((m : ℝ) + 1) * |F a b (n + (M₀ : ℝ)) (j + K₀)| :=
              hsum_m.tsum_le_tsum (fun j ↦ F_tail_le hM₀_pos hK₀ hlin₀ hm_M₀)
                (hsum_M₀.mul_left _)
        _ = ((m : ℝ) + 1) * ∑' j : ℕ, |F a b (n + (M₀ : ℝ)) (j + K₀)| := tsum_mul_left
    have hC_nn : 0 ≤ ∑' j : ℕ, |F a b (n + (M₀ : ℝ)) (j + K₀)| :=
      tsum_nonneg fun j ↦ abs_nonneg _
    have hm_pow : (m : ℝ) ^ (1 : ℕ) ≤ (m : ℝ) ^ (max D₀ 1) := pow_le_pow_right₀ hm_r hD1
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    calc |∑' j : ℕ, F a b (n + (m : ℝ)) (j + K₀)|
        ≤ ((m : ℝ) + 1) * ∑' j : ℕ, |F a b (n + (M₀ : ℝ)) (j + K₀)| := htsum_bound
      _ ≤ (2 * (m : ℝ)) * ∑' j : ℕ, |F a b (n + (M₀ : ℝ)) (j + K₀)| := by
          gcongr; linarith
      _ ≤ (2 * (m : ℝ) ^ (max D₀ 1)) * ∑' j : ℕ, |F a b (n + (M₀ : ℝ)) (j + K₀)| := by
          gcongr; simpa using hm_pow
      _ = (2 * ∑' j : ℕ, |F a b (n + (M₀ : ℝ)) (j + K₀)|) * (m : ℝ) ^ (max D₀ 1) := by ring
  refine (hhead.add htail).congr' ?_ EventuallyEq.rfl
  filter_upwards with m
  have ham : a < (2 * (n + (m : ℝ)) + 1) / 4 := by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
  rw [f_def, ← (summable_F (a := a) (b := b) (n := n + (m : ℝ)) ham).sum_add_tsum_nat_add K₀]

/-- `HasSum` formulation of Campbell's single-acceleration series identity
(`main.tex:412-433`). -/
theorem hasSum_thm1Term {a b n : ℝ} (ha : a < (2 * n + 1) / 4)
    (hGab : Real.Gamma (a + b) ≠ 0) (hGna : Real.Gamma (1 + n - a) ≠ 0) :
    HasSum (thm1Term a b n) (f a b n) := by
  have hs := summable_thm1Term (a := a) (b := b) (n := n) ha hGna
  obtain ⟨D, hfO⟩ := f_shift_isBigO (a := a) (b := b) ha
  have hremO : (fun m : ℕ ↦
      (∏ i ∈ Finset.range m, r₂ a (n + (i : ℝ))) * f a b (n + (m : ℝ))) =O[atTop]
      fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * (m : ℝ) ^ D :=
    (prod_r₂_isBigO a n).mul hfO
  have hlim_bound : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * (m : ℝ) ^ D) atTop (𝓝 0) := by
    have hdiv := tendsto_pow_const_div_const_pow_of_one_lt D (by norm_num : (1 : ℝ) < 2)
    refine hdiv.congr fun m ↦ ?_
    rw [div_eq_mul_inv, show ((2 : ℝ) ^ m)⁻¹ = (1 / 2 : ℝ) ^ m by simp, mul_comm]
  have hrem0 : Tendsto (fun m : ℕ ↦
      (∏ i ∈ Finset.range (m + 1), r₂ a (n + (i : ℝ))) * f a b (n + ((m + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) :=
    (hremO.trans_tendsto hlim_bound).comp (tendsto_add_atTop_nat 1)
  have hsum_lim : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range (m + 1), thm1Term a b n j)
      atTop (𝓝 (∑' j : ℕ, thm1Term a b n j)) :=
    hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have h_const : Tendsto (fun _ : ℕ ↦ f a b n) atTop
      (𝓝 (∑' j : ℕ, thm1Term a b n j + 0)) :=
    (hsum_lim.add hrem0).congr fun m ↦ (thm1_partial_add_rem hGab m n ha hGna).symm
  have heq : f a b n = ∑' j : ℕ, thm1Term a b n j := by
    have h := tendsto_nhds_unique tendsto_const_nhds h_const
    linarith
  exact heq ▸ hs.hasSum

/-- Campbell's single-acceleration identity (`main.tex:412-433`): for
`a < (2 * n + 1) / 4`, `Γ(a + b) ≠ 0`, and `Γ(1 + n - a) ≠ 0`,
`f(a, b, n) = ∑' j, thm1Term(a, b, n, j)`. -/
theorem mainTheorem {a b n : ℝ} (ha : a < (2 * n + 1) / 4)
    (hGab : Real.Gamma (a + b) ≠ 0) (hGna : Real.Gamma (1 + n - a) ≠ 0) :
    f a b n = ∑' j : ℕ, thm1Term a b n j :=
  (hasSum_thm1Term ha hGab hGna).tsum_eq.symm

private lemma guillera8_pref_alg (a k w P₁ P₂ r Q : ℝ)
    (ha : a ≠ 0) (hr : r ≠ 0) (ha1 : a + 1 ≠ 0) (hak : a + k ≠ 0) (hP₂ : P₂ ≠ 0) :
    16 * a * (w * ((P₁ / r) ^ 5 / ((P₂ / (a + k)) * (P₂ / (a + 1)) ^ 4)) * (1 ^ 4 / 1 ^ 4) *
        (r ^ 5 / ((2 * a) * (2 * a + 2 * k) * (a + 1) ^ 4) * Q)) =
      w * (P₁ ^ 5 / P₂ ^ 5) * (4 * Q) := by
  have h2ak : 2 * a + 2 * k ≠ 0 := fun h ↦ hak (by linarith)
  have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
  field_simp
  ring

private lemma guillera8_Q_alg (a k : ℝ) :
    4 * (10 * (1 / 2) ^ 2 - 8 * (1 / 2) * 0 - 14 * (1 / 2) * k -
        14 * (1 / 2) * (a + 1 / 2) - 6 * (1 / 2) + 2 * 0 ^ 2 + 6 * 0 * k +
        6 * 0 * (a + 1 / 2) + 2 * 0 + 5 * k ^ 2 + 10 * k * (a + 1 / 2) +
        4 * k + 5 * (a + 1 / 2) ^ 2 + 4 * (a + 1 / 2) + 1) =
      20 * (k + a) ^ 2 + 8 * (k + a) + 1 := by
  ring

/-- Guillera's generalized series identity (`main.tex:575-589`, derived from `mainTheorem` at
`(a', b', n') = (1 / 2, 0, a + 1 / 2)` for `0 < a`). -/
theorem guillera2011_identity8 {a : ℝ} (ha : 0 < a) :
    8 * a * (∑' k : ℕ,
      hypergeomBracket [1 / 2, 1 / 2, 1 / 2, 1 / 2] [a + 1, a + 1, a + 1, a + 1] (k : ℝ) *
        (4 * (k : ℝ) + 2 * a + 1)) =
    ∑' k : ℕ, (-1 / 4 : ℝ) ^ k *
      hypergeomBracket [a + 1 / 2, a + 1 / 2, a + 1 / 2, a + 1 / 2, a + 1 / 2]
        [a + 1, a + 1, a + 1, a + 1, a + 1] (k : ℝ) *
      (20 * ((k : ℝ) + a) ^ 2 + 8 * ((k : ℝ) + a) + 1) := by
  have ha' : (1 / 2 : ℝ) < (2 * (a + 1 / 2) + 1) / 4 := by linarith
  have hGab' : Real.Gamma ((1 / 2 : ℝ) + 0) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hGna' : Real.Gamma (1 + (a + 1 / 2) - 1 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hmain := congrArg (16 * a * ·) (mainTheorem ha' hGab' hGna')
  have hlhs : 16 * a * f (1 / 2) 0 (a + 1 / 2) =
      8 * a * (∑' k : ℕ,
        hypergeomBracket [1 / 2, 1 / 2, 1 / 2, 1 / 2] [a + 1, a + 1, a + 1, a + 1] (k : ℝ) *
          (4 * (k : ℝ) + 2 * a + 1)) := by
    rw [f_def, show (16 * a : ℝ) = 8 * a * 2 by ring, mul_assoc, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [F_def, show 1 + (a + 1 / 2) - 1 / 2 = a + 1 by ring, show (k : ℝ) + 0 = (k : ℝ) by ring]
    ring
  have hrhs : 16 * a * (∑' k : ℕ, thm1Term (1 / 2) 0 (a + 1 / 2) k) =
      ∑' k : ℕ, (-1 / 4 : ℝ) ^ k *
        hypergeomBracket [a + 1 / 2, a + 1 / 2, a + 1 / 2, a + 1 / 2, a + 1 / 2]
          [a + 1, a + 1, a + 1, a + 1, a + 1] (k : ℝ) *
        (20 * ((k : ℝ) + a) ^ 2 + 8 * ((k : ℝ) + a) + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [thm1Term_eq, Rcal_def, hypergeomBracket_five_five]
    have hs1 : (a + 1 / 2) - 2 * (1 / 2) + 2 = a + 3 / 2 := by ring
    have hs2 : (a + 1 / 2) - 2 * (1 / 2) + 3 / 2 = a + 1 := by ring
    have hs3 : (a + 1 / 2) - 1 / 2 + 2 = a + 2 := by ring
    have hs4 : (a + 1 / 2) - 1 / 2 + (k : ℝ) + 1 = a + (k : ℝ) + 1 := by ring
    have hs5 : (a + 1 / 2) - 2 * (1 / 2) + 1 = a + 1 / 2 := by ring
    have hs6 : 2 * (a + 1 / 2) - 4 * (1 / 2) + 1 = 2 * a := by ring
    have hs7 : 2 * (a + 1 / 2) - 4 * (1 / 2) + 2 * (k : ℝ) + 1 = 2 * a + 2 * (k : ℝ) := by
      ring
    have hs8 : (a + 1 / 2) - 1 / 2 + 1 = a + 1 := by ring
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
    have ha12 : a + 1 / 2 ≠ 0 := by linarith
    have ha1 : a + 1 ≠ 0 := by linarith
    have hak : a + (k : ℝ) ≠ 0 := by positivity
    have hP₂ : pochhammer (a + 1) (k : ℝ) ≠ 0 :=
      (pochhammer_pos (by linarith) (by positivity)).ne'
    have h_p1 : pochhammer (a + 3 / 2) ((k : ℝ) - 1) =
        pochhammer (a + 1 / 2) (k : ℝ) / (a + 1 / 2) := by
      have h := pochhammer_add_one_left (a + 1 / 2) ((k : ℝ) - 1)
      rw [show (a + 1 / 2) + 1 = a + 3 / 2 by ring, sub_add_cancel] at h
      exact eq_div_of_mul_eq ha12 (by linarith)
    have h_p2 : pochhammer (a + 1) ((k : ℝ) - 1) =
        pochhammer (a + 1) (k : ℝ) / (a + (k : ℝ)) := by
      have hL := pochhammer_add_one_left a ((k : ℝ) - 1)
      rw [sub_add_cancel] at hL
      have hL2 := pochhammer_add_one_left a (k : ℝ)
      have hR2 := pochhammer_add_one_right a (k : ℝ) hak
      have h_ak : a * pochhammer (a + 1) (k : ℝ) = (a + (k : ℝ)) * pochhammer a (k : ℝ) := by
        linarith
      have h_mul : (a + (k : ℝ)) * pochhammer (a + 1) ((k : ℝ) - 1) =
          pochhammer (a + 1) (k : ℝ) := by
        have h1 : a * ((a + (k : ℝ)) * pochhammer (a + 1) ((k : ℝ) - 1)) =
            a * pochhammer (a + 1) (k : ℝ) := by
          calc a * ((a + (k : ℝ)) * pochhammer (a + 1) ((k : ℝ) - 1))
              = (a + (k : ℝ)) * (a * pochhammer (a + 1) ((k : ℝ) - 1)) := by ring
            _ = (a + (k : ℝ)) * pochhammer a (k : ℝ) := by rw [← hL]
            _ = a * pochhammer (a + 1) (k : ℝ) := h_ak.symm
        exact mul_left_cancel₀ ha.ne' h1
      exact eq_div_of_mul_eq hak (by linarith)
    have h_p3 : pochhammer (a + 2) ((k : ℝ) - 1) =
        pochhammer (a + 1) (k : ℝ) / (a + 1) := by
      have h := pochhammer_add_one_left (a + 1) ((k : ℝ) - 1)
      rw [show (a + 1) + 1 = a + 2 by ring, sub_add_cancel] at h
      exact eq_div_of_mul_eq ha1 (by linarith)
    have h_p4 : pochhammer (1 / 2 : ℝ) 0 = 1 :=
      pochhammer_zero_of_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have h_p5 : pochhammer (a + (k : ℝ) + 1) 0 = 1 :=
      pochhammer_zero_of_ne_zero (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [h_p1, h_p2, h_p3, h_p4, h_p5]
    rw [guillera8_pref_alg a (k : ℝ) ((-1 / 4 : ℝ) ^ k) _ _ (a + 1 / 2) _
      ha.ne' ha12 ha1 hak hP₂, guillera8_Q_alg]
  rw [← hlhs, ← hrhs]
  exact hmain

end Papers.arxiv_2502_15249
