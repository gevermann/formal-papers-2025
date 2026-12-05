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

public import Papers.arxiv_2502_15249.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Wilf Telescoping, Asymptotics, and Shift Recurrences

This module develops the general analytic and algebraic machinery behind Campbell's acceleration
theorems (`arXiv:2502.15249`):
1. Campbell's Section 2 verification (`chuZhang_omega_denom_zero`) that the Chu--Zhang
   denominator parameter `1 - a - c` vanishes at `a = c = 1/2` for `k ≥ 1`.
2. The abstract Wilf telescoping step (`wilf_recursion_of_telescoping`, `main.tex:233-244`).
3. Asymptotic summability of `F(a, b, n, k)` and vanishing of `G(a, b, n, m)` as `m → ∞` for
   `a < (2n + 1) / 4` (`summable_F`, `tendsto_G_atTop_zero`), via `TauCeti`'s Stirling-type Gamma
   asymptotic `Real.isEquivalent_Gamma_natCast_add_one_add`.
4. The exact polynomial Wilf--Zeilberger telescoping identity (`telescoping_step`), yielding the
   `n`-recursion `f(a, b, n) = r₁(a, b, n) + r₂(a, n) * f(a, b, n + 1)`
   (`f_add_one_eq_r₁_add_r₂_mul`), the `b`-step identity (`f_b_succ`), and the
   `(a, b, n) ↦ (a + 1, b - 1, n + 2)` reduction (`f_shift_a_b_n`).

## Main declarations

* `Papers.arxiv_2502_15249.chuZhang_omega_denom_zero`
* `Papers.arxiv_2502_15249.wilf_recursion_of_telescoping`
* `Papers.arxiv_2502_15249.summable_F`, `Papers.arxiv_2502_15249.tendsto_G_atTop_zero`
* `Papers.arxiv_2502_15249.telescoping_step`,
  `Papers.arxiv_2502_15249.f_add_one_eq_r₁_add_r₂_mul`,
  `Papers.arxiv_2502_15249.f_b_succ`, `Papers.arxiv_2502_15249.f_b_sub_one`,
  `Papers.arxiv_2502_15249.f_shift_a_b_n`

## Source correspondence

* `main.tex` (`arXiv:2502.15249`):
  - Section 2 (`L215-218`): `chuZhang_omega_denom_zero`.
  - Section 2 (`L232-244`, eqs. `(\ref{requiredholonomic})`--`(\ref{recursionf})`):
    `wilf_recursion_of_telescoping`.
  - Section 3 (`L442-451`, `(\ref{displayr1r2})`): `summable_F`, `tendsto_G_atTop_zero`,
    `telescoping_step`, `f_add_one_eq_r₁_add_r₂_mul`.
  - Subsection 3.1 (`L631-635`): `f_b_succ`, `f_b_sub_one`.

## Formalization Notes

None in this module (the background typo `1 - a - c` at `main.tex:185` is observed in
`chuZhang_omega_denom_zero`).
-/

public section

namespace Papers.arxiv_2502_15249

open Asymptotics Filter
open scoped Topology

/-- In Section 2 (`main.tex:185, 215-218`), evaluating the Chu--Zhang denominator factor
`1 - a - c` at `a = 1/2, c = 1/2` gives `0`, so the rising factorial `(1 - a - c)_k` vanishes
for every `k ≥ 1`. -/
theorem chuZhang_omega_denom_zero {k : ℕ} (hk : 1 ≤ k) :
    (ascPochhammer ℝ k).eval (1 - (1 / 2 : ℝ) - (1 / 2 : ℝ)) = 0 := by
  have h0 : (1 - (1 / 2 : ℝ) - (1 / 2 : ℝ)) = 0 := by norm_num
  rw [h0]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]

/-- Abstract Wilf acceleration recursion (`main.tex:233-244`): if
`p₁ * F (n + 1) k + p₂ * F n k = G (k + 1) - G k`, `G m → 0`, both series converge, and
`p₂ ≠ 0`, then `∑' k, F n k = -G 0 / p₂ - (p₁ / p₂) * ∑' k, F (n + 1) k`. -/
theorem wilf_recursion_of_telescoping {F : ℤ → ℕ → ℝ} {G : ℕ → ℝ} {n : ℤ} {p₁ p₂ : ℝ}
    (hp₂ : p₂ ≠ 0)
    (htele : ∀ k : ℕ, p₁ * F (n + 1) k + p₂ * F n k = G (k + 1) - G k)
    (hG : Tendsto G atTop (𝓝 0))
    (hF0 : Summable (F n)) (hF1 : Summable (F (n + 1))) :
    (∑' k : ℕ, F n k) = -G 0 / p₂ - (p₁ / p₂) * (∑' k : ℕ, F (n + 1) k) := by
  have hsum (m : ℕ) :
      p₁ * (∑ k ∈ Finset.range m, F (n + 1) k) + p₂ * (∑ k ∈ Finset.range m, F n k) =
        G m - G 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    calc (∑ k ∈ Finset.range m, (p₁ * F (n + 1) k + p₂ * F n k))
        = ∑ k ∈ Finset.range m, (G (k + 1) - G k) := Finset.sum_congr rfl fun k _ ↦ htele k
      _ = G m - G 0 := Finset.sum_range_sub G m
  have hlim_lhs :
      Tendsto (fun m : ℕ ↦ p₁ * (∑ k ∈ Finset.range m, F (n + 1) k) +
          p₂ * (∑ k ∈ Finset.range m, F n k)) atTop
        (𝓝 (p₁ * (∑' k : ℕ, F (n + 1) k) + p₂ * (∑' k : ℕ, F n k))) :=
    (hF1.hasSum.tendsto_sum_nat.const_mul p₁).add (hF0.hasSum.tendsto_sum_nat.const_mul p₂)
  have hlim_rhs : Tendsto (fun m : ℕ ↦ G m - G 0) atTop (𝓝 (0 - G 0)) := hG.sub_const (G 0)
  have heq : p₁ * (∑' k : ℕ, F (n + 1) k) + p₂ * (∑' k : ℕ, F n k) = -G 0 := by
    have h := tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun m ↦ (hsum m).symm)
    linarith
  rw [eq_sub_iff_add_eq, eq_div_iff hp₂]
  calc (∑' k : ℕ, F n k + p₁ / p₂ * ∑' k : ℕ, F (n + 1) k) * p₂
      = p₂ * (∑' k : ℕ, F n k) + p₁ * (∑' k : ℕ, F (n + 1) k) := by
          rw [add_mul, mul_comm (∑' k : ℕ, F n k) p₂,
            mul_right_comm (p₁ / p₂) (∑' k : ℕ, F (n + 1) k) p₂, div_mul_cancel₀ _ hp₂]
    _ = -G 0 := by linarith

private lemma gamma_ratio_isEquivalent (s₁ s₂ : ℝ) :
    (fun k : ℕ ↦ Real.Gamma ((k : ℝ) + 1 + s₁) / Real.Gamma ((k : ℝ) + 1 + s₂)) ~[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (s₁ - s₂) := by
  have h1 := Real.isEquivalent_Gamma_natCast_add_one_add s₁
  have h2 := Real.isEquivalent_Gamma_natCast_add_one_add s₂
  have hdiv := h1.div h2
  refine hdiv.congr_right ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfac : ((Nat.factorial k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [Pi.div_apply, mul_div_mul_right _ _ hfac, ← Real.rpow_sub hk_pos]

private lemma const_isBigO_nat (c : ℝ) :
    (fun _ : ℕ ↦ c) =O[atTop] fun k : ℕ ↦ (k : ℝ) := by
  refine isBigO_iff.mpr ⟨|c|, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact le_mul_of_one_le_right (abs_nonneg c) hk1

private lemma bracket_isBigO (a b n : ℝ) :
    (fun k : ℕ ↦ hypergeomBracket [a, a, a, a]
      [1 + n - a, 1 + n - a, 1 + n - a, 1 + n - a] ((k : ℝ) + b)) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (8 * a - 4 * n - 4) := by
  have hratio : (fun k : ℕ ↦
      Real.Gamma ((k : ℝ) + 1 + (a + b - 1)) /
        Real.Gamma ((k : ℝ) + 1 + (n - a + b))) ~[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (2 * a - n - 1) := by
    simpa [show a + b - 1 - (n - a + b) = 2 * a - n - 1 by ring] using
      gamma_ratio_isEquivalent (a + b - 1) (n - a + b)
  have hpow : (fun k : ℕ ↦
      (Real.Gamma ((k : ℝ) + 1 + (a + b - 1)) /
        Real.Gamma ((k : ℝ) + 1 + (n - a + b))) ^ 4) ~[atTop]
      fun k : ℕ ↦ ((k : ℝ) ^ (2 * a - n - 1)) ^ 4 := hratio.pow 4
  have hbig : (fun k : ℕ ↦
      (Real.Gamma (1 + n - a) / Real.Gamma a) ^ 4 *
        (Real.Gamma ((k : ℝ) + 1 + (a + b - 1)) /
          Real.Gamma ((k : ℝ) + 1 + (n - a + b))) ^ 4) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (8 * a - 4 * n - 4) := by
    refine (hpow.isBigO.const_mul_left _).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k _
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [← Real.rpow_natCast ((k : ℝ) ^ (2 * a - n - 1)) 4, ← Real.rpow_mul hk_nonneg]
    exact congrArg ((k : ℝ) ^ ·) (by ring)
  refine hbig.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with k _
  rw [hypergeomBracket_four_four, pochhammer_def, pochhammer_def]
  have h1 : a + ((k : ℝ) + b) = (k : ℝ) + 1 + (a + b - 1) := by ring
  have h2 : 1 + n - a + ((k : ℝ) + b) = (k : ℝ) + 1 + (n - a + b) := by ring
  rw [h1, h2]
  by_cases hGa : Real.Gamma a = 0
  · simp [hGa]
  · by_cases hGd : Real.Gamma (1 + n - a) = 0
    · simp [hGd]
    · by_cases hGd2 : Real.Gamma ((k : ℝ) + 1 + (n - a + b)) = 0
      · simp [hGd2]
      · field_simp [hGa, hGd, hGd2]

/-- Summability of `F a b n` whenever `a < (2 * n + 1) / 4`. -/
theorem summable_F {a b n : ℝ} (ha : a < (2 * n + 1) / 4) :
    Summable (F a b n) := by
  have hlin : (fun k : ℕ ↦ n + 2 * (k : ℝ) + 2 * b) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (1 : ℝ) := by
    have h1 : (fun k : ℕ ↦ n + 2 * (k : ℝ) + 2 * b) =O[atTop] fun k : ℕ ↦ (k : ℝ) := by
      refine IsBigO.add ((const_isBigO_nat n).add ((isBigO_refl _ _).const_mul_left 2))
        (const_isBigO_nat (2 * b)) |>.congr' ?_ EventuallyEq.rfl
      filter_upwards with k; ring
    exact h1.congr' EventuallyEq.rfl (by filter_upwards with k; simp)
  have hprod : (fun k : ℕ ↦ F a b n k) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (8 * a - 4 * n - 4) * (k : ℝ) ^ (1 : ℝ) := by
    refine ((bracket_isBigO a b n).mul hlin).congr' ?_ EventuallyEq.rfl
    filter_upwards with k; rw [F_def]
  have hpow : (fun k : ℕ ↦ F a b n k) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (8 * a - 4 * n - 3) := by
    refine hprod.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    rw [← Real.rpow_add hk_pos]
    exact congrArg ((k : ℝ) ^ ·) (by ring)
  have hexp : 1 < -(8 * a - 4 * n - 3) := by linarith
  have hsum : Summable (fun k : ℕ ↦ (k : ℝ) ^ (8 * a - 4 * n - 3)) := by
    have hinv := Real.summable_nat_rpow_inv.mpr hexp
    refine hinv.congr fun k ↦ ?_
    rw [← Real.rpow_neg (Nat.cast_nonneg k), neg_neg]
  exact summable_of_isBigO_nat hsum hpow

/-- Vanishing of the WZ companion `G(n, m)` as `m → ∞` whenever `a < (2 * n + 1) / 4`
(`main.tex:238, 444`). -/
theorem tendsto_G_atTop_zero {a b n : ℝ} (ha : a < (2 * n + 1) / 4) :
    Tendsto (G a b n) atTop (𝓝 0) := by
  have hpoly : (fun k : ℕ ↦ (a - n - 1) ^ 4 *
      (10 * a ^ 2 - 8 * a * b - 8 * a * (k : ℝ) - 14 * a * n - 6 * a +
        2 * b ^ 2 + 4 * b * (k : ℝ) + 6 * b * n + 2 * b +
        2 * (k : ℝ) ^ 2 + 6 * (k : ℝ) * n + 2 * (k : ℝ) + 5 * n ^ 2 + 4 * n + 1)) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (2 : ℝ) := by
    have h2 : (fun k : ℕ ↦ (k : ℝ) ^ 2) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (2 : ℝ) := by
      refine (isBigO_refl _ _).congr' EventuallyEq.rfl ?_
      filter_upwards with k; simp
    have h1 : (fun k : ℕ ↦ (k : ℝ)) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (2 : ℝ) := by
      refine isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
      simpa using show (k : ℝ) ^ (1 : ℝ) ≤ (k : ℝ) ^ (2 : ℝ) from
        Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
    have h0 : (fun _ : ℕ ↦ (1 : ℝ)) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (2 : ℝ) := by
      refine isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [norm_one, Real.norm_of_nonneg (by positivity), one_mul]
      exact Real.one_le_rpow hk1 (by norm_num)
    have hsum : (fun k : ℕ ↦ (a - n - 1) ^ 4 *
        (2 * (k : ℝ) ^ 2 +
          (-8 * a + 4 * b + 6 * n + 2) * (k : ℝ) +
          (10 * a ^ 2 - 8 * a * b - 14 * a * n - 6 * a + 2 * b ^ 2 + 6 * b * n + 2 * b +
            5 * n ^ 2 + 4 * n + 1))) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (2 : ℝ) := by
      refine IsBigO.const_mul_left ?_ _
      have h0c : (fun _ : ℕ ↦ 10 * a ^ 2 - 8 * a * b - 14 * a * n - 6 * a + 2 * b ^ 2 +
          6 * b * n + 2 * b + 5 * n ^ 2 + 4 * n + 1) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (2 : ℝ) := by
        simpa [mul_one] using
          h0.const_mul_left (10 * a ^ 2 - 8 * a * b - 14 * a * n - 6 * a + 2 * b ^ 2 +
            6 * b * n + 2 * b + 5 * n ^ 2 + 4 * n + 1)
      exact ((h2.const_mul_left 2).add (h1.const_mul_left _)).add h0c
    refine hsum.congr' ?_ EventuallyEq.rfl
    filter_upwards with k; ring
  have hprod : (fun k : ℕ ↦ G a b n k) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (8 * a - 4 * n - 4) * (k : ℝ) ^ (2 : ℝ) := by
    refine ((bracket_isBigO a b n).mul hpoly).congr' ?_ EventuallyEq.rfl
    filter_upwards with k; rw [G_def]
  have hpow : (fun k : ℕ ↦ G a b n k) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (8 * a - 4 * n - 2) := by
    refine hprod.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    rw [← Real.rpow_add hk_pos]
    exact congrArg ((k : ℝ) ^ ·) (by ring)
  have hexp : 0 < -(8 * a - 4 * n - 2) := by linarith
  have ht0 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (8 * a - 4 * n - 2)) atTop (𝓝 0) := by
    have hreal : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ (-(8 * a - 4 * n - 2)))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop)
    refine hreal.congr fun k ↦ ?_
    rw [← Real.rpow_neg (Nat.cast_nonneg k), neg_neg]
  exact hpow.trans_tendsto ht0

private lemma uv_telescoping_poly (u v : ℝ) :
    (u - v) ^ 5 * (u + v) + 2 * (2 * u - 2 * v + 1) * ((u + v - 1) * v ^ 4) =
      (u ^ 2 - 4 * u * v + 5 * v ^ 2) * u ^ 4 -
        (u ^ 2 - 4 * u * v + 2 * u + 5 * v ^ 2 - 6 * v + 2) * v ^ 4 := by
  ring

private lemma telescoping_step_alg (C d u v : ℝ) :
    (u - v) ^ 5 * (C * d ^ 4 * (u + v)) +
        2 * (2 * u - 2 * v + 1) * d ^ 4 * (C * ((u + v - 1) * v ^ 4)) =
      C * d ^ 4 * ((u ^ 2 - 4 * u * v + 5 * v ^ 2) * u ^ 4) -
        C * d ^ 4 * ((u ^ 2 - 4 * u * v + 2 * u + 5 * v ^ 2 - 6 * v + 2) * v ^ 4) := by
  have hp := uv_telescoping_poly u v
  calc (u - v) ^ 5 * (C * d ^ 4 * (u + v)) +
        2 * (2 * u - 2 * v + 1) * d ^ 4 * (C * ((u + v - 1) * v ^ 4))
      = C * d ^ 4 * ((u - v) ^ 5 * (u + v) +
          2 * (2 * u - 2 * v + 1) * ((u + v - 1) * v ^ 4)) := by ring
    _ = C * d ^ 4 * ((u ^ 2 - 4 * u * v + 5 * v ^ 2) * u ^ 4 -
          (u ^ 2 - 4 * u * v + 2 * u + 5 * v ^ 2 - 6 * v + 2) * v ^ 4) := by rw [hp]
    _ = C * d ^ 4 * ((u ^ 2 - 4 * u * v + 5 * v ^ 2) * u ^ 4) -
          C * d ^ 4 * ((u ^ 2 - 4 * u * v + 2 * u + 5 * v ^ 2 - 6 * v + 2) * v ^ 4) := by ring

private lemma fx1_alg (A B₂ d uv : ℝ) :
    A ^ 4 * (d * B₂) ^ 4 * uv = (A ^ 4 * B₂ ^ 4) * d ^ 4 * uv := by ring

private lemma fx0_alg (A B₂ v uv1 : ℝ) :
    A ^ 4 * (v * B₂) ^ 4 * uv1 = (A ^ 4 * B₂ ^ 4) * (uv1 * v ^ 4) := by ring

private lemma gx1_alg (A B₂ d u Q1 : ℝ) :
    ((u * A) ^ 4 * B₂ ^ 4) * (d ^ 4 * Q1) = (A ^ 4 * B₂ ^ 4) * d ^ 4 * (Q1 * u ^ 4) := by ring

private lemma gx0_alg (A B₂ d v Q0 : ℝ) :
    (A ^ 4 * (v * B₂) ^ 4) * (d ^ 4 * Q0) = (A ^ 4 * B₂ ^ 4) * d ^ 4 * (Q0 * v ^ 4) := by ring

private lemma q0_uv_eq (a b n kr : ℝ) :
    10 * a ^ 2 - 8 * a * b - 8 * a * kr - 14 * a * n - 6 * a +
      2 * b ^ 2 + 4 * b * kr + 6 * b * n + 2 * b +
      2 * kr ^ 2 + 6 * kr * n + 2 * kr + 5 * n ^ 2 + 4 * n + 1 =
      (a + (kr + b)) ^ 2 - 4 * (a + (kr + b)) * (1 + n - a + (kr + b)) +
        2 * (a + (kr + b)) + 5 * (1 + n - a + (kr + b)) ^ 2 -
        6 * (1 + n - a + (kr + b)) + 2 := by
  ring

private lemma q1_uv_eq (a b n kr : ℝ) :
    10 * a ^ 2 - 8 * a * b - 8 * a * (kr + 1) - 14 * a * n - 6 * a +
      2 * b ^ 2 + 4 * b * (kr + 1) + 6 * b * n + 2 * b +
      2 * (kr + 1) ^ 2 + 6 * (kr + 1) * n + 2 * (kr + 1) + 5 * n ^ 2 + 4 * n + 1 =
      (a + (kr + b)) ^ 2 - 4 * (a + (kr + b)) * (1 + n - a + (kr + b)) +
        5 * (1 + n - a + (kr + b)) ^ 2 := by
  ring

/-- Exact Wilf--Zeilberger telescoping identity (`main.tex:443`):
`p₁(n) F(n + 1, k) + p₂(n) F(n, k) = G(n, k + 1) - G(n, k)`, holding unconditionally across zeros
of `n + 2 k + 2 b` and across denominator Gamma poles `1 + n - a + k + b ∈ -ℕ`. -/
theorem telescoping_step {a b n : ℝ} (hGab : Real.Gamma (a + b) ≠ 0)
    (hGna : Real.Gamma (1 + n - a) ≠ 0) (k : ℕ) :
    p₁ a n * F a b (n + 1) k + p₂ a n * F a b n k = G a b n (k + 1) - G a b n k := by
  have hax_ne : a + ((k : ℝ) + b) ≠ 0 := by
    intro h0
    have heq : a + b = -((k : ℕ) : ℝ) := by linarith
    exact hGab (heq ▸ Real.Gamma_neg_nat_eq_zero k)
  have hd_ne : 1 + n - a ≠ 0 := fun h0 ↦ hGna (by rw [h0, Real.Gamma_zero])
  have hFx1 : F a b (n + 1) k =
      ((pochhammer a ((k : ℝ) + b)) ^ 4 * (pochhammer (1 + n - a) ((k : ℝ) + b + 1))⁻¹ ^ 4) *
        (1 + n - a) ^ 4 * ((a + ((k : ℝ) + b)) + (1 + n - a + ((k : ℝ) + b))) := by
    rw [F_eq]
    have h1 : 1 + (n + 1) - a = 1 + n - a + 1 := by ring
    have h2 : n + 1 + 2 * (k : ℝ) + 2 * b =
        (a + ((k : ℝ) + b)) + (1 + n - a + ((k : ℝ) + b)) := by ring
    have h3 : (pochhammer (1 + n - a + 1) ((k : ℝ) + b))⁻¹ =
        (1 + n - a) * (pochhammer (1 + n - a) ((k : ℝ) + b + 1))⁻¹ := by
      rw [pochhammer_add_one_left (1 + n - a) ((k : ℝ) + b), mul_inv, ← mul_assoc,
        mul_inv_cancel₀ hd_ne, one_mul]
    rw [h1, h2, div_eq_mul_inv, ← inv_pow, h3]
    exact fx1_alg _ _ _ _
  have hFx0 : F a b n k =
      ((pochhammer a ((k : ℝ) + b)) ^ 4 * (pochhammer (1 + n - a) ((k : ℝ) + b + 1))⁻¹ ^ 4) *
        (((a + ((k : ℝ) + b)) + (1 + n - a + ((k : ℝ) + b)) - 1) *
          (1 + n - a + ((k : ℝ) + b)) ^ 4) := by
    rw [F_eq]
    have h2 : n + 2 * (k : ℝ) + 2 * b =
        (a + ((k : ℝ) + b)) + (1 + n - a + ((k : ℝ) + b)) - 1 := by ring
    rw [h2, div_eq_mul_inv, ← inv_pow,
      inv_pochhammer_eq_add_mul_inv_add_one (1 + n - a) ((k : ℝ) + b)]
    exact fx0_alg _ _ _ _
  have han : (a - n - 1) ^ 4 = (1 + n - a) ^ 4 := by ring
  have hGx1 : G a b n (k + 1) =
      ((pochhammer a ((k : ℝ) + b)) ^ 4 * (pochhammer (1 + n - a) ((k : ℝ) + b + 1))⁻¹ ^ 4) *
        (1 + n - a) ^ 4 *
        (((a + ((k : ℝ) + b)) ^ 2 - 4 * (a + ((k : ℝ) + b)) * (1 + n - a + ((k : ℝ) + b)) +
          5 * (1 + n - a + ((k : ℝ) + b)) ^ 2) * (a + ((k : ℝ) + b)) ^ 4) := by
    rw [G_eq]
    have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_succ k
    have hx1 : (k : ℝ) + 1 + b = ((k : ℝ) + b) + 1 := by ring
    rw [hk1, hx1, q1_uv_eq, han, pochhammer_add_one_right a ((k : ℝ) + b) hax_ne,
      div_eq_mul_inv, ← inv_pow]
    exact gx1_alg _ _ _ _ _
  have hGx0 : G a b n k =
      ((pochhammer a ((k : ℝ) + b)) ^ 4 * (pochhammer (1 + n - a) ((k : ℝ) + b + 1))⁻¹ ^ 4) *
        (1 + n - a) ^ 4 *
        (((a + ((k : ℝ) + b)) ^ 2 - 4 * (a + ((k : ℝ) + b)) * (1 + n - a + ((k : ℝ) + b)) +
          2 * (a + ((k : ℝ) + b)) + 5 * (1 + n - a + ((k : ℝ) + b)) ^ 2 -
          6 * (1 + n - a + ((k : ℝ) + b)) + 2) * (1 + n - a + ((k : ℝ) + b)) ^ 4) := by
    rw [G_eq, q0_uv_eq, han, div_eq_mul_inv, ← inv_pow,
      inv_pochhammer_eq_add_mul_inv_add_one (1 + n - a) ((k : ℝ) + b)]
    exact gx0_alg _ _ _ _ _
  have hp1 : p₁ a n = ((a + ((k : ℝ) + b)) - (1 + n - a + ((k : ℝ) + b))) ^ 5 := by
    rw [p₁_def]; ring
  have hp2 : p₂ a n =
      2 * (2 * (a + ((k : ℝ) + b)) - 2 * (1 + n - a + ((k : ℝ) + b)) + 1) *
        (1 + n - a) ^ 4 := by
    rw [p₂_def, han]
    have h4 : 4 * a - 2 * n - 1 =
        2 * (a + ((k : ℝ) + b)) - 2 * (1 + n - a + ((k : ℝ) + b)) + 1 := by ring
    rw [h4]
  rw [hFx1, hFx0, hGx1, hGx0, hp1, hp2]
  exact telescoping_step_alg
    ((pochhammer a ((k : ℝ) + b)) ^ 4 * (pochhammer (1 + n - a) ((k : ℝ) + b + 1))⁻¹ ^ 4)
    (1 + n - a) (a + ((k : ℝ) + b)) (1 + n - a + ((k : ℝ) + b))

/-- First-order inhomogeneous recursion `f(n, b) = r₁(n, b) + r₂(n) * f(n + 1, b)`
(`main.tex:448-451`) for `a < (2 * n + 1) / 4`. -/
theorem f_add_one_eq_r₁_add_r₂_mul {a b n : ℝ} (ha : a < (2 * n + 1) / 4)
    (hGab : Real.Gamma (a + b) ≠ 0) (hGna : Real.Gamma (1 + n - a) ≠ 0) :
    f a b n = r₁ a b n + r₂ a n * f a b (n + 1) := by
  have hna_ne : 1 + n - a ≠ 0 := fun h0 ↦ hGna (by rw [h0, Real.Gamma_zero])
  have han_ne : a - n - 1 ≠ 0 := fun h0 ↦ hna_ne (by linarith)
  have hp2_ne : p₂ a n ≠ 0 := by
    rw [p₂_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by linarith)) (pow_ne_zero 4 han_ne)
  have ha1 : a < (2 * (n + 1) + 1) / 4 := by linarith
  have hrec := wilf_recursion_of_telescoping (F := fun m k ↦ if m = 0 then F a b n k
      else F a b (n + 1) k) (G := G a b n) (n := 0) (p₁ := p₁ a n) (p₂ := p₂ a n) hp2_ne
    (fun k ↦ by simp only [zero_add, one_ne_zero, ↓reduceIte]; exact telescoping_step hGab hGna k)
    (tendsto_G_atTop_zero ha)
    (by simpa using summable_F (b := b) ha)
    (by simpa using summable_F (b := b) ha1)
  simp only [↓reduceIte, zero_add, one_ne_zero] at hrec
  rw [f_def, f_def, r₁_def, r₂_def, hrec]
  ring

/-- `b`-shift recurrence `f(a, b + 1, n) = f(a, b, n) - F(a, b, n, 0)` (`main.tex:631-635`). -/
theorem f_b_succ {a b n : ℝ} (ha : a < (2 * n + 1) / 4) :
    f a (b + 1) n = f a b n - F a b n 0 := by
  have hshift (k : ℕ) : F a (b + 1) n k = F a b n (k + 1) := by
    rw [F_def, F_def]
    have h1 : (k : ℝ) + (b + 1) = ((k + 1 : ℕ) : ℝ) + b := by push_cast; ring
    have h2 : n + 2 * (k : ℝ) + 2 * (b + 1) = n + 2 * ((k + 1 : ℕ) : ℝ) + 2 * b := by
      push_cast; ring
    rw [h1, h2]
  rw [f_def, f_def]
  simp_rw [hshift]
  have h0 := (summable_F (a := a) (b := b) (n := n) ha).sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at h0
  linarith

/-- Backward `b`-shift `f(a, b - 1, n) = f(a, b, n) + F(a, b - 1, n, 0)`. -/
theorem f_b_sub_one {a b n : ℝ} (ha : a < (2 * n + 1) / 4) :
    f a (b - 1) n = f a b n + F a (b - 1) n 0 := by
  have h := f_b_succ (a := a) (b := b - 1) (n := n) ha
  rw [sub_add_cancel] at h
  linarith

/-- Exact `(a, b, n) ↦ (a + 1, b - 1, n + 2)` parameter shift:
`f(a, b, n) = (a / (1 + n - a))^4 * f(a + 1, b - 1, n + 2)` whenever `a ≠ 0` and
`1 + n - a ≠ 0`. -/
theorem f_shift_a_b_n {a b n : ℝ} (ha0 : a ≠ 0) (hd0 : 1 + n - a ≠ 0) :
    f a b n = (a / (1 + n - a)) ^ 4 * f (a + 1) (b - 1) (n + 2) := by
  have hterm (k : ℕ) : F a b n k = (a / (1 + n - a)) ^ 4 * F (a + 1) (b - 1) (n + 2) k := by
    rw [F_eq, F_eq]
    have h1 : 1 + (n + 2) - (a + 1) = (1 + n - a) + 1 := by ring
    have h2 : (k : ℝ) + (b - 1) + 1 = (k : ℝ) + b := by ring
    have h3 : (n + 2) + 2 * (k : ℝ) + 2 * (b - 1) = n + 2 * (k : ℝ) + 2 * b := by ring
    rw [h1, h3]
    have hnum : pochhammer a ((k : ℝ) + b) = a * pochhammer (a + 1) ((k : ℝ) + (b - 1)) := by
      simpa [h2] using pochhammer_add_one_left a ((k : ℝ) + (b - 1))
    have hden : pochhammer (1 + n - a) ((k : ℝ) + b) =
        (1 + n - a) * pochhammer ((1 + n - a) + 1) ((k : ℝ) + (b - 1)) := by
      simpa [h2] using pochhammer_add_one_left (1 + n - a) ((k : ℝ) + (b - 1))
    rw [hnum, hden, mul_pow, mul_pow]
    by_cases hB : pochhammer ((1 + n - a) + 1) ((k : ℝ) + (b - 1)) = 0
    · simp [hB]
    · field_simp [ha0, hd0, hB]
  rw [f_def, f_def, ← tsum_mul_left]
  exact tsum_congr hterm

end Papers.arxiv_2502_15249
