module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhangi Saraf, Narmada Varadarajan,
   "Integer points in dilates of polytopes", arXiv:2510.16481, https://arxiv.org/abs/2510.16481v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16481.HadamardPolytope
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Papers.arxiv_2510_16481.LargeDilates
import Papers.arxiv_2510_16481.SmallDilates
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Unified Main Theorem (Theorem 1, Repaired) for `arXiv:2510.16481`

Assembles the four dilate regimes of Theorem 1 (`main.tex`, lines 200–211) from `SmallDilates`
(Cases 1–2) and `LargeDilates` (Cases 3a–3b repaired), together with a simultaneous four-regime
joint non-vacuity witness at `m = 18, ε = 1 / 10`.

## Main declarations

- `Papers.arxiv_2510_16481.thm1_repaired`: unified four-regime lower bound on
  `hadamardIntCard m d` in `Real.logb 2` form with explicit Case 1–2 constants (`3 / 16` and
  `3 / 112`) and repaired Case 3b bounds (`d ^ (2 * ε / (1 + 2 * ε)) / 4` and `d ^ ε / 4`).
- `Papers.arxiv_2510_16481.thm1_repaired_omega`: existential-constant (`\Omega`) formulation of
  `thm1_repaired` matching the asymptotic presentation of Cases 1–2.
- `Papers.arxiv_2510_16481.thm1_repaired_log`: unified four-regime lower bound in
  natural-logarithm (`Real.log`) form.
- `Papers.arxiv_2510_16481.thm1_repaired_log_omega`: existential-constant (`\Omega`) formulation
  of `thm1_repaired_log`.
- `Papers.arxiv_2510_16481.thm1_joint_four_regime_witness`,
  `Papers.arxiv_2510_16481.thm1_log_joint_four_regime_witness`: simultaneous non-vacuity
  witnesses at `m = 18, ε = 1 / 10` inhabiting all four regimes with nontrivial bounds strictly
  exceeding `1`.

## Source correspondence

`main.tex`, Section 2, Theorem 1 (lines 200–211).

## Formalization Notes

In `main.tex:208, 425–441` (Theorem 1, Case 3b), the originally stated lower bound
`(d ^ (2 * ε) / 4) ^ n` does not hold in general (disproved asymptotically and concretely in
`ErrataCounterexamples`); the unified theorems here state the repaired Case 3b bounds
`((d : ℝ) ^ (2 * ε / (1 + 2 * ε)) / 4) ^ (2 ^ m)` and `((d : ℝ) ^ ε / 4) ^ (2 ^ m)`.
-/

public section

namespace Papers.arxiv_2510_16481

/-! ### Unified Theorem 1 (repaired) in base-2 and natural logarithm forms -/

section UnifiedTheorem1

/-- **Theorem 1 (Repaired, `main.tex:200–211`)** in base-2 logarithm form:
for every `1 ≤ m`, `0 < ε < 1 / 2`, and `d < 2 ^ m * Real.logb 2 (2 ^ m)`, the lattice-point
count `hadamardIntCard m d` satisfies the explicit lower bounds across all four dilate regimes
(with Case 3b repaired to `(d ^ (2 * ε / (1 + 2 * ε)) / 4) ^ (2 ^ m)` and `(d ^ ε / 4) ^ (2 ^ m)`).
-/
theorem thm1_repaired {m d : ℕ} {ε : ℝ} (hm : 1 ≤ m) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hd : (d : ℝ) < (2 ^ m : ℝ) * Real.logb 2 (2 ^ m)) :
    ((d : ℝ) ≤ Real.logb 2 (2 ^ m) / 4 →
      (2 ^ m : ℝ) ^ ((3 / 16 : ℝ) * (d : ℝ) * Real.logb 2 (2 ^ m)) ≤
        (hadamardIntCard m d : ℝ)) ∧
    ((Real.logb 2 (2 ^ m) / 4 ≤ (d : ℝ) ∧
        (d : ℝ) ≤ (Real.logb 2 (2 ^ m)) ^ (3 / 2 : ℝ)) →
      (2 ^ m : ℝ) ^ ((3 / 112 : ℝ) * (Real.logb 2 (2 ^ m)) ^ 2) ≤
        (hadamardIntCard m d : ℝ)) ∧
    (((Real.logb 2 (2 ^ m)) ^ (3 / 2 : ℝ) ≤ (d : ℝ) ∧
        (d : ℝ) ≤ ((2 ^ m : ℝ) * Real.logb 2 (2 ^ m)) ^ (1 / 2 - ε)) →
      (2 ^ m : ℝ) ^ (ε * (d : ℝ) ^ 2 / (2 * Real.logb 2 (2 ^ m))) ≤
        (hadamardIntCard m d : ℝ)) ∧
    (((2 ^ m : ℝ) * Real.logb 2 (2 ^ m)) ^ (1 / 2 + ε) ≤ (d : ℝ) →
      ((d : ℝ) ^ (2 * ε / (1 + 2 * ε)) / 4) ^ (2 ^ m) ≤ (hadamardIntCard m d : ℝ) ∧
      ((d : ℝ) ^ ε / 4) ^ (2 ^ m) ≤ (hadamardIntCard m d : ℝ)) := by
  refine ⟨fun h1 ↦ thm1_case1_small_dilates h1, fun ⟨h2l, h2r⟩ ↦
    thm1_case2_intermediate_dilates h2l h2r, fun ⟨h3l, h3r⟩ ↦
    thm1_case3a_medium_dilates hm hε0 hε1 h3l h3r, fun h4 ↦
    ⟨thm1_case3b_repaired_large_dilates_tight hε0 hε1 h4 hd,
      thm1_case3b_repaired_large_dilates hε0 hε1 h4 hd⟩⟩

/-- **Theorem 1 (Repaired, existential `\Omega` constants)** in `Real.logb 2`
form: there exist absolute constants `c₁ > 0` and `c₂ > 0` making all four dilate regimes hold
uniformly for all `1 ≤ m`, `0 < ε < 1 / 2`, and `d < 2 ^ m * Real.logb 2 (2 ^ m)`. -/
theorem thm1_repaired_omega :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ {m d : ℕ} {ε : ℝ},
      1 ≤ m → 0 < ε → ε < 1 / 2 → (d : ℝ) < (2 ^ m : ℝ) * Real.logb 2 (2 ^ m) →
      ((d : ℝ) ≤ Real.logb 2 (2 ^ m) / 4 →
        (2 ^ m : ℝ) ^ (c₁ * (d : ℝ) * Real.logb 2 (2 ^ m)) ≤ (hadamardIntCard m d : ℝ)) ∧
      ((Real.logb 2 (2 ^ m) / 4 ≤ (d : ℝ) ∧
          (d : ℝ) ≤ (Real.logb 2 (2 ^ m)) ^ (3 / 2 : ℝ)) →
        (2 ^ m : ℝ) ^ (c₂ * (Real.logb 2 (2 ^ m)) ^ 2) ≤ (hadamardIntCard m d : ℝ)) ∧
      (((Real.logb 2 (2 ^ m)) ^ (3 / 2 : ℝ) ≤ (d : ℝ) ∧
          (d : ℝ) ≤ ((2 ^ m : ℝ) * Real.logb 2 (2 ^ m)) ^ (1 / 2 - ε)) →
        (2 ^ m : ℝ) ^ (ε * (d : ℝ) ^ 2 / (2 * Real.logb 2 (2 ^ m))) ≤
          (hadamardIntCard m d : ℝ)) ∧
      (((2 ^ m : ℝ) * Real.logb 2 (2 ^ m)) ^ (1 / 2 + ε) ≤ (d : ℝ) →
        ((d : ℝ) ^ (2 * ε / (1 + 2 * ε)) / 4) ^ (2 ^ m) ≤ (hadamardIntCard m d : ℝ) ∧
        ((d : ℝ) ^ ε / 4) ^ (2 ^ m) ≤ (hadamardIntCard m d : ℝ)) :=
  ⟨3 / 16, by norm_num, 3 / 112, by norm_num,
    fun hm hε0 hε1 hd ↦ thm1_repaired hm hε0 hε1 hd⟩

/-- **Theorem 1 (Repaired, `main.tex:200–211`)** in natural-logarithm form:
for every `1 ≤ m`, `0 < ε < 1 / 2`, and `d < 2 ^ m * Real.log (2 ^ m)`, the lattice-point count
`hadamardIntCard m d` satisfies the explicit lower bounds across all four dilate regimes. -/
theorem thm1_repaired_log {m d : ℕ} {ε : ℝ} (hm : 1 ≤ m) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hd : (d : ℝ) < (2 ^ m : ℝ) * Real.log (2 ^ m)) :
    ((d : ℝ) ≤ Real.log (2 ^ m) / 4 →
      (2 ^ m : ℝ) ^ ((3 / (16 * Real.log 2)) * (d : ℝ) * Real.log (2 ^ m)) ≤
        (hadamardIntCard m d : ℝ)) ∧
    ((Real.log (2 ^ m) / 4 ≤ (d : ℝ) ∧
        (d : ℝ) ≤ (Real.log (2 ^ m)) ^ (3 / 2 : ℝ)) →
      (2 ^ m : ℝ) ^ ((3 / (128 * Real.log 2)) * (Real.log (2 ^ m)) ^ 2) ≤
        (hadamardIntCard m d : ℝ)) ∧
    (((Real.log (2 ^ m)) ^ (3 / 2 : ℝ) ≤ (d : ℝ) ∧
        (d : ℝ) ≤ ((2 ^ m : ℝ) * Real.log (2 ^ m)) ^ (1 / 2 - ε)) →
      (2 ^ m : ℝ) ^ (ε * (d : ℝ) ^ 2 / (2 * Real.log (2 ^ m))) ≤
        (hadamardIntCard m d : ℝ)) ∧
    (((2 ^ m : ℝ) * Real.log (2 ^ m)) ^ (1 / 2 + ε) ≤ (d : ℝ) →
      ((d : ℝ) ^ (2 * ε / (1 + 2 * ε)) / 4) ^ (2 ^ m) ≤ (hadamardIntCard m d : ℝ) ∧
      ((d : ℝ) ^ ε / 4) ^ (2 ^ m) ≤ (hadamardIntCard m d : ℝ)) := by
  refine ⟨fun h1 ↦ thm1_case1_small_dilates_log h1, fun ⟨h2l, h2r⟩ ↦
    thm1_case2_intermediate_dilates_log h2l h2r, fun ⟨h3l, h3r⟩ ↦
    thm1_case3a_medium_dilates_log hm hε0 hε1 h3l h3r, fun h4 ↦
    ⟨thm1_case3b_repaired_large_dilates_tight_log hε0 hε1 h4 hd,
      thm1_case3b_repaired_large_dilates_log hε0 hε1 h4 hd⟩⟩

/-- **Theorem 1 (Repaired, existential `\Omega` constants)** in `Real.log` form.
-/
theorem thm1_repaired_log_omega :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ {m d : ℕ} {ε : ℝ},
      1 ≤ m → 0 < ε → ε < 1 / 2 → (d : ℝ) < (2 ^ m : ℝ) * Real.log (2 ^ m) →
      ((d : ℝ) ≤ Real.log (2 ^ m) / 4 →
        (2 ^ m : ℝ) ^ (c₁ * (d : ℝ) * Real.log (2 ^ m)) ≤ (hadamardIntCard m d : ℝ)) ∧
      ((Real.log (2 ^ m) / 4 ≤ (d : ℝ) ∧
          (d : ℝ) ≤ (Real.log (2 ^ m)) ^ (3 / 2 : ℝ)) →
        (2 ^ m : ℝ) ^ (c₂ * (Real.log (2 ^ m)) ^ 2) ≤ (hadamardIntCard m d : ℝ)) ∧
      (((Real.log (2 ^ m)) ^ (3 / 2 : ℝ) ≤ (d : ℝ) ∧
          (d : ℝ) ≤ ((2 ^ m : ℝ) * Real.log (2 ^ m)) ^ (1 / 2 - ε)) →
        (2 ^ m : ℝ) ^ (ε * (d : ℝ) ^ 2 / (2 * Real.log (2 ^ m))) ≤
          (hadamardIntCard m d : ℝ)) ∧
      (((2 ^ m : ℝ) * Real.log (2 ^ m)) ^ (1 / 2 + ε) ≤ (d : ℝ) →
        ((d : ℝ) ^ (2 * ε / (1 + 2 * ε)) / 4) ^ (2 ^ m) ≤ (hadamardIntCard m d : ℝ) ∧
        ((d : ℝ) ^ ε / 4) ^ (2 ^ m) ≤ (hadamardIntCard m d : ℝ)) :=
  ⟨3 / (16 * Real.log 2),
    div_pos (by norm_num) (mul_pos (by norm_num) (Real.log_pos (by norm_num))),
    3 / (128 * Real.log 2),
    div_pos (by norm_num) (mul_pos (by norm_num) (Real.log_pos (by norm_num))),
    fun hm hε0 hε1 hd ↦ thm1_repaired_log hm hε0 hε1 hd⟩

end UnifiedTheorem1

/-! ### Simultaneous four-regime joint non-vacuity witnesses -/

section SimultaneousWitnesses

private lemma logb_two_pow_eighteen : Real.logb 2 ((2 : ℝ) ^ (18 : ℕ)) = 18 := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  norm_num

private lemma le_rpow_three_halves_of_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 3) :
    a ≤ b ^ (3 / 2 : ℝ) := by
  by_contra hlt
  have h2 := pow_lt_pow_left₀ (lt_of_not_ge hlt) (by positivity) (by norm_num : 2 ≠ 0)
  rw [← Real.rpow_natCast (b ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hb,
    show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at h2
  linarith

private lemma rpow_three_halves_le_of_cubed {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 3 ≤ b ^ 2) : a ^ (3 / 2 : ℝ) ≤ b := by
  by_contra hlt
  have h2 := pow_lt_pow_left₀ (lt_of_not_ge hlt) hb (by norm_num : 2 ≠ 0)
  rw [← Real.rpow_natCast (a ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul ha,
    show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at h2
  linarith

private lemma le_rpow_two_fifths_of_pow_five {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 5 ≤ b ^ 2) :
    a ≤ b ^ (2 / 5 : ℝ) := by
  by_contra hlt
  have h5 := pow_lt_pow_left₀ (lt_of_not_ge hlt) (by positivity) (by norm_num : 5 ≠ 0)
  rw [← Real.rpow_natCast (b ^ (2 / 5 : ℝ)) 5, ← Real.rpow_mul hb,
    show (2 / 5 : ℝ) * (5 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at h5
  linarith

private lemma rpow_three_fifths_le_of_cubed {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 3 ≤ b ^ 5) : a ^ (3 / 5 : ℝ) ≤ b := by
  by_contra hlt
  have h5 := pow_lt_pow_left₀ (lt_of_not_ge hlt) hb (by norm_num : 5 ≠ 0)
  rw [← Real.rpow_natCast (a ^ (3 / 5 : ℝ)) 5, ← Real.rpow_mul ha,
    show (3 / 5 : ℝ) * (5 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at h5
  linarith

/-- Simultaneous joint non-vacuity witness for `thm1_repaired` at `m = 18, ε = 1 / 10`: all four
dilate regimes (`d₁ = 4`, `d₂ = 10`, `d₃ₐ = 100`, `d₃ᵦ = 2000000`) are jointly inhabited with
nontrivial lower bounds strictly exceeding `1`. -/
theorem thm1_joint_four_regime_witness :
    (1 : ℕ) ≤ 18 ∧ (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) < 1 / 2 ∧
    ((4 : ℝ) ≤ Real.logb 2 (2 ^ 18) / 4 ∧
      (4 : ℝ) < (2 ^ 18 : ℝ) * Real.logb 2 (2 ^ 18) ∧
      (1 : ℝ) < (2 ^ 18 : ℝ) ^ ((3 / 16 : ℝ) * (4 : ℝ) * Real.logb 2 (2 ^ 18)) ∧
      (2 ^ 18 : ℝ) ^ ((3 / 16 : ℝ) * (4 : ℝ) * Real.logb 2 (2 ^ 18)) ≤
        (hadamardIntCard 18 4 : ℝ)) ∧
    ((Real.logb 2 (2 ^ 18) / 4 ≤ (10 : ℝ) ∧
        (10 : ℝ) ≤ (Real.logb 2 (2 ^ 18)) ^ (3 / 2 : ℝ)) ∧
      (10 : ℝ) < (2 ^ 18 : ℝ) * Real.logb 2 (2 ^ 18) ∧
      (1 : ℝ) < (2 ^ 18 : ℝ) ^ ((3 / 112 : ℝ) * (Real.logb 2 (2 ^ 18)) ^ 2) ∧
      (2 ^ 18 : ℝ) ^ ((3 / 112 : ℝ) * (Real.logb 2 (2 ^ 18)) ^ 2) ≤
        (hadamardIntCard 18 10 : ℝ)) ∧
    (((Real.logb 2 (2 ^ 18)) ^ (3 / 2 : ℝ) ≤ (100 : ℝ) ∧
        (100 : ℝ) ≤ ((2 ^ 18 : ℝ) * Real.logb 2 (2 ^ 18)) ^ (1 / 2 - (1 / 10 : ℝ))) ∧
      (100 : ℝ) < (2 ^ 18 : ℝ) * Real.logb 2 (2 ^ 18) ∧
      (1 : ℝ) <
        (2 ^ 18 : ℝ) ^ ((1 / 10 : ℝ) * (100 : ℝ) ^ 2 / (2 * Real.logb 2 (2 ^ 18))) ∧
      (2 ^ 18 : ℝ) ^ ((1 / 10 : ℝ) * (100 : ℝ) ^ 2 / (2 * Real.logb 2 (2 ^ 18))) ≤
        (hadamardIntCard 18 100 : ℝ)) ∧
    (((2 ^ 18 : ℝ) * Real.logb 2 (2 ^ 18)) ^ (1 / 2 + (1 / 10 : ℝ)) ≤ (2000000 : ℝ) ∧
      (2000000 : ℝ) < (2 ^ 18 : ℝ) * Real.logb 2 (2 ^ 18) ∧
      (1 : ℝ) < ((2000000 : ℝ) ^ (1 / 10 : ℝ) / 4) ^ (2 ^ 18) ∧
      ((2000000 : ℝ) ^ (1 / 10 : ℝ) / 4) ^ (2 ^ 18) ≤ (hadamardIntCard 18 2000000 : ℝ)) := by
  have hL : Real.logb 2 ((2 : ℝ) ^ (18 : ℕ)) = 18 := logb_two_pow_eighteen
  have h2_18 : (1 : ℝ) < (2 ^ 18 : ℝ) := by norm_num
  have h1_rg : (4 : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (18 : ℕ)) / 4 := by rw [hL]; norm_num
  have h1_ub : (4 : ℝ) < (2 ^ 18 : ℝ) * Real.logb 2 ((2 : ℝ) ^ (18 : ℕ)) := by rw [hL]; norm_num
  have h2_rg : Real.logb 2 ((2 : ℝ) ^ (18 : ℕ)) / 4 ≤ (10 : ℝ) ∧
      (10 : ℝ) ≤ (Real.logb 2 ((2 : ℝ) ^ (18 : ℕ))) ^ (3 / 2 : ℝ) := by
    rw [hL]
    exact ⟨by norm_num, le_rpow_three_halves_of_sq (by norm_num) (by norm_num)⟩
  have h2_ub : (10 : ℝ) < (2 ^ 18 : ℝ) * Real.logb 2 ((2 : ℝ) ^ (18 : ℕ)) := by rw [hL]; norm_num
  have h3_rg : (Real.logb 2 ((2 : ℝ) ^ (18 : ℕ))) ^ (3 / 2 : ℝ) ≤ (100 : ℝ) ∧
      (100 : ℝ) ≤ ((2 ^ 18 : ℝ) * Real.logb 2 ((2 : ℝ) ^ (18 : ℕ))) ^ (1 / 2 - (1 / 10 : ℝ)) := by
    rw [hL, show (1 / 2 - (1 / 10 : ℝ)) = 2 / 5 by norm_num]
    exact ⟨rpow_three_halves_le_of_cubed (by norm_num) (by norm_num) (by norm_num),
      le_rpow_two_fifths_of_pow_five (by norm_num) (by norm_num)⟩
  have h3_ub : (100 : ℝ) < (2 ^ 18 : ℝ) * Real.logb 2 ((2 : ℝ) ^ (18 : ℕ)) := by
    rw [hL]; norm_num
  have h4_bd := case3b_nontrivial_witness
  have h4_pow : (1 : ℝ) < ((2000000 : ℝ) ^ (1 / 10 : ℝ) / 4) ^ (2 ^ 18) :=
    one_lt_pow₀ h4_bd.2.2.2.2.1 (by positivity)
  have ht1 := (thm1_repaired (m := 18) (d := 4) (ε := (1 / 10 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) h1_ub).1 h1_rg
  have ht2 := (thm1_repaired (m := 18) (d := 10) (ε := (1 / 10 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) h2_ub).2.1 h2_rg
  have ht3 := (thm1_repaired (m := 18) (d := 100) (ε := (1 / 10 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) h3_ub).2.2.1 h3_rg
  have ht4 := (thm1_repaired (m := 18) (d := 2000000) (ε := (1 / 10 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) h4_bd.2.2.2.1).2.2.2 h4_bd.2.2.1
  have h1_lt : (1 : ℝ) < (2 ^ 18 : ℝ) ^ ((3 / 16 : ℝ) * (4 : ℝ) * Real.logb 2 (2 ^ 18)) :=
    Real.one_lt_rpow h2_18 (by rw [hL]; norm_num)
  have h2_lt : (1 : ℝ) < (2 ^ 18 : ℝ) ^ ((3 / 112 : ℝ) * (Real.logb 2 (2 ^ 18)) ^ 2) :=
    Real.one_lt_rpow h2_18 (by rw [hL]; norm_num)
  have h3_lt : (1 : ℝ) <
      (2 ^ 18 : ℝ) ^ ((1 / 10 : ℝ) * (100 : ℝ) ^ 2 / (2 * Real.logb 2 (2 ^ 18))) :=
    Real.one_lt_rpow h2_18 (by rw [hL]; norm_num)
  exact ⟨by norm_num, by norm_num, by norm_num, ⟨h1_rg, h1_ub, h1_lt, ht1⟩,
    ⟨h2_rg, h2_ub, h2_lt, ht2⟩, ⟨h3_rg, h3_ub, h3_lt, ht3⟩,
    ⟨h4_bd.2.2.1, h4_bd.2.2.2.1, h4_pow, ht4.2⟩⟩

/-- Simultaneous joint non-vacuity witness for `thm1_repaired_log` at `m = 18, ε = 1 / 10`: all
four dilate regimes (`d₁ = 3`, `d₂ = 10`, `d₃ₐ = 100`, `d₃ᵦ = 2000000`) are jointly inhabited with
nontrivial lower bounds strictly exceeding `1`. -/
theorem thm1_log_joint_four_regime_witness :
    (1 : ℕ) ≤ 18 ∧ (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) < 1 / 2 ∧
    ((3 : ℝ) ≤ Real.log (2 ^ 18) / 4 ∧
      (3 : ℝ) < (2 ^ 18 : ℝ) * Real.log (2 ^ 18) ∧
      (1 : ℝ) < (2 ^ 18 : ℝ) ^ ((3 / (16 * Real.log 2)) * (3 : ℝ) * Real.log (2 ^ 18)) ∧
      (2 ^ 18 : ℝ) ^ ((3 / (16 * Real.log 2)) * (3 : ℝ) * Real.log (2 ^ 18)) ≤
        (hadamardIntCard 18 3 : ℝ)) ∧
    ((Real.log (2 ^ 18) / 4 ≤ (10 : ℝ) ∧
        (10 : ℝ) ≤ (Real.log (2 ^ 18)) ^ (3 / 2 : ℝ)) ∧
      (10 : ℝ) < (2 ^ 18 : ℝ) * Real.log (2 ^ 18) ∧
      (1 : ℝ) < (2 ^ 18 : ℝ) ^ ((3 / (128 * Real.log 2)) * (Real.log (2 ^ 18)) ^ 2) ∧
      (2 ^ 18 : ℝ) ^ ((3 / (128 * Real.log 2)) * (Real.log (2 ^ 18)) ^ 2) ≤
        (hadamardIntCard 18 10 : ℝ)) ∧
    (((Real.log (2 ^ 18)) ^ (3 / 2 : ℝ) ≤ (100 : ℝ) ∧
        (100 : ℝ) ≤ ((2 ^ 18 : ℝ) * Real.log (2 ^ 18)) ^ (1 / 2 - (1 / 10 : ℝ))) ∧
      (100 : ℝ) < (2 ^ 18 : ℝ) * Real.log (2 ^ 18) ∧
      (1 : ℝ) <
        (2 ^ 18 : ℝ) ^ ((1 / 10 : ℝ) * (100 : ℝ) ^ 2 / (2 * Real.log (2 ^ 18))) ∧
      (2 ^ 18 : ℝ) ^ ((1 / 10 : ℝ) * (100 : ℝ) ^ 2 / (2 * Real.log (2 ^ 18))) ≤
        (hadamardIntCard 18 100 : ℝ)) ∧
    (((2 ^ 18 : ℝ) * Real.log (2 ^ 18)) ^ (1 / 2 + (1 / 10 : ℝ)) ≤ (2000000 : ℝ) ∧
      (2000000 : ℝ) < (2 ^ 18 : ℝ) * Real.log (2 ^ 18) ∧
      (1 : ℝ) < ((2000000 : ℝ) ^ (1 / 10 : ℝ) / 4) ^ (2 ^ 18) ∧
      ((2000000 : ℝ) ^ (1 / 10 : ℝ) / 4) ^ (2 ^ 18) ≤ (hadamardIntCard 18 2000000 : ℝ)) := by
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog18 : Real.log ((2 : ℝ) ^ (18 : ℕ)) = 18 * Real.log 2 := by
    rw [← Nat.cast_ofNat (n := 2), Real.log_pow]; norm_num
  have hL_lo : (12 : ℝ) < Real.log ((2 : ℝ) ^ (18 : ℕ)) := by rw [hlog18]; linarith
  have hL_hi : Real.log ((2 : ℝ) ^ (18 : ℕ)) < 18 := by rw [hlog18]; linarith
  have h2_18 : (1 : ℝ) < (2 ^ 18 : ℝ) := by norm_num
  have h1_rg : (3 : ℝ) ≤ Real.log ((2 : ℝ) ^ (18 : ℕ)) / 4 := by rw [hlog18]; linarith
  have h1_ub : (3 : ℝ) < (2 ^ 18 : ℝ) * Real.log ((2 : ℝ) ^ (18 : ℕ)) := by
    rw [hlog18]; nlinarith
  have h2_rg : Real.log ((2 : ℝ) ^ (18 : ℕ)) / 4 ≤ (10 : ℝ) ∧
      (10 : ℝ) ≤ (Real.log ((2 : ℝ) ^ (18 : ℕ))) ^ (3 / 2 : ℝ) := by
    refine ⟨by rw [hlog18]; linarith, ?_⟩
    have h12 : (10 : ℝ) ≤ (12 : ℝ) ^ (3 / 2 : ℝ) :=
      le_rpow_three_halves_of_sq (by norm_num) (by norm_num)
    exact h12.trans (Real.rpow_le_rpow (by norm_num) hL_lo.le (by norm_num))
  have h2_ub : (10 : ℝ) < (2 ^ 18 : ℝ) * Real.log ((2 : ℝ) ^ (18 : ℕ)) := by
    rw [hlog18]; nlinarith
  have h3_rg : (Real.log ((2 : ℝ) ^ (18 : ℕ))) ^ (3 / 2 : ℝ) ≤ (100 : ℝ) ∧
      (100 : ℝ) ≤ ((2 ^ 18 : ℝ) * Real.log ((2 : ℝ) ^ (18 : ℕ))) ^ (1 / 2 - (1 / 10 : ℝ)) := by
    rw [show (1 / 2 - (1 / 10 : ℝ)) = 2 / 5 by norm_num]
    refine ⟨?_, ?_⟩
    · exact (Real.rpow_le_rpow (by positivity) hL_hi.le (by norm_num)).trans
        (rpow_three_halves_le_of_cubed (by norm_num) (by norm_num) (by norm_num))
    · have hprod : ((2 ^ 18 : ℝ) * 12) ≤ (2 ^ 18 : ℝ) * Real.log ((2 : ℝ) ^ (18 : ℕ)) := by
        nlinarith
      exact (le_rpow_two_fifths_of_pow_five (by norm_num) (by norm_num)).trans
        (Real.rpow_le_rpow (by norm_num) hprod (by norm_num))
  have h3_ub : (100 : ℝ) < (2 ^ 18 : ℝ) * Real.log ((2 : ℝ) ^ (18 : ℕ)) := by
    rw [hlog18]; nlinarith
  have h4_lo :
      ((2 ^ 18 : ℝ) * Real.log ((2 : ℝ) ^ (18 : ℕ))) ^ (1 / 2 + (1 / 10 : ℝ)) ≤ (2000000 : ℝ) := by
    rw [show (1 / 2 + (1 / 10 : ℝ)) = 3 / 5 by norm_num]
    have hprod : (2 ^ 18 : ℝ) * Real.log ((2 : ℝ) ^ (18 : ℕ)) ≤ (2 ^ 18 : ℝ) * 18 := by nlinarith
    exact (Real.rpow_le_rpow (by positivity) hprod (by norm_num)).trans
      (rpow_three_fifths_le_of_cubed (by norm_num) (by norm_num) (by norm_num))
  have h4_ub : (2000000 : ℝ) < (2 ^ 18 : ℝ) * Real.log ((2 : ℝ) ^ (18 : ℕ)) := by
    rw [hlog18]; nlinarith
  have h4_pow : (1 : ℝ) < ((2000000 : ℝ) ^ (1 / 10 : ℝ) / 4) ^ (2 ^ 18) :=
    one_lt_pow₀ case3b_nontrivial_witness.2.2.2.2.1 (by positivity)
  have ht1 := (thm1_repaired_log (m := 18) (d := 3) (ε := (1 / 10 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) h1_ub).1 h1_rg
  have ht2 := (thm1_repaired_log (m := 18) (d := 10) (ε := (1 / 10 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) h2_ub).2.1 h2_rg
  have ht3 := (thm1_repaired_log (m := 18) (d := 100) (ε := (1 / 10 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) h3_ub).2.2.1 h3_rg
  have ht4 := (thm1_repaired_log (m := 18) (d := 2000000) (ε := (1 / 10 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) h4_ub).2.2.2 h4_lo
  have h1_lt :
      (1 : ℝ) < (2 ^ 18 : ℝ) ^ ((3 / (16 * Real.log 2)) * (3 : ℝ) * Real.log (2 ^ 18)) :=
    Real.one_lt_rpow h2_18 (mul_pos (mul_pos
      (div_pos (by norm_num) (mul_pos (by norm_num) (Real.log_pos (by norm_num))))
      (by norm_num)) (by linarith))
  have h2_lt :
      (1 : ℝ) < (2 ^ 18 : ℝ) ^ ((3 / (128 * Real.log 2)) * (Real.log (2 ^ 18)) ^ 2) :=
    Real.one_lt_rpow h2_18 (mul_pos
      (div_pos (by norm_num) (mul_pos (by norm_num) (Real.log_pos (by norm_num))))
      (sq_pos_of_pos (by linarith)))
  have h3_lt : (1 : ℝ) <
      (2 ^ 18 : ℝ) ^ ((1 / 10 : ℝ) * (100 : ℝ) ^ 2 / (2 * Real.log (2 ^ 18))) :=
    Real.one_lt_rpow h2_18 (div_pos (by norm_num) (mul_pos (by norm_num) (by linarith)))
  exact ⟨by norm_num, by norm_num, by norm_num, ⟨h1_rg, h1_ub, h1_lt, ht1⟩,
    ⟨h2_rg, h2_ub, h2_lt, ht2⟩, ⟨h3_rg, h3_ub, h3_lt, ht3⟩, ⟨h4_lo, h4_ub, h4_pow, ht4.2⟩⟩

end SimultaneousWitnesses

end Papers.arxiv_2510_16481
