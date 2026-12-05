module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "An iterative approach
   toward hypergeometric accelerations", arXiv:2505.14392, https://arxiv.org/abs/2505.14392.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2505_14392.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Papers.arxiv_2505_14392.BaseSums
import Papers.arxiv_2505_14392.FurtherAccelerations
import Papers.arxiv_2505_14392.GammaKernel
import Papers.arxiv_2505_14392.PochhammerBridge
import Papers.arxiv_2505_14392.Section5Part1
import Papers.arxiv_2505_14392.Section5Part2
import Papers.arxiv_2505_14392.UnaryTernaryAccelerations

/-!
# Unary, Ternary, and Section 5 Hypergeometric Accelerations (Examples 84–100)

This module proves in Lean with standard axioms the remaining seventeen explicit accelerated
hypergeometric series evaluations from Sections 4.3, 4.4, and 5 of John M. Campbell,
*An iterative approach toward hypergeometric accelerations* (`arXiv:2505.14392v1`), together
with the formal disproof and sharp repair of the printed erratum in Example 95.

## Main declarations

* `Papers.arxiv_2505_14392.example_84`–`Papers.arxiv_2505_14392.example_86`: first unary
  accelerations (`unary1Input`, rate `-1/4`).
* `Papers.arxiv_2505_14392.example_87`–`Papers.arxiv_2505_14392.example_93`: second unary
  accelerations (`unary2Input`, rate `16/27`).
* `Papers.arxiv_2505_14392.example_94`: ternary acceleration (`ternaryInput`, rate `1/64`).
* `Papers.arxiv_2505_14392.example_95_printed_erratum` and
  `Papers.arxiv_2505_14392.example_95_repaired`: disproof of the printed lower parameter `3/2`
  and proof of the repaired parameter `2/3` in Section 5.1 (`sec5Input1`, rate `4/27`).
* `Papers.arxiv_2505_14392.example_96`–`Papers.arxiv_2505_14392.example_100`: Sections 5.2–5.6
  accelerations (`sec5Input2`–`sec5Input6`).

## Source correspondence

* Section 4.3, Examples 84–93 (`IterativeV227.tex`, lines 2278–2388; equations `\eqref{newRT5}`,
  `\eqref{newRT9}`, `\eqref{newRT10}`, `\eqref{newRamanujantype1}`, `\eqref{recoveranother}`,
  `\eqref{202540429935PM1A}`, `\eqref{2025043072226PM2A}`).
* Section 4.4, Example 94 (`IterativeV227.tex`, lines 2408–2413;
  equation `\eqref{202505191141AM1A}`).
* Section 5, Examples 95–100 (`IterativeV227.tex`, lines 2430–2508; equations
  `\eqref{20250428911PM1A}`, `\eqref{20250401333A111111M1A}`, `\eqref{20250429148AM1A}`,
  `\eqref{motiv27bating20250423526}`, `\eqref{202504050130610000}`, `\eqref{20250651650146PM1A}`).

## Formalization notes

In Section 5 (`IterativeV227.tex`, line 904 and Example 95 at line 2430, equation
`\eqref{20250428911PM1A}`), the lower Pochhammer parameter `3/2` yields a strictly smaller tail
for every `j ≥ 1` and cannot sum to `-8 * π / (3 * √3)` (`example_95_printed_erratum`); replacing
`3/2` by `2/3` gives the valid Section 5.1 acceleration (`example_95_repaired`).
-/

public section

namespace Papers.arxiv_2505_14392

/-! ### Internal nonvanishing, base-sum, Gamma-evaluation, and Pochhammer-shift helpers -/

private lemma pos_add_nat_ne_zero {x : ℝ} (hx : 0 < x) : ∀ m : ℕ, x + m ≠ 0 :=
  fun m ↦ by positivity

private lemma neg_unit_add_nat_ne_zero {x : ℝ} (_hx0 : -1 < x) (hx1 : x < 0) :
    ∀ m : ℕ, x + m ≠ 0 := by
  intro m
  rcases m with _ | m
  · simp only [Nat.cast_zero, add_zero]; exact hx1.ne
  · push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma add_nat_ne_zero_of_mul_int {x : ℝ} {q : ℕ} {p : ℤ}
    (hx : (q : ℝ) * x = (p : ℝ)) (hnd : ¬ ((q : ℤ) ∣ p)) : ∀ m : ℕ, x + m ≠ 0 := by
  intro m hm
  have h1 : ((p + (q : ℤ) * (m : ℤ) : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by
    push_cast
    linear_combination (q : ℝ) * hm - hx
  have h2 : p + (q : ℤ) * (m : ℤ) = 0 := Int.cast_injective h1
  exact hnd ⟨-(m : ℤ), by linarith⟩

private lemma ne_int_of_mul_int {x : ℝ} {q : ℕ} {p : ℤ}
    (hx : (q : ℝ) * x = (p : ℝ)) (hnd : ¬ ((q : ℤ) ∣ p)) : ∀ z : ℤ, x ≠ (z : ℝ) := by
  intro z hz
  have h1 : ((p - (q : ℤ) * z : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by
    push_cast
    linear_combination (q : ℝ) * hz - hx
  have h2 : p - (q : ℤ) * z = 0 := Int.cast_injective h1
  exact hnd ⟨z, by linarith⟩

private lemma ne_neg_nat_of_add {x : ℝ} (hx : ∀ m : ℕ, x + m ≠ 0) :
    ∀ m : ℕ, x ≠ -(m : ℝ) := fun m hm ↦ hx m (by linarith)

private lemma poch_pos_ne (j : ℕ) (x : ℝ) (hx : 0 < x) : pochhammer x j ≠ 0 :=
  pochhammer_ne_zero_of_pos hx j

private lemma gammaKernelSum_one_left {u₁ u₂ l₂ : ℝ}
    (hu₁ : ∀ m : ℕ, u₁ + m ≠ 0) (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0)
    (hl₂ : ∀ m : ℕ, l₂ + m ≠ 0) (hconv : 0 < l₂ - u₁ - u₂) :
    gammaKernelSum u₁ u₂ 1 l₂ =
      Real.Gamma u₁ * Real.Gamma u₂ * Real.Gamma (l₂ - u₁ - u₂) /
        (Real.Gamma (l₂ - u₁) * Real.Gamma (l₂ - u₂)) := by
  simpa [gammaKernelSum_def, gammaKernelTerm_def] using
    tsum_gammaKernel_one_left (ne_neg_nat_of_add hu₁) (ne_neg_nat_of_add hu₂) hl₂ hconv

private lemma gammaKernelSum_one_right {u₁ u₂ l₁ : ℝ}
    (hu₁ : ∀ m : ℕ, u₁ + m ≠ 0) (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0)
    (hl₁ : ∀ m : ℕ, l₁ + m ≠ 0) (hconv : 0 < l₁ - u₁ - u₂) :
    gammaKernelSum u₁ u₂ l₁ 1 =
      Real.Gamma u₁ * Real.Gamma u₂ * Real.Gamma (l₁ - u₁ - u₂) /
        (Real.Gamma (l₁ - u₁) * Real.Gamma (l₁ - u₂)) := by
  simpa [gammaKernelSum_def, gammaKernelTerm_def] using
    tsum_gammaKernel_one_right (ne_neg_nat_of_add hu₁) (ne_neg_nat_of_add hu₂) hl₁ hconv

private lemma gammaKernelSum_zero_left {u₁ u₂ l₂ : ℝ}
    (hu₁ : ∀ m : ℕ, u₁ + 1 + m ≠ 0) (hu₂ : ∀ m : ℕ, u₂ + 1 + m ≠ 0)
    (hl₂ : ∀ m : ℕ, (l₂ + 1) + m ≠ 0) (hconv : 1 < l₂ - u₁ - u₂) :
    gammaKernelSum u₁ u₂ 0 l₂ =
      Real.Gamma (u₁ + 1) * Real.Gamma (u₂ + 1) * Real.Gamma (l₂ - u₁ - u₂ - 1) /
        (Real.Gamma (l₂ - u₁) * Real.Gamma (l₂ - u₂)) := by
  simpa [gammaKernelSum_def, gammaKernelTerm_def] using
    tsum_gammaKernel_zero_left (ne_neg_nat_of_add hu₁) (ne_neg_nat_of_add hu₂) hl₂ hconv

private lemma gamma_three : Real.Gamma 3 = 2 := by
  rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]
  norm_num

private lemma gamma_four : Real.Gamma 4 = 6 := by
  rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), gamma_three]
  norm_num

private lemma gamma_three_halves : Real.Gamma (3 / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]

private lemma gamma_five_halves : Real.Gamma (5 / 2) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_three_halves]
  ring

private lemma gamma_seven_halves : Real.Gamma (7 / 2) = (15 / 8 : ℝ) * Real.sqrt Real.pi := by
  rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_five_halves]
  ring

private lemma gamma_nine_halves : Real.Gamma (9 / 2) = (105 / 16 : ℝ) * Real.sqrt Real.pi := by
  rw [show (9 / 2 : ℝ) = 7 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_seven_halves]
  ring

private lemma gamma_neg_one_half : Real.Gamma (-(1 / 2 : ℝ)) = -2 * Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (s := -(1 / 2 : ℝ)) (by norm_num)
  rw [show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h
  linarith

private lemma gamma_neg_three_halves :
    Real.Gamma (-(3 / 2 : ℝ)) = (4 / 3 : ℝ) * Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (s := -(3 / 2 : ℝ)) (by norm_num)
  rw [show (-(3 / 2 : ℝ)) + 1 = -(1 / 2 : ℝ) by norm_num, gamma_neg_one_half] at h
  linarith

private lemma gamma_neg_five_halves :
    Real.Gamma (-(5 / 2 : ℝ)) = -(8 / 15 : ℝ) * Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (s := -(5 / 2 : ℝ)) (by norm_num)
  rw [show (-(5 / 2 : ℝ)) + 1 = -(3 / 2 : ℝ) by norm_num, gamma_neg_three_halves] at h
  linarith

private lemma gamma_neg_one_fourth :
    Real.Gamma (-(1 / 4 : ℝ)) = -4 * Real.Gamma (3 / 4) := by
  have h := Real.Gamma_add_one (s := -(1 / 4 : ℝ)) (by norm_num)
  rw [show (-(1 / 4 : ℝ)) + 1 = 3 / 4 by norm_num] at h
  linarith

private lemma gamma_neg_three_fourths :
    Real.Gamma (-(3 / 4 : ℝ)) = -(4 / 3 : ℝ) * Real.Gamma (1 / 4) := by
  have h := Real.Gamma_add_one (s := -(3 / 4 : ℝ)) (by norm_num)
  rw [show (-(3 / 4 : ℝ)) + 1 = 1 / 4 by norm_num] at h
  linarith

private lemma gamma_five_fourths : Real.Gamma (5 / 4) = (1 / 4 : ℝ) * Real.Gamma (1 / 4) := by
  rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

private lemma gamma_nine_fourths : Real.Gamma (9 / 4) = (5 / 16 : ℝ) * Real.Gamma (1 / 4) := by
  rw [show (9 / 4 : ℝ) = 5 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_five_fourths]
  ring

private lemma gamma_thirteen_fourths :
    Real.Gamma (13 / 4) = (45 / 64 : ℝ) * Real.Gamma (1 / 4) := by
  rw [show (13 / 4 : ℝ) = 9 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_nine_fourths]
  ring

private lemma gamma_seven_fourths : Real.Gamma (7 / 4) = (3 / 4 : ℝ) * Real.Gamma (3 / 4) := by
  rw [show (7 / 4 : ℝ) = 3 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

private lemma gamma_eleven_fourths :
    Real.Gamma (11 / 4) = (21 / 16 : ℝ) * Real.Gamma (3 / 4) := by
  rw [show (11 / 4 : ℝ) = 7 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_seven_fourths]
  ring

private lemma gamma_four_thirds : Real.Gamma (4 / 3) = (1 / 3 : ℝ) * Real.Gamma (1 / 3) := by
  rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

private lemma gamma_seven_thirds : Real.Gamma (7 / 3) = (4 / 9 : ℝ) * Real.Gamma (1 / 3) := by
  rw [show (7 / 3 : ℝ) = 4 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_four_thirds]
  ring

private lemma gamma_five_thirds : Real.Gamma (5 / 3) = (2 / 3 : ℝ) * Real.Gamma (2 / 3) := by
  rw [show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

private lemma gamma_neg_two_thirds :
    Real.Gamma (-(2 / 3 : ℝ)) = -(3 / 2 : ℝ) * Real.Gamma (1 / 3) := by
  have h := Real.Gamma_add_one (s := -(2 / 3 : ℝ)) (by norm_num)
  rw [show (-(2 / 3 : ℝ)) + 1 = 1 / 3 by norm_num] at h
  linarith

private lemma gamma_neg_one_sixth : Real.Gamma (-(1 / 6 : ℝ)) = -6 * Real.Gamma (5 / 6) := by
  have h := Real.Gamma_add_one (s := -(1 / 6 : ℝ)) (by norm_num)
  rw [show (-(1 / 6 : ℝ)) + 1 = 5 / 6 by norm_num] at h
  linarith

private lemma gamma_neg_seven_sixths :
    Real.Gamma (-(7 / 6 : ℝ)) = (36 / 7 : ℝ) * Real.Gamma (5 / 6) := by
  have h := Real.Gamma_add_one (s := -(7 / 6 : ℝ)) (by norm_num)
  rw [show (-(7 / 6 : ℝ)) + 1 = -(1 / 6 : ℝ) by norm_num, gamma_neg_one_sixth] at h
  linarith

private lemma poch_shift_one {x y : ℝ} (hxy : x = y + 1) (hy : y ≠ 0) (j : ℕ) :
    pochhammer x j = pochhammer y j * ((y + j) / y) := by
  rw [hxy, pochhammer_add_one hy j]

private lemma poch_shift_two {x y : ℝ} (hxy : x = y + 2) (hy0 : y ≠ 0) (hy1 : y + 1 ≠ 0)
    (j : ℕ) :
    pochhammer x j = pochhammer y j * ((y + j) * (y + 1 + j) / (y * (y + 1))) := by
  rw [hxy, pochhammer_add_two hy0 hy1 j]

private lemma pochhammer_three_halves_eq (j : ℕ) :
    pochhammer (3 / 2) j = pochhammer (1 / 2) j * (2 * j + 1) := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, pochhammer_add_one (by norm_num)]
  ring

private lemma pochhammer_five_halves_eq (j : ℕ) :
    pochhammer (5 / 2) j = pochhammer (1 / 2) j * ((2 * j + 1) * (2 * j + 3) / 3) := by
  rw [show (5 / 2 : ℝ) = 1 / 2 + 2 by norm_num, pochhammer_add_two (by norm_num) (by norm_num)]
  ring

private lemma gammaKernelSum_reciprocal_pair_one_fourth :
    gammaKernelSum (3 / 4) (1 / 4) (5 / 4) (7 / 4) = 2 * Real.pi := by
  rw [gammaKernelSum_def, ← hasSum_reciprocal_pair_one_fourth.tsum_eq]
  congr 1
  ext k
  rw [gammaKernelTerm_def,
    show (5 / 4 : ℝ) + (k : ℝ) = ((k : ℝ) + 1 / 4) + 1 by ring,
    show (7 / 4 : ℝ) + (k : ℝ) = ((k : ℝ) + 3 / 4) + 1 by ring,
    Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity),
    show (k : ℝ) + 1 / 4 = 1 / 4 + (k : ℝ) by ring,
    show (k : ℝ) + 3 / 4 = 3 / 4 + (k : ℝ) by ring]
  have hg1 : Real.Gamma (1 / 4 + (k : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg3 : Real.Gamma (3 / 4 + (k : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hk1 : (1 / 4 + (k : ℝ)) ≠ 0 := by positivity
  have hk3 : (3 / 4 + (k : ℝ)) ≠ 0 := by positivity
  field_simp [hg1, hg3, hk1, hk3]

private lemma gammaKernelSum_reciprocal_quad_one_fourth :
    gammaKernelSum (1 / 4) (-(1 / 4)) (7 / 4) (9 / 4) = -16 * Real.pi / 3 := by
  have hm14 : ∀ m : ℕ, -(1 / 4 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  rw [gammaKernelSum_def, ← hasSum_reciprocal_quad_one_fourth.tsum_eq]
  congr 1
  ext k
  rw [gammaKernelTerm_def]
  have hk1 : (k : ℝ) + 1 / 4 ≠ 0 := by positivity
  have hk5 : (k : ℝ) + 5 / 4 ≠ 0 := by positivity
  have hkm : (k : ℝ) - 1 / 4 ≠ 0 := fun hk ↦ hm14 k (by linarith)
  have hk3 : (k : ℝ) + 3 / 4 ≠ 0 := by positivity
  have hG1 : Real.Gamma (7 / 4 + (k : ℝ)) =
      ((k : ℝ) + 3 / 4) * Real.Gamma (3 / 4 + (k : ℝ)) := by
    rw [show (7 / 4 : ℝ) + k = ((k : ℝ) + 3 / 4) + 1 by ring, Real.Gamma_add_one hk3,
      show (k : ℝ) + 3 / 4 = 3 / 4 + k by ring]
  have hG1' : Real.Gamma (3 / 4 + (k : ℝ)) =
      ((k : ℝ) - 1 / 4) * Real.Gamma (-(1 / 4) + (k : ℝ)) := by
    rw [show (3 / 4 : ℝ) + k = ((k : ℝ) - 1 / 4) + 1 by ring, Real.Gamma_add_one hkm,
      show (k : ℝ) - 1 / 4 = -(1 / 4) + k by ring]
  have hG2 : Real.Gamma (9 / 4 + (k : ℝ)) =
      ((k : ℝ) + 5 / 4) * (((k : ℝ) + 1 / 4) * Real.Gamma (1 / 4 + (k : ℝ))) := by
    rw [show (9 / 4 : ℝ) + k = ((k : ℝ) + 5 / 4) + 1 by ring, Real.Gamma_add_one hk5,
      show (k : ℝ) + 5 / 4 = ((k : ℝ) + 1 / 4) + 1 by ring, Real.Gamma_add_one hk1,
      show (k : ℝ) + 1 / 4 = 1 / 4 + k by ring]
  have hg1 : Real.Gamma (1 / 4 + (k : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg2 : Real.Gamma (-(1 / 4) + (k : ℝ)) ≠ 0 :=
    Real.Gamma_ne_zero fun m hm ↦ hm14 (k + m) (by push_cast; linarith)
  rw [hG1, hG1', hG2]
  generalize Real.Gamma (1 / 4 + (k : ℝ)) = g1 at hg1 ⊢
  generalize Real.Gamma (-(1 / 4) + (k : ℝ)) = g2 at hg2 ⊢
  field_simp [hk1, hk5, hkm, hk3, hg1, hg2]

private lemma gammaKernelSum_one_half_two_three_halves :
    gammaKernelSum 1 (1 / 2) 2 (3 / 2) = 4 * Real.log 2 := by
  rw [gammaKernelSum_def, ← (hasSum_alternatingHarmonic_paired.mul_left 4).tsum_eq]
  congr 1
  ext k
  rw [gammaKernelTerm_def,
    add_comm (1 : ℝ) (k : ℝ), Real.Gamma_nat_eq_factorial k,
    show (2 : ℝ) + (k : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial (k + 1), Nat.factorial_succ, Nat.cast_mul,
    show (3 / 2 : ℝ) + (k : ℝ) = (1 / 2 + (k : ℝ)) + 1 by ring,
    Real.Gamma_add_one (by positivity : (1 / 2 : ℝ) + k ≠ 0)]
  have hg : Real.Gamma (1 / 2 + (k : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : 1 / 2 + (k : ℝ) ≠ 0 := by positivity
  have h3 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have h4 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hg, hk, h1, h2, h3, h4]
  push_cast; ring

private lemma gammaKernelSum_half_one_two_three_halves :
    gammaKernelSum (1 / 2) 1 2 (3 / 2) = 4 * Real.log 2 := by
  rw [gammaKernelSum_swap_upper, gammaKernelSum_one_half_two_three_halves]

private lemma gammaKernelSum_one_one_two_two :
    gammaKernelSum 1 1 2 2 = Real.pi ^ 2 / 6 := by
  rw [gammaKernelSum_def, ← hasSum_zeta_two_shifted.tsum_eq]
  congr 1
  ext k
  rw [gammaKernelTerm_def, add_comm (1 : ℝ) (k : ℝ), Real.Gamma_nat_eq_factorial k,
    show (2 : ℝ) + (k : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial (k + 1), Nat.factorial_succ, Nat.cast_mul]
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk, h1]
  push_cast; ring

private lemma gammaKernelSum_half_half_three_halves :
    gammaKernelSum (1 / 2) (1 / 2) (3 / 2) (3 / 2) = Real.pi ^ 2 / 2 := by
  rw [gammaKernelSum_def, ← hasSum_zeta_two_half_shifted.tsum_eq]
  congr 1
  ext k
  rw [gammaKernelTerm_def, show (3 / 2 : ℝ) + (k : ℝ) = (1 / 2 + (k : ℝ)) + 1 by ring,
    Real.Gamma_add_one (by positivity : (1 / 2 : ℝ) + k ≠ 0)]
  have hg : Real.Gamma (1 / 2 + (k : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hk : 1 / 2 + (k : ℝ) ≠ 0 := by positivity
  field_simp [hg, hk]
  ring

private lemma altKernelSum_one_two :
    altKernelSum 1 2 = Real.pi ^ 2 / 12 := by
  rw [altKernelSum_def, ← hasSum_zeta_two_alternating.tsum_eq]
  congr 1
  ext k
  rw [altKernelTerm_def, gammaKernelTerm_def, add_comm (1 : ℝ) (k : ℝ),
    Real.Gamma_nat_eq_factorial k,
    show (2 : ℝ) + (k : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial (k + 1), Nat.factorial_succ, Nat.cast_mul]
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk, h1]
  push_cast; ring

/-! ### First Unary Accelerations (`unary1Input`, rate `-1/4`, Examples 84–86) -/

/-- Example 84 (`IterativeV227.tex`, line 2278; `\eqref{newRT5}`, line 297):
`96 * √2 / 7 = ∑_{j=0}^∞ (-1/4)^j [5/4, 11/8, 15/8; 1, 7/4, 7/4]_j (40 j + 33)`. -/
theorem example_84 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (5 / 4) j * pochhammer (11 / 8) j * pochhammer (15 / 8) j /
            (pochhammer 1 j * pochhammer (7 / 4) j * pochhammer (7 / 4) j)) *
          (40 * (j : ℝ) + 33))
      (96 * Real.sqrt 2 / 7) := by
  have hm14 : ∀ m : ℕ, -(1 / 4 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have hm12 : ∀ m : ℕ, (-1 / 2 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have hbase : gammaKernelSum (3 / 4 - (-1 / 2) + 0) (-1 / 2 + 1 / 4) (2 * (3 / 4) + 1)
      (3 / 4 + (-1 / 2) + 3 / 4) =
      Real.Gamma (5 / 4) * Real.Gamma (-(1 / 4)) * Real.Gamma (3 / 2) /
        (Real.Gamma (5 / 4) * Real.Gamma (11 / 4)) := by
    rw [show (3 / 4 : ℝ) - (-1 / 2) + 0 = 5 / 4 by norm_num,
      show (-1 / 2 : ℝ) + 1 / 4 = -(1 / 4) by norm_num,
      show (2 : ℝ) * (3 / 4) + 1 = 5 / 2 by norm_num,
      show (3 / 4 : ℝ) + (-1 / 2) + 3 / 4 = 1 by norm_num,
      gammaKernelSum_one_right (pos_add_nat_ne_zero (by norm_num)) hm14
        (pos_add_nat_ne_zero (by norm_num)) (by norm_num)]
    norm_num
  refine unary1_hasSum_of_term_eq
    (a := -1 / 2) (b := -1 / 2) (c := 1) (d := 3 / 4) (e := 1 / 4) (f := 0) (n := 3 / 4)
    (K := 96 / 35) (by norm_num) (pos_add_nat_ne_zero (by norm_num)) hm12
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num))
    (by norm_num only; exact pos_add_nat_ne_zero (by norm_num))
    (by norm_num only; exact hm14) (fun i ↦ by positivity)
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num)) hbase ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_nine_halves, Real.Gamma_two, gamma_five_fourths, gamma_neg_one_fourth,
      gamma_three_halves, gamma_eleven_fourths]
    have hG14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG34 : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    field_simp [hG14, hG34, hspi]
    rw [mul_assoc _ (Real.Gamma (1 / 4)) (Real.Gamma (3 / 4)),
      Gamma_one_fourth_mul_Gamma_three_fourths]
    field_simp [Real.pi_ne_zero, hs2]
    rw [hsq2, hsqpi]
    ring
  · norm_num only
    rw [unary1KernelPoly_def, pochhammer_two_eq j,
      poch_shift_one (x := 9 / 4) (y := 5 / 4) (by norm_num) (by norm_num) j,
      poch_shift_two (x := 11 / 4) (y := 3 / 4) (by norm_num) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 7 / 4) (y := 3 / 4) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (3 / 4) (by norm_num)
    have h2 := poch_pos_ne j (5 / 4) (by norm_num)
    have h3 := poch_pos_ne j 1 (by norm_num)
    have hpow : (-1 / 4 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp [h1, h2, h3, hpow]
    ring

/-- Example 85 (`IterativeV227.tex`, line 2285; `\eqref{newRT9}`, line 321):
`-√3 / 2 = ∑_{j=0}^∞ (-1/4)^j [1/12, 1/6, 7/12; -2/3, 1/3, 1]_j (60 j - 1)`. -/
theorem example_85 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (1 / 12) j * pochhammer (1 / 6) j * pochhammer (7 / 12) j /
            (pochhammer (-2 / 3) j * pochhammer (1 / 3) j * pochhammer 1 j)) *
          (60 * (j : ℝ) - 1))
      (-Real.sqrt 3 / 2) := by
  let f : ℕ → ℝ := fun j ↦
    (-1 / 4 : ℝ) ^ j *
      (pochhammer (1 / 12) j * pochhammer (1 / 6) j * pochhammer (7 / 12) j /
        (pochhammer (-2 / 3) j * pochhammer (1 / 3) j * pochhammer 1 j)) *
      (60 * (j : ℝ) - 1)
  change HasSum f (-Real.sqrt 3 / 2)
  rw [← hasSum_nat_add_iff' 1]
  have hf0 : ∑ k ∈ Finset.range 1, f k = -1 := by simp [f]
  rw [hf0, show -Real.sqrt 3 / 2 - -1 = 1 - Real.sqrt 3 / 2 by ring]
  have hm16 : ∀ m : ℕ, -(1 / 6 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have hm76 : ∀ m : ℕ, -(7 / 6 : ℝ) + m ≠ 0 :=
    add_nat_ne_zero_of_mul_int (q := 6) (p := -7) (by norm_num) (by decide)
  have hm23 : ∀ m : ℕ, -(2 / 3 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have hm12 : ∀ m : ℕ, -(1 / 2 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have hbase : gammaKernelSum (1 - (-1 / 2) + (-2 / 3)) (5 / 6 + -1) (2 * 1 + 0)
      (1 + (-1 / 2) + (-1 / 6)) =
      Real.Gamma (5 / 6) * Real.Gamma (-(1 / 6)) * (36 / 7) *
        (Real.Gamma (2 / 3) / (Real.Gamma (-(1 / 2)) * Real.Gamma (1 / 2)) -
          1 / Real.Gamma (-(2 / 3))) := by
    rw [show (1 : ℝ) - (-1 / 2) + (-2 / 3) = 5 / 6 by norm_num,
      show (5 / 6 : ℝ) + -1 = -(1 / 6) by norm_num,
      show (2 : ℝ) * 1 + 0 = 2 by norm_num,
      show (1 : ℝ) + (-1 / 2) + (-1 / 6) = 1 / 3 by norm_num]
    have hraw := hasSum_gammaKernel_one_right (u₁ := -(1 / 6)) (u₂ := -(7 / 6)) (l₁ := -(2 / 3))
      (ne_neg_nat_of_add hm16) (ne_neg_nat_of_add hm76) hm23 (by norm_num)
    have hshift := (hasSum_nat_add_iff' 1).mpr hraw
    have h0 : ∑ k ∈ Finset.range 1,
        Real.Gamma (-(1 / 6) + (k : ℝ)) * Real.Gamma (-(7 / 6) + k) *
          (Real.Gamma (-(2 / 3) + k))⁻¹ * (Real.Gamma (1 + k))⁻¹ =
        Real.Gamma (-(1 / 6)) * Real.Gamma (-(7 / 6)) / Real.Gamma (-(2 / 3)) := by
      simp [Real.Gamma_one, div_eq_mul_inv]
    rw [h0] at hshift
    have hcongr : gammaKernelSum (5 / 6) (-(1 / 6)) 2 (1 / 3) =
        ∑' k : ℕ,
          Real.Gamma (-(1 / 6) + ((k + 1 : ℕ) : ℝ)) * Real.Gamma (-(7 / 6) + (k + 1 : ℕ)) *
            (Real.Gamma (-(2 / 3) + (k + 1 : ℕ)))⁻¹ * (Real.Gamma (1 + (k + 1 : ℕ)))⁻¹ := by
      rw [gammaKernelSum_def]
      congr 1; ext k
      rw [gammaKernelTerm_def, Nat.cast_add, Nat.cast_one,
        show (5 / 6 : ℝ) + k = -(1 / 6) + (k + 1) by ring,
        show -(1 / 6 : ℝ) + k = -(7 / 6) + (k + 1) by ring,
        show (2 : ℝ) + k = 1 + (k + 1) by ring,
        show (1 / 3 : ℝ) + k = -(2 / 3) + (k + 1) by ring]
      ring
    rw [hcongr, hshift.tsum_eq, gamma_neg_seven_sixths]
    have hg16 : Real.Gamma (-(1 / 6 : ℝ)) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hm16)
    have hg56 : Real.Gamma (5 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hg23 : Real.Gamma (-(2 / 3 : ℝ)) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hm23)
    have hgm12 : Real.Gamma (-(1 / 2 : ℝ)) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hm12)
    have hg12 : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    rw [show (-(2 / 3 : ℝ)) - -(1 / 6) - -(7 / 6) = 2 / 3 by norm_num,
      show (-(2 / 3 : ℝ)) - -(1 / 6) = -(1 / 2) by norm_num,
      show (-(2 / 3 : ℝ)) - -(7 / 6) = 1 / 2 by norm_num]
    field_simp [hg16, hg56, hg23, hgm12, hg12]
  refine unary1_hasSum_of_term_eq
    (a := -1 / 2) (b := 5 / 6) (c := 0) (d := -1 / 6) (e := -1) (f := -2 / 3) (n := 1)
    (K := 7 / 48) (by norm_num) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num))
    (by norm_num only; exact pos_add_nat_ne_zero (by norm_num))
    (by norm_num only; exact hm16) (fun i ↦ by positivity)
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num)) hbase ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_four, gamma_four_thirds, gamma_neg_one_half, Real.Gamma_one_half_eq,
      gamma_neg_two_thirds]
    have hg56 : Real.Gamma (5 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hgm16 : Real.Gamma (-(1 / 6 : ℝ)) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hm16)
    have hg13 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hg56, hgm16, hg13, hspi]
    rw [mul_assoc _ (Real.Gamma (1 / 3)) (Real.Gamma (2 / 3)),
      Gamma_one_third_mul_Gamma_two_thirds]
    field_simp [Real.pi_ne_zero, h3]
    rw [hsqpi]
    nlinarith [hsq3]
  · dsimp only [f]
    norm_num only
    rw [pow_succ, pochhammer_succ_left (1 / 12) j, pochhammer_succ_left (1 / 6) j,
      pochhammer_succ_left (7 / 12) j, pochhammer_succ_left (-(2 / 3)) j,
      pochhammer_succ_left (1 / 3) j, pochhammer_succ_left 1 j,
      show (1 / 12 : ℝ) + 1 = 13 / 12 by norm_num, show (1 / 6 : ℝ) + 1 = 7 / 6 by norm_num,
      show (7 / 12 : ℝ) + 1 = 19 / 12 by norm_num, show -(2 / 3 : ℝ) + 1 = 1 / 3 by norm_num,
      show (1 / 3 : ℝ) + 1 = 4 / 3 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num,
      unary1KernelPoly_def,
      poch_shift_two (x := 5 / 2) (y := 1 / 2) (by norm_num) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (1 / 2) (by norm_num)
    have h2 := poch_pos_ne j (5 / 6) (by norm_num)
    have h3 := poch_pos_ne j (1 / 3) (by norm_num)
    have h4 := poch_pos_ne j (4 / 3) (by norm_num)
    have h5 := poch_pos_ne j 2 (by norm_num)
    have hpow : (-1 / 4 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp [h1, h2, h3, h4, h5, hpow]
    push_cast
    ring

/-- Example 86 (`IterativeV227.tex`, line 2292; `\eqref{newRT10}`, line 327):
`16 * log 2 = ∑_{j=0}^∞ (-1/4)^j [3/4, 1, 5/4; 3/2, 3/2, 3/2]_j (20 j + 13)`. -/
theorem example_86 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (3 / 4) j * pochhammer 1 j * pochhammer (5 / 4) j /
            (pochhammer (3 / 2) j * pochhammer (3 / 2) j * pochhammer (3 / 2) j)) *
          (20 * (j : ℝ) + 13))
      (16 * Real.log 2) := by
  have hm12 : ∀ m : ℕ, (-1 / 2 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have hbase : gammaKernelSum (1 - (-1 / 2) + (-1 / 2)) (-1 / 2 + 1) (2 * 1 + 0)
      (1 + (-1 / 2) + 1) = 4 * Real.log 2 := by
    norm_num only
    exact gammaKernelSum_one_half_two_three_halves
  refine unary1_hasSum_of_term_eq
    (a := -1 / 2) (b := -1 / 2) (c := 0) (d := 1) (e := 1) (f := -1 / 2) (n := 1)
    (K := 8 / 9) (by norm_num) (pos_add_nat_ne_zero (by norm_num)) hm12
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num))
    (by norm_num only; exact pos_add_nat_ne_zero (by norm_num))
    (by norm_num only; exact pos_add_nat_ne_zero (by norm_num)) (fun i ↦ by positivity)
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num)) hbase ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_four, gamma_five_halves, Real.Gamma_one, Real.Gamma_one_half_eq]
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    field_simp [hspi]
    ring
  · norm_num only
    rw [unary1KernelPoly_def, pochhammer_two_eq j, pochhammer_three_halves_eq j,
      pochhammer_five_halves_eq j]
    have h1 := poch_pos_ne j (1 / 2) (by norm_num)
    have h2 := poch_pos_ne j 1 (by norm_num)
    have hpow : (-1 / 4 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp [h1, h2, hpow]
    ring

/-! ### Second Unary Accelerations (`unary2Input`, rate `16/27`, Examples 87–93) -/

/-- Example 87 (`IterativeV227.tex`, line 2309):
`15 * π = ∑_{j=0}^∞ (16/27)^j [1, 3/2, 5/2; 7/4, 7/3, 8/3]_j (11 j² + 29 j + 16)`. -/
theorem example_87 :
    HasSum
      (fun j : ℕ ↦
        (16 / 27 : ℝ) ^ j *
          (pochhammer 1 j * pochhammer (3 / 2) j * pochhammer (5 / 2) j /
            (pochhammer (7 / 4) j * pochhammer (7 / 3) j * pochhammer (8 / 3) j)) *
          (11 * (j : ℝ) ^ 2 + 29 * j + 16))
      (15 * Real.pi) := by
  have hm54 : ∀ m : ℕ, (-1 / 2 : ℝ) - 3 / 4 + m ≠ 0 :=
    add_nat_ne_zero_of_mul_int (q := 4) (p := -5) (by norm_num) (by decide)
  have hm12 : ∀ m : ℕ, (-1 / 2 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have hm14 : ∀ m : ℕ, (-1 / 2 : ℝ) + 1 / 4 + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have h14Z : ∀ z : ℤ, (-1 / 2 : ℝ) - 3 / 4 + 3 / 2 ≠ (z : ℝ) :=
    ne_int_of_mul_int (q := 4) (p := 1) (by norm_num) (by decide)
  have hbase : gammaKernelSum (-1 / 2 - 3 / 4 + 3 / 2) (-1 / 2 + 1 / 4) (3 / 4 + -1 / 2 + 3 / 2)
      (3 / 4 + 3 / 2) = -16 * Real.pi / 3 := by
    norm_num only
    exact gammaKernelSum_reciprocal_quad_one_fourth
  refine unary2_hasSum_of_term_eq
    (a := -1 / 2) (b := -1 / 2) (c := 3 / 2) (d := 3 / 2) (e := 1 / 4) (f := 3 / 2) (n := 3 / 4)
    (K := -1024 / 63) (by norm_num) hm54 hm12 (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) h14Z hm14
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num)) hbase ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_eleven_fourths, gamma_thirteen_fourths, gamma_neg_three_fourths,
      gamma_neg_one_fourth]
    have hG14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG34 : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp [hG14, hG34]
    ring
  · norm_num only
    rw [unary2KernelPoly_def, pochhammer_two_eq j,
      poch_shift_two (x := 13 / 4) (y := 5 / 4) (by norm_num) (by norm_num) (by norm_num) j,
      poch_shift_two (x := 11 / 4) (y := 3 / 4) (by norm_num) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 7 / 3) (y := 4 / 3) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 8 / 3) (y := 5 / 3) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (3 / 4) (by norm_num)
    have h2 := poch_pos_ne j (5 / 4) (by norm_num)
    have h3 := poch_pos_ne j 1 (by norm_num)
    have h4 := poch_pos_ne j (4 / 3) (by norm_num)
    have h5 := poch_pos_ne j (5 / 3) (by norm_num)
    have h6 := poch_pos_ne j (7 / 4) (by norm_num)
    have hpow : (16 / 27 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp [h1, h2, h3, h4, h5, h6, hpow]
    ring

/-- Example 88 (`IterativeV227.tex`, line 2325):
`12 * log 2 = ∑_{j=0}^∞ (16/27)^j [3/4, 5/4; 4/3, 5/3]_j
((11 j² + 16 j + 6) / ((j + 1)(2 j + 1)))`. -/
theorem example_88 :
    HasSum
      (fun j : ℕ ↦
        (16 / 27 : ℝ) ^ j *
          (pochhammer (3 / 4) j * pochhammer (5 / 4) j /
            (pochhammer (4 / 3) j * pochhammer (5 / 3) j)) *
          ((11 * (j : ℝ) ^ 2 + 16 * j + 6) / (((j : ℝ) + 1) * (2 * j + 1))))
      (12 * Real.log 2) := by
  have hm12 : ∀ m : ℕ, (1 / 2 : ℝ) - 1 + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have h12Z : ∀ z : ℤ, (1 / 2 : ℝ) - 1 + 1 ≠ (z : ℝ) :=
    ne_int_of_mul_int (q := 2) (p := 1) (by norm_num) (by decide)
  have hbase : gammaKernelSum (1 / 2 - 1 + 1) (1 / 2 + 1 / 2) (1 + 1 / 2 + 1 / 2) (1 + 1 / 2) =
      4 * Real.log 2 := by
    norm_num only
    exact gammaKernelSum_half_one_two_three_halves
  refine unary2_hasSum_of_term_eq
    (a := 1 / 2) (b := 1 / 2) (c := 1 / 2) (d := 1 / 2) (e := 1 / 2) (f := 1) (n := 1)
    (K := -4) (by norm_num) hm12 (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num)) h12Z
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) hbase ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, gamma_five_halves, gamma_neg_one_half, Real.Gamma_one]
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    field_simp [hspi]
    ring
  · norm_num only
    rw [unary2KernelPoly_def, pochhammer_three_halves_eq j, pochhammer_five_halves_eq j,
      pochhammer_three_eq j,
      poch_shift_one (x := 4 / 3) (y := 1 / 3) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 5 / 3) (y := 2 / 3) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (1 / 2) (by norm_num)
    have h2 := poch_pos_ne j 1 (by norm_num)
    have h3 := poch_pos_ne j (1 / 3) (by norm_num)
    have h4 := poch_pos_ne j (2 / 3) (by norm_num)
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have hj2 : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
    have hpow : (16 / 27 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp [h1, h2, h3, h4, hj1, hj2, hpow]
    ring

/-- Example 89 (`IterativeV227.tex`, line 2340):
`512 / π = ∑_{j=0}^∞ (16/27)^j [1/2, 3/4, 5/4, 5/4, 7/4; 1, 5/3, 2, 2, 7/3]_j
(88 j³ + 284 j² + 300 j + 105)`. -/
theorem example_89 :
    HasSum
      (fun j : ℕ ↦
        (16 / 27 : ℝ) ^ j *
          (pochhammer (1 / 2) j * pochhammer (3 / 4) j * pochhammer (5 / 4) j *
              pochhammer (5 / 4) j * pochhammer (7 / 4) j /
            (pochhammer 1 j * pochhammer (5 / 3) j * pochhammer 2 j *
              pochhammer 2 j * pochhammer (7 / 3) j)) *
          (88 * (j : ℝ) ^ 3 + 284 * j ^ 2 + 300 * j + 105))
      (512 / Real.pi) := by
  have hm12 : ∀ m : ℕ, (1 / 2 : ℝ) - 1 + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have hm12Z : ∀ z : ℤ, (1 / 2 : ℝ) - 1 + 0 ≠ (z : ℝ) :=
    ne_int_of_mul_int (q := 2) (p := -1) (by norm_num) (by decide)
  have hbase : gammaKernelSum (1 / 2 - 1 + 0) (1 / 2 + 0) (1 + 1 / 2 + 1 / 2) (1 + 0) =
      Real.Gamma (-(1 / 2)) * Real.Gamma (1 / 2) * Real.Gamma 2 /
        (Real.Gamma (5 / 2) * Real.Gamma (3 / 2)) := by
    rw [show (1 / 2 : ℝ) - 1 + 0 = -(1 / 2) by norm_num,
      show (1 / 2 : ℝ) + 0 = 1 / 2 by norm_num,
      show (1 : ℝ) + 1 / 2 + 1 / 2 = 2 by norm_num,
      show (1 : ℝ) + 0 = 1 by norm_num,
      gammaKernelSum_one_right (neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
        (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num)) (by norm_num)]
    norm_num
  refine unary2_hasSum_of_term_eq
    (a := 1 / 2) (b := 1 / 2) (c := 0) (d := 1 / 2) (e := 0) (f := 0) (n := 1)
    (K := -64) (by norm_num) hm12 (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num)) hm12Z
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) hbase ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, Real.Gamma_two, gamma_neg_three_halves, gamma_neg_one_half,
      Real.Gamma_one_half_eq, gamma_five_halves, gamma_three_halves]
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    field_simp [hspi, Real.pi_ne_zero]
    nlinarith [hsq]
  · norm_num only
    rw [unary2KernelPoly_def, pochhammer_three_eq j, pochhammer_two_eq j,
      poch_shift_one (x := 5 / 2) (y := 3 / 2) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 5 / 3) (y := 2 / 3) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 7 / 3) (y := 4 / 3) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (3 / 2) (by norm_num)
    have h2 := poch_pos_ne j 1 (by norm_num)
    have h3 := poch_pos_ne j (2 / 3) (by norm_num)
    have h4 := poch_pos_ne j (4 / 3) (by norm_num)
    have h5 := poch_pos_ne j 2 (by norm_num)
    have hpow : (16 / 27 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp [h1, h2, h3, h4, h5, hpow]
    ring

/-- Example 90 (`IterativeV227.tex`, line 2363; `\eqref{newRamanujantype1}`, line 255):
`3 * π = ∑_{j=0}^∞ (16/27)^j [1/2, 1, 3/2; 5/4, 4/3, 5/3]_j (11 j + 4)`. -/
theorem example_90 :
    HasSum
      (fun j : ℕ ↦
        (16 / 27 : ℝ) ^ j *
          (pochhammer (1 / 2) j * pochhammer 1 j * pochhammer (3 / 2) j /
            (pochhammer (5 / 4) j * pochhammer (4 / 3) j * pochhammer (5 / 3) j)) *
          (11 * (j : ℝ) + 4))
      (3 * Real.pi) := by
  have hm34 : ∀ m : ℕ, (-1 / 2 : ℝ) - 1 / 4 + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have hm12 : ∀ m : ℕ, (-1 / 2 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have hm14 : ∀ m : ℕ, (1 / 4 : ℝ) + (-1 / 2) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have h34Z : ∀ z : ℤ, (-1 / 2 : ℝ) - 1 / 4 + 3 / 2 ≠ (z : ℝ) :=
    ne_int_of_mul_int (q := 4) (p := 3) (by norm_num) (by decide)
  have hbase : gammaKernelSum (-1 / 2 - 1 / 4 + 3 / 2) (-1 / 2 + 3 / 4) (1 / 4 + -1 / 2 + 3 / 2)
      (1 / 4 + 3 / 2) = 2 * Real.pi := by
    norm_num only
    exact gammaKernelSum_reciprocal_pair_one_fourth
  refine unary2_hasSum_of_term_eq
    (a := -1 / 2) (b := -1 / 2) (c := 3 / 2) (d := 3 / 2) (e := 3 / 4) (f := 3 / 2) (n := 1 / 4)
    (K := -512 / 35) (by norm_num) hm34 hm12 hm14 (pos_add_nat_ne_zero (by norm_num)) h34Z
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) hbase ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_nine_fourths, gamma_eleven_fourths, gamma_neg_one_fourth]
    have hG14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG34 : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp [hG14, hG34]
    ring
  · norm_num only
    rw [unary2KernelPoly_def,
      poch_shift_two (x := 9 / 4) (y := 1 / 4) (by norm_num) (by norm_num) (by norm_num) j,
      poch_shift_two (x := 11 / 4) (y := 3 / 4) (by norm_num) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 4 / 3) (y := 1 / 3) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 5 / 3) (y := 2 / 3) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (1 / 4) (by norm_num)
    have h2 := poch_pos_ne j (3 / 4) (by norm_num)
    have h3 := poch_pos_ne j 1 (by norm_num)
    have h4 := poch_pos_ne j (1 / 3) (by norm_num)
    have h5 := poch_pos_ne j (2 / 3) (by norm_num)
    have h6 := poch_pos_ne j (5 / 4) (by norm_num)
    have hpow : (16 / 27 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp [h1, h2, h3, h4, h5, h6, hpow]
    ring

/-- Example 91 (`IterativeV227.tex`, line 2370; `\eqref{recoveranother}`, line 576):
`15 * π / 4 = ∑_{j=0}^∞ (16/27)^j [1/4, 3/4, 1; 1/2, 7/6, 11/6]_j (11 j + 8)`. -/
theorem example_91 :
    HasSum
      (fun j : ℕ ↦
        (16 / 27 : ℝ) ^ j *
          (pochhammer (1 / 4) j * pochhammer (3 / 4) j * pochhammer 1 j /
            (pochhammer (1 / 2) j * pochhammer (7 / 6) j * pochhammer (11 / 6) j)) *
          (11 * (j : ℝ) + 8))
      (15 * Real.pi / 4) := by
  have hm12 : ∀ m : ℕ, (1 / 2 : ℝ) - 1 + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have h12Z : ∀ z : ℤ, (1 / 2 : ℝ) - 1 + 1 ≠ (z : ℝ) :=
    ne_int_of_mul_int (q := 2) (p := 1) (by norm_num) (by decide)
  have hbase : gammaKernelSum (1 / 2 - 1 + 1) (1 / 2 + 0) (1 + 1 / 2 + -1 / 2) (1 + 1 / 2) =
      Real.Gamma (1 / 2) * Real.Gamma (1 / 2) * Real.Gamma (1 / 2) /
        (Real.Gamma 1 * Real.Gamma 1) := by
    rw [show (1 / 2 : ℝ) - 1 + 1 = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) + 0 = 1 / 2 by norm_num,
      show (1 : ℝ) + 1 / 2 + -1 / 2 = 1 by norm_num,
      show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
      gammaKernelSum_one_left (pos_add_nat_ne_zero (by norm_num))
        (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num)) (by norm_num)]
    norm_num
  refine unary2_hasSum_of_term_eq
    (a := 1 / 2) (b := 1 / 2) (c := 1 / 2) (d := -1 / 2) (e := 0) (f := 1) (n := 1)
    (K := -10) (by norm_num) hm12 (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num)) h12Z
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) hbase ?_ fun j ↦ ?_
  · norm_num only
    rw [Real.Gamma_two, gamma_five_halves, gamma_neg_one_half, Real.Gamma_one_half_eq,
      Real.Gamma_one]
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    field_simp [hspi]
    nlinarith [hsq]
  · norm_num only
    rw [unary2KernelPoly_def, pochhammer_two_eq j, pochhammer_three_halves_eq j,
      pochhammer_five_halves_eq j,
      poch_shift_one (x := 7 / 6) (y := 1 / 6) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 11 / 6) (y := 5 / 6) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (1 / 2) (by norm_num)
    have h2 := poch_pos_ne j 1 (by norm_num)
    have h3 := poch_pos_ne j (1 / 6) (by norm_num)
    have h4 := poch_pos_ne j (5 / 6) (by norm_num)
    have hpow : (16 / 27 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp [h1, h2, h3, h4, hpow]
    ring

/-- Example 92 (`IterativeV227.tex`, line 2377; `\eqref{202540429935PM1A}`, line 603):
`3 * π² / 2 = ∑_{j=0}^∞ (16/27)^j [1, 1, 1; 4/3, 3/2, 5/3]_j (11 j + 8)`. -/
theorem example_92 :
    HasSum
      (fun j : ℕ ↦
        (16 / 27 : ℝ) ^ j *
          (pochhammer 1 j * pochhammer 1 j * pochhammer 1 j /
            (pochhammer (4 / 3) j * pochhammer (3 / 2) j * pochhammer (5 / 3) j)) *
          (11 * (j : ℝ) + 8))
      (3 * Real.pi ^ 2 / 2) := by
  have hm12 : ∀ m : ℕ, (1 / 2 : ℝ) - 1 + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have h12Z : ∀ z : ℤ, (1 / 2 : ℝ) - 1 + 1 ≠ (z : ℝ) :=
    ne_int_of_mul_int (q := 2) (p := 1) (by norm_num) (by decide)
  have hbase : gammaKernelSum (1 / 2 - 1 + 1) (1 / 2 + 0) (1 + 1 / 2 + 0) (1 + 1 / 2) =
      Real.pi ^ 2 / 2 := by
    norm_num only
    exact gammaKernelSum_half_half_three_halves
  refine unary2_hasSum_of_term_eq
    (a := 1 / 2) (b := 1 / 2) (c := 1 / 2) (d := 0) (e := 0) (f := 1) (n := 1)
    (K := -32 / 3) (by norm_num) hm12 (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num)) h12Z
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) hbase ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_five_halves, gamma_neg_one_half, Real.Gamma_one_half_eq]
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    field_simp [hspi]
    ring
  · norm_num only
    rw [unary2KernelPoly_def, pochhammer_five_halves_eq j, pochhammer_three_halves_eq j,
      poch_shift_one (x := 4 / 3) (y := 1 / 3) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 5 / 3) (y := 2 / 3) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (1 / 2) (by norm_num)
    have h2 := poch_pos_ne j 1 (by norm_num)
    have h3 := poch_pos_ne j (1 / 3) (by norm_num)
    have h4 := poch_pos_ne j (2 / 3) (by norm_num)
    have hpow : (16 / 27 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp [h1, h2, h3, h4, hpow]
    ring

/-- Example 93 (`IterativeV227.tex`, line 2383; `\eqref{2025043072226PM2A}`, line 887):
`1575 * π / 32 = ∑_{j=0}^∞ (16/27)^j [5/4, 7/4, 2; 11/6, 13/6, 7/2]_j (22 j² + 93 j + 80)`. -/
theorem example_93 :
    HasSum
      (fun j : ℕ ↦
        (16 / 27 : ℝ) ^ j *
          (pochhammer (5 / 4) j * pochhammer (7 / 4) j * pochhammer 2 j /
            (pochhammer (11 / 6) j * pochhammer (13 / 6) j * pochhammer (7 / 2) j)) *
          (22 * (j : ℝ) ^ 2 + 93 * j + 80))
      (1575 * Real.pi / 32) := by
  have hm32 : ∀ m : ℕ, (-1 / 2 : ℝ) - 1 + m ≠ 0 :=
    add_nat_ne_zero_of_mul_int (q := 2) (p := -3) (by norm_num) (by decide)
  have hm12 : ∀ m : ℕ, (-1 / 2 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have hm32Z : ∀ z : ℤ, (-1 / 2 : ℝ) - 1 + 0 ≠ (z : ℝ) :=
    ne_int_of_mul_int (q := 2) (p := -3) (by norm_num) (by decide)
  have hbase : gammaKernelSum (-1 / 2 - 1 + 0) (-1 / 2 + 1) (1 + -1 / 2 + 1 / 2) (1 + 1 / 2) =
      Real.Gamma (-(3 / 2)) * Real.Gamma (1 / 2) * Real.Gamma (5 / 2) /
        (Real.Gamma 3 * Real.Gamma 1) := by
    rw [show (-1 / 2 : ℝ) - 1 + 0 = -(3 / 2) by norm_num,
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      show (1 : ℝ) + -1 / 2 + 1 / 2 = 1 by norm_num,
      show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
      gammaKernelSum_one_left
        (add_nat_ne_zero_of_mul_int (q := 2) (p := -3) (by norm_num) (by decide))
        (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num)) (by norm_num)]
    norm_num
  refine unary2_hasSum_of_term_eq
    (a := -1 / 2) (b := -1 / 2) (c := 1 / 2) (d := 1 / 2) (e := 1) (f := 0) (n := 1)
    (K := -70) (by norm_num) hm32 hm12 (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) hm32Z (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num)) hbase ?_ fun j ↦ ?_
  · norm_num only
    rw [Real.Gamma_two, gamma_five_halves, gamma_neg_five_halves, gamma_neg_three_halves,
      Real.Gamma_one_half_eq, gamma_three, Real.Gamma_one]
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    field_simp [hspi]
    nlinarith [hsq]
  · norm_num only
    rw [unary2KernelPoly_def, pochhammer_two_eq j, pochhammer_five_halves_eq j,
      pochhammer_three_halves_eq j,
      poch_shift_one (x := 11 / 6) (y := 5 / 6) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 13 / 6) (y := 7 / 6) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (1 / 2) (by norm_num)
    have h2 := poch_pos_ne j 1 (by norm_num)
    have h3 := poch_pos_ne j (5 / 6) (by norm_num)
    have h4 := poch_pos_ne j (7 / 6) (by norm_num)
    have h5 := poch_pos_ne j (7 / 2) (by norm_num)
    have hpow : (16 / 27 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp [h1, h2, h3, h4, h5, hpow]
    ring

/-! ### Ternary Acceleration (`ternaryInput`, rate `1/64`, Example 94) -/

/-- Example 94 (`IterativeV227.tex`, line 2408; `\eqref{202505191141AM1A}`, line 646):
`4 * π² / 3 = ∑_{j=0}^∞ (1/64)^j [1, 1, 1; 3/2, 3/2, 3/2]_j (21 j + 13)`. -/
theorem example_94 :
    HasSum
      (fun j : ℕ ↦
        (1 / 64 : ℝ) ^ j *
          (pochhammer 1 j * pochhammer 1 j * pochhammer 1 j /
            (pochhammer (3 / 2) j * pochhammer (3 / 2) j * pochhammer (3 / 2) j)) *
          (21 * (j : ℝ) + 13))
      (4 * Real.pi ^ 2 / 3) := by
  have hbase : gammaKernelSum (1 / 2 + 1 / 2) (1 / 2 + 1 / 2) (1 + 1 / 2 + 1 / 2)
      (1 + 1 / 2 + 1 / 2) = Real.pi ^ 2 / 6 := by
    norm_num only
    exact gammaKernelSum_one_one_two_two
  refine ternary_hasSum_of_term_eq
    (a := 1 / 2) (b := 1 / 2) (c := 1 / 2) (d := 1 / 2) (e := 1 / 2) (f := 1 / 2) (n := 1)
    (K := 2 / 9) (by norm_num) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) hbase ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_four, Real.Gamma_one]
    ring
  · norm_num only
    rw [ternaryKernelPoly_def, pochhammer_two_eq j, pochhammer_three_halves_eq j,
      pochhammer_five_halves_eq j]
    have h1 := poch_pos_ne j (1 / 2) (by norm_num)
    have h2 := poch_pos_ne j 1 (by norm_num)
    have hpow : (1 / 64 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp [h1, h2, hpow]
    ring

/-! ### Section 5.1 Example 95 (`sec5Input1`, rate `4/27`): Sharp Repair and Printed Erratum -/

/-- Repaired Example 95 (`IterativeV227.tex`, line 2430; `\eqref{20250428911PM1A}`, line 900):
replacing the misprinted lower Pochhammer parameter `3/2` with `2/3` yields the exact identity
`-8 * π / (3 * √3) = ∑_{j=0}^∞ (4/27)^j [-2/3, -1/6; 2/3, 1]_j
((414 j² + 249 j - 26) / ((3 j + 1) (6 j + 5)))`. -/
theorem example_95_repaired :
    HasSum
      (fun j : ℕ ↦
        (4 / 27 : ℝ) ^ j *
          (pochhammer (-2 / 3) j * pochhammer (-1 / 6) j /
            (pochhammer (2 / 3) j * pochhammer 1 j)) *
          ((414 * (j : ℝ) ^ 2 + 249 * j - 26) / ((3 * j + 1) * (6 * j + 5))))
      (-8 * Real.pi / (3 * Real.sqrt 3)) := by
  have hm13 : ∀ m : ℕ, -(1 / 3 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have hm23 : ∀ m : ℕ, -(2 / 3 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have hbase : gammaKernelSum (-1 / 3 + 0 + -1 / 3) ((2 / 3 + 0) / 2) (2 / 3 + -1 / 3 + 0 + -1 / 3)
      ((2 / 3 + 0) / 2 + 1) =
      Real.Gamma (1 / 3) * Real.Gamma (4 / 3) * Real.Gamma (2 / 3) /
        (Real.Gamma 2 * Real.Gamma 1) := by
    rw [show (-1 / 3 : ℝ) + 0 + -1 / 3 = -(2 / 3) by norm_num,
      show ((2 / 3 : ℝ) + 0) / 2 = 1 / 3 by norm_num,
      show (2 / 3 : ℝ) + -1 / 3 + 0 + -1 / 3 = 0 by norm_num,
      show (1 / 3 : ℝ) + 1 = 4 / 3 by norm_num,
      gammaKernelSum_zero_left (u₁ := -(2 / 3)) (u₂ := 1 / 3) (l₂ := 4 / 3)
        (fun m h ↦ by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
        (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num)) (by norm_num)]
    norm_num
  refine sec5_1_hasSum_of_term_eq
    (a := -1 / 3) (b := 0) (c := -1 / 3) (d := -1 / 3) (e := 0) (f := 0) (n := 2 / 3)
    (K := 27 / 2) (by norm_num)
    (by norm_num only; exact hm13) (by norm_num only; exact pos_add_nat_ne_zero (by norm_num))
    (by norm_num only; exact hm23) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) hbase ?_ fun j ↦ ?_
  · norm_num only
    rw [Real.Gamma_two, gamma_seven_thirds, gamma_neg_two_thirds, gamma_four_thirds, Real.Gamma_one]
    have hG13 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hG13]
    rw [mul_assoc _ (Real.Gamma (1 / 3)) (Real.Gamma (2 / 3)),
      Gamma_one_third_mul_Gamma_two_thirds]
    field_simp [h3]
    ring
  · norm_num only
    rw [sec51KernelPoly_def,
      poch_shift_one (x := 4 / 3) (y := 1 / 3) (by norm_num) (by norm_num) j,
      poch_shift_two (x := 7 / 3) (y := 1 / 3) (by norm_num) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (1 / 3) (by norm_num)
    have h2 := poch_pos_ne j (2 / 3) (by norm_num)
    have h3 := poch_pos_ne j 1 (by norm_num)
    have hj1 : 3 * (j : ℝ) + 1 ≠ 0 := by positivity
    have hj5 : 6 * (j : ℝ) + 5 ≠ 0 := by positivity
    have hpow : (4 / 27 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp [h1, h2, h3, hj1, hj5, hpow]
    ring

private lemma pochhammer_nonneg_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    0 ≤ pochhammer x n ∧ pochhammer x n ≤ pochhammer y n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pochhammer_succ_right, pochhammer_succ_right]
    refine ⟨mul_nonneg ih.1 (by positivity),
      mul_le_mul ih.2 (by linarith) (by positivity) (ih.1.trans ih.2)⟩

private lemma pochhammer_neg_of_neg_one_lt {x : ℝ} (hx0 : -1 < x) (_hx1 : x < 0) :
    ∀ k : ℕ, pochhammer (x + 1) k > 0 ∧
      pochhammer x (k + 1) = x * pochhammer (x + 1) k :=
  fun k ↦ ⟨pochhammer_pos (by linarith) k, pochhammer_succ_left x k⟩

/-- Disproof of the printed formula for Example 95 (`IterativeV227.tex`, `\eqref{20250428911PM1A}`,
line 900): with the printed lower Pochhammer parameter `3/2`, the series strictly disagrees with
`-8 * π / (3 * √3)` because every `j ≥ 1` term is strictly positive and strictly smaller than the
corresponding term of `example_95_repaired`. -/
theorem example_95_printed_erratum :
    ¬ HasSum
      (fun j : ℕ ↦
        (4 / 27 : ℝ) ^ j *
          (pochhammer (-2 / 3) j * pochhammer (-1 / 6) j /
            (pochhammer (3 / 2) j * pochhammer 1 j)) *
          ((414 * (j : ℝ) ^ 2 + 249 * j - 26) / ((3 * j + 1) * (6 * j + 5))))
      (-8 * Real.pi / (3 * Real.sqrt 3)) := by
  intro hprint
  let rep : ℕ → ℝ := fun j ↦
    (4 / 27 : ℝ) ^ j *
      (pochhammer (-2 / 3) j * pochhammer (-1 / 6) j /
        (pochhammer (2 / 3) j * pochhammer 1 j)) *
      ((414 * (j : ℝ) ^ 2 + 249 * j - 26) / ((3 * j + 1) * (6 * j + 5)))
  let prt : ℕ → ℝ := fun j ↦
    (4 / 27 : ℝ) ^ j *
      (pochhammer (-2 / 3) j * pochhammer (-1 / 6) j /
        (pochhammer (3 / 2) j * pochhammer 1 j)) *
      ((414 * (j : ℝ) ^ 2 + 249 * j - 26) / ((3 * j + 1) * (6 * j + 5)))
  have hdiff : HasSum (fun j : ℕ ↦ rep j - prt j) 0 := by
    have hsub := example_95_repaired.sub hprint
    rwa [sub_self] at hsub
  have h_nn : ∀ j : ℕ, 0 ≤ rep j - prt j := by
    intro j
    rcases j with _ | m
    · simp [rep, prt]
    · have hle_poch : pochhammer (2 / 3) (m + 1) ≤ pochhammer (3 / 2) (m + 1) :=
        (pochhammer_nonneg_le (by norm_num) (by norm_num) (m + 1)).2
      have h23_pos : 0 < pochhammer (2 / 3) (m + 1) := pochhammer_pos (by norm_num) (m + 1)
      have hm23_neg : pochhammer (-2 / 3) (m + 1) < 0 := by
        obtain ⟨hp, heq⟩ := pochhammer_neg_of_neg_one_lt (x := -2 / 3) (by norm_num) (by norm_num) m
        rw [show (-2 / 3 : ℝ) + 1 = 1 / 3 by norm_num] at hp heq
        rw [heq]
        nlinarith
      have hm16_neg : pochhammer (-1 / 6) (m + 1) < 0 := by
        obtain ⟨hp, heq⟩ := pochhammer_neg_of_neg_one_lt (x := -1 / 6) (by norm_num) (by norm_num) m
        rw [show (-1 / 6 : ℝ) + 1 = 5 / 6 by norm_num] at hp heq
        rw [heq]
        nlinarith
      have hnum_pos : 0 < pochhammer (-2 / 3) (m + 1) * pochhammer (-1 / 6) (m + 1) :=
        mul_pos_of_neg_of_neg hm23_neg hm16_neg
      have hpoly_pos : 0 < (414 * ((m + 1 : ℕ) : ℝ) ^ 2 + 249 * ((m + 1 : ℕ) : ℝ) - 26) /
          ((3 * ((m + 1 : ℕ) : ℝ) + 1) * (6 * ((m + 1 : ℕ) : ℝ) + 5)) := by
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have hq : 0 < 414 * ((m + 1 : ℕ) : ℝ) ^ 2 + 249 * ((m + 1 : ℕ) : ℝ) - 26 := by
          nlinarith
        positivity
      have hpow_pos : (0 : ℝ) < (4 / 27 : ℝ) ^ (m + 1) := by positivity
      have h1_pos : 0 < pochhammer 1 (m + 1) := pochhammer_pos (by norm_num) (m + 1)
      have hinv : (pochhammer (3 / 2) (m + 1) * pochhammer 1 (m + 1))⁻¹ ≤
          (pochhammer (2 / 3) (m + 1) * pochhammer 1 (m + 1))⁻¹ :=
        inv_anti₀ (mul_pos h23_pos h1_pos) (mul_le_mul_of_nonneg_right hle_poch h1_pos.le)
      have hsub : 0 ≤ (4 / 27 : ℝ) ^ (m + 1) *
          (pochhammer (-2 / 3) (m + 1) * pochhammer (-1 / 6) (m + 1)) *
          ((414 * ((m + 1 : ℕ) : ℝ) ^ 2 + 249 * ((m + 1 : ℕ) : ℝ) - 26) /
            ((3 * ((m + 1 : ℕ) : ℝ) + 1) * (6 * ((m + 1 : ℕ) : ℝ) + 5))) *
          ((pochhammer (2 / 3) (m + 1) * pochhammer 1 (m + 1))⁻¹ -
            (pochhammer (3 / 2) (m + 1) * pochhammer 1 (m + 1))⁻¹) :=
        mul_nonneg (mul_nonneg (mul_nonneg hpow_pos.le hnum_pos.le) hpoly_pos.le)
          (sub_nonneg.mpr hinv)
      refine hsub.trans_eq ?_
      dsimp only [rep, prt]
      simp only [div_eq_mul_inv]
      ring
  have hle1 : rep 1 - prt 1 ≤ 0 := by
    simpa using sum_le_hasSum ({1} : Finset ℕ) (fun j _ ↦ h_nn j) hdiff
  have h1_pos : (0 : ℝ) < rep 1 - prt 1 := by
    simp only [rep, prt, pochhammer_one]
    norm_num
  linarith

/-! ### Sections 5.2–5.6 Accelerations (`sec5Input2`–`sec5Input6`, Examples 96–100) -/

/-- Example 96 (`IterativeV227.tex`, line 2445; `\eqref{20250401333A111111M1A}`, line 913):
`9 * π² / 2 = ∑_{j=0}^∞ (4/27)^j [1/2, 1, 1, 1; 5/4, 4/3, 5/3, 7/4]_j (92 j² + 123 j + 40)`. -/
theorem example_96 :
    HasSum
      (fun j : ℕ ↦
        (4 / 27 : ℝ) ^ j *
          (pochhammer (1 / 2) j * pochhammer 1 j * pochhammer 1 j * pochhammer 1 j /
            (pochhammer (5 / 4) j * pochhammer (4 / 3) j * pochhammer (5 / 3) j *
              pochhammer (7 / 4) j)) *
          (92 * (j : ℝ) ^ 2 + 123 * j + 40))
      (9 * Real.pi ^ 2 / 2) := by
  have hm12 : ∀ m : ℕ, (1 / 2 : ℝ) - 1 + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have hbase : gammaKernelSum (1 / 2 - 1 + 1) (1 / 2 + 0) (1 + 0 + 1 / 2) (1 + 1 / 2) =
      Real.pi ^ 2 / 2 := by
    norm_num only
    exact gammaKernelSum_half_half_three_halves
  refine sec5_2_hasSum_of_term_eq
    (a := 1 / 2) (b := 1 / 2) (c := 1 / 2) (d := 0) (e := 0) (f := 1) (n := 1)
    (K := 32 / 5) (by norm_num) hm12 (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num)) hbase ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_seven_halves, gamma_five_halves, Real.Gamma_one_half_eq]
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    field_simp [hspi]
    ring
  · norm_num only
    rw [sec52KernelPoly_def, pochhammer_five_halves_eq j,
      poch_shift_one (x := 9 / 4) (y := 5 / 4) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 4 / 3) (y := 1 / 3) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 5 / 3) (y := 2 / 3) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (1 / 2) (by norm_num)
    have h2 := poch_pos_ne j 1 (by norm_num)
    have h3 := poch_pos_ne j (5 / 4) (by norm_num)
    have h4 := poch_pos_ne j (1 / 3) (by norm_num)
    have h5 := poch_pos_ne j (2 / 3) (by norm_num)
    have h6 := poch_pos_ne j (7 / 4) (by norm_num)
    have hpow : (4 / 27 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp [h1, h2, h3, h4, h5, h6, hpow]
    ring

/-- Example 97 (`IterativeV227.tex`, line 2458; `\eqref{20250429148AM1A}`, line 926):
`1024 / π = ∑_{j=0}^∞ (27/64)^j [3/4, 5/6, 7/6, 5/4; 1, 1, 3/2, 2]_j (296 j² + 410 j + 105)`. -/
theorem example_97 :
    HasSum
      (fun j : ℕ ↦
        (27 / 64 : ℝ) ^ j *
          (pochhammer (3 / 4) j * pochhammer (5 / 6) j * pochhammer (7 / 6) j *
              pochhammer (5 / 4) j /
            (pochhammer 1 j * pochhammer 1 j * pochhammer (3 / 2) j * pochhammer 2 j)) *
          (296 * (j : ℝ) ^ 2 + 410 * j + 105))
      (1024 / Real.pi) := by
  have hm12 : ∀ m : ℕ, (-1 / 2 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have hm12' : ∀ m : ℕ, -(1 / 2 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have hm12Z : ∀ z : ℤ, -(1 / 2 : ℝ) + 0 ≠ (z : ℝ) :=
    ne_int_of_mul_int (q := 2) (p := -1) (by norm_num) (by decide)
  have hbase : gammaKernelSum (-(1 / 2) + 0) (-1 / 2 + 0) (1 + 1 / 2 + -1 / 2) (1 + 0) =
      Real.Gamma (-(1 / 2)) * Real.Gamma (-(1 / 2)) * Real.Gamma 2 /
        (Real.Gamma (3 / 2) * Real.Gamma (3 / 2)) := by
    rw [show -(1 / 2 : ℝ) + 0 = -(1 / 2) by norm_num,
      show (-1 / 2 : ℝ) + 0 = -(1 / 2) by norm_num,
      show (1 : ℝ) + 1 / 2 + -1 / 2 = 1 by norm_num,
      show (1 : ℝ) + 0 = 1 by norm_num,
      gammaKernelSum_one_left hm12' hm12' (pos_add_nat_ne_zero (by norm_num)) (by norm_num)]
    norm_num
  refine sec5_3_hasSum_of_term_eq
    (a := 1 / 2) (b := -1 / 2) (c := 0) (d := -1 / 2) (e := 0) (f := 0) (n := 1)
    (K := -256 / 3) (by norm_num) hm12' hm12 (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) hm12Z
    (neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num)) hbase ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, Real.Gamma_two, gamma_neg_three_halves, gamma_neg_one_half,
      gamma_three_halves]
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    field_simp [hspi, Real.pi_ne_zero]
    nlinarith [hsq]
  · norm_num only
    rw [sec53KernelPoly_def, pochhammer_two_eq j,
      poch_shift_one (x := 5 / 2) (y := 3 / 2) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (1 / 2) (by norm_num)
    have h2 := poch_pos_ne j (3 / 4) (by norm_num)
    have h3 := poch_pos_ne j (5 / 4) (by norm_num)
    have h4 := poch_pos_ne j (3 / 2) (by norm_num)
    have h5 := poch_pos_ne j 1 (by norm_num)
    have h6 := poch_pos_ne j 2 (by norm_num)
    have hpow : (27 / 64 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp [h1, h2, h3, h4, h5, h6, hpow]
    ring

/-- Example 98 (`IterativeV227.tex`, line 2473; `\eqref{motiv27bating20250423526}`, line 946):
`6561 * √3 / (56 * π) = ∑_{j=0}^∞ (-1/27)^j [1/6, 2/3, 2/3, 5/3, 13/6; 1, 3/2, 3/2, 2, 2]_j
(126 j² + 186 j + 65)`. -/
theorem example_98 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 27 : ℝ) ^ j *
          (pochhammer (1 / 6) j * pochhammer (2 / 3) j * pochhammer (2 / 3) j *
              pochhammer (5 / 3) j * pochhammer (13 / 6) j /
            (pochhammer 1 j * pochhammer (3 / 2) j * pochhammer (3 / 2) j *
              pochhammer 2 j * pochhammer 2 j)) *
          (126 * (j : ℝ) ^ 2 + 186 * j + 65))
      (6561 * Real.sqrt 3 / (56 * Real.pi)) := by
  have hbase : gammaKernelSum (2 / 3 + -1 / 3) (1 / 3 + 1 / 3) (2 / 3 + 2 / 3 + -1 / 3)
      (2 / 3 + 2 / 3 + 2 / 3) =
      Real.Gamma (1 / 3) * Real.Gamma (2 / 3) * Real.Gamma 1 /
        (Real.Gamma (5 / 3) * Real.Gamma (4 / 3)) := by
    rw [show (2 / 3 : ℝ) + -1 / 3 = 1 / 3 by norm_num,
      show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by norm_num,
      show (2 / 3 : ℝ) + 2 / 3 + -1 / 3 = 1 by norm_num,
      show (2 / 3 : ℝ) + 2 / 3 + 2 / 3 = 2 by norm_num,
      gammaKernelSum_one_left (pos_add_nat_ne_zero (by norm_num))
        (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num)) (by norm_num)]
    norm_num
  refine sec5_4_hasSum_of_term_eq
    (a := 2 / 3) (b := 1 / 3) (c := -1 / 3) (d := 2 / 3) (e := 1 / 3) (f := -1 / 3) (n := 2 / 3)
    (K := 243 / 56) (by norm_num) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num)) hbase ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, gamma_four, Real.Gamma_one, gamma_five_thirds, gamma_four_thirds]
    have hG13 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG23 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hG13, hG23]
    rw [mul_assoc _ (Real.Gamma (1 / 3)) (Real.Gamma (2 / 3)),
      Gamma_one_third_mul_Gamma_two_thirds]
    field_simp [Real.pi_ne_zero, h3]
    nlinarith [hsq3]
  · norm_num only
    rw [sec54KernelPoly_def,
      poch_shift_one (x := 13 / 6) (y := 7 / 6) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 5 / 2) (y := 3 / 2) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (1 / 3) (by norm_num)
    have h2 := poch_pos_ne j (2 / 3) (by norm_num)
    have h3 := poch_pos_ne j (7 / 6) (by norm_num)
    have h4 := poch_pos_ne j (3 / 2) (by norm_num)
    have h5 := poch_pos_ne j 2 (by norm_num)
    have hpow : (-1 / 27 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp [h1, h2, h3, h4, h5, hpow]
    ring

/-- Example 99 (`IterativeV227.tex`, line 2488; `\eqref{202504050130610000}`, line 989):
`192 / π = ∑_{j=0}^∞ (4/27)^j [1/4, 3/4, 3/4, 5/4, 3/2; 1, 1, 4/3, 5/3, 2]_j
(368 j³ + 704 j² + 378 j + 45)`. -/
theorem example_99 :
    HasSum
      (fun j : ℕ ↦
        (4 / 27 : ℝ) ^ j *
          (pochhammer (1 / 4) j * pochhammer (3 / 4) j * pochhammer (3 / 4) j *
              pochhammer (5 / 4) j * pochhammer (3 / 2) j /
            (pochhammer 1 j * pochhammer 1 j * pochhammer (4 / 3) j *
              pochhammer (5 / 3) j * pochhammer 2 j)) *
          (368 * (j : ℝ) ^ 3 + 704 * j ^ 2 + 378 * j + 45))
      (192 / Real.pi) := by
  have hm12 : ∀ m : ℕ, (-1 / 2 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have hm12' : ∀ m : ℕ, -(1 / 2 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have hbase : gammaKernelSum (-1 / 2 + 0) (1 / 2 + 0) (1 / 2 + 1 / 2) (1 / 2 + 1 / 2) =
      Real.Gamma (-(1 / 2)) * Real.Gamma (1 / 2) * Real.Gamma 1 /
        (Real.Gamma (3 / 2) * Real.Gamma (1 / 2)) := by
    rw [show (-1 / 2 : ℝ) + 0 = -(1 / 2) by norm_num,
      show (1 / 2 : ℝ) + 0 = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      gammaKernelSum_one_left hm12' (pos_add_nat_ne_zero (by norm_num))
        (pos_add_nat_ne_zero (by norm_num)) (by norm_num)]
    norm_num
  refine sec5_5_hasSum_of_term_eq
    (a := 1 / 2) (b := 1 / 2) (c := 1 / 2) (d := -1 / 2) (e := 0) (f := 0) (n := 1 / 2)
    (K := 48) (by norm_num) hm12 (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num))
    (neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) hbase ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, Real.Gamma_two, gamma_neg_one_half, Real.Gamma_one, gamma_three_halves,
      Real.Gamma_one_half_eq]
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    field_simp [hspi, Real.pi_ne_zero]
    nlinarith [hsq]
  · norm_num only
    rw [sec52KernelPoly_def, pochhammer_three_halves_eq j, pochhammer_two_eq j,
      poch_shift_one (x := 4 / 3) (y := 1 / 3) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 5 / 3) (y := 2 / 3) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (1 / 2) (by norm_num)
    have h2 := poch_pos_ne j (1 / 3) (by norm_num)
    have h3 := poch_pos_ne j (2 / 3) (by norm_num)
    have h4 := poch_pos_ne j 1 (by norm_num)
    have hpow : (4 / 27 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp [h1, h2, h3, h4, hpow]
    ring

/-- Example 100 (`IterativeV227.tex`, line 2503; `\eqref{20250651650146PM1A}`, line 933):
`6 * π² = ∑_{j=0}^∞ (4/729)^j [1/2, 1, 1, 1; 4/3, 4/3, 5/3, 5/3]_j (145 j² + 186 j + 59)`. -/
theorem example_100 :
    HasSum
      (fun j : ℕ ↦
        (4 / 729 : ℝ) ^ j *
          (pochhammer (1 / 2) j * pochhammer 1 j * pochhammer 1 j * pochhammer 1 j /
            (pochhammer (4 / 3) j * pochhammer (4 / 3) j * pochhammer (5 / 3) j *
              pochhammer (5 / 3) j)) *
          (145 * (j : ℝ) ^ 2 + 186 * j + 59))
      (6 * Real.pi ^ 2) := by
  have hbase : altKernelSum (1 / 2 + 0 + 1 / 2) (1 / 2 + 1 / 2 + 1 / 2 + 1 / 2) =
      Real.pi ^ 2 / 12 := by
    norm_num only
    exact altKernelSum_one_two
  refine sec5_6_hasSum_of_term_eq
    (a := 1 / 2) (b := 1 / 2) (c := 1 / 2) (d := 1 / 2) (e := 0) (n := 1 / 2)
    (K := 2) (by norm_num) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) hbase ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_four, Real.Gamma_one]
    ring
  · norm_num only
    rw [sec56KernelPoly_def, pochhammer_two_eq j]
    have h1 := poch_pos_ne j 1 (by norm_num)
    have hpow : (4 / 729 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp [h1, hpow]
    ring

end Papers.arxiv_2505_14392
