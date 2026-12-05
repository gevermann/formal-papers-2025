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

import Papers.arxiv_2505_14392.BaseSums
import Papers.arxiv_2505_14392.BivariateTheorems
import Papers.arxiv_2505_14392.PochhammerBridge

/-!
# Accelerated Hypergeometric Series from Theorem 1 (Examples 1–18)

This module proves in Lean with standard axioms the first eighteen explicit rate-`-1/4`
hypergeometric series evaluations derived from `thm1_hasSum_of_term_eq` in John M. Campbell,
*An iterative approach toward hypergeometric accelerations* (`arXiv:2505.14392v1`).

## Main declarations

* `Papers.arxiv_2505_14392.example_1`–`Papers.arxiv_2505_14392.example_18`: exact `HasSum`
  evaluations for the first eighteen parameter specializations of Theorem 1.

## Source correspondence

* Section 4.1, Examples 1–9 (`IterativeV227.tex`, lines 1127–1314): `example_1`–`example_9`.
* Section 4.1, Examples 10–18 (`IterativeV227.tex`, lines 1316–1368; equations `\eqref{newRT2}`–
  `\eqref{newRT4}`, `\eqref{newRT6}`–`\eqref{newRT8}`, `\eqref{newRT11}`–`\eqref{newRT12}`,
  `\eqref{furthernewRT3}`): `example_10`–`example_18`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_14392

/-! ### Internal nonvanishing, Gamma-evaluation, and Pochhammer-shift helpers -/

private lemma pos_add_nat_ne_zero {x : ℝ} (hx : 0 < x) : ∀ m : ℕ, x + m ≠ 0 :=
  fun m ↦ by positivity

private lemma add_nat_ne_zero_of_mul_int {x : ℝ} {q : ℕ} {p : ℤ}
    (hx : (q : ℝ) * x = (p : ℝ)) (hnd : ¬ ((q : ℤ) ∣ p)) : ∀ m : ℕ, x + m ≠ 0 := by
  intro m hm
  have h1 : ((p + (q : ℤ) * (m : ℤ) : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by
    push_cast
    linear_combination (q : ℝ) * hm - hx
  have h2 : p + (q : ℤ) * (m : ℤ) = 0 := Int.cast_injective h1
  exact hnd ⟨-(m : ℤ), by linarith⟩

private lemma ne_neg_nat_of_add {x : ℝ} (hx : ∀ m : ℕ, x + m ≠ 0) :
    ∀ m : ℕ, x ≠ -(m : ℝ) := fun m hm ↦ hx m (by linarith)

private lemma poch_ne_zero_of_add {x : ℝ} (hx : ∀ m : ℕ, x + m ≠ 0) (j : ℕ) :
    pochhammer x j ≠ 0 :=
  pochhammer_ne_zero fun k _ ↦ hx k

private lemma poch_pos_ne (j : ℕ) (x : ℝ) (hx : 0 < x) : pochhammer x j ≠ 0 :=
  pochhammer_ne_zero_of_pos hx j

private lemma neg_quarter_pow_ne (j : ℕ) : (-1 / 4 : ℝ) ^ j ≠ 0 :=
  pow_ne_zero j (by norm_num)

private lemma gammaKernelSum_one_right {u₁ u₂ l₁ : ℝ}
    (hu₁ : ∀ m : ℕ, u₁ + m ≠ 0) (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0)
    (hl₁ : ∀ m : ℕ, l₁ + m ≠ 0) (hconv : 0 < l₁ - u₁ - u₂) :
    gammaKernelSum u₁ u₂ l₁ 1 =
      Real.Gamma u₁ * Real.Gamma u₂ * Real.Gamma (l₁ - u₁ - u₂) /
        (Real.Gamma (l₁ - u₁) * Real.Gamma (l₁ - u₂)) := by
  simpa [gammaKernelSum_def, gammaKernelTerm_def] using
    tsum_gammaKernel_one_right (ne_neg_nat_of_add hu₁) (ne_neg_nat_of_add hu₂) hl₁ hconv

private lemma gammaKernelSum_one_left {u₁ u₂ l₂ : ℝ}
    (hu₁ : ∀ m : ℕ, u₁ + m ≠ 0) (hu₂ : ∀ m : ℕ, u₂ + m ≠ 0)
    (hl₂ : ∀ m : ℕ, l₂ + m ≠ 0) (hconv : 0 < l₂ - u₁ - u₂) :
    gammaKernelSum u₁ u₂ 1 l₂ =
      Real.Gamma u₁ * Real.Gamma u₂ * Real.Gamma (l₂ - u₁ - u₂) /
        (Real.Gamma (l₂ - u₁) * Real.Gamma (l₂ - u₂)) := by
  simpa [gammaKernelSum_def, gammaKernelTerm_def] using
    tsum_gammaKernel_one_left (ne_neg_nat_of_add hu₁) (ne_neg_nat_of_add hu₂) hl₂ hconv

private lemma gammaKernelSum_zero_left {u₁ u₂ l₂ : ℝ}
    (hu₁ : ∀ m : ℕ, u₁ + 1 + m ≠ 0) (hu₂ : ∀ m : ℕ, u₂ + 1 + m ≠ 0)
    (hl₂ : ∀ m : ℕ, (l₂ + 1) + m ≠ 0) (hconv : 1 < l₂ - u₁ - u₂) :
    gammaKernelSum u₁ u₂ 0 l₂ =
      Real.Gamma (u₁ + 1) * Real.Gamma (u₂ + 1) * Real.Gamma (l₂ - u₁ - u₂ - 1) /
        (Real.Gamma (l₂ - u₁) * Real.Gamma (l₂ - u₂)) := by
  simpa [gammaKernelSum_def, gammaKernelTerm_def] using
    tsum_gammaKernel_zero_left (ne_neg_nat_of_add hu₁) (ne_neg_nat_of_add hu₂) hl₂ hconv

private lemma cancel_gamma_u_prod {K gL1 gL2 u₁ u₂ gS gD1 gD2 : ℝ}
    (hu₁ : Real.Gamma u₁ ≠ 0) (hu₂ : Real.Gamma u₂ ≠ 0) :
    K * (gL1 * gL2 / (Real.Gamma u₁ * Real.Gamma u₂) *
        (Real.Gamma u₁ * Real.Gamma u₂ * gS / (gD1 * gD2))) =
      K * (gL1 * gL2 * gS / (gD1 * gD2)) := by
  field_simp [hu₁, hu₂]

private lemma thm1_gen_one_left {a b c d e f n K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 2 * n + c + d - b - e - f)
    (hu₁ : ∀ m : ℕ, a + f + m ≠ 0) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0)
    (hl₁eq : n + a + d = 1) (hl₂ : 0 < n + c)
    (hconv : 0 < n + c - (a + f) - (b + e))
    (hval : targetVal =
      K * (Real.Gamma (n + a + d + 2) * Real.Gamma (n + c + 1) *
          Real.Gamma (n + c - (a + f) - (b + e)) /
        (Real.Gamma (n + c - (a + f)) * Real.Gamma (n + c - (b + e)))))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((-1 / 4 : ℝ) ^ j *
        (pochhammer (a + f) j * pochhammer ((n + a + d - b - e) / 2) j *
          pochhammer ((n + a + d + 1 - b - e) / 2) j * pochhammer (n + c - b - e) j *
          pochhammer (n + d - f) j /
          (pochhammer ((2 * n + c + d - b - e - f - 1) / 2) j *
            pochhammer ((2 * n + c + d - b - e - f) / 2) j *
            pochhammer ((n + a + d + 2) / 2) j * pochhammer ((n + a + d + 3) / 2) j *
            pochhammer (n + c + 1) j)) *
        (thm1KernelPoly (a + f) (b + e) (n + a + d) (n + c) j /
          ((2 * n + c + d - b - e - f - 1 + 2 * j) *
            (2 * n + c + d - b - e - f + 2 * j))))) :
    HasSum targetTerm targetVal := by
  have hbase : gammaKernelSum (a + f) (b + e) (n + a + d) (n + c) =
      Real.Gamma (a + f) * Real.Gamma (b + e) *
          Real.Gamma (n + c - (a + f) - (b + e)) /
        (Real.Gamma (n + c - (a + f)) * Real.Gamma (n + c - (b + e))) := by
    rw [hl₁eq]
    exact gammaKernelSum_one_left hu₁ hu₂ (pos_add_nat_ne_zero hl₂) hconv
  refine thm1_hasSum_of_term_eq hs hu₁ hu₂
    (pos_add_nat_ne_zero (by linarith)) (pos_add_nat_ne_zero (by linarith)) hbase ?_ hterm
  have hg₁ : Real.Gamma (a + f) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hu₁)
  have hg₂ : Real.Gamma (b + e) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hu₂)
  rw [hval, cancel_gamma_u_prod hg₁ hg₂]

private lemma thm1_pos_one_left {a b c d e f n K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 2 * n + c + d - b - e - f)
    (hu₁ : 0 < a + f) (hu₂ : 0 < b + e)
    (hl₁eq : n + a + d = 1) (hl₂ : 0 < n + c)
    (hconv : 0 < n + c - (a + f) - (b + e))
    (hval : targetVal =
      K * (Real.Gamma (n + a + d + 2) * Real.Gamma (n + c + 1) *
          Real.Gamma (n + c - (a + f) - (b + e)) /
        (Real.Gamma (n + c - (a + f)) * Real.Gamma (n + c - (b + e)))))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((-1 / 4 : ℝ) ^ j *
        (pochhammer (a + f) j * pochhammer ((n + a + d - b - e) / 2) j *
          pochhammer ((n + a + d + 1 - b - e) / 2) j * pochhammer (n + c - b - e) j *
          pochhammer (n + d - f) j /
          (pochhammer ((2 * n + c + d - b - e - f - 1) / 2) j *
            pochhammer ((2 * n + c + d - b - e - f) / 2) j *
            pochhammer ((n + a + d + 2) / 2) j * pochhammer ((n + a + d + 3) / 2) j *
            pochhammer (n + c + 1) j)) *
        (thm1KernelPoly (a + f) (b + e) (n + a + d) (n + c) j /
          ((2 * n + c + d - b - e - f - 1 + 2 * j) *
            (2 * n + c + d - b - e - f + 2 * j))))) :
    HasSum targetTerm targetVal :=
  thm1_gen_one_left hs (pos_add_nat_ne_zero hu₁) (pos_add_nat_ne_zero hu₂)
    hl₁eq hl₂ hconv hval hterm

private lemma thm1_pos_one_right {a b c d e f n K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 2 * n + c + d - b - e - f)
    (hu₁ : 0 < a + f) (hu₂ : 0 < b + e)
    (hl₁ : 0 < n + a + d) (hl₂eq : n + c = 1)
    (hconv : 0 < n + a + d - (a + f) - (b + e))
    (hval : targetVal =
      K * (Real.Gamma (n + a + d + 2) * Real.Gamma (n + c + 1) *
          Real.Gamma (n + a + d - (a + f) - (b + e)) /
        (Real.Gamma (n + a + d - (a + f)) * Real.Gamma (n + a + d - (b + e)))))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((-1 / 4 : ℝ) ^ j *
        (pochhammer (a + f) j * pochhammer ((n + a + d - b - e) / 2) j *
          pochhammer ((n + a + d + 1 - b - e) / 2) j * pochhammer (n + c - b - e) j *
          pochhammer (n + d - f) j /
          (pochhammer ((2 * n + c + d - b - e - f - 1) / 2) j *
            pochhammer ((2 * n + c + d - b - e - f) / 2) j *
            pochhammer ((n + a + d + 2) / 2) j * pochhammer ((n + a + d + 3) / 2) j *
            pochhammer (n + c + 1) j)) *
        (thm1KernelPoly (a + f) (b + e) (n + a + d) (n + c) j /
          ((2 * n + c + d - b - e - f - 1 + 2 * j) *
            (2 * n + c + d - b - e - f + 2 * j))))) :
    HasSum targetTerm targetVal := by
  have hbase : gammaKernelSum (a + f) (b + e) (n + a + d) (n + c) =
      Real.Gamma (a + f) * Real.Gamma (b + e) *
          Real.Gamma (n + a + d - (a + f) - (b + e)) /
        (Real.Gamma (n + a + d - (a + f)) * Real.Gamma (n + a + d - (b + e))) := by
    rw [hl₂eq]
    exact gammaKernelSum_one_right (pos_add_nat_ne_zero hu₁) (pos_add_nat_ne_zero hu₂)
      (pos_add_nat_ne_zero hl₁) hconv
  refine thm1_hasSum_of_term_eq hs (pos_add_nat_ne_zero hu₁) (pos_add_nat_ne_zero hu₂)
    (pos_add_nat_ne_zero (by linarith)) (pos_add_nat_ne_zero (by linarith)) hbase ?_ hterm
  rw [hval, cancel_gamma_u_prod (Real.Gamma_pos_of_pos hu₁).ne' (Real.Gamma_pos_of_pos hu₂).ne']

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

private lemma gamma_three_halves_mul_half :
    Real.Gamma (3 / 2) * Real.Gamma (1 / 2) = Real.pi / 2 := by
  rw [gamma_three_halves, Real.Gamma_one_half_eq]
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  nlinarith [hsq]

private lemma gamma_five_halves_mul_half :
    Real.Gamma (5 / 2) * Real.Gamma (1 / 2) = 3 * Real.pi / 4 := by
  rw [gamma_five_halves, Real.Gamma_one_half_eq]
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  nlinarith [hsq]

private lemma gamma_seven_halves_mul_half :
    Real.Gamma (7 / 2) * Real.Gamma (1 / 2) = 15 * Real.pi / 8 := by
  rw [gamma_seven_halves, Real.Gamma_one_half_eq]
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  nlinarith [hsq]

private lemma gamma_four_thirds : Real.Gamma (4 / 3) = (1 / 3 : ℝ) * Real.Gamma (1 / 3) := by
  rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

private lemma gamma_seven_thirds : Real.Gamma (7 / 3) = (4 / 9 : ℝ) * Real.Gamma (1 / 3) := by
  rw [show (7 / 3 : ℝ) = 4 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_four_thirds]
  ring

private lemma gamma_eight_thirds : Real.Gamma (8 / 3) = (10 / 9 : ℝ) * Real.Gamma (2 / 3) := by
  rw [show (8 / 3 : ℝ) = 5 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  ring

private lemma gamma_five_fourths : Real.Gamma (5 / 4) = (1 / 4 : ℝ) * Real.Gamma (1 / 4) := by
  rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

private lemma gamma_seven_fourths : Real.Gamma (7 / 4) = (3 / 4 : ℝ) * Real.Gamma (3 / 4) := by
  rw [show (7 / 4 : ℝ) = 3 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

private lemma gamma_nine_fourths : Real.Gamma (9 / 4) = (5 / 16 : ℝ) * Real.Gamma (1 / 4) := by
  rw [show (9 / 4 : ℝ) = 5 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_five_fourths]
  ring

private lemma gamma_four_two_one_quarters :
    Real.Gamma 4 * Real.Gamma 2 * Real.Gamma 1 / (Real.Gamma (7 / 4) * Real.Gamma (5 / 4)) =
      16 * Real.sqrt 2 / Real.pi := by
  rw [gamma_four, Real.Gamma_two, Real.Gamma_one, gamma_seven_fourths, gamma_five_fourths]
  have hprod := Gamma_one_fourth_mul_Gamma_three_fourths
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [show (3 / 4 * Real.Gamma (3 / 4)) * (1 / 4 * Real.Gamma (1 / 4)) =
      3 / 16 * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) by ring, hprod]
  field_simp [Real.pi_ne_zero, h2]
  nlinarith [hsq2]

private lemma gamma_seven_sixths : Real.Gamma (7 / 6) = (1 / 6 : ℝ) * Real.Gamma (1 / 6) := by
  rw [show (7 / 6 : ℝ) = 1 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

private lemma gamma_eleven_sixths : Real.Gamma (11 / 6) = (5 / 6 : ℝ) * Real.Gamma (5 / 6) := by
  rw [show (11 / 6 : ℝ) = 5 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

private lemma gamma_seventeen_sixths :
    Real.Gamma (17 / 6) = (55 / 36 : ℝ) * Real.Gamma (5 / 6) := by
  rw [show (17 / 6 : ℝ) = 11 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_eleven_sixths]
  ring

private lemma gamma_twentythree_sixths :
    Real.Gamma (23 / 6) = (935 / 216 : ℝ) * Real.Gamma (5 / 6) := by
  rw [show (23 / 6 : ℝ) = 17 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_seventeen_sixths]
  ring

private lemma gamma_five_sixths_mul_one_third_div_two_thirds :
    Real.Gamma (5 / 6) * Real.Gamma (1 / 3) / Real.Gamma (2 / 3) =
      (2 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt Real.pi := by
  rw [Gamma_five_sixths, Gamma_two_thirds]
  have hG : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2pow : (2 : ℝ) ^ (4 / 3 : ℝ) = 2 * (2 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  have hpipow : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [h2pow, hpipow]
  field_simp [hG, h3, hpi]

private lemma gamma_two_thirds_mul_one_sixth_div_one_third :
    Real.Gamma (2 / 3) * Real.Gamma (1 / 6) / Real.Gamma (1 / 3) =
      (4 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt Real.pi := by
  rw [Gamma_one_sixth, Gamma_two_thirds]
  have hG : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have h4pow : (4 : ℝ) ^ (1 / 3 : ℝ) = (2 : ℝ) ^ (2 / 3 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
      ← Real.rpow_mul (by norm_num)]
    congr 1; norm_num
  rw [h4pow]
  field_simp [hG, h3, hspi]
  rw [hsqpi]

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

private lemma pochhammer_half_one_two_ne (j : ℕ) :
    pochhammer (1 / 2) j ≠ 0 ∧ pochhammer 1 j ≠ 0 ∧ pochhammer 2 j ≠ 0 :=
  ⟨poch_pos_ne j (1 / 2) (by norm_num), poch_pos_ne j 1 (by norm_num),
    poch_pos_ne j 2 (by norm_num)⟩

/-! ### Theorem 1 Examples 1–18 (`thm1Input`, rate `-1/4`) -/

/-- Hypergeometric acceleration series of convergence rate `-1/4` evaluating to `64 √3 / 9`:
`64 √3 / 9 = ∑_{j=0}^∞ (-1/4)^j [1/6, 7/12, 13/12; 1, 4/3, 4/3]_j (120 j² + 94 j + 15)`. -/
theorem example_1 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (1 / 6) j * pochhammer (7 / 12) j * pochhammer (13 / 12) j /
            (pochhammer 1 j * pochhammer (4 / 3) j * pochhammer (4 / 3) j)) *
          (120 * (j : ℝ) ^ 2 + 94 * j + 15))
      (64 * Real.sqrt 3 / 9) := by
  refine thm1_gen_one_left
    (a := 1 / 3) (b := 1 / 3) (c := 2 / 3) (d := 0) (e := -1 / 2) (f := 1 / 2) (n := 2 / 3)
    (K := 6) (by norm_num) (pos_add_nat_ne_zero (by norm_num))
    (add_nat_ne_zero_of_mul_int (q := 6) (p := -1) (by norm_num) (by decide))
    (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, gamma_seven_thirds, gamma_three_halves, Real.Gamma_one_half_eq]
    have hprod := Gamma_one_third_mul_Gamma_two_thirds
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [show 2 * (4 / 9 * Real.Gamma (1 / 3)) * Real.Gamma (2 / 3) =
        8 / 9 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) by ring, hprod]
    field_simp [hpi, h3]
    nlinarith [hsq, hsq3]
  · norm_num only
    rw [thm1KernelPoly_def,
      poch_shift_one (x := 4 / 3) (y := 1 / 3) (by norm_num) (by norm_num) j,
      poch_shift_two (x := 7 / 3) (y := 1 / 3) (by norm_num) (by norm_num) (by norm_num) j,
      pochhammer_two_eq j]
    have hp1 := poch_pos_ne j (5 / 6) (by norm_num)
    have hp2 := poch_pos_ne j (3 / 2) (by norm_num)
    have hp3 := poch_pos_ne j (1 / 3) (by norm_num)
    have hp4 := poch_pos_ne j 1 (by norm_num)
    have hpow := neg_quarter_pow_ne j
    field_simp [hp1, hp2, hp3, hp4, hpow]
    ring

/-- Hypergeometric acceleration series of convergence rate `-1/4` evaluating to `128 √3 / 9`:
`128 √3 / 9 = ∑_{j=0}^∞ (-1/4)^j [1/4, 1/2, 3/4; 1, 4/3, 5/3]_j (120 j² + 118 j + 27)`. -/
theorem example_2 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (1 / 4) j * pochhammer (1 / 2) j * pochhammer (3 / 4) j /
            (pochhammer 1 j * pochhammer (4 / 3) j * pochhammer (5 / 3) j)) *
          (120 * (j : ℝ) ^ 2 + 118 * j + 27))
      (128 * Real.sqrt 3 / 9) := by
  refine thm1_pos_one_right
    (a := 1 / 6) (b := 1 / 6) (c := 3 / 4) (d := 1 / 4) (e := 0) (f := 0) (n := 1 / 4)
    (K := 96 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_eight_thirds, Real.Gamma_two, Real.Gamma_one_half_eq]
    have hprod := Gamma_one_third_mul_Gamma_two_thirds
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [show 10 / 9 * Real.Gamma (2 / 3) * 1 * Real.Gamma (1 / 3) =
        10 / 9 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) by ring, hprod]
    field_simp [hpi, h3]
    nlinarith [hsq, hsq3]
  · norm_num only
    rw [thm1KernelPoly_def,
      poch_shift_one (x := 11 / 6) (y := 5 / 6) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 5 / 3) (y := 2 / 3) (by norm_num) (by norm_num) j,
      pochhammer_two_eq j]
    have hp1 := poch_pos_ne j (1 / 6) (by norm_num)
    have hp2 := poch_pos_ne j (5 / 6) (by norm_num)
    have hp3 := poch_pos_ne j (2 / 3) (by norm_num)
    have hp4 := poch_pos_ne j (4 / 3) (by norm_num)
    have hp5 := poch_pos_ne j 1 (by norm_num)
    have hpow := neg_quarter_pow_ne j
    field_simp [hp1, hp2, hp3, hp4, hp5, hpow]
    ring

/-- Hypergeometric acceleration series of convergence rate `-1/4` evaluating to `-π / 3`:
`-π / 3 = ∑_{j=0}^∞ (-1/4)^j [7/6; 3/2]_j (360 j³ + 726 j² + 439 j + 85) /
((6 j - 1) (12 j + 7) (12 j + 13))`. -/
theorem example_3 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j * (pochhammer (7 / 6) j / pochhammer (3 / 2) j) *
          ((360 * (j : ℝ) ^ 3 + 726 * j ^ 2 + 439 * j + 85) /
            ((6 * (j : ℝ) - 1) * (12 * j + 7) * (12 * j + 13))))
      (-Real.pi / 3) := by
  have hu₁₂ : ∀ m : ℕ, -(1 / 6 : ℝ) + m ≠ 0 :=
    add_nat_ne_zero_of_mul_int (q := 6) (p := -1) (by norm_num) (by decide)
  refine thm1_gen_one_left
    (a := -1 / 12) (b := -1 / 12) (c := -1 / 12) (d := 1 / 6) (e := -1 / 12) (f := -1 / 12)
    (n := 11 / 12) (K := -3 / 5) (by norm_num)
    (by rwa [show (-1 / 12 + -1 / 12 : ℝ) = -(1 / 6) by norm_num])
    (by rwa [show (-1 / 12 + -1 / 12 : ℝ) = -(1 / 6) by norm_num])
    (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, gamma_eleven_sixths, gamma_seven_sixths, Real.Gamma_one]
    have hprod := Gamma_one_sixth_mul_Gamma_five_sixths
    rw [show 2 * (5 / 6 * Real.Gamma (5 / 6)) * (1 / 6 * Real.Gamma (1 / 6)) =
        5 / 18 * (Real.Gamma (1 / 6) * Real.Gamma (5 / 6)) by ring, hprod]
    ring
  · norm_num only
    have h11_6 : pochhammer (11 / 6) j =
        pochhammer (-(1 / 6)) j * ((6 * (j : ℝ) - 1) * (6 * j + 5) / -5) := by
      rw [poch_shift_two (x := 11 / 6) (y := -(1 / 6)) (by norm_num) (by norm_num) (by norm_num) j]
      congr 1; ring
    rw [thm1KernelPoly_def, h11_6, pochhammer_two_eq j]
    have h6j : (6 * (j : ℝ) - 1) ≠ 0 := fun h ↦ hu₁₂ j (by linarith)
    have h65 : (6 * (j : ℝ) + 5) ≠ 0 := by positivity
    have hp1 : pochhammer (-(1 / 6)) j ≠ 0 := poch_ne_zero_of_add hu₁₂ j
    have hp2 := poch_pos_ne j (7 / 12) (by norm_num)
    have hp3 := poch_pos_ne j (13 / 12) (by norm_num)
    have hp4 := poch_pos_ne j 1 (by norm_num)
    have hp5 := poch_pos_ne j (3 / 2) (by norm_num)
    have hpow := neg_quarter_pow_ne j
    field_simp [h6j, h65, hp1, hp2, hp3, hp4, hp5, hpow]
    ring

/-- Hypergeometric acceleration series of convergence rate `-1/4` evaluating to `160 √2`:
`160 √2 = ∑_{j=0}^∞ (-1/4)^j [3/4, 9/8, 13/8; 1, 9/4, 9/4]_j (160 j² + 420 j + 273)`. -/
theorem example_4 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (3 / 4) j * pochhammer (9 / 8) j * pochhammer (13 / 8) j /
            (pochhammer 1 j * pochhammer (9 / 4) j * pochhammer (9 / 4) j)) *
          (160 * (j : ℝ) ^ 2 + 420 * j + 273))
      (160 * Real.sqrt 2) := by
  refine thm1_pos_one_right
    (a := 1 / 2) (b := 1 / 2) (c := 1 / 2) (d := 3 / 2) (e := -1 / 4) (f := 1 / 4) (n := 1 / 2)
    (K := 160 / 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_nine_halves, Real.Gamma_two, gamma_three_halves,
      gamma_seven_fourths, gamma_nine_fourths]
    have hprod := Gamma_one_fourth_mul_Gamma_three_fourths
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    rw [show (3 / 4 * Real.Gamma (3 / 4)) * (5 / 16 * Real.Gamma (1 / 4)) =
        15 / 64 * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) by ring, hprod]
    field_simp [hpi, h2]
    nlinarith [hsq2, hsqpi]
  · norm_num only
    rw [thm1KernelPoly_def,
      poch_shift_two (x := 11 / 4) (y := 3 / 4) (by norm_num) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 7 / 4) (y := 3 / 4) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 9 / 4) (y := 5 / 4) (by norm_num) (by norm_num) j,
      pochhammer_two_eq j]
    have h1 := poch_pos_ne j (3 / 4) (by norm_num)
    have h2 := poch_pos_ne j (5 / 4) (by norm_num)
    have h3 := poch_pos_ne j 1 (by norm_num)
    have hpow := neg_quarter_pow_ne j
    field_simp [h1, h2, h3, hpow]
    ring

/-- Hypergeometric acceleration series of convergence rate `-1/4` evaluating to `110 2^(1/3) / 3`:
`110 2^(1/3) / 3 = ∑_{j=0}^∞ (-1/4)^j [7/12, 2/3, 13/12; 1, 17/12, 23/12]_j
(120 j² + 170 j + 57)`. -/
theorem example_5 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (7 / 12) j * pochhammer (2 / 3) j * pochhammer (13 / 12) j /
            (pochhammer 1 j * pochhammer (17 / 12) j * pochhammer (23 / 12) j)) *
          (120 * (j : ℝ) ^ 2 + 170 * j + 57))
      (110 * (2 : ℝ) ^ (1 / 3 : ℝ) / 3) := by
  refine thm1_gen_one_left
    (a := 1 / 3) (b := 1 / 3) (c := 2 / 3) (d := 0) (e := -1 / 2) (f := 1 / 3) (n := 2 / 3)
    (K := 165 / 8) (by norm_num) (pos_add_nat_ne_zero (by norm_num))
    (add_nat_ne_zero_of_mul_int (q := 6) (p := -1) (by norm_num) (by decide))
    (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, gamma_seven_thirds, gamma_three_halves]
    have hcombo := gamma_five_sixths_mul_one_third_div_two_thirds
    have hG23 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    calc 110 * (2 : ℝ) ^ (1 / 3 : ℝ) / 3
        = 165 / 8 * (16 / 9 * ((2 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt Real.pi) /
            Real.sqrt Real.pi) := by
          field_simp [hspi]; ring
      _ = 165 / 8 * (16 / 9 * (Real.Gamma (5 / 6) * Real.Gamma (1 / 3) / Real.Gamma (2 / 3)) /
            Real.sqrt Real.pi) := by
          rw [hcombo]
      _ = _ := by field_simp [hG23, hspi]; ring
  · norm_num only
    rw [thm1KernelPoly_def,
      poch_shift_two (x := 7 / 3) (y := 1 / 3) (by norm_num) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 17 / 12) (y := 5 / 12) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 23 / 12) (y := 11 / 12) (by norm_num) (by norm_num) j,
      pochhammer_two_eq j]
    have hp1 := poch_pos_ne j (1 / 3) (by norm_num)
    have hp2 := poch_pos_ne j (5 / 12) (by norm_num)
    have hp3 := poch_pos_ne j (11 / 12) (by norm_num)
    have hp4 := poch_pos_ne j (3 / 2) (by norm_num)
    have hp5 := poch_pos_ne j 1 (by norm_num)
    have hpow := neg_quarter_pow_ne j
    field_simp [hp1, hp2, hp3, hp4, hp5, hpow]
    ring

/-- Hypergeometric acceleration series of convergence rate `-1/4` evaluating to `216 / π`:
`216 / π = ∑_{j=0}^∞ (-1/4)^j [-5/6, 1/12, 7/12, 5/6, 7/6; 1/2, 1, 1, 3/2, 2]_j
(2160 j³ + 2556 j² + 552 j + 35)`. -/
theorem example_6 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (-5 / 6) j * pochhammer (1 / 12) j * pochhammer (7 / 12) j *
              pochhammer (5 / 6) j * pochhammer (7 / 6) j /
            (pochhammer (1 / 2) j * pochhammer 1 j * pochhammer 1 j *
              pochhammer (3 / 2) j * pochhammer 2 j)) *
          (2160 * (j : ℝ) ^ 3 + 2556 * j ^ 2 + 552 * j + 35))
      (216 / Real.pi) := by
  have hu₁ : ∀ m : ℕ, -(5 / 6 : ℝ) + m ≠ 0 :=
    add_nat_ne_zero_of_mul_int (q := 6) (p := -5) (by norm_num) (by decide)
  have hu₂ : ∀ m : ℕ, -(1 / 6 : ℝ) + m ≠ 0 :=
    add_nat_ne_zero_of_mul_int (q := 6) (p := -1) (by norm_num) (by decide)
  have hbase :
      gammaKernelSum (-1 / 2 + -1 / 3 : ℝ) (-1 / 2 + 1 / 3)
          (3 / 4 + -1 / 2 + -1 / 4) (3 / 4 + 1 / 4) =
        Real.Gamma (-(5 / 6) + 1) * Real.Gamma (-(1 / 6) + 1) *
            Real.Gamma (1 - -(5 / 6) - -(1 / 6) - 1) /
          (Real.Gamma (1 - -(5 / 6)) * Real.Gamma (1 - -(1 / 6))) := by
    rw [show (-1 / 2 + -1 / 3 : ℝ) = -(5 / 6) by norm_num,
      show (-1 / 2 + 1 / 3 : ℝ) = -(1 / 6) by norm_num,
      show (3 / 4 + -1 / 2 + -1 / 4 : ℝ) = 0 by norm_num,
      show (3 / 4 + 1 / 4 : ℝ) = 1 by norm_num]
    exact gammaKernelSum_zero_left
      (by rw [show (-(5 / 6) + 1 : ℝ) = 1 / 6 by norm_num]; exact pos_add_nat_ne_zero (by norm_num))
      (by rw [show (-(1 / 6) + 1 : ℝ) = 5 / 6 by norm_num]; exact pos_add_nat_ne_zero (by norm_num))
      (pos_add_nat_ne_zero (by norm_num)) (by norm_num)
  refine thm1_hasSum_of_term_eq
    (a := -1 / 2) (b := -1 / 2) (c := 1 / 4) (d := -1 / 4) (e := 1 / 3) (f := -1 / 3) (n := 3 / 4)
    (K := 432) (by norm_num)
    (by rwa [show (-1 / 2 + -1 / 3 : ℝ) = -(5 / 6) by norm_num])
    (by rwa [show (-1 / 2 + 1 / 3 : ℝ) = -(1 / 6) by norm_num])
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num))
    hbase ?_ fun j ↦ ?_
  · norm_num only
    have h16 : Real.Gamma (1 / 6) = -(5 / 6) * Real.Gamma (-(5 / 6)) := by
      rw [show (1 / 6 : ℝ) = -(5 / 6) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have h56 : Real.Gamma (5 / 6) = -(1 / 6) * Real.Gamma (-(1 / 6)) := by
      rw [show (5 / 6 : ℝ) = -(1 / 6) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hg1 : Real.Gamma (-(5 / 6)) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hu₁)
    have hg2 : Real.Gamma (-(1 / 6)) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hu₂)
    rw [h16, h56, Real.Gamma_two, Real.Gamma_one, gamma_eleven_sixths, gamma_seven_sixths]
    have hprod := Gamma_one_sixth_mul_Gamma_five_sixths
    rw [show (5 / 6 * Real.Gamma (5 / 6)) * (1 / 6 * Real.Gamma (1 / 6)) =
        5 / 36 * (Real.Gamma (1 / 6) * Real.Gamma (5 / 6)) by ring, hprod]
    field_simp [hg1, hg2, Real.pi_ne_zero]
    ring
  · norm_num only
    rw [thm1KernelPoly_def]
    rcases pochhammer_half_one_two_ne j with ⟨hp1, hp2, hp4⟩
    have hp3 := poch_pos_ne j (3 / 2) (by norm_num)
    have hpow := neg_quarter_pow_ne j
    field_simp [hp1, hp2, hp3, hp4, hpow]
    ring

/-- Hypergeometric acceleration series of convergence rate `-1/4` evaluating to `1296 / π`:
`1296 / π = ∑_{j=0}^∞ (-1/4)^j [-1/6, 5/12, 5/6, 11/12, 7/6; 1, 1, 3/2, 3/2, 2]_j
(2160 j³ + 4140 j² + 2316 j + 385)`. -/
theorem example_7 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (-1 / 6) j * pochhammer (5 / 12) j * pochhammer (5 / 6) j *
              pochhammer (11 / 12) j * pochhammer (7 / 6) j /
            (pochhammer 1 j * pochhammer 1 j * pochhammer (3 / 2) j *
              pochhammer (3 / 2) j * pochhammer 2 j)) *
          (2160 * (j : ℝ) ^ 3 + 4140 * j ^ 2 + 2316 * j + 385))
      (1296 / Real.pi) := by
  have hu₁ : ∀ m : ℕ, -(1 / 6 : ℝ) + m ≠ 0 :=
    add_nat_ne_zero_of_mul_int (q := 6) (p := -1) (by norm_num) (by decide)
  refine thm1_gen_one_left
    (a := 1 / 3) (b := 2 / 3) (c := 1 / 3) (d := 0) (e := -1 / 2) (f := -1 / 2) (n := 2 / 3)
    (K := 216) (by norm_num)
    (by rwa [show (1 / 3 + -1 / 2 : ℝ) = -(1 / 6) by norm_num])
    (pos_add_nat_ne_zero (by norm_num)) (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, Real.Gamma_two, Real.Gamma_one, gamma_seven_sixths]
    have hprod := Gamma_one_sixth_mul_Gamma_five_sixths
    rw [show (1 / 6 * Real.Gamma (1 / 6)) * Real.Gamma (5 / 6) =
        1 / 6 * (Real.Gamma (1 / 6) * Real.Gamma (5 / 6)) by ring, hprod]
    field_simp [Real.pi_ne_zero]
    ring
  · norm_num only
    rw [thm1KernelPoly_def, pochhammer_three_halves_eq j, pochhammer_two_eq j]
    have h1 : pochhammer (-(1 / 6)) j ≠ 0 := poch_ne_zero_of_add hu₁ j
    have h2 := poch_pos_ne j (1 / 2) (by norm_num)
    have h3 := poch_pos_ne j 1 (by norm_num)
    have hpow := neg_quarter_pow_ne j
    field_simp [h1, h2, h3, hpow]
    ring

/-- Hypergeometric acceleration series of convergence rate `-1/4` evaluating to
`2048 √2 / (3 π)`:
`2048 √2 / (3 π) = ∑_{j=0}^∞ (-1/4)^j [1/4, 1/4, 5/8, 9/8, 7/4; 1, 3/2, 3/2, 2, 2]_j
(640 j³ + 1712 j² + 1360 j + 315)`. -/
theorem example_8 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (1 / 4) j * pochhammer (1 / 4) j * pochhammer (5 / 8) j *
              pochhammer (9 / 8) j * pochhammer (7 / 4) j /
            (pochhammer 1 j * pochhammer (3 / 2) j * pochhammer (3 / 2) j *
              pochhammer 2 j * pochhammer 2 j)) *
          (640 * (j : ℝ) ^ 3 + 1712 * j ^ 2 + 1360 * j + 315))
      (2048 * Real.sqrt 2 / (3 * Real.pi)) := by
  refine thm1_pos_one_right
    (a := 1 / 2) (b := 1 / 2) (c := -1 / 2) (d := 0) (e := 1 / 4) (f := -1 / 4) (n := 3 / 2)
    (K := 128 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_four_two_one_quarters]
    ring
  · norm_num only
    rw [thm1KernelPoly_def, pochhammer_three_halves_eq j, pochhammer_five_halves_eq j]
    rcases pochhammer_half_one_two_ne j with ⟨h12, h1, h2⟩
    field_simp [h12, h1, h2, neg_quarter_pow_ne j]; ring

/-- Hypergeometric acceleration series of convergence rate `-1/4` evaluating to
`2048 √2 / (3 π)`:
`2048 √2 / (3 π) = ∑_{j=0}^∞ (-1/4)^j [3/4, 3/4, 7/8, 5/4, 11/8; 1, 3/2, 3/2, 2, 2]_j
(640 j³ + 1680 j² + 1424 j + 385)`. -/
theorem example_9 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (3 / 4) j * pochhammer (3 / 4) j * pochhammer (7 / 8) j *
              pochhammer (5 / 4) j * pochhammer (11 / 8) j /
            (pochhammer 1 j * pochhammer (3 / 2) j * pochhammer (3 / 2) j *
              pochhammer 2 j * pochhammer 2 j)) *
          (640 * (j : ℝ) ^ 3 + 1680 * j ^ 2 + 1424 * j + 385))
      (2048 * Real.sqrt 2 / (3 * Real.pi)) := by
  refine thm1_pos_one_right
    (a := 1 / 2) (b := 1 / 2) (c := -1 / 2) (d := 0) (e := -1 / 4) (f := 1 / 4) (n := 3 / 2)
    (K := 128 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [mul_comm (Real.Gamma (5 / 4)), gamma_four_two_one_quarters]
    ring
  · norm_num only
    rw [thm1KernelPoly_def, pochhammer_three_halves_eq j, pochhammer_five_halves_eq j]
    rcases pochhammer_half_one_two_ne j with ⟨h12, h1, h2⟩
    field_simp [h12, h1, h2, neg_quarter_pow_ne j]; ring

/-- Hypergeometric acceleration series of convergence rate `-1/4` evaluating to `8 √2`:
`8 √2 = ∑_{j=0}^∞ (-1/4)^j [5/8, 3/4, 9/8; 1/2, 1, 3/2]_j (40 j + 19)`. -/
theorem example_10 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (5 / 8) j * pochhammer (3 / 4) j * pochhammer (9 / 8) j /
            (pochhammer (1 / 2) j * pochhammer 1 j * pochhammer (3 / 2) j)) *
          (40 * (j : ℝ) + 19))
      (8 * Real.sqrt 2) := by
  refine thm1_gen_one_left
    (a := -1 / 2) (b := -1 / 2) (c := -1 / 4) (d := 3 / 4) (e := 1 / 4) (f := 3 / 4)
    (n := 3 / 4) (K := 16) (by norm_num) (pos_add_nat_ne_zero (by norm_num))
    (add_nat_ne_zero_of_mul_int (q := 4) (p := -1) (by norm_num) (by decide))
    (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, mul_assoc, gamma_three_halves_mul_half,
      Gamma_one_fourth_mul_Gamma_three_fourths]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [Real.pi_ne_zero, h2]
    nlinarith [hsq2]
  · norm_num only
    rw [thm1KernelPoly_def, pochhammer_three_halves_eq j, pochhammer_two_eq j]
    have h1 := poch_pos_ne j (1 / 4) (by norm_num)
    have h2 := poch_pos_ne j (3 / 4) (by norm_num)
    have h3 := poch_pos_ne j (1 / 2) (by norm_num)
    have h4 := poch_pos_ne j 1 (by norm_num)
    have hpow := neg_quarter_pow_ne j
    field_simp [h1, h2, h3, h4, hpow]
    ring

/-- Hypergeometric acceleration series of convergence rate `-1/4` evaluating to `16 √2`:
`16 √2 = ∑_{j=0}^∞ (-1/4)^j [1/8, 5/8, 3/4; 1, 3/2, 3/2]_j (40 j + 23)`. -/
theorem example_11 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (1 / 8) j * pochhammer (5 / 8) j * pochhammer (3 / 4) j /
            (pochhammer 1 j * pochhammer (3 / 2) j * pochhammer (3 / 2) j)) *
          (40 * (j : ℝ) + 23))
      (16 * Real.sqrt 2) := by
  refine thm1_pos_one_left
    (a := -1 / 2) (b := 1 / 2) (c := 3 / 4) (d := 3 / 4) (e := 1 / 4) (f := 3 / 4)
    (n := 3 / 4) (K := 16 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, mul_assoc, gamma_five_halves_mul_half, gamma_five_fourths]
    have hprod := Gamma_one_fourth_mul_Gamma_three_fourths
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [show (1 / 4 * Real.Gamma (1 / 4)) * Real.Gamma (3 / 4) =
        1 / 4 * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) by ring, hprod]
    field_simp [Real.pi_ne_zero, h2]
    nlinarith [hsq2]
  · norm_num only
    rw [thm1KernelPoly_def,
      poch_shift_one (x := 5 / 2) (y := 3 / 2) (by norm_num) (by norm_num) j,
      pochhammer_two_eq j]
    have h1 := poch_pos_ne j (1 / 4) (by norm_num)
    have h2 := poch_pos_ne j (3 / 4) (by norm_num)
    have h3 := poch_pos_ne j (3 / 2) (by norm_num)
    have h4 := poch_pos_ne j 1 (by norm_num)
    have hpow := neg_quarter_pow_ne j
    field_simp [h1, h2, h3, h4, hpow]
    ring

/-- Hypergeometric acceleration series of convergence rate `-1/4` evaluating to `8 √2 / 5`:
`8 √2 / 5 = ∑_{j=0}^∞ (-1/4)^j [5/8, 3/4, 9/8; 1, 5/4, 5/4]_j (8 j + 3)`. -/
theorem example_12 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (5 / 8) j * pochhammer (3 / 4) j * pochhammer (9 / 8) j /
            (pochhammer 1 j * pochhammer (5 / 4) j * pochhammer (5 / 4) j)) *
          (8 * (j : ℝ) + 3))
      (8 * Real.sqrt 2 / 5) := by
  refine thm1_pos_one_right
    (a := 1 / 2) (b := 1 / 2) (c := 1 / 2) (d := 1 / 2) (e := -1 / 4) (f := 1 / 4) (n := 1 / 2)
    (K := 32 / 75) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [Real.Gamma_two, show Real.Gamma (7 / 2) * 1 * Real.Gamma (1 / 2) =
        Real.Gamma (7 / 2) * Real.Gamma (1 / 2) by ring,
      gamma_seven_halves_mul_half, gamma_five_fourths]
    have hprod := Gamma_one_fourth_mul_Gamma_three_fourths
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [show Real.Gamma (3 / 4) * (1 / 4 * Real.Gamma (1 / 4)) =
        1 / 4 * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) by ring, hprod]
    field_simp [Real.pi_ne_zero, h2]
    nlinarith [hsq2]
  · norm_num only
    rw [thm1KernelPoly_def,
      poch_shift_one (x := 5 / 4) (y := 1 / 4) (by norm_num) (by norm_num) j,
      poch_shift_two (x := 9 / 4) (y := 1 / 4) (by norm_num) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 7 / 4) (y := 3 / 4) (by norm_num) (by norm_num) j,
      pochhammer_two_eq j]
    have h1 := poch_pos_ne j (1 / 4) (by norm_num)
    have h2 := poch_pos_ne j (3 / 4) (by norm_num)
    have h3 := poch_pos_ne j 1 (by norm_num)
    have hpow := neg_quarter_pow_ne j
    field_simp [h1, h2, h3, hpow]
    ring

/-- Hypergeometric acceleration series of convergence rate `-1/4` evaluating to `416 √2 / 81`:
`416 √2 / 81 = ∑_{j=0}^∞ (-1/4)^j [7/8, 5/4, 11/8; 1, 17/12, 25/12]_j (8 j + 9)`. -/
theorem example_13 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (7 / 8) j * pochhammer (5 / 4) j * pochhammer (11 / 8) j /
            (pochhammer 1 j * pochhammer (17 / 12) j * pochhammer (25 / 12) j)) *
          (8 * (j : ℝ) + 9))
      (416 * Real.sqrt 2 / 81) := by
  refine thm1_pos_one_right
    (a := -1 / 12) (b := -1 / 12) (c := 0) (d := 11 / 12) (e := 1 / 6) (f := 2 / 3) (n := 1)
    (K := 1248 / 935) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_twentythree_sixths, Real.Gamma_two, gamma_seven_sixths,
      gamma_five_fourths, gamma_seven_fourths]
    have hp6 := Gamma_one_sixth_mul_Gamma_five_sixths
    have hp4 := Gamma_one_fourth_mul_Gamma_three_fourths
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [show (935 / 216 * Real.Gamma (5 / 6)) * 1 * (1 / 6 * Real.Gamma (1 / 6)) =
        935 / 1296 * (Real.Gamma (1 / 6) * Real.Gamma (5 / 6)) by ring,
      show (1 / 4 * Real.Gamma (1 / 4)) * (3 / 4 * Real.Gamma (3 / 4)) =
        3 / 16 * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) by ring, hp6, hp4]
    field_simp [Real.pi_ne_zero, h2]
    nlinarith [hsq2]
  · norm_num only
    rw [thm1KernelPoly_def,
      poch_shift_one (x := 23 / 12) (y := 11 / 12) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 25 / 12) (y := 13 / 12) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 29 / 12) (y := 17 / 12) (by norm_num) (by norm_num) j,
      pochhammer_two_eq j]
    have h1 := poch_pos_ne j (7 / 12) (by norm_num)
    have h2 := poch_pos_ne j (11 / 12) (by norm_num)
    have h3 := poch_pos_ne j (13 / 12) (by norm_num)
    have h4 := poch_pos_ne j (17 / 12) (by norm_num)
    have h5 := poch_pos_ne j 1 (by norm_num)
    have hpow := neg_quarter_pow_ne j
    field_simp [h1, h2, h3, h4, h5, hpow]
    ring

/-- Hypergeometric acceleration series of convergence rate `-1/4` evaluating to `56 √2 / 3`:
`56 √2 / 3 = ∑_{j=0}^∞ (-1/4)^j [1/8, 5/8, 3/4; 11/12, 1, 19/12]_j (40 j + 27)`. -/
theorem example_14 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (1 / 8) j * pochhammer (5 / 8) j * pochhammer (3 / 4) j /
            (pochhammer (11 / 12) j * pochhammer 1 j * pochhammer (19 / 12) j)) *
          (40 * (j : ℝ) + 27))
      (56 * Real.sqrt 2 / 3) := by
  refine thm1_pos_one_right
    (a := -1 / 12) (b := -1 / 12) (c := 0) (d := -1 / 12) (e := 2 / 3) (f := 1 / 6) (n := 1)
    (K := 672 / 55) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_seventeen_sixths, Real.Gamma_two]
    have hp6 := Gamma_one_sixth_mul_Gamma_five_sixths
    have hp4 := Gamma_one_fourth_mul_Gamma_three_fourths
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [show (55 / 36 * Real.Gamma (5 / 6)) * 1 * Real.Gamma (1 / 6) =
        55 / 36 * (Real.Gamma (1 / 6) * Real.Gamma (5 / 6)) by ring,
      show Real.Gamma (3 / 4) * Real.Gamma (1 / 4) =
        Real.Gamma (1 / 4) * Real.Gamma (3 / 4) by ring, hp6, hp4]
    field_simp [Real.pi_ne_zero, h2]
    nlinarith [hsq2]
  · norm_num only
    rw [thm1KernelPoly_def,
      poch_shift_one (x := 17 / 12) (y := 5 / 12) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 19 / 12) (y := 7 / 12) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 23 / 12) (y := 11 / 12) (by norm_num) (by norm_num) j,
      pochhammer_two_eq j]
    have h1 := poch_pos_ne j (1 / 12) (by norm_num)
    have h2 := poch_pos_ne j (5 / 12) (by norm_num)
    have h3 := poch_pos_ne j (7 / 12) (by norm_num)
    have h4 := poch_pos_ne j (11 / 12) (by norm_num)
    have h5 := poch_pos_ne j 1 (by norm_num)
    have hpow := neg_quarter_pow_ne j
    field_simp [h1, h2, h3, h4, h5, hpow]
    ring

/-- Hypergeometric acceleration series of convergence rate `-1/4` evaluating to `256 √3 / 9`:
`256 √3 / 9 = ∑_{j=0}^∞ (-1/4)^j [-1/12, 5/12, 5/6; 1, 5/3, 5/3]_j (60 j + 49)`. -/
theorem example_15 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (-1 / 12) j * pochhammer (5 / 12) j * pochhammer (5 / 6) j /
            (pochhammer 1 j * pochhammer (5 / 3) j * pochhammer (5 / 3) j)) *
          (60 * (j : ℝ) + 49))
      (256 * Real.sqrt 3 / 9) := by
  refine thm1_pos_one_left
    (a := 1 / 6) (b := 5 / 6) (c := 5 / 6) (d := 0) (e := 1 / 3) (f := 0) (n := 5 / 6)
    (K := 48 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, gamma_eight_thirds, gamma_three_halves_mul_half]
    have hprod := Gamma_one_third_mul_Gamma_two_thirds
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [show 2 * (10 / 9 * Real.Gamma (2 / 3)) * Real.Gamma (1 / 3) =
        20 / 9 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) by ring, hprod]
    field_simp [Real.pi_ne_zero, h3]
    nlinarith [hsq3]
  · norm_num only
    rw [thm1KernelPoly_def, pochhammer_three_halves_eq j,
      poch_shift_one (x := 5 / 3) (y := 2 / 3) (by norm_num) (by norm_num) j,
      poch_shift_two (x := 8 / 3) (y := 2 / 3) (by norm_num) (by norm_num) (by norm_num) j,
      pochhammer_two_eq j]
    have h1 := poch_pos_ne j (1 / 6) (by norm_num)
    have h2 := poch_pos_ne j (1 / 2) (by norm_num)
    have h3 := poch_pos_ne j (2 / 3) (by norm_num)
    have h4 := poch_pos_ne j 1 (by norm_num)
    have hpow := neg_quarter_pow_ne j
    field_simp [h1, h2, h3, h4, hpow]
    ring

/-- Hypergeometric acceleration series of convergence rate `-1/4` evaluating to `44 2^(1/3) / 9`:
`44 2^(1/3) / 9 = ∑_{j=0}^∞ (-1/4)^j [2/3, 3/4, 5/4; 5/12, 1, 23/12]_j (10 j + 9)`. -/
theorem example_16 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (2 / 3) j * pochhammer (3 / 4) j * pochhammer (5 / 4) j /
            (pochhammer (5 / 12) j * pochhammer 1 j * pochhammer (23 / 12) j)) *
          (10 * (j : ℝ) + 9))
      (44 * (2 : ℝ) ^ (1 / 3 : ℝ) / 9) := by
  refine thm1_pos_one_right
    (a := 1 / 3) (b := 1 / 3) (c := 1 / 3) (d := 5 / 6) (e := 0) (f := 5 / 6) (n := 2 / 3)
    (K := 48 / 85) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_twentythree_sixths, Real.Gamma_two, gamma_three_halves]
    have hcombo := gamma_five_sixths_mul_one_third_div_two_thirds
    have hG23 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    calc 44 * (2 : ℝ) ^ (1 / 3 : ℝ) / 9
        = 48 / 85 * (935 / 108 * ((2 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt Real.pi) /
            Real.sqrt Real.pi) := by
          field_simp [hspi]; ring
      _ = 48 / 85 * (935 / 108 * (Real.Gamma (5 / 6) * Real.Gamma (1 / 3) / Real.Gamma (2 / 3)) /
            Real.sqrt Real.pi) := by
          rw [hcombo]
      _ = _ := by field_simp [hG23, hspi]; ring
  · norm_num only
    rw [thm1KernelPoly_def,
      poch_shift_one (x := 7 / 6) (y := 1 / 6) (by norm_num) (by norm_num) j,
      poch_shift_two (x := 29 / 12) (y := 5 / 12) (by norm_num) (by norm_num) (by norm_num) j,
      pochhammer_two_eq j]
    have h1 := poch_pos_ne j (1 / 6) (by norm_num)
    have h2 := poch_pos_ne j (5 / 12) (by norm_num)
    have h3 := poch_pos_ne j (2 / 3) (by norm_num)
    have h4 := poch_pos_ne j (23 / 12) (by norm_num)
    have h5 := poch_pos_ne j 1 (by norm_num)
    have hpow := neg_quarter_pow_ne j
    field_simp [h1, h2, h3, h4, h5, hpow]
    ring

/-- Hypergeometric acceleration series of convergence rate `-1/4` evaluating to `20 2^(1/3) / 3`:
`20 2^(1/3) / 3 = ∑_{j=0}^∞ (-1/4)^j [1/4, 2/3, 3/4; 11/12, 1, 17/12]_j (20 j + 9)`. -/
theorem example_17 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (1 / 4) j * pochhammer (2 / 3) j * pochhammer (3 / 4) j /
            (pochhammer (11 / 12) j * pochhammer 1 j * pochhammer (17 / 12) j)) *
          (20 * (j : ℝ) + 9))
      (20 * (2 : ℝ) ^ (1 / 3 : ℝ) / 3) := by
  refine thm1_pos_one_right
    (a := 1 / 6) (b := 1 / 6) (c := 1 / 3) (d := 0) (e := 1 / 6) (f := 0) (n := 2 / 3)
    (K := 48 / 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_seventeen_sixths, Real.Gamma_two, Real.Gamma_one_half_eq]
    have hcombo := gamma_five_sixths_mul_one_third_div_two_thirds
    have hG23 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    calc 20 * (2 : ℝ) ^ (1 / 3 : ℝ) / 3
        = 48 / 11 * (55 / 36 * ((2 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt Real.pi) /
            Real.sqrt Real.pi) := by
          field_simp [hspi]; ring
      _ = 48 / 11 * (55 / 36 * (Real.Gamma (5 / 6) * Real.Gamma (1 / 3) / Real.Gamma (2 / 3)) /
            Real.sqrt Real.pi) := by
          rw [hcombo]
      _ = _ := by field_simp [hG23, hspi]
  · norm_num only
    rw [thm1KernelPoly_def,
      poch_shift_one (x := 23 / 12) (y := 11 / 12) (by norm_num) (by norm_num) j,
      pochhammer_two_eq j]
    have h1 := poch_pos_ne j (1 / 6) (by norm_num)
    have h2 := poch_pos_ne j (2 / 3) (by norm_num)
    have h3 := poch_pos_ne j (11 / 12) (by norm_num)
    have h4 := poch_pos_ne j (17 / 12) (by norm_num)
    have h5 := poch_pos_ne j 1 (by norm_num)
    have hpow := neg_quarter_pow_ne j
    field_simp [h1, h2, h3, h4, h5, hpow]
    ring

/-- Hypergeometric acceleration series of convergence rate `-1/4` evaluating to `7 4^(1/3)`:
`7 4^(1/3) = ∑_{j=0}^∞ (-1/4)^j [-1/12, 1/3, 5/12; 1, 13/12, 19/12]_j (60 j + 11)`. -/
theorem example_18 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (-1 / 12) j * pochhammer (1 / 3) j * pochhammer (5 / 12) j /
            (pochhammer 1 j * pochhammer (13 / 12) j * pochhammer (19 / 12) j)) *
          (60 * (j : ℝ) + 11))
      (7 * (4 : ℝ) ^ (1 / 3 : ℝ)) := by
  refine thm1_pos_one_left
    (a := 1 / 6) (b := 5 / 6) (c := 5 / 6) (d := 0) (e := 1 / 3) (f := 1 / 6) (n := 5 / 6)
    (K := 21 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, gamma_eight_thirds, gamma_four_thirds, Real.Gamma_one_half_eq]
    have hcombo := gamma_two_thirds_mul_one_sixth_div_one_third
    have hG13 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    calc 7 * (4 : ℝ) ^ (1 / 3 : ℝ)
        = 21 / 20 * (20 / 3 * ((4 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt Real.pi) /
            Real.sqrt Real.pi) := by
          field_simp [hspi]; ring
      _ = 21 / 20 * (20 / 3 * (Real.Gamma (2 / 3) * Real.Gamma (1 / 6) / Real.Gamma (1 / 3)) /
            Real.sqrt Real.pi) := by
          rw [hcombo]
      _ = _ := by field_simp [hG13, hspi]; ring
  · norm_num only
    rw [thm1KernelPoly_def, pochhammer_three_halves_eq j,
      poch_shift_two (x := 8 / 3) (y := 2 / 3) (by norm_num) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 13 / 12) (y := 1 / 12) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 19 / 12) (y := 7 / 12) (by norm_num) (by norm_num) j,
      pochhammer_two_eq j]
    have h1 := poch_pos_ne j (1 / 12) (by norm_num)
    have h2 := poch_pos_ne j (7 / 12) (by norm_num)
    have h3 := poch_pos_ne j (1 / 2) (by norm_num)
    have h4 := poch_pos_ne j (2 / 3) (by norm_num)
    have h5 := poch_pos_ne j 1 (by norm_num)
    have hpow := neg_quarter_pow_ne j
    field_simp [h1, h2, h3, h4, h5, hpow]
    ring

end Papers.arxiv_2505_14392
