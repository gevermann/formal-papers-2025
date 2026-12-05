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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2505_14392.Defs

import Papers.arxiv_2505_14392.BaseSums
import Papers.arxiv_2505_14392.BivariateThm4
import Papers.arxiv_2505_14392.GammaKernel
import Papers.arxiv_2505_14392.MainTheorems
import Papers.arxiv_2505_14392.PochhammerBridge

/-!
# Accelerated Hypergeometric Series from Theorem 4 (Examples 68–83)

This module proves in Lean with standard axioms the remaining sixteen explicit rate-`+1/4`
hypergeometric series evaluations derived from `thm4_hasSum_of_term_eq` in John M. Campbell,
*An iterative approach toward hypergeometric accelerations* (`arXiv:2505.14392v1`).

## Main declarations

* `Papers.arxiv_2505_14392.example_68`–`Papers.arxiv_2505_14392.example_83`: exact `HasSum`
  evaluations for Examples 68–83 of Theorem 4 (`thm4Input`), including the digamma/cotangent quad
  series specialization (`example_70` via `hasSum_reciprocal_quad_one_sixth`), the Fabry–Guillera
  series (`example_79` via `hasSum_zeta_two_half_shifted`), and the Guillera–Gosper-type `π²`
  series (`example_80` via partial-fraction reduction to `hasSum_zeta_two_half_shifted` and
  `hasSum_reciprocal_telescope`).

## Source correspondence

* Section 4.2, Examples 68–83 (`IterativeV227.tex`, lines 2114–2225; cross-referenced with
  Section 1 equations `\eqref{pquarterRT1}`–`\eqref{20250513745PM1AAM1A}`, `\eqref{20250513856}`,
  `\eqref{20250513323AM1A}`, `\eqref{FabryGuillera}`, `\eqref{GuilleraGosper}`,
  `\eqref{7202757075414347465837PM2A}`, `\eqref{quasinewRT2p1}`, `\eqref{20727570757173310AM1A}`):
  `example_68`–`example_83`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_14392

/-! ### Internal nonvanishing, base-sum, Gamma-evaluation, and Pochhammer-shift helpers -/

private lemma pos_add_nat_ne_zero {x : ℝ} (hx : 0 < x) : ∀ m : ℕ, x + m ≠ 0 :=
  fun m ↦ by positivity

private lemma neg_unit_add_nat_ne_zero {x : ℝ} (hx0 : -1 < x) (hx1 : x < 0) :
    ∀ m : ℕ, x + m ≠ 0 := by
  intro m
  rcases m with _ | m
  · simp only [Nat.cast_zero, add_zero]; exact hx1.ne
  · push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma ne_neg_nat_of_add {x : ℝ} (hx : ∀ m : ℕ, x + m ≠ 0) :
    ∀ m : ℕ, x ≠ -(m : ℝ) := fun m hm ↦ hx m (by linarith)

private lemma poch_pos_ne (j : ℕ) (x : ℝ) (hx : 0 < x) : pochhammer x j ≠ 0 :=
  pochhammer_ne_zero_of_pos hx j

private lemma quarter_pow_ne (j : ℕ) : (1 / 4 : ℝ) ^ j ≠ 0 :=
  pow_ne_zero j (by norm_num)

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

private lemma cancel_gamma_u_prod {K gL1 gL2 u₁ u₂ gS gD1 gD2 : ℝ}
    (hu₁ : Real.Gamma u₁ ≠ 0) (hu₂ : Real.Gamma u₂ ≠ 0) :
    K * (gL1 * gL2 / (Real.Gamma u₁ * Real.Gamma u₂) *
        (Real.Gamma u₁ * Real.Gamma u₂ * gS / (gD1 * gD2))) =
      K * (gL1 * gL2 * gS / (gD1 * gD2)) := by
  field_simp [hu₁, hu₂]

private lemma thm4_gen_one_left {a b c d e f n K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 3 * n - a + d - b - c - e - f)
    (hu₁ : ∀ m : ℕ, b + f + m ≠ 0) (hu₂ : ∀ m : ℕ, c + e + m ≠ 0)
    (hl₁eq : 2 * n - a = 1) (hl₂ : 0 < n + d)
    (hconv : 0 < n + d - (b + f) - (c + e))
    (hval : targetVal =
      K * (Real.Gamma (2 * n - a + 1) * Real.Gamma (n + d + 1) *
          Real.Gamma (n + d - (b + f) - (c + e)) /
        (Real.Gamma (n + d - (b + f)) * Real.Gamma (n + d - (c + e)))))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((1 / 4 : ℝ) ^ j *
        (pochhammer (2 * n - a - b - f) j * pochhammer (2 * n - a - c - e) j *
          pochhammer (n + d - b - f) j * pochhammer (n + d - c - e) j /
          (pochhammer ((3 * n - a + d - b - c - e - f - 1) / 2) j *
            pochhammer ((3 * n - a + d - b - c - e - f) / 2) j *
            pochhammer (2 * n - a + 1) j * pochhammer (n + d + 1) j)) *
        (thm4KernelPoly (b + f) (c + e) (2 * n - a) (n + d) j /
          ((3 * n - a + d - b - c - e - f - 1 + 2 * j) *
            (3 * n - a + d - b - c - e - f + 2 * j))))) :
    HasSum targetTerm targetVal := by
  have hbase : gammaKernelSum (b + f) (c + e) (2 * n - a) (n + d) =
      Real.Gamma (b + f) * Real.Gamma (c + e) *
          Real.Gamma (n + d - (b + f) - (c + e)) /
        (Real.Gamma (n + d - (b + f)) * Real.Gamma (n + d - (c + e))) := by
    rw [hl₁eq]
    exact gammaKernelSum_one_left hu₁ hu₂ (pos_add_nat_ne_zero hl₂) hconv
  refine thm4_hasSum_of_term_eq hs hu₁ hu₂
    (pos_add_nat_ne_zero (by linarith)) (pos_add_nat_ne_zero (by linarith)) hbase ?_ hterm
  have hg₁ : Real.Gamma (b + f) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hu₁)
  have hg₂ : Real.Gamma (c + e) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hu₂)
  rw [hval, cancel_gamma_u_prod hg₁ hg₂]

private lemma thm4_pos_one_left {a b c d e f n K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 3 * n - a + d - b - c - e - f)
    (hu₁ : 0 < b + f) (hu₂ : 0 < c + e)
    (hl₁eq : 2 * n - a = 1) (hl₂ : 0 < n + d)
    (hconv : 0 < n + d - (b + f) - (c + e))
    (hval : targetVal =
      K * (Real.Gamma (2 * n - a + 1) * Real.Gamma (n + d + 1) *
          Real.Gamma (n + d - (b + f) - (c + e)) /
        (Real.Gamma (n + d - (b + f)) * Real.Gamma (n + d - (c + e)))))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((1 / 4 : ℝ) ^ j *
        (pochhammer (2 * n - a - b - f) j * pochhammer (2 * n - a - c - e) j *
          pochhammer (n + d - b - f) j * pochhammer (n + d - c - e) j /
          (pochhammer ((3 * n - a + d - b - c - e - f - 1) / 2) j *
            pochhammer ((3 * n - a + d - b - c - e - f) / 2) j *
            pochhammer (2 * n - a + 1) j * pochhammer (n + d + 1) j)) *
        (thm4KernelPoly (b + f) (c + e) (2 * n - a) (n + d) j /
          ((3 * n - a + d - b - c - e - f - 1 + 2 * j) *
            (3 * n - a + d - b - c - e - f + 2 * j))))) :
    HasSum targetTerm targetVal :=
  thm4_gen_one_left hs (pos_add_nat_ne_zero hu₁) (pos_add_nat_ne_zero hu₂)
    hl₁eq hl₂ hconv hval hterm

private lemma thm4_gen_one_right {a b c d e f n K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 3 * n - a + d - b - c - e - f)
    (hu₁ : ∀ m : ℕ, b + f + m ≠ 0) (hu₂ : ∀ m : ℕ, c + e + m ≠ 0)
    (hl₁ : 0 < 2 * n - a) (hl₂eq : n + d = 1)
    (hconv : 0 < 2 * n - a - (b + f) - (c + e))
    (hval : targetVal =
      K * (Real.Gamma (2 * n - a + 1) * Real.Gamma (n + d + 1) *
          Real.Gamma (2 * n - a - (b + f) - (c + e)) /
        (Real.Gamma (2 * n - a - (b + f)) * Real.Gamma (2 * n - a - (c + e)))))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((1 / 4 : ℝ) ^ j *
        (pochhammer (2 * n - a - b - f) j * pochhammer (2 * n - a - c - e) j *
          pochhammer (n + d - b - f) j * pochhammer (n + d - c - e) j /
          (pochhammer ((3 * n - a + d - b - c - e - f - 1) / 2) j *
            pochhammer ((3 * n - a + d - b - c - e - f) / 2) j *
            pochhammer (2 * n - a + 1) j * pochhammer (n + d + 1) j)) *
        (thm4KernelPoly (b + f) (c + e) (2 * n - a) (n + d) j /
          ((3 * n - a + d - b - c - e - f - 1 + 2 * j) *
            (3 * n - a + d - b - c - e - f + 2 * j))))) :
    HasSum targetTerm targetVal := by
  have hbase : gammaKernelSum (b + f) (c + e) (2 * n - a) (n + d) =
      Real.Gamma (b + f) * Real.Gamma (c + e) *
          Real.Gamma (2 * n - a - (b + f) - (c + e)) /
        (Real.Gamma (2 * n - a - (b + f)) * Real.Gamma (2 * n - a - (c + e))) := by
    rw [hl₂eq]
    exact gammaKernelSum_one_right hu₁ hu₂ (pos_add_nat_ne_zero hl₁) hconv
  refine thm4_hasSum_of_term_eq hs hu₁ hu₂
    (pos_add_nat_ne_zero (by linarith)) (pos_add_nat_ne_zero (by linarith)) hbase ?_ hterm
  have hg₁ : Real.Gamma (b + f) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hu₁)
  have hg₂ : Real.Gamma (c + e) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hu₂)
  rw [hval, cancel_gamma_u_prod hg₁ hg₂]

private lemma thm4_pos_one_right {a b c d e f n K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 3 * n - a + d - b - c - e - f)
    (hu₁ : 0 < b + f) (hu₂ : 0 < c + e)
    (hl₁ : 0 < 2 * n - a) (hl₂eq : n + d = 1)
    (hconv : 0 < 2 * n - a - (b + f) - (c + e))
    (hval : targetVal =
      K * (Real.Gamma (2 * n - a + 1) * Real.Gamma (n + d + 1) *
          Real.Gamma (2 * n - a - (b + f) - (c + e)) /
        (Real.Gamma (2 * n - a - (b + f)) * Real.Gamma (2 * n - a - (c + e)))))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((1 / 4 : ℝ) ^ j *
        (pochhammer (2 * n - a - b - f) j * pochhammer (2 * n - a - c - e) j *
          pochhammer (n + d - b - f) j * pochhammer (n + d - c - e) j /
          (pochhammer ((3 * n - a + d - b - c - e - f - 1) / 2) j *
            pochhammer ((3 * n - a + d - b - c - e - f) / 2) j *
            pochhammer (2 * n - a + 1) j * pochhammer (n + d + 1) j)) *
        (thm4KernelPoly (b + f) (c + e) (2 * n - a) (n + d) j /
          ((3 * n - a + d - b - c - e - f - 1 + 2 * j) *
            (3 * n - a + d - b - c - e - f + 2 * j))))) :
    HasSum targetTerm targetVal :=
  thm4_gen_one_right hs (pos_add_nat_ne_zero hu₁) (pos_add_nat_ne_zero hu₂)
    hl₁ hl₂eq hconv hval hterm

private lemma gamma_three : Real.Gamma 3 = 2 := by
  rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]
  norm_num

private lemma gamma_neg_one_half : Real.Gamma (-(1 / 2 : ℝ)) = -2 * Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (s := -(1 / 2 : ℝ)) (by norm_num)
  rw [show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h
  linarith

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

private lemma gamma_three_halves_mul_half :
    Real.Gamma (3 / 2) * Real.Gamma (1 / 2) = Real.pi / 2 := by
  rw [gamma_three_halves, Real.Gamma_one_half_eq]
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  nlinarith [hsq]

private lemma gamma_four_thirds : Real.Gamma (4 / 3) = (1 / 3 : ℝ) * Real.Gamma (1 / 3) := by
  rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

private lemma gamma_five_thirds : Real.Gamma (5 / 3) = (2 / 3 : ℝ) * Real.Gamma (2 / 3) := by
  rw [show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

private lemma gamma_seven_thirds : Real.Gamma (7 / 3) = (4 / 9 : ℝ) * Real.Gamma (1 / 3) := by
  rw [show (7 / 3 : ℝ) = 4 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_four_thirds]
  ring

private lemma gamma_eight_thirds : Real.Gamma (8 / 3) = (10 / 9 : ℝ) * Real.Gamma (2 / 3) := by
  rw [show (8 / 3 : ℝ) = 5 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_five_thirds]
  ring

private lemma gamma_five_fourths : Real.Gamma (5 / 4) = (1 / 4 : ℝ) * Real.Gamma (1 / 4) := by
  rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

private lemma gamma_nine_fourths : Real.Gamma (9 / 4) = (5 / 16 : ℝ) * Real.Gamma (1 / 4) := by
  rw [show (9 / 4 : ℝ) = 5 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_five_fourths]
  ring

private lemma gamma_seven_sixths : Real.Gamma (7 / 6) = (1 / 6 : ℝ) * Real.Gamma (1 / 6) := by
  rw [show (7 / 6 : ℝ) = 1 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

private lemma gamma_eleven_sixths : Real.Gamma (11 / 6) = (5 / 6 : ℝ) * Real.Gamma (5 / 6) := by
  rw [show (11 / 6 : ℝ) = 5 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

private lemma gamma_thirteen_sixths : Real.Gamma (13 / 6) = (7 / 36 : ℝ) * Real.Gamma (1 / 6) := by
  rw [show (13 / 6 : ℝ) = 7 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_seven_sixths]
  ring

private lemma gamma_seventeen_sixths :
    Real.Gamma (17 / 6) = (55 / 36 : ℝ) * Real.Gamma (5 / 6) := by
  rw [show (17 / 6 : ℝ) = 11 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_eleven_sixths]
  ring

private lemma gamma_nineteen_sixths :
    Real.Gamma (19 / 6) = (91 / 216 : ℝ) * Real.Gamma (1 / 6) := by
  rw [show (19 / 6 : ℝ) = 13 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_thirteen_sixths]
  ring

private lemma gamma_seventeen_twelfths :
    Real.Gamma (17 / 12) = (5 / 12 : ℝ) * Real.Gamma (5 / 12) := by
  rw [show (17 / 12 : ℝ) = 5 / 12 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

private lemma gamma_thirtyfive_twelfths :
    Real.Gamma (35 / 12) = (253 / 144 : ℝ) * Real.Gamma (11 / 12) := by
  rw [show (35 / 12 : ℝ) = 23 / 12 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    show (23 / 12 : ℝ) = 11 / 12 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  ring

private lemma gamma_sixths_div_thirds :
    Real.Gamma (1 / 6) * Real.Gamma (5 / 6) / (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) =
      Real.sqrt 3 := by
  rw [Gamma_one_sixth_mul_Gamma_five_sixths, Gamma_one_third_mul_Gamma_two_thirds]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, h3]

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

private lemma gamma_one_third_mul_half_div_two_thirds_one_sixth :
    Real.Gamma (1 / 3) * Real.Gamma (1 / 2) / (Real.Gamma (2 / 3) * Real.Gamma (1 / 6)) =
      (2 : ℝ) ^ (1 / 3 : ℝ) / 2 := by
  have hcombo := gamma_two_thirds_mul_one_sixth_div_one_third
  have hG13 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG23 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG16 : Real.Gamma (1 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hprod2 : (4 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 2),
      show (4 : ℝ) * 2 = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast 2 3,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have h4pos : (4 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hGrel : Real.Gamma (2 / 3) * Real.Gamma (1 / 6) =
      (4 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt Real.pi * Real.Gamma (1 / 3) := by
    field_simp [hG13] at hcombo
    linarith
  rw [Real.Gamma_one_half_eq, hGrel]
  field_simp [hG13, hspi, h4pos]
  linarith [hprod2]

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

/-! ### Non-Gauss base sums for Examples 70, 79, and 80 -/

private lemma gammaKernelSum_ex70 :
    gammaKernelSum (1 / 6) (-(1 / 6)) (13 / 6) (11 / 6) =
      -27 * Real.sqrt 3 * Real.pi / 4 := by
  have hm16 : ∀ m : ℕ, -(1 / 6 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  rw [gammaKernelSum_def, ← hasSum_reciprocal_quad_one_sixth.tsum_eq]
  congr 1
  ext k
  rw [gammaKernelTerm_def]
  have hk1 : (k : ℝ) + 1 / 6 ≠ 0 := by positivity
  have hk7 : (k : ℝ) + 7 / 6 ≠ 0 := by positivity
  have hkm : (k : ℝ) - 1 / 6 ≠ 0 := fun hk ↦ hm16 k (by linarith)
  have hk5 : (k : ℝ) + 5 / 6 ≠ 0 := by positivity
  have hG1 : Real.Gamma (13 / 6 + (k : ℝ)) =
      ((k : ℝ) + 7 / 6) * (((k : ℝ) + 1 / 6) * Real.Gamma (1 / 6 + (k : ℝ))) := by
    rw [show (13 / 6 : ℝ) + k = ((k : ℝ) + 7 / 6) + 1 by ring, Real.Gamma_add_one hk7,
      show (k : ℝ) + 7 / 6 = ((k : ℝ) + 1 / 6) + 1 by ring, Real.Gamma_add_one hk1,
      show (k : ℝ) + 1 / 6 = 1 / 6 + k by ring]
  have hG2 : Real.Gamma (11 / 6 + (k : ℝ)) =
      ((k : ℝ) + 5 / 6) * (((k : ℝ) - 1 / 6) * Real.Gamma (-(1 / 6) + (k : ℝ))) := by
    rw [show (11 / 6 : ℝ) + k = ((k : ℝ) + 5 / 6) + 1 by ring, Real.Gamma_add_one hk5,
      show (k : ℝ) + 5 / 6 = ((k : ℝ) - 1 / 6) + 1 by ring, Real.Gamma_add_one hkm,
      show (k : ℝ) - 1 / 6 = -(1 / 6) + k by ring]
  have hg1 : Real.Gamma (1 / 6 + (k : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg2 : Real.Gamma (-(1 / 6) + (k : ℝ)) ≠ 0 :=
    Real.Gamma_ne_zero fun m hm ↦ hm16 (k + m) (by push_cast; linarith)
  rw [hG1, hG2]
  generalize Real.Gamma (1 / 6 + (k : ℝ)) = g1 at hg1 ⊢
  generalize Real.Gamma (-(1 / 6) + (k : ℝ)) = g2 at hg2 ⊢
  field_simp [hk1, hk7, hkm, hk5, hg1, hg2]

private lemma gammaKernelSum_ex79 :
    gammaKernelSum (1 / 2) (1 / 2) (3 / 2) (3 / 2) = Real.pi ^ 2 / 2 := by
  rw [gammaKernelSum_def, ← hasSum_zeta_two_half_shifted.tsum_eq]
  congr 1
  ext k
  rw [gammaKernelTerm_def]
  have hk : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
  have hG : Real.Gamma (3 / 2 + (k : ℝ)) = ((k : ℝ) + 1 / 2) * Real.Gamma (1 / 2 + (k : ℝ)) := by
    rw [show (3 / 2 : ℝ) + k = ((k : ℝ) + 1 / 2) + 1 by ring, Real.Gamma_add_one hk,
      show (k : ℝ) + 1 / 2 = 1 / 2 + k by ring]
  have hg : Real.Gamma (1 / 2 + (k : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [hG]
  field_simp [hk, hg]

private lemma gammaKernelSum_ex80 :
    gammaKernelSum (1 / 2) (-(1 / 2)) (5 / 2) (3 / 2) = -(Real.pi ^ 2 / 2) := by
  have hm12' : ∀ m : ℕ, -(1 / 2 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have hm12 : ∀ k : ℕ, (k : ℝ) + -(1 / 2 : ℝ) ≠ 0 := fun k hk ↦ hm12' k (by linarith)
  have hp12 : ∀ k : ℕ, (k : ℝ) + (1 / 2 : ℝ) ≠ 0 := fun k ↦ by positivity
  have ht1 := hasSum_reciprocal_telescope hm12
  have ht2 := hasSum_reciprocal_telescope hp12
  have hcomb := ((ht1.add ht2).mul_left (1 / 2 : ℝ)).sub hasSum_zeta_two_half_shifted
  have hval : (1 / 2 : ℝ) * (1 / -(1 / 2 : ℝ) + 1 / (1 / 2 : ℝ)) - Real.pi ^ 2 / 2 =
      -(Real.pi ^ 2 / 2) := by ring
  rw [hval] at hcomb
  rw [gammaKernelSum_def, ← hcomb.tsum_eq]
  congr 1
  ext k
  have hk1 : (k : ℝ) + 1 / 2 ≠ 0 := hp12 k
  have hk3 : (k : ℝ) + 3 / 2 ≠ 0 := by positivity
  have hkm : (k : ℝ) - 1 / 2 ≠ 0 := fun hk ↦ hm12' k (by linarith)
  have hG1 : Real.Gamma (5 / 2 + (k : ℝ)) =
      ((k : ℝ) + 3 / 2) * (((k : ℝ) + 1 / 2) * Real.Gamma (1 / 2 + (k : ℝ))) := by
    rw [show (5 / 2 : ℝ) + k = ((k : ℝ) + 3 / 2) + 1 by ring, Real.Gamma_add_one hk3,
      show (k : ℝ) + 3 / 2 = ((k : ℝ) + 1 / 2) + 1 by ring, Real.Gamma_add_one hk1,
      show (k : ℝ) + 1 / 2 = 1 / 2 + k by ring]
  have hG2 : Real.Gamma (3 / 2 + (k : ℝ)) =
      ((k : ℝ) + 1 / 2) * (((k : ℝ) - 1 / 2) * Real.Gamma (-(1 / 2) + (k : ℝ))) := by
    rw [show (3 / 2 : ℝ) + k = ((k : ℝ) + 1 / 2) + 1 by ring, Real.Gamma_add_one hk1,
      show (k : ℝ) + 1 / 2 = ((k : ℝ) - 1 / 2) + 1 by ring, Real.Gamma_add_one hkm,
      show (k : ℝ) - 1 / 2 = -(1 / 2) + k by ring]
  have hg1 : Real.Gamma (1 / 2 + (k : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg2 : Real.Gamma (-(1 / 2) + (k : ℝ)) ≠ 0 :=
    Real.Gamma_ne_zero fun m hm ↦ hm12' (k + m) (by push_cast; linarith)
  have hL : gammaKernelTerm (1 / 2) (-(1 / 2)) (5 / 2) (3 / 2) k =
      1 / (((k : ℝ) - 1 / 2) * ((k : ℝ) + 1 / 2) ^ 2 * ((k : ℝ) + 3 / 2)) := by
    rw [gammaKernelTerm_def, hG1, hG2]
    generalize Real.Gamma (1 / 2 + (k : ℝ)) = g1 at hg1 ⊢
    generalize Real.Gamma (-(1 / 2) + (k : ℝ)) = g2 at hg2 ⊢
    field_simp [hk1, hk3, hkm, hg1, hg2]
  rw [hL,
    show (k : ℝ) + -(1 / 2 : ℝ) = (k : ℝ) - 1 / 2 by ring,
    show (k : ℝ) + 1 + -(1 / 2 : ℝ) = (k : ℝ) + 1 / 2 by ring,
    show (k : ℝ) + 1 + (1 / 2 : ℝ) = (k : ℝ) + 3 / 2 by ring]
  set x : ℝ := (k : ℝ) + 1 / 2
  have hx0 : x ≠ 0 := hk1
  have hx1 : x - 1 ≠ 0 := fun h ↦ hkm (by dsimp [x] at h; linarith)
  have hx2 : x + 1 ≠ 0 := fun h ↦ hk3 (by dsimp [x] at h; linarith)
  rw [show (k : ℝ) - 1 / 2 = x - 1 by dsimp [x]; ring,
    show (k : ℝ) + 3 / 2 = x + 1 by dsimp [x]; ring]
  field_simp [hx0, hx1, hx2]
  ring

/-! ### Theorem 4 Examples 68–83 (`thm4Input`, rate `+1/4`) -/

/-- Example 68 (`IterativeV227.tex`, line 2114):
`91 π / 18 = ∑_{j=0}^∞ (1/4)^j [1, 7/6, 7/6; 5/6, 19/12, 25/12]_j (18 j² + 25 j + 6)`. -/
theorem example_68 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer 1 j * pochhammer (7 / 6) j * pochhammer (7 / 6) j /
            (pochhammer (5 / 6) j * pochhammer (19 / 12) j * pochhammer (25 / 12) j)) *
          (18 * (j : ℝ) ^ 2 + 25 * j + 6))
      (91 * Real.pi / 18) := by
  have hu₁₂ : ∀ m : ℕ, -(1 / 6 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  refine thm4_gen_one_right
    (a := -1 / 2) (b := -1 / 2) (c := -1 / 2) (d := 5 / 6) (e := 1 / 3) (f := 1 / 3) (n := 1 / 6)
    (K := 91 / 5) (by norm_num)
    (by rwa [show (-1 / 2 + 1 / 3 : ℝ) = -(1 / 6) by norm_num])
    (by rwa [show (-1 / 2 + 1 / 3 : ℝ) = -(1 / 6) by norm_num])
    (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_eleven_sixths, Real.Gamma_two, gamma_seven_sixths, Real.Gamma_one]
    have hprod := Gamma_one_sixth_mul_Gamma_five_sixths
    rw [show 5 / 6 * Real.Gamma (5 / 6) * 1 * (1 / 6 * Real.Gamma (1 / 6)) =
        5 / 36 * (Real.Gamma (1 / 6) * Real.Gamma (5 / 6)) by ring, hprod]
    ring
  · norm_num only
    rw [thm4KernelPoly_def, pochhammer_two_eq j,
      poch_shift_one (x := 11 / 6) (y := 5 / 6) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 19 / 12) (y := 7 / 12) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 25 / 12) (y := 13 / 12) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (5 / 6) (by norm_num)
    have h2 := poch_pos_ne j (7 / 12) (by norm_num)
    have h3 := poch_pos_ne j (13 / 12) (by norm_num)
    have h4 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, h3, h4, quarter_pow_ne j]
    ring

/-- Example 69 (`IterativeV227.tex`, line 2128):
`64 √2 / π = ∑_{j=0}^∞ (1/4)^j [3/4, 3/4, 5/4, 5/4; 1, 1, 3/2, 2]_j (48 j² + 64 j + 15)`. -/
theorem example_69 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (3 / 4) j * pochhammer (3 / 4) j *
              pochhammer (5 / 4) j * pochhammer (5 / 4) j /
            (pochhammer 1 j * pochhammer 1 j * pochhammer (3 / 2) j * pochhammer 2 j)) *
          (48 * (j : ℝ) ^ 2 + 64 * j + 15))
      (64 * Real.sqrt 2 / Real.pi) := by
  refine thm4_gen_one_left
    (a := -1 / 2) (b := -1 / 2) (c := 1 / 4) (d := 3 / 4) (e := 0) (f := 1 / 4) (n := 1 / 4)
    (K := 32) (by norm_num)
    (by rw [show (-1 / 2 + 1 / 4 : ℝ) = -(1 / 4) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [Real.Gamma_two, Real.Gamma_one, gamma_five_fourths]
    have hprod := Gamma_one_fourth_mul_Gamma_three_fourths
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [show 1 / 4 * Real.Gamma (1 / 4) * Real.Gamma (3 / 4) =
        1 / 4 * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) by ring, hprod]
    field_simp [Real.pi_ne_zero, h2]
    nlinarith [hsq2]
  · norm_num only
    rw [thm4KernelPoly_def, pochhammer_three_halves_eq j, pochhammer_two_eq j]
    have h1 := poch_pos_ne j (1 / 2) (by norm_num)
    have h2 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, quarter_pow_ne j]
    ring

/-- Example 70 (`IterativeV227.tex`, line 2142; `\eqref{pquarterRT1}`, line 364):
`105 π / (32 √3) = ∑_{j=0}^∞ (1/4)^j [5/3, 2, 7/3; 11/6, 13/6, 5/2]_j (3 j + 4)`. -/
theorem example_70 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (5 / 3) j * pochhammer 2 j * pochhammer (7 / 3) j /
            (pochhammer (11 / 6) j * pochhammer (13 / 6) j * pochhammer (5 / 2) j)) *
          (3 * (j : ℝ) + 4))
      (105 * Real.pi / (32 * Real.sqrt 3)) := by
  have hu₂ : ∀ m : ℕ, -(1 / 6 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  have hbase : gammaKernelSum (-1 / 2 + 2 / 3 : ℝ) (-1 / 2 + 1 / 3)
      (2 * (5 / 6) - -1 / 2) (5 / 6 + 1) = -27 * Real.sqrt 3 * Real.pi / 4 := by
    norm_num only
    exact gammaKernelSum_ex70
  refine thm4_hasSum_of_term_eq
    (a := -1 / 2) (b := -1 / 2) (c := -1 / 2) (d := 1) (e := 1 / 3) (f := 2 / 3) (n := 5 / 6)
    (K := 216 / 143) (by norm_num)
    (pos_add_nat_ne_zero (by norm_num))
    (by rwa [show (-1 / 2 + 1 / 3 : ℝ) = -(1 / 6) by norm_num])
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num)) hbase ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_nineteen_sixths, gamma_seventeen_sixths]
    have h56 : Real.Gamma (5 / 6) = -(1 / 6 : ℝ) * Real.Gamma (-(1 / 6)) := by
      rw [show (5 / 6 : ℝ) = -(1 / 6) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hg1 : Real.Gamma (1 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hg2 : Real.Gamma (-(1 / 6)) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hu₂)
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [h56]
    field_simp [hg1, hg2, h3]
    nlinarith [hsq3]
  · norm_num only
    rw [thm4KernelPoly_def,
      poch_shift_one (x := 5 / 2) (y := 3 / 2) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 17 / 6) (y := 11 / 6) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 19 / 6) (y := 13 / 6) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (3 / 2) (by norm_num)
    have h2 := poch_pos_ne j (11 / 6) (by norm_num)
    have h3 := poch_pos_ne j (13 / 6) (by norm_num)
    have h4 := poch_pos_ne j 2 (by norm_num)
    field_simp [h1, h2, h3, h4, quarter_pow_ne j]
    ring

/-- Example 71 (`IterativeV227.tex`, line 2148; `\eqref{pquarterRT2}`, line 371):
`7 √2 / 8 = ∑_{j=0}^∞ (1/4)^j [1/2, 5/4, 3/2; 1, 11/8, 15/8]_j (j + 1)`. -/
theorem example_71 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (1 / 2) j * pochhammer (5 / 4) j * pochhammer (3 / 2) j /
            (pochhammer 1 j * pochhammer (11 / 8) j * pochhammer (15 / 8) j)) *
          ((j : ℝ) + 1))
      (7 * Real.sqrt 2 / 8) := by
  refine thm4_gen_one_left
    (a := -1 / 2) (b := -1 / 2) (c := 1 / 4) (d := 1) (e := 1 / 2) (f := 1 / 4) (n := 1 / 4)
    (K := 7 / 5) (by norm_num)
    (by rw [show (-1 / 2 + 1 / 4 : ℝ) = -(1 / 4) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [Real.Gamma_two, gamma_nine_fourths, gamma_three_halves_mul_half]
    have hprod := Gamma_one_fourth_mul_Gamma_three_fourths
    rw [show 1 * (5 / 16 * Real.Gamma (1 / 4)) * Real.Gamma (3 / 4) =
        5 / 16 * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) by ring, hprod]
    field_simp [Real.pi_ne_zero]
    ring
  · norm_num only
    rw [thm4KernelPoly_def, pochhammer_two_eq j,
      poch_shift_one (x := 11 / 8) (y := 3 / 8) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 15 / 8) (y := 7 / 8) (by norm_num) (by norm_num) j,
      poch_shift_two (x := 9 / 4) (y := 1 / 4) (by norm_num) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (1 / 4) (by norm_num)
    have h2 := poch_pos_ne j (3 / 8) (by norm_num)
    have h3 := poch_pos_ne j (7 / 8) (by norm_num)
    have h4 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, h3, h4, quarter_pow_ne j]
    ring

/-- Example 72 (`IterativeV227.tex`, line 2154; `\eqref{202505121101PM1A}`, line 377):
`4301 √3 / 256 = ∑_{j=0}^∞ (1/4)^j [3/2, 7/3, 8/3; 1, 29/12, 35/12]_j (9 j + 16)`. -/
theorem example_72 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (3 / 2) j * pochhammer (7 / 3) j * pochhammer (8 / 3) j /
            (pochhammer 1 j * pochhammer (29 / 12) j * pochhammer (35 / 12) j)) *
          (9 * (j : ℝ) + 16))
      (4301 * Real.sqrt 3 / 256) := by
  refine thm4_gen_one_right
    (a := -1 / 2) (b := -1 / 2) (c := -1 / 2) (d := 1 / 6) (e := 0) (f := 1 / 3) (n := 5 / 6)
    (K := 1173 / 91) (by norm_num)
    (by rw [show (-1 / 2 + 1 / 3 : ℝ) = -(1 / 6) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (by rw [show (-1 / 2 + 0 : ℝ) = -(1 / 2) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_nineteen_sixths, Real.Gamma_two, gamma_seventeen_sixths,
      gamma_seven_thirds, gamma_eight_thirds, ← gamma_sixths_div_thirds]
    have hg1 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hg2 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp [hg1, hg2]; ring
  · norm_num only
    rw [thm4KernelPoly_def, pochhammer_two_eq j,
      poch_shift_one (x := 29 / 12) (y := 17 / 12) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 35 / 12) (y := 23 / 12) (by norm_num) (by norm_num) j,
      poch_shift_two (x := 19 / 6) (y := 7 / 6) (by norm_num) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (7 / 6) (by norm_num)
    have h2 := poch_pos_ne j (17 / 12) (by norm_num)
    have h3 := poch_pos_ne j (23 / 12) (by norm_num)
    have h4 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, h3, h4, quarter_pow_ne j]
    ring

/-- Example 73 (`IterativeV227.tex`, line 2160; `\eqref{202505121118PM1A}`, line 384):
`935 √3 / 128 = ∑_{j=0}^∞ (1/4)^j [1/2, 5/3, 7/3; 1, 23/12, 29/12]_j (9 j + 10)`. -/
theorem example_73 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (1 / 2) j * pochhammer (5 / 3) j * pochhammer (7 / 3) j /
            (pochhammer 1 j * pochhammer (23 / 12) j * pochhammer (29 / 12) j)) *
          (9 * (j : ℝ) + 10))
      (935 * Real.sqrt 3 / 128) := by
  refine thm4_gen_one_right
    (a := -1 / 2) (b := -1 / 2) (c := -1 / 2) (d := 1 / 6) (e := 1 / 3) (f := 1) (n := 5 / 6)
    (K := 561 / 91) (by norm_num)
    (pos_add_nat_ne_zero (by norm_num))
    (by rw [show (-1 / 2 + 1 / 3 : ℝ) = -(1 / 6) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_nineteen_sixths, Real.Gamma_two, gamma_eleven_sixths,
      gamma_five_thirds, gamma_seven_thirds]
    have hg1 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hg2 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    rw [← gamma_sixths_div_thirds]
    field_simp [hg1, hg2]
    ring
  · norm_num only
    rw [thm4KernelPoly_def, pochhammer_two_eq j,
      poch_shift_one (x := 23 / 12) (y := 11 / 12) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 29 / 12) (y := 17 / 12) (by norm_num) (by norm_num) j,
      poch_shift_two (x := 19 / 6) (y := 7 / 6) (by norm_num) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (7 / 6) (by norm_num)
    have h2 := poch_pos_ne j (11 / 12) (by norm_num)
    have h3 := poch_pos_ne j (17 / 12) (by norm_num)
    have h4 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, h3, h4, quarter_pow_ne j]
    ring

/-- Example 74 (`IterativeV227.tex`, line 2166; `\eqref{nRTsqrt39p16}`, line 390):
`4301 √3 / 256 = ∑_{j=0}^∞ (1/4)^j [3/2, 7/3, 8/3; 1, 29/12, 35/12]_j (9 j + 16)`. -/
theorem example_74 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (3 / 2) j * pochhammer (7 / 3) j * pochhammer (8 / 3) j /
            (pochhammer 1 j * pochhammer (29 / 12) j * pochhammer (35 / 12) j)) *
          (9 * (j : ℝ) + 16))
      (4301 * Real.sqrt 3 / 256) :=
  example_72

/-- Example 75 (`IterativeV227.tex`, line 2172; `\eqref{202505121131PM1A}`, line 397):
`1729 √3 / 128 = ∑_{j=0}^∞ (1/4)^j [3/2, 5/3, 7/3; 1, 25/12, 31/12]_j (9 j + 14)`. -/
theorem example_75 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (3 / 2) j * pochhammer (5 / 3) j * pochhammer (7 / 3) j /
            (pochhammer 1 j * pochhammer (25 / 12) j * pochhammer (31 / 12) j)) *
          (9 * (j : ℝ) + 14))
      (1729 * Real.sqrt 3 / 128) := by
  refine thm4_gen_one_right
    (a := -1 / 2) (b := -1 / 2) (c := -1 / 2) (d := 1 / 3) (e := 0) (f := 2 / 3) (n := 2 / 3)
    (K := 741 / 55) (by norm_num)
    (pos_add_nat_ne_zero (by norm_num))
    (by rw [show (-1 / 2 + 0 : ℝ) = -(1 / 2) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_seventeen_sixths, Real.Gamma_two, gamma_thirteen_sixths,
      gamma_five_thirds, gamma_seven_thirds, ← gamma_sixths_div_thirds]
    have hg1 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hg2 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp [hg1, hg2]
    ring
  · norm_num only
    rw [thm4KernelPoly_def, pochhammer_two_eq j,
      poch_shift_one (x := 25 / 12) (y := 13 / 12) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 31 / 12) (y := 19 / 12) (by norm_num) (by norm_num) j,
      poch_shift_two (x := 17 / 6) (y := 5 / 6) (by norm_num) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (5 / 6) (by norm_num)
    have h2 := poch_pos_ne j (13 / 12) (by norm_num)
    have h3 := poch_pos_ne j (19 / 12) (by norm_num)
    have h4 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, h3, h4, quarter_pow_ne j]
    ring

/-- Example 76 (`IterativeV227.tex`, line 2178; `\eqref{20250513745PM1AAM1A}`, line 404):
`27 2^(1/3) / 4 = ∑_{j=0}^∞ (1/4)^j [2/3, 5/6, 7/6; 1, 5/4, 7/4]_j (9 j + 7)`. -/
theorem example_76 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (2 / 3) j * pochhammer (5 / 6) j * pochhammer (7 / 6) j /
            (pochhammer 1 j * pochhammer (5 / 4) j * pochhammer (7 / 4) j)) *
          (9 * (j : ℝ) + 7))
      (27 * (2 : ℝ) ^ (1 / 3 : ℝ) / 4) := by
  refine thm4_pos_one_left
    (a := -1 / 3) (b := -1 / 3) (c := -1 / 3) (d := 1) (e := 1 / 2) (f := 1) (n := 1 / 3)
    (K := 81 / 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [Real.Gamma_two, gamma_seven_thirds, gamma_seven_sixths]
    calc 27 * (2 : ℝ) ^ (1 / 3 : ℝ) / 4
        = 81 / 16 * (8 / 3 *
            (Real.Gamma (1 / 3) * Real.Gamma (1 / 2) /
              (Real.Gamma (2 / 3) * Real.Gamma (1 / 6)))) := by
          rw [gamma_one_third_mul_half_div_two_thirds_one_sixth]; ring
      _ = _ := by ring
  · norm_num only
    rw [thm4KernelPoly_def, pochhammer_two_eq j,
      poch_shift_one (x := 5 / 4) (y := 1 / 4) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 7 / 4) (y := 3 / 4) (by norm_num) (by norm_num) j,
      poch_shift_two (x := 7 / 3) (y := 1 / 3) (by norm_num) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (1 / 3) (by norm_num)
    have h2 := poch_pos_ne j (1 / 4) (by norm_num)
    have h3 := poch_pos_ne j (3 / 4) (by norm_num)
    have h4 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, h3, h4, quarter_pow_ne j]
    ring

/-- Example 77 (`IterativeV227.tex`, line 2184; `\eqref{20250513856}`, line 443):
`91 4^(1/3) / 108 = ∑_{j=0}^∞ (1/4)^j [5/6, 4/3, 3/2; 1, 19/12, 25/12]_j (j + 1)`. -/
theorem example_77 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (5 / 6) j * pochhammer (4 / 3) j * pochhammer (3 / 2) j /
            (pochhammer 1 j * pochhammer (19 / 12) j * pochhammer (25 / 12) j)) *
          ((j : ℝ) + 1))
      (91 * (4 : ℝ) ^ (1 / 3 : ℝ) / 108) := by
  refine thm4_pos_one_right
    (a := -1 / 3) (b := -1 / 3) (c := 1 / 3) (d := 1 / 3) (e := 0) (f := 1 / 2) (n := 2 / 3)
    (K := 91 / 120) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_eight_thirds, Real.Gamma_two, gamma_seven_sixths,
      gamma_three_halves, gamma_four_thirds]
    have hcombo := gamma_two_thirds_mul_one_sixth_div_one_third
    have hG13 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    calc 91 * (4 : ℝ) ^ (1 / 3 : ℝ) / 108
        = 91 / 120 * (10 / 9 * ((4 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt Real.pi) /
            Real.sqrt Real.pi) := by
          field_simp [hspi]; ring
      _ = 91 / 120 * (10 / 9 * (Real.Gamma (2 / 3) * Real.Gamma (1 / 6) / Real.Gamma (1 / 3)) /
            Real.sqrt Real.pi) := by
          rw [hcombo]
      _ = _ := by field_simp [hG13, hspi]; ring
  · norm_num only
    rw [thm4KernelPoly_def, pochhammer_two_eq j,
      poch_shift_one (x := 19 / 12) (y := 7 / 12) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 25 / 12) (y := 13 / 12) (by norm_num) (by norm_num) j,
      poch_shift_two (x := 8 / 3) (y := 2 / 3) (by norm_num) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (2 / 3) (by norm_num)
    have h2 := poch_pos_ne j (7 / 12) (by norm_num)
    have h3 := poch_pos_ne j (13 / 12) (by norm_num)
    have h4 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, h3, h4, quarter_pow_ne j]
    ring

/-- Example 78 (`IterativeV227.tex`, line 2190; `\eqref{20250513323AM1A}`, line 455):
`493 2^(1/6) / 432 = ∑_{j=0}^∞ (1/4)^j [7/12, 3/2, 11/6; 1, 41/24, 53/24]_j (j + 1)`. -/
theorem example_78 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (7 / 12) j * pochhammer (3 / 2) j * pochhammer (11 / 6) j /
            (pochhammer 1 j * pochhammer (41 / 24) j * pochhammer (53 / 24) j)) *
          ((j : ℝ) + 1))
      (493 * (2 : ℝ) ^ (1 / 6 : ℝ) / 432) := by
  refine thm4_pos_one_right
    (a := -1 / 12) (b := -1 / 12) (c := -1 / 12) (d := 1 / 12) (e := 1 / 6) (f := 1 / 2)
    (n := 11 / 12) (K := 493 / 759) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_thirtyfive_twelfths, Real.Gamma_two, gamma_seventeen_twelfths,
      gamma_three_halves, gamma_eleven_sixths]
    have hprod := Gamma_five_twelfths_mul_Gamma_eleven_twelfths
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hG56 : Real.Gamma (5 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    rw [show 253 / 144 * Real.Gamma (11 / 12) * 1 * (5 / 12 * Real.Gamma (5 / 12)) =
        1265 / 1728 * (Real.Gamma (5 / 12) * Real.Gamma (11 / 12)) by ring, hprod]
    field_simp [hspi, hG56]
    ring
  · norm_num only
    rw [thm4KernelPoly_def, pochhammer_two_eq j,
      poch_shift_one (x := 41 / 24) (y := 17 / 24) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 53 / 24) (y := 29 / 24) (by norm_num) (by norm_num) j,
      poch_shift_two (x := 35 / 12) (y := 11 / 12) (by norm_num) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (11 / 12) (by norm_num)
    have h2 := poch_pos_ne j (17 / 24) (by norm_num)
    have h3 := poch_pos_ne j (29 / 24) (by norm_num)
    have h4 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, h3, h4, quarter_pow_ne j]
    ring

/-- Example 79 (`IterativeV227.tex`, line 2196; `\eqref{FabryGuillera}`, line 615):
`π² / 4 = ∑_{j=0}^∞ (1/4)^j [1, 1, 1; 3/2, 3/2, 3/2]_j (3 j + 2)`. -/
theorem example_79 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer 1 j * pochhammer 1 j * pochhammer 1 j /
            (pochhammer (3 / 2) j * pochhammer (3 / 2) j * pochhammer (3 / 2) j)) *
          (3 * (j : ℝ) + 2))
      (Real.pi ^ 2 / 4) := by
  have hbase : gammaKernelSum (-1 / 2 + 1 : ℝ) (-1 / 2 + 1)
      (2 * (1 / 2) - -1 / 2) (1 / 2 + 1) = Real.pi ^ 2 / 2 := by
    norm_num only
    exact gammaKernelSum_ex79
  refine thm4_hasSum_of_term_eq
    (a := -1 / 2) (b := -1 / 2) (c := -1 / 2) (d := 1) (e := 1) (f := 1) (n := 1 / 2)
    (K := 8 / 9) (by norm_num) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) hbase ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_five_halves, Real.Gamma_one_half_eq]
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    field_simp [hspi]
    ring
  · norm_num only
    rw [thm4KernelPoly_def, pochhammer_three_halves_eq j, pochhammer_five_halves_eq j]
    have h1 := poch_pos_ne j (1 / 2) (by norm_num)
    have h2 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, quarter_pow_ne j]
    ring

/-- Example 80 (`IterativeV227.tex`, line 2203; `\eqref{GuilleraGosper}`, line 634):
`9 π² / 16 = ∑_{j=0}^∞ (1/4)^j [1, 2, 3; 3/2, 5/2, 5/2]_j (3 j + 4)`. -/
theorem example_80 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer 1 j * pochhammer 2 j * pochhammer 3 j /
            (pochhammer (3 / 2) j * pochhammer (5 / 2) j * pochhammer (5 / 2) j)) *
          (3 * (j : ℝ) + 4))
      (9 * Real.pi ^ 2 / 16) := by
  have hbase : gammaKernelSum (-1 / 2 + 1 : ℝ) (-1 / 2 + 0)
      (2 * 1 - -1 / 2) (1 + 1 / 2) = -(Real.pi ^ 2 / 2) := by
    norm_num only
    exact gammaKernelSum_ex80
  refine thm4_hasSum_of_term_eq
    (a := -1 / 2) (b := -1 / 2) (c := -1 / 2) (d := 1 / 2) (e := 0) (f := 1) (n := 1)
    (K := 8 / 5) (by norm_num) (pos_add_nat_ne_zero (by norm_num))
    (by rw [show (-1 / 2 + 0 : ℝ) = -(1 / 2) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num)) hbase ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_seven_halves, gamma_five_halves, Real.Gamma_one_half_eq, gamma_neg_one_half]
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    field_simp [hspi]
    ring
  · norm_num only
    rw [thm4KernelPoly_def,
      poch_shift_one (x := 7 / 2) (y := 5 / 2) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (5 / 2) (by norm_num)
    have h2 := poch_pos_ne j 2 (by norm_num)
    field_simp [h1, h2, quarter_pow_ne j]
    ring

/-- Example 81 (`IterativeV227.tex`, line 2209; `\eqref{7202757075414347465837PM2A}`, line 658):
`64 / (3 π) = ∑_{j=0}^∞ (1/4)^j [1/2, 3/2, 5/2; 1, 2, 2]_j (6 j + 5)`. -/
theorem example_81 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (1 / 2) j * pochhammer (3 / 2) j * pochhammer (5 / 2) j /
            (pochhammer 1 j * pochhammer 2 j * pochhammer 2 j)) *
          (6 * (j : ℝ) + 5))
      (64 / (3 * Real.pi)) := by
  refine thm4_gen_one_right
    (a := -1 / 2) (b := -1 / 2) (c := 1 / 4) (d := 1 / 4) (e := 1 / 4) (f := 0) (n := 3 / 4)
    (K := 4) (by norm_num)
    (by rw [show (-1 / 2 + 0 : ℝ) = -(1 / 2) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, Real.Gamma_two, gamma_five_halves, gamma_three_halves]
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    field_simp [Real.pi_ne_zero, hspi]
    nlinarith [hsq]
  · norm_num only
    rw [thm4KernelPoly_def, poch_shift_one (x := 3) (y := 2) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (3 / 2) (by norm_num)
    have h2 := poch_pos_ne j 2 (by norm_num)
    field_simp [h1, h2, quarter_pow_ne j]
    ring

/-- Example 82 (`IterativeV227.tex`, line 2215; `\eqref{quasinewRT2p1}`, line 667):
`32 / (3 π) = ∑_{j=0}^∞ (1/4)^j [3/2, 3/2, 3/2; 1, 1, 2]_j (2 j + 1)`. -/
theorem example_82 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (3 / 2) j * pochhammer (3 / 2) j * pochhammer (3 / 2) j /
            (pochhammer 1 j * pochhammer 1 j * pochhammer 2 j)) *
          (2 * (j : ℝ) + 1))
      (32 / (3 * Real.pi)) := by
  have hm12 : ∀ m : ℕ, -(1 / 2 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  refine thm4_gen_one_left
    (a := -1 / 2) (b := -1 / 2) (c := -1 / 2) (d := 3 / 4) (e := 0) (f := 0) (n := 1 / 4)
    (K := 8 / 3) (by norm_num)
    (by rwa [show (-1 / 2 + 0 : ℝ) = -(1 / 2) by norm_num])
    (by rwa [show (-1 / 2 + 0 : ℝ) = -(1 / 2) by norm_num])
    (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [Real.Gamma_two, gamma_three_halves]
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    field_simp [Real.pi_ne_zero, hspi]
    nlinarith [hsq]
  · norm_num only
    rw [thm4KernelPoly_def, pochhammer_two_eq j]
    have h1 := poch_pos_ne j (3 / 2) (by norm_num)
    have h2 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, quarter_pow_ne j]
    ring

/-- Example 83 (`IterativeV227.tex`, line 2221; `\eqref{20727570757173310AM1A}`, line 874):
`91 π / 18 = ∑_{j=0}^∞ (1/4)^j [1, 7/6, 7/6; 5/6, 19/12, 25/12]_j (18 j² + 25 j + 6)`. -/
theorem example_83 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer 1 j * pochhammer (7 / 6) j * pochhammer (7 / 6) j /
            (pochhammer (5 / 6) j * pochhammer (19 / 12) j * pochhammer (25 / 12) j)) *
          (18 * (j : ℝ) ^ 2 + 25 * j + 6))
      (91 * Real.pi / 18) :=
  example_68

end Papers.arxiv_2505_14392
