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
import Papers.arxiv_2505_14392.HypergeometricSums
import Papers.arxiv_2505_14392.MainTheorems
import Papers.arxiv_2505_14392.PochhammerBridge

/-!
# Accelerated Hypergeometric Series from Theorem 4 (Examples 51–67)

This module proves in Lean with standard axioms the first seventeen explicit rate-`+1/4`
hypergeometric series evaluations derived from `thm4_hasSum_of_term_eq` in John M. Campbell,
*An iterative approach toward hypergeometric accelerations* (`arXiv:2505.14392v1`).

## Main declarations

* `Papers.arxiv_2505_14392.example_51`–`Papers.arxiv_2505_14392.example_67`: exact `HasSum`
  evaluations for the first seventeen parameter specializations of Theorem 4 (`thm4Input`),
  including `example_51` and `example_53` via the shifted Gauss kernel `tsum_gammaKernel_zero_right`
  and `example_66` via Watson's `${}_3F_2(1)` evaluation `hasSum_watson_one_half`.

## Source correspondence

* Section 4.2, Examples 51–67 (`IterativeV227.tex`, lines 1876–2112): `example_51`–`example_67`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_14392

/-! ### Internal nonvanishing, Gamma-evaluation, and Pochhammer-shift helpers -/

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

private lemma poch_ne_zero_of_add {x : ℝ} (hx : ∀ m : ℕ, x + m ≠ 0) (j : ℕ) :
    pochhammer x j ≠ 0 :=
  pochhammer_ne_zero fun k _ ↦ hx k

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

private lemma gammaKernelSum_zero_right {u₁ u₂ l₁ : ℝ}
    (hu₁ : ∀ m : ℕ, u₁ + 1 + m ≠ 0) (hu₂ : ∀ m : ℕ, u₂ + 1 + m ≠ 0)
    (hl₁ : ∀ m : ℕ, (l₁ + 1) + m ≠ 0) (hconv : 1 < l₁ - u₁ - u₂) :
    gammaKernelSum u₁ u₂ l₁ 0 =
      Real.Gamma (u₁ + 1) * Real.Gamma (u₂ + 1) * Real.Gamma (l₁ - u₁ - u₂ - 1) /
        (Real.Gamma (l₁ - u₁) * Real.Gamma (l₁ - u₂)) := by
  simpa [gammaKernelSum_def, gammaKernelTerm_def] using
    tsum_gammaKernel_zero_right (ne_neg_nat_of_add hu₁) (ne_neg_nat_of_add hu₂) hl₁ hconv

private lemma cancel_gamma_u_prod {K gL1 gL2 u₁ u₂ gS gD1 gD2 : ℝ}
    (hu₁ : Real.Gamma u₁ ≠ 0) (hu₂ : Real.Gamma u₂ ≠ 0) :
    K * (gL1 * gL2 / (Real.Gamma u₁ * Real.Gamma u₂) *
        (Real.Gamma u₁ * Real.Gamma u₂ * gS / (gD1 * gD2))) =
      K * (gL1 * gL2 * gS / (gD1 * gD2)) := by
  field_simp [hu₁, hu₂]

private lemma cancel_gamma_u_add_one {K gL1 gL2 u₁ u₂ gS gD1 gD2 : ℝ}
    (hu₁₀ : u₁ ≠ 0) (hu₂₀ : u₂ ≠ 0)
    (hg₁ : Real.Gamma u₁ ≠ 0) (hg₂ : Real.Gamma u₂ ≠ 0) :
    K * (gL1 * gL2 / (Real.Gamma u₁ * Real.Gamma u₂) *
        (Real.Gamma (u₁ + 1) * Real.Gamma (u₂ + 1) * gS / (gD1 * gD2))) =
      K * (u₁ * u₂ * gL1 * gL2 * gS / (gD1 * gD2)) := by
  rw [Real.Gamma_add_one hu₁₀, Real.Gamma_add_one hu₂₀]
  field_simp [hg₁, hg₂]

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

private lemma thm4_zero_right {a b c d e f n K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 3 * n - a + d - b - c - e - f)
    (hu₁ : ∀ m : ℕ, b + f + m ≠ 0) (hu₂ : ∀ m : ℕ, c + e + m ≠ 0)
    (hu₁p : 0 < b + f + 1) (hu₂p : 0 < c + e + 1)
    (hl₁ : 0 < 2 * n - a) (hl₂eq : n + d = 0)
    (hconv : 1 < 2 * n - a - (b + f) - (c + e))
    (hval : targetVal =
      K * ((b + f) * (c + e) * Real.Gamma (2 * n - a + 1) * Real.Gamma (n + d + 1) *
          Real.Gamma (2 * n - a - (b + f) - (c + e) - 1) /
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
      Real.Gamma (b + f + 1) * Real.Gamma (c + e + 1) *
          Real.Gamma (2 * n - a - (b + f) - (c + e) - 1) /
        (Real.Gamma (2 * n - a - (b + f)) * Real.Gamma (2 * n - a - (c + e))) := by
    rw [hl₂eq]
    exact gammaKernelSum_zero_right (pos_add_nat_ne_zero hu₁p) (pos_add_nat_ne_zero hu₂p)
      (pos_add_nat_ne_zero (add_pos hl₁ zero_lt_one)) hconv
  refine thm4_hasSum_of_term_eq hs hu₁ hu₂
    (pos_add_nat_ne_zero (add_pos hl₁ zero_lt_one)) (pos_add_nat_ne_zero (by linarith)) hbase ?_
    hterm
  have hu₁₀ : b + f ≠ 0 := by simpa using hu₁ 0
  have hu₂₀ : c + e ≠ 0 := by simpa using hu₂ 0
  have hg₁ : Real.Gamma (b + f) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hu₁)
  have hg₂ : Real.Gamma (c + e) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hu₂)
  rw [hval, cancel_gamma_u_add_one hu₁₀ hu₂₀ hg₁ hg₂]

private lemma gammaKernelSum_watson_eq {r q W : ℝ} (hr : 0 < r) (hq : 0 < q)
    (hs : HasSum (fun k : ℕ ↦ (ascPochhammer ℝ k).eval r /
      (((k : ℝ) + 1) * (ascPochhammer ℝ k).eval q)) W) :
    gammaKernelSum r 1 2 q = (Real.Gamma r / Real.Gamma q) * W := by
  rw [gammaKernelSum_def, ← (hs.mul_left (Real.Gamma r / Real.Gamma q)).tsum_eq]
  congr 1
  ext k
  rw [gammaKernelTerm_def,
    Gamma_add_nat_eq_mul_pochhammer (pos_add_nat_ne_zero hr) k,
    Gamma_add_nat_eq_mul_pochhammer (pos_add_nat_ne_zero hq) k,
    add_comm (1 : ℝ) (k : ℝ), Real.Gamma_nat_eq_factorial k,
    show (2 : ℝ) + (k : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial (k + 1), Nat.factorial_succ, Nat.cast_mul]
  simp_rw [← pochhammer_def]
  have hGq : Real.Gamma q ≠ 0 := (Real.Gamma_pos_of_pos hq).ne'
  have hp : pochhammer q k ≠ 0 := poch_pos_ne k q hq
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hGq, hp, hk, hk1]
  push_cast; ring

private lemma gamma_three : Real.Gamma 3 = 2 := by
  rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]
  norm_num

private lemma gamma_three_halves : Real.Gamma (3 / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]

private lemma gamma_five_halves : Real.Gamma (5 / 2) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_three_halves]
  ring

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

private lemma gamma_seven_fourths : Real.Gamma (7 / 4) = (3 / 4 : ℝ) * Real.Gamma (3 / 4) := by
  rw [show (7 / 4 : ℝ) = 3 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

private lemma gamma_nine_fourths : Real.Gamma (9 / 4) = (5 / 16 : ℝ) * Real.Gamma (1 / 4) := by
  rw [show (9 / 4 : ℝ) = 5 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_five_fourths]
  ring

private lemma gamma_seven_sixths : Real.Gamma (7 / 6) = (1 / 6 : ℝ) * Real.Gamma (1 / 6) := by
  rw [show (7 / 6 : ℝ) = 1 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

private lemma gamma_eleven_sixths : Real.Gamma (11 / 6) = (5 / 6 : ℝ) * Real.Gamma (5 / 6) := by
  rw [show (11 / 6 : ℝ) = 5 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

private lemma gamma_seventeen_sixths :
    Real.Gamma (17 / 6) = (55 / 36 : ℝ) * Real.Gamma (5 / 6) := by
  rw [show (17 / 6 : ℝ) = 11 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_eleven_sixths]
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

private lemma mul_gamma_thirds (c : ℝ) :
    c * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) = 2 * c * Real.pi / Real.sqrt 3 := by
  rw [Gamma_one_third_mul_Gamma_two_thirds]
  ring

private lemma div_gamma_thirds (c : ℝ) :
    c / (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) = c * Real.sqrt 3 / (2 * Real.pi) := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  rw [Gamma_one_third_mul_Gamma_two_thirds]
  field_simp [h3, Real.pi_ne_zero]

private lemma mul_gamma_fourths (c : ℝ) :
    c * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) = c * Real.sqrt 2 * Real.pi := by
  rw [Gamma_one_fourth_mul_Gamma_three_fourths]
  ring

private lemma div_gamma_fourths (c : ℝ) :
    c / (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) = c * Real.sqrt 2 / (2 * Real.pi) := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Gamma_one_fourth_mul_Gamma_three_fourths]
  field_simp [h2, Real.pi_ne_zero]
  rw [hsq2]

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

/-! ### Theorem 4 Examples 51–67 (`thm4Input`, rate `+1/4`) -/

/-- Example 51 (`IterativeV227.tex`, line 1876):
`8 * 2^(1/3) / 27 = ∑_{j=0}^∞ (1/4)^j [2/3, 3/2; 1, 7/6]_j j`. -/
theorem example_51 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (2 / 3) j * pochhammer (3 / 2) j /
            (pochhammer 1 j * pochhammer (7 / 6) j)) *
          (j : ℝ))
      (8 * (2 : ℝ) ^ (1 / 3 : ℝ) / 27) := by
  have hu₁₆ : ∀ m : ℕ, -(1 / 6 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  refine thm4_zero_right
    (a := -1 / 2) (b := -1 / 2) (c := -1 / 2) (d := -1 / 6) (e := -1 / 6) (f := 2 / 3)
    (n := 1 / 6) (K := -8 / 5) (by norm_num) (pos_add_nat_ne_zero (by norm_num))
    (by rw [show (-1 / 2 + -1 / 6 : ℝ) = -(2 / 3) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_eleven_sixths, Real.Gamma_one, gamma_three_halves]
    have hcombo := gamma_five_sixths_mul_one_third_div_two_thirds
    have hG23 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    calc 8 * (2 : ℝ) ^ (1 / 3 : ℝ) / 27
        = -8 / 5 * (-5 / 27 * ((2 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt Real.pi) /
            Real.sqrt Real.pi) := by
          field_simp [hspi]
      _ = -8 / 5 * (-5 / 27 * (Real.Gamma (5 / 6) * Real.Gamma (1 / 3) / Real.Gamma (2 / 3)) /
            Real.sqrt Real.pi) := by
          rw [hcombo]
      _ = _ := by field_simp [hG23, hspi]; ring
  · norm_num only
    have h11_6 : pochhammer (11 / 6) j =
        pochhammer (-(1 / 6)) j * ((-1 + (j : ℝ) * 6) * (6 * j + 5) / -5) := by
      rw [poch_shift_two (x := 11 / 6) (y := -(1 / 6)) (by norm_num) (by norm_num) (by norm_num) j]
      congr 1; ring
    rw [thm4KernelPoly_def, h11_6,
      poch_shift_one (x := 7 / 6) (y := 1 / 6) (by norm_num) (by norm_num) j]
    have h6j : (-1 + 6 * (j : ℝ)) ≠ 0 := fun h ↦ hu₁₆ j (by linarith)
    have h65 : (6 * (j : ℝ) + 5) ≠ 0 := by positivity
    have h1 : pochhammer (-(1 / 6)) j ≠ 0 := poch_ne_zero_of_add hu₁₆ j
    have h2 := poch_pos_ne j (2 / 3) (by norm_num)
    have h3 := poch_pos_ne j (1 / 6) (by norm_num)
    have h4 := poch_pos_ne j 1 (by norm_num)
    field_simp [h6j, h65, h1, h2, h3, h4, quarter_pow_ne j]
    ring

/-- Example 52 (`IterativeV227.tex`, line 1890):
`112 * 2^(1/3) / 81 = ∑_{j=0}^∞ (1/4)^j [5/3, 5/2; 1, 13/6]_j`. -/
theorem example_52 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (5 / 3) j * pochhammer (5 / 2) j /
            (pochhammer 1 j * pochhammer (13 / 6) j)))
      (112 * (2 : ℝ) ^ (1 / 3 : ℝ) / 81) := by
  refine thm4_gen_one_right
    (a := -1 / 2) (b := -1 / 2) (c := -1 / 2) (d := 1 / 3) (e := -1 / 6) (f := 2 / 3)
    (n := 2 / 3) (K := 56 / 55) (by norm_num) (pos_add_nat_ne_zero (by norm_num))
    (by rw [show (-1 / 2 + -1 / 6 : ℝ) = -(2 / 3) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_seventeen_sixths, Real.Gamma_two, gamma_seven_thirds, gamma_five_thirds,
      gamma_five_halves]
    have hcombo := gamma_five_sixths_mul_one_third_div_two_thirds
    have hG23 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    calc 112 * (2 : ℝ) ^ (1 / 3 : ℝ) / 81
        = 56 / 55 * (110 / 81 * ((2 : ℝ) ^ (1 / 3 : ℝ) * Real.sqrt Real.pi) /
            Real.sqrt Real.pi) := by
          field_simp [hspi]; ring
      _ = 56 / 55 * (110 / 81 * (Real.Gamma (5 / 6) * Real.Gamma (1 / 3) / Real.Gamma (2 / 3)) /
            Real.sqrt Real.pi) := by
          rw [hcombo]
      _ = _ := by field_simp [hG23, hspi]; ring
  · norm_num only
    rw [thm4KernelPoly_def,
      poch_shift_two (x := 17 / 6) (y := 5 / 6) (by norm_num) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 13 / 6) (y := 7 / 6) (by norm_num) (by norm_num) j,
      pochhammer_two_eq j]
    have h1 := poch_pos_ne j (5 / 6) (by norm_num)
    have h2 := poch_pos_ne j (7 / 6) (by norm_num)
    have h3 := poch_pos_ne j (5 / 3) (by norm_num)
    have h4 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, h3, h4, quarter_pow_ne j]
    ring

/-- Example 53 (`IterativeV227.tex`, line 1904):
`7 √3 / 8 = ∑_{j=0}^∞ (1/4)^j [1/2, 2/3, 4/3; 1, 13/12, 19/12]_j j (9 j + 5)`. -/
theorem example_53 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (1 / 2) j * pochhammer (2 / 3) j * pochhammer (4 / 3) j /
            (pochhammer 1 j * pochhammer (13 / 12) j * pochhammer (19 / 12) j)) *
          ((j : ℝ) * (9 * j + 5)))
      (7 * Real.sqrt 3 / 8) := by
  have hu₁₆ : ∀ m : ℕ, -(1 / 6 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  refine thm4_zero_right
    (a := -1 / 2) (b := -1 / 2) (c := -1 / 2) (d := -1 / 6) (e := 0) (f := 2 / 3)
    (n := 1 / 6) (K := -21 / 5) (by norm_num) (pos_add_nat_ne_zero (by norm_num))
    (by rw [show (-1 / 2 + 0 : ℝ) = -(1 / 2) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_eleven_sixths, Real.Gamma_one, gamma_four_thirds]
    have hp6 := Gamma_one_sixth_mul_Gamma_five_sixths
    have hp3 := Gamma_one_third_mul_Gamma_two_thirds
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [show -(1 / 12 : ℝ) * (5 / 6 * Real.Gamma (5 / 6)) * 1 * Real.Gamma (1 / 6) =
        -(5 / 72) * (Real.Gamma (1 / 6) * Real.Gamma (5 / 6)) by ring,
      show Real.Gamma (2 / 3) * (1 / 3 * Real.Gamma (1 / 3)) =
        1 / 3 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) by ring, hp6, hp3]
    field_simp [Real.pi_ne_zero, h3]
    nlinarith [hsq3]
  · norm_num only
    have h11_6 : pochhammer (11 / 6) j =
        pochhammer (-(1 / 6)) j * ((-1 + (j : ℝ) * 6) * (6 * j + 5) / -5) := by
      rw [poch_shift_two (x := 11 / 6) (y := -(1 / 6)) (by norm_num) (by norm_num) (by norm_num) j]
      congr 1; ring
    rw [thm4KernelPoly_def, h11_6,
      poch_shift_one (x := 13 / 12) (y := 1 / 12) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 19 / 12) (y := 7 / 12) (by norm_num) (by norm_num) j]
    have h6j : (-1 + (j : ℝ) * 6) ≠ 0 := fun h ↦ hu₁₆ j (by linarith)
    have h65 : (6 * (j : ℝ) + 5) ≠ 0 := by positivity
    have h1 : pochhammer (-(1 / 6)) j ≠ 0 := poch_ne_zero_of_add hu₁₆ j
    have h2 := poch_pos_ne j (1 / 12) (by norm_num)
    have h3 := poch_pos_ne j (7 / 12) (by norm_num)
    have h4 := poch_pos_ne j 1 (by norm_num)
    field_simp [h6j, h65, h1, h2, h3, h4, quarter_pow_ne j]
    ring

/-- Example 54 (`IterativeV227.tex`, line 1918):
`160 π / (9 √3) = ∑_{j=0}^∞ (1/4)^j [1, 5/3, 5/3; 1/3, 11/6, 7/3]_j (9 j² + 14 j + 3)`. -/
theorem example_54 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer 1 j * pochhammer (5 / 3) j * pochhammer (5 / 3) j /
            (pochhammer (1 / 3) j * pochhammer (11 / 6) j * pochhammer (7 / 3) j)) *
          (9 * (j : ℝ) ^ 2 + 14 * j + 3))
      (160 * Real.pi / (9 * Real.sqrt 3)) := by
  refine thm4_gen_one_left
    (a := -1 / 3) (b := -1 / 3) (c := -1 / 3) (d := 0) (e := -1 / 3) (f := -1 / 3) (n := 1 / 3)
    (K := 40) (by norm_num)
    (by rw [show (-1 / 3 + -1 / 3 : ℝ) = -(2 / 3) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (by rw [show (-1 / 3 + -1 / 3 : ℝ) = -(2 / 3) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [Real.Gamma_two, Real.Gamma_one, gamma_four_thirds, gamma_five_thirds]
    rw [show 40 * (1 * (1 / 3 * Real.Gamma (1 / 3)) * (2 / 3 * Real.Gamma (2 / 3)) / (1 * 1)) =
        80 / 9 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) by ring,
      mul_gamma_thirds (80 / 9), ← div_div]
    ring
  · norm_num only
    rw [thm4KernelPoly_def, pochhammer_two_eq j,
      poch_shift_one (x := 11 / 6) (y := 5 / 6) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 4 / 3) (y := 1 / 3) (by norm_num) (by norm_num) j,
      poch_shift_two (x := 7 / 3) (y := 1 / 3) (by norm_num) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (1 / 3) (by norm_num)
    have h2 := poch_pos_ne j (5 / 6) (by norm_num)
    have h3 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, h3, quarter_pow_ne j]
    ring

/-- Example 55 (`IterativeV227.tex`, line 1932):
`56 π / (9 √3) = ∑_{j=0}^∞ (1/4)^j [1, 4/3, 4/3; 2/3, 5/3, 13/6]_j (9 j² + 13 j + 3)`. -/
theorem example_55 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer 1 j * pochhammer (4 / 3) j * pochhammer (4 / 3) j /
            (pochhammer (2 / 3) j * pochhammer (5 / 3) j * pochhammer (13 / 6) j)) *
          (9 * (j : ℝ) ^ 2 + 13 * j + 3))
      (56 * Real.pi / (9 * Real.sqrt 3)) := by
  refine thm4_gen_one_left
    (a := -1 / 3) (b := -1 / 3) (c := -1 / 3) (d := 1 / 3) (e := 0) (f := 0) (n := 1 / 3)
    (K := 14) (by norm_num)
    (by rw [show (-1 / 3 + 0 : ℝ) = -(1 / 3) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (by rw [show (-1 / 3 + 0 : ℝ) = -(1 / 3) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [Real.Gamma_two, Real.Gamma_one, gamma_five_thirds, gamma_four_thirds]
    rw [show 14 * (1 * (2 / 3 * Real.Gamma (2 / 3)) * (1 / 3 * Real.Gamma (1 / 3)) / (1 * 1)) =
        28 / 9 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) by ring,
      mul_gamma_thirds (28 / 9), ← div_div]
    ring
  · norm_num only
    rw [thm4KernelPoly_def, pochhammer_two_eq j,
      poch_shift_one (x := 13 / 6) (y := 7 / 6) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (7 / 6) (by norm_num)
    have h2 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, quarter_pow_ne j]
    ring

/-- Example 56 (`IterativeV227.tex`, line 1946):
`16 π / (9 √3) = ∑_{j=0}^∞ (1/4)^j [1/3, 1/3, 1; 7/6, 5/3, 5/3]_j (9 j² + 10 j + 3)`. -/
theorem example_56 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (1 / 3) j * pochhammer (1 / 3) j * pochhammer 1 j /
            (pochhammer (7 / 6) j * pochhammer (5 / 3) j * pochhammer (5 / 3) j)) *
          (9 * (j : ℝ) ^ 2 + 10 * j + 3))
      (16 * Real.pi / (9 * Real.sqrt 3)) := by
  refine thm4_pos_one_right
    (a := -1 / 3) (b := -1 / 3) (c := -1 / 3) (d := 1 / 3) (e := 1) (f := 1) (n := 2 / 3)
    (K := 4 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_eight_thirds, Real.Gamma_two, Real.Gamma_one]
    rw [show 4 / 5 * (10 / 9 * Real.Gamma (2 / 3) * 1 * Real.Gamma (1 / 3) / (1 * 1)) =
        8 / 9 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) by ring,
      mul_gamma_thirds (8 / 9), ← div_div]
    ring
  · norm_num only
    rw [thm4KernelPoly_def, pochhammer_two_eq j,
      poch_shift_one (x := 7 / 6) (y := 1 / 6) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 5 / 3) (y := 2 / 3) (by norm_num) (by norm_num) j,
      poch_shift_two (x := 8 / 3) (y := 2 / 3) (by norm_num) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (1 / 6) (by norm_num)
    have h2 := poch_pos_ne j (2 / 3) (by norm_num)
    have h3 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, h3, quarter_pow_ne j]
    ring

/-- Example 57 (`IterativeV227.tex`, line 1960):
`112 π / (27 √3) = ∑_{j=0}^∞ (1/4)^j [1/3, 4/3, 2; 5/3, 5/3, 13/6]_j (9 j² + 16 j + 6)`. -/
theorem example_57 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (1 / 3) j * pochhammer (4 / 3) j * pochhammer 2 j /
            (pochhammer (5 / 3) j * pochhammer (5 / 3) j * pochhammer (13 / 6) j)) *
          (9 * (j : ℝ) ^ 2 + 16 * j + 6))
      (112 * Real.pi / (27 * Real.sqrt 3)) := by
  refine thm4_gen_one_right
    (a := -1 / 3) (b := -1 / 3) (c := -1 / 3) (d := 1 / 3) (e := 0) (f := 1) (n := 2 / 3)
    (K := 28 / 5) (by norm_num) (pos_add_nat_ne_zero (by norm_num))
    (by rw [show (-1 / 3 + 0 : ℝ) = -(1 / 3) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_eight_thirds, Real.Gamma_two, gamma_four_thirds, Real.Gamma_one]
    rw [show 28 / 5 * (10 / 9 * Real.Gamma (2 / 3) * 1 * (1 / 3 * Real.Gamma (1 / 3)) / (1 * 1)) =
        56 / 27 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) by ring,
      mul_gamma_thirds (56 / 27), ← div_div]
    ring
  · norm_num only
    rw [thm4KernelPoly_def, pochhammer_two_eq j,
      poch_shift_one (x := 5 / 3) (y := 2 / 3) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 13 / 6) (y := 7 / 6) (by norm_num) (by norm_num) j,
      poch_shift_two (x := 8 / 3) (y := 2 / 3) (by norm_num) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (2 / 3) (by norm_num)
    have h2 := poch_pos_ne j (7 / 6) (by norm_num)
    have h3 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, h3, quarter_pow_ne j]
    ring

/-- Example 58 (`IterativeV227.tex`, line 1974):
`160 π / (27 √3) = ∑_{j=0}^∞ (1/4)^j [2/3, 5/3, 2; 4/3, 11/6, 7/3]_j (9 j² + 17 j + 6)`. -/
theorem example_58 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (2 / 3) j * pochhammer (5 / 3) j * pochhammer 2 j /
            (pochhammer (4 / 3) j * pochhammer (11 / 6) j * pochhammer (7 / 3) j)) *
          (9 * (j : ℝ) ^ 2 + 17 * j + 6))
      (160 * Real.pi / (27 * Real.sqrt 3)) := by
  refine thm4_gen_one_left
    (a := -1 / 3) (b := -1 / 3) (c := -1 / 3) (d := 1) (e := -1 / 3) (f := 2 / 3) (n := 1 / 3)
    (K := 10) (by norm_num) (pos_add_nat_ne_zero (by norm_num))
    (by rw [show (-1 / 3 + -1 / 3 : ℝ) = -(2 / 3) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [Real.Gamma_two, gamma_seven_thirds, gamma_five_thirds, Real.Gamma_one]
    rw [show 10 * (1 * (4 / 9 * Real.Gamma (1 / 3)) * (2 / 3 * Real.Gamma (2 / 3)) / (1 * 1)) =
        80 / 27 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) by ring,
      mul_gamma_thirds (80 / 27), ← div_div]
    ring
  · norm_num only
    rw [thm4KernelPoly_def, pochhammer_two_eq j,
      poch_shift_one (x := 11 / 6) (y := 5 / 6) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (5 / 6) (by norm_num)
    have h2 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, quarter_pow_ne j]
    ring

/-- Example 59 (`IterativeV227.tex`, line 1988):
`20 π / (9 √3) = ∑_{j=0}^∞ (1/4)^j [2/3, 2/3, 1; 4/3, 4/3, 11/6]_j (9 j² + 11 j + 3)`. -/
theorem example_59 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (2 / 3) j * pochhammer (2 / 3) j * pochhammer 1 j /
            (pochhammer (4 / 3) j * pochhammer (4 / 3) j * pochhammer (11 / 6) j)) *
          (9 * (j : ℝ) ^ 2 + 11 * j + 3))
      (20 * Real.pi / (9 * Real.sqrt 3)) := by
  refine thm4_pos_one_left
    (a := -1 / 3) (b := -1 / 3) (c := -1 / 3) (d := 1) (e := 2 / 3) (f := 2 / 3) (n := 1 / 3)
    (K := 5 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [Real.Gamma_two, gamma_seven_thirds, Real.Gamma_one]
    rw [show 5 / 2 * (1 * (4 / 9 * Real.Gamma (1 / 3)) * Real.Gamma (2 / 3) / (1 * 1)) =
        10 / 9 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) by ring,
      mul_gamma_thirds (10 / 9), ← div_div]
    ring
  · norm_num only
    rw [thm4KernelPoly_def, pochhammer_two_eq j,
      poch_shift_one (x := 4 / 3) (y := 1 / 3) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 11 / 6) (y := 5 / 6) (by norm_num) (by norm_num) j,
      poch_shift_two (x := 7 / 3) (y := 1 / 3) (by norm_num) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (1 / 3) (by norm_num)
    have h2 := poch_pos_ne j (5 / 6) (by norm_num)
    have h3 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, h3, quarter_pow_ne j]
    ring

/-- Example 60 (`IterativeV227.tex`, line 2002):
`455 π / 108 = ∑_{j=0}^∞ (1/4)^j [1/6, 7/6, 2; 19/12, 11/6, 25/12]_j (18 j² + 31 j + 12)`. -/
theorem example_60 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (1 / 6) j * pochhammer (7 / 6) j * pochhammer 2 j /
            (pochhammer (19 / 12) j * pochhammer (11 / 6) j * pochhammer (25 / 12) j)) *
          (18 * (j : ℝ) ^ 2 + 31 * j + 12))
      (455 * Real.pi / 108) := by
  refine thm4_gen_one_right
    (a := -1 / 2) (b := -1 / 2) (c := -1 / 6) (d := 1 / 3) (e := 1) (f := 1 / 3) (n := 2 / 3)
    (K := 91 / 11) (by norm_num)
    (by rw [show (-1 / 2 + 1 / 3 : ℝ) = -(1 / 6) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_seventeen_sixths, Real.Gamma_two, gamma_seven_sixths, Real.Gamma_one]
    have hprod := Gamma_one_sixth_mul_Gamma_five_sixths
    rw [show 91 / 11 * ((55 / 36 * Real.Gamma (5 / 6)) * 1 * (1 / 6 * Real.Gamma (1 / 6)) /
        (1 * 1)) = 455 / 216 * (Real.Gamma (1 / 6) * Real.Gamma (5 / 6)) by ring, hprod]
    ring
  · norm_num only
    rw [thm4KernelPoly_def, pochhammer_two_eq j,
      poch_shift_one (x := 19 / 12) (y := 7 / 12) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 25 / 12) (y := 13 / 12) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 17 / 6) (y := 11 / 6) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (7 / 12) (by norm_num)
    have h2 := poch_pos_ne j (13 / 12) (by norm_num)
    have h3 := poch_pos_ne j (11 / 6) (by norm_num)
    have h4 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, h3, h4, quarter_pow_ne j]
    ring

/-- Example 61 (`IterativeV227.tex`, line 2016):
`27 √3 / π = ∑_{j=0}^∞ (1/4)^j [2/3, 2/3, 4/3, 4/3; 1, 1, 3/2, 2]_j (27 j² + 36 j + 8)`. -/
theorem example_61 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (2 / 3) j * pochhammer (2 / 3) j *
              pochhammer (4 / 3) j * pochhammer (4 / 3) j /
            (pochhammer 1 j * pochhammer 1 j * pochhammer (3 / 2) j * pochhammer 2 j)) *
          (27 * (j : ℝ) ^ 2 + 36 * j + 8))
      (27 * Real.sqrt 3 / Real.pi) := by
  refine thm4_gen_one_left
    (a := -1 / 3) (b := -1 / 3) (c := -1 / 3) (d := 2 / 3) (e := 0) (f := 2 / 3) (n := 1 / 3)
    (K := 18) (by norm_num) (pos_add_nat_ne_zero (by norm_num))
    (by rw [show (-1 / 3 + 0 : ℝ) = -(1 / 3) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [Real.Gamma_two, Real.Gamma_one, gamma_four_thirds]
    rw [show 18 * (1 * 1 * 1 / (Real.Gamma (2 / 3) * (1 / 3 * Real.Gamma (1 / 3)))) =
        54 / (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) by ring, div_gamma_thirds]
    ring
  · norm_num only
    rw [thm4KernelPoly_def, pochhammer_three_halves_eq j, pochhammer_two_eq j]
    rcases pochhammer_half_one_two_ne j with ⟨h12, h1, h2⟩
    field_simp [h12, h1, h2, quarter_pow_ne j]
    ring

/-- Example 62 (`IterativeV227.tex`, line 2030):
`27 √3 / (2 π) = ∑_{j=0}^∞ (1/4)^j [1/3, 1/3, 5/3, 5/3; 1, 1, 3/2, 2]_j (27 j² + 36 j + 5)`. -/
theorem example_62 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (1 / 3) j * pochhammer (1 / 3) j *
              pochhammer (5 / 3) j * pochhammer (5 / 3) j /
            (pochhammer 1 j * pochhammer 1 j * pochhammer (3 / 2) j * pochhammer 2 j)) *
          (27 * (j : ℝ) ^ 2 + 36 * j + 5))
      (27 * Real.sqrt 3 / (2 * Real.pi)) := by
  refine thm4_gen_one_left
    (a := -1 / 3) (b := -1 / 3) (c := -1 / 3) (d := 2 / 3) (e := 1) (f := -1 / 3) (n := 1 / 3)
    (K := 18) (by norm_num)
    (by rw [show (-1 / 3 + -1 / 3 : ℝ) = -(2 / 3) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [Real.Gamma_two, Real.Gamma_one, gamma_five_thirds]
    rw [show 18 * (1 * 1 * 1 / (2 / 3 * Real.Gamma (2 / 3) * Real.Gamma (1 / 3))) =
        27 / (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) by ring, div_gamma_thirds]
  · norm_num only
    rw [thm4KernelPoly_def, pochhammer_three_halves_eq j, pochhammer_two_eq j]
    rcases pochhammer_half_one_two_ne j with ⟨h12, h1, h2⟩
    field_simp [h12, h1, h2, quarter_pow_ne j]
    ring

/-- Example 63 (`IterativeV227.tex`, line 2044):
`45 π / (8 √2) = ∑_{j=0}^∞ (1/4)^j [1, 5/4, 5/4; 3/4, 13/8, 17/8]_j (12 j² + 17 j + 4)`. -/
theorem example_63 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer 1 j * pochhammer (5 / 4) j * pochhammer (5 / 4) j /
            (pochhammer (3 / 4) j * pochhammer (13 / 8) j * pochhammer (17 / 8) j)) *
          (12 * (j : ℝ) ^ 2 + 17 * j + 4))
      (45 * Real.pi / (8 * Real.sqrt 2)) := by
  refine thm4_gen_one_left
    (a := -1 / 2) (b := -1 / 2) (c := -1 / 2) (d := 1 / 2) (e := 1 / 4) (f := 1 / 4) (n := 1 / 4)
    (K := 15) (by norm_num)
    (by rw [show (-1 / 2 + 1 / 4 : ℝ) = -(1 / 4) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (by rw [show (-1 / 2 + 1 / 4 : ℝ) = -(1 / 4) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [Real.Gamma_two, Real.Gamma_one, gamma_seven_fourths, gamma_five_fourths]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [show 15 * (1 * (3 / 4 * Real.Gamma (3 / 4)) * (1 / 4 * Real.Gamma (1 / 4)) / (1 * 1)) =
        45 / 16 * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) by ring, mul_gamma_fourths]
    field_simp [h2]
    nlinarith [hsq2]
  · norm_num only
    rw [thm4KernelPoly_def, pochhammer_two_eq j,
      poch_shift_one (x := 13 / 8) (y := 5 / 8) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 17 / 8) (y := 9 / 8) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 7 / 4) (y := 3 / 4) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (5 / 8) (by norm_num)
    have h2 := poch_pos_ne j (9 / 8) (by norm_num)
    have h3 := poch_pos_ne j (3 / 4) (by norm_num)
    have h4 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, h3, h4, quarter_pow_ne j]
    ring

/-- Example 64 (`IterativeV227.tex`, line 2058):
`1024 √2 / (5 π) = ∑_{j=0}^∞ (1/4)^j [3/4, 5/4, 7/4, 9/4; 1, 2, 2, 5/2]_j
(48 j² + 112 j + 63)`. -/
theorem example_64 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (3 / 4) j * pochhammer (5 / 4) j *
              pochhammer (7 / 4) j * pochhammer (9 / 4) j /
            (pochhammer 1 j * pochhammer 2 j * pochhammer 2 j * pochhammer (5 / 2) j)) *
          (48 * (j : ℝ) ^ 2 + 112 * j + 63))
      (1024 * Real.sqrt 2 / (5 * Real.pi)) := by
  refine thm4_gen_one_right
    (a := -1 / 2) (b := -1 / 2) (c := -1 / 2) (d := 1 / 4) (e := 3 / 4) (f := 1 / 4) (n := 3 / 4)
    (K := 48) (by norm_num)
    (by rw [show (-1 / 2 + 1 / 4 : ℝ) = -(1 / 4) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, Real.Gamma_two, gamma_nine_fourths, gamma_seven_fourths]
    rw [show 48 * (2 * 1 * 1 / (5 / 16 * Real.Gamma (1 / 4) * (3 / 4 * Real.Gamma (3 / 4)))) =
        (2048 / 5) / (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) by ring, div_gamma_fourths]
    ring
  · norm_num only
    rw [thm4KernelPoly_def,
      poch_shift_one (x := 5 / 2) (y := 3 / 2) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 3) (y := 2) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (3 / 2) (by norm_num)
    have h2 := poch_pos_ne j 2 (by norm_num)
    field_simp [h1, h2, quarter_pow_ne j]
    ring

/-- Example 65 (`IterativeV227.tex`, line 2072):
`256 √2 / (3 π) = ∑_{j=0}^∞ (1/4)^j [1/4, 3/4, 5/4, 7/4; 1, 3/2, 2, 2]_j
(48 j² + 80 j + 35)`. -/
theorem example_65 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (1 / 4) j * pochhammer (3 / 4) j *
              pochhammer (5 / 4) j * pochhammer (7 / 4) j /
            (pochhammer 1 j * pochhammer (3 / 2) j * pochhammer 2 j * pochhammer 2 j)) *
          (48 * (j : ℝ) ^ 2 + 80 * j + 35))
      (256 * Real.sqrt 2 / (3 * Real.pi)) := by
  refine thm4_pos_one_right
    (a := -1 / 2) (b := -1 / 2) (c := 1 / 4) (d := 1 / 4) (e := 1 / 2) (f := 3 / 4) (n := 3 / 4)
    (K := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, Real.Gamma_two, Real.Gamma_one, gamma_seven_fourths, gamma_five_fourths]
    rw [show 16 * (2 * 1 * 1 / (3 / 4 * Real.Gamma (3 / 4) * (1 / 4 * Real.Gamma (1 / 4)))) =
        (512 / 3) / (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) by ring, div_gamma_fourths]
    ring
  · norm_num only
    rw [thm4KernelPoly_def, pochhammer_three_halves_eq j,
      poch_shift_one (x := 3) (y := 2) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (1 / 2) (by norm_num)
    have h2 := poch_pos_ne j 2 (by norm_num)
    field_simp [h1, h2, quarter_pow_ne j]
    ring

/-- Example 66 (`IterativeV227.tex`, line 2086):
`21 π / 2 = ∑_{j=0}^∞ (1/4)^j [3/4, 3/2; 11/8, 15/8]_j ((48 j² + 76 j + 31) / ((j + 1)(4 j + 1)))`.
-/
theorem example_66 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer (3 / 4) j * pochhammer (3 / 2) j /
            (pochhammer (11 / 8) j * pochhammer (15 / 8) j)) *
          ((48 * (j : ℝ) ^ 2 + 76 * j + 31) / (((j : ℝ) + 1) * (4 * j + 1))))
      (21 * Real.pi / 2) := by
  have hbase : gammaKernelSum (-1 / 2 + 1 : ℝ) (1 / 4 + 3 / 4) (2 * (3 / 4) - -1 / 2)
      (3 / 4 + 1 / 2) = (Real.Gamma (1 / 2) / Real.Gamma (5 / 4)) * (Real.pi / 2) := by
    norm_num only
    exact gammaKernelSum_watson_eq (by norm_num) (by norm_num) hasSum_watson_one_half
  refine thm4_hasSum_of_term_eq
    (a := -1 / 2) (b := -1 / 2) (c := 1 / 4) (d := 1 / 2) (e := 3 / 4) (f := 1) (n := 3 / 4)
    (K := 42 / 5) (by norm_num) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) hbase ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, gamma_nine_fourths, Real.Gamma_one]
    have hG12 : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG54 : Real.Gamma (5 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    rw [gamma_five_fourths] at hG54 ⊢
    field_simp [hG12, hG54, hG14]
    ring
  · norm_num only
    rw [thm4KernelPoly_def,
      poch_shift_one (x := 11 / 8) (y := 3 / 8) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 15 / 8) (y := 7 / 8) (by norm_num) (by norm_num) j,
      poch_shift_two (x := 9 / 4) (y := 1 / 4) (by norm_num) (by norm_num) (by norm_num) j,
      pochhammer_three_eq j]
    have h1 := poch_pos_ne j (1 / 4) (by norm_num)
    have h2 := poch_pos_ne j (3 / 8) (by norm_num)
    have h3 := poch_pos_ne j (7 / 8) (by norm_num)
    have h4 := poch_pos_ne j 1 (by norm_num)
    have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hj4 : (4 * (j : ℝ) + 1) ≠ 0 := by positivity
    field_simp [h1, h2, h3, h4, hj1, hj4, quarter_pow_ne j]
    ring

/-- Example 67 (`IterativeV227.tex`, line 2100):
`45 π / (8 √2) = ∑_{j=0}^∞ (1/4)^j [1, 5/4, 5/4; 3/4, 13/8, 17/8]_j (12 j² + 17 j + 4)`. -/
theorem example_67 :
    HasSum
      (fun j : ℕ ↦
        (1 / 4 : ℝ) ^ j *
          (pochhammer 1 j * pochhammer (5 / 4) j * pochhammer (5 / 4) j /
            (pochhammer (3 / 4) j * pochhammer (13 / 8) j * pochhammer (17 / 8) j)) *
          (12 * (j : ℝ) ^ 2 + 17 * j + 4))
      (45 * Real.pi / (8 * Real.sqrt 2)) := by
  refine thm4_gen_one_left
    (a := -1 / 2) (b := -1 / 2) (c := 1 / 4) (d := 1 / 2) (e := -1 / 2) (f := 1 / 4) (n := 1 / 4)
    (K := 15) (by norm_num)
    (by rw [show (-1 / 2 + 1 / 4 : ℝ) = -(1 / 4) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (by rw [show (1 / 4 + -1 / 2 : ℝ) = -(1 / 4) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [Real.Gamma_two, Real.Gamma_one, gamma_seven_fourths, gamma_five_fourths]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [show 15 * (1 * (3 / 4 * Real.Gamma (3 / 4)) * (1 / 4 * Real.Gamma (1 / 4)) / (1 * 1)) =
        45 / 16 * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) by ring, mul_gamma_fourths]
    field_simp [h2]
    nlinarith [hsq2]
  · norm_num only
    rw [thm4KernelPoly_def, pochhammer_two_eq j,
      poch_shift_one (x := 13 / 8) (y := 5 / 8) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 17 / 8) (y := 9 / 8) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 7 / 4) (y := 3 / 4) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (5 / 8) (by norm_num)
    have h2 := poch_pos_ne j (9 / 8) (by norm_num)
    have h3 := poch_pos_ne j (3 / 4) (by norm_num)
    have h4 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, h3, h4, quarter_pow_ne j]
    ring

end Papers.arxiv_2505_14392
