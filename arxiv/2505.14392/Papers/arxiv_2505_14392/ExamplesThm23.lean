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
import Papers.arxiv_2505_14392.BivariateTheorems
import Papers.arxiv_2505_14392.GammaKernel
import Papers.arxiv_2505_14392.HypergeometricSums
import Papers.arxiv_2505_14392.MainTheorems
import Papers.arxiv_2505_14392.PochhammerBridge

/-!
# Accelerated Hypergeometric Series from Theorems 2 and 3 (Examples 34–50)

This module proves in Lean with standard axioms the seventeen explicit rate-`-1/4` hypergeometric
series evaluations derived from `thm2_hasSum_of_term_eq` and `thm3_hasSum_of_term_eq` in John M.
Campbell, *An iterative approach toward hypergeometric accelerations* (`arXiv:2505.14392v1`).

## Main declarations

* `Papers.arxiv_2505_14392.example_34`–`Papers.arxiv_2505_14392.example_46`: exact `HasSum`
  evaluations for the thirteen parameter specializations of Theorem 2 (`thm2Input`), including
  `example_42` via the Whipple–Thomae evaluation `hasSum_ex42_hypergeom` and `example_46` via the
  shifted Gauss kernel `tsum_gammaKernel_zero_left`.
* `Papers.arxiv_2505_14392.example_47`–`Papers.arxiv_2505_14392.example_50`: exact `HasSum`
  evaluations for the four parameter specializations of Theorem 3 (`thm3Input`), including
  `example_47` via `tsum_gammaKernel_zero_left` and `example_50` via `tsum_gammaKernel_one_left`.

## Source correspondence

* Section 4.2, Examples 34–46 (`IterativeV227.tex`, lines 1642–1776; equations
  `\eqref{furtherclosed1}`, `\eqref{furthernewRT2}`, `\eqref{2025042529202242P2M2A}`,
  `\eqref{208828588084828984898P8M1A}`, `\eqref{20250423motivating452four1}`):
  `example_34`–`example_46`.
* Section 4.2, Examples 47–50 (`IterativeV227.tex`, lines 1809–1855; equation
  `\eqref{furthernewRT4}`): `example_47`–`example_50`.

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

private lemma neg_quarter_pow_ne (j : ℕ) : (-1 / 4 : ℝ) ^ j ≠ 0 :=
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

private lemma cancel_gamma_u_add_one {K gL1 gL2 u₁ u₂ gS gD1 gD2 : ℝ}
    (hu₁₀ : u₁ ≠ 0) (hu₂₀ : u₂ ≠ 0)
    (hg₁ : Real.Gamma u₁ ≠ 0) (hg₂ : Real.Gamma u₂ ≠ 0) :
    K * (gL1 * gL2 / (Real.Gamma u₁ * Real.Gamma u₂) *
        (Real.Gamma (u₁ + 1) * Real.Gamma (u₂ + 1) * gS / (gD1 * gD2))) =
      K * (u₁ * u₂ * gL1 * gL2 * gS / (gD1 * gD2)) := by
  rw [Real.Gamma_add_one hu₁₀, Real.Gamma_add_one hu₂₀]
  field_simp [hg₁, hg₂]

private lemma thm2_gen_one_left {a b c d e f n K targetVal : ℝ} {targetTerm : ℕ → ℝ}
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
  refine thm2_hasSum_of_term_eq hs hu₁ hu₂
    (pos_add_nat_ne_zero (by linarith)) (pos_add_nat_ne_zero (by linarith)) hbase ?_ hterm
  have hg₁ : Real.Gamma (a + f) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hu₁)
  have hg₂ : Real.Gamma (b + e) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hu₂)
  rw [hval, cancel_gamma_u_prod hg₁ hg₂]

private lemma thm2_pos_one_left {a b c d e f n K targetVal : ℝ} {targetTerm : ℕ → ℝ}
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
  thm2_gen_one_left hs (pos_add_nat_ne_zero hu₁) (pos_add_nat_ne_zero hu₂)
    hl₁eq hl₂ hconv hval hterm

private lemma thm2_gen_one_right {a b c d e f n K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 2 * n + c + d - b - e - f)
    (hu₁ : ∀ m : ℕ, a + f + m ≠ 0) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0)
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
    exact gammaKernelSum_one_right hu₁ hu₂ (pos_add_nat_ne_zero hl₁) hconv
  refine thm2_hasSum_of_term_eq hs hu₁ hu₂
    (pos_add_nat_ne_zero (by linarith)) (pos_add_nat_ne_zero (by linarith)) hbase ?_ hterm
  have hg₁ : Real.Gamma (a + f) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hu₁)
  have hg₂ : Real.Gamma (b + e) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hu₂)
  rw [hval, cancel_gamma_u_prod hg₁ hg₂]

private lemma thm2_zero_left {a b c d e f n K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 2 * n + c + d - b - e - f)
    (hu₁ : ∀ m : ℕ, a + f + m ≠ 0) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0)
    (hu₁p : 0 < a + f + 1) (hu₂p : 0 < b + e + 1)
    (hl₁eq : n + a + d = 0) (hl₂ : 0 < n + c)
    (hconv : 1 < n + c - (a + f) - (b + e))
    (hval : targetVal =
      K * ((a + f) * (b + e) * Real.Gamma (n + a + d + 2) * Real.Gamma (n + c + 1) *
          Real.Gamma (n + c - (a + f) - (b + e) - 1) /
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
      Real.Gamma (a + f + 1) * Real.Gamma (b + e + 1) *
          Real.Gamma (n + c - (a + f) - (b + e) - 1) /
        (Real.Gamma (n + c - (a + f)) * Real.Gamma (n + c - (b + e))) := by
    rw [hl₁eq]
    exact gammaKernelSum_zero_left (pos_add_nat_ne_zero hu₁p) (pos_add_nat_ne_zero hu₂p)
      (pos_add_nat_ne_zero (add_pos hl₂ zero_lt_one)) hconv
  refine thm2_hasSum_of_term_eq hs hu₁ hu₂
    (pos_add_nat_ne_zero (by linarith)) (pos_add_nat_ne_zero (add_pos hl₂ zero_lt_one)) hbase ?_
    hterm
  have hu₁₀ : a + f ≠ 0 := by simpa using hu₁ 0
  have hu₂₀ : b + e ≠ 0 := by simpa using hu₂ 0
  have hg₁ : Real.Gamma (a + f) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hu₁)
  have hg₂ : Real.Gamma (b + e) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hu₂)
  rw [hval, cancel_gamma_u_add_one hu₁₀ hu₂₀ hg₁ hg₂]

private lemma thm3_gen_one_left {a b c d e f n K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 2 * n + c + f - b - d - e)
    (hu₁ : ∀ m : ℕ, d + a + m ≠ 0) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0)
    (hl₁eq : n + a + f = 1) (hl₂ : 0 < n + c)
    (hconv : 0 < n + c - (d + a) - (b + e))
    (hval : targetVal =
      K * (Real.Gamma (n + a + f + 2) * Real.Gamma (n + c + 1) *
          Real.Gamma (n + c - (d + a) - (b + e)) /
        (Real.Gamma (n + c - (d + a)) * Real.Gamma (n + c - (b + e)))))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((-1 / 4 : ℝ) ^ j *
        (pochhammer (d + a) j * pochhammer ((n + a + f - b - e) / 2) j *
          pochhammer ((n + a + f + 1 - b - e) / 2) j * pochhammer (n + c - b - e) j *
          pochhammer (n + f - d) j /
          (pochhammer ((2 * n + c + f - b - d - e - 1) / 2) j *
            pochhammer ((2 * n + c + f - b - d - e) / 2) j *
            pochhammer ((n + a + f + 2) / 2) j * pochhammer ((n + a + f + 3) / 2) j *
            pochhammer (n + c + 1) j)) *
        (thm1KernelPoly (d + a) (b + e) (n + a + f) (n + c) j /
          ((2 * n + c + f - b - d - e - 1 + 2 * j) *
            (2 * n + c + f - b - d - e + 2 * j))))) :
    HasSum targetTerm targetVal := by
  have hbase : gammaKernelSum (d + a) (b + e) (n + a + f) (n + c) =
      Real.Gamma (d + a) * Real.Gamma (b + e) *
          Real.Gamma (n + c - (d + a) - (b + e)) /
        (Real.Gamma (n + c - (d + a)) * Real.Gamma (n + c - (b + e))) := by
    rw [hl₁eq]
    exact gammaKernelSum_one_left hu₁ hu₂ (pos_add_nat_ne_zero hl₂) hconv
  refine thm3_hasSum_of_term_eq hs hu₁ hu₂
    (pos_add_nat_ne_zero (by linarith)) (pos_add_nat_ne_zero (by linarith)) hbase ?_ hterm
  have hg₁ : Real.Gamma (d + a) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hu₁)
  have hg₂ : Real.Gamma (b + e) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hu₂)
  rw [hval, cancel_gamma_u_prod hg₁ hg₂]

private lemma thm3_zero_left {a b c d e f n K targetVal : ℝ} {targetTerm : ℕ → ℝ}
    (hs : 1 < 2 * n + c + f - b - d - e)
    (hu₁ : ∀ m : ℕ, d + a + m ≠ 0) (hu₂ : ∀ m : ℕ, b + e + m ≠ 0)
    (hu₁p : 0 < d + a + 1) (hu₂p : 0 < b + e + 1)
    (hl₁eq : n + a + f = 0) (hl₂ : 0 < n + c)
    (hconv : 1 < n + c - (d + a) - (b + e))
    (hval : targetVal =
      K * ((d + a) * (b + e) * Real.Gamma (n + a + f + 2) * Real.Gamma (n + c + 1) *
          Real.Gamma (n + c - (d + a) - (b + e) - 1) /
        (Real.Gamma (n + c - (d + a)) * Real.Gamma (n + c - (b + e)))))
    (hterm : ∀ j : ℕ, targetTerm j =
      K * ((-1 / 4 : ℝ) ^ j *
        (pochhammer (d + a) j * pochhammer ((n + a + f - b - e) / 2) j *
          pochhammer ((n + a + f + 1 - b - e) / 2) j * pochhammer (n + c - b - e) j *
          pochhammer (n + f - d) j /
          (pochhammer ((2 * n + c + f - b - d - e - 1) / 2) j *
            pochhammer ((2 * n + c + f - b - d - e) / 2) j *
            pochhammer ((n + a + f + 2) / 2) j * pochhammer ((n + a + f + 3) / 2) j *
            pochhammer (n + c + 1) j)) *
        (thm1KernelPoly (d + a) (b + e) (n + a + f) (n + c) j /
          ((2 * n + c + f - b - d - e - 1 + 2 * j) *
            (2 * n + c + f - b - d - e + 2 * j))))) :
    HasSum targetTerm targetVal := by
  have hbase : gammaKernelSum (d + a) (b + e) (n + a + f) (n + c) =
      Real.Gamma (d + a + 1) * Real.Gamma (b + e + 1) *
          Real.Gamma (n + c - (d + a) - (b + e) - 1) /
        (Real.Gamma (n + c - (d + a)) * Real.Gamma (n + c - (b + e))) := by
    rw [hl₁eq]
    exact gammaKernelSum_zero_left (pos_add_nat_ne_zero hu₁p) (pos_add_nat_ne_zero hu₂p)
      (pos_add_nat_ne_zero (add_pos hl₂ zero_lt_one)) hconv
  refine thm3_hasSum_of_term_eq hs hu₁ hu₂
    (pos_add_nat_ne_zero (by linarith)) (pos_add_nat_ne_zero (add_pos hl₂ zero_lt_one)) hbase ?_
    hterm
  have hu₁₀ : d + a ≠ 0 := by simpa using hu₁ 0
  have hu₂₀ : b + e ≠ 0 := by simpa using hu₂ 0
  have hg₁ : Real.Gamma (d + a) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hu₁)
  have hg₂ : Real.Gamma (b + e) ≠ 0 := Real.Gamma_ne_zero (ne_neg_nat_of_add hu₂)
  rw [hval, cancel_gamma_u_add_one hu₁₀ hu₂₀ hg₁ hg₂]

private lemma gamma_two : Real.Gamma 2 = 1 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]

private lemma gamma_three : Real.Gamma 3 = 2 := by
  rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), gamma_two, mul_one]

private lemma gamma_three_halves : Real.Gamma (3 / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]

private lemma gamma_four_thirds : Real.Gamma (4 / 3) = (1 / 3 : ℝ) * Real.Gamma (1 / 3) := by
  rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

private lemma gamma_eight_thirds : Real.Gamma (8 / 3) = (10 / 9 : ℝ) * Real.Gamma (2 / 3) := by
  rw [show (8 / 3 : ℝ) = 5 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  ring

private lemma gamma_eleven_thirds : Real.Gamma (11 / 3) = (80 / 27 : ℝ) * Real.Gamma (2 / 3) := by
  rw [show (11 / 3 : ℝ) = 8 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    gamma_eight_thirds]
  ring

private lemma gamma_five_fourths : Real.Gamma (5 / 4) = (1 / 4 : ℝ) * Real.Gamma (1 / 4) := by
  rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

private lemma gamma_seven_fourths : Real.Gamma (7 / 4) = (3 / 4 : ℝ) * Real.Gamma (3 / 4) := by
  rw [show (7 / 4 : ℝ) = 3 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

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

private lemma gamma_twentyone_eighths :
    Real.Gamma (21 / 8) = (65 / 64 : ℝ) * Real.Gamma (5 / 8) := by
  rw [show (21 / 8 : ℝ) = 13 / 8 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    show (13 / 8 : ℝ) = 5 / 8 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  ring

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

private lemma pochhammer_half_one_two_ne (j : ℕ) :
    pochhammer (1 / 2) j ≠ 0 ∧ pochhammer 1 j ≠ 0 ∧ pochhammer 2 j ≠ 0 :=
  ⟨poch_pos_ne j (1 / 2) (by norm_num), poch_pos_ne j 1 (by norm_num),
    poch_pos_ne j 2 (by norm_num)⟩

private lemma gammaKernelSum_ex42_eq :
    gammaKernelSum (1 / 2) (1 / 2) (7 / 6) (11 / 6) = 9 / 2 := by
  let C : ℝ := Real.Gamma (1 / 2) ^ 2 / (Real.Gamma (7 / 6) * Real.Gamma (11 / 6))
  have hC_eq : C = 18 / 5 := by
    dsimp only [C]
    rw [Real.Gamma_one_half_eq, gamma_seven_sixths, gamma_eleven_sixths]
    have hprod := Gamma_one_sixth_mul_Gamma_five_sixths
    have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    rw [show 1 / 6 * Real.Gamma (1 / 6) * (5 / 6 * Real.Gamma (5 / 6)) =
        5 / 36 * (Real.Gamma (1 / 6) * Real.Gamma (5 / 6)) by ring, hprod]
    field_simp [Real.pi_ne_zero]
    nlinarith [hsqpi]
  have hs := (hasSum_ex42_hypergeom.mul_left C).tsum_eq
  rw [hC_eq] at hs
  rw [show (18 / 5 : ℝ) * (5 / 4) = 9 / 2 by norm_num] at hs
  rw [gammaKernelSum_def, ← hs]
  congr 1
  ext k
  rw [gammaKernelTerm_def,
    Gamma_add_nat_eq_mul_pochhammer (pos_add_nat_ne_zero (by norm_num : (0 : ℝ) < 1 / 2)) k,
    Gamma_add_nat_eq_mul_pochhammer (pos_add_nat_ne_zero (by norm_num : (0 : ℝ) < 7 / 6)) k,
    Gamma_add_nat_eq_mul_pochhammer (pos_add_nat_ne_zero (by norm_num : (0 : ℝ) < 11 / 6)) k]
  simp_rw [← pochhammer_def]
  have hG7 : Real.Gamma (7 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG11 : Real.Gamma (11 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hp7 : pochhammer (7 / 6) k ≠ 0 := poch_pos_ne k (7 / 6) (by norm_num)
  have hp11 : pochhammer (11 / 6) k ≠ 0 := poch_pos_ne k (11 / 6) (by norm_num)
  rw [← hC_eq]
  dsimp only [C]
  field_simp [hG7, hG11, hp7, hp11]

/-! ### Theorem 2 Examples 34–46 (`thm2Input`, rate `-1/4`) -/

/-- Example 34 (`IterativeV227.tex`, line 1642):
`10 √2 = ∑_{j=0}^∞ (-1/4)^j [1/4, 3/8, 7/8; 1, 9/8, 13/8]_j (160 j² + 132 j + 17)`. -/
theorem example_34 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (1 / 4) j * pochhammer (3 / 8) j * pochhammer (7 / 8) j /
            (pochhammer 1 j * pochhammer (9 / 8) j * pochhammer (13 / 8) j)) *
          (160 * (j : ℝ) ^ 2 + 132 * j + 17))
      (10 * Real.sqrt 2) := by
  refine thm2_pos_one_left
    (a := -1 / 2) (b := -1 / 2) (c := 0) (d := 3 / 4) (e := 3 / 4) (f := 3 / 4) (n := 3 / 4)
    (K := 20 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, gamma_seven_fourths, Real.Gamma_one_half_eq]
    have hprod := Gamma_one_fourth_mul_Gamma_three_fourths
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    rw [show 2 * (3 / 4 * Real.Gamma (3 / 4)) * Real.Gamma (1 / 4) =
        3 / 2 * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) by ring, hprod]
    field_simp [Real.pi_ne_zero, h2]
    nlinarith [hsq2, hsqpi]
  · norm_num only
    rw [thm1KernelPoly_def,
      poch_shift_one (x := 3 / 2) (y := 1 / 2) (by norm_num) (by norm_num) j,
      pochhammer_two_eq j,
      poch_shift_one (x := 9 / 8) (y := 1 / 8) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 13 / 8) (y := 5 / 8) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 7 / 4) (y := 3 / 4) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (1 / 8) (by norm_num)
    have h2 := poch_pos_ne j (5 / 8) (by norm_num)
    have h3 := poch_pos_ne j (1 / 2) (by norm_num)
    have h4 := poch_pos_ne j (3 / 4) (by norm_num)
    have h5 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, h3, h4, h5, neg_quarter_pow_ne j]
    ring

/-- Example 35 (`IterativeV227.tex`, line 1656):
`4 π / (9 √3) = ∑_{j=0}^∞ (-1/4)^j [1/3; 3/2]_j
((j + 1)(30 j² + 44 j + 13) / ((3 j + 2)(6 j + 7)))`. -/
theorem example_35 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j * (pochhammer (1 / 3) j / pochhammer (3 / 2) j) *
          (((j : ℝ) + 1) * (30 * (j : ℝ) ^ 2 + 44 * j + 13) /
            ((3 * (j : ℝ) + 2) * (6 * j + 7))))
      (4 * Real.pi / (9 * Real.sqrt 3)) := by
  refine thm2_gen_one_left
    (a := -1 / 6) (b := -1 / 6) (c := 1) (d := 1 / 2) (e := -1 / 6) (f := 5 / 6) (n := 2 / 3)
    (K := 3 / 10) (by norm_num) (pos_add_nat_ne_zero (by norm_num))
    (by rw [show (-1 / 6 + -1 / 6 : ℝ) = -(1 / 3) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, gamma_eight_thirds, gamma_four_thirds, Real.Gamma_one, gamma_two]
    have hprod := Gamma_one_third_mul_Gamma_two_thirds
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [show 2 * (10 / 9 * Real.Gamma (2 / 3)) * (1 / 3 * Real.Gamma (1 / 3)) =
        20 / 27 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) by ring, hprod]
    field_simp [h3]
    nlinarith [hsq3]
  · norm_num only
    rw [thm1KernelPoly_def,
      poch_shift_two (x := 8 / 3) (y := 2 / 3) (by norm_num) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (2 / 3) (by norm_num)
    have h2 := poch_pos_ne j (7 / 6) (by norm_num)
    have h3 := poch_pos_ne j (3 / 2) (by norm_num)
    have h4 := poch_pos_ne j 2 (by norm_num)
    have h3j : (3 * (j : ℝ) + 2) ≠ 0 := by positivity
    have h6j : (6 * (j : ℝ) + 7) ≠ 0 := by positivity
    field_simp [h1, h2, h3, h4, h3j, h6j, neg_quarter_pow_ne j]
    ring

/-- Example 36 (`IterativeV227.tex`, line 1670):
`π / 3 = ∑_{j=0}^∞ (-1/4)^j [5/6; 3/2]_j
((360 j³ + 642 j² + 355 j + 61) / ((6 j + 1)(12 j + 5)(12 j + 11)))`. -/
theorem example_36 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j * (pochhammer (5 / 6) j / pochhammer (3 / 2) j) *
          ((360 * (j : ℝ) ^ 3 + 642 * j ^ 2 + 355 * j + 61) /
            ((6 * (j : ℝ) + 1) * (12 * j + 5) * (12 * j + 11))))
      (Real.pi / 3) := by
  refine thm2_pos_one_left
    (a := -1 / 3) (b := -1 / 3) (c := 1 / 2) (d := 2 / 3) (e := 1 / 2) (f := 1 / 2) (n := 2 / 3)
    (K := 3 / 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, gamma_thirteen_sixths, Real.Gamma_one]
    have hprod := Gamma_one_sixth_mul_Gamma_five_sixths
    rw [show 2 * (7 / 36 * Real.Gamma (1 / 6)) * Real.Gamma (5 / 6) =
        7 / 18 * (Real.Gamma (1 / 6) * Real.Gamma (5 / 6)) by ring, hprod]
    ring
  · norm_num only
    rw [thm1KernelPoly_def,
      poch_shift_two (x := 13 / 6) (y := 1 / 6) (by norm_num) (by norm_num) (by norm_num) j,
      pochhammer_two_eq j]
    have h1 := poch_pos_ne j (1 / 6) (by norm_num)
    have h2 := poch_pos_ne j (5 / 12) (by norm_num)
    have h3 := poch_pos_ne j (11 / 12) (by norm_num)
    have h4 := poch_pos_ne j 1 (by norm_num)
    have h5 := poch_pos_ne j (3 / 2) (by norm_num)
    have h61 : (6 * (j : ℝ) + 1) ≠ 0 := by positivity
    have h125 : (12 * (j : ℝ) + 5) ≠ 0 := by positivity
    have h1211 : (12 * (j : ℝ) + 11) ≠ 0 := by positivity
    field_simp [h1, h2, h3, h4, h5, h61, h125, h1211, neg_quarter_pow_ne j]
    ring

/-- Example 37 (`IterativeV227.tex`, line 1684):
`-π / (2 √2) = ∑_{j=0}^∞ (-1/4)^j [5/4; 3/2]_j
((160 j³ + 332 j² + 205 j + 41) / ((4 j - 1)(8 j + 5)(8 j + 9)))`. -/
theorem example_37 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j * (pochhammer (5 / 4) j / pochhammer (3 / 2) j) *
          ((160 * (j : ℝ) ^ 3 + 332 * j ^ 2 + 205 * j + 41) /
            ((4 * (j : ℝ) - 1) * (8 * j + 5) * (8 * j + 9))))
      (-Real.pi / (2 * Real.sqrt 2)) := by
  have hu₁₂ : ∀ m : ℕ, -(1 / 4 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  refine thm2_gen_one_left
    (a := -1 / 2) (b := -1 / 2) (c := 0) (d := 3 / 4) (e := 1 / 4) (f := 1 / 4) (n := 3 / 4)
    (K := -2 / 3) (by norm_num)
    (by rwa [show (-1 / 2 + 1 / 4 : ℝ) = -(1 / 4) by norm_num])
    (by rwa [show (-1 / 2 + 1 / 4 : ℝ) = -(1 / 4) by norm_num])
    (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, gamma_seven_fourths, gamma_five_fourths, Real.Gamma_one]
    have hprod := Gamma_one_fourth_mul_Gamma_three_fourths
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [show 2 * (3 / 4 * Real.Gamma (3 / 4)) * (1 / 4 * Real.Gamma (1 / 4)) =
        3 / 8 * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) by ring, hprod]
    field_simp [h2]
    nlinarith [hsq2]
  · norm_num only
    have h7_4 : pochhammer (7 / 4) j =
        pochhammer (-(1 / 4)) j * ((4 * (j : ℝ) - 1) * (4 * j + 3) / -3) := by
      rw [poch_shift_two (x := 7 / 4) (y := -(1 / 4)) (by norm_num) (by norm_num) (by norm_num) j]
      congr 1; ring
    rw [thm1KernelPoly_def, h7_4, pochhammer_two_eq j]
    have h4j : (4 * (j : ℝ) - 1) ≠ 0 := fun h ↦ hu₁₂ j (by linarith)
    have h43 : (4 * (j : ℝ) + 3) ≠ 0 := by positivity
    have h85 : (8 * (j : ℝ) + 5) ≠ 0 := by positivity
    have h89 : (8 * (j : ℝ) + 9) ≠ 0 := by positivity
    have h1 : pochhammer (-(1 / 4)) j ≠ 0 := poch_ne_zero_of_add hu₁₂ j
    have h2 := poch_pos_ne j (5 / 8) (by norm_num)
    have h3 := poch_pos_ne j (9 / 8) (by norm_num)
    have h4 := poch_pos_ne j 1 (by norm_num)
    have h5 := poch_pos_ne j (3 / 2) (by norm_num)
    field_simp [h4j, h43, h85, h89, h1, h2, h3, h4, h5, neg_quarter_pow_ne j]
    ring

/-- Example 38 (`IterativeV227.tex`, line 1698):
`81 √3 / (2 π) = ∑_{j=0}^∞ (-1/4)^j [1/3, 2/3, 2/3, 7/6, 4/3; 1, 1, 3/2, 3/2, 2]_j
(135 j³ + 252 j² + 147 j + 28)`. -/
theorem example_38 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (1 / 3) j * pochhammer (2 / 3) j * pochhammer (2 / 3) j *
              pochhammer (7 / 6) j * pochhammer (4 / 3) j /
            (pochhammer 1 j * pochhammer 1 j * pochhammer (3 / 2) j *
              pochhammer (3 / 2) j * pochhammer 2 j)) *
          (135 * (j : ℝ) ^ 3 + 252 * j ^ 2 + 147 * j + 28))
      (81 * Real.sqrt 3 / (2 * Real.pi)) := by
  refine thm2_gen_one_left
    (a := -1 / 3) (b := -1 / 3) (c := 1 / 3) (d := 2 / 3) (e := 0) (f := 2 / 3) (n := 2 / 3)
    (K := 27 / 2) (by norm_num) (pos_add_nat_ne_zero (by norm_num))
    (by rw [show (-1 / 3 + 0 : ℝ) = -(1 / 3) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, gamma_two, Real.Gamma_one, gamma_four_thirds]
    have hprod := Gamma_one_third_mul_Gamma_two_thirds
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [show Real.Gamma (2 / 3) * (1 / 3 * Real.Gamma (1 / 3)) =
        1 / 3 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) by ring, hprod]
    field_simp [Real.pi_ne_zero, h3]
    nlinarith [hsq3]
  · norm_num only
    rw [thm1KernelPoly_def, pochhammer_three_halves_eq j, pochhammer_two_eq j]
    rcases pochhammer_half_one_two_ne j with ⟨h12, h1, h2⟩
    field_simp [h12, h1, h2, neg_quarter_pow_ne j]
    ring

/-- Example 39 (`IterativeV227.tex`, line 1711):
`81 √3 / (2 π) = ∑_{j=0}^∞ (-1/4)^j [-1/3, 1/3, 2/3, 5/6, 4/3; 1, 1, 3/2, 3/2, 2]_j
(135 j³ + 261 j² + 138 j + 20)`. -/
theorem example_39 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (-1 / 3) j * pochhammer (1 / 3) j * pochhammer (2 / 3) j *
              pochhammer (5 / 6) j * pochhammer (4 / 3) j /
            (pochhammer 1 j * pochhammer 1 j * pochhammer (3 / 2) j *
              pochhammer (3 / 2) j * pochhammer 2 j)) *
          (135 * (j : ℝ) ^ 3 + 261 * j ^ 2 + 138 * j + 20))
      (81 * Real.sqrt 3 / (2 * Real.pi)) := by
  refine thm2_gen_one_left
    (a := -1 / 3) (b := -1 / 3) (c := 1 / 3) (d := 2 / 3) (e := 2 / 3) (f := 0) (n := 2 / 3)
    (K := 27 / 2) (by norm_num)
    (by rw [show (-1 / 3 + 0 : ℝ) = -(1 / 3) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, gamma_two, Real.Gamma_one, gamma_four_thirds]
    have hprod := Gamma_one_third_mul_Gamma_two_thirds
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [show 1 / 3 * Real.Gamma (1 / 3) * Real.Gamma (2 / 3) =
        1 / 3 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) by ring, hprod]
    field_simp [Real.pi_ne_zero, h3]
    nlinarith [hsq3]
  · norm_num only
    rw [thm1KernelPoly_def, pochhammer_three_halves_eq j, pochhammer_two_eq j]
    rcases pochhammer_half_one_two_ne j with ⟨h12, h1, h2⟩
    field_simp [h12, h1, h2, neg_quarter_pow_ne j]
    ring

/-- Example 40 (`IterativeV227.tex`, line 1722):
`256 √2 / π = ∑_{j=0}^∞ (-1/4)^j [1/4, 5/8, 3/4, 9/8, 5/4; 1, 1, 3/2, 3/2, 2]_j
(640 j³ + 1200 j² + 704 j + 135)`. -/
theorem example_40 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (1 / 4) j * pochhammer (5 / 8) j * pochhammer (3 / 4) j *
              pochhammer (9 / 8) j * pochhammer (5 / 4) j /
            (pochhammer 1 j * pochhammer 1 j * pochhammer (3 / 2) j *
              pochhammer (3 / 2) j * pochhammer 2 j)) *
          (640 * (j : ℝ) ^ 3 + 1200 * j ^ 2 + 704 * j + 135))
      (256 * Real.sqrt 2 / Real.pi) := by
  refine thm2_gen_one_left
    (a := -1 / 2) (b := -1 / 2) (c := 1 / 4) (d := 3 / 4) (e := 1 / 4) (f := 3 / 4) (n := 3 / 4)
    (K := 64) (by norm_num) (pos_add_nat_ne_zero (by norm_num))
    (by rw [show (-1 / 2 + 1 / 4 : ℝ) = -(1 / 4) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, gamma_two, Real.Gamma_one, gamma_five_fourths]
    have hprod := Gamma_one_fourth_mul_Gamma_three_fourths
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [show Real.Gamma (3 / 4) * (1 / 4 * Real.Gamma (1 / 4)) =
        1 / 4 * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) by ring, hprod]
    field_simp [Real.pi_ne_zero, h2]
    nlinarith [hsq2]
  · norm_num only
    rw [thm1KernelPoly_def, pochhammer_three_halves_eq j, pochhammer_two_eq j]
    rcases pochhammer_half_one_two_ne j with ⟨h12, h1, h2⟩
    field_simp [h12, h1, h2, neg_quarter_pow_ne j]
    ring

/-- Example 41 (`IterativeV227.tex`, line 1735):
`256 √2 / π = ∑_{j=0}^∞ (-1/4)^j [-1/4, 3/8, 3/4, 7/8, 5/4; 1, 1, 3/2, 3/2, 2]_j
(640 j³ + 1232 j² + 672 j + 105)`. -/
theorem example_41 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (-1 / 4) j * pochhammer (3 / 8) j * pochhammer (3 / 4) j *
              pochhammer (7 / 8) j * pochhammer (5 / 4) j /
            (pochhammer 1 j * pochhammer 1 j * pochhammer (3 / 2) j *
              pochhammer (3 / 2) j * pochhammer 2 j)) *
          (640 * (j : ℝ) ^ 3 + 1232 * j ^ 2 + 672 * j + 105))
      (256 * Real.sqrt 2 / Real.pi) := by
  refine thm2_gen_one_left
    (a := -1 / 2) (b := -1 / 2) (c := 1 / 4) (d := 3 / 4) (e := 3 / 4) (f := 1 / 4) (n := 3 / 4)
    (K := 64) (by norm_num)
    (by rw [show (-1 / 2 + 1 / 4 : ℝ) = -(1 / 4) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, gamma_two, Real.Gamma_one, gamma_five_fourths]
    have hprod := Gamma_one_fourth_mul_Gamma_three_fourths
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [show 1 / 4 * Real.Gamma (1 / 4) * Real.Gamma (3 / 4) =
        1 / 4 * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) by ring, hprod]
    field_simp [Real.pi_ne_zero, h2]
    nlinarith [hsq2]
  · norm_num only
    rw [thm1KernelPoly_def, pochhammer_three_halves_eq j, pochhammer_two_eq j]
    rcases pochhammer_half_one_two_ne j with ⟨h12, h1, h2⟩
    field_simp [h12, h1, h2, neg_quarter_pow_ne j]
    ring

/-- Example 42 (`IterativeV227.tex`, line 1748; eq. `furtherclosed1` at line 419):
`21 / 2 = ∑_{j=0}^∞ (-1/4)^j [1/3, 2/3, 4/3; 13/12, 19/12, 2]_j (15 j + 11)`. -/
theorem example_42 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (1 / 3) j * pochhammer (2 / 3) j * pochhammer (4 / 3) j /
            (pochhammer (13 / 12) j * pochhammer (19 / 12) j * pochhammer 2 j)) *
          (15 * (j : ℝ) + 11))
      (21 / 2) := by
  refine thm2_hasSum_of_term_eq
    (a := -1 / 6) (b := -1 / 6) (c := 5 / 6) (d := 1 / 3) (e := 2 / 3) (f := 2 / 3) (n := 1)
    (K := 1296 / 715) (by norm_num)
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (pos_add_nat_ne_zero (by norm_num))
    (by norm_num only; exact gammaKernelSum_ex42_eq) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_nineteen_sixths, gamma_seventeen_sixths, Real.Gamma_one_half_eq]
    have hprod := Gamma_one_sixth_mul_Gamma_five_sixths
    have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    rw [show 91 / 216 * Real.Gamma (1 / 6) * (55 / 36 * Real.Gamma (5 / 6)) =
        5005 / 7776 * (Real.Gamma (1 / 6) * Real.Gamma (5 / 6)) by ring, hprod]
    field_simp [Real.pi_ne_zero]
    nlinarith [hsqpi]
  · norm_num only
    rw [thm1KernelPoly_def, pochhammer_two_eq j,
      poch_shift_one (x := 25 / 12) (y := 13 / 12) (by norm_num) (by norm_num) j,
      poch_shift_two (x := 17 / 6) (y := 5 / 6) (by norm_num) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (1 / 2) (by norm_num)
    have h2 := poch_pos_ne j (5 / 6) (by norm_num)
    have h3 := poch_pos_ne j 1 (by norm_num)
    have h4 := poch_pos_ne j (13 / 12) (by norm_num)
    have h5 := poch_pos_ne j (19 / 12) (by norm_num)
    field_simp [h1, h2, h3, h4, h5, neg_quarter_pow_ne j]
    ring

/-- Example 43 (`IterativeV227.tex`, line 1754; eq. `furthernewRT2` at line 425):
`22 / 3 = ∑_{j=0}^∞ (-1/4)^j [-1/3, 2/3, 4/3; 1, 17/12, 23/12]_j (6 j + 7)`. -/
theorem example_43 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (-1 / 3) j * pochhammer (2 / 3) j * pochhammer (4 / 3) j /
            (pochhammer 1 j * pochhammer (17 / 12) j * pochhammer (23 / 12) j)) *
          (6 * (j : ℝ) + 7))
      (22 / 3) := by
  refine thm2_gen_one_left
    (a := -1 / 6) (b := -1 / 6) (c := 1) (d := 1) (e := 5 / 6) (f := -1 / 6) (n := 1 / 6)
    (K := 33 / 7) (by norm_num)
    (by rw [show (-1 / 6 + -1 / 6 : ℝ) = -(1 / 3) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, gamma_thirteen_sixths, gamma_three_halves, Real.Gamma_one_half_eq]
    have hprod := Gamma_one_sixth_mul_Gamma_five_sixths
    have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    rw [show 2 * (7 / 36 * Real.Gamma (1 / 6)) * Real.Gamma (5 / 6) =
        7 / 18 * (Real.Gamma (1 / 6) * Real.Gamma (5 / 6)) by ring, hprod]
    field_simp [Real.pi_ne_zero]
    nlinarith [hsqpi]
  · norm_num only
    rw [thm1KernelPoly_def,
      poch_shift_one (x := 3 / 2) (y := 1 / 2) (by norm_num) (by norm_num) j,
      pochhammer_two_eq j,
      poch_shift_one (x := 17 / 12) (y := 5 / 12) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 23 / 12) (y := 11 / 12) (by norm_num) (by norm_num) j,
      poch_shift_two (x := 13 / 6) (y := 1 / 6) (by norm_num) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (1 / 6) (by norm_num)
    have h2 := poch_pos_ne j (1 / 2) (by norm_num)
    have h3 := poch_pos_ne j (5 / 12) (by norm_num)
    have h4 := poch_pos_ne j (11 / 12) (by norm_num)
    have h5 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, h3, h4, h5, neg_quarter_pow_ne j]
    ring

/-- Example 44 (`IterativeV227.tex`, line 1760; eq. `2025042529202242P2M2A` at line 468):
`64 * 432^(1/6) / 27 = ∑_{j=0}^∞ (-1/4)^j [3/4, 5/6, 5/4; 1, 4/3, 4/3]_j (20 j + 9)`. -/
theorem example_44 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (3 / 4) j * pochhammer (5 / 6) j * pochhammer (5 / 4) j /
            (pochhammer 1 j * pochhammer (4 / 3) j * pochhammer (4 / 3) j)) *
          (20 * (j : ℝ) + 9))
      (64 * (432 : ℝ) ^ (1 / 6 : ℝ) / 27) := by
  refine thm2_gen_one_right
    (a := -1 / 6) (b := -1 / 6) (c := 0) (d := 5 / 6) (e := 1 / 3) (f := 1) (n := 1)
    (K := 6 / 5) (by norm_num) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    have h432 : (432 : ℝ) ^ (1 / 6 : ℝ) = (2 : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt 3 := by
      refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 6 ≠ 0)).mp ?_
      have ha : ((432 : ℝ) ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = 432 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hb : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (6 : ℕ) = 16 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hc : (Real.sqrt 3) ^ (6 : ℕ) = 27 := by
        rw [show (Real.sqrt 3) ^ (6 : ℕ) = (Real.sqrt 3 ^ 2) ^ 3 by ring,
          Real.sq_sqrt (by norm_num)]
        norm_num
      rw [mul_pow, ha, hb, hc]; norm_num
    have h243 : (2 : ℝ) ^ (4 / 3 : ℝ) = (2 : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) := by
      rw [show (4 / 3 : ℝ) = 2 / 3 + 2 / 3 by norm_num, Real.rpow_add (by norm_num)]
    have hpipow : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
        Real.rpow_one, Real.sqrt_eq_rpow]
    have hG13 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have h2p : (2 : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := by positivity
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have h2p3 : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [gamma_eleven_thirds, gamma_two, gamma_three_halves, Gamma_two_thirds, Gamma_five_sixths,
      h243, hpipow, h432]
    field_simp [hG13, h3, hspi, h2p, Real.pi_ne_zero]
    rw [h2p3, hsq3, hsqpi]
    ring
  · norm_num only
    rw [thm1KernelPoly_def,
      poch_shift_one (x := 11 / 6) (y := 5 / 6) (by norm_num) (by norm_num) j,
      poch_shift_two (x := 7 / 3) (y := 1 / 3) (by norm_num) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 4 / 3) (y := 1 / 3) (by norm_num) (by norm_num) j,
      pochhammer_two_eq j]
    have h1 := poch_pos_ne j (1 / 3) (by norm_num)
    have h2 := poch_pos_ne j (5 / 6) (by norm_num)
    have h3 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, h3, neg_quarter_pow_ne j]
    ring

/-- Example 45 (`IterativeV227.tex`, line 1766; eq. `208828588084828984898P8M1A` at line 881):
`280 π / (27 √3) = ∑_{j=0}^∞ (-1/4)^j [1, 3/2; 11/6, 13/6]_j (30 j² + 58 j + 27)`. -/
theorem example_45 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer 1 j * pochhammer (3 / 2) j /
            (pochhammer (11 / 6) j * pochhammer (13 / 6) j)) *
          (30 * (j : ℝ) ^ 2 + 58 * j + 27))
      (280 * Real.pi / (27 * Real.sqrt 3)) := by
  refine thm2_gen_one_right
    (a := -1 / 6) (b := -1 / 6) (c := 1 / 6) (d := 1) (e := -1 / 6) (f := 5 / 6) (n := 5 / 6)
    (K := 21 / 4) (by norm_num) (pos_add_nat_ne_zero (by norm_num))
    (by rw [show (-1 / 6 + -1 / 6 : ℝ) = -(1 / 3) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_eleven_thirds, gamma_two, gamma_four_thirds, Real.Gamma_one]
    have hprod := Gamma_one_third_mul_Gamma_two_thirds
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [show 80 / 27 * Real.Gamma (2 / 3) * 1 * (1 / 3 * Real.Gamma (1 / 3)) =
        80 / 81 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) by ring, hprod]
    field_simp [h3]
    nlinarith [hsq3]
  · norm_num only
    rw [thm1KernelPoly_def,
      poch_shift_one (x := 7 / 3) (y := 4 / 3) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 13 / 6) (y := 7 / 6) (by norm_num) (by norm_num) j,
      pochhammer_two_eq j]
    have h1 := poch_pos_ne j (2 / 3) (by norm_num)
    have h2 := poch_pos_ne j (4 / 3) (by norm_num)
    have h3 := poch_pos_ne j (7 / 6) (by norm_num)
    have h4 := poch_pos_ne j (11 / 6) (by norm_num)
    have h5 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, h3, h4, h5, neg_quarter_pow_ne j]
    ring

/-- Example 46 (`IterativeV227.tex`, line 1772; eq. `20250423motivating452four1` at line 907):
`-π / (8 √2) = ∑_{j=0}^∞ (-1/4)^j [1/4; 1/2]_j
((160 j³ + 92 j² + 5 j + 1) / ((4 j - 1)(8 j + 1)(8 j + 5)))`. -/
theorem example_46 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j * (pochhammer (1 / 4) j / pochhammer (1 / 2) j) *
          ((160 * (j : ℝ) ^ 3 + 92 * j ^ 2 + 5 * j + 1) /
            ((4 * (j : ℝ) - 1) * (8 * j + 1) * (8 * j + 5))))
      (-Real.pi / (8 * Real.sqrt 2)) := by
  have hu₁₂ : ∀ m : ℕ, -(1 / 4 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  refine thm2_zero_left
    (a := -1 / 2) (b := -1 / 2) (c := 1 / 2) (d := 1 / 4) (e := 1 / 4) (f := 1 / 4) (n := 1 / 4)
    (K := -4 / 3) (by norm_num)
    (by rwa [show (-1 / 2 + 1 / 4 : ℝ) = -(1 / 4) by norm_num])
    (by rwa [show (-1 / 2 + 1 / 4 : ℝ) = -(1 / 4) by norm_num])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_two, gamma_seven_fourths, Real.Gamma_one]
    have hprod := Gamma_one_fourth_mul_Gamma_three_fourths
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [show 1 / 16 * 1 * (3 / 4 * Real.Gamma (3 / 4)) * Real.Gamma (1 / 4) =
        3 / 64 * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) by ring, hprod]
    field_simp [h2]
    nlinarith [hsq2]
  · norm_num only
    have h7_4 : pochhammer (7 / 4) j =
        pochhammer (-(1 / 4)) j * ((4 * (j : ℝ) - 1) * (4 * j + 3) / -3) := by
      rw [poch_shift_two (x := 7 / 4) (y := -(1 / 4)) (by norm_num) (by norm_num) (by norm_num) j]
      congr 1; ring
    rw [thm1KernelPoly_def,
      poch_shift_one (x := 3 / 2) (y := 1 / 2) (by norm_num) (by norm_num) j, h7_4]
    have h4j : (4 * (j : ℝ) - 1) ≠ 0 := fun h ↦ hu₁₂ j (by linarith)
    have h43 : (4 * (j : ℝ) + 3) ≠ 0 := by positivity
    have h81 : (8 * (j : ℝ) + 1) ≠ 0 := by positivity
    have h85 : (8 * (j : ℝ) + 5) ≠ 0 := by positivity
    have h1 : pochhammer (-(1 / 4)) j ≠ 0 := poch_ne_zero_of_add hu₁₂ j
    have h2 := poch_pos_ne j (1 / 8) (by norm_num)
    have h3 := poch_pos_ne j (5 / 8) (by norm_num)
    have h4 := poch_pos_ne j 1 (by norm_num)
    have h5 := poch_pos_ne j (1 / 2) (by norm_num)
    field_simp [h4j, h43, h81, h85, h1, h2, h3, h4, h5, neg_quarter_pow_ne j]
    ring

/-! ### Theorem 3 Examples 47–50 (`thm3Input`, rate `-1/4`) -/

/-- Example 47 (`IterativeV227.tex`, line 1809):
`-3 π / (8 √2) = ∑_{j=0}^∞ (-1/4)^j [3/4; 1/2]_j
((160 j³ + 148 j² + 21 j + 9) / ((4 j - 3)(8 j + 3)(8 j + 7)))`. -/
theorem example_47 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j * (pochhammer (3 / 4) j / pochhammer (1 / 2) j) *
          ((160 * (j : ℝ) ^ 3 + 148 * j ^ 2 + 21 * j + 9) /
            ((4 * (j : ℝ) - 3) * (8 * j + 3) * (8 * j + 7))))
      (-3 * Real.pi / (8 * Real.sqrt 2)) := by
  have hu₁₂ : ∀ m : ℕ, -(3 / 4 : ℝ) + m ≠ 0 :=
    neg_unit_add_nat_ne_zero (by norm_num) (by norm_num)
  refine thm3_zero_left
    (a := -1 / 4) (b := -1 / 4) (c := -1 / 4) (d := -1 / 2) (e := -1 / 2) (f := -1 / 4)
    (n := 1 / 2) (K := -4 / 3) (by norm_num)
    (by rwa [show (-1 / 2 + -1 / 4 : ℝ) = -(3 / 4) by norm_num])
    (by rwa [show (-1 / 4 + -1 / 2 : ℝ) = -(3 / 4) by norm_num])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_two, gamma_five_fourths, Real.Gamma_one]
    have hprod := Gamma_one_fourth_mul_Gamma_three_fourths
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [show 9 / 16 * 1 * (1 / 4 * Real.Gamma (1 / 4)) * Real.Gamma (3 / 4) =
        9 / 64 * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) by ring, hprod]
    field_simp [h2]
    nlinarith [hsq2]
  · norm_num only
    have h5_4 : pochhammer (5 / 4) j =
        pochhammer (-(3 / 4)) j * ((4 * (j : ℝ) - 3) * (4 * j + 1) / -3) := by
      rw [poch_shift_two (x := 5 / 4) (y := -(3 / 4)) (by norm_num) (by norm_num) (by norm_num) j]
      congr 1; ring
    rw [thm1KernelPoly_def,
      poch_shift_one (x := 3 / 2) (y := 1 / 2) (by norm_num) (by norm_num) j, h5_4]
    have h4j : (4 * (j : ℝ) - 3) ≠ 0 := fun h ↦ hu₁₂ j (by linarith)
    have h41 : (4 * (j : ℝ) + 1) ≠ 0 := by positivity
    have h83 : (8 * (j : ℝ) + 3) ≠ 0 := by positivity
    have h87 : (8 * (j : ℝ) + 7) ≠ 0 := by positivity
    have h1 : pochhammer (-(3 / 4)) j ≠ 0 := poch_ne_zero_of_add hu₁₂ j
    have h2 := poch_pos_ne j (3 / 8) (by norm_num)
    have h3 := poch_pos_ne j (7 / 8) (by norm_num)
    have h4 := poch_pos_ne j 1 (by norm_num)
    have h5 := poch_pos_ne j (1 / 2) (by norm_num)
    field_simp [h4j, h41, h83, h87, h1, h2, h3, h4, h5, neg_quarter_pow_ne j]
    ring

/-- Example 48 (`IterativeV227.tex`, line 1822):
`1296 / π = ∑_{j=0}^∞ (-1/4)^j [1/6, 7/12, 5/6, 13/12, 7/6; 1, 1, 3/2, 3/2, 2]_j
(2160 j³ + 4068 j² + 2388 j + 455)`. -/
theorem example_48 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (1 / 6) j * pochhammer (7 / 12) j * pochhammer (5 / 6) j *
              pochhammer (13 / 12) j * pochhammer (7 / 6) j /
            (pochhammer 1 j * pochhammer 1 j * pochhammer (3 / 2) j *
              pochhammer (3 / 2) j * pochhammer 2 j)) *
          (2160 * (j : ℝ) ^ 3 + 4068 * j ^ 2 + 2388 * j + 455))
      (1296 / Real.pi) := by
  refine thm3_gen_one_left
    (a := 1 / 2) (b := -1 / 2) (c := 1 / 2) (d := -1 / 3) (e := 1 / 3) (f := 0) (n := 1 / 2)
    (K := 216) (by norm_num) (pos_add_nat_ne_zero (by norm_num))
    (by rw [show (-1 / 2 + 1 / 3 : ℝ) = -(1 / 6) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, gamma_two, Real.Gamma_one, gamma_seven_sixths]
    have hprod := Gamma_one_sixth_mul_Gamma_five_sixths
    rw [show Real.Gamma (5 / 6) * (1 / 6 * Real.Gamma (1 / 6)) =
        1 / 6 * (Real.Gamma (1 / 6) * Real.Gamma (5 / 6)) by ring, hprod]
    field_simp [Real.pi_ne_zero]
    ring
  · norm_num only
    rw [thm1KernelPoly_def, pochhammer_three_halves_eq j, pochhammer_two_eq j]
    rcases pochhammer_half_one_two_ne j with ⟨h12, h1, h2⟩
    field_simp [h12, h1, h2, neg_quarter_pow_ne j]
    ring

/-- Example 49 (`IterativeV227.tex`, line 1836):
`1296 / (5 π) = ∑_{j=0}^∞ (-1/4)^j [1/6, 5/6, 11/12, 17/12, 11/6; 1, 1, 3/2, 3/2, 2]_j
(2160 j³ + 3924 j² + 1956 j + 187)`. -/
theorem example_49 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (1 / 6) j * pochhammer (5 / 6) j * pochhammer (11 / 12) j *
              pochhammer (17 / 12) j * pochhammer (11 / 6) j /
            (pochhammer 1 j * pochhammer 1 j * pochhammer (3 / 2) j *
              pochhammer (3 / 2) j * pochhammer 2 j)) *
          (2160 * (j : ℝ) ^ 3 + 3924 * j ^ 2 + 1956 * j + 187))
      (1296 / (5 * Real.pi)) := by
  refine thm3_gen_one_left
    (a := 1 / 2) (b := -1 / 2) (c := 1 / 2) (d := 1 / 3) (e := -1 / 3) (f := 0) (n := 1 / 2)
    (K := 216) (by norm_num) (pos_add_nat_ne_zero (by norm_num))
    (by rw [show (-1 / 2 + -1 / 3 : ℝ) = -(5 / 6) by norm_num]
        exact neg_unit_add_nat_ne_zero (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    rw [gamma_three, gamma_two, Real.Gamma_one, gamma_eleven_sixths]
    have hprod := Gamma_one_sixth_mul_Gamma_five_sixths
    rw [show Real.Gamma (1 / 6) * (5 / 6 * Real.Gamma (5 / 6)) =
        5 / 6 * (Real.Gamma (1 / 6) * Real.Gamma (5 / 6)) by ring, hprod]
    field_simp [Real.pi_ne_zero]
    ring
  · norm_num only
    rw [thm1KernelPoly_def, pochhammer_three_halves_eq j, pochhammer_two_eq j]
    rcases pochhammer_half_one_two_ne j with ⟨h12, h1, h2⟩
    field_simp [h12, h1, h2, neg_quarter_pow_ne j]
    ring

/-- Example 50 (`IterativeV227.tex`, line 1850; eq. `furthernewRT4` at line 437):
`9 * 8^(1/4) / 5 = ∑_{j=0}^∞ (-1/4)^j [-1/16, 3/8, 7/16; 1, 17/16, 25/16]_j (16 j + 3)`. -/
theorem example_50 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 4 : ℝ) ^ j *
          (pochhammer (-1 / 16) j * pochhammer (3 / 8) j * pochhammer (7 / 16) j /
            (pochhammer 1 j * pochhammer (17 / 16) j * pochhammer (25 / 16) j)) *
          (16 * (j : ℝ) + 3))
      (9 * (8 : ℝ) ^ (1 / 4 : ℝ) / 5) := by
  refine thm3_gen_one_left
    (a := -1 / 2) (b := 7 / 8) (c := 7 / 8) (d := 7 / 8) (e := 1 / 4) (f := 3 / 4) (n := 3 / 4)
    (K := 72 / 325) (by norm_num) (pos_add_nat_ne_zero (by norm_num))
    (pos_add_nat_ne_zero (by norm_num)) (by norm_num) (by norm_num) (by norm_num) ?_ fun j ↦ ?_
  · norm_num only
    have h8 : (8 : ℝ) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (3 / 4 : ℝ) := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast 2 3,
        ← Real.rpow_mul (by norm_num)]
      congr 1; norm_num
    have hG14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    rw [gamma_three, gamma_twentyone_eighths, gamma_five_fourths, Real.Gamma_one_half_eq]
    rw [show 2 * (65 / 64 * Real.Gamma (5 / 8)) * Real.Gamma (1 / 8) =
        65 / 32 * (Real.Gamma (1 / 8) * Real.Gamma (5 / 8)) by ring,
      Gamma_one_eighth_mul_Gamma_five_eighths, h8]
    field_simp [hG14, hspi]
    ring
  · norm_num only
    rw [thm1KernelPoly_def,
      poch_shift_one (x := 3 / 2) (y := 1 / 2) (by norm_num) (by norm_num) j,
      pochhammer_two_eq j,
      poch_shift_one (x := 17 / 16) (y := 1 / 16) (by norm_num) (by norm_num) j,
      poch_shift_one (x := 25 / 16) (y := 9 / 16) (by norm_num) (by norm_num) j,
      poch_shift_two (x := 21 / 8) (y := 5 / 8) (by norm_num) (by norm_num) (by norm_num) j]
    have h1 := poch_pos_ne j (1 / 16) (by norm_num)
    have h2 := poch_pos_ne j (9 / 16) (by norm_num)
    have h3 := poch_pos_ne j (1 / 2) (by norm_num)
    have h4 := poch_pos_ne j (5 / 8) (by norm_num)
    have h5 := poch_pos_ne j 1 (by norm_num)
    field_simp [h1, h2, h3, h4, h5, neg_quarter_pow_ne j]
    ring

end Papers.arxiv_2505_14392
