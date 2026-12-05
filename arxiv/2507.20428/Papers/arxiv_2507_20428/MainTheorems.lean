module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "A BBP-type formula for the
   remainder of the Madhava-Gregory-Leibniz series", arXiv:2507.20428,
   https://arxiv.org/abs/2507.20428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Papers.arxiv_2507_20428.BetaIntegrals
public import Papers.arxiv_2507_20428.DigammaIdentities

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Main BBP-Type Remainder Formulas for `arXiv:2507.20428`

This module completes the proofs of the two main base-16 BBP-type remainder formulas of Benoit
Cloitre's paper `arXiv:2507.20428` — Theorem 1.1 for the Madhava-Gregory-Leibniz series remainder
`Rₙ = π / 4 - Sₙ` and Theorem 4.1 for the alternating harmonic series remainder `R'ₙ` for `log 2` —
together with their `n = 1` examples and the Section 5 structural identities connecting the BBP
formula to the digamma quarter-step difference and rational linear forms in `π` and `1`, all under
standard Lean axioms.

## Main declarations

* `leibnizBBPSum_eq_integral`, `leibnizBBPSum_eq_remainder_integral`: Section 3 integral assembly
  and Sophie Germain reduction of `leibnizBBPSum n`.
* `leibnizRemainder_eq_bbpSum`, `leibnizRemainder_eq_tsum`, `hasSum_leibnizRemainder`: Theorem
  1.1, expressing `Rₙ` as a base-16 BBP-type Pochhammer series for every `1 ≤ n`.
* `pi_div_four_sub_one_eq_bbp`: the explicit `n = 1` BBP-type identity for `π / 4 - 1`.
* `log2BBPSum_eq_integral`, `log2BBPSum_eq_remainder_integral`: Section 4 integral assembly and
  rational reduction of `log2BBPSum n`.
* `log2Remainder_eq_bbpSum`, `log2Remainder_eq_tsum`, `hasSum_log2Remainder`: Theorem 4.1,
  expressing `R'ₙ` as a base-16 BBP-type Pochhammer series for every `1 ≤ n`.
* `log_two_eq_bbp`: the explicit `n = 1` BBP-type identity for `log 2`.
* `digammaQuarterDiff_two_mul_eq_bbp`, `exists_rat_linear_form_integral_even_poly`: Section 5
  identities linking `digammaQuarterDiff (2 * n)` to `leibnizBBPSum n` and establishing rational
  linear forms `A * π + B` for even-polynomial remainder integrals.

## Source correspondence

Formalizes the main theorems, examples, and Section 5 structural identities from
`BBPP_V16.tex` (`arXiv:2507.20428`):
* Section 1, `\label{thm:main}` (L75–80) and Section 3 (L128–145): `leibnizBBPSum_eq_integral`,
  `leibnizBBPSum_eq_remainder_integral`, `leibnizRemainder_eq_bbpSum`, `leibnizRemainder_eq_tsum`,
  `hasSum_leibnizRemainder`.
* Section 1, Example for `n = 1` (L82–87): `pi_div_four_sub_one_eq_bbp`.
* Section 4, `\label{thm:log2}` (L151–177): `log2BBPSum_eq_integral`,
  `log2BBPSum_eq_remainder_integral`, `log2Remainder_eq_bbpSum`, `log2Remainder_eq_tsum`,
  `hasSum_log2Remainder`.
* Section 4, Example for `n = 1` (L179–184): `log_two_eq_bbp`.
* Section 5 (L188–190): `digammaQuarterDiff_two_mul_eq_bbp`,
  `exists_rat_linear_form_integral_even_poly`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_20428

open scoped Nat

/-! ### 1. Proof of Theorem 1.1: BBP-Type Formula for the Leibniz Remainder -/

/-- Integral assembly for `leibnizBBPSum n` in terms of `leibnizPoly` (Section 3, L128–131). -/
theorem leibnizBBPSum_eq_integral {n : ℕ} (hn : 1 ≤ n) :
    leibnizBBPSum n =
      ((-1 : ℝ) ^ n / 16) *
        ∫ u in (0 : ℝ)..1,
          (1 - u) ^ (2 * n - 1) * (leibnizPoly u / (1 - u ^ 8 / 16)) := by
  have hi1 := intervalIntegrable_bbpComponent_integrand 1 n
  have hi3 := intervalIntegrable_bbpComponent_integrand 3 n
  have hi4 := intervalIntegrable_bbpComponent_integrand 4 n
  have hi5 := intervalIntegrable_bbpComponent_integrand 5 n
  have hi7 := intervalIntegrable_bbpComponent_integrand 7 n
  have hi8 := intervalIntegrable_bbpComponent_integrand 8 n
  have hfac_ne : (((2 * n - 1)! : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [leibnizBBPSum_eq_sum_components n,
    bbpSeriesComponent_eq_integral (by omega) hn,
    bbpSeriesComponent_eq_integral (by omega) hn,
    bbpSeriesComponent_eq_integral (by omega) hn,
    bbpSeriesComponent_eq_integral (by omega) hn,
    bbpSeriesComponent_eq_integral (by omega) hn,
    bbpSeriesComponent_eq_integral (by omega) hn]
  set I1 := ∫ u in (0 : ℝ)..1,
    u ^ (1 - 1) * (1 - u) ^ (2 * n - 1) * (1 / (1 - u ^ 8 / 16))
  set I3 := ∫ u in (0 : ℝ)..1,
    u ^ (3 - 1) * (1 - u) ^ (2 * n - 1) * (1 / (1 - u ^ 8 / 16))
  set I4 := ∫ u in (0 : ℝ)..1,
    u ^ (4 - 1) * (1 - u) ^ (2 * n - 1) * (1 / (1 - u ^ 8 / 16))
  set I5 := ∫ u in (0 : ℝ)..1,
    u ^ (5 - 1) * (1 - u) ^ (2 * n - 1) * (1 / (1 - u ^ 8 / 16))
  set I7 := ∫ u in (0 : ℝ)..1,
    u ^ (7 - 1) * (1 - u) ^ (2 * n - 1) * (1 / (1 - u ^ 8 / 16))
  set I8 := ∫ u in (0 : ℝ)..1,
    u ^ (8 - 1) * (1 - u) ^ (2 * n - 1) * (1 / (1 - u ^ 8 / 16))
  have hcomb :
      8 * I1 - 4 * I3 - 4 * I4 - 2 * I5 + I7 + I8 =
        ∫ u in (0 : ℝ)..1,
          (1 - u) ^ (2 * n - 1) * (leibnizPoly u / (1 - u ^ 8 / 16)) := by
    have h1 := hi1.const_mul 8
    have h3 := hi3.const_mul 4
    have h4 := hi4.const_mul 4
    have h5 := hi5.const_mul 2
    dsimp only [I1, I3, I4, I5, I7, I8]
    rw [← intervalIntegral.integral_const_mul 8,
      ← intervalIntegral.integral_const_mul 4,
      ← intervalIntegral.integral_const_mul 4,
      ← intervalIntegral.integral_const_mul 2,
      ← intervalIntegral.integral_sub h1 h3,
      ← intervalIntegral.integral_sub (h1.sub h3) h4,
      ← intervalIntegral.integral_sub ((h1.sub h3).sub h4) h5,
      ← intervalIntegral.integral_add (((h1.sub h3).sub h4).sub h5) hi7,
      ← intervalIntegral.integral_add ((((h1.sub h3).sub h4).sub h5).add hi7) hi8]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [leibnizPoly_def]
    ring
  calc
    ((-1 : ℝ) ^ n * ((2 * n - 1)! : ℝ) / 16) *
        (8 * ((1 / ((2 * n - 1)! : ℝ)) * I1) -
         4 * ((1 / ((2 * n - 1)! : ℝ)) * I3) -
         4 * ((1 / ((2 * n - 1)! : ℝ)) * I4) -
         2 * ((1 / ((2 * n - 1)! : ℝ)) * I5) +
         (1 / ((2 * n - 1)! : ℝ)) * I7 +
         (1 / ((2 * n - 1)! : ℝ)) * I8)
        = ((-1 : ℝ) ^ n / 16) * (8 * I1 - 4 * I3 - 4 * I4 - 2 * I5 + I7 + I8) := by
          field_simp [hfac_ne]
    _ = ((-1 : ℝ) ^ n / 16) *
          ∫ u in (0 : ℝ)..1,
            (1 - u) ^ (2 * n - 1) * (leibnizPoly u / (1 - u ^ 8 / 16)) := by
          rw [hcomb]

/-- Sophie Germain reduction of `leibnizBBPSum n` to the Section 3 remainder integral
`(-1)^n * ∫ u in 0..1, (1 - u)^(2n) / (u² - 2u + 2)` (Section 3, L132–135). -/
theorem leibnizBBPSum_eq_remainder_integral {n : ℕ} (hn : 1 ≤ n) :
    leibnizBBPSum n =
      (-1 : ℝ) ^ n * ∫ u in (0 : ℝ)..1, (1 - u) ^ (2 * n) / (u ^ 2 - 2 * u + 2) := by
  rw [leibnizBBPSum_eq_integral hn]
  have hcongr :
      ∫ u in (0 : ℝ)..1,
        (1 - u) ^ (2 * n - 1) * (leibnizPoly u / (1 - u ^ 8 / 16)) =
      ∫ u in (0 : ℝ)..1, 16 * ((1 - u) ^ (2 * n) / (u ^ 2 - 2 * u + 2)) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    rw [leibnizPoly_div_eq_of_mem_Icc hu]
    have hexp : (1 - u) ^ (2 * n - 1) * (1 - u) = (1 - u) ^ (2 * n) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * n)]
    calc
      (1 - u) ^ (2 * n - 1) * (16 * (1 - u) / (u ^ 2 - 2 * u + 2))
          = 16 * (((1 - u) ^ (2 * n - 1) * (1 - u)) / (u ^ 2 - 2 * u + 2)) := by ring
      _ = 16 * ((1 - u) ^ (2 * n) / (u ^ 2 - 2 * u + 2)) := by rw [hexp]
  rw [hcongr, intervalIntegral.integral_const_mul]
  ring

/-- **Theorem 1.1**: For every integer `n ≥ 1`, the remainder `Rₙ = π / 4 - Sₙ`
of the Madhava-Gregory-Leibniz series equals the base-16 BBP-type sum `leibnizBBPSum n`. -/
theorem leibnizRemainder_eq_bbpSum {n : ℕ} (hn : 1 ≤ n) :
    leibnizRemainder n = leibnizBBPSum n := by
  rw [leibnizBBPSum_eq_remainder_integral hn, integral_one_sub_pow_div_sq_eq_leibnizRemainder n]
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    leibnizRemainder n = 1 * leibnizRemainder n := (one_mul _).symm
    _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * leibnizRemainder n := by rw [hsq]
    _ = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * leibnizRemainder n) := by ring

/-- Explicit expanded statement of **Theorem 1.1** for every `1 ≤ n`. -/
theorem leibnizRemainder_eq_tsum {n : ℕ} (hn : 1 ≤ n) :
    leibnizRemainder n =
      ((-1 : ℝ) ^ n * ((2 * n - 1)! : ℝ) / 16) *
        ∑' k : ℕ, (1 / (16 : ℝ) ^ k) *
          (8 / (((8 * k + 1).ascFactorial (2 * n) : ℕ) : ℝ) -
           4 / (((8 * k + 3).ascFactorial (2 * n) : ℕ) : ℝ) -
           4 / (((8 * k + 4).ascFactorial (2 * n) : ℕ) : ℝ) -
           2 / (((8 * k + 5).ascFactorial (2 * n) : ℕ) : ℝ) +
           1 / (((8 * k + 7).ascFactorial (2 * n) : ℕ) : ℝ) +
           1 / (((8 * k + 8).ascFactorial (2 * n) : ℕ) : ℝ)) := by
  simpa only [leibnizBBPSum_def, leibnizBBPTerm_def] using leibnizRemainder_eq_bbpSum hn

/-- `HasSum` witness for **Theorem 1.1**, certifying unconditional convergence
of the base-16 BBP-type series to `leibnizRemainder n` for every `1 ≤ n`. -/
theorem hasSum_leibnizRemainder {n : ℕ} (hn : 1 ≤ n) :
    HasSum
      (fun k : ℕ ↦ ((-1 : ℝ) ^ n * ((2 * n - 1)! : ℝ) / 16) * leibnizBBPTerm n k)
      (leibnizRemainder n) := by
  rw [leibnizRemainder_eq_bbpSum hn, leibnizBBPSum_def]
  exact (summable_leibnizBBPTerm n).hasSum.mul_left _

/-- **Example for `n = 1` (Section 1, L82–87)**: explicit BBP-type formula for `π / 4 - 1`. -/
theorem pi_div_four_sub_one_eq_bbp :
    Real.pi / 4 - 1 =
      -(1 / 16 : ℝ) *
        ∑' k : ℕ, (1 / (16 : ℝ) ^ k) *
          (8 / ((8 * (k : ℝ) + 1) * (8 * (k : ℝ) + 2)) -
           4 / ((8 * (k : ℝ) + 3) * (8 * (k : ℝ) + 4)) -
           4 / ((8 * (k : ℝ) + 4) * (8 * (k : ℝ) + 5)) -
           2 / ((8 * (k : ℝ) + 5) * (8 * (k : ℝ) + 6)) +
           1 / ((8 * (k : ℝ) + 7) * (8 * (k : ℝ) + 8)) +
           1 / ((8 * (k : ℝ) + 8) * (8 * (k : ℝ) + 9))) := by
  have h1 := leibnizRemainder_eq_bbpSum (n := 1) le_rfl
  rw [leibnizRemainder_one, leibnizBBPSum_def] at h1
  simp_rw [leibnizBBPTerm_one] at h1
  have hcoeff : (-1 : ℝ) ^ 1 * ((2 * 1 - 1)! : ℝ) / 16 = -(1 / 16 : ℝ) := by
    norm_num [Nat.factorial]
  rwa [hcoeff] at h1

/-! ### 2. Proof of Theorem 4.1: BBP-Type Formula for the `log 2` Tail -/

/-- Integral assembly for `log2BBPSum n` in terms of `log2Poly` (Section 4, L168–171). -/
theorem log2BBPSum_eq_integral {n : ℕ} (hn : 1 ≤ n) :
    log2BBPSum n =
      (-1 : ℝ) ^ (n - 1) *
        ∫ u in (0 : ℝ)..1,
          (1 - u) ^ (2 * n - 1) * (log2Poly u / (1 - u ^ 8 / 16)) := by
  have hi1 := intervalIntegrable_bbpComponent_integrand 1 n
  have hi2 := intervalIntegrable_bbpComponent_integrand 2 n
  have hi3 := intervalIntegrable_bbpComponent_integrand 3 n
  have hi5 := intervalIntegrable_bbpComponent_integrand 5 n
  have hi6 := intervalIntegrable_bbpComponent_integrand 6 n
  have hi7 := intervalIntegrable_bbpComponent_integrand 7 n
  have hfac_ne : (((2 * n - 1)! : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [log2BBPSum_eq_sum_components n,
    bbpSeriesComponent_eq_integral (by omega) hn,
    bbpSeriesComponent_eq_integral (by omega) hn,
    bbpSeriesComponent_eq_integral (by omega) hn,
    bbpSeriesComponent_eq_integral (by omega) hn,
    bbpSeriesComponent_eq_integral (by omega) hn,
    bbpSeriesComponent_eq_integral (by omega) hn]
  set I1 := ∫ u in (0 : ℝ)..1,
    u ^ (1 - 1) * (1 - u) ^ (2 * n - 1) * (1 / (1 - u ^ 8 / 16))
  set I2 := ∫ u in (0 : ℝ)..1,
    u ^ (2 - 1) * (1 - u) ^ (2 * n - 1) * (1 / (1 - u ^ 8 / 16))
  set I3 := ∫ u in (0 : ℝ)..1,
    u ^ (3 - 1) * (1 - u) ^ (2 * n - 1) * (1 / (1 - u ^ 8 / 16))
  set I5 := ∫ u in (0 : ℝ)..1,
    u ^ (5 - 1) * (1 - u) ^ (2 * n - 1) * (1 / (1 - u ^ 8 / 16))
  set I6 := ∫ u in (0 : ℝ)..1,
    u ^ (6 - 1) * (1 - u) ^ (2 * n - 1) * (1 / (1 - u ^ 8 / 16))
  set I7 := ∫ u in (0 : ℝ)..1,
    u ^ (7 - 1) * (1 - u) ^ (2 * n - 1) * (1 / (1 - u ^ 8 / 16))
  have hcomb :
      I1 + I2 + (1 / 2) * I3 - (1 / 4) * I5 - (1 / 4) * I6 - (1 / 8) * I7 =
        ∫ u in (0 : ℝ)..1,
          (1 - u) ^ (2 * n - 1) * (log2Poly u / (1 - u ^ 8 / 16)) := by
    have h3 := hi3.const_mul (1 / 2 : ℝ)
    have h5 := hi5.const_mul (1 / 4 : ℝ)
    have h6 := hi6.const_mul (1 / 4 : ℝ)
    have h7 := hi7.const_mul (1 / 8 : ℝ)
    dsimp only [I1, I2, I3, I5, I6, I7]
    rw [← intervalIntegral.integral_const_mul (1 / 2 : ℝ),
      ← intervalIntegral.integral_const_mul (1 / 4 : ℝ),
      ← intervalIntegral.integral_const_mul (1 / 4 : ℝ),
      ← intervalIntegral.integral_const_mul (1 / 8 : ℝ),
      ← intervalIntegral.integral_add hi1 hi2,
      ← intervalIntegral.integral_add (hi1.add hi2) h3,
      ← intervalIntegral.integral_sub ((hi1.add hi2).add h3) h5,
      ← intervalIntegral.integral_sub (((hi1.add hi2).add h3).sub h5) h6,
      ← intervalIntegral.integral_sub ((((hi1.add hi2).add h3).sub h5).sub h6) h7]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [log2Poly_def]
    ring
  calc
    (-1 : ℝ) ^ (n - 1) * ((2 * n - 1)! : ℝ) *
        ((1 / ((2 * n - 1)! : ℝ)) * I1 +
         (1 / ((2 * n - 1)! : ℝ)) * I2 +
         (1 / 2) * ((1 / ((2 * n - 1)! : ℝ)) * I3) -
         (1 / 4) * ((1 / ((2 * n - 1)! : ℝ)) * I5) -
         (1 / 4) * ((1 / ((2 * n - 1)! : ℝ)) * I6) -
         (1 / 8) * ((1 / ((2 * n - 1)! : ℝ)) * I7))
        = (-1 : ℝ) ^ (n - 1) *
            (I1 + I2 + (1 / 2) * I3 - (1 / 4) * I5 - (1 / 4) * I6 - (1 / 8) * I7) := by
          field_simp [hfac_ne]
    _ = (-1 : ℝ) ^ (n - 1) *
          ∫ u in (0 : ℝ)..1,
            (1 - u) ^ (2 * n - 1) * (log2Poly u / (1 - u ^ 8 / 16)) := by
          rw [hcomb]

/-- Rational reduction of `log2BBPSum n` to the Section 4 remainder integral
`(-1)^(n - 1) * ∫ u in 0..1, (1 - u)^(2n - 1) * (2 / (u² - 2u + 2))` (Section 4, L169–171). -/
theorem log2BBPSum_eq_remainder_integral {n : ℕ} (hn : 1 ≤ n) :
    log2BBPSum n =
      (-1 : ℝ) ^ (n - 1) *
        ∫ u in (0 : ℝ)..1, (1 - u) ^ (2 * n - 1) * (2 / (u ^ 2 - 2 * u + 2)) := by
  rw [log2BBPSum_eq_integral hn]
  congr 1
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  rw [log2Poly_div_eq_of_mem_Icc hu]

/-- **Theorem 4.1**: For every integer `n ≥ 1`, the tail `R'ₙ` of the
alternating harmonic series for `log 2` equals the base-16 BBP-type sum `log2BBPSum n`. -/
theorem log2Remainder_eq_bbpSum {n : ℕ} (hn : 1 ≤ n) :
    log2Remainder n = log2BBPSum n := by
  rw [log2BBPSum_eq_remainder_integral hn,
    integral_one_sub_pow_mul_two_div_sq_eq_log2Remainder hn]
  have hsq : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1) = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    log2Remainder n = 1 * log2Remainder n := (one_mul _).symm
    _ = ((-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1)) * log2Remainder n := by rw [hsq]
    _ = (-1 : ℝ) ^ (n - 1) * ((-1 : ℝ) ^ (n - 1) * log2Remainder n) := by ring

/-- Explicit expanded statement of **Theorem 4.1** for every `1 ≤ n`. -/
theorem log2Remainder_eq_tsum {n : ℕ} (hn : 1 ≤ n) :
    log2Remainder n =
      (-1 : ℝ) ^ (n - 1) * ((2 * n - 1)! : ℝ) *
        ∑' k : ℕ, (1 / (16 : ℝ) ^ k) *
          (1 / (((8 * k + 1).ascFactorial (2 * n) : ℕ) : ℝ) +
           1 / (((8 * k + 2).ascFactorial (2 * n) : ℕ) : ℝ) +
           1 / (2 * (((8 * k + 3).ascFactorial (2 * n) : ℕ) : ℝ)) -
           1 / (4 * (((8 * k + 5).ascFactorial (2 * n) : ℕ) : ℝ)) -
           1 / (4 * (((8 * k + 6).ascFactorial (2 * n) : ℕ) : ℝ)) -
           1 / (8 * (((8 * k + 7).ascFactorial (2 * n) : ℕ) : ℝ))) := by
  simpa only [log2BBPSum_def, log2BBPTerm_def] using log2Remainder_eq_bbpSum hn

/-- `HasSum` witness for **Theorem 4.1**, certifying unconditional convergence
of the base-16 BBP-type series to `log2Remainder n` for every `1 ≤ n`. -/
theorem hasSum_log2Remainder {n : ℕ} (hn : 1 ≤ n) :
    HasSum
      (fun k : ℕ ↦ (-1 : ℝ) ^ (n - 1) * ((2 * n - 1)! : ℝ) * log2BBPTerm n k)
      (log2Remainder n) := by
  rw [log2Remainder_eq_bbpSum hn, log2BBPSum_def]
  exact (summable_log2BBPTerm n).hasSum.mul_left _

/-- **Example for `n = 1` (Section 4, L179–184)**: explicit BBP-type formula for `log 2`. -/
theorem log_two_eq_bbp :
    Real.log 2 =
      ∑' k : ℕ, (1 / (16 : ℝ) ^ k) *
        (1 / ((8 * (k : ℝ) + 1) * (8 * (k : ℝ) + 2)) +
         1 / ((8 * (k : ℝ) + 2) * (8 * (k : ℝ) + 3)) +
         1 / (2 * ((8 * (k : ℝ) + 3) * (8 * (k : ℝ) + 4))) -
         1 / (4 * ((8 * (k : ℝ) + 5) * (8 * (k : ℝ) + 6))) -
         1 / (4 * ((8 * (k : ℝ) + 6) * (8 * (k : ℝ) + 7))) -
         1 / (8 * ((8 * (k : ℝ) + 7) * (8 * (k : ℝ) + 8)))) := by
  have h1 := log2Remainder_eq_bbpSum (n := 1) le_rfl
  rw [log2Remainder_one, log2BBPSum_def] at h1
  simp_rw [log2BBPTerm_one] at h1
  simpa [Nat.factorial] using h1

/-! ### 3. Section 5 Perspectives: Digamma Equivalence and Rational Linear Forms -/

/-- Structural equivalence of the BBP-type remainder formula with an evaluation of the analytic
digamma difference `digammaQuarterDiff (2 * n) = ψ((2n + 3)/4) - ψ((2n + 1)/4)` (Section 5,
L188–189). -/
theorem digammaQuarterDiff_two_mul_eq_bbp {n : ℕ} (hn : 1 ≤ n) :
    digammaQuarterDiff (2 * (n : ℂ)) = ((-1 : ℂ) ^ n * 4) * (leibnizBBPSum n : ℂ) := by
  have h := four_mul_leibnizRemainder_eq_digammaQuarterDiff n
  rw [leibnizRemainder_eq_bbpSum hn] at h
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    digammaQuarterDiff (2 * (n : ℂ))
        = 1 * digammaQuarterDiff (2 * (n : ℂ)) := (one_mul _).symm
    _ = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * digammaQuarterDiff (2 * (n : ℂ)) := by rw [hsq]
    _ = (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * digammaQuarterDiff (2 * (n : ℂ))) := by ring
    _ = (-1 : ℂ) ^ n * (4 * (leibnizBBPSum n : ℂ)) := by rw [← h]
    _ = ((-1 : ℂ) ^ n * 4) * (leibnizBBPSum n : ℂ) := by ring

private lemma leibnizPartialSum_rat (m : ℕ) :
    ∃ q : ℚ, (q : ℝ) = leibnizPartialSum m := by
  refine ⟨∑ k ∈ Finset.range m, (-1 : ℚ) ^ k / (2 * (k : ℚ) + 1), ?_⟩
  rw [leibnizPartialSum_def]
  push_cast
  rfl

private lemma intervalIntegrable_aeval_sq_mul_pow_div (n : ℕ) (R : Polynomial ℚ) :
    IntervalIntegrable
      (fun x : ℝ ↦ (Polynomial.aeval (x ^ 2) R : ℝ) * (x ^ (2 * n) / (1 + x ^ 2)))
      MeasureTheory.volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  have hpoly : Continuous (fun x : ℝ ↦ (Polynomial.aeval (x ^ 2) R : ℝ)) := by
    have hmap : (fun x : ℝ ↦ (Polynomial.aeval (x ^ 2) R : ℝ)) =
        fun x : ℝ ↦ (R.map (algebraMap ℚ ℝ)).eval (x ^ 2) := by
      ext x
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rw [hmap]
    exact (R.map (algebraMap ℚ ℝ)).continuous.comp (continuous_pow 2)
  exact hpoly.continuousOn.mul
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun x _ ↦ by positivity)

/-- Rational linear forms in `π` and `1` (Section 5, L190): for any `n : ℕ` and any rational
polynomial `R : Polynomial ℚ` (defining `Q(1 - x) = R(x²)`), the integral
`∫ x in 0..1, R(x²) * x^(2n) / (1 + x²)` equals `A * π + B` for some `A, B : ℚ`. -/
theorem exists_rat_linear_form_integral_even_poly (n : ℕ) (R : Polynomial ℚ) :
    ∃ A B : ℚ,
      ∫ x in (0 : ℝ)..1,
        (Polynomial.aeval (x ^ 2) R : ℝ) * (x ^ (2 * n) / (1 + x ^ 2)) =
          (A : ℝ) * Real.pi + (B : ℝ) := by
  induction R using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rcases ihp with ⟨Ap, Bp, hp⟩
    rcases ihq with ⟨Aq, Bq, hq⟩
    refine ⟨Ap + Aq, Bp + Bq, ?_⟩
    have hfn :
        (fun x : ℝ ↦ (Polynomial.aeval (x ^ 2) (p + q) : ℝ) * (x ^ (2 * n) / (1 + x ^ 2))) =
        fun x : ℝ ↦
          (Polynomial.aeval (x ^ 2) p : ℝ) * (x ^ (2 * n) / (1 + x ^ 2)) +
            (Polynomial.aeval (x ^ 2) q : ℝ) * (x ^ (2 * n) / (1 + x ^ 2)) := by
      ext x
      rw [map_add, add_mul]
    rw [hfn, intervalIntegral.integral_add
      (intervalIntegrable_aeval_sq_mul_pow_div n p)
      (intervalIntegrable_aeval_sq_mul_pow_div n q), hp, hq]
    push_cast
    ring
  | monomial k c =>
    rcases leibnizPartialSum_rat (n + k) with ⟨s, hs⟩
    refine ⟨c * (-1 : ℚ) ^ (n + k) / 4, -(c * (-1 : ℚ) ^ (n + k) * s), ?_⟩
    have hfn :
        (fun x : ℝ ↦
          (Polynomial.aeval (x ^ 2) (Polynomial.monomial k c) : ℝ) *
            (x ^ (2 * n) / (1 + x ^ 2))) =
        fun x : ℝ ↦ (c : ℝ) * (x ^ (2 * (n + k)) / (1 + x ^ 2)) := by
      ext x
      rw [Polynomial.aeval_monomial, eq_ratCast, ← pow_mul]
      rw [show 2 * (n + k) = 2 * k + 2 * n by ring, pow_add]
      ring
    rw [hfn, intervalIntegral.integral_const_mul,
      integral_pow_div_one_add_sq_eq_leibnizRemainder (n + k), leibnizRemainder_def, ← hs]
    push_cast
    ring

end Papers.arxiv_2507_20428
