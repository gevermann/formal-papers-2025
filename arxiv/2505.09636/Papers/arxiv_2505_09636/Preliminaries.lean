module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, "Three
   combinatorial sums involving central binomial coefficients", arXiv:2505.09636,
   https://arxiv.org/abs/2505.09636. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import PaperLib.NumberTheory.Harmonic.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Sum

/-!
# Preliminaries for Combinatorial Sums Involving Central Binomial Coefficients

This module formalizes the foundational sequences, rational combinatorial identities, Bataille
polynomials, and complex analytic continuation of harmonic numbers used in the paper *Three
combinatorial sums involving central binomial coefficients* (`arXiv:2505.09636`).

## Main declarations

* `Papers.arxiv_2505_09636.oddHarmonic`: odd harmonic numbers $O_n = \sum_{m=0}^{n-1} (2m+1)^{-1}$
  in `ℚ`, with parity identity `oddHarmonic_eq_harmonic_two_mul_sub_half` and coercion
  `oddHarmonic_coe_real` to `Harmonic.oddHarmonic`.
* `Papers.arxiv_2505_09636.centralBinomWeight`: normalized central binomial coefficients
  $w_k = 4^{-k}\binom{2k}{k}$ in `ℚ`, with positivity, recurrences, and coercion
  `centralBinomWeight_coe_real` to `Real.centralBinomHalf`.
* `Papers.arxiv_2505_09636.sumS`, `Papers.arxiv_2505_09636.sumSO`,
  `Papers.arxiv_2505_09636.sumSH`, `Papers.arxiv_2505_09636.sumS2H`: the weighted central
  binomial power sums $S_r(n)$, $S_r^O(n)$, $S_r^H(n)$, and $S_r^{2H}(n)$, together with
  `sumS2H_eq_sumSO_add_half_sumSH`.
* `Papers.arxiv_2505_09636.sum_centralBinomWeight_div_one_sub_two_mul`,
  `Papers.arxiv_2505_09636.sum_neg_one_pow_choose_div_add`,
  `Papers.arxiv_2505_09636.binomial_inversion`,
  `Papers.arxiv_2505_09636.sum_neg_one_pow_choose_inv_centralBinomWeight`: Riordan's identity,
  partial-fraction alternating binomial sum, binomial inversion, and its dual identity.
* `Papers.arxiv_2505_09636.sumS_zero`, `Papers.arxiv_2505_09636.sumS_rec`,
  `Papers.arxiv_2505_09636.sumS_one`, `Papers.arxiv_2505_09636.sumS_two`,
  `Papers.arxiv_2505_09636.sumS_three`, `Papers.arxiv_2505_09636.bataillePoly`,
  `Papers.arxiv_2505_09636.bataillePoly_natDegree`,
  `Papers.arxiv_2505_09636.sumS_eq_mul_bataillePoly`,
  `Papers.arxiv_2505_09636.sumSO_zero`: recursion and polynomial factorization for $S_r(n)$ and
  the base case $S_0^O(n)$.
* `Papers.arxiv_2505_09636.harmonicExt`: analytic continuation
  $H_z = \psi(z + 1) + \gamma$ on `ℂ`, with shift identities and half-integer evaluations in terms
  of `oddHarmonic` and `Complex.log 2`.

## Source correspondence

* `main.tex`, Section 1:
  `oddHarmonic`, `centralBinomWeight`, `sumS`, `sumSO`, `sumSH`, `sumS2H`,
  `sum_centralBinomWeight_div_one_sub_two_mul`, `sum_neg_one_pow_choose_inv_centralBinomWeight`,
  `sumS_zero`, `sumS_rec`, `sumS_one`, `sumS_two`, `sumS_three`, `bataillePoly`,
  `bataillePoly_natDegree`, `sumS_eq_mul_bataillePoly`, `sumSO_zero`.
* `main.tex`, Sections 2–3:
  `centralBinomWeight_eq_two_mul_succ_mul_sub`, `sumS2H_eq_sumSO_add_half_sumSH`.
* `main.tex`, Section 4:
  `harmonicExt` and its shift and half-integer evaluation lemmas.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_09636

open Finset

/-! ### Odd Harmonic Numbers and Normalized Central Binomial Weights -/

/-- The `n`-th odd harmonic number `O_n = ∑_{m=0}^{n-1} (2m + 1)⁻¹` in `ℚ`. -/
def oddHarmonic (n : ℕ) : ℚ :=
  ∑ m ∈ Finset.range n, (2 * (m : ℚ) + 1)⁻¹

/-- Definitional unfolding of `oddHarmonic`. -/
lemma oddHarmonic_def (n : ℕ) :
    oddHarmonic n = ∑ m ∈ Finset.range n, (2 * (m : ℚ) + 1)⁻¹ := rfl

/-- At `n = 0`, `oddHarmonic 0 = 0`. -/
@[simp]
lemma oddHarmonic_zero : oddHarmonic 0 = 0 := by
  simp [oddHarmonic_def]

/-- Step recurrence `oddHarmonic (n + 1) = oddHarmonic n + (2 * n + 1)⁻¹`. -/
lemma oddHarmonic_succ (n : ℕ) :
    oddHarmonic (n + 1) = oddHarmonic n + (2 * (n : ℚ) + 1)⁻¹ :=
  Finset.sum_range_succ _ n

/-- At `n = 1`, `oddHarmonic 1 = 1`. -/
@[simp]
lemma oddHarmonic_one : oddHarmonic 1 = 1 := by
  simp [oddHarmonic_succ]

/-- One-based `Finset.Icc` representation `oddHarmonic n = ∑ m ∈ Icc 1 n, (2 * m - 1)⁻¹`. -/
theorem oddHarmonic_eq_sum_Icc (n : ℕ) :
    oddHarmonic n = ∑ m ∈ Finset.Icc 1 n, (2 * (m : ℚ) - 1)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [oddHarmonic_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    congr 2; push_cast; ring

/-- Parity identity `oddHarmonic n = harmonic (2 * n) - (1 / 2) * harmonic n`. -/
theorem oddHarmonic_eq_harmonic_two_mul_sub_half (n : ℕ) :
    oddHarmonic n = harmonic (2 * n) - (1 / 2 : ℚ) * harmonic n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, harmonic_succ (2 * n + 1),
      harmonic_succ (2 * n), harmonic_succ n, oddHarmonic_succ, ih]
    push_cast
    have hn : (n : ℚ) + 1 ≠ 0 := by positivity
    have hn2 : 2 * (n : ℚ) + 2 ≠ 0 := by positivity
    field_simp [hn, hn2]; ring

/-- Coercion bridge identifying `oddHarmonic n : ℝ` with `Harmonic.oddHarmonic n 1`. -/
theorem oddHarmonic_coe_real (n : ℕ) :
    ((oddHarmonic n : ℚ) : ℝ) = Harmonic.oddHarmonic n 1 := by
  rw [oddHarmonic_def, Harmonic.oddHarmonic_eq_sum_range, Rat.cast_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Rat.cast_inv, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one,
    Real.rpow_neg_one]

/-- The normalized central binomial coefficient `w_k = (2k choose k) / 4 ^ k` in `ℚ`. -/
def centralBinomWeight (k : ℕ) : ℚ :=
  (Nat.centralBinom k : ℚ) / 4 ^ k

/-- Definitional unfolding of `centralBinomWeight`. -/
lemma centralBinomWeight_def (k : ℕ) :
    centralBinomWeight k = (Nat.centralBinom k : ℚ) / 4 ^ k := rfl

/-- At `k = 0`, `centralBinomWeight 0 = 1`. -/
@[simp]
lemma centralBinomWeight_zero : centralBinomWeight 0 = 1 := by
  simp [centralBinomWeight_def]

/-- Every `centralBinomWeight k` is strictly positive in `ℚ`. -/
lemma centralBinomWeight_pos (k : ℕ) : 0 < centralBinomWeight k := by
  rw [centralBinomWeight_def]
  have hk : (0 : ℚ) < Nat.centralBinom k := Nat.cast_pos.mpr (Nat.centralBinom_pos k)
  positivity

/-- Every `centralBinomWeight k` is nonzero in `ℚ`. -/
lemma centralBinomWeight_ne_zero (k : ℕ) : centralBinomWeight k ≠ 0 :=
  (centralBinomWeight_pos k).ne'

/-- Linear recurrence `2 * (k + 1) * w_{k+1} = (2 * k + 1) * w_k`. -/
theorem two_mul_succ_mul_centralBinomWeight_succ (k : ℕ) :
    2 * ((k : ℚ) + 1) * centralBinomWeight (k + 1) =
      (2 * (k : ℚ) + 1) * centralBinomWeight k := by
  rw [centralBinomWeight_def, centralBinomWeight_def, pow_succ']
  have h := congr_arg (Nat.cast : ℕ → ℚ) (Nat.succ_mul_centralBinom_succ k)
  push_cast at h
  have h4 : (4 : ℚ) ^ k ≠ 0 := by positivity
  field_simp [h4]; linear_combination 2 * h

/-- Telescoping difference identity `w_k = 2 * (k + 1) * (w_k - w_{k+1})`. -/
theorem centralBinomWeight_eq_two_mul_succ_mul_sub (k : ℕ) :
    centralBinomWeight k =
      2 * ((k : ℚ) + 1) * (centralBinomWeight k - centralBinomWeight (k + 1)) := by
  rw [mul_sub, two_mul_succ_mul_centralBinomWeight_succ]; ring

/-- Coercion bridge identifying `centralBinomWeight k : ℝ` with `Real.centralBinomHalf k`. -/
theorem centralBinomWeight_coe_real (k : ℕ) :
    (centralBinomWeight k : ℝ) = Real.centralBinomHalf k := by
  rw [centralBinomWeight_def, Real.centralBinomHalf_def]; push_cast; rfl

/-! ### Central Binomial Power Sums -/

/-- Weighted central binomial power sum `S_r(n) = ∑_{k=0}^n k^r w_k` in `ℚ`. -/
def sumS (r n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ r * centralBinomWeight k

/-- Definitional unfolding of `sumS`. -/
lemma sumS_def (r n : ℕ) :
    sumS r n = ∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ r * centralBinomWeight k := rfl

/-- At `r = 0`, `sumS 0 n = ∑ k ∈ range (n + 1), centralBinomWeight k`. -/
lemma sumS_zero_left (n : ℕ) :
    sumS 0 n = ∑ k ∈ Finset.range (n + 1), centralBinomWeight k := by simp [sumS_def]

/-- At `n = 0`, `sumS r 0 = (0 : ℚ) ^ r`. -/
@[simp]
lemma sumS_zero_right (r : ℕ) : sumS r 0 = (0 : ℚ) ^ r := by simp [sumS_def]

/-- Right successor recurrence for `sumS`. -/
lemma sumS_succ_right (r n : ℕ) :
    sumS r (n + 1) = sumS r n + ((n : ℚ) + 1) ^ r * centralBinomWeight (n + 1) := by
  rw [sumS_def, Finset.sum_range_succ, ← sumS_def]; push_cast; rfl

/-- Weighted central binomial odd-harmonic sum `S_r^O(n) = ∑_{k=0}^n k^r w_k O_k` in `ℚ`. -/
def sumSO (r n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ r * centralBinomWeight k * oddHarmonic k

/-- Definitional unfolding of `sumSO`. -/
lemma sumSO_def (r n : ℕ) :
    sumSO r n = ∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ r * centralBinomWeight k * oddHarmonic k :=
  rfl

/-- At `r = 0`, `sumSO 0 n = ∑ k ∈ range (n + 1), centralBinomWeight k * oddHarmonic k`. -/
lemma sumSO_zero_left (n : ℕ) :
    sumSO 0 n = ∑ k ∈ Finset.range (n + 1), centralBinomWeight k * oddHarmonic k := by
  simp [sumSO_def]

/-- At `n = 0`, `sumSO r 0 = 0`. -/
@[simp]
lemma sumSO_zero_right (r : ℕ) : sumSO r 0 = 0 := by simp [sumSO_def]

/-- Right successor recurrence for `sumSO`. -/
lemma sumSO_succ_right (r n : ℕ) :
    sumSO r (n + 1) =
      sumSO r n + ((n : ℚ) + 1) ^ r * centralBinomWeight (n + 1) * oddHarmonic (n + 1) := by
  rw [sumSO_def, Finset.sum_range_succ, ← sumSO_def]; push_cast; rfl

/-- Weighted central binomial harmonic sum `S_r^H(n) = ∑_{k=0}^n k^r w_k H_k` in `ℚ`. -/
def sumSH (r n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ r * centralBinomWeight k * harmonic k

/-- Definitional unfolding of `sumSH`. -/
lemma sumSH_def (r n : ℕ) :
    sumSH r n = ∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ r * centralBinomWeight k * harmonic k := rfl

/-- At `r = 0`, `sumSH 0 n = ∑ k ∈ range (n + 1), centralBinomWeight k * harmonic k`. -/
lemma sumSH_zero_left (n : ℕ) :
    sumSH 0 n = ∑ k ∈ Finset.range (n + 1), centralBinomWeight k * harmonic k := by
  simp [sumSH_def]

/-- At `n = 0`, `sumSH r 0 = 0`. -/
@[simp]
lemma sumSH_zero_right (r : ℕ) : sumSH r 0 = 0 := by simp [sumSH_def]

/-- Right successor recurrence for `sumSH`. -/
lemma sumSH_succ_right (r n : ℕ) :
    sumSH r (n + 1) =
      sumSH r n + ((n : ℚ) + 1) ^ r * centralBinomWeight (n + 1) * harmonic (n + 1) := by
  rw [sumSH_def, Finset.sum_range_succ, ← sumSH_def]; push_cast; rfl

/-- Weighted central binomial even-harmonic sum `S_r^{2H}(n) = ∑_{k=0}^n k^r w_k H_{2k}` in `ℚ`. -/
def sumS2H (r n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ r * centralBinomWeight k * harmonic (2 * k)

/-- Definitional unfolding of `sumS2H`. -/
lemma sumS2H_def (r n : ℕ) :
    sumS2H r n =
      ∑ k ∈ Finset.range (n + 1), (k : ℚ) ^ r * centralBinomWeight k * harmonic (2 * k) := rfl

/-- At `r = 0`, `sumS2H 0 n = ∑ k ∈ range (n + 1), centralBinomWeight k * harmonic (2 * k)`. -/
lemma sumS2H_zero_left (n : ℕ) :
    sumS2H 0 n = ∑ k ∈ Finset.range (n + 1), centralBinomWeight k * harmonic (2 * k) := by
  simp [sumS2H_def]

/-- At `n = 0`, `sumS2H r 0 = 0`. -/
@[simp]
lemma sumS2H_zero_right (r : ℕ) : sumS2H r 0 = 0 := by simp [sumS2H_def]

/-- Right successor recurrence for `sumS2H`. -/
lemma sumS2H_succ_right (r n : ℕ) :
    sumS2H r (n + 1) =
      sumS2H r n + ((n : ℚ) + 1) ^ r * centralBinomWeight (n + 1) * harmonic (2 * (n + 1)) := by
  rw [sumS2H_def, Finset.sum_range_succ, ← sumS2H_def]; push_cast; rfl

/-- Bridge relation `S_r^{2H}(n) = S_r^O(n) + (1 / 2) * S_r^H(n)`. -/
theorem sumS2H_eq_sumSO_add_half_sumSH (r n : ℕ) :
    sumS2H r n = sumSO r n + (1 / 2 : ℚ) * sumSH r n := by
  rw [sumS2H_def, sumSO_def, sumSH_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : harmonic (2 * k) = oddHarmonic k + (1 / 2 : ℚ) * harmonic k := by
    rw [oddHarmonic_eq_harmonic_two_mul_sub_half]; ring
  rw [hk]; ring

/-! ### Rational Identities from Section 1 -/

/-- Riordan's central binomial sum `∑_{k=0}^n w_k / (1 - 2k) = w_n`. -/
theorem sum_centralBinomWeight_div_one_sub_two_mul (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), centralBinomWeight k * (1 - 2 * (k : ℚ))⁻¹ =
      centralBinomWeight n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hrec := two_mul_succ_mul_centralBinomWeight_succ n
    have hpos : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
    have hden : (1 - 2 * ((n + 1 : ℕ) : ℚ)) = -(2 * (n : ℚ) + 1) := by push_cast; ring
    have hwn : centralBinomWeight n =
        2 * ((n : ℚ) + 1) / (2 * (n : ℚ) + 1) * centralBinomWeight (n + 1) := by
      field_simp [hpos]; linarith
    rw [hden, hwn]; field_simp [hpos]; ring

private lemma alternating_choose_div_add_step {K : Type*} [Field K] (m : ℕ) (y : K) :
    ∑ k ∈ Finset.range (m + 2), (-1 : K) ^ k * ((m + 1).choose k : K) * (y + k)⁻¹ =
      (∑ k ∈ Finset.range (m + 1), (-1 : K) ^ k * (m.choose k : K) * (y + k)⁻¹) -
        ∑ k ∈ Finset.range (m + 1), (-1 : K) ^ k * (m.choose k : K) * (y + 1 + k)⁻¹ := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ' (n := m),
    Finset.sum_range_succ (n := m)]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_zero, Nat.cast_one, pow_zero,
    one_mul, mul_one, add_zero]
  have hmiddle :
      ∑ k ∈ Finset.range m,
          (-1 : K) ^ (k + 1) * ((m + 1).choose (k + 1) : K) * (y + ((k + 1 : ℕ) : K))⁻¹ =
        (∑ k ∈ Finset.range m,
            (-1 : K) ^ (k + 1) * (m.choose (k + 1) : K) * (y + ((k + 1 : ℕ) : K))⁻¹) -
          ∑ k ∈ Finset.range m,
            (-1 : K) ^ k * (m.choose k : K) * (y + 1 + (k : K))⁻¹ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show y + ((k + 1 : ℕ) : K) = y + 1 + (k : K) by push_cast; ring,
      Nat.choose_succ_succ, Nat.cast_add, pow_succ]; ring
  rw [hmiddle, show y + ((m + 1 : ℕ) : K) = y + 1 + (m : K) by push_cast; ring]; ring

/-- Alternating binomial reciprocal identity
`∑_{k=0}^n (-1)^k C(n, k) (x + k)⁻¹ = n! / ∏_{j=0}^n (x + j)` whenever `x + j ≠ 0` for
`0 ≤ j ≤ n`. -/
theorem sum_neg_one_pow_choose_div_add {K : Type*} [Field K] [CharZero K] (n : ℕ) {x : K}
    (hx : ∀ j ≤ n, x + j ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * (n.choose k : K) * (x + k)⁻¹ =
      (n.factorial : K) / ∏ j ∈ Finset.range (n + 1), (x + j) := by
  revert x
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have hx0 : ∀ j ≤ n, x + j ≠ 0 := fun j hj ↦ hx j (Nat.le_succ_of_le hj)
    have hx1 : ∀ j ≤ n, (x + 1) + j ≠ 0 := fun j hj ↦ by
      simpa [add_assoc, Nat.cast_add, add_comm (1 : K)] using hx (j + 1) (Nat.succ_le_succ hj)
    rw [alternating_choose_div_add_step, ih hx0, ih hx1]
    have hsplit0 : ∏ j ∈ Finset.range (n + 1), (x + j) =
        x * ∏ j ∈ Finset.range n, (x + 1 + j) := by
      rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_comm]
      exact congrArg (x * ·) (Finset.prod_congr rfl fun j _ ↦ by push_cast; ring)
    have hsplit1 : ∏ j ∈ Finset.range (n + 1), (x + 1 + j) =
        (∏ j ∈ Finset.range n, (x + 1 + j)) * (x + 1 + (n : K)) :=
      Finset.prod_range_succ (fun j ↦ x + 1 + (j : K)) n
    have hsplit2 : ∏ j ∈ Finset.range (n + 2), (x + j) =
        x * (∏ j ∈ Finset.range n, (x + 1 + j)) * (x + 1 + (n : K)) := by
      rw [Finset.prod_range_succ, hsplit0,
        show x + ((n + 1 : ℕ) : K) = x + 1 + (n : K) by push_cast; ring]
    have hx_ne : x ≠ 0 := by simpa using hx 0 (Nat.zero_le _)
    have hxn_ne : x + 1 + (n : K) ≠ 0 := by
      simpa [add_assoc, add_comm (1 : K)] using hx (n + 1) le_rfl
    have hP_ne : (∏ j ∈ Finset.range n, (x + 1 + j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hx1 j (Nat.le_of_lt (Finset.mem_range.mp hj))
    rw [hsplit0, hsplit1, hsplit2, Nat.factorial_succ]
    push_cast; field_simp [hx_ne, hxn_ne, hP_ne]; ring

/-- The binomial transform on `ℕ → G` for an additive commutative group `G` is an involution. -/
theorem binomial_involution {G : Type*} [AddCommGroup G] (f : ℕ → G) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ k * (n.choose k : ℤ)) •
        (∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ j * (k.choose j : ℤ)) • f j) = f n := by
  have hexpand (k : ℕ) (hk : k ≤ n) :
      ∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ j * (k.choose j : ℤ)) • f j =
        ∑ j ∈ Finset.range (n + 1), ((-1 : ℤ) ^ j * (k.choose j : ℤ)) • f j := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk))]
    intro j _ hjk
    have hlt : k < j := by simp only [Finset.mem_range, not_lt] at hjk; exact hjk
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_smul]
  have h1 :
      ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ k * (n.choose k : ℤ)) •
          (∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ j * (k.choose j : ℤ)) • f j) =
        ∑ j ∈ Finset.range (n + 1),
          (∑ k ∈ Finset.range (n + 1),
            ((-1 : ℤ) ^ k * (n.choose k : ℤ) * ((-1 : ℤ) ^ j * (k.choose j : ℤ)))) • f j := by
    trans ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ k * (n.choose k : ℤ)) •
        (∑ j ∈ Finset.range (n + 1), ((-1 : ℤ) ^ j * (k.choose j : ℤ)) • f j)
    · exact Finset.sum_congr rfl fun k hk ↦ by
        rw [hexpand k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    · simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_smul.symm
  rw [h1]
  trans ∑ j ∈ Finset.range (n + 1), ((if j = n then (1 : ℤ) else 0) • f j)
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    congr 1
    have hsub :
        ∑ k ∈ Finset.range (n + 1),
            ((-1 : ℤ) ^ k * (n.choose k : ℤ) * ((-1 : ℤ) ^ j * (k.choose j : ℤ))) =
          ∑ k ∈ Finset.Ico j (n + 1),
            ((-1 : ℤ) ^ k * (n.choose k : ℤ) * ((-1 : ℤ) ^ j * (k.choose j : ℤ))) := by
      symm
      refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
        fun k hk hkj ↦ ?_
      have hkj' : k < j := by
        by_contra h; exact hkj (Finset.mem_Ico.mpr ⟨Nat.not_lt.mp h, Finset.mem_range.mp hk⟩)
      rw [Nat.choose_eq_zero_of_lt hkj', Nat.cast_zero, mul_zero, mul_zero]
    have hIco : Finset.Ico j (n + 1) = Finset.Ico (0 + j) (n - j + 1 + j) := by congr 1 <;> omega
    have hrange : Finset.Ico 0 (n - j + 1) = Finset.range (n - j + 1) := by
      rw [Finset.range_eq_Ico]
    rw [hsub, hIco, ← Finset.sum_Ico_add' _ 0 (n - j + 1) j, hrange]
    have hfactor :
        ∑ m ∈ Finset.range (n - j + 1),
            (-1 : ℤ) ^ (m + j) * (n.choose (m + j) : ℤ) *
              ((-1 : ℤ) ^ j * ((m + j).choose j : ℤ)) =
          (n.choose j : ℤ) *
            ∑ m ∈ Finset.range (n - j + 1), ((-1 : ℤ) ^ m * ((n - j).choose m : ℤ) : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hmul := Nat.choose_mul (n := n) (k := m + j) (s := j) (by omega)
      rw [show m + j - j = m by omega] at hmul
      have hmulz : (n.choose (m + j) : ℤ) * ((m + j).choose j : ℤ) =
          (n.choose j : ℤ) * ((n - j).choose m : ℤ) := by exact_mod_cast hmul
      have hpow : (-1 : ℤ) ^ (m + j) * (-1 : ℤ) ^ j = (-1 : ℤ) ^ m := by
        rw [pow_add, mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
      calc
        (-1 : ℤ) ^ (m + j) * (n.choose (m + j) : ℤ) * ((-1 : ℤ) ^ j * ((m + j).choose j : ℤ))
          = ((-1 : ℤ) ^ (m + j) * (-1 : ℤ) ^ j) *
              ((n.choose (m + j) : ℤ) * ((m + j).choose j : ℤ)) := by ring
        _ = (n.choose j : ℤ) * ((-1 : ℤ) ^ m * ((n - j).choose m : ℤ)) := by
            rw [hpow, hmulz]; ring
    rw [hfactor, Int.alternating_sum_range_choose]
    by_cases hjeq : j = n
    · subst hjeq; simp
    · simp [show n - j ≠ 0 by omega, hjeq]
  · simp

/-- Binomial inversion equivalence for functions `ℕ → G` into an additive commutative group. -/
theorem binomial_inversion {G : Type*} [AddCommGroup G] (f g : ℕ → G) :
    (∀ n, g n = ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ k * (n.choose k : ℤ)) • f k) ↔
      (∀ n, f n = ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ k * (n.choose k : ℤ)) • g k) := by
  have hdir : ∀ a b : ℕ → G,
      (∀ n, b n = ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ k * (n.choose k : ℤ)) • a k) →
      ∀ n, a n = ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ k * (n.choose k : ℤ)) • b k := by
    intro a b hb n
    have hb' : ∀ k ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ k * (n.choose k : ℤ)) • b k =
          ((-1 : ℤ) ^ k * (n.choose k : ℤ)) •
            ∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ j * (k.choose j : ℤ)) • a j :=
      fun k _ ↦ by rw [hb k]
    rw [Finset.sum_congr rfl hb', binomial_involution]
  exact ⟨hdir f g, hdir g f⟩

/-- Binomial inversion equivalence for functions `ℕ → R` into a commutative ring. -/
theorem binomial_inversion_ring {R : Type*} [CommRing R] (f g : ℕ → R) :
    (∀ n, g n = ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * f k) ↔
      (∀ n, f n = ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * g k) := by
  have hcast (h : ℕ → R) (n : ℕ) :
      ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ k * (n.choose k : ℤ)) • h k =
        ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * (n.choose k : R) * h k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [zsmul_eq_mul]; push_cast; rfl
  simpa only [hcast] using binomial_inversion f g

private lemma prod_range_neg_half_add (n : ℕ) :
    ∏ j ∈ Finset.range (n + 1), ((-1 / 2 : ℚ) + j) =
      -((n.factorial : ℚ) * (Nat.centralBinom n : ℚ)) / (2 * 4 ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have hrec := congr_arg (Nat.cast : ℕ → ℚ) (Nat.succ_mul_centralBinom_succ n)
    push_cast at hrec
    have h4 : (4 : ℚ) ^ n ≠ 0 := by positivity
    rw [show ((-1 / 2 : ℚ) + ((n + 1 : ℕ) : ℚ)) = (2 * (n : ℚ) + 1) / 2 by push_cast; ring]
    calc
      -((n.factorial : ℚ) * (Nat.centralBinom n : ℚ)) / (2 * 4 ^ n) * ((2 * (n : ℚ) + 1) / 2)
        = -((n.factorial : ℚ) * (2 * (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ))) /
            (2 * (4 ^ n * 4)) := by field_simp [h4]; ring
      _ = -((n.factorial : ℚ) * (((n : ℚ) + 1) * (Nat.centralBinom (n + 1) : ℚ))) /
            (2 * (4 ^ n * 4)) := by rw [← hrec]
      _ = -(((n + 1).factorial : ℚ) * (Nat.centralBinom (n + 1) : ℚ)) / (2 * 4 ^ (n + 1)) := by
          rw [Nat.factorial_succ, pow_succ']; push_cast; ring

/-- Dual counterpart to Riordan's identity:
`∑_{k=0}^n (-1)^k C(n, k) w_k⁻¹ = (1 - 2n)⁻¹`. -/
theorem sum_neg_one_pow_choose_inv_centralBinomWeight (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * (n.choose k : ℚ) * (centralBinomWeight k)⁻¹ =
      (1 - 2 * (n : ℚ))⁻¹ := by
  have hfwd : ∀ m : ℕ, (centralBinomWeight m)⁻¹ =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℚ) ^ k * (m.choose k : ℚ) * (1 - 2 * (k : ℚ))⁻¹ := by
    intro m
    have hm : ∀ j ≤ m, (-1 / 2 : ℚ) + j ≠ 0 := fun j _ hj ↦ by
      have hj' : (2 * j : ℤ) = 1 := by exact_mod_cast (by linarith : 2 * (j : ℚ) = 1)
      omega
    have hsum := sum_neg_one_pow_choose_div_add m hm
    rw [prod_range_neg_half_add] at hsum
    have hmul := congr_arg (fun t : ℚ ↦ (-1 / 2 : ℚ) * t) hsum
    rw [Finset.mul_sum] at hmul
    have hlhs :
        ∑ k ∈ Finset.range (m + 1),
            (-1 / 2 : ℚ) * ((-1 : ℚ) ^ k * (m.choose k : ℚ) * ((-1 / 2 : ℚ) + k)⁻¹) =
          ∑ k ∈ Finset.range (m + 1),
            (-1 : ℚ) ^ k * (m.choose k : ℚ) * (1 - 2 * (k : ℚ))⁻¹ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hden2 : (1 - 2 * (k : ℚ)) = -2 * ((-1 / 2 : ℚ) + k) := by ring
      rw [hden2, mul_inv, show (-2 : ℚ)⁻¹ = -1 / 2 by norm_num]
      ring
    have hrhs : (-1 / 2 : ℚ) * ((m.factorial : ℚ) /
        (-((m.factorial : ℚ) * (Nat.centralBinom m : ℚ)) / (2 * 4 ^ m))) =
        (centralBinomWeight m)⁻¹ := by
      rw [centralBinomWeight_def, inv_div]
      have hf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hcb : (Nat.centralBinom m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero m)
      field_simp [hf, hcb]
    rw [hlhs, hrhs] at hmul
    exact hmul.symm
  exact ((binomial_inversion_ring (fun k ↦ (1 - 2 * (k : ℚ))⁻¹)
    (fun k ↦ (centralBinomWeight k)⁻¹)).mp hfwd n).symm

/-! ### Recursions for `sumS`, Bataille Polynomials, and `sumSO 0` -/

/-- Closed form `S_0(n) = (2n + 1) w_n`. -/
theorem sumS_zero (n : ℕ) : sumS 0 n = (2 * (n : ℚ) + 1) * centralBinomWeight n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sumS_succ_right, ih, pow_zero, one_mul]
    have hrec := two_mul_succ_mul_centralBinomWeight_succ n
    push_cast; linarith

/-- Summation by parts for backward differences:
`∑_{k=0}^n a_{k+1} (w_k - w_{k+1}) = ∑_{k=0}^n (a_{k+1} - a_k) w_k + a_0 w_0 - a_{n+1} w_{n+1}`. -/
theorem sum_range_succ_mul_sub {R : Type*} [CommRing R] (a w : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), a (k + 1) * (w k - w (k + 1)) =
      (∑ k ∈ Finset.range (n + 1), (a (k + 1) - a k) * w k) +
        a 0 * w 0 - a (n + 1) * w (n + 1) := by
  induction n with
  | zero => simp only [zero_add, Finset.sum_range_one]; ring
  | succ n ih => rw [Finset.sum_range_succ _ (n + 1), ih, Finset.sum_range_succ _ (n + 1)]; ring

private lemma diff_mul_sub_one_pow {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    ((k : ℚ) + 1) * (k : ℚ) ^ r - (k : ℚ) * ((k : ℚ) - 1) ^ r =
      ((r : ℚ) + 1) * (k : ℚ) ^ r -
        ∑ j ∈ Finset.Icc 2 r, (r.choose j : ℚ) * (-1 : ℚ) ^ j * (k : ℚ) ^ (r - j + 1) := by
  have hpow : ((k : ℚ) - 1) ^ r =
      ∑ j ∈ Finset.range (r + 1), (-1 : ℚ) ^ j * (k : ℚ) ^ (r - j) * (r.choose j : ℚ) := by
    rw [sub_eq_neg_add, add_pow]
  have hsplit :
      ∑ j ∈ Finset.range (r + 1), (-1 : ℚ) ^ j * (k : ℚ) ^ (r - j) * (r.choose j : ℚ) =
        (k : ℚ) ^ r - (r : ℚ) * (k : ℚ) ^ (r - 1) +
          ∑ j ∈ Finset.Icc 2 r, (-1 : ℚ) ^ j * (k : ℚ) ^ (r - j) * (r.choose j : ℚ) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < r + 1),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < r + 1), Finset.Ico_add_one_right_eq_Icc]
    simp [Nat.choose_one_right]; ring
  rw [hpow, hsplit, mul_add, mul_sub, Finset.mul_sum]
  have hk_pow : (k : ℚ) * ((r : ℚ) * (k : ℚ) ^ (r - 1)) = (r : ℚ) * (k : ℚ) ^ r := by
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hr]
  have hcongr :
      ∑ j ∈ Finset.Icc 2 r, (k : ℚ) * ((-1 : ℚ) ^ j * (k : ℚ) ^ (r - j) * (r.choose j : ℚ)) =
        ∑ j ∈ Finset.Icc 2 r, (r.choose j : ℚ) * (-1 : ℚ) ^ j * (k : ℚ) ^ (r - j + 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (k : ℚ) * ((-1 : ℚ) ^ j * (k : ℚ) ^ (r - j) * (r.choose j : ℚ)) =
        (r.choose j : ℚ) * (-1 : ℚ) ^ j * ((k : ℚ) ^ (r - j) * (k : ℚ)) by ring,
      ← pow_succ (k : ℚ) (r - j)]
  rw [hk_pow, hcongr]; ring

/-- Bataille's recursion for `sumS r n`:
`(2r + 1) S_r(n) = n^r (2n + 1) w_n + 2 ∑_{j=1}^{r-1} C(r, j+1) (-1)^{j+1} S_{r-j}(n)`. -/
theorem sumS_rec (r n : ℕ) :
    (2 * (r : ℚ) + 1) * sumS r n =
      (n : ℚ) ^ r * (2 * (n : ℚ) + 1) * centralBinomWeight n +
        2 * ∑ j ∈ Finset.Icc 1 (r - 1),
          (r.choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1) * sumS (r - j) n := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [sumS_zero]
  let a : ℕ → ℚ := fun k ↦ (k : ℚ) * ((k : ℚ) - 1) ^ r
  have ha0 : a 0 = 0 := by simp [a]
  have ha_succ (k : ℕ) : a (k + 1) = ((k : ℚ) + 1) * (k : ℚ) ^ r := by simp [a]
  have hs_eq : sumS r n =
      2 * ∑ k ∈ Finset.range (n + 1),
        a (k + 1) * (centralBinomWeight k - centralBinomWeight (k + 1)) := by
    rw [sumS_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ha_succ]; nth_rw 1 [centralBinomWeight_eq_two_mul_succ_mul_sub k]; ring
  rw [sum_range_succ_mul_sub a centralBinomWeight n, ha0, zero_mul, add_zero, ha_succ] at hs_eq
  have hsum_diff :
      ∑ k ∈ Finset.range (n + 1), (a (k + 1) - a k) * centralBinomWeight k =
        ((r : ℚ) + 1) * sumS r n -
          ∑ j ∈ Finset.Icc 2 r,
            (r.choose j : ℚ) * (-1 : ℚ) ^ j * sumS (r - j + 1) n := by
    have hterm :
        ∑ k ∈ Finset.range (n + 1), (a (k + 1) - a k) * centralBinomWeight k =
          ∑ k ∈ Finset.range (n + 1),
            (((r : ℚ) + 1) * ((k : ℚ) ^ r * centralBinomWeight k) -
              ∑ j ∈ Finset.Icc 2 r,
                (r.choose j : ℚ) * (-1 : ℚ) ^ j *
                  ((k : ℚ) ^ (r - j + 1) * centralBinomWeight k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ha_succ]
      change (((k : ℚ) + 1) * (k : ℚ) ^ r - (k : ℚ) * ((k : ℚ) - 1) ^ r) * centralBinomWeight k = _
      rw [diff_mul_sub_one_pow hr k, sub_mul, Finset.sum_mul]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sumS_def, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, ← sumS_def]
  have hshift :
      ∑ j ∈ Finset.Icc 2 r, (r.choose j : ℚ) * (-1 : ℚ) ^ j * sumS (r - j + 1) n =
        ∑ j ∈ Finset.Icc 1 (r - 1),
          (r.choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1) * sumS (r - j) n := by
    have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
    have hIco : Finset.Ico 2 (r + 1) = Finset.Ico (1 + 1) (r + 1) := rfl
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc, hr1, hIco,
      ← Finset.sum_Ico_add' _ 1 r 1]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j + 1 ≤ r := (Finset.mem_Ico.mp hj).2
    rw [show r - (j + 1) + 1 = r - j by omega]
  have htail :
      2 * (((n : ℚ) + 1) * (n : ℚ) ^ r * centralBinomWeight (n + 1)) =
        (n : ℚ) ^ r * (2 * (n : ℚ) + 1) * centralBinomWeight n := by
    linear_combination (n : ℚ) ^ r * two_mul_succ_mul_centralBinomWeight_succ n
  rw [hsum_diff, hshift] at hs_eq
  linarith [hs_eq, htail]

/-- Closed form `S_1(n) = (n / 3) (2n + 1) w_n`. -/
theorem sumS_one (n : ℕ) :
    sumS 1 n = (n : ℚ) / 3 * (2 * (n : ℚ) + 1) * centralBinomWeight n := by
  have h := sumS_rec 1 n
  simp only [Nat.cast_one, pow_one, tsub_self, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0),
    Finset.sum_empty, mul_zero, add_zero] at h
  linarith

/-- Closed form `S_2(n) = (n / 15) (3n + 2) (2n + 1) w_n`. -/
theorem sumS_two (n : ℕ) :
    sumS 2 n = (n : ℚ) / 15 * (3 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1) * centralBinomWeight n := by
  have h := sumS_rec 2 n
  have hIcc : Finset.Icc 1 (2 - 1) = {1} := by decide
  rw [hIcc, Finset.sum_singleton] at h
  norm_num [Nat.choose, sumS_one] at h; linarith

/-- Closed form `S_3(n) = (n / 105) (15n^2 + 18n + 2) (2n + 1) w_n`. -/
theorem sumS_three (n : ℕ) :
    sumS 3 n =
      (n : ℚ) / 105 * (15 * (n : ℚ) ^ 2 + 18 * (n : ℚ) + 2) *
        (2 * (n : ℚ) + 1) * centralBinomWeight n := by
  have h := sumS_rec 3 n
  have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)] at h
  norm_num [Nat.choose, sumS_one, sumS_two] at h; linarith

/-- Bataille polynomials `P_r(x) ∈ ℚ[X]`, with `P_0 = 0`, `P_1 = 1 / 3`, and for `r ≥ 2`
`(2r + 1) P_r(x) = x^{r-1} + 2 ∑_{j=1}^{r-1} C(r, j+1) (-1)^{j+1} P_{r-j}(x)`. -/
noncomputable def bataillePoly : ℕ → Polynomial ℚ
  | 0 => 0
  | 1 => Polynomial.C (1 / 3)
  | r + 2 =>
      Polynomial.C ((2 * ((r + 2 : ℕ) : ℚ) + 1)⁻¹) *
        (Polynomial.X ^ (r + 1) +
          2 * ∑ j ∈ Finset.Icc 1 (r + 1),
            Polynomial.C (((r + 2).choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1)) *
              bataillePoly (r + 1 - (j - 1)))
termination_by r => r
decreasing_by
  omega

/-- Value of `bataillePoly` at `0`: `P_0 = 0`. -/
@[simp]
lemma bataillePoly_zero : bataillePoly 0 = 0 := by rw [bataillePoly]

/-- Value of `bataillePoly` at `1`: `P_1 = C (1 / 3)`. -/
@[simp]
lemma bataillePoly_one : bataillePoly 1 = Polynomial.C (1 / 3) := by rw [bataillePoly]

/-- Unfolding recursion for `bataillePoly (r + 2)` indexed by `r + 2 - j`. -/
lemma bataillePoly_succ_succ (r : ℕ) :
    bataillePoly (r + 2) =
      Polynomial.C ((2 * ((r + 2 : ℕ) : ℚ) + 1)⁻¹) *
        (Polynomial.X ^ (r + 1) +
          2 * ∑ j ∈ Finset.Icc 1 (r + 1),
            Polynomial.C (((r + 2).choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1)) *
              bataillePoly (r + 2 - j)) := by
  rw [bataillePoly]; congr 3
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [show r + 1 - (j - 1) = r + 2 - j by omega]

/-- Degree formula `natDegree (bataillePoly r) = r - 1` for every `r ≥ 1`. -/
theorem bataillePoly_natDegree {r : ℕ} (hr : 1 ≤ r) : (bataillePoly r).natDegree = r - 1 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | _ | r
    · omega
    · simp
    · have htail_deg :
          (2 * ∑ j ∈ Finset.Icc 1 (r + 1),
            Polynomial.C (((r + 2).choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1)) *
              bataillePoly (r + 2 - j)).natDegree < r + 1 := by
        have hsum_deg :
            (∑ j ∈ Finset.Icc 1 (r + 1),
              Polynomial.C (((r + 2).choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1)) *
                bataillePoly (r + 2 - j)).natDegree ≤ r := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hj2 : j ≤ r + 1 := (Finset.mem_Icc.mp hj).2
          have hdeg := ih (r + 2 - j) (by omega) (by omega)
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)
        have h2 : (2 : Polynomial ℚ) = Polynomial.C 2 := rfl
        rw [h2]
        exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (Nat.lt_succ_of_le hsum_deg)
      have hsum_natDeg :
          (Polynomial.X ^ (r + 1) +
            2 * ∑ j ∈ Finset.Icc 1 (r + 1),
              Polynomial.C (((r + 2).choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1)) *
                bataillePoly (r + 2 - j)).natDegree = r + 1 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · simp
        · simpa using htail_deg
      have hc : (2 * ((r + 2 : ℕ) : ℚ) + 1)⁻¹ ≠ 0 := by positivity
      rw [bataillePoly_succ_succ, Polynomial.natDegree_C_mul hc, hsum_natDeg]; omega

/-- Polynomial factorization `S_r(n) = n (2n + 1) w_n P_r(n)` for every `r ≥ 1`. -/
theorem sumS_eq_mul_bataillePoly {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    sumS r n =
      (n : ℚ) * (2 * (n : ℚ) + 1) * centralBinomWeight n * (bataillePoly r).eval (n : ℚ) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | _ | r
    · omega
    · rw [sumS_one, bataillePoly, Polynomial.eval_C]; ring
    · have hrec := sumS_rec (r + 2) n
      rw [show r + 2 - 1 = r + 1 by omega] at hrec
      have h2r : (2 * ((r + 2 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
      have hsub_sum :
          ∑ j ∈ Finset.Icc 1 (r + 1),
              ((r + 2).choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1) * sumS (r + 2 - j) n =
            (n : ℚ) * (2 * (n : ℚ) + 1) * centralBinomWeight n *
              ∑ j ∈ Finset.Icc 1 (r + 1),
                ((r + 2).choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1) *
                  (bataillePoly (r + 2 - j)).eval (n : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hj2 : j ≤ r + 1 := (Finset.mem_Icc.mp hj).2
        rw [ih (r + 2 - j) (by omega) (by omega)]; ring
      have heval :
          (bataillePoly (r + 2)).eval (n : ℚ) =
            (2 * ((r + 2 : ℕ) : ℚ) + 1)⁻¹ *
              ((n : ℚ) ^ (r + 1) +
                2 * ∑ j ∈ Finset.Icc 1 (r + 1),
                  ((r + 2).choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1) *
                    (bataillePoly (r + 2 - j)).eval (n : ℚ)) := by
        change Polynomial.evalRingHom (n : ℚ) (bataillePoly (r + 2)) = _
        rw [bataillePoly_succ_succ]
        simp only [map_mul, map_add, map_pow, map_ofNat, map_sum, Polynomial.coe_evalRingHom,
          Polynomial.eval_C, Polynomial.eval_X]
      rw [hsub_sum, show (n : ℚ) ^ (r + 2) = (n : ℚ) * (n : ℚ) ^ (r + 1) by ring] at hrec
      have h2r_eval :
          (2 * ((r + 2 : ℕ) : ℚ) + 1) * (bataillePoly (r + 2)).eval (n : ℚ) =
            (n : ℚ) ^ (r + 1) +
              2 * ∑ j ∈ Finset.Icc 1 (r + 1),
                ((r + 2).choose (j + 1) : ℚ) * (-1 : ℚ) ^ (j + 1) *
                  (bataillePoly (r + 2 - j)).eval (n : ℚ) := by
        rw [heval, ← mul_assoc, mul_inv_cancel₀ h2r, one_mul]
      apply mul_left_cancel₀ h2r
      calc
        (2 * ((r + 2 : ℕ) : ℚ) + 1) * sumS (r + 2) n
          = (n : ℚ) * (2 * (n : ℚ) + 1) * centralBinomWeight n *
              ((2 * ((r + 2 : ℕ) : ℚ) + 1) * (bataillePoly (r + 2)).eval (n : ℚ)) := by
              rw [hrec, h2r_eval]; ring
        _ = (2 * ((r + 2 : ℕ) : ℚ) + 1) *
              ((n : ℚ) * (2 * (n : ℚ) + 1) * centralBinomWeight n *
                (bataillePoly (r + 2)).eval (n : ℚ)) := by ring

/-- Base identity `S_0^O(n) = w_n ((2n + 1) O_n - 2n)`. -/
theorem sumSO_zero (n : ℕ) :
    sumSO 0 n = centralBinomWeight n * ((2 * (n : ℚ) + 1) * oddHarmonic n - 2 * (n : ℚ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sumSO_succ_right, pow_zero, one_mul, ih, oddHarmonic_succ]
    have hrec := two_mul_succ_mul_centralBinomWeight_succ n
    have h2n : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
    have hwn : centralBinomWeight n =
        2 * ((n : ℚ) + 1) / (2 * (n : ℚ) + 1) * centralBinomWeight (n + 1) := by
      field_simp [h2n]; linarith
    rw [hwn]; push_cast; field_simp [h2n]; ring

/-! ### Complex Analytic Continuation of Harmonic Numbers -/

/-- Complex analytic continuation of the harmonic numbers, `H_z = ψ(z + 1) + γ`. -/
noncomputable def harmonicExt (z : ℂ) : ℂ :=
  Complex.digamma (z + 1) + (Real.eulerMascheroniConstant : ℂ)

/-- Definitional unfolding of `harmonicExt`. -/
lemma harmonicExt_def (z : ℂ) :
    harmonicExt z = Complex.digamma (z + 1) + (Real.eulerMascheroniConstant : ℂ) := rfl

/-- At nonnegative integers, `harmonicExt n = harmonic n`. -/
@[simp]
theorem harmonicExt_natCast (n : ℕ) : harmonicExt (n : ℂ) = (harmonic n : ℂ) := by
  rw [harmonicExt_def, Complex.digamma_nat_add_one]
  ring

/-- At `0`, `harmonicExt 0 = 0`. -/
@[simp]
theorem harmonicExt_zero : harmonicExt 0 = 0 := by
  simpa using harmonicExt_natCast 0

/-- Functional equation `H_{z + 1} = H_z + (z + 1)⁻¹` away from negative integers. -/
theorem harmonicExt_add_one {z : ℂ} (hz : ∀ m : ℕ, z + 1 ≠ -(m : ℂ)) :
    harmonicExt (z + 1) = harmonicExt z + (z + 1)⁻¹ := by
  rw [harmonicExt_def, harmonicExt_def, Complex.digamma_apply_add_one (z + 1) hz]; ring

/-- Functional equation `H_{z + 1} = H_z + (z + 1)⁻¹` for non-integer `z : ℂ`. -/
theorem harmonicExt_add_one_of_not_int {z : ℂ} (hz : ∀ m : ℤ, z ≠ m) :
    harmonicExt (z + 1) = harmonicExt z + (z + 1)⁻¹ := by
  refine harmonicExt_add_one fun m hm ↦ hz (-1 - m) ?_
  push_cast; linear_combination hm

/-- Iterated downward shift identity `H_z - H_{z - k} = ∑_{j=0}^{k-1} (z - j)⁻¹` for `z ∉ ℤ`. -/
theorem harmonicExt_sub_harmonicExt_sub_nat {z : ℂ} (hz : ∀ m : ℤ, z ≠ m) (k : ℕ) :
    harmonicExt z - harmonicExt (z - k) = ∑ j ∈ Finset.range k, (z - j)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnot : ∀ m : ℕ, (z - ((k + 1 : ℕ) : ℂ)) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
      refine hz ((k : ℤ) - m) ?_; push_cast at hm ⊢; linear_combination hm
    have hstep := harmonicExt_add_one hnot
    have hshift : (z - ((k + 1 : ℕ) : ℂ)) + 1 = z - (k : ℂ) := by push_cast; ring
    rw [hshift] at hstep
    rw [Finset.sum_range_succ, ← ih, hstep]; ring

/-- Iterated upward shift identity
`H_{k - z} - H_{n - z} = -∑_{j=k}^{n-1} (j + 1 - z)⁻¹` for `z ∉ ℤ` and `k ≤ n`. -/
theorem harmonicExt_sub_add_nat {z : ℂ} (hz : ∀ m : ℤ, z ≠ m) (k n : ℕ) (hkn : k ≤ n) :
    harmonicExt (k - z) - harmonicExt (n - z) =
      -∑ j ∈ Finset.Ico k n, ((j : ℂ) + 1 - z)⁻¹ := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n hkn ih =>
    have hnot : ∀ m : ℕ, ((n : ℂ) - z) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
      refine hz ((n : ℤ) + 1 + m) ?_; push_cast at hm ⊢; linear_combination -hm
    have hstep := harmonicExt_add_one hnot
    have hshift : ((n : ℂ) - z) + 1 = ((n + 1 : ℕ) : ℂ) - z := by push_cast; ring
    rw [hshift] at hstep
    rw [Finset.sum_Ico_succ_top hkn, hstep]; push_cast; linear_combination ih

/-- Value at `-1 / 2`: `H_{-1/2} = -2 log 2`. -/
theorem harmonicExt_neg_half : harmonicExt (-1 / 2 : ℂ) = -2 * Complex.log 2 := by
  rw [harmonicExt_def, show (-1 / 2 : ℂ) + 1 = 1 / 2 by ring, Complex.digamma_one_half]; ring

/-- Half-integer evaluation `H_{h - 1/2} = 2 O_h - 2 log 2` for `h ∈ ℕ`. -/
theorem harmonicExt_nat_sub_half (h : ℕ) :
    harmonicExt ((h : ℂ) - 1 / 2) = 2 * (oddHarmonic h : ℂ) - 2 * Complex.log 2 := by
  induction h with
  | zero =>
    rw [Nat.cast_zero, zero_sub, show -(1 / 2 : ℂ) = -1 / 2 by ring, harmonicExt_neg_half]; simp
  | succ h ih =>
    have hnot : ∀ m : ℕ, ((h : ℂ) - 1 / 2) + 1 ≠ -(m : ℂ) := fun m hm ↦ by
      have hre := congr_arg (fun w : ℂ ↦ 2 * w.re) hm
      simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.div_ofNat_re,
        Complex.one_re, Complex.neg_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) h, Nat.cast_nonneg (α := ℝ) m]
    have hstep := harmonicExt_add_one hnot
    have hshift : ((h : ℂ) - 1 / 2) + 1 = ((h + 1 : ℕ) : ℂ) - 1 / 2 := by push_cast; ring
    rw [hshift] at hstep
    rw [hstep, ih, oddHarmonic_succ]
    have hinv : (((h + 1 : ℕ) : ℂ) - 1 / 2)⁻¹ = 2 * (2 * (h : ℂ) + 1)⁻¹ := by
      rw [show ((h + 1 : ℕ) : ℂ) - 1 / 2 = (2 * (h : ℂ) + 1) / 2 by push_cast; ring, inv_div]; ring
    rw [hinv]; push_cast; ring

/-- Value at `1 / 2`: `H_{1/2} = 2 - 2 log 2`. -/
theorem harmonicExt_one_half : harmonicExt (1 / 2 : ℂ) = 2 - 2 * Complex.log 2 := by
  have h := harmonicExt_nat_sub_half 1
  rw [show ((1 : ℕ) : ℂ) - 1 / 2 = 1 / 2 by norm_num] at h
  simpa using h

private theorem harmonicExt_half_sub_nat_succ (m : ℕ) :
    harmonicExt (1 / 2 - ((m + 1 : ℕ) : ℂ)) =
      2 * (oddHarmonic m : ℂ) - 2 * Complex.log 2 := by
  induction m with
  | zero =>
    rw [show (1 / 2 : ℂ) - ((0 + 1 : ℕ) : ℂ) = -1 / 2 by norm_num, harmonicExt_neg_half]; simp
  | succ m ih =>
    have hnot : ∀ j : ℕ, (1 / 2 - ((m + 2 : ℕ) : ℂ)) + 1 ≠ -(j : ℂ) := fun j hj ↦ by
      have hre := congr_arg (fun w : ℂ ↦ 2 * w.re) hj
      simp only [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.one_re,
        Complex.natCast_re, Complex.neg_re] at hre
      push_cast at hre
      have hz : (2 * j : ℤ) = 2 * (m : ℤ) + 1 := by
        exact_mod_cast (by linarith : (2 : ℝ) * j = 2 * (m : ℝ) + 1)
      omega
    have hstep := harmonicExt_add_one hnot
    have hshift : (1 / 2 - ((m + 2 : ℕ) : ℂ)) + 1 = 1 / 2 - ((m + 1 : ℕ) : ℂ) := by
      push_cast; ring
    rw [hshift] at hstep
    have hinv : (1 / 2 - ((m + 1 : ℕ) : ℂ))⁻¹ = -2 * (2 * (m : ℂ) + 1)⁻¹ := by
      rw [show 1 / 2 - ((m + 1 : ℕ) : ℂ) = (-(2 * (m : ℂ) + 1)) / 2 by push_cast; ring,
        inv_div, div_neg]; ring
    rw [hinv] at hstep
    rw [oddHarmonic_succ]
    push_cast at ih hstep ⊢
    rw [show (1 / 2 : ℂ) - ((m : ℂ) + 1 + 1) = 1 / 2 - ((m : ℂ) + 2) by ring]
    linear_combination -hstep + ih

/-- Negative half-integer evaluation `H_{1/2 - k}` for `k ∈ ℕ`: equals `2 - 2 log 2` when
`k = 0`, and `2 O_{k - 1} - 2 log 2` when `k ≥ 1`. -/
theorem harmonicExt_half_sub_nat (k : ℕ) :
    harmonicExt (1 / 2 - (k : ℂ)) =
      if k = 0 then 2 - 2 * Complex.log 2
      else 2 * (oddHarmonic (k - 1) : ℂ) - 2 * Complex.log 2 := by
  cases k with
  | zero => simp only [Nat.cast_zero, sub_zero, ↓reduceIte]; exact harmonicExt_one_half
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact harmonicExt_half_sub_nat_succ m

/-- Difference identity `H_{1/2} - H_{1/2 - k}` for `k ∈ ℕ`. -/
theorem harmonicExt_half_sub_harmonicExt_half_sub_nat (k : ℕ) :
    harmonicExt (1 / 2 : ℂ) - harmonicExt (1 / 2 - (k : ℂ)) =
      if k = 0 then 0 else 2 * (1 - (oddHarmonic (k - 1) : ℂ)) := by
  rw [harmonicExt_one_half, harmonicExt_half_sub_nat]; split_ifs <;> ring

/-- Difference identity `H_{-1/2} - H_{-1/2 - k} = -2 O_k` for `k ∈ ℕ`. -/
theorem harmonicExt_neg_half_sub_harmonicExt_neg_half_sub_nat (k : ℕ) :
    harmonicExt (-1 / 2 : ℂ) - harmonicExt (-1 / 2 - (k : ℂ)) = -2 * (oddHarmonic k : ℂ) := by
  rw [harmonicExt_neg_half, show (-1 / 2 : ℂ) - (k : ℂ) = 1 / 2 - ((k + 1 : ℕ) : ℂ) by
    push_cast; ring, harmonicExt_half_sub_nat_succ]; ring

/-- Half-integer difference identity `H_{n - 1/2} - H_{k - 1/2} = 2 (O_n - O_k)`. -/
theorem harmonicExt_nat_sub_half_sub (n k : ℕ) :
    harmonicExt ((n : ℂ) - 1 / 2) - harmonicExt ((k : ℂ) - 1 / 2) =
      2 * ((oddHarmonic n : ℂ) - (oddHarmonic k : ℂ)) := by
  rw [harmonicExt_nat_sub_half, harmonicExt_nat_sub_half]; ring

/-- Half-integer difference identity `H_{k + 1/2} - H_{n + 1/2} = 2 (O_{k+1} - O_{n+1})`. -/
theorem harmonicExt_nat_add_half_sub (k n : ℕ) :
    harmonicExt ((k : ℂ) + 1 / 2) - harmonicExt ((n : ℂ) + 1 / 2) =
      2 * ((oddHarmonic (k + 1) : ℂ) - (oddHarmonic (n + 1) : ℂ)) := by
  rw [show (k : ℂ) + 1 / 2 = ((k + 1 : ℕ) : ℂ) - 1 / 2 by push_cast; ring,
    show (n : ℂ) + 1 / 2 = ((n + 1 : ℕ) : ℂ) - 1 / 2 by push_cast; ring,
    harmonicExt_nat_sub_half_sub]

end Papers.arxiv_2505_09636
