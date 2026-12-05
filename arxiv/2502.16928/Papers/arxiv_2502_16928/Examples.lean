module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Prunescu, Joseph M. Shunia, "On
   modular representations of C-recursive integer sequences", arXiv:2502.16928 (v1),
   https://arxiv.org/abs/2502.16928. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Basic
public import PaperLib.Algebra.LinearRecurrence.MetallicPell
public import Mathlib.NumberTheory.Pell

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Mod-Mod Representations of C-Recursive Sequences

This module formalizes all fourteen concrete arithmetic examples of Section 4 of Mihai Prunescu
and Joseph M. Shunia, *On modular representations of C-recursive integer sequences*
(`arXiv:2502.16928v1`), under standard Lean axioms. Every representation is proved uniformly
for all positive integers `n ≥ 1` via exact polynomial telescoping identities for second- and
third-order linear recurrences over `ℤ` combined with sharp exponential growth bounds.

## Main declarations

* `Papers.arxiv_2502_16928.fib_eq_modMod`,
  `Papers.arxiv_2502_16928.lucas_eq_modMod`,
  `Papers.arxiv_2502_16928.pell_eq_modMod`,
  `Papers.arxiv_2502_16928.pellLucas_eq_modMod`:
  mod-mod formulas for Fibonacci (`A000045`), Lucas (`A000032`), Pell (`A000129`), and
  Pell--Lucas (`A002203`) numbers for all `n ≥ 1`.
* `Papers.arxiv_2502_16928.natCast_eq_modMod`,
  `Papers.arxiv_2502_16928.allTwos_eq_modMod`,
  `Papers.arxiv_2502_16928.mersenne_eq_modMod`,
  `Papers.arxiv_2502_16928.two_pow_add_one_eq_modMod`:
  mod-mod formulas for the natural numbers (`A001477`), the constant all-twos sequence
  (`A007395`), Mersenne numbers (`A000225`), and `2 ^ n + 1` (`A000051`) for all `n ≥ 1`.
* `Papers.arxiv_2502_16928.isSolution_orderTwo_pell_x`,
  `Papers.arxiv_2502_16928.isSolution_orderTwo_pell_y`,
  `Papers.arxiv_2502_16928.pell_x_eq_divMod`,
  `Papers.arxiv_2502_16928.pell_y_eq_divMod`,
  `Papers.arxiv_2502_16928.pellSevenFund`,
  `Papers.arxiv_2502_16928.isFundamental_pellSevenFund`,
  `Papers.arxiv_2502_16928.pellSeven_x_eq_modMod`,
  `Papers.arxiv_2502_16928.pellSeven_y_eq_modMod`:
  second-order recurrence, general div-mod formulas, fundamental solution `(8, 3)` for `k = 7`,
  and exact mod-mod formulas (`A001081`, `A001080`) for Pell's equation `X ^ 2 - k * Y ^ 2 = 1`.
* `Papers.arxiv_2502_16928.gaussianFib_eq_modMod`,
  `Papers.arxiv_2502_16928.lucasOneTwo_eq_modMod`:
  mod-mod formulas for the signed Lucas sequences `U_n(2, 3)` (`A088137`) and `V_n(1, 2)`
  (`A002249`) for all `n ≥ 1`.
* `Papers.arxiv_2502_16928.tribonacci`,
  `Papers.arxiv_2502_16928.padovan`,
  `Papers.arxiv_2502_16928.narayanaCows`,
  `Papers.arxiv_2502_16928.tribonacci_eq_modMod`,
  `Papers.arxiv_2502_16928.padovan_eq_modMod`,
  `Papers.arxiv_2502_16928.narayanaCows_eq_modMod`:
  definitions, C-finiteness proofs, and exact base-`2` mod-mod formulas for the Tribonacci
  (`A000073`), Padovan (`A000931`), and Narayana's cows (`A000930`) sequences for all `n ≥ 1`.

## Source correspondence

* Section 4 (`\label{SectionExamples}`):
  * §4.1: `\label{ExFibonacci}` (`fib_eq_modMod`), `\label{PropFormulaLucas}` (`lucas_eq_modMod`),
    `\label{PropFormulaPellNumbers}` (`pell_eq_modMod`), `\label{PropFormulaPellLucasNumbers}`
    (`pellLucas_eq_modMod`).
  * §4.2: `\label{PropFormulaNaturals}` (`natCast_eq_modMod`), `\label{PropFormulaAllTwos}`
    (`allTwos_eq_modMod`), `\label{PropFormulaMersenne}` (`mersenne_eq_modMod`),
    `\label{PropFormula2tonplusone}` (`two_pow_add_one_eq_modMod`), `\label{PropA001081}` and
    `\label{EqPells}` (`isSolution_orderTwo_pell_x`, `isSolution_orderTwo_pell_y`,
    `pell_x_eq_divMod`, `pell_y_eq_divMod`, `pellSevenFund`, `isFundamental_pellSevenFund`,
    `pellSeven_x_eq_modMod`, `pellSeven_y_eq_modMod`).
  * §4.3: OEIS `A088137` (`gaussianFib_eq_modMod`), OEIS `A002249` (`lucasOneTwo_eq_modMod`).
  * §4.4: OEIS `A000073` (`tribonacci_eq_modMod`), OEIS `A000931` (`padovan_eq_modMod`),
    OEIS `A000930` (`narayanaCows_eq_modMod`).
-/

public section

namespace Papers.arxiv_2502_16928

/-! ### Private polynomial telescoping and Euclidean division helpers -/

private lemma sum_range_succ_mul_pow (u : ℕ → ℤ) (x : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 2), u k * x ^ (n + 1 - k) =
      x * ∑ k ∈ Finset.range (n + 1), u k * x ^ (n - k) + u (n + 1) := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.succ_sub hkn, pow_succ]
  ring

private lemma sum_range_mul_pow_emod (u : ℕ → ℤ) (x : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), u k * x ^ (n - k)) % x = u n % x := by
  induction n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ_mul_pow, add_comm, Int.add_mul_emod_self_left]

private lemma orderTwo_telescope {u : ℕ → ℤ} {p q : ℤ}
    (hu : ∀ k, u (k + 2) = p * u (k + 1) - q * u k) (x : ℤ) (n : ℕ) :
    x ^ n * (u 0 * x ^ 2 + (u 1 - p * u 0) * x) =
      (x ^ 2 - p * x + q) * (∑ k ∈ Finset.range (n + 1), u k * x ^ (n - k)) +
        (u (n + 1) * x - q * u n) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, sum_range_succ_mul_pow, hu n]
    ring

private lemma orderThree_telescope {u : ℕ → ℤ} {p₁ p₂ p₃ : ℤ}
    (hu : ∀ k, u (k + 3) = p₁ * u (k + 2) + p₂ * u (k + 1) + p₃ * u k) (x : ℤ) (n : ℕ) :
    x ^ n * (u 0 * x ^ 3 + (u 1 - p₁ * u 0) * x ^ 2 + (u 2 - p₁ * u 1 - p₂ * u 0) * x) =
      (x ^ 3 - p₁ * x ^ 2 - p₂ * x - p₃) * (∑ k ∈ Finset.range (n + 1), u k * x ^ (n - k)) +
        (u (n + 1) * x ^ 2 + (u (n + 2) - p₁ * u (n + 1)) * x + p₃ * u n) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    have hstep := hu n
    rw [show n + 1 + 2 = n + 3 by omega]
    rw [pow_succ', mul_assoc, ih, sum_range_succ_mul_pow, hstep]
    ring

private lemma modMod_eq_of_decomp {A B x Q m c : ℤ}
    (hAB : A = B * Q + (m * x + c))
    (hr0 : 0 ≤ m * x + c) (hrB : m * x + c < B)
    (hc0 : 0 ≤ c) (hcx : c < x) :
    (A % B) % x = c := by
  have h1 : A % B = m * x + c := by
    rw [hAB, add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr0 hrB]
  rw [h1, add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hc0 hcx]

private lemma orderTwo_divMod {u : ℕ → ℤ} {p q x : ℤ} {n : ℕ}
    (hu : ∀ k, u (k + 2) = p * u (k + 1) - q * u k)
    (hr0 : 0 ≤ u (n + 1) * x - q * u n)
    (hrB : u (n + 1) * x - q * u n < x ^ 2 - p * x + q)
    (hc0 : 0 ≤ u n) (hcx : u n < x) :
    ((x ^ n * (u 0 * x ^ 2 + (u 1 - p * u 0) * x)) / (x ^ 2 - p * x + q)) % x = u n := by
  have hB_pos : 0 < x ^ 2 - p * x + q := lt_of_le_of_lt hr0 hrB
  have htel := orderTwo_telescope hu x n
  have hdiv : (x ^ n * (u 0 * x ^ 2 + (u 1 - p * u 0) * x)) / (x ^ 2 - p * x + q) =
      ∑ k ∈ Finset.range (n + 1), u k * x ^ (n - k) := by
    rw [htel, add_comm, Int.add_mul_ediv_left _ _ hB_pos.ne',
      Int.ediv_eq_zero_of_lt hr0 hrB, zero_add]
  rw [hdiv, sum_range_mul_pow_emod, Int.emod_eq_of_lt hc0 hcx]

private lemma orderTwo_neg_one_modMod {u : ℕ → ℤ} {p x : ℤ} {n : ℕ}
    (hu : ∀ k, u (k + 2) = p * u (k + 1) + u k)
    (hun0 : 0 ≤ u n) (hun1 : 0 ≤ u (n + 1))
    (hbound : u (n + 1) + p + 1 ≤ x) (hcx : u n + 1 < x) :
    ((x ^ n * (u 0 * x ^ 2 + (u 1 - p * u 0) * x)) % (x ^ 2 - p * x - 1)) % x = u n := by
  have hx0 : 0 ≤ x := by linarith
  have hu' : ∀ k, u (k + 2) = p * u (k + 1) - (-1) * u k := fun k ↦ by rw [hu k]; ring
  have htel := orderTwo_telescope hu' x n
  refine modMod_eq_of_decomp (Q := ∑ k ∈ Finset.range (n + 1), u k * x ^ (n - k))
    (m := u (n + 1)) ?_ (by nlinarith) ?_ hun0 (by linarith)
  · linear_combination htel
  · have hdiff : (x ^ 2 - p * x - 1) - (u (n + 1) * x + u n) =
        (x - p - 1 - u (n + 1)) * x + (x - 1 - u n) := by ring
    nlinarith

private lemma orderTwo_pos_modMod {u : ℕ → ℤ} {p q x : ℤ} {n : ℕ}
    (hu : ∀ k, u (k + 2) = p * u (k + 1) - q * u k)
    (hbound : u (n + 1) + p ≤ x)
    (hrB : q * u n < u (n + 1) * x)
    (hc0 : 0 ≤ q * (u n + 1)) (hcx : q * (u n + 1) < x) :
    ((-(x ^ n * (u 0 * x ^ 2 + (u 1 - p * u 0) * x))) % (x ^ 2 - p * x + q)) % x =
      q * (u n + 1) := by
  have hx0 : 0 ≤ x := by linarith
  have htel := orderTwo_telescope hu x n
  refine modMod_eq_of_decomp
    (Q := -(∑ k ∈ Finset.range (n + 1), u k * x ^ (n - k)) - 1)
    (m := x - p - u (n + 1)) ?_ (by nlinarith) ?_ hc0 hcx
  · linear_combination -htel
  · have hdiff : (x ^ 2 - p * x + q) - ((x - p - u (n + 1)) * x + q * (u n + 1)) =
        u (n + 1) * x - q * u n := by ring
    linarith

private lemma orderThree_modMod {u : ℕ → ℤ} {p₁ p₂ p₃ x : ℤ} {n : ℕ}
    (hu : ∀ k, u (k + 3) = p₁ * u (k + 2) + p₂ * u (k + 1) + p₃ * u k)
    (hr0 : 0 ≤ u (n + 1) * x ^ 2 + (u (n + 2) - p₁ * u (n + 1)) * x + p₃ * u n)
    (hrB : u (n + 1) * x ^ 2 + (u (n + 2) - p₁ * u (n + 1)) * x + p₃ * u n <
      x ^ 3 - p₁ * x ^ 2 - p₂ * x - p₃)
    (hc0 : 0 ≤ p₃ * u n) (hcx : p₃ * u n < x) :
    ((x ^ n * (u 0 * x ^ 3 + (u 1 - p₁ * u 0) * x ^ 2 + (u 2 - p₁ * u 1 - p₂ * u 0) * x)) %
        (x ^ 3 - p₁ * x ^ 2 - p₂ * x - p₃)) % x =
      p₃ * u n := by
  have htel := orderThree_telescope hu x n
  refine modMod_eq_of_decomp (Q := ∑ k ∈ Finset.range (n + 1), u k * x ^ (n - k))
    (m := u (n + 1) * x + (u (n + 2) - p₁ * u (n + 1))) ?_ (by linarith) (by linarith) hc0 hcx
  linear_combination htel

private lemma pow_two_mul_eq (e : ℤ) (n : ℕ) : (e ^ n) ^ 2 = e ^ (2 * n) := by
  rw [← pow_mul, mul_comm]

private lemma pow_three_mul_eq (e : ℤ) (n : ℕ) : (e ^ n) ^ 3 = e ^ (3 * n) := by
  rw [← pow_mul, mul_comm]

private lemma pow_sq_mul_pow (e : ℤ) (n : ℕ) : (e ^ n) ^ n * e ^ n = e ^ (n ^ 2 + n) := by
  rw [← pow_mul, ← pow_add, sq]

private lemma pow_sq_mul_pow_two (e : ℤ) (n : ℕ) :
    (e ^ n) ^ n * (e ^ n) ^ 2 = e ^ (n ^ 2 + 2 * n) := by
  rw [← pow_mul, ← pow_mul, ← pow_add, sq, mul_comm n 2]

private lemma pow_sq_mul_pow_three (e : ℤ) (n : ℕ) :
    (e ^ n) ^ n * (e ^ n) ^ 3 = e ^ (n ^ 2 + 3 * n) := by
  rw [← pow_mul, ← pow_mul, ← pow_add, sq, mul_comm n 3]

/-! ### §4.1 Degree 2, natural numbers, negative free term -/

private lemma orderTwo_neg_one_le_succ {u : ℕ → ℤ} {p : ℤ}
    (hu : ∀ k, u (k + 2) = p * u (k + 1) + u k) (hp : 1 ≤ p) (hnn : ∀ k, 0 ≤ u k)
    {n : ℕ} (hn : 1 ≤ n) : u n ≤ u (n + 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hrec := hu r
  have hr0 := hnn r
  have hr1 := hnn (r + 1)
  rw [show r + 1 + 1 = r + 2 from rfl]
  nlinarith

private lemma orderTwo_neg_one_growth {u : ℕ → ℤ} {p e c : ℤ} {n₀ : ℕ}
    (hu : ∀ k, u (k + 2) = p * u (k + 1) + u k) (hp : 1 ≤ p) (hnn : ∀ k, 0 ≤ u k)
    (he : p + 1 ≤ e) (hc : 0 ≤ c) (hn₀ : 1 ≤ n₀) (hbase : u (n₀ + 1) + c ≤ e ^ n₀)
    {n : ℕ} (hn : n₀ ≤ n) : u (n + 1) + c ≤ e ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simpa only [zero_add] using hbase
  | succ m ih =>
    have hle := orderTwo_neg_one_le_succ hu hp hnn (by omega : 1 ≤ m + n₀)
    have hstep := hu (m + n₀)
    have hm1 := hnn (m + n₀ + 1)
    have hpow : 0 ≤ e ^ (m + n₀) := pow_nonneg (by omega) _
    rw [show m + 1 + n₀ + 1 = m + n₀ + 2 by omega, show m + 1 + n₀ = (m + n₀) + 1 by omega,
      pow_succ]
    nlinarith

/-- Mod-mod representation of the Fibonacci numbers (OEIS `A000045`) for all `n ≥ 1`. -/
theorem fib_eq_modMod {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib n : ℤ) =
      (((3 : ℤ) ^ (n ^ 2 + n)) % ((3 : ℤ) ^ (2 * n) - (3 : ℤ) ^ n - 1)) % (3 : ℤ) ^ n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num
  · set u : ℕ → ℤ := fun k ↦ (Nat.fib k : ℤ)
    set x : ℤ := (3 : ℤ) ^ n
    have hu_rec : ∀ k, u (k + 2) = 1 * u (k + 1) + u k := fun k ↦ by
      simp only [u, Nat.fib_add_two, Nat.cast_add]; ring
    have hnn : ∀ k, 0 ≤ u k := fun k ↦ Nat.cast_nonneg _
    have hbound : u (n + 1) + 2 ≤ x := orderTwo_neg_one_growth hu_rec le_rfl hnn
      (by norm_num) (by norm_num) (by omega) (by decide) hn2
    have hun_le : u n ≤ u (n + 1) := orderTwo_neg_one_le_succ hu_rec le_rfl hnn hn
    have hkey := orderTwo_neg_one_modMod (p := 1) (x := x) (n := n) hu_rec
      (hnn n) (hnn (n + 1)) (by linarith) (by linarith)
    have hA : x ^ n * (u 0 * x ^ 2 + (u 1 - 1 * u 0) * x) = (3 : ℤ) ^ (n ^ 2 + n) := by
      simp only [u, Nat.fib_zero, Nat.fib_one, Nat.cast_zero, Nat.cast_one]
      linear_combination pow_sq_mul_pow 3 n
    have hB : x ^ 2 - 1 * x - 1 = (3 : ℤ) ^ (2 * n) - (3 : ℤ) ^ n - 1 := by
      simp only [x, pow_two_mul_eq, one_mul]
    rw [hA, hB] at hkey
    exact hkey.symm

/-- Mod-mod representation of the Lucas numbers (OEIS `A000032`) for all `n ≥ 1`. -/
theorem lucas_eq_modMod {n : ℕ} (hn : 1 ≤ n) :
    (Nat.lucas n : ℤ) =
      ((2 * (5 : ℤ) ^ (n ^ 2 + 2 * n) - (5 : ℤ) ^ (n ^ 2 + n)) %
          ((5 : ℤ) ^ (2 * n) - (5 : ℤ) ^ n - 1)) %
        (5 : ℤ) ^ n := by
  set u : ℕ → ℤ := fun k ↦ (Nat.lucas k : ℤ)
  set x : ℤ := (5 : ℤ) ^ n
  have hu_rec : ∀ k, u (k + 2) = 1 * u (k + 1) + u k := fun k ↦ by
    simp only [u, Nat.lucas_add_two, Nat.cast_add]; ring
  have hnn : ∀ k, 0 ≤ u k := fun k ↦ Nat.cast_nonneg _
  have hbase : u (1 + 1) + 2 ≤ (5 : ℤ) ^ 1 := by
    simp only [u, show 1 + 1 = 0 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_zero]
    norm_num
  have hbound : u (n + 1) + 2 ≤ x := orderTwo_neg_one_growth hu_rec le_rfl hnn
    (by norm_num) (by norm_num) le_rfl hbase hn
  have hun_le : u n ≤ u (n + 1) := orderTwo_neg_one_le_succ hu_rec le_rfl hnn hn
  have hkey := orderTwo_neg_one_modMod (p := 1) (x := x) (n := n) hu_rec
    (hnn n) (hnn (n + 1)) (by linarith) (by linarith)
  have hA : x ^ n * (u 0 * x ^ 2 + (u 1 - 1 * u 0) * x) =
      2 * (5 : ℤ) ^ (n ^ 2 + 2 * n) - (5 : ℤ) ^ (n ^ 2 + n) := by
    simp only [u, Nat.lucas_zero, Nat.lucas_one, Nat.cast_ofNat, Nat.cast_one]
    linear_combination 2 * pow_sq_mul_pow_two 5 n - pow_sq_mul_pow 5 n
  have hB : x ^ 2 - 1 * x - 1 = (5 : ℤ) ^ (2 * n) - (5 : ℤ) ^ n - 1 := by
    simp only [x, pow_two_mul_eq, one_mul]
  rw [hA, hB] at hkey
  exact hkey.symm

/-- Mod-mod representation of the Pell numbers (OEIS `A000129`) for all `n ≥ 1`. -/
theorem pell_eq_modMod {n : ℕ} (hn : 1 ≤ n) :
    LinearRecurrence.kFib (2 : ℤ) n =
      (((3 : ℤ) ^ (n ^ 2 + n)) % ((3 : ℤ) ^ (2 * n) - 2 * (3 : ℤ) ^ n - 1)) % (3 : ℤ) ^ n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [LinearRecurrence.kFib_one]; norm_num
  · set u : ℕ → ℤ := LinearRecurrence.kFib (2 : ℤ)
    set x : ℤ := (3 : ℤ) ^ n
    have hu_rec : ∀ k, u (k + 2) = 2 * u (k + 1) + u k := LinearRecurrence.kFib_add_two (2 : ℤ)
    have hnn : ∀ k, 0 ≤ u k := LinearRecurrence.kFib_nonneg (by norm_num)
    have hbase : u (2 + 1) + 3 ≤ (3 : ℤ) ^ 2 := by
      have h2 := hu_rec 0; have h3 := hu_rec 1
      simp only [u, zero_add, LinearRecurrence.kFib_zero, LinearRecurrence.kFib_one] at h2 h3 ⊢
      linarith
    have hbound : u (n + 1) + 3 ≤ x := orderTwo_neg_one_growth hu_rec (by norm_num) hnn
      (by norm_num) (by norm_num) (by omega) hbase hn2
    have hun_le : u n ≤ u (n + 1) := orderTwo_neg_one_le_succ hu_rec (by norm_num) hnn hn
    have hkey := orderTwo_neg_one_modMod (p := 2) (x := x) (n := n) hu_rec
      (hnn n) (hnn (n + 1)) (by linarith) (by linarith)
    have hA : x ^ n * (u 0 * x ^ 2 + (u 1 - 2 * u 0) * x) = (3 : ℤ) ^ (n ^ 2 + n) := by
      simp only [u, LinearRecurrence.kFib_zero, LinearRecurrence.kFib_one]
      linear_combination pow_sq_mul_pow 3 n
    have hB : x ^ 2 - 2 * x - 1 = (3 : ℤ) ^ (2 * n) - 2 * (3 : ℤ) ^ n - 1 := by
      simp only [x, pow_two_mul_eq]
    rw [hA, hB] at hkey
    exact hkey.symm

/-- Mod-mod representation of the Pell--Lucas numbers (OEIS `A002203`) for all `n ≥ 1`. -/
theorem pellLucas_eq_modMod {n : ℕ} (hn : 1 ≤ n) :
    LinearRecurrence.kLucas (2 : ℤ) n =
      ((2 * (9 : ℤ) ^ (n ^ 2 + 2 * n) - 2 * (9 : ℤ) ^ (n ^ 2 + n)) %
          ((9 : ℤ) ^ (2 * n) - 2 * (9 : ℤ) ^ n - 1)) %
        (9 : ℤ) ^ n := by
  set u : ℕ → ℤ := LinearRecurrence.kLucas (2 : ℤ)
  set x : ℤ := (9 : ℤ) ^ n
  have hu_rec : ∀ k, u (k + 2) = 2 * u (k + 1) + u k := LinearRecurrence.kLucas_add_two (2 : ℤ)
  have hnn : ∀ k, 0 ≤ u k := LinearRecurrence.kLucas_nonneg (by norm_num)
  have hbase : u (1 + 1) + 3 ≤ (9 : ℤ) ^ 1 := by
    have h2 := hu_rec 0
    simp only [u, zero_add, LinearRecurrence.kLucas_zero, LinearRecurrence.kLucas_one] at h2 ⊢
    linarith
  have hbound : u (n + 1) + 3 ≤ x := orderTwo_neg_one_growth hu_rec (by norm_num) hnn
    (by norm_num) (by norm_num) le_rfl hbase hn
  have hun_le : u n ≤ u (n + 1) := orderTwo_neg_one_le_succ hu_rec (by norm_num) hnn hn
  have hkey := orderTwo_neg_one_modMod (p := 2) (x := x) (n := n) hu_rec
    (hnn n) (hnn (n + 1)) (by linarith) (by linarith)
  have hA : x ^ n * (u 0 * x ^ 2 + (u 1 - 2 * u 0) * x) =
      2 * (9 : ℤ) ^ (n ^ 2 + 2 * n) - 2 * (9 : ℤ) ^ (n ^ 2 + n) := by
    simp only [u, LinearRecurrence.kLucas_zero, LinearRecurrence.kLucas_one]
    linear_combination 2 * pow_sq_mul_pow_two 9 n - 2 * pow_sq_mul_pow 9 n
  have hB : x ^ 2 - 2 * x - 1 = (9 : ℤ) ^ (2 * n) - 2 * (9 : ℤ) ^ n - 1 := by
    simp only [x, pow_two_mul_eq]
  rw [hA, hB] at hkey
  exact hkey.symm

/-! ### §4.2 Degree 2, natural numbers, positive free term -/

private lemma nat_add_three_le_pow_four {n : ℕ} (hn : 1 ≤ n) :
    (n : ℤ) + 3 ≤ (4 : ℤ) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, pow_succ]
    push_cast at ih ⊢
    linarith

/-- Mod-mod representation of the natural numbers (OEIS `A001477`) for all `n ≥ 1`. -/
theorem natCast_eq_modMod {n : ℕ} (hn : 1 ≤ n) :
    (((-(4 : ℤ) ^ (n ^ 2 + n)) % ((4 : ℤ) ^ (2 * n) - 2 * (4 : ℤ) ^ n + 1)) % (4 : ℤ) ^ n) -
        1 =
      (n : ℤ) := by
  set u : ℕ → ℤ := fun k ↦ (k : ℤ)
  set x : ℤ := (4 : ℤ) ^ n
  have hu_rec : ∀ k, u (k + 2) = 2 * u (k + 1) - 1 * u k := fun k ↦ by
    simp only [u]; push_cast; ring
  have hbound : (n : ℤ) + 3 ≤ x := nat_add_three_le_pow_four hn
  have hn_nn : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  have hkey := orderTwo_pos_modMod (p := 2) (q := 1) (x := x) (n := n) hu_rec
    (by simp only [u]; push_cast; linarith)
    (by simp only [u]; push_cast; nlinarith)
    (by simp only [u]; linarith) (by simp only [u]; linarith)
  have hA : -(x ^ n * (u 0 * x ^ 2 + (u 1 - 2 * u 0) * x)) = -(4 : ℤ) ^ (n ^ 2 + n) := by
    simp only [u, Nat.cast_zero, Nat.cast_one]
    linear_combination -pow_sq_mul_pow 4 n
  have hB : x ^ 2 - 2 * x + 1 = (4 : ℤ) ^ (2 * n) - 2 * (4 : ℤ) ^ n + 1 := by
    simp only [x, pow_two_mul_eq]
  rw [hA, hB] at hkey
  simp only [u, one_mul] at hkey
  linarith

/-- Mod-mod representation of the constant all-twos sequence (OEIS `A007395`) for all `n ≥ 1`. -/
theorem allTwos_eq_modMod {n : ℕ} (hn : 1 ≤ n) :
    (((-2 * (4 : ℤ) ^ (n ^ 2 + 2 * n) + 2 * (4 : ℤ) ^ (n ^ 2 + n)) %
          ((4 : ℤ) ^ (2 * n) - 2 * (4 : ℤ) ^ n + 1)) %
        (4 : ℤ) ^ n) -
        1 =
      2 := by
  set u : ℕ → ℤ := fun _ ↦ 2
  set x : ℤ := (4 : ℤ) ^ n
  have hx_ge : 4 ≤ x := by
    calc (4 : ℤ) = (4 : ℤ) ^ 1 := (pow_one 4).symm
      _ ≤ (4 : ℤ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hu_rec : ∀ k, u (k + 2) = 2 * u (k + 1) - 1 * u k := fun _ ↦ by simp only [u]; ring
  have hkey := orderTwo_pos_modMod (p := 2) (q := 1) (x := x) (n := n) hu_rec
    (by simp only [u]; linarith) (by simp only [u]; linarith)
    (by simp only [u]; norm_num) (by simp only [u]; linarith)
  have hA : -(x ^ n * (u 0 * x ^ 2 + (u 1 - 2 * u 0) * x)) =
      -2 * (4 : ℤ) ^ (n ^ 2 + 2 * n) + 2 * (4 : ℤ) ^ (n ^ 2 + n) := by
    simp only [u]
    linear_combination -2 * pow_sq_mul_pow_two 4 n + 2 * pow_sq_mul_pow 4 n
  have hB : x ^ 2 - 2 * x + 1 = (4 : ℤ) ^ (2 * n) - 2 * (4 : ℤ) ^ n + 1 := by
    simp only [x, pow_two_mul_eq]
  rw [hA, hB] at hkey
  simp only [u, one_mul] at hkey
  linarith

private lemma two_pow_succ_add_two_le_pow_six {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℤ) ^ (n + 1) + 2 ≤ (6 : ℤ) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h2 : (0 : ℤ) < (2 : ℤ) ^ (m + 2) := by positivity
    rw [show m + 1 + 1 + 1 = (m + 2) + 1 from rfl, show m + 1 + 1 = (m + 1) + 1 from rfl,
      pow_succ (2 : ℤ) (m + 2), pow_succ (6 : ℤ) (m + 1)]
    linarith

/-- Mod-mod representation of the Mersenne numbers `2 ^ n - 1` (OEIS `A000225`) for all `n ≥ 1`. -/
theorem mersenne_eq_modMod {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℚ) *
        ((((-(6 : ℤ) ^ (n ^ 2 + n)) % ((6 : ℤ) ^ (2 * n) - 3 * (6 : ℤ) ^ n + 2)) %
            (6 : ℤ) ^ n : ℤ) : ℚ) -
      1 =
      (2 : ℚ) ^ n - 1 := by
  set u : ℕ → ℤ := fun k ↦ (2 : ℤ) ^ k - 1
  set x : ℤ := (6 : ℤ) ^ n
  have hu_rec : ∀ k, u (k + 2) = 3 * u (k + 1) - 2 * u k := fun k ↦ by simp only [u]; ring
  have hbound : (2 : ℤ) ^ (n + 1) + 2 ≤ x := two_pow_succ_add_two_le_pow_six hn
  have h2n_ge : (2 : ℤ) ≤ (2 : ℤ) ^ n := by
    calc (2 : ℤ) = (2 : ℤ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℤ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hpow : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by ring
  have hkey := orderTwo_pos_modMod (p := 3) (q := 2) (x := x) (n := n) hu_rec
    (by simp only [u]; linarith) (by simp only [u]; nlinarith)
    (by simp only [u]; linarith) (by simp only [u]; linarith)
  have hA : -(x ^ n * (u 0 * x ^ 2 + (u 1 - 3 * u 0) * x)) = -(6 : ℤ) ^ (n ^ 2 + n) := by
    simp only [u, pow_zero, pow_one]
    linear_combination -pow_sq_mul_pow 6 n
  have hB : x ^ 2 - 3 * x + 2 = (6 : ℤ) ^ (2 * n) - 3 * (6 : ℤ) ^ n + 2 := by
    simp only [x, pow_two_mul_eq]
  rw [hA, hB] at hkey
  simp only [u, sub_add_cancel] at hkey
  rw [hkey]
  push_cast
  ring

private lemma two_pow_succ_add_five_le_pow_nine {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℤ) ^ (n + 1) + 5 ≤ (9 : ℤ) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h2 : (0 : ℤ) < (2 : ℤ) ^ (m + 2) := by positivity
    rw [show m + 1 + 1 + 1 = (m + 2) + 1 from rfl, show m + 1 + 1 = (m + 1) + 1 from rfl,
      pow_succ (2 : ℤ) (m + 2), pow_succ (9 : ℤ) (m + 1)]
    linarith

/-- Mod-mod representation of `2 ^ n + 1` (OEIS `A000051`) for all `n ≥ 1`. -/
theorem two_pow_add_one_eq_modMod {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℚ) *
        ((((-2 * (9 : ℤ) ^ (n ^ 2 + 2 * n) + 3 * (9 : ℤ) ^ (n ^ 2 + n)) %
              ((9 : ℤ) ^ (2 * n) - 3 * (9 : ℤ) ^ n + 2)) %
            (9 : ℤ) ^ n : ℤ) : ℚ) -
      1 =
      (2 : ℚ) ^ n + 1 := by
  set u : ℕ → ℤ := fun k ↦ (2 : ℤ) ^ k + 1
  set x : ℤ := (9 : ℤ) ^ n
  have hu_rec : ∀ k, u (k + 2) = 3 * u (k + 1) - 2 * u k := fun k ↦ by simp only [u]; ring
  have hbound : (2 : ℤ) ^ (n + 1) + 5 ≤ x := two_pow_succ_add_five_le_pow_nine hn
  have h2n_ge : (2 : ℤ) ≤ (2 : ℤ) ^ n := by
    calc (2 : ℤ) = (2 : ℤ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℤ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hpow : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by ring
  have hkey := orderTwo_pos_modMod (p := 3) (q := 2) (x := x) (n := n) hu_rec
    (by simp only [u]; linarith) (by simp only [u]; nlinarith)
    (by simp only [u]; linarith) (by simp only [u]; linarith)
  have hA : -(x ^ n * (u 0 * x ^ 2 + (u 1 - 3 * u 0) * x)) =
      -2 * (9 : ℤ) ^ (n ^ 2 + 2 * n) + 3 * (9 : ℤ) ^ (n ^ 2 + n) := by
    simp only [u, pow_zero, pow_one]
    linear_combination -2 * pow_sq_mul_pow_two 9 n + 3 * pow_sq_mul_pow 9 n
  have hB : x ^ 2 - 3 * x + 2 = (9 : ℤ) ^ (2 * n) - 3 * (9 : ℤ) ^ n + 2 := by
    simp only [x, pow_two_mul_eq]
  rw [hA, hB] at hkey
  have hkey' :
      (((-2 * (9 : ℤ) ^ (n ^ 2 + 2 * n) + 3 * (9 : ℤ) ^ (n ^ 2 + n)) %
          ((9 : ℤ) ^ (2 * n) - 3 * (9 : ℤ) ^ n + 2)) % (9 : ℤ) ^ n) =
        2 * ((2 : ℤ) ^ n + 2) := by
    simp only [u] at hkey; linarith
  rw [hkey']
  push_cast
  ring

/-! #### Pell's equation `X ^ 2 - k * Y ^ 2 = 1` (`OEIS A001081`, `OEIS A001080`) -/

/-- For any solution `a₁` of Pell's equation `X ^ 2 - k * Y ^ 2 = 1`, the `x`-coordinate sequence
`n ↦ (a₁ ^ n).x` solves `LinearRecurrence.orderTwo (2 * a₁.x) 1`. -/
theorem isSolution_orderTwo_pell_x {k : ℤ} (a₁ : Pell.Solution₁ k) :
    (LinearRecurrence.orderTwo (2 * a₁.x) 1).IsSolution (fun n ↦ (a₁ ^ n).x) := by
  rw [LinearRecurrence.isSolution_orderTwo_iff]
  intro n
  have h1 : a₁ ^ (n + 1) = a₁ ^ n * a₁ := pow_succ a₁ n
  have h2 : a₁ ^ (n + 2) = a₁ ^ n * a₁ * a₁ := by
    rw [show n + 2 = (n + 1) + 1 from rfl, pow_succ, h1]
  rw [h2, h1]
  simp only [Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
  linear_combination -(a₁ ^ n).x * a₁.prop

/-- For any solution `a₁` of Pell's equation `X ^ 2 - k * Y ^ 2 = 1`, the `y`-coordinate sequence
`n ↦ (a₁ ^ n).y` solves `LinearRecurrence.orderTwo (2 * a₁.x) 1`. -/
theorem isSolution_orderTwo_pell_y {k : ℤ} (a₁ : Pell.Solution₁ k) :
    (LinearRecurrence.orderTwo (2 * a₁.x) 1).IsSolution (fun n ↦ (a₁ ^ n).y) := by
  rw [LinearRecurrence.isSolution_orderTwo_iff]
  intro n
  have h1 : a₁ ^ (n + 1) = a₁ ^ n * a₁ := pow_succ a₁ n
  have h2 : a₁ ^ (n + 2) = a₁ ^ n * a₁ * a₁ := by
    rw [show n + 2 = (n + 1) + 1 from rfl, pow_succ, h1]
  rw [h2, h1]
  simp only [Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
  linear_combination -(a₁ ^ n).y * a₁.prop

private lemma pell_x_strictMono {k : ℤ} {a₁ : Pell.Solution₁ k} (hx : 1 < a₁.x) (n : ℕ) :
    (a₁ ^ n).x < (a₁ ^ (n + 1)).x := by
  have hrec := (LinearRecurrence.isSolution_orderTwo_iff (2 * a₁.x) 1).mp
    (isSolution_orderTwo_pell_x a₁)
  induction n with
  | zero =>
    simp only [pow_zero, zero_add, pow_one, Pell.Solution₁.x_one]
    exact hx
  | succ n ih =>
    have hstep := hrec n
    have hpos : 0 < (a₁ ^ n).x := Pell.Solution₁.x_pow_pos (by omega) n
    have hpos1 : 0 < (a₁ ^ (n + 1)).x := Pell.Solution₁.x_pow_pos (by omega) (n + 1)
    nlinarith

private lemma pell_y_strictMono {k : ℤ} {a₁ : Pell.Solution₁ k}
    (hx : 1 < a₁.x) (hy : 0 < a₁.y) (n : ℕ) :
    (a₁ ^ n).y < (a₁ ^ (n + 1)).y := by
  have hrec := (LinearRecurrence.isSolution_orderTwo_iff (2 * a₁.x) 1).mp
    (isSolution_orderTwo_pell_y a₁)
  induction n with
  | zero =>
    simp only [pow_zero, zero_add, pow_one, Pell.Solution₁.y_one]
    exact hy
  | succ n ih =>
    have hstep := hrec n
    have hnn : 0 ≤ (a₁ ^ n).y := by
      cases n with
      | zero => simp
      | succ r => exact (Pell.Solution₁.y_pow_succ_pos (by omega) hy r).le
    have hpos1 : 0 < (a₁ ^ (n + 1)).y := Pell.Solution₁.y_pow_succ_pos (by omega) hy n
    nlinarith

private lemma pell_x_succ_add_le_pow {k : ℤ} {a₁ : Pell.Solution₁ k} {b : ℤ}
    (hx : 1 < a₁.x) (hb : 2 * a₁.x ^ 2 + 2 * a₁.x - 1 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    (a₁ ^ (n + 1)).x + 2 * a₁.x ≤ b ^ n := by
  have hrec := (LinearRecurrence.isSolution_orderTwo_iff (2 * a₁.x) 1).mp
    (isSolution_orderTwo_pell_x a₁)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero =>
    have h0 := hrec 0
    simp only [zero_add, pow_zero, pow_one, Pell.Solution₁.x_one] at h0 ⊢; linarith
  | succ m ih =>
    have hstep := hrec (m + 1)
    have hpos : 0 < (a₁ ^ (m + 1)).x := Pell.Solution₁.x_pow_pos (by omega) (m + 1)
    have hpos2 : 0 < (a₁ ^ (m + 2)).x := Pell.Solution₁.x_pow_pos (by omega) (m + 2)
    have hb_pos : 0 < b := by nlinarith
    have hbm_pos : 0 < b ^ (m + 1) := by positivity
    have h2x_le_b : 2 * a₁.x ≤ b := by nlinarith
    rw [show m + 1 + 1 + 1 = m + 1 + 2 from rfl, show m + 1 + 1 = (m + 1) + 1 from rfl,
      pow_succ b (m + 1)]
    nlinarith

private lemma pell_y_succ_add_le_pow {k : ℤ} {a₁ : Pell.Solution₁ k} {b : ℤ}
    (hx : 1 < a₁.x) (hy : 0 < a₁.y) (hb : 2 * a₁.x * a₁.y + 2 * a₁.x ≤ b)
    {n : ℕ} (hn : 1 ≤ n) :
    (a₁ ^ (n + 1)).y + 2 * a₁.x ≤ b ^ n := by
  have hrec := (LinearRecurrence.isSolution_orderTwo_iff (2 * a₁.x) 1).mp
    (isSolution_orderTwo_pell_y a₁)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero =>
    have h0 := hrec 0
    simp only [zero_add, pow_zero, pow_one, Pell.Solution₁.y_one] at h0 ⊢; linarith
  | succ m ih =>
    have hstep := hrec (m + 1)
    have hpos : 0 < (a₁ ^ (m + 1)).y := Pell.Solution₁.y_pow_succ_pos (by omega) hy m
    have hpos2 : 0 < (a₁ ^ (m + 2)).y := Pell.Solution₁.y_pow_succ_pos (by omega) hy (m + 1)
    have hb_pos : 0 < b := by nlinarith
    have hbm_pos : 0 < b ^ (m + 1) := by positivity
    have h2x_le_b : 2 * a₁.x ≤ b := by nlinarith
    rw [show m + 1 + 1 + 1 = m + 1 + 2 from rfl, show m + 1 + 1 = (m + 1) + 1 from rfl,
      pow_succ b (m + 1)]
    nlinarith

/-- Div-mod representation of the `x`-coordinate sequence `n ↦ (a₁ ^ n).x` of Pell's equation
`X ^ 2 - k * Y ^ 2 = 1` for every base `b ≥ 2 * a₁.x ^ 2 + 2 * a₁.x` and all `n ≥ 1`. -/
theorem pell_x_eq_divMod {k : ℤ} (a₁ : Pell.Solution₁ k) (hx : 1 < a₁.x) {b : ℤ}
    (hb : 2 * a₁.x ^ 2 + 2 * a₁.x ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    (a₁ ^ n).x =
      ((b ^ (n ^ 2 + 2 * n) - a₁.x * b ^ (n ^ 2 + n)) /
          (b ^ (2 * n) - 2 * a₁.x * b ^ n + 1)) %
        b ^ n := by
  set u : ℕ → ℤ := fun m ↦ (a₁ ^ m).x
  set X : ℤ := b ^ n
  have hb_pos : 2 ≤ b := by nlinarith
  have hX_ge : 2 ≤ X := (pow_one b ▸ hb_pos).trans (pow_le_pow_right₀ (by omega) hn)
  have hu_rec : ∀ m, u (m + 2) = (2 * a₁.x) * u (m + 1) - 1 * u m := fun m ↦ by
    simpa only [u, one_mul] using
      (LinearRecurrence.isSolution_orderTwo_iff (2 * a₁.x) 1).mp (isSolution_orderTwo_pell_x a₁) m
  have hbound : u (n + 1) + 2 * a₁.x ≤ X := pell_x_succ_add_le_pow hx (by linarith) hn
  have hun_pos : 0 < u n := Pell.Solution₁.x_pow_pos (by omega) n
  have hun_lt : u n < u (n + 1) := pell_x_strictMono hx n
  have hkey := orderTwo_divMod (p := 2 * a₁.x) (q := 1) (x := X) (n := n) hu_rec
    (by nlinarith) (by nlinarith) hun_pos.le (by linarith)
  have hA : X ^ n * (u 0 * X ^ 2 + (u 1 - 2 * a₁.x * u 0) * X) =
      b ^ (n ^ 2 + 2 * n) - a₁.x * b ^ (n ^ 2 + n) := by
    simp only [u, pow_zero, pow_one, Pell.Solution₁.x_one]
    linear_combination pow_sq_mul_pow_two b n - a₁.x * pow_sq_mul_pow b n
  have hB : X ^ 2 - 2 * a₁.x * X + 1 = b ^ (2 * n) - 2 * a₁.x * b ^ n + 1 := by
    simp only [X, pow_two_mul_eq]
  rw [hA, hB] at hkey
  exact hkey.symm

/-- Div-mod representation of the `y`-coordinate sequence `n ↦ (a₁ ^ n).y` of Pell's equation
`X ^ 2 - k * Y ^ 2 = 1` for every base `b ≥ 2 * a₁.x * a₁.y + 2 * a₁.x` and all `n ≥ 1`. -/
theorem pell_y_eq_divMod {k : ℤ} (a₁ : Pell.Solution₁ k) (hx : 1 < a₁.x) (hy : 0 < a₁.y)
    {b : ℤ} (hb : 2 * a₁.x * a₁.y + 2 * a₁.x ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    (a₁ ^ n).y =
      ((a₁.y * b ^ (n ^ 2 + n)) / (b ^ (2 * n) - 2 * a₁.x * b ^ n + 1)) % b ^ n := by
  set u : ℕ → ℤ := fun m ↦ (a₁ ^ m).y
  set X : ℤ := b ^ n
  have hb_pos : 2 ≤ b := by nlinarith
  have hX_ge : 2 ≤ X := (pow_one b ▸ hb_pos).trans (pow_le_pow_right₀ (by omega) hn)
  have hu_rec : ∀ m, u (m + 2) = (2 * a₁.x) * u (m + 1) - 1 * u m := fun m ↦ by
    simpa only [u, one_mul] using
      (LinearRecurrence.isSolution_orderTwo_iff (2 * a₁.x) 1).mp (isSolution_orderTwo_pell_y a₁) m
  have hbound : u (n + 1) + 2 * a₁.x ≤ X := pell_y_succ_add_le_pow hx hy hb hn
  have hun_pos : 0 < u n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact Pell.Solution₁.y_pow_succ_pos (by omega) hy m
  have hun_lt : u n < u (n + 1) := pell_y_strictMono hx hy n
  have hkey := orderTwo_divMod (p := 2 * a₁.x) (q := 1) (x := X) (n := n) hu_rec
    (by nlinarith) (by nlinarith) hun_pos.le (by linarith)
  have hA : X ^ n * (u 0 * X ^ 2 + (u 1 - 2 * a₁.x * u 0) * X) = a₁.y * b ^ (n ^ 2 + n) := by
    simp only [u, pow_zero, pow_one, Pell.Solution₁.y_one]
    linear_combination a₁.y * pow_sq_mul_pow b n
  have hB : X ^ 2 - 2 * a₁.x * X + 1 = b ^ (2 * n) - 2 * a₁.x * b ^ n + 1 := by
    simp only [X, pow_two_mul_eq]
  rw [hA, hB] at hkey
  exact hkey.symm

/-- The fundamental solution `(8, 3)` of Pell's equation `X ^ 2 - 7 * Y ^ 2 = 1`. -/
def pellSevenFund : Pell.Solution₁ 7 := Pell.Solution₁.mk 8 3 (by norm_num)

/-- Definitional unfolding of `pellSevenFund`. -/
theorem pellSevenFund_def : pellSevenFund = Pell.Solution₁.mk 8 3 (by norm_num) := by rfl

/-- The `x`-coordinate of `pellSevenFund` is `8`. -/
@[simp, grind =] theorem pellSevenFund_x : pellSevenFund.x = 8 := by rfl

/-- The `y`-coordinate of `pellSevenFund` is `3`. -/
@[simp, grind =] theorem pellSevenFund_y : pellSevenFund.y = 3 := by rfl

/-- `(8, 3)` is the fundamental solution of Pell's equation `X ^ 2 - 7 * Y ^ 2 = 1`. -/
theorem isFundamental_pellSevenFund : Pell.IsFundamental pellSevenFund := by
  refine ⟨by norm_num, by norm_num, fun {b} hbx ↦ ?_⟩
  rw [pellSevenFund_x]
  by_contra! hlt
  have hprop := b.prop
  have hy_bound : -2 ≤ b.y ∧ b.y ≤ 2 := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hy1, hy2⟩ := hy_bound
  interval_cases b.x <;> interval_cases b.y <;> norm_num at hprop

/-- Mod-mod representation of the `x`-coordinate sequence `(pellSevenFund ^ n).x` for `k = 7`
(OEIS `A001081`) for all `n ≥ 1`. -/
theorem pellSeven_x_eq_modMod {n : ℕ} (hn : 1 ≤ n) :
    (pellSevenFund ^ n).x =
      (((-(143 : ℤ) ^ (n ^ 2 + 2 * n) + 8 * (143 : ℤ) ^ (n ^ 2 + n)) %
          ((143 : ℤ) ^ (2 * n) - 16 * (143 : ℤ) ^ n + 1)) %
        (143 : ℤ) ^ n) -
      1 := by
  set u : ℕ → ℤ := fun m ↦ (pellSevenFund ^ m).x
  set X : ℤ := (143 : ℤ) ^ n
  have hX_ge : 143 ≤ X := (pow_one (143 : ℤ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) hn)
  have hu_rec : ∀ m, u (m + 2) = 16 * u (m + 1) - 1 * u m := fun m ↦ by
    have h := (LinearRecurrence.isSolution_orderTwo_iff (2 * pellSevenFund.x) 1).mp
      (isSolution_orderTwo_pell_x pellSevenFund) m
    simp only [pellSevenFund_x] at h
    simpa only [u, show (2 : ℤ) * 8 = 16 by norm_num, one_mul] using h
  have hbound : u (n + 1) + 16 ≤ X := by
    simpa only [u, X, pellSevenFund_x, show (2 : ℤ) * 8 = 16 by norm_num] using
      pell_x_succ_add_le_pow (a₁ := pellSevenFund) (b := 143) (by norm_num) (by norm_num) hn
  have hun_pos : 0 < u n := Pell.Solution₁.x_pow_pos (by norm_num) n
  have hun_lt : u n < u (n + 1) := pell_x_strictMono (by norm_num) n
  have hkey := orderTwo_pos_modMod (p := 16) (q := 1) (x := X) (n := n) hu_rec
    hbound (by nlinarith) (by linarith) (by linarith)
  have hA : -(X ^ n * (u 0 * X ^ 2 + (u 1 - 16 * u 0) * X)) =
      -(143 : ℤ) ^ (n ^ 2 + 2 * n) + 8 * (143 : ℤ) ^ (n ^ 2 + n) := by
    simp only [u, pow_zero, pow_one, Pell.Solution₁.x_one, pellSevenFund_x]
    linear_combination -pow_sq_mul_pow_two 143 n + 8 * pow_sq_mul_pow 143 n
  have hB : X ^ 2 - 16 * X + 1 = (143 : ℤ) ^ (2 * n) - 16 * (143 : ℤ) ^ n + 1 := by
    simp only [X, pow_two_mul_eq]
  rw [hA, hB] at hkey
  simp only [u, one_mul] at hkey; linarith

/-- Mod-mod representation of the `y`-coordinate sequence `(pellSevenFund ^ n).y` for `k = 7`
(OEIS `A001080`) for all `n ≥ 1`. -/
theorem pellSeven_y_eq_modMod {n : ℕ} (hn : 1 ≤ n) :
    (pellSevenFund ^ n).y =
      (((-3 * (64 : ℤ) ^ (n ^ 2 + n)) %
          ((64 : ℤ) ^ (2 * n) - 16 * (64 : ℤ) ^ n + 1)) %
        (64 : ℤ) ^ n) -
      1 := by
  set u : ℕ → ℤ := fun m ↦ (pellSevenFund ^ m).y
  set X : ℤ := (64 : ℤ) ^ n
  have hX_ge : 64 ≤ X := (pow_one (64 : ℤ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) hn)
  have hu_rec : ∀ m, u (m + 2) = 16 * u (m + 1) - 1 * u m := fun m ↦ by
    have h := (LinearRecurrence.isSolution_orderTwo_iff (2 * pellSevenFund.x) 1).mp
      (isSolution_orderTwo_pell_y pellSevenFund) m
    simp only [pellSevenFund_x] at h
    simpa only [u, show (2 : ℤ) * 8 = 16 by norm_num, one_mul] using h
  have hbound : u (n + 1) + 16 ≤ X := by
    simpa only [u, X, pellSevenFund_x, show (2 : ℤ) * 8 = 16 by norm_num] using
      pell_y_succ_add_le_pow (a₁ := pellSevenFund) (b := 64)
        (by norm_num) (by norm_num) (by norm_num) hn
  have hun_pos : 0 < u n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact Pell.Solution₁.y_pow_succ_pos (by norm_num) (by norm_num) m
  have hun_lt : u n < u (n + 1) := pell_y_strictMono (by norm_num) (by norm_num) n
  have hkey := orderTwo_pos_modMod (p := 16) (q := 1) (x := X) (n := n) hu_rec
    hbound (by nlinarith) (by linarith) (by linarith)
  have hA : -(X ^ n * (u 0 * X ^ 2 + (u 1 - 16 * u 0) * X)) = -3 * (64 : ℤ) ^ (n ^ 2 + n) := by
    simp only [u, pow_zero, pow_one, Pell.Solution₁.y_one, pellSevenFund_y]
    linear_combination -3 * pow_sq_mul_pow 64 n
  have hB : X ^ 2 - 16 * X + 1 = (64 : ℤ) ^ (2 * n) - 16 * (64 : ℤ) ^ n + 1 := by
    simp only [X, pow_two_mul_eq]
  rw [hA, hB] at hkey
  simp only [u, one_mul] at hkey; linarith

/-! ### §4.3 Degree 2, integers, negative free term -/

private lemma lucasU_two_three_abs_lt (n : ℕ) :
    -(3 : ℤ) ^ n < LinearRecurrence.lucasU (2 : ℤ) 3 n ∧
      LinearRecurrence.lucasU (2 : ℤ) 3 n < (3 : ℤ) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [LinearRecurrence.lucasU_zero]; norm_num
  | one => rw [LinearRecurrence.lucasU_one]; norm_num
  | more m ih0 ih1 =>
    have hrec := LinearRecurrence.lucasU_add_two (2 : ℤ) 3 m
    have hp : (3 : ℤ) ^ (m + 2) = 3 * (3 : ℤ) ^ (m + 1) := by ring
    have hp1 : (3 : ℤ) ^ (m + 1) = 3 * (3 : ℤ) ^ m := by ring
    constructor <;> omega

private lemma thirty_six_mul_pow_three_le_pow_ninety_one {n : ℕ} (hn : 2 ≤ n) :
    36 * (3 : ℤ) ^ n ≤ (91 : ℤ) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h3 : (0 : ℤ) < (3 : ℤ) ^ (m + 2) := by positivity
    rw [show m + 1 + 2 = (m + 2) + 1 from rfl, pow_succ (3 : ℤ) (m + 2), pow_succ (91 : ℤ) (m + 2)]
    linarith

/-- Mod-mod representation of the generalized Gaussian Fibonacci integers `U_n(2, 3)`
(OEIS `A088137`) for all `n ≥ 1`. -/
theorem gaussianFib_eq_modMod {n : ℕ} (hn : 1 ≤ n) :
    ((LinearRecurrence.lucasU (2 : ℤ) 3 n : ℤ) : ℚ) =
      (1 / 9 : ℚ) *
          ((((3 * (91 : ℤ) ^ (n ^ 2 + 3 * n) - 5 * (91 : ℤ) ^ (n ^ 2 + 2 * n) +
                  6 * (91 : ℤ) ^ (n ^ 2 + n)) %
                ((91 : ℤ) ^ (3 * n) - 5 * (91 : ℤ) ^ (2 * n) + 9 * (91 : ℤ) ^ n - 9)) %
              (91 : ℤ) ^ n : ℤ) : ℚ) -
        (3 : ℚ) ^ (n + 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [LinearRecurrence.lucasU_one]; norm_num
  · set t : ℕ → ℤ := LinearRecurrence.lucasU (2 : ℤ) 3
    set u : ℕ → ℤ := fun k ↦ t k + (3 : ℤ) ^ (k + 1)
    set x : ℤ := (91 : ℤ) ^ n
    have hu_rec : ∀ k, u (k + 3) = 5 * u (k + 2) + (-9) * u (k + 1) + 9 * u k := fun k ↦ by
      have h1 := LinearRecurrence.lucasU_add_two (2 : ℤ) 3 (k + 1)
      have h0 := LinearRecurrence.lucasU_add_two (2 : ℤ) 3 k
      simp only [u, t] at h1 h0 ⊢
      rw [show k + 1 + 2 = k + 3 from rfl] at h1
      linear_combination h1 - 3 * h0
    have hb0 := lucasU_two_three_abs_lt n
    have hb1 := lucasU_two_three_abs_lt (n + 1)
    have hb2 := lucasU_two_three_abs_lt (n + 2)
    have hp0 : (9 : ℤ) ≤ (3 : ℤ) ^ n := by
      calc (9 : ℤ) = (3 : ℤ) ^ 2 := by norm_num
        _ ≤ (3 : ℤ) ^ n := pow_le_pow_right₀ (by norm_num) hn2
    have hx_bound : 36 * (3 : ℤ) ^ n ≤ x := thirty_six_mul_pow_three_le_pow_ninety_one hn2
    have hp1 : (3 : ℤ) ^ (n + 1) = 3 * (3 : ℤ) ^ n := by ring
    have hp2 : (3 : ℤ) ^ (n + 2) = 9 * (3 : ℤ) ^ n := by ring
    have hp3 : (3 : ℤ) ^ (n + 3) = 27 * (3 : ℤ) ^ n := by ring
    have hu0_lo : 2 * (3 : ℤ) ^ n < u n := by simp only [u, t]; linarith
    have hu0_hi : u n < 4 * (3 : ℤ) ^ n := by simp only [u, t]; linarith
    have hu1_lo : 6 * (3 : ℤ) ^ n < u (n + 1) := by
      simp only [u, t, show n + 1 + 1 = n + 2 from rfl]; linarith
    have hu1_hi : u (n + 1) < 12 * (3 : ℤ) ^ n := by
      simp only [u, t, show n + 1 + 1 = n + 2 from rfl]; linarith
    have hu2_lo : 18 * (3 : ℤ) ^ n < u (n + 2) := by
      simp only [u, t, show n + 2 + 1 = n + 3 from rfl]; linarith
    have hu2_hi : u (n + 2) < 36 * (3 : ℤ) ^ n := by
      simp only [u, t, show n + 2 + 1 = n + 3 from rfl]; linarith
    have hkey := orderThree_modMod (p₁ := 5) (p₂ := -9) (p₃ := 9) (x := x) (n := n) hu_rec
      (by nlinarith)
      (by have : 0 < x ^ 2 := by positivity
          have : 23 * (3 : ℤ) ^ n ≤ x - 5 - u (n + 1) := by linarith
          nlinarith)
      (by linarith) (by linarith)
    have ht2 : t 2 = 2 := by
      have h := LinearRecurrence.lucasU_add_two (2 : ℤ) 3 0
      simp only [t, zero_add, LinearRecurrence.lucasU_zero, LinearRecurrence.lucasU_one] at h ⊢
      linarith
    have hA : x ^ n * (u 0 * x ^ 3 + (u 1 - 5 * u 0) * x ^ 2 + (u 2 - 5 * u 1 - (-9) * u 0) * x) =
        3 * (91 : ℤ) ^ (n ^ 2 + 3 * n) - 5 * (91 : ℤ) ^ (n ^ 2 + 2 * n) +
          6 * (91 : ℤ) ^ (n ^ 2 + n) := by
      simp only [u, t, LinearRecurrence.lucasU_zero, LinearRecurrence.lucasU_one, ht2]
      norm_num only
      linear_combination 3 * pow_sq_mul_pow_three 91 n - 5 * pow_sq_mul_pow_two 91 n +
        6 * pow_sq_mul_pow 91 n
    have hB : x ^ 3 - 5 * x ^ 2 - (-9) * x - 9 =
        (91 : ℤ) ^ (3 * n) - 5 * (91 : ℤ) ^ (2 * n) + 9 * (91 : ℤ) ^ n - 9 := by
      simp only [x, pow_three_mul_eq, pow_two_mul_eq]; ring
    rw [hA, hB] at hkey
    have hrat : ((9 * u n : ℤ) : ℚ) =
        9 * (((LinearRecurrence.lucasU (2 : ℤ) 3 n : ℤ) : ℚ) + (3 : ℚ) ^ (n + 1)) := by
      simp only [u, t]; push_cast; ring
    rw [hkey, hrat]
    ring

private lemma lucasV_one_two_abs_lt {n : ℕ} (hn : 1 ≤ n) :
    -(2 : ℤ) ^ n < LinearRecurrence.lucasV (1 : ℤ) 2 n ∧
      LinearRecurrence.lucasV (1 : ℤ) 2 n < (2 : ℤ) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m using Nat.twoStepInduction with
  | zero => rw [zero_add, LinearRecurrence.lucasV_one]; norm_num
  | one =>
    have h := LinearRecurrence.lucasV_add_two (1 : ℤ) 2 0
    simp only [zero_add, LinearRecurrence.lucasV_zero, LinearRecurrence.lucasV_one] at h
    rw [show 1 + 1 = 2 from rfl, h]; norm_num
  | more m ih0 ih1 =>
    have hrec := LinearRecurrence.lucasV_add_two (1 : ℤ) 2 (m + 1)
    rw [show m + 2 + 1 = m + 1 + 2 by omega]
    have hp : (2 : ℤ) ^ (m + 1 + 2) = 2 * (2 : ℤ) ^ (m + 1 + 1) := by ring
    have hp1 : (2 : ℤ) ^ (m + 1 + 1) = 2 * (2 : ℤ) ^ (m + 1) := by ring
    constructor <;> omega

private lemma twenty_mul_pow_two_le_pow_twenty_one {n : ℕ} (hn : 2 ≤ n) :
    20 * (2 : ℤ) ^ n ≤ (21 : ℤ) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h2 : (0 : ℤ) < (2 : ℤ) ^ (m + 2) := by positivity
    rw [show m + 1 + 2 = (m + 2) + 1 from rfl, pow_succ (2 : ℤ) (m + 2),
      pow_succ (21 : ℤ) (m + 2)]
    linarith

/-- Mod-mod representation of the companion Lucas sequence `V_n(1, 2)` (OEIS `A002249`) for all
`n ≥ 1`. -/
theorem lucasOneTwo_eq_modMod {n : ℕ} (hn : 1 ≤ n) :
    ((LinearRecurrence.lucasV (1 : ℤ) 2 n : ℤ) : ℚ) =
      (1 / 4 : ℚ) *
          ((((4 * (21 : ℤ) ^ (n ^ 2 + 3 * n) - 7 * (21 : ℤ) ^ (n ^ 2 + 2 * n) +
                  6 * (21 : ℤ) ^ (n ^ 2 + n)) %
                ((21 : ℤ) ^ (3 * n) - 3 * (21 : ℤ) ^ (2 * n) + 4 * (21 : ℤ) ^ n - 4)) %
              (21 : ℤ) ^ n : ℤ) : ℚ) -
        (2 : ℚ) ^ (n + 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [LinearRecurrence.lucasV_one]; norm_num
  · set s : ℕ → ℤ := LinearRecurrence.lucasV (1 : ℤ) 2
    set u : ℕ → ℤ := fun k ↦ s k + (2 : ℤ) ^ (k + 1)
    set x : ℤ := (21 : ℤ) ^ n
    have hu_rec : ∀ k, u (k + 3) = 3 * u (k + 2) + (-4) * u (k + 1) + 4 * u k := fun k ↦ by
      have h1 := LinearRecurrence.lucasV_add_two (1 : ℤ) 2 (k + 1)
      have h0 := LinearRecurrence.lucasV_add_two (1 : ℤ) 2 k
      simp only [u, s] at h1 h0 ⊢
      rw [show k + 1 + 2 = k + 3 from rfl] at h1
      linear_combination h1 - 2 * h0
    have hb0 := lucasV_one_two_abs_lt hn
    have hb1 := lucasV_one_two_abs_lt (by omega : 1 ≤ n + 1)
    have hb2 := lucasV_one_two_abs_lt (by omega : 1 ≤ n + 2)
    have hp0 : (4 : ℤ) ≤ (2 : ℤ) ^ n := by
      calc (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
        _ ≤ (2 : ℤ) ^ n := pow_le_pow_right₀ (by norm_num) hn2
    have hx_bound : 20 * (2 : ℤ) ^ n ≤ x := twenty_mul_pow_two_le_pow_twenty_one hn2
    have hp1 : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by ring
    have hp2 : (2 : ℤ) ^ (n + 2) = 4 * (2 : ℤ) ^ n := by ring
    have hp3 : (2 : ℤ) ^ (n + 3) = 8 * (2 : ℤ) ^ n := by ring
    have hu0_lo : (2 : ℤ) ^ n < u n := by simp only [u, s]; linarith
    have hu0_hi : u n < 3 * (2 : ℤ) ^ n := by simp only [u, s]; linarith
    have hu1_lo : 2 * (2 : ℤ) ^ n < u (n + 1) := by
      simp only [u, s, show n + 1 + 1 = n + 2 from rfl]; linarith
    have hu1_hi : u (n + 1) < 6 * (2 : ℤ) ^ n := by
      simp only [u, s, show n + 1 + 1 = n + 2 from rfl]; linarith
    have hu2_lo : 4 * (2 : ℤ) ^ n < u (n + 2) := by
      simp only [u, s, show n + 2 + 1 = n + 3 from rfl]; linarith
    have hu2_hi : u (n + 2) < 12 * (2 : ℤ) ^ n := by
      simp only [u, s, show n + 2 + 1 = n + 3 from rfl]; linarith
    have hkey := orderThree_modMod (p₁ := 3) (p₂ := -4) (p₃ := 4) (x := x) (n := n) hu_rec
      (by nlinarith)
      (by have : 0 < x ^ 2 := by positivity
          have : 13 * (2 : ℤ) ^ n ≤ x - 3 - u (n + 1) := by linarith
          nlinarith)
      (by linarith) (by linarith)
    have hs2 : s 2 = -3 := by
      have h := LinearRecurrence.lucasV_add_two (1 : ℤ) 2 0
      simp only [s, zero_add, LinearRecurrence.lucasV_zero, LinearRecurrence.lucasV_one] at h ⊢
      linarith
    have hA : x ^ n * (u 0 * x ^ 3 + (u 1 - 3 * u 0) * x ^ 2 + (u 2 - 3 * u 1 - (-4) * u 0) * x) =
        4 * (21 : ℤ) ^ (n ^ 2 + 3 * n) - 7 * (21 : ℤ) ^ (n ^ 2 + 2 * n) +
          6 * (21 : ℤ) ^ (n ^ 2 + n) := by
      simp only [u, s, LinearRecurrence.lucasV_zero, LinearRecurrence.lucasV_one, hs2]
      norm_num only
      linear_combination 4 * pow_sq_mul_pow_three 21 n - 7 * pow_sq_mul_pow_two 21 n +
        6 * pow_sq_mul_pow 21 n
    have hB : x ^ 3 - 3 * x ^ 2 - (-4) * x - 4 =
        (21 : ℤ) ^ (3 * n) - 3 * (21 : ℤ) ^ (2 * n) + 4 * (21 : ℤ) ^ n - 4 := by
      simp only [x, pow_three_mul_eq, pow_two_mul_eq]; ring
    rw [hA, hB] at hkey
    have hrat : ((4 * u n : ℤ) : ℚ) =
        4 * (((LinearRecurrence.lucasV (1 : ℤ) 2 n : ℤ) : ℚ) + (2 : ℚ) ^ (n + 1)) := by
      simp only [u, s]; push_cast; ring
    rw [hkey, hrat]
    ring

/-! ### §4.4 Degree 3, natural numbers, negative free term -/

private lemma threeStepInduction {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (hstep : ∀ k, P k → P (k + 1) → P (k + 2) → P (k + 3)) (n : ℕ) : P n := by
  suffices P n ∧ P (n + 1) ∧ P (n + 2) from this.1
  induction n with
  | zero => exact ⟨h0, h1, h2⟩
  | succ n ih => exact ⟨ih.2.1, ih.2.2, hstep n ih.1 ih.2.1 ih.2.2⟩

/-- The Tribonacci sequence (OEIS `A000073`): `0, 0, 1, 1, 2, 4, 7, ...`, defined by
`T_0 = 0`, `T_1 = 0`, `T_2 = 1`, and `T_{n + 3} = T_{n + 2} + T_{n + 1} + T_n`. -/
def tribonacci : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | n + 3 => tribonacci (n + 2) + tribonacci (n + 1) + tribonacci n

/-- Recursive characterization of `tribonacci`. -/
theorem tribonacci_def (n : ℕ) :
    tribonacci n = match n with
      | 0 => 0
      | 1 => 0
      | 2 => 1
      | n + 3 => tribonacci (n + 2) + tribonacci (n + 1) + tribonacci n := by
  rcases n with _ | _ | _ | n <;> rfl

/-- Initial value `tribonacci 0 = 0`. -/
@[simp, grind =] theorem tribonacci_zero : tribonacci 0 = 0 := by rfl

/-- Initial value `tribonacci 1 = 0`. -/
@[simp, grind =] theorem tribonacci_one : tribonacci 1 = 0 := by rfl

/-- Initial value `tribonacci 2 = 1`. -/
@[simp, grind =] theorem tribonacci_two : tribonacci 2 = 1 := by rfl

/-- Third-order recurrence `tribonacci (n + 3) = tribonacci (n + 2) + tribonacci (n + 1) +
tribonacci n`. -/
@[simp, grind =]
theorem tribonacci_add_three (n : ℕ) :
    tribonacci (n + 3) = tribonacci (n + 2) + tribonacci (n + 1) + tribonacci n := by rfl

/-- The Tribonacci sequence is C-finite over `ℕ`. -/
theorem isCFinite_tribonacci : LinearRecurrence.IsCFinite tribonacci := by
  rw [LinearRecurrence.isCFinite_iff]
  refine ⟨⟨3, ![1, 1, 1]⟩, fun n ↦ ?_⟩
  rw [Fin.sum_univ_three]
  change tribonacci (n + 3) = 1 * tribonacci n + 1 * tribonacci (n + 1) + 1 * tribonacci (n + 2)
  rw [tribonacci_add_three]; omega

private lemma tribonacci_bound (k : ℕ) :
    (tribonacci (k + 3) : ℤ) + 3 ≤ (2 : ℤ) ^ (k + 2) := by
  induction k using threeStepInduction with
  | h0 | h1 | h2 => decide
  | hstep k ih0 ih1 ih2 =>
    have hrec : (tribonacci (k + 3 + 3) : ℤ) =
        tribonacci (k + 5) + tribonacci (k + 4) + tribonacci (k + 3) := by
      exact_mod_cast tribonacci_add_three (k + 3)
    have hp : (2 : ℤ) ^ (k + 3 + 2) = 8 * (2 : ℤ) ^ (k + 2) := by ring
    have hp1 : (2 : ℤ) ^ (k + 1 + 2) = 2 * (2 : ℤ) ^ (k + 2) := by ring
    have hp2 : (2 : ℤ) ^ (k + 2 + 2) = 4 * (2 : ℤ) ^ (k + 2) := by ring
    rw [show k + 2 + 3 = k + 5 by omega] at ih2
    linarith

/-- Mod-mod representation of the Tribonacci numbers (OEIS `A000073`) for all `n ≥ 1`. -/
theorem tribonacci_eq_modMod {n : ℕ} (hn : 1 ≤ n) :
    (tribonacci n : ℤ) =
      (((2 : ℤ) ^ (n ^ 2 + n)) % ((2 : ℤ) ^ (3 * n) - (2 : ℤ) ^ (2 * n) - (2 : ℤ) ^ n - 1)) %
        (2 : ℤ) ^ n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn2
    set u : ℕ → ℤ := fun m ↦ (tribonacci m : ℤ)
    set x : ℤ := (2 : ℤ) ^ (k + 2)
    have hx_ge : 4 ≤ x := by
      calc (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
        _ ≤ (2 : ℤ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hu_rec : ∀ m, u (m + 3) = 1 * u (m + 2) + 1 * u (m + 1) + 1 * u m := fun m ↦ by
      simp only [u, tribonacci_add_three, Nat.cast_add, one_mul]
    have hb1 : u (k + 2 + 1) + 3 ≤ x := tribonacci_bound k
    have hb2 : u (k + 2 + 2) + 3 ≤ 2 * x := by
      have h := tribonacci_bound (k + 1)
      have hp : (2 : ℤ) ^ (k + 1 + 2) = 2 * x := by simp only [x]; ring
      simpa only [u, show k + 1 + 3 = k + 2 + 2 by omega, hp] using h
    have hb0 : u (k + 2) ≤ u (k + 2 + 1) := by
      cases k with
      | zero => simp [u]
      | succ r =>
        have : u (r + 1 + 2 + 1) = u (r + 3) + u (r + 2) + u (r + 1) := by
          simp only [u, show r + 1 + 2 + 1 = (r + 1) + 3 by omega, tribonacci_add_three,
            Nat.cast_add]
        have : 0 ≤ u (r + 2) := Nat.cast_nonneg _
        have : 0 ≤ u (r + 1) := Nat.cast_nonneg _
        rw [show r + 1 + 2 = r + 3 by omega]
        linarith
    have hdiff_nn : 0 ≤ u (k + 2 + 2) - 1 * u (k + 2 + 1) := by
      have h := hu_rec (k + 1)
      have : 0 ≤ u (k + 2) := Nat.cast_nonneg _
      have : 0 ≤ u (k + 1) := Nat.cast_nonneg _
      rw [show k + 1 + 3 = k + 2 + 2 by omega, show k + 1 + 2 = k + 2 + 1 by omega] at h
      linarith
    have hun_nn : 0 ≤ u (k + 2) := Nat.cast_nonneg _
    have hun1_nn : 0 ≤ u (k + 2 + 1) := Nat.cast_nonneg _
    have hkey := orderThree_modMod (p₁ := 1) (p₂ := 1) (p₃ := 1) (x := x) (n := k + 2) hu_rec
      (by nlinarith) (by nlinarith) (by linarith) (by linarith)
    have hA : x ^ (k + 2) * (u 0 * x ^ 3 + (u 1 - 1 * u 0) * x ^ 2 +
          (u 2 - 1 * u 1 - 1 * u 0) * x) = (2 : ℤ) ^ ((k + 2) ^ 2 + (k + 2)) := by
      simp only [u, tribonacci_zero, tribonacci_one, tribonacci_two, Nat.cast_zero, Nat.cast_one]
      linear_combination pow_sq_mul_pow 2 (k + 2)
    have hB : x ^ 3 - 1 * x ^ 2 - 1 * x - 1 =
        (2 : ℤ) ^ (3 * (k + 2)) - (2 : ℤ) ^ (2 * (k + 2)) - (2 : ℤ) ^ (k + 2) - 1 := by
      simp only [x, pow_three_mul_eq, pow_two_mul_eq, one_mul]
    rw [hA, hB, one_mul] at hkey
    exact hkey.symm

/-- The Padovan sequence (OEIS `A000931`): `1, 0, 0, 1, 0, 1, 1, 1, 2, ...`, defined by
`P_0 = 1`, `P_1 = 0`, `P_2 = 0`, and `P_{n + 3} = P_{n + 1} + P_n`. -/
def padovan : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | n + 3 => padovan (n + 1) + padovan n

/-- Recursive characterization of `padovan`. -/
theorem padovan_def (n : ℕ) :
    padovan n = match n with
      | 0 => 1
      | 1 => 0
      | 2 => 0
      | n + 3 => padovan (n + 1) + padovan n := by
  rcases n with _ | _ | _ | n <;> rfl

/-- Initial value `padovan 0 = 1`. -/
@[simp, grind =] theorem padovan_zero : padovan 0 = 1 := by rfl

/-- Initial value `padovan 1 = 0`. -/
@[simp, grind =] theorem padovan_one : padovan 1 = 0 := by rfl

/-- Initial value `padovan 2 = 0`. -/
@[simp, grind =] theorem padovan_two : padovan 2 = 0 := by rfl

/-- Third-order recurrence `padovan (n + 3) = padovan (n + 1) + padovan n`. -/
@[simp, grind =]
theorem padovan_add_three (n : ℕ) : padovan (n + 3) = padovan (n + 1) + padovan n := by rfl

/-- The Padovan sequence is C-finite over `ℕ`. -/
theorem isCFinite_padovan : LinearRecurrence.IsCFinite padovan := by
  rw [LinearRecurrence.isCFinite_iff]
  refine ⟨⟨3, ![1, 1, 0]⟩, fun n ↦ ?_⟩
  rw [Fin.sum_univ_three]
  change padovan (n + 3) = 1 * padovan n + 1 * padovan (n + 1) + 0 * padovan (n + 2)
  rw [padovan_add_three]; omega

private lemma padovan_bound (k : ℕ) :
    (padovan (k + 3) : ℤ) + 2 ≤ (2 : ℤ) ^ (k + 2) := by
  induction k using threeStepInduction with
  | h0 | h1 | h2 => decide
  | hstep k ih0 ih1 _ =>
    have hrec : (padovan (k + 3 + 3) : ℤ) = padovan (k + 4) + padovan (k + 3) := by
      exact_mod_cast padovan_add_three (k + 3)
    have hp : (2 : ℤ) ^ (k + 3 + 2) = 8 * (2 : ℤ) ^ (k + 2) := by ring
    have hp1 : (2 : ℤ) ^ (k + 1 + 2) = 2 * (2 : ℤ) ^ (k + 2) := by ring
    have hp0 : (0 : ℤ) < (2 : ℤ) ^ (k + 2) := by positivity
    linarith

/-- Mod-mod representation of the Padovan numbers (OEIS `A000931`) for all `n ≥ 1`. -/
theorem padovan_eq_modMod {n : ℕ} (hn : 1 ≤ n) :
    (padovan n : ℤ) =
      (((2 : ℤ) ^ (n ^ 2 + 3 * n) - (2 : ℤ) ^ (n ^ 2 + n)) %
          ((2 : ℤ) ^ (3 * n) - (2 : ℤ) ^ n - 1)) %
        (2 : ℤ) ^ n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn2
    set u : ℕ → ℤ := fun m ↦ (padovan m : ℤ)
    set x : ℤ := (2 : ℤ) ^ (k + 2)
    have hx_ge : 4 ≤ x := by
      calc (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
        _ ≤ (2 : ℤ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hu_rec : ∀ m, u (m + 3) = 0 * u (m + 2) + 1 * u (m + 1) + 1 * u m := fun m ↦ by
      simp only [u, padovan_add_three, Nat.cast_add, zero_mul, one_mul, zero_add]
    have hb1 : u (k + 2 + 1) + 2 ≤ x := padovan_bound k
    have hb2 : u (k + 2 + 2) + 2 ≤ 2 * x := by
      have h := padovan_bound (k + 1)
      have hp : (2 : ℤ) ^ (k + 1 + 2) = 2 * x := by simp only [x]; ring
      simpa only [u, show k + 1 + 3 = k + 2 + 2 by omega, hp] using h
    have hb0 : u (k + 2) + 2 ≤ x := by
      cases k with
      | zero => simp only [u, x, zero_add, padovan_two]; norm_num
      | succ r =>
        have h := padovan_bound r
        have hp : (2 : ℤ) ^ (r + 2) ≤ (2 : ℤ) ^ (r + 1 + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        simp only [u, x]
        rw [show r + 1 + 2 = r + 3 by omega]
        linarith
    have hun_nn : 0 ≤ u (k + 2) := Nat.cast_nonneg _
    have hun1_nn : 0 ≤ u (k + 2 + 1) := Nat.cast_nonneg _
    have hun2_nn : 0 ≤ u (k + 2 + 2) := Nat.cast_nonneg _
    have hkey := orderThree_modMod (p₁ := 0) (p₂ := 1) (p₃ := 1) (x := x) (n := k + 2) hu_rec
      (by nlinarith) (by nlinarith) (by linarith) (by linarith)
    have hA : x ^ (k + 2) * (u 0 * x ^ 3 + (u 1 - 0 * u 0) * x ^ 2 +
          (u 2 - 0 * u 1 - 1 * u 0) * x) =
        (2 : ℤ) ^ ((k + 2) ^ 2 + 3 * (k + 2)) - (2 : ℤ) ^ ((k + 2) ^ 2 + (k + 2)) := by
      simp only [u, padovan_zero, padovan_one, padovan_two, Nat.cast_zero, Nat.cast_one]
      linear_combination pow_sq_mul_pow_three 2 (k + 2) - pow_sq_mul_pow 2 (k + 2)
    have hB : x ^ 3 - 0 * x ^ 2 - 1 * x - 1 =
        (2 : ℤ) ^ (3 * (k + 2)) - (2 : ℤ) ^ (k + 2) - 1 := by
      simp only [x, pow_three_mul_eq]; ring
    rw [hA, hB, one_mul] at hkey
    exact hkey.symm

/-- Narayana's cows sequence (OEIS `A000930`): `1, 1, 1, 2, 3, 4, 6, 9, ...`, defined by
`N_0 = 1`, `N_1 = 1`, `N_2 = 1`, and `N_{n + 3} = N_{n + 2} + N_n`. -/
def narayanaCows : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => narayanaCows (n + 2) + narayanaCows n

/-- Recursive characterization of `narayanaCows`. -/
theorem narayanaCows_def (n : ℕ) :
    narayanaCows n = match n with
      | 0 => 1
      | 1 => 1
      | 2 => 1
      | n + 3 => narayanaCows (n + 2) + narayanaCows n := by
  rcases n with _ | _ | _ | n <;> rfl

/-- Initial value `narayanaCows 0 = 1`. -/
@[simp, grind =] theorem narayanaCows_zero : narayanaCows 0 = 1 := by rfl

/-- Initial value `narayanaCows 1 = 1`. -/
@[simp, grind =] theorem narayanaCows_one : narayanaCows 1 = 1 := by rfl

/-- Initial value `narayanaCows 2 = 1`. -/
@[simp, grind =] theorem narayanaCows_two : narayanaCows 2 = 1 := by rfl

/-- Third-order recurrence `narayanaCows (n + 3) = narayanaCows (n + 2) + narayanaCows n`. -/
@[simp, grind =]
theorem narayanaCows_add_three (n : ℕ) :
    narayanaCows (n + 3) = narayanaCows (n + 2) + narayanaCows n := by rfl

/-- Narayana's cows sequence is C-finite over `ℕ`. -/
theorem isCFinite_narayanaCows : LinearRecurrence.IsCFinite narayanaCows := by
  rw [LinearRecurrence.isCFinite_iff]
  refine ⟨⟨3, ![1, 0, 1]⟩, fun n ↦ ?_⟩
  rw [Fin.sum_univ_three]
  change narayanaCows (n + 3) =
    1 * narayanaCows n + 0 * narayanaCows (n + 1) + 1 * narayanaCows (n + 2)
  rw [narayanaCows_add_three]; omega

private lemma narayanaCows_le_succ (m : ℕ) : narayanaCows m ≤ narayanaCows (m + 1) := by
  rcases m with _ | _ | m
  · decide
  · decide
  · have h := narayanaCows_add_three m
    rw [show m + 1 + 1 + 1 = m + 3 from rfl, show m + 1 + 1 = m + 2 from rfl]
    omega

private lemma narayanaCows_mono {a b : ℕ} (hab : a ≤ b) : narayanaCows a ≤ narayanaCows b :=
  monotone_nat_of_le_succ narayanaCows_le_succ hab

private lemma narayanaCows_bound (k : ℕ) :
    (narayanaCows (k + 4) : ℤ) + 3 ≤ (2 : ℤ) ^ (k + 3) := by
  induction k using threeStepInduction with
  | h0 | h1 | h2 => decide
  | hstep k ih0 _ ih2 =>
    have hrec : (narayanaCows (k + 3 + 4) : ℤ) =
        narayanaCows (k + 6) + narayanaCows (k + 4) := by
      exact_mod_cast narayanaCows_add_three (k + 4)
    have hp : (2 : ℤ) ^ (k + 3 + 3) = 8 * (2 : ℤ) ^ (k + 3) := by ring
    have hp2 : (2 : ℤ) ^ (k + 2 + 3) = 4 * (2 : ℤ) ^ (k + 3) := by ring
    have hp0 : (0 : ℤ) < (2 : ℤ) ^ (k + 3) := by positivity
    rw [show k + 2 + 4 = k + 6 by omega] at ih2
    linarith

/-- Mod-mod representation of Narayana's cows sequence (OEIS `A000930`) for all `n ≥ 1`. -/
theorem narayanaCows_eq_modMod {n : ℕ} (hn : 1 ≤ n) :
    (narayanaCows n : ℤ) =
      (((2 : ℤ) ^ (n ^ 2 + 3 * n)) % ((2 : ℤ) ^ (3 * n) - (2 : ℤ) ^ (2 * n) - 1)) %
        (2 : ℤ) ^ n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3
    · have h2 : narayanaCows 2 = 1 := rfl
      rw [h2]; norm_num
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn3
      set u : ℕ → ℤ := fun m ↦ (narayanaCows m : ℤ)
      set x : ℤ := (2 : ℤ) ^ (k + 3)
      have hx_ge : 8 ≤ x := by
        calc (8 : ℤ) = (2 : ℤ) ^ 3 := by norm_num
          _ ≤ (2 : ℤ) ^ (k + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hu_rec : ∀ m, u (m + 3) = 1 * u (m + 2) + 0 * u (m + 1) + 1 * u m := fun m ↦ by
        simp only [u, narayanaCows_add_three, Nat.cast_add, one_mul, zero_mul, add_zero]
      have hb1 : u (k + 3 + 1) + 3 ≤ x := narayanaCows_bound k
      have hdiff_eq : u (k + 3 + 2) - 1 * u (k + 3 + 1) = u (k + 2) := by
        have h := hu_rec (k + 2)
        rw [show k + 2 + 3 = k + 3 + 2 by omega, show k + 2 + 2 = k + 3 + 1 by omega] at h
        linarith
      have hmono0 : u (k + 2) ≤ u (k + 3 + 1) := Nat.cast_le.mpr (narayanaCows_mono (by omega))
      have hmono1 : u (k + 3) ≤ u (k + 3 + 1) := Nat.cast_le.mpr (narayanaCows_mono (by omega))
      have hun_nn : 0 ≤ u (k + 3) := Nat.cast_nonneg _
      have hun1_nn : 0 ≤ u (k + 3 + 1) := Nat.cast_nonneg _
      have huk2_nn : 0 ≤ u (k + 2) := Nat.cast_nonneg _
      have hkey := orderThree_modMod (p₁ := 1) (p₂ := 0) (p₃ := 1) (x := x) (n := k + 3) hu_rec
        (by rw [hdiff_eq]; nlinarith) (by rw [hdiff_eq]; nlinarith) (by linarith) (by linarith)
      have hA : x ^ (k + 3) * (u 0 * x ^ 3 + (u 1 - 1 * u 0) * x ^ 2 +
            (u 2 - 1 * u 1 - 0 * u 0) * x) = (2 : ℤ) ^ ((k + 3) ^ 2 + 3 * (k + 3)) := by
        simp only [u, narayanaCows_zero, narayanaCows_one, narayanaCows_two, Nat.cast_one]
        linear_combination pow_sq_mul_pow_three 2 (k + 3)
      have hB : x ^ 3 - 1 * x ^ 2 - 0 * x - 1 =
          (2 : ℤ) ^ (3 * (k + 3)) - (2 : ℤ) ^ (2 * (k + 3)) - 1 := by
        simp only [x, pow_three_mul_eq, pow_two_mul_eq]; ring
      rw [hA, hB, one_mul] at hkey
      exact hkey.symm

end Papers.arxiv_2502_16928
