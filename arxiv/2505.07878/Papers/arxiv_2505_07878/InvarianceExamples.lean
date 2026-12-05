module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eteri Samsonadze, "The sufficient
   conditions for insolvability of some Diophantine equations of $n$-th degree",
   arXiv:2505.07878 (arXiv:2505.07878v1), https://arxiv.org/abs/2505.07878. Original paper
   copyright (c) 2025 Eteri Samsonadze, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Papers.arxiv_2505_07878.Preliminaries

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_07878.SolutionInvariance

/-!
# Section 2 Examples, Diophantine Applications, and Statement-Discrepancy Counterexamples

Formalization of the concrete scaling-invariance families, Diophantine examples, and localized
statement-discrepancy counterexamples and repaired statements in Section 2 of Eteri Samsonadze,
*The sufficient conditions for insolvability of some Diophantine equations of $n$-th degree*
(`arXiv:2505.07878v1`, <https://arxiv.org/abs/2505.07878>).

## Main declarations

* **Example 1 and Section 2 statement discrepancies**:
  `powerSumSolCount_two_mul_three_pow`, `printed_eq_2_6_counterexample`,
  `powerSumSolCount_four_mul_five_pow`, `printed_lem_2_4_counterexample`.
* **Example 2 invariance families**:
  `powerSumSolCount_two_pow_mul`, `powerSumSolCount_two_mul`,
  `powerSumSolCount_two_mul_three_pow_mul`, `powerSumSolCount_four_mul_five_pow_mul`,
  `powerSumSolCount_two_mul_two_three`, `powerSumSolCount_four_mul_two_five`,
  `powerSumSolCount_two_four_mul_three_five`, `powerSumSolCount_two_four_mul_two_three_five`,
  `powerSumSolCount_120_mul_primes`, `powerSumSolCount_two_10_mul_primes`.
* **Diophantine applications**:
  `not_exists_powerSum_three_six_233280`, `powerSumSolCount_three_six_233280`,
  `powerSumSolCount_seven_four_73728`, `powerSumSolCount_three_two_four_pow`,
  `not_exists_powerSum_three_two_four_pow`, `not_exists_int_sum_sq_three_four_pow`.

## Source correspondence

`main.tex` (`arXiv:2505.07878v1`), Section 2 (ll. 171–182,
267–270, 301–375):

* `\label{ex-1}`, `\eqref{eq-2-5}`, `\eqref{eq-2-6}`: `powerSumSolCount_two_mul_three_pow`,
  `printed_eq_2_6_counterexample`, `powerSumSolCount_four_mul_five_pow`.
* `\label{lem-2-4}` fixed-`b` counterexample: `printed_lem_2_4_counterexample`.
* `\label{ex-2}`, `\eqref{eq-2-14}`–`\eqref{eq-2-22}`: `powerSumSolCount_two_pow_mul` through
  `powerSumSolCount_two_10_mul_primes`.
* `\eqref{eq-2-23}`, `\eqref{eq-2-24}`, `\eqref{eq-2-25}`:
  `not_exists_powerSum_three_six_233280`, `powerSumSolCount_three_six_233280`,
  `powerSumSolCount_seven_four_73728`, `powerSumSolCount_three_two_four_pow`,
  `not_exists_powerSum_three_two_four_pow`, `not_exists_int_sum_sq_three_four_pow`.

## Formalization Notes

1. `\eqref{eq-2-6}` (l. 178) prints the right-hand exponent as `n` instead of `4n`;
   `printed_eq_2_6_counterexample` gives a counterexample (`m = 2, n = 2, s = 1, b = 5`), and
   `powerSumSolCount_four_mul_five_pow` proves the repaired statement.
2. `\label{lem-2-4}` (ll. 267–270) fixes `b` in the hypothesis instead of quantifying over all
   nonnegative `b'`; `printed_lem_2_4_counterexample` gives a counterexample (`m = 2, n = 3,
   b = 851, p = ![7, 3]`), while `powerSumSolCount_mul_prod_pow_eq` in `SolutionInvariance`
   proves the repaired statement.
-/

public section

namespace Papers.arxiv_2505_07878

section ExamplesAndErrata

/-- For `1 ≤ n` and `1 ≤ s`,
`powerSumSolCount 2 (2 * n) (b * (3 ^ s) ^ (2 * n)) = powerSumSolCount 2 (2 * n) b`. -/
theorem powerSumSolCount_two_mul_three_pow {n s b : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    powerSumSolCount 2 (2 * n) (b * (3 ^ s) ^ (2 * n)) = powerSumSolCount 2 (2 * n) b := by
  simpa using powerSumSolCount_mul_pow_totient_mul_eq_of_prime
    Nat.prime_three (le_refl 3) hn (by decide : 2 < 3) hs

/-- Counterexample showing that replacing exponent `4 * n` with `n` on the right-hand side is
false: at `m = 2`, `n = 2`, `s = 1`, and `b = 5`,
`powerSumSolCount 2 (4 * 2) (5 * (5 ^ 1) ^ (4 * 2)) ≠ powerSumSolCount 2 2 5`. -/
theorem printed_eq_2_6_counterexample :
    ∃ m n s b : ℕ, 2 ≤ m ∧ m ≤ 4 ∧ 2 ≤ n ∧ 1 ≤ s ∧
      powerSumSolCount m (4 * n) (b * (5 ^ s) ^ (4 * n)) ≠ powerSumSolCount m n b := by
  refine ⟨2, 2, 1, 5, by decide, by decide, by decide, by decide, ?_⟩
  have hlhs_zero : powerSumSolCount 2 (4 * 2) (5 * (5 ^ 1) ^ (4 * 2)) = 0 := by
    have h4 : powerSumSolCount 2 (4 * 2) (5 * (5 ^ 1) ^ (4 * 2)) =
        powerSumSolCount 2 (4 * 2) 5 := by
      simpa using powerSumSolCount_mul_pow_totient_mul_eq_of_prime (b := 5)
        Nat.prime_five (by decide : 3 ≤ 5) (by decide : 1 ≤ 2) (by decide : 2 < 5) (le_refl 1)
    rw [h4, powerSumSolCount_eq_zero_iff (by decide : 1 ≤ 4 * 2)]
    rintro ⟨x, hx⟩
    rw [powerSum_two] at hx
    have hx0 : x 0 ≤ 1 := by
      by_contra h
      have h2 : 2 ≤ x 0 := by omega
      have hpow : 256 ≤ x 0 ^ (4 * 2) := by
        calc
          256 = 2 ^ (4 * 2) := by norm_num
          _ ≤ x 0 ^ (4 * 2) := Nat.pow_le_pow_left h2 (4 * 2)
      omega
    have hx1 : x 1 ≤ 1 := by
      by_contra h
      have h2 : 2 ≤ x 1 := by omega
      have hpow : 256 ≤ x 1 ^ (4 * 2) := by
        calc
          256 = 2 ^ (4 * 2) := by norm_num
          _ ≤ x 1 ^ (4 * 2) := Nat.pow_le_pow_left h2 (4 * 2)
      omega
    interval_cases h0 : x 0 <;> interval_cases h1 : x 1 <;> norm_num at hx
  have hrhs_pos : 0 < powerSumSolCount 2 2 5 := by
    rw [pos_powerSumSolCount_iff (by decide : 1 ≤ 2)]
    exact ⟨![1, 2], by simp [powerSum_two]⟩
  omega

/-- For `m ≤ 4`, `1 ≤ n`, and `1 ≤ s`,
`powerSumSolCount m (4 * n) (b * (5 ^ s) ^ (4 * n)) = powerSumSolCount m (4 * n) b`. -/
theorem powerSumSolCount_four_mul_five_pow {m n s b : ℕ} (hm : m ≤ 4) (hn : 1 ≤ n) (hs : 1 ≤ s) :
    powerSumSolCount m (4 * n) (b * (5 ^ s) ^ (4 * n)) = powerSumSolCount m (4 * n) b := by
  simpa using powerSumSolCount_mul_pow_totient_mul_eq_of_prime
    Nat.prime_five (by decide : 3 ≤ 5) hn (by omega : m < 5) hs

private theorem cube_mod_nine_cases (a : ℕ) :
    a ^ 3 % 9 = 0 ∨ a ^ 3 % 9 = 1 ∨ a ^ 3 % 9 = 8 := by
  have hm : a ^ 3 % 9 = (a % 9) ^ 3 % 9 := by simp [Nat.pow_mod]
  rw [hm]
  have hlt : a % 9 < 9 := Nat.mod_lt a (by decide)
  interval_cases a % 9 <;> decide

private theorem powerSumSolCount_two_cube_851 : powerSumSolCount 2 3 851 = 0 := by
  rw [powerSumSolCount_eq_zero_iff (by decide : 1 ≤ 3)]
  rintro ⟨x, hx⟩
  rw [powerSum_two] at hx
  have hmod : (x 0 ^ 3 + x 1 ^ 3) % 9 = 851 % 9 := congrArg (· % 9) hx
  rcases cube_mod_nine_cases (x 0) with h0 | h0 | h0 <;>
    rcases cube_mod_nine_cases (x 1) with h1 | h1 | h1 <;>
    omega

private theorem powerSumSolCount_one_cube_851_mul {q s : ℕ} (hq : ¬ 23 ∣ q) :
    powerSumSolCount 1 3 (851 * (q ^ s) ^ 3) = 0 ∧ powerSumSolCount 1 3 851 = 0 := by
  have hrhs : powerSumSolCount 1 3 851 = 0 := by
    rw [powerSumSolCount_eq_zero_iff (by decide : 1 ≤ 3)]
    rintro ⟨x, hx⟩
    rw [powerSum_def, Fin.sum_univ_one] at hx
    have hmod : x 0 ^ 3 % 9 = 851 % 9 := congrArg (· % 9) hx
    rcases cube_mod_nine_cases (x 0) with h0 | h0 | h0 <;> omega
  refine ⟨?_, hrhs⟩
  rw [powerSumSolCount_eq_zero_iff (by decide : 1 ≤ 3)]
  rintro ⟨x, hx⟩
  rw [powerSum_def, Fin.sum_univ_one] at hx
  have hp23 : Nat.Prime 23 := by decide
  have hdvd_rhs : 23 ∣ 851 * (q ^ s) ^ 3 := dvd_mul_of_dvd_left (by decide) _
  have hdvd_x : 23 ∣ x 0 := hp23.dvd_of_dvd_pow (hx.symm ▸ hdvd_rhs)
  have h23sq_x : 23 ^ 2 ∣ x 0 ^ 3 := by
    have h3 : 23 ^ 3 ∣ x 0 ^ 3 := pow_dvd_pow_of_dvd hdvd_x 3
    exact (pow_dvd_pow 23 (by decide : 2 ≤ 3)).trans h3
  have h23sq_rhs : 23 ^ 2 ∣ 851 * (q ^ s) ^ 3 := hx ▸ h23sq_x
  have hcop : Nat.Coprime (23 ^ 2) ((q ^ s) ^ 3) :=
    ((hp23.coprime_iff_not_dvd.mpr hq).pow_right s).pow_right 3 |>.pow_left 2
  have h23sq_851 : 23 ^ 2 ∣ 851 := hcop.dvd_of_dvd_mul_right h23sq_rhs
  norm_num at h23sq_851

/-- Counterexample showing that single-prime scaling invariance at a single fixed `b` (even for
all `m' ≤ mBound i` and all `1 ≤ s`) does not imply scaling invariance at `b * (p 0 * p 1) ^ n`:
for `m = 2`, `n = 3`, `b = 851`, and `p = ![7, 3]`, all single-prime solution counts vanish
while `8 ^ 3 + 199 ^ 3 = 851 * (7 * 3) ^ 3`. -/
theorem printed_lem_2_4_counterexample :
    ∃ (m n b : ℕ) (p mBound : Fin 2 → ℕ),
      2 ≤ m ∧ 2 ≤ n ∧ (∀ i, (p i).Prime) ∧ p 0 ≠ p 1 ∧ (∀ i, m ≤ mBound i) ∧
      (∀ m' i s, m' ≤ mBound i → 1 ≤ s →
        powerSumSolCount m' n (b * (p i ^ s) ^ n) = powerSumSolCount m' n b) ∧
      powerSumSolCount m n (b * (p 0 * p 1) ^ n) ≠ powerSumSolCount m n b := by
  refine ⟨2, 3, 851, ![7, 3], ![2, 2], by decide, by decide, ?_, by decide, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro m' i s hm' hs
    have hm'2 : m' ≤ 2 := by fin_cases i <;> exact hm'
    interval_cases m'
    · have h0_lhs : powerSumSolCount 0 3 (851 * ((![7, 3] : Fin 2 → ℕ) i ^ s) ^ 3) = 0 := by
        rw [powerSumSolCount_eq_zero_iff (by decide : 1 ≤ 3)]
        rintro ⟨x, hx⟩
        rw [powerSum_def, Fin.sum_univ_zero] at hx
        have hpos : 0 < 851 * ((![7, 3] : Fin 2 → ℕ) i ^ s) ^ 3 := by
          have hp_pos : 0 < (![7, 3] : Fin 2 → ℕ) i := by fin_cases i <;> decide
          positivity
        omega
      have h0_rhs : powerSumSolCount 0 3 851 = 0 := by
        rw [powerSumSolCount_eq_zero_iff (by decide : 1 ≤ 3)]
        rintro ⟨x, hx⟩
        rw [powerSum_def, Fin.sum_univ_zero] at hx
        omega
      rw [h0_lhs, h0_rhs]
    · fin_cases i
      · exact (powerSumSolCount_one_cube_851_mul (q := 7) (s := s) (by decide)).1.trans
          (powerSumSolCount_one_cube_851_mul (q := 7) (s := s) (by decide)).2.symm
      · exact (powerSumSolCount_one_cube_851_mul (q := 3) (s := s) (by decide)).1.trans
          (powerSumSolCount_one_cube_851_mul (q := 3) (s := s) (by decide)).2.symm
    · rw [powerSumSolCount_two_cube_851, powerSumSolCount_eq_zero_iff (by decide : 1 ≤ 3)]
      fin_cases i
      · rintro ⟨x, hx⟩
        rw [powerSum_two] at hx
        have h7 : (7 ^ s) ^ 3 % 9 = 1 := by
          have h343 : 7 ^ 3 ≡ 1 [MOD 9] := by decide
          have hmod : (7 ^ 3) ^ s ≡ 1 ^ s [MOD 9] := h343.pow s
          rw [← pow_mul, mul_comm, pow_mul]
          simpa [Nat.ModEq] using hmod
        have hmod : (x 0 ^ 3 + x 1 ^ 3) % 9 = (851 * (7 ^ s) ^ 3) % 9 := congrArg (· % 9) hx
        rw [Nat.mul_mod, h7, mul_one, Nat.mod_mod] at hmod
        rcases cube_mod_nine_cases (x 0) with h0 | h0 | h0 <;>
          rcases cube_mod_nine_cases (x 1) with h1 | h1 | h1 <;>
          omega
      · rintro ⟨x, hx⟩
        rw [powerSum_two] at hx
        have hcube7 : ∀ a : ℕ, a ^ 3 % 7 = 0 ∨ a ^ 3 % 7 = 1 ∨ a ^ 3 % 7 = 6 := by
          intro a
          have hm : a ^ 3 % 7 = (a % 7) ^ 3 % 7 := by simp [Nat.pow_mod]
          rw [hm]
          have hlt : a % 7 < 7 := Nat.mod_lt a (by decide)
          interval_cases a % 7 <;> decide
        have hpow3_7 : ∀ k : ℕ, ((3 ^ k) ^ 3) % 7 = 1 ∨ ((3 ^ k) ^ 3) % 7 = 6 := by
          intro k
          have h27 : (3 ^ k) ^ 3 = 27 ^ k := by
            rw [← pow_mul, mul_comm, pow_mul]
            norm_num
          rw [h27]
          have hmod : 27 ^ k % 7 = (27 % 7) ^ k % 7 := by simp [Nat.pow_mod]
          rw [hmod]
          have hmod6 : (27 % 7) ^ k % 7 = 6 ^ k % 7 := by norm_num
          rw [hmod6]
          rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · have : 6 ^ (m + m) = 36 ^ m := by
              rw [← two_mul, pow_mul]
              norm_num
            rw [this, Nat.pow_mod]
            norm_num
          · have : 6 ^ (2 * m + 1) = 36 ^ m * 6 := by
              rw [pow_add, pow_mul, pow_one]
              norm_num
            rw [this, Nat.mul_mod, Nat.pow_mod]
            norm_num
        have hmod : (x 0 ^ 3 + x 1 ^ 3) % 7 = (851 * (3 ^ s) ^ 3) % 7 := congrArg (· % 7) hx
        rw [Nat.mul_mod] at hmod
        rcases hpow3_7 s with h3s | h3s <;>
          rcases hcube7 (x 0) with h0 | h0 | h0 <;>
          rcases hcube7 (x 1) with h1 | h1 | h1 <;>
          omega
  · have hlhs_pos : 0 < powerSumSolCount 2 3 (851 * (7 * 3) ^ 3) := by
      rw [pos_powerSumSolCount_iff (by decide : 1 ≤ 3)]
      refine ⟨![8, 199], ?_⟩
      simp [powerSum_two]
    have hrhs_zero : powerSumSolCount 2 3 851 = 0 := powerSumSolCount_two_cube_851
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

/-- For `1 ≤ n`, `1 ≤ k`, `1 ≤ s`, and `m ≤ 2 ^ (k + 1) - 1`,
`powerSumSolCount m (2 ^ k * n) (b * (2 ^ s) ^ (2 ^ k * n)) =
powerSumSolCount m (2 ^ k * n) b`. -/
theorem powerSumSolCount_two_pow_mul {m n k s b : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hs : 1 ≤ s) (hm : m ≤ 2 ^ (k + 1) - 1) :
    powerSumSolCount m (2 ^ k * n) (b * (2 ^ s) ^ (2 ^ k * n)) =
      powerSumSolCount m (2 ^ k * n) b := by
  have htot : (2 ^ (k + 1)).totient = 2 ^ k := by
    rw [Nat.totient_prime_pow_succ Nat.prime_two k]
    norm_num
  have hpk : 3 ≤ 2 ^ (k + 1) := by
    have : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [← htot]
  exact powerSumSolCount_mul_pow_totient_mul_eq Nat.prime_two (by omega) hpk hn hs hm

/-- For `1 ≤ n`, `1 ≤ s`, and `m ≤ 3`,
`powerSumSolCount m (2 * n) (b * (2 ^ s) ^ (2 * n)) = powerSumSolCount m (2 * n) b`. -/
theorem powerSumSolCount_two_mul {m n s b : ℕ}
    (hn : 1 ≤ n) (hs : 1 ≤ s) (hm : m ≤ 3) :
    powerSumSolCount m (2 * n) (b * (2 ^ s) ^ (2 * n)) = powerSumSolCount m (2 * n) b := by
  simpa using powerSumSolCount_two_pow_mul (k := 1) hn (le_refl 1) hs (by simpa using hm)

/-- For `1 ≤ n`, `1 ≤ k`, `1 ≤ s`, and `m ≤ 3 ^ (k + 1) - 1`,
`powerSumSolCount m (2 * 3 ^ k * n) (b * (3 ^ s) ^ (2 * 3 ^ k * n)) =
powerSumSolCount m (2 * 3 ^ k * n) b`. -/
theorem powerSumSolCount_two_mul_three_pow_mul {m n k s b : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hs : 1 ≤ s) (hm : m ≤ 3 ^ (k + 1) - 1) :
    powerSumSolCount m (2 * 3 ^ k * n) (b * (3 ^ s) ^ (2 * 3 ^ k * n)) =
      powerSumSolCount m (2 * 3 ^ k * n) b := by
  have htot : (3 ^ (k + 1)).totient = 2 * 3 ^ k := by
    rw [Nat.totient_prime_pow_succ Nat.prime_three k]
    ring
  have hpk : 3 ≤ 3 ^ (k + 1) := by
    have : 3 ^ 1 ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [← htot]
  exact powerSumSolCount_mul_pow_totient_mul_eq Nat.prime_three (by omega) hpk hn hs hm

/-- For `1 ≤ n`, `1 ≤ k`, `1 ≤ s`, and `m ≤ 5 ^ (k + 1) - 1`,
`powerSumSolCount m (4 * 5 ^ k * n) (b * (5 ^ s) ^ (4 * 5 ^ k * n)) =
powerSumSolCount m (4 * 5 ^ k * n) b`. -/
theorem powerSumSolCount_four_mul_five_pow_mul {m n k s b : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hs : 1 ≤ s) (hm : m ≤ 5 ^ (k + 1) - 1) :
    powerSumSolCount m (4 * 5 ^ k * n) (b * (5 ^ s) ^ (4 * 5 ^ k * n)) =
      powerSumSolCount m (4 * 5 ^ k * n) b := by
  have htot : (5 ^ (k + 1)).totient = 4 * 5 ^ k := by
    rw [Nat.totient_prime_pow_succ Nat.prime_five k]
    ring
  have hpk : 3 ≤ 5 ^ (k + 1) := by
    have : 5 ^ 1 ≤ 5 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [← htot]
  exact powerSumSolCount_mul_pow_totient_mul_eq Nat.prime_five (by omega) hpk hn hs hm

private theorem powerSumSolCount_mul_primes_helper {m n l : ℕ} (hn : 0 < n) (p e : Fin l → ℕ)
    (b : ℕ)
    (hspec : ∀ i : Fin l, ∃ k : ℕ, 1 ≤ k ∧ 3 ≤ p i ^ k ∧ (p i ^ k).totient ∣ n ∧
      (p i).Prime ∧ m ≤ p i ^ k - 1) :
    powerSumSolCount m n (b * (∏ i : Fin l, p i ^ e i) ^ n) = powerSumSolCount m n b := by
  refine powerSumSolCount_mul_prod_phiDivisor_eq p e b (fun i ↦ ?_) (fun i ↦ ?_)
  · obtain ⟨k, hk, hpk, hdvd, hp, _⟩ := hspec i
    exact (isPhiDivisor_iff_exists hn).mpr ⟨hp, k, hk, hpk, hdvd⟩
  · obtain ⟨k, hk, hpk, hdvd, hp, hm_le⟩ := hspec i
    have hpi : IsPhiDivisor n (p i) := (isPhiDivisor_iff_exists hn).mpr ⟨hp, k, hk, hpk, hdvd⟩
    have hdeg_le : k ≤ phiDivisorDeg n (p i) := (phiDivisorDeg_spec hpi).2.2.2 k hk hpk hdvd
    have hpow_le : p i ^ k ≤ p i ^ phiDivisorDeg n (p i) :=
      Nat.pow_le_pow_right hp.pos hdeg_le
    omega

/-- For `1 ≤ n` and any `s₁ s₂ b : ℕ`,
`powerSumSolCount 2 (2 * n) (b * (2 ^ s₁ * 3 ^ s₂) ^ (2 * n)) =
powerSumSolCount 2 (2 * n) b`. -/
theorem powerSumSolCount_two_mul_two_three {n s₁ s₂ b : ℕ} (hn : 1 ≤ n) :
    powerSumSolCount 2 (2 * n) (b * (2 ^ s₁ * 3 ^ s₂) ^ (2 * n)) =
      powerSumSolCount 2 (2 * n) b := by
  have hprod : 2 ^ s₁ * 3 ^ s₂ = ∏ i : Fin 2, (![2, 3] i) ^ (![s₁, s₂] i) := by
    simp [Fin.prod_univ_two]
  rw [hprod]
  refine powerSumSolCount_mul_prod_phiDivisor_two_eq ![2, 3] ![s₁, s₂] b fun i ↦ ?_
  fin_cases i
  · exact isPhiDivisor_two_of_even (by omega) ⟨n, by ring⟩
  · exact isPhiDivisor_three_of_even (by omega) ⟨n, by ring⟩

/-- For `m ≤ 4`, `1 ≤ n`, and any `s₁ s₂ b : ℕ`,
`powerSumSolCount m (4 * n) (b * (2 ^ s₁ * 5 ^ s₂) ^ (4 * n)) =
powerSumSolCount m (4 * n) b`. -/
theorem powerSumSolCount_four_mul_two_five {m n s₁ s₂ b : ℕ} (hm : m ≤ 4) (hn : 1 ≤ n) :
    powerSumSolCount m (4 * n) (b * (2 ^ s₁ * 5 ^ s₂) ^ (4 * n)) =
      powerSumSolCount m (4 * n) b := by
  have hprod : 2 ^ s₁ * 5 ^ s₂ = ∏ i : Fin 2, (![2, 5] i) ^ (![s₁, s₂] i) := by
    simp [Fin.prod_univ_two]
  rw [hprod]
  refine powerSumSolCount_mul_primes_helper (by omega) ![2, 5] ![s₁, s₂] b fun i ↦ ?_
  fin_cases i <;> dsimp
  · exact ⟨3, by decide, by decide,
      ⟨n, by rw [Nat.totient_prime_pow Nat.prime_two (by decide)]; norm_num⟩,
      Nat.prime_two, by omega⟩
  · exact ⟨1, by decide, by decide,
      ⟨n, by rw [pow_one, Nat.totient_prime Nat.prime_five]⟩,
      Nat.prime_five, hm⟩

/-- For `1 ≤ n` and any `s₁ s₂ b : ℕ`,
`powerSumSolCount 2 (4 * n) (b * (3 ^ s₁ * 5 ^ s₂) ^ (4 * n)) =
powerSumSolCount 2 (4 * n) b`. -/
theorem powerSumSolCount_two_four_mul_three_five {n s₁ s₂ b : ℕ} (hn : 1 ≤ n) :
    powerSumSolCount 2 (4 * n) (b * (3 ^ s₁ * 5 ^ s₂) ^ (4 * n)) =
      powerSumSolCount 2 (4 * n) b := by
  have hprod : 3 ^ s₁ * 5 ^ s₂ = ∏ i : Fin 2, (![3, 5] i) ^ (![s₁, s₂] i) := by
    simp [Fin.prod_univ_two]
  rw [hprod]
  refine powerSumSolCount_mul_primes_helper (by omega) ![3, 5] ![s₁, s₂] b fun i ↦ ?_
  fin_cases i <;> dsimp
  · exact ⟨1, by decide, by decide,
      ⟨2 * n, by rw [pow_one, Nat.totient_prime Nat.prime_three]; ring⟩,
      Nat.prime_three, by decide⟩
  · exact ⟨1, by decide, by decide,
      ⟨n, by rw [pow_one, Nat.totient_prime Nat.prime_five]⟩,
      Nat.prime_five, by decide⟩

/-- For `1 ≤ n` and any `s₁ s₂ s₃ b : ℕ`,
`powerSumSolCount 2 (4 * n) (b * (2 ^ s₁ * 3 ^ s₂ * 5 ^ s₃) ^ (4 * n)) =
powerSumSolCount 2 (4 * n) b`. -/
theorem powerSumSolCount_two_four_mul_two_three_five {n s₁ s₂ s₃ b : ℕ} (hn : 1 ≤ n) :
    powerSumSolCount 2 (4 * n) (b * (2 ^ s₁ * 3 ^ s₂ * 5 ^ s₃) ^ (4 * n)) =
      powerSumSolCount 2 (4 * n) b := by
  have hprod : 2 ^ s₁ * 3 ^ s₂ * 5 ^ s₃ = ∏ i : Fin 3, (![2, 3, 5] i) ^ (![s₁, s₂, s₃] i) := by
    simp [Fin.prod_univ_three, mul_assoc]
  rw [hprod]
  refine powerSumSolCount_mul_primes_helper (by omega) ![2, 3, 5] ![s₁, s₂, s₃] b fun i ↦ ?_
  fin_cases i <;> dsimp
  · exact ⟨3, by decide, by decide,
      ⟨n, by rw [Nat.totient_prime_pow Nat.prime_two (by decide)]; norm_num⟩,
      Nat.prime_two, by decide⟩
  · exact ⟨1, by decide, by decide,
      ⟨2 * n, by rw [pow_one, Nat.totient_prime Nat.prime_three]; ring⟩,
      Nat.prime_three, by decide⟩
  · exact ⟨1, by decide, by decide,
      ⟨n, by rw [pow_one, Nat.totient_prime Nat.prime_five]⟩,
      Nat.prime_five, by decide⟩

/-- For `m ≤ 6`, `1 ≤ n`, and any `e : Fin 6 → ℕ`,
`powerSumSolCount m (120 * n)
(b * (∏ i : Fin 6, (![2, 3, 5, 7, 11, 13] i) ^ e i) ^ (120 * n)) =
powerSumSolCount m (120 * n) b`. -/
theorem powerSumSolCount_120_mul_primes {m n b : ℕ} (e : Fin 6 → ℕ)
    (hm : m ≤ 6) (hn : 1 ≤ n) :
    powerSumSolCount m (120 * n)
        (b * (∏ i : Fin 6, (![2, 3, 5, 7, 11, 13] i) ^ e i) ^ (120 * n)) =
      powerSumSolCount m (120 * n) b := by
  refine powerSumSolCount_mul_primes_helper (by omega) ![2, 3, 5, 7, 11, 13] e b fun i ↦ ?_
  fin_cases i <;> dsimp
  · exact ⟨4, by decide, by decide,
      ⟨15 * n, by rw [Nat.totient_prime_pow Nat.prime_two (by decide)]; norm_num; ring⟩,
      Nat.prime_two, by omega⟩
  · exact ⟨2, by decide, by decide,
      ⟨20 * n, by rw [Nat.totient_prime_pow Nat.prime_three (by decide)]; norm_num; ring⟩,
      Nat.prime_three, by omega⟩
  · exact ⟨2, by decide, by decide,
      ⟨6 * n, by rw [Nat.totient_prime_pow Nat.prime_five (by decide)]; norm_num; ring⟩,
      Nat.prime_five, by omega⟩
  · exact ⟨1, by decide, by decide,
      ⟨20 * n, by rw [pow_one, Nat.totient_prime (by decide)]; ring⟩,
      by decide, hm⟩
  · exact ⟨1, by decide, by decide,
      ⟨12 * n, by rw [pow_one, Nat.totient_prime (by decide)]; ring⟩,
      by decide, by omega⟩
  · exact ⟨1, by decide, by decide,
      ⟨10 * n, by rw [pow_one, Nat.totient_prime (by decide)]; ring⟩,
      by decide, by omega⟩

/-- For `1 ≤ n` and any `s₁ s₂ s₃ b : ℕ`,
`powerSumSolCount 2 (10 * n) (b * (2 ^ s₁ * 3 ^ s₂ * 11 ^ s₃) ^ (10 * n)) =
powerSumSolCount 2 (10 * n) b`. -/
theorem powerSumSolCount_two_10_mul_primes {n s₁ s₂ s₃ b : ℕ} (hn : 1 ≤ n) :
    powerSumSolCount 2 (10 * n) (b * (2 ^ s₁ * 3 ^ s₂ * 11 ^ s₃) ^ (10 * n)) =
      powerSumSolCount 2 (10 * n) b := by
  have hprod : 2 ^ s₁ * 3 ^ s₂ * 11 ^ s₃ =
      ∏ i : Fin 3, (![2, 3, 11] i) ^ (![s₁, s₂, s₃] i) := by
    simp [Fin.prod_univ_three, mul_assoc]
  rw [hprod]
  refine powerSumSolCount_mul_primes_helper (by omega) ![2, 3, 11] ![s₁, s₂, s₃] b fun i ↦ ?_
  fin_cases i <;> dsimp
  · exact ⟨2, by decide, by decide,
      ⟨5 * n, by rw [Nat.totient_prime_pow Nat.prime_two (by decide)]; norm_num; ring⟩,
      Nat.prime_two, by decide⟩
  · exact ⟨1, by decide, by decide,
      ⟨5 * n, by rw [pow_one, Nat.totient_prime Nat.prime_three]; ring⟩,
      Nat.prime_three, by decide⟩
  · exact ⟨1, by decide, by decide,
      ⟨n, by rw [pow_one, Nat.totient_prime (by decide)]⟩,
      by decide, by decide⟩

/-- The equation `powerSum 3 6 x = 233280` has no nonnegative integer solution. -/
theorem not_exists_powerSum_three_six_233280 :
    ¬ ∃ x : Fin 3 → ℕ, powerSum 3 6 x = 233280 := by
  rw [← powerSumSolCount_eq_zero_iff (by decide : 1 ≤ 6)]
  have h233280 : (233280 : ℕ) = 5 * (∏ i : Fin 2, (![2, 3] i) ^ (![1, 1] i)) ^ 6 := by
    norm_num [Fin.prod_univ_two]
  have hinv : powerSumSolCount 3 6 233280 = powerSumSolCount 3 6 5 := by
    rw [h233280]
    refine powerSumSolCount_mul_primes_helper (by decide) ![2, 3] ![1, 1] 5 fun i ↦ ?_
    fin_cases i <;> dsimp
    · exact ⟨2, by decide, by decide,
        ⟨3, by rw [Nat.totient_prime_pow Nat.prime_two (by decide)]; norm_num⟩,
        Nat.prime_two, by decide⟩
    · exact ⟨2, by decide, by decide,
        ⟨1, by rw [Nat.totient_prime_pow Nat.prime_three (by decide)]; norm_num⟩,
        Nat.prime_three, by decide⟩
  rw [hinv, powerSumSolCount_eq_zero_iff (by decide : 1 ≤ 6)]
  rintro ⟨x, hx⟩
  have hbound : ∀ i : Fin 3, x i ≤ 1 := by
    intro i
    by_contra hi
    have hi2 : 2 ≤ x i := by omega
    have hpow : 64 ≤ x i ^ 6 := by
      calc
        64 = 2 ^ 6 := by norm_num
        _ ≤ x i ^ 6 := Nat.pow_le_pow_left hi2 6
    have hle : x i ^ 6 ≤ powerSum 3 6 x := by
      rw [powerSum_def]
      exact Finset.single_le_sum (f := fun j ↦ x j ^ 6) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  rw [powerSum_def, Fin.sum_univ_three] at hx
  have h0 := hbound 0
  have h1 := hbound 1
  have h2 := hbound 2
  interval_cases h0v : x 0 <;> interval_cases h1v : x 1 <;> interval_cases h2v : x 2 <;>
    norm_num at hx

/-- The equation `powerSum 3 6 x = 233280` has zero nonnegative integer solutions. -/
theorem powerSumSolCount_three_six_233280 :
    powerSumSolCount 3 6 233280 = 0 :=
  (powerSumSolCount_eq_zero_iff (by decide : 1 ≤ 6)).mpr not_exists_powerSum_three_six_233280

private theorem four_pow_sum_eq_18_le_two {x : Fin 7 → ℕ} (hx : powerSum 7 4 x = 18) :
    ∀ i : Fin 7, x i ≤ 2 := by
  intro i
  by_contra hlt
  have h3 : 3 ≤ x i := by omega
  have hpow : 81 ≤ x i ^ 4 := by
    calc
      81 = 3 ^ 4 := by norm_num
      _ ≤ x i ^ 4 := Nat.pow_le_pow_left h3 4
  have hsum : x i ^ 4 ≤ powerSum 7 4 x := by
    rw [powerSum_def]
    exact Finset.single_le_sum (f := fun j ↦ x j ^ 4) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  omega

private theorem four_pow_sum_eq_18_counts {x : Fin 7 → ℕ} (hx : powerSum 7 4 x = 18) :
    (Finset.univ.filter fun i : Fin 7 ↦ x i = 2).card = 1 ∧
      (Finset.univ.filter fun i : Fin 7 ↦ x i = 1).card = 2 := by
  have hle : ∀ i : Fin 7, x i ≤ 2 := four_pow_sum_eq_18_le_two hx
  have h16 : ∀ i : Fin 7, x i = 2 ∨ x i = 1 ∨ x i = 0 := fun i ↦ by have := hle i; omega
  set S2 := Finset.univ.filter (fun i : Fin 7 ↦ x i = 2)
  set S1 := Finset.univ.filter (fun i : Fin 7 ↦ x i = 1)
  have hcount2 : S2.card = 1 := by
    have hpow_ge : 16 * S2.card ≤ 18 := by
      calc
        16 * S2.card = S2.card * 16 := mul_comm _ _
        _ = ∑ i ∈ S2, x i ^ 4 := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.mp hi).2]
          norm_num
        _ ≤ ∑ i : Fin 7, x i ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ Nat.zero_le _)
        _ = 18 := by rw [← powerSum_def, hx]
    have hcard_ne0 : S2.card ≠ 0 := by
      intro h0
      have hno2 : ∀ i : Fin 7, x i ≠ 2 := fun i hi ↦ by
        have : i ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        rw [Finset.card_eq_zero.mp h0] at this
        exact Finset.notMem_empty i this
      have hle1 : ∀ i : Fin 7, x i ^ 4 ≤ 1 := fun i ↦ by
        rcases h16 i with h | h | h
        · exact absurd h (hno2 i)
        · simp [h]
        · simp [h]
      have hsum_le7 : powerSum 7 4 x ≤ 7 := by
        rw [powerSum_def]
        calc
          ∑ i : Fin 7, x i ^ 4 ≤ ∑ _i : Fin 7, 1 := Finset.sum_le_sum fun i _ ↦ hle1 i
          _ = 7 := by simp
      omega
    omega
  have hdisj : Disjoint S2 S1 := Finset.disjoint_filter.mpr fun _ _ h2 h1 ↦ by omega
  have hsplit : powerSum 7 4 x = ∑ i ∈ S2, x i ^ 4 + ∑ i ∈ S1, x i ^ 4 := by
    rw [powerSum_def]
    have hunion : ∑ i : Fin 7, x i ^ 4 =
        ∑ i ∈ S2 ∪ S1, x i ^ 4 + ∑ i ∈ Finset.univ \ (S2 ∪ S1), x i ^ 4 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (S2 ∪ S1)), add_comm]
    rw [hunion, Finset.sum_union hdisj]
    have hrest0 : ∑ i ∈ Finset.univ \ (S2 ∪ S1), x i ^ 4 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hmem := Finset.mem_sdiff.mp hi
      have hnot2 : x i ≠ 2 := fun h ↦
        hmem.2 (Finset.mem_union_left S1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have hnot1 : x i ≠ 1 := fun h ↦
        hmem.2 (Finset.mem_union_right S2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      rcases h16 i with h | h | h
      · exact absurd h hnot2
      · exact absurd h hnot1
      · simp [h]
    rw [hrest0, add_zero]
  have hsum2 : ∑ i ∈ S2, x i ^ 4 = 16 := by
    calc
      ∑ i ∈ S2, x i ^ 4 = ∑ _i ∈ S2, 16 :=
        Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; norm_num
      _ = S2.card * 16 := Finset.sum_const _
      _ = 16 := by rw [hcount2]
  have hsum1 : ∑ i ∈ S1, x i ^ 4 = S1.card := by
    calc
      ∑ i ∈ S1, x i ^ 4 = ∑ _i ∈ S1, 1 :=
        Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; norm_num
      _ = S1.card := by simp
  exact ⟨hcount2, by omega⟩

private theorem choose_eq_two_of_ite {i₀ : Fin 7} {S : Finset (Fin 7)}
    (h : ∃ i : Fin 7, (if i = i₀ then 2 else if i ∈ S then 1 else 0) = 2) :
    Classical.choose h = i₀ := by
  have hspec := Classical.choose_spec h
  by_contra hne
  simp only [hne, ↓reduceIte] at hspec
  split_ifs at hspec; omega

/-- The equation `powerSum 7 4 x = 73728` has exactly `105` nonnegative integer solutions. -/
theorem powerSumSolCount_seven_four_73728 :
    powerSumSolCount 7 4 73728 = 105 := by
  classical
  have h73728 : (73728 : ℕ) = 18 * (2 ^ 3) ^ 4 := by norm_num
  have hred : powerSumSolCount 7 4 73728 = powerSumSolCount 7 4 18 := by
    rw [h73728]
    simpa using powerSumSolCount_two_pow_mul (m := 7) (n := 1) (k := 2) (s := 3) (b := 18)
      (le_refl 1) (by decide) (by decide) (by decide)
  rw [hred, powerSumSolCount_def, solCount_def]
  let solEquiv : {x : Fin 7 → ℕ // powerSum 7 4 x = 18} ≃
      Σ i₀ : Fin 7, {S : Finset (Fin 7) // S ∈ Finset.powersetCard 2 (Finset.univ.erase i₀)} :=
    { toFun x :=
        let hc := four_pow_sum_eq_18_counts x.2
        have h1 : ∃ i₀ : Fin 7, x.1 i₀ = 2 := by
          obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hc.1
          have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin 7 ↦ x.1 i = 2) := by
            rw [hi₀]
            exact Finset.mem_singleton_self i₀
          exact ⟨i₀, (Finset.mem_filter.mp hmem).2⟩
        let i₀ := Classical.choose h1
        have hi₀ : x.1 i₀ = 2 := Classical.choose_spec h1
        let S := Finset.univ.filter (fun j : Fin 7 ↦ x.1 j = 1)
        have hS_sub : S ⊆ Finset.univ.erase i₀ := fun j hj ↦
          Finset.mem_erase.mpr ⟨fun heq ↦ by
            subst heq
            have h1j := (Finset.mem_filter.mp hj).2
            omega, Finset.mem_univ _⟩
        ⟨i₀, ⟨S, Finset.mem_powersetCard.mpr ⟨hS_sub, hc.2⟩⟩⟩
      invFun p :=
        ⟨fun j ↦ if j = p.1 then 2 else if j ∈ p.2.1 then 1 else 0, by
          have hp := Finset.mem_powersetCard.mp p.2.2
          have hi₀_not : p.1 ∉ p.2.1 := fun h ↦ (Finset.mem_erase.mp (hp.1 h)).1 rfl
          rw [powerSum_def]
          have hsplit : ∑ j : Fin 7, (if j = p.1 then 2 else if j ∈ p.2.1 then 1 else 0) ^ 4 =
              (if p.1 = p.1 then 2 else if p.1 ∈ p.2.1 then 1 else 0) ^ 4 +
                ∑ j ∈ Finset.univ.erase p.1,
                  (if j = p.1 then 2 else if j ∈ p.2.1 then 1 else 0) ^ 4 :=
            (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p.1)).symm
          rw [hsplit]
          simp only [↓reduceIte]
          have herase : ∑ j ∈ Finset.univ.erase p.1,
              (if j = p.1 then 2 else if j ∈ p.2.1 then 1 else 0) ^ 4 =
              ∑ j ∈ p.2.1, 1 := by
            have hcongr : ∑ j ∈ Finset.univ.erase p.1,
                (if j = p.1 then 2 else if j ∈ p.2.1 then 1 else 0) ^ 4 =
                ∑ j ∈ Finset.univ.erase p.1, if j ∈ p.2.1 then 1 else 0 := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hne : j ≠ p.1 := (Finset.mem_erase.mp hj).1
              simp [hne, apply_ite (· ^ 4)]
            rw [hcongr, ← Finset.sum_filter]
            congr 1
            ext j
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ hi₀_not (heq ▸ h), h⟩⟩
          rw [herase, Finset.sum_const, smul_eq_mul, mul_one, hp.2]
          norm_num⟩
      left_inv x := by
        ext j
        have hc := four_pow_sum_eq_18_counts x.2
        have h1 : ∃ i₀ : Fin 7, x.1 i₀ = 2 := by
          obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hc.1
          have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin 7 ↦ x.1 i = 2) := by
            rw [hi₀]
            exact Finset.mem_singleton_self i₀
          exact ⟨i₀, (Finset.mem_filter.mp hmem).2⟩
        let i₀ := Classical.choose h1
        have hi₀ : x.1 i₀ = 2 := Classical.choose_spec h1
        have hi₀_uniq : ∀ k : Fin 7, x.1 k = 2 → k = i₀ := by
          intro k hk
          obtain ⟨i₁, hi₁⟩ := Finset.card_eq_one.mp hc.1
          have hk1 : k ∈ ({i₁} : Finset (Fin 7)) :=
            hi₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
          have hi1 : i₀ ∈ ({i₁} : Finset (Fin 7)) :=
            hi₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
          simp only [Finset.mem_singleton] at hk1 hi1
          exact hk1.trans hi1.symm
        have hle := four_pow_sum_eq_18_le_two x.2 j
        dsimp
        split_ifs with hj0 hj1
        · rw [hj0, hi₀]
        · exact (Finset.mem_filter.mp hj1).2.symm
        · have hjne2 : x.1 j ≠ 2 := fun h ↦ hj0 (hi₀_uniq j h)
          have hjne1 : x.1 j ≠ 1 := fun h ↦
            hj1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          omega
      right_inv p := by
        rcases p with ⟨i₀, ⟨S, hS⟩⟩
        have hp := Finset.mem_powersetCard.mp hS
        have hi₀_not : i₀ ∉ S := fun h ↦ (Finset.mem_erase.mp (hp.1 h)).1 rfl
        have h_fst : ∀ h1 : ∃ i : Fin 7, (if i = i₀ then 2 else if i ∈ S then 1 else 0) = 2,
            Classical.choose h1 = i₀ :=
          fun h1 ↦ choose_eq_two_of_ite h1
        dsimp only
        refine Sigma.ext (h_fst _) ?_
        refine (Subtype.heq_iff_coe_eq (fun T ↦ by dsimp only; rw [h_fst _])).mpr ?_
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hji : j = i₀
        · subst hji
          simp [hi₀_not]
        · simp [hji] }
  rw [Nat.card_congr solEquiv, Nat.card_sigma]
  have hterm : ∀ i₀ : Fin 7,
      Nat.card {S : Finset (Fin 7) // S ∈ Finset.powersetCard 2 (Finset.univ.erase i₀)} = 15 := by
    intro i₀
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    decide
  rw [Finset.sum_congr rfl fun i₀ _ ↦ hterm i₀]
  decide

/-- For all `b s : ℕ`, `powerSumSolCount 3 2 (b * 4 ^ s) = powerSumSolCount 3 2 b`. -/
theorem powerSumSolCount_three_two_four_pow (b s : ℕ) :
    powerSumSolCount 3 2 (b * 4 ^ s) = powerSumSolCount 3 2 b := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · have h4 : (4 : ℕ) ^ s = (2 ^ s) ^ 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    rw [h4]
    simpa using powerSumSolCount_two_mul (m := 3) (n := 1) (s := s) (b := b)
      (le_refl 1) hs (le_refl 3)

private theorem sq_mod_eight_cases (a : ℤ) :
    a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  have hm : a ^ 2 % 8 = (a % 8) ^ 2 % 8 := by rw [sq, sq, Int.mul_emod]
  rw [hm]
  have h0 : 0 ≤ a % 8 := Int.emod_nonneg a (by decide)
  have h8 : a % 8 < 8 := Int.emod_lt_of_pos a (by decide)
  interval_cases a % 8 <;> decide

/-- For all `s l : ℕ`, `powerSum 3 2 x = 4 ^ s * (8 * l + 7)` has no nonnegative integer
solution. -/
theorem not_exists_powerSum_three_two_four_pow (s l : ℕ) :
    ¬ ∃ x : Fin 3 → ℕ, powerSum 3 2 x = 4 ^ s * (8 * l + 7) := by
  rw [← powerSumSolCount_eq_zero_iff (by decide : 1 ≤ 2), mul_comm,
    powerSumSolCount_three_two_four_pow, powerSumSolCount_eq_zero_iff (by decide : 1 ≤ 2)]
  rintro ⟨x, hx⟩
  rw [powerSum_def, Fin.sum_univ_three] at hx
  have hz : (x 0 : ℤ) ^ 2 + (x 1 : ℤ) ^ 2 + (x 2 : ℤ) ^ 2 = ((8 * l + 7 : ℕ) : ℤ) := by
    exact_mod_cast hx
  rcases sq_mod_eight_cases (x 0) with h0 | h0 | h0 <;>
    rcases sq_mod_eight_cases (x 1) with h1 | h1 | h1 <;>
    rcases sq_mod_eight_cases (x 2) with h2 | h2 | h2 <;>
    omega

/-- For all `s l : ℕ`, `x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 4 ^ s * (8 * l + 7)` has no integer
solution. -/
theorem not_exists_int_sum_sq_three_four_pow (s l : ℕ) :
    ¬ ∃ x₁ x₂ x₃ : ℤ, x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = (4 ^ s * (8 * l + 7) : ℕ) := by
  rintro ⟨x₁, x₂, x₃, hx⟩
  apply not_exists_powerSum_three_two_four_pow s l
  refine ⟨![x₁.natAbs, x₂.natAbs, x₃.natAbs], ?_⟩
  rw [powerSum_def, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← Int.ofNat_inj]
  push_cast
  push_cast at hx
  simpa only [Int.natCast_natAbs, sq_abs] using hx

end ExamplesAndErrata

end Papers.arxiv_2505_07878
