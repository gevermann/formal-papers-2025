module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivashankar C., HemanthKumar B., D. S.
   Gireesh, "On 2-color partitions where one of the color is multiples of $5^k$",
   arXiv:2503.10113, https://arxiv.org/abs/2503.10113. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
 -/

public import Papers.arxiv_2503_10113.GeneratingFunctions

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 5-Adic Valuations and Main Ramanujan-Type Congruences for $p_{1, 5^k}(n)$

Formalization of Section 4 (Lemmas 4.1--4.4: `\eqref{pi3}`, `\eqref{pi1}`, `\eqref{pi4}`,
`\eqref{pi6}`, `\eqref{pi61}`), Theorem 1.1 (`\eqref{c1}`, `\eqref{c2}`, `\eqref{c3}`,
`\eqref{c4}`, `\eqref{c6}`), and the specializations to Wang's congruences (`\eqref{W1}`--
`\eqref{W2}`) for $p_{1, 5}(n)$ and Ranganath's congruences (`\eqref{RD}`) for $p_{1, 25}(n)$.

## Main declarations

* `five_pow_dvd_hhMatrix`, `fiveVal_hhMatrix`: Lemma 4.1 (`\eqref{pi3}`).
* `five_pow_dvd_hhCoeff_odd`, `fiveVal_hhCoeff_odd`: Lemma 4.2 (`\eqref{pi1}`).
* `five_pow_dvd_seqYOdd`, `fiveVal_seqYOdd`: Lemma 4.3 (`\eqref{pi4}`).
* `five_pow_dvd_seqYEven_odd`, `five_pow_dvd_seqYEven_even`, `fiveVal_seqYEven_odd`,
  `fiveVal_seqYEven_even`: Lemma 4.4 (`\eqref{pi6}`, `\eqref{pi61}`).
* `twoColorMult_congruence_c1`, `twoColorMult_congruence_c2`, `twoColorMult_congruence_c3`,
  `twoColorMult_congruence_c4`, `twoColorMult_congruence_c6`: Theorem 1.1 (`\eqref{c1}`--
  `\eqref{c4}`, `\eqref{c6}`).
* `wang_congruences_cor`, `ranganath_congruences_cor`: corollaries recovering Wang (`\eqref{W1}`--
  `\eqref{W2}`) and Ranganath (`\eqref{RD}`).

## Source correspondence

Corresponds to Theorem 1.1 (`\label{th1}`, `\eqref{c1}`--`\eqref{c6}`), Wang (`\eqref{W1}`--
`\eqref{W2}`), Ranganath (`\eqref{RD}`), and Section 4 (`\eqref{pi3}`--`\eqref{c21}`) of
`main.tex` (`arXiv:2503.10113`).
-/

@[expose] public section

namespace Papers.arxiv_2503_10113

open PowerSeries

/-! ### 5-Adic Divisibility Lemmas (Section 4, Lemmas 4.1--4.4) -/

private lemma five_pow_dvd_mul_of_le {a b m : ℕ} (h : a ≤ b) (hdvd : 5 ^ b ∣ m) :
    5 ^ a ∣ m :=
  (Nat.pow_dvd_pow 5 h).trans hdvd

private lemma exp_step_odd_even {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    2 + (5 * j - 4) / 2 ≤ 1 + ((5 * i - 5) / 2 + (5 * (i + j) - 6 * i - 1) / 2) := by
  rcases Nat.even_or_odd (i - 1) with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    rcases Nat.even_or_odd (j - 1) with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
    { simp only [Nat.mul_add] at *; omega }

private lemma exp_step_even_odd {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    1 + (5 * j - 5) / 2 ≤ (5 * i - 5) / 2 + (5 * (i + j) - (6 * i + 1) - 1) / 2 := by
  rcases Nat.even_or_odd (i - 1) with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    rcases Nat.even_or_odd (j - 1) with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
    { simp only [Nat.mul_add] at *; omega }

/-- Lemma 4.1 (`\eqref{pi3}`, Hirschhorn--Hunt Lemma 4.1): for each $i, j \ge 1$,
$5^{\lfloor (5j - i - 1)/2 \rfloor} \mid m_{i, j}$. -/
theorem five_pow_dvd_hhMatrix {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    5 ^ ((5 * j - i - 1) / 2) ∣ hhMatrix i j := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    by_cases hi6 : i < 6
    · by_cases hj6 : 6 ≤ j
      · rw [hhMatrix_eq_zero_of_lt (by omega : i < j)]
        exact dvd_zero _
      · interval_cases i <;> interval_cases j <;> decide
    · by_cases hj1 : j = 1
      · subst hj1
        rw [hhMatrix_eq_zero_of_five_mul_lt (by omega : 5 * 1 < i)]
        exact dvd_zero _
      · have hj2 : 2 ≤ j := by omega
        have hi6' : 6 ≤ i := by omega
        obtain ⟨i', hi'⟩ : ∃ i', i = i' + 6 := ⟨i - 6, by omega⟩
        obtain ⟨j', hj'⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
        subst hi' hj'
        rw [hhMatrix_rec (by omega) (by omega)]
        have h1 : 5 ^ ((5 * (j' + 1) - (i' + 5) - 1) / 2) ∣ hhMatrix (i' + 5) (j' + 1) :=
          ih (i' + 5) (by omega) (by omega) (by omega)
        have h2 : 5 ^ ((5 * (j' + 1) - (i' + 4) - 1) / 2) ∣ hhMatrix (i' + 4) (j' + 1) :=
          ih (i' + 4) (by omega) (by omega) (by omega)
        have h3 : 5 ^ ((5 * (j' + 1) - (i' + 3) - 1) / 2) ∣ hhMatrix (i' + 3) (j' + 1) :=
          ih (i' + 3) (by omega) (by omega) (by omega)
        have h4 : 5 ^ ((5 * (j' + 1) - (i' + 2) - 1) / 2) ∣ hhMatrix (i' + 2) (j' + 1) :=
          ih (i' + 2) (by omega) (by omega) (by omega)
        have h5 : 5 ^ ((5 * (j' + 1) - (i' + 1) - 1) / 2) ∣ hhMatrix (i' + 1) (j' + 1) :=
          ih (i' + 1) (by omega) (by omega) (by omega)
        set e := (5 * (j' + 2) - (i' + 6) - 1) / 2
        have ht1 : 5 ^ e ∣ 25 * hhMatrix (i' + 5) (j' + 1) := by
          obtain ⟨q, hq⟩ := h1
          refine five_pow_dvd_mul_of_le (by omega : e ≤ 2 + (5 * (j' + 1) - (i' + 5) - 1) / 2)
            ⟨q, ?_⟩
          rw [pow_add, hq]; norm_num; ring
        have ht2 : 5 ^ e ∣ 25 * hhMatrix (i' + 4) (j' + 1) := by
          obtain ⟨q, hq⟩ := h2
          refine five_pow_dvd_mul_of_le (by omega : e ≤ 2 + (5 * (j' + 1) - (i' + 4) - 1) / 2)
            ⟨q, ?_⟩
          rw [pow_add, hq]; norm_num; ring
        have ht3 : 5 ^ e ∣ 15 * hhMatrix (i' + 3) (j' + 1) := by
          obtain ⟨q, hq⟩ := h3
          refine five_pow_dvd_mul_of_le (by omega : e ≤ 1 + (5 * (j' + 1) - (i' + 3) - 1) / 2)
            ⟨3 * q, ?_⟩
          rw [pow_add, pow_one, hq]; ring
        have ht4 : 5 ^ e ∣ 5 * hhMatrix (i' + 2) (j' + 1) := by
          obtain ⟨q, hq⟩ := h4
          refine five_pow_dvd_mul_of_le (by omega : e ≤ 1 + (5 * (j' + 1) - (i' + 2) - 1) / 2)
            ⟨q, ?_⟩
          rw [pow_add, pow_one, hq]; ring
        have ht5 : 5 ^ e ∣ hhMatrix (i' + 1) (j' + 1) :=
          five_pow_dvd_mul_of_le (by omega : e ≤ (5 * (j' + 1) - (i' + 1) - 1) / 2) h5
        exact dvd_add (dvd_add (dvd_add (dvd_add ht1 ht2) ht3) ht4) ht5

/-- Valuation form of Lemma 4.1 (`\eqref{pi3}`): $\pi(m_{i, j}) \ge \lfloor (5j - i - 1)/2 \rfloor$
for all $i, j \ge 1$. -/
theorem fiveVal_hhMatrix {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (((5 * j - i - 1) / 2 : ℕ) : ℕ∞) ≤ fiveVal (hhMatrix i j) :=
  (five_pow_dvd_iff_le_fiveVal _ _).mp (five_pow_dvd_hhMatrix hi hj)

private lemma five_pow_dvd_hhCoeff_pair {k : ℕ} (hk : 1 ≤ k) :
    (∀ {j : ℕ}, 1 ≤ j → 5 ^ (2 * k - 1 + (5 * j - 5) / 2) ∣ hhCoeff (2 * k - 1) j) ∧
    (∀ {j : ℕ}, 1 ≤ j → 5 ^ (2 * k + (5 * j - 4) / 2) ∣ hhCoeff (2 * k) j) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hodd1 : ∀ {j : ℕ}, 1 ≤ j → 5 ^ (1 + (5 * j - 5) / 2) ∣ hhCoeff 1 j := by
      intro j hj
      by_cases hj1 : j = 1
      · subst hj1; simp [hhCoeff_one_one]
      · rw [hhCoeff_one_of_ne_one hj1]
        exact dvd_zero _
    refine ⟨fun hj ↦ hodd1 hj, ?_⟩
    intro j hj
    have hodd : Odd (2 * 1 - 1) := ⟨0, rfl⟩
    rw [hhCoeff_succ_odd hodd hj]
    refine Finset.dvd_sum fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    by_cases hlt : 6 * i < i + j
    · rw [hhMatrix_eq_zero_of_lt hlt, mul_zero]; exact dvd_zero _
    · obtain ⟨q1, hq1⟩ := hodd1 hi.1
      obtain ⟨q2, hq2⟩ := five_pow_dvd_hhMatrix (by omega : 1 ≤ 6 * i) (by omega : 1 ≤ i + j)
      have hstep := exp_step_odd_even hi.1 hj
      refine five_pow_dvd_mul_of_le
        (by omega : 2 * 1 + (5 * j - 4) / 2 ≤
          1 + (5 * i - 5) / 2 + (5 * (i + j) - 6 * i - 1) / 2) ⟨q1 * q2, ?_⟩
      rw [pow_add, hq1, hq2]; ring
  | succ k hk ih =>
    obtain ⟨ih_odd, ih_even⟩ := ih
    have hk_eq_odd : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have hnext_odd : ∀ {j : ℕ}, 1 ≤ j →
        5 ^ (2 * (k + 1) - 1 + (5 * j - 5) / 2) ∣ hhCoeff (2 * (k + 1) - 1) j := by
      intro j hj
      rw [hk_eq_odd, hhCoeff_succ_even (by omega : 1 ≤ 2 * k) ⟨k, by omega⟩ hj]
      refine Finset.dvd_sum fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      by_cases hlt : 6 * i + 1 < i + j
      · rw [hhMatrix_eq_zero_of_lt hlt, mul_zero]; exact dvd_zero _
      · obtain ⟨q1, hq1⟩ := ih_even hi.1
        obtain ⟨q2, hq2⟩ := five_pow_dvd_hhMatrix (by omega : 1 ≤ 6 * i + 1) (by omega : 1 ≤ i + j)
        have hstep := exp_step_even_odd hi.1 hj
        have h45 : (5 * i - 5) / 2 ≤ (5 * i - 4) / 2 := Nat.div_le_div_right (c := 2) (by omega)
        refine five_pow_dvd_mul_of_le
          (by omega : 2 * k + 1 + (5 * j - 5) / 2 ≤
            2 * k + (5 * i - 4) / 2 + (5 * (i + j) - (6 * i + 1) - 1) / 2) ⟨q1 * q2, ?_⟩
        rw [pow_add, hq1, hq2]; ring
    refine ⟨hnext_odd, ?_⟩
    intro j hj
    have hk_eq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hk_eq, hhCoeff_succ_odd (⟨k, rfl⟩ : Odd (2 * k + 1)) hj]
    refine Finset.dvd_sum fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    by_cases hlt : 6 * i < i + j
    · rw [hhMatrix_eq_zero_of_lt hlt, mul_zero]; exact dvd_zero _
    · obtain ⟨q1, hq1⟩ := hnext_odd hi.1
      obtain ⟨q2, hq2⟩ := five_pow_dvd_hhMatrix (by omega : 1 ≤ 6 * i) (by omega : 1 ≤ i + j)
      have hstep := exp_step_odd_even hi.1 hj
      refine five_pow_dvd_mul_of_le
        (by omega : 2 * (k + 1) + (5 * j - 4) / 2 ≤
          2 * (k + 1) - 1 + (5 * i - 5) / 2 + (5 * (i + j) - 6 * i - 1) / 2) ⟨q1 * q2, ?_⟩
      rw [pow_add, ← hk_eq_odd, hq1, hq2]; ring

/-- Lemma 4.2 (`\eqref{pi1}`, Hirschhorn--Hunt Lemma 4.3): for each $k, j \ge 1$,
$5^{2k - 1 + \lfloor (5j - 5)/2 \rfloor} \mid x_{2k-1, j}$. -/
theorem five_pow_dvd_hhCoeff_odd {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    5 ^ (2 * k - 1 + (5 * j - 5) / 2) ∣ hhCoeff (2 * k - 1) j :=
  (five_pow_dvd_hhCoeff_pair hk).1 hj

/-- Valuation form of Lemma 4.2 (`\eqref{pi1}`):
$\pi(x_{2k-1, j}) \ge 2k - 1 + \lfloor (5j - 5)/2 \rfloor$ for all $k, j \ge 1$. -/
theorem fiveVal_hhCoeff_odd {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    ((2 * k - 1 + (5 * j - 5) / 2 : ℕ) : ℕ∞) ≤ fiveVal (hhCoeff (2 * k - 1) j) :=
  (five_pow_dvd_iff_le_fiveVal _ _).mp (five_pow_dvd_hhCoeff_odd hk hj)

/-- Lemma 4.3 (`\eqref{pi4}`): for each $j, k \ge 1$ and $\beta \ge 0$,
$5^{2k + \beta - 1 + \lfloor (5j - 5)/2 \rfloor} \mid y^{(2k-1)}_{\beta + 1, j}$. -/
theorem five_pow_dvd_seqYOdd {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (β : ℕ) :
    5 ^ (2 * k + β - 1 + (5 * j - 5) / 2) ∣ seqYOdd k (β + 1) j := by
  induction β generalizing j with
  | zero =>
    simpa using five_pow_dvd_hhCoeff_odd hk hj
  | succ β ih =>
    rw [seqYOdd_succ (by omega : 1 ≤ β + 1) hj]
    refine Finset.dvd_sum fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    by_cases hlt : 6 * i + 1 < j + i
    · rw [hhMatrix_eq_zero_of_lt hlt, mul_zero]; exact dvd_zero _
    · obtain ⟨q1, hq1⟩ := ih hi.1
      obtain ⟨q2, hq2⟩ := five_pow_dvd_hhMatrix (by omega : 1 ≤ 6 * i + 1) (by omega : 1 ≤ i + j)
      have hstep := exp_step_even_odd hi.1 hj
      refine five_pow_dvd_mul_of_le
        (by omega : 2 * k + (β + 1) - 1 + (5 * j - 5) / 2 ≤
          2 * k + β - 1 + (5 * i - 5) / 2 + (5 * (i + j) - (6 * i + 1) - 1) / 2) ⟨q1 * q2, ?_⟩
      rw [add_comm j i, pow_add, hq1, hq2]; ring

/-- Valuation form of Lemma 4.3 (`\eqref{pi4}`):
$\pi(y^{(2k-1)}_{\beta + 1, j}) \ge 2k + \beta - 1 + \lfloor (5j - 5)/2 \rfloor$. -/
theorem fiveVal_seqYOdd {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (β : ℕ) :
    ((2 * k + β - 1 + (5 * j - 5) / 2 : ℕ) : ℕ∞) ≤ fiveVal (seqYOdd k (β + 1) j) :=
  (five_pow_dvd_iff_le_fiveVal _ _).mp (five_pow_dvd_seqYOdd hj hk β)

private lemma five_pow_dvd_seqYEven_pair {k : ℕ} (hk : 1 ≤ k) (β : ℕ) :
    (∀ {j : ℕ}, 1 ≤ j →
      5 ^ (2 * k + β - 1 + (5 * j - 5) / 2) ∣ seqYEven k (2 * β + 1) j) ∧
    (∀ {j : ℕ}, 1 ≤ j →
      5 ^ (2 * k + β + (5 * j - 5) / 2) ∣ seqYEven k (2 * β + 2) j) := by
  induction β with
  | zero =>
    have h1 : ∀ {j : ℕ}, 1 ≤ j → 5 ^ (2 * k - 1 + (5 * j - 5) / 2) ∣ seqYEven k 1 j := by
      intro j hj
      simpa using five_pow_dvd_hhCoeff_odd hk hj
    refine ⟨fun hj ↦ h1 hj, ?_⟩
    intro j hj
    rw [show 2 * 0 + 2 = (2 * 0 + 1) + 1 by decide,
      seqYEven_succ_odd (⟨0, rfl⟩ : Odd (2 * 0 + 1)) hj]
    refine Finset.dvd_sum fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    by_cases hlt : 6 * i < j + i
    · rw [hhMatrix_eq_zero_of_lt hlt, mul_zero]; exact dvd_zero _
    · obtain ⟨q1, hq1⟩ := h1 hi.1
      obtain ⟨q2, hq2⟩ := five_pow_dvd_hhMatrix (by omega : 1 ≤ 6 * i) (by omega : 1 ≤ i + j)
      refine five_pow_dvd_mul_of_le
        (by omega : 2 * k + 0 + (5 * j - 5) / 2 ≤
          (2 * k - 1 + (5 * i - 5) / 2) + (5 * (i + j) - 6 * i - 1) / 2) ⟨q1 * q2, ?_⟩
      rw [add_comm j i, pow_add, hq1, hq2]; ring
  | succ β ih =>
    obtain ⟨ih_odd, ih_even⟩ := ih
    have hnext_odd : ∀ {j : ℕ}, 1 ≤ j →
        5 ^ (2 * k + (β + 1) - 1 + (5 * j - 5) / 2) ∣ seqYEven k (2 * (β + 1) + 1) j := by
      intro j hj
      rw [show 2 * (β + 1) + 1 = (2 * β + 2) + 1 by omega,
        seqYEven_succ_even (by omega : 1 ≤ 2 * β + 2) (⟨β + 1, by omega⟩ : Even (2 * β + 2)) hj]
      refine Finset.dvd_sum fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      by_cases hlt : 6 * i + 2 < j + i
      · rw [hhMatrix_eq_zero_of_lt hlt, mul_zero]; exact dvd_zero _
      · obtain ⟨q1, hq1⟩ := ih_even hi.1
        obtain ⟨q2, hq2⟩ := five_pow_dvd_hhMatrix (by omega : 1 ≤ 6 * i + 2) (by omega : 1 ≤ i + j)
        refine five_pow_dvd_mul_of_le
          (by omega : 2 * k + (β + 1) - 1 + (5 * j - 5) / 2 ≤
            (2 * k + β + (5 * i - 5) / 2) + (5 * (i + j) - (6 * i + 2) - 1) / 2) ⟨q1 * q2, ?_⟩
        rw [add_comm j i, pow_add, hq1, hq2]; ring
    refine ⟨hnext_odd, ?_⟩
    intro j hj
    rw [show 2 * (β + 1) + 2 = (2 * (β + 1) + 1) + 1 by omega,
      seqYEven_succ_odd (⟨β + 1, by omega⟩ : Odd (2 * (β + 1) + 1)) hj]
    refine Finset.dvd_sum fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    by_cases hlt : 6 * i < j + i
    · rw [hhMatrix_eq_zero_of_lt hlt, mul_zero]; exact dvd_zero _
    · obtain ⟨q1, hq1⟩ := hnext_odd hi.1
      obtain ⟨q2, hq2⟩ := five_pow_dvd_hhMatrix (by omega : 1 ≤ 6 * i) (by omega : 1 ≤ i + j)
      refine five_pow_dvd_mul_of_le
        (by omega : 2 * k + (β + 1) + (5 * j - 5) / 2 ≤
          (2 * k + (β + 1) - 1 + (5 * i - 5) / 2) + (5 * (i + j) - 6 * i - 1) / 2) ⟨q1 * q2, ?_⟩
      rw [add_comm j i, pow_add, hq1, hq2]; ring

/-- Lemma 4.4 (`\eqref{pi6}`): for each $j, k \ge 1$ and $\beta \ge 0$,
$5^{2k + \beta - 1 + \lfloor (5j - 5)/2 \rfloor} \mid y^{(2k)}_{2\beta + 1, j}$. -/
theorem five_pow_dvd_seqYEven_odd {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (β : ℕ) :
    5 ^ (2 * k + β - 1 + (5 * j - 5) / 2) ∣ seqYEven k (2 * β + 1) j :=
  (five_pow_dvd_seqYEven_pair hk β).1 hj

/-- Valuation form of Lemma 4.4 (`\eqref{pi6}`):
$\pi(y^{(2k)}_{2\beta + 1, j}) \ge 2k + \beta - 1 + \lfloor (5j - 5)/2 \rfloor$. -/
theorem fiveVal_seqYEven_odd {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (β : ℕ) :
    ((2 * k + β - 1 + (5 * j - 5) / 2 : ℕ) : ℕ∞) ≤ fiveVal (seqYEven k (2 * β + 1) j) :=
  (five_pow_dvd_iff_le_fiveVal _ _).mp (five_pow_dvd_seqYEven_odd hj hk β)

/-- Lemma 4.4 (`\eqref{pi61}`): for each $j, k \ge 1$ and $\beta \ge 0$,
$5^{2k + \beta + \lfloor (5j - 5)/2 \rfloor} \mid y^{(2k)}_{2\beta + 2, j}$. -/
theorem five_pow_dvd_seqYEven_even {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (β : ℕ) :
    5 ^ (2 * k + β + (5 * j - 5) / 2) ∣ seqYEven k (2 * β + 2) j :=
  (five_pow_dvd_seqYEven_pair hk β).2 hj

/-- Valuation form of Lemma 4.4 (`\eqref{pi61}`):
$\pi(y^{(2k)}_{2\beta + 2, j}) \ge 2k + \beta + \lfloor (5j - 5)/2 \rfloor$. -/
theorem fiveVal_seqYEven_even {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (β : ℕ) :
    ((2 * k + β + (5 * j - 5) / 2 : ℕ) : ℕ∞) ≤ fiveVal (seqYEven k (2 * β + 2) j) :=
  (five_pow_dvd_iff_le_fiveVal _ _).mp (five_pow_dvd_seqYEven_even hj hk β)

/-! ### Main Congruences: Theorem 1.1 (`\eqref{c1}`--`\eqref{c4}`, `\eqref{c6}`) -/

private lemma five_pow_smul_eq_of_five_dvd {e : ℕ} {A B : (ZMod (5 ^ (e + 1)))⟦X⟧}
    (h5 : ∃ D : (ZMod (5 ^ (e + 1)))⟦X⟧, A - B = (5 : ZMod (5 ^ (e + 1))) • D) :
    ((5 ^ e : ℕ) : ZMod (5 ^ (e + 1))) • A = ((5 ^ e : ℕ) : ZMod (5 ^ (e + 1))) • B := by
  obtain ⟨D, hD⟩ := h5
  have hzero : ((5 ^ e : ℕ) : ZMod (5 ^ (e + 1))) * (5 : ZMod (5 ^ (e + 1))) = 0 := by
    have h5nat : (5 : ZMod (5 ^ (e + 1))) = ((5 : ℕ) : ZMod (5 ^ (e + 1))) := rfl
    rw [h5nat, ← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr ((pow_succ 5 e).symm ▸ dvd_refl _)
  have hsub : ((5 ^ e : ℕ) : ZMod (5 ^ (e + 1))) • (A - B) = 0 := by
    rw [hD, smul_smul, hzero, zero_smul]
  rwa [smul_sub, sub_eq_zero] at hsub

private lemma five_dvd_pentagonal_pow_five_sub_zmod (M : ℕ) :
    ∃ D : (ZMod M)⟦X⟧,
      pentagonalSeries (ZMod M) ^ 5 - expand 5 (NeZero.ne 5) (pentagonalSeries (ZMod M)) =
        (5 : ZMod M) • D := by
  obtain ⟨Dℤ, hDℤ⟩ := five_dvd_pentagonalSeries_pow_five_sub
  refine ⟨map (Int.castRingHom (ZMod M)) Dℤ, ?_⟩
  have hmap := congr_arg (map (Int.castRingHom (ZMod M))) hDℤ
  have hexp : map (Int.castRingHom (ZMod M)) (expand 5 (NeZero.ne 5) (pentagonalSeries ℤ)) =
      expand 5 (NeZero.ne 5) (pentagonalSeries (ZMod M)) := by
    ext d; rw [coeff_map]
    by_cases hd : 5 ∣ d
    · obtain ⟨m, rfl⟩ := hd
      rw [coeff_expand_mul, ← coeff_map, map_pentagonalSeries, coeff_expand_mul]
    · simp [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ hd]
  rw [map_sub, map_pow, map_pentagonalSeries, hexp, map_mul, map_ofNat] at hmap
  ext d; simp [hmap]

/-- Theorem 1.1 (`\eqref{c1}`): for all $n, \beta \ge 0$ and $k \ge 1$,
$$p_{1, 5^{2k-1}}\left(5^{2k+\beta-1} n + \frac{18 \cdot 5^{2k+\beta-1} + 5^{2k-1} + 1}{24}\right)
  \equiv 0 \pmod{5^{2k+\beta-1}}.$$ -/
theorem twoColorMult_congruence_c1 (n β : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    5 ^ (2 * k + β - 1) ∣
      twoColorMultPartitionCount (5 ^ (2 * k - 1))
        (5 ^ (2 * k + β - 1) * n + (18 * 5 ^ (2 * k + β - 1) + 5 ^ (2 * k - 1) + 1) / 24) := by
  rw [← offsetOdd_def, ← ZMod.natCast_eq_zero_iff]
  have hcoeff := congr_arg (coeff n) (twoColorMult_gf_odd (ZMod (5 ^ (2 * k + β - 1))) hk β)
  rw [coeff_mk, map_sum] at hcoeff
  rw [hcoeff]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hdvd : 5 ^ (2 * k + β - 1) ∣ seqYOdd k (β + 1) i :=
    five_pow_dvd_mul_of_le (by omega) (five_pow_dvd_seqYOdd hi.1 hk β)
  rw [coeff_smul, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_smul]

/-- Theorem 1.1 (`\eqref{c2}`): for all $n, \beta \ge 0$ and $k \ge 1$,
$$p_{1, 5^{2k}}\left(5^{2k+2\beta-1} n + \frac{14 \cdot 5^{2k+2\beta-1} + 5^{2k} + 1}{24}\right)
  \equiv 0 \pmod{5^{2k+\beta-1}}.$$ -/
theorem twoColorMult_congruence_c2 (n β : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    5 ^ (2 * k + β - 1) ∣
      twoColorMultPartitionCount (5 ^ (2 * k))
        (5 ^ (2 * k + 2 * β - 1) * n + (14 * 5 ^ (2 * k + 2 * β - 1) + 5 ^ (2 * k) + 1) / 24) := by
  rw [← offsetEvenOddBeta_def, ← ZMod.natCast_eq_zero_iff]
  have hcoeff := congr_arg (coeff n)
    (twoColorMult_gf_even_oddBeta (ZMod (5 ^ (2 * k + β - 1))) hk β)
  rw [coeff_mk, map_sum] at hcoeff
  rw [hcoeff]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hdvd : 5 ^ (2 * k + β - 1) ∣ seqYEven k (2 * β + 1) i :=
    five_pow_dvd_mul_of_le (by omega) (five_pow_dvd_seqYEven_odd hi.1 hk β)
  rw [coeff_smul, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_smul]

/-- Theorem 1.1 (`\eqref{c3}`): for all $n, \beta \ge 0$ and $k \ge 1$,
$$p_{1, 5^{2k}}\left(5^{2k+2\beta} n + \frac{22 \cdot 5^{2k+2\beta} + 5^{2k} + 1}{24}\right)
  \equiv 0 \pmod{5^{2k+\beta}}.$$ -/
theorem twoColorMult_congruence_c3 (n β : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    5 ^ (2 * k + β) ∣
      twoColorMultPartitionCount (5 ^ (2 * k))
        (5 ^ (2 * k + 2 * β) * n + (22 * 5 ^ (2 * k + 2 * β) + 5 ^ (2 * k) + 1) / 24) := by
  rw [← offsetEvenEvenBeta_def, ← ZMod.natCast_eq_zero_iff]
  have hcoeff := congr_arg (coeff n)
    (twoColorMult_gf_even_evenBeta (ZMod (5 ^ (2 * k + β))) hk β)
  rw [coeff_mk, map_sum] at hcoeff
  rw [hcoeff]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hdvd : 5 ^ (2 * k + β) ∣ seqYEven k (2 * β + 2) j :=
    five_pow_dvd_mul_of_le (by omega) (five_pow_dvd_seqYEven_even hj.1 hk β)
  rw [coeff_smul, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_smul]

private lemma offset_c4_eq {k : ℕ} (hk : 1 ≤ k) (β r : ℕ) :
    ((24 * r + 18) * 5 ^ (2 * k + β - 1) + 5 ^ (2 * k - 1) + 1) / 24 =
      r * 5 ^ (2 * k + β - 1) + offsetOdd k β := by
  have h1 := twentyFour_mul_offsetOdd hk β
  have h2 : (24 * r + 18) * 5 ^ (2 * k + β - 1) + 5 ^ (2 * k - 1) + 1 =
      24 * (r * 5 ^ (2 * k + β - 1) + offsetOdd k β) := by
    calc (24 * r + 18) * 5 ^ (2 * k + β - 1) + 5 ^ (2 * k - 1) + 1
        = 24 * (r * 5 ^ (2 * k + β - 1)) +
            (18 * 5 ^ (2 * k + β - 1) + 5 ^ (2 * k - 1) + 1) := by ring
      _ = 24 * (r * 5 ^ (2 * k + β - 1) + offsetOdd k β) := by rw [← h1]; ring
  rw [h2, Nat.mul_div_right _ (by decide : 0 < 24)]

/-- Theorem 1.1 (`\eqref{c4}`): for all $n, \beta \ge 0$, $k \ge 1$, and $r \in \{2, 3, 4\}$,
$$p_{1, 5^{2k-1}}\left(5^{2k+\beta} n +
  \frac{(24r + 18) \cdot 5^{2k+\beta-1} + 5^{2k-1} + 1}{24}\right)
  \equiv 0 \pmod{5^{2k+\beta}}.$$ -/
theorem twoColorMult_congruence_c4 (n β r : ℕ) {k : ℕ} (hk : 1 ≤ k) (hr2 : 2 ≤ r) (hr4 : r ≤ 4) :
    5 ^ (2 * k + β) ∣
      twoColorMultPartitionCount (5 ^ (2 * k - 1))
        (5 ^ (2 * k + β) * n +
          ((24 * r + 18) * 5 ^ (2 * k + β - 1) + 5 ^ (2 * k - 1) + 1) / 24) := by
  rw [offset_c4_eq hk β r, ← ZMod.natCast_eq_zero_iff]
  have hidx : 5 ^ (2 * k + β) * n + (r * 5 ^ (2 * k + β - 1) + offsetOdd k β) =
      5 ^ (2 * k + β - 1) * (5 * n + r) + offsetOdd k β := by
    have hp : 5 ^ (2 * k + β) = 5 ^ (2 * k + β - 1) * 5 := by
      rw [← pow_succ, show 2 * k + β - 1 + 1 = 2 * k + β by omega]
    rw [hp]; ring
  rw [hidx]
  set e := 2 * k + β - 1
  have he_succ : e + 1 = 2 * k + β := by omega
  set M := 5 ^ (e + 1)
  rw [show 5 ^ (2 * k + β) = M by dsimp [M]; rw [he_succ]]
  set F1 := pentagonalSeries (ZMod M)
  set F5 := expand 5 (NeZero.ne 5) F1
  have hgf := twoColorMult_gf_odd (ZMod M) hk β
  have hsingle :
      (∑ i ∈ Finset.Icc 1 (5 ^ (2 * k + β - 1)),
        (seqYOdd k (β + 1) i : ZMod M) •
          ((X : (ZMod M)⟦X⟧) ^ (i - 1) * F5 ^ (6 * i - 1) * Ring.inverse F1 ^ (6 * i + 1))) =
      (seqYOdd k (β + 1) 1 : ZMod M) • (F5 ^ 5 * Ring.inverse F1 ^ 7) := by
    have h1mem : 1 ∈ Finset.Icc 1 (5 ^ (2 * k + β - 1)) :=
      Finset.mem_Icc.mpr ⟨le_refl 1, Nat.one_le_pow _ _ (by decide)⟩
    rw [← Finset.add_sum_erase _ _ h1mem]
    have hrest :
        (∑ i ∈ (Finset.Icc 1 (5 ^ (2 * k + β - 1))).erase 1,
          (seqYOdd k (β + 1) i : ZMod M) •
            ((X : (ZMod M)⟦X⟧) ^ (i - 1) * F5 ^ (6 * i - 1) * Ring.inverse F1 ^ (6 * i + 1))) =
        0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_erase, Finset.mem_Icc] at hi
      have hdvd : M ∣ seqYOdd k (β + 1) i :=
        five_pow_dvd_mul_of_le (by omega : e + 1 ≤ 2 * k + β - 1 + (5 * i - 5) / 2)
          (five_pow_dvd_seqYOdd hi.2.1 hk β)
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_smul]
    rw [hrest, add_zero]
    simp
  rw [hsingle] at hgf
  obtain ⟨c, hc⟩ := five_pow_dvd_seqYOdd (le_refl 1) hk β
  have hc' : (seqYOdd k (β + 1) 1 : ZMod M) =
      (c : ZMod M) * ((5 ^ e : ℕ) : ZMod M) := by
    rw [show 2 * k + β - 1 + (5 * 1 - 5) / 2 = e by omega] at hc
    rw [hc, Nat.cast_mul, mul_comm]
  have h5_bridge :
      ((5 ^ e : ℕ) : ZMod M) • (F5 ^ 5 * Ring.inverse F1 ^ 7) =
      ((5 ^ e : ℕ) : ZMod M) • (F5 ^ 4 * Ring.inverse F1 ^ 2) := by
    refine five_pow_smul_eq_of_five_dvd ?_
    obtain ⟨D, hD⟩ := five_dvd_pentagonal_pow_five_sub_zmod M
    refine ⟨-D * (F5 ^ 4 * Ring.inverse F1 ^ 7), ?_⟩
    have hinv5 : Ring.inverse F1 ^ 7 * F1 ^ 5 = Ring.inverse F1 ^ 2 := by
      rw [show (7 : ℕ) = 2 + 5 by decide, pow_add, mul_assoc,
        ← mul_pow, Ring.inverse_mul_cancel _ (isUnit_pentagonalSeries (ZMod M)), one_pow, mul_one]
    calc F5 ^ 5 * Ring.inverse F1 ^ 7 - F5 ^ 4 * Ring.inverse F1 ^ 2
        = F5 ^ 5 * Ring.inverse F1 ^ 7 - F5 ^ 4 * (Ring.inverse F1 ^ 7 * F1 ^ 5) := by
          rw [hinv5]
      _ = -(F1 ^ 5 - F5) * (F5 ^ 4 * Ring.inverse F1 ^ 7) := by ring
      _ = (5 : ZMod M) • (-D * (F5 ^ 4 * Ring.inverse F1 ^ 7)) := by
          rw [hD, ← neg_smul, smul_mul_assoc, neg_smul, ← smul_neg, ← neg_mul]
  have hgf' : mk (fun m ↦
      (twoColorMultPartitionCount (5 ^ (2 * k - 1)) (5 ^ e * m + offsetOdd k β) : ZMod M)) =
      (seqYOdd k (β + 1) 1 : ZMod M) • (F5 ^ 4 * Ring.inverse F1 ^ 2) := by
    rw [hgf, hc', mul_smul, h5_bridge, ← mul_smul, ← hc']
  have hcoeff := congr_arg (coeff (5 * n + r)) hgf'
  rw [coeff_mk, hc', mul_smul, coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc] at hcoeff
  rw [hcoeff]
  have hP_eq : Ring.inverse F1 ^ 2 = mk fun m ↦ (pNegTwo m : ZMod M) := by
    refine ((isUnit_pentagonalSeries (ZMod M)).pow 2).mul_right_cancel ?_
    rw [← mul_pow, Ring.inverse_mul_cancel _ (isUnit_pentagonalSeries (ZMod M)), one_pow]
    have hP2 : (mk fun m ↦ (pNegTwo m : ZMod M)) = Nat.Partition.partitionSeries (ZMod M) ^ 2 := by
      ext m; rw [coeff_mk, coeff_partitionSeries_sq, pNegTwo_def]
    rw [hP2]
    exact (partitionSeries_sq_mul_pentagonalSeries_sq (ZMod M)).symm
  have hF5_4 : F5 ^ 4 = expand 5 (NeZero.ne 5) (F1 ^ 4) := by rw [map_pow]
  rw [hP_eq, hF5_4, coeff_mul, Finset.mul_sum]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
  by_cases h5p : 5 ∣ pq.1
  · obtain ⟨u, hu⟩ := h5p
    have hq_eq : pq.2 = 5 * (n - u) + r := by omega
    rw [hq_eq, coeff_mk]
    obtain ⟨w, hw⟩ := ramanathan_pNegTwo_congruence (n - u) r hr2 hr4
    rw [hw]
    have hzero : ((5 ^ e : ℕ) : ZMod M) * (5 : ZMod M) = 0 := by
      have h5nat : (5 : ZMod M) = ((5 : ℕ) : ZMod M) := rfl
      rw [h5nat, ← Nat.cast_mul]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr ((pow_succ 5 e).symm ▸ dvd_refl _)
    calc (c : ZMod M) * ((5 ^ e : ℕ) : ZMod M) *
            (coeff pq.1 (expand 5 (NeZero.ne 5) (F1 ^ 4)) * ((5 * w : ℕ) : ZMod M))
        = (c : ZMod M) * coeff pq.1 (expand 5 (NeZero.ne 5) (F1 ^ 4)) * (w : ZMod M) *
            (((5 ^ e : ℕ) : ZMod M) * (5 : ZMod M)) := by push_cast; ring
      _ = 0 := by rw [hzero, mul_zero]
  · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5p, zero_mul, mul_zero]

private lemma offset_c6_eq (k β : ℕ) :
    (22 * 5 ^ (2 * k + 2 * β + 2) + 5 ^ (2 * k) + 1) / 24 =
      (2 * 5 ^ (2 * k + 2 * β) + 4 * 5 ^ (2 * k + 2 * β + 1)) + offsetEvenEvenBeta k β := by
  have h1 := twentyFour_mul_offsetEvenEvenBeta k β
  have hp1 : 5 ^ (2 * k + 2 * β + 1) = 5 * 5 ^ (2 * k + 2 * β) := by rw [pow_succ']
  have hp2 : 5 ^ (2 * k + 2 * β + 2) = 25 * 5 ^ (2 * k + 2 * β) := by
    rw [pow_succ', hp1]; ring
  have h2 : 22 * 5 ^ (2 * k + 2 * β + 2) + 5 ^ (2 * k) + 1 =
      24 * ((2 * 5 ^ (2 * k + 2 * β) + 4 * 5 ^ (2 * k + 2 * β + 1)) +
        offsetEvenEvenBeta k β) := by
    calc 22 * 5 ^ (2 * k + 2 * β + 2) + 5 ^ (2 * k) + 1
        = 528 * 5 ^ (2 * k + 2 * β) + (22 * 5 ^ (2 * k + 2 * β) + 5 ^ (2 * k) + 1) := by
          rw [hp2]; ring
      _ = 24 * (2 * 5 ^ (2 * k + 2 * β) + 4 * 5 ^ (2 * k + 2 * β + 1)) +
            24 * offsetEvenEvenBeta k β := by rw [hp1, h1]; ring
      _ = 24 * ((2 * 5 ^ (2 * k + 2 * β) + 4 * 5 ^ (2 * k + 2 * β + 1)) +
            offsetEvenEvenBeta k β) := by ring
  rw [h2, Nat.mul_div_right _ (by decide : 0 < 24)]

private lemma five_dvd_part_five_mul_add_four (m : ℕ) :
    5 ∣ Fintype.card (Nat.Partition (5 * m + 4)) := by
  rw [← ZMod.natCast_eq_zero_iff]
  have h1 := congr_arg (coeff m) (hh_gf_odd (ZMod 5) (k := 1) (le_refl 1))
  have hd1 : deltaFivePow 1 = 4 := by decide
  rw [coeff_mk, hd1, map_sum] at h1
  simp only [Nat.reduceMul, Nat.reduceSub, pow_one] at h1
  rw [h1]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_Icc] at hx
  rcases hx with ⟨hx1, hx2⟩
  have hx5 : x ≤ 5 := le_trans hx2 (by decide)
  have hx0 : (hhCoeff 1 x : ZMod 5) = 0 := by interval_cases x <;> decide
  rw [coeff_smul, hx0, zero_smul]

/-- Theorem 1.1 (`\eqref{c6}`): for all $n, \beta \ge 0$ and $k \ge 1$,
$$p_{1, 5^{2k}}\left(5^{2k+2\beta+2} n +
  \frac{22 \cdot 5^{2k+2\beta+2} + 5^{2k} + 1}{24}\right) \equiv 0 \pmod{5^{2k+\beta+1}}.$$ -/
theorem twoColorMult_congruence_c6 (n β : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    5 ^ (2 * k + β + 1) ∣
      twoColorMultPartitionCount (5 ^ (2 * k))
        (5 ^ (2 * k + 2 * β + 2) * n + (22 * 5 ^ (2 * k + 2 * β + 2) + 5 ^ (2 * k) + 1) / 24) := by
  rw [offset_c6_eq k β, ← ZMod.natCast_eq_zero_iff]
  have hidx : 5 ^ (2 * k + 2 * β + 2) * n +
      ((2 * 5 ^ (2 * k + 2 * β) + 4 * 5 ^ (2 * k + 2 * β + 1)) + offsetEvenEvenBeta k β) =
      5 ^ (2 * k + 2 * β) * (5 * (5 * n + 4) + 2) + offsetEvenEvenBeta k β := by
    have hp1 : 5 ^ (2 * k + 2 * β + 1) = 5 ^ (2 * k + 2 * β) * 5 := by rw [pow_succ]
    have hp2 : 5 ^ (2 * k + 2 * β + 2) = 5 ^ (2 * k + 2 * β) * 25 := by
      rw [pow_succ, hp1]; ring
    rw [hp1, hp2]; ring
  rw [hidx]
  set e := 2 * k + β
  set M := 5 ^ (e + 1)
  change (twoColorMultPartitionCount (5 ^ (2 * k))
    (5 ^ (2 * k + 2 * β) * (5 * (5 * n + 4) + 2) + offsetEvenEvenBeta k β) : ZMod M) = 0
  set F1 := pentagonalSeries (ZMod M)
  set F5 := expand 5 (NeZero.ne 5) F1
  set F25 := expand 25 (NeZero.ne 25) F1
  set R1 := rogersRamanujan (ZMod M)
  set R1inv := rogersRamanujanInv (ZMod M)
  set R5 := expand 5 (NeZero.ne 5) R1
  set R5inv := expand 5 (NeZero.ne 5) R1inv
  have hgf := twoColorMult_gf_even_evenBeta (ZMod M) hk β
  have hsingle :
      (∑ j ∈ Finset.Icc 1 (5 ^ (2 * k + 2 * β)),
        (seqYEven k (2 * β + 2) j : ZMod M) •
          ((X : (ZMod M)⟦X⟧) ^ (j - 1) * F5 ^ (6 * j) * Ring.inverse F1 ^ (6 * j + 2))) =
      (seqYEven k (2 * β + 2) 1 : ZMod M) • (F5 ^ 6 * Ring.inverse F1 ^ 8) := by
    have h1mem : 1 ∈ Finset.Icc 1 (5 ^ (2 * k + 2 * β)) :=
      Finset.mem_Icc.mpr ⟨le_refl 1, Nat.one_le_pow _ _ (by decide)⟩
    rw [← Finset.add_sum_erase _ _ h1mem]
    have hrest :
        (∑ j ∈ (Finset.Icc 1 (5 ^ (2 * k + 2 * β))).erase 1,
          (seqYEven k (2 * β + 2) j : ZMod M) •
            ((X : (ZMod M)⟦X⟧) ^ (j - 1) * F5 ^ (6 * j) * Ring.inverse F1 ^ (6 * j + 2))) =
        0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_erase, Finset.mem_Icc] at hj
      have hdvd : M ∣ seqYEven k (2 * β + 2) j :=
        five_pow_dvd_mul_of_le (by omega : e + 1 ≤ 2 * k + β + (5 * j - 5) / 2)
          (five_pow_dvd_seqYEven_even hj.2.1 hk β)
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_smul]
    rw [hrest, add_zero]
    simp
  rw [hsingle] at hgf
  obtain ⟨c, hc⟩ := five_pow_dvd_seqYEven_even (le_refl 1) hk β
  have hc' : (seqYEven k (2 * β + 2) 1 : ZMod M) =
      (c : ZMod M) * ((5 ^ e : ℕ) : ZMod M) := by
    rw [show 2 * k + β + (5 * 1 - 5) / 2 = e by omega] at hc
    rw [hc, Nat.cast_mul, mul_comm]
  have h5_step1 :
      ((5 ^ e : ℕ) : ZMod M) • (F5 ^ 6 * Ring.inverse F1 ^ 8) =
      ((5 ^ e : ℕ) : ZMod M) • (F5 ^ 4 * F1 ^ 2) := by
    refine five_pow_smul_eq_of_five_dvd ?_
    obtain ⟨D, hD⟩ := five_dvd_pentagonal_pow_five_sub_zmod M
    refine ⟨-D * ((F1 ^ 5 + F5) * (F5 ^ 4 * Ring.inverse F1 ^ 8)), ?_⟩
    have hinv10 : Ring.inverse F1 ^ 8 * F1 ^ 10 = F1 ^ 2 := by
      rw [show (10 : ℕ) = 8 + 2 by decide, pow_add, ← mul_assoc,
        ← mul_pow, Ring.inverse_mul_cancel _ (isUnit_pentagonalSeries (ZMod M)), one_pow, one_mul]
    calc F5 ^ 6 * Ring.inverse F1 ^ 8 - F5 ^ 4 * F1 ^ 2
        = F5 ^ 6 * Ring.inverse F1 ^ 8 - F5 ^ 4 * (Ring.inverse F1 ^ 8 * F1 ^ 10) := by
          rw [hinv10]
      _ = -(F1 ^ 5 - F5) * ((F1 ^ 5 + F5) * (F5 ^ 4 * Ring.inverse F1 ^ 8)) := by ring
      _ = (5 : ZMod M) • (-D * ((F1 ^ 5 + F5) * (F5 ^ 4 * Ring.inverse F1 ^ 8))) := by
          rw [hD, ← neg_smul, smul_mul_assoc, neg_smul, ← smul_neg, ← neg_mul]
  have hRR : R5 * R5inv = 1 := by
    rw [← map_mul, rogersRamanujan_mul_rogersRamanujanInv, map_one]
  have hsq : (R5 - (X : (ZMod M)⟦X⟧) - (X : (ZMod M)⟦X⟧) ^ 2 * R5inv) ^ 2 =
      (R5 ^ 2 - (X : (ZMod M)⟦X⟧) ^ 2) +
        (X : (ZMod M)⟦X⟧) * (-2 * R5) +
        (X : (ZMod M)⟦X⟧) ^ 3 * (2 * R5inv) +
        (X : (ZMod M)⟦X⟧) ^ 4 * R5inv ^ 2 := by
    calc (R5 - (X : (ZMod M)⟦X⟧) - (X : (ZMod M)⟦X⟧) ^ 2 * R5inv) ^ 2
        = (R5 ^ 2 - (X : (ZMod M)⟦X⟧) ^ 2) +
            (X : (ZMod M)⟦X⟧) * (-2 * R5) +
            (X : (ZMod M)⟦X⟧) ^ 3 * (2 * R5inv) +
            (X : (ZMod M)⟦X⟧) ^ 4 * R5inv ^ 2 -
            2 * (X : (ZMod M)⟦X⟧) ^ 2 * (R5 * R5inv - 1) := by ring
      _ = _ := by rw [hRR]; ring
  have hF25_eq : F25 = expand 5 (NeZero.ne 5) F5 := by
    ext d
    by_cases h25 : 25 ∣ d
    · obtain ⟨m, rfl⟩ := h25
      conv_rhs => rw [show 25 * m = 5 * (5 * m) by omega, coeff_expand_mul, coeff_expand_mul]
      rw [coeff_expand_mul]
    · rw [coeff_expand_of_not_dvd 25 (NeZero.ne 25) _ h25]
      by_cases h5 : 5 ∣ d
      · obtain ⟨m, rfl⟩ := h5
        rw [coeff_expand_mul, coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ (by omega)]
      · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5]
  have hcoeff1 := congr_arg (coeff (5 * (5 * n + 4) + 2)) hgf
  rw [coeff_mk, hc', mul_smul, h5_step1, coeff_smul, coeff_smul] at hcoeff1
  have hdissect : F5 ^ 4 * F1 ^ 2 =
      expand 5 (NeZero.ne 5) (F1 ^ 4 * F5 ^ 2) *
        ((R5 ^ 2 - (X : (ZMod M)⟦X⟧) ^ 2) +
          (X : (ZMod M)⟦X⟧) * (-2 * R5) +
          (X : (ZMod M)⟦X⟧) ^ 3 * (2 * R5inv) +
          (X : (ZMod M)⟦X⟧) ^ 4 * R5inv ^ 2) := by
    calc F5 ^ 4 * F1 ^ 2
        = F5 ^ 4 * (F25 * (R5 - (X : (ZMod M)⟦X⟧) - (X : (ZMod M)⟦X⟧) ^ 2 * R5inv)) ^ 2 := by
          rw [show F1 = pentagonalSeries (ZMod M) from rfl, pentagonalSeries_five_dissection]
      _ = (F5 ^ 4 * F25 ^ 2) *
            (R5 - (X : (ZMod M)⟦X⟧) - (X : (ZMod M)⟦X⟧) ^ 2 * R5inv) ^ 2 := by ring
      _ = _ := by
          rw [hF25_eq, hsq, map_mul, map_pow, map_pow]
  set G := F1 ^ 4 * F5 ^ 2
  have hcoeff_extract :
      coeff (5 * (5 * n + 4) + 2) (F5 ^ 4 * F1 ^ 2) = -coeff (5 * n + 4) G := by
    rw [hdissect]
    have hsplit : expand 5 (NeZero.ne 5) G *
        ((R5 ^ 2 - (X : (ZMod M)⟦X⟧) ^ 2) +
          (X : (ZMod M)⟦X⟧) * (-2 * R5) +
          (X : (ZMod M)⟦X⟧) ^ 3 * (2 * R5inv) +
          (X : (ZMod M)⟦X⟧) ^ 4 * R5inv ^ 2) =
        expand 5 (NeZero.ne 5) (G * R1 ^ 2) +
        (X : (ZMod M)⟦X⟧) ^ 1 * expand 5 (NeZero.ne 5) (G * (-2 * R1)) +
        (X : (ZMod M)⟦X⟧) ^ 2 * expand 5 (NeZero.ne 5) (-G) +
        (X : (ZMod M)⟦X⟧) ^ 3 * expand 5 (NeZero.ne 5) (G * (2 * R1inv)) +
        (X : (ZMod M)⟦X⟧) ^ 4 * expand 5 (NeZero.ne 5) (G * R1inv ^ 2) := by
      simp only [R5, R5inv, map_mul, map_neg, map_pow, map_ofNat]
      ring
    have hX_mul : ∀ (k : ℕ) (P : (ZMod M)⟦X⟧), k ≤ 5 * (5 * n + 4) + 2 →
        coeff (5 * (5 * n + 4) + 2) ((X : (ZMod M)⟦X⟧) ^ k * P) =
          coeff (5 * (5 * n + 4) + 2 - k) P := by
      intro k P hk
      simp [coeff_X_pow_mul', hk]
    rw [hsplit, map_add, map_add, map_add, map_add,
      coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ (by omega : ¬ 5 ∣ 5 * (5 * n + 4) + 2),
      hX_mul 1 _ (by omega),
      coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ (by omega : ¬ 5 ∣ 5 * (5 * n + 4) + 2 - 1),
      hX_mul 2 _ (by omega),
      show 5 * (5 * n + 4) + 2 - 2 = 5 * (5 * n + 4) by omega, coeff_expand_mul,
      hX_mul 3 _ (by omega),
      coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ (by omega : ¬ 5 ∣ 5 * (5 * n + 4) + 2 - 3),
      hX_mul 4 _ (by omega),
      coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ (by omega : ¬ 5 ∣ 5 * (5 * n + 4) + 2 - 4),
      map_neg]
    ring
  have h5_step2 :
      ((5 ^ e : ℕ) : ZMod M) • G =
      ((5 ^ e : ℕ) : ZMod M) • (F5 ^ 3 * Ring.inverse F1) := by
    refine five_pow_smul_eq_of_five_dvd ?_
    obtain ⟨D, hD⟩ := five_dvd_pentagonal_pow_five_sub_zmod M
    refine ⟨D * (F5 ^ 2 * Ring.inverse F1), ?_⟩
    have hinv1 : F1 ^ 5 * Ring.inverse F1 = F1 ^ 4 := by
      rw [show (5 : ℕ) = 4 + 1 by decide, pow_add, mul_assoc, pow_one,
        Ring.mul_inverse_cancel _ (isUnit_pentagonalSeries (ZMod M)), mul_one]
    calc G - F5 ^ 3 * Ring.inverse F1
        = (F1 ^ 5 * Ring.inverse F1) * F5 ^ 2 - F5 ^ 3 * Ring.inverse F1 := by
          dsimp [G]; rw [hinv1]
      _ = (F1 ^ 5 - F5) * (F5 ^ 2 * Ring.inverse F1) := by ring
      _ = (5 : ZMod M) • (D * (F5 ^ 2 * Ring.inverse F1)) := by rw [hD, smul_mul_assoc]
  rw [hcoeff_extract, smul_neg, smul_neg, ← coeff_smul, h5_step2, coeff_smul,
    smul_eq_mul, smul_eq_mul] at hcoeff1
  rw [hcoeff1, ← mul_assoc]
  have hpart_ser : mk (fun r : ℕ ↦ (Fintype.card (Nat.Partition r) : ZMod M)) =
      Nat.Partition.partitionSeries (ZMod M) := by
    ext r; simp [Nat.Partition.coeff_partitionSeries]
  have hP1 : Ring.inverse F1 = mk fun r ↦ (Fintype.card (Nat.Partition r) : ZMod M) := by
    rw [hpart_ser]
    apply (isUnit_pentagonalSeries (ZMod M)).mul_right_cancel
    rw [Ring.inverse_mul_cancel _ (isUnit_pentagonalSeries (ZMod M)),
      Nat.Partition.partitionSeries_mul_pentagonalSeries]
  have hF5_3 : F5 ^ 3 = expand 5 (NeZero.ne 5) (F1 ^ 3) := by rw [map_pow]
  rw [hP1, hF5_3, coeff_mul, Finset.mul_sum]
  refine neg_eq_zero.mpr (Finset.sum_eq_zero fun pq hpq ↦ ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
  by_cases h5p : 5 ∣ pq.1
  · obtain ⟨u, hu⟩ := h5p
    have hq_eq : pq.2 = 5 * (n - u) + 4 := by omega
    rw [hq_eq, coeff_mk]
    obtain ⟨w, hw⟩ := five_dvd_part_five_mul_add_four (n - u)
    rw [hw]
    have hzero : ((5 ^ e : ℕ) : ZMod M) * (5 : ZMod M) = 0 := by
      have h5nat : (5 : ZMod M) = ((5 : ℕ) : ZMod M) := rfl
      rw [h5nat, ← Nat.cast_mul]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr ((pow_succ 5 e).symm ▸ dvd_refl _)
    calc (c : ZMod M) * ((5 ^ e : ℕ) : ZMod M) *
            (coeff pq.1 (expand 5 (NeZero.ne 5) (F1 ^ 3)) * ((5 * w : ℕ) : ZMod M))
        = (c : ZMod M) * coeff pq.1 (expand 5 (NeZero.ne 5) (F1 ^ 3)) * (w : ZMod M) *
            (((5 ^ e : ℕ) : ZMod M) * (5 : ZMod M)) := by push_cast; ring
      _ = 0 := by rw [hzero, mul_zero]
  · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5p, zero_mul, mul_zero]

/-! ### Corollaries: Wang (`\eqref{W1}`--`\eqref{W2}`) and Ranganath (`\eqref{RD}`) -/

/-- Wang's congruences (`\eqref{W1}`--`\eqref{W2}`) for $p_{1, 5}(n)$, recovered by specializing
Theorem 1.1 (`\eqref{c1}` and `\eqref{c4}` with $r \in \{2, 4\}$) to $k = 1$. -/
theorem wang_congruences_cor (n β : ℕ) :
    5 ^ (β + 1) ∣ twoColorMultPartitionCount 5 (5 ^ (β + 1) * n + (3 * 5 ^ (β + 1) + 1) / 4) ∧
    5 ^ (β + 2) ∣ twoColorMultPartitionCount 5 (5 ^ (β + 2) * n + (11 * 5 ^ (β + 1) + 1) / 4) ∧
    5 ^ (β + 2) ∣ twoColorMultPartitionCount 5 (5 ^ (β + 2) * n + (19 * 5 ^ (β + 1) + 1) / 4) := by
  have hp1 : 5 ^ (2 * 1 + β - 1) = 5 ^ (β + 1) := by congr 1; omega
  have hp2 : 5 ^ (2 * 1 + β) = 5 ^ (β + 2) := by congr 1; omega
  have hp0 : 5 ^ (2 * 1 - 1) = 5 := by decide
  refine ⟨?_, ?_, ?_⟩
  · have h1 := twoColorMult_congruence_c1 n β (k := 1) (le_refl 1)
    rw [hp1, hp0] at h1
    rwa [show (18 * 5 ^ (β + 1) + 5 + 1) / 24 = (3 * 5 ^ (β + 1) + 1) / 4 by omega] at h1
  · have h2 := twoColorMult_congruence_c4 n β 2 (k := 1) (le_refl 1) (by decide) (by decide)
    rw [hp2, hp1, hp0] at h2
    rwa [show ((24 * 2 + 18) * 5 ^ (β + 1) + 5 + 1) / 24 =
      (11 * 5 ^ (β + 1) + 1) / 4 by omega] at h2
  · have h3 := twoColorMult_congruence_c4 n β 4 (k := 1) (le_refl 1) (by decide) (by decide)
    rw [hp2, hp1, hp0] at h3
    rwa [show ((24 * 4 + 18) * 5 ^ (β + 1) + 5 + 1) / 24 =
      (19 * 5 ^ (β + 1) + 1) / 4 by omega] at h3

/-- Ranganath's congruences (`\eqref{RD}`) for $p_{1, 25}(n)$, recovered by specializing
Theorem 1.1 (`\eqref{c2}` and `\eqref{c3}`) to $k = 1$. -/
theorem ranganath_congruences_cor (n β : ℕ) :
    5 ^ (β + 1) ∣
      twoColorMultPartitionCount 25 (5 ^ (2 * β + 1) * n + (7 * 5 ^ (2 * β + 1) + 13) / 12) ∧
    5 ^ (β + 2) ∣
      twoColorMultPartitionCount 25 (5 ^ (2 * β + 2) * n + (11 * 5 ^ (2 * β + 2) + 13) / 12) := by
  have hp1 : 5 ^ (2 * 1 + β - 1) = 5 ^ (β + 1) := by congr 1; omega
  have hp2 : 5 ^ (2 * 1 + β) = 5 ^ (β + 2) := by congr 1; omega
  have hp3 : 5 ^ (2 * 1 + 2 * β - 1) = 5 ^ (2 * β + 1) := by congr 1; omega
  have hp4 : 5 ^ (2 * 1 + 2 * β) = 5 ^ (2 * β + 2) := by congr 1; omega
  have hp0 : 5 ^ (2 * 1) = 25 := by decide
  refine ⟨?_, ?_⟩
  · have h1 := twoColorMult_congruence_c2 n β (k := 1) (le_refl 1)
    rw [hp1, hp3, hp0] at h1
    rwa [show (14 * 5 ^ (2 * β + 1) + 25 + 1) / 24 =
      (7 * 5 ^ (2 * β + 1) + 13) / 12 by omega] at h1
  · have h2 := twoColorMult_congruence_c3 n β (k := 1) (le_refl 1)
    rw [hp2, hp4, hp0] at h2
    rwa [show (22 * 5 ^ (2 * β + 2) + 25 + 1) / 24 =
      (11 * 5 ^ (2 * β + 2) + 13) / 12 by omega] at h2

/-! ### Non-Vacuity Verification on Explicit 2-Color Partitions -/

/-- Non-vacuity check: the case $k = 1, \beta = 0, n = 0$ of `\eqref{c1}` asserts
$5 \mid p_{1, 5}(4)$, where $p_{1, 5}(4) = p(4) = 5 > 0$. -/
theorem twoColorMultPartitionCount_five_four :
    twoColorMultPartitionCount 5 4 = 5 := by
  have h1 := congr_arg (coeff 0) (twoColorMult_gf_odd ℤ (k := 1) (β := 0) (le_refl 1))
  have hd1 : offsetOdd 1 0 = 4 := by decide
  simp only [coeff_mk, mul_zero, zero_add, hd1, Nat.reduceMul, Nat.reduceSub, pow_one,
    map_sum] at h1
  have hp0 : constantCoeff (pentagonalSeries ℤ) = 1 := by
    have h0 := congr_arg constantCoeff (Nat.Partition.partitionSeries_mul_pentagonalSeries ℤ)
    simp only [map_mul, ← coeff_zero_eq_constantCoeff, Nat.Partition.coeff_partitionSeries,
      Fintype.card_unique, Nat.cast_one, one_mul, map_one] at h0
    rwa [coeff_zero_eq_constantCoeff] at h0
  have hinv0 : constantCoeff (Ring.inverse (pentagonalSeries ℤ)) = 1 := by
    have h0 := congr_arg constantCoeff (Ring.inverse_mul_cancel _ (isUnit_pentagonalSeries ℤ))
    rw [map_mul, hp0, mul_one, map_one] at h0
    exact h0
  have hexp0 : constantCoeff (expand 5 (NeZero.ne 5) (pentagonalSeries ℤ)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, show (0 : ℕ) = 5 * 0 by rfl, coeff_expand_mul,
      coeff_zero_eq_constantCoeff, hp0]
  rw [Finset.sum_eq_single 1] at h1
  · simp only [Nat.sub_self, pow_zero, one_mul, seqYOdd_one, Nat.reduceSub,
      hhCoeff_one_one, Nat.cast_ofNat, coeff_smul, smul_eq_mul, coeff_zero_eq_constantCoeff,
      map_mul, map_pow, hexp0, hinv0, one_pow, mul_one] at h1
    exact Int.ofNat.inj h1
  · intro i hi hne
    rw [Finset.mem_Icc] at hi
    obtain ⟨m, hm⟩ : ∃ m, i - 1 = m + 1 := ⟨i - 2, by omega⟩
    rw [hm, coeff_smul, mul_assoc]
    simp [coeff_X_pow_mul']
  · intro hnot
    exact absurd (Finset.mem_Icc.mpr ⟨le_refl 1, by decide⟩) hnot

/-- Non-vacuity check: the canonical carrier `TwoColorMultPartition 5 4` has cardinality $5$. -/
theorem card_twoColorMultPartition_five_four :
    Fintype.card (TwoColorMultPartition 5 4) = 5 := by
  rw [card_twoColorMultPartition, twoColorMultPartitionCount_five_four]

end Papers.arxiv_2503_10113
