module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Azim Shaikh, Amitabha Tripathi, "On
   the Frobenius Problem for Some Generalized Fibonacci Subsequences -- II", arXiv:2507.00495
   (arXiv:2507.00495v1), https://arxiv.org/abs/2507.00495v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00495.GreedyAlgorithm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Greedy Fibonacci Decompositions for Even-Stepped Subsequences

This module formalizes the greedy decomposition of `F_m - 1` and the associated subsequence
Apéry-element evaluation from Section 3.2 of Shaikh and Tripathi, *On the Frobenius Problem for
Some Generalized Fibonacci Subsequences -- II* (`arXiv:2507.00495v1`), under standard Lean axioms.

## Main declarations

- `greedyFibRank_fib_sub_one_odd`, `greedyFibCoeff_fib_sub_one_odd`: greedy rank and coefficients
  of `F_m - 1` for odd `m > 2` and even `d ≥ 2`.
- `greedyFibRank_fib_sub_one_even_lt`, `greedyFibCoeff_fib_sub_one_even_lt`,
  `greedyFibRank_fib_sub_one_even_ge`, `greedyFibCoeff_fib_sub_one_even_ge`: greedy rank and
  coefficients of `F_m - 1` when `2 < m < d` and when `m > 2` is even with `d ≤ m`.
- `subseqAperyElem_fib_sub_one_int`, `subseqAperyElem_fib_sub_one_eq`,
  `subseqAperyElem_fib_sub_one_eq_iff`: exact signed `ℤ` formula for `s(F_m - 1)` across all
  `m > 2`, the valid-domain evaluation `s(F_m - 1) = F_d * V_{n+m} - V_{n+d} + V_n`, and the
  sharp equivalence characterizing when that identity holds.
- `greedy_fibonacci_part_iii_counterexample_even_lt_two_d`,
  `greedy_fibonacci_part_iii_counterexample_eq_d`,
  `greedy_fibonacci_part_iii_counterexample_even_lt_d`,
  `greedy_fibonacci_part_iii_counterexample_odd_lt_d_sub_one`: counterexamples satisfying all
  standing assumptions of the paper in each regime outside the valid domain.

## Source correspondence

Specification file: `Ryan.tex` (`arXiv:2507.00495v1`), Section 3.2
(`Ryan.tex` lines 680–822):

- Proposition `\ref{greedy_fibonacci}`(i) — `greedyFibRank_fib_sub_one_odd`,
  `greedyFibCoeff_fib_sub_one_odd`.
- Proposition `\ref{greedy_fibonacci}`(ii) — `greedyFibRank_fib_sub_one_even_lt`,
  `greedyFibCoeff_fib_sub_one_even_lt`, `greedyFibRank_fib_sub_one_even_ge`,
  `greedyFibCoeff_fib_sub_one_even_ge`.
- Proposition `\ref{greedy_fibonacci}`(iii) — `subseqAperyElem_fib_sub_one_int`,
  `subseqAperyElem_fib_sub_one_eq`, `subseqAperyElem_fib_sub_one_eq_iff`.

## Formalization Notes

* In `Ryan.tex` (`arXiv:2507.00495v1`, Proposition
  `\ref{greedy_fibonacci}`(iii), lines 705–707 and 794–821), the formula
  `s(F_m - 1) = F_d V_{n+m} - V_{n+d} + V_n` for even `d ≥ 2` and `m > 2` requires
  `2 * d ≤ m ∨ (d ≤ m ∧ Odd m) ∨ m + 1 = d` (`subseqAperyElem_fib_sub_one_eq_iff`). In the proof
  for even `m` with `d ≤ m < 2 * d` (`q = 1`), the sum `(L_d - 2) ∑_{i=1}^{q-2} V_{n+id}` is empty
  and `q - 1 = 0`, so no `- V_{n+d} + V_n` telescoping term arises and `s(F_m - 1)` equals
  `F_d V_{n+m} - V_{n+d}` instead; and when `m < d`, `s(F_m - 1) = (F_m - 1) V_{n+d}` equals
  `F_d V_{n+m} - V_{n+d} - (-1)^m F_{d-m} V_n`, matching `+ V_n` only when `m + 1 = d`
  (`subseqAperyElem_fib_sub_one_int`). Concrete counterexamples satisfying all standing
  assumptions (`gcd(a, b) = 1`, `gcd(V_n, F_d) = 1`, even `d ≥ 2`, `m > 2`,
  `1 ≤ F_m - 1 < V_n`) in each excluded regime are proved in
  `greedy_fibonacci_part_iii_counterexample_even_lt_two_d` (`n = 8, d = 6, m = 8`),
  `greedy_fibonacci_part_iii_counterexample_eq_d` (`n = 5, d = 4, m = 4`),
  `greedy_fibonacci_part_iii_counterexample_even_lt_d` (`n = 4, d = 6, m = 4`), and
  `greedy_fibonacci_part_iii_counterexample_odd_lt_d_sub_one` (`n = 5, d = 8, m = 5`).
-/

public section

namespace Papers.arxiv_2507_00495

section Helpers

private lemma three_le_lucas_of_two_le {d : ℕ} (hd : 2 ≤ d) : 3 ≤ Nat.lucas d := by
  have h := Nat.lucas_strictMonoOn.monotoneOn (by simp : (2 : ℕ) ∈ Set.Ici 1)
    (by simp [Set.mem_Ici]; omega : d ∈ Set.Ici 1) hd
  rwa [Nat.lucas_two] at h

private lemma icc_insert_top {a b : ℕ} (hab : a ≤ b) :
    Finset.Icc a b = insert b (Finset.Icc a (b - 1)) := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma icc_insert_succ {a k : ℕ} (hak : a ≤ k + 1) :
    Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma top_not_mem_icc (a : ℕ) {b : ℕ} (hb : 1 ≤ b) : b ∉ Finset.Icc a (b - 1) := by
  simp only [Finset.mem_Icc]; omega

private lemma sum_const_lucas_sub_two {d m : ℕ} (hd : 2 ≤ d) (hd_even : Even d) :
    (Nat.lucas d - 2) * ∑ t ∈ Finset.Icc 1 m, fibWeight d t =
      if m = 0 then 0 else fibWeight d (m + 1) - fibWeight d m - 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm.ne')]
    exact lucas_sub_two_mul_sum_fibWeight_one hm hd hd_even

private lemma prefix_lt_const_lucas_sub_two {d m j : ℕ} {c : ℕ → ℕ} (hd : 2 ≤ d)
    (hd_even : Even d) (hj1 : 1 ≤ j) (hj : j ≤ m + 1)
    (hc : ∀ t ∈ Finset.Icc 1 m, c t = Nat.lucas d - 2) :
    ∑ t ∈ Finset.Icc 1 (j - 1), c t * fibWeight d t < fibWeight d j := by
  rcases eq_or_lt_of_le hj1 with rfl | hj2
  · simp [fibWeight_pos (by omega : 1 ≤ d) le_rfl]
  · have hsub : ∑ t ∈ Finset.Icc 1 (j - 1), c t * fibWeight d t =
        fibWeight d j - fibWeight d (j - 1) - 1 := by
      rw [Finset.sum_congr rfl fun t ht ↦ by
          rw [hc t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by
            have := (Finset.mem_Icc.mp ht).2; omega⟩)], ← Finset.mul_sum,
        sum_const_lucas_sub_two hd hd_even, ite_eq_right_iff.mpr (fun h0 ↦ by omega),
        Nat.sub_add_cancel hj1]
    have hle := fibWeight_mono d (by omega : j - 1 ≤ j)
    have hpos := fibWeight_pos (by omega : 1 ≤ d) (by omega : 1 ≤ j - 1); omega

private lemma prefix_q_sub_one_eq {d q : ℕ} {c : ℕ → ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (hq : 1 ≤ q) (hc_const : ∀ t ∈ Finset.Icc 1 (q - 2), c t = Nat.lucas d - 2)
    (hc_q1 : 2 ≤ q → c (q - 1) = Nat.lucas d - 1) :
    ∑ t ∈ Finset.Icc 1 (q - 1), c t * fibWeight d t = fibWeight d q - 1 := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp [fibWeight_one (by omega : 1 ≤ d)]
  · rcases eq_or_lt_of_le (by omega : 2 ≤ q) with rfl | hq3
    · simp [hc_q1 le_rfl, fibWeight_one (by omega : 1 ≤ d), fibWeight_two (by omega : 1 ≤ d)]
    · rw [icc_insert_top (by omega : 1 ≤ q - 1),
        Finset.sum_insert (top_not_mem_icc 1 (by omega)), show q - 1 - 1 = q - 2 by omega,
        hc_q1 hq2, Finset.sum_congr rfl fun t ht ↦ by rw [hc_const t ht], ← Finset.mul_sum,
        sum_const_lucas_sub_two hd hd_even]
      simp only [show q - 2 ≠ 0 by omega, ↓reduceIte]
      have hL3 := three_le_lucas_of_two_le hd
      have hrec := fibWeight_add_sub_two (d := d) (k := q) hd hd_even hq2
      have hlt_w := fibWeight_lt hd (by omega : q - 2 < q - 1)
      have hw1 := fibWeight_pos (by omega : 1 ≤ d) (by omega : 1 ≤ q - 1)
      have hwq := fibWeight_pos (by omega : 1 ≤ d) hq
      rw [show q - 2 + 1 = q - 1 by omega]
      zify [hwq, hw1, hlt_w.le, show 1 ≤ Nat.lucas d by omega,
        show 1 ≤ fibWeight d (q - 1) - fibWeight d (q - 2) by omega] at hrec ⊢; nlinarith

private lemma sum_lt_fibWeight_succ {d k : ℕ} {c : ℕ → ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (hk : 1 ≤ k) (hpref : ∑ t ∈ Finset.Icc 1 (k - 1), c t * fibWeight d t < fibWeight d k)
    (hck : c k ≤ Nat.lucas d - 2) :
    ∑ t ∈ Finset.Icc 1 k, c t * fibWeight d t < fibWeight d (k + 1) := by
  rw [icc_insert_top hk, Finset.sum_insert (top_not_mem_icc 1 hk)]
  have hL3 := three_le_lucas_of_two_le hd
  have hwk := fibWeight_pos (by omega : 1 ≤ d) hk
  have hmul : c k * fibWeight d k ≤ (Nat.lucas d - 2) * fibWeight d k :=
    Nat.mul_le_mul_right _ hck
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [Nat.sub_self, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty, add_zero,
      show (1 : ℕ) + 1 = 2 from rfl, fibWeight_one (by omega : 1 ≤ d),
      fibWeight_two (by omega : 1 ≤ d), mul_one] at *; omega
  · have hrec := fibWeight_add_sub_two (d := d) (k := k + 1) hd hd_even (by omega)
    rw [show k + 1 - 2 = k - 1 by omega, show k + 1 - 1 = k from rfl] at hrec
    have hlt_w := fibWeight_lt hd (by omega : k - 1 < k)
    zify [hwk, show 2 ≤ Nat.lucas d by omega] at hrec hlt_w hmul hpref ⊢; nlinarith

private lemma lucas_eq_fib_add {m : ℕ} (hm : 1 ≤ m) :
    Nat.lucas m = Nat.fib (m - 1) + Nat.fib (m + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm; rw [Nat.add_sub_cancel]
  induction k using Nat.twoStepInduction with
  | zero => rw [zero_add, Nat.lucas_one]; decide
  | one => rw [Nat.lucas_two]; decide
  | more k ih0 ih1 =>
    have hf0 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    have hf2 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
    have hL : Nat.lucas (k + 3) = Nat.lucas (k + 1) + Nat.lucas (k + 2) := Nat.lucas_add_two _
    have ih0' : Nat.lucas (k + 1) = Nat.fib k + Nat.fib (k + 2) := ih0
    have ih1' : Nat.lucas (k + 2) = Nat.fib (k + 1) + Nat.fib (k + 3) := ih1
    rw [show k + 2 + 1 = k + 3 from rfl, show k + 3 + 1 = k + 4 from rfl, hL, ih0', ih1']; omega

private lemma fib_lt_lucas_of_lt {d r : ℕ} (hd : 2 ≤ d) (hr : r < d) :
    Nat.fib r + 2 ≤ Nat.lucas d := by
  have hL := lucas_eq_fib_add (by omega : 1 ≤ d)
  have hf1 : Nat.fib r ≤ Nat.fib (d - 1) := Nat.fib_mono (by omega)
  have hf2 : 2 ≤ Nat.fib (d + 1) := (show 2 = Nat.fib 3 from rfl) ▸ Nat.fib_mono (by omega)
  omega

private lemma fib_mul_genFib_add_rem {a b n q r d : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hrd : r < d) :
    (Nat.fib d : ℤ) * genFib a b (n + q * d + r) =
      Nat.fib r * genFib a b (n + (q + 1) * d) +
        (-1 : ℤ) ^ r * Nat.fib (d - r) * genFib a b (n + q * d) := by
  have h := fib_mul_genFib_sub (a := a) (b := b) (m := n + q * d) (n := r) (d := d - r)
    (by omega) hr
  rw [add_assoc (n + q * d) r (d - r), Nat.add_sub_of_le hrd.le,
    show n + q * d + d = n + (q + 1) * d by ring,
    show (-1 : ℤ) ^ (r - 1) = -((-1 : ℤ) ^ r) by
      conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      ring] at h
  linarith

private lemma fib_add_rem_weight {d q r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (hrd : r < d) :
    (Nat.fib (q * d + r) : ℤ) =
      Nat.fib r * fibWeight d (q + 1) + (-1 : ℤ) ^ r * Nat.fib (d - r) * fibWeight d q := by
  apply mul_left_cancel₀ (a := (Nat.fib d : ℤ))
    (by exact_mod_cast (Nat.fib_pos.mpr (by omega : 0 < d)).ne')
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [fibWeight_one (by omega : 1 ≤ d), mul_comm]
  · have h := fib_mul_genFib_add_rem (a := 1) (b := 1) (n := q * d) (q := 0) (r := r) (d := d)
      (Nat.mul_pos hq (by omega)) hr hrd
    simp only [zero_mul, add_zero, genFib_one_one] at h
    have h1 : (Nat.fib d : ℤ) * fibWeight d (q + 1) = Nat.fib ((q + 1) * d) := by
      exact_mod_cast fib_mul_fibWeight d (q + 1)
    have h2 : (Nat.fib d : ℤ) * fibWeight d q = Nat.fib (q * d) := by
      exact_mod_cast fib_mul_fibWeight d q
    rw [show q * d + (0 + 1) * d = (q + 1) * d by ring] at h
    linear_combination h - (Nat.fib r : ℤ) * h1 - (-1 : ℤ) ^ r * Nat.fib (d - r) * h2

private lemma prefix_lt_patternA {d m k : ℕ} {c : ℕ → ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (hk_le : k ≤ m + 2) (hc_const : ∀ t ∈ Finset.Icc 1 m, c t = Nat.lucas d - 2)
    (hc_top : k = m + 2 → c (m + 1) ≤ Nat.lucas d - 1) :
    ∀ j ∈ Finset.Icc 1 k, ∑ t ∈ Finset.Icc 1 (j - 1), c t * fibWeight d t < fibWeight d j := by
  intro j hj; simp only [Finset.mem_Icc] at hj
  rcases le_or_gt j (m + 1) with hj_le | hj_eq
  · exact prefix_lt_const_lucas_sub_two hd hd_even hj.1 hj_le hc_const
  · obtain rfl : j = m + 2 := by omega
    have hc1 := hc_top (by omega)
    have hL3 := three_le_lucas_of_two_le hd
    rw [show m + 2 - 1 = m + 1 from rfl, icc_insert_top (by omega : 1 ≤ m + 1),
      Finset.sum_insert (top_not_mem_icc 1 (by omega)), Nat.add_sub_cancel,
      Finset.sum_congr rfl fun t ht ↦ by rw [hc_const t ht], ← Finset.mul_sum,
      sum_const_lucas_sub_two hd hd_even]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [↓reduceIte, add_zero, fibWeight_one (by omega : 1 ≤ d),
        fibWeight_two (by omega : 1 ≤ d), mul_one] at hc1 ⊢; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm.ne')]
      have hrec := fibWeight_add_sub_two (d := d) (k := m + 2) hd hd_even (by omega)
      rw [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 from rfl] at hrec
      have hlt_m := fibWeight_lt hd (by omega : m < m + 1)
      have hpos_m := fibWeight_pos (by omega : 1 ≤ d) hm
      have hge1 : 1 ≤ fibWeight d (m + 1) - fibWeight d m := by omega
      have hmul : c (m + 1) * fibWeight d (m + 1) ≤
          (Nat.lucas d - 1) * fibWeight d (m + 1) := Nat.mul_le_mul_right _ hc1
      zify [hlt_m.le, hge1, hpos_m, show 1 ≤ Nat.lucas d by omega] at hrec hmul ⊢
      nlinarith

private lemma prefix_lt_patternB {d q k : ℕ} {c : ℕ → ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (hq : 1 ≤ q) (hk_le : k ≤ q + 1)
    (hc_const : ∀ t ∈ Finset.Icc 1 (q - 2), c t = Nat.lucas d - 2)
    (hc_q1 : 2 ≤ q → c (q - 1) = Nat.lucas d - 1)
    (hc_top : k = q + 1 → c q ≤ Nat.lucas d - 2) :
    ∀ j ∈ Finset.Icc 1 k, ∑ t ∈ Finset.Icc 1 (j - 1), c t * fibWeight d t < fibWeight d j := by
  have hsum_q1 := prefix_q_sub_one_eq hd hd_even hq hc_const hc_q1
  intro j hj; simp only [Finset.mem_Icc] at hj
  rcases lt_trichotomy j q with hlt | rfl | hgt
  · exact prefix_lt_const_lucas_sub_two hd hd_even hj.1 (by omega) hc_const
  · rw [hsum_q1]; have := fibWeight_pos (by omega : 1 ≤ d) hq; omega
  · obtain rfl : j = q + 1 := by omega
    have hcq := hc_top (by omega)
    rw [Nat.add_sub_cancel, icc_insert_top hq, Finset.sum_insert (top_not_mem_icc 1 hq),
      hsum_q1]
    have hwq := fibWeight_pos (by omega : 1 ≤ d) hq
    have hL3 := three_le_lucas_of_two_le hd
    have hmul : c q * fibWeight d q ≤ (Nat.lucas d - 2) * fibWeight d q :=
      Nat.mul_le_mul_right _ hcq
    rcases eq_or_lt_of_le hq with rfl | hq2
    · rw [show (1 : ℕ) + 1 = 2 from rfl, fibWeight_one (by omega : 1 ≤ d),
        fibWeight_two (by omega : 1 ≤ d), mul_one]; omega
    · have hrec := fibWeight_add_sub_two (d := d) (k := q + 1) hd hd_even (by omega)
      rw [show q + 1 - 2 = q - 1 by omega, show q + 1 - 1 = q from rfl] at hrec
      have hlt_w := fibWeight_lt hd (by omega : q - 1 < q)
      zify [hwq, show 2 ≤ Nat.lucas d by omega] at hrec hlt_w hmul ⊢
      nlinarith

private lemma sum_const_lucas_sub_two_genFib_int {a b n d m : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (hd_even : Even d) :
    ((Nat.lucas d : ℤ) - 2) * ∑ i ∈ Finset.Icc 1 m, (genFib a b (n + i * d) : ℤ) =
      if m = 0 then 0
      else (genFib a b (n + (m + 1) * d) : ℤ) - genFib a b (n + m * d) -
        (genFib a b (n + d) - genFib a b n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm.ne')]
    exact lucas_sub_two_mul_sum_genFib_one_int hn hm hd hd_even

end Helpers

section GreedyFibonacci

private lemma odd_mod_of_even {m d : ℕ} (hd : Even d) (hm : Odd m) : Odd (m % d) := by
  rcases Nat.even_or_odd (m % d) with ⟨t, ht⟩ | hr
  · exfalso; obtain ⟨s, hs⟩ := hd; obtain ⟨u, hu⟩ := hm
    have hdiv : (m / d) * d + m % d = m := by rw [mul_comm]; exact Nat.div_add_mod m d
    have hqd : (m / d) * d = 2 * ((m / d) * s) := by rw [hs]; ring
    omega
  · exact hr

private lemma even_mod_of_even {m d : ℕ} (hd : Even d) (hm : Even m) : Even (m % d) := by
  rcases Nat.even_or_odd (m % d) with hr | ⟨t, ht⟩
  · exact hr
  · exfalso; obtain ⟨s, hs⟩ := hd; obtain ⟨u, hu⟩ := hm
    have hdiv : (m / d) * d + m % d = m := by rw [mul_comm]; exact Nat.div_add_mod m d
    have hqd : (m / d) * d = 2 * ((m / d) * s) := by rw [hs]; ring
    omega

private lemma fib_sub_one_odd_decomp {m d : ℕ} (hm : 2 < m) (hm_odd : Odd m)
    (hd : 2 ≤ d) (hd_even : Even d) :
    let q := m / d
    let r := m % d
    let k := if r = 1 then q else q + 1
    let c : ℕ → ℕ := fun t ↦
      if t = q + 1 then Nat.fib r - 1
      else if t = q then Nat.lucas d - Nat.fib (d - r) - 1
      else Nat.lucas d - 2
    1 ≤ k ∧ fibWeight d k ≤ Nat.fib m - 1 ∧ Nat.fib m - 1 < fibWeight d (k + 1) ∧
      (∑ t ∈ Finset.Icc 1 k, c t * fibWeight d t = Nat.fib m - 1) ∧
      (∀ i ∈ Finset.Icc 1 k, greedyFibCoeff d k (Nat.fib m - 1) i = c i) := by
  intro q r k c
  have hm_eq : q * d + r = m := by rw [mul_comm]; exact Nat.div_add_mod m d
  have hrd : r < d := Nat.mod_lt m (by omega)
  have hr_odd : Odd r := odd_mod_of_even hd_even hm_odd
  have hr1 : 1 ≤ r := by rcases hr_odd with ⟨t, ht⟩; omega
  have hf_lt := fib_lt_lucas_of_lt hd (by omega : d - r < d)
  have hfr_lt := fib_lt_lucas_of_lt hd hrd
  have hL3 := three_le_lucas_of_two_le hd
  have hFm2 : 2 ≤ Nat.fib m := (show 2 = Nat.fib 3 from rfl) ▸ Nat.fib_mono (by omega)
  have hk_pos : 1 ≤ k := by
    dsimp [k]; split_ifs with hr
    · have hdm : d ≤ m := by
        by_contra! hlt; change m % d = 1 at hr; rw [Nat.mod_eq_of_lt hlt] at hr; omega
      exact Nat.div_pos hdm (by omega)
    · exact Nat.succ_pos _
  have hsum : ∑ t ∈ Finset.Icc 1 k, c t * fibWeight d t = Nat.fib m - 1 := by
    have hfib := fib_add_rem_weight (q := q) (r := r) hd hr1 hrd
    rw [hm_eq, hr_odd.neg_one_pow, neg_one_mul] at hfib
    by_cases hr_eq : r = 1
    · have hdm : d ≤ m := by
        by_contra! hlt; change m % d = 1 at hr_eq; rw [Nat.mod_eq_of_lt hlt] at hr_eq; omega
      have hq1 : 1 ≤ q := Nat.div_pos hdm (by omega)
      have hk_eq : k = q := by simp [k, hr_eq]
      rw [hk_eq, icc_insert_top hq1, Finset.sum_insert (top_not_mem_icc 1 hq1),
        show c q = Nat.lucas d - Nat.fib (d - r) - 1 by
          simp only [c, show q ≠ q + 1 by omega, ↓reduceIte],
        Finset.sum_congr rfl fun t ht ↦ by
          simp only [Finset.mem_Icc] at ht
          rw [show c t = Nat.lucas d - 2 by
            simp [c, show t ≠ q + 1 by omega, show t ≠ q by omega]],
        ← Finset.mul_sum, sum_const_lucas_sub_two hd hd_even]
      rcases eq_or_lt_of_le hq1 with hq_eq1 | hq2
      · have hq1_e : q = 1 := hq_eq1.symm
        rw [hq1_e] at hfib ⊢
        rw [Nat.sub_self, fibWeight_one (by omega : 1 ≤ d), mul_one]
        simp only [↓reduceIte, add_zero, hr_eq, Nat.fib_one, Nat.cast_one, one_mul,
          show (1 : ℕ) + 1 = 2 from rfl, fibWeight_two (by omega : 1 ≤ d),
          fibWeight_one (by omega : 1 ≤ d)] at hfib ⊢
        have hL_fib := lucas_eq_fib_add (by omega : 1 ≤ d)
        zify [show Nat.fib (d - 1) + 1 ≤ Nat.lucas d by omega,
          show 1 ≤ Nat.fib m by omega] at hfib hL_fib ⊢; omega
      · simp only [show q - 1 ≠ 0 by omega, ↓reduceIte]
        rw [Nat.sub_add_cancel hq1]
        rw [hr_eq] at hfib ⊢
        have hf_lt1 : Nat.fib (d - 1) + 2 ≤ Nat.lucas d := hr_eq ▸ hf_lt
        have hrec := fibWeight_add_sub_two (d := d) (k := q + 1) hd hd_even (by omega)
        rw [show q + 1 - 2 = q - 1 by omega, show q + 1 - 1 = q from rfl] at hrec
        have hw1 := fibWeight_pos (by omega : 1 ≤ d) (by omega : 1 ≤ q - 1)
        have hlt_q := fibWeight_lt hd (by omega : q - 1 < q)
        rw [Nat.fib_one, Nat.cast_one, one_mul] at hfib
        have hsub_l : ((Nat.lucas d - Nat.fib (d - 1) - 1 : ℕ) : ℤ) =
            (Nat.lucas d : ℤ) - Nat.fib (d - 1) - 1 := by
          have h1 : Nat.fib (d - 1) + 1 ≤ Nat.lucas d := by linarith
          have h2 : Nat.fib (d - 1) ≤ Nat.lucas d := by linarith
          omega
        zify [show 1 ≤ fibWeight d q - fibWeight d (q - 1) by omega, hlt_q.le,
          show 1 ≤ Nat.fib m by omega] at hfib hrec ⊢
        rw [hsub_l]; nlinarith
    · have hk_eq : k = q + 1 := by simp [k, hr_eq]
      have hr3 : 3 ≤ r := by rcases hr_odd with ⟨t, ht⟩; omega
      have hFr2 : 2 ≤ Nat.fib r := (show 2 = Nat.fib 3 from rfl) ▸ Nat.fib_mono hr3
      rw [hk_eq, icc_insert_succ (by omega : 1 ≤ q + 1), Finset.sum_insert (by simp),
        show c (q + 1) = Nat.fib r - 1 by simp [c]]
      rcases Nat.eq_zero_or_pos q with hq0 | hq1
      · rw [hq0] at hfib ⊢
        rw [zero_add, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty, add_zero,
          fibWeight_one (by omega : 1 ≤ d), mul_one]
        simp only [fibWeight_one (by omega : 1 ≤ d), fibWeight_zero] at hfib
        omega
      · rw [icc_insert_top hq1, Finset.sum_insert (top_not_mem_icc 1 hq1),
          show c q = Nat.lucas d - Nat.fib (d - r) - 1 by
            simp only [c, show q ≠ q + 1 by omega, ↓reduceIte],
          Finset.sum_congr rfl fun t ht ↦ by
            simp only [Finset.mem_Icc] at ht
            rw [show c t = Nat.lucas d - 2 by
              simp [c, show t ≠ q + 1 by omega, show t ≠ q by omega]],
          ← Finset.mul_sum, sum_const_lucas_sub_two hd hd_even]
        rcases eq_or_lt_of_le (by omega : 1 ≤ q) with hq_eq1 | hq2
        · have hq1_e : q = 1 := hq_eq1.symm
          rw [hq1_e] at hfib ⊢
          simp only [Nat.sub_self, ↓reduceIte, add_zero, fibWeight_one (by omega : 1 ≤ d),
            fibWeight_two (by omega : 1 ≤ d), mul_one] at hfib ⊢
          zify [show 1 ≤ Nat.fib r by omega, show Nat.fib (d - r) ≤ Nat.lucas d by omega,
            show 1 ≤ Nat.lucas d - Nat.fib (d - r) by omega,
            show 1 ≤ Nat.fib m by omega] at hfib ⊢; nlinarith
        · simp only [show q - 1 ≠ 0 by omega, ↓reduceIte]
          rw [Nat.sub_add_cancel hq1]
          have hrec := fibWeight_add_sub_two (d := d) (k := q + 1) hd hd_even (by omega)
          rw [show q + 1 - 2 = q - 1 by omega, show q + 1 - 1 = q from rfl] at hrec
          have hlt_q := fibWeight_lt hd (by omega : q - 1 < q)
          zify [show 1 ≤ Nat.fib r by omega, show Nat.fib (d - r) ≤ Nat.lucas d by omega,
            show 1 ≤ Nat.lucas d - Nat.fib (d - r) by omega,
            show 1 ≤ fibWeight d q - fibWeight d (q - 1) by omega, hlt_q.le,
            show 1 ≤ Nat.fib m by omega] at hfib hrec ⊢; nlinarith
  have hpref : ∀ j ∈ Finset.Icc 1 k,
      ∑ t ∈ Finset.Icc 1 (j - 1), c t * fibWeight d t < fibWeight d j := by
    by_cases hr_eq : r = 1
    · have hk_eq : k = q := by simp [k, hr_eq]
      have hdm : d ≤ m := by
        by_contra! hlt; change m % d = 1 at hr_eq; rw [Nat.mod_eq_of_lt hlt] at hr_eq; omega
      have hq1 : 1 ≤ q := Nat.div_pos hdm (by omega)
      rw [hk_eq]
      exact prefix_lt_patternA hd hd_even (m := q - 1) (k := q) (by omega)
        (fun t ht ↦ by
          simp only [Finset.mem_Icc] at ht
          simp [c, show t ≠ q + 1 by omega, show t ≠ q by omega])
        (fun h ↦ by omega)
    · have hk_eq : k = q + 1 := by simp [k, hr_eq]
      rw [hk_eq]
      exact prefix_lt_patternA hd hd_even (m := q - 1) (k := q + 1) (by omega)
        (fun t ht ↦ by
          simp only [Finset.mem_Icc] at ht
          simp [c, show t ≠ q + 1 by omega, show t ≠ q by omega])
        (fun hkq ↦ by
          have hq1 : 1 ≤ q := by
            by_contra! hq0
            have hq_z : q = 0 := by omega
            change q + 1 = q - 1 + 2 at hkq; omega
          rw [Nat.sub_add_cancel hq1]
          simp only [c, show q ≠ q + 1 by omega, ↓reduceIte]; omega)
  have htop_ge : 1 ≤ c k := by
    dsimp [k]; split_ifs with hr_eq
    · simp only [c, show q ≠ q + 1 by omega, ↓reduceIte]; omega
    · have hr3 : 3 ≤ r := by rcases hr_odd with ⟨t, ht⟩; omega
      have hFr2 : 2 ≤ Nat.fib r := (show 2 = Nat.fib 3 from rfl) ▸ Nat.fib_mono hr3
      simp only [c, ↓reduceIte]; omega
  have hlow : fibWeight d k ≤ Nat.fib m - 1 := by
    rw [← hsum]
    exact le_trans (Nat.le_mul_of_pos_left _ htop_ge)
      (Finset.single_le_sum (f := fun t ↦ c t * fibWeight d t)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hk_pos, le_rfl⟩))
  have hhi : Nat.fib m - 1 < fibWeight d (k + 1) := by
    rw [← hsum]
    refine sum_lt_fibWeight_succ hd hd_even hk_pos
      (hpref k (Finset.mem_Icc.mpr ⟨hk_pos, le_rfl⟩)) ?_
    dsimp [k]; split_ifs with hr_eq
    · simp only [c, show q ≠ q + 1 by omega, ↓reduceIte]
      have hf_pos := Nat.fib_pos.mpr (by omega : 0 < d - r); omega
    · simp only [c, ↓reduceIte]; omega
  exact ⟨hk_pos, hlow, hhi, hsum,
    greedyFibCoeff_eq_of_lt (by omega : 1 ≤ d) hsum hpref⟩

/-- Greedy Fibonacci rank of `F_m - 1` for odd `m > 2` and even `d ≥ 2`:
`q = m / d` if `m % d = 1`, and `q + 1` otherwise. -/
theorem greedyFibRank_fib_sub_one_odd {m d : ℕ} (hm : 2 < m) (hm_odd : Odd m)
    (hd : 2 ≤ d) (hd_even : Even d) :
    greedyFibRank d (Nat.fib m - 1) = if m % d = 1 then m / d else m / d + 1 := by
  have h := fib_sub_one_odd_decomp hm hm_odd hd hd_even
  have hFm2 : 2 ≤ Nat.fib m := (show 2 = Nat.fib 3 from rfl) ▸ Nat.fib_mono (by omega)
  exact (greedyFibRank_eq_iff hd (by omega)).mpr ⟨h.1, h.2.1, h.2.2.1⟩

/-- Greedy coefficients of `F_m - 1` for odd `m > 2` and even `d ≥ 2` at rank `k`
(`1 ≤ i ≤ k`). -/
theorem greedyFibCoeff_fib_sub_one_odd {m d i : ℕ} (hm : 2 < m) (hm_odd : Odd m)
    (hd : 2 ≤ d) (hd_even : Even d) (hi1 : 1 ≤ i)
    (hik : i ≤ if m % d = 1 then m / d else m / d + 1) :
    greedyFibCoeff d (if m % d = 1 then m / d else m / d + 1) (Nat.fib m - 1) i =
      if i = m / d + 1 then Nat.fib (m % d) - 1
      else if i = m / d then Nat.lucas d - Nat.fib (d - m % d) - 1
      else Nat.lucas d - 2 :=
  (fib_sub_one_odd_decomp hm hm_odd hd hd_even).2.2.2.2 i (Finset.mem_Icc.mpr ⟨hi1, hik⟩)

/-- Greedy rank of `F_m - 1` when `2 < m < d` and `2 ≤ d`. -/
theorem greedyFibRank_fib_sub_one_even_lt {m d : ℕ} (hm : 2 < m) (hmd : m < d)
    (hd : 2 ≤ d) : greedyFibRank d (Nat.fib m - 1) = 1 := by
  have hFm2 : 2 ≤ Nat.fib m := (show 2 = Nat.fib 3 from rfl) ▸ Nat.fib_mono (by omega)
  have hf := fib_lt_lucas_of_lt hd hmd
  exact (greedyFibRank_eq_iff hd (by omega)).mpr
    ⟨le_rfl, by rw [fibWeight_one (by omega)]; omega,
      by rw [show 1 + 1 = 2 from rfl, fibWeight_two (by omega)]; omega⟩

/-- Single greedy coefficient of `F_m - 1` at rank `1` when `2 ≤ d`. -/
theorem greedyFibCoeff_fib_sub_one_even_lt {m d : ℕ} (hd : 2 ≤ d) :
    greedyFibCoeff d 1 (Nat.fib m - 1) 1 = Nat.fib m - 1 := by
  rw [greedyFibCoeff_top le_rfl, fibWeight_one (by omega), Nat.div_one]

private lemma fib_sub_one_even_ge_decomp {m d : ℕ} (hm : 2 < m) (hm_even : Even m)
    (hdm : d ≤ m) (hd : 2 ≤ d) (hd_even : Even d) :
    let q := m / d
    let r := m % d
    let k := if d = 2 then q - 1 else if r = 0 then q else q + 1
    let c : ℕ → ℕ := fun t ↦
      if t = q + 1 then Nat.fib r
      else if t = q then Nat.fib (d - r) - 1
      else if t = q - 1 then Nat.lucas d - 1
      else Nat.lucas d - 2
    1 ≤ k ∧ fibWeight d k ≤ Nat.fib m - 1 ∧ Nat.fib m - 1 < fibWeight d (k + 1) ∧
      (∑ t ∈ Finset.Icc 1 k, c t * fibWeight d t = Nat.fib m - 1) ∧
      (∀ i ∈ Finset.Icc 1 k, greedyFibCoeff d k (Nat.fib m - 1) i = c i) := by
  intro q r k c
  have hm_eq : q * d + r = m := by rw [mul_comm]; exact Nat.div_add_mod m d
  have hq1 : 1 ≤ q := Nat.div_pos hdm (by omega)
  have hrd : r < d := Nat.mod_lt m (by omega)
  have hr_even : Even r := even_mod_of_even hd_even hm_even
  have hL3 := three_le_lucas_of_two_le hd
  have hFm2 : 2 ≤ Nat.fib m := (show 2 = Nat.fib 3 from rfl) ▸ Nat.fib_mono (by omega)
  rcases eq_or_lt_of_le hd with rfl | hd3
  · have hr0 : r = 0 := by obtain ⟨t, ht⟩ := hr_even; omega
    have hm_val : m = 2 * q := by rw [← hm_eq, hr0, add_zero, mul_comm]
    have hq2 : 2 ≤ q := by omega
    have hFm_w : Nat.fib m = fibWeight 2 q := by
      rw [hm_val, mul_comm, fibWeight_def, show Nat.fib 2 = 1 by decide, Nat.div_one]
    have hk_eq : k = q - 1 := by simp [k]
    have hsum : ∑ t ∈ Finset.Icc 1 k, c t * fibWeight 2 t = Nat.fib m - 1 := by
      rw [hk_eq, hFm_w]
      have hq_pred : q = (q - 1) + 1 := by omega
      rcases eq_or_lt_of_le hq2 with hq_e2 | hq3
      · have hq2' : q = 2 := hq_e2.symm
        rw [hq2', show (2 : ℕ) - 1 = 1 from rfl, Finset.Icc_self, Finset.sum_singleton,
          fibWeight_one (by decide : 1 ≤ 2), fibWeight_two (by decide : 1 ≤ 2), mul_one]
        simp [c, hq2']
      · rw [hq_pred]
        have hpref_q1 : ∑ t ∈ Finset.Icc 1 (q - 1), c t * fibWeight 2 t =
            fibWeight 2 ((q - 1) + 1) - 1 := by
          rw [← hq_pred]
          exact prefix_q_sub_one_eq (by decide) ⟨1, rfl⟩ hq1
            (fun t ht ↦ by
              simp only [Finset.mem_Icc] at ht
              simp [c, show t ≠ q + 1 by omega, show t ≠ q by omega, show t ≠ q - 1 by omega])
            (fun _ ↦ by simp [c, show q - 1 ≠ q + 1 by omega, show q - 1 ≠ q by omega])
        exact hpref_q1
    have hcoeff : ∀ i ∈ Finset.Icc 1 k, greedyFibCoeff 2 k (Nat.fib m - 1) i = c i := by
      rw [hk_eq, hFm_w]
      rcases eq_or_lt_of_le hq2 with hq_e2 | hq3
      · have hq2' : q = 2 := hq_e2.symm
        intro i hi; simp only [Finset.mem_Icc] at hi; obtain rfl : i = 1 := by omega
        rw [hq2', show (2 : ℕ) - 1 = 1 from rfl, greedyFibCoeff_top le_rfl,
          fibWeight_one (by decide), Nat.div_one, fibWeight_two (by decide)]
        simp [c, hq2']
      · intro i hi; simp only [Finset.mem_Icc] at hi
        rw [show fibWeight 2 q - 1 = fibWeight 2 ((q - 1) + 1) - 1 by
            rw [Nat.sub_add_cancel hq1],
          greedyFibCoeff_fibWeight_succ_sub_one (by decide) ⟨1, rfl⟩
            (by omega : 1 < q - 1) hi.1 hi.2]
        split_ifs with heq
        · simp [c, heq, show q - 1 ≠ q + 1 by omega, show q - 1 ≠ q by omega]
        · simp [c, show i ≠ q + 1 by omega, show i ≠ q by omega, heq]
    have hrank : greedyFibRank 2 (Nat.fib m - 1) = k := by
      rw [hk_eq, hFm_w]
      rcases eq_or_lt_of_le hq2 with hq_e2 | hq3
      · have hq2' : q = 2 := hq_e2.symm
        rw [hq2', fibWeight_two (by decide), Nat.lucas_two]
        exact (greedyFibRank_eq_iff (by decide) (by decide)).mpr
          ⟨le_rfl, by rw [fibWeight_one (by decide)]; decide,
            by rw [show 1 + 1 = 2 from rfl, fibWeight_two (by decide), Nat.lucas_two]; decide⟩
      · rw [show fibWeight 2 q - 1 = fibWeight 2 ((q - 1) + 1) - 1 by
            rw [Nat.sub_add_cancel hq1]]
        exact greedyFibRank_fibWeight_succ_sub_one (by decide) ⟨1, rfl⟩ (by omega : 1 < q - 1)
    have hiff :=
      (greedyFibRank_eq_iff (by decide : 2 ≤ 2) (by omega : 1 ≤ Nat.fib m - 1)).mp hrank
    exact ⟨hiff.1, hiff.2.1, hiff.2.2, hsum, hcoeff⟩
  · have hd4 : 4 ≤ d := by obtain ⟨s, hs⟩ := hd_even; omega
    have hk_ne2 : d ≠ 2 := by omega
    have hq_sub1 : ∑ t ∈ Finset.Icc 1 (q - 1), c t * fibWeight d t = fibWeight d q - 1 :=
      prefix_q_sub_one_eq hd hd_even hq1
        (fun t ht ↦ by
          simp only [Finset.mem_Icc] at ht
          simp [c, show t ≠ q + 1 by omega, show t ≠ q by omega, show t ≠ q - 1 by omega])
        (fun _ ↦ by simp [c, show q - 1 ≠ q + 1 by omega, show q - 1 ≠ q by omega])
    have hsum : ∑ t ∈ Finset.Icc 1 k, c t * fibWeight d t = Nat.fib m - 1 := by
      by_cases hr0 : r = 0
      · have hk_eq : k = q := by simp [k, hk_ne2, hr0]
        rw [hk_eq, icc_insert_top hq1, Finset.sum_insert (top_not_mem_icc 1 hq1),
          show c q = Nat.fib d - 1 by simp [c, hr0], hq_sub1]
        have hm_val : m = q * d := by omega
        have hmul_w : Nat.fib d * fibWeight d q = Nat.fib m := by
          rw [hm_val]; exact fib_mul_fibWeight d q
        have hFd : 1 ≤ Nat.fib d := Nat.fib_pos.mpr (by omega)
        have hwq := fibWeight_pos (by omega : 1 ≤ d) hq1
        zify [hFd, hwq, show 1 ≤ Nat.fib m by omega] at hmul_w ⊢; nlinarith
      · have hr2 : 2 ≤ r := by rcases hr_even with ⟨t, ht⟩; omega
        have hk_eq : k = q + 1 := by simp [k, hk_ne2, hr0]
        rw [hk_eq, icc_insert_succ (by omega : 1 ≤ q + 1), Finset.sum_insert (by simp),
          show c (q + 1) = Nat.fib r by simp [c],
          icc_insert_top hq1, Finset.sum_insert (top_not_mem_icc 1 hq1),
          show c q = Nat.fib (d - r) - 1 by simp [c], hq_sub1]
        have hfib := fib_add_rem_weight (q := q) (r := r) hd (by omega) hrd
        rw [hm_eq, hr_even.neg_one_pow, one_mul] at hfib
        have hFdr : 1 ≤ Nat.fib (d - r) := Nat.fib_pos.mpr (by omega)
        have hwq := fibWeight_pos (by omega : 1 ≤ d) hq1
        zify [hFdr, hwq, show 1 ≤ Nat.fib m by omega] at hfib ⊢; nlinarith
    have hk_pos : 1 ≤ k := by dsimp [k]; split_ifs <;> omega
    have hpref : ∀ j ∈ Finset.Icc 1 k,
        ∑ t ∈ Finset.Icc 1 (j - 1), c t * fibWeight d t < fibWeight d j :=
      prefix_lt_patternB hd hd_even hq1 (by dsimp [k]; split_ifs <;> omega)
        (fun t ht ↦ by
          simp only [Finset.mem_Icc] at ht
          simp [c, show t ≠ q + 1 by omega, show t ≠ q by omega, show t ≠ q - 1 by omega])
        (fun _ ↦ by simp [c, show q - 1 ≠ q + 1 by omega, show q - 1 ≠ q by omega])
        (fun hkq ↦ by
          have hr_nz : r ≠ 0 := fun hr0 ↦ by simp [k, hk_ne2, hr0] at hkq
          simp only [c, show q ≠ q + 1 by omega, ↓reduceIte]
          have := fib_lt_lucas_of_lt hd (by omega : d - r < d); omega)
    have htop_ge : 1 ≤ c k := by
      dsimp [k]; split_ifs with h1 hr0
      · omega
      · simp only [c, show q ≠ q + 1 by omega, ↓reduceIte, hr0, Nat.sub_zero]
        have : 3 ≤ Nat.fib d := (show 3 = Nat.fib 4 from rfl) ▸ Nat.fib_mono hd4; omega
      · simp only [c, ↓reduceIte]; exact Nat.fib_pos.mpr (by rcases hr_even with ⟨t, ht⟩; omega)
    have hlow : fibWeight d k ≤ Nat.fib m - 1 := by
      rw [← hsum]; exact le_trans (Nat.le_mul_of_pos_left _ htop_ge)
        (Finset.single_le_sum (f := fun t ↦ c t * fibWeight d t)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hk_pos, le_rfl⟩))
    have hhi : Nat.fib m - 1 < fibWeight d (k + 1) := by
      rw [← hsum]
      refine sum_lt_fibWeight_succ hd hd_even hk_pos
        (hpref k (Finset.mem_Icc.mpr ⟨hk_pos, le_rfl⟩)) ?_
      dsimp [k]; split_ifs with h1 hr0
      · omega
      · simp only [c, show q ≠ q + 1 by omega, ↓reduceIte, hr0, Nat.sub_zero]
        have hL := lucas_eq_fib_add (by omega : 1 ≤ d)
        have hf_sub : Nat.fib (d + 1) = Nat.fib (d - 1) + Nat.fib d := by
          conv_lhs => rw [show d + 1 = (d - 1) + 2 by omega]
          rw [Nat.fib_add_two, show d - 1 + 1 = d by omega]
        have : 2 ≤ Nat.fib (d - 1) := (show 2 = Nat.fib 3 from rfl) ▸ Nat.fib_mono (by omega)
        omega
      · simp only [c, ↓reduceIte]; have := fib_lt_lucas_of_lt hd hrd; omega
    exact ⟨hk_pos, hlow, hhi, hsum, greedyFibCoeff_eq_of_lt (by omega : 1 ≤ d) hsum hpref⟩

/-- Greedy Fibonacci rank of `F_m - 1` for even `m > 2`, `d ≤ m`, and even `d ≥ 2`. -/
theorem greedyFibRank_fib_sub_one_even_ge {m d : ℕ} (hm : 2 < m) (hm_even : Even m)
    (hdm : d ≤ m) (hd : 2 ≤ d) (hd_even : Even d) :
    greedyFibRank d (Nat.fib m - 1) =
      if d = 2 then m / d - 1 else if m % d = 0 then m / d else m / d + 1 := by
  have h := fib_sub_one_even_ge_decomp hm hm_even hdm hd hd_even
  have hFm2 : 2 ≤ Nat.fib m := (show 2 = Nat.fib 3 from rfl) ▸ Nat.fib_mono (by omega)
  exact (greedyFibRank_eq_iff hd (by omega)).mpr ⟨h.1, h.2.1, h.2.2.1⟩

/-- Greedy coefficients of `F_m - 1` for even `m > 2`, `d ≤ m`, and even `d ≥ 2`. -/
theorem greedyFibCoeff_fib_sub_one_even_ge {m d i : ℕ} (hm : 2 < m) (hm_even : Even m)
    (hdm : d ≤ m) (hd : 2 ≤ d) (hd_even : Even d) (hi1 : 1 ≤ i)
    (hik : i ≤ if d = 2 then m / d - 1 else if m % d = 0 then m / d else m / d + 1) :
    greedyFibCoeff d (if d = 2 then m / d - 1 else if m % d = 0 then m / d else m / d + 1)
        (Nat.fib m - 1) i =
      if i = m / d + 1 then Nat.fib (m % d)
      else if i = m / d then Nat.fib (d - m % d) - 1
      else if i = m / d - 1 then Nat.lucas d - 1
      else Nat.lucas d - 2 :=
  (fib_sub_one_even_ge_decomp hm hm_even hdm hd hd_even).2.2.2.2 i
    (Finset.mem_Icc.mpr ⟨hi1, hik⟩)

/-- Exact signed `ℤ` formula for `subseqAperyElem a b n d (Nat.fib m - 1)` valid for all
`2 < m`, `1 ≤ n`, `2 ≤ d`, `Even d`:
`s(F_m - 1) = F_d * V_{n + m} - V_{n + d} + δ`, where `δ = V_n` when
`2 * d ≤ m ∨ (d ≤ m ∧ Odd m)`, `δ = -((-1)^m * F_{d - m} * V_n)` when `m < d` (which equals
`V_n` iff `m + 1 = d`), and `δ = 0` when `d ≤ m < 2 * d` and `Even m`. -/
theorem subseqAperyElem_fib_sub_one_int {a b n d m : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (hd_even : Even d) (hm : 2 < m) :
    (subseqAperyElem a b n d (Nat.fib m - 1) : ℤ) =
      (Nat.fib d : ℤ) * genFib a b (n + m) - genFib a b (n + d) +
        if 2 * d ≤ m ∨ (d ≤ m ∧ Odd m) then (genFib a b n : ℤ)
        else if m < d then -((-1 : ℤ) ^ m * Nat.fib (d - m) * genFib a b n)
        else 0 := by
  have hL3 := three_le_lucas_of_two_le hd
  have hFm2 : 2 ≤ Nat.fib m := (show 2 = Nat.fib 3 from rfl) ▸ Nat.fib_mono (by omega)
  let q := m / d
  let r := m % d
  have hm_eq : q * d + r = m := by rw [mul_comm]; exact Nat.div_add_mod m d
  have hrd : r < d := Nat.mod_lt m (by omega)
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · rcases lt_or_ge m d with hmd | hdm
    · simp only [show ¬ (2 * d ≤ m ∨ d ≤ m ∧ Odd m) by omega, ↓reduceIte, hmd,
        hm_even.neg_one_pow, one_mul]
      rw [subseqAperyElem_eq_sum (by omega), greedyFibRank_fib_sub_one_even_lt hm hmd hd,
        Finset.Icc_self, Finset.sum_singleton, greedyFibCoeff_fib_sub_one_even_lt hd,
        one_mul]
      have hrem := fib_mul_genFib_add_rem (a := a) (b := b) (q := 0) (r := m) (d := d) hn
        (by omega) hmd
      rw [hm_even.neg_one_pow] at hrem
      simp only [zero_mul, zero_add, add_zero, one_mul] at hrem
      zify [show 1 ≤ Nat.fib m by omega] at hrem ⊢; linarith
    · have hr_even : Even r := even_mod_of_even hd_even hm_even
      have hq1 : 1 ≤ q := Nat.div_pos hdm (by omega)
      rw [subseqAperyElem_eq_sum (by omega),
        greedyFibRank_fib_sub_one_even_ge hm hm_even hdm hd hd_even]
      rcases eq_or_lt_of_le hd with rfl | hd3
      · have hr0 : r = 0 := by obtain ⟨t, ht⟩ := hr_even; omega
        have hm_val : m = 2 * q := by rw [← hm_eq, hr0, add_zero, mul_comm]
        have hq2 : 2 ≤ q := by omega
        simp only [↓reduceIte]
        have hFm_w : Nat.fib m = fibWeight 2 q := by
          rw [hm_val, mul_comm, fibWeight_def, show Nat.fib 2 = 1 by decide, Nat.div_one]
        rcases eq_or_lt_of_le hq2 with hq_e2 | hq3
        · have hq2' : q = 2 := hq_e2.symm
          have hm4 : m = 4 := by omega
          rw [hm4]
          simp only [Nat.reduceDiv, show (2 : ℕ) - 1 = 1 from rfl, Finset.Icc_self,
            Finset.sum_singleton, one_mul, show Nat.fib 4 = 3 by decide,
            show Nat.fib 2 = 1 by decide]
          rw [greedyFibCoeff_top le_rfl, fibWeight_one (by decide), Nat.div_one]
          have hrec := genFib_add_mul_eq_lucas_mul_sub (a := a) (b := b) hn le_rfl
            (by decide : 2 ≤ 2) ⟨1, rfl⟩
          rw [show (1 + 1) * 2 = 4 from rfl, Nat.sub_self, zero_mul, add_zero,
            Nat.lucas_two] at hrec
          simp only [one_mul] at hrec
          have hcond : 2 * 2 ≤ 4 ∨ 2 ≤ 4 ∧ Odd 4 := Or.inl le_rfl
          simp only [hcond, ↓reduceIte]
          zify at hrec ⊢; linarith
        · have hsub := subseqAperyElem_fibWeight_succ_sub_one_int (a := a) (b := b) hn
            (by decide : 2 ≤ 2) ⟨1, rfl⟩ (by omega : 1 < q - 1)
          rw [show (q - 1) + 1 = q by omega, ← hFm_w, subseqAperyElem_eq_sum (by omega),
            greedyFibRank_fib_sub_one_even_ge hm hm_even hdm (by decide) ⟨1, rfl⟩] at hsub
          simp only [↓reduceIte] at hsub
          have h22 : 2 * 2 ≤ m ∨ 2 ≤ m ∧ Odd m := Or.inl (by omega)
          simp only [h22, ↓reduceIte, show Nat.fib 2 = 1 by decide, Nat.cast_one, one_mul]
          have hmul_m : n + q * 2 = n + m := by rw [hm_val]; ring
          rw [hmul_m] at hsub; exact_mod_cast hsub
      · have hd4 : 4 ≤ d := by obtain ⟨s, hs⟩ := hd_even; omega
        have hk_ne2 : d ≠ 2 := by omega
        let k_ev := if d = 2 then m / d - 1 else if m % d = 0 then m / d else m / d + 1
        have hcongr_tail : ∑ i ∈ Finset.Icc 1 (q - 1),
            (greedyFibCoeff d k_ev (Nat.fib m - 1) i : ℤ) * genFib a b (n + i * d) =
            (if q = 1 then 0
              else (genFib a b (n + q * d) : ℤ) - genFib a b (n + d) + genFib a b n) := by
          rcases eq_or_lt_of_le hq1 with hq_e1 | hq2
          · have hq1' : q = 1 := hq_e1.symm
            rw [hq1', Nat.sub_self, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0),
              Finset.sum_empty]
            rfl
          · simp only [show q ≠ 1 by omega, ↓reduceIte]
            rw [icc_insert_top (by omega : 1 ≤ q - 1),
              Finset.sum_insert (top_not_mem_icc 1 (by omega))]
            have hcq1 := greedyFibCoeff_fib_sub_one_even_ge hm hm_even hdm hd hd_even
              (by omega : 1 ≤ q - 1) (by dsimp only [q, r]; split_ifs <;> omega)
            change greedyFibCoeff d k_ev (Nat.fib m - 1) (q - 1) = _ at hcq1
            rw [show m / d = q from rfl] at hcq1
            simp only [show q - 1 ≠ q + 1 by omega, show q - 1 ≠ q by omega, ↓reduceIte] at hcq1
            rw [hcq1]
            have htail2 : ∑ i ∈ Finset.Icc 1 (q - 2),
                (greedyFibCoeff d k_ev (Nat.fib m - 1) i : ℤ) * genFib a b (n + i * d) =
                ((Nat.lucas d : ℤ) - 2) *
                  ∑ i ∈ Finset.Icc 1 (q - 2), (genFib a b (n + i * d) : ℤ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
              simp only [Finset.mem_Icc] at hi
              have hci := greedyFibCoeff_fib_sub_one_even_ge hm hm_even hdm hd hd_even hi.1
                (by split_ifs <;> omega)
              change greedyFibCoeff d k_ev (Nat.fib m - 1) i = _ at hci
              rw [show m / d = q from rfl] at hci
              simp only [show i ≠ q + 1 by omega, show i ≠ q by omega,
                show i ≠ q - 1 by omega, ↓reduceIte] at hci
              rw [hci]; push_cast [show 2 ≤ Nat.lucas d by omega]; rfl
            have hsum_gen := sum_const_lucas_sub_two_genFib_int (a := a) (b := b)
              (m := q - 2) hn hd hd_even
            have hrec := genFib_add_mul_eq_lucas_mul_sub (a := a) (b := b) hn
              (by omega : 1 ≤ q - 1) hd hd_even
            rw [show q - 1 + 1 = q by omega, show q - 1 - 1 = q - 2 by omega] at hrec
            push_cast [show 1 ≤ Nat.lucas d by omega]
            rw [show q - 1 - 1 = q - 2 by omega, htail2, hsum_gen]
            rcases eq_or_lt_of_le (by omega : 2 ≤ q) with hq_e2 | hq3
            · have hq2' : q = 2 := hq_e2.symm
              rw [hq2'] at hrec ⊢
              simp only [Nat.sub_self, ↓reduceIte, add_zero, show (2 : ℕ) - 1 = 1 from rfl,
                one_mul, zero_mul] at hrec ⊢
              zify at hrec ⊢; linarith
            · simp only [show q - 2 ≠ 0 by omega, ↓reduceIte, show q - 2 + 1 = q - 1 by omega]
              zify at hrec ⊢; linarith
        by_cases hr0 : r = 0
        · have hr0' : m % d = 0 := hr0
          simp only [hk_ne2, ↓reduceIte, hr0']
          rw [icc_insert_top hq1, Finset.sum_insert (top_not_mem_icc 1 hq1)]
          have hcq := greedyFibCoeff_fib_sub_one_even_ge hm hm_even hdm hd hd_even hq1
            (by simp only [hk_ne2, hr0', ↓reduceIte]; exact le_rfl)
          rw [show m / d = q from rfl, show m % d = 0 from hr0] at hcq
          simp only [hk_ne2, ↓reduceIte, show q ≠ q + 1 by omega, Nat.sub_zero] at hcq
          rw [hcq]
          push_cast [Nat.fib_pos.mpr (by omega : 0 < d)]
          have hm_val : m = q * d := by omega
          have hct := hcongr_tail
          simp only [k_ev, hk_ne2, hr0', ↓reduceIte] at hct
          rw [hct]
          rcases eq_or_lt_of_le hq1 with hq_e1 | hq2
          · have hq1' : q = 1 := hq_e1.symm
            have hmd' : m = d := by rw [hm_val, hq1', one_mul]
            simp only [hq1', ↓reduceIte, hmd', one_mul, add_zero,
              show ¬ (2 * d ≤ d ∨ d ≤ d ∧ Odd d) by
                obtain ⟨s, hs⟩ := hd_even; rintro (h | ⟨_, ⟨t, ht⟩⟩) <;> omega,
              show ¬ (d < d) by omega]
            ring
          · have h2d : 2 * d ≤ m := by
              have : 2 * d ≤ q * d := Nat.mul_le_mul_right d hq2; omega
            have hvalid : 2 * d ≤ m ∨ d ≤ m ∧ Odd m := Or.inl h2d
            simp only [show q ≠ 1 by omega, ↓reduceIte, hvalid]; rw [hm_val]; ring
        · have hr2 : 2 ≤ r := by rcases hr_even with ⟨t, ht⟩; omega
          have hr0' : m % d ≠ 0 := hr0
          simp only [hk_ne2, ↓reduceIte, hr0']
          rw [icc_insert_succ (by omega : 1 ≤ q + 1), Finset.sum_insert (by simp),
            icc_insert_top hq1, Finset.sum_insert (top_not_mem_icc 1 hq1)]
          have hcq1 := greedyFibCoeff_fib_sub_one_even_ge hm hm_even hdm hd hd_even
            (by omega : 1 ≤ q + 1) (by simp only [hk_ne2, hr0', ↓reduceIte]; exact le_rfl)
          have hcq := greedyFibCoeff_fib_sub_one_even_ge hm hm_even hdm hd hd_even hq1
            (by simp only [hk_ne2, hr0', ↓reduceIte]; exact Nat.le_succ _)
          rw [show m / d = q from rfl, show m % d = r from rfl] at hcq1 hcq
          simp only [hk_ne2, hr0, ↓reduceIte, show q ≠ q + 1 by omega] at hcq1 hcq
          rw [hcq1, hcq]
          have hrem := fib_mul_genFib_add_rem (a := a) (b := b) (q := q) (r := r) (d := d)
            hn (by omega) hrd
          rw [hr_even.neg_one_pow, one_mul, add_assoc, hm_eq] at hrem
          have hFdr : 1 ≤ Nat.fib (d - r) := Nat.fib_pos.mpr (by omega)
          push_cast [hFdr]
          have hct := hcongr_tail
          simp only [k_ev, hk_ne2, hr0', ↓reduceIte] at hct
          rw [hct]
          rcases eq_or_lt_of_le hq1 with hq_e1 | hq2
          · have hq1' : q = 1 := hq_e1.symm
            have hlt_2d : m < 2 * d := by rw [← hm_eq, hq1', one_mul]; omega
            simp only [hq1', ↓reduceIte,
              show ¬ (2 * d ≤ m ∨ d ≤ m ∧ Odd m) by
                obtain ⟨t, ht⟩ := hm_even; rintro (h | ⟨_, ⟨s, hs⟩⟩) <;> omega,
              show ¬ (m < d) by omega]
            rw [hq1', one_mul] at hrem; rw [show (1 : ℕ) * d = d from one_mul d]; linarith
          · have hge_2d : 2 * d ≤ m := by
              have : 2 * d ≤ q * d := Nat.mul_le_mul_right d hq2; omega
            have hvalid : 2 * d ≤ m ∨ d ≤ m ∧ Odd m := Or.inl hge_2d
            simp only [show q ≠ 1 by omega, ↓reduceIte, hvalid]
            linarith
  · have hr_odd : Odd r := odd_mod_of_even hd_even hm_odd
    have hr1 : 1 ≤ r := by rcases hr_odd with ⟨t, ht⟩; omega
    have hf_lt := fib_lt_lucas_of_lt hd (by omega : d - r < d)
    rw [subseqAperyElem_eq_sum (by omega), greedyFibRank_fib_sub_one_odd hm hm_odd hd hd_even]
    have hrem := fib_mul_genFib_add_rem (a := a) (b := b) (q := q) (r := r) (d := d) hn hr1 hrd
    rw [hr_odd.neg_one_pow, neg_one_mul, add_assoc, hm_eq] at hrem
    by_cases hr_eq : r = 1
    · have hdm : d ≤ m := by
        by_contra! hlt; change m % d = 1 at hr_eq; rw [Nat.mod_eq_of_lt hlt] at hr_eq; omega
      have hq1 : 1 ≤ q := Nat.div_pos hdm (by omega)
      have hvalid : 2 * d ≤ m ∨ d ≤ m ∧ Odd m := Or.inr ⟨hdm, hm_odd⟩
      have hr_eq' : m % d = 1 := hr_eq
      simp only [hr_eq', ↓reduceIte, hvalid]
      rw [icc_insert_top hq1, Finset.sum_insert (top_not_mem_icc 1 hq1)]
      have hcq := greedyFibCoeff_fib_sub_one_odd hm hm_odd hd hd_even hq1
        (by simp only [hr_eq', ↓reduceIte]; exact le_rfl)
      rw [show m / d = q from rfl, show m % d = r from rfl] at hcq
      simp only [hr_eq, ↓reduceIte, show q ≠ q + 1 by omega] at hcq
      rw [hcq]
      have htail : ∑ i ∈ Finset.Icc 1 (q - 1),
          (greedyFibCoeff d (m / d) (Nat.fib m - 1) i : ℤ) * genFib a b (n + i * d) =
          ((Nat.lucas d : ℤ) - 2) *
            ∑ i ∈ Finset.Icc 1 (q - 1), (genFib a b (n + i * d) : ℤ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_Icc] at hi
        have hci := greedyFibCoeff_fib_sub_one_odd hm hm_odd hd hd_even hi.1
          (by simp only [hr_eq', ↓reduceIte]; exact le_trans hi.2 (Nat.sub_le _ _))
        rw [show m / d = q from rfl] at hci
        simp only [hr_eq', ↓reduceIte, show i ≠ q + 1 by omega, show i ≠ q by omega] at hci
        rw [hci]; push_cast [show 2 ≤ Nat.lucas d by omega]; rfl
      have hf_lt1 : Nat.fib (d - 1) + 2 ≤ Nat.lucas d := hr_eq ▸ hf_lt
      have hsub_l : ((Nat.lucas d - Nat.fib (d - 1) - 1 : ℕ) : ℤ) =
          (Nat.lucas d : ℤ) - Nat.fib (d - 1) - 1 := by
        have h1 : Nat.fib (d - 1) + 1 ≤ Nat.lucas d := by linarith
        have h2 : Nat.fib (d - 1) ≤ Nat.lucas d := by linarith
        omega
      push_cast
      rw [hsub_l, htail,
        sum_const_lucas_sub_two_genFib_int (a := a) (b := b) (m := q - 1) hn hd hd_even]
      have hrec := genFib_add_mul_eq_lucas_mul_sub (a := a) (b := b) hn hq1 hd hd_even
      rw [hr_eq, Nat.fib_one, Nat.cast_one, one_mul] at hrem
      rcases eq_or_lt_of_le hq1 with hq_e1 | hq2
      · have hq1' : q = 1 := hq_e1.symm
        rw [hq1'] at hrec hrem ⊢
        simp only [Nat.sub_self, ↓reduceIte, add_zero, one_mul,
          show (0 : ℕ) * d = 0 by ring] at hrec hrem ⊢
        zify at hrec ⊢; linarith
      · simp only [show q - 1 ≠ 0 by omega, ↓reduceIte, Nat.sub_add_cancel hq1]
        zify at hrec ⊢; linarith
    · have hr3 : 3 ≤ r := by rcases hr_odd with ⟨t, ht⟩; omega
      have hFr2 : 2 ≤ Nat.fib r := (show 2 = Nat.fib 3 from rfl) ▸ Nat.fib_mono hr3
      have hr_eq' : m % d ≠ 1 := hr_eq
      simp only [hr_eq', ↓reduceIte]
      rw [icc_insert_succ (Nat.succ_pos q),
        Finset.sum_insert (by simp : q + 1 ∉ Finset.Icc 1 q)]
      have hcq1 := greedyFibCoeff_fib_sub_one_odd hm hm_odd hd hd_even (Nat.succ_pos q)
        (by simp only [hr_eq', ↓reduceIte]; exact le_rfl)
      rw [show m / d = q from rfl, show m % d = r from rfl] at hcq1
      simp only [hr_eq, ↓reduceIte] at hcq1
      rw [hcq1]
      rcases Nat.eq_zero_or_pos q with hq0 | hq1
      · have hmd : m < d := by rw [← hm_eq, hq0, zero_mul, zero_add]; exact hrd
        have hm_eq_r : r = m := by rw [← hm_eq, hq0, zero_mul, zero_add]
        rw [hq0] at hrem ⊢
        simp only [zero_add, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty,
          add_zero, one_mul, hm_eq_r, show ¬ (2 * d ≤ m ∨ d ≤ m ∧ Odd m) by omega,
          hmd, ↓reduceIte, zero_mul] at hrem ⊢
        rw [hm_odd.neg_one_pow, neg_one_mul]; push_cast [show 1 ≤ Nat.fib m by omega]; linarith
      · have hdm : d ≤ m := by
          have : 1 * d ≤ q * d := Nat.mul_le_mul_right d hq1; omega
        have hvalid : 2 * d ≤ m ∨ d ≤ m ∧ Odd m := Or.inr ⟨hdm, hm_odd⟩
        simp only [hvalid, ↓reduceIte]
        rw [icc_insert_top hq1, Finset.sum_insert (top_not_mem_icc 1 hq1)]
        have hcq := greedyFibCoeff_fib_sub_one_odd hm hm_odd hd hd_even hq1
          (by simp only [hr_eq', ↓reduceIte]; exact Nat.le_succ _)
        rw [show m / d = q from rfl, show m % d = r from rfl] at hcq
        simp only [hr_eq, ↓reduceIte, show q ≠ q + 1 by omega] at hcq
        rw [hcq]
        have htail : ∑ i ∈ Finset.Icc 1 (q - 1),
            (greedyFibCoeff d (m / d + 1) (Nat.fib m - 1) i : ℤ) * genFib a b (n + i * d) =
            ((Nat.lucas d : ℤ) - 2) *
              ∑ i ∈ Finset.Icc 1 (q - 1), (genFib a b (n + i * d) : ℤ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [Finset.mem_Icc] at hi
          have hci := greedyFibCoeff_fib_sub_one_odd hm hm_odd hd hd_even hi.1
            (by simp only [hr_eq', ↓reduceIte]; exact le_trans hi.2 (by omega))
          rw [show m / d = q from rfl] at hci
          simp only [hr_eq', ↓reduceIte, show i ≠ q + 1 by omega, show i ≠ q by omega] at hci
          rw [hci]; push_cast [show 2 ≤ Nat.lucas d by omega]; rfl
        have hsub_l : ((Nat.lucas d - Nat.fib (d - r) - 1 : ℕ) : ℤ) =
            (Nat.lucas d : ℤ) - Nat.fib (d - r) - 1 := by
          have h1 : Nat.fib (d - r) + 1 ≤ Nat.lucas d := by linarith
          have h2 : Nat.fib (d - r) ≤ Nat.lucas d := by linarith
          omega
        push_cast [show 1 ≤ Nat.fib r by omega]
        rw [hsub_l, htail,
          sum_const_lucas_sub_two_genFib_int (a := a) (b := b) (m := q - 1) hn hd hd_even]
        have hrec := genFib_add_mul_eq_lucas_mul_sub (a := a) (b := b) hn hq1 hd hd_even
        rcases eq_or_lt_of_le (by omega : 1 ≤ q) with hq_e1 | hq2
        · have hq1' : q = 1 := hq_e1.symm
          rw [hq1'] at hrec hrem ⊢
          simp only [Nat.sub_self, ↓reduceIte, add_zero, one_mul,
            show (0 : ℕ) * d = 0 by ring] at hrec hrem ⊢
          zify at hrec ⊢; linarith
        · simp only [show q - 1 ≠ 0 by omega, ↓reduceIte, Nat.sub_add_cancel hq1]
          zify at hrec ⊢; linarith

/-- Valid-domain evaluation `s(F_m - 1) = F_d * V_{n + m} - V_{n + d} + V_n` whenever
`2 * d ≤ m ∨ (d ≤ m ∧ Odd m) ∨ m + 1 = d` (`1 ≤ n`, `2 ≤ d`, `Even d`, `2 < m`). -/
theorem subseqAperyElem_fib_sub_one_eq {a b n d m : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (hd_even : Even d) (hm : 2 < m) (hvalid : 2 * d ≤ m ∨ (d ≤ m ∧ Odd m) ∨ m + 1 = d) :
    (subseqAperyElem a b n d (Nat.fib m - 1) : ℤ) =
      (Nat.fib d : ℤ) * genFib a b (n + m) - genFib a b (n + d) + genFib a b n := by
  have hz := subseqAperyElem_fib_sub_one_int (a := a) (b := b) hn hd hd_even hm
  rcases hvalid with h2d | hdm | hm1
  · simp only [Or.inl h2d, ↓reduceIte] at hz; exact hz
  · simp only [Or.inr hdm, ↓reduceIte] at hz; exact hz
  · have hodd_m : Odd m := by obtain ⟨s, hs⟩ := hd_even; exact ⟨s - 1, by omega⟩
    have hlt : m < d := by omega
    simp only [show ¬ (2 * d ≤ m ∨ d ≤ m ∧ Odd m) by omega, hlt, ↓reduceIte,
      show d - m = 1 by omega, Nat.fib_one, Nat.cast_one, hodd_m.neg_one_pow] at hz
    linarith

/-- Sharp domain equivalence for `s(F_m - 1) = F_d * V_{n + m} - V_{n + d} + V_n` when
`0 < a`, `0 < b`, `1 ≤ n`, `2 ≤ d`, `Even d`, and `2 < m`. -/
theorem subseqAperyElem_fib_sub_one_eq_iff {a b n d m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hn : 1 ≤ n) (hd : 2 ≤ d) (hd_even : Even d) (hm : 2 < m) :
    ((subseqAperyElem a b n d (Nat.fib m - 1) : ℤ) =
      (Nat.fib d : ℤ) * genFib a b (n + m) - genFib a b (n + d) + genFib a b n) ↔
      (2 * d ≤ m ∨ (d ≤ m ∧ Odd m) ∨ m + 1 = d) := by
  refine ⟨fun heq ↦ ?_, subseqAperyElem_fib_sub_one_eq hn hd hd_even hm⟩
  have hz := subseqAperyElem_fib_sub_one_int (a := a) (b := b) hn hd hd_even hm
  have hpos : (0 : ℤ) < genFib a b n := by exact_mod_cast genFib_pos ha hb hn
  by_cases h1 : 2 * d ≤ m ∨ (d ≤ m ∧ Odd m)
  · exact h1.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
  · simp only [h1, ↓reduceIte] at hz
    by_cases h2 : m < d
    · simp only [h2, ↓reduceIte] at hz
      have hcoeff : -((-1 : ℤ) ^ m * Nat.fib (d - m)) = 1 :=
        mul_right_cancel₀ hpos.ne' (by linarith)
      rcases Nat.even_or_odd m with hm_even | hm_odd
      · rw [hm_even.neg_one_pow, one_mul] at hcoeff
        have hnn : (0 : ℤ) ≤ Nat.fib (d - m) := Nat.cast_nonneg _
        linarith
      · rw [hm_odd.neg_one_pow, neg_one_mul, neg_neg] at hcoeff
        have hfib1 : Nat.fib (d - m) = 1 := by exact_mod_cast hcoeff
        have hle2 : d - m ≤ 2 := by
          by_contra! hgt
          have hge2 : 2 ≤ Nat.fib (d - m) := (show 2 = Nat.fib 3 from rfl) ▸ Nat.fib_mono hgt
          omega
        obtain ⟨s, hs⟩ := hd_even
        obtain ⟨t, ht⟩ := hm_odd
        exact Or.inr (Or.inr (by omega))
    · simp only [h2, ↓reduceIte, add_zero] at hz
      linarith

/-- Standing-assumption counterexample in the regime `d < m < 2 * d` with even `m`
(`a = 1, b = 1, n = 8, d = 6, m = 8`, so `V_8 = 21`, `F_6 = 8`, `F_8 - 1 = 20 < 21`):
`s(F_8 - 1) ≠ F_6 * V_{8 + 8} - V_{8 + 6} + V_8`. -/
theorem greedy_fibonacci_part_iii_counterexample_even_lt_two_d :
    (1 : ℕ).Coprime 1 ∧ (genFib 1 1 8).Coprime (Nat.fib 6) ∧
      2 ≤ 6 ∧ Even 6 ∧ 2 < 8 ∧ 6 < 8 ∧ 8 < 2 * 6 ∧ Even 8 ∧
      1 ≤ Nat.fib 8 - 1 ∧ Nat.fib 8 - 1 < genFib 1 1 8 ∧
      (subseqAperyElem 1 1 8 6 (Nat.fib 8 - 1) : ℤ) ≠
        (Nat.fib 6 : ℤ) * genFib 1 1 (8 + 8) - genFib 1 1 (8 + 6) + genFib 1 1 8 := by
  refine ⟨by decide, by rw [genFib_one_one]; decide, by decide, ⟨3, rfl⟩, by decide, by decide,
    by decide, ⟨4, rfl⟩, by decide, by rw [genFib_one_one]; decide, ?_⟩
  rw [subseqAperyElem_fib_sub_one_int (a := 1) (b := 1) (by decide) (by decide) ⟨3, rfl⟩
    (by decide)]
  simp only [genFib_one_one, show ¬ (2 * 6 ≤ 8 ∨ 6 ≤ 8 ∧ Odd 8) by decide,
    show ¬ (8 < 6) by decide, ↓reduceIte, add_zero]
  decide

/-- Standing-assumption counterexample in the regime `m = d`
(`a = 1, b = 1, n = 5, d = 4, m = 4`, so `V_5 = 5`, `F_4 = 3`, `F_4 - 1 = 2 < 5`):
`s(F_4 - 1) ≠ F_4 * V_{5 + 4} - V_{5 + 4} + V_5`. -/
theorem greedy_fibonacci_part_iii_counterexample_eq_d :
    (1 : ℕ).Coprime 1 ∧ (genFib 1 1 5).Coprime (Nat.fib 4) ∧
      2 ≤ 4 ∧ Even 4 ∧ 2 < 4 ∧
      1 ≤ Nat.fib 4 - 1 ∧ Nat.fib 4 - 1 < genFib 1 1 5 ∧
      (subseqAperyElem 1 1 5 4 (Nat.fib 4 - 1) : ℤ) ≠
        (Nat.fib 4 : ℤ) * genFib 1 1 (5 + 4) - genFib 1 1 (5 + 4) + genFib 1 1 5 := by
  refine ⟨by decide, by rw [genFib_one_one]; decide, by decide, ⟨2, rfl⟩, by decide, by decide,
    by rw [genFib_one_one]; decide, ?_⟩
  rw [subseqAperyElem_fib_sub_one_int (a := 1) (b := 1) (by decide) (by decide) ⟨2, rfl⟩
    (by decide)]
  simp only [genFib_one_one, show ¬ (2 * 4 ≤ 4 ∨ 4 ≤ 4 ∧ Odd 4) by decide,
    show ¬ (4 < 4) by decide, ↓reduceIte, add_zero]
  decide

/-- Standing-assumption counterexample in the regime `m < d` with even `m`
(`a = 1, b = 1, n = 4, d = 6, m = 4`, so `V_4 = 3`, `F_6 = 8`, `F_4 - 1 = 2 < 3`):
`s(F_4 - 1) ≠ F_6 * V_{4 + 4} - V_{4 + 6} + V_4`. -/
theorem greedy_fibonacci_part_iii_counterexample_even_lt_d :
    (1 : ℕ).Coprime 1 ∧ (genFib 1 1 4).Coprime (Nat.fib 6) ∧
      2 ≤ 6 ∧ Even 6 ∧ 2 < 4 ∧ 4 < 6 ∧ Even 4 ∧
      1 ≤ Nat.fib 4 - 1 ∧ Nat.fib 4 - 1 < genFib 1 1 4 ∧
      (subseqAperyElem 1 1 4 6 (Nat.fib 4 - 1) : ℤ) ≠
        (Nat.fib 6 : ℤ) * genFib 1 1 (4 + 4) - genFib 1 1 (4 + 6) + genFib 1 1 4 := by
  refine ⟨by decide, by rw [genFib_one_one]; decide, by decide, ⟨3, rfl⟩, by decide, by decide,
    ⟨2, rfl⟩, by decide, by rw [genFib_one_one]; decide, ?_⟩
  rw [subseqAperyElem_fib_sub_one_int (a := 1) (b := 1) (by decide) (by decide) ⟨3, rfl⟩
    (by decide)]
  simp only [genFib_one_one, show ¬ (2 * 6 ≤ 4 ∨ 6 ≤ 4 ∧ Odd 4) by decide,
    show (4 : ℕ) < 6 by decide, ↓reduceIte]
  decide

/-- Standing-assumption counterexample in the regime `m + 1 < d` with odd `m`
(`a = 1, b = 1, n = 5, d = 8, m = 5`, so `V_5 = 5`, `F_8 = 21`, `F_5 - 1 = 4 < 5`):
`s(F_5 - 1) ≠ F_8 * V_{5 + 5} - V_{5 + 8} + V_5`. -/
theorem greedy_fibonacci_part_iii_counterexample_odd_lt_d_sub_one :
    (1 : ℕ).Coprime 1 ∧ (genFib 1 1 5).Coprime (Nat.fib 8) ∧
      2 ≤ 8 ∧ Even 8 ∧ 2 < 5 ∧ 5 + 1 < 8 ∧ Odd 5 ∧
      1 ≤ Nat.fib 5 - 1 ∧ Nat.fib 5 - 1 < genFib 1 1 5 ∧
      (subseqAperyElem 1 1 5 8 (Nat.fib 5 - 1) : ℤ) ≠
        (Nat.fib 8 : ℤ) * genFib 1 1 (5 + 5) - genFib 1 1 (5 + 8) + genFib 1 1 5 := by
  refine ⟨by decide, by rw [genFib_one_one]; decide, by decide, ⟨4, rfl⟩, by decide, by decide,
    ⟨2, rfl⟩, by decide, by rw [genFib_one_one]; decide, ?_⟩
  rw [subseqAperyElem_fib_sub_one_int (a := 1) (b := 1) (by decide) (by decide) ⟨4, rfl⟩
    (by decide)]
  simp only [genFib_one_one, show ¬ (2 * 8 ≤ 5 ∨ 8 ≤ 5 ∧ Odd 5) by decide,
    show (5 : ℕ) < 8 by decide, ↓reduceIte]
  decide

end GreedyFibonacci

end Papers.arxiv_2507_00495
