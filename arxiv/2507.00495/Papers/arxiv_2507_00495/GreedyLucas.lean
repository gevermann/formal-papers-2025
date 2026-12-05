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
# Greedy Lucas Decompositions for Even-Stepped Subsequences

Formalization of the Lucas greedy decomposition and candidate Apéry-element formulas from
Section 3.2 of Shaikh and Tripathi, *On the Frobenius Problem for Some Generalized Fibonacci
Subsequences -- II* (`arXiv:2507.00495v1`), under standard Lean axioms.

We establish the even-stepped Fibonacci–Lucas remainder identity, determine the greedy Fibonacci
rank and greedy coefficients of `L_m - 1` across all parity and divisibility regimes for `1 < m`
and even `d ≥ 2`, prove the exact signed integer formula for `subseqAperyElem a b n d (L_m - 1)`
together with its sharp valid-domain characterization, and provide concrete counterexamples under
all standing paper assumptions in every excluded boundary regime.

## Main declarations

- `Papers.arxiv_2507_00495.fib_mul_lucas_add_rem`: even-stepped Fibonacci–Lucas cross-remainder
  identity `F_d * L_{q * d + r} = L_r * F_{(q + 1) * d} - (-1)^r * L_{d - r} * F_{q * d}`.
- `Papers.arxiv_2507_00495.greedyFibRank_lucas_sub_one_lt`,
  `Papers.arxiv_2507_00495.greedyFibCoeff_lucas_sub_one_lt`: greedy rank and coefficient of
  `L_m - 1` in the small regime `1 < m < d`.
- `Papers.arxiv_2507_00495.greedyFibRank_lucas_sub_one_odd_ge`,
  `Papers.arxiv_2507_00495.greedyFibCoeff_lucas_sub_one_odd_ge`: greedy rank and coefficients
  of `L_m - 1` for odd `m ≥ d`.
- `Papers.arxiv_2507_00495.greedyFibRank_lucas_sub_one_even`,
  `Papers.arxiv_2507_00495.greedyFibCoeff_lucas_sub_one_even`: greedy rank and coefficients of
  `L_m - 1` for even `m > 1` with `m % d ≠ 0`.
- `Papers.arxiv_2507_00495.greedyFibRank_lucas_sub_one_dvd`,
  `Papers.arxiv_2507_00495.greedyFibCoeff_lucas_sub_one_dvd`: greedy rank and coefficients of
  `L_m - 1` for `m > 1` with `d ∣ m`.
- `Papers.arxiv_2507_00495.subseqAperyElem_lucas_sub_one_int`,
  `Papers.arxiv_2507_00495.subseqAperyElem_lucas_sub_one_eq`,
  `Papers.arxiv_2507_00495.subseqAperyElem_lucas_sub_one_eq_iff`: exact signed formula,
  valid-domain evaluation, and sharp equivalence for `s(L_m - 1)`.
- `Papers.arxiv_2507_00495.greedy_lucas_part_i_counterexample_odd_lt_d`,
  `Papers.arxiv_2507_00495.greedy_lucas_part_iv_counterexample_lt_d`,
  `Papers.arxiv_2507_00495.greedy_lucas_part_iv_counterexample_eq_d`,
  `Papers.arxiv_2507_00495.greedy_lucas_part_iv_counterexample_odd_lt_two_d`: counterexamples
  satisfying all standing assumptions in the excluded boundary regimes.

## Source correspondence

Specification file: `Ryan.tex` (`arXiv:2507.00495v1`), Section 3.2
(`\label{greedy_subsection}`, lines 825–930):
- `\eqref{L_identity}` — `fib_mul_lucas_add_rem`.
- Proposition `\ref{greedy_lucas}`(i) — `greedyFibRank_lucas_sub_one_lt`,
  `greedyFibCoeff_lucas_sub_one_lt`, `greedyFibRank_lucas_sub_one_odd_ge`,
  `greedyFibCoeff_lucas_sub_one_odd_ge`, `greedy_lucas_part_i_counterexample_odd_lt_d`.
- Proposition `\ref{greedy_lucas}`(ii) — `greedyFibRank_lucas_sub_one_even`,
  `greedyFibCoeff_lucas_sub_one_even`.
- Proposition `\ref{greedy_lucas}`(iii) — `greedyFibRank_lucas_sub_one_dvd`,
  `greedyFibCoeff_lucas_sub_one_dvd`.
- Proposition `\ref{greedy_lucas}`(iv) — `subseqAperyElem_lucas_sub_one_int`,
  `subseqAperyElem_lucas_sub_one_eq`, `subseqAperyElem_lucas_sub_one_eq_iff`,
  `greedy_lucas_part_iv_counterexample_lt_d`, `greedy_lucas_part_iv_counterexample_eq_d`,
  `greedy_lucas_part_iv_counterexample_odd_lt_two_d`.

## Formalization Notes

* In `Ryan.tex` (`arXiv:2507.00495v1`, Proposition
  `\ref{greedy_lucas}`(i), lines 829–838), the greedy coefficient formula for odd `m > 1` with
  `m ≡ r (mod d)` (`1 ≤ r ≤ d - 1`) requires `d ≤ m`: when `1 < m < d` (so `(m - r) / d = 0` and
  `r = m`), the greedy rank is `k = 1` and the sole greedy coefficient is `λ_1 = L_m - 1 ≠ L_m`
  (`greedyFibRank_lucas_sub_one_lt`, `greedyFibCoeff_lucas_sub_one_lt`, witnessed under all
  standing assumptions at `a = 1, b = 3, n = 3, d = 4, m = 3` in
  `greedy_lucas_part_i_counterexample_odd_lt_d`). For `d ≤ m`, Proposition
  `\ref{greedy_lucas}`(i) holds for all even `d ≥ 2` (`greedyFibCoeff_lucas_sub_one_odd_ge`).
* In `Ryan.tex` (`arXiv:2507.00495v1`, Proposition
  `\ref{greedy_lucas}`(iv), line 858), the formula
  `s(L_m - 1) = F_d (V_{n+m+1} + V_{n+m-1}) - V_{n+d} + V_n` does not hold for all `m > 1` and
  even `d ≥ 2`: for `0 < a`, `0 < b`, and `1 ≤ n`, it holds if and only if
  `2 * d ≤ m ∨ (d < m ∧ Even m)` (`subseqAperyElem_lucas_sub_one_eq_iff`). In the remaining
  regimes, the final `+ V_n` term is `+ 2 * V_n` when `m = d`, `+ (-1)^m * L_{d - m} * V_n` when
  `1 < m < d`, and `0` when `d < m < 2 * d` with `m` odd (`subseqAperyElem_lucas_sub_one_int`),
  witnessed under all standing paper assumptions by `greedy_lucas_part_iv_counterexample_lt_d`,
  `greedy_lucas_part_iv_counterexample_eq_d`, and
  `greedy_lucas_part_iv_counterexample_odd_lt_two_d`.
-/

public section

namespace Papers.arxiv_2507_00495

section Helpers

private lemma three_le_lucas_of_two_le {d : ℕ} (hd : 2 ≤ d) : 3 ≤ Nat.lucas d := by
  have h := Nat.lucas_strictMonoOn.monotoneOn (by simp : (2 : ℕ) ∈ Set.Ici 1)
    (by simp [Set.mem_Ici]; omega : d ∈ Set.Ici 1) hd
  rwa [Nat.lucas_two] at h

private lemma icc_insert_top {a b : ℕ} (hab : a ≤ b) (hb : 1 ≤ b) :
    Finset.Icc a b = insert b (Finset.Icc a (b - 1)) := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma icc_insert_succ {a k : ℕ} (hak : a ≤ k + 1) :
    Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma top_not_mem_icc (a : ℕ) {b : ℕ} (hb : 1 ≤ b) : b ∉ Finset.Icc a (b - 1) := by
  simp only [Finset.mem_Icc]; omega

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
    · rw [icc_insert_top (by omega : 1 ≤ q - 1) (by omega),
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
        show 1 ≤ fibWeight d (q - 1) - fibWeight d (q - 2) by omega] at hrec ⊢
      nlinarith

private lemma sum_lt_fibWeight_succ {d k : ℕ} {c : ℕ → ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (hk : 1 ≤ k) (hpref : ∑ t ∈ Finset.Icc 1 (k - 1), c t * fibWeight d t < fibWeight d k)
    (hck : c k ≤ Nat.lucas d - 2) :
    ∑ t ∈ Finset.Icc 1 k, c t * fibWeight d t < fibWeight d (k + 1) := by
  rw [icc_insert_top hk hk, Finset.sum_insert (top_not_mem_icc 1 hk)]
  have hL3 := three_le_lucas_of_two_le hd
  have hwk := fibWeight_pos (by omega : 1 ≤ d) hk
  have hmul : c k * fibWeight d k ≤ (Nat.lucas d - 2) * fibWeight d k :=
    Nat.mul_le_mul_right _ hck
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [Nat.sub_self, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty, add_zero,
      show (1 : ℕ) + 1 = 2 from rfl, fibWeight_one (by omega : 1 ≤ d),
      fibWeight_two (by omega : 1 ≤ d), mul_one] at *
    omega
  · have hrec := fibWeight_add_sub_two (d := d) (k := k + 1) hd hd_even (by omega)
    rw [show k + 1 - 2 = k - 1 by omega, show k + 1 - 1 = k from rfl] at hrec
    have hlt_w := fibWeight_lt hd (by omega : k - 1 < k)
    zify [hwk, show 2 ≤ Nat.lucas d by omega] at hrec hlt_w hmul hpref ⊢
    nlinarith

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
    rw [show k + 2 + 1 = k + 3 from rfl, show k + 3 + 1 = k + 4 from rfl, hL, ih0', ih1']
    omega

private lemma lucas_le_lucas_sub_two {d r : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (hr : 1 ≤ r) (hrd : r < d) : Nat.lucas r ≤ Nat.lucas d - 2 := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · obtain rfl : r = 1 := by omega
    rw [Nat.lucas_one, Nat.lucas_two]
  · have hd4 : 4 ≤ d := by obtain ⟨m, hm⟩ := hd_even; omega
    have hmono1 : Nat.lucas r ≤ Nat.lucas (d - 1) := Nat.lucas_strictMonoOn.monotoneOn
      (by simp only [Set.mem_Ici]; omega) (by simp only [Set.mem_Ici]; omega) (by omega)
    have hmono2 : Nat.lucas 2 ≤ Nat.lucas (d - 2) := Nat.lucas_strictMonoOn.monotoneOn
      (by simp only [Set.mem_Ici]; omega) (by simp only [Set.mem_Ici]; omega) (by omega)
    have hadd : Nat.lucas d = Nat.lucas (d - 2) + Nat.lucas (d - 1) := by
      conv_lhs => rw [show d = (d - 2) + 2 by omega]
      rw [Nat.lucas_add_two, show d - 2 + 1 = d - 1 by omega]
    rw [Nat.lucas_two] at hmono2; omega

private lemma fib_mul_genFib_add_rem {a b n q r d : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hrd : r < d) :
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

private lemma fib_mul_genFib_add_rem_le {a b n q s d : ℕ} (hn : 1 ≤ n) (hs : s ≤ d) :
    (Nat.fib d : ℤ) * genFib a b (n + q * d + s) =
      Nat.fib s * genFib a b (n + (q + 1) * d) +
        (-1 : ℤ) ^ s * Nat.fib (d - s) * genFib a b (n + q * d) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp
  · rcases eq_or_lt_of_le hs with rfl | hslt
    · simp [show n + q * s + s = n + (q + 1) * s by ring]
    · exact fib_mul_genFib_add_rem hn hs_pos hslt

private lemma fib_mul_genFib_lucas_add {a b n q r d : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hrd : r < d) :
    (Nat.fib d : ℤ) * (genFib a b (n + q * d + r + 1) + genFib a b (n + q * d + r - 1)) =
      Nat.lucas r * genFib a b (n + (q + 1) * d) -
        (-1 : ℤ) ^ r * Nat.lucas (d - r) * genFib a b (n + q * d) := by
  have hp := fib_mul_genFib_add_rem_le (a := a) (b := b) (q := q) (s := r + 1) (d := d)
    hn (by omega)
  have hm := fib_mul_genFib_add_rem_le (a := a) (b := b) (q := q) (s := r - 1) (d := d)
    hn (by omega)
  rw [show n + q * d + (r + 1) = n + q * d + r + 1 by omega,
    show d - (r + 1) = d - r - 1 by omega] at hp
  rw [show n + q * d + (r - 1) = n + q * d + r - 1 by omega,
    show d - (r - 1) = d - r + 1 by omega] at hm
  have hLr : (Nat.lucas r : ℤ) = Nat.fib (r - 1) + Nat.fib (r + 1) := by
    exact_mod_cast lucas_eq_fib_add hr
  have hLdr : (Nat.lucas (d - r) : ℤ) = Nat.fib (d - r - 1) + Nat.fib (d - r + 1) := by
    exact_mod_cast lucas_eq_fib_add (by omega : 1 ≤ d - r)
  have hp1 : (-1 : ℤ) ^ (r + 1) = -((-1 : ℤ) ^ r) := by rw [pow_succ]; ring
  have hm1 : (-1 : ℤ) ^ (r - 1) = -((-1 : ℤ) ^ r) := by
    conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    ring
  rw [hp1] at hp; rw [hm1] at hm
  linear_combination hp + hm + (genFib a b (n + (q + 1) * d) : ℤ) * (-hLr) +
    (-1 : ℤ) ^ r * (genFib a b (n + q * d) : ℤ) * hLdr

/-- Cross-remainder identity relating Fibonacci and Lucas numbers (`1 ≤ r < d`):
`F_d * L_{q * d + r} = L_r * F_{(q + 1) * d} - (-1)^r * L_{d - r} * F_{q * d}`. -/
theorem fib_mul_lucas_add_rem {d q r : ℕ} (hr : 1 ≤ r) (hrd : r < d) :
    (Nat.fib d : ℤ) * Nat.lucas (q * d + r) =
      Nat.lucas r * Nat.fib ((q + 1) * d) -
        (-1 : ℤ) ^ r * Nat.lucas (d - r) * Nat.fib (q * d) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [mul_comm]
  · have h := fib_mul_genFib_lucas_add (a := 1) (b := 1) (n := q * d) (q := 0) (r := r) (d := d)
      (Nat.mul_pos hq (by omega)) hr hrd
    simp only [zero_mul, add_zero, genFib_one_one] at h
    have hL : (Nat.lucas (q * d + r) : ℤ) =
        Nat.fib (q * d + r + 1) + Nat.fib (q * d + r - 1) := by
      have := lucas_eq_fib_add (by omega : 1 ≤ q * d + r); zify at this ⊢; linarith
    rw [show q * d + (0 + 1) * d = (q + 1) * d by ring, ← hL] at h
    exact h

private lemma lucas_add_rem_weight {d q r : ℕ} (hr : 1 ≤ r) (hrd : r < d) :
    (Nat.lucas (q * d + r) : ℤ) =
      Nat.lucas r * fibWeight d (q + 1) -
        (-1 : ℤ) ^ r * Nat.lucas (d - r) * fibWeight d q := by
  apply mul_left_cancel₀ (a := (Nat.fib d : ℤ))
    (by exact_mod_cast (Nat.fib_pos.mpr (by omega : 0 < d)).ne')
  have h := fib_mul_lucas_add_rem (q := q) hr hrd
  have h1 : (Nat.fib d : ℤ) * fibWeight d (q + 1) = Nat.fib ((q + 1) * d) := by
    exact_mod_cast fib_mul_fibWeight d (q + 1)
  have h2 : (Nat.fib d : ℤ) * fibWeight d q = Nat.fib (q * d) := by
    exact_mod_cast fib_mul_fibWeight d q
  linear_combination h - (Nat.lucas r : ℤ) * h1 + (-1 : ℤ) ^ r * Nat.lucas (d - r) * h2

private lemma fib_mul_genFib_lucas_mul_d {a b n q d : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hd : 2 ≤ d) (hd_even : Even d) :
    (Nat.fib d : ℤ) * (genFib a b (n + q * d + 1) + genFib a b (n + q * d - 1)) =
      Nat.lucas d * genFib a b (n + q * d) - 2 * genFib a b (n + (q - 1) * d) := by
  have hp := fib_mul_genFib_add_rem (a := a) (b := b) (q := q) (r := 1) (d := d) hn le_rfl hd
  have hm := fib_mul_genFib_add_rem (a := a) (b := b) (q := q - 1) (r := d - 1) (d := d) hn
    (by omega) (by omega)
  have heq : n + (q - 1) * d + (d - 1) = n + q * d - 1 := by
    have : (q - 1) * d + d = q * d := by
      rw [show (q - 1) * d + d = ((q - 1) + 1) * d by ring, Nat.sub_add_cancel hq]
    omega
  have heq2 : (q - 1 + 1) * d = q * d := by rw [Nat.sub_add_cancel hq]
  have hodd : Odd (d - 1) := by obtain ⟨m, hm⟩ := hd_even; exact ⟨m - 1, by omega⟩
  rw [heq, heq2, hodd.neg_one_pow, show d - (d - 1) = 1 by omega] at hm
  simp only [Nat.fib_one, Nat.cast_one, one_mul, neg_one_mul, pow_one] at hm hp
  have hrec := genFib_add_mul_eq_lucas_mul_sub (a := a) (b := b) hn hq hd hd_even
  zify at hrec; linear_combination hp + hm + hrec

private lemma lucas_mul_d_weight {d q : ℕ} (hq : 1 ≤ q) (hd : 2 ≤ d) (hd_even : Even d) :
    (Nat.lucas (q * d) : ℤ) = Nat.lucas d * fibWeight d q - 2 * fibWeight d (q - 1) := by
  apply mul_left_cancel₀ (a := (Nat.fib d : ℤ))
    (by exact_mod_cast (Nat.fib_pos.mpr (by omega : 0 < d)).ne')
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp [fibWeight_one (by omega : 1 ≤ d)]
  · have h := fib_mul_genFib_lucas_mul_d (a := 1) (b := 1) (n := d) (q := q - 1) (d := d)
      (by omega) (by omega) hd hd_even
    have heq1 : d + (q - 1) * d = q * d := by
      rw [show d + (q - 1) * d = (1 + (q - 1)) * d by ring, Nat.add_sub_of_le hq]
    have heq2 : d + (q - 1 - 1) * d = (q - 1) * d := by
      rw [show d + (q - 1 - 1) * d = (1 + (q - 1 - 1)) * d by ring,
        show 1 + (q - 1 - 1) = q - 1 by omega]
    rw [heq1, heq2] at h; simp only [genFib_one_one] at h
    have hL : (Nat.lucas (q * d) : ℤ) = Nat.fib (q * d + 1) + Nat.fib (q * d - 1) := by
      have := lucas_eq_fib_add (Nat.mul_pos hq (by omega : 0 < d)); zify at this ⊢; linarith
    have h1 : (Nat.fib d : ℤ) * fibWeight d q = Nat.fib (q * d) := by
      exact_mod_cast fib_mul_fibWeight d q
    have h2 : (Nat.fib d : ℤ) * fibWeight d (q - 1) = Nat.fib ((q - 1) * d) := by
      exact_mod_cast fib_mul_fibWeight d (q - 1)
    rw [← hL] at h; linear_combination h - (Nat.lucas d : ℤ) * h1 + 2 * h2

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
    rw [show m + 2 - 1 = m + 1 from rfl, icc_insert_top (by omega : 1 ≤ m + 1) (by omega),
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
    rw [Nat.add_sub_cancel, icc_insert_top hq hq, Finset.sum_insert (top_not_mem_icc 1 hq),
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

private lemma sum_genFib_tail_sub_one_int {a b n d q : ℕ} {c : ℕ → ℕ} (hn : 1 ≤ n)
    (hd : 2 ≤ d) (hd_even : Even d) (hq : 2 ≤ q)
    (hc_q1 : c (q - 1) = Nat.lucas d - 1)
    (hc_const : ∀ i ∈ Finset.Icc 1 (q - 2), c i = Nat.lucas d - 2) :
    ∑ i ∈ Finset.Icc 1 (q - 1), (c i : ℤ) * genFib a b (n + i * d) =
      (genFib a b (n + q * d) : ℤ) - genFib a b (n + d) + genFib a b n := by
  have hL3 := three_le_lucas_of_two_le hd
  rw [icc_insert_top (by omega : 1 ≤ q - 1) (by omega),
    Finset.sum_insert (top_not_mem_icc 1 (by omega)), show q - 1 - 1 = q - 2 by omega, hc_q1]
  have htail : ∑ i ∈ Finset.Icc 1 (q - 2), (c i : ℤ) * genFib a b (n + i * d) =
      ((Nat.lucas d : ℤ) - 2) * ∑ i ∈ Finset.Icc 1 (q - 2), (genFib a b (n + i * d) : ℤ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hc_const i hi]; push_cast [show 2 ≤ Nat.lucas d by omega]; rfl
  rw [htail, sum_const_lucas_sub_two_genFib_int (a := a) (b := b) (m := q - 2) hn hd hd_even]
  have hrec := genFib_add_mul_eq_lucas_mul_sub (a := a) (b := b) hn
    (by omega : 1 ≤ q - 1) hd hd_even
  rw [show q - 1 + 1 = q by omega, show q - 1 - 1 = q - 2 by omega] at hrec
  push_cast [show 1 ≤ Nat.lucas d by omega]
  rcases eq_or_lt_of_le hq with rfl | hq3
  · simp only [Nat.sub_self, ↓reduceIte, add_zero, show (2 : ℕ) - 1 = 1 from rfl,
      one_mul, zero_mul] at hrec ⊢
    zify at hrec ⊢; linarith
  · simp only [show q - 2 ≠ 0 by omega, ↓reduceIte, show q - 2 + 1 = q - 1 by omega]
    zify at hrec ⊢; linarith

private lemma sum_genFib_tail_sub_three_int {a b n d q : ℕ} {c : ℕ → ℕ} (hn : 1 ≤ n)
    (hd : 2 ≤ d) (hd_even : Even d) (hq : 2 ≤ q)
    (hc_q1 : c (q - 1) = Nat.lucas d - 3)
    (hc_const : ∀ i ∈ Finset.Icc 1 (q - 2), c i = Nat.lucas d - 2) :
    ∑ i ∈ Finset.Icc 1 (q - 1), (c i : ℤ) * genFib a b (n + i * d) =
      (genFib a b (n + q * d) : ℤ) - 2 * genFib a b (n + (q - 1) * d) -
        genFib a b (n + d) + genFib a b n := by
  have hL3 := three_le_lucas_of_two_le hd
  rw [icc_insert_top (by omega : 1 ≤ q - 1) (by omega),
    Finset.sum_insert (top_not_mem_icc 1 (by omega)), show q - 1 - 1 = q - 2 by omega, hc_q1]
  have htail : ∑ i ∈ Finset.Icc 1 (q - 2), (c i : ℤ) * genFib a b (n + i * d) =
      ((Nat.lucas d : ℤ) - 2) * ∑ i ∈ Finset.Icc 1 (q - 2), (genFib a b (n + i * d) : ℤ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hc_const i hi]; push_cast [show 2 ≤ Nat.lucas d by omega]; rfl
  rw [htail, sum_const_lucas_sub_two_genFib_int (a := a) (b := b) (m := q - 2) hn hd hd_even]
  have hrec := genFib_add_mul_eq_lucas_mul_sub (a := a) (b := b) hn
    (by omega : 1 ≤ q - 1) hd hd_even
  rw [show q - 1 + 1 = q by omega, show q - 1 - 1 = q - 2 by omega] at hrec
  push_cast [hL3]
  rcases eq_or_lt_of_le hq with rfl | hq3
  · simp only [Nat.sub_self, ↓reduceIte, add_zero, show (2 : ℕ) - 1 = 1 from rfl,
      one_mul, zero_mul] at hrec ⊢
    zify at hrec ⊢; linarith
  · simp only [show q - 2 ≠ 0 by omega, ↓reduceIte, show q - 2 + 1 = q - 1 by omega]
    zify at hrec ⊢; linarith

end Helpers

section GreedyLucas

/-- Greedy Fibonacci rank of `L_m - 1` in the small regime `1 < m < d` for even `d ≥ 2`. -/
theorem greedyFibRank_lucas_sub_one_lt {m d : ℕ} (hm : 1 < m) (hmd : m < d)
    (hd : 2 ≤ d) (hd_even : Even d) :
    greedyFibRank d (Nat.lucas m - 1) = 1 := by
  have hLm3 : 3 ≤ Nat.lucas m := three_le_lucas_of_two_le (Nat.succ_le_of_lt hm)
  have hle := lucas_le_lucas_sub_two hd hd_even (by omega) hmd
  have hLd3 := three_le_lucas_of_two_le hd
  exact (greedyFibRank_eq_iff hd (by omega)).mpr
    ⟨le_rfl, by rw [fibWeight_one (by omega)]; omega,
      by rw [show 1 + 1 = 2 from rfl, fibWeight_two (by omega)]; omega⟩

/-- Single greedy coefficient of `L_m - 1` at rank `1` when `2 ≤ d`. -/
theorem greedyFibCoeff_lucas_sub_one_lt {m d : ℕ} (hd : 2 ≤ d) :
    greedyFibCoeff d 1 (Nat.lucas m - 1) 1 = Nat.lucas m - 1 := by
  rw [greedyFibCoeff_top le_rfl, fibWeight_one (by omega), Nat.div_one]

/-- Counterexample under all standing paper assumptions (`a = 1, b = 3, n = 3, d = 4, m = 3`)
showing that for odd `1 < m < d`, the greedy rank of `L_m - 1` is `1` and the top greedy
coefficient is `L_m - 1 ≠ L_m`. -/
theorem greedy_lucas_part_i_counterexample_odd_lt_d :
    Nat.Coprime 1 3 ∧ (genFib 1 3 3).Coprime (Nat.fib 4) ∧ 1 < 3 ∧ 3 < 4 ∧ Odd 3 ∧ Even 4 ∧
      Nat.lucas 3 - 1 < genFib 1 3 3 ∧ greedyFibRank 4 (Nat.lucas 3 - 1) = 1 ∧
      greedyFibCoeff 4 1 (Nat.lucas 3 - 1) 1 ≠ Nat.lucas 3 := by
  have hL3 : Nat.lucas 3 = 4 := by
    rw [← genFib_one_three (by decide : 1 ≤ 3)]
    decide
  refine ⟨by decide, by decide, by decide, by decide, ⟨1, rfl⟩, ⟨2, rfl⟩, ?_,
    greedyFibRank_lucas_sub_one_lt (by decide) (by decide) (by decide) ⟨2, rfl⟩, ?_⟩
  · rw [hL3]; decide
  · rw [greedyFibCoeff_lucas_sub_one_lt (by decide), hL3]; decide

private lemma lucas_sub_one_odd_ge_decomp {m d : ℕ} (hdm : d ≤ m) (hm_odd : Odd m)
    (hd : 2 ≤ d) (hd_even : Even d) :
    let q := m / d
    let r := m % d
    let c : ℕ → ℕ := fun t ↦
      if t = q + 1 then Nat.lucas r
      else if t = q then Nat.lucas (d - r) - 1
      else if t = q - 1 then Nat.lucas d - 1
      else Nat.lucas d - 2
    1 ≤ q + 1 ∧ fibWeight d (q + 1) ≤ Nat.lucas m - 1 ∧
      Nat.lucas m - 1 < fibWeight d (q + 2) ∧
      (∑ t ∈ Finset.Icc 1 (q + 1), c t * fibWeight d t = Nat.lucas m - 1) ∧
      (∀ i ∈ Finset.Icc 1 (q + 1), greedyFibCoeff d (q + 1) (Nat.lucas m - 1) i = c i) := by
  intro q r c
  have hm_eq : q * d + r = m := by rw [mul_comm]; exact Nat.div_add_mod m d
  have hq1 : 1 ≤ q := Nat.div_pos hdm (by omega)
  have hrd : r < d := Nat.mod_lt m (by omega)
  have hr_odd : Odd r := odd_mod_of_even hd_even hm_odd
  have hr1 : 1 ≤ r := by obtain ⟨t, ht⟩ := hr_odd; omega
  have hLm3 : 3 ≤ Nat.lucas m := three_le_lucas_of_two_le (le_trans hd hdm)
  have hq_sub1 : ∑ t ∈ Finset.Icc 1 (q - 1), c t * fibWeight d t = fibWeight d q - 1 :=
    prefix_q_sub_one_eq hd hd_even hq1
      (fun t ht ↦ by
        simp only [Finset.mem_Icc] at ht
        simp [c, show t ≠ q + 1 by omega, show t ≠ q by omega, show t ≠ q - 1 by omega])
      (fun _ ↦ by simp [c, show q - 1 ≠ q + 1 by omega, show q - 1 ≠ q by omega])
  have hsum : ∑ t ∈ Finset.Icc 1 (q + 1), c t * fibWeight d t = Nat.lucas m - 1 := by
    rw [icc_insert_succ (by omega : 1 ≤ q + 1), Finset.sum_insert (by simp),
      show c (q + 1) = Nat.lucas r by simp [c],
      icc_insert_top hq1 hq1, Finset.sum_insert (top_not_mem_icc 1 hq1),
      show c q = Nat.lucas (d - r) - 1 by simp [c], hq_sub1]
    have hL := lucas_add_rem_weight (q := q) hr1 hrd
    rw [hm_eq, hr_odd.neg_one_pow, neg_one_mul] at hL
    have hLdr : 1 ≤ Nat.lucas (d - r) := Nat.one_le_lucas (d - r)
    have hwq := fibWeight_pos (by omega : 1 ≤ d) hq1
    zify [hLdr, hwq, show 1 ≤ Nat.lucas m by omega] at hL ⊢
    nlinarith
  have hpref : ∀ j ∈ Finset.Icc 1 (q + 1),
      ∑ t ∈ Finset.Icc 1 (j - 1), c t * fibWeight d t < fibWeight d j :=
    prefix_lt_patternB hd hd_even hq1 le_rfl
      (fun t ht ↦ by
        simp only [Finset.mem_Icc] at ht
        simp [c, show t ≠ q + 1 by omega, show t ≠ q by omega, show t ≠ q - 1 by omega])
      (fun _ ↦ by simp [c, show q - 1 ≠ q + 1 by omega, show q - 1 ≠ q by omega])
      (fun _ ↦ by
        simp only [c, show q ≠ q + 1 by omega, ↓reduceIte]
        have := lucas_le_lucas_sub_two hd hd_even (by omega : 1 ≤ d - r) (by omega : d - r < d)
        omega)
  have hlow : fibWeight d (q + 1) ≤ Nat.lucas m - 1 := by
    rw [← hsum]
    have htop : 1 ≤ c (q + 1) := by simp only [c, ↓reduceIte]; exact Nat.one_le_lucas r
    exact le_trans (Nat.le_mul_of_pos_left _ htop)
      (Finset.single_le_sum (f := fun t ↦ c t * fibWeight d t)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
  have hhi : Nat.lucas m - 1 < fibWeight d (q + 2) := by
    rw [← hsum]
    refine sum_lt_fibWeight_succ hd hd_even (k := q + 1) (by omega)
      (hpref (q + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) ?_
    simp only [c, ↓reduceIte]
    exact lucas_le_lucas_sub_two hd hd_even hr1 hrd
  exact ⟨by omega, hlow, hhi, hsum, greedyFibCoeff_eq_of_lt (by omega : 1 ≤ d) hsum hpref⟩

/-- Greedy Fibonacci rank of `L_m - 1` for odd `m ≥ d` and even `d ≥ 2`. -/
theorem greedyFibRank_lucas_sub_one_odd_ge {m d : ℕ} (hdm : d ≤ m) (hm_odd : Odd m)
    (hd : 2 ≤ d) (hd_even : Even d) :
    greedyFibRank d (Nat.lucas m - 1) = m / d + 1 := by
  have h := lucas_sub_one_odd_ge_decomp hdm hm_odd hd hd_even
  have hLm3 : 3 ≤ Nat.lucas m := three_le_lucas_of_two_le (le_trans hd hdm)
  exact (greedyFibRank_eq_iff hd (by omega)).mpr ⟨h.1, h.2.1, h.2.2.1⟩

/-- Greedy coefficients of `L_m - 1` for odd `m ≥ d` and even `d ≥ 2` (`1 ≤ i ≤ m / d + 1`). -/
theorem greedyFibCoeff_lucas_sub_one_odd_ge {m d i : ℕ} (hdm : d ≤ m) (hm_odd : Odd m)
    (hd : 2 ≤ d) (hd_even : Even d) (hi1 : 1 ≤ i) (hik : i ≤ m / d + 1) :
    greedyFibCoeff d (m / d + 1) (Nat.lucas m - 1) i =
      if i = m / d + 1 then Nat.lucas (m % d)
      else if i = m / d then Nat.lucas (d - m % d) - 1
      else if i = m / d - 1 then Nat.lucas d - 1
      else Nat.lucas d - 2 :=
  (lucas_sub_one_odd_ge_decomp hdm hm_odd hd hd_even).2.2.2.2 i (Finset.mem_Icc.mpr ⟨hi1, hik⟩)

private lemma lucas_sub_one_even_decomp {m d : ℕ} (hm : 1 < m) (hm_even : Even m)
    (hr_ne : m % d ≠ 0) (hd : 2 ≤ d) (hd_even : Even d) :
    let q := m / d
    let r := m % d
    let c : ℕ → ℕ := fun t ↦
      if t = q + 1 then Nat.lucas r - 1
      else if t = q then Nat.lucas d - Nat.lucas (d - r) - 1
      else Nat.lucas d - 2
    1 ≤ q + 1 ∧ fibWeight d (q + 1) ≤ Nat.lucas m - 1 ∧
      Nat.lucas m - 1 < fibWeight d (q + 2) ∧
      (∑ t ∈ Finset.Icc 1 (q + 1), c t * fibWeight d t = Nat.lucas m - 1) ∧
      (∀ i ∈ Finset.Icc 1 (q + 1), greedyFibCoeff d (q + 1) (Nat.lucas m - 1) i = c i) := by
  intro q r c
  have hm_eq : q * d + r = m := by rw [mul_comm]; exact Nat.div_add_mod m d
  have hrd : r < d := Nat.mod_lt m (by omega)
  have hr_even : Even r := even_mod_of_even hd_even hm_even
  have hr2 : 2 ≤ r := by obtain ⟨t, ht⟩ := hr_even; change m % d = t + t at ht; omega
  have hLr3 : 3 ≤ Nat.lucas r := three_le_lucas_of_two_le hr2
  have hLm3 : 3 ≤ Nat.lucas m := three_le_lucas_of_two_le (Nat.succ_le_of_lt hm)
  have hLdr_le := lucas_le_lucas_sub_two hd hd_even (by omega : 1 ≤ d - r) (by omega : d - r < d)
  have hLd3 := three_le_lucas_of_two_le hd
  have hsum : ∑ t ∈ Finset.Icc 1 (q + 1), c t * fibWeight d t = Nat.lucas m - 1 := by
    have hL := lucas_add_rem_weight (q := q) (by omega : 1 ≤ r) hrd
    rw [hm_eq, hr_even.neg_one_pow, one_mul] at hL
    rw [icc_insert_succ (Nat.succ_pos q), Finset.sum_insert (by simp),
      show c (q + 1) = Nat.lucas r - 1 by simp [c]]
    rcases Nat.eq_zero_or_pos q with hq0 | hq1
    · rw [hq0] at hL ⊢
      simp only [zero_add, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty,
        add_zero, fibWeight_one (by omega : 1 ≤ d), fibWeight_zero, mul_one] at hL ⊢
      omega
    · rw [icc_insert_top hq1 hq1, Finset.sum_insert (top_not_mem_icc 1 hq1),
        show c q = Nat.lucas d - Nat.lucas (d - r) - 1 by
          simp only [c, show q ≠ q + 1 by omega, ↓reduceIte],
        Finset.sum_congr rfl fun t ht ↦ by
          simp only [Finset.mem_Icc] at ht
          rw [show c t = Nat.lucas d - 2 by
            simp [c, show t ≠ q + 1 by omega, show t ≠ q by omega]],
        ← Finset.mul_sum, sum_const_lucas_sub_two hd hd_even]
      have hsub_c : ((Nat.lucas d - Nat.lucas (d - r) - 1 : ℕ) : ℤ) =
          (Nat.lucas d : ℤ) - Nat.lucas (d - r) - 1 := by omega
      rcases eq_or_lt_of_le (by omega : 1 ≤ q) with hq_e1 | hq2
      · have hq1' : q = 1 := hq_e1.symm
        rw [hq1'] at hL ⊢
        simp only [Nat.sub_self, ↓reduceIte, add_zero, fibWeight_one (by omega : 1 ≤ d),
          fibWeight_two (by omega : 1 ≤ d), mul_one] at hL ⊢
        zify [show 1 ≤ Nat.lucas r by omega, show 1 ≤ Nat.lucas m by omega] at hL ⊢
        rw [hsub_c]; nlinarith
      · simp only [show q - 1 ≠ 0 by omega, ↓reduceIte]
        rw [Nat.sub_add_cancel hq1]
        have hrec := fibWeight_add_sub_two (d := d) (k := q + 1) hd hd_even (by omega)
        rw [show q + 1 - 2 = q - 1 by omega, show q + 1 - 1 = q from rfl] at hrec
        have hlt_q := fibWeight_lt hd (by omega : q - 1 < q)
        zify [show 1 ≤ Nat.lucas r by omega, show 1 ≤ Nat.lucas m by omega,
          show 1 ≤ fibWeight d q - fibWeight d (q - 1) by omega, hlt_q.le] at hL hrec ⊢
        rw [hsub_c]; nlinarith
  have hpref : ∀ j ∈ Finset.Icc 1 (q + 1),
      ∑ t ∈ Finset.Icc 1 (j - 1), c t * fibWeight d t < fibWeight d j := by
    rcases Nat.eq_zero_or_pos q with hq0 | hq1
    · intro j hj; rw [hq0, zero_add, Finset.mem_Icc] at hj
      obtain rfl : j = 1 := by omega
      simp [fibWeight_pos (by omega : 1 ≤ d) le_rfl]
    · exact prefix_lt_patternA hd hd_even (m := q - 1) (k := q + 1) (by omega)
        (fun t ht ↦ by
          simp only [Finset.mem_Icc] at ht
          simp [c, show t ≠ q + 1 by omega, show t ≠ q by omega])
        (fun _ ↦ by
          rw [Nat.sub_add_cancel hq1]
          simp only [c, show q ≠ q + 1 by omega, ↓reduceIte]; omega)
  have hlow : fibWeight d (q + 1) ≤ Nat.lucas m - 1 := by
    rw [← hsum]
    have htop : 1 ≤ c (q + 1) := by simp only [c, ↓reduceIte]; omega
    exact le_trans (Nat.le_mul_of_pos_left _ htop)
      (Finset.single_le_sum (f := fun t ↦ c t * fibWeight d t)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨Nat.succ_pos q, le_rfl⟩))
  have hhi : Nat.lucas m - 1 < fibWeight d (q + 2) := by
    rw [← hsum]
    refine sum_lt_fibWeight_succ hd hd_even (k := q + 1) (Nat.succ_pos q)
      (hpref (q + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos q, le_rfl⟩)) ?_
    simp only [c, ↓reduceIte]
    have := lucas_le_lucas_sub_two hd hd_even (by omega : 1 ≤ r) hrd
    omega
  exact ⟨Nat.succ_pos q, hlow, hhi, hsum,
    greedyFibCoeff_eq_of_lt (by omega : 1 ≤ d) hsum hpref⟩

/-- Greedy Fibonacci rank of `L_m - 1` for even `m > 1` with `m % d ≠ 0` and even `d ≥ 2`. -/
theorem greedyFibRank_lucas_sub_one_even {m d : ℕ} (hm : 1 < m) (hm_even : Even m)
    (hr : m % d ≠ 0) (hd : 2 ≤ d) (hd_even : Even d) :
    greedyFibRank d (Nat.lucas m - 1) = m / d + 1 := by
  have h := lucas_sub_one_even_decomp hm hm_even hr hd hd_even
  have hLm3 : 3 ≤ Nat.lucas m := three_le_lucas_of_two_le (Nat.succ_le_of_lt hm)
  exact (greedyFibRank_eq_iff hd (by omega)).mpr ⟨h.1, h.2.1, h.2.2.1⟩

/-- Greedy coefficients of `L_m - 1` for even `m > 1` with `m % d ≠ 0` and even `d ≥ 2`
(`1 ≤ i ≤ m / d + 1`). -/
theorem greedyFibCoeff_lucas_sub_one_even {m d i : ℕ} (hm : 1 < m) (hm_even : Even m)
    (hr : m % d ≠ 0) (hd : 2 ≤ d) (hd_even : Even d) (hi1 : 1 ≤ i) (hik : i ≤ m / d + 1) :
    greedyFibCoeff d (m / d + 1) (Nat.lucas m - 1) i =
      if i = m / d + 1 then Nat.lucas (m % d) - 1
      else if i = m / d then Nat.lucas d - Nat.lucas (d - m % d) - 1
      else Nat.lucas d - 2 :=
  (lucas_sub_one_even_decomp hm hm_even hr hd hd_even).2.2.2.2 i (Finset.mem_Icc.mpr ⟨hi1, hik⟩)

private lemma lucas_sub_one_dvd_decomp {m d : ℕ} (hm : 1 < m) (hdvd : d ∣ m)
    (hd : 2 ≤ d) (hd_even : Even d) :
    let q := m / d
    let c : ℕ → ℕ := fun t ↦
      if t = q then Nat.lucas d - 1
      else if t = q - 1 then Nat.lucas d - 3
      else Nat.lucas d - 2
    1 ≤ q ∧ fibWeight d q ≤ Nat.lucas m - 1 ∧
      Nat.lucas m - 1 < fibWeight d (q + 1) ∧
      (∑ t ∈ Finset.Icc 1 q, c t * fibWeight d t = Nat.lucas m - 1) ∧
      (∀ i ∈ Finset.Icc 1 q, greedyFibCoeff d q (Nat.lucas m - 1) i = c i) := by
  intro q c
  have hdm : d ≤ m := Nat.le_of_dvd (by omega) hdvd
  have hq1 : 1 ≤ q := Nat.div_pos hdm (by omega)
  have hm_eq : q * d = m := Nat.div_mul_cancel hdvd
  have hLd3 := three_le_lucas_of_two_le hd
  have hLm3 : 3 ≤ Nat.lucas m := three_le_lucas_of_two_le (Nat.succ_le_of_lt hm)
  have hLw := lucas_mul_d_weight hq1 hd hd_even
  rw [hm_eq] at hLw
  have hsum : ∑ t ∈ Finset.Icc 1 q, c t * fibWeight d t = Nat.lucas m - 1 := by
    rw [icc_insert_top hq1 hq1, Finset.sum_insert (top_not_mem_icc 1 hq1),
      show c q = Nat.lucas d - 1 by simp [c]]
    rcases eq_or_lt_of_le hq1 with hq_e1 | hq2
    · have hq1' : q = 1 := hq_e1.symm
      rw [hq1'] at hLw ⊢
      simp only [Nat.sub_self, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty,
        add_zero, fibWeight_one (by omega : 1 ≤ d), fibWeight_zero, mul_one] at hLw ⊢
      omega
    · rw [icc_insert_top (by omega : 1 ≤ q - 1) (by omega),
        Finset.sum_insert (top_not_mem_icc 1 (by omega)), show q - 1 - 1 = q - 2 by omega,
        show c (q - 1) = Nat.lucas d - 3 by simp [c, show q - 1 ≠ q by omega],
        Finset.sum_congr rfl fun t ht ↦ by
          simp only [Finset.mem_Icc] at ht
          rw [show c t = Nat.lucas d - 2 by
            simp [c, show t ≠ q by omega, show t ≠ q - 1 by omega]],
        ← Finset.mul_sum, sum_const_lucas_sub_two hd hd_even]
      rcases eq_or_lt_of_le (by omega : 2 ≤ q) with hq_e2 | hq3
      · have hq2' : q = 2 := hq_e2.symm
        rw [hq2'] at hLw ⊢
        simp only [Nat.sub_self, ↓reduceIte, add_zero, show (2 : ℕ) - 1 = 1 from rfl,
          fibWeight_one (by omega : 1 ≤ d), fibWeight_two (by omega : 1 ≤ d), mul_one] at hLw ⊢
        zify [show 1 ≤ Nat.lucas d by omega, hLd3, show 1 ≤ Nat.lucas m by omega] at hLw ⊢
        nlinarith
      · simp only [show q - 2 ≠ 0 by omega, ↓reduceIte, show q - 2 + 1 = q - 1 by omega]
        have hrec := fibWeight_add_sub_two (d := d) (k := q) hd hd_even (by omega)
        have hlt_w := fibWeight_lt hd (by omega : q - 2 < q - 1)
        zify [show 1 ≤ Nat.lucas d by omega, hLd3, show 1 ≤ Nat.lucas m by omega,
          show 1 ≤ fibWeight d (q - 1) - fibWeight d (q - 2) by omega, hlt_w.le] at hLw hrec ⊢
        nlinarith
  have hpref : ∀ j ∈ Finset.Icc 1 q,
      ∑ t ∈ Finset.Icc 1 (j - 1), c t * fibWeight d t < fibWeight d j := by
    rcases eq_or_lt_of_le hq1 with hq_e1 | hq2
    · intro j hj; rw [← hq_e1, Finset.mem_Icc] at hj
      obtain rfl : j = 1 := by omega
      simp [fibWeight_pos (by omega : 1 ≤ d) le_rfl]
    · exact prefix_lt_patternA hd hd_even (m := q - 2) (k := q) (by omega)
        (fun t ht ↦ by
          simp only [Finset.mem_Icc] at ht
          simp [c, show t ≠ q by omega, show t ≠ q - 1 by omega])
        (fun _ ↦ by
          rw [show q - 2 + 1 = q - 1 by omega]
          simp only [c, show q - 1 ≠ q by omega, ↓reduceIte]; omega)
  have hlow : fibWeight d q ≤ Nat.lucas m - 1 := by
    rw [← hsum]
    have htop : 1 ≤ c q := by simp only [c, ↓reduceIte]; omega
    exact le_trans (Nat.le_mul_of_pos_left _ htop)
      (Finset.single_le_sum (f := fun t ↦ c t * fibWeight d t)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hq1, le_rfl⟩))
  have hhi : Nat.lucas m - 1 < fibWeight d (q + 1) := by
    rcases eq_or_lt_of_le hq1 with hq_e1 | hq2
    · have hq1' : q = 1 := hq_e1.symm
      rw [hq1'] at hLw ⊢
      simp only [Nat.sub_self, show (1 : ℕ) + 1 = 2 from rfl,
        fibWeight_one (by omega : 1 ≤ d), fibWeight_two (by omega : 1 ≤ d),
        fibWeight_zero] at hLw ⊢
      omega
    · have hrec := fibWeight_add_sub_two (d := d) (k := q + 1) hd hd_even (by omega)
      rw [show q + 1 - 2 = q - 1 by omega, show q + 1 - 1 = q from rfl] at hrec
      have hw_pos := fibWeight_pos (by omega : 1 ≤ d) (by omega : 1 ≤ q - 1)
      zify [show 1 ≤ Nat.lucas m by omega] at hLw hrec ⊢
      linarith
  exact ⟨hq1, hlow, hhi, hsum, greedyFibCoeff_eq_of_lt (by omega : 1 ≤ d) hsum hpref⟩

/-- Greedy Fibonacci rank of `L_m - 1` when `1 < m`, `d ∣ m`, and `d ≥ 2` is even. -/
theorem greedyFibRank_lucas_sub_one_dvd {m d : ℕ} (hm : 1 < m) (hdvd : d ∣ m)
    (hd : 2 ≤ d) (hd_even : Even d) :
    greedyFibRank d (Nat.lucas m - 1) = m / d := by
  have h := lucas_sub_one_dvd_decomp hm hdvd hd hd_even
  have hLm3 : 3 ≤ Nat.lucas m := three_le_lucas_of_two_le (Nat.succ_le_of_lt hm)
  exact (greedyFibRank_eq_iff hd (by omega)).mpr ⟨h.1, h.2.1, h.2.2.1⟩

/-- Greedy coefficients of `L_m - 1` when `1 < m`, `d ∣ m`, and `d ≥ 2` is even
(`1 ≤ i ≤ m / d`). -/
theorem greedyFibCoeff_lucas_sub_one_dvd {m d i : ℕ} (hm : 1 < m) (hdvd : d ∣ m)
    (hd : 2 ≤ d) (hd_even : Even d) (hi1 : 1 ≤ i) (hik : i ≤ m / d) :
    greedyFibCoeff d (m / d) (Nat.lucas m - 1) i =
      if i = m / d then Nat.lucas d - 1
      else if i = m / d - 1 then Nat.lucas d - 3
      else Nat.lucas d - 2 :=
  (lucas_sub_one_dvd_decomp hm hdvd hd hd_even).2.2.2.2 i (Finset.mem_Icc.mpr ⟨hi1, hik⟩)

/-- Exact signed `ℤ` formula for `subseqAperyElem a b n d (Nat.lucas m - 1)` valid for all
`1 < m`, `1 ≤ n`, and even `d ≥ 2`. -/
theorem subseqAperyElem_lucas_sub_one_int {a b n d m : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (hd_even : Even d) (hm : 1 < m) :
    (subseqAperyElem a b n d (Nat.lucas m - 1) : ℤ) =
      (Nat.fib d : ℤ) * (genFib a b (n + m + 1) + genFib a b (n + m - 1)) -
        genFib a b (n + d) +
        if 2 * d ≤ m ∨ (d < m ∧ Even m) then (genFib a b n : ℤ)
        else if m = d then 2 * (genFib a b n : ℤ)
        else if m < d then (-1 : ℤ) ^ m * Nat.lucas (d - m) * genFib a b n
        else 0 := by
  have hLd3 := three_le_lucas_of_two_le hd
  have hLm3 : 3 ≤ Nat.lucas m := three_le_lucas_of_two_le (Nat.succ_le_of_lt hm)
  rcases lt_or_ge m d with hmd | hdm
  · simp only [show ¬ (2 * d ≤ m ∨ (d < m ∧ Even m)) by omega, show m ≠ d by omega, hmd,
      ↓reduceIte]
    rw [subseqAperyElem_eq_sum (by omega), greedyFibRank_lucas_sub_one_lt hm hmd hd hd_even,
      Finset.Icc_self, Finset.sum_singleton, greedyFibCoeff_lucas_sub_one_lt hd, one_mul]
    have hrem := fib_mul_genFib_lucas_add (a := a) (b := b) (q := 0) (r := m) (d := d)
      hn (by omega) hmd
    simp only [zero_mul, zero_add, add_zero, one_mul] at hrem
    push_cast [show 1 ≤ Nat.lucas m by omega]
    linarith
  · let q := m / d
    let r := m % d
    have hm_eq : q * d + r = m := by rw [mul_comm]; exact Nat.div_add_mod m d
    have hq1 : 1 ≤ q := Nat.div_pos hdm (by omega)
    have hrd : r < d := Nat.mod_lt m (by omega)
    by_cases hr0 : r = 0
    · have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero hr0
      have hm_val : m = q * d := by omega
      rw [subseqAperyElem_eq_sum (by omega), greedyFibRank_lucas_sub_one_dvd hm hdvd hd hd_even]
      have hmul_d := fib_mul_genFib_lucas_mul_d (a := a) (b := b) (q := q) hn hq1 hd hd_even
      rw [show n + q * d = n + m by rw [hm_val]] at hmul_d
      rw [show m / d = q from rfl, icc_insert_top hq1 hq1,
        Finset.sum_insert (top_not_mem_icc 1 hq1)]
      have hcq := greedyFibCoeff_lucas_sub_one_dvd hm hdvd hd hd_even hq1 le_rfl
      rw [show m / d = q from rfl] at hcq
      simp only [↓reduceIte] at hcq
      push_cast
      rw [hcq]
      push_cast [show 1 ≤ Nat.lucas d by omega]
      rcases eq_or_lt_of_le hq1 with hq_e1 | hq2
      · have hq1' : q = 1 := hq_e1.symm
        have hmd_eq : m = d := by rw [hm_val, hq1', one_mul]
        rw [hq1'] at hmul_d ⊢
        simp only [Nat.sub_self, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty,
          add_zero, one_mul, zero_mul, hmd_eq,
          show ¬ (2 * d ≤ d ∨ (d < d ∧ Even d)) by omega, ↓reduceIte] at hmul_d ⊢
        linarith
      · have h2d : 2 * d ≤ m := by
          have : 2 * d ≤ q * d := Nat.mul_le_mul_right d hq2; omega
        simp only [Or.inl h2d, ↓reduceIte]
        have htail := sum_genFib_tail_sub_three_int (a := a) (b := b)
          (c := greedyFibCoeff d q (Nat.lucas m - 1)) hn hd hd_even hq2
          (by
            have h := greedyFibCoeff_lucas_sub_one_dvd hm hdvd hd hd_even
              (by omega : 1 ≤ q - 1) (by omega)
            rw [show m / d = q from rfl] at h
            simpa [show q - 1 ≠ q by omega] using h)
          (fun i hi ↦ by
            simp only [Finset.mem_Icc] at hi
            have h := greedyFibCoeff_lucas_sub_one_dvd hm hdvd hd hd_even hi.1 (by omega)
            rw [show m / d = q from rfl] at h
            simpa [show i ≠ q by omega, show i ≠ q - 1 by omega] using h)
        rw [htail, show n + q * d = n + m by rw [hm_val]]
        linarith
    · rcases Nat.even_or_odd m with hm_even | hm_odd
      · have hr_even : Even r := even_mod_of_even hd_even hm_even
        have hr2 : 2 ≤ r := by obtain ⟨t, ht⟩ := hr_even; change m % d = t + t at ht; omega
        have hLr3 : 3 ≤ Nat.lucas r := three_le_lucas_of_two_le hr2
        have hLdr_le := lucas_le_lucas_sub_two hd hd_even
          (by omega : 1 ≤ d - r) (by omega : d - r < d)
        have hdm_lt : d < m := by
          have : 1 * d ≤ q * d := Nat.mul_le_mul_right d hq1; omega
        have hvalid : 2 * d ≤ m ∨ (d < m ∧ Even m) := Or.inr ⟨hdm_lt, hm_even⟩
        simp only [hvalid, ↓reduceIte]
        rw [subseqAperyElem_eq_sum (by omega),
          greedyFibRank_lucas_sub_one_even hm hm_even hr0 hd hd_even,
          show m / d = q from rfl, icc_insert_succ (by omega : 1 ≤ q + 1),
          Finset.sum_insert (by simp), icc_insert_top hq1 hq1,
          Finset.sum_insert (top_not_mem_icc 1 hq1)]
        have hcq1 := greedyFibCoeff_lucas_sub_one_even hm hm_even hr0 hd hd_even
          (by omega : 1 ≤ q + 1) le_rfl
        have hcq := greedyFibCoeff_lucas_sub_one_even hm hm_even hr0 hd hd_even
          hq1 (Nat.le_succ _)
        rw [show m / d = q from rfl, show m % d = r from rfl] at hcq1 hcq
        simp only [↓reduceIte, show q ≠ q + 1 by omega] at hcq1 hcq
        have htail : ∑ i ∈ Finset.Icc 1 (q - 1),
            (greedyFibCoeff d (q + 1) (Nat.lucas m - 1) i : ℤ) * genFib a b (n + i * d) =
            ((Nat.lucas d : ℤ) - 2) *
              ∑ i ∈ Finset.Icc 1 (q - 1), (genFib a b (n + i * d) : ℤ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [Finset.mem_Icc] at hi
          have h := greedyFibCoeff_lucas_sub_one_even hm hm_even hr0 hd hd_even hi.1 (by omega)
          rw [show m / d = q from rfl] at h
          simp only [show i ≠ q + 1 by omega, show i ≠ q by omega, ↓reduceIte] at h
          rw [h]; push_cast [show 2 ≤ Nat.lucas d by omega]; rfl
        have hrem := fib_mul_genFib_lucas_add (a := a) (b := b) (q := q) (r := r) (d := d)
          hn (by omega) hrd
        rw [hr_even.neg_one_pow, one_mul,
          show n + q * d + r = n + m by rw [add_assoc, hm_eq]] at hrem
        have hrec := genFib_add_mul_eq_lucas_mul_sub (a := a) (b := b) hn hq1 hd hd_even
        have hsub_c : ((Nat.lucas d - Nat.lucas (d - r) - 1 : ℕ) : ℤ) =
            (Nat.lucas d : ℤ) - Nat.lucas (d - r) - 1 := by omega
        push_cast
        rw [hcq1, hcq]
        push_cast [show 1 ≤ Nat.lucas r by omega]
        rw [hsub_c, htail,
          sum_const_lucas_sub_two_genFib_int (a := a) (b := b) (m := q - 1) hn hd hd_even]
        rcases eq_or_lt_of_le hq1 with hq_e1 | hq2
        · have hq1' : q = 1 := hq_e1.symm
          rw [hq1'] at hrec hrem ⊢
          simp only [Nat.sub_self, ↓reduceIte, add_zero, one_mul, zero_mul] at hrec hrem ⊢
          zify at hrec ⊢; linarith
        · simp only [show q - 1 ≠ 0 by omega, ↓reduceIte, Nat.sub_add_cancel hq1]
          zify at hrec ⊢; linarith
      · have hr_odd : Odd r := odd_mod_of_even hd_even hm_odd
        have hr1 : 1 ≤ r := by obtain ⟨t, ht⟩ := hr_odd; omega
        rw [subseqAperyElem_eq_sum (by omega),
          greedyFibRank_lucas_sub_one_odd_ge hdm hm_odd hd hd_even,
          show m / d = q from rfl, icc_insert_succ (by omega : 1 ≤ q + 1),
          Finset.sum_insert (by simp), icc_insert_top hq1 hq1,
          Finset.sum_insert (top_not_mem_icc 1 hq1)]
        have hcq1 := greedyFibCoeff_lucas_sub_one_odd_ge hdm hm_odd hd hd_even
          (by omega : 1 ≤ q + 1) le_rfl
        have hcq := greedyFibCoeff_lucas_sub_one_odd_ge hdm hm_odd hd hd_even
          hq1 (Nat.le_succ _)
        rw [show m / d = q from rfl, show m % d = r from rfl] at hcq1 hcq
        simp only [↓reduceIte, show q ≠ q + 1 by omega] at hcq1 hcq
        have hrem := fib_mul_genFib_lucas_add (a := a) (b := b) (q := q) (r := r) (d := d)
          hn hr1 hrd
        rw [hr_odd.neg_one_pow, neg_one_mul,
          show n + q * d + r = n + m by rw [add_assoc, hm_eq]] at hrem
        push_cast
        rw [hcq1, hcq]
        push_cast [Nat.one_le_lucas (d - r)]
        rcases eq_or_lt_of_le hq1 with hq_e1 | hq2
        · have hq1' : q = 1 := hq_e1.symm
          have hlt_2d : m < 2 * d := by rw [← hm_eq, hq1', one_mul]; omega
          have hne_d : m ≠ d := by rw [← hm_eq, hq1', one_mul]; omega
          rw [hq1'] at hrem ⊢
          simp only [Nat.sub_self, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty,
            add_zero, one_mul,
            show ¬ (2 * d ≤ m ∨ (d < m ∧ Even m)) by
              obtain ⟨t, ht⟩ := hm_odd
              rintro (h | ⟨_, ⟨s, hs⟩⟩) <;> omega,
            hne_d, show ¬ (m < d) by omega, ↓reduceIte] at hrem ⊢
          linarith
        · have h2d : 2 * d ≤ m := by
            have : 2 * d ≤ q * d := Nat.mul_le_mul_right d hq2; omega
          simp only [Or.inl h2d, ↓reduceIte]
          have htail := sum_genFib_tail_sub_one_int (a := a) (b := b)
            (c := greedyFibCoeff d (q + 1) (Nat.lucas m - 1)) hn hd hd_even hq2
            (by
              have h := greedyFibCoeff_lucas_sub_one_odd_ge hdm hm_odd hd hd_even
                (by omega : 1 ≤ q - 1) (by omega)
              rw [show m / d = q from rfl] at h
              simpa [show q - 1 ≠ q + 1 by omega, show q - 1 ≠ q by omega] using h)
            (fun i hi ↦ by
              simp only [Finset.mem_Icc] at hi
              have h := greedyFibCoeff_lucas_sub_one_odd_ge hdm hm_odd hd hd_even hi.1 (by omega)
              rw [show m / d = q from rfl] at h
              simpa [show i ≠ q + 1 by omega, show i ≠ q by omega,
                show i ≠ q - 1 by omega] using h)
          rw [htail]
          linarith

/-- Valid-domain evaluation of `subseqAperyElem a b n d (Nat.lucas m - 1)` when
`2 * d ≤ m ∨ (d < m ∧ Even m)` (`1 ≤ n`, even `d ≥ 2`, `1 < m`):
`s(L_m - 1) = F_d * (V_{n + m + 1} + V_{n + m - 1}) - V_{n + d} + V_n`. -/
theorem subseqAperyElem_lucas_sub_one_eq {a b n d m : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (hd_even : Even d) (hm : 1 < m) (hvalid : 2 * d ≤ m ∨ (d < m ∧ Even m)) :
    (subseqAperyElem a b n d (Nat.lucas m - 1) : ℤ) =
      (Nat.fib d : ℤ) * (genFib a b (n + m + 1) + genFib a b (n + m - 1)) -
        genFib a b (n + d) + genFib a b n := by
  have hz := subseqAperyElem_lucas_sub_one_int (a := a) (b := b) hn hd hd_even hm
  simpa only [hvalid, ↓reduceIte] using hz

/-- Sharp necessary and sufficient condition for
`s(L_m - 1) = F_d * (V_{n + m + 1} + V_{n + m - 1}) - V_{n + d} + V_n` when `0 < a`, `0 < b`,
`1 ≤ n`, `2 ≤ d`, `Even d`, and `1 < m`. -/
theorem subseqAperyElem_lucas_sub_one_eq_iff {a b n d m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hn : 1 ≤ n) (hd : 2 ≤ d) (hd_even : Even d) (hm : 1 < m) :
    ((subseqAperyElem a b n d (Nat.lucas m - 1) : ℤ) =
      (Nat.fib d : ℤ) * (genFib a b (n + m + 1) + genFib a b (n + m - 1)) -
        genFib a b (n + d) + genFib a b n) ↔
      (2 * d ≤ m ∨ (d < m ∧ Even m)) := by
  refine ⟨fun heq ↦ ?_, subseqAperyElem_lucas_sub_one_eq hn hd hd_even hm⟩
  by_contra hnot
  have hz := subseqAperyElem_lucas_sub_one_int (a := a) (b := b) hn hd hd_even hm
  have hv_pos : (0 : ℤ) < genFib a b n := by exact_mod_cast genFib_pos ha hb hn
  rw [heq] at hz
  simp only [hnot, ↓reduceIte] at hz
  split_ifs at hz with hmd_eq hmd_lt
  · linarith
  · rcases Nat.even_or_odd m with hm_even | hm_odd
    · have h2 : 2 ≤ d - m := by
        obtain ⟨s, hs⟩ := hd_even; obtain ⟨t, ht⟩ := hm_even; omega
      have hL3 : (3 : ℤ) ≤ Nat.lucas (d - m) := by exact_mod_cast three_le_lucas_of_two_le h2
      rw [hm_even.neg_one_pow, one_mul] at hz
      nlinarith
    · have hL1 : (1 : ℤ) ≤ Nat.lucas (d - m) := by exact_mod_cast Nat.one_le_lucas (d - m)
      rw [hm_odd.neg_one_pow, neg_one_mul] at hz
      nlinarith
  · linarith

/-- Counterexample under all standing paper assumptions (`a = 1, b = 3, n = 5, d = 6, m = 5`)
showing that `s(L_m - 1) = F_d * (V_{n+m+1} + V_{n+m-1}) - V_{n+d} + V_n` fails when `1 < m < d`.
-/
theorem greedy_lucas_part_iv_counterexample_lt_d :
    Nat.Coprime 1 3 ∧ (genFib 1 3 5).Coprime (Nat.fib 6) ∧ 2 ≤ 6 ∧ Even 6 ∧ 1 < 5 ∧ 5 < 6 ∧
      1 ≤ Nat.lucas 5 - 1 ∧ Nat.lucas 5 - 1 < genFib 1 3 5 ∧
      (subseqAperyElem 1 3 5 6 (Nat.lucas 5 - 1) : ℤ) ≠
        (Nat.fib 6 : ℤ) * (genFib 1 3 (5 + 5 + 1) + genFib 1 3 (5 + 5 - 1)) -
          genFib 1 3 (5 + 6) + genFib 1 3 5 := by
  have hL5 : Nat.lucas 5 = 11 := by
    rw [← genFib_one_three (by decide : 1 ≤ 5)]
    decide
  refine ⟨by decide, by decide, by decide, ⟨3, rfl⟩, by decide, by decide,
    by rw [hL5]; decide, by rw [hL5]; decide, fun h ↦ ?_⟩
  have hiff := (subseqAperyElem_lucas_sub_one_eq_iff (a := 1) (b := 3) (n := 5) (d := 6) (m := 5)
    (by decide) (by decide) (by decide) (by decide) ⟨3, rfl⟩ (by decide)).mp h
  rcases hiff with h2d | ⟨hlt, _⟩ <;> omega

/-- Counterexample under all standing paper assumptions (`a = 1, b = 3, n = 4, d = 4, m = 4`)
showing that `s(L_m - 1) = F_d * (V_{n+m+1} + V_{n+m-1}) - V_{n+d} + V_n` fails when `m = d`. -/
theorem greedy_lucas_part_iv_counterexample_eq_d :
    Nat.Coprime 1 3 ∧ (genFib 1 3 4).Coprime (Nat.fib 4) ∧ 2 ≤ 4 ∧ Even 4 ∧ 1 < 4 ∧
      1 ≤ Nat.lucas 4 - 1 ∧ Nat.lucas 4 - 1 < genFib 1 3 4 ∧
      (subseqAperyElem 1 3 4 4 (Nat.lucas 4 - 1) : ℤ) ≠
        (Nat.fib 4 : ℤ) * (genFib 1 3 (4 + 4 + 1) + genFib 1 3 (4 + 4 - 1)) -
          genFib 1 3 (4 + 4) + genFib 1 3 4 := by
  have hL4 : Nat.lucas 4 = 7 := by
    rw [← genFib_one_three (by decide : 1 ≤ 4)]
    decide
  refine ⟨by decide, by decide, by decide, ⟨2, rfl⟩, by decide,
    by rw [hL4]; decide, by rw [hL4]; decide, fun h ↦ ?_⟩
  have hiff := (subseqAperyElem_lucas_sub_one_eq_iff (a := 1) (b := 3) (n := 4) (d := 4) (m := 4)
    (by decide) (by decide) (by decide) (by decide) ⟨2, rfl⟩ (by decide)).mp h
  rcases hiff with h2d | ⟨hlt, _⟩ <;> omega

/-- Counterexample under all standing paper assumptions (`a = 1, b = 3, n = 5, d = 4, m = 5`)
showing that `s(L_m - 1) = F_d * (V_{n+m+1} + V_{n+m-1}) - V_{n+d} + V_n` fails when
`d < m < 2 * d` and `m` is odd. -/
theorem greedy_lucas_part_iv_counterexample_odd_lt_two_d :
    Nat.Coprime 1 3 ∧ (genFib 1 3 5).Coprime (Nat.fib 4) ∧ 2 ≤ 4 ∧ Even 4 ∧ 1 < 5 ∧
      4 < 5 ∧ 5 < 2 * 4 ∧ Odd 5 ∧ 1 ≤ Nat.lucas 5 - 1 ∧ Nat.lucas 5 - 1 < genFib 1 3 5 ∧
      (subseqAperyElem 1 3 5 4 (Nat.lucas 5 - 1) : ℤ) ≠
        (Nat.fib 4 : ℤ) * (genFib 1 3 (5 + 5 + 1) + genFib 1 3 (5 + 5 - 1)) -
          genFib 1 3 (5 + 4) + genFib 1 3 5 := by
  have hL5 : Nat.lucas 5 = 11 := by
    rw [← genFib_one_three (by decide : 1 ≤ 5)]
    decide
  refine ⟨by decide, by decide, by decide, ⟨2, rfl⟩, by decide, by decide, by decide, ⟨2, rfl⟩,
    by rw [hL5]; decide, by rw [hL5]; decide, fun h ↦ ?_⟩
  have hiff := (subseqAperyElem_lucas_sub_one_eq_iff (a := 1) (b := 3) (n := 5) (d := 4) (m := 5)
    (by decide) (by decide) (by decide) (by decide) ⟨2, rfl⟩ (by decide)).mp h
  rcases hiff with h2d | ⟨_, ⟨t, ht⟩⟩ <;> omega

end GreedyLucas

end Papers.arxiv_2507_00495
