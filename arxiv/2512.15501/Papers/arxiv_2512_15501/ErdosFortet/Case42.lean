module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christoph Aistleitner, Zakhar Kabluchko, Joscha Prochno, "Arithmetic sensitivity of cumulant growth
in lacunary sums: transcendental versus algebraic ratio limits", arXiv:2512.15501 (v1),
https://arxiv.org/abs/2512.15501v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2512_15501/README.md. -/

public import Papers.arxiv_2512_15501.ErdosFortet.Basic
public import Papers.arxiv_2512_15501.ErdosFortet.Case51

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Erdős–Fortet Sequence: Unbalanced Six-Term Split `(4, 2)`

This module proves the exact formula $130 n - 396$ ($n \ge 5$) for the number of pairs of tuples
$(k_1, k_2, k_3, k_4) \in \{1, \dots, n\}^4$ and $(k_5, k_6) \in \{1, \dots, n\}^2$ satisfying
$a_{k_1} + a_{k_2} + a_{k_3} + a_{k_4} = a_{k_5} + a_{k_6}$ for the Erdős–Fortet sequence
$a_k = 2^k + 1$.

## Main declarations

- `Papers.arxiv_2512_15501.splitZeroSumCount_erdosFortet_four_two`: exact `(4, 2)`-split
  zero-sum count $130 n - 396$ for all $n \ge 5$.

## Source correspondence

Formalizes the `(4, 2)` Diophantine case (`six_equ_4`, `six_four_two`) in Section 4 of
`Cumulants.tex` (`arXiv:2512.15501v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_15501

open scoped BigOperators

private lemma multiset_pow2_four_two_eq_max {s t : Multiset ℕ} {m : ℕ} (hm : 6 ≤ m)
    (hcs : s.card = 4) (hct : t.card = 2)
    (hbs : ∀ x ∈ s, 1 ≤ x ∧ x ≤ m) (hbt : ∀ y ∈ t, 1 ≤ y ∧ y ≤ m)
    (hsum : (s.map (2 ^ ·)).sum + 2 = (t.map (2 ^ ·)).sum)
    (hmax : m ∈ s ∨ m ∈ t) :
    (s = {m - 2, m - 2, m - 2, m - 2} ∧ t = {m, 1}) ∨
    (s = {m - 1, m - 2, m - 3, m - 3} ∧ t = {m, 1}) ∨
    (s = {m - 1, m - 2, m - 2, 1} ∧ t = {m, 2}) ∨
    (s = {m, 1, 1, 1} ∧ t = {m, 3}) ∨
    (s = {m - 1, m - 1, 2, 1} ∧ t = {m, 3}) ∨
    (s = {m, 3, 2, 1} ∧ t = {m, 4}) := by
  have hmt : m ∈ t := by
    by_contra hnot
    have hms : m ∈ s := hmax.resolve_right hnot
    obtain ⟨y₁, hy1⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < t.card)
    obtain ⟨y₂, heqy⟩ := Multiset.card_eq_one.mp (by
      have := congrArg Multiset.card (Multiset.cons_erase hy1); simp [hct] at this; omega :
        (t.erase y₁).card = 1)
    have hte : t = {y₁, y₂} := by
      have := Multiset.cons_erase hy1; rw [heqy] at this
      simpa [Multiset.insert_eq_cons] using this.symm
    have hy1_le : y₁ ≤ m - 1 := by
      have h1 := (hbt y₁ (by rw [hte]; simp)).2
      have hne : y₁ ≠ m := fun h ↦ hnot (by rw [hte, h]; simp)
      omega
    have hy2_le : y₂ ≤ m - 1 := by
      have h2 := (hbt y₂ (by rw [hte]; simp)).2
      have hne : y₂ ≠ m := fun h ↦ hnot (by rw [hte, h]; simp)
      omega
    have ht_ub : (t.map (2 ^ ·)).sum ≤ 2 ^ m := by
      rw [hte]; simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
        Multiset.map_singleton, Multiset.sum_singleton]
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hy1_le
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hy2_le
      have : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        ring
      omega
    have hs_lb : 2 ^ m ≤ (s.map (2 ^ ·)).sum :=
      Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hms)
    omega
  obtain ⟨y, hy⟩ := Multiset.card_eq_one.mp (by
    have := congrArg Multiset.card (Multiset.cons_erase hmt); simp [hct] at this; omega :
      (t.erase m).card = 1)
  have ht_eq : t = {m, y} := by
    have := Multiset.cons_erase hmt; rw [hy] at this
    simpa [Multiset.insert_eq_cons] using this.symm
  have hy_bd : 1 ≤ y ∧ y ≤ m := hbt y (by rw [ht_eq]; simp)
  have ht_sum : (t.map (2 ^ ·)).sum = 2 ^ m + 2 ^ y := by
    rw [ht_eq]; simp [Multiset.insert_eq_cons]
  have hy_lt_m : y < m := by
    by_contra hge
    have hym : y = m := by omega
    have hc5 : ((1 ::ₘ s).map (2 ^ ·)).sum = 2 ^ (m + 1) := by
      rw [Multiset.map_cons, Multiset.sum_cons]
      have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
      rw [hym] at ht_sum
      omega
    obtain ⟨a, ⟨hs5, _⟩ | ⟨hs5, _⟩ | ⟨hs5, _⟩⟩ :=
      multiset_pow2_sum_card5 (by simp [hcs]) hc5
    · have h1 : 1 ∈ ({a + 1, a + 1, a + 1, a, a} : Multiset ℕ) := hs5 ▸ Multiset.mem_cons_self 1 s
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1
      omega
    · have h1 : 1 ∈ ({a + 2, a, a, a, a} : Multiset ℕ) := hs5 ▸ Multiset.mem_cons_self 1 s
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1
      omega
    · have h1 : 1 ∈ ({a + 3, a + 2, a + 1, a, a} : Multiset ℕ) := hs5 ▸ Multiset.mem_cons_self 1 s
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1
      omega
  have hy_le4 : y ≤ 4 := by
    by_contra hy5
    have hdvd_m : 32 ∣ 2 ^ m := by
      have : 2 ^ 5 ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
      norm_num at this; exact this
    have hdvd_y : 32 ∣ 2 ^ y := by
      have : 2 ^ 5 ∣ 2 ^ y := Nat.pow_dvd_pow 2 (by omega)
      norm_num at this; exact this
    have hnot4 : ¬ 2 ^ 2 ∣ (s.map (2 ^ ·)).sum := by omega
    obtain ⟨z₁, hz1s, hz1lt⟩ := exists_lt_of_not_dvd_pow2_sum hnot4
    have hz1 : z₁ = 1 := by have := (hbs z₁ hz1s).1; omega
    subst hz1
    have he1 := Multiset.cons_erase hz1s
    have hc3 : (s.erase 1).card = 3 := by
      have := congrArg Multiset.card he1; simp [hcs] at this; omega
    have hs1 : ((s.erase 1).map (2 ^ ·)).sum + 4 = 2 ^ m + 2 ^ y := by
      have : (s.map (2 ^ ·)).sum = 2 + ((s.erase 1).map (2 ^ ·)).sum := by
        conv_lhs => rw [← he1]; simp
      omega
    have hnot8 : ¬ 2 ^ 3 ∣ ((s.erase 1).map (2 ^ ·)).sum := by omega
    obtain ⟨z₂, hz2s, hz2lt⟩ := exists_lt_of_not_dvd_pow2_sum hnot8
    have hz2_ge1 : 1 ≤ z₂ := (hbs z₂ (Multiset.mem_of_mem_erase hz2s)).1
    have he2 := Multiset.cons_erase hz2s
    have hc2 : ((s.erase 1).erase z₂).card = 2 := by
      have := congrArg Multiset.card he2; simp [hc3] at this; omega
    obtain ⟨u₁, hu1⟩ := Multiset.card_pos_iff_exists_mem.mp
      (by omega : 0 < ((s.erase 1).erase z₂).card)
    obtain ⟨u₂, hequ2⟩ := Multiset.card_eq_one.mp (by
      have := congrArg Multiset.card (Multiset.cons_erase hu1); simp [hc2] at this; omega :
        ((((s.erase 1).erase z₂).erase u₁)).card = 1)
    have hpair : (s.erase 1).erase z₂ = {u₁, u₂} := by
      have := Multiset.cons_erase hu1; rw [hequ2] at this
      simpa [Multiset.insert_eq_cons] using this.symm
    have hu1_1 : 1 ≤ u₁ := (hbs u₁
      (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase (by rw [hpair]; simp)))).1
    have hu2_1 : 1 ≤ u₂ := (hbs u₂
      (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase (by rw [hpair]; simp)))).1
    have hsum_u : 2 ^ z₂ + 2 ^ u₁ + 2 ^ u₂ + 4 = 2 ^ m + 2 ^ y := by
      have : ((s.erase 1).map (2 ^ ·)).sum = 2 ^ z₂ + 2 ^ u₁ + 2 ^ u₂ := by
        conv_lhs => rw [← he2, hpair]
        simp [Multiset.insert_eq_cons]
        ring
      omega
    have h2m_ge : 64 ≤ 2 ^ m := by
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    have h2y_ge : 32 ≤ 2 ^ y := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ y := Nat.pow_le_pow_right (by omega) (by omega)
    have check_single : ∀ b : ℕ, 1 ≤ b → 2 ^ b + 8 ≠ 2 ^ m + 2 ^ y := by
      intro b hb1 heq
      have hb_le4 : b ≤ 4 := by
        by_contra hne
        have : 32 ∣ 2 ^ b := by
          have : 2 ^ 5 ∣ 2 ^ b := Nat.pow_dvd_pow 2 (by omega); norm_num at this; exact this
        omega
      interval_cases b <;> norm_num at heq <;> omega
    have check_u : ∀ a b : ℕ, 1 ≤ a → a ≤ 3 → 1 ≤ b →
        2 ^ a + 2 ^ b + 8 ≠ 2 ^ m + 2 ^ y := by
      intro a b ha1 ha3 hb1 heq
      have ha_cases : a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rcases ha_cases with rfl | rfl | rfl
      · have hb_eq1 : b = 1 := by
          by_contra hne
          have : 4 ∣ 2 ^ b := by
            have : 2 ^ 2 ∣ 2 ^ b := Nat.pow_dvd_pow 2 (by omega); norm_num at this; exact this
          omega
        subst hb_eq1; norm_num at heq; omega
      · have hb_le2 : b ≤ 2 := by
          by_contra hne
          have : 8 ∣ 2 ^ b := by
            have : 2 ^ 3 ∣ 2 ^ b := Nat.pow_dvd_pow 2 (by omega); norm_num at this; exact this
          omega
        have hb_cases : b = 1 ∨ b = 2 := by omega
        rcases hb_cases with rfl | rfl <;> norm_num at heq <;> omega
      · have hb_le4 : b ≤ 4 := by
          by_contra hne
          have : 32 ∣ 2 ^ b := by
            have : 2 ^ 5 ∣ 2 ^ b := Nat.pow_dvd_pow 2 (by omega); norm_num at this; exact this
          omega
        have hb_cases : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
        rcases hb_cases with rfl | rfl | rfl | rfl <;> norm_num at heq <;> omega
    have hcases : z₂ = 1 ∨ z₂ = 2 := by omega
    rcases hcases with rfl | rfl
    · have h_one : u₁ = 1 ∨ u₂ = 1 := by
        by_contra hc; push Not at hc
        have hd1 : 4 ∣ 2 ^ u₁ := by
          have : 2 ^ 2 ∣ 2 ^ u₁ := Nat.pow_dvd_pow 2 (by omega); norm_num at this; exact this
        have hd2 : 4 ∣ 2 ^ u₂ := by
          have : 2 ^ 2 ∣ 2 ^ u₂ := Nat.pow_dvd_pow 2 (by omega); norm_num at this; exact this
        omega
      rcases h_one with rfl | rfl
      · exact check_single u₂ hu2_1 (by norm_num at hsum_u; omega)
      · exact check_single u₁ hu1_1 (by norm_num at hsum_u; omega)
    · have h_le3 : u₁ ≤ 3 ∨ u₂ ≤ 3 := by
        by_contra hc; push Not at hc
        have hd1 : 16 ∣ 2 ^ u₁ := by
          have : 2 ^ 4 ∣ 2 ^ u₁ := Nat.pow_dvd_pow 2 (by omega); norm_num at this; exact this
        have hd2 : 16 ∣ 2 ^ u₂ := by
          have : 2 ^ 4 ∣ 2 ^ u₂ := Nat.pow_dvd_pow 2 (by omega); norm_num at this; exact this
        omega
      rcases h_le3 with hu1_3 | hu2_3
      · exact check_u u₁ u₂ hu1_1 hu1_3 hu2_1 (by norm_num at hsum_u; omega)
      · exact check_u u₂ u₁ hu2_1 hu2_3 hu1_1 (by norm_num at hsum_u; omega)
  have hy_cases : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
  rcases hy_cases with rfl | rfl | rfl | rfl
  · have hs_pow : (s.map (2 ^ ·)).sum = 2 ^ m := by omega
    obtain ⟨a, ⟨hs4, hM⟩ | ⟨hs4, hM⟩⟩ := multiset_pow2_sum_card4 hcs hs_pow
    · refine Or.inl ⟨?_, ht_eq⟩
      have ha : a = m - 2 := by omega
      rw [hs4, ha]
    · refine Or.inr (Or.inl ⟨?_, ht_eq⟩)
      have ha : a = m - 3 := by omega
      rw [hs4, ha, show m - 3 + 2 = m - 1 by omega, show m - 3 + 1 = m - 2 by omega]
  · have hnot4 : ¬ 2 ^ 2 ∣ (s.map (2 ^ ·)).sum := by
      have hdvd : 4 ∣ 2 ^ m := by
        have : 2 ^ 2 ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
        norm_num at this; exact this
      omega
    obtain ⟨z, hzs, hz2⟩ := exists_lt_of_not_dvd_pow2_sum hnot4
    have hz1 : z = 1 := by have := (hbs z hzs).1; omega
    subst hz1
    have hse := Multiset.cons_erase hzs
    have hc3 : (s.erase 1).card = 3 := by
      have := congrArg Multiset.card hse; simp [hcs] at this; omega
    have hsum3 : ((s.erase 1).map (2 ^ ·)).sum = 2 ^ m := by
      have : (s.map (2 ^ ·)).sum = 2 + ((s.erase 1).map (2 ^ ·)).sum := by
        conv_lhs => rw [← hse]; simp
      omega
    obtain ⟨a, hs3, hM⟩ := multiset_pow2_sum_card3 hc3 hsum3
    refine Or.inr (Or.inr (Or.inl ⟨?_, ht_eq⟩))
    have ha : a = m - 2 := by omega
    rw [← hse, hs3, ha]
    have hm21 : m - 2 + 1 = m - 1 := by omega
    simp only [hm21, Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
  · have hnot4 : ¬ 2 ^ 2 ∣ (s.map (2 ^ ·)).sum := by
      have hdvd : 4 ∣ 2 ^ m := by
        have : 2 ^ 2 ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
        norm_num at this; exact this
      omega
    obtain ⟨z, hzs, hz2⟩ := exists_lt_of_not_dvd_pow2_sum hnot4
    have hz1 : z = 1 := by have := (hbs z hzs).1; omega
    subst hz1
    have hse := Multiset.cons_erase hzs
    have hc3 : (s.erase 1).card = 3 := by
      have := congrArg Multiset.card hse; simp [hcs] at this; omega
    have hsum_er1 : ((s.erase 1).map (2 ^ ·)).sum = 2 ^ m + 4 := by
      have : (s.map (2 ^ ·)).sum = 2 + ((s.erase 1).map (2 ^ ·)).sum := by
        conv_lhs => rw [← hse]; simp
      omega
    have hnot8 : ¬ 2 ^ 3 ∣ ((s.erase 1).map (2 ^ ·)).sum := by
      have hdvd : 8 ∣ 2 ^ m := by
        have : 2 ^ 3 ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
        norm_num at this; exact this
      omega
    obtain ⟨w, hws, hw3⟩ := exists_lt_of_not_dvd_pow2_sum hnot8
    have hw_ge1 : 1 ≤ w := (hbs w (Multiset.mem_of_mem_erase hws)).1
    have hw_cases : w = 1 ∨ w = 2 := by omega
    have hw_er := Multiset.cons_erase hws
    have hc2 : ((s.erase 1).erase w).card = 2 := by
      have := congrArg Multiset.card hw_er; simp [hc3] at this; omega
    rcases hw_cases with rfl | rfl
    · have hsum_er2 : (((s.erase 1).erase 1).map (2 ^ ·)).sum = 2 ^ m + 2 := by
        have : ((s.erase 1).map (2 ^ ·)).sum = 2 + (((s.erase 1).erase 1).map (2 ^ ·)).sum := by
          conv_lhs => rw [← hw_er]; simp
        omega
      have hnot4' : ¬ 2 ^ 2 ∣ (((s.erase 1).erase 1).map (2 ^ ·)).sum := by
        have hdvd : 4 ∣ 2 ^ m := by
          have : 2 ^ 2 ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
          norm_num at this; exact this
        omega
      obtain ⟨v, hvs, hv2⟩ := exists_lt_of_not_dvd_pow2_sum hnot4'
      have hv1 : v = 1 := by
        have := (hbs v (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hvs))).1; omega
      subst hv1
      have hv_er := Multiset.cons_erase hvs
      have hc1 : (((s.erase 1).erase 1).erase 1).card = 1 := by
        have := congrArg Multiset.card hv_er; simp [hc2] at this; omega
      have hsum_er3 : ((((s.erase 1).erase 1).erase 1).map (2 ^ ·)).sum = 2 ^ m := by
        have : (((s.erase 1).erase 1).map (2 ^ ·)).sum =
            2 + ((((s.erase 1).erase 1).erase 1).map (2 ^ ·)).sum := by
          conv_lhs => rw [← hv_er]; simp
        omega
      have hm1 := multiset_pow2_sum_card1 hc1 hsum_er3
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ht_eq⟩)))
      rw [← hse, ← hw_er, ← hv_er, hm1]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    · have hsum_er2 : (((s.erase 1).erase 2).map (2 ^ ·)).sum = 2 ^ m := by
        have : ((s.erase 1).map (2 ^ ·)).sum = 4 + (((s.erase 1).erase 2).map (2 ^ ·)).sum := by
          conv_lhs => rw [← hw_er]; simp
        omega
      obtain ⟨a, hs2, hM⟩ := multiset_pow2_sum_card2 hc2 hsum_er2
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ht_eq⟩))))
      have ha : a = m - 1 := by omega
      rw [← hse, ← hw_er, hs2, ha]
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
  · have hdvd16 : 16 ∣ 2 ^ m := by
      have : 2 ^ 4 ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
      norm_num at this; exact this
    have hnot4 : ¬ 2 ^ 2 ∣ (s.map (2 ^ ·)).sum := by omega
    obtain ⟨z₁, hz1s, hz1lt⟩ := exists_lt_of_not_dvd_pow2_sum hnot4
    have hz1 : z₁ = 1 := by have := (hbs z₁ hz1s).1; omega
    subst hz1
    have he1 := Multiset.cons_erase hz1s
    have hc3 : (s.erase 1).card = 3 := by
      have := congrArg Multiset.card he1; simp [hcs] at this; omega
    have hsum3 : ((s.erase 1).map (2 ^ ·)).sum = 2 ^ m + 12 := by
      have : (s.map (2 ^ ·)).sum = 2 + ((s.erase 1).map (2 ^ ·)).sum := by
        conv_lhs => rw [← he1]; simp
      omega
    have hnot8 : ¬ 2 ^ 3 ∣ ((s.erase 1).map (2 ^ ·)).sum := by omega
    obtain ⟨z₂, hz2s, hz2lt⟩ := exists_lt_of_not_dvd_pow2_sum hnot8
    have hz2_ge1 : 1 ≤ z₂ := (hbs z₂ (Multiset.mem_of_mem_erase hz2s)).1
    have he2 := Multiset.cons_erase hz2s
    have hc2 : ((s.erase 1).erase z₂).card = 2 := by
      have := congrArg Multiset.card he2; simp [hc3] at this; omega
    obtain ⟨u₁, hu1⟩ := Multiset.card_pos_iff_exists_mem.mp
      (by omega : 0 < ((s.erase 1).erase z₂).card)
    obtain ⟨u₂, hequ2⟩ := Multiset.card_eq_one.mp (by
      have := congrArg Multiset.card (Multiset.cons_erase hu1); simp [hc2] at this; omega :
        ((((s.erase 1).erase z₂).erase u₁)).card = 1)
    have hpair : (s.erase 1).erase z₂ = {u₁, u₂} := by
      have := Multiset.cons_erase hu1; rw [hequ2] at this
      simpa [Multiset.insert_eq_cons] using this.symm
    have hu1_ge1 : 1 ≤ u₁ := (hbs u₁
      (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase (by rw [hpair]; simp)))).1
    have hu2_ge1 : 1 ≤ u₂ := (hbs u₂
      (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase (by rw [hpair]; simp)))).1
    have hsum_u : 2 ^ z₂ + 2 ^ u₁ + 2 ^ u₂ = 2 ^ m + 12 := by
      have : ((s.erase 1).map (2 ^ ·)).sum = 2 ^ z₂ + 2 ^ u₁ + 2 ^ u₂ := by
        conv_lhs => rw [← he2, hpair]; simp [Multiset.insert_eq_cons]
        ring
      omega
    have hz2_eq2 : z₂ = 2 := by
      have hcases : z₂ = 1 ∨ z₂ = 2 := by omega
      rcases hcases with rfl | h2
      · have hnot4_u : ¬ (4 ∣ 2 ^ u₁ ∧ 4 ∣ 2 ^ u₂) := by omega
        have h_one : u₁ = 1 ∨ u₂ = 1 := by
          by_contra hc; push Not at hc
          apply hnot4_u
          exact ⟨by
              have : 2 ^ 2 ∣ 2 ^ u₁ := Nat.pow_dvd_pow 2 (by omega)
              norm_num at this; exact this,
            by
              have : 2 ^ 2 ∣ 2 ^ u₂ := Nat.pow_dvd_pow 2 (by omega)
              norm_num at this; exact this⟩
        have h2m_gt : 8 < 2 ^ m := by
          calc 8 < 64 := by norm_num
            _ = 2 ^ 6 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
        have hpow_succ : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
        rcases h_one with rfl | rfl
        · exact absurd (by omega : 2 ^ m + 8 = 2 ^ u₂)
            (not_pow2_between (a := m) (by omega) (by omega))
        · exact absurd (by omega : 2 ^ m + 8 = 2 ^ u₁)
            (not_pow2_between (a := m) (by omega) (by omega))
      · exact h2
    subst hz2_eq2
    have h2m_gt : 16 < 2 ^ m := by
      calc 16 < 64 := by norm_num
        _ = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    have hpow_succ : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
    have hu_pair : ({u₁, u₂} : Multiset ℕ) = {m, 3} := by
      have hnot16_u : ¬ (16 ∣ 2 ^ u₁ ∧ 16 ∣ 2 ^ u₂) := by omega
      have h_le3 : u₁ ≤ 3 ∨ u₂ ≤ 3 := by
        by_contra hc; push Not at hc
        apply hnot16_u
        exact ⟨by
            have : 2 ^ 4 ∣ 2 ^ u₁ := Nat.pow_dvd_pow 2 (by omega)
            norm_num at this; exact this,
          by
            have : 2 ^ 4 ∣ 2 ^ u₂ := Nat.pow_dvd_pow 2 (by omega)
            norm_num at this; exact this⟩
      rcases h_le3 with hu1_3 | hu2_3
      · interval_cases u₁
        · exact absurd (by omega : 2 ^ m + 6 = 2 ^ u₂)
            (not_pow2_between (a := m) (by omega) (by omega))
        · exact absurd (by omega : 2 ^ m + 4 = 2 ^ u₂)
            (not_pow2_between (a := m) (by omega) (by omega))
        · have hu2m : u₂ = m :=
            Nat.pow_right_injective (by omega : 2 ≤ 2) (by omega : 2 ^ u₂ = 2 ^ m)
          rw [hu2m]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
      · interval_cases u₂
        · exact absurd (by omega : 2 ^ m + 6 = 2 ^ u₁)
            (not_pow2_between (a := m) (by omega) (by omega))
        · exact absurd (by omega : 2 ^ m + 4 = 2 ^ u₁)
            (not_pow2_between (a := m) (by omega) (by omega))
        · have hu1m : u₁ = m :=
            Nat.pow_right_injective (by omega : 2 ≤ 2) (by omega : 2 ^ u₁ = 2 ^ m)
          rw [hu1m]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ht_eq⟩))))
    rw [← he1, ← he2, hpair, hu_pair]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl

private lemma splitZeroSumCount_erdosFortet_four_two_step {n : ℕ} (hn : 5 ≤ n) :
    (splitZeroSumCount erdosFortetSeq 4 2 (n + 1) : ℤ) -
      splitZeroSumCount erdosFortetSeq 4 2 n = 130 := by
  rw [splitZeroSumCount_succ_sub]
  let S := Finset.Icc 1 (n + 1)
  let U₁ := Fintype.piFinset (fun _ : Fin 4 ↦ S) ×ˢ Fintype.piFinset (fun _ : Fin 2 ↦ S)
  let P : (Fin 4 → ℕ) × (Fin 2 → ℕ) → Prop := fun xy ↦
    (∑ i : Fin 4, erdosFortetSeq (xy.1 i) = ∑ j : Fin 2, erdosFortetSeq (xy.2 j)) ∧
      hasMaxPair (n + 1) xy
  let L : List (Multiset ℕ × Multiset ℕ) :=
    [({n - 1, n - 1, n - 1, n - 1}, {n + 1, 1}),
     ({n - 2, n - 2, n, n - 1}, {n + 1, 1}),
     ({n - 1, n - 1, n, 1}, {n + 1, 2}),
     ({1, 1, 1, n + 1}, {n + 1, 3}),
     ({n, n, 2, 1}, {n + 1, 3}),
     ({n + 1, 3, 2, 1}, {n + 1, 4})]
  let M : Finset (Multiset ℕ × Multiset ℕ) := L.toFinset
  have hM : ∀ xy ∈ U₁, P xy ↔ (tupleMultiset xy.1, tupleMultiset xy.2) ∈ M := by
    intro xy hxy
    simp only [U₁, S, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc] at hxy
    have hsum_iff :
        (∑ i : Fin 4, erdosFortetSeq (xy.1 i) = ∑ j : Fin 2, erdosFortetSeq (xy.2 j)) ↔
          ((tupleMultiset xy.1).map (2 ^ ·)).sum + 2 = ((tupleMultiset xy.2).map (2 ^ ·)).sum := by
      rw [← sum_eq_tupleMultiset_sum, ← sum_eq_tupleMultiset_sum]
      simp only [erdosFortetSeq_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    have hmax_iff : hasMaxPair (n + 1) xy ↔
        n + 1 ∈ tupleMultiset xy.1 ∨ n + 1 ∈ tupleMultiset xy.2 := by
      simp [hasMaxPair_def, mem_tupleMultiset_iff]
    change P xy ↔ _
    simp only [P, hsum_iff, hmax_iff]
    constructor
    · rintro ⟨hsum, hmax⟩
      have hbs : ∀ x ∈ tupleMultiset xy.1, 1 ≤ x ∧ x ≤ n + 1 := by
        intro x hx; obtain ⟨i, rfl⟩ := (mem_tupleMultiset_iff _ _).mp hx; exact hxy.1 i
      have hbt : ∀ y ∈ tupleMultiset xy.2, 1 ≤ y ∧ y ≤ n + 1 := by
        intro y hy; obtain ⟨j, rfl⟩ := (mem_tupleMultiset_iff _ _).mp hy; exact hxy.2 j
      rcases multiset_pow2_four_two_eq_max (m := n + 1) (by omega)
        (tupleMultiset_card _) (tupleMultiset_card _) hbs hbt hsum hmax with
        ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩ | ⟨hs, ht⟩
      · have : n + 1 - 2 = n - 1 := by omega
        rw [this] at hs; simp [M, L, hs, ht]
      · have h1 : n + 1 - 1 = n := by omega
        have h2 : n + 1 - 2 = n - 1 := by omega
        have h3 : n + 1 - 3 = n - 2 := by omega
        rw [h1, h2, h3] at hs
        have hs' : ({n, n - 1, n - 2, n - 2} : Multiset ℕ) = {n - 2, n - 2, n, n - 1} := by
          simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
        rw [hs'] at hs; simp [M, L, hs, ht]
      · have h1 : n + 1 - 1 = n := by omega
        have h2 : n + 1 - 2 = n - 1 := by omega
        rw [h1, h2] at hs
        have hs' : ({n, n - 1, n - 1, 1} : Multiset ℕ) = {n - 1, n - 1, n, 1} := by
          simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
        rw [hs'] at hs; simp [M, L, hs, ht]
      · have hs' : ({n + 1, 1, 1, 1} : Multiset ℕ) = {1, 1, 1, n + 1} := by
          simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
        rw [hs'] at hs; simp [M, L, hs, ht]
      · have h1 : n + 1 - 1 = n := by omega
        rw [h1] at hs; simp [M, L, hs, ht]
      · simp [M, L, hs, ht]
    · intro hmem
      simp only [M, L, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hmem
      have hp1 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
      have hp2 : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        ring
      have hp3 : 2 ^ (n - 1) = 2 ^ (n - 2) + 2 ^ (n - 2) := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
        ring
      rcases hmem with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      · rw [hx, hy]
        refine ⟨?_, Or.inr (by simp)⟩
        simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
          Multiset.map_singleton, Multiset.sum_singleton]
        omega
  have hcard := card_filter_eq_sum_orderedCount M hM
  change ((U₁.filter P).card : ℤ) = 130
  rw [hcard]
  have hnodup : L.Nodup := by
    have ne_t : ∀ {a b : ℕ}, a ≠ b → ({n + 1, a} : Multiset ℕ) ≠ {n + 1, b} := by
      intro a b hab h
      have hc := congrArg (Multiset.count a) h
      have h1 : n + 1 ≠ a := by
        intro heq
        have hc2 := congrArg (Multiset.count (n + 1)) h
        rw [heq] at hc2
        simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at hc2
        split_ifs at hc2 <;> omega
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at hc
      split_ifs at hc <;> omega
    have ne_12 : ({n - 1, n - 1, n - 1, n - 1} : Multiset ℕ) ≠ {n - 2, n - 2, n, n - 1} := by
      intro h
      have hc := congrArg (Multiset.count (n - 1)) h
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at hc
      split_ifs at hc <;> omega
    have ne_45 : ({1, 1, 1, n + 1} : Multiset ℕ) ≠ {n, n, 2, 1} := by
      intro h
      have hc := congrArg (Multiset.count (n + 1)) h
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at hc
      split_ifs at hc <;> omega
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ⟨not_false, List.nodup_nil⟩⟩
    · exact ⟨fun ⟨h, _⟩ ↦ ne_12 h, fun ⟨_, h⟩ ↦ ne_t (by omega) h,
        fun ⟨_, h⟩ ↦ ne_t (by omega) h, fun ⟨_, h⟩ ↦ ne_t (by omega) h,
        fun ⟨_, h⟩ ↦ ne_t (by omega) h⟩
    · exact ⟨fun ⟨_, h⟩ ↦ ne_t (by omega) h, fun ⟨_, h⟩ ↦ ne_t (by omega) h,
        fun ⟨_, h⟩ ↦ ne_t (by omega) h, fun ⟨_, h⟩ ↦ ne_t (by omega) h⟩
    · exact ⟨fun ⟨_, h⟩ ↦ ne_t (by omega) h, fun ⟨_, h⟩ ↦ ne_t (by omega) h,
        fun ⟨_, h⟩ ↦ ne_t (by omega) h⟩
    · exact ⟨fun ⟨h, _⟩ ↦ ne_45 h, fun ⟨_, h⟩ ↦ ne_t (by omega) h⟩
    · exact fun ⟨_, h⟩ ↦ ne_t (by omega) h
  rw [List.sum_toFinset _ hnodup]
  have hS : ∀ k, 1 ≤ k → k ≤ n + 1 → k ∈ S := fun k h1 h2 ↦ Finset.mem_Icc.mpr ⟨h1, h2⟩
  have hn1S := hS (n + 1) (by omega) (by omega)
  have hnS := hS n (by omega) (by omega)
  have hnm1S := hS (n - 1) (by omega) (by omega)
  have hnm2S := hS (n - 2) (by omega) (by omega)
  have h1S := hS 1 (by omega) (by omega)
  have h2S := hS 2 (by omega) (by omega)
  have h3S := hS 3 (by omega) (by omega)
  have h4S := hS 4 (by omega) (by omega)
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [orderedCount_quad_all_eq hnm1S,
    orderedCount_pair_ne hn1S h1S (by omega),
    orderedCount_quad_two_one_one hnm2S hnS hnm1S (by omega) (by omega) (by omega),
    orderedCount_quad_two_one_one hnm1S hnS h1S (by omega) (by omega) (by omega),
    orderedCount_pair_ne hn1S h2S (by omega),
    orderedCount_quad_three_one h1S hn1S (by omega),
    orderedCount_pair_ne hn1S h3S (by omega),
    orderedCount_quad_two_one_one hnS h2S h1S (by omega) (by omega) (by omega),
    orderedCount_quad_distinct hn1S h3S h2S h1S (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega),
    orderedCount_pair_ne hn1S h4S (by omega)]
  norm_num

private def efValsL : List ℕ := [6, 8, 10, 12, 14, 18, 20, 22, 26, 34, 36, 38, 42, 50, 66]

private def efP2L : List (ℕ × ℕ) :=
  ([1, 2, 3, 4, 5] : List ℕ).flatMap (fun a ↦ ([1, 2, 3, 4, 5] : List ℕ).map (fun b ↦ (a, b)))

private def efPair5Count (s : ℕ) : ℕ :=
  (efP2L.filter (fun p ↦ decide (erdosFortetSeq p.1 + erdosFortetSeq p.2 = s))).length

private def efPair5Lookup (s : ℕ) : ℕ :=
  match s with
  | 6 | 10 | 18 | 34 | 66 => 1
  | 8 | 12 | 14 | 20 | 22 | 26 | 36 | 38 | 42 | 50 => 2
  | _ => 0

private lemma efPair5Count_eq_lookup_mem {s : ℕ} (hs : s ∈ efValsL) :
    efPair5Count s = efPair5Lookup s := by
  have h : efValsL.all (fun x ↦ decide (efPair5Count x = efPair5Lookup x)) = true := by decide
  simpa using List.all_eq_true.mp h s hs

private lemma efPair5Lookup_notMem {s : ℕ} (hs : s ∉ efValsL) : efPair5Lookup s = 0 := by
  simp only [efValsL, List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
  rcases hs with ⟨h6, h8, h10, h12, h14, h18, h20, h22, h26, h34, h36, h38, h42, h50, h66⟩
  unfold efPair5Lookup
  split <;> simp_all

private lemma efPair5_maps_to :
    ∀ p ∈ (Finset.Icc 1 5) ×ˢ (Finset.Icc 1 5),
      erdosFortetSeq p.1 + erdosFortetSeq p.2 ∈ efValsL.toFinset := by
  have hL : efP2L.all (fun p ↦ decide (erdosFortetSeq p.1 + erdosFortetSeq p.2 ∈ efValsL)) =
      true := by decide
  intro p hp
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
  have hpL : p ∈ efP2L := by
    simp only [efP2L, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨p.1, by omega, p.2, by omega, rfl⟩
  exact List.mem_toFinset.mpr (of_decide_eq_true (List.all_eq_true.mp hL p hpL))

private lemma ef42_card_bij (S : Finset ℕ) (g : ℕ → ℕ) :
    let P2 := S ×ˢ S
    let f : ℕ × ℕ → ℕ := fun p ↦ g p.1 + g p.2
    ((Fintype.piFinset (fun _ : Fin 4 ↦ S) ×ˢ
      Fintype.piFinset (fun _ : Fin 2 ↦ S)).filter
      (fun xy ↦ ∑ i : Fin 4, g (xy.1 i) =
        ∑ j : Fin 2, g (xy.2 j))).card =
    (((P2 ×ˢ P2) ×ˢ P2).filter (fun q ↦ f q.1.1 + f q.1.2 = f q.2)).card := by
  intro P2 f
  refine Finset.card_bij
    (fun xy _ ↦ (((xy.1 0, xy.1 1), (xy.1 2, xy.1 3)), (xy.2 0, xy.2 1)))
    (fun xy hxy ↦ ?_) (fun xy₁ _ xy₂ _ h ↦ ?_) (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, P2] at hxy ⊢
    refine ⟨⟨⟨⟨hxy.1.1 0, hxy.1.1 1⟩, ⟨hxy.1.1 2, hxy.1.1 3⟩⟩, ⟨hxy.1.2 0, hxy.1.2 1⟩⟩, ?_⟩
    have h4 : ∑ i : Fin 4, g (xy.1 i) =
        f (xy.1 0, xy.1 1) + f (xy.1 2, xy.1 3) := by
      rw [Fin.sum_univ_four]; simp only [f]; ring
    have h2 : ∑ j : Fin 2, g (xy.2 j) = f (xy.2 0, xy.2 1) := by
      rw [Fin.sum_univ_two]
    omega
  · obtain ⟨hp, hy⟩ := Prod.mk.inj h
    obtain ⟨hp1, hp2⟩ := Prod.mk.inj hp
    obtain ⟨hx0, hx1⟩ := Prod.mk.inj hp1
    obtain ⟨hx2, hx3⟩ := Prod.mk.inj hp2
    obtain ⟨hy0, hy1⟩ := Prod.mk.inj hy
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · fin_cases i <;> assumption
    · fin_cases j <;> assumption
  · simp only [Finset.mem_filter, Finset.mem_product, P2] at hq
    let x : Fin 4 → ℕ := fun i ↦
      if i = 0 then q.1.1.1 else if i = 1 then q.1.1.2 else if i = 2 then q.1.2.1 else q.1.2.2
    let y : Fin 2 → ℕ := fun j ↦ if j = 0 then q.2.1 else q.2.2
    refine ⟨(x, y), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
      refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
      · fin_cases i <;> simp [x, hq.1.1.1.1, hq.1.1.1.2, hq.1.1.2.1, hq.1.1.2.2]
      · fin_cases j <;> simp [y, hq.1.2.1, hq.1.2.2]
      · rw [Fin.sum_univ_four, Fin.sum_univ_two]
        have hqsum := hq.2
        dsimp only [f] at hqsum
        change g q.1.1.1 + g q.1.1.2 + g q.1.2.1 + g q.1.2.2 = g q.2.1 + g q.2.2
        omega
    · rfl

private lemma ef42_card_fiber (S vals : Finset ℕ) (g : ℕ → ℕ)
    (hmaps : ∀ p ∈ S ×ˢ S, g p.1 + g p.2 ∈ vals) :
    let P2 := S ×ˢ S
    let f : ℕ × ℕ → ℕ := fun p ↦ g p.1 + g p.2
    let c : ℕ → ℕ := fun s ↦ (P2.filter (fun p ↦ f p = s)).card
    (((P2 ×ˢ P2) ×ˢ P2).filter (fun q ↦ f q.1.1 + f q.1.2 = f q.2)).card =
    ∑ s₁ ∈ vals, ∑ s₂ ∈ vals, c s₁ * c s₂ * c (s₁ + s₂) := by
  intro P2 f c
  have hsplit_sum :
      (((P2 ×ˢ P2) ×ˢ P2).filter (fun q ↦ f q.1.1 + f q.1.2 = f q.2)).card =
      ∑ q₁ ∈ P2, ∑ q₂ ∈ P2, c (f q₁ + f q₂) := by
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
    dsimp only [c]
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun q₃ _ ↦ ?_
    simp [eq_comm]
  rw [hsplit_sum]
  have h1 : ∀ q₁ ∈ P2, ∑ q₂ ∈ P2, c (f q₁ + f q₂) =
      ∑ s₂ ∈ vals, c s₂ * c (f q₁ + s₂) := by
    intro q₁ _
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    have hconst : ∑ _q₂ ∈ P2.filter (fun p ↦ f p = s₂), c (f q₁ + f _q₂) =
        ∑ _q₂ ∈ P2.filter (fun p ↦ f p = s₂), c (f q₁ + s₂) := by
      refine Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
      rw [(Finset.mem_filter.mp hq₂).2]
    rw [hconst, Finset.sum_const, smul_eq_mul]
  rw [Finset.sum_congr rfl h1]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  have hconst : ∑ q₁ ∈ P2.filter (fun p ↦ f p = s₁), ∑ s₂ ∈ vals, c s₂ * c (f q₁ + s₂) =
      ∑ _q₁ ∈ P2.filter (fun p ↦ f p = s₁), ∑ s₂ ∈ vals, c s₂ * c (s₁ + s₂) := by
    refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
    rw [(Finset.mem_filter.mp hq₁).2]
  rw [hconst, Finset.sum_const, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
  ring

private lemma splitZeroSumCount_erdosFortet_four_two_five :
    splitZeroSumCount erdosFortetSeq 4 2 5 = 254 := by
  rw [splitZeroSumCount_def, ef42_card_bij (Finset.Icc 1 5) erdosFortetSeq,
    ef42_card_fiber (Finset.Icc 1 5) efValsL.toFinset erdosFortetSeq efPair5_maps_to]
  let S5 := Finset.Icc 1 5
  let P2 := S5 ×ˢ S5
  let vals : Finset ℕ := efValsL.toFinset
  let f : ℕ × ℕ → ℕ := fun p ↦ erdosFortetSeq p.1 + erdosFortetSeq p.2
  let c : ℕ → ℕ := fun s ↦ (P2.filter (fun p ↦ f p = s)).card
  have hP2_eq : P2 = efP2L.toFinset := by
    ext p
    have hp1 : p.1 ∈ S5 ↔ p.1 ∈ ([1, 2, 3, 4, 5] : List ℕ) := by
      simp only [S5, Finset.mem_Icc, List.mem_cons, List.not_mem_nil, or_false]; omega
    have hp2 : p.2 ∈ S5 ↔ p.2 ∈ ([1, 2, 3, 4, 5] : List ℕ) := by
      simp only [S5, Finset.mem_Icc, List.mem_cons, List.not_mem_nil, or_false]; omega
    simp only [P2, Finset.mem_product, hp1, hp2, List.mem_toFinset, efP2L, List.mem_flatMap,
      List.mem_map]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨p.1, h1, p.2, h2, rfl⟩,
      fun ⟨a, ha, b, hb, h⟩ ↦ by cases h; exact ⟨ha, hb⟩⟩
  have hnodup_P2 : efP2L.Nodup := by decide
  have hc_list : ∀ s : ℕ, c s = efPair5Count s := by
    intro s
    dsimp only [c]
    rw [hP2_eq]
    have hfilt : efP2L.toFinset.filter (fun p ↦ f p = s) =
        (efP2L.filter (fun p ↦ decide (f p = s))).toFinset := by
      ext p; simp
    rw [hfilt, List.card_toFinset, (hnodup_P2.filter _).dedup]
    rfl
  have hc_lookup : ∀ s : ℕ, c s = efPair5Lookup s := by
    intro s
    rw [hc_list]
    by_cases hs : s ∈ efValsL
    · exact efPair5Count_eq_lookup_mem hs
    · have hc0 : c s = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp hfp
        exact hs (List.mem_toFinset.mp (hfp ▸ efPair5_maps_to p hp))
      rw [← hc_list s, hc0, efPair5Lookup_notMem hs]
  have hnodup_vals : efValsL.Nodup := by decide
  have hsum_list :
      (∑ s₁ ∈ vals, ∑ s₂ ∈ vals, c s₁ * c s₂ * c (s₁ + s₂)) =
      (efValsL.map (fun s₁ ↦
        (efValsL.map (fun s₂ ↦ efPair5Lookup s₁ * efPair5Lookup s₂ *
          efPair5Lookup (s₁ + s₂))).sum)).sum := by
    dsimp only [vals]
    simp_rw [hc_lookup]
    rw [List.sum_toFinset _ hnodup_vals]
    exact congrArg List.sum (List.map_congr_left fun s₁ _ ↦ List.sum_toFinset _ hnodup_vals)
  rw [hsum_list]
  decide

/-- Exact `(4, 2)`-split zero-sum count for $a_k = 2^k + 1$ on $\{1, \dots, n\}$ with $n \ge 5$:
`splitZeroSumCount erdosFortetSeq 4 2 n = 130 * n - 396`. -/
theorem splitZeroSumCount_erdosFortet_four_two {n : ℕ} (hn : 5 ≤ n) :
    (splitZeroSumCount erdosFortetSeq 4 2 n : ℤ) = 130 * (n : ℤ) - 396 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [splitZeroSumCount_erdosFortet_four_two_five]
    norm_num
  | succ k hk ih =>
    have hstep := splitZeroSumCount_erdosFortet_four_two_step hk
    push_cast at ih hstep ⊢
    linarith

end Papers.arxiv_2512_15501
