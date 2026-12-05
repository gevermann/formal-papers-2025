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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Erdős–Fortet Sequence: Balanced Six-Term Split `(3, 3)`

This module proves the exact formula $6n^3 - 35n + 42$ ($n \ge 2$) for the number of pairs of
3-tuples $(k_1, k_2, k_3), (k_4, k_5, k_6) \in \{1, \dots, n\}^3$ satisfying
$a_{k_1} + a_{k_2} + a_{k_3} = a_{k_4} + a_{k_5} + a_{k_6}$ for the Erdős–Fortet sequence
$a_k = 2^k + 1$.

## Main declarations

- `Papers.arxiv_2512_15501.splitZeroSumCount_erdosFortet_three_three`: exact count
  $6n^3 - 35n + 42$ for $n \ge 2$.

## Source correspondence

Formalizes the `(3, 3)` Diophantine case (`six_equ`, `disjoint_assumption`, `six_eq_2`) in
Section 4 of arXiv:2512.15501v1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_15501

open scoped BigOperators

/-! ### Binary classification for 3-term equalities attaining a maximum -/

private lemma multiset_pow2_triple_eq_max_one_side {u v : Multiset ℕ} {m : ℕ} (hm : 3 ≤ m)
    (hcu : u.card = 3) (hcv : v.card = 3)
    (hbu : ∀ x ∈ u, 1 ≤ x ∧ x ≤ m) (hbv : ∀ y ∈ v, 1 ≤ y ∧ y ≤ m)
    (hsum' : (u.map (2 ^ ·)).sum = (v.map (2 ^ ·)).sum)
    (hmu : m ∈ u) (hmv : m ∉ v) :
    ∃ b, 1 ≤ b ∧ b + 1 ≤ m - 1 ∧ u = {m, b, b} ∧ v = {m - 1, m - 1, b + 1} := by
  have hu' := Multiset.cons_erase hmu
  have hcu' : (u.erase m).card = 2 := by
    have := congrArg Multiset.card hu'; simp [hcu] at this; omega
  obtain ⟨x₁, hx1⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (u.erase m).card)
  obtain ⟨x₂, heqx⟩ := Multiset.card_eq_one.mp (by
    have := congrArg Multiset.card (Multiset.cons_erase hx1); simp [hcu'] at this; omega :
      ((u.erase m).erase x₁).card = 1)
  have hue : u.erase m = {x₁, x₂} := by
    have := Multiset.cons_erase hx1; rw [heqx] at this
    simpa [Multiset.insert_eq_cons] using this.symm
  obtain ⟨y₁, hy1⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < v.card)
  have hcv1 : (v.erase y₁).card = 2 := by
    have := congrArg Multiset.card (Multiset.cons_erase hy1); simp [hcv] at this; omega
  obtain ⟨y₂, hy2⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (v.erase y₁).card)
  obtain ⟨y₃, heqy3⟩ := Multiset.card_eq_one.mp (by
    have := congrArg Multiset.card (Multiset.cons_erase hy2); simp [hcv1] at this; omega :
      ((v.erase y₁).erase y₂).card = 1)
  have hve : v = {y₁, y₂, y₃} := by
    have h1 := Multiset.cons_erase hy1
    have h2 := Multiset.cons_erase hy2
    rw [heqy3] at h2; rw [← h2] at h1
    simpa [Multiset.insert_eq_cons] using h1.symm
  have hy_ub : ∀ y ∈ v, y ≤ m - 1 := fun y hy ↦ by
    have := (hbv y hy).2
    have hne : y ≠ m := fun h ↦ hmv (h ▸ hy)
    omega
  have hy1_le : y₁ ≤ m - 1 := hy_ub y₁ (by rw [hve]; simp)
  have hy2_le : y₂ ≤ m - 1 := hy_ub y₂ (by rw [hve]; simp)
  have hy3_le : y₃ ≤ m - 1 := hy_ub y₃ (by rw [hve]; simp)
  have hpow_m : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    have hm1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm1, pow_succ]
    ring
  have hu_sum : (u.map (2 ^ ·)).sum = 2 ^ m + 2 ^ x₁ + 2 ^ x₂ := by
    conv_lhs => rw [← hu', hue]
    simp [Multiset.insert_eq_cons, add_assoc]
  have hv_sum : (v.map (2 ^ ·)).sum = 2 ^ y₁ + 2 ^ y₂ + 2 ^ y₃ := by
    rw [hve]; simp [Multiset.insert_eq_cons, add_assoc]
  have hpos_x : 0 < 2 ^ x₁ + 2 ^ x₂ := by positivity
  have htwo_max :
      (y₁ = m - 1 ∧ y₂ = m - 1) ∨ (y₁ = m - 1 ∧ y₃ = m - 1) ∨ (y₂ = m - 1 ∧ y₃ = m - 1) := by
    by_contra hc
    push Not at hc
    have hlt_pow : ∀ z : ℕ, z ≤ m - 1 → z ≠ m - 1 → 2 ^ z ≤ 2 ^ (m - 2) := fun z hz hne ↦
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow_m1 : 2 ^ (m - 1) = 2 ^ (m - 2) + 2 ^ (m - 2) := by
      have hm2 : m - 1 = (m - 2) + 1 := by omega
      conv_lhs => rw [hm2, pow_succ]
      ring
    have hpow_m2_pos : 0 < 2 ^ (m - 2) := by positivity
    by_cases h1 : y₁ = m - 1
    · have h2 : y₂ ≠ m - 1 := hc.1 h1
      have h3 : y₃ ≠ m - 1 := hc.2.1 h1
      have hy2' := hlt_pow y₂ hy2_le h2
      have hy3' := hlt_pow y₃ hy3_le h3
      have hy1p : 2 ^ y₁ = 2 ^ (m - 1) := by rw [h1]
      omega
    · by_cases h2 : y₂ = m - 1
      · have h3 : y₃ ≠ m - 1 := hc.2.2 h2
        have hy1' := hlt_pow y₁ hy1_le h1
        have hy3' := hlt_pow y₃ hy3_le h3
        have hy2p : 2 ^ y₂ = 2 ^ (m - 1) := by rw [h2]
        omega
      · have hy1' := hlt_pow y₁ hy1_le h1
        have hy2' := hlt_pow y₂ hy2_le h2
        have hy3' := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hy3_le
        omega
  have finish_pair : ∀ c : ℕ, c ≤ m - 1 → 2 ^ x₁ + 2 ^ x₂ = 2 ^ c →
      v = {m - 1, m - 1, c} →
      ∃ b, 1 ≤ b ∧ b + 1 ≤ m - 1 ∧ u = {m, b, b} ∧ v = {m - 1, m - 1, b + 1} := by
    intro c hc_le hxc hvc
    have hc2 : (({x₁, x₂} : Multiset ℕ).map (2 ^ ·)).sum = 2 ^ c := by
      simpa [Multiset.insert_eq_cons] using hxc
    obtain ⟨b, hpair, hcb⟩ := multiset_pow2_sum_card2 (by simp) hc2
    have hb_in : b ∈ u := by rw [← hu', hue, hpair]; simp
    have hb1 : 1 ≤ b := (hbu b hb_in).1
    refine ⟨b, hb1, by omega, ?_, ?_⟩
    · rw [← hu', hue, hpair]; simp [Multiset.insert_eq_cons]
    · rw [hvc, hcb]
  rcases htwo_max with ⟨hy1m, hy2m⟩ | ⟨hy1m, hy3m⟩ | ⟨hy2m, hy3m⟩
  · refine finish_pair y₃ hy3_le (by rw [hy1m, hy2m] at hv_sum; omega) ?_
    rw [hve, hy1m, hy2m]
  · refine finish_pair y₂ hy2_le (by rw [hy1m, hy3m] at hv_sum; omega) ?_
    rw [hve, hy1m, hy3m]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
  · refine finish_pair y₁ hy1_le (by rw [hy2m, hy3m] at hv_sum; omega) ?_
    rw [hve, hy2m, hy3m]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl

private lemma multiset_pow2_triple_eq_max {s t : Multiset ℕ} {m : ℕ} (hm : 3 ≤ m)
    (hcs : s.card = 3) (hct : t.card = 3)
    (hbs : ∀ x ∈ s, 1 ≤ x ∧ x ≤ m) (hbt : ∀ y ∈ t, 1 ≤ y ∧ y ≤ m)
    (hsum : (s.map (2 ^ ·)).sum = (t.map (2 ^ ·)).sum)
    (hmax : m ∈ s ∨ m ∈ t) :
    (m ∈ s ∧ s = t) ∨
      (∃ b, 1 ≤ b ∧ b + 1 ≤ m - 1 ∧
        ((s = {m, b, b} ∧ t = {m - 1, m - 1, b + 1}) ∨
         (s = {m - 1, m - 1, b + 1} ∧ t = {m, b, b}))) := by
  by_cases hboth : m ∈ s ∧ m ∈ t
  · obtain ⟨hms, hmt⟩ := hboth
    have hs' := Multiset.cons_erase hms
    have ht' := Multiset.cons_erase hmt
    have hcs' : (s.erase m).card = 2 := by
      have := congrArg Multiset.card hs'; simp [hcs] at this; omega
    have hct' : (t.erase m).card = 2 := by
      have := congrArg Multiset.card ht'; simp [hct] at this; omega
    obtain ⟨x₁, hx1⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (s.erase m).card)
    obtain ⟨x₂, heqx⟩ := Multiset.card_eq_one.mp (by
      have := congrArg Multiset.card (Multiset.cons_erase hx1); simp [hcs'] at this; omega :
        ((s.erase m).erase x₁).card = 1)
    have hse : s.erase m = {x₁, x₂} := by
      have := Multiset.cons_erase hx1; rw [heqx] at this
      simpa [Multiset.insert_eq_cons] using this.symm
    obtain ⟨y₁, hy1⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (t.erase m).card)
    obtain ⟨y₂, heqy⟩ := Multiset.card_eq_one.mp (by
      have := congrArg Multiset.card (Multiset.cons_erase hy1); simp [hct'] at this; omega :
        ((t.erase m).erase y₁).card = 1)
    have hte : t.erase m = {y₁, y₂} := by
      have := Multiset.cons_erase hy1; rw [heqy] at this
      simpa [Multiset.insert_eq_cons] using this.symm
    have hsum_sub : 2 ^ x₁ + 2 ^ x₂ = 2 ^ y₁ + 2 ^ y₂ := by
      have h1 : (s.map (2 ^ ·)).sum = 2 ^ m + (2 ^ x₁ + 2 ^ x₂) := by
        conv_lhs => rw [← hs', hse]
        simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
          Multiset.map_singleton, Multiset.sum_singleton]
      have h2 : (t.map (2 ^ ·)).sum = 2 ^ m + (2 ^ y₁ + 2 ^ y₂) := by
        conv_lhs => rw [← ht', hte]
        simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
          Multiset.map_singleton, Multiset.sum_singleton]
      omega
    have heq_pair : ({x₁, x₂} : Multiset ℕ) = {y₁, y₂} := by
      rcases pow2_pair_eq_iff.mp hsum_sub with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    refine Or.inl ⟨hms, ?_⟩
    rw [← hs', ← ht', hse, hte, heq_pair]
  · rcases hmax with hms | hmt
    · have hmt : m ∉ t := fun h ↦ hboth ⟨hms, h⟩
      obtain ⟨b, hb1, hb2, hs_eq, ht_eq⟩ :=
        multiset_pow2_triple_eq_max_one_side hm hcs hct hbs hbt hsum hms hmt
      exact Or.inr ⟨b, hb1, hb2, Or.inl ⟨hs_eq, ht_eq⟩⟩
    · have hms : m ∉ s := fun h ↦ hboth ⟨h, hmt⟩
      obtain ⟨b, hb1, hb2, ht_eq, hs_eq⟩ :=
        multiset_pow2_triple_eq_max_one_side hm hct hcs hbt hbs hsum.symm hmt hms
      exact Or.inr ⟨b, hb1, hb2, Or.inr ⟨hs_eq, ht_eq⟩⟩

/-! ### Step increment and closed form for `(3, 3)` -/

private lemma card_strict_upper_triangle (n : ℕ) :
    2 * (((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
      (fun ab ↦ ab.1 < ab.2)).card + n = n ^ 2 := by
  let D := ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun ab ↦ ab.1 < ab.2)
  let Dgt := ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun ab ↦ ab.2 < ab.1)
  let Deq := ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun ab ↦ ab.1 = ab.2)
  have hpart : (Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n) = D ∪ Dgt ∪ Deq := by
    ext ab
    simp only [D, Dgt, Deq, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases lt_trichotomy ab.1 ab.2 with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨h, hlt⟩)
      · exact Or.inr ⟨h, heq⟩
      · exact Or.inl (Or.inr ⟨h, hgt⟩)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint D Dgt := by
    rw [Finset.disjoint_left]; intro ab h1 h2
    simp only [D, Dgt, Finset.mem_filter] at h1 h2; omega
  have hd2 : Disjoint (D ∪ Dgt) Deq := by
    rw [Finset.disjoint_left]; intro ab h1 h2
    simp only [D, Dgt, Deq, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hswap : Dgt.card = D.card := by
    refine Finset.card_bij (fun ab _ ↦ (ab.2, ab.1))
      (fun ab hab ↦ ?_) (fun ab₁ _ ab₂ _ h ↦ ?_) (fun ba hba ↦ ?_)
    · simp only [D, Dgt, Finset.mem_filter, Finset.mem_product] at hab ⊢
      exact ⟨⟨hab.1.2, hab.1.1⟩, hab.2⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext h2 h1
    · simp only [D, Finset.mem_filter, Finset.mem_product] at hba
      exact ⟨(ba.2, ba.1), by simp [Dgt, hba.1.1, hba.1.2, hba.2], rfl⟩
  have hdiag : Deq.card = n := by
    have hbij : Deq.card = (Finset.Icc 1 n).card := by
      refine Finset.card_bij (fun ab _ ↦ ab.1)
        (fun ab hab ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1)
        (fun ab₁ h1 ab₂ h2 h ↦ ?_)
        (fun a ha ↦ ⟨(a, a), by simp [Deq, ha], rfl⟩)
      simp only [Deq, Finset.mem_filter] at h1 h2
      exact Prod.ext h (by omega)
    rw [hbij, Nat.card_Icc]; omega
  have htot : ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).card = n ^ 2 := by
    rw [Finset.card_product, Nat.card_Icc]
    have hn1 : n + 1 - 1 = n := by omega
    rw [hn1]; ring
  change 2 * D.card + n = n ^ 2
  rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    hswap, hdiag] at htot
  omega

private lemma splitZeroSumCount_erdosFortet_three_three_step {n : ℕ} (hn : 2 ≤ n) :
    (splitZeroSumCount erdosFortetSeq 3 3 (n + 1) : ℤ) -
      splitZeroSumCount erdosFortetSeq 3 3 n =
      18 * (n : ℤ) ^ 2 + 18 * n - 29 := by
  rw [splitZeroSumCount_succ_sub]
  let S := Finset.Icc 1 (n + 1)
  let U₁ := Fintype.piFinset (fun _ : Fin 3 ↦ S) ×ˢ Fintype.piFinset (fun _ : Fin 3 ↦ S)
  let P : (Fin 3 → ℕ) × (Fin 3 → ℕ) → Prop := fun xy ↦
    (∑ i : Fin 3, erdosFortetSeq (xy.1 i) = ∑ j : Fin 3, erdosFortetSeq (xy.2 j)) ∧
      hasMaxPair (n + 1) xy
  let M_eq_all : Finset (Multiset ℕ × Multiset ℕ) :=
    {({n + 1, n + 1, n + 1}, {n + 1, n + 1, n + 1})}
  let M_eq_two : Finset (Multiset ℕ × Multiset ℕ) :=
    (Finset.Icc 1 n).image (fun a ↦ ({n + 1, n + 1, a}, {n + 1, n + 1, a}))
  let M_eq_one_same : Finset (Multiset ℕ × Multiset ℕ) :=
    (Finset.Icc 1 n).image (fun a ↦ ({n + 1, a, a}, {n + 1, a, a}))
  let M_eq_one_diff : Finset (Multiset ℕ × Multiset ℕ) :=
    (((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun ab ↦ ab.1 < ab.2)).image
      (fun ab ↦ ({n + 1, ab.1, ab.2}, {n + 1, ab.1, ab.2}))
  let M_disj_l : Finset (Multiset ℕ × Multiset ℕ) :=
    (Finset.Icc 1 (n - 1)).image (fun b ↦ ({n + 1, b, b}, {n, n, b + 1}))
  let M_disj_r : Finset (Multiset ℕ × Multiset ℕ) :=
    (Finset.Icc 1 (n - 1)).image (fun b ↦ ({n, n, b + 1}, {n + 1, b, b}))
  let M := M_eq_all ∪ M_eq_two ∪ M_eq_one_same ∪ M_eq_one_diff ∪ M_disj_l ∪ M_disj_r
  have hM : ∀ xy ∈ U₁, P xy ↔ (tupleMultiset xy.1, tupleMultiset xy.2) ∈ M := by
    intro xy hxy
    simp only [U₁, S, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc] at hxy
    have hsum_iff :
        (∑ i : Fin 3, erdosFortetSeq (xy.1 i) = ∑ j : Fin 3, erdosFortetSeq (xy.2 j)) ↔
          ((tupleMultiset xy.1).map (2 ^ ·)).sum = ((tupleMultiset xy.2).map (2 ^ ·)).sum := by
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
      rcases multiset_pow2_triple_eq_max (by omega) (tupleMultiset_card _) (tupleMultiset_card _)
        hbs hbt hsum hmax with ⟨hm_in, hst⟩ | ⟨b, hb1, hb2, hdisj⟩
      · rw [← hst]
        have hs' := Multiset.cons_erase hm_in
        have hc2 : ((tupleMultiset xy.1).erase (n + 1)).card = 2 := by
          have := congrArg Multiset.card hs'; simp [tupleMultiset_card] at this; omega
        obtain ⟨u, hu⟩ := Multiset.card_pos_iff_exists_mem.mp
          (by omega : 0 < ((tupleMultiset xy.1).erase (n + 1)).card)
        obtain ⟨v, hv⟩ := Multiset.card_eq_one.mp (by
          have := congrArg Multiset.card (Multiset.cons_erase hu); simp [hc2] at this; omega :
            (((tupleMultiset xy.1).erase (n + 1)).erase u).card = 1)
        have hpair : (tupleMultiset xy.1).erase (n + 1) = {u, v} := by
          have := Multiset.cons_erase hu; rw [hv] at this
          simpa [Multiset.insert_eq_cons] using this.symm
        have htx : tupleMultiset xy.1 = {n + 1, u, v} := by
          conv_lhs => rw [← hs', hpair]
          simp [Multiset.insert_eq_cons]
        have hu_mem : u ∈ tupleMultiset xy.1 := by rw [htx]; simp
        have hv_mem : v ∈ tupleMultiset xy.1 := by rw [htx]; simp
        have hu_bd := hbs u hu_mem
        have hv_bd := hbs v hv_mem
        rw [htx]
        by_cases huv_max : u = n + 1 ∨ v = n + 1
        · rcases huv_max with rfl | rfl
          · by_cases hv_max : v = n + 1
            · subst hv_max
              simp [M, M_eq_all]
            · have hv_le : v ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hv_bd.1, by omega⟩
              have hmem_m :
                  (({n + 1, n + 1, v}, {n + 1, n + 1, v}) : Multiset ℕ × Multiset ℕ) ∈ M_eq_two :=
                Finset.mem_image.mpr ⟨v, hv_le, rfl⟩
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_union_right _ hmem_m))))
          · by_cases hu_max : u = n + 1
            · subst hu_max
              simp [M, M_eq_all]
            · have hu_le : u ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hu_bd.1, by omega⟩
              have heq_m : ({n + 1, u, n + 1} : Multiset ℕ) = {n + 1, n + 1, u} := by
                simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
              rw [heq_m]
              have hmem_m :
                  (({n + 1, n + 1, u}, {n + 1, n + 1, u}) : Multiset ℕ × Multiset ℕ) ∈ M_eq_two :=
                Finset.mem_image.mpr ⟨u, hu_le, rfl⟩
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_union_right _ hmem_m))))
        · push Not at huv_max
          have hu_le : u ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hu_bd.1, by omega⟩
          have hv_le : v ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hv_bd.1, by omega⟩
          rcases lt_trichotomy u v with hlt | rfl | hgt
          · have hmem_m :
                (({n + 1, u, v}, {n + 1, u, v}) : Multiset ℕ × Multiset ℕ) ∈ M_eq_one_diff :=
              Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hu_le, hv_le⟩, hlt⟩, rfl⟩
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ hmem_m))
          · have hmem_m :
                (({n + 1, u, u}, {n + 1, u, u}) : Multiset ℕ × Multiset ℕ) ∈ M_eq_one_same :=
              Finset.mem_image.mpr ⟨u, hu_le, rfl⟩
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ hmem_m)))
          · have heq_m : ({n + 1, u, v} : Multiset ℕ) = {n + 1, v, u} := by
              simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
            rw [heq_m]
            have hmem_m :
                (({n + 1, v, u}, {n + 1, v, u}) : Multiset ℕ × Multiset ℕ) ∈ M_eq_one_diff :=
              Finset.mem_image.mpr ⟨(v, u), Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hv_le, hu_le⟩, hgt⟩, rfl⟩
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ hmem_m))
      · have hb_mem : b ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨hb1, by omega⟩
        rcases hdisj with ⟨hs_eq, ht_eq⟩ | ⟨hs_eq, ht_eq⟩
        · rw [hs_eq, ht_eq]
          have hmem_m : (({n + 1, b, b}, {n, n, b + 1}) : Multiset ℕ × Multiset ℕ) ∈ M_disj_l :=
            Finset.mem_image.mpr ⟨b, hb_mem, rfl⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem_m)
        · rw [hs_eq, ht_eq]
          have hmem_m : (({n, n, b + 1}, {n + 1, b, b}) : Multiset ℕ × Multiset ℕ) ∈ M_disj_r :=
            Finset.mem_image.mpr ⟨b, hb_mem, rfl⟩
          exact Finset.mem_union_right _ hmem_m
    · intro hmem
      simp only [M, M_eq_all, M_eq_two, M_eq_one_same, M_eq_one_diff, M_disj_l, M_disj_r,
        Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Prod.mk.injEq] at hmem
      rcases hmem with (((((⟨hx, hy⟩ | ⟨a, _, hx, hy⟩) | ⟨a, _, hx, hy⟩) |
          ⟨⟨a, b⟩, _, hx, hy⟩) | ⟨b, hb, hx, hy⟩) | ⟨b, hb, hx, hy⟩)
      · rw [hx, hy]; simp
      · rw [← hx, ← hy]; simp
      · rw [← hx, ← hy]; simp
      · rw [← hx, ← hy]; simp
      · rw [← hx, ← hy]
        refine ⟨?_, Or.inl (by simp)⟩
        simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
          Multiset.map_singleton, Multiset.sum_singleton]
        have h1 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
        have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ]; ring
        omega
      · rw [← hx, ← hy]
        refine ⟨?_, Or.inr (by simp)⟩
        simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
          Multiset.map_singleton, Multiset.sum_singleton]
        have h1 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
        have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ]; ring
        omega
  have hcard := card_filter_eq_sum_orderedCount M hM
  change ((U₁.filter P).card : ℤ) = _
  rw [hcard]
  have hdisj_12 : Disjoint M_eq_all M_eq_two := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [M_eq_all, Finset.mem_singleton] at hm1
    simp only [M_eq_two, Finset.mem_image, Finset.mem_Icc] at hm2
    obtain ⟨a, ha, hm2⟩ := hm2
    have h := congrArg (fun p ↦ p.1.count (n + 1)) (hm1.symm.trans hm2.symm)
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at h
    split_ifs at h <;> omega
  have hdisj_12_3 : Disjoint (M_eq_all ∪ M_eq_two) M_eq_one_same := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [M_eq_one_same, Finset.mem_image, Finset.mem_Icc] at hm2
    obtain ⟨a, ha, rfl⟩ := hm2
    have hc1 : ({n + 1, a, a} : Multiset ℕ).count (n + 1) = 1 := by
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
      split_ifs <;> omega
    simp only [Finset.mem_union, M_eq_all, M_eq_two, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_Icc] at hm1
    rcases hm1 with h1 | ⟨b, hb, h2⟩
    · have hc3 : ({n + 1, a, a} : Multiset ℕ).count (n + 1) = 3 := by
        rw [(Prod.mk.inj h1).1]; simp [Multiset.insert_eq_cons]
      omega
    · have hc2 : ({n + 1, a, a} : Multiset ℕ).count (n + 1) = 2 := by
        rw [← (Prod.mk.inj h2).1]
        simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
        split_ifs <;> omega
      omega
  have hdisj_123_4 : Disjoint (M_eq_all ∪ M_eq_two ∪ M_eq_one_same) M_eq_one_diff := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [M_eq_one_diff, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hm2
    obtain ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩ := hm2
    have hc1 : ({n + 1, a, b} : Multiset ℕ).count (n + 1) = 1 := by
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
      split_ifs <;> omega
    simp only [Finset.mem_union, M_eq_all, M_eq_two, M_eq_one_same, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_Icc] at hm1
    rcases hm1 with (h1 | ⟨c, hc, h2⟩) | ⟨c, hc, h3⟩
    · have hc3 : ({n + 1, a, b} : Multiset ℕ).count (n + 1) = 3 := by
        rw [(Prod.mk.inj h1).1]; simp [Multiset.insert_eq_cons]
      omega
    · have hc2 : ({n + 1, a, b} : Multiset ℕ).count (n + 1) = 2 := by
        rw [← (Prod.mk.inj h2).1]
        simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
        split_ifs <;> omega
      omega
    · have hca : ({n + 1, a, b} : Multiset ℕ).count a = 1 := by
        simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
        split_ifs <;> omega
      have hmem : a ∈ ({n + 1, c, c} : Multiset ℕ) := by
        rw [(Prod.mk.inj h3).1]; simp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
      have hac : a = c := by omega
      subst hac
      have hca2 : ({n + 1, a, b} : Multiset ℕ).count a = 2 := by
        rw [← (Prod.mk.inj h3).1]
        simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
        split_ifs <;> omega
      omega
  have hdisj_1234_5 :
      Disjoint (M_eq_all ∪ M_eq_two ∪ M_eq_one_same ∪ M_eq_one_diff) M_disj_l := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [M_disj_l, Finset.mem_image, Finset.mem_Icc] at hm2
    obtain ⟨b, hb, rfl⟩ := hm2
    have hnot : n + 1 ∉ ({n, n, b + 1} : Multiset ℕ) := by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]; omega
    simp only [Finset.mem_union, M_eq_all, M_eq_two, M_eq_one_same, M_eq_one_diff,
      Finset.mem_singleton, Finset.mem_image] at hm1
    rcases hm1 with ((h1 | ⟨c, _, h2⟩) | ⟨c, _, h3⟩) | ⟨⟨c, d⟩, _, h4⟩
    · exact hnot (by rw [(Prod.mk.inj h1).2]; simp)
    · exact hnot (by rw [← (Prod.mk.inj h2).2]; simp)
    · exact hnot (by rw [← (Prod.mk.inj h3).2]; simp)
    · exact hnot (by rw [← (Prod.mk.inj h4).2]; simp)
  have hdisj_12345_6 :
      Disjoint (M_eq_all ∪ M_eq_two ∪ M_eq_one_same ∪ M_eq_one_diff ∪ M_disj_l) M_disj_r := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [M_disj_r, Finset.mem_image, Finset.mem_Icc] at hm2
    obtain ⟨b, hb, rfl⟩ := hm2
    have hnot : n + 1 ∉ ({n, n, b + 1} : Multiset ℕ) := by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]; omega
    simp only [Finset.mem_union, M_eq_all, M_eq_two, M_eq_one_same, M_eq_one_diff, M_disj_l,
      Finset.mem_singleton, Finset.mem_image] at hm1
    rcases hm1 with (((h1 | ⟨c, _, h2⟩) | ⟨c, _, h3⟩) | ⟨⟨c, d⟩, _, h4⟩) | ⟨c, _, h5⟩
    · exact hnot (by rw [(Prod.mk.inj h1).1]; simp)
    · exact hnot (by rw [← (Prod.mk.inj h2).1]; simp)
    · exact hnot (by rw [← (Prod.mk.inj h3).1]; simp)
    · exact hnot (by rw [← (Prod.mk.inj h4).1]; simp)
    · exact hnot (by rw [← (Prod.mk.inj h5).1]; simp)
  have hsum_split :
      ∑ m ∈ M, orderedCount S 3 m.1 * orderedCount S 3 m.2 =
        (∑ m ∈ M_eq_all, orderedCount S 3 m.1 * orderedCount S 3 m.2) +
        (∑ m ∈ M_eq_two, orderedCount S 3 m.1 * orderedCount S 3 m.2) +
        (∑ m ∈ M_eq_one_same, orderedCount S 3 m.1 * orderedCount S 3 m.2) +
        (∑ m ∈ M_eq_one_diff, orderedCount S 3 m.1 * orderedCount S 3 m.2) +
        (∑ m ∈ M_disj_l, orderedCount S 3 m.1 * orderedCount S 3 m.2) +
        (∑ m ∈ M_disj_r, orderedCount S 3 m.1 * orderedCount S 3 m.2) := by
    dsimp only [M]
    rw [Finset.sum_union hdisj_12345_6, Finset.sum_union hdisj_1234_5,
      Finset.sum_union hdisj_123_4, Finset.sum_union hdisj_12_3, Finset.sum_union hdisj_12]
  rw [hsum_split]
  have hn1S : n + 1 ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hnS : n ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hs1 : ∑ m ∈ M_eq_all, orderedCount S 3 m.1 * orderedCount S 3 m.2 = 1 := by
    simp only [M_eq_all, Finset.sum_singleton]
    rw [orderedCount_triple_all_eq hn1S]
  have hs2 : ∑ m ∈ M_eq_two, orderedCount S 3 m.1 * orderedCount S 3 m.2 = 9 * n := by
    have hinj : Set.InjOn (fun a ↦ (({n + 1, n + 1, a}, {n + 1, n + 1, a}) :
        Multiset ℕ × Multiset ℕ)) (Finset.Icc 1 n) := by
      intro a ha b hb h
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
      have hc := congrArg (fun p ↦ p.1.count a) h
      by_contra hne
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at hc
      split_ifs at hc <;> omega
    rw [Finset.sum_image hinj]
    have hconst : ∀ a ∈ Finset.Icc 1 n,
        orderedCount S 3 {n + 1, n + 1, a} * orderedCount S 3 {n + 1, n + 1, a} = 9 := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      have haS : a ∈ S := Finset.mem_Icc.mpr ⟨ha.1, by omega⟩
      rw [orderedCount_triple_two_eq hn1S haS (by omega)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    omega
  have hs3 : ∑ m ∈ M_eq_one_same, orderedCount S 3 m.1 * orderedCount S 3 m.2 = 9 * n := by
    have hinj : Set.InjOn (fun a ↦ (({n + 1, a, a}, {n + 1, a, a}) :
        Multiset ℕ × Multiset ℕ)) (Finset.Icc 1 n) := by
      intro a ha b hb h
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
      have hc := congrArg (fun p ↦ p.1.count a) h
      by_contra hne
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at hc
      split_ifs at hc <;> omega
    rw [Finset.sum_image hinj]
    have hconst : ∀ a ∈ Finset.Icc 1 n,
        orderedCount S 3 {n + 1, a, a} * orderedCount S 3 {n + 1, a, a} = 9 := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      have haS : a ∈ S := Finset.mem_Icc.mpr ⟨ha.1, by omega⟩
      have heq_m : ({n + 1, a, a} : Multiset ℕ) = {a, a, n + 1} := by
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
      rw [heq_m, orderedCount_triple_two_eq haS hn1S (by omega)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    omega
  have hs4 : (∑ m ∈ M_eq_one_diff, orderedCount S 3 m.1 * orderedCount S 3 m.2 : ℤ) =
      18 * (n : ℤ) * (n - 1) := by
    let D := ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun ab ↦ ab.1 < ab.2)
    have hinj : Set.InjOn (fun ab : ℕ × ℕ ↦ (({n + 1, ab.1, ab.2}, {n + 1, ab.1, ab.2}) :
        Multiset ℕ × Multiset ℕ)) D := by
      intro ab₁ h₁ ab₂ h₂ h
      simp only [D, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product,
        Finset.mem_Icc] at h₁ h₂
      have hm1 : ab₁.1 ∈ ({n + 1, ab₂.1, ab₂.2} : Multiset ℕ) := by
        rw [← (Prod.mk.inj h).1]; simp
      have hm2 : ab₁.2 ∈ ({n + 1, ab₂.1, ab₂.2} : Multiset ℕ) := by
        rw [← (Prod.mk.inj h).1]; simp
      have hm3 : ab₂.1 ∈ ({n + 1, ab₁.1, ab₁.2} : Multiset ℕ) := by
        rw [(Prod.mk.inj h).1]; simp
      have hm4 : ab₂.2 ∈ ({n + 1, ab₁.1, ab₁.2} : Multiset ℕ) := by
        rw [(Prod.mk.inj h).1]; simp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
        at hm1 hm2 hm3 hm4
      exact Prod.ext (by omega) (by omega)
    have himg : ∑ m ∈ M_eq_one_diff, orderedCount S 3 m.1 * orderedCount S 3 m.2 =
        ∑ ab ∈ D, orderedCount S 3 {n + 1, ab.1, ab.2} * orderedCount S 3 {n + 1, ab.1, ab.2} := by
      change ∑ m ∈ D.image _, _ = _
      exact Finset.sum_image hinj
    have hconst : ∀ ab ∈ D,
        orderedCount S 3 {n + 1, ab.1, ab.2} * orderedCount S 3 {n + 1, ab.1, ab.2} = 36 := by
      intro ab hab
      simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
      have haS : ab.1 ∈ S := Finset.mem_Icc.mpr ⟨hab.1.1.1, by omega⟩
      have hbS : ab.2 ∈ S := Finset.mem_Icc.mpr ⟨hab.1.2.1, by omega⟩
      rw [orderedCount_triple_distinct hn1S haS hbS (by omega) (by omega) (by omega)]
    have himg' : (∑ m ∈ M_eq_one_diff, orderedCount S 3 m.1 * orderedCount S 3 m.2 : ℤ) =
        ((∑ ab ∈ D, orderedCount S 3 {n + 1, ab.1, ab.2} *
          orderedCount S 3 {n + 1, ab.1, ab.2} : ℕ) : ℤ) := by
      exact_mod_cast himg
    rw [himg']
    have hsumD : ∑ ab ∈ D, orderedCount S 3 {n + 1, ab.1, ab.2} *
        orderedCount S 3 {n + 1, ab.1, ab.2} = D.card * 36 := by
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    rw [hsumD]
    have hDcard : 2 * D.card + n = n ^ 2 := card_strict_upper_triangle n
    have hD_int : 2 * (D.card : ℤ) = (n : ℤ) ^ 2 - n := by
      have : (2 * D.card + n : ℤ) = ((n ^ 2 : ℕ) : ℤ) := by exact_mod_cast hDcard
      push_cast at this
      linarith
    push_cast
    linarith
  have hs5_val : ∀ b ∈ Finset.Icc 1 (n - 1),
      orderedCount S 3 {n + 1, b, b} * orderedCount S 3 {n, n, b + 1} =
        if b = n - 1 then 3 else 9 := by
    intro b hb
    rw [Finset.mem_Icc] at hb
    have hbS : b ∈ S := Finset.mem_Icc.mpr ⟨hb.1, by omega⟩
    have hb1S : b + 1 ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have heq_b : ({n + 1, b, b} : Multiset ℕ) = {b, b, n + 1} := by
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    rw [heq_b, orderedCount_triple_two_eq hbS hn1S (by omega)]
    split_ifs with hbn
    · have hbn1 : b + 1 = n := by omega
      rw [hbn1, orderedCount_triple_all_eq hnS]
    · rw [orderedCount_triple_two_eq hnS hb1S (by omega)]
  have hinj_disj_l : Set.InjOn (fun b ↦ (({n + 1, b, b}, {n, n, b + 1}) :
      Multiset ℕ × Multiset ℕ)) (Finset.Icc 1 (n - 1)) := by
    intro a ha b hb h
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    have hc := congrArg (fun p ↦ p.1.count a) h
    by_contra hne
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at hc
    split_ifs at hc <;> omega
  have hs5 : (∑ m ∈ M_disj_l, orderedCount S 3 m.1 * orderedCount S 3 m.2 : ℤ) =
      9 * (n : ℤ) - 15 := by
    have himg : ∑ m ∈ M_disj_l, orderedCount S 3 m.1 * orderedCount S 3 m.2 =
        ∑ b ∈ Finset.Icc 1 (n - 1),
          orderedCount S 3 {n + 1, b, b} * orderedCount S 3 {n, n, b + 1} := by
      change ∑ m ∈ (Finset.Icc 1 (n - 1)).image _, _ = _
      exact Finset.sum_image hinj_disj_l
    have himg' : (∑ m ∈ M_disj_l, orderedCount S 3 m.1 * orderedCount S 3 m.2 : ℤ) =
        ((∑ b ∈ Finset.Icc 1 (n - 1),
          orderedCount S 3 {n + 1, b, b} * orderedCount S 3 {n, n, b + 1} : ℕ) : ℤ) := by
      exact_mod_cast himg
    rw [himg']
    have hsplit : Finset.Icc 1 (n - 1) = insert (n - 1) (Finset.Icc 1 (n - 2)) := by
      ext b; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hrest : ∀ b ∈ Finset.Icc 1 (n - 2), (if b = n - 1 then 3 else 9) = 9 := by
      intro b hb; rw [Finset.mem_Icc] at hb; rw [ite_eq_right_iff]; intro h; omega
    have hnat : ∑ b ∈ Finset.Icc 1 (n - 1),
        orderedCount S 3 {n + 1, b, b} * orderedCount S 3 {n, n, b + 1} = 3 + (n - 2) * 9 := by
      rw [Finset.sum_congr rfl hs5_val, hsplit, Finset.sum_insert (by simp; omega),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        Finset.sum_congr rfl hrest, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      have : n + 1 - 2 - 1 = n - 2 := by omega
      omega
    rw [hnat]
    push_cast
    have : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    rw [this]
    ring
  have hs6 : (∑ m ∈ M_disj_r, orderedCount S 3 m.1 * orderedCount S 3 m.2 : ℤ) =
      9 * (n : ℤ) - 15 := by
    have hswap : ∑ m ∈ M_disj_r, orderedCount S 3 m.1 * orderedCount S 3 m.2 =
        ∑ m ∈ M_disj_l, orderedCount S 3 m.1 * orderedCount S 3 m.2 := by
      refine Finset.sum_bij (fun m _ ↦ (m.2, m.1))
        (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ ?_) (fun m hm ↦ ?_) (fun m _ ↦ Nat.mul_comm _ _)
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_image.mpr ⟨b, hb, rfl⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext h2 h1
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hm
        exact ⟨({n, n, b + 1}, {n + 1, b, b}), Finset.mem_image.mpr ⟨b, hb, rfl⟩, rfl⟩
    have hcast : (∑ m ∈ M_disj_r, orderedCount S 3 m.1 * orderedCount S 3 m.2 : ℤ) =
        ((∑ m ∈ M_disj_l, orderedCount S 3 m.1 * orderedCount S 3 m.2 : ℕ) : ℤ) := by
      exact_mod_cast hswap
    push_cast at hcast
    rw [hcast, hs5]
  push_cast [hs1, hs2, hs3]
  rw [hs4, hs5, hs6]
  ring

private lemma splitZeroSumCount_erdosFortet_three_three_two :
    splitZeroSumCount erdosFortetSeq 3 3 2 = 20 := by
  rw [splitZeroSumCount_def]
  let S2 : Finset ℕ := Finset.Icc 1 2
  have hS2 : S2 = {1, 2} := by decide
  let L2 : List (Multiset ℕ × Multiset ℕ) :=
    [({1, 1, 1}, {1, 1, 1}), ({1, 1, 2}, {1, 1, 2}),
     ({2, 2, 1}, {2, 2, 1}), ({2, 2, 2}, {2, 2, 2})]
  have hM2 : ∀ xy ∈ Fintype.piFinset (fun _ : Fin 3 ↦ S2) ×ˢ
      Fintype.piFinset (fun _ : Fin 3 ↦ S2),
      (∑ i : Fin 3, erdosFortetSeq (xy.1 i) = ∑ j : Fin 3, erdosFortetSeq (xy.2 j)) ↔
        (tupleMultiset xy.1, tupleMultiset xy.2) ∈ L2.toFinset := by
    intro xy hxy
    simp only [Finset.mem_product, Fintype.mem_piFinset, hS2, Finset.mem_insert,
      Finset.mem_singleton] at hxy
    have classify3 : ∀ f : Fin 3 → ℕ, (∀ i, f i = 1 ∨ f i = 2) →
        (tupleMultiset f = {1, 1, 1} ∧ ∑ i, erdosFortetSeq (f i) = 9) ∨
        (tupleMultiset f = {1, 1, 2} ∧ ∑ i, erdosFortetSeq (f i) = 11) ∨
        (tupleMultiset f = {2, 2, 1} ∧ ∑ i, erdosFortetSeq (f i) = 13) ∨
        (tupleMultiset f = {2, 2, 2} ∧ ∑ i, erdosFortetSeq (f i) = 15) := by
      intro f hf
      have htm : tupleMultiset f = {f 0, f 1, f 2} := by
        rw [tupleMultiset_cons, tupleMultiset_cons, tupleMultiset_fin1]
        rfl
      rw [Fin.sum_univ_three, htm]
      rcases hf 0 with h0 | h0 <;> rcases hf 1 with h1 | h1 <;> rcases hf 2 with h2 | h2 <;>
        rw [h0, h1, h2]
      · exact Or.inl ⟨rfl, by decide⟩
      · exact Or.inr (Or.inl ⟨rfl, by decide⟩)
      · exact Or.inr (Or.inl
          ⟨by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl, by decide⟩)
      · exact Or.inr (Or.inr (Or.inl
          ⟨by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl, by decide⟩))
      · exact Or.inr (Or.inl
          ⟨by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl, by decide⟩)
      · exact Or.inr (Or.inr (Or.inl
          ⟨by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl, by decide⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, by decide⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩))
    have ne_cnt : ∀ {u v : Multiset ℕ}, u = v → u.count 1 ≠ v.count 1 → False :=
      fun heq h ↦ h (heq ▸ rfl)
    rcases classify3 xy.1 hxy.1 with ⟨hx, hsx⟩ | ⟨hx, hsx⟩ | ⟨hx, hsx⟩ | ⟨hx, hsx⟩ <;>
      rcases classify3 xy.2 hxy.2 with ⟨hy, hsy⟩ | ⟨hy, hsy⟩ | ⟨hy, hsy⟩ | ⟨hy, hsy⟩ <;>
      · rw [hsx, hsy, hx, hy]
        simp only [L2, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq]
        first
        | exact iff_of_true (by decide) (by tauto)
        | exact iff_of_false (by decide) (by
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
            first
            | exact ne_cnt h1 (by simp)
            | exact ne_cnt h2 (by simp))
  rw [card_filter_eq_sum_orderedCount L2.toFinset hM2]
  have hnodup : L2.Nodup := by
    have ne_cnt : ∀ {u v : Multiset ℕ}, u = v → u.count 1 ≠ v.count 1 → False :=
      fun heq h ↦ h (heq ▸ rfl)
    simp only [L2, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      not_or]
    refine ⟨⟨fun ⟨h, _⟩ ↦ ne_cnt h (by simp), fun ⟨h, _⟩ ↦ ne_cnt h (by simp),
      fun ⟨h, _⟩ ↦ ne_cnt h (by simp)⟩,
      ⟨fun ⟨h, _⟩ ↦ ne_cnt h (by simp), fun ⟨h, _⟩ ↦ ne_cnt h (by simp)⟩,
      fun ⟨h, _⟩ ↦ ne_cnt h (by simp), ⟨not_false, List.nodup_nil⟩⟩
  rw [List.sum_toFinset _ hnodup]
  have h1S : 1 ∈ S2 := by decide
  have h2S : 2 ∈ S2 := by decide
  simp only [L2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    orderedCount_triple_all_eq h1S, orderedCount_triple_all_eq h2S,
    orderedCount_triple_two_eq h1S h2S (by decide),
    orderedCount_triple_two_eq h2S h1S (by decide)]
  norm_num

/-- For every $n \ge 2$, the balanced `(3, 3)`-split zero-sum count for $a_k = 2^k + 1$ on
$\{1, \dots, n\}$ is $6 n^3 - 35 n + 42$. -/
theorem splitZeroSumCount_erdosFortet_three_three {n : ℕ} (hn : 2 ≤ n) :
    (splitZeroSumCount erdosFortetSeq 3 3 n : ℤ) = 6 * (n : ℤ) ^ 3 - 35 * n + 42 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [splitZeroSumCount_erdosFortet_three_three_two]
    norm_num
  | succ k hk ih =>
    have hstep := splitZeroSumCount_erdosFortet_three_three_step hk
    push_cast at ih hstep ⊢
    linarith

end Papers.arxiv_2512_15501
