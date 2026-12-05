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

import Mathlib.Tactic.NormNum

/-!
# Erdős–Fortet Sequence: Power-of-2 Multisets of Cards 5–6 and `(5, 1)` Split

This module extends the power-of-2 multiset classification engine to cardinalities $5$ and $6$ and
proves the exact sporadic count `splitZeroSumCount erdosFortetSeq 5 1 n = 295` for all $n \ge 7$.

## Main declarations

- `Papers.arxiv_2512_15501.multiset_pow2_sum_card5`: complete classification of
  5-element multisets whose powers of $2$ sum to $2^M$.
- `Papers.arxiv_2512_15501.splitZeroSumCount_erdosFortet_five_one`: exact `(5, 1)`-split
  zero-sum count $295$ for $n \ge 7$.

## Source correspondence

Formalizes the `(5, 1)` sporadic Diophantine case (`six_sporadic_a`, `six_sporadic_b`) in
Section 4 of `Cumulants.tex` (`arXiv:2512.15501v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_15501

open scoped BigOperators

/-- Classification of 5-element multisets `s` satisfying `∑ x ∈ s, 2^x = 2^M`. -/
lemma multiset_pow2_sum_card5 {s : Multiset ℕ} {M : ℕ}
    (hc : s.card = 5) (hsum : (s.map (2 ^ ·)).sum = 2 ^ M) :
    ∃ a, (s = {a + 1, a + 1, a + 1, a, a} ∧ M = a + 3) ∨
      (s = {a + 2, a, a, a, a} ∧ M = a + 3) ∨
      (s = {a + 3, a + 2, a + 1, a, a} ∧ M = a + 4) := by
  obtain ⟨a, u, hle, hs, hsum'⟩ := multiset_pow2_sum_eq_pow2_step (by omega) hsum
  obtain ⟨b, ⟨hb, hM⟩ | ⟨hb, hM⟩⟩ :=
    multiset_pow2_sum_card4 (card_cons_of_double_cons hc hs) hsum'
  · have hmem : a + 1 ∈ ({b, b, b, b} : Multiset ℕ) := hb ▸ Multiset.mem_cons_self _ _
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    have hba : b = a + 1 := by omega
    subst hba
    refine ⟨a, Or.inl ⟨multiset_of_merge hs hb ?_, by omega⟩⟩
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
  · have hb_ge : a ≤ b := le_of_mem_cons_ge hle (by rw [hb]; simp)
    have hmem : a + 1 ∈ ({b + 2, b + 1, b, b} : Multiset ℕ) := hb ▸ Multiset.mem_cons_self _ _
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    have hcases : b = a ∨ b = a + 1 := by omega
    rcases hcases with hba | rfl
    · rw [hba] at hb hM
      refine ⟨a, Or.inr (Or.inl ⟨multiset_of_merge hs hb ?_, by omega⟩)⟩
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    · refine ⟨a, Or.inr (Or.inr ⟨multiset_of_merge hs hb ?_, by omega⟩)⟩
      simp only [add_assoc, Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl

private lemma multiset_pow2_sum_card6 {s : Multiset ℕ} {M : ℕ}
    (hc : s.card = 6) (hsum : (s.map (2 ^ ·)).sum = 2 ^ M) :
    ∃ a, (s = {a + 1, a + 1, a, a, a, a} ∧ M = a + 3) ∨
      (s = {a + 2, a + 2, a + 2, a + 1, a, a} ∧ M = a + 4) ∨
      (s = {a + 3, a + 1, a + 1, a + 1, a, a} ∧ M = a + 4) ∨
      (s = {a + 3, a + 2, a, a, a, a} ∧ M = a + 4) ∨
      (s = {a + 4, a + 3, a + 2, a + 1, a, a} ∧ M = a + 5) := by
  obtain ⟨a, u, hle, hs, hsum'⟩ := multiset_pow2_sum_eq_pow2_step (by omega) hsum
  obtain ⟨b, ⟨hb, hM⟩ | ⟨hb, hM⟩ | ⟨hb, hM⟩⟩ :=
    multiset_pow2_sum_card5 (card_cons_of_double_cons hc hs) hsum'
  · have hb_ge : a ≤ b := le_of_mem_cons_ge hle (by rw [hb]; simp)
    have hmem : a + 1 ∈ ({b + 1, b + 1, b + 1, b, b} : Multiset ℕ) :=
      hb ▸ Multiset.mem_cons_self _ _
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    have hcases : b = a ∨ b = a + 1 := by omega
    rcases hcases with hba | rfl
    · rw [hba] at hb hM
      refine ⟨a, Or.inl ⟨multiset_of_merge hs hb ?_, by omega⟩⟩
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    · refine ⟨a, Or.inr (Or.inl ⟨multiset_of_merge hs hb ?_, by omega⟩)⟩
      simp only [add_assoc, Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
  · have hb_ge : a ≤ b := le_of_mem_cons_ge hle (by rw [hb]; simp)
    have hmem : a + 1 ∈ ({b + 2, b, b, b, b} : Multiset ℕ) :=
      hb ▸ Multiset.mem_cons_self _ _
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    have hba : b = a + 1 := by omega
    subst hba
    refine ⟨a, Or.inr (Or.inr (Or.inl ⟨multiset_of_merge hs hb ?_, by omega⟩))⟩
    simp only [add_assoc, Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
  · have hb_ge : a ≤ b := le_of_mem_cons_ge hle (by rw [hb]; simp)
    have hmem : a + 1 ∈ ({b + 3, b + 2, b + 1, b, b} : Multiset ℕ) :=
      hb ▸ Multiset.mem_cons_self _ _
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    have hcases : b = a ∨ b = a + 1 := by omega
    rcases hcases with hba | rfl
    · rw [hba] at hb hM
      refine ⟨a, Or.inr (Or.inr (Or.inr (Or.inl ⟨multiset_of_merge hs hb ?_, by omega⟩)))⟩
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
    · refine ⟨a, Or.inr (Or.inr (Or.inr (Or.inr ⟨multiset_of_merge hs hb ?_, by omega⟩)))⟩
      simp only [add_assoc, Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl

private lemma orderedCount_five_distinct {S : Finset ℕ} {a b c d e : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    orderedCount S 5 {a, b, c, d, e} = 120 := by
  refine orderedCount_eq_of_prod 1
    (fun x hx ↦ by simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by simp) ?_ (by decide) (by decide)
  have htf : ({a, b, c, d, e} : Multiset ℕ).toFinset = {a, b, c, d, e} := by ext x; simp
  rw [htf, Finset.prod_insert (by simp [hab, hac, had, hae]),
    Finset.prod_insert (by simp [hbc, hbd, hbe]),
    Finset.prod_insert (by simp [hcd, hce]), Finset.prod_pair hde]
  have hca : ({a, b, c, d, e} : Multiset ℕ).count a = 1 := by
    simp [Multiset.insert_eq_cons, hab, hac, had, hae]
  have hcb : ({a, b, c, d, e} : Multiset ℕ).count b = 1 := by
    simp [Multiset.insert_eq_cons, hab.symm, hbc, hbd, hbe]
  have hcc : ({a, b, c, d, e} : Multiset ℕ).count c = 1 := by
    simp [Multiset.insert_eq_cons, hac.symm, hbc.symm, hcd, hce]
  have hcd' : ({a, b, c, d, e} : Multiset ℕ).count d = 1 := by
    simp [Multiset.insert_eq_cons, had.symm, hbd.symm, hcd.symm, hde]
  have hce' : ({a, b, c, d, e} : Multiset ℕ).count e = 1 := by
    simp [Multiset.insert_eq_cons, hae.symm, hbe.symm, hce.symm, hde.symm]
  rw [hca, hcb, hcc, hcd', hce']; decide

private lemma orderedCount_five_two_one_one_one {S : Finset ℕ} {a b c d : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    orderedCount S 5 {a, a, b, c, d} = 60 := by
  refine orderedCount_eq_of_prod 2
    (fun x hx ↦ by simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by simp) ?_ (by decide) (by decide)
  have htf : ({a, a, b, c, d} : Multiset ℕ).toFinset = {a, b, c, d} := by ext x; simp
  rw [htf, Finset.prod_insert (by simp [hab, hac, had]),
    Finset.prod_insert (by simp [hbc, hbd]), Finset.prod_pair hcd]
  have hca : ({a, a, b, c, d} : Multiset ℕ).count a = 2 := by
    simp [Multiset.insert_eq_cons, hab, hac, had]
  have hcb : ({a, a, b, c, d} : Multiset ℕ).count b = 1 := by
    simp [Multiset.insert_eq_cons, hab.symm, hbc, hbd]
  have hcc : ({a, a, b, c, d} : Multiset ℕ).count c = 1 := by
    simp [Multiset.insert_eq_cons, hac.symm, hbc.symm, hcd]
  have hcd' : ({a, a, b, c, d} : Multiset ℕ).count d = 1 := by
    simp [Multiset.insert_eq_cons, had.symm, hbd.symm, hcd.symm]
  rw [hca, hcb, hcc, hcd']; decide

private lemma orderedCount_five_three_one_one {S : Finset ℕ} {a b c : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    orderedCount S 5 {a, a, a, b, c} = 20 := by
  refine orderedCount_eq_of_prod 6
    (fun x hx ↦ by simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by simp) ?_ (by decide) (by decide)
  have htf : ({a, a, a, b, c} : Multiset ℕ).toFinset = {a, b, c} := by ext x; simp
  rw [htf, Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]
  have hca : ({a, a, a, b, c} : Multiset ℕ).count a = 3 := by
    simp [Multiset.insert_eq_cons, hab, hac]
  have hcb : ({a, a, a, b, c} : Multiset ℕ).count b = 1 := by
    simp [Multiset.insert_eq_cons, hab.symm, hbc]
  have hcc : ({a, a, a, b, c} : Multiset ℕ).count c = 1 := by
    simp [Multiset.insert_eq_cons, hac.symm, hbc.symm]
  rw [hca, hcb, hcc]; decide

private lemma orderedCount_five_two_two_one {S : Finset ℕ} {a b c : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    orderedCount S 5 {a, a, b, b, c} = 30 := by
  refine orderedCount_eq_of_prod 4
    (fun x hx ↦ by simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by simp) ?_ (by decide) (by decide)
  have htf : ({a, a, b, b, c} : Multiset ℕ).toFinset = {a, b, c} := by ext x; simp
  rw [htf, Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]
  have hca : ({a, a, b, b, c} : Multiset ℕ).count a = 2 := by
    simp [Multiset.insert_eq_cons, hab, hac]
  have hcb : ({a, a, b, b, c} : Multiset ℕ).count b = 2 := by
    simp [Multiset.insert_eq_cons, hab.symm, hbc]
  have hcc : ({a, a, b, b, c} : Multiset ℕ).count c = 1 := by
    simp [Multiset.insert_eq_cons, hac.symm, hbc.symm]
  rw [hca, hcb, hcc]; decide

private lemma orderedCount_five_three_two {S : Finset ℕ} {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
    orderedCount S 5 {a, a, a, b, b} = 10 := by
  refine orderedCount_eq_of_prod 12
    (fun x hx ↦ by simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by simp) ?_ (by decide) (by decide)
  have htf : ({a, a, a, b, b} : Multiset ℕ).toFinset = {a, b} := by ext x; simp
  rw [htf, Finset.prod_pair hne]
  have hca : ({a, a, a, b, b} : Multiset ℕ).count a = 3 := by
    simp [Multiset.insert_eq_cons, hne]
  have hcb : ({a, a, a, b, b} : Multiset ℕ).count b = 2 := by
    simp [Multiset.insert_eq_cons, hne.symm]
  rw [hca, hcb]; decide

private lemma orderedCount_five_four_one {S : Finset ℕ} {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
    orderedCount S 5 {a, a, a, a, b} = 5 := by
  refine orderedCount_eq_of_prod 24
    (fun x hx ↦ by simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by simp) ?_ (by decide) (by decide)
  have htf : ({a, a, a, a, b} : Multiset ℕ).toFinset = {a, b} := by ext x; simp
  rw [htf, Finset.prod_pair hne]
  have hca : ({a, a, a, a, b} : Multiset ℕ).count a = 4 := by
    simp [Multiset.insert_eq_cons, hne]
  have hcb : ({a, a, a, a, b} : Multiset ℕ).count b = 1 := by
    simp [Multiset.insert_eq_cons, hne.symm]
  rw [hca, hcb]; decide

/-- Exact `(5, 1)`-split zero-sum count for $a_k = 2^k + 1$ on $\{1, \dots, n\}$ with $n \ge 7$:
`splitZeroSumCount erdosFortetSeq 5 1 n = 295`. -/
theorem splitZeroSumCount_erdosFortet_five_one {n : ℕ} (hn : 7 ≤ n) :
    splitZeroSumCount erdosFortetSeq 5 1 n = 295 := by
  rw [splitZeroSumCount_def]
  let S := Finset.Icc 1 n
  let L : List (Multiset ℕ × Multiset ℕ) :=
    [({6, 5, 4, 3, 2}, {7}), ({1, 1, 5, 4, 3}, {6}), ({2, 2, 2, 5, 4}, {6}),
     ({3, 3, 3, 5, 2}, {6}), ({4, 4, 4, 3, 2}, {6}), ({2, 2, 1, 1, 4}, {5}),
     ({3, 3, 3, 1, 1}, {5}), ({2, 2, 2, 3, 3}, {5}), ({1, 1, 1, 1, 2}, {4})]
  let M : Finset (Multiset ℕ × Multiset ℕ) := L.toFinset
  have hM : ∀ xy ∈ Fintype.piFinset (fun _ : Fin 5 ↦ S) ×ˢ Fintype.piFinset (fun _ : Fin 1 ↦ S),
      (∑ i : Fin 5, erdosFortetSeq (xy.1 i) = ∑ j : Fin 1, erdosFortetSeq (xy.2 j)) ↔
        (tupleMultiset xy.1, tupleMultiset xy.2) ∈ M := by
    intro xy hxy
    simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, S] at hxy
    have hsum_eq :
        (∑ i : Fin 5, erdosFortetSeq (xy.1 i) = ∑ j : Fin 1, erdosFortetSeq (xy.2 j)) ↔
          (((2 ::ₘ tupleMultiset xy.1).map (2 ^ ·)).sum = 2 ^ xy.2 0) := by
      have h1 : ∑ i : Fin 5, erdosFortetSeq (xy.1 i) =
          ((tupleMultiset xy.1).map (2 ^ ·)).sum + 5 := by
        rw [← sum_eq_tupleMultiset_sum]
        simp [erdosFortetSeq_def, Finset.sum_add_distrib]
      have h2 : ∑ j : Fin 1, erdosFortetSeq (xy.2 j) = 2 ^ xy.2 0 + 1 := by
        simp [erdosFortetSeq_def]
      rw [h1, h2, Multiset.map_cons, Multiset.sum_cons]
      omega
    rw [hsum_eq, tupleMultiset_fin1]
    constructor
    · intro h
      have hcard : (2 ::ₘ tupleMultiset xy.1).card = 6 := by
        simp [tupleMultiset_card]
      obtain ⟨a, hcase⟩ := multiset_pow2_sum_card6 hcard h
      have h_ge1 : ∀ x ∈ 2 ::ₘ tupleMultiset xy.1, 1 ≤ x := by
        intro x hx
        rcases Multiset.mem_cons.mp hx with rfl | hmem
        · omega
        · obtain ⟨i, hi⟩ := (mem_tupleMultiset_iff xy.1 x).mp hmem
          exact hi ▸ (hxy.1 i).1
      have h2mem : 2 ∈ 2 ::ₘ tupleMultiset xy.1 := Multiset.mem_cons_self 2 _
      have finish : ∀ {w : Multiset ℕ},
          2 ::ₘ tupleMultiset xy.1 = 2 ::ₘ w → tupleMultiset xy.1 = w :=
        fun hw ↦ (Multiset.cons_inj_right 2).mp hw
      rcases hcase with ⟨hs, hM'⟩ | ⟨hs, hM'⟩ | ⟨hs, hM'⟩ | ⟨hs, hM'⟩ | ⟨hs, hM'⟩
      · have ha1 : 1 ≤ a := h_ge1 a (by rw [hs]; simp)
        rw [hs] at h2mem
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h2mem
        have hcases : a = 1 ∨ a = 2 := by omega
        rcases hcases with rfl | rfl
        · have hx : tupleMultiset xy.1 = {1, 1, 1, 1, 2} := finish (by
            rw [hs]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
          simp [M, L, hx, hM']
        · have hx : tupleMultiset xy.1 = {2, 2, 2, 3, 3} := finish (by
            rw [hs]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
          simp [M, L, hx, hM']
      · have ha1 : 1 ≤ a := h_ge1 a (by rw [hs]; simp)
        rw [hs] at h2mem
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h2mem
        have hcases : a = 1 ∨ a = 2 := by omega
        rcases hcases with rfl | rfl
        · have hx : tupleMultiset xy.1 = {3, 3, 3, 1, 1} := finish (by
            rw [hs]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
          simp [M, L, hx, hM']
        · have hx : tupleMultiset xy.1 = {4, 4, 4, 3, 2} := finish (by
            rw [hs]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
          simp [M, L, hx, hM']
      · have ha1 : 1 ≤ a := h_ge1 a (by rw [hs]; simp)
        rw [hs] at h2mem
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h2mem
        have hcases : a = 1 ∨ a = 2 := by omega
        rcases hcases with rfl | rfl
        · have hx : tupleMultiset xy.1 = {2, 2, 1, 1, 4} := finish (by
            rw [hs]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
          simp [M, L, hx, hM']
        · have hx : tupleMultiset xy.1 = {3, 3, 3, 5, 2} := finish (by
            rw [hs]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
          simp [M, L, hx, hM']
      · have ha1 : 1 ≤ a := h_ge1 a (by rw [hs]; simp)
        rw [hs] at h2mem
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h2mem
        have ha : a = 2 := by omega
        subst ha
        have hx : tupleMultiset xy.1 = {2, 2, 2, 5, 4} := finish (by
          rw [hs]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
        simp [M, L, hx, hM']
      · have ha1 : 1 ≤ a := h_ge1 a (by rw [hs]; simp)
        rw [hs] at h2mem
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h2mem
        have hcases : a = 1 ∨ a = 2 := by omega
        rcases hcases with rfl | rfl
        · have hx : tupleMultiset xy.1 = {1, 1, 5, 4, 3} := finish (by
            rw [hs]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
          simp [M, L, hx, hM']
        · have hx : tupleMultiset xy.1 = {6, 5, 4, 3, 2} := finish (by
            rw [hs]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
          simp [M, L, hx, hM']
    · intro hmem
      simp only [M, L, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, Multiset.singleton_inj] at hmem
      rcases hmem with ⟨hx, hy'⟩ | ⟨hx, hy'⟩ | ⟨hx, hy'⟩ | ⟨hx, hy'⟩ | ⟨hx, hy'⟩ |
        ⟨hx, hy'⟩ | ⟨hx, hy'⟩ | ⟨hx, hy'⟩ | ⟨hx, hy'⟩ <;>
      · rw [hx, hy']; norm_num [Multiset.insert_eq_cons]
  rw [card_filter_eq_sum_orderedCount M hM]
  have hnodup : L.Nodup := by
    have ne_cnt : ∀ {u v : Multiset ℕ} (k : ℕ), u = v → u.count k ≠ v.count k → False :=
      fun _ heq h ↦ h (heq ▸ rfl)
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      Multiset.singleton_inj, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨not_false, List.nodup_nil⟩⟩
    · exact ⟨fun ⟨_, h⟩ ↦ by omega, fun ⟨_, h⟩ ↦ by omega, fun ⟨_, h⟩ ↦ by omega,
        fun ⟨_, h⟩ ↦ by omega, fun ⟨_, h⟩ ↦ by omega, fun ⟨_, h⟩ ↦ by omega,
        fun ⟨_, h⟩ ↦ by omega, fun ⟨_, h⟩ ↦ by omega⟩
    · exact ⟨fun ⟨h, _⟩ ↦ ne_cnt 1 h (by simp), fun ⟨h, _⟩ ↦ ne_cnt 1 h (by simp),
        fun ⟨h, _⟩ ↦ ne_cnt 1 h (by simp), fun ⟨_, h⟩ ↦ by omega,
        fun ⟨_, h⟩ ↦ by omega, fun ⟨_, h⟩ ↦ by omega, fun ⟨_, h⟩ ↦ by omega⟩
    · exact ⟨fun ⟨h, _⟩ ↦ ne_cnt 2 h (by simp), fun ⟨h, _⟩ ↦ ne_cnt 2 h (by simp),
        fun ⟨_, h⟩ ↦ by omega, fun ⟨_, h⟩ ↦ by omega, fun ⟨_, h⟩ ↦ by omega,
        fun ⟨_, h⟩ ↦ by omega⟩
    · exact ⟨fun ⟨h, _⟩ ↦ ne_cnt 5 h (by simp), fun ⟨_, h⟩ ↦ by omega,
        fun ⟨_, h⟩ ↦ by omega, fun ⟨_, h⟩ ↦ by omega, fun ⟨_, h⟩ ↦ by omega⟩
    · exact ⟨fun ⟨_, h⟩ ↦ by omega, fun ⟨_, h⟩ ↦ by omega, fun ⟨_, h⟩ ↦ by omega,
        fun ⟨_, h⟩ ↦ by omega⟩
    · exact ⟨fun ⟨h, _⟩ ↦ ne_cnt 4 h (by simp), fun ⟨h, _⟩ ↦ ne_cnt 4 h (by simp),
        fun ⟨_, h⟩ ↦ by omega⟩
    · exact ⟨fun ⟨h, _⟩ ↦ ne_cnt 1 h (by simp), fun ⟨_, h⟩ ↦ by omega⟩
    · exact fun ⟨_, h⟩ ↦ by omega
  rw [List.sum_toFinset _ hnodup]
  have h1S : 1 ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h2S : 2 ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h3S : 3 ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h4S : 4 ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h5S : 5 ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h6S : 6 ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h7S : 7 ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    orderedCount_singleton h7S, orderedCount_singleton h6S, orderedCount_singleton h5S,
    orderedCount_singleton h4S, mul_one]
  rw [orderedCount_five_distinct h6S h5S h4S h3S h2S (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    orderedCount_five_two_one_one_one h1S h5S h4S h3S (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega),
    orderedCount_five_three_one_one h2S h5S h4S (by omega) (by omega) (by omega),
    orderedCount_five_three_one_one h3S h5S h2S (by omega) (by omega) (by omega),
    orderedCount_five_three_one_one h4S h3S h2S (by omega) (by omega) (by omega),
    orderedCount_five_two_two_one h2S h1S h4S (by omega) (by omega) (by omega),
    orderedCount_five_three_two h3S h1S (by omega),
    orderedCount_five_three_two h2S h3S (by omega),
    orderedCount_five_four_one h1S h2S (by omega)]
  norm_num

end Papers.arxiv_2512_15501
