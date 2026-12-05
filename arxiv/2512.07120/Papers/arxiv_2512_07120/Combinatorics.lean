module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Allagan, G. Morgan, S. Langley, R.
   Lopez-Bonilla, V. Deriglazov, "Chromatic Feature Vectors for 2-Trees: Exact Formulas for
   Partition Enumeration with Network Applications", arXiv:2512.07120,
   https://arxiv.org/abs/2512.07120. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Enumerative Foundations for `arXiv:2512.07120`

This module provides the Stirling, Bell, signed-top binomial, and Fibonacci-polynomial
combinatorial foundations supporting `arXiv:2512.07120` (`main.tex:100–112`, `main.tex:264`,
`main.tex:307`, `main.tex:385–388`, `main.tex:419–425`).

## Main definitions

* `intChoose`: signed-top binomial coefficient $\binom{u}{v}$ vanishing for $v < 0$ or $u < v$.
* `fanBlockCount`: explicit fan independent-set block count $a_{m,t}$.
* `fibPolyEval`: Fibonacci polynomial sequence $F_\ell(x)$.
* `fanPolyA`: auxiliary Fibonacci-polynomial combination $A_r = F_m(r) + 2 F_{m-1}(r) + F_{m-2}(r)$.

## Main results

* `card_finpartition_parts_eq`, `card_finpartition_univ_parts_eq`: counting $k$-part
  `Finpartition`s by `Nat.stirlingSecond`.
* `card_finpartition_eq_bell`, `bell_eq_sum_stirlingSecond`: $B_n = \sum_{j=0}^{n} S(n, j)$.
* `stirlingSecond_two`, `stirlingSecond_three_rat`, `stirlingSecond_four_rat`: explicit closed
  forms for $S(n, 2)$, $S(n, 3)$, and $S(n, 4)$.
-/

public section

open Finset

namespace Papers.arxiv_2512_07120

/-! ### 1. Stirling Numbers, Bell Numbers, and Finite Partitions -/

section StirlingAndBell

/-- Adding a new element `a ∉ s` as a singleton part extends a `Finpartition s` to
`Finpartition (insert a s)`. -/
private def extendSingleton {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (ha : a ∉ s)
    (Q : Finpartition s) : Finpartition (insert a s) where
  parts := insert {a} Q.parts
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro x hx y hy hne
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hne rfl).elim
    · change Disjoint {a} y
      rw [Finset.disjoint_singleton_left]
      exact fun hmem ↦ ha (Q.le hy hmem)
    · change Disjoint x {a}
      rw [Finset.disjoint_singleton_right]
      exact fun hmem ↦ ha (Q.le hx hmem)
    · exact Q.disjoint hx hy hne
  sup_parts := by
    rw [Finset.sup_insert, id_eq, Q.sup_parts, Finset.singleton_union]
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, not_or]
    exact ⟨(Finset.singleton_ne_empty a).symm, Q.bot_notMem⟩

/-- Inserting `a ∉ s` into an existing part `t ∈ Q.parts` extends `Q : Finpartition s` to
`Finpartition (insert a s)`. -/
private def insertIntoPart {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (ha : a ∉ s)
    (Q : Finpartition s) (t : Q.parts) : Finpartition (insert a s) where
  parts := insert (insert a t.1) (Q.parts.erase t.1)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro x hx y hy hne
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase] at hx hy
    rcases hx with rfl | ⟨hxne, hx⟩ <;> rcases hy with rfl | ⟨hyne, hy⟩
    · exact (hne rfl).elim
    · change Disjoint (insert a t.1) y
      rw [Finset.disjoint_insert_left]
      exact ⟨fun hmem ↦ ha (Q.le hy hmem), Q.disjoint t.2 hy (Ne.symm hyne)⟩
    · change Disjoint x (insert a t.1)
      rw [Finset.disjoint_insert_right]
      exact ⟨fun hmem ↦ ha (Q.le hx hmem), Q.disjoint hx t.2 hxne⟩
    · exact Q.disjoint hx hy hne
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, id_eq]
    constructor
    · rintro ⟨p, hp, hxp⟩
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · rcases Finset.mem_insert.mp hxp with rfl | hxt
        · exact Finset.mem_insert_self x s
        · exact Finset.mem_insert_of_mem (Q.le t.2 hxt)
      · exact Finset.mem_insert_of_mem (Q.le (Finset.mem_of_mem_erase hp') hxp)
    · intro hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact ⟨insert x t.1, Finset.mem_insert_self _ _, Finset.mem_insert_self x t.1⟩
      · by_cases hxt : Q.part x = t.1
        · exact ⟨insert a t.1, Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem (hxt ▸ Q.mem_part hxs)⟩
        · exact ⟨Q.part x, Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hxt, Q.part_mem.mpr hxs⟩), Q.mem_part hxs⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
    exact ⟨(Finset.insert_ne_empty a t.1).symm, fun _ h ↦ Q.bot_notMem h⟩

private def removeSingleton {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (ha : a ∉ s)
    (P : Finpartition (insert a s)) (hsingle : {a} ∈ P.parts) : Finpartition s where
  parts := P.parts.erase {a}
  supIndep := P.supIndep.subset (Finset.erase_subset _ _)
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, id_eq, Finset.mem_erase]
    constructor
    · rintro ⟨p, ⟨hpne, hp⟩, hxp⟩
      have hxa : x ≠ a := by
        intro rfl
        exact hpne (P.eq_of_mem_parts hp hsingle hxp (Finset.mem_singleton_self x))
      exact (Finset.mem_insert.mp (P.le hp hxp)).resolve_left hxa
    · intro hxs
      have hxa : x ≠ a := fun h ↦ ha (h ▸ hxs)
      refine ⟨P.part x, ⟨fun h ↦ hxa (Finset.mem_singleton.mp (h ▸ P.mem_part
        (Finset.mem_insert_of_mem hxs))), P.part_mem.mpr (Finset.mem_insert_of_mem hxs)⟩,
        P.mem_part (Finset.mem_insert_of_mem hxs)⟩
  bot_notMem := fun h ↦ P.bot_notMem (Finset.mem_of_mem_erase h)

private def removeFromPart {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (ha : a ∉ s)
    (P : Finpartition (insert a s)) (hnsingle : {a} ∉ P.parts) :
    Σ Q : Finpartition s, Q.parts := by
  have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
  have hpart_mem : P.part a ∈ P.parts := P.part_mem.mpr ha_mem
  have hpart_ne_single : P.part a ≠ {a} := fun h ↦ hnsingle (h ▸ hpart_mem)
  have herase_ne : (P.part a).erase a ≠ ∅ := by
    intro h0
    apply hpart_ne_single
    ext x
    simp only [Finset.mem_singleton]
    constructor
    · intro hx
      by_contra hxa
      exact Finset.notMem_empty x (h0 ▸ Finset.mem_erase.mpr ⟨hxa, hx⟩)
    · rintro rfl
      exact P.mem_part ha_mem
  let Q : Finpartition s :=
    { parts := insert ((P.part a).erase a) (P.parts.erase (P.part a))
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro x hx y hy hne
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
          Finset.mem_erase] at hx hy
        rcases hx with rfl | ⟨hxne, hx⟩ <;> rcases hy with rfl | ⟨hyne, hy⟩
        · exact (hne rfl).elim
        · exact (P.disjoint hpart_mem hy (Ne.symm hyne)).mono_left (Finset.erase_subset _ _)
        · exact (P.disjoint hx hpart_mem hxne).mono_right (Finset.erase_subset _ _)
        · exact P.disjoint hx hy hne
      sup_parts := by
        ext x
        simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨p, rfl | ⟨hpne, hp⟩, hxp⟩
          · obtain ⟨hxa, hxp'⟩ := Finset.mem_erase.mp hxp
            exact (Finset.mem_insert.mp (P.le hpart_mem hxp')).resolve_left hxa
          · have hxa : x ≠ a := by
              intro rfl
              exact hpne (P.part_eq_of_mem hp hxp).symm
            exact (Finset.mem_insert.mp (P.le hp hxp)).resolve_left hxa
        · intro hxs
          have hxa : x ≠ a := fun h ↦ ha (h ▸ hxs)
          by_cases hpx : P.part x = P.part a
          · exact ⟨(P.part a).erase a, Or.inl rfl,
              Finset.mem_erase.mpr ⟨hxa, hpx ▸ P.mem_part (Finset.mem_insert_of_mem hxs)⟩⟩
          · exact ⟨P.part x, Or.inr ⟨hpx, P.part_mem.mpr (Finset.mem_insert_of_mem hxs)⟩,
              P.mem_part (Finset.mem_insert_of_mem hxs)⟩
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        exact ⟨herase_ne.symm, fun _ h ↦ P.bot_notMem h⟩ }
  exact ⟨Q, ⟨(P.part a).erase a, Finset.mem_insert_self _ _⟩⟩

/-- **Stirling partition-counting theorem** (`main.tex:103`): the number of `k`-part
`Finpartition`s of a finite set `s` equals `s.card.stirlingSecond k`. -/
theorem card_finpartition_parts_eq {α : Type*} [DecidableEq α] (s : Finset α) (k : ℕ) :
    #{P : Finpartition s | P.parts.card = k} = s.card.stirlingSecond k := by
  induction s using Finset.induction generalizing k with
  | empty =>
    have huniq : (Finset.univ : Finset (Finpartition (∅ : Finset α))) =
        {Finpartition.empty (Finset α)} := by
      ext P
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext p
      simp only [Finpartition.empty_parts, Finset.notMem_empty, iff_false]
      intro hp
      exact P.ne_bot hp (Finset.subset_empty.mp (P.le hp))
    cases k with
    | zero =>
      simp [huniq]
    | succ k =>
      simp [huniq]
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha]
    cases k with
    | zero =>
      rw [Nat.stirlingSecond_succ_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro P _
      have hne : (insert a s : Finset α) ≠ ⊥ := by simp [Finset.bot_eq_empty]
      exact (P.parts_nonempty hne).card_pos.ne'
    | succ k =>
      rw [Nat.stirlingSecond_succ_succ]
      let S := (Finset.univ : Finset (Finpartition (insert a s))).filter
        (fun P ↦ P.parts.card = k + 1)
      let S₁ := S.filter (fun P ↦ {a} ∈ P.parts)
      let S₂ := S.filter (fun P ↦ {a} ∉ P.parts)
      have hsplit : S.card = S₁.card + S₂.card := by
        simpa [S₁, S₂] using (Finset.card_filter_add_card_filter_not
          (s := S) (p := fun P ↦ {a} ∈ P.parts)).symm
      have hS₁ : S₁.card = #{Q : Finpartition s | Q.parts.card = k} := by
        refine Finset.card_bij (fun P hP ↦ removeSingleton ha P (Finset.mem_filter.mp hP).2)
          ?_ ?_ ?_
        · intro P hP
          obtain ⟨hPS, hsing⟩ := Finset.mem_filter.mp hP
          have hcardP : P.parts.card = k + 1 := (Finset.mem_filter.mp hPS).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          change (P.parts.erase {a}).card = k
          rw [Finset.card_erase_of_mem hsing, hcardP]
          rfl
        · intro P₁ hP₁ P₂ hP₂ heq
          have hs₁ : {a} ∈ P₁.parts := (Finset.mem_filter.mp hP₁).2
          have hs₂ : {a} ∈ P₂.parts := (Finset.mem_filter.mp hP₂).2
          have hparts : P₁.parts.erase {a} = P₂.parts.erase {a} :=
            congrArg Finpartition.parts heq
          ext x
          by_cases hx : x = {a}
          · subst hx; simp [hs₁, hs₂]
          · simpa [Finset.mem_erase, hx] using Finset.ext_iff.mp hparts x
        · intro Q hQ
          have hcardQ : Q.parts.card = k := (Finset.mem_filter.mp hQ).2
          have hnot : {a} ∉ Q.parts := fun h ↦ ha (Q.le h (Finset.mem_singleton_self a))
          refine ⟨extendSingleton ha Q, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_filter]
            refine ⟨⟨Finset.mem_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
            change (insert {a} Q.parts).card = k + 1
            rw [Finset.card_insert_of_notMem hnot, hcardQ]
          · ext x
            change x ∈ (insert {a} Q.parts).erase {a} ↔ x ∈ Q.parts
            rw [Finset.erase_insert hnot]
      have hS₂ : S₂.card = (k + 1) * #{Q : Finpartition s | Q.parts.card = k + 1} := by
        let T := Finset.univ.sigma fun Q : {Q : Finpartition s // Q.parts.card = k + 1} ↦
          Q.1.parts.attach
        have hTcard : T.card = (k + 1) * #{Q : Finpartition s | Q.parts.card = k + 1} := by
          rw [Finset.card_sigma]
          simp only [Finset.card_attach]
          calc
            ∑ Q : {Q : Finpartition s // Q.parts.card = k + 1}, Q.1.parts.card
              = ∑ _Q : {Q : Finpartition s // Q.parts.card = k + 1}, (k + 1) :=
                  Finset.sum_congr rfl fun Q _ ↦ Q.2
            _ = Fintype.card {Q : Finpartition s // Q.parts.card = k + 1} * (k + 1) := by
                  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
            _ = (k + 1) * #{Q : Finpartition s | Q.parts.card = k + 1} := by
                  rw [mul_comm, Fintype.card_subtype]
        rw [← hTcard]
        symm
        refine Finset.card_bij (fun x _ ↦ insertIntoPart ha x.1.1 x.2) ?_ ?_ ?_
        · rintro ⟨⟨Q, hQ⟩, ⟨t, ht⟩⟩ _
          have hnot_ins : insert a t ∉ Q.parts.erase t := by
            intro hmem
            exact ha (Q.le (Finset.mem_of_mem_erase hmem) (Finset.mem_insert_self a t))
          have hnot_sing : {a} ∉ insert (insert a t) (Q.parts.erase t) := by
            simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
            refine ⟨?_, fun _ hmem ↦ ha (Q.le hmem (Finset.mem_singleton_self a))⟩
            intro hEq
            obtain ⟨y, hy⟩ := Q.nonempty_of_mem_parts ht
            have hya : y = a := Finset.mem_singleton.mp
              (hEq ▸ Finset.mem_insert_of_mem hy)
            exact ha (hya ▸ Q.le ht hy)
          rw [Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, ?_⟩, hnot_sing⟩
          change (insert (insert a t) (Q.parts.erase t)).card = k + 1
          rw [Finset.card_insert_of_notMem hnot_ins, Finset.card_erase_of_mem ht, hQ]
          rfl
        · rintro ⟨⟨Q₁, hQ₁⟩, ⟨t₁, ht₁⟩⟩ _ ⟨⟨Q₂, hQ₂⟩, ⟨t₂, ht₂⟩⟩ _ heq
          have hparts : insert (insert a t₁) (Q₁.parts.erase t₁) =
              insert (insert a t₂) (Q₂.parts.erase t₂) :=
            congrArg Finpartition.parts heq
          have ht1_mem : insert a t₁ ∈ insert (insert a t₂) (Q₂.parts.erase t₂) :=
            hparts ▸ Finset.mem_insert_self _ _
          have ht1_eq : insert a t₁ = insert a t₂ := by
            rcases Finset.mem_insert.mp ht1_mem with h | h
            · exact h
            · exact (ha (Q₂.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self a t₁))).elim
          have ht_eq : t₁ = t₂ := by
            have ha1 : a ∉ t₁ := fun h ↦ ha (Q₁.le ht₁ h)
            have ha2 : a ∉ t₂ := fun h ↦ ha (Q₂.le ht₂ h)
            have := congrArg (fun u ↦ u.erase a) ht1_eq
            simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
          subst ht_eq
          have hQ_eq : Q₁ = Q₂ := by
            ext p
            by_cases hp : p = t₁
            · subst hp; simp [ht₁, ht₂]
            · have hnot1 : insert a t₁ ∉ Q₁.parts.erase t₁ := fun h ↦
                ha (Q₁.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self a t₁))
              have hnot2 : insert a t₁ ∉ Q₂.parts.erase t₁ := fun h ↦
                ha (Q₂.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self a t₁))
              have her : Q₁.parts.erase t₁ = Q₂.parts.erase t₁ := by
                have := congrArg (fun u ↦ u.erase (insert a t₁)) hparts
                simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
              simpa [Finset.mem_erase, hp] using Finset.ext_iff.mp her p
          subst hQ_eq
          rfl
        · intro P hP
          obtain ⟨hPS, hnsing⟩ := Finset.mem_filter.mp hP
          have hcardP : P.parts.card = k + 1 := (Finset.mem_filter.mp hPS).2
          let qt := removeFromPart ha P hnsing
          have hpart_mem : P.part a ∈ P.parts := P.part_mem.mpr (Finset.mem_insert_self a s)
          have hnot_er : (P.part a).erase a ∉ P.parts.erase (P.part a) := by
            intro hmem
            obtain ⟨hne, hmem'⟩ := Finset.mem_erase.mp hmem
            obtain ⟨y, hy⟩ := qt.1.nonempty_of_mem_parts qt.2.2
            have hyP : y ∈ P.part a := Finset.mem_of_mem_erase hy
            exact hne (P.eq_of_mem_parts hmem' hpart_mem hy hyP)
          have hcardQ : qt.1.parts.card = k + 1 := by
            change (insert ((P.part a).erase a) (P.parts.erase (P.part a))).card = k + 1
            rw [Finset.card_insert_of_notMem hnot_er, Finset.card_erase_of_mem hpart_mem, hcardP]
            exact Nat.sub_add_cancel (Nat.succ_pos k)
          refine ⟨⟨⟨qt.1, hcardQ⟩, qt.2⟩, by simp [T], ?_⟩
          ext p
          change p ∈ insert (insert a ((P.part a).erase a))
            ((insert ((P.part a).erase a) (P.parts.erase (P.part a))).erase
              ((P.part a).erase a)) ↔ p ∈ P.parts
          rw [Finset.erase_insert hnot_er, Finset.insert_erase (P.mem_part
            (Finset.mem_insert_self a s)), Finset.insert_erase hpart_mem]
      change S.card = (k + 1) * s.card.stirlingSecond (k + 1) + s.card.stirlingSecond k
      rw [hsplit, hS₁, hS₂, ih k, ih (k + 1), add_comm]

/-- Cardinality of `k`-part `Finpartition`s of `Finset.univ : Finset α` equals
`(Fintype.card α).stirlingSecond k`. -/
theorem card_finpartition_univ_parts_eq {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) :
    #{P : Finpartition (Finset.univ : Finset α) | P.parts.card = k} =
      (Fintype.card α).stirlingSecond k := by
  simpa [Finset.card_univ] using card_finpartition_parts_eq (Finset.univ : Finset α) k

/-- The total number of `Finpartition`s of a finite set `s` equals `Nat.bell s.card`. -/
theorem card_finpartition_eq_bell {α : Type*} [DecidableEq α] (s : Finset α) :
    Fintype.card (Finpartition s) = s.card.bell := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    cases n with
    | zero =>
      have hs : s = ∅ := Finset.card_eq_zero.mp hn
      subst hs
      have huniq : Unique (Finpartition (∅ : Finset α)) :=
        { default := Finpartition.empty (Finset α)
          uniq := fun P ↦ by
            ext p
            simp only [Finpartition.empty_parts, Finset.notMem_empty, iff_false]
            intro hp
            exact P.ne_bot hp (Finset.subset_empty.mp (P.le hp)) }
      simp [Fintype.card_unique]
    | succ m =>
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, has⟩ := hne
      let s' := s.erase a
      have ha' : a ∉ s' := Finset.notMem_erase a s
      have hs_eq : insert a s' = s := Finset.insert_erase has
      have hs'_card : s'.card = m := by rw [Finset.card_erase_of_mem has, hn]; rfl
      rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
      -- Classify P : Finpartition s by t = (P.part a).erase a ⊆ s'
      have hbij : Fintype.card (Finpartition s) =
          ∑ t ∈ s'.powerset, Fintype.card (Finpartition (s' \ t)) := by
        let f : Finpartition s → Finset α := fun P ↦ (P.part a).erase a
        have hmaps : ∀ P ∈ (Finset.univ : Finset (Finpartition s)), f P ∈ s'.powerset := by
          intro P _
          rw [Finset.mem_powerset]
          intro x hx
          obtain ⟨hxa, hxp⟩ := Finset.mem_erase.mp hx
          exact Finset.mem_erase.mpr ⟨hxa, P.part_subset a hxp⟩
        rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hts' : t ⊆ s' := Finset.mem_powerset.mp ht
        have hat : a ∉ t := fun h ↦ ha' (hts' h)
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun P hP ↦
            have hpa : P.part a = insert a t := by
              have hf : (P.part a).erase a = t := (Finset.mem_filter.mp hP).2
              rw [← hf, Finset.insert_erase (P.mem_part has)]
            { parts := P.parts.erase (P.part a)
              supIndep := P.supIndep.subset (Finset.erase_subset _ _)
              sup_parts := by
                ext x
                simp only [Finset.mem_sup, id_eq, Finset.mem_erase, Finset.mem_sdiff]
                constructor
                · rintro ⟨p, ⟨hpne, hp⟩, hxp⟩
                  have hx_not_pa : x ∉ P.part a := fun hxa ↦
                    hpne (P.eq_of_mem_parts hp (P.part_mem.mpr has) hxp hxa)
                  rw [hpa, Finset.mem_insert, not_or] at hx_not_pa
                  exact ⟨Finset.mem_erase.mpr ⟨hx_not_pa.1, P.le hp hxp⟩, hx_not_pa.2⟩
                · rintro ⟨hxs', hxt⟩
                  obtain ⟨hxa, hxs⟩ := Finset.mem_erase.mp hxs'
                  refine ⟨P.part x, ⟨fun heq ↦ ?_, P.part_mem.mpr hxs⟩, P.mem_part hxs⟩
                  have hx_in : x ∈ insert a t := hpa ▸ heq ▸ P.mem_part hxs
                  rcases Finset.mem_insert.mp hx_in with rfl | hxt'
                  · exact hxa rfl
                  · exact hxt hxt'
              bot_notMem := fun h ↦ P.bot_notMem (Finset.mem_of_mem_erase h) })
          (fun _ _ ↦ Finset.mem_univ _)
          ?_ ?_
        · intro P₁ hP₁ P₂ hP₂ heq
          have hpa₁ : P₁.part a = insert a t := by
            rw [← (Finset.mem_filter.mp hP₁).2, Finset.insert_erase (P₁.mem_part has)]
          have hpa₂ : P₂.part a = insert a t := by
            rw [← (Finset.mem_filter.mp hP₂).2, Finset.insert_erase (P₂.mem_part has)]
          have hparts : P₁.parts.erase (insert a t) = P₂.parts.erase (insert a t) := by
            simpa [hpa₁, hpa₂] using congrArg Finpartition.parts heq
          have hm1 : insert a t ∈ P₁.parts := hpa₁ ▸ P₁.part_mem.mpr has
          have hm2 : insert a t ∈ P₂.parts := hpa₂ ▸ P₂.part_mem.mpr has
          ext p
          by_cases hp : p = insert a t
          · subst hp; simp [hm1, hm2]
          · simpa [Finset.mem_erase, hp] using Finset.ext_iff.mp hparts p
        · intro Q _
          have hdisj : ∀ p ∈ Q.parts, Disjoint p (insert a t) := by
            intro p hp
            rw [Finset.disjoint_insert_right]
            refine ⟨fun h ↦ ha' (Finset.mem_sdiff.mp (Q.le hp h)).1, ?_⟩
            rw [Finset.disjoint_left]
            intro x hxp hxt
            exact (Finset.mem_sdiff.mp (Q.le hp hxp)).2 hxt
          let P : Finpartition s :=
            { parts := insert (insert a t) Q.parts
              supIndep := by
                rw [Finset.supIndep_iff_pairwiseDisjoint]
                intro x hx y hy hne
                simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
                rcases hx with rfl | hx <;> rcases hy with rfl | hy
                · exact (hne rfl).elim
                · exact (hdisj y hy).symm
                · exact hdisj x hx
                · exact Q.disjoint hx hy hne
              sup_parts := by
                ext x
                simp only [Finset.mem_sup, id_eq, Finset.mem_insert]
                constructor
                · rintro ⟨p, rfl | hp, hxp⟩
                  · rcases Finset.mem_insert.mp hxp with rfl | hxt
                    · exact has
                    · exact Finset.mem_of_mem_erase (hts' hxt)
                  · exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Q.le hp hxp)).1
                · intro hxs
                  by_cases hxa : x = a
                  · subst hxa
                    exact ⟨insert x t, Or.inl rfl, Finset.mem_insert_self _ _⟩
                  · by_cases hxt : x ∈ t
                    · exact ⟨insert a t, Or.inl rfl, Finset.mem_insert_of_mem hxt⟩
                    · have hxrem : x ∈ s' \ t :=
                        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxa, hxs⟩, hxt⟩
                      exact ⟨Q.part x, Or.inr (Q.part_mem.mpr hxrem), Q.mem_part hxrem⟩
              bot_notMem := by
                simp only [Finset.bot_eq_empty, Finset.mem_insert, not_or]
                exact ⟨(Finset.insert_ne_empty a t).symm, Q.bot_notMem⟩ }
          have hPpart : P.part a = insert a t :=
            P.part_eq_of_mem (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
          have hnotQ : insert a t ∉ Q.parts := fun h ↦
            Finset.disjoint_left.mp (hdisj _ h) (Finset.mem_insert_self a t)
              (Finset.mem_insert_self a t)
          refine ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change (P.part a).erase a = t
            rw [hPpart, Finset.erase_insert hat]⟩, ?_⟩
          ext p
          change p ∈ (insert (insert a t) Q.parts).erase (P.part a) ↔ p ∈ Q.parts
          rw [hPpart, Finset.erase_insert hnotQ]
      rw [hbij]
      have hmaps_card : ∀ t ∈ s'.powerset, t.card ∈ Finset.range (m + 1) := by
        intro t ht
        rw [Finset.mem_range, Nat.lt_succ_iff, ← hs'_card]
        exact Finset.card_le_card (Finset.mem_powerset.mp ht)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_card]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hterm : ∀ t ∈ s'.powerset.filter (fun t ↦ t.card = i),
          Fintype.card (Finpartition (s' \ t)) = (m - i).bell := by
        intro t ht
        obtain ⟨htp, htc⟩ := Finset.mem_filter.mp ht
        have hts' : t ⊆ s' := Finset.mem_powerset.mp htp
        have hcard_sdiff : (s' \ t).card = m - i := by
          rw [Finset.card_sdiff_of_subset hts', hs'_card, htc]
        exact ih (m - i) (by omega) (s' \ t) hcard_sdiff
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      congr 1
      have hpow : s'.powerset.filter (fun t ↦ t.card = i) = s'.powersetCard i := by
        ext t
        simp [Finset.mem_powersetCard]
      rw [hpow, Finset.card_powersetCard, hs'_card]

/-- **Bell number as sum of Stirling numbers** (`main.tex:214`, `main.tex:298`):
$B_n = \sum_{j=0}^{n} S(n, j)$. -/
theorem bell_eq_sum_stirlingSecond (n : ℕ) :
    n.bell = ∑ j ∈ Finset.range (n + 1), n.stirlingSecond j := by
  have hmaps : ∀ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))),
      P.parts.card ∈ Finset.range (n + 1) := by
    intro P _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    simpa [Finset.card_univ] using P.card_parts_le_card
  have hcard := card_finpartition_eq_bell (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  rw [← hcard, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa using card_finpartition_univ_parts_eq (α := Fin n) j

/-- Closed form for $S(n, 2)$ (`main.tex:222`, `main.tex:362`):
for `1 ≤ n`, $S(n, 2) = 2^{n - 1} - 1$. -/
theorem stirlingSecond_two {n : ℕ} (hn : 1 ≤ n) :
    n.stirlingSecond 2 = 2 ^ (n - 1) - 1 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 := Nat.stirlingSecond_one_right (k - 1)
    rw [Nat.sub_add_cancel hk] at h1
    rw [Nat.stirlingSecond_succ_succ, ih, h1]
    have hpow : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
      have : k + 1 - 1 = k - 1 + 1 := by omega
      rw [this, pow_succ, mul_comm]
    omega

/-- Integer closed form for $S(n, 3)$ (`main.tex:223`, `main.tex:443`):
for `1 ≤ n`, $2 \cdot S(n, 3) = 3^{n - 1} - 2^n + 1$ in `ℤ`. -/
theorem two_mul_stirlingSecond_three_int {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℤ) * (n.stirlingSecond 3 : ℤ) = (3 : ℤ) ^ (n - 1) - (2 : ℤ) ^ n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, stirlingSecond_two hk]
    have hpow : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    have hcast : ((2 ^ (k - 1) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (k - 1) - 1 := by
      rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have h2k : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
      conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ, mul_comm]
    have h3k : (3 : ℤ) ^ (k + 1 - 1) = 3 * (3 : ℤ) ^ (k - 1) := by
      rw [show k + 1 - 1 = k - 1 + 1 by omega, pow_succ, mul_comm]
    rw [hcast, h3k, pow_succ]
    push_cast
    linarith

/-- Rational closed form for $S(n, 3)$ (`main.tex:223`, `main.tex:443`):
for `1 ≤ n`, $S(n, 3) = \frac{1}{2}(3^{n - 1} - 2^n + 1)$. -/
theorem stirlingSecond_three_rat {n : ℕ} (hn : 1 ≤ n) :
    (n.stirlingSecond 3 : ℚ) = (1 / 2 : ℚ) * ((3 : ℚ) ^ (n - 1) - (2 : ℚ) ^ n + 1) := by
  have h := congrArg (Int.cast (R := ℚ)) (two_mul_stirlingSecond_three_int hn)
  push_cast at h
  linarith

/-- Integer closed form for $S(n, 4)$ (`main.tex:492`):
for `1 ≤ n`, $24 \cdot S(n, 4) = 4^n - 4 \cdot 3^n + 6 \cdot 2^n - 4$ in `ℤ`. -/
theorem twentyFour_mul_stirlingSecond_four_int {n : ℕ} (hn : 1 ≤ n) :
    (24 : ℤ) * (n.stirlingSecond 4 : ℤ) =
      (4 : ℤ) ^ n - 4 * (3 : ℤ) ^ n + 6 * (2 : ℤ) ^ n - 4 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul]
    have h3 := two_mul_stirlingSecond_three_int hk
    have h3k : (3 : ℤ) ^ k = 3 * (3 : ℤ) ^ (k - 1) := by
      conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ, mul_comm]
    have h4s : (4 : ℤ) ^ (k + 1) = 4 * (4 : ℤ) ^ k := by rw [pow_succ, mul_comm]
    have h3s : (3 : ℤ) ^ (k + 1) = 3 * (3 : ℤ) ^ k := by rw [pow_succ, mul_comm]
    have h2s : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ, mul_comm]
    push_cast
    linarith

/-- Rational closed form for $S(n, 4)$ (`main.tex:492`):
for `1 ≤ n`, $S(n, 4) = \frac{1}{24}(4^n - 4 \cdot 3^n + 6 \cdot 2^n - 4)$. -/
theorem stirlingSecond_four_rat {n : ℕ} (hn : 1 ≤ n) :
    (n.stirlingSecond 4 : ℚ) =
      (1 / 24 : ℚ) * ((4 : ℚ) ^ n - 4 * (3 : ℚ) ^ n + 6 * (2 : ℚ) ^ n - 4) := by
  have h := congrArg (Int.cast (R := ℚ)) (twentyFour_mul_stirlingSecond_four_int hn)
  push_cast at h
  linarith

end StirlingAndBell

/-! ### 2. Signed-Top Binomial Convention, $a_{m,t}$, and Fibonacci Polynomials -/

section FanCombinatorics

/-- Binomial coefficient $\binom{u}{v}$ with the convention (`main.tex:307`) that
$\binom{u}{v} = 0$ whenever $v < 0$ or $u < v$. -/
def intChoose (u v : ℤ) : ℕ :=
  if 0 ≤ v ∧ v ≤ u then u.toNat.choose v.toNat else 0

/-- For nonnegative `u v : ℕ`, `intChoose u v` agrees with `Nat.choose u v`. -/
@[simp]
theorem intChoose_natCast (u v : ℕ) : intChoose (u : ℤ) (v : ℤ) = u.choose v := by
  unfold intChoose
  by_cases h : v ≤ u
  · simp [h]
  · simp [h, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

/-- When `u < 0`, `intChoose u v = 0`. -/
theorem intChoose_eq_zero_of_neg_left {u v : ℤ} (hu : u < 0) : intChoose u v = 0 := by
  unfold intChoose
  split_ifs with h
  · omega
  · rfl

/-- When `u < v`, `intChoose u v = 0`. -/
theorem intChoose_eq_zero_of_lt {u v : ℤ} (h : u < v) : intChoose u v = 0 := by
  unfold intChoose
  split_ifs with hcond
  · omega
  · rfl

/-- When `v < 0`, `intChoose u v = 0`. -/
theorem intChoose_eq_zero_of_neg_right {u v : ℤ} (hv : v < 0) : intChoose u v = 0 := by
  unfold intChoose
  split_ifs with hcond
  · omega
  · rfl

/-- Pascal's recurrence for the signed-top binomial `intChoose`. -/
theorem intChoose_pascal {u : ℤ} {r : ℕ} :
    intChoose u (r : ℤ) + intChoose u ((r + 1 : ℕ) : ℤ) =
      intChoose (u + 1) ((r + 1 : ℕ) : ℤ) := by
  unfold intChoose
  by_cases hu : 0 ≤ u
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, u = n := ⟨u.toNat, (Int.toNat_of_nonneg hu).symm⟩
    have h1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [h1]
    simp only [Int.natCast_nonneg, Int.ofNat_le, true_and, Int.toNat_natCast]
    by_cases hr1 : r + 1 ≤ n
    · have hr0 : r ≤ n := by omega
      have hr2 : r + 1 ≤ n + 1 := by omega
      simp only [hr0, hr1, hr2, ↓reduceIte]
      exact (Nat.choose_succ_succ n r).symm
    · by_cases hr0 : r ≤ n
      · have hr_eq : r = n := by omega
        subst hr_eq
        simp [Nat.choose_self]
      · have hr2 : ¬ (r + 1 ≤ n + 1) := by omega
        simp [hr0, hr1, hr2]
  · have hneg1 : ¬ ((0 : ℤ) ≤ (r : ℤ) ∧ (r : ℤ) ≤ u) := by omega
    have hneg2 : ¬ ((0 : ℤ) ≤ ((r + 1 : ℕ) : ℤ) ∧ ((r + 1 : ℕ) : ℤ) ≤ u) := by omega
    have hneg3 : ¬ ((0 : ℤ) ≤ ((r + 1 : ℕ) : ℤ) ∧ ((r + 1 : ℕ) : ℤ) ≤ u + 1) := by omega
    simp only [hneg1, hneg2, hneg3, ↓reduceIte]

/-- The explicit independent-set block count $a_{m,t}$ (`main.tex:264`, `main.tex:305`):
$a_{m,t} = \binom{m - t}{t - 1} + 2\binom{m - t - 1}{t - 1} + \binom{m - t - 2}{t - 1}$. -/
def fanBlockCount (m t : ℕ) : ℕ :=
  intChoose ((m : ℤ) - t) ((t : ℤ) - 1) +
    2 * intChoose ((m : ℤ) - t - 1) ((t : ℤ) - 1) +
    intChoose ((m : ℤ) - t - 2) ((t : ℤ) - 1)

/-- Binomial expansion of `fanBlockCount m t`. -/
theorem fanBlockCount_eq_sum_intChoose (m t : ℕ) :
    fanBlockCount m t =
      intChoose ((m : ℤ) - t) ((t : ℤ) - 1) +
        2 * intChoose ((m : ℤ) - t - 1) ((t : ℤ) - 1) +
        intChoose ((m : ℤ) - t - 2) ((t : ℤ) - 1) := by rfl

/-- For `m ≥ 2`, `fanBlockCount m m = 0`. -/
theorem fanBlockCount_self_eq_zero {m : ℕ} (hm : 2 ≤ m) : fanBlockCount m m = 0 := by
  unfold fanBlockCount
  rw [intChoose_eq_zero_of_lt (by omega), intChoose_eq_zero_of_lt (by omega),
    intChoose_eq_zero_of_lt (by omega)]

/-- The Fibonacci polynomial sequence $F_\ell(x)$ (`main.tex:387`), defined over any semiring `R`
by $F_0(x) = 0$, $F_1(x) = 1$, and $F_{\ell+2}(x) = F_{\ell+1}(x) + x \cdot F_\ell(x)$. -/
def fibPolyEval {R : Type*} [Semiring R] : ℕ → R → R
  | 0, _ => 0
  | 1, _ => 1
  | l + 2, x => fibPolyEval (l + 1) x + x * fibPolyEval l x

/-- Base value $F_0(x) = 0$. -/
@[simp]
theorem fibPolyEval_zero {R : Type*} [Semiring R] (x : R) : fibPolyEval 0 x = 0 := by rfl

/-- Base value $F_1(x) = 1$. -/
@[simp]
theorem fibPolyEval_one {R : Type*} [Semiring R] (x : R) : fibPolyEval 1 x = 1 := by rfl

/-- Recurrence $F_{\ell+2}(x) = F_{\ell+1}(x) + x \cdot F_\ell(x)$. -/
theorem fibPolyEval_add_two {R : Type*} [Semiring R] (l : ℕ) (x : R) :
    fibPolyEval (l + 2) x = fibPolyEval (l + 1) x + x * fibPolyEval l x := by rfl

/-- Evaluating $F_\ell(1)$ recovers the Fibonacci number $F_\ell$ (`Nat.fib l`). -/
theorem fibPolyEval_at_one {R : Type*} [Semiring R] (l : ℕ) :
    fibPolyEval l (1 : R) = (Nat.fib l : R) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    match l with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      rw [fibPolyEval_add_two, one_mul, ih (n + 1) (by omega), ih n (by omega), Nat.fib_add_two,
        Nat.cast_add, add_comm]

/-- Ring homomorphisms commute with `fibPolyEval`. -/
theorem map_fibPolyEval {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (l : ℕ) (x : R) :
    f (fibPolyEval l x) = fibPolyEval l (f x) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    match l with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      rw [fibPolyEval_add_two, map_add, map_mul, ih (n + 1) (by omega), ih n (by omega),
        fibPolyEval_add_two]

/-- The auxiliary Fibonacci-polynomial combination $A_r$ (`main.tex:422`):
$A_r = F_m(r) + 2 F_{m-1}(r) + F_{m-2}(r)$ (intended for `m ≥ 2`). -/
def fanPolyA {R : Type*} [Semiring R] (m : ℕ) (r : R) : R :=
  fibPolyEval m r + 2 * fibPolyEval (m - 1) r + fibPolyEval (m - 2) r

/-- Expansion of `fanPolyA m r` in terms of `fibPolyEval`. -/
theorem fanPolyA_eq_fibPolyEval {R : Type*} [Semiring R] (m : ℕ) (r : R) :
    fanPolyA m r = fibPolyEval m r + 2 * fibPolyEval (m - 1) r + fibPolyEval (m - 2) r := by rfl

/-- Ring homomorphisms commute with `fanPolyA`. -/
theorem map_fanPolyA {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (m : ℕ) (r : R) :
    f (fanPolyA m r) = fanPolyA m (f r) := by
  simp only [fanPolyA, map_add, map_mul, map_ofNat, map_fibPolyEval]

end FanCombinatorics

end Papers.arxiv_2512_07120
