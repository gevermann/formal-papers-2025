module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander S. Kulikov, Ivan Mikhailin, Andrey
   Mokhov, and Vladimir V. Podolskii, "Complexity of Linear Operators", toc-v021a009, DOI:
   https://doi.org/10.4086/toc.2025.v021a009. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a009.BinaryConversion
public import Papers.toc_v021a009.Defs
public import Papers.toc_v021a009.FaithfulSemigroups
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Infix

/-!
# Increasing Words, Range Circuits, and Lemma 4.13 (Section 4.4)

This module formalizes the increasing-word algebra and Section 4.4 of
Kulikov–Mikhailin–Mokhov–Podolskii (*Complexity of Linear Operators*, Theory of Computing,
Vol. 21, Article 9, 2025, `doi:10.4086/toc.2025.v021a009`) over any idempotent strongly
non-commutative congruence `c` on `FreeSemigroup (Fin n)`:

- **Idempotent congruences, increasing words, and matching** (`IsIdempotentCon`, `incWord`,
  `IsMatched`, `incWord_mul_idem`, `isMatched_of_con_incWord`): multiplying two increasing words
  yields an increasing word modulo `c` iff their variable sets are matched.
- **Binary program wire accessors and predicates** (`progGateLeft`, `progGateRight`, `liftWire`,
  `progWireWord`, `IsIncreasingProg`, `IsIncreasingCircuit`, `IsRangeProg`, `IsRangeCircuit`).
- **Lemma 4.13** (`lemma_4_13_prog`, `lemma_4_13`): any increasing binary circuit computing `A x`
  modulo `c` can be transformed into a range circuit of no greater size computing any family of
  maximal contiguous ranges of `A`.
-/

public section

namespace Papers.toc_v021a009

open Cslib.Circuits

/-! ## Idempotent Congruences, Increasing Words, and Matching -/

/-- A congruence `c` on `FreeSemigroup (Fin n)` is *idempotent* if `W * W ~_c W` for all `W`. -/
@[expose] def IsIdempotentCon {n : ℕ} (c : Con (FreeSemigroup (Fin n))) : Prop :=
  ∀ W : FreeSemigroup (Fin n), c (W * W) W

theorem isIdempotentCon_idempotentQuot {n : ℕ} (c : Con (FreeSemigroup (Fin n))) :
    IsIdempotentCon (idempotentQuot c) :=
  fun W ↦ idempotentQuot_mul_self c W

/-- Strictly increasing word formed by multiplying the variables of a nonempty `S : Finset (Fin n)`
in ascending order. -/
def incWord {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) : FreeSemigroup (Fin n) :=
  freeSemigroupOfList (S.sort (· ≤ ·)) (by
    intro h
    obtain ⟨a, ha⟩ := hS
    have hm : a ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr ha
    rw [h] at hm
    cases hm)

theorem wordList_incWord {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    wordList (incWord S hS) = S.sort (· ≤ ·) :=
  wordList_freeSemigroupOfList _ _

theorem wordList_incWord_pairwise {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    (wordList (incWord S hS)).Pairwise (· < ·) := by
  rw [wordList_incWord]
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  exact (hle.and hnd).imp fun {a b} ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2

theorem wordVars_incWord {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    wordVars (incWord S hS) = S := by
  ext a
  rw [mem_wordVars, wordList_incWord, Finset.mem_sort]

theorem incWord_of_singleton {n : ℕ} (j : Fin n) :
    incWord {j} (Finset.singleton_nonempty j) = FreeSemigroup.of j := by
  apply wordList_injective
  rw [wordList_incWord, wordList_of, Finset.sort_singleton]

theorem incWord_congr {n : ℕ} {S₁ S₂ : Finset (Fin n)} (h : S₁ = S₂)
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) :
    incWord S₁ h₁ = incWord S₂ h₂ := by
  subst h; rfl

theorem listFirstOrder_of_nodup {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → listFirstOrder l = l
  | [], _ => listFirstOrder_nil
  | a :: t, hnd => by
    rw [List.nodup_cons] at hnd
    rw [listFirstOrder_cons, listFirstOrder_of_nodup hnd.2]
    congr 1
    rw [List.filter_eq_self]
    intro x hx
    exact decide_eq_true fun heq ↦ hnd.1 (heq ▸ hx)

theorem firstOrder_incWord {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    firstOrder (incWord S hS) = S.sort (· ≤ ·) := by
  rw [firstOrder_eq, wordList_incWord]
  exact listFirstOrder_of_nodup (S.sort_nodup (· ≤ ·))

theorem lastOrder_incWord {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    lastOrder (incWord S hS) = (S.sort (· ≤ ·)).reverse := by
  rw [lastOrder_eq_firstOrder_reverse, firstOrder_eq, wordList_wordReverse, wordList_incWord]
  exact listFirstOrder_of_nodup (List.nodup_reverse.mpr (S.sort_nodup (· ≤ ·)))

private theorem list_eq_of_perm_of_pairwise_lt {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁ = l₂
  | [], l₂, hp, _, _ => hp.nil_eq
  | a :: t₁, [], hp, _, _ => absurd hp.symm.nil_eq (List.cons_ne_nil a t₁).symm
  | a :: t₁, b :: t₂, hp, h₁, h₂ => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      have ha : a ∈ b :: t₂ := hp.subset List.mem_cons_self
      have hb : b ∈ a :: t₁ := hp.symm.subset List.mem_cons_self
      rcases List.mem_cons.mp ha with rfl | ha'
      · rfl
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact absurd (lt_trans (h₁.1 b hb') (h₂.1 a ha')) (lt_irrefl a)
    subst hab
    rw [list_eq_of_perm_of_pairwise_lt (hp.cons_inv) h₁.2 h₂.2]

theorem sort_eq_of_pairwise_lt {n : ℕ} {l : List (Fin n)} {S : Finset (Fin n)}
    (hpw : l.Pairwise (· < ·)) (hmem : ∀ x, x ∈ l ↔ x ∈ S) :
    l = S.sort (· ≤ ·) := by
  have hpw2 : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun {a b} ⟨h1, h2⟩ ↦
      lt_of_le_of_ne h1 h2
  have hperm : l.Perm (S.sort (· ≤ ·)) := by
    rw [List.perm_ext_iff_of_nodup (hpw.imp ne_of_lt) (S.sort_nodup (· ≤ ·))]
    intro x; rw [hmem x, Finset.mem_sort]
  exact list_eq_of_perm_of_pairwise_lt hperm hpw hpw2

theorem rowFilter_nonempty {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m)
    (hi : ∃ j, A i j = true) :
    (Finset.univ.filter fun j : Fin n ↦ A i j = true).Nonempty :=
  let ⟨j, hj⟩ := hi
  ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩

theorem rowWord_eq_incWord {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m)
    (hi : ∃ j, A i j = true) :
    rowWord A i hi =
      incWord (Finset.univ.filter fun j ↦ A i j = true) (rowFilter_nonempty A i hi) := by
  apply wordList_injective
  rw [rowWord_eq, wordList_freeSemigroupOfList, wordList_incWord]
  refine sort_eq_of_pairwise_lt (rowTrueList_pairwise_lt A i) fun j ↦ ?_
  rw [mem_rowTrueList, Finset.mem_filter]
  simp

theorem rangeFilter_nonempty {n : ℕ} (q : Range n) :
    (Finset.univ.filter fun j : Fin n ↦ q.left ≤ j ∧ j ≤ q.right).Nonempty :=
  ⟨q.left, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _, q.le⟩⟩

theorem range_word_eq_incWord {n : ℕ} (q : Range n) :
    q.word = incWord (Finset.univ.filter fun j ↦ q.left ≤ j ∧ j ≤ q.right)
      (rangeFilter_nonempty q) := by
  apply wordList_injective
  rw [Range.word_eq, wordList_freeSemigroupOfList, wordList_incWord]
  have hfin : (List.finRange n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simpa [List.getElem_finRange] using hab
  have hpw : q.toList.Pairwise (· < ·) := by
    rw [Range.toList_eq]; exact hfin.filter _
  refine sort_eq_of_pairwise_lt hpw fun j ↦ ?_
  rw [Range.mem_toList, Finset.mem_filter]
  simp

theorem range_word_singleton {n : ℕ} (j : Fin n) :
    (Range.singleton j).word = FreeSemigroup.of j := by
  rw [range_word_eq_incWord]
  have hset : (Finset.univ.filter fun k : Fin n ↦
      (Range.singleton j).left ≤ k ∧ k ≤ (Range.singleton j).right) = {j} := by
    ext k
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, Range.singleton_left, Range.singleton_right]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ h ▸ ⟨le_refl _, le_refl _⟩⟩
  exact (incWord_congr hset (rangeFilter_nonempty _) (Finset.singleton_nonempty j)).trans
    (incWord_of_singleton j)

theorem incWord_mul_lt {n : ℕ} (S₁ S₂ : Finset (Fin n)) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty)
    (hlt : ∀ x ∈ S₁, ∀ y ∈ S₂, x < y) :
    incWord S₁ h₁ * incWord S₂ h₂ = incWord (S₁ ∪ S₂) (h₁.mono Finset.subset_union_left) := by
  apply wordList_injective
  rw [wordList_mul, wordList_incWord, wordList_incWord, wordList_incWord]
  refine sort_eq_of_pairwise_lt ?_ fun x ↦ ?_
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, fun a ha b hb ↦ ?_⟩
    · exact ((S₁.pairwise_sort (· ≤ ·)).and (S₁.sort_nodup (· ≤ ·))).imp
        fun {a b} ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2
    · exact ((S₂.pairwise_sort (· ≤ ·)).and (S₂.sort_nodup (· ≤ ·))).imp
        fun {a b} ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2
    · exact hlt a ((Finset.mem_sort (· ≤ ·)).mp ha) b ((Finset.mem_sort (· ≤ ·)).mp hb)
  · simp [Finset.mem_sort]

/-- Two variable sets `S₁, S₂ ⊆ Fin n` are *matched* if some (possibly empty) suffix of `S₁` equals
some (possibly empty) prefix of `S₂` with no other overlap: equivalently, `∀ x ∈ S₁, ∀ y ∈ S₂,
y < x → y ∈ S₁ ∧ x ∈ S₂`. -/
@[expose] def IsMatched {n : ℕ} (S₁ S₂ : Finset (Fin n)) : Prop :=
  ∀ x ∈ S₁, ∀ y ∈ S₂, y < x → y ∈ S₁ ∧ x ∈ S₂

theorem incWord_mul_idem {n : ℕ} {c : Con (FreeSemigroup (Fin n))} (hidem : IsIdempotentCon c)
    {S₁ S₂ : Finset (Fin n)} (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty)
    (hm : IsMatched S₁ S₂) :
    c (incWord S₁ h₁ * incWord S₂ h₂) (incWord (S₁ ∪ S₂) (h₁.mono Finset.subset_union_left)) := by
  let L := S₁ \ S₂
  let I := S₁ ∩ S₂
  let R := S₂ \ S₁
  have hLI : ∀ a ∈ L, ∀ b ∈ I, a < b := by
    intro a ha b hb
    rw [Finset.mem_sdiff] at ha; rw [Finset.mem_inter] at hb
    by_contra hge
    have hba : b < a := lt_of_le_of_ne (not_lt.mp hge) (fun h ↦ ha.2 (h ▸ hb.2))
    exact ha.2 (hm a ha.1 b hb.2 hba).2
  have hIR : ∀ b ∈ I, ∀ d ∈ R, b < d := by
    intro b hb d hd
    rw [Finset.mem_inter] at hb; rw [Finset.mem_sdiff] at hd
    by_contra hge
    have hdb : d < b := lt_of_le_of_ne (not_lt.mp hge) (fun h ↦ hd.2 (h ▸ hb.1))
    exact hd.2 (hm b hb.1 d hd.1 hdb).1
  have hLR : ∀ a ∈ L, ∀ d ∈ R, a < d := by
    intro a ha d hd
    rw [Finset.mem_sdiff] at ha hd
    by_contra hge
    have hda : d < a := lt_of_le_of_ne (not_lt.mp hge) (fun h ↦ ha.2 (h ▸ hd.1))
    exact ha.2 (hm a ha.1 d hd.1 hda).2
  have hS1_eq : L ∪ I = S₁ := Finset.sdiff_union_inter S₁ S₂
  have hS2_eq : I ∪ R = S₂ := by
    dsimp only [I, R]
    rw [Finset.union_comm, Finset.inter_comm]
    exact Finset.sdiff_union_inter S₂ S₁
  have hU_eq : L ∪ I ∪ R = S₁ ∪ S₂ := by
    ext x; simp only [L, I, R, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  by_cases hI : I.Nonempty
  · by_cases hL : L.Nonempty
    · have h1_split : incWord S₁ h₁ = incWord L hL * incWord I hI :=
        (incWord_congr hS1_eq.symm h₁ (hL.mono Finset.subset_union_left)).trans
          (incWord_mul_lt L I hL hI hLI).symm
      by_cases hR : R.Nonempty
      · have h2_split : incWord S₂ h₂ = incWord I hI * incWord R hR :=
          (incWord_congr hS2_eq.symm h₂ (hI.mono Finset.subset_union_left)).trans
            (incWord_mul_lt I R hI hR hIR).symm
        have hU_split : incWord (S₁ ∪ S₂) (h₁.mono Finset.subset_union_left) =
            incWord L hL * incWord I hI * incWord R hR := by
          have h12 := incWord_mul_lt L I hL hI hLI
          have h123 := incWord_mul_lt (L ∪ I) R (hL.mono Finset.subset_union_left) hR
            (fun x hx d hd ↦ by
              rcases Finset.mem_union.mp hx with hxL | hxI
              · exact hLR x hxL d hd
              · exact hIR x hxI d hd)
          rw [h12, h123]
          exact incWord_congr hU_eq.symm _ _
        rw [h1_split, h2_split, hU_split]
        have hassoc : (incWord L hL * incWord I hI) * (incWord I hI * incWord R hR) =
            incWord L hL * (incWord I hI * incWord I hI) * incWord R hR := by
          simp [mul_assoc]
        rw [hassoc]
        exact c.mul (c.mul (c.refl _) (hidem (incWord I hI))) (c.refl _)
      · rw [Finset.not_nonempty_iff_eq_empty] at hR
        have h2_eq : I = S₂ := by rw [← hS2_eq, hR, Finset.union_empty]
        have hU_eq' : S₁ ∪ S₂ = S₁ := by
          rw [← hU_eq, hR, Finset.union_empty, hS1_eq]
        rw [h1_split, incWord_congr h2_eq.symm h₂ hI, incWord_congr hU_eq' _ h₁, h1_split,
          mul_assoc]
        exact c.mul (c.refl _) (hidem (incWord I hI))
    · rw [Finset.not_nonempty_iff_eq_empty] at hL
      have h1_eq : I = S₁ := by rw [← hS1_eq, hL, Finset.empty_union]
      by_cases hR : R.Nonempty
      · have h2_split : incWord S₂ h₂ = incWord I hI * incWord R hR :=
          (incWord_congr hS2_eq.symm h₂ (hI.mono Finset.subset_union_left)).trans
            (incWord_mul_lt I R hI hR hIR).symm
        have hU_eq' : S₁ ∪ S₂ = S₂ := by
          rw [← hU_eq, hL, Finset.empty_union, hS2_eq]
        rw [incWord_congr h1_eq.symm h₁ hI, h2_split, incWord_congr hU_eq' _ h₂, h2_split,
          ← mul_assoc]
        exact c.mul (hidem (incWord I hI)) (c.refl _)
      · rw [Finset.not_nonempty_iff_eq_empty] at hR
        have h2_eq : I = S₂ := by rw [← hS2_eq, hR, Finset.union_empty]
        have hU_eq' : S₁ ∪ S₂ = I := by rw [← h1_eq, ← h2_eq, Finset.union_idempotent]
        rw [incWord_congr h1_eq.symm h₁ hI, incWord_congr h2_eq.symm h₂ hI,
          incWord_congr hU_eq' _ hI]
        exact hidem (incWord I hI)
  · rw [Finset.not_nonempty_iff_eq_empty] at hI
    have hlt : ∀ x ∈ S₁, ∀ y ∈ S₂, x < y := by
      intro x hx y hy
      have hne : x ≠ y := fun h ↦ by
        have : x ∈ I := Finset.mem_inter.mpr ⟨hx, h ▸ hy⟩
        rw [hI] at this; exact Finset.notMem_empty x this
      by_contra hge
      have hyx : y < x := lt_of_le_of_ne (not_lt.mp hge) hne.symm
      have : x ∈ I := Finset.mem_inter.mpr ⟨hx, (hm x hx y hy hyx).2⟩
      rw [hI] at this; exact Finset.notMem_empty x this
    rw [incWord_mul_lt S₁ S₂ h₁ h₂ hlt]
    exact c.refl _

/-- In a `Pairwise R` list `l₁ ++ l₂`, every element of `l₁` is `R`-related to every element
of `l₂`. -/
theorem pairwise_rel_of_append {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (hpw : (l₁ ++ l₂).Pairwise R) {a b : α} (ha : a ∈ l₁) (hb : b ∈ l₂) : R a b :=
  (List.pairwise_append.mp hpw).2.2 a ha b hb

theorem isMatched_of_con_incWord {n : ℕ} {c : Con (FreeSemigroup (Fin n))}
    (hc : IsStronglyNonCommutative c) {S₁ S₂ S : Finset (Fin n)}
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) (hS : S.Nonempty)
    (hcon : c (incWord S₁ h₁ * incWord S₂ h₂) (incWord S hS)) :
    IsMatched S₁ S₂ := by
  intro x hx y hy hyx
  constructor
  · by_contra hy1
    have hfo := lemma_4_7_firstOrder hc hcon
    rw [firstOrder_eq, wordList_mul, listFirstOrder_append, firstOrder_incWord] at hfo
    have hpw : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
      simpa [wordList_incWord] using wordList_incWord_pairwise S hS
    rw [← hfo] at hpw
    have hx_mem : x ∈ listFirstOrder (wordList (incWord S₁ h₁)) := by
      rw [mem_listFirstOrder, ← mem_wordVars, wordVars_incWord]; exact hx
    have hy_mem : y ∈ (listFirstOrder (wordList (incWord S₂ h₂))).filter
        (fun z ↦ decide (z ∉ wordList (incWord S₁ h₁))) := by
      rw [List.mem_filter, mem_listFirstOrder, ← mem_wordVars, wordVars_incWord,
        decide_eq_true_eq, ← mem_wordVars, wordVars_incWord]
      exact ⟨hy, hy1⟩
    have hxy : x < y := pairwise_rel_of_append hpw hx_mem hy_mem
    exact absurd (lt_trans hxy hyx) (lt_irrefl x)
  · by_contra hx2
    have hlo := lemma_4_7_lastOrder hc hcon
    rw [lastOrder_eq_firstOrder_reverse, firstOrder_eq, wordList_wordReverse, wordList_mul,
      List.reverse_append, listFirstOrder_append, lastOrder_incWord] at hlo
    have hpw : (S.sort (· ≤ ·)).reverse.Pairwise (· > ·) := by
      rw [List.pairwise_reverse]
      have h := wordList_incWord_pairwise S hS
      rw [wordList_incWord] at h
      exact h.imp fun {a b} hab ↦ hab
    rw [← hlo] at hpw
    have hy_mem : y ∈ listFirstOrder (wordList (incWord S₂ h₂)).reverse := by
      rw [mem_listFirstOrder, List.mem_reverse, ← mem_wordVars, wordVars_incWord]; exact hy
    have hx_mem : x ∈ (listFirstOrder (wordList (incWord S₁ h₁)).reverse).filter
        (fun z ↦ decide (z ∉ (wordList (incWord S₂ h₂)).reverse)) := by
      rw [List.mem_filter, mem_listFirstOrder, List.mem_reverse, ← mem_wordVars, wordVars_incWord,
        decide_eq_true_eq, List.mem_reverse, ← mem_wordVars, wordVars_incWord]
      exact ⟨hx, hx2⟩
    have hyx' : y > x := pairwise_rel_of_append hpw hy_mem hx_mem
    exact absurd (lt_trans hyx hyx') (lt_irrefl y)

/-! ## Binary Program Wire Accessors, Increasing Circuits, and Range Circuits -/

/-- Left input wire of gate `g : Fin s` in `p : Program semigroupBinarySig n s`. -/
def progGateLeft {n : ℕ} : ∀ {s : ℕ}, Program semigroupBinarySig n s → (g : Fin s) → Wire n g.val
  | 0, .empty, g => g.elim0
  | _s + 1, .gate p l, g =>
    Fin.lastCases
      (match l with | ⟨.mul, wires⟩ => wires 0)
      (fun g' ↦ progGateLeft p g') g

/-- Right input wire of gate `g : Fin s` in `p : Program semigroupBinarySig n s`. -/
def progGateRight {n : ℕ} : ∀ {s : ℕ}, Program semigroupBinarySig n s → (g : Fin s) → Wire n g.val
  | 0, .empty, g => g.elim0
  | _s + 1, .gate p l, g =>
    Fin.lastCases
      (match l with | ⟨.mul, wires⟩ => wires 1)
      (fun g' ↦ progGateRight p g') g

/-- Lift a wire `Wire n k` to `Wire n s` for `k ≤ s`. -/
@[expose] def liftWire {n k s : ℕ} (h : k ≤ s) : Wire n k → Wire n s
  | .input j => .input j
  | .gate g => .gate ⟨g.val, lt_of_lt_of_le g.isLt h⟩

theorem liftWire_input {n k s : ℕ} (h : k ≤ s) (j : Fin n) :
    liftWire h (.input j) = .input j := rfl

theorem liftWire_castSucc {n k s : ℕ} (h : k ≤ s) (w : Wire n k) :
    (liftWire h w).castSucc = liftWire (Nat.le_succ_of_le h) w := by
  cases w <;> rfl

/-- Formal word in `FreeSemigroup (Fin n)` computed at wire `w` of a binary program `p`. -/
@[expose] def progWireWord {n s : ℕ} (p : Program semigroupBinarySig n s) (w : Wire n s) :
    FreeSemigroup (Fin n) :=
  p.trace (binSemigroupInterp (FreeSemigroup (Fin n))) FreeSemigroup.of w

theorem eval_eq_progWireWord {n m : ℕ} (circ : BinSemigroupCircuit n m) (i : Fin m) :
    circ.eval (binSemigroupInterp (FreeSemigroup (Fin n))) FreeSemigroup.of i =
      progWireWord circ.program (circ.outputs i) :=
  rfl

theorem progWireWord_input {n s : ℕ} (p : Program semigroupBinarySig n s) (j : Fin n) :
    progWireWord p (.input j) = FreeSemigroup.of j := by
  simp [progWireWord]

theorem progWireWord_gate_last {n s : ℕ} (p : Program semigroupBinarySig n s)
    (wires : Fin 2 → Wire n s) :
    progWireWord (p.gate ⟨.mul, wires⟩) (.gate (Fin.last s)) =
      progWireWord p (wires 0) * progWireWord p (wires 1) := by
  simp only [progWireWord, Program.trace_gate_last]
  rfl

theorem progWireWord_gate_castSucc {n s : ℕ} (p : Program semigroupBinarySig n s)
    (l : Line semigroupBinarySig n s) (w : Wire n s) :
    progWireWord (p.gate l) w.castSucc = progWireWord p w :=
  Program.trace_gate_castSucc p l _ _ w

theorem progWireWord_gate {n : ℕ} :
    ∀ {s : ℕ} (p : Program semigroupBinarySig n s) (g : Fin s),
      progWireWord p (.gate g) =
        progWireWord p (liftWire (le_of_lt g.isLt) (progGateLeft p g)) *
          progWireWord p (liftWire (le_of_lt g.isLt) (progGateRight p g))
  | 0, .empty, g => g.elim0
  | s + 1, .gate p l, g => by
    cases l with
    | mk op wires =>
      cases op
      refine Fin.lastCases ?_ ?_ g
      · simp only [progGateLeft, progGateRight, Fin.lastCases_last]
        have hlift : ∀ w : Wire n s, liftWire (le_of_lt (Fin.last s).isLt) w = w.castSucc := by
          intro w; cases w <;> rfl
        rw [hlift (wires 0), hlift (wires 1),
          progWireWord_gate_last, progWireWord_gate_castSucc, progWireWord_gate_castSucc]
      · intro g'
        have ih := progWireWord_gate p g'
        simp only [progGateLeft, progGateRight, Fin.lastCases_castSucc]
        have hG : (Wire.gate g'.castSucc : Wire n (s + 1)) = (Wire.gate g').castSucc := rfl
        have hL : liftWire (le_of_lt g'.castSucc.isLt) (progGateLeft p g') =
            (liftWire (le_of_lt g'.isLt) (progGateLeft p g')).castSucc :=
          (liftWire_castSucc (le_of_lt g'.isLt) _).symm
        have hR : liftWire (le_of_lt g'.castSucc.isLt) (progGateRight p g') =
            (liftWire (le_of_lt g'.isLt) (progGateRight p g')).castSucc :=
          (liftWire_castSucc (le_of_lt g'.isLt) _).symm
        rw [hG, hL, hR, progWireWord_gate_castSucc, progWireWord_gate_castSucc,
          progWireWord_gate_castSucc]
        exact ih

/-- A binary program `p` is *increasing* modulo `c` if every wire computes a word congruent modulo
`c` to an increasing word `incWord S hS`. -/
@[expose] def IsIncreasingProg {n s : ℕ} (c : Con (FreeSemigroup (Fin n)))
    (p : Program semigroupBinarySig n s) : Prop :=
  ∀ w : Wire n s, ∃ (S : Finset (Fin n)) (hS : S.Nonempty), c (progWireWord p w) (incWord S hS)

/-- A binary circuit is *increasing* modulo `c` if its underlying program is increasing. -/
@[expose] def IsIncreasingCircuit {n m : ℕ} (c : Con (FreeSemigroup (Fin n)))
    (circ : BinSemigroupCircuit n m) : Prop :=
  IsIncreasingProg c circ.program

/-- A binary program `p` is a *range program* modulo `c` if every wire computes a word congruent
modulo `c` to some contiguous range `q.word`. -/
@[expose] def IsRangeProg {n s : ℕ} (c : Con (FreeSemigroup (Fin n)))
    (p : Program semigroupBinarySig n s) : Prop :=
  ∀ w : Wire n s, ∃ q : Range n, c (progWireWord p w) q.word

/-- A binary circuit is a *range circuit* modulo `c` if its underlying program is a range
program. -/
@[expose] def IsRangeCircuit {n m : ℕ} (c : Con (FreeSemigroup (Fin n)))
    (circ : BinSemigroupCircuit n m) : Prop :=
  IsRangeProg c circ.program

/-! ## Maximal Ranges Characterization and Lemma 4.13 -/

/-- Exact characterization of maximal contiguous `true` ranges in row `i` of a `0/1`-matrix `A`. -/
theorem mem_rowRanges_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) (q : Range n) :
    q ∈ rowRanges A i ↔
      (∀ j : Fin n, q.left ≤ j → j ≤ q.right → A i j = true) ∧
      (∀ h : 0 < q.left.val, A i ⟨q.left.val - 1, by omega⟩ = false) ∧
      (∀ h : q.right.val + 1 < n, A i ⟨q.right.val + 1, h⟩ = false) := by
  constructor
  · exact mem_rowRanges_spec A i
  · rintro ⟨h1, h2, h3⟩
    have hmem_l : q.left ∈ rowTrueList A i :=
      (mem_rowTrueList A i q.left).mpr (h1 q.left (le_refl _) q.le)
    rw [← rowRanges_flatMap_toList A i, List.mem_flatMap] at hmem_l
    obtain ⟨q', hq', hlin⟩ := hmem_l
    rw [Range.mem_toList] at hlin
    obtain ⟨h1', h2', h3'⟩ := mem_rowRanges_spec A i hq'
    have hleft_eq : q'.left = q.left := by
      apply Fin.ext
      by_contra hne
      have hlt : q'.left.val < q.left.val := lt_of_le_of_ne hlin.1 hne
      have h0 : 0 < q.left.val := by omega
      have hpred_in : q'.left ≤ ⟨q.left.val - 1, by omega⟩ ∧
          (⟨q.left.val - 1, by omega⟩ : Fin n) ≤ q'.right := by
        change q'.left.val ≤ q.left.val - 1 ∧ q.left.val - 1 ≤ q'.right.val
        have := hlin.2
        omega
      have ht := h1' ⟨q.left.val - 1, by omega⟩ hpred_in.1 hpred_in.2
      have hf := h2 h0
      rw [ht] at hf; cases hf
    have hright_eq : q'.right = q.right := by
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsucc_lt : q'.right.val + 1 < n := by have := q.right.isLt; omega
        have hsucc_in : q.left ≤ ⟨q'.right.val + 1, hsucc_lt⟩ ∧
            (⟨q'.right.val + 1, hsucc_lt⟩ : Fin n) ≤ q.right := by
          change q.left.val ≤ q'.right.val + 1 ∧ q'.right.val + 1 ≤ q.right.val
          have := hlin.2
          omega
        have ht := h1 ⟨q'.right.val + 1, hsucc_lt⟩ hsucc_in.1 hsucc_in.2
        have hf := h3' hsucc_lt
        rw [ht] at hf; cases hf
      · have hsucc_lt : q.right.val + 1 < n := by have := q'.right.isLt; omega
        have hsucc_in : q'.left ≤ ⟨q.right.val + 1, hsucc_lt⟩ ∧
            (⟨q.right.val + 1, hsucc_lt⟩ : Fin n) ≤ q'.right := by
          change q'.left.val ≤ q.right.val + 1 ∧ q.right.val + 1 ≤ q'.right.val
          have := q.le; rw [hleft_eq]; omega
        have ht := h1' ⟨q.right.val + 1, hsucc_lt⟩ hsucc_in.1 hsucc_in.2
        have hf := h3 hsucc_lt
        rw [ht] at hf; cases hf
    have hqq' : q = q' := Range.ext hleft_eq.symm hright_eq.symm
    rw [hqq']
    exact hq'

/-- Maximal contiguous ranges of a subset `S : Finset (Fin n)`. -/
def finsetRanges {n : ℕ} (S : Finset (Fin n)) : List (Range n) :=
  rowRanges (Matrix.of fun (_ : Fin 1) (j : Fin n) ↦ decide (j ∈ S)) 0

theorem mem_finsetRanges_iff {n : ℕ} (S : Finset (Fin n)) (q : Range n) :
    q ∈ finsetRanges S ↔
      (∀ j : Fin n, q.left ≤ j → j ≤ q.right → j ∈ S) ∧
      (∀ h : 0 < q.left.val, (⟨q.left.val - 1, by omega⟩ : Fin n) ∉ S) ∧
      (∀ h : q.right.val + 1 < n, (⟨q.right.val + 1, h⟩ : Fin n) ∉ S) := by
  rw [finsetRanges, mem_rowRanges_iff]
  simp only [Matrix.of_apply, decide_eq_true_eq, decide_eq_false_iff_not]

/-- **Lemma 4.13 (program level)**: Given an increasing binary program `p` of size `s` modulo an
idempotent strongly non-commutative congruence `c`, there is a range program `rp` of size `s' ≤ s`
computing every maximal contiguous range of every wire of `p`. -/
theorem lemma_4_13_prog {n : ℕ} {c : Con (FreeSemigroup (Fin n))}
    (hc : IsStronglyNonCommutative c) (hidem : IsIdempotentCon c) :
    ∀ {s : ℕ} (p : Program semigroupBinarySig n s),
      IsIncreasingProg c p →
      ∃ (s' : ℕ) (rp : Program semigroupBinarySig n s'),
        s' ≤ s ∧
        IsRangeProg c rp ∧
        ∀ (w : Wire n s) (q : Range n),
          q ∈ finsetRanges (wordVars (progWireWord p w)) →
          ∃ u : Wire n s', c (progWireWord rp u) q.word := by
  intro s p
  induction p with
  | empty =>
    intro _
    refine ⟨0, .empty, le_refl 0, fun w ↦ ?_, fun w q hq ↦ ?_⟩
    · cases w with
      | input j =>
        exact ⟨Range.singleton j, by rw [progWireWord_input, range_word_singleton]; exact c.refl _⟩
      | gate g => exact g.elim0
    · cases w with
      | gate g => exact g.elim0
      | input j =>
        rw [progWireWord_input, wordVars_of, mem_finsetRanges_iff] at hq
        have hl : q.left = j := Finset.mem_singleton.mp (hq.1 q.left (le_refl _) q.le)
        have hr : q.right = j := Finset.mem_singleton.mp (hq.1 q.right q.le (le_refl _))
        have hqeq : q = Range.singleton j := Range.ext hl hr
        rw [hqeq]
        exact ⟨.input j, by rw [progWireWord_input, range_word_singleton]; exact c.refl _⟩
  | @gate s p l ih =>
    intro hinc
    cases l with
    | mk op wires =>
      cases op
      have hinc_p : IsIncreasingProg c p := by
        intro w
        obtain ⟨S, hS, hcon⟩ := hinc w.castSucc
        refine ⟨S, hS, ?_⟩
        rwa [← progWireWord_gate_castSucc p ⟨.mul, wires⟩ w]
      obtain ⟨s', rp, hs', hrange_rp, hcov_rp⟩ := ih hinc_p
      let S₁ := wordVars (progWireWord p (wires 0))
      let S₂ := wordVars (progWireWord p (wires 1))
      have hS1 : S₁.Nonempty := wordVars_nonempty _
      have hS2 : S₂.Nonempty := wordVars_nonempty _
      have hcon1 : c (progWireWord p (wires 0)) (incWord S₁ hS1) := by
        obtain ⟨S, hS, hcon⟩ := hinc_p (wires 0)
        have hveq : S₁ = S := (stronglyNonCommutative_wordVars_eq hc hcon).trans
          (wordVars_incWord S hS)
        rwa [incWord_congr hveq hS1 hS]
      have hcon2 : c (progWireWord p (wires 1)) (incWord S₂ hS2) := by
        obtain ⟨S, hS, hcon⟩ := hinc_p (wires 1)
        have hveq : S₂ = S := (stronglyNonCommutative_wordVars_eq hc hcon).trans
          (wordVars_incWord S hS)
        rwa [incWord_congr hveq hS2 hS]
      have hG_word : progWireWord (p.gate ⟨.mul, wires⟩) (.gate (Fin.last s)) =
          progWireWord p (wires 0) * progWireWord p (wires 1) :=
        progWireWord_gate_last p wires
      have hG_vars : wordVars (progWireWord (p.gate ⟨.mul, wires⟩) (.gate (Fin.last s))) =
          S₁ ∪ S₂ := by
        rw [hG_word, wordVars_mul]
      have hmatch : IsMatched S₁ S₂ := by
        obtain ⟨S, hS, hconG⟩ := hinc (.gate (Fin.last s))
        rw [hG_word] at hconG
        exact isMatched_of_con_incWord hc hS1 hS2 hS
          (c.trans (c.symm (c.mul hcon1 hcon2)) hconG)
      have hLR : ∀ a ∈ S₁ \ S₂, ∀ d ∈ S₂ \ S₁, a < d := by
        intro a ha d hd
        rw [Finset.mem_sdiff] at ha hd
        by_contra hge
        have hda : d < a := lt_of_le_of_ne (not_lt.mp hge) (fun h ↦ ha.2 (h ▸ hd.1))
        exact ha.2 (hmatch a ha.1 d hd.1 hda).2
      let isBridge (q : Range n) : Prop :=
        q ∈ finsetRanges (S₁ ∪ S₂) ∧
        (∃ a : Fin n, q.left ≤ a ∧ a ≤ q.right ∧ a ∈ S₁ \ S₂) ∧
        (∃ d : Fin n, q.left ≤ d ∧ d ≤ q.right ∧ d ∈ S₂ \ S₁)
      have hbridge_unique : ∀ q₁ q₂, isBridge q₁ → isBridge q₂ → q₁ = q₂ := by
        intro q₁ q₂ ⟨hq1, ⟨a₁, ha1l, ha1r, ha1⟩, ⟨d₁, hd1l, hd1r, hd1⟩⟩
          ⟨hq2, ⟨a₂, ha2l, ha2r, ha2⟩, ⟨d₂, hd2l, hd2r, hd2⟩⟩
        have h12 : a₁ < d₂ := hLR a₁ ha1 d₂ hd2
        have h21 : a₂ < d₁ := hLR a₂ ha2 d₁ hd1
        let mid : Fin n := max a₁ a₂
        have hmid1 : q₁.left ≤ mid ∧ mid ≤ q₁.right :=
          ⟨le_trans ha1l (le_max_left _ _), max_le ha1r (le_trans (le_of_lt h21) hd1r)⟩
        have hmid2 : q₂.left ≤ mid ∧ mid ≤ q₂.right :=
          ⟨le_trans ha2l (le_max_right _ _), max_le (le_trans (le_of_lt h12) hd2r) ha2r⟩
        rw [mem_finsetRanges_iff] at hq1 hq2
        have hleq : q₁.left = q₂.left := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h0 : 0 < q₂.left.val := by change q₁.left.val < q₂.left.val at hlt; omega
            have hm : (⟨q₂.left.val - 1, by omega⟩ : Fin n) ∈ S₁ ∪ S₂ :=
              hq1.1 _ (by change q₁.left.val ≤ q₂.left.val - 1;
                          change q₁.left.val < q₂.left.val at hlt; omega)
                (by change q₂.left.val - 1 ≤ q₁.right.val
                    have : q₂.left.val ≤ mid.val := hmid2.1
                    have : mid.val ≤ q₁.right.val := hmid1.2
                    omega)
            exact hq2.2.1 h0 hm
          · have h0 : 0 < q₁.left.val := by change q₂.left.val < q₁.left.val at hgt; omega
            have hm : (⟨q₁.left.val - 1, by omega⟩ : Fin n) ∈ S₁ ∪ S₂ :=
              hq2.1 _ (by change q₂.left.val ≤ q₁.left.val - 1;
                          change q₂.left.val < q₁.left.val at hgt; omega)
                (by change q₁.left.val - 1 ≤ q₂.right.val
                    have : q₁.left.val ≤ mid.val := hmid1.1
                    have : mid.val ≤ q₂.right.val := hmid2.2
                    omega)
            exact hq1.2.1 h0 hm
        have hreq : q₁.right = q₂.right := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hlt' : q₁.right.val + 1 < n := by
              change q₁.right.val < q₂.right.val at hlt; have := q₂.right.isLt; omega
            have hm : (⟨q₁.right.val + 1, hlt'⟩ : Fin n) ∈ S₁ ∪ S₂ :=
              hq2.1 _ (by change q₂.left.val ≤ q₁.right.val + 1; rw [← hleq]
                          have : q₁.left.val ≤ q₁.right.val := q₁.le; omega)
                (by change q₁.right.val + 1 ≤ q₂.right.val
                    change q₁.right.val < q₂.right.val at hlt; omega)
            exact hq1.2.2 hlt' hm
          · have hlt' : q₂.right.val + 1 < n := by
              change q₂.right.val < q₁.right.val at hgt; have := q₁.right.isLt; omega
            have hm : (⟨q₂.right.val + 1, hlt'⟩ : Fin n) ∈ S₁ ∪ S₂ :=
              hq1.1 _ (by change q₁.left.val ≤ q₂.right.val + 1; rw [hleq]
                          have : q₂.left.val ≤ q₂.right.val := q₂.le; omega)
                (by change q₂.right.val + 1 ≤ q₁.right.val
                    change q₂.right.val < q₁.right.val at hgt; omega)
            exact hq2.2.2 hlt' hm
        exact Range.ext hleq hreq
      have hnonbridge_cov : ∀ q ∈ finsetRanges (S₁ ∪ S₂), ¬ isBridge q →
          ∃ u : Wire n s', c (progWireWord rp u) q.word := by
        intro q hq hnb
        rw [mem_finsetRanges_iff] at hq
        by_cases hA : ∃ a : Fin n, q.left ≤ a ∧ a ≤ q.right ∧ a ∈ S₁ \ S₂
        · have hnoD : ¬ ∃ d : Fin n, q.left ≤ d ∧ d ≤ q.right ∧ d ∈ S₂ \ S₁ :=
            fun hD ↦ hnb ⟨(mem_finsetRanges_iff (S₁ ∪ S₂) q).mpr hq, hA, hD⟩
          have hq1 : q ∈ finsetRanges S₁ := by
            rw [mem_finsetRanges_iff]
            refine ⟨fun j hl hr ↦ ?_,
              fun h hm ↦ hq.2.1 h (Finset.mem_union_left S₂ hm),
              fun h hm ↦ hq.2.2 h (Finset.mem_union_left S₂ hm)⟩
            have hj := hq.1 j hl hr
            rcases Finset.mem_union.mp hj with h1 | h2
            · exact h1
            · by_contra h1
              exact hnoD ⟨j, hl, hr, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩
          exact hcov_rp (wires 0) q hq1
        · have hq2 : q ∈ finsetRanges S₂ := by
            rw [mem_finsetRanges_iff]
            refine ⟨fun j hl hr ↦ ?_,
              fun h hm ↦ hq.2.1 h (Finset.mem_union_right S₁ hm),
              fun h hm ↦ hq.2.2 h (Finset.mem_union_right S₁ hm)⟩
            have hj := hq.1 j hl hr
            rcases Finset.mem_union.mp hj with h1 | h2
            · by_contra h2
              exact hA ⟨j, hl, hr, Finset.mem_sdiff.mpr ⟨h1, h2⟩⟩
            · exact h2
          exact hcov_rp (wires 1) q hq2
      by_cases hbr : ∃ q : Range n, isBridge q
      · obtain ⟨q, hq_br⟩ := hbr
        have ⟨hq_mem, ⟨a, hal, har, ha⟩, ⟨d, hdl, hdr, hd⟩⟩ := hq_br
        rw [mem_finsetRanges_iff] at hq_mem
        let Q1 : Finset (Fin n) := Finset.univ.filter fun j ↦ q.left ≤ j ∧ j ≤ q.right ∧ j ∈ S₁
        let Q2 : Finset (Fin n) := Finset.univ.filter fun j ↦ q.left ≤ j ∧ j ≤ q.right ∧ j ∈ S₂
        have hQ1_ne : Q1.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hal, har,
          (Finset.mem_sdiff.mp ha).1⟩⟩
        have hQ2_ne : Q2.Nonempty := ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdl, hdr,
          (Finset.mem_sdiff.mp hd).1⟩⟩
        let r₁ : Fin n := Q1.max' hQ1_ne
        let l₂ : Fin n := Q2.min' hQ2_ne
        have hr1_mem : q.left ≤ r₁ ∧ r₁ ≤ q.right ∧ r₁ ∈ S₁ :=
          (Finset.mem_filter.mp (Finset.max'_mem Q1 hQ1_ne)).2
        have hl2_mem : q.left ≤ l₂ ∧ l₂ ≤ q.right ∧ l₂ ∈ S₂ :=
          (Finset.mem_filter.mp (Finset.min'_mem Q2 hQ2_ne)).2
        let q₁ : Range n := ⟨q.left, r₁, hr1_mem.1⟩
        let q₂ : Range n := ⟨l₂, q.right, hl2_mem.2.1⟩
        have hq1_mem : q₁ ∈ finsetRanges S₁ := by
          rw [mem_finsetRanges_iff]
          refine ⟨fun j hjl hjr ↦ ?_,
            fun h hm ↦ hq_mem.2.1 h (Finset.mem_union_left S₂ hm),
            fun h hm ↦ ?_⟩
          · have hj := hq_mem.1 j hjl (le_trans hjr hr1_mem.2.1)
            rcases Finset.mem_union.mp hj with h1 | h2
            · exact h1
            · by_cases hjeq : j = r₁
              · exact hjeq ▸ hr1_mem.2.2
              · exact (hmatch r₁ hr1_mem.2.2 j h2 (lt_of_le_of_ne hjr hjeq)).1
          · have hlt_r : r₁ < d := by
              by_contra hge
              have hle : d ≤ r₁ := not_lt.mp hge
              have hhd := Finset.mem_sdiff.mp hd
              have hdl' : d < r₁ := lt_of_le_of_ne hle (fun h ↦ hhd.2 (h ▸ hr1_mem.2.2))
              exact hhd.2 (hmatch r₁ hr1_mem.2.2 d hhd.1 hdl').1
            have hsucc_le : (⟨r₁.val + 1, h⟩ : Fin n) ≤ q.right := by
              change r₁.val + 1 ≤ q.right.val
              have : r₁.val < d.val := hlt_r
              have : d.val ≤ q.right.val := hdr
              omega
            have hin : (⟨r₁.val + 1, h⟩ : Fin n) ∈ Q1 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by change q.left.val ≤ r₁.val + 1; have : q.left.val ≤ r₁.val := hr1_mem.1; omega,
                hsucc_le, hm⟩
            have hle_max := Finset.le_max' Q1 _ hin
            change r₁.val + 1 ≤ r₁.val at hle_max
            omega
        have hq2_mem : q₂ ∈ finsetRanges S₂ := by
          rw [mem_finsetRanges_iff]
          refine ⟨fun j hjl hjr ↦ ?_,
            fun h hm ↦ ?_,
            fun h hm ↦ hq_mem.2.2 h (Finset.mem_union_right S₁ hm)⟩
          · have hj := hq_mem.1 j (le_trans hl2_mem.1 hjl) hjr
            rcases Finset.mem_union.mp hj with h1 | h2
            · by_cases hjeq : j = l₂
              · exact hjeq ▸ hl2_mem.2.2
              · exact (hmatch j h1 l₂ hl2_mem.2.2 (lt_of_le_of_ne hjl (Ne.symm hjeq))).2
            · exact h2
          · have ha_lt : a < l₂ := by
              by_contra hge
              have hle : l₂ ≤ a := not_lt.mp hge
              have hha := Finset.mem_sdiff.mp ha
              have hlt' : l₂ < a := lt_of_le_of_ne hle (fun h ↦ hha.2 (h ▸ hl2_mem.2.2))
              exact hha.2 (hmatch a hha.1 l₂ hl2_mem.2.2 hlt').2
            have hpred_ge : q.left ≤ (⟨l₂.val - 1, by omega⟩ : Fin n) := by
              change q.left.val ≤ l₂.val - 1
              have : a.val < l₂.val := ha_lt
              have : q.left.val ≤ a.val := hal
              omega
            have hin : (⟨l₂.val - 1, by omega⟩ : Fin n) ∈ Q2 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpred_ge,
                by change l₂.val - 1 ≤ q.right.val
                   have : l₂.val ≤ q.right.val := hl2_mem.2.1; omega,
                hm⟩
            have hge_min := Finset.min'_le Q2 _ hin
            change l₂.val ≤ l₂.val - 1 at hge_min
            omega
        obtain ⟨u₁, hu₁⟩ := hcov_rp (wires 0) q₁ hq1_mem
        obtain ⟨u₂, hu₂⟩ := hcov_rp (wires 1) q₂ hq2_mem
        have hq12_con : c (q₁.word * q₂.word) q.word := by
          rw [range_word_eq_incWord q₁, range_word_eq_incWord q₂, range_word_eq_incWord q]
          let R1 := Finset.univ.filter fun j : Fin n ↦ q₁.left ≤ j ∧ j ≤ q₁.right
          let R2 := Finset.univ.filter fun j : Fin n ↦ q₂.left ≤ j ∧ j ≤ q₂.right
          let R0 := Finset.univ.filter fun j : Fin n ↦ q.left ≤ j ∧ j ≤ q.right
          have hR_match : IsMatched R1 R2 := by
            intro x hx y hy hyx
            have hx' := (Finset.mem_filter.mp hx).2
            have hy' := (Finset.mem_filter.mp hy).2
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hl2_mem.1 hy'.1,
                le_trans (le_of_lt hyx) hx'.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hy'.1 (le_of_lt hyx),
                le_trans hx'.2 hr1_mem.2.1⟩⟩
          have hR_union : R1 ∪ R2 = R0 := by
            ext j
            simp only [R1, R2, R0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              q₁, q₂]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact ⟨h1, le_trans h2 hr1_mem.2.1⟩
              · exact ⟨le_trans hl2_mem.1 h1, h2⟩
            · rintro ⟨hl, hr⟩
              rcases Finset.mem_union.mp (hq_mem.1 j hl hr) with h1 | h2
              · left; exact ⟨hl, Finset.le_max' Q1 j (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hl, hr, h1⟩)⟩
              · right; exact ⟨Finset.min'_le Q2 j (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hl, hr, h2⟩), hr⟩
          have hm := incWord_mul_idem hidem (rangeFilter_nonempty q₁) (rangeFilter_nonempty q₂)
            hR_match
          rwa [incWord_congr hR_union _ (rangeFilter_nonempty q)] at hm
        let newWires : Fin 2 → Wire n s' := fun i ↦ if i.val = 0 then u₁ else u₂
        let newLine : Line semigroupBinarySig n s' := ⟨.mul, newWires⟩
        have hlast_rp : progWireWord (rp.gate newLine) (.gate (Fin.last s')) =
            progWireWord rp u₁ * progWireWord rp u₂ :=
          progWireWord_gate_last rp newWires
        refine ⟨s' + 1, rp.gate newLine, by omega, fun u ↦ ?_, fun w q' hq' ↦ ?_⟩
        · cases u with
          | input j =>
            exact ⟨Range.singleton j,
              by rw [progWireWord_input, range_word_singleton]; exact c.refl _⟩
          | gate g =>
            refine Fin.lastCases ?_ ?_ g
            · refine ⟨q, ?_⟩
              rw [hlast_rp]
              exact c.trans (c.mul hu₁ hu₂) hq12_con
            · intro g'
              obtain ⟨q0, hq0⟩ := hrange_rp (.gate g')
              refine ⟨q0, ?_⟩
              change c (progWireWord (rp.gate newLine) (Wire.gate g').castSucc) q0.word
              rwa [progWireWord_gate_castSucc]
        · cases w with
          | input j =>
            obtain ⟨u, hu⟩ := hcov_rp (.input j) q' (by simpa [progWireWord_input] using hq')
            exact ⟨u.castSucc, by rwa [progWireWord_gate_castSucc]⟩
          | gate g =>
            refine Fin.lastCases ?_ ?_ g hq'
            · intro hq'
              rw [hG_vars] at hq'
              by_cases hbr' : isBridge q'
              · have heq : q' = q := hbridge_unique q' q hbr' hq_br
                subst heq
                refine ⟨.gate (Fin.last s'), ?_⟩
                rw [hlast_rp]
                exact c.trans (c.mul hu₁ hu₂) hq12_con
              · obtain ⟨u, hu⟩ := hnonbridge_cov q' hq' hbr'
                exact ⟨u.castSucc, by rwa [progWireWord_gate_castSucc]⟩
            · intro g' hq'
              have hcs_p : progWireWord (p.gate ⟨.mul, wires⟩) (.gate g'.castSucc) =
                  progWireWord p (.gate g') :=
                progWireWord_gate_castSucc p ⟨.mul, wires⟩ (.gate g')
              rw [hcs_p] at hq'
              obtain ⟨u, hu⟩ := hcov_rp (.gate g') q' hq'
              exact ⟨u.castSucc, by rwa [progWireWord_gate_castSucc]⟩
      · refine ⟨s', rp, by omega, hrange_rp, fun w q' hq' ↦ ?_⟩
        cases w with
        | input j => exact hcov_rp (.input j) q' (by simpa [progWireWord_input] using hq')
        | gate g =>
          refine Fin.lastCases ?_ ?_ g hq'
          · intro hq'
            rw [hG_vars] at hq'
            exact hnonbridge_cov q' hq' (fun h ↦ hbr ⟨q', h⟩)
          · intro g' hq'
            have hcs_p : progWireWord (p.gate ⟨.mul, wires⟩) (.gate g'.castSucc) =
                progWireWord p (.gate g') :=
              progWireWord_gate_castSucc p ⟨.mul, wires⟩ (.gate g')
            rw [hcs_p] at hq'
            exact hcov_rp (.gate g') q' hq'

/-- **Lemma 4.13**: Given an increasing binary circuit `circ` computing `A x` modulo an idempotent
strongly non-commutative congruence `c` and any `r` target ranges `qs` drawn from the maximal
ranges of `A`, there is a range circuit `rc` of size `≤ circ.size` computing `qs` modulo `c`. -/
theorem lemma_4_13 {m n r : ℕ} {c : Con (FreeSemigroup (Fin n))}
    (hc : IsStronglyNonCommutative c) (hidem : IsIdempotentCon c)
    (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A)
    (circ : BinSemigroupCircuit n m) (hcirc : ComputesMatrixMod circ c A hA)
    (hinc : IsIncreasingCircuit c circ)
    (qs : Fin r → Range n) (hqs : ∀ k : Fin r, ∃ i : Fin m, qs k ∈ rowRanges A i) :
    ∃ rc : BinSemigroupCircuit n r,
      rc.size ≤ circ.size ∧
      IsRangeCircuit c rc ∧
      ComputesRangesMod rc c qs := by
  classical
  obtain ⟨s', rp, hs', hrange_rp, hcov_rp⟩ := lemma_4_13_prog hc hidem circ.program hinc
  have hwire : ∀ k : Fin r, ∃ u : Wire n s', c (progWireWord rp u) (qs k).word := by
    intro k
    obtain ⟨i, hi⟩ := hqs k
    have hvars : wordVars (progWireWord circ.program (circ.outputs i)) =
        Finset.univ.filter fun j ↦ A i j = true := by
      have h1 := stronglyNonCommutative_wordVars_eq hc (hcirc i)
      rw [eval_eq_progWireWord] at h1
      rw [h1, rowWord_eq_incWord A i (hA i), wordVars_incWord]
    have hq_fr : qs k ∈ finsetRanges (wordVars (progWireWord circ.program (circ.outputs i))) := by
      rw [hvars, mem_finsetRanges_iff]
      rw [mem_rowRanges_iff] at hi
      refine ⟨fun j hl hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1 j hl hr⟩,
        fun h hm ↦ (by
          have ht := (Finset.mem_filter.mp hm).2
          have hf := hi.2.1 h
          rw [ht] at hf; cases hf),
        fun h hm ↦ (by
          have ht := (Finset.mem_filter.mp hm).2
          have hf := hi.2.2 h
          rw [ht] at hf; cases hf)⟩
    exact hcov_rp (circ.outputs i) (qs k) hq_fr
  choose outs houts using hwire
  exact ⟨{ size := s', program := rp, outputs := outs }, hs', hrange_rp, houts⟩

end Papers.toc_v021a009
