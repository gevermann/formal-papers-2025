module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa A. Huggan, M. E. Messinger, Dylan
   Pearson, "A note on the strength of a hypercube", arXiv:2507.21908,
   https://arxiv.org/abs/2507.21908. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21908.Bitstring

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Fixed-Weight Lexicographic and Reverse-Lexicographic Sequences $S_n^i$ and $R_n^i$

This module formalizes the fixed-weight binary-string sequences $S_n^i$ and $R_n^i$ of Huggan,
Messinger, and Pearson (`arXiv:2507.21908`):

- `lexAllStrings`: all $2^n$ strings of length $n$ in strictly increasing lexicographic order.
- `lexWeightList` ($S_n^i$) and `revLexWeightList` ($R_n^i$): all $n$-bit strings of Hamming
  weight $i$ in lexicographic and reverse-lexicographic order, their lengths $\binom{n}{i}$,
  top-weight singleton characterization `lexWeightList_self_eq_revLexWeightList`, recursive prefix
  decompositions, and complement-reversal duality (`lexWeightList_complement`).

## Main declarations

- `Papers.arxiv_2507_21908.lexAllStrings`, `Papers.arxiv_2507_21908.lexWeightList`,
  `Papers.arxiv_2507_21908.revLexWeightList`.
- `Papers.arxiv_2507_21908.card_filter_bitWeight_eq`,
  `Papers.arxiv_2507_21908.lexWeightList_length`,
  `Papers.arxiv_2507_21908.revLexWeightList_length`.
- `Papers.arxiv_2507_21908.lexWeightList_self_eq_revLexWeightList`,
  `Papers.arxiv_2507_21908.lexWeightList_complement`,
  `Papers.arxiv_2507_21908.revLexWeightList_succ`,
  `Papers.arxiv_2507_21908.lexWeightList_succ`,
  `Papers.arxiv_2507_21908.lexWeightList_succ_zero`.

## Source correspondence

Corresponds to `Strength_MessingerHuggan.tex` (`arXiv:2507.21908`,
Section 2):
- `\label{sec:defn}`: `Papers.arxiv_2507_21908.lexWeightList` ($S_n^i$),
  `Papers.arxiv_2507_21908.revLexWeightList` ($R_n^i$), and
  `Papers.arxiv_2507_21908.lexWeightList_self_eq_revLexWeightList` ($S_n^n = R_n^n$).
- `\label{lemma0.1}`: `Papers.arxiv_2507_21908.lexWeightList_complement` (strengthened without the
  unnecessary parity, positivity, and non-midpoint restrictions).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_21908

open Finset SimpleGraph
open scoped Papers.arxiv_2507_21908

/-! ### Fixed-Weight Lexicographic and Reverse-Lexicographic Sequences $S_n^i$ and $R_n^i$ -/

section WeightLists

/-- All `2 ^ n` bitstrings of length `n` listed in strictly increasing lexicographic order. -/
@[expose]
def lexAllStrings : (n : ℕ) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 => (lexAllStrings n).map (Fin.cons false) ++ (lexAllStrings n).map (Fin.cons true)

/-- The sequence $S_n^i$ of all `n`-bit strings of Hamming weight `i` in lexicographic order. -/
@[expose]
def lexWeightList (n i : ℕ) : List (Fin n → Bool) :=
  (lexAllStrings n).filter fun x ↦ decide (bitWeight x = i)

/-- The sequence $R_n^i$ of all `n`-bit strings of Hamming weight `i` in reverse lexicographic
order. -/
@[expose]
def revLexWeightList (n i : ℕ) : List (Fin n → Bool) :=
  (lexWeightList n i).reverse

/-- Definitional expansion of `lexWeightList`. -/
theorem lexWeightList_def (n i : ℕ) :
    lexWeightList n i = (lexAllStrings n).filter fun x ↦ decide (bitWeight x = i) := rfl

/-- Definitional expansion of `revLexWeightList`. -/
theorem revLexWeightList_def (n i : ℕ) :
    revLexWeightList n i = (lexWeightList n i).reverse := rfl

/-- Every `n`-bit string belongs to `lexAllStrings n`. -/
theorem mem_lexAllStrings {n : ℕ} (x : Fin n → Bool) : x ∈ lexAllStrings n := by
  induction n with
  | zero =>
    simp only [lexAllStrings, List.mem_singleton]
    ext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [lexAllStrings, List.mem_append, List.mem_map, List.mem_map]
    cases hx0 : x 0 with
    | false =>
      refine Or.inl ⟨Fin.tail x, ih (Fin.tail x), ?_⟩
      simpa only [hx0] using Fin.cons_self_tail x
    | true =>
      refine Or.inr ⟨Fin.tail x, ih (Fin.tail x), ?_⟩
      simpa only [hx0] using Fin.cons_self_tail x

/-- `lexAllStrings n` is strictly sorted in lexicographic order. -/
theorem lexAllStrings_pairwise (n : ℕ) :
    (lexAllStrings n).Pairwise (fun x y : Fin n → Bool ↦ toLex x < toLex y) := by
  induction n with
  | zero => simp [lexAllStrings]
  | succ n ih =>
    rw [lexAllStrings, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.Pairwise.map (Fin.cons (α := fun _ ↦ Bool) false)
        (fun {x y} h ↦ (toLex_cons_same_lt_iff false).mpr h) ih
    · exact List.Pairwise.map (Fin.cons (α := fun _ ↦ Bool) true)
        (fun {x y} h ↦ (toLex_cons_same_lt_iff true).mpr h) ih
    · intro a ha b hb
      rw [List.mem_map] at ha hb
      obtain ⟨x, _, rfl⟩ := ha
      obtain ⟨y, _, rfl⟩ := hb
      exact toLex_cons_false_lt_true x y

/-- `lexAllStrings n` has no duplicates. -/
theorem lexAllStrings_nodup (n : ℕ) : (lexAllStrings n).Nodup :=
  (lexAllStrings_pairwise n).imp fun h ↦ fun heq ↦ (lt_irrefl _) (heq ▸ h)

/-- `lexAllStrings n` has length `2 ^ n`. -/
@[simp]
theorem lexAllStrings_length (n : ℕ) : (lexAllStrings n).length = 2 ^ n := by
  induction n with
  | zero => simp [lexAllStrings]
  | succ n ih => simp [lexAllStrings, ih, pow_succ]; ring

/-- Membership in `lexWeightList n i`. -/
@[simp]
theorem mem_lexWeightList {n i : ℕ} {x : Fin n → Bool} :
    x ∈ lexWeightList n i ↔ bitWeight x = i := by
  simp [lexWeightList_def, mem_lexAllStrings]

/-- Membership in `revLexWeightList n i`. -/
@[simp]
theorem mem_revLexWeightList {n i : ℕ} {x : Fin n → Bool} :
    x ∈ revLexWeightList n i ↔ bitWeight x = i := by
  simp [revLexWeightList_def]

/-- `lexWeightList n i` is strictly sorted in lexicographic order. -/
theorem lexWeightList_pairwise (n i : ℕ) :
    (lexWeightList n i).Pairwise (fun x y : Fin n → Bool ↦ toLex x < toLex y) :=
  (lexAllStrings_pairwise n).filter _

/-- `lexWeightList n i` has no duplicates. -/
theorem lexWeightList_nodup (n i : ℕ) : (lexWeightList n i).Nodup :=
  (lexAllStrings_nodup n).filter _

/-- `revLexWeightList n i` is strictly sorted in reverse lexicographic order. -/
theorem revLexWeightList_pairwise (n i : ℕ) :
    (revLexWeightList n i).Pairwise (fun x y : Fin n → Bool ↦ toLex y < toLex x) := by
  rw [revLexWeightList_def, List.pairwise_reverse]
  exact (lexWeightList_pairwise n i).imp fun h ↦ h

/-- `revLexWeightList n i` has no duplicates. -/
theorem revLexWeightList_nodup (n i : ℕ) : (revLexWeightList n i).Nodup :=
  List.nodup_reverse.mpr (lexWeightList_nodup n i)

private lemma list_eq_of_pairwise_of_forall_mem {α : Type*} {r : α → α → Prop}
    (hasym : ∀ a b : α, r a b → ¬ r b a)
    {l₁ l₂ : List α} (h₁ : l₁.Pairwise r) (h₂ : l₂.Pairwise r)
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t₂ => exact absurd ((hmem b).mpr List.mem_cons_self) List.not_mem_nil
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) List.not_mem_nil
    | cons b t₂ =>
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | hat₂
        · rfl
        · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hbt₁
          · rfl
          · exact absurd ((List.pairwise_cons.mp h₁).1 b hbt₁)
              (hasym b a ((List.pairwise_cons.mp h₂).1 a hat₂))
      subst hab
      congr 1
      have hnd₁ := (List.pairwise_cons.mp h₁).1
      have hnd₂ := (List.pairwise_cons.mp h₂).1
      refine ih (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2 fun x ↦ ?_
      by_cases hxa : x = a
      · subst hxa
        exact ⟨fun hx ↦ absurd (hnd₁ x hx) (fun h ↦ hasym x x h h),
          fun hx ↦ absurd (hnd₂ x hx) (fun h ↦ hasym x x h h)⟩
      · have := hmem x
        simp_all

/-- Exact cardinality `n.choose i` of the fixed-weight slice `{x : Fin n → Bool | bitWeight x = i}`.
-/
theorem card_filter_bitWeight_eq (n i : ℕ) :
    #(Finset.univ.filter fun x : Fin n → Bool ↦ bitWeight x = i) = n.choose i := by
  have heq :
      #(Finset.univ.filter fun x : Fin n → Bool ↦ bitWeight x = i) =
        #((Finset.univ : Finset (Fin n)).powersetCard i) := by
    refine Finset.card_bij (fun x _ ↦ Finset.univ.filter fun r ↦ x r = true) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x₁ _ x₂ _ h
      ext r
      have hr : r ∈ Finset.univ.filter (fun j ↦ x₁ j = true) ↔
          r ∈ Finset.univ.filter (fun j ↦ x₂ j = true) := by rw [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      cases hx₁ : x₁ r <;> cases hx₂ : x₂ r <;> simp_all
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      let x : Fin n → Bool := fun r ↦ decide (r ∈ s)
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [bitWeight_def]
        have hfilt : (Finset.univ.filter fun r ↦ x r = true) = s := by ext r; simp [x]
        rw [hfilt, hs.2]
      · ext r; simp [x]
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Length of `lexWeightList n i` ($S_n^i$) equals `n.choose i`. -/
@[simp]
theorem lexWeightList_length (n i : ℕ) : (lexWeightList n i).length = n.choose i := by
  rw [← List.toFinset_card_of_nodup (lexWeightList_nodup n i)]
  have htoFin : (lexWeightList n i).toFinset =
      Finset.univ.filter fun x : Fin n → Bool ↦ bitWeight x = i := by
    ext x
    simp
  rw [htoFin, card_filter_bitWeight_eq]

/-- Length of `revLexWeightList n i` ($R_n^i$) equals `n.choose i`. -/
@[simp]
theorem revLexWeightList_length (n i : ℕ) : (revLexWeightList n i).length = n.choose i := by
  simp [revLexWeightList_def]

/-- For every `n`, both $S_n^n$ (`lexWeightList n n`) and $R_n^n$ (`revLexWeightList n n`)
consist solely of the all-ones string of weight `n`. -/
theorem lexWeightList_self_eq_revLexWeightList (n : ℕ) :
    lexWeightList n n = [fun _ ↦ true] ∧ revLexWeightList n n = [fun _ ↦ true] := by
  have hS : lexWeightList n n = [fun _ ↦ true] := by
    refine list_eq_of_pairwise_of_forall_mem (fun a b hab hba ↦ lt_asymm hab hba)
      (lexWeightList_pairwise n n) (List.pairwise_singleton _ _) fun x ↦ ?_
    rw [mem_lexWeightList, List.mem_singleton]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ bitWeight_const_true n⟩
    ext i
    have hcompl : bitWeight (bitCompl x) = 0 := by
      rw [bitWeight_bitCompl, hx, Nat.sub_self]
    rw [bitWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcompl
    have hi := hcompl (Finset.mem_univ i)
    simp only [bitCompl_apply, Bool.not_eq_true'] at hi
    cases hxi : x i <;> simp_all
  refine ⟨hS, ?_⟩
  rw [revLexWeightList_def, hS, List.reverse_singleton]

/-- For every `m` and `j ≤ m`, one's complement maps the reverse of `lexWeightList m j` onto
`lexWeightList m (m - j)`, identifies `revLexWeightList m j` as the reverse of `lexWeightList m j`,
and maps `lexWeightList m j` onto `revLexWeightList m (m - j)`. -/
theorem lexWeightList_complement (m j : ℕ) (hj : j ≤ m) :
    lexWeightList m (m - j) = (lexWeightList m j).reverse.map bitCompl ∧
      revLexWeightList m j = (lexWeightList m j).reverse ∧
      revLexWeightList m (m - j) = (lexWeightList m j).map bitCompl := by
  have hS : lexWeightList m (m - j) = (revLexWeightList m j).map bitCompl := by
    refine list_eq_of_pairwise_of_forall_mem (fun a b hab hba ↦ lt_asymm hab hba)
      (lexWeightList_pairwise m (m - j)) ?_ ?_
    · refine List.Pairwise.map bitCompl (fun {a b} h ↦ toLex_bitCompl_lt_iff.mpr h)
        (revLexWeightList_pairwise m j)
    · intro x
      rw [mem_lexWeightList, List.mem_map]
      refine ⟨fun hx ↦ ⟨bitCompl x, ?_, bitCompl_bitCompl x⟩, ?_⟩
      · rw [mem_revLexWeightList, bitWeight_bitCompl, hx]
        omega
      · rintro ⟨y, hy, rfl⟩
        rw [mem_revLexWeightList] at hy
        rw [bitWeight_bitCompl, hy]
  refine ⟨by simpa only [revLexWeightList_def] using hS, rfl, ?_⟩
  rw [revLexWeightList_def, hS, revLexWeightList_def, List.map_reverse, List.reverse_reverse]

private lemma bitWeight_tail_of_head_false {n i : ℕ} {x : Fin (n + 1) → Bool}
    (hx : bitWeight x = i) (hx0 : x 0 = false) : bitWeight (Fin.tail x) = i := by
  have hcons : Fin.cons false (Fin.tail x) = x := by
    simpa only [hx0] using Fin.cons_self_tail x
  have hw := congrArg bitWeight hcons
  rw [bitWeight_cons, hx] at hw
  simpa only [Bool.toNat_false, zero_add] using hw

private lemma bitWeight_tail_of_head_true {n i : ℕ} {x : Fin (n + 1) → Bool}
    (hx : bitWeight x = i) (hx0 : x 0 = true) : bitWeight (Fin.tail x) = i - 1 := by
  have hcons : Fin.cons true (Fin.tail x) = x := by
    simpa only [hx0] using Fin.cons_self_tail x
  have hw := congrArg bitWeight hcons
  rw [bitWeight_cons, hx] at hw
  simp only [Bool.toNat_true] at hw
  omega

/-- One-step prefix decomposition of `revLexWeightList (n + 1) i` into `1`-prefixed and
`0`-prefixed blocks (`R_{n+1}^i = 1·R_n^{i-1} ++ 0·R_n^i`). -/
theorem revLexWeightList_succ (n i : ℕ) (hi : 1 ≤ i) :
    revLexWeightList (n + 1) i =
      (revLexWeightList n (i - 1)).map (Fin.cons true) ++
        (revLexWeightList n i).map (Fin.cons false) := by
  refine list_eq_of_pairwise_of_forall_mem (fun a b hab hba ↦ lt_asymm hab hba)
    (revLexWeightList_pairwise (n + 1) i) ?_ ?_
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.Pairwise.map (Fin.cons (α := fun _ ↦ Bool) true)
        (fun {a b} h ↦ (toLex_cons_same_lt_iff true).mpr h) (revLexWeightList_pairwise n (i - 1))
    · exact List.Pairwise.map (Fin.cons (α := fun _ ↦ Bool) false)
        (fun {a b} h ↦ (toLex_cons_same_lt_iff false).mpr h) (revLexWeightList_pairwise n i)
    · intro a ha b hb
      rw [List.mem_map] at ha hb
      obtain ⟨x, _, rfl⟩ := ha
      obtain ⟨y, _, rfl⟩ := hb
      exact toLex_cons_false_lt_true y x
  · intro x
    rw [mem_revLexWeightList, List.mem_append, List.mem_map, List.mem_map]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · cases hx0 : x 0 with
      | true =>
        exact Or.inl ⟨Fin.tail x, mem_revLexWeightList.mpr (bitWeight_tail_of_head_true hx hx0),
          by simpa only [hx0] using Fin.cons_self_tail x⟩
      | false =>
        exact Or.inr ⟨Fin.tail x, mem_revLexWeightList.mpr (bitWeight_tail_of_head_false hx hx0),
          by simpa only [hx0] using Fin.cons_self_tail x⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · rw [mem_revLexWeightList] at hw
        rw [bitWeight_cons, hw]
        simp only [Bool.toNat_true]
        omega
      · rw [mem_revLexWeightList] at hw
        rw [bitWeight_cons, hw]
        simp

/-- One-step prefix decomposition of `lexWeightList (n + 1) j` into `0`-prefixed and `1`-prefixed
blocks (`S_{n+1}^j = 0·S_n^j ++ 1·S_n^{j-1}`). -/
theorem lexWeightList_succ (n j : ℕ) (hj : 1 ≤ j) :
    lexWeightList (n + 1) j =
      (lexWeightList n j).map (Fin.cons false) ++
        (lexWeightList n (j - 1)).map (Fin.cons true) := by
  refine list_eq_of_pairwise_of_forall_mem (fun a b hab hba ↦ lt_asymm hab hba)
    (lexWeightList_pairwise (n + 1) j) ?_ ?_
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.Pairwise.map (Fin.cons (α := fun _ ↦ Bool) false)
        (fun {a b} h ↦ (toLex_cons_same_lt_iff false).mpr h) (lexWeightList_pairwise n j)
    · exact List.Pairwise.map (Fin.cons (α := fun _ ↦ Bool) true)
        (fun {a b} h ↦ (toLex_cons_same_lt_iff true).mpr h) (lexWeightList_pairwise n (j - 1))
    · intro a ha b hb
      rw [List.mem_map] at ha hb
      obtain ⟨x, _, rfl⟩ := ha
      obtain ⟨y, _, rfl⟩ := hb
      exact toLex_cons_false_lt_true x y
  · intro x
    rw [mem_lexWeightList, List.mem_append, List.mem_map, List.mem_map]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · cases hx0 : x 0 with
      | false =>
        exact Or.inl ⟨Fin.tail x, mem_lexWeightList.mpr (bitWeight_tail_of_head_false hx hx0),
          by simpa only [hx0] using Fin.cons_self_tail x⟩
      | true =>
        exact Or.inr ⟨Fin.tail x, mem_lexWeightList.mpr (bitWeight_tail_of_head_true hx hx0),
          by simpa only [hx0] using Fin.cons_self_tail x⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · rw [mem_lexWeightList] at hw
        rw [bitWeight_cons, hw]
        simp
      · rw [mem_lexWeightList] at hw
        rw [bitWeight_cons, hw]
        simp only [Bool.toNat_true]
        omega

/-- At `j = 0`, `lexWeightList (n + 1) 0` consists solely of `0`-prefixed `lexWeightList n 0`. -/
theorem lexWeightList_succ_zero (n : ℕ) :
    lexWeightList (n + 1) 0 = (lexWeightList n 0).map (Fin.cons false) := by
  refine list_eq_of_pairwise_of_forall_mem (fun a b hab hba ↦ lt_asymm hab hba)
    (lexWeightList_pairwise (n + 1) 0)
    (List.Pairwise.map (Fin.cons (α := fun _ ↦ Bool) false)
      (fun {a b} h ↦ (toLex_cons_same_lt_iff false).mpr h) (lexWeightList_pairwise n 0)) ?_
  intro x
  rw [mem_lexWeightList, List.mem_map]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hx0 : x 0 = false := by
      cases h0 : x 0
      · rfl
      · have hpos : 1 ≤ bitWeight x := by
          rw [bitWeight_def]
          exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
        omega
    exact ⟨Fin.tail x, mem_lexWeightList.mpr (bitWeight_tail_of_head_false hx hx0),
      by simpa only [hx0] using Fin.cons_self_tail x⟩
  · rintro ⟨w, hw, rfl⟩
    rw [mem_lexWeightList] at hw
    simp [hw]

end WeightLists

end Papers.arxiv_2507_21908
