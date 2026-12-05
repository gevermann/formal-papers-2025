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

public import Papers.toc_v021a009.Defs
public import Mathlib.GroupTheory.Congruence.Defs
public import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Infix

/-!
# Faithful and Strongly Non-Commutative Semigroups

This module formalizes Sections 4.1 and 4.3 of Kulikov–Mikhailin–Mokhov–Podolskii (*Complexity
of Linear Operators*, Theory of Computing, Vol. 21, Article 9, 2025,
`doi:10.4086/toc.2025.v021a009`):

- The relatively free semigroup `X_{S, n}` realized as the quotient of `FreeSemigroup (Fin n)` by
  the identity congruence `semigroupIdentCon S n` (§4.1);
- Faithful commutative semigroups (**Definition 4.2**);
- Initial/terminal marks and stretches (**Definition 4.3**), strongly non-commutative congruences
  (**Definition 4.4**), and faithful non-commutative semigroups (**Definition 4.5**), together
  with concrete non-degenerate instances (`FreeSemigroup (Fin 2)`, free idempotent semigroups,
  and `(Bool, ||)`);
- Prefix/suffix equivalence invariance (**Lemma 4.6**) and first- and last-appearance order
  invariance (**Lemma 4.7**);
- Reduction from general strongly non-commutative semigroups `X` to idempotent quotients `X_id`
  (**Lemma 4.8**, §4.3).
-/

public section

namespace Papers.toc_v021a009

open Cslib.Circuits

/-! ## Section 4.1: Relatively Free Semigroups, Marks, and Stretches -/

/-- Underlying nonempty list of letters of a word `W : FreeSemigroup α`. -/
def wordList {α : Type*} (W : FreeSemigroup α) : List α :=
  W.head :: W.tail

theorem wordList_ne_nil {α : Type*} (W : FreeSemigroup α) : wordList W ≠ [] :=
  List.cons_ne_nil _ _

theorem wordList_injective {α : Type*} : Function.Injective (wordList (α := α)) := by
  intro W₁ W₂ h
  exact FreeSemigroup.ext (List.cons.inj h).1 (List.cons.inj h).2

theorem wordList_of {α : Type*} (a : α) : wordList (FreeSemigroup.of a) = [a] := by
  simp only [wordList, FreeSemigroup.of]

theorem wordList_mul {α : Type*} (W₁ W₂ : FreeSemigroup α) :
    wordList (W₁ * W₂) = wordList W₁ ++ wordList W₂ := by
  simp [wordList, FreeSemigroup.head_mul, FreeSemigroup.tail_mul]

theorem wordList_freeSemigroupOfList {α : Type*} (l : List α) (hl : l ≠ []) :
    wordList (freeSemigroupOfList l hl) = l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    rw [freeSemigroupOfList_cons]
    simp only [wordList]

/-- Reverse a word in `FreeSemigroup α`. -/
def wordReverse {α : Type*} (W : FreeSemigroup α) : FreeSemigroup α :=
  freeSemigroupOfList (wordList W).reverse (by simp [wordList_ne_nil])

theorem wordList_wordReverse {α : Type*} (W : FreeSemigroup α) :
    wordList (wordReverse W) = (wordList W).reverse :=
  wordList_freeSemigroupOfList _ _

theorem wordReverse_wordReverse {α : Type*} (W : FreeSemigroup α) :
    wordReverse (wordReverse W) = W :=
  wordList_injective (by simp [wordList_wordReverse])

theorem wordReverse_mul {α : Type*} (W₁ W₂ : FreeSemigroup α) :
    wordReverse (W₁ * W₂) = wordReverse W₂ * wordReverse W₁ :=
  wordList_injective (by simp [wordList_wordReverse, wordList_mul])

/-- Set `Var(W)` of letters occurring in `W : FreeSemigroup α`. -/
def wordVars {α : Type*} [DecidableEq α] (W : FreeSemigroup α) : Finset α :=
  (wordList W).toFinset

theorem mem_wordVars {α : Type*} [DecidableEq α] (W : FreeSemigroup α) (a : α) :
    a ∈ wordVars W ↔ a ∈ wordList W :=
  List.mem_toFinset

theorem wordVars_nonempty {α : Type*} [DecidableEq α] (W : FreeSemigroup α) :
    (wordVars W).Nonempty :=
  ⟨W.head, (mem_wordVars W W.head).2 List.mem_cons_self⟩

theorem wordVars_of {α : Type*} [DecidableEq α] (a : α) :
    wordVars (FreeSemigroup.of a) = {a} := by
  ext b
  simp [wordVars, wordList]

theorem wordVars_mul {α : Type*} [DecidableEq α] (W₁ W₂ : FreeSemigroup α) :
    wordVars (W₁ * W₂) = wordVars W₁ ∪ wordVars W₂ := by
  ext a
  simp [wordVars, wordList_mul]

theorem wordVars_wordReverse {α : Type*} [DecidableEq α] (W : FreeSemigroup α) :
    wordVars (wordReverse W) = wordVars W := by
  ext a
  simp [wordVars, wordList_wordReverse]

/-- Left-to-right order of first appearances of letters in `l : List α`. -/
def listFirstOrder {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | a :: t => a :: (listFirstOrder t).filter (· ≠ a)

theorem listFirstOrder_nil {α : Type*} [DecidableEq α] :
    listFirstOrder ([] : List α) = [] := by
  simp only [listFirstOrder]

theorem listFirstOrder_cons {α : Type*} [DecidableEq α] (a : α) (t : List α) :
    listFirstOrder (a :: t) = a :: (listFirstOrder t).filter (· ≠ a) := by
  simp only [listFirstOrder]

theorem mem_listFirstOrder {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    x ∈ listFirstOrder l ↔ x ∈ l := by
  induction l with
  | nil => simp [listFirstOrder]
  | cons a t ih =>
    simp only [listFirstOrder, List.mem_cons, List.mem_filter, ih, decide_eq_true_eq]
    by_cases h : x = a
    · simp [h]
    · simp [h]

theorem nodup_listFirstOrder {α : Type*} [DecidableEq α] (l : List α) :
    (listFirstOrder l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [listFirstOrder, List.nodup_cons]
    refine ⟨?_, ih.filter _⟩
    simp

theorem length_listFirstOrder {α : Type*} [DecidableEq α] (l : List α) :
    (listFirstOrder l).length = l.toFinset.card := by
  rw [← List.toFinset_card_of_nodup (nodup_listFirstOrder l)]
  congr 1
  ext x
  simp [mem_listFirstOrder]

theorem listFirstOrder_append {α : Type*} [DecidableEq α] (l₁ l₂ : List α) :
    listFirstOrder (l₁ ++ l₂) =
      listFirstOrder l₁ ++ (listFirstOrder l₂).filter (fun x ↦ x ∉ l₁) := by
  induction l₁ with
  | nil => simp [listFirstOrder]
  | cons a t ih =>
    simp only [List.cons_append, listFirstOrder, ih, List.filter_append, List.cons.injEq, true_and]
    congr 1
    rw [List.filter_filter]
    refine List.filter_congr fun x _ ↦ ?_
    by_cases ha : x = a <;> by_cases ht : x ∈ t <;> simp [ha, ht]

/-- Permutation `σ_W` of distinct letters of `W` in order of first appearance (left-to-right). -/
def firstOrder {α : Type*} [DecidableEq α] (W : FreeSemigroup α) : List α :=
  listFirstOrder (wordList W)

theorem firstOrder_eq {α : Type*} [DecidableEq α] (W : FreeSemigroup α) :
    firstOrder W = listFirstOrder (wordList W) := by
  simp only [firstOrder]

/-- Permutation of distinct letters of `W` in order of last appearance (right-to-left). -/
def lastOrder {α : Type*} [DecidableEq α] (W : FreeSemigroup α) : List α :=
  listFirstOrder (wordList W).reverse

theorem firstOrder_ne_nil {α : Type*} [DecidableEq α] (W : FreeSemigroup α) :
    firstOrder W ≠ [] := by
  simp [firstOrder, wordList, listFirstOrder]

theorem lastOrder_ne_nil {α : Type*} [DecidableEq α] (W : FreeSemigroup α) :
    lastOrder W ≠ [] := by
  intro h
  have hmem : W.head ∈ lastOrder W := by
    rw [lastOrder, mem_listFirstOrder, List.mem_reverse]
    exact List.mem_cons_self
  rw [h] at hmem
  cases hmem

theorem lastOrder_eq_firstOrder_reverse {α : Type*} [DecidableEq α] (W : FreeSemigroup α) :
    lastOrder W = firstOrder (wordReverse W) := by
  simp [lastOrder, firstOrder, wordList_wordReverse]

/-- **Definition 4.3 (initial mark)**: the letter of `W` whose first appearance is farthest
to the right (equivalently, the last element of `firstOrder W`). -/
def initialMark {α : Type*} [DecidableEq α] (W : FreeSemigroup α) : α :=
  (firstOrder W).getLast (firstOrder_ne_nil W)

/-- **Definition 4.3 (initial stretch)**: the prefix of `W` strictly before the first occurrence
of `initialMark W` (`none` if `|Var(W)| = 1`). -/
def initialStretchList {α : Type*} [DecidableEq α] (W : FreeSemigroup α) : List α :=
  (wordList W).takeWhile (· ≠ initialMark W)

/-- Initial stretch as `Option (FreeSemigroup α)` (`none` iff the prefix is empty). -/
def initialStretch {α : Type*} [DecidableEq α] (W : FreeSemigroup α) :
    Option (FreeSemigroup α) :=
  let l := initialStretchList W
  if h : l = [] then none else some (freeSemigroupOfList l h)

/-- **Definition 4.3 (terminal mark)**: the letter of `W` whose last appearance is farthest to
the left (`initialMark (wordReverse W)`). -/
def terminalMark {α : Type*} [DecidableEq α] (W : FreeSemigroup α) : α :=
  initialMark (wordReverse W)

/-- **Definition 4.3 (terminal stretch)**: the suffix of `W` strictly after the last occurrence
of `terminalMark W` (`Option.map wordReverse (initialStretch (wordReverse W))`). -/
def terminalStretch {α : Type*} [DecidableEq α] (W : FreeSemigroup α) :
    Option (FreeSemigroup α) :=
  (initialStretch (wordReverse W)).map wordReverse

theorem initialMark_mem_wordVars {α : Type*} [DecidableEq α] (W : FreeSemigroup α) :
    initialMark W ∈ wordVars W := by
  have h : initialMark W ∈ firstOrder W := List.getLast_mem (firstOrder_ne_nil W)
  rwa [firstOrder, mem_listFirstOrder, ← mem_wordVars] at h

/-- Split a list at the first occurrence of `a ∈ l`: `l = takeWhile (≠ a) ++ a :: drop`. -/
private theorem list_split_first_occ {α : Type*} [DecidableEq α] (l : List α) {a : α}
    (ha : a ∈ l) :
    ∃ r : List α, l = l.takeWhile (· ≠ a) ++ a :: r ∧ a ∉ l.takeWhile (· ≠ a) := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
    by_cases hxa : x = a
    · subst hxa
      exact ⟨t, by simp, by simp⟩
    · have ha' : a ∈ t := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      obtain ⟨r, hr, hnot⟩ := ih ha'
      have htw : (x :: t).takeWhile (· ≠ a) = x :: t.takeWhile (· ≠ a) := by
        simp [hxa]
      refine ⟨r, ?_, ?_⟩
      · rw [htw, List.cons_append, ← hr]
      · rw [htw, List.mem_cons]
        push Not
        exact ⟨Ne.symm hxa, hnot⟩

/-- Key characterization of `initialStretchList W`: its variable set is exactly
`wordVars W \ {initialMark W}`, and it is the maximal prefix of `W` with fewer variables. -/
theorem initialStretchList_spec {α : Type*} [DecidableEq α] (W : FreeSemigroup α) :
    ∃ r : List α,
      wordList W = initialStretchList W ++ initialMark W :: r ∧
      (initialStretchList W).toFinset = wordVars W \ {initialMark W} ∧
      listFirstOrder (initialStretchList W) ++ [initialMark W] = firstOrder W := by
  have hmem : initialMark W ∈ wordList W :=
    (mem_wordVars W (initialMark W)).1 (initialMark_mem_wordVars W)
  obtain ⟨r, hsplit, hnot⟩ := list_split_first_occ (wordList W) hmem
  change wordList W = initialStretchList W ++ initialMark W :: r at hsplit
  change initialMark W ∉ initialStretchList W at hnot
  have hfo : firstOrder W =
      listFirstOrder (initialStretchList W) ++
        (listFirstOrder (initialMark W :: r)).filter (fun x ↦ x ∉ initialStretchList W) := by
    rw [firstOrder, hsplit, listFirstOrder_append]
  have htail_filt :
      (listFirstOrder (initialMark W :: r)).filter (fun x ↦ x ∉ initialStretchList W) =
        [initialMark W] := by
    have hhd :
        (listFirstOrder (initialMark W :: r)).filter (fun x ↦ x ∉ initialStretchList W) =
          initialMark W ::
            ((listFirstOrder r).filter (· ≠ initialMark W)).filter
              (fun x ↦ x ∉ initialStretchList W) := by
      simp [listFirstOrder, hnot]
    rw [hhd]
    congr 1
    by_contra hne
    have hlast_eq :
        (firstOrder W).getLast (firstOrder_ne_nil W) =
          (((listFirstOrder r).filter (· ≠ initialMark W)).filter
            (fun x ↦ x ∉ initialStretchList W)).getLast hne := by
      have hfo' : firstOrder W = listFirstOrder (initialStretchList W) ++
          initialMark W :: ((listFirstOrder r).filter (· ≠ initialMark W)).filter
            (fun x ↦ x ∉ initialStretchList W) := by rw [hfo, hhd]
      have hne' : initialMark W :: ((listFirstOrder r).filter (· ≠ initialMark W)).filter
            (fun x ↦ x ∉ initialStretchList W) ≠ [] := List.cons_ne_nil _ _
      calc
        (firstOrder W).getLast (firstOrder_ne_nil W)
            = (listFirstOrder (initialStretchList W) ++
                initialMark W :: ((listFirstOrder r).filter (· ≠ initialMark W)).filter
                  (fun x ↦ x ∉ initialStretchList W)).getLast
                (List.append_ne_nil_of_right_ne_nil _ hne') := by
              congr 1
        _ = (initialMark W :: ((listFirstOrder r).filter (· ≠ initialMark W)).filter
                (fun x ↦ x ∉ initialStretchList W)).getLast hne' :=
              List.getLast_append_of_ne_nil _ hne'
        _ = (((listFirstOrder r).filter (· ≠ initialMark W)).filter
                (fun x ↦ x ∉ initialStretchList W)).getLast hne :=
              List.getLast_cons hne
    have hlast_mem :
        (((listFirstOrder r).filter (· ≠ initialMark W)).filter
          (fun x ↦ x ∉ initialStretchList W)).getLast hne ∈
          ((listFirstOrder r).filter (· ≠ initialMark W)).filter
            (fun x ↦ x ∉ initialStretchList W) := List.getLast_mem hne
    have hne_mark :
        (((listFirstOrder r).filter (· ≠ initialMark W)).filter
          (fun x ↦ x ∉ initialStretchList W)).getLast hne ≠ initialMark W := by
      simp only [List.mem_filter, decide_eq_true_eq] at hlast_mem
      exact hlast_mem.1.2
    exact hne_mark hlast_eq.symm
  have hfo_eq : listFirstOrder (initialStretchList W) ++ [initialMark W] = firstOrder W := by
    rw [hfo, htail_filt]
  have hvars : (initialStretchList W).toFinset = wordVars W \ {initialMark W} := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_sdiff, mem_wordVars, Finset.mem_singleton]
    constructor
    · intro hx
      refine ⟨by rw [hsplit]; exact List.mem_append_left _ hx, fun h ↦ hnot (h ▸ hx)⟩
    · rintro ⟨hx, hne⟩
      have hx' : x ∈ firstOrder W := (mem_listFirstOrder _ _).2 hx
      rw [← hfo_eq, List.mem_append, List.mem_singleton] at hx'
      exact (mem_listFirstOrder _ _).1 (hx'.resolve_right hne)
  exact ⟨r, hsplit, hvars, hfo_eq⟩

theorem card_wordVars_initialStretch {α : Type*} [DecidableEq α] (W U : FreeSemigroup α)
    (hU : initialStretch W = some U) :
    (wordVars U).card + 1 = (wordVars W).card := by
  simp only [initialStretch] at hU
  split_ifs at hU with hempty
  cases hU
  obtain ⟨_, _, hvars, _⟩ := initialStretchList_spec W
  have hvarU : wordVars (freeSemigroupOfList (initialStretchList W) hempty) =
      wordVars W \ {initialMark W} := by
    simp only [wordVars, wordList_freeSemigroupOfList]
    exact hvars
  rw [hvarU, Finset.card_sdiff_of_subset
      (Finset.singleton_subset_iff.mpr (initialMark_mem_wordVars W)),
    Finset.card_singleton]
  have hpos : 0 < (wordVars W).card := Finset.card_pos.mpr (wordVars_nonempty W)
  omega

theorem initialStretch_eq_none_iff {α : Type*} [DecidableEq α] (W : FreeSemigroup α) :
    initialStretch W = none ↔ (wordVars W).card = 1 := by
  obtain ⟨_, _, hvars, _⟩ := initialStretchList_spec W
  simp only [initialStretch]
  split_ifs with h
  · simp only [true_iff]
    rw [h, List.toFinset_nil] at hvars
    have hsub : wordVars W ⊆ {initialMark W} := Finset.sdiff_eq_empty_iff_subset.mp hvars.symm
    have hsup : {initialMark W} ⊆ wordVars W :=
      Finset.singleton_subset_iff.mpr (initialMark_mem_wordVars W)
    rw [Finset.Subset.antisymm hsub hsup, Finset.card_singleton]
  · simp only [false_iff]
    have hne : (initialStretchList W).toFinset.Nonempty := by
      cases hl : initialStretchList W with
      | nil => exact absurd hl h
      | cons a t => exact ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩
    rw [hvars] at hne
    have hc : 0 < (wordVars W \ {initialMark W}).card := Finset.card_pos.mpr hne
    rw [Finset.card_sdiff_of_subset
        (Finset.singleton_subset_iff.mpr (initialMark_mem_wordVars W)),
      Finset.card_singleton] at hc
    omega

/-! ### Congruences, Relatively Free Semigroups, and Definitions 4.2, 4.4, 4.5 -/

/-- Congruence `SemigroupIdent S n` on `FreeSemigroup (Fin n)` defining the relatively free
semigroup `X_{S, n}` (Section 4.1). -/
def semigroupIdentCon (S : Type*) [Semigroup S] (n : ℕ) : Con (FreeSemigroup (Fin n)) where
  r W₁ W₂ := ∀ x : Fin n → S, FreeSemigroup.lift x W₁ = FreeSemigroup.lift x W₂
  iseqv :=
    { refl := fun _ _ ↦ rfl
      symm := fun h x ↦ (h x).symm
      trans := fun h₁ h₂ x ↦ (h₁ x).trans (h₂ x) }
  mul' := fun h₁ h₂ x ↦ by
    simp only [map_mul, h₁ x, h₂ x]

/-- Equivalence of optional words under a congruence `c` (both `none`, or both `some` and
equivalent in `c`). -/
def OptionEquiv {α : Type*} (c : Con (FreeSemigroup α)) :
    Option (FreeSemigroup α) → Option (FreeSemigroup α) → Prop
  | none, none => True
  | some U, some U' => c U U'
  | _, _ => False

theorem OptionEquiv.refl {α : Type*} (c : Con (FreeSemigroup α)) (o : Option (FreeSemigroup α)) :
    OptionEquiv c o o := by
  cases o <;> simp [OptionEquiv, c.refl]

theorem OptionEquiv.symm {α : Type*} {c : Con (FreeSemigroup α)}
    {o₁ o₂ : Option (FreeSemigroup α)} (h : OptionEquiv c o₁ o₂) :
    OptionEquiv c o₂ o₁ := by
  cases o₁ <;> cases o₂ <;> simp_all only [OptionEquiv]
  exact c.symm h

theorem OptionEquiv.trans {α : Type*} {c : Con (FreeSemigroup α)}
    {o₁ o₂ o₃ : Option (FreeSemigroup α)} (h₁ : OptionEquiv c o₁ o₂)
    (h₂ : OptionEquiv c o₂ o₃) :
    OptionEquiv c o₁ o₃ := by
  cases o₁ <;> cases o₂ <;> cases o₃ <;> simp_all only [OptionEquiv]
  exact c.trans h₁ h₂

/-- **Definition 4.2 (Yao, Chazelle–Rosenberg)**: a commutative semigroup `(S, *)` is *faithful
commutative* if every identity `W ~ W'` holding in `S` satisfies `Var(W) = Var(W')`. -/
def IsFaithfulCommutative (S : Type*) [CommSemigroup S] : Prop :=
  ∀ (n : ℕ) (W W' : FreeSemigroup (Fin n)),
    semigroupIdentCon S n W W' → wordVars W = wordVars W'

/-- **Definition 4.4**: a congruence `c` on `FreeSemigroup (Fin n)` (presenting a generated
semigroup `X = FreeSemigroup (Fin n) / c`) is *strongly non-commutative* if `c W W'` implies
equal initial marks, equal terminal marks, equivalent initial stretches, and equivalent
terminal stretches. -/
def IsStronglyNonCommutative {n : ℕ} (c : Con (FreeSemigroup (Fin n))) : Prop :=
  ∀ W W' : FreeSemigroup (Fin n), c W W' →
    initialMark W = initialMark W' ∧
    terminalMark W = terminalMark W' ∧
    OptionEquiv c (initialStretch W) (initialStretch W') ∧
    OptionEquiv c (terminalStretch W) (terminalStretch W')

/-- **Definition 4.5 (fixed rank)**: `(S, *)` is faithful non-commutative on `n` generators if
`X_{S, n}` is strongly non-commutative. -/
def IsFaithfulNonCommutativeAt (S : Type*) [Semigroup S] (n : ℕ) : Prop :=
  IsStronglyNonCommutative (semigroupIdentCon S n)

/-- **Definition 4.5**: `(S, *)` is *faithful non-commutative* if `X_{S, n}` is strongly
non-commutative for all `n`. -/
def IsFaithfulNonCommutative (S : Type*) [Semigroup S] : Prop :=
  ∀ n : ℕ, IsFaithfulNonCommutativeAt S n

/-- Unpack strong non-commutativity of `semigroupIdentCon S n` from `IsFaithfulNonCommutative S`. -/
theorem IsFaithfulNonCommutative.stronglyNonCommutative {S : Type*} [Semigroup S]
    (h : IsFaithfulNonCommutative S) (n : ℕ) :
    IsStronglyNonCommutative (semigroupIdentCon S n) :=
  h n

/-- Reversed congruence of `c`: `c^rev W₁ W₂ ↔ c (wordReverse W₁) (wordReverse W₂)`. -/
def reverseCon {n : ℕ} (c : Con (FreeSemigroup (Fin n))) : Con (FreeSemigroup (Fin n)) where
  r W₁ W₂ := c (wordReverse W₁) (wordReverse W₂)
  iseqv :=
    { refl := fun W ↦ c.refl (wordReverse W)
      symm := fun h ↦ c.symm h
      trans := fun h₁ h₂ ↦ c.trans h₁ h₂ }
  mul' := fun h₁ h₂ ↦ by
    rw [wordReverse_mul, wordReverse_mul]
    exact c.mul h₂ h₁

theorem isStronglyNonCommutative_reverseCon {n : ℕ} {c : Con (FreeSemigroup (Fin n))}
    (hc : IsStronglyNonCommutative c) : IsStronglyNonCommutative (reverseCon c) := by
  intro W W' h
  obtain ⟨hm1, hm2, hs1, hs2⟩ := hc (wordReverse W) (wordReverse W') h
  refine ⟨by simpa [terminalMark, wordReverse_wordReverse] using hm2, hm1, ?_, ?_⟩
  · cases hU : initialStretch W <;> cases hU' : initialStretch W'
    · trivial
    · have : OptionEquiv c (terminalStretch (wordReverse W)) (terminalStretch (wordReverse W')) :=
        hs2
      simp [terminalStretch, wordReverse_wordReverse, hU, hU', OptionEquiv] at this
    · have : OptionEquiv c (terminalStretch (wordReverse W)) (terminalStretch (wordReverse W')) :=
        hs2
      simp [terminalStretch, wordReverse_wordReverse, hU, hU', OptionEquiv] at this
    · have : OptionEquiv c (terminalStretch (wordReverse W)) (terminalStretch (wordReverse W')) :=
        hs2
      simpa [terminalStretch, wordReverse_wordReverse, hU, hU', OptionEquiv, reverseCon] using this
  · cases hU : initialStretch (wordReverse W) <;> cases hU' : initialStretch (wordReverse W')
    · simp [terminalStretch, hU, hU', OptionEquiv]
    · simp [hU, hU', OptionEquiv] at hs1
    · simp [hU, hU', OptionEquiv] at hs1
    · simp only [terminalStretch, hU, hU', Option.map_some, OptionEquiv, reverseCon]
      simpa [hU, hU', OptionEquiv, wordReverse_wordReverse] using hs1

/-! ### Lemma 4.6 & Lemma 4.7 -/

/-- **Lemma 4.7 (left-to-right first-appearance order)** and variable equality for strongly
non-commutative congruences, proved directly by strong induction on `|Var(W)|`. -/
theorem lemma_4_7_firstOrder {n : ℕ} {c : Con (FreeSemigroup (Fin n))}
    (hc : IsStronglyNonCommutative c) {W W' : FreeSemigroup (Fin n)} (h : c W W') :
    firstOrder W = firstOrder W' := by
  suffices ∀ (k : ℕ) (W W' : FreeSemigroup (Fin n)),
      (wordVars W).card = k → c W W' → firstOrder W = firstOrder W' from
    this (wordVars W).card W W' rfl h
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro W W' hk hWW'
    obtain ⟨hmark, _, hstretch, _⟩ := hc W W' hWW'
    obtain ⟨_, _, _, hfoW⟩ := initialStretchList_spec W
    obtain ⟨_, _, _, hfoW'⟩ := initialStretchList_spec W'
    rw [← hfoW, ← hfoW', hmark]
    congr 1
    cases hU : initialStretch W <;> cases hU' : initialStretch W'
    · simp only [initialStretch] at hU hU'
      split_ifs at hU with h1
      split_ifs at hU' with h2
      rw [h1, h2]
    · simp [hU, hU', OptionEquiv] at hstretch
    · simp [hU, hU', OptionEquiv] at hstretch
    · rename_i U U'
      have hUU' : c U U' := by simpa [hU, hU', OptionEquiv] using hstretch
      have hcardU : (wordVars U).card < k := by
        have := card_wordVars_initialStretch W U hU
        omega
      have hlistU : wordList U = initialStretchList W := by
        simp only [initialStretch] at hU
        split_ifs at hU with h1
        cases hU
        exact wordList_freeSemigroupOfList _ h1
      have hlistU' : wordList U' = initialStretchList W' := by
        simp only [initialStretch] at hU'
        split_ifs at hU' with h2
        cases hU'
        exact wordList_freeSemigroupOfList _ h2
      have hih := ih (wordVars U).card hcardU U U' rfl hUU'
      simpa [firstOrder, hlistU, hlistU'] using hih

/-- **Lemma 4.7 (right-to-left last-appearance order)**. -/
theorem lemma_4_7_lastOrder {n : ℕ} {c : Con (FreeSemigroup (Fin n))}
    (hc : IsStronglyNonCommutative c) {W W' : FreeSemigroup (Fin n)} (h : c W W') :
    lastOrder W = lastOrder W' := by
  rw [lastOrder_eq_firstOrder_reverse, lastOrder_eq_firstOrder_reverse]
  exact lemma_4_7_firstOrder (isStronglyNonCommutative_reverseCon hc)
    (by simpa [reverseCon, wordReverse_wordReverse] using h)

theorem stronglyNonCommutative_wordVars_eq {n : ℕ} {c : Con (FreeSemigroup (Fin n))}
    (hc : IsStronglyNonCommutative c) {W W' : FreeSemigroup (Fin n)} (h : c W W') :
    wordVars W = wordVars W' := by
  have hfo := lemma_4_7_firstOrder hc h
  ext a
  rw [mem_wordVars, mem_wordVars, ← mem_listFirstOrder (wordList W),
    ← mem_listFirstOrder (wordList W')]
  change a ∈ firstOrder W ↔ a ∈ firstOrder W'
  rw [hfo]

/-- Helper: `U` is a prefix of `W` in `FreeSemigroup α` if `wordList U <+: wordList W`. -/
@[expose] def IsWordPrefix {α : Type*} (U W : FreeSemigroup α) : Prop :=
  wordList U <+: wordList W

/-- Helper: `U` is a suffix of `W` in `FreeSemigroup α` if `wordList U <:+ wordList W`. -/
@[expose] def IsWordSuffix {α : Type*} (U W : FreeSemigroup α) : Prop :=
  wordList U <:+ wordList W

/-- `U` is the maximal prefix of `W` with `l` variables (`1 ≤ l ≤ |Var(W)|`). -/
@[expose] def IsMaxPrefixWithVars {n : ℕ} (U W : FreeSemigroup (Fin n)) (l : ℕ) : Prop :=
  IsWordPrefix U W ∧ (wordVars U).card = l ∧
    ∀ V : FreeSemigroup (Fin n), IsWordPrefix V W → (wordVars V).card = l →
      (wordList V).length ≤ (wordList U).length

/-- `U` is the minimal prefix of `W` with `l` variables (`1 ≤ l ≤ |Var(W)|`). -/
@[expose] def IsMinPrefixWithVars {n : ℕ} (U W : FreeSemigroup (Fin n)) (l : ℕ) : Prop :=
  IsWordPrefix U W ∧ (wordVars U).card = l ∧
    ∀ V : FreeSemigroup (Fin n), IsWordPrefix V W → (wordVars V).card = l →
      (wordList U).length ≤ (wordList V).length

private theorem prefix_take_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ <+: l₂) :
    l₂.take l₁.length = l₁ := by
  obtain ⟨t, rfl⟩ := h
  simp

private theorem prefix_of_prefix_length_le {α : Type*} {l₁ l₂ l : List α}
    (h₁ : l₁ <+: l) (h₂ : l₂ <+: l) (hlen : l₁.length ≤ l₂.length) : l₁ <+: l₂ := by
  rw [← prefix_take_eq h₁, ← prefix_take_eq h₂]
  exact List.take_prefix_take_left hlen

private theorem initialStretch_isMaxPrefix {n : ℕ} (W U : FreeSemigroup (Fin n))
    (hU : initialStretch W = some U) :
    IsMaxPrefixWithVars U W ((wordVars W).card - 1) := by
  obtain ⟨r, hsplit, hvars, _⟩ := initialStretchList_spec W
  have hlistU : wordList U = initialStretchList W := by
    simp only [initialStretch] at hU
    split_ifs at hU with h1
    cases hU
    exact wordList_freeSemigroupOfList _ h1
  have hcardU : (wordVars U).card = (wordVars W).card - 1 := by
    have := card_wordVars_initialStretch W U hU
    omega
  refine ⟨⟨initialMark W :: r, by rw [hlistU]; exact hsplit.symm⟩, hcardU, fun V hVW hcardV ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hmem_mark : initialMark W ∈ wordList V := by
    have hidx : (initialStretchList W).length < (wordList V).length := by
      rw [← hlistU]; exact hgt
    have hltW : (initialStretchList W).length < (wordList W).length := by
      rw [hsplit, List.length_append, List.length_cons]; omega
    have hgetW : (wordList W)[(initialStretchList W).length]'hltW = initialMark W := by
      simp [hsplit]
    obtain ⟨t, ht⟩ := hVW
    have hgetV : (wordList V)[(initialStretchList W).length]'hidx = initialMark W := by
      rw [← hgetW]
      simp [← ht, List.getElem_append_left hidx]
    rw [← hgetV]
    exact List.getElem_mem _
  have hsubU : wordVars U ⊆ wordVars V := by
    intro x hx
    rw [mem_wordVars] at hx ⊢
    have hpref : wordList U <+: wordList V :=
      prefix_of_prefix_length_le ⟨initialMark W :: r, by rw [hlistU]; exact hsplit.symm⟩
        hVW (le_of_lt hgt)
    exact hpref.subset hx
  have hsubW : wordVars W ⊆ wordVars V := by
    intro x hx
    by_cases hxm : x = initialMark W
    · subst hxm; exact (mem_wordVars V _).2 hmem_mark
    · apply hsubU
      rw [wordVars, hlistU, hvars]
      exact Finset.mem_sdiff.mpr ⟨hx, Finset.notMem_singleton.mpr hxm⟩
  have hle : (wordVars W).card ≤ (wordVars V).card := Finset.card_le_card hsubW
  have hpos : 0 < (wordVars W).card := Finset.card_pos.mpr (wordVars_nonempty W)
  omega

private theorem maxPrefix_unique {n : ℕ} {W U₁ U₂ : FreeSemigroup (Fin n)} {l : ℕ}
    (h₁ : IsMaxPrefixWithVars U₁ W l) (h₂ : IsMaxPrefixWithVars U₂ W l) :
    U₁ = U₂ := by
  apply wordList_injective
  have hlen : (wordList U₁).length = (wordList U₂).length :=
    le_antisymm (h₂.2.2 U₁ h₁.1 h₁.2.1) (h₁.2.2 U₂ h₂.1 h₂.2.1)
  rw [← prefix_take_eq h₁.1, ← prefix_take_eq h₂.1, hlen]

private theorem minPrefix_unique {n : ℕ} {W U₁ U₂ : FreeSemigroup (Fin n)} {l : ℕ}
    (h₁ : IsMinPrefixWithVars U₁ W l) (h₂ : IsMinPrefixWithVars U₂ W l) :
    U₁ = U₂ := by
  apply wordList_injective
  have hlen : (wordList U₁).length = (wordList U₂).length :=
    le_antisymm (h₁.2.2 U₂ h₂.1 h₂.2.1) (h₂.2.2 U₁ h₁.1 h₁.2.1)
  rw [← prefix_take_eq h₁.1, ← prefix_take_eq h₂.1, hlen]

private theorem maxPrefix_step {n : ℕ} {W U V : FreeSemigroup (Fin n)} {l : ℕ}
    (hU : IsMaxPrefixWithVars U W (l + 1)) (hV : IsMaxPrefixWithVars V U l) :
    IsMaxPrefixWithVars V W l := by
  refine ⟨hV.1.trans hU.1, hV.2.1, fun Z hZW hcardZ ↦ ?_⟩
  by_cases hlen : (wordList Z).length ≤ (wordList U).length
  · exact hV.2.2 Z (prefix_of_prefix_length_le hZW hU.1 hlen) hcardZ
  · push Not at hlen
    have hUZ : IsWordPrefix U Z := prefix_of_prefix_length_le hU.1 hZW (le_of_lt hlen)
    have hsub : wordVars U ⊆ wordVars Z := fun x hx ↦
      (mem_wordVars Z x).2 (hUZ.subset ((mem_wordVars U x).1 hx))
    have hc := Finset.card_le_card hsub
    rw [hU.2.1, hcardZ] at hc
    omega

private theorem exists_maxPrefix {n : ℕ} (W : FreeSemigroup (Fin n)) (l : ℕ)
    (hl1 : 1 ≤ l) (hl2 : l ≤ (wordVars W).card) :
    ∃ U : FreeSemigroup (Fin n), IsMaxPrefixWithVars U W l := by
  suffices ∀ (d : ℕ) (W : FreeSemigroup (Fin n)),
      (wordVars W).card = l + d → ∃ U, IsMaxPrefixWithVars U W l from
    this ((wordVars W).card - l) W (by omega)
  intro d
  induction d with
  | zero =>
    intro W hW
    refine ⟨W, List.prefix_rfl, by omega, fun V hVW _ ↦ hVW.length_le⟩
  | succ d ih =>
    intro W hW
    cases hU : initialStretch W with
    | none =>
      have := (initialStretch_eq_none_iff W).1 hU
      omega
    | some U =>
      have hcardU := card_wordVars_initialStretch W U hU
      obtain ⟨V, hV⟩ := ih U (by omega)
      have hmaxU := initialStretch_isMaxPrefix W U hU
      have hsub : (wordVars W).card - 1 = l + d := by omega
      rw [hsub] at hmaxU
      exact ⟨V, by
        have hstep : IsMaxPrefixWithVars U W (l + d) := hmaxU
        have htr : IsWordPrefix V W := hV.1.trans hstep.1
        refine ⟨htr, hV.2.1, fun Z hZW hcardZ ↦ ?_⟩
        by_cases hlen : (wordList Z).length ≤ (wordList U).length
        · exact hV.2.2 Z (prefix_of_prefix_length_le hZW hstep.1 hlen) hcardZ
        · push Not at hlen
          have hUZ : IsWordPrefix U Z := prefix_of_prefix_length_le hstep.1 hZW (le_of_lt hlen)
          have hsubUV : wordVars U ⊆ wordVars Z := fun x hx ↦
            (mem_wordVars Z x).2 (hUZ.subset ((mem_wordVars U x).1 hx))
          have hc := Finset.card_le_card hsubUV
          rw [hstep.2.1, hcardZ] at hc
          have hd_zero : d = 0 := by omega
          subst hd_zero
          have hcardEq : (wordVars Z).card = l := hcardZ
          have := hstep.2.2 Z hZW (by omega)
          omega⟩

/-- **Lemma 4.6 (maximal prefixes)**: if `c` is strongly non-commutative, `c W W'`, and
`U, U'` are maximal prefixes of `W, W'` with `l` variables (`1 ≤ l ≤ |Var(W)|`), then `c U U'`. -/
theorem lemma_4_6_maxPrefix {n : ℕ} {c : Con (FreeSemigroup (Fin n))}
    (hc : IsStronglyNonCommutative c) {W W' U U' : FreeSemigroup (Fin n)} {l : ℕ}
    (hWW' : c W W') (hl : 1 ≤ l)
    (hU : IsMaxPrefixWithVars U W l) (hU' : IsMaxPrefixWithVars U' W' l) :
    c U U' := by
  have hvars : wordVars W = wordVars W' := stronglyNonCommutative_wordVars_eq hc hWW'
  have hle : l ≤ (wordVars W).card := by
    rw [← hU.2.1]
    exact Finset.card_le_card fun x hx ↦
      (mem_wordVars W x).2 (hU.1.subset ((mem_wordVars U x).1 hx))
  suffices ∀ (d : ℕ) (W W' U U' : FreeSemigroup (Fin n)),
      (wordVars W).card = l + d → c W W' →
      IsMaxPrefixWithVars U W l → IsMaxPrefixWithVars U' W' l → c U U' from
    this ((wordVars W).card - l) W W' U U' (by omega) hWW' hU hU'
  intro d
  induction d with
  | zero =>
    intro W W' U U' hW hWW' hU hU'
    have hvars' : wordVars W = wordVars W' := stronglyNonCommutative_wordVars_eq hc hWW'
    have hmaxW : IsMaxPrefixWithVars W W l :=
      ⟨List.prefix_rfl, by omega, fun V hV _ ↦ hV.length_le⟩
    have hmaxW' : IsMaxPrefixWithVars W' W' l :=
      ⟨List.prefix_rfl, by rw [← hvars']; omega, fun V hV _ ↦ hV.length_le⟩
    rw [maxPrefix_unique hU hmaxW, maxPrefix_unique hU' hmaxW']
    exact hWW'
  | succ d ih =>
    intro W W' U U' hW hWW' hU hU'
    obtain ⟨_, _, hstretch, _⟩ := hc W W' hWW'
    cases hS : initialStretch W with
    | none =>
      have := (initialStretch_eq_none_iff W).1 hS
      omega
    | some S =>
      cases hS' : initialStretch W' with
      | none =>
        simp [hS, hS', OptionEquiv] at hstretch
      | some S' =>
        have hSS' : c S S' := by simpa [hS, hS', OptionEquiv] using hstretch
        have hcardS := card_wordVars_initialStretch W S hS
        have hcardS' := card_wordVars_initialStretch W' S' hS'
        have hvars' : wordVars W = wordVars W' := stronglyNonCommutative_wordVars_eq hc hWW'
        have hmaxS := initialStretch_isMaxPrefix W S hS
        have hmaxS' := initialStretch_isMaxPrefix W' S' hS'
        have hUinS : IsMaxPrefixWithVars U S l := by
          have hlen : (wordList U).length ≤ (wordList S).length := by
            by_contra hgt
            push Not at hgt
            have hSU : IsWordPrefix S U :=
              prefix_of_prefix_length_le hmaxS.1 hU.1 (le_of_lt hgt)
            have hsub : wordVars S ⊆ wordVars U := fun x hx ↦
              (mem_wordVars U x).2 (hSU.subset ((mem_wordVars S x).1 hx))
            have hcc := Finset.card_le_card hsub
            rw [hU.2.1] at hcc
            have : (wordVars S).card = l + d := by omega
            have hd0 : d = 0 := by omega
            subst hd0
            have hle' := hmaxS.2.2 U hU.1 (by rw [hU.2.1, hW]; omega)
            omega
          exact ⟨prefix_of_prefix_length_le hU.1 hmaxS.1 hlen, hU.2.1,
            fun Z hZS hcardZ ↦ hU.2.2 Z (hZS.trans hmaxS.1) hcardZ⟩
        have hU'inS' : IsMaxPrefixWithVars U' S' l := by
          have hlen : (wordList U').length ≤ (wordList S').length := by
            by_contra hgt
            push Not at hgt
            have hSU : IsWordPrefix S' U' :=
              prefix_of_prefix_length_le hmaxS'.1 hU'.1 (le_of_lt hgt)
            have hsub : wordVars S' ⊆ wordVars U' := fun x hx ↦
              (mem_wordVars U' x).2 (hSU.subset ((mem_wordVars S' x).1 hx))
            have hcc := Finset.card_le_card hsub
            rw [hU'.2.1] at hcc
            have : (wordVars S').card = l + d := by rw [← hvars'] at hcardS'; omega
            have hd0 : d = 0 := by omega
            subst hd0
            have hle' := hmaxS'.2.2 U' hU'.1 (by rw [hU'.2.1, ← hvars', hW]; omega)
            omega
          exact ⟨prefix_of_prefix_length_le hU'.1 hmaxS'.1 hlen, hU'.2.1,
            fun Z hZS hcardZ ↦ hU'.2.2 Z (hZS.trans hmaxS'.1) hcardZ⟩
        exact ih S S' U U' (by omega) hSS' hUinS hU'inS'

/-- **Lemma 4.6 (minimal prefixes)**: if `c` is strongly non-commutative, `c W W'`, and
`U, U'` are minimal prefixes of `W, W'` with `l` variables (`1 ≤ l ≤ |Var(W)|`), then `c U U'`. -/
theorem lemma_4_6_minPrefix {n : ℕ} {c : Con (FreeSemigroup (Fin n))}
    (hc : IsStronglyNonCommutative c) {W W' U U' : FreeSemigroup (Fin n)} {l : ℕ}
    (hWW' : c W W') (hl : 1 ≤ l)
    (hU : IsMinPrefixWithVars U W l) (hU' : IsMinPrefixWithVars U' W' l) :
    c U U' := by
  have hleW : l ≤ (wordVars W).card := by
    rw [← hU.2.1]
    exact Finset.card_le_card fun x hx ↦
      (mem_wordVars W x).2 (hU.1.subset ((mem_wordVars U x).1 hx))
  have hvarsEq : wordVars W = wordVars W' := stronglyNonCommutative_wordVars_eq hc hWW'
  obtain ⟨M, hM⟩ := exists_maxPrefix W l hl hleW
  obtain ⟨M', hM'⟩ := exists_maxPrefix W' l hl (hvarsEq ▸ hleW)
  have hMM' : c M M' := lemma_4_6_maxPrefix hc hWW' hl hM hM'
  obtain ⟨hmark, _, hstretch, _⟩ := hc M M' hMM'
  have hmin_eq : ∀ (W M U : FreeSemigroup (Fin n)),
      IsMaxPrefixWithVars M W l → IsMinPrefixWithVars U W l →
      wordList U = initialStretchList M ++ [initialMark M] := by
    intro W M U hM hU
    obtain ⟨r, hsplit, hvars, _⟩ := initialStretchList_spec M
    let L := initialStretchList M ++ [initialMark M]
    have hLne : L ≠ [] := by simp [L]
    let V : FreeSemigroup (Fin n) := freeSemigroupOfList L hLne
    have hVW : IsWordPrefix V W := by
      have hVM : IsWordPrefix V M := by
        refine ⟨r, ?_⟩
        rw [wordList_freeSemigroupOfList]
        simpa [L, List.append_assoc] using hsplit.symm
      exact hVM.trans hM.1
    have hcardV : (wordVars V).card = l := by
      have hvarV : wordVars V = wordVars M := by
        ext x
        simp only [wordVars, V, wordList_freeSemigroupOfList, L, List.toFinset_append,
          List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert,
          Finset.notMem_empty, or_false]
        rw [hvars]
        simp only [Finset.mem_sdiff, Finset.mem_singleton]
        by_cases hxm : x = initialMark M
        · subst hxm
          exact ⟨fun _ ↦ initialMark_mem_wordVars M, fun _ ↦ Or.inr rfl⟩
        · exact ⟨fun h ↦ h.elim And.left (fun heq ↦ absurd heq hxm),
            fun hx ↦ Or.inl ⟨hx, hxm⟩⟩
      rw [hvarV, hM.2.1]
    have hminV : IsMinPrefixWithVars V W l := by
      refine ⟨hVW, hcardV, fun Z hZW hcardZ ↦ ?_⟩
      have hlenZM : (wordList Z).length ≤ (wordList M).length := hM.2.2 Z hZW hcardZ
      have hZM : IsWordPrefix Z M := prefix_of_prefix_length_le hZW hM.1 hlenZM
      by_contra hlt
      push Not at hlt
      have hlen_lt : (wordList Z).length ≤ (initialStretchList M).length := by
        simp only [V, wordList_freeSemigroupOfList, L, List.length_append,
          List.length_singleton] at hlt
        omega
      have hsub : wordList Z <+: initialStretchList M := by
        have hSpref : initialStretchList M <+: wordList M :=
          ⟨initialMark M :: r, hsplit.symm⟩
        exact prefix_of_prefix_length_le hZM hSpref hlen_lt
      have hsubV : wordVars Z ⊆ (initialStretchList M).toFinset := fun x hx ↦
        List.mem_toFinset.mpr (hsub.subset ((mem_wordVars Z x).1 hx))
      have hc1 := Finset.card_le_card hsubV
      rw [hvars, Finset.card_sdiff_of_subset
          (Finset.singleton_subset_iff.mpr (initialMark_mem_wordVars M)),
        Finset.card_singleton, hM.2.1, hcardZ] at hc1
      omega
    have hUV := minPrefix_unique hU hminV
    rw [hUV, wordList_freeSemigroupOfList]
  have hLU := hmin_eq W M U hM hU
  have hLU' := hmin_eq W' M' U' hM' hU'
  cases hS : initialStretch M with
  | none =>
    cases hS' : initialStretch M' with
    | none =>
      simp only [initialStretch] at hS hS'
      split_ifs at hS with h1
      split_ifs at hS' with h2
      have heq : U = U' := wordList_injective (by rw [hLU, hLU', h1, h2, hmark])
      rw [heq]
      exact c.refl U'
    | some S' => simp [hS, hS', OptionEquiv] at hstretch
  | some S =>
    cases hS' : initialStretch M' with
    | none => simp [hS, hS', OptionEquiv] at hstretch
    | some S' =>
      have hSS' : c S S' := by simpa [hS, hS', OptionEquiv] using hstretch
      have hlistS : wordList S = initialStretchList M := by
        simp only [initialStretch] at hS
        split_ifs at hS with h1
        cases hS
        exact wordList_freeSemigroupOfList _ h1
      have hlistS' : wordList S' = initialStretchList M' := by
        simp only [initialStretch] at hS'
        split_ifs at hS' with h2
        cases hS'
        exact wordList_freeSemigroupOfList _ h2
      have hUeq : U = S * FreeSemigroup.of (initialMark M) :=
        wordList_injective (by rw [hLU, wordList_mul, hlistS, wordList_of])
      have hU'eq : U' = S' * FreeSemigroup.of (initialMark M') :=
        wordList_injective (by rw [hLU', wordList_mul, hlistS', wordList_of])
      rw [hUeq, hU'eq, hmark]
      exact c.mul hSS' (c.refl _)

/-- **Lemma 4.6 (maximal suffixes)** by reversal duality. -/
theorem lemma_4_6_maxSuffix {n : ℕ} {c : Con (FreeSemigroup (Fin n))}
    (hc : IsStronglyNonCommutative c) {W W' V V' : FreeSemigroup (Fin n)} {l : ℕ}
    (hWW' : c W W') (hl : 1 ≤ l)
    (hV : IsMaxPrefixWithVars (wordReverse V) (wordReverse W) l)
    (hV' : IsMaxPrefixWithVars (wordReverse V') (wordReverse W') l) :
    c V V' := by
  have hrev := lemma_4_6_maxPrefix (isStronglyNonCommutative_reverseCon hc)
    (show reverseCon c (wordReverse W) (wordReverse W') by
      simpa [reverseCon, wordReverse_wordReverse] using hWW')
    hl hV hV'
  simpa [reverseCon, wordReverse_wordReverse] using hrev

/-- **Lemma 4.6 (minimal suffixes)** by reversal duality. -/
theorem lemma_4_6_minSuffix {n : ℕ} {c : Con (FreeSemigroup (Fin n))}
    (hc : IsStronglyNonCommutative c) {W W' V V' : FreeSemigroup (Fin n)} {l : ℕ}
    (hWW' : c W W') (hl : 1 ≤ l)
    (hV : IsMinPrefixWithVars (wordReverse V) (wordReverse W) l)
    (hV' : IsMinPrefixWithVars (wordReverse V') (wordReverse W') l) :
    c V V' := by
  have hrev := lemma_4_6_minPrefix (isStronglyNonCommutative_reverseCon hc)
    (show reverseCon c (wordReverse W) (wordReverse W') by
      simpa [reverseCon, wordReverse_wordReverse] using hWW')
    hl hV hV'
  simpa [reverseCon, wordReverse_wordReverse] using hrev

/-! ## Section 4.3: Reduction to Idempotent Semigroups (Lemma 4.8) -/

/-- The idempotency relation `W * W ~ W` on `FreeSemigroup (Fin n)`. -/
def idempotentRel (n : ℕ) : FreeSemigroup (Fin n) → FreeSemigroup (Fin n) → Prop :=
  fun W₁ W₂ ↦ ∃ W : FreeSemigroup (Fin n), W₁ = W * W ∧ W₂ = W

/-- Congruence `X_id` obtained from `c` by factoring out all idempotency relations `W * W ~ W`
(Section 4.2–4.3). -/
def idempotentQuot {n : ℕ} (c : Con (FreeSemigroup (Fin n))) : Con (FreeSemigroup (Fin n)) :=
  conGen (fun W₁ W₂ ↦ c W₁ W₂ ∨ idempotentRel n W₁ W₂)

theorem le_idempotentQuot {n : ℕ} (c : Con (FreeSemigroup (Fin n))) :
    c ≤ idempotentQuot c := by
  intro W₁ W₂ h
  have hle : (fun W₁ W₂ ↦ c W₁ W₂ ∨ idempotentRel n W₁ W₂) ≤ idempotentQuot c := Con.le_conGen
  exact hle W₁ W₂ (Or.inl h)

theorem idempotentQuot_mul_self {n : ℕ} (c : Con (FreeSemigroup (Fin n)))
    (W : FreeSemigroup (Fin n)) :
    idempotentQuot c (W * W) W := by
  have hle : (fun W₁ W₂ ↦ c W₁ W₂ ∨ idempotentRel n W₁ W₂) ≤ idempotentQuot c := Con.le_conGen
  exact hle (W * W) W (Or.inr ⟨W, rfl, rfl⟩)

private theorem takeWhile_ne_append {α : Type*} [DecidableEq α] (l₁ l₂ : List α) (m : α) :
    (l₁ ++ l₂).takeWhile (· ≠ m) =
      if m ∈ l₁ then l₁.takeWhile (· ≠ m) else l₁ ++ l₂.takeWhile (· ≠ m) := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    by_cases ham : a = m
    · subst ham
      simp
    · have hma : m ≠ a := Ne.symm ham
      simp only [List.cons_append, List.takeWhile_cons, decide_eq_true_eq, ne_eq, ham,
        not_false_eq_true, ↓reduceIte, List.mem_cons, hma, false_or, ih]
      by_cases hmt : m ∈ t <;> simp [hmt]

/-- One-step contextual idempotency expansion `P A Q ↦ P A A Q` preserves `initialMark` and
preserves `initialStretch` up to `idempotentQuot c`. -/
private theorem initial_of_dup_subword {n : ℕ} (c : Con (FreeSemigroup (Fin n)))
    (P Q : List (Fin n)) (A : FreeSemigroup (Fin n)) :
    let hne1 : P ++ wordList A ++ Q ≠ [] := fun h ↦
      wordList_ne_nil A (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).2
    let hne2 : P ++ wordList A ++ wordList A ++ Q ≠ [] := fun h ↦
      wordList_ne_nil A (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).2
    let W₁ := freeSemigroupOfList (P ++ wordList A ++ Q) hne1
    let W₂ := freeSemigroupOfList (P ++ wordList A ++ wordList A ++ Q) hne2
    initialMark W₁ = initialMark W₂ ∧
      OptionEquiv (idempotentQuot c) (initialStretch W₁) (initialStretch W₂) := by
  intro hne1 hne2 W₁ W₂
  have hfo : firstOrder W₁ = firstOrder W₂ := by
    have hfiltA :
        (listFirstOrder (wordList A)).filter (fun x ↦ x ∉ wordList A) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      simpa [mem_listFirstOrder] using hx
    have h1 :
        listFirstOrder (wordList A ++ (wordList A ++ Q)) =
          listFirstOrder (wordList A ++ Q) := by
      rw [listFirstOrder_append (wordList A) (wordList A ++ Q),
        listFirstOrder_append (wordList A) Q,
        List.filter_append, hfiltA, List.nil_append, List.filter_filter]
      congr 1
      refine List.filter_congr fun x _ ↦ by simp
    simp only [firstOrder, W₁, W₂, wordList_freeSemigroupOfList, List.append_assoc]
    rw [listFirstOrder_append P (wordList A ++ Q),
      listFirstOrder_append P (wordList A ++ (wordList A ++ Q)), h1]
  have hmark : initialMark W₁ = initialMark W₂ := by
    simp only [initialMark, hfo]
  refine ⟨hmark, ?_⟩
  let m := initialMark W₁
  have htw :
      (P ++ wordList A ++ Q).takeWhile (· ≠ m) =
        if m ∈ P then P.takeWhile (· ≠ m)
        else if m ∈ wordList A then P ++ (wordList A).takeWhile (· ≠ m)
        else P ++ wordList A ++ Q.takeWhile (· ≠ m) := by
    rw [List.append_assoc, takeWhile_ne_append]
    by_cases hmP : m ∈ P
    · simp only [hmP, ↓reduceIte]
    · simp only [hmP, ↓reduceIte, takeWhile_ne_append]
      by_cases hmA : m ∈ wordList A
      · simp only [hmA, ↓reduceIte]
      · simp only [hmA, ↓reduceIte, List.append_assoc]
  have htw2 :
      (P ++ wordList A ++ wordList A ++ Q).takeWhile (· ≠ m) =
        if m ∈ P then P.takeWhile (· ≠ m)
        else if m ∈ wordList A then P ++ (wordList A).takeWhile (· ≠ m)
        else P ++ wordList A ++ wordList A ++ Q.takeWhile (· ≠ m) := by
    rw [List.append_assoc, List.append_assoc, takeWhile_ne_append]
    by_cases hmP : m ∈ P
    · simp only [hmP, ↓reduceIte]
    · simp only [hmP, ↓reduceIte, takeWhile_ne_append]
      by_cases hmA : m ∈ wordList A
      · simp only [hmA, ↓reduceIte]
      · simp only [hmA, ↓reduceIte, List.append_assoc]
  have hs1 : initialStretchList W₁ = (P ++ wordList A ++ Q).takeWhile (· ≠ m) := by
    simp only [initialStretchList, W₁, wordList_freeSemigroupOfList, m]
  have hs2 : initialStretchList W₂ = (P ++ wordList A ++ wordList A ++ Q).takeWhile (· ≠ m) := by
    simp only [initialStretchList, W₂, wordList_freeSemigroupOfList, ← hmark, m]
  by_cases hmP : m ∈ P
  · have heq : initialStretchList W₁ = initialStretchList W₂ := by
      rw [hs1, hs2, htw, htw2]
      simp only [hmP, ↓reduceIte]
    simp only [initialStretch, heq]
    exact OptionEquiv.refl _ _
  · by_cases hmA : m ∈ wordList A
    · have heq : initialStretchList W₁ = initialStretchList W₂ := by
        rw [hs1, hs2, htw, htw2]
        simp only [hmP, hmA, ↓reduceIte]
      simp only [initialStretch, heq]
      exact OptionEquiv.refl _ _
    · have hl1 : initialStretchList W₁ = P ++ wordList A ++ Q.takeWhile (· ≠ m) := by
        rw [hs1, htw]; simp only [hmP, hmA, ↓reduceIte]
      have hl2 : initialStretchList W₂ = P ++ wordList A ++ wordList A ++ Q.takeWhile (· ≠ m) := by
        rw [hs2, htw2]; simp only [hmP, hmA, ↓reduceIte]
      have hne1' : initialStretchList W₁ ≠ [] := by
        rw [hl1]
        intro h
        exact wordList_ne_nil A (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).2
      have hne2' : initialStretchList W₂ ≠ [] := by
        rw [hl2]
        intro h
        exact wordList_ne_nil A (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).2
      simp only [initialStretch, hne1', hne2', ↓reduceDIte, OptionEquiv]
      have hAA : idempotentQuot c A (A * A) := (idempotentQuot c).symm (idempotentQuot_mul_self c A)
      let Q' := Q.takeWhile (· ≠ m)
      have hwrap : ∀ (L R : List (Fin n)) (W X : FreeSemigroup (Fin n)),
          idempotentQuot c W X →
          ∀ (h₁ : L ++ wordList W ++ R ≠ []) (h₂ : L ++ wordList X ++ R ≠ []),
            idempotentQuot c (freeSemigroupOfList (L ++ wordList W ++ R) h₁)
              (freeSemigroupOfList (L ++ wordList X ++ R) h₂) := by
        intro L R W X hWX h₁ h₂
        by_cases hL : L = []
        · subst hL
          by_cases hR : R = []
          · subst hR
            have e1 : freeSemigroupOfList ([] ++ wordList W ++ []) h₁ = W :=
              wordList_injective (by simp [wordList_freeSemigroupOfList])
            have e2 : freeSemigroupOfList ([] ++ wordList X ++ []) h₂ = X :=
              wordList_injective (by simp [wordList_freeSemigroupOfList])
            rw [e1, e2]; exact hWX
          · have e1 : freeSemigroupOfList ([] ++ wordList W ++ R) h₁ =
                W * freeSemigroupOfList R hR :=
              wordList_injective (by simp [wordList_freeSemigroupOfList, wordList_mul])
            have e2 : freeSemigroupOfList ([] ++ wordList X ++ R) h₂ =
                X * freeSemigroupOfList R hR :=
              wordList_injective (by simp [wordList_freeSemigroupOfList, wordList_mul])
            rw [e1, e2]
            exact (idempotentQuot c).mul hWX ((idempotentQuot c).refl _)
        · by_cases hR : R = []
          · subst hR
            have e1 : freeSemigroupOfList (L ++ wordList W ++ []) h₁ =
                freeSemigroupOfList L hL * W :=
              wordList_injective (by simp [wordList_freeSemigroupOfList, wordList_mul])
            have e2 : freeSemigroupOfList (L ++ wordList X ++ []) h₂ =
                freeSemigroupOfList L hL * X :=
              wordList_injective (by simp [wordList_freeSemigroupOfList, wordList_mul])
            rw [e1, e2]
            exact (idempotentQuot c).mul ((idempotentQuot c).refl _) hWX
          · have e1 : freeSemigroupOfList (L ++ wordList W ++ R) h₁ =
                freeSemigroupOfList L hL * W * freeSemigroupOfList R hR :=
              wordList_injective (by simp [wordList_freeSemigroupOfList, wordList_mul])
            have e2 : freeSemigroupOfList (L ++ wordList X ++ R) h₂ =
                freeSemigroupOfList L hL * X * freeSemigroupOfList R hR :=
              wordList_injective (by simp [wordList_freeSemigroupOfList, wordList_mul])
            rw [e1, e2]
            exact (idempotentQuot c).mul ((idempotentQuot c).mul ((idempotentQuot c).refl _) hWX)
              ((idempotentQuot c).refl _)
      have hneW : P ++ wordList A ++ Q' ≠ [] := by
        intro h; exact hne1' (hl1.trans h)
      have hneX : P ++ wordList (A * A) ++ Q' ≠ [] := by
        intro h
        have h' : P ++ wordList A ++ wordList A ++ Q' = [] := by
          simpa [wordList_mul, List.append_assoc] using h
        exact hne2' (hl2.trans h')
      have hfin := hwrap P Q' A (A * A) hAA hneW hneX
      convert hfin using 1 <;>
        exact wordList_injective (by simp [wordList_freeSemigroupOfList, hl1, hl2, Q',
          wordList_mul, List.append_assoc])

/-- **Lemma 4.8 (part 1)**: If `X` (presented by `c`) is strongly non-commutative, then its
idempotent quotient `X_id` (`idempotentQuot c`) is also strongly non-commutative. -/
theorem lemma_4_8_stronglyNonCommutative {n : ℕ} {c : Con (FreeSemigroup (Fin n))}
    (hc : IsStronglyNonCommutative c) :
    IsStronglyNonCommutative (idempotentQuot c) := by
  have hstep : ∀ (P Q : List (Fin n)) (A B : FreeSemigroup (Fin n)),
      (c A B ∨ idempotentRel n A B) →
      ∀ (h₁ : P ++ wordList A ++ Q ≠ []) (h₂ : P ++ wordList B ++ Q ≠ []),
        let W₁ := freeSemigroupOfList (P ++ wordList A ++ Q) h₁
        let W₂ := freeSemigroupOfList (P ++ wordList B ++ Q) h₂
        initialMark W₁ = initialMark W₂ ∧
        terminalMark W₁ = terminalMark W₂ ∧
        OptionEquiv (idempotentQuot c) (initialStretch W₁) (initialStretch W₂) ∧
        OptionEquiv (idempotentQuot c) (terminalStretch W₁) (terminalStretch W₂) := by
    intro P Q A B hAB h₁ h₂
    rcases hAB with hcAB | ⟨D, hA_eq, hB_eq⟩
    · -- `c A B` implies `c W₁ W₂` since `c` is a congruence!
      have hcW : c (freeSemigroupOfList (P ++ wordList A ++ Q) h₁)
          (freeSemigroupOfList (P ++ wordList B ++ Q) h₂) := by
        by_cases hP : P = []
        · subst hP
          by_cases hQ : Q = []
          · subst hQ
            have e1 : freeSemigroupOfList ([] ++ wordList A ++ []) h₁ = A :=
              wordList_injective (by simp [wordList_freeSemigroupOfList])
            have e2 : freeSemigroupOfList ([] ++ wordList B ++ []) h₂ = B :=
              wordList_injective (by simp [wordList_freeSemigroupOfList])
            rw [e1, e2]; exact hcAB
          · have e1 : freeSemigroupOfList ([] ++ wordList A ++ Q) h₁ =
                A * freeSemigroupOfList Q hQ :=
              wordList_injective (by simp [wordList_freeSemigroupOfList, wordList_mul])
            have e2 : freeSemigroupOfList ([] ++ wordList B ++ Q) h₂ =
                B * freeSemigroupOfList Q hQ :=
              wordList_injective (by simp [wordList_freeSemigroupOfList, wordList_mul])
            rw [e1, e2]; exact c.mul hcAB (c.refl _)
        · by_cases hQ : Q = []
          · subst hQ
            have e1 : freeSemigroupOfList (P ++ wordList A ++ []) h₁ =
                freeSemigroupOfList P hP * A :=
              wordList_injective (by simp [wordList_freeSemigroupOfList, wordList_mul])
            have e2 : freeSemigroupOfList (P ++ wordList B ++ []) h₂ =
                freeSemigroupOfList P hP * B :=
              wordList_injective (by simp [wordList_freeSemigroupOfList, wordList_mul])
            rw [e1, e2]; exact c.mul (c.refl _) hcAB
          · have e1 : freeSemigroupOfList (P ++ wordList A ++ Q) h₁ =
                freeSemigroupOfList P hP * A * freeSemigroupOfList Q hQ :=
              wordList_injective (by simp [wordList_freeSemigroupOfList, wordList_mul])
            have e2 : freeSemigroupOfList (P ++ wordList B ++ Q) h₂ =
                freeSemigroupOfList P hP * B * freeSemigroupOfList Q hQ :=
              wordList_injective (by simp [wordList_freeSemigroupOfList, wordList_mul])
            rw [e1, e2]; exact c.mul (c.mul (c.refl _) hcAB) (c.refl _)
      obtain ⟨h1, h2, h3, h4⟩ := hc _ _ hcW
      refine ⟨h1, h2, ?_, ?_⟩
      · cases hU : initialStretch (freeSemigroupOfList (P ++ wordList A ++ Q) h₁) <;>
          cases hU' : initialStretch (freeSemigroupOfList (P ++ wordList B ++ Q) h₂) <;>
          simp_all only [OptionEquiv]
        exact le_idempotentQuot c h3
      · cases hU : terminalStretch (freeSemigroupOfList (P ++ wordList A ++ Q) h₁) <;>
          cases hU' : terminalStretch (freeSemigroupOfList (P ++ wordList B ++ Q) h₂) <;>
          simp_all only [OptionEquiv]
        exact le_idempotentQuot c h4
    · -- `D * D ↦ D`: apply `initial_of_dup_subword` directly and on reverses!
      subst hA_eq
      subst B
      obtain ⟨hm1, hs1⟩ := initial_of_dup_subword c P Q D
      have hW₁_eq : freeSemigroupOfList (P ++ wordList (D * D) ++ Q) h₁ =
          freeSemigroupOfList (P ++ wordList D ++ wordList D ++ Q)
            (by simpa [wordList_mul, List.append_assoc] using h₁) :=
        wordList_injective (by simp [wordList_freeSemigroupOfList, wordList_mul, List.append_assoc])
      obtain ⟨hm2, hs2⟩ := initial_of_dup_subword (reverseCon c) Q.reverse P.reverse (wordReverse D)
      have hrev_le : reverseCon (idempotentQuot c) = idempotentQuot (reverseCon c) := by
        apply le_antisymm
        · intro X Y hXY
          have hsub : idempotentQuot c ≤ reverseCon (idempotentQuot (reverseCon c)) := by
            refine Con.conGen_le.2 ?_
            intro U V hUV
            rcases hUV with hcUV | ⟨_, rfl, rfl⟩
            · exact le_idempotentQuot (reverseCon c)
                (by simpa [reverseCon, wordReverse_wordReverse] using hcUV)
            · change idempotentQuot (reverseCon c) (wordReverse (V * V)) (wordReverse V)
              rw [wordReverse_mul]
              exact idempotentQuot_mul_self (reverseCon c) (wordReverse V)
          have h' := hsub hXY
          simpa [reverseCon, wordReverse_wordReverse] using h'
        · refine Con.conGen_le.2 ?_
          intro U V hUV
          rcases hUV with hcUV | ⟨_, rfl, rfl⟩
          · exact le_idempotentQuot c hcUV
          · change idempotentQuot c (wordReverse (V * V)) (wordReverse V)
            rw [wordReverse_mul]
            exact idempotentQuot_mul_self c (wordReverse V)
      have hrev1 : wordReverse (freeSemigroupOfList (P ++ wordList (D * D) ++ Q) h₁) =
          freeSemigroupOfList (Q.reverse ++ wordList (wordReverse D) ++ wordList (wordReverse D) ++
            P.reverse) (by
              intro h
              have := List.append_eq_nil_iff.mp h
              have := List.append_eq_nil_iff.mp this.1
              exact wordList_ne_nil (wordReverse D) this.2) :=
        wordList_injective (by
          simp [wordList_wordReverse, wordList_freeSemigroupOfList, wordList_mul,
            List.append_assoc])
      have hrev2 : wordReverse (freeSemigroupOfList (P ++ wordList D ++ Q) h₂) =
          freeSemigroupOfList (Q.reverse ++ wordList (wordReverse D) ++ P.reverse) (by
            intro h
            have := List.append_eq_nil_iff.mp h
            exact wordList_ne_nil (wordReverse D) (List.append_eq_nil_iff.mp this.1).2) :=
        wordList_injective (by
          simp [wordList_wordReverse, wordList_freeSemigroupOfList, List.append_assoc])
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hW₁_eq]; exact hm1.symm
      · simp only [terminalMark, hrev1, hrev2]; exact hm2.symm
      · rw [hW₁_eq]; exact OptionEquiv.symm hs1
      · simp only [terminalStretch, hrev1, hrev2]
        have hs2' := OptionEquiv.symm hs2
        have hopt : ∀ (o₁ o₂ : Option (FreeSemigroup (Fin n))),
            OptionEquiv (idempotentQuot (reverseCon c)) o₁ o₂ →
            OptionEquiv (idempotentQuot c) (o₁.map wordReverse) (o₂.map wordReverse) := by
          intro o₁ o₂ ho
          cases o₁ <;> cases o₂
          · trivial
          · exact ho
          · exact ho
          · simp only [Option.map_some, OptionEquiv] at ho ⊢
            rw [← hrev_le] at ho
            simpa [reverseCon, wordReverse_wordReverse] using ho
        exact hopt _ _ hs2'
  -- Now prove `IsStronglyNonCommutative (idempotentQuot c)` by expressing `idempotentQuot c`
  -- as the transitive-symmetric-reflexive closure of single contextual steps!
  let Step : FreeSemigroup (Fin n) → FreeSemigroup (Fin n) → Prop :=
    fun W₁ W₂ ↦ ∃ (P Q : List (Fin n)) (A B : FreeSemigroup (Fin n)),
      (c A B ∨ idempotentRel n A B) ∧
      wordList W₁ = P ++ wordList A ++ Q ∧ wordList W₂ = P ++ wordList B ++ Q
  let R : FreeSemigroup (Fin n) → FreeSemigroup (Fin n) → Prop :=
    Relation.EqvGen Step
  have hR_con : ∃ cR : Con (FreeSemigroup (Fin n)), ∀ x y, cR x y ↔ R x y := by
    have hmul_left : ∀ {x y z : FreeSemigroup (Fin n)}, R x y → R (z * x) (z * y) := by
      intro x y z h
      induction h with
      | rel a b hab =>
        obtain ⟨P, Q, A, B, hAB, ha, hb⟩ := hab
        exact Relation.EqvGen.rel _ _ ⟨wordList z ++ P, Q, A, B, hAB,
          by simp [wordList_mul, ha, List.append_assoc],
          by simp [wordList_mul, hb, List.append_assoc]⟩
      | refl a => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have hmul_right : ∀ {x y z : FreeSemigroup (Fin n)}, R x y → R (x * z) (y * z) := by
      intro x y z h
      induction h with
      | rel a b hab =>
        obtain ⟨P, Q, A, B, hAB, ha, hb⟩ := hab
        exact Relation.EqvGen.rel _ _ ⟨P, Q ++ wordList z, A, B, hAB,
          by simp [wordList_mul, ha, List.append_assoc],
          by simp [wordList_mul, hb, List.append_assoc]⟩
      | refl a => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    refine ⟨{ r := R
              iseqv := Relation.EqvGen.is_equivalence Step
              mul' := fun h₁ h₂ ↦ Relation.EqvGen.trans _ _ _ (hmul_right h₁) (hmul_left h₂) },
            fun _ _ ↦ Iff.rfl⟩
  obtain ⟨cR, hcR⟩ := hR_con
  have hle : idempotentQuot c ≤ cR := by
    refine Con.conGen_le.2 ?_
    intro A B hAB
    rw [hcR]
    exact Relation.EqvGen.rel A B ⟨[], [], A, B, hAB, by simp, by simp⟩
  intro W W' hWW'
  have hR : R W W' := (hcR W W').1 (hle hWW')
  clear hWW'
  induction hR with
  | rel a b hab =>
    obtain ⟨P, Q, A, B, hAB, ha, hb⟩ := hab
    have h1 : P ++ wordList A ++ Q ≠ [] := ha ▸ wordList_ne_nil a
    have h2 : P ++ wordList B ++ Q ≠ [] := hb ▸ wordList_ne_nil b
    have ea : a = freeSemigroupOfList (P ++ wordList A ++ Q) h1 :=
      wordList_injective (by rw [wordList_freeSemigroupOfList, ha])
    have eb : b = freeSemigroupOfList (P ++ wordList B ++ Q) h2 :=
      wordList_injective (by rw [wordList_freeSemigroupOfList, hb])
    rw [ea, eb]
    exact hstep P Q A B hAB h1 h2
  | refl a =>
    exact ⟨rfl, rfl, OptionEquiv.refl _ _, OptionEquiv.refl _ _⟩
  | symm a b _ ih =>
    exact ⟨ih.1.symm, ih.2.1.symm, OptionEquiv.symm ih.2.2.1, OptionEquiv.symm ih.2.2.2⟩
  | trans a b d _ _ ih1 ih2 =>
    exact ⟨ih1.1.trans ih2.1, ih1.2.1.trans ih2.2.1,
      OptionEquiv.trans ih1.2.2.1 ih2.2.2.1, OptionEquiv.trans ih1.2.2.2 ih2.2.2.2⟩

/-- Canonical quotient map `c.Quotient →ₙ* (idempotentQuot c).Quotient`. -/
def toIdempotentQuotHom {n : ℕ} (c : Con (FreeSemigroup (Fin n))) :
    c.Quotient →ₙ* (idempotentQuot c).Quotient where
  toFun := Quotient.lift (fun W ↦ (idempotentQuot c).toQuotient W) fun _ _ h ↦
    (idempotentQuot c).eq.2 (le_idempotentQuot c h)
  map_mul' := fun x y ↦ by
    induction x using Quotient.ind with
    | _ a =>
      induction y using Quotient.ind with
      | _ b => rfl

/-- A binary semigroup circuit `circ` computes the linear operator `A x` over the generated
semigroup `X = FreeSemigroup (Fin n) / c` if on formal generators `{x_0, ..., x_{n-1}}` every
output word is congruent to `rowWord A i` modulo `c` (Sections 2.3 & 4.1). -/
@[expose] def ComputesMatrixMod {m n : ℕ} (circ : BinSemigroupCircuit n m)
    (c : Con (FreeSemigroup (Fin n))) (A : Matrix (Fin m) (Fin n) Bool)
    (hA : HasNonemptyRows A) : Prop :=
  ∀ i : Fin m,
    c (circ.eval (binSemigroupInterp (FreeSemigroup (Fin n))) FreeSemigroup.of i)
      (rowWord A i (hA i))

/-- A binary semigroup circuit `circ` computes the range queries `qs` over `X = FreeSemigroup / c`
if on formal generators every output word is congruent to `(qs i).word` modulo `c`. -/
@[expose] def ComputesRangesMod {m n : ℕ} (circ : BinSemigroupCircuit n m)
    (c : Con (FreeSemigroup (Fin n))) (qs : Fin m → Range n) : Prop :=
  ∀ i : Fin m,
    c (circ.eval (binSemigroupInterp (FreeSemigroup (Fin n))) FreeSemigroup.of i)
      (qs i).word

/-- Computing `A x` over a semigroup `S` is equivalent to computing `A x` modulo the identity
congruence `semigroupIdentCon S n` (i.e., over the relatively free semigroup `X_{S, n}`). -/
theorem computesMatrix_iff_computesMatrixMod {S : Type*} [Semigroup S] {m n : ℕ}
    (circ : BinSemigroupCircuit n m) (A : Matrix (Fin m) (Fin n) Bool)
    (hA : HasNonemptyRows A) :
    circ.ComputesMatrix (S := S) A hA ↔
      ComputesMatrixMod circ (semigroupIdentCon S n) A hA := by
  constructor
  · intro h i x
    have hmap := circ.map_eval (FreeSemigroup.lift x) FreeSemigroup.of
    have hlift : (FreeSemigroup.lift x : FreeSemigroup (Fin n) → S) ∘ FreeSemigroup.of = x :=
      funext (FreeSemigroup.lift_of x)
    rw [hlift, h x] at hmap
    simpa only [Function.comp_apply, linearOp_apply] using congrFun hmap i
  · intro h x
    funext i
    have hmap := circ.map_eval (FreeSemigroup.lift x) FreeSemigroup.of
    have hlift : (FreeSemigroup.lift x : FreeSemigroup (Fin n) → S) ∘ FreeSemigroup.of = x :=
      funext (FreeSemigroup.lift_of x)
    rw [hlift] at hmap
    rw [linearOp_apply]
    exact (congrFun hmap i).symm.trans (h i x)

/-- Computing range queries `qs` over `S` is equivalent to computing them modulo
`semigroupIdentCon S n`. -/
theorem computesRanges_iff_computesRangesMod {S : Type*} [Semigroup S] {m n : ℕ}
    (circ : BinSemigroupCircuit n m) (qs : Fin m → Range n) :
    circ.ComputesRanges (S := S) qs ↔
      ComputesRangesMod circ (semigroupIdentCon S n) qs := by
  constructor
  · intro h i x
    have hmap := circ.map_eval (FreeSemigroup.lift x) FreeSemigroup.of
    have hlift : (FreeSemigroup.lift x : FreeSemigroup (Fin n) → S) ∘ FreeSemigroup.of = x :=
      funext (FreeSemigroup.lift_of x)
    rw [hlift, h x] at hmap
    simpa only [Function.comp_apply, Range.eval_eq] using congrFun hmap i
  · intro h x
    funext i
    have hmap := circ.map_eval (FreeSemigroup.lift x) FreeSemigroup.of
    have hlift : (FreeSemigroup.lift x : FreeSemigroup (Fin n) → S) ∘ FreeSemigroup.of = x :=
      funext (FreeSemigroup.lift_of x)
    rw [hlift] at hmap
    change circ.eval (binSemigroupInterp S) x i = (qs i).eval x
    rw [Range.eval_eq]
    exact (congrFun hmap i).symm.trans (h i x)

/-- **Lemma 4.8 (part 2)**: Any binary circuit computing `A x` over `X` (modulo `c`) also computes
`A x` over the idempotent quotient `X_id` (modulo `idempotentQuot c`) with the same size. -/
theorem lemma_4_8_circuit {m n : ℕ} (c : Con (FreeSemigroup (Fin n)))
    (A : Matrix (Fin m) (Fin n) Bool) (hA : HasNonemptyRows A)
    (circ : BinSemigroupCircuit n m)
    (hcirc : ComputesMatrixMod circ c A hA) :
    ComputesMatrixMod circ (idempotentQuot c) A hA :=
  fun i ↦ le_idempotentQuot c (hcirc i)

/-! ### Non-Vacuity Witnesses: Free Semigroups, Free Idempotent Semigroups, and `(Bool, ||)` -/

private def powOne (k : ℕ) : FreeSemigroup (Fin 2) :=
  match k with
  | 0 => FreeSemigroup.of 1
  | k + 1 => powOne k * FreeSemigroup.of 1

/-- `FreeSemigroup (Fin 2)` is faithful non-commutative (Section 4.1). -/
theorem freeSemigroup_two_faithful_nonCommutative :
    IsFaithfulNonCommutative (FreeSemigroup (Fin 2)) := by
  intro n W W' h
  have heq : W = W' := by
    let a : FreeSemigroup (Fin 2) := FreeSemigroup.of 0
    let code : Fin n → FreeSemigroup (Fin 2) := fun j ↦ a * powOne j.val * a
    have hwl_powOne : ∀ k, wordList (powOne k) = List.replicate (k + 1) (1 : Fin 2) := by
      intro k
      induction k with
      | zero =>
        simp [powOne, wordList_of]
      | succ k ih =>
        rw [powOne, wordList_mul, ih, wordList_of, ← List.replicate_succ']
    have hwl_code : ∀ j : Fin n,
        wordList (code j) =
          (0 : Fin 2) :: List.replicate (j.val + 1) (1 : Fin 2) ++ [(0 : Fin 2)] := by
      intro j
      simp [code, wordList_mul, wordList_of, hwl_powOne, a]
    have hflat_list : ∀ (l : List (Fin n)) (hl : l ≠ []),
        wordList (FreeSemigroup.lift code (freeSemigroupOfList l hl)) =
          l.flatMap (fun j ↦ wordList (code j)) := by
      intro l
      induction l with
      | nil => intro hl; exact absurd rfl hl
      | cons j t ih =>
        intro hl
        cases t with
        | nil =>
          rw [freeSemigroupOfList_cons_nil, FreeSemigroup.lift_of]
          simp
        | cons j' t' =>
          have hsplit : freeSemigroupOfList (j :: j' :: t') hl =
              FreeSemigroup.of j * freeSemigroupOfList (j' :: t') (List.cons_ne_nil j' t') := by
            apply wordList_injective
            rw [wordList_freeSemigroupOfList, wordList_mul, wordList_of,
              wordList_freeSemigroupOfList]
            rfl
          rw [hsplit, map_mul, wordList_mul, FreeSemigroup.lift_of,
            ih (List.cons_ne_nil j' t'), List.flatMap_cons]
          rfl
    have hflat : ∀ U : FreeSemigroup (Fin n),
        wordList (FreeSemigroup.lift code U) =
          (wordList U).flatMap (fun j ↦ wordList (code j)) := by
      intro U
      have hU : U = freeSemigroupOfList (wordList U) (wordList_ne_nil U) :=
        wordList_injective (by rw [wordList_freeSemigroupOfList])
      conv_lhs => rw [hU]
      exact hflat_list (wordList U) (wordList_ne_nil U)
    have hinj : ∀ (l₁ l₂ : List (Fin n)),
        l₁.flatMap (fun j ↦ wordList (code j)) = l₂.flatMap (fun j ↦ wordList (code j)) →
        l₁ = l₂ := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ h
        cases l₂ with
        | nil => rfl
        | cons j t =>
          simp only [List.flatMap_nil, List.flatMap_cons, hwl_code] at h
          cases h
      | cons j₁ t₁ ih =>
        intro l₂ h
        cases l₂ with
        | nil =>
          simp only [List.flatMap_nil, List.flatMap_cons, hwl_code] at h
          cases h
        | cons j₂ t₂ =>
          have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
          have hrep : ∀ (k₁ k₂ : ℕ) (r₁ r₂ : List (Fin 2)),
              List.replicate k₁ (1 : Fin 2) ++ (0 : Fin 2) :: r₁ =
                List.replicate k₂ (1 : Fin 2) ++ (0 : Fin 2) :: r₂ →
              k₁ = k₂ ∧ r₁ = r₂ := by
            intro k₁
            induction k₁ with
            | zero =>
              intro k₂ r₁ r₂ he
              cases k₂ with
              | zero => simpa using he
              | succ k₂ =>
                simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
                  List.cons_append, List.cons.injEq] at he
                exact absurd he.1 h01
            | succ k₁ ihk =>
              intro k₂ r₁ r₂ he
              cases k₂ with
              | zero =>
                simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
                  List.cons_append, List.cons.injEq] at he
                exact absurd he.1.symm h01
              | succ k₂ =>
                simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at he
                obtain ⟨hk, hr⟩ := ihk k₂ r₁ r₂ he
                exact ⟨by omega, hr⟩
          rw [List.flatMap_cons, List.flatMap_cons, hwl_code, hwl_code] at h
          simp only [List.cons_append, List.append_assoc] at h
          obtain ⟨hjval, ht⟩ := hrep _ _ _ _ (List.cons.inj h).2
          have hj : j₁ = j₂ := Fin.ext (by omega)
          rw [hj, ih t₂ ht]
    apply wordList_injective
    apply hinj
    rw [← hflat W, ← hflat W', h code]
  subst heq
  exact ⟨rfl, rfl, OptionEquiv.refl _ _, OptionEquiv.refl _ _⟩

/-- The free idempotent congruence `idempotentQuot ⊥` on `Fin n` is strongly non-commutative
and idempotent (Section 4.1, remark after Definition 4.5). -/
theorem freeBand_stronglyNonCommutative (n : ℕ) :
    IsStronglyNonCommutative (idempotentQuot (⊥ : Con (FreeSemigroup (Fin n)))) := by
  apply lemma_4_8_stronglyNonCommutative
  intro W W' h
  have : W = W' := h
  subst this
  exact ⟨rfl, rfl, OptionEquiv.refl _ _, OptionEquiv.refl _ _⟩

end Papers.toc_v021a009
