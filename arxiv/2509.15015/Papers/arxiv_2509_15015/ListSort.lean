module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harrison Oates, Hyeonggeun Yun, Nikhila
   Gurusinghe, "Theorem Provers: One Size Fits All?", arXiv:2509.15015,
   https://arxiv.org/abs/2509.15015. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Sort.Insertion
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Multiset.Count

/-!
# Polymorphic Insertion Sort on Lists (`arXiv:2509.15015`, Section 3.2)

Formalization of the polymorphic list insertion-sort specification, lemmas, and correctness theorem
from Section 3.2 ("Proof writing") of Harrison Oates, Hyeonggeun Yun, and Nikhila Gurusinghe,
"Theorem Provers: One Size Fits All?" (`arXiv:2509.15015`, `main.tex`).

## Main definitions

- `Papers.arxiv_2509_15015.Sorted`: inductive adjacent-pair sortedness (`List.IsChain leq`),
  matching equations (1)–(3) (`main.tex:353–357`) and the Coq `Inductive sorted`
  (`main.tex:383–387`).
- `Papers.arxiv_2509_15015.contents`: multiset of elements of a list (`Multiset.ofList`),
  matching `contents : list A → multiset A` (`main.tex:359–360`).
- `Papers.arxiv_2509_15015.insert` and `Papers.arxiv_2509_15015.sort`: polymorphic insertion
  sort (`List.orderedInsert` and `List.insertionSort`), matching the Coq `Fixpoint` definitions
  (`main.tex:396–406`).
- `Papers.arxiv_2509_15015.haskellInsert` and `Papers.arxiv_2509_15015.haskellSort`: literal
  transcriptions of the introductory Haskell snippet (`main.tex:343–349`) whose empty-list base
  case returns `[]`, used to state the formalization-note counterexample.

## Main results

- `Papers.arxiv_2509_15015.contents_insert`: Lemma (4) (`main.tex:364`).
- `Papers.arxiv_2509_15015.sorted_insert`: Lemma (5) (`main.tex:365`).
- `Papers.arxiv_2509_15015.contents_sort`: Lemma (6) (`main.tex:366`).
- `Papers.arxiv_2509_15015.insertion_sort_correct`: Main Theorem (`main.tex:370–372`).
- `Papers.arxiv_2509_15015.insertion_sort_correct_of_coq_hyps` and
  `Papers.arxiv_2509_15015.insertion_sort_pairwise_correct_of_coq_hyps`: correctness directly
  under the Coq hypotheses `leq_dec`, `leq_trans`, and `leq_total` (`main.tex:390–392`).
- `Papers.arxiv_2509_15015.haskellInsert_contents_ne` and
  `Papers.arxiv_2509_15015.haskellSort_contents_ne`: refutation of multiset preservation for the
  printed Haskell base case `insert i [] = []` (`main.tex:344`).
-/

public section

namespace Papers.arxiv_2509_15015

section Specification

variable {α : Type*} (leq : α → α → Prop)

/-- Adjacent-pair sortedness predicate on lists, coinciding constructor-for-constructor with
equations (1)–(3) (`main.tex:353–357`) and the Coq `Inductive sorted` (`main.tex:383–387`). -/
public abbrev Sorted (l : List α) : Prop :=
  List.IsChain leq l

/-- Equation (1) / `sorted_nil` (`main.tex:354, 384`): the empty list is sorted. -/
theorem sorted_nil : Sorted leq [] :=
  List.IsChain.nil

/-- Equation (2) / `sorted_singleton` (`main.tex:355, 385`): every singleton list is sorted. -/
theorem sorted_singleton (n : α) : Sorted leq [n] :=
  List.IsChain.singleton n

/-- Equation (3) / `sorted_cons` (`main.tex:356, 386`): prepending `n` to a sorted list `m :: p`
with `leq n m` yields a sorted list. -/
theorem sorted_cons (m n : α) (p : List α) (hnm : leq n m) (hmp : Sorted leq (m :: p)) :
    Sorted leq (n :: m :: p) :=
  List.IsChain.cons_cons hnm hmp

/-- Characterization of `Sorted` on a list of length at least `2`. -/
theorem sorted_cons_cons_iff (x y : α) (ys : List α) :
    Sorted leq (x :: y :: ys) ↔ leq x y ∧ Sorted leq (y :: ys) :=
  List.isChain_cons_cons

/-- Under transitivity (`leq_trans`, `main.tex:391`), adjacent-pair `Sorted` is equivalent to
all-pairs `List.Pairwise`. -/
theorem sorted_iff_pairwise [IsTrans α leq] {l : List α} :
    Sorted leq l ↔ List.Pairwise leq l :=
  List.isChain_iff_pairwise

/-- For a preorder, `Sorted (· ≤ ·)` coincides with Mathlib's `List.SortedLE`. -/
theorem sorted_iff_sortedLE [Preorder α] {l : List α} :
    Sorted (· ≤ ·) l ↔ l.SortedLE :=
  List.sortedLE_iff_isChain.symm

/-- Multiset of elements of a list (`contents : list A → multiset A`, `main.tex:359`). -/
public abbrev contents (l : List α) : Multiset α :=
  Multiset.ofList l

/-- Multiset extensionality (`main.tex:359–360`, via `Multiset.ext`): two lists have equal
`contents` if and only if the multiplicities of all elements coincide. -/
theorem contents_eq_iff_count_eq [DecidableEq α] (l₁ l₂ : List α) :
    contents l₁ = contents l₂ ↔
      ∀ x : α, Multiset.count x (contents l₁) = Multiset.count x (contents l₂) :=
  Multiset.ext

/-- Two lists have equal `contents` if and only if they are permutations of one another. -/
theorem contents_eq_iff_perm (l₁ l₂ : List α) :
    contents l₁ = contents l₂ ↔ l₁.Perm l₂ :=
  Multiset.coe_eq_coe

/-- Coq's totality hypothesis `∀ a b, ¬ leq a b → leq b a` (`main.tex:392`) implies
`Std.Total leq`. -/
theorem total_of_coq_total {leq : α → α → Prop}
    (h_total : ∀ a b, ¬ leq a b → leq b a) : Std.Total leq := by
  refine ⟨fun a b ↦ ?_⟩
  by_cases h : leq a b
  · exact Or.inl h
  · exact Or.inr (h_total a b h)

/-- Conversely, `Std.Total leq` implies Coq's `leq_total` (`main.tex:392`). -/
theorem coq_total_of_total {leq : α → α → Prop} [Std.Total leq] (a b : α)
    (h : ¬ leq a b) : leq b a :=
  (Std.Total.total a b).resolve_left h

/-- Coq's `leq_total` automatically yields reflexivity of `leq`. -/
theorem refl_of_coq_total {leq : α → α → Prop}
    (h_total : ∀ a b, ¬ leq a b → leq b a) (a : α) : leq a a := by
  by_cases h : leq a a
  · exact h
  · exact h_total a a h

end Specification

section CoqInsertionSort

variable {α : Type*} (leq : α → α → Prop) [DecidableRel leq]

/-- Ordered insertion into a list (`List.orderedInsert`), matching the Coq `Fixpoint insert`
(`main.tex:396–400`). -/
public abbrev insert (i : α) (l : List α) : List α :=
  List.orderedInsert leq i l

/-- Polymorphic insertion sort on lists (`List.insertionSort`), matching the Coq `Fixpoint sort`
(`main.tex:402–406`). -/
public abbrev sort (l : List α) : List α :=
  List.insertionSort leq l

/-- Base equation of `insert` (`main.tex:398`): `insert i [] = [i]`. -/
theorem insert_nil (i : α) : insert leq i [] = [i] :=
  List.orderedInsert_nil leq i

/-- Recursive equation of `insert` (`main.tex:399`). -/
theorem insert_cons (i x : α) (xs : List α) :
    insert leq i (x :: xs) = if leq i x then i :: x :: xs else x :: insert leq i xs :=
  List.orderedInsert_cons leq i x xs

/-- Base equation of `sort` (`main.tex:404`): `sort [] = []`. -/
theorem sort_nil : sort leq [] = [] :=
  List.insertionSort_nil leq

/-- Recursive equation of `sort` (`main.tex:405`): `sort (x :: xs) = insert x (sort xs)`. -/
theorem sort_cons (x : α) (xs : List α) : sort leq (x :: xs) = insert leq x (sort leq xs) :=
  List.insertionSort_cons leq x xs

/-- Lemma (4) (`main.tex:364`): inserting `x` into `l` produces a list with the same multiset
contents as `x :: l`. -/
theorem contents_insert (x : α) (l : List α) :
    contents (insert leq x l) = contents (x :: l) :=
  Multiset.coe_eq_coe.mpr (List.perm_orderedInsert leq x l)

/-- Lemma (5) (`main.tex:365`): inserting `x` into a sorted list preserves `Sorted`.
Notice that for the adjacent-pair predicate `Sorted` (`List.IsChain`), decidability and totality
of `leq` already suffice without requiring transitivity. -/
theorem sorted_insert [Std.Total leq] (x : α) (l : List α) (hl : Sorted leq l) :
    Sorted leq (insert leq x l) := by
  induction l with
  | nil =>
    rw [insert_nil]
    exact sorted_singleton leq x
  | cons y ys ih =>
    rw [insert_cons]
    split_ifs with hxy
    · exact sorted_cons leq y x ys hxy hl
    · have hyx : leq y x := (Std.Total.total x y).resolve_left hxy
      cases ys with
      | nil =>
        rw [insert_nil]
        exact sorted_cons leq x y [] hyx (sorted_singleton leq x)
      | cons z zs =>
        have hcons : leq y z ∧ Sorted leq (z :: zs) := (sorted_cons_cons_iff leq y z zs).mp hl
        have hih := ih hcons.2
        rw [insert_cons] at hih ⊢
        split_ifs with hxz
        · exact sorted_cons leq x y (z :: zs) hyx (sorted_cons leq z x zs hxz hcons.2)
        · simp only [hxz, ↓reduceIte] at hih
          exact sorted_cons leq z y (insert leq x zs) hcons.1 hih

/-- All-pairs variant of Lemma (5) recalling `List.Pairwise.orderedInsert` under transitivity. -/
theorem pairwise_insert [Std.Total leq] [IsTrans α leq] (x : α) (l : List α)
    (hl : List.Pairwise leq l) : List.Pairwise leq (insert leq x l) :=
  List.Pairwise.orderedInsert x l hl

/-- Lemma (6) (`main.tex:366`): sorting a list preserves its multiset contents. -/
theorem contents_sort (l : List α) : contents l = contents (sort leq l) :=
  Multiset.coe_eq_coe.mpr (List.perm_insertionSort leq l).symm

/-- Sortedness of the output of `sort` under decidability and totality of `leq`. -/
theorem sorted_sort [Std.Total leq] (l : List α) : Sorted leq (sort leq l) := by
  induction l with
  | nil =>
    rw [sort_nil]
    exact sorted_nil leq
  | cons x xs ih =>
    rw [sort_cons]
    exact sorted_insert leq x (sort leq xs) ih

/-- All-pairs sortedness of `sort`, directly recalling Mathlib's `List.pairwise_insertionSort`. -/
theorem pairwise_sort [Std.Total leq] [IsTrans α leq] (l : List α) :
    List.Pairwise leq (sort leq l) :=
  List.pairwise_insertionSort leq l

/-- Main Theorem (`main.tex:370–372`): insertion sort preserves multiset contents and outputs a
sorted list. -/
theorem insertion_sort_correct [Std.Total leq] (l : List α) :
    contents l = contents (sort leq l) ∧ Sorted leq (sort leq l) :=
  ⟨contents_sort leq l, sorted_sort leq l⟩

/-- Main Theorem (`main.tex:370–372`) stated directly under the Coq hypotheses `leq_dec` and
`leq_total` (`main.tex:390, 392`). -/
theorem insertion_sort_correct_of_coq_hyps
    (h_total : ∀ a b, ¬ leq a b → leq b a) (l : List α) :
    contents l = contents (sort leq l) ∧ Sorted leq (sort leq l) := by
  have : Std.Total leq := total_of_coq_total h_total
  exact insertion_sort_correct leq l

/-- Strengthened all-pairs correctness theorem under all three Coq hypotheses `leq_dec`,
`leq_trans`, and `leq_total` (`main.tex:390–392`). -/
theorem insertion_sort_pairwise_correct_of_coq_hyps
    (h_trans : ∀ a b c, leq a b → leq b c → leq a c)
    (h_total : ∀ a b, ¬ leq a b → leq b a) (l : List α) :
    contents l = contents (sort leq l) ∧ List.Pairwise leq (sort leq l) := by
  have : IsTrans α leq := ⟨h_trans⟩
  have : Std.Total leq := total_of_coq_total h_total
  exact ⟨contents_sort leq l, pairwise_sort leq l⟩

/-- Specialization of the Main Theorem to any `[LinearOrder α]`, expressing sortedness via
Mathlib's `List.SortedLE`. -/
theorem insertion_sort_correct_linearOrder [LinearOrder α] (l : List α) :
    contents l = contents (sort (· ≤ ·) l) ∧ (sort (· ≤ ·) l).SortedLE :=
  ⟨contents_sort (· ≤ ·) l, (sorted_iff_sortedLE (α := α)).mp (sorted_sort (· ≤ ·) l)⟩

end CoqInsertionSort

section CslibBridge

/-- Agreement with `Cslib`'s monadic insertion sort `List.insertionSortM` (typed at `Type`)
instantiated in the `Id` monad. -/
theorem sort_eq_idRun_insertionSortM {α : Type} (leq : α → α → Prop) [DecidableRel leq]
    (l : List α) :
    sort leq l = Id.run (List.insertionSortM (fun a b ↦ pure (decide (leq a b))) l) := by
  simp [sort]

end CslibBridge

section HaskellSnippetNote

variable {α : Type*} (leq : α → α → Prop) [DecidableRel leq]

/-- Literal transcription of the Haskell `insert` snippet printed at `main.tex:343–345`, where the
empty-list base case returns `[]` rather than `[i]`. -/
def haskellInsert (i : α) : List α → List α
  | [] => []
  | x :: xs => if leq i x then i :: x :: xs else x :: haskellInsert i xs

/-- Literal transcription of the Haskell `sort` snippet printed at `main.tex:347–349`. -/
def haskellSort : List α → List α
  | [] => []
  | x :: xs => haskellInsert leq x (haskellSort xs)

/-- Empty-list base case of `haskellInsert` (`main.tex:344`): returns `[]`. -/
@[simp]
theorem haskellInsert_nil (i : α) : haskellInsert leq i [] = [] := by
  rfl

/-- Cons step of `haskellInsert` (`main.tex:345`). -/
@[simp]
theorem haskellInsert_cons (i x : α) (xs : List α) :
    haskellInsert leq i (x :: xs) =
      if leq i x then i :: x :: xs else x :: haskellInsert leq i xs := by
  rfl

/-- Empty-list base case of `haskellSort` (`main.tex:348`). -/
@[simp]
theorem haskellSort_nil : haskellSort leq [] = [] := by
  rfl

/-- Cons step of `haskellSort` (`main.tex:349`). -/
@[simp]
theorem haskellSort_cons (x : α) (xs : List α) :
    haskellSort leq (x :: xs) = haskellInsert leq x (haskellSort leq xs) := by
  rfl

/-- Because `haskellInsert leq i [] = []`, `haskellSort` collapses every list to `[]`. -/
theorem haskellSort_eq_nil (l : List α) : haskellSort leq l = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Counterexample to Lemma (4) (`main.tex:364`) for the printed Haskell base case
`insert i [] = []` (`main.tex:344`): the multiset of `haskellInsert leq x []` is empty, whereas
`contents [x]` has cardinality `1`. -/
theorem haskellInsert_contents_ne (x : α) :
    contents (haskellInsert leq x []) ≠ contents [x] := by
  intro h
  have hcard := congrArg Multiset.card h
  simp at hcard

/-- Counterexample to Lemma (6) (`main.tex:366`) and the Main Theorem (`main.tex:370–372`) for
the printed Haskell snippet (`main.tex:343–349`): any nonempty list loses all elements. -/
theorem haskellSort_contents_ne {l : List α} (hl : l ≠ []) :
    contents l ≠ contents (haskellSort leq l) := by
  rw [haskellSort_eq_nil]
  intro h
  have hcard := congrArg Multiset.card h
  simp only [Multiset.coe_card, List.length_nil] at hcard
  exact hl (List.eq_nil_of_length_eq_zero hcard)

/-- Concrete `ℕ` counterexample demonstrating `haskellInsert` drops the inserted element on `[]`. -/
theorem haskellInsert_contents_counterexample :
    contents (haskellInsert (· ≤ ·) (0 : ℕ) []) ≠ contents ([0] : List ℕ) :=
  haskellInsert_contents_ne (· ≤ ·) 0

/-- Concrete `ℕ` counterexample demonstrating `haskellSort` fails on `[2, 1, 3]`. -/
theorem haskellSort_contents_counterexample :
    contents ([2, 1, 3] : List ℕ) ≠ contents (haskellSort (· ≤ ·) ([2, 1, 3] : List ℕ)) :=
  haskellSort_contents_ne (· ≤ ·) (by decide)

end HaskellSnippetNote

section ConcreteExamplesAndNonVacuity

/-- Concrete evaluation of `sort` on the paper's benchmark list `[2, 1, 3]` (`main.tex:539–540`). -/
theorem sort_example_213 : sort (· ≤ ·) ([2, 1, 3] : List ℕ) = [1, 2, 3] := by
  simp [sort]

/-- Non-degenerate joint-hypothesis witness on `ℤ` with negative values, duplicates, and
inversions, showing all hypotheses and conclusions of `insertion_sort_correct` hold simultaneously
on a nontrivial input. -/
theorem insertion_sort_nonvacuity_int :
    contents ([3, -1, 2, -1, 0] : List ℤ) = contents (sort (· ≤ ·) ([3, -1, 2, -1, 0] : List ℤ)) ∧
      Sorted (· ≤ ·) (sort (· ≤ ·) ([3, -1, 2, -1, 0] : List ℤ)) ∧
      sort (· ≤ ·) ([3, -1, 2, -1, 0] : List ℤ) = [-1, -1, 0, 2, 3] := by
  refine ⟨contents_sort (· ≤ ·) _, sorted_sort (· ≤ ·) _, ?_⟩
  simp [sort]

/-- Non-degenerate witness on a non-antisymmetric total preorder (`ℕ × ℕ` ordered by first
coordinate), confirming that `insertion_sort_pairwise_correct_of_coq_hyps` applies genuinely
beyond linear orders and preserves relative order of keys with equal first coordinates. -/
theorem insertion_sort_nonvacuity_preorder :
    (∀ a b c : ℕ × ℕ, a.1 ≤ b.1 → b.1 ≤ c.1 → a.1 ≤ c.1) ∧
      (∀ a b : ℕ × ℕ, ¬ a.1 ≤ b.1 → b.1 ≤ a.1) ∧
      contents ([(2, 10), (1, 20), (2, 30), (1, 40)] : List (ℕ × ℕ)) =
        contents (sort (fun p q : ℕ × ℕ ↦ p.1 ≤ q.1) [(2, 10), (1, 20), (2, 30), (1, 40)]) ∧
      List.Pairwise (fun p q : ℕ × ℕ ↦ p.1 ≤ q.1)
        (sort (fun p q : ℕ × ℕ ↦ p.1 ≤ q.1) [(2, 10), (1, 20), (2, 30), (1, 40)]) ∧
      sort (fun p q : ℕ × ℕ ↦ p.1 ≤ q.1) [(2, 10), (1, 20), (2, 30), (1, 40)] =
        [(1, 20), (1, 40), (2, 10), (2, 30)] := by
  refine ⟨fun _ _ _ h1 h2 ↦ le_trans h1 h2, fun _ _ h ↦ le_of_not_ge h, ?_, ?_, ?_⟩
  · exact contents_sort _ _
  · exact (insertion_sort_pairwise_correct_of_coq_hyps (fun p q : ℕ × ℕ ↦ p.1 ≤ q.1)
      (fun _ _ _ h1 h2 ↦ le_trans h1 h2) (fun _ _ h ↦ le_of_not_ge h) _).2
  · simp [sort]

end ConcreteExamplesAndNonVacuity

end Papers.arxiv_2509_15015
