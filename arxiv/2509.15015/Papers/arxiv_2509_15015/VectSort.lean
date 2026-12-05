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

public import Mathlib.Data.Vector.Basic
public import Papers.arxiv_2509_15015.ListSort

/-!
# Certified Insertion Sort on Length-Indexed Vectors (`arXiv:2509.15015`, Sections 3.2–3.3)

Formalization of the Idris2 dependently typed `Vect`-based certified insertion sort from
Sections 3.2–3.3 of Harrison Oates, Hyeonggeun Yun, and Nikhila Gurusinghe, "Theorem Provers:
One Size Fits All?" (`arXiv:2509.15015`, `main.tex:411–448, 490–495, 531–541`), together with an
equivalence proof identifying its output with the `List`-based insertion sort of `ListSort.lean`.

## Main definitions

- `Papers.arxiv_2509_15015.VectSorted`: sortedness on `List.Vector α n` (`IsSorted`,
  `main.tex:413–425`).
- `Papers.arxiv_2509_15015.ElemsAreSame`: multiset equivalence on `List.Vector α n`
  (`main.tex:431, 536`).
- `Papers.arxiv_2509_15015.HeadIs`: head witness predicate on nonempty vectors
  (`main.tex:435–437`).
- `Papers.arxiv_2509_15015.ofList`: order-preserving conversion `List α → List.Vector α l.length`
  (`Data.Vect.fromList`, `main.tex:442`).
- `Papers.arxiv_2509_15015.vectInsertAux`, `Papers.arxiv_2509_15015.vectInsert`, and
  `Papers.arxiv_2509_15015.vectInsertionSort`: certified dependent-pair insertion helper
  (`insert'`), insertion (`insert`), and insertion sort (`insertionSort`) returning both the output
  vector and proofs of sortedness and multiset preservation (`main.tex:428–438, 491–494, 533–536`).

## Main results

- `Papers.arxiv_2509_15015.vectInsertionSort_sorted` and
  `Papers.arxiv_2509_15015.vectInsertionSort_elemsAreSame`: certified correctness guarantees.
- `Papers.arxiv_2509_15015.vectInsert_val_toList` and
  `Papers.arxiv_2509_15015.vectInsertionSort_val_toList`: exact computational equivalence
  between the Idris2 `Vect` and Coq `List` implementations.
- `Papers.arxiv_2509_15015.vectInsertionSort_ofList_toList`: `List` support via `ofList`/`toList`
  (`main.tex:442`).
- `Papers.arxiv_2509_15015.vectInsertionSort_example_213`: verification of the paper's REPL
  example `insertionSort [2, 1, 3] = [1, 2, 3]` (`main.tex:539–540`).
-/

public section

namespace Papers.arxiv_2509_15015

section VectorPredicates

variable {α : Type*} (leq : α → α → Prop)

/-- Sortedness predicate on length-indexed vectors `List.Vector α n`, corresponding to Idris2's
`IsSorted` (`main.tex:413–425`). -/
public abbrev VectSorted {n : ℕ} (xs : List.Vector α n) : Prop :=
  Sorted leq xs.toList

/-- Constructor `IsSortedZero` (`main.tex:414–415`): the empty vector is sorted. -/
theorem isSortedZero : VectSorted leq List.Vector.nil :=
  sorted_nil leq

/-- Constructor `IsSortedOne` (`main.tex:416–419`): every singleton vector is sorted. -/
theorem isSortedOne (x : α) : VectSorted leq (x ::ᵥ List.Vector.nil) :=
  sorted_singleton leq x

/-- Constructor `IsSortedMany` (`main.tex:420–424`): prepending `x` to a sorted vector `y ::ᵥ ys`
with `leq x y` yields a sorted vector. -/
theorem isSortedMany {n : ℕ} (x y : α) (ys : List.Vector α n)
    (hxy : leq x y) (hys : VectSorted leq (y ::ᵥ ys)) :
    VectSorted leq (x ::ᵥ y ::ᵥ ys) :=
  sorted_cons leq y x ys.toList hxy hys

/-- `VectSorted` coincides with `Sorted` on the underlying list (`main.tex:442`). -/
theorem vectSorted_iff_toList {n : ℕ} (xs : List.Vector α n) :
    VectSorted leq xs ↔ Sorted leq xs.toList :=
  Iff.rfl

/-- Characterization of `VectSorted` on a vector of length at least `2`. -/
theorem vectSorted_cons_cons_iff {n : ℕ} (x y : α) (ys : List.Vector α n) :
    VectSorted leq (x ::ᵥ y ::ᵥ ys) ↔ leq x y ∧ VectSorted leq (y ::ᵥ ys) := by
  rw [vectSorted_iff_toList, vectSorted_iff_toList, List.Vector.toList_cons,
    List.Vector.toList_cons, sorted_cons_cons_iff]

/-- Element-preservation predicate `ElemsAreSame` on length-indexed vectors (`main.tex:431, 536`):
two vectors of length `n` contain the same multiset of elements. -/
public abbrev ElemsAreSame {n : ℕ} (xs ys : List.Vector α n) : Prop :=
  contents xs.toList = contents ys.toList

/-- Proof `NilIsNil` (`main.tex:494`): the empty vector has the same elements as itself. -/
theorem nilIsNil : ElemsAreSame (List.Vector.nil : List.Vector α 0) List.Vector.nil :=
  rfl

/-- Proof `XsIsXs` (`main.tex:433`): reflexivity of `ElemsAreSame`. -/
theorem xsIsXs {n : ℕ} (xs : List.Vector α n) : ElemsAreSame xs xs :=
  rfl

/-- Symmetry of `ElemsAreSame`. -/
theorem elemsAreSame_symm {n : ℕ} {xs ys : List.Vector α n} (h : ElemsAreSame xs ys) :
    ElemsAreSame ys xs :=
  h.symm

/-- Transitivity of `ElemsAreSame`. -/
theorem elemsAreSame_trans {n : ℕ} {xs ys zs : List.Vector α n}
    (h₁ : ElemsAreSame xs ys) (h₂ : ElemsAreSame ys zs) : ElemsAreSame xs zs :=
  h₁.trans h₂

/-- `ElemsAreSame` is preserved by prepending the same element. -/
theorem elemsAreSame_cons {n : ℕ} (x : α) {xs ys : List.Vector α n}
    (h : ElemsAreSame xs ys) : ElemsAreSame (x ::ᵥ xs) (x ::ᵥ ys) := by
  have hperm : xs.toList.Perm ys.toList := (contents_eq_iff_perm xs.toList ys.toList).mp h
  exact (contents_eq_iff_perm _ _).mpr (by simpa only [List.Vector.toList_cons] using hperm.cons x)

/-- Swapping the first two elements preserves `ElemsAreSame`. -/
theorem elemsAreSame_swap {n : ℕ} (x y : α) (xs : List.Vector α n) :
    ElemsAreSame (x ::ᵥ y ::ᵥ xs) (y ::ᵥ x ::ᵥ xs) := by
  exact (contents_eq_iff_perm _ _).mpr
    (by simpa only [List.Vector.toList_cons] using List.Perm.swap y x xs.toList)

/-- `ElemsAreSame` is equivalent to permutation of the underlying lists. -/
theorem elemsAreSame_iff_perm {n : ℕ} (xs ys : List.Vector α n) :
    ElemsAreSame xs ys ↔ xs.toList.Perm ys.toList :=
  Multiset.coe_eq_coe

/-- `ElemsAreSame` is equivalent to equality of all element multiplicities (`main.tex:360`). -/
theorem elemsAreSame_iff_count_eq [DecidableEq α] {n : ℕ} (xs ys : List.Vector α n) :
    ElemsAreSame xs ys ↔
      ∀ a : α, Multiset.count a (contents xs.toList) = Multiset.count a (contents ys.toList) :=
  Multiset.ext

/-- Head witness predicate `HeadIs` on nonempty vectors (`main.tex:435–437`). -/
public abbrev HeadIs {n : ℕ} (xs : List.Vector α (n + 1)) (x : α) : Prop :=
  xs.head = x

/-- Constructor `MkHeadIs` (`main.tex:435`): the head of `x ::ᵥ xs` is `x`. -/
theorem mkHeadIs {n : ℕ} (x : α) (xs : List.Vector α n) : HeadIs (x ::ᵥ xs) x :=
  List.Vector.head_cons x xs

/-- Order-preserving conversion from `List` to `List.Vector`, corresponding to Idris2's
`Data.Vect.fromList` (`main.tex:442`). -/
def ofList (l : List α) : List.Vector α l.length :=
  ⟨l, rfl⟩

/-- `toList` is a left inverse to `ofList`, preserving element order (`main.tex:442`). -/
@[simp]
theorem toList_ofList (l : List α) : (ofList l).toList = l := by
  rfl

/-- Element-wise order preservation of `ofList` (`main.tex:442`). -/
theorem ofList_getElem (l : List α) (i : ℕ) (hi : i < l.length) :
    (ofList l)[i] = l[i] := by
  rfl

/-- `ofList` preserves and reflects sortedness (`main.tex:442`). -/
theorem vectSorted_ofList_iff (l : List α) :
    VectSorted leq (ofList l) ↔ Sorted leq l := by
  rfl

end VectorPredicates

section CertifiedVectSort

variable {α : Type*} (leq : α → α → Prop) [DecidableRel leq] [Std.Total leq]

/-- Certified insertion helper `insert'` (`main.tex:436–437`): given a nonempty sorted vector
`xs` of length `n + 1` with head `x` (`HeadIs xs x`), inserts `y` and returns a certified vector
`xs'` of length `n + 2` that is sorted, has head equal to `x` or `y`, and preserves multiset
elements (`ElemsAreSame (y ::ᵥ xs) xs'`). -/
def vectInsertAux :
    ∀ {n : ℕ} (xs : List.Vector α (n + 1)) (y : α) {x : α},
      VectSorted leq xs → HeadIs xs x →
      { xs' : List.Vector α (n + 2) //
        VectSorted leq xs' ∧ (HeadIs xs' x ∨ HeadIs xs' y) ∧ ElemsAreSame (y ::ᵥ xs) xs' }
  | 0, xs, y, x, _hxs, hhead =>
    let a := xs.head
    have hxs_eq : xs = a ::ᵥ List.Vector.nil := by
      rw [← List.Vector.cons_head_tail xs, List.Vector.eq_nil xs.tail]
    have hax : a = x := hhead
    if hya : leq y a then
      ⟨y ::ᵥ xs,
        by
          rw [hxs_eq]
          exact isSortedMany leq y a List.Vector.nil hya (isSortedOne leq a),
        Or.inr (mkHeadIs y xs),
        xsIsXs (y ::ᵥ xs)⟩
    else
      have hay : leq a y := (Std.Total.total y a).resolve_left hya
      ⟨a ::ᵥ y ::ᵥ List.Vector.nil,
        isSortedMany leq a y List.Vector.nil hay (isSortedOne leq y),
        Or.inl (hax ▸ mkHeadIs a (y ::ᵥ List.Vector.nil)),
        by
          rw [hxs_eq]
          exact elemsAreSame_swap y a List.Vector.nil⟩
  | _ + 1, xs, y, x, hxs, hhead =>
    let a := xs.head
    let tl := xs.tail
    have hxs_eq : xs = a ::ᵥ tl := (List.Vector.cons_head_tail xs).symm
    have hax : a = x := hhead
    if hya : leq y a then
      ⟨y ::ᵥ xs,
        by
          rw [hxs_eq]
          exact isSortedMany leq y a tl hya (hxs_eq ▸ hxs),
        Or.inr (mkHeadIs y xs),
        xsIsXs (y ::ᵥ xs)⟩
    else
      have hay : leq a y := (Std.Total.total y a).resolve_left hya
      let b := tl.head
      have htl_eq : tl = b ::ᵥ tl.tail := (List.Vector.cons_head_tail tl).symm
      have hcons : leq a b ∧ VectSorted leq tl := by
        have h1 : VectSorted leq (a ::ᵥ b ::ᵥ tl.tail) := by
          rwa [← htl_eq, ← hxs_eq]
        have h2 := (vectSorted_cons_cons_iff leq a b tl.tail).mp h1
        exact ⟨h2.1, htl_eq.symm ▸ h2.2⟩
      let recRes := vectInsertAux tl y hcons.2 (rfl : HeadIs tl b)
      ⟨a ::ᵥ recRes.val,
        by
          have hrec_eq : recRes.val = recRes.val.head ::ᵥ recRes.val.tail :=
            (List.Vector.cons_head_tail recRes.val).symm
          have ha_hd : leq a recRes.val.head := by
            rcases recRes.property.2.1 with hb | hy
            · exact hb.symm ▸ hcons.1
            · exact hy.symm ▸ hay
          rw [hrec_eq]
          exact isSortedMany leq a recRes.val.head recRes.val.tail ha_hd
            (hrec_eq ▸ recRes.property.1),
        Or.inl (hax ▸ mkHeadIs a recRes.val),
        by
          rw [hxs_eq]
          exact elemsAreSame_trans (elemsAreSame_swap y a tl)
            (elemsAreSame_cons a recRes.property.2.2)⟩

/-- Certified insertion `insert` (`main.tex:428–438`): inserts `y` into any sorted vector `xs` of
length `n`, returning a vector `xs'` of length `n + 1` paired with proofs of `VectSorted` and
`ElemsAreSame (y ::ᵥ xs) xs'`. -/
def vectInsert :
    ∀ {n : ℕ} (xs : List.Vector α n) (y : α), VectSorted leq xs →
      { xs' : List.Vector α (n + 1) // VectSorted leq xs' ∧ ElemsAreSame (y ::ᵥ xs) xs' }
  | 0, xs, y, _hxs =>
    ⟨y ::ᵥ List.Vector.nil,
      isSortedOne leq y,
      by rw [List.Vector.eq_nil xs]⟩
  | _ + 1, xs, y, hxs =>
    let res := vectInsertAux leq xs y hxs (rfl : HeadIs xs xs.head)
    ⟨res.val, res.property.1, res.property.2.2⟩

/-- Certified insertion sort `insertionSort` on `List.Vector α n` (`main.tex:491–494, 533–536`):
returns a sorted vector `xs'` of the same length `n` together with proofs of `VectSorted leq xs'`
and `ElemsAreSame xs xs'`. -/
def vectInsertionSort :
    ∀ {n : ℕ} (xs : List.Vector α n),
      { xs' : List.Vector α n // VectSorted leq xs' ∧ ElemsAreSame xs xs' }
  | 0, xs =>
    ⟨List.Vector.nil,
      isSortedZero leq,
      by rw [List.Vector.eq_nil xs]⟩
  | _ + 1, xs =>
    let sortedTl := vectInsertionSort xs.tail
    let inserted := vectInsert leq sortedTl.val xs.head sortedTl.property.1
    ⟨inserted.val,
      inserted.property.1,
      elemsAreSame_trans
        (by rw [List.Vector.cons_head_tail xs])
        (elemsAreSame_trans (elemsAreSame_cons xs.head sortedTl.property.2)
          inserted.property.2)⟩

/-- Base case of `vectInsertionSort` (`main.tex:491–494`): sorting the empty vector yields `nil`. -/
@[simp]
theorem vectInsertionSort_nil_val :
    (vectInsertionSort leq (List.Vector.nil : List.Vector α 0)).val = List.Vector.nil := by
  rfl

/-- The vector returned by `vectInsert` is sorted. -/
theorem vectInsert_sorted {n : ℕ} (xs : List.Vector α n) (y : α) (hxs : VectSorted leq xs) :
    VectSorted leq (vectInsert leq xs y hxs).val :=
  (vectInsert leq xs y hxs).property.1

/-- The vector returned by `vectInsert` has the same elements as `y ::ᵥ xs`. -/
theorem vectInsert_elemsAreSame {n : ℕ} (xs : List.Vector α n) (y : α) (hxs : VectSorted leq xs) :
    ElemsAreSame (y ::ᵥ xs) (vectInsert leq xs y hxs).val :=
  (vectInsert leq xs y hxs).property.2

/-- The vector returned by `vectInsertionSort` is sorted (`main.tex:536`). -/
theorem vectInsertionSort_sorted {n : ℕ} (xs : List.Vector α n) :
    VectSorted leq (vectInsertionSort leq xs).val :=
  (vectInsertionSort leq xs).property.1

/-- The vector returned by `vectInsertionSort` preserves element multiplicities
(`main.tex:536`). -/
theorem vectInsertionSort_elemsAreSame {n : ℕ} (xs : List.Vector α n) :
    ElemsAreSame xs (vectInsertionSort leq xs).val :=
  (vectInsertionSort leq xs).property.2

/-- Computational equivalence between `vectInsertAux` and `insert` (`List.orderedInsert`). -/
theorem vectInsertAux_val_toList :
    ∀ {n : ℕ} (xs : List.Vector α (n + 1)) (y : α) {x : α}
      (hxs : VectSorted leq xs) (hhead : HeadIs xs x),
      (vectInsertAux leq xs y hxs hhead).val.toList = insert leq y xs.toList
  | 0, xs, y, _x, hxs, hhead => by
    have hxs_eq : xs = xs.head ::ᵥ List.Vector.nil :=
      (List.Vector.cons_head_tail xs).symm.trans
        (congrArg (xs.head ::ᵥ ·) (List.Vector.eq_nil xs.tail))
    have hto : xs.toList = [xs.head] := by
      simpa only [List.Vector.toList_cons, List.Vector.toList_nil] using
        congrArg List.Vector.toList hxs_eq
    rw [vectInsertAux]
    split_ifs with hya
    · rw [List.Vector.toList_cons, hto, insert_cons, ite_eq_left hya]
    · rw [List.Vector.toList_cons, List.Vector.toList_cons, List.Vector.toList_nil,
        hto, insert_cons, ite_eq_right hya, insert_nil]
  | _ + 1, xs, y, _x, hxs, hhead => by
    have hto : xs.toList = xs.head :: xs.tail.toList := by
      simpa only [List.Vector.toList_cons] using
        congrArg List.Vector.toList (List.Vector.cons_head_tail xs).symm
    rw [vectInsertAux]
    split_ifs with hya
    · rw [List.Vector.toList_cons, hto, insert_cons, ite_eq_left hya]
    · rw [List.Vector.toList_cons, hto, insert_cons, ite_eq_right hya]
      congr 1
      exact vectInsertAux_val_toList xs.tail y _ (rfl : HeadIs xs.tail xs.tail.head)

/-- Computational equivalence between Idris2's `vectInsert` and Coq's `insert`. -/
theorem vectInsert_val_toList {n : ℕ} (xs : List.Vector α n) (y : α) (hxs : VectSorted leq xs) :
    (vectInsert leq xs y hxs).val.toList = insert leq y xs.toList := by
  cases n with
  | zero =>
    rw [vectInsert, List.Vector.eq_nil xs, List.Vector.toList_cons, List.Vector.toList_nil,
      insert_nil]
  | succ _ =>
    exact vectInsertAux_val_toList leq xs y hxs rfl

/-- Computational equivalence between Idris2's `vectInsertionSort` and Coq's `sort`: both produce
the exact same sorted list on every input vector. -/
theorem vectInsertionSort_val_toList :
    ∀ {n : ℕ} (xs : List.Vector α n),
      (vectInsertionSort leq xs).val.toList = sort leq xs.toList
  | 0, xs => by
    rw [List.Vector.eq_nil xs, vectInsertionSort_nil_val, List.Vector.toList_nil, sort_nil]
  | _ + 1, xs => by
    have hto : xs.toList = xs.head :: xs.tail.toList := by
      simpa only [List.Vector.toList_cons] using
        congrArg List.Vector.toList (List.Vector.cons_head_tail xs).symm
    rw [vectInsertionSort, hto, sort_cons]
    dsimp only
    rw [vectInsert_val_toList, vectInsertionSort_val_toList xs.tail]

/-- Lifting `vectInsertionSort` to arbitrary lists via `ofList` and `toList` (`main.tex:442`)
recovers `sort` identically. -/
theorem vectInsertionSort_ofList_toList (l : List α) :
    (vectInsertionSort leq (ofList l)).val.toList = sort leq l := by
  rw [vectInsertionSort_val_toList, toList_ofList]

/-- Certified `List` sorting via the `Vect` implementation (`main.tex:442`): `ofList` followed by
`vectInsertionSort` and `toList` satisfies the main theorem (`main.tex:370–372`). -/
theorem vectInsertionSort_ofList_correct (l : List α) :
    contents l = contents (vectInsertionSort leq (ofList l)).val.toList ∧
      Sorted leq (vectInsertionSort leq (ofList l)).val.toList :=
  ⟨vectInsertionSort_elemsAreSame leq (ofList l), vectInsertionSort_sorted leq (ofList l)⟩

end CertifiedVectSort

section VectorConcreteExamples

/-- Verification of the paper's Idris2 REPL example (`main.tex:539–540`):
`insertionSort [2, 1, 3] = [1, 2, 3]`. -/
theorem vectInsertionSort_example_213 :
    (vectInsertionSort (· ≤ ·) (ofList ([2, 1, 3] : List ℕ))).val.toList = [1, 2, 3] := by
  rw [vectInsertionSort_ofList_toList]
  exact sort_example_213

/-- Non-degenerate joint witness for `vectInsertionSort` on `ℤ` with negative values, duplicates,
and inversions. -/
theorem vectInsertionSort_nonvacuity_int :
    VectSorted (· ≤ ·) (vectInsertionSort (· ≤ ·) (ofList ([3, -1, 2, -1, 0] : List ℤ))).val ∧
      ElemsAreSame (ofList ([3, -1, 2, -1, 0] : List ℤ))
        (vectInsertionSort (· ≤ ·) (ofList ([3, -1, 2, -1, 0] : List ℤ))).val ∧
      (vectInsertionSort (· ≤ ·) (ofList ([3, -1, 2, -1, 0] : List ℤ))).val.toList =
        [-1, -1, 0, 2, 3] := by
  refine ⟨vectInsertionSort_sorted (· ≤ ·) _, vectInsertionSort_elemsAreSame (· ≤ ·) _, ?_⟩
  rw [vectInsertionSort_ofList_toList]
  exact insertion_sort_nonvacuity_int.2.2

end VectorConcreteExamples

end Papers.arxiv_2509_15015
