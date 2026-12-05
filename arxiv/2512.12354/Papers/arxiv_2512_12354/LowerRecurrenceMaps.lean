module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Arndt and Carlitz Compositions", arXiv:2512.12354, https://arxiv.org/abs/2512.12354v1, DOI:
   https://doi.org/10.1016/j.tcs.2026.116156. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12354.Compositions

/-!
# List Maps and Validity Lemmas for Parity Recurrences

Formalizes the underlying block-list transformations, sum/positivity/parity preservation
lemmas, and list-level inverse identities used in the parity bijections of Brian Hopkins and
Aram Tangboonduangjit, *"Arndt and Carlitz Compositions"*
(`ArndtCarlitz.tex`, `arXiv:2512.12354`, Sections 2–3):

- **Odd-length last-part maps**: `Papers.arxiv_2512_12354.oddDecLastList` and
  `Papers.arxiv_2512_12354.oddIncLastList` with positivity, sum, parity,
  `Papers.arxiv_2512_12354.PairwiseEvenRel` preservation, and mutual inverse lemmas.
- **Lower-bounded even/predecessor list maps (`CA_{\ge k}`)**:
  `Papers.arxiv_2512_12354.lowerEvenToSumList`,
  `Papers.arxiv_2512_12354.lowerPrevToSumList`,
  `Papers.arxiv_2512_12354.lowerFromInlList`,
  `Papers.arxiv_2512_12354.lowerFromCopy1List`,
  `Papers.arxiv_2512_12354.lowerFromCopy2List`, and
  `Papers.arxiv_2512_12354.mapLowerSumBlocks`, together with full validity, left-inverse,
  right-inverse, and `k = 1` specialization theorems.

## Main declarations

- `Papers.arxiv_2512_12354.oddDecLastList`, `Papers.arxiv_2512_12354.oddIncLastList`,
  `Papers.arxiv_2512_12354.oddIncLastList_oddDecLastList`,
  `Papers.arxiv_2512_12354.oddDecLastList_oddIncLastList`.
- `Papers.arxiv_2512_12354.lowerEvenToSumList`,
  `Papers.arxiv_2512_12354.lowerPrevToSumList`,
  `Papers.arxiv_2512_12354.lowerFromInlList`,
  `Papers.arxiv_2512_12354.lowerFromCopy1List`,
  `Papers.arxiv_2512_12354.lowerFromCopy2List`,
  `Papers.arxiv_2512_12354.mapLowerSumBlocks`.
- `Papers.arxiv_2512_12354.lowerEvenToSumList_valid`,
  `Papers.arxiv_2512_12354.lowerPrevToSumList_valid`,
  `Papers.arxiv_2512_12354.lowerFromInlList_valid`,
  `Papers.arxiv_2512_12354.lowerFromCopy1List_valid`,
  `Papers.arxiv_2512_12354.lowerFromCopy2List_valid`,
  `Papers.arxiv_2512_12354.lowerEvenToSumList_left_inv`,
  `Papers.arxiv_2512_12354.lowerPrevToSumList_left_inv`,
  `Papers.arxiv_2512_12354.lowerFromInlList_right_inv`,
  `Papers.arxiv_2512_12354.lowerFromCopy1List_right_inv`,
  `Papers.arxiv_2512_12354.lowerFromCopy2List_right_inv`,
  `Papers.arxiv_2512_12354.lowerFromInlList_one_eq_inl`.

## Source correspondence

Source file: `ArndtCarlitz.tex` (`arXiv:2512.12354`):

- Section 2 (`\label{k=1}`, `\eqref{k=1odd}`, `\eqref{k=1even}`) and Section 3 (`\label{gek}`,
  `\eqref{gekodd}`, `\eqref{gekeven}`): block-list maps and preservation/inversion lemmas.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_12354

open Combinatorics
open scoped Finset

/-! ### Shared list maps for odd- and even-length recurrences -/

/-- Decreases the final part of an odd-length list by `1`, dropping it if it equals `1`. -/
def oddDecLastList : List ℕ → List ℕ
  | [] => [] | [a] => if a ≤ 1 then [] else [a - 1]
  | a :: b :: t => a :: b :: oddDecLastList t

theorem oddDecLastList_def (l : List ℕ) :
    oddDecLastList l = match l with
      | [] => [] | [a] => if a ≤ 1 then [] else [a - 1]
      | a :: b :: t => a :: b :: oddDecLastList t := by
  cases l with | nil => rfl | cons _ t => cases t <;> rfl

@[simp] theorem oddDecLastList_nil : oddDecLastList [] = [] := by rfl
@[simp] theorem oddDecLastList_singleton (a : ℕ) :
    oddDecLastList [a] = if a ≤ 1 then [] else [a - 1] := by rfl
@[simp] theorem oddDecLastList_cons_cons (a b : ℕ) (t : List ℕ) :
    oddDecLastList (a :: b :: t) = a :: b :: oddDecLastList t := by rfl

/-- Increases the final part by `1` on an odd-length list or appends `1` on an even-length list. -/
def oddIncLastList : List ℕ → List ℕ
  | [] => [1] | [a] => [a + 1] | a :: b :: t => a :: b :: oddIncLastList t

theorem oddIncLastList_def (l : List ℕ) :
    oddIncLastList l = match l with
      | [] => [1] | [a] => [a + 1] | a :: b :: t => a :: b :: oddIncLastList t := by
  cases l with | nil => rfl | cons _ t => cases t <;> rfl

@[simp] theorem oddIncLastList_nil : oddIncLastList [] = [1] := by rfl
@[simp] theorem oddIncLastList_singleton (a : ℕ) : oddIncLastList [a] = [a + 1] := by rfl
@[simp] theorem oddIncLastList_cons_cons (a b : ℕ) (t : List ℕ) :
    oddIncLastList (a :: b :: t) = a :: b :: oddIncLastList t := by rfl

/-- Forward list map from `CA^e_{\ge k}(n + k + 2)` into
`CA_{\ge k}(n + k) ⊕ (CA_{\ge k}(n) ⊕ CA_{\ge k}(n))`. -/
def lowerEvenToSumList (k : ℕ) : List ℕ → List ℕ ⊕ (List ℕ ⊕ List ℕ)
  | [] => Sum.inl [] | [_] => Sum.inl []
  | x :: y :: t =>
    if t = [] then
      if x = 1 then Sum.inr (Sum.inr (if y ≤ k + 1 then [] else [y - k - 1]))
      else if y = 1 then Sum.inl [x - 1] else Sum.inl [x - 1, y - 1]
    else Sum.map (x :: y :: ·) (Sum.map (x :: y :: ·) (x :: y :: ·)) (lowerEvenToSumList k t)

theorem lowerEvenToSumList_def (k : ℕ) (l : List ℕ) :
    lowerEvenToSumList k l = match l with
      | [] => Sum.inl [] | [_] => Sum.inl []
      | x :: y :: t =>
        if t = [] then
          if x = 1 then Sum.inr (Sum.inr (if y ≤ k + 1 then [] else [y - k - 1]))
          else if y = 1 then Sum.inl [x - 1] else Sum.inl [x - 1, y - 1]
        else Sum.map (x :: y :: ·) (Sum.map (x :: y :: ·) (x :: y :: ·))
          (lowerEvenToSumList k t) := by
  cases l with | nil => rfl | cons _ t => cases t <;> rfl

@[simp] theorem lowerEvenToSumList_nil (k : ℕ) : lowerEvenToSumList k [] = Sum.inl [] := rfl
@[simp] theorem lowerEvenToSumList_singleton (k a : ℕ) :
    lowerEvenToSumList k [a] = Sum.inl [] := rfl
@[simp] theorem lowerEvenToSumList_pair (k x y : ℕ) :
    lowerEvenToSumList k [x, y] =
      if x = 1 then Sum.inr (Sum.inr (if y ≤ k + 1 then [] else [y - k - 1]))
      else if y = 1 then Sum.inl [x - 1] else Sum.inl [x - 1, y - 1] := rfl
@[simp] theorem lowerEvenToSumList_cons_cons_cons (k x y z : ℕ) (t : List ℕ) :
    lowerEvenToSumList k (x :: y :: z :: t) =
      Sum.map (x :: y :: ·) (Sum.map (x :: y :: ·) (x :: y :: ·))
        (lowerEvenToSumList k (z :: t)) := rfl

/-- Forward list map from `CA_{\ge k}(n + k - 1)` into
`CA_{\ge k}(n + k) ⊕ (CA_{\ge k}(n) ⊕ CA_{\ge k}(n))`. -/
def lowerPrevToSumList (k : ℕ) : List ℕ → List ℕ ⊕ (List ℕ ⊕ List ℕ)
  | [] => Sum.inl [1]
  | [a] => if k - 1 ≤ a then Sum.inr (Sum.inl (if a ≤ k - 1 then [] else [a - k + 1]))
    else Sum.inl [a + 1]
  | x :: y :: t =>
    Sum.map (x :: y :: ·) (Sum.map (x :: y :: ·) (x :: y :: ·)) (lowerPrevToSumList k t)

theorem lowerPrevToSumList_def (k : ℕ) (l : List ℕ) :
    lowerPrevToSumList k l = match l with
      | [] => Sum.inl [1]
      | [a] => if k - 1 ≤ a then Sum.inr (Sum.inl (if a ≤ k - 1 then [] else [a - k + 1]))
        else Sum.inl [a + 1]
      | x :: y :: t =>
        Sum.map (x :: y :: ·) (Sum.map (x :: y :: ·) (x :: y :: ·))
          (lowerPrevToSumList k t) := by
  cases l with | nil => rfl | cons _ t => cases t <;> rfl

@[simp] theorem lowerPrevToSumList_nil (k : ℕ) : lowerPrevToSumList k [] = Sum.inl [1] := rfl
@[simp] theorem lowerPrevToSumList_singleton (k a : ℕ) :
    lowerPrevToSumList k [a] =
      if k - 1 ≤ a then Sum.inr (Sum.inl (if a ≤ k - 1 then [] else [a - k + 1]))
      else Sum.inl [a + 1] := rfl
@[simp] theorem lowerPrevToSumList_cons_cons (k x y : ℕ) (t : List ℕ) :
    lowerPrevToSumList k (x :: y :: t) =
      Sum.map (x :: y :: ·) (Sum.map (x :: y :: ·) (x :: y :: ·))
        (lowerPrevToSumList k t) := rfl

/-- Inverse list map from `CA_{\ge k}(n + k)` into
`CA^e_{\ge k}(n + k + 2) ⊕ CA_{\ge k}(n + k - 1)`. -/
def lowerFromInlList (k : ℕ) : List ℕ → List ℕ ⊕ List ℕ
  | [] => Sum.inl []
  | [a] => if k ≤ a then Sum.inl [a + 1, 1] else if a ≤ 1 then Sum.inr [] else Sum.inr [a - 1]
  | x :: y :: t =>
    if t = [] then Sum.inl [x + 1, y + 1]
    else Sum.map (x :: y :: ·) (x :: y :: ·) (lowerFromInlList k t)

theorem lowerFromInlList_def (k : ℕ) (l : List ℕ) :
    lowerFromInlList k l = match l with
      | [] => Sum.inl []
      | [a] => if k ≤ a then Sum.inl [a + 1, 1] else if a ≤ 1 then Sum.inr [] else Sum.inr [a - 1]
      | x :: y :: t =>
        if t = [] then Sum.inl [x + 1, y + 1]
        else Sum.map (x :: y :: ·) (x :: y :: ·) (lowerFromInlList k t) := by
  cases l with | nil => rfl | cons _ t => cases t <;> rfl

@[simp] theorem lowerFromInlList_nil (k : ℕ) : lowerFromInlList k [] = Sum.inl [] := rfl
@[simp] theorem lowerFromInlList_singleton (k a : ℕ) :
    lowerFromInlList k [a] =
      if k ≤ a then Sum.inl [a + 1, 1] else if a ≤ 1 then Sum.inr [] else Sum.inr [a - 1] := rfl
@[simp] theorem lowerFromInlList_pair (k x y : ℕ) :
    lowerFromInlList k [x, y] = Sum.inl [x + 1, y + 1] := rfl
@[simp] theorem lowerFromInlList_cons_cons_cons (k x y z : ℕ) (t : List ℕ) :
    lowerFromInlList k (x :: y :: z :: t) =
      Sum.map (x :: y :: ·) (x :: y :: ·) (lowerFromInlList k (z :: t)) := rfl

/-- Inverse list map from the first copy of `CA_{\ge k}(n)` into `CA_{\ge k}(n + k - 1)`. -/
def lowerFromCopy1List (k : ℕ) : List ℕ → List ℕ
  | [] => [k - 1] | [a] => [a + k - 1] | x :: y :: t => x :: y :: lowerFromCopy1List k t

theorem lowerFromCopy1List_def (k : ℕ) (l : List ℕ) :
    lowerFromCopy1List k l = match l with
      | [] => [k - 1] | [a] => [a + k - 1]
      | x :: y :: t => x :: y :: lowerFromCopy1List k t := by
  cases l with | nil => rfl | cons _ t => cases t <;> rfl

@[simp] theorem lowerFromCopy1List_nil (k : ℕ) : lowerFromCopy1List k [] = [k - 1] := rfl
@[simp] theorem lowerFromCopy1List_singleton (k a : ℕ) :
    lowerFromCopy1List k [a] = [a + k - 1] := rfl
@[simp] theorem lowerFromCopy1List_cons_cons (k x y : ℕ) (t : List ℕ) :
    lowerFromCopy1List k (x :: y :: t) = x :: y :: lowerFromCopy1List k t := rfl

/-- Inverse list map from the second copy of `CA_{\ge k}(n)` into `CA^e_{\ge k}(n + k + 2)`. -/
def lowerFromCopy2List (k : ℕ) : List ℕ → List ℕ
  | [] => [1, k + 1] | [a] => [1, a + k + 1] | x :: y :: t => x :: y :: lowerFromCopy2List k t

theorem lowerFromCopy2List_def (k : ℕ) (l : List ℕ) :
    lowerFromCopy2List k l = match l with
      | [] => [1, k + 1] | [a] => [1, a + k + 1]
      | x :: y :: t => x :: y :: lowerFromCopy2List k t := by
  cases l with | nil => rfl | cons _ t => cases t <;> rfl

@[simp] theorem lowerFromCopy2List_nil (k : ℕ) : lowerFromCopy2List k [] = [1, k + 1] := rfl
@[simp] theorem lowerFromCopy2List_singleton (k a : ℕ) :
    lowerFromCopy2List k [a] = [1, a + k + 1] := rfl
@[simp] theorem lowerFromCopy2List_cons_cons (k x y : ℕ) (t : List ℕ) :
    lowerFromCopy2List k (x :: y :: t) = x :: y :: lowerFromCopy2List k t := rfl

/-- Maps a triple sum of `LowerCarlitzArndt` compositions to their underlying block lists. -/
def mapLowerSumBlocks {k n : ℕ} :
    LowerCarlitzArndt k (n + k) ⊕ (LowerCarlitzArndt k n ⊕ LowerCarlitzArndt k n) →
      List ℕ ⊕ (List ℕ ⊕ List ℕ)
  | Sum.inl c => Sum.inl c.1.blocks
  | Sum.inr (Sum.inl c) => Sum.inr (Sum.inl c.1.blocks)
  | Sum.inr (Sum.inr c) => Sum.inr (Sum.inr c.1.blocks)

theorem mapLowerSumBlocks_def {k n : ℕ}
    (x : LowerCarlitzArndt k (n + k) ⊕ (LowerCarlitzArndt k n ⊕ LowerCarlitzArndt k n)) :
    mapLowerSumBlocks x = match x with
      | Sum.inl c => Sum.inl c.1.blocks
      | Sum.inr (Sum.inl c) => Sum.inr (Sum.inl c.1.blocks)
      | Sum.inr (Sum.inr c) => Sum.inr (Sum.inr c.1.blocks) := by
  cases x with | inl _ => rfl | inr s => cases s <;> rfl

@[simp] theorem mapLowerSumBlocks_inl {k n : ℕ} (c : LowerCarlitzArndt k (n + k)) :
    mapLowerSumBlocks (k := k) (n := n) (Sum.inl c) = Sum.inl c.1.blocks := rfl

@[simp] theorem mapLowerSumBlocks_inr_inl {k n : ℕ} (c : LowerCarlitzArndt k n) :
    mapLowerSumBlocks (k := k) (n := n) (Sum.inr (Sum.inl c)) =
      Sum.inr (Sum.inl c.1.blocks) := rfl

@[simp] theorem mapLowerSumBlocks_inr_inr {k n : ℕ} (c : LowerCarlitzArndt k n) :
    mapLowerSumBlocks (k := k) (n := n) (Sum.inr (Sum.inr c)) =
      Sum.inr (Sum.inr c.1.blocks) := rfl

/-! ### List preservation and inverse lemmas -/

/-- `oddDecLastList` preserves `1 ≤ x` on all parts. -/
theorem oddDecLastList_pos :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → ∀ x ∈ oddDecLastList l, 1 ≤ x
  | [], _, _, hx => by simp at hx
  | [_], _, _, hx => by
    simp only [oddDecLastList_singleton] at hx; split_ifs at hx
    · simp at hx
    · simp only [List.mem_singleton] at hx; omega
  | _ :: _ :: _, hpos, _, hx => by
    simp only [oddDecLastList_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact hpos _ (by simp)
    · exact hpos _ (by simp)
    · exact oddDecLastList_pos (fun y hy ↦ hpos y (by simp [hy])) _ hx

/-- `oddDecLastList` reduces the sum of a positive odd-length list by `1`. -/
theorem oddDecLastList_sum :
    ∀ {l : List ℕ}, l.length % 2 = 1 → (∀ x ∈ l, 1 ≤ x) → (oddDecLastList l).sum + 1 = l.sum
  | [], hlen, _ => by simp at hlen
  | [a], _, hpos => by
    have := hpos a (by simp); simp only [oddDecLastList_singleton]; split_ifs <;> simp <;> omega
  | _ :: _ :: t, hlen, hpos => by
    simp only [List.length_cons] at hlen
    have ih := oddDecLastList_sum (l := t) (by omega) (fun y hy ↦ hpos y (by simp [hy]))
    simp only [oddDecLastList_cons_cons, List.sum_cons]; omega

/-- `oddDecLastList` preserves `PairwiseEvenRel R`. -/
theorem pairwiseEvenRel_oddDecLastList {R : ℕ → ℕ → Prop} :
    ∀ {l : List ℕ}, PairwiseEvenRel R l → PairwiseEvenRel R (oddDecLastList l)
  | [], _ => by simp
  | [_], _ => by simp only [oddDecLastList_singleton]; split_ifs <;> simp
  | a :: b :: _, hrel => by
    rw [pairwiseEvenRel_cons_cons] at hrel
    exact (pairwiseEvenRel_cons_cons R a b _).mpr ⟨hrel.1, pairwiseEvenRel_oddDecLastList hrel.2⟩

/-- `oddIncLastList` preserves `1 ≤ x` on all parts. -/
theorem oddIncLastList_pos :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → ∀ x ∈ oddIncLastList l, 1 ≤ x
  | [], _, _, hx => by simp_all
  | [a], hpos, _, hx => by have := hpos a (by simp); simp_all
  | _ :: _ :: _, hpos, _, hx => by
    simp only [oddIncLastList_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact hpos _ (by simp)
    · exact hpos _ (by simp)
    · exact oddIncLastList_pos (fun y hy ↦ hpos y (by simp [hy])) _ hx

/-- `oddIncLastList` increases the list sum by `1`. -/
theorem oddIncLastList_sum : ∀ (l : List ℕ), (oddIncLastList l).sum = l.sum + 1
  | [] => rfl | [_] => rfl | _ :: _ :: t => by simp [oddIncLastList_sum t]; omega

/-- `oddIncLastList` always produces an odd-length list. -/
theorem oddIncLastList_length_mod_two : ∀ (l : List ℕ), (oddIncLastList l).length % 2 = 1
  | [] => rfl | [_] => rfl
  | _ :: _ :: t => by simp; have := oddIncLastList_length_mod_two t; omega

/-- `oddIncLastList` preserves `PairwiseEvenRel R`. -/
theorem pairwiseEvenRel_oddIncLastList {R : ℕ → ℕ → Prop} :
    ∀ {l : List ℕ}, PairwiseEvenRel R l → PairwiseEvenRel R (oddIncLastList l)
  | [], _ => by simp | [_], _ => by simp
  | a :: b :: _, hrel => by
    rw [pairwiseEvenRel_cons_cons] at hrel
    exact (pairwiseEvenRel_cons_cons R a b _).mpr ⟨hrel.1, pairwiseEvenRel_oddIncLastList hrel.2⟩

/-- Left inverse of `oddDecLastList` on positive odd-length lists. -/
theorem oddIncLastList_oddDecLastList :
    ∀ {l : List ℕ}, l.length % 2 = 1 → (∀ x ∈ l, 1 ≤ x) →
      oddIncLastList (oddDecLastList l) = l
  | [], hlen, _ => by simp at hlen
  | [a], _, hpos => by
    have := hpos a (by simp); simp only [oddDecLastList_singleton]; split_ifs <;> simp <;> omega
  | _ :: _ :: t, hlen, hpos => by
    simp only [List.length_cons] at hlen
    simp only [oddDecLastList_cons_cons, oddIncLastList_cons_cons]
    rw [oddIncLastList_oddDecLastList (l := t) (by omega) (fun y hy ↦ hpos y (by simp [hy]))]

/-- Right inverse of `oddDecLastList` on positive lists. -/
theorem oddDecLastList_oddIncLastList :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → oddDecLastList (oddIncLastList l) = l
  | [], _ => rfl
  | [a], hpos => by have := hpos a (by simp); simp [oddIncLastList_singleton]; omega
  | _ :: _ :: t, hpos => by
    simp only [oddIncLastList_cons_cons, oddDecLastList_cons_cons]
    rw [oddDecLastList_oddIncLastList (l := t) (fun y hy ↦ hpos y (by simp [hy]))]

/-- A composition of a positive sum `n` has a nonempty block list. -/
theorem ne_nil_of_sum_pos {n : ℕ} (hn : 0 < n) (c : Composition n) : c.blocks ≠ [] := by
  intro h0; have hs := c.blocks_sum; rw [h0, List.sum_nil] at hs; omega

private theorem cons_cons_valid {R : ℕ → ℕ → Prop} {x y : ℕ} {r : List ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : R x y) (hpos : ∀ z ∈ r, 1 ≤ z)
    (hrel : PairwiseEvenRel R r) :
    (∀ z ∈ x :: y :: r, 1 ≤ z) ∧ PairwiseEvenRel R (x :: y :: r) := by
  simp only [List.mem_cons, forall_eq_or_imp, pairwiseEvenRel_cons_cons]
  exact ⟨⟨hx, hy, hpos⟩, hxy, hrel⟩

private theorem lowerEvenToSumList_cons_cons_of_ne_nil {k x y : ℕ} {t : List ℕ} (ht : t ≠ []) :
    lowerEvenToSumList k (x :: y :: t) =
      Sum.map (x :: y :: ·) (Sum.map (x :: y :: ·) (x :: y :: ·)) (lowerEvenToSumList k t) := by
  simp [lowerEvenToSumList, ht]

private theorem lowerFromInlList_cons_cons_of_ne_nil {k x y : ℕ} {t : List ℕ} (ht : t ≠ []) :
    lowerFromInlList k (x :: y :: t) =
      Sum.map (x :: y :: ·) (x :: y :: ·) (lowerFromInlList k t) := by
  simp [lowerFromInlList, ht]

/-- `lowerEvenToSumList` preserves positivity, shifts sum appropriately, and preserves
`PairwiseEvenRel (diffGe k)`. -/
theorem lowerEvenToSumList_valid {k : ℕ} (hk : 1 ≤ k) :
    ∀ {l : List ℕ}, l ≠ [] → l.length % 2 = 0 →
      (∀ x ∈ l, 1 ≤ x) → PairwiseEvenRel (diffGe k) l →
      match lowerEvenToSumList k l with
      | Sum.inl r => (∀ x ∈ r, 1 ≤ x) ∧ r.sum + 2 = l.sum ∧ PairwiseEvenRel (diffGe k) r
      | Sum.inr (Sum.inl _) => False
      | Sum.inr (Sum.inr r) =>
        (∀ x ∈ r, 1 ≤ x) ∧ r.sum + k + 2 = l.sum ∧ PairwiseEvenRel (diffGe k) r
  | [], hne, _, _, _ => absurd rfl hne
  | [_], _, hlen, _, _ => by simp only [List.length_cons, List.length_nil] at hlen; omega
  | x :: y :: t, _, hlen, hpos, hrel => by
    rw [pairwiseEvenRel_cons_cons] at hrel
    have hx := hpos x (by simp); have hy := hpos y (by simp)
    by_cases ht : t = []
    · subst ht; simp only [lowerEvenToSumList_pair]; rw [diffGe_def] at hrel
      split_ifs
      · exact ⟨by simp, by simp; omega, by simp⟩
      · exact ⟨by simp; omega, by simp; omega, by simp⟩
      · exact ⟨by simp; omega, by simp; omega, by simp⟩
      · exact ⟨by simp; omega, by simp; omega,
          by simp [pairwiseEvenRel_cons_cons, diffGe_def]; omega⟩
    · simp only [List.length_cons] at hlen
      have ih := lowerEvenToSumList_valid hk ht (by omega)
        (fun z hz ↦ hpos z (by simp [hz])) hrel.2
      rw [lowerEvenToSumList_cons_cons_of_ne_nil ht]
      cases hres : lowerEvenToSumList k t with
      | inl r =>
        rw [hres] at ih; simp only [Sum.map_inl]
        have hcc := cons_cons_valid hx hy hrel.1 ih.1 ih.2.2
        exact ⟨hcc.1, by simp; omega, hcc.2⟩
      | inr s =>
        rcases s with r | r
        · rw [hres] at ih; exact False.elim ih
        · rw [hres] at ih; simp only [Sum.map_inr]
          have hcc := cons_cons_valid hx hy hrel.1 ih.1 ih.2.2
          exact ⟨hcc.1, by simp; omega, hcc.2⟩

/-- `lowerPrevToSumList` preserves positivity, shifts sum appropriately, and preserves
`PairwiseEvenRel (diffGe k)` for `2 ≤ k`. -/
theorem lowerPrevToSumList_valid {k : ℕ} (hk : 2 ≤ k) :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → PairwiseEvenRel (diffGe k) l →
      match lowerPrevToSumList k l with
      | Sum.inl r => (∀ x ∈ r, 1 ≤ x) ∧ r.sum = l.sum + 1 ∧ PairwiseEvenRel (diffGe k) r
      | Sum.inr (Sum.inl r) =>
        (∀ x ∈ r, 1 ≤ x) ∧ r.sum + (k - 1) = l.sum ∧ PairwiseEvenRel (diffGe k) r
      | Sum.inr (Sum.inr _) => False
  | [], _, _ => by simp
  | [a], hpos, _ => by
    have := hpos a (by simp)
    by_cases h1 : k - 1 ≤ a
    · by_cases h2 : a ≤ k - 1
      · simp [h1, h2]; omega
      · simp [h1, h2]; omega
    · simp [h1]
  | x :: y :: t, hpos, hrel => by
    rw [pairwiseEvenRel_cons_cons] at hrel
    have hx := hpos x (by simp); have hy := hpos y (by simp)
    have ih := lowerPrevToSumList_valid hk (fun z hz ↦ hpos z (by simp [hz])) hrel.2
    simp only [lowerPrevToSumList_cons_cons]
    cases hres : lowerPrevToSumList k t with
    | inl r =>
      rw [hres] at ih; simp only [Sum.map_inl]
      have hcc := cons_cons_valid hx hy hrel.1 ih.1 ih.2.2
      exact ⟨hcc.1, by simp; omega, hcc.2⟩
    | inr s =>
      rcases s with r | r
      · rw [hres] at ih; simp only [Sum.map_inr, Sum.map_inl]
        have hcc := cons_cons_valid hx hy hrel.1 ih.1 ih.2.2
        exact ⟨hcc.1, by simp; omega, hcc.2⟩
      · rw [hres] at ih; exact False.elim ih

/-- `lowerFromInlList` preserves positivity, shifts sum appropriately, yields even length in
`Sum.inl`, and preserves `PairwiseEvenRel (diffGe k)`. -/
theorem lowerFromInlList_valid {k : ℕ} (hk : 1 ≤ k) :
    ∀ {l : List ℕ}, l ≠ [] → (∀ x ∈ l, 1 ≤ x) → PairwiseEvenRel (diffGe k) l →
      match lowerFromInlList k l with
      | Sum.inl r => (∀ x ∈ r, 1 ≤ x) ∧ r.sum = l.sum + 2 ∧ r.length % 2 = 0 ∧
          PairwiseEvenRel (diffGe k) r
      | Sum.inr r => (∀ x ∈ r, 1 ≤ x) ∧ r.sum + 1 = l.sum ∧ PairwiseEvenRel (diffGe k) r
  | [], hne, _, _ => absurd rfl hne
  | [a], _, hpos, _ => by
    have := hpos a (by simp)
    by_cases hk1 : k ≤ a
    · simp only [lowerFromInlList_singleton, hk1, ↓reduceIte]
      exact ⟨by simp, by simp, by simp,
        by simp [pairwiseEvenRel_cons_cons, diffGe_def]; omega⟩
    · by_cases ha1 : a ≤ 1
      · simp only [lowerFromInlList_singleton, hk1, ha1, ↓reduceIte]
        exact ⟨by simp, by simp; omega, by simp⟩
      · simp only [lowerFromInlList_singleton, hk1, ha1, ↓reduceIte]
        exact ⟨by simp; omega, by simp; omega, by simp⟩
  | x :: y :: t, _, hpos, hrel => by
    rw [pairwiseEvenRel_cons_cons] at hrel
    have hx := hpos x (by simp); have hy := hpos y (by simp)
    by_cases ht : t = []
    · subst ht; rw [diffGe_def] at hrel; simp only [lowerFromInlList_pair]
      exact ⟨by simp, by simp; omega, by simp,
        by simp [pairwiseEvenRel_cons_cons, diffGe_def]; omega⟩
    · have ih := lowerFromInlList_valid hk ht (fun z hz ↦ hpos z (by simp [hz])) hrel.2
      rw [lowerFromInlList_cons_cons_of_ne_nil ht]
      cases hres : lowerFromInlList k t with
      | inl r =>
        rw [hres] at ih; simp only [Sum.map_inl]
        have hcc := cons_cons_valid hx hy hrel.1 ih.1 ih.2.2.2
        exact ⟨hcc.1, by simp; omega, by simp; omega, hcc.2⟩
      | inr r =>
        rw [hres] at ih; simp only [Sum.map_inr]
        have hcc := cons_cons_valid hx hy hrel.1 ih.1 ih.2.2
        exact ⟨hcc.1, by simp; omega, hcc.2⟩

/-- `lowerFromCopy1List` preserves positivity, shifts sum by `k - 1`, and preserves
`PairwiseEvenRel (diffGe k)` for `2 ≤ k`. -/
theorem lowerFromCopy1List_valid {k : ℕ} (hk : 2 ≤ k) :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → PairwiseEvenRel (diffGe k) l →
      (∀ x ∈ lowerFromCopy1List k l, 1 ≤ x) ∧ (lowerFromCopy1List k l).sum = l.sum + (k - 1) ∧
        PairwiseEvenRel (diffGe k) (lowerFromCopy1List k l)
  | [], _, _ => ⟨by simp; omega, by simp, by simp⟩
  | [a], hpos, _ => by
    have := hpos a (by simp)
    exact ⟨by simp; omega, by simp; omega, by simp⟩
  | x :: y :: t, hpos, hrel => by
    rw [pairwiseEvenRel_cons_cons] at hrel
    have ih := lowerFromCopy1List_valid hk (l := t) (fun z hz ↦ hpos z (by simp [hz])) hrel.2
    have hcc := cons_cons_valid (hpos x (by simp)) (hpos y (by simp)) hrel.1 ih.1 ih.2.2
    exact ⟨hcc.1, by simp; omega, hcc.2⟩

/-- `lowerFromCopy2List` preserves positivity, shifts sum by `k + 2`, yields even length, and
preserves `PairwiseEvenRel (diffGe k)`. -/
theorem lowerFromCopy2List_valid {k : ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → PairwiseEvenRel (diffGe k) l →
      (∀ x ∈ lowerFromCopy2List k l, 1 ≤ x) ∧ (lowerFromCopy2List k l).sum = l.sum + k + 2 ∧
        (lowerFromCopy2List k l).length % 2 = 0 ∧
        PairwiseEvenRel (diffGe k) (lowerFromCopy2List k l)
  | [], _, _ =>
    ⟨by simp, by simp; omega, by simp, by simp [pairwiseEvenRel_cons_cons, diffGe_def]; omega⟩
  | [a], hpos, _ => by
    have := hpos a (by simp)
    exact ⟨by simp, by simp; omega, by simp,
      by simp [pairwiseEvenRel_cons_cons, diffGe_def]; omega⟩
  | x :: y :: t, hpos, hrel => by
    rw [pairwiseEvenRel_cons_cons] at hrel
    have ih := lowerFromCopy2List_valid (l := t) (fun z hz ↦ hpos z (by simp [hz])) hrel.2
    have hcc := cons_cons_valid (hpos x (by simp)) (hpos y (by simp)) hrel.1 ih.1 ih.2.2.2
    exact ⟨hcc.1, by simp; omega, by simp; omega, hcc.2⟩

private theorem lowerEvenToSumList_inl_ne_nil {k : ℕ} {t r : List ℕ}
    (ht : t ≠ []) (hlen : t.length % 2 = 0)
    (hres : lowerEvenToSumList k t = Sum.inl r) : r ≠ [] := by
  rcases t with _ | ⟨a, _ | ⟨b, s⟩⟩
  · exact absurd rfl ht
  · simp only [List.length_cons, List.length_nil] at hlen; omega
  · by_cases hs : s = []
    · subst hs; simp only [lowerEvenToSumList_pair] at hres
      split_ifs at hres <;> cases hres <;> simp
    · rw [lowerEvenToSumList_cons_cons_of_ne_nil hs] at hres
      cases hsub : lowerEvenToSumList k s with
      | inl _ => rw [hsub, Sum.map_inl] at hres; cases hres; simp
      | inr v => rcases v with _ | _ <;> rw [hsub, Sum.map_inr] at hres <;> cases hres

/-- Left-inverse property of `lowerEvenToSumList` against `lowerFromInlList` and
`lowerFromCopy2List`. -/
theorem lowerEvenToSumList_left_inv {k : ℕ} (hk : 1 ≤ k) :
    ∀ {l : List ℕ}, l ≠ [] → l.length % 2 = 0 →
      (∀ x ∈ l, 1 ≤ x) → PairwiseEvenRel (diffGe k) l →
      match lowerEvenToSumList k l with
      | Sum.inl r => lowerFromInlList k r = Sum.inl l
      | Sum.inr (Sum.inl _) => False
      | Sum.inr (Sum.inr r) => lowerFromCopy2List k r = l
  | [], hne, _, _, _ => absurd rfl hne
  | [_], _, hlen, _, _ => by simp only [List.length_cons, List.length_nil] at hlen; omega
  | x :: y :: t, _, hlen, hpos, hrel => by
    rw [pairwiseEvenRel_cons_cons] at hrel
    have hx := hpos x (by simp); have hy := hpos y (by simp)
    by_cases ht : t = []
    · subst ht; simp only [lowerEvenToSumList_pair]; rw [diffGe_def] at hrel
      split_ifs with hx1 _ _
      · simp only [lowerFromCopy2List_nil, List.cons.injEq, and_true]
        exact ⟨hx1.symm, by omega⟩
      · simp only [lowerFromCopy2List_singleton, List.cons.injEq, and_true]
        exact ⟨hx1.symm, by omega⟩
      · simp [show k ≤ x - 1 by omega]; omega
      · simp; omega
    · simp only [List.length_cons] at hlen
      have ih := lowerEvenToSumList_left_inv hk ht (by omega)
        (fun z hz ↦ hpos z (by simp [hz])) hrel.2
      rw [lowerEvenToSumList_cons_cons_of_ne_nil ht]
      cases hres : lowerEvenToSumList k t with
      | inl r =>
        rw [hres] at ih; simp only [Sum.map_inl]
        have hr_ne := lowerEvenToSumList_inl_ne_nil ht (by omega) hres
        rcases r with _ | ⟨a, s⟩
        · exact absurd rfl hr_ne
        · rw [lowerFromInlList_cons_cons_of_ne_nil (List.cons_ne_nil a s), ih]; simp
      | inr s =>
        rcases s with _ | _
        · rw [hres] at ih; exact False.elim ih
        · rw [hres] at ih; simpa using ih

/-- Left-inverse property of `lowerPrevToSumList` against `lowerFromInlList` and
`lowerFromCopy1List`. -/
theorem lowerPrevToSumList_left_inv {k : ℕ} (hk : 2 ≤ k) :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → PairwiseEvenRel (diffGe k) l →
      match lowerPrevToSumList k l with
      | Sum.inl r => lowerFromInlList k r = Sum.inr l
      | Sum.inr (Sum.inl r) => lowerFromCopy1List k r = l
      | Sum.inr (Sum.inr _) => False
  | [], _, _ => by simp; omega
  | [a], hpos, _ => by
    have := hpos a (by simp)
    by_cases hka : k - 1 ≤ a
    · by_cases ha : a ≤ k - 1
      · simp [hka, ha]; omega
      · simp [hka, ha]; omega
    · have h1 : ¬(k ≤ a + 1) := by omega
      have h2 : ¬(a + 1 ≤ 1) := by omega
      simp [hka, h1, h2]
  | x :: y :: t, hpos, hrel => by
    rw [pairwiseEvenRel_cons_cons] at hrel
    have ih := lowerPrevToSumList_left_inv hk (fun z hz ↦ hpos z (by simp [hz])) hrel.2
    simp only [lowerPrevToSumList_cons_cons]
    cases hres : lowerPrevToSumList k t with
    | inl r =>
      rw [hres] at ih; simp only [Sum.map_inl]
      have hv := lowerPrevToSumList_valid hk (fun z hz ↦ hpos z (by simp [hz])) hrel.2
      rw [hres] at hv
      have hr_ne : r ≠ [] := by intro hr0; subst hr0; simp at hv
      rcases r with _ | ⟨a, s⟩
      · exact absurd rfl hr_ne
      · rw [lowerFromInlList_cons_cons_of_ne_nil (List.cons_ne_nil a s), ih]; simp
    | inr s =>
      rcases s with _ | _
      · rw [hres] at ih; simpa using ih
      · rw [hres] at ih; exact False.elim ih

/-- Right-inverse property of `lowerFromInlList` against `lowerEvenToSumList` and
`lowerPrevToSumList`. -/
theorem lowerFromInlList_right_inv {k : ℕ} (hk : 1 ≤ k) :
    ∀ {l : List ℕ}, l ≠ [] → (∀ x ∈ l, 1 ≤ x) → PairwiseEvenRel (diffGe k) l →
      match lowerFromInlList k l with
      | Sum.inl r => lowerEvenToSumList k r = Sum.inl l
      | Sum.inr r => lowerPrevToSumList k r = Sum.inl l
  | [], hne, _, _ => absurd rfl hne
  | [a], _, hpos, _ => by
    have := hpos a (by simp); simp only [lowerFromInlList_singleton]
    split_ifs
    · dsimp only; simp [show a ≠ 0 by omega]
    · have : a = 1 := by omega
      subst this; simp
    · dsimp only; simp [show ¬(k - 1 ≤ a - 1) by omega]; omega
  | x :: y :: t, _, hpos, hrel => by
    rw [pairwiseEvenRel_cons_cons] at hrel
    have hx := hpos x (by simp); have hy := hpos y (by simp)
    by_cases ht : t = []
    · subst ht; simp [show x ≠ 0 by omega, show y ≠ 0 by omega]
    · have ih := lowerFromInlList_right_inv hk ht (fun z hz ↦ hpos z (by simp [hz])) hrel.2
      rw [lowerFromInlList_cons_cons_of_ne_nil ht]
      cases hres : lowerFromInlList k t with
      | inl r =>
        rw [hres] at ih; simp only [Sum.map_inl]
        have hv := lowerFromInlList_valid hk ht (fun z hz ↦ hpos z (by simp [hz])) hrel.2
        rw [hres] at hv
        have hr_ne : r ≠ [] := by intro hr0; subst hr0; have := hv.2.1; simp at this
        rcases r with _ | ⟨a, _ | ⟨b, s⟩⟩
        · exact absurd rfl hr_ne
        · have hlen := hv.2.2.1; simp at hlen
        · rw [lowerEvenToSumList_cons_cons_of_ne_nil (List.cons_ne_nil _ _), ih]; simp
      | inr _ => rw [hres] at ih; simp [ih]

/-- Right-inverse property of `lowerFromCopy1List` against `lowerPrevToSumList`. -/
theorem lowerFromCopy1List_right_inv {k : ℕ} (hk : 2 ≤ k) :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) →
      lowerPrevToSumList k (lowerFromCopy1List k l) = Sum.inr (Sum.inl l)
  | [], _ => by simp
  | [a], hpos => by
    have := hpos a (by simp)
    simp only [lowerFromCopy1List_singleton, lowerPrevToSumList_singleton]
    have h1 : k - 1 ≤ a + k - 1 := by omega
    have h2 : ¬(a + k - 1 ≤ k - 1) := by omega
    have h3 : a + k - 1 - k + 1 = a := by omega
    simp [h1, h2, h3]
  | _ :: _ :: t, hpos => by
    have ih := lowerFromCopy1List_right_inv hk (l := t) (fun z hz ↦ hpos z (by simp [hz]))
    simp [ih]

/-- Right-inverse property of `lowerFromCopy2List` against `lowerEvenToSumList`. -/
theorem lowerFromCopy2List_right_inv {k : ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) →
      lowerEvenToSumList k (lowerFromCopy2List k l) = Sum.inr (Sum.inr l)
  | [], _ => by simp
  | [a], hpos => by
    have := hpos a (by simp)
    have h1 : ¬(a + k + 1 ≤ k + 1) := by omega
    have h2 : a + k + 1 - k - 1 = a := by omega
    simp [h1, h2]
  | _ :: _ :: t, hpos => by
    have ih := lowerFromCopy2List_right_inv (k := k) (l := t) (fun z hz ↦ hpos z (by simp [hz]))
    have hne : lowerFromCopy2List k t ≠ [] := by
      rcases t with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp
    simp only [lowerFromCopy2List_cons_cons, lowerEvenToSumList_cons_cons_of_ne_nil hne, ih,
      Sum.map_inr]

/-- At `k = 1`, `lowerFromInlList 1 l` always lies in `Sum.inl`. -/
theorem lowerFromInlList_one_eq_inl :
    ∀ {l : List ℕ}, l ≠ [] → (∀ x ∈ l, 1 ≤ x) → ∃ r, lowerFromInlList 1 l = Sum.inl r
  | [], hne, _ => absurd rfl hne
  | [a], _, hpos => ⟨[a + 1, 1], by simp [hpos a (by simp)]⟩
  | x :: y :: t, _, hpos => by
    by_cases ht : t = []
    · subst ht; exact ⟨[x + 1, y + 1], by simp⟩
    · obtain ⟨r, hr⟩ := lowerFromInlList_one_eq_inl ht (fun z hz ↦ hpos z (by simp [hz]))
      exact ⟨x :: y :: r, by rw [lowerFromInlList_cons_cons_of_ne_nil ht, hr]; rfl⟩

end Papers.arxiv_2512_12354
