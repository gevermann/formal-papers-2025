module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Auvray, Julien David, Richard
   Groult, Thierry Lecroq, "Cartesian Forest Matching", arXiv:2506.02704,
   https://arxiv.org/abs/2506.02704. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Tree.Basic

import Mathlib.Data.List.MinMax

/-!
# Core Definitions for Cartesian Forest Matching (`arXiv:2506.02704`)

This module formalizes the foundational combinatorial objects, sequence-to-structure maps,
and linear representations from Sections 2–4 of Bastien Auvray, Julien David, Richard Groult,
and Thierry Lecroq, *Cartesian Forest Matching* (`arXiv:2506.02704`, `main.tex`).

## Main definitions

* `cartesianTree` (`def:ct`, `main.tex:213-220`): the 1-based position-labeled Cartesian Tree
  of a sequence over a linearly ordered alphabet (reusing Mathlib's `BinaryTree`), breaking
  ties by first occurrence of the minimum.
* `CartesianForest` and `CartesianSibling` (`def:purecf`, `main.tex:245-253`, and §5.1,
  `main.tex:487-500`): the pure combinatorial Cartesian Forest and sibling structures.
* `cartesianForest` (`def:cf`, `main.tex:270-284`): the Cartesian Forest `F(x)` associated
  to a sequence `x` over a linearly ordered alphabet.
* `CartesianForestEquiv`: Cartesian Forest equivalence `x ≈_CF y` (`main.tex:390`).
* `smallIdx`, `equalIdx`, `parentDistance` (`def:pd`, `main.tex:328-341`), and
  `parentDistanceRL` (`main.tex:474-475`): left-to-right and right-to-left Parent-Distance
  representations.
* `referentTable` (`def:skippednodes`, `main.tex:344-352`) and `skippedNumber` (`def:SN`,
  `main.tex:355-364`): referent table and Skipped-Number representation (with the
  `small_x(h) = equal_x(h)` strict-minimum boundary included in the non-negative branch;
  `skippedNumberLiteralZero` captures the omitted-branch variant for the formalization note).
* `cfmOccurrences`, `cfmCount` (`def:cfm`, `main.tex:391-394`): exact Cartesian Forest
  Matching positions and occurrence count.
-/

public section

namespace Papers.arxiv_2506_02704

/-! ### Minimum and Splitting Helpers for Sequences -/

private theorem nat_le_list_sum {a : ℕ} : ∀ {l : List ℕ}, a ∈ l → a ≤ l.sum
  | [], h => by simp at h
  | b :: bs, h => by
    simp only [List.mem_cons, List.sum_cons] at h ⊢
    rcases h with rfl | h'
    · omega
    · have := nat_le_list_sum h'; omega

/-- The minimum element of a nonempty list over a linearly ordered alphabet. -/
def listMin {α : Type*} [LinearOrder α] : (x : List α) → x ≠ [] → α
  | [a], _ => a
  | a :: b :: xs, _ => min a (listMin (b :: xs) (List.cons_ne_nil _ _))

/-- `listMin x hx` is a member of `x`. -/
theorem listMin_mem {α : Type*} [LinearOrder α] :
    ∀ (x : List α) (hx : x ≠ []), listMin x hx ∈ x
  | [], hx => absurd rfl hx
  | [a], _ => by simp [listMin]
  | a :: b :: xs, _ => by
    simp only [listMin]
    rcases min_choice a (listMin (b :: xs) (List.cons_ne_nil _ _)) with h | h
    · rw [h]; exact List.mem_cons_self
    · rw [h]; exact List.mem_cons_of_mem a (listMin_mem (b :: xs) _)

/-- `listMin x hx` is less than or equal to every element of `x`. -/
theorem listMin_le {α : Type*} [LinearOrder α] :
    ∀ (x : List α) (hx : x ≠ []) {a : α}, a ∈ x → listMin x hx ≤ a
  | [], hx, _, _ => absurd rfl hx
  | [b], _, a, ha => by
    simp only [List.mem_singleton] at ha
    subst ha
    simp [listMin]
  | b :: c :: xs, _, a, ha => by
    simp only [listMin, min_le_iff]
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact Or.inl le_rfl
    · exact Or.inr (listMin_le (c :: xs) _ ha')

/-- Characterization of `listMin`: it is the unique minimum element of `x`. -/
theorem listMin_eq_of_mem_of_le {α : Type*} [LinearOrder α] {x : List α} (hx : x ≠ [])
    {m : α} (hm : m ∈ x) (hle : ∀ a ∈ x, m ≤ a) : listMin x hx = m :=
  le_antisymm (listMin_le x hx hm) (hle _ (listMin_mem x hx))

/-- Split a list `x` at the first occurrence of `m` into `(prefix, suffix)`. -/
def splitFirst {α : Type*} [DecidableEq α] (m : α) : List α → List α × List α
  | [] => ([], [])
  | a :: xs =>
    if a = m then ([], xs)
    else
      let p := splitFirst m xs
      (a :: p.1, p.2)

/-- When `m ∈ x`, `splitFirst m x` decomposes `x = l ++ m :: r` with `m ∉ l`. -/
theorem splitFirst_spec {α : Type*} [DecidableEq α] {m : α} :
    ∀ {x : List α}, m ∈ x →
      let p := splitFirst m x
      p.1 ++ m :: p.2 = x ∧ m ∉ p.1
  | [], hm => by simp at hm
  | a :: xs, hm => by
    by_cases h : a = m
    · subst h
      simp [splitFirst]
    · have hm' : m ∈ xs := (List.mem_cons.mp hm).resolve_left (Ne.symm h)
      have ih := splitFirst_spec hm'
      simp only [splitFirst, h, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · simpa only [List.cons_append] using congrArg (a :: ·) ih.1
      · intro hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact h rfl
        · exact ih.2 hmem'

/-- Split a list `x` at every occurrence of `m`, returning the nonempty list of maximal
contiguous sublists not containing `m`. -/
def splitAtVal {α : Type*} [DecidableEq α] (m : α) : List α → List (List α)
  | [] => [[]]
  | a :: xs =>
    if a = m then [] :: splitAtVal m xs
    else
      match splitAtVal m xs with
      | [] => [[a]]
      | b :: bs => (a :: b) :: bs

@[simp] theorem splitAtVal_nil {α : Type*} [DecidableEq α] (m : α) :
    splitAtVal m [] = [[]] := by
  simp [splitAtVal]

/-- `splitAtVal m x` is always nonempty. -/
theorem splitAtVal_ne_nil {α : Type*} [DecidableEq α] (m : α) :
    ∀ x : List α, splitAtVal m x ≠ []
  | [] => by simp [splitAtVal]
  | a :: xs => by
    simp only [splitAtVal]
    split_ifs
    · exact List.cons_ne_nil _ _
    · cases splitAtVal m xs <;> exact List.cons_ne_nil _ _

/-- `splitAtVal m x` when `m ∉ x` returns the singleton `[x]`. -/
theorem splitAtVal_of_not_mem {α : Type*} [DecidableEq α] {m : α} :
    ∀ {x : List α}, m ∉ x → splitAtVal m x = [x]
  | [], _ => by simp [splitAtVal]
  | a :: xs, h => by
    have ha : a ≠ m := fun h' => h (h' ▸ List.mem_cons_self)
    have hxs : m ∉ xs := fun h' => h (List.mem_cons_of_mem a h')
    simp [splitAtVal, ha, splitAtVal_of_not_mem hxs]

/-- `splitAtVal m (l ++ m :: r)` splits cleanly when `m ∉ l`. -/
theorem splitAtVal_append_cons {α : Type*} [DecidableEq α] {m : α} :
    ∀ {l : List α} (r : List α), m ∉ l →
      splitAtVal m (l ++ m :: r) = l :: splitAtVal m r
  | [], r, _ => by simp [splitAtVal]
  | a :: ls, r, h => by
    have ha : a ≠ m := fun h' => h (h' ▸ List.mem_cons_self)
    have hls : m ∉ ls := fun h' => h (List.mem_cons_of_mem a h')
    simp [splitAtVal, ha, splitAtVal_append_cons r hls]

/-- Every element of every block produced by `splitAtVal m x` belongs to `x` and differs
from `m`. -/
theorem mem_of_mem_splitAtVal {α : Type*} [DecidableEq α] {m : α} :
    ∀ {x : List α} {b : List α} {a : α}, b ∈ splitAtVal m x → a ∈ b → a ∈ x ∧ a ≠ m
  | [], b, a, hb, ha => by
    simp only [splitAtVal, List.mem_singleton] at hb
    subst hb; simp at ha
  | c :: xs, b, a, hb, ha => by
    by_cases hc : c = m
    · subst hc
      simp only [splitAtVal, ↓reduceIte, List.mem_cons] at hb
      rcases hb with rfl | hb'
      · simp at ha
      · have h := mem_of_mem_splitAtVal hb' ha
        exact ⟨List.mem_cons_of_mem c h.1, h.2⟩
    · simp only [splitAtVal, hc, ↓reduceIte] at hb
      cases hxs : splitAtVal m xs with
      | nil => exact absurd hxs (splitAtVal_ne_nil m xs)
      | cons b0 bs =>
        rw [hxs] at hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb'
        · rcases List.mem_cons.mp ha with rfl | ha'
          · exact ⟨List.mem_cons_self, hc⟩
          · have h := mem_of_mem_splitAtVal (hxs ▸ List.mem_cons_self) ha'
            exact ⟨List.mem_cons_of_mem c h.1, h.2⟩
        · have h := mem_of_mem_splitAtVal (hxs ▸ List.mem_cons_of_mem b0 hb') ha
          exact ⟨List.mem_cons_of_mem c h.1, h.2⟩

/-- Intercalating `[m]` into `splitAtVal m x` reconstructs `x`. -/
theorem intercalate_splitAtVal {α : Type*} [DecidableEq α] (m : α) :
    ∀ x : List α, List.intercalate [m] (splitAtVal m x) = x
  | [] => by simp [splitAtVal, List.intercalate]
  | a :: xs => by
    by_cases ha : a = m
    · subst ha
      have hne := splitAtVal_ne_nil a xs
      rcases List.exists_cons_of_ne_nil hne with ⟨b0, bs, hxs⟩
      have ih := intercalate_splitAtVal a xs
      rw [hxs] at ih
      simp only [splitAtVal, ↓reduceIte, hxs, List.intercalate] at ih ⊢
      cases bs with
      | nil => simpa using ih
      | cons b1 bs' => simpa [List.intersperse] using ih
    · have hne := splitAtVal_ne_nil m xs
      rcases List.exists_cons_of_ne_nil hne with ⟨b0, bs, hxs⟩
      have ih := intercalate_splitAtVal m xs
      rw [hxs] at ih
      simp only [splitAtVal, ha, ↓reduceIte, hxs]
      cases bs with
      | nil =>
        simp only [List.intercalate, List.intersperse, List.flatten_cons, List.flatten_nil,
          List.append_nil] at ih ⊢
        rw [ih]
      | cons b1 bs' =>
        simp only [List.intercalate, List.intersperse, List.flatten_cons, List.cons_append] at ih ⊢
        rw [ih]

/-- Length conservation for `splitAtVal`: the sum of block lengths plus the number of separators
equals `x.length`. -/
theorem length_splitAtVal_sum {α : Type*} [DecidableEq α] (m : α) :
    ∀ x : List α,
      ((splitAtVal m x).map List.length).sum + ((splitAtVal m x).length - 1) = x.length
  | [] => by simp [splitAtVal]
  | a :: xs => by
    have ih := length_splitAtVal_sum m xs
    have hne := splitAtVal_ne_nil m xs
    rcases List.exists_cons_of_ne_nil hne with ⟨b0, bs, hxs⟩
    rw [hxs] at ih
    by_cases ha : a = m
    · subst ha
      simp only [splitAtVal, ↓reduceIte, hxs, List.map_cons, List.sum_cons, List.length_nil,
        List.length_cons] at ih ⊢
      omega
    · simp only [splitAtVal, ha, ↓reduceIte, hxs, List.map_cons, List.sum_cons,
        List.length_cons] at ih ⊢
      omega

/-- When `m ∈ x`, `splitAtVal m x` has length at least 2. -/
theorem two_le_length_splitAtVal {α : Type*} [DecidableEq α] {m : α} :
    ∀ {x : List α}, m ∈ x → 2 ≤ (splitAtVal m x).length
  | [], hm => by simp at hm
  | a :: xs, hm => by
    by_cases ha : a = m
    · subst ha
      have hne := splitAtVal_ne_nil a xs
      rcases List.exists_cons_of_ne_nil hne with ⟨b0, bs, hxs⟩
      simp [splitAtVal, hxs]
    · have hm' : m ∈ xs := (List.mem_cons.mp hm).resolve_left (Ne.symm ha)
      have ih := two_le_length_splitAtVal hm'
      have hne := splitAtVal_ne_nil m xs
      rcases List.exists_cons_of_ne_nil hne with ⟨b0, bs, hxs⟩
      rw [hxs] at ih
      simp only [splitAtVal, ha, ↓reduceIte, hxs, List.length_cons] at ih ⊢
      exact ih

/-- Every block of `splitAtVal m x` is strictly shorter than `x` when `m ∈ x`. -/
theorem length_lt_of_mem_splitAtVal {α : Type*} [DecidableEq α] {m : α} {x b : List α}
    (hm : m ∈ x) (hb : b ∈ splitAtVal m x) : b.length < x.length := by
  have hsum := length_splitAtVal_sum m x
  have hlen := two_le_length_splitAtVal hm
  have hle : b.length ≤ ((splitAtVal m x).map List.length).sum :=
    nat_le_list_sum (List.mem_map_of_mem hb)
  omega

/-- Reconstructing `splitAtVal m` from an explicit block decomposition whose blocks avoid `m`. -/
theorem splitAtVal_of_blocks {α : Type*} [DecidableEq α] {m : α} :
    ∀ (bs : List (List α)), bs ≠ [] → (∀ b ∈ bs, m ∉ b) →
      splitAtVal m (List.intercalate [m] bs) = bs
  | [], hbs, _ => absurd rfl hbs
  | [b], _, havoid => by
    have hb : m ∉ b := havoid b List.mem_cons_self
    simpa [List.intercalate] using splitAtVal_of_not_mem hb
  | b :: c :: rest, _, havoid => by
    have hb : m ∉ b := havoid b List.mem_cons_self
    have hrest : ∀ d ∈ c :: rest, m ∉ d := fun d hd =>
      havoid d (List.mem_cons_of_mem b hd)
    have ih := splitAtVal_of_blocks (c :: rest) (List.cons_ne_nil _ _) hrest
    have hEq : List.intercalate [m] (b :: c :: rest) =
        b ++ m :: List.intercalate [m] (c :: rest) := by
      simp [List.intercalate, List.intersperse]
    rw [hEq, splitAtVal_append_cons _ hb, ih]

/-! ### Section 2.1: Cartesian Tree (`def:ct`) -/

/-- Auxiliary offset-parameterized Cartesian Tree construction (`def:ct`, `main.tex:213-220`),
labeling each node with its `offset`-based position in the original sequence and breaking ties
by the first occurrence of the minimum (`main.tex:240`). -/
def cartesianTreeAux {α : Type*} [LinearOrder α] (offset : ℕ) : List α → BinaryTree ℕ
  | [] => BinaryTree.nil
  | a :: xs =>
    let m := listMin (a :: xs) (List.cons_ne_nil _ _)
    let p := splitFirst m (a :: xs)
    have hm : m ∈ a :: xs := listMin_mem (a :: xs) (List.cons_ne_nil _ _)
    have hspec : p.1 ++ m :: p.2 = a :: xs := (splitFirst_spec hm).1
    have hlen : p.1.length + 1 + p.2.length = xs.length + 1 := by
      have := congrArg List.length hspec
      simp only [List.length_append, List.length_cons] at this
      omega
    BinaryTree.node (offset + p.1.length)
      (cartesianTreeAux offset p.1)
      (cartesianTreeAux (offset + p.1.length + 1) p.2)
termination_by x => x.length
decreasing_by
  · change p.1.length < xs.length + 1; omega
  · change p.2.length < xs.length + 1; omega

/-- The 1-based position-labeled Cartesian Tree `C(x)` of a sequence `x`
(`def:ct`, `main.tex:213-220`), using Mathlib's canonical `BinaryTree`. -/
def cartesianTree {α : Type*} [LinearOrder α] (x : List α) : BinaryTree ℕ :=
  cartesianTreeAux 1 x

/-- The unlabeled binary tree shape of `C(x)`. -/
def cartesianTreeShape {α : Type*} [LinearOrder α] (x : List α) : BinaryTree Unit :=
  (cartesianTree x).map (fun _ => ())

/-- The right branch `rb(T)` of a binary tree (`main.tex:222`), listed from root downwards. -/
def rightBranch {α : Type*} : BinaryTree α → List α
  | BinaryTree.nil => []
  | BinaryTree.node v _ r => v :: rightBranch r

@[simp] theorem cartesianTree_nil {α : Type*} [LinearOrder α] :
    cartesianTree ([] : List α) = BinaryTree.nil := by
  simp [cartesianTree, cartesianTreeAux]

/-- The number of nodes in `cartesianTreeAux offset x` equals `x.length`. -/
theorem cartesianTreeAux_numNodes {α : Type*} [LinearOrder α] (offset : ℕ) (x : List α) :
    (cartesianTreeAux offset x).numNodes = x.length := by
  induction hn : x.length using Nat.strong_induction_on generalizing offset x with
  | ind n ih =>
    cases x with
    | nil => subst hn; simp [cartesianTreeAux]
    | cons a xs =>
      rw [cartesianTreeAux]
      simp only [BinaryTree.numNodes]
      set m := listMin (a :: xs) (List.cons_ne_nil _ _)
      have hm : m ∈ a :: xs := listMin_mem (a :: xs) (List.cons_ne_nil _ _)
      have hspec : (splitFirst m (a :: xs)).1 ++ m :: (splitFirst m (a :: xs)).2 = a :: xs :=
        (splitFirst_spec hm).1
      have hlen : (splitFirst m (a :: xs)).1.length + 1 + (splitFirst m (a :: xs)).2.length =
          xs.length + 1 := by
        have := congrArg List.length hspec
        simp only [List.length_append, List.length_cons] at this
        omega
      have hn' : xs.length + 1 = n := by simpa using hn
      have hl := ih (splitFirst m (a :: xs)).1.length (by omega) offset
        (splitFirst m (a :: xs)).1 rfl
      have hr := ih (splitFirst m (a :: xs)).2.length (by omega)
        (offset + (splitFirst m (a :: xs)).1.length + 1) (splitFirst m (a :: xs)).2 rfl
      rw [hl, hr]
      omega

/-- The Cartesian Tree `C(x)` has `x.length` nodes. -/
theorem cartesianTree_numNodes {α : Type*} [LinearOrder α] (x : List α) :
    (cartesianTree x).numNodes = x.length :=
  cartesianTreeAux_numNodes 1 x

/-- Two sequences have identical labeled Cartesian Trees if and only if they have identical
unlabeled Cartesian Tree shapes. -/
theorem cartesianTree_eq_iff_shape_eq {α β : Type*} [LinearOrder α] [LinearOrder β]
    (x : List α) (y : List β) :
    cartesianTree x = cartesianTree y ↔ cartesianTreeShape x = cartesianTreeShape y := by
  constructor
  · intro h; simp [cartesianTreeShape, h]
  · intro h
    suffices ∀ (k : ℕ) (o : ℕ) (u : List α) (v : List β),
        u.length ≤ k →
        (cartesianTreeAux o u).map (fun _ => ()) = (cartesianTreeAux o v).map (fun _ => ()) →
        cartesianTreeAux o u = cartesianTreeAux o v by
      exact this x.length 1 x y le_rfl h
    intro k
    induction k with
    | zero =>
      intro o u v hu hmap
      have hu0 : u = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hu)
      subst hu0
      cases v with
      | nil => simp [cartesianTreeAux]
      | cons b vs =>
        simp [cartesianTreeAux, BinaryTree.map] at hmap
    | succ k ih =>
      intro o u v hu hmap
      cases u with
      | nil =>
        cases v with
        | nil => simp [cartesianTreeAux]
        | cons b vs => simp [cartesianTreeAux, BinaryTree.map] at hmap
      | cons a us =>
        cases v with
        | nil => simp [cartesianTreeAux, BinaryTree.map] at hmap
        | cons b vs =>
          rw [cartesianTreeAux, cartesianTreeAux] at hmap ⊢
          simp only [BinaryTree.map, BinaryTree.node.injEq, true_and] at hmap
          have hsu :
              (splitFirst (listMin (a :: us) (List.cons_ne_nil _ _)) (a :: us)).1.length + 1 +
              (splitFirst (listMin (a :: us) (List.cons_ne_nil _ _)) (a :: us)).2.length =
              us.length + 1 := by
            have := congrArg List.length
              (splitFirst_spec (listMin_mem (a :: us) (List.cons_ne_nil _ _))).1
            simp only [List.length_append, List.length_cons] at this; omega
          have hu' : us.length + 1 ≤ k + 1 := by simpa using hu
          have hleft := ih o
            (splitFirst (listMin (a :: us) (List.cons_ne_nil _ _)) (a :: us)).1
            (splitFirst (listMin (b :: vs) (List.cons_ne_nil _ _)) (b :: vs)).1
            (by omega) hmap.1
          have hlen_l :
              (splitFirst (listMin (a :: us) (List.cons_ne_nil _ _)) (a :: us)).1.length =
              (splitFirst (listMin (b :: vs) (List.cons_ne_nil _ _)) (b :: vs)).1.length := by
            have h1 := cartesianTreeAux_numNodes o
              (splitFirst (listMin (a :: us) (List.cons_ne_nil _ _)) (a :: us)).1
            have h2 := cartesianTreeAux_numNodes o
              (splitFirst (listMin (b :: vs) (List.cons_ne_nil _ _)) (b :: vs)).1
            rw [hleft] at h1
            omega
          rw [hlen_l] at hmap ⊢
          have hright := ih
            (o + (splitFirst (listMin (b :: vs) (List.cons_ne_nil _ _)) (b :: vs)).1.length + 1)
            (splitFirst (listMin (a :: us) (List.cons_ne_nil _ _)) (a :: us)).2
            (splitFirst (listMin (b :: vs) (List.cons_ne_nil _ _)) (b :: vs)).2
            (by omega) hmap.2
          rw [hleft, hright]

/-! ### Section 2.1 & 5.1: Combinatorial Cartesian Forest (`def:purecf`) -/

mutual
  /-- A combinatorial Cartesian Forest (`def:purecf`, `main.tex:245-253`, and recursive
  decomposition §5.1, `main.tex:487-500`): either empty, or a first root `r₁` carrying a
  left Cartesian sub-forest `left`, a right Cartesian sub-forest `right`, and a (possibly
  empty) sequence of right-only siblings `sib`. -/
  inductive CartesianForest : Type
    | empty : CartesianForest
    | node (left : CartesianForest) (right : CartesianForest)
        (sib : CartesianSibling) : CartesianForest
    deriving DecidableEq, Repr

  /-- A sibling sequence in a Cartesian Forest (§5.1, `main.tex:492-493`): a Cartesian
  Forest whose roots cannot carry left sub-forests. -/
  inductive CartesianSibling : Type
    | nil : CartesianSibling
    | cons (right : CartesianForest) (sib : CartesianSibling) : CartesianSibling
    deriving DecidableEq, Repr
end

instance : Inhabited CartesianForest := ⟨CartesianForest.empty⟩

instance : Inhabited CartesianSibling := ⟨CartesianSibling.nil⟩

namespace CartesianSibling

/-- Convert a sibling sequence to the list of right sub-forests `(right(r₂), ..., right(r_k))`. -/
def toList : CartesianSibling → List CartesianForest
  | nil => []
  | cons r s => r :: toList s

/-- Construct a sibling sequence from a list of right sub-forests. -/
def ofList : List CartesianForest → CartesianSibling
  | [] => nil
  | r :: rs => cons r (ofList rs)

@[simp] theorem toList_nil : toList nil = [] := by simp [toList]
@[simp] theorem toList_cons (r : CartesianForest) (s : CartesianSibling) :
    toList (cons r s) = r :: toList s := by simp [toList]
@[simp] theorem ofList_nil : ofList [] = nil := by simp [ofList]
@[simp] theorem ofList_cons (r : CartesianForest) (rs : List CartesianForest) :
    ofList (r :: rs) = cons r (ofList rs) := by simp [ofList]

@[simp] theorem toList_ofList (rs : List CartesianForest) : toList (ofList rs) = rs := by
  induction rs with
  | nil => simp
  | cons r rs ih => simp [ih]

@[simp] theorem ofList_toList : ∀ s : CartesianSibling, ofList (toList s) = s
  | nil => by simp
  | cons r s => by simp [ofList_toList s]

/-- Equivalence between `CartesianSibling` and `List CartesianForest`. -/
def equivList : CartesianSibling ≃ List CartesianForest where
  toFun := toList
  invFun := ofList
  left_inv := ofList_toList
  right_inv := toList_ofList

/-- Number of sibling roots in a `CartesianSibling`. -/
def length : CartesianSibling → ℕ
  | nil => 0
  | cons _ s => 1 + length s

@[simp] theorem length_nil : length nil = 0 := by simp [length]
@[simp] theorem length_cons (r : CartesianForest) (s : CartesianSibling) :
    length (cons r s) = 1 + length s := by simp [length]

theorem length_eq_toList_length : ∀ s : CartesianSibling, s.length = s.toList.length
  | nil => by simp
  | cons _ s => by simp [length_eq_toList_length s]; omega

end CartesianSibling

mutual
  /-- Total number of nodes in a `CartesianForest`. -/
  def CartesianForest.numNodes : CartesianForest → ℕ
    | .empty => 0
    | .node l r s => 1 + l.numNodes + r.numNodes + s.numNodes

  /-- Total number of nodes in a `CartesianSibling` (counting each sibling root plus its
  right sub-forest). -/
  def CartesianSibling.numNodes : CartesianSibling → ℕ
    | .nil => 0
    | .cons r s => 1 + r.numNodes + s.numNodes
end

@[simp] theorem CartesianForest.numNodes_empty : CartesianForest.empty.numNodes = 0 := by
  simp [CartesianForest.numNodes]

@[simp] theorem CartesianForest.numNodes_node (l r : CartesianForest) (s : CartesianSibling) :
    (CartesianForest.node l r s).numNodes = 1 + l.numNodes + r.numNodes + s.numNodes := by
  simp [CartesianForest.numNodes]

@[simp] theorem CartesianSibling.numNodes_nil : CartesianSibling.nil.numNodes = 0 := by
  simp [CartesianSibling.numNodes]

@[simp] theorem CartesianSibling.numNodes_cons (r : CartesianForest) (s : CartesianSibling) :
    (CartesianSibling.cons r s).numNodes = 1 + r.numNodes + s.numNodes := by
  simp [CartesianSibling.numNodes]

/-- `CartesianSibling.numNodes` in terms of `toList`. -/
theorem CartesianSibling.numNodes_eq_sum_toList :
    ∀ s : CartesianSibling, s.numNodes = (s.toList.map fun F => 1 + F.numNodes).sum
  | .nil => by simp
  | .cons r s => by
    simp [CartesianSibling.numNodes_eq_sum_toList s, Nat.add_assoc]

/-- `CartesianSibling.numNodes` on `ofList`. -/
theorem CartesianSibling.numNodes_ofList (rs : List CartesianForest) :
    (CartesianSibling.ofList rs).numNodes = (rs.map fun F => 1 + F.numNodes).sum := by
  rw [CartesianSibling.numNodes_eq_sum_toList, CartesianSibling.toList_ofList]

/-- Number of roots `k` of a `CartesianForest` (`0` for empty, `1 + s.length` for `node l r s`). -/
def CartesianForest.numRoots : CartesianForest → ℕ
  | .empty => 0
  | .node _ _ s => 1 + s.length

/-- The left sub-forest `left(r₁)` of a Cartesian Forest (`main.tex:539`), empty for `.empty`. -/
def CartesianForest.leftSubforest : CartesianForest → CartesianForest
  | .empty => .empty
  | .node l _ _ => l

/-- The list of right sub-forests `(right(r₁), ..., right(r_k))` of a Cartesian Forest
(`main.tex:540`). -/
def CartesianForest.rightSubforests : CartesianForest → List CartesianForest
  | .empty => []
  | .node _ r s => r :: s.toList

/-- The list of `offset`-based root positions of a sibling sequence. -/
def CartesianSibling.rootPositions (offset : ℕ) : CartesianSibling → List ℕ
  | .nil => []
  | .cons r s => offset :: s.rootPositions (offset + 1 + r.numNodes)

/-- The list of `offset`-based root positions `(r₁, ..., r_k)` of a Cartesian Forest. -/
def CartesianForest.rootPositions (offset : ℕ) : CartesianForest → List ℕ
  | .empty => []
  | .node l r s => (offset + l.numNodes) :: s.rootPositions (offset + l.numNodes + 1 + r.numNodes)

/-- A `CartesianForest` has 0 nodes iff it is `.empty`. -/
theorem CartesianForest.numNodes_eq_zero_iff (F : CartesianForest) :
    F.numNodes = 0 ↔ F = .empty := by
  cases F with
  | empty => simp
  | node l r s => simp

-- Canonical sequence realizing a Cartesian Forest at depth `d`: roots receive value `d`
-- and all sub-forests receive values `≥ d + 1`.
mutual
  /-- Inorder depth sequence realizing a `CartesianForest` with minimum value `d`. -/
  def CartesianForest.inorderDepth (d : ℕ) : CartesianForest → List ℕ
    | .empty => []
    | .node l r s =>
      l.inorderDepth (d + 1) ++ [d] ++ r.inorderDepth (d + 1) ++ s.inorderDepth d

  /-- Inorder depth sequence for a `CartesianSibling` with root value `d`. -/
  def CartesianSibling.inorderDepth (d : ℕ) : CartesianSibling → List ℕ
    | .nil => []
    | .cons r s => [d] ++ r.inorderDepth (d + 1) ++ s.inorderDepth d
end

/-- Canonical sequence of natural numbers whose Cartesian Forest is `F`. -/
def CartesianForest.canonicalSeq (F : CartesianForest) : List ℕ :=
  F.inorderDepth 0

/-- Every entry of `F.inorderDepth d` is at least `d`. -/
theorem CartesianForest.le_of_mem_inorderDepth :
    ∀ (F : CartesianForest) (d a : ℕ), a ∈ F.inorderDepth d → d ≤ a := by
  intro F
  refine CartesianForest.rec
    (motive_1 := fun F => ∀ d a, a ∈ F.inorderDepth d → d ≤ a)
    (motive_2 := fun S => ∀ d a, a ∈ S.inorderDepth d → d ≤ a)
    ?_ ?_ ?_ ?_ F
  · intro d a ha; simp [CartesianForest.inorderDepth] at ha
  · intro l r s ihl ihr ihs d a ha
    simp only [CartesianForest.inorderDepth, List.mem_append, List.mem_singleton] at ha
    rcases ha with ((ha | rfl) | ha) | ha
    · exact Nat.le_of_succ_le (ihl (d + 1) a ha)
    · exact le_rfl
    · exact Nat.le_of_succ_le (ihr (d + 1) a ha)
    · exact ihs d a ha
  · intro d a ha; simp [CartesianSibling.inorderDepth] at ha
  · intro r s ihr ihs d a ha
    simp only [CartesianSibling.inorderDepth, List.mem_append, List.mem_singleton] at ha
    rcases ha with (rfl | ha) | ha
    · exact le_rfl
    · exact Nat.le_of_succ_le (ihr (d + 1) a ha)
    · exact ihs d a ha

/-- `F.inorderDepth d` has length `F.numNodes`. -/
theorem CartesianForest.length_inorderDepth (F : CartesianForest) (d : ℕ) :
    (F.inorderDepth d).length = F.numNodes := by
  refine CartesianForest.rec
    (motive_1 := fun F => ∀ d, (F.inorderDepth d).length = F.numNodes)
    (motive_2 := fun S => ∀ d, (S.inorderDepth d).length = S.numNodes)
    ?_ ?_ ?_ ?_ F d
  · intro _; simp [CartesianForest.inorderDepth]
  · intro l r s ihl ihr ihs d
    simp only [CartesianForest.inorderDepth, List.length_append, List.length_singleton,
      numNodes_node, ihl, ihr, ihs]
    omega
  · intro _; simp [CartesianSibling.inorderDepth]
  · intro r s ihr ihs d
    simp only [CartesianSibling.inorderDepth, List.length_append, List.length_singleton,
      CartesianSibling.numNodes_cons, ihr, ihs]

/-- `F.canonicalSeq` has length `F.numNodes`. -/
@[simp] theorem CartesianForest.length_canonicalSeq (F : CartesianForest) :
    F.canonicalSeq.length = F.numNodes :=
  F.length_inorderDepth 0

/-! ### Section 2.1: Cartesian Forest of a Sequence (`def:cf`) -/

/-- The Cartesian Forest `F(x)` of a sequence `x` over a linearly ordered alphabet
(`def:cf`, `main.tex:270-284`). -/
def cartesianForest {α : Type*} [LinearOrder α] : List α → CartesianForest
  | [] => CartesianForest.empty
  | a :: xs =>
    let x := a :: xs
    let m := listMin x (List.cons_ne_nil _ _)
    have hm : m ∈ x := listMin_mem x (List.cons_ne_nil _ _)
    match hsp : splitAtVal m x with
    | [] => CartesianForest.empty
    | [_] => CartesianForest.empty
    | l :: r :: rs =>
      have _hl : l.length < x.length :=
        length_lt_of_mem_splitAtVal hm (hsp ▸ List.mem_cons_self)
      have _hr : r.length < x.length :=
        length_lt_of_mem_splitAtVal hm (hsp ▸ List.mem_cons_of_mem l List.mem_cons_self)
      CartesianForest.node (cartesianForest l) (cartesianForest r)
        (CartesianSibling.ofList
          (rs.attach.map fun ⟨b, hb⟩ =>
            have _hb : b.length < x.length :=
              length_lt_of_mem_splitAtVal hm
                (hsp ▸ List.mem_cons_of_mem l (List.mem_cons_of_mem r hb))
            cartesianForest b))
termination_by x => x.length

@[simp] theorem cartesianForest_nil {α : Type*} [LinearOrder α] :
    cartesianForest ([] : List α) = CartesianForest.empty := by
  simp [cartesianForest]

/-- Unfolding characterization of `cartesianForest` on a nonempty sequence `x` whose minimum
`m` splits `x` into blocks `l :: r :: rs`. -/
theorem cartesianForest_eq_node {α : Type*} [LinearOrder α] {x : List α} (hx : x ≠ [])
    {l r : List α} {rs : List (List α)}
    (hsp : splitAtVal (listMin x hx) x = l :: r :: rs) :
    cartesianForest x =
      CartesianForest.node (cartesianForest l) (cartesianForest r)
        (CartesianSibling.ofList (rs.map cartesianForest)) := by
  cases x with
  | nil => exact absurd rfl hx
  | cons a xs =>
    rw [cartesianForest]
    have hsp' : splitAtVal (listMin (a :: xs) (List.cons_ne_nil _ _)) (a :: xs) = l :: r :: rs :=
      hsp
    split
    · rename_i heq; rw [hsp'] at heq; cases heq
    · rename_i _ heq; rw [hsp'] at heq; cases heq
    · rename_i l' r' rs' heq
      rw [hsp'] at heq
      cases heq
      congr 1
      rw [List.map_attach_eq_pmap]
      simp

/-- The number of nodes of `cartesianForest x` equals `x.length`. -/
theorem cartesianForest_numNodes {α : Type*} [LinearOrder α] (x : List α) :
    (cartesianForest x).numNodes = x.length := by
  induction hn : x.length using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    cases x with
    | nil => subst hn; simp
    | cons a xs =>
      set x' := a :: xs
      have hx : x' ≠ [] := List.cons_ne_nil _ _
      set m := listMin x' hx
      have hm : m ∈ x' := listMin_mem x' hx
      have hlen2 : 2 ≤ (splitAtVal m x').length := two_le_length_splitAtVal hm
      cases hsp : splitAtVal m x' with
      | nil => rw [hsp] at hlen2; simp at hlen2
      | cons l tail =>
        cases tail with
        | nil => rw [hsp] at hlen2; simp at hlen2
        | cons r rs =>
          rw [cartesianForest_eq_node hx hsp]
          simp only [CartesianForest.numNodes_node, CartesianSibling.numNodes_ofList]
          have hl_lt : l.length < n :=
            hn ▸ length_lt_of_mem_splitAtVal hm (hsp ▸ List.mem_cons_self)
          have hr_lt : r.length < n :=
            hn ▸ length_lt_of_mem_splitAtVal hm (hsp ▸ List.mem_cons_of_mem l List.mem_cons_self)
          rw [ih l.length hl_lt l rfl, ih r.length hr_lt r rfl]
          have hrs : ((rs.map cartesianForest).map fun F => 1 + F.numNodes).sum =
              (rs.map fun b => 1 + b.length).sum := by
            rw [List.map_map]
            congr 1
            refine List.map_congr_left fun b hb => ?_
            have hb_lt : b.length < n :=
              hn ▸ length_lt_of_mem_splitAtVal hm
                (hsp ▸ List.mem_cons_of_mem l (List.mem_cons_of_mem r hb))
            simp only [Function.comp_apply, ih b.length hb_lt b rfl]
          rw [hrs]
          have hsum := length_splitAtVal_sum m x'
          rw [hsp] at hsum
          simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
          have hadd : (rs.map fun b => 1 + b.length).sum =
              rs.length + (rs.map List.length).sum := by
            clear * -
            induction rs with
            | nil => simp
            | cons b bs ihb => simp [ihb]; omega
          omega

/-- Applying a strictly monotone function `f` to every element of `x` preserves
`cartesianForest`. -/
theorem cartesianForest_map_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (x : List α) :
    cartesianForest (x.map f) = cartesianForest x := by
  induction hn : x.length using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    cases x with
    | nil => subst hn; simp
    | cons a xs =>
      set x' := a :: xs
      have hx : x' ≠ [] := List.cons_ne_nil _ _
      have hfx : x'.map f ≠ [] := by simp [x']
      set m := listMin x' hx
      have hm_eq : listMin (x'.map f) hfx = f m := by
        refine listMin_eq_of_mem_of_le hfx (List.mem_map_of_mem (listMin_mem x' hx)) ?_
        intro b hb
        rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
        exact hf.monotone (listMin_le x' hx hc)
      have hsplit_map : ∀ u : List α,
          splitAtVal (f m) (u.map f) = (splitAtVal m u).map (List.map f) := by
        intro u
        induction u with
        | nil => simp [splitAtVal]
        | cons c us ihu =>
          by_cases hc : c = m
          · subst hc; simp [splitAtVal, ihu]
          · have hfc : f c ≠ f m := fun h => hc (hf.injective h)
            simp only [List.map_cons, splitAtVal, hc, hfc, ↓reduceIte, ihu]
            cases splitAtVal m us with
            | nil => rfl
            | cons b bs => rfl
      have hm : m ∈ x' := listMin_mem x' hx
      have hlen2 : 2 ≤ (splitAtVal m x').length := two_le_length_splitAtVal hm
      cases hsp : splitAtVal m x' with
      | nil => rw [hsp] at hlen2; simp at hlen2
      | cons l tail =>
        cases tail with
        | nil => rw [hsp] at hlen2; simp at hlen2
        | cons r rs =>
          have hsp_map : splitAtVal (listMin (x'.map f) hfx) (x'.map f) =
              l.map f :: r.map f :: rs.map (List.map f) := by
            rw [hm_eq, hsplit_map, hsp]; rfl
          rw [cartesianForest_eq_node hfx hsp_map, cartesianForest_eq_node hx hsp]
          have hl_lt : l.length < n :=
            hn ▸ length_lt_of_mem_splitAtVal hm (hsp ▸ List.mem_cons_self)
          have hr_lt : r.length < n :=
            hn ▸ length_lt_of_mem_splitAtVal hm (hsp ▸ List.mem_cons_of_mem l List.mem_cons_self)
          rw [ih l.length hl_lt l rfl, ih r.length hr_lt r rfl]
          congr 1
          rw [List.map_map]
          congr 1
          refine List.map_congr_left fun b hb => ?_
          have hb_lt : b.length < n :=
            hn ▸ length_lt_of_mem_splitAtVal hm
              (hsp ▸ List.mem_cons_of_mem l (List.mem_cons_of_mem r hb))
          exact ih b.length hb_lt b rfl

private theorem intercalate_cons_eq_flatMap {α : Type*} (m : α) :
    ∀ (c : List α) (cs : List (List α)),
      List.intercalate [m] (c :: cs) = c ++ cs.flatMap (fun b => m :: b)
  | c, [] => by simp [List.intercalate]
  | c, d :: cs => by
    have h2 : List.intercalate [m] (c :: d :: cs) = c ++ m :: List.intercalate [m] (d :: cs) := by
      simp [List.intercalate, List.intersperse]
    rw [h2, intercalate_cons_eq_flatMap m d cs]
    simp

private theorem inorderDepth_sibling_eq_flatMap (d : ℕ) :
    ∀ s : CartesianSibling,
      s.inorderDepth d = s.toList.flatMap (fun F => d :: F.inorderDepth (d + 1))
  | .nil => by simp [CartesianSibling.inorderDepth]
  | .cons r s => by
    simp [CartesianSibling.inorderDepth, inorderDepth_sibling_eq_flatMap d s]

/-- `cartesianForest` is surjective: every combinatorial `CartesianForest` `F` is realized by
`F.inorderDepth d`, and in particular by `F.canonicalSeq`. -/
theorem cartesianForest_inorderDepth (F : CartesianForest) (d : ℕ) :
    cartesianForest (F.inorderDepth d) = F := by
  induction hn : F.numNodes using Nat.strong_induction_on generalizing F d with
  | ind n ih =>
    cases F with
    | empty => simp [CartesianForest.inorderDepth]
    | node l r s =>
      set x := (CartesianForest.node l r s).inorderDepth d
      have hmem_d : d ∈ x := by
        simp [x, CartesianForest.inorderDepth]
      have hx : x ≠ [] := List.ne_nil_of_mem hmem_d
      have hmin : listMin x hx = d :=
        listMin_eq_of_mem_of_le hx hmem_d
          (fun a ha => CartesianForest.le_of_mem_inorderDepth _ d a ha)
      have havoid : ∀ G : CartesianForest, d ∉ G.inorderDepth (d + 1) := by
        intro G hd
        have := CartesianForest.le_of_mem_inorderDepth G (d + 1) d hd
        omega
      have hblocks : x = List.intercalate [d]
          (l.inorderDepth (d + 1) :: r.inorderDepth (d + 1) ::
            s.toList.map (CartesianForest.inorderDepth (d + 1))) := by
        rw [intercalate_cons_eq_flatMap, List.flatMap_cons, List.flatMap_map]
        simp [x, CartesianForest.inorderDepth, inorderDepth_sibling_eq_flatMap, List.append_assoc]
      have hsp : splitAtVal (listMin x hx) x =
          l.inorderDepth (d + 1) :: r.inorderDepth (d + 1) ::
            s.toList.map (CartesianForest.inorderDepth (d + 1)) := by
        rw [hmin, hblocks]
        refine splitAtVal_of_blocks _ (List.cons_ne_nil _ _) ?_
        intro b hb
        simp only [List.mem_cons, List.mem_map] at hb
        rcases hb with rfl | rfl | ⟨G, _, rfl⟩
        · exact havoid l
        · exact havoid r
        · exact havoid G
      rw [cartesianForest_eq_node hx hsp]
      simp only [CartesianForest.numNodes_node] at hn
      rw [ih l.numNodes (by omega) l (d + 1) rfl, ih r.numNodes (by omega) r (d + 1) rfl]
      congr 1
      rw [List.map_map]
      have hmap : s.toList.map (cartesianForest ∘ CartesianForest.inorderDepth (d + 1)) =
          s.toList := by
        calc
          s.toList.map (cartesianForest ∘ CartesianForest.inorderDepth (d + 1))
              = s.toList.map id := by
                refine List.map_congr_left fun G hG => ?_
                have hG_le : 1 + G.numNodes ≤ s.numNodes := by
                  rw [CartesianSibling.numNodes_eq_sum_toList]
                  exact nat_le_list_sum (List.mem_map_of_mem hG)
                exact ih G.numNodes (by omega) G (d + 1) rfl
          _ = s.toList := List.map_id _
      rw [hmap, CartesianSibling.ofList_toList]

/-- Every combinatorial Cartesian Forest `F` equals `cartesianForest F.canonicalSeq`. -/
@[simp] theorem cartesianForest_canonicalSeq (F : CartesianForest) :
    cartesianForest F.canonicalSeq = F :=
  cartesianForest_inorderDepth F 0

/-- Cartesian Forest equivalence `x ≈_CF y` (`main.tex:390`): two sequences share the same
Cartesian Forest. -/
def CartesianForestEquiv {α β : Type*} [LinearOrder α] [LinearOrder β]
    (x : List α) (y : List β) : Prop :=
  cartesianForest x = cartesianForest y

/-- Characterization of `CartesianForestEquiv`. -/
theorem cartesianForestEquiv_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (x : List α) (y : List β) :
    CartesianForestEquiv x y ↔ cartesianForest x = cartesianForest y := by rfl

/-- Equivalent sequences have the same length. -/
theorem CartesianForestEquiv.length_eq {α β : Type*} [LinearOrder α] [LinearOrder β]
    {x : List α} {y : List β} (h : CartesianForestEquiv x y) : x.length = y.length := by
  have h1 := cartesianForest_numNodes x
  have h2 := cartesianForest_numNodes y
  rw [h] at h1
  omega

/-- Sorted list of `offset`-based positions where value `m` occurs in `x`. -/
def positionsOf {α : Type*} [DecidableEq α] (m : α) (offset : ℕ) : List α → List ℕ
  | [] => []
  | a :: xs =>
    if a = m then offset :: positionsOf m (offset + 1) xs
    else positionsOf m (offset + 1) xs

private theorem positionsOf_append {α : Type*} [DecidableEq α] (m : α) :
    ∀ (u v : List α) (off : ℕ),
      positionsOf m off (u ++ v) = positionsOf m off u ++ positionsOf m (off + u.length) v
  | [], v, off => by simp [positionsOf]
  | a :: u, v, off => by
    simp only [List.cons_append, positionsOf, List.length_cons]
    split_ifs
    · simp [positionsOf_append m u v (off + 1), Nat.add_comm, Nat.add_left_comm]
    · simp [positionsOf_append m u v (off + 1), Nat.add_comm, Nat.add_left_comm]

private theorem positionsOf_of_not_mem {α : Type*} [DecidableEq α] {m : α} :
    ∀ {u : List α} (off : ℕ), m ∉ u → positionsOf m off u = []
  | [], _, _ => by simp [positionsOf]
  | a :: u, off, h => by
    have ha : a ≠ m := fun h' => h (h' ▸ List.mem_cons_self)
    have hu : m ∉ u := fun h' => h (List.mem_cons_of_mem a h')
    simp [positionsOf, ha, positionsOf_of_not_mem (off + 1) hu]

/-- The 1-based root positions of `cartesianForest x` are precisely the sorted 1-based positions
of the minimum value of `x` (`def:cf`, `main.tex:274-276`). -/
theorem rootPositions_cartesianForest {α : Type*} [LinearOrder α] {x : List α} (hx : x ≠ []) :
    (cartesianForest x).rootPositions 1 = positionsOf (listMin x hx) 1 x := by
  set m := listMin x hx
  have hm : m ∈ x := listMin_mem x hx
  have hlen2 : 2 ≤ (splitAtVal m x).length := two_le_length_splitAtVal hm
  cases hsp : splitAtVal m x with
  | nil => rw [hsp] at hlen2; simp at hlen2
  | cons l tail =>
    cases tail with
    | nil => rw [hsp] at hlen2; simp at hlen2
    | cons r rs =>
      rw [cartesianForest_eq_node hx hsp]
      have hl_no : m ∉ l := fun h =>
        (mem_of_mem_splitAtVal (hsp ▸ List.mem_cons_self) h).2 rfl
      have hr_no : m ∉ r := fun h =>
        (mem_of_mem_splitAtVal (hsp ▸ List.mem_cons_of_mem l List.mem_cons_self) h).2 rfl
      have hrs_no : ∀ b ∈ rs, m ∉ b := fun b hb h =>
        (mem_of_mem_splitAtVal
          (hsp ▸ List.mem_cons_of_mem l (List.mem_cons_of_mem r hb)) h).2 rfl
      have haux : ∀ (bs : List (List α)) (off : ℕ), (∀ b ∈ bs, m ∉ b) →
          (CartesianSibling.ofList (bs.map cartesianForest)).rootPositions off =
            positionsOf m off (bs.flatMap (fun b => m :: b)) := by
        intro bs
        induction bs with
        | nil => intro off _; simp [CartesianSibling.rootPositions, positionsOf]
        | cons b bs ihb =>
          intro off havoid
          have hb_no : m ∉ b := havoid b List.mem_cons_self
          have hbs_no : ∀ c ∈ bs, m ∉ c := fun c hc => havoid c (List.mem_cons_of_mem b hc)
          simp only [List.map_cons, CartesianSibling.ofList_cons, CartesianSibling.rootPositions,
            cartesianForest_numNodes, List.flatMap_cons, List.cons_append, positionsOf, ↓reduceIte,
            positionsOf_append, positionsOf_of_not_mem _ hb_no, List.nil_append]
          rw [ihb (off + 1 + b.length) hbs_no]
      have hx_eq : x = l ++ (m :: r ++ rs.flatMap (fun b => m :: b)) := by
        have hint := intercalate_splitAtVal m x
        rw [hsp, intercalate_cons_eq_flatMap] at hint
        rw [← hint]
        simp
      have hfull := haux (r :: rs) (1 + l.length)
        (by intro b hb; rcases List.mem_cons.mp hb with rfl | hb'; exacts [hr_no, hrs_no b hb'])
      simp only [CartesianForest.rootPositions, cartesianForest_numNodes, List.map_cons,
        CartesianSibling.ofList_cons, CartesianSibling.rootPositions, List.flatMap_cons] at hfull ⊢
      rw [hx_eq, positionsOf_append, positionsOf_of_not_mem _ hl_no, List.nil_append, ← hfull]

/-! ### Section 3: Linear Representations (`def:pd`, `def:skippednodes`, `def:SN`) -/

/-- `small_x(h)` (`main.tex:328`): the largest 1-based position `j < h + 1` with
`x[j - 1] < x[h]`, or `0` if no such position exists. -/
def smallIdx {α : Type*} [LinearOrder α] (x : List α) (h : Fin x.length) : ℕ :=
  (Finset.univ.filter fun j : Fin x.length => j < h ∧ x[j] < x[h]).sup (fun j => j.val + 1)

/-- `equal_x(h)` (`main.tex:329`): the largest 1-based position `j < h + 1` with
`x[j - 1] = x[h]`, or `0` if no such position exists. -/
def equalIdx {α : Type*} [LinearOrder α] (x : List α) (h : Fin x.length) : ℕ :=
  (Finset.univ.filter fun j : Fin x.length => j < h ∧ x[j] = x[h]).sup (fun j => j.val + 1)

/-- Entry `h` of the Parent-Distance representation `PD_x` (`def:pd`, `main.tex:332-341`). -/
def parentDistanceAt {α : Type*} [LinearOrder α] (x : List α) (h : Fin x.length) : ℤ :=
  let sm := smallIdx x h
  let eq := equalIdx x h
  if sm > eq then ((h.val + 1 : ℕ) : ℤ) - (sm : ℤ)
  else if sm < eq then -(((h.val + 1 : ℕ) : ℤ) - (eq : ℤ))
  else 0

/-- The Parent-Distance representation `PD_x[1..m]` of `x` (`def:pd`, `main.tex:332-341`). -/
def parentDistance {α : Type*} [LinearOrder α] (x : List α) : List ℤ :=
  List.ofFn (parentDistanceAt x)

/-- The right-to-left Parent-Distance representation of `x` (`main.tex:474-475`). -/
def parentDistanceRL {α : Type*} [LinearOrder α] (x : List α) : List ℤ :=
  (parentDistance x.reverse).reverse

/-- Entry `h` of the referent table `ref_x` (`def:skippednodes`, `main.tex:344-352`):
the smallest 1-based position `j > h + 1` with `x[j - 1] ≤ x[h]`, or `-1` if none exists. -/
def referentAt {α : Type*} [LinearOrder α] (x : List α) (h : Fin x.length) : ℤ :=
  let S : Finset ℕ := (Finset.univ.filter fun j : Fin x.length => h < j ∧ x[j] ≤ x[h]).image
    (fun j => j.val + 1)
  if hS : S.Nonempty then ((S.min' hS : ℕ) : ℤ) else -1

/-- The referent table `ref_x[1..m]` of `x` (`def:skippednodes`, `main.tex:344-352`). -/
def referentTable {α : Type*} [LinearOrder α] (x : List α) : List ℤ :=
  List.ofFn (referentAt x)

/-- The number of positions `j < h` whose referent is `h + 1`. -/
def skippedCountAt {α : Type*} [LinearOrder α] (x : List α) (h : Fin x.length) : ℕ :=
  (Finset.univ.filter fun j : Fin x.length => j < h ∧ referentAt x j = ((h.val + 1 : ℕ) : ℤ)).card

/-- Entry `h` of the Skipped-Number representation `SN_x` (`def:SN`, `main.tex:355-364`,
taking the non-negative branch on `small_x(h) ≥ equal_x(h)` so strict running minima
retain their skipped count). -/
def skippedNumberAt {α : Type*} [LinearOrder α] (x : List α) (h : Fin x.length) : ℤ :=
  let cnt := skippedCountAt x h
  if smallIdx x h < equalIdx x h then -(cnt : ℤ) else (cnt : ℤ)

/-- The Skipped-Number representation `SN_x[1..m]` of `x` (`def:SN`, `main.tex:355-364`). -/
def skippedNumber {α : Type*} [LinearOrder α] (x : List α) : List ℤ :=
  List.ofFn (skippedNumberAt x)

/-- Literal-zero variant of `SN_x` assigning `0` on the omitted `small_x(h) = equal_x(h)` case
of `main.tex:358-362`, used to document the formalization note counterexample. -/
def skippedNumberLiteralZeroAt {α : Type*} [LinearOrder α] (x : List α) (h : Fin x.length) : ℤ :=
  let cnt := skippedCountAt x h
  if smallIdx x h > equalIdx x h then (cnt : ℤ)
  else if smallIdx x h < equalIdx x h then -(cnt : ℤ)
  else 0

/-- Literal-zero variant of `skippedNumber` assigning `0` when `small_x(h) = equal_x(h)`. -/
def skippedNumberLiteralZero {α : Type*} [LinearOrder α] (x : List α) : List ℤ :=
  List.ofFn (skippedNumberLiteralZeroAt x)

@[simp] theorem length_parentDistance {α : Type*} [LinearOrder α] (x : List α) :
    (parentDistance x).length = x.length := by
  simp [parentDistance]

@[simp] theorem length_parentDistanceRL {α : Type*} [LinearOrder α] (x : List α) :
    (parentDistanceRL x).length = x.length := by
  simp [parentDistanceRL]

@[simp] theorem length_referentTable {α : Type*} [LinearOrder α] (x : List α) :
    (referentTable x).length = x.length := by
  simp [referentTable]

@[simp] theorem length_skippedNumber {α : Type*} [LinearOrder α] (x : List α) :
    (skippedNumber x).length = x.length := by
  simp [skippedNumber]

@[simp] theorem length_skippedNumberLiteralZero {α : Type*} [LinearOrder α] (x : List α) :
    (skippedNumberLiteralZero x).length = x.length := by
  simp [skippedNumberLiteralZero]

/-- Indexing into `parentDistance x`. -/
theorem parentDistance_getElem {α : Type*} [LinearOrder α] (x : List α) (i : ℕ)
    (hi : i < (parentDistance x).length) :
    (parentDistance x)[i] = parentDistanceAt x ⟨i, by simpa using hi⟩ := by
  simp [parentDistance]

/-- Indexing into `skippedNumber x`. -/
theorem skippedNumber_getElem {α : Type*} [LinearOrder α] (x : List α) (i : ℕ)
    (hi : i < (skippedNumber x).length) :
    (skippedNumber x)[i] = skippedNumberAt x ⟨i, by simpa using hi⟩ := by
  simp [skippedNumber]

/-- Indexing into `skippedNumberLiteralZero x`. -/
theorem skippedNumberLiteralZero_getElem {α : Type*} [LinearOrder α] (x : List α) (i : ℕ)
    (hi : i < (skippedNumberLiteralZero x).length) :
    (skippedNumberLiteralZero x)[i] = skippedNumberLiteralZeroAt x ⟨i, by simpa using hi⟩ := by
  simp [skippedNumberLiteralZero]

/-- Indexing into `referentTable x`. -/
theorem referentTable_getElem {α : Type*} [LinearOrder α] (x : List α) (i : ℕ)
    (hi : i < (referentTable x).length) :
    (referentTable x)[i] = referentAt x ⟨i, by simpa using hi⟩ := by
  simp [referentTable]

/-- Upper bound `smallIdx x h ≤ h.val`. -/
theorem smallIdx_le {α : Type*} [LinearOrder α] (x : List α) (h : Fin x.length) :
    smallIdx x h ≤ h.val := by
  unfold smallIdx
  rw [Finset.sup_le_iff]
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact hj.1

/-- Upper bound `equalIdx x h ≤ h.val`. -/
theorem equalIdx_le {α : Type*} [LinearOrder α] (x : List α) (h : Fin x.length) :
    equalIdx x h ≤ h.val := by
  unfold equalIdx
  rw [Finset.sup_le_iff]
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact hj.1

/-- `smallIdx x h ≤ k` iff every `j < h` with `x[j] < x[h]` has `j + 1 ≤ k`. -/
theorem smallIdx_le_iff {α : Type*} [LinearOrder α] (x : List α) (h : Fin x.length) (k : ℕ) :
    smallIdx x h ≤ k ↔ ∀ j : Fin x.length, j < h → x[j] < x[h] → j.val + 1 ≤ k := by
  unfold smallIdx
  simp only [Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and, and_imp]

/-- `equalIdx x h ≤ k` iff every `j < h` with `x[j] = x[h]` has `j + 1 ≤ k`. -/
theorem equalIdx_le_iff {α : Type*} [LinearOrder α] (x : List α) (h : Fin x.length) (k : ℕ) :
    equalIdx x h ≤ k ↔ ∀ j : Fin x.length, j < h → x[j] = x[h] → j.val + 1 ≤ k := by
  unfold equalIdx
  simp only [Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and, and_imp]

/-- Any `j < h` with `x[j] < x[h]` satisfies `j.val + 1 ≤ smallIdx x h`. -/
theorem le_smallIdx {α : Type*} [LinearOrder α] {x : List α} {h j : Fin x.length}
    (hj : j < h) (hlt : x[j] < x[h]) : j.val + 1 ≤ smallIdx x h :=
  Finset.le_sup (f := fun k : Fin x.length => k.val + 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hlt⟩)

/-- Any `j < h` with `x[j] = x[h]` satisfies `j.val + 1 ≤ equalIdx x h`. -/
theorem le_equalIdx {α : Type*} [LinearOrder α] {x : List α} {h j : Fin x.length}
    (hj : j < h) (heq : x[j] = x[h]) : j.val + 1 ≤ equalIdx x h :=
  Finset.le_sup (f := fun k : Fin x.length => k.val + 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, heq⟩)

/-- Witness extraction when `smallIdx x h = k + 1`. -/
theorem spec_of_smallIdx_eq_succ {α : Type*} [LinearOrder α] {x : List α} {h : Fin x.length}
    {k : ℕ} (hk : smallIdx x h = k + 1) :
    ∃ (hk' : k < x.length), k < h.val ∧ x[k] < x[h] ∧
      ∀ j : Fin x.length, k < j.val → j < h → ¬(x[j] < x[h]) := by
  have hne : (Finset.univ.filter fun j : Fin x.length => j < h ∧ x[j] < x[h]).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : smallIdx x h = 0 := by unfold smallIdx; rw [hempty]; rfl
    omega
  obtain ⟨j, hj, hsup⟩ := Finset.exists_mem_eq_sup _ hne (fun j : Fin x.length => j.val + 1)
  have hjeq : j.val = k := by
    have : smallIdx x h = j.val + 1 := hsup
    omega
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  refine ⟨hjeq ▸ j.isLt, hjeq ▸ hj.1, ?_, ?_⟩
  · simpa [← hjeq] using hj.2
  · intro j' hkj' hj'h hlt'
    have := le_smallIdx hj'h hlt'
    omega

/-- Witness extraction when `equalIdx x h = k + 1`. -/
theorem spec_of_equalIdx_eq_succ {α : Type*} [LinearOrder α] {x : List α} {h : Fin x.length}
    {k : ℕ} (hk : equalIdx x h = k + 1) :
    ∃ (hk' : k < x.length), k < h.val ∧ x[k] = x[h] ∧
      ∀ j : Fin x.length, k < j.val → j < h → x[j] ≠ x[h] := by
  have hne : (Finset.univ.filter fun j : Fin x.length => j < h ∧ x[j] = x[h]).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : equalIdx x h = 0 := by unfold equalIdx; rw [hempty]; rfl
    omega
  obtain ⟨j, hj, hsup⟩ := Finset.exists_mem_eq_sup _ hne (fun j : Fin x.length => j.val + 1)
  have hjeq : j.val = k := by
    have : equalIdx x h = j.val + 1 := hsup
    omega
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  refine ⟨hjeq ▸ j.isLt, hjeq ▸ hj.1, ?_, ?_⟩
  · simpa [← hjeq] using hj.2
  · intro j' hkj' hj'h heq'
    have := le_equalIdx hj'h heq'
    omega

/-- `smallIdx x h` and `equalIdx x h` can only be equal when both are `0`. -/
theorem smallIdx_eq_equalIdx_iff {α : Type*} [LinearOrder α] (x : List α) (h : Fin x.length) :
    smallIdx x h = equalIdx x h ↔ smallIdx x h = 0 ∧ equalIdx x h = 0 := by
  constructor
  · intro heq
    cases hs : smallIdx x h with
    | zero => exact ⟨rfl, heq.symm.trans hs⟩
    | succ k =>
      have he : equalIdx x h = k + 1 := heq.symm.trans hs
      obtain ⟨hk1, _, hlt, _⟩ := spec_of_smallIdx_eq_succ hs
      obtain ⟨hk2, _, hval, _⟩ := spec_of_equalIdx_eq_succ he
      exact absurd hval (ne_of_lt hlt)
  · rintro ⟨h1, h2⟩; omega

/-- Characterization of `parentDistanceAt x h` from `smallIdx` and `equalIdx`. -/
theorem parentDistanceAt_eq {α : Type*} [LinearOrder α] (x : List α) (h : Fin x.length) :
    parentDistanceAt x h =
      if smallIdx x h > equalIdx x h then ((h.val + 1 : ℕ) : ℤ) - (smallIdx x h : ℤ)
      else if smallIdx x h < equalIdx x h then -(((h.val + 1 : ℕ) : ℤ) - (equalIdx x h : ℤ))
      else 0 := by
  rfl

/-- Characterization of `referentAt x h = -1`. -/
theorem referentAt_eq_neg_one_iff {α : Type*} [LinearOrder α] (x : List α) (h : Fin x.length) :
    referentAt x h = -1 ↔ ∀ j : Fin x.length, h < j → x[h] < x[j] := by
  unfold referentAt
  dsimp only
  split_ifs with hS
  · constructor
    · intro heq
      exfalso
      omega
    · intro hall
      rcases hS with ⟨a, ha⟩
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rcases ha with ⟨j, ⟨hj, hle⟩, _⟩
      exact absurd hle (not_le.mpr (hall j hj))
  · simp only [true_iff]
    intro j hj
    by_contra hlt
    have hle : x[j] ≤ x[h] := not_lt.mp hlt
    exact hS ⟨j.val + 1, Finset.mem_image.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hle⟩, rfl⟩⟩

/-- Characterization of `referentAt x h = k + 1`. -/
theorem referentAt_eq_succ_iff {α : Type*} [LinearOrder α] (x : List α) (h : Fin x.length)
    (k : Fin x.length) :
    referentAt x h = ((k.val + 1 : ℕ) : ℤ) ↔
      h < k ∧ x[k] ≤ x[h] ∧ ∀ j : Fin x.length, h < j → j < k → x[h] < x[j] := by
  unfold referentAt
  dsimp only
  split_ifs with hS
  · constructor
    · intro heq
      have hmin : ((Finset.univ.filter fun j : Fin x.length => h < j ∧ x[j] ≤ x[h]).image
          (fun j => j.val + 1)).min' hS = k.val + 1 := by omega
      have hmem := Finset.min'_mem _ hS
      rw [hmin] at hmem
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨j, ⟨hj, hle⟩, hjeq⟩
      have hjk : j = k := Fin.ext (by omega)
      subst hjk
      refine ⟨hj, hle, fun j' hj' hlt' => ?_⟩
      by_contra hnot
      have hmem' : j'.val + 1 ∈ (Finset.univ.filter fun j : Fin x.length =>
          h < j ∧ x[j] ≤ x[h]).image (fun j => j.val + 1) :=
        Finset.mem_image.mpr
          ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ j', hj', not_lt.mp hnot⟩, rfl⟩
      have hle' := Finset.min'_le _ _ hmem'
      rw [hmin] at hle'
      exact absurd hle' (by exact_mod_cast not_le.mpr (Nat.add_lt_add_right hlt' 1))
    · rintro ⟨hk, hle, hmid⟩
      have hmem : k.val + 1 ∈ (Finset.univ.filter fun j : Fin x.length =>
          h < j ∧ x[j] ≤ x[h]).image (fun j => j.val + 1) :=
        Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk, hle⟩, rfl⟩
      have hmin_eq : ((Finset.univ.filter fun j : Fin x.length => h < j ∧ x[j] ≤ x[h]).image
          (fun j => j.val + 1)).min' hS = k.val + 1 := by
        refine le_antisymm (Finset.min'_le _ _ hmem) ?_
        rw [Finset.le_min'_iff]
        intro y hy
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rcases hy with ⟨j, ⟨hj, hjle⟩, rfl⟩
        by_contra hlt
        have hjk : j < k := by
          change j.val < k.val
          omega
        exact absurd hjle (not_le.mpr (hmid j hj hjk))
      rw [hmin_eq]
  · constructor
    · intro heq; exfalso; omega
    · rintro ⟨hk, hle, _⟩
      exact absurd ⟨k.val + 1, Finset.mem_image.mpr
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk, hle⟩, rfl⟩⟩ hS

/-- Characterization of `skippedNumberAt x h`. -/
theorem skippedNumberAt_eq {α : Type*} [LinearOrder α] (x : List α) (h : Fin x.length) :
    skippedNumberAt x h =
      if smallIdx x h < equalIdx x h then -(skippedCountAt x h : ℤ)
      else (skippedCountAt x h : ℤ) := by
  rfl

/-- The absolute value of `skippedNumberAt x h` equals `skippedCountAt x h`. -/
theorem skippedNumberAt_natAbs {α : Type*} [LinearOrder α] (x : List α) (h : Fin x.length) :
    (skippedNumberAt x h).natAbs = skippedCountAt x h := by
  rw [skippedNumberAt_eq]
  split_ifs <;> simp

/-- `skippedCountAt x h` equals the cardinality of `{j < h | referentAt x j = h + 1}`. -/
theorem skippedCountAt_eq {α : Type*} [LinearOrder α] (x : List α) (h : Fin x.length) :
    skippedCountAt x h =
      (Finset.univ.filter fun j : Fin x.length =>
        j < h ∧ referentAt x j = ((h.val + 1 : ℕ) : ℤ)).card := by
  rfl

/-- `skippedNumberLiteralZeroAt x h` formula. -/
theorem skippedNumberLiteralZeroAt_eq {α : Type*} [LinearOrder α] (x : List α)
    (h : Fin x.length) :
    skippedNumberLiteralZeroAt x h =
      if smallIdx x h > equalIdx x h then (skippedCountAt x h : ℤ)
      else if smallIdx x h < equalIdx x h then -(skippedCountAt x h : ℤ)
      else 0 := by
  rfl

/-- `parentDistanceRL` definition equation. -/
theorem parentDistanceRL_eq {α : Type*} [LinearOrder α] (x : List α) :
    parentDistanceRL x = (parentDistance x.reverse).reverse := by
  rfl

/-- Canonical Parent-Distance representation `PD_F` of an abstract Cartesian Forest `F`. -/
def CartesianForest.parentDistance (F : CartesianForest) : List ℤ :=
  Papers.arxiv_2506_02704.parentDistance F.canonicalSeq

/-- Canonical Skipped-Number representation `SN_F` of an abstract Cartesian Forest `F`
(`main.tex:643`). -/
def CartesianForest.skippedNumber (F : CartesianForest) : List ℤ :=
  Papers.arxiv_2506_02704.skippedNumber F.canonicalSeq

/-- `CartesianForest.parentDistance` equals `parentDistance F.canonicalSeq`. -/
theorem CartesianForest.parentDistance_eq (F : CartesianForest) :
    F.parentDistance = Papers.arxiv_2506_02704.parentDistance F.canonicalSeq := by
  rfl

/-- `CartesianForest.skippedNumber` equals `skippedNumber F.canonicalSeq`. -/
theorem CartesianForest.skippedNumber_eq (F : CartesianForest) :
    F.skippedNumber = Papers.arxiv_2506_02704.skippedNumber F.canonicalSeq := by
  rfl

@[simp] theorem CartesianForest.length_parentDistance (F : CartesianForest) :
    F.parentDistance.length = F.numNodes := by
  simp [CartesianForest.parentDistance]

@[simp] theorem CartesianForest.length_skippedNumber (F : CartesianForest) :
    F.skippedNumber.length = F.numNodes := by
  simp [CartesianForest.skippedNumber]

/-! ### Section 3: Cartesian Forest Matching (`def:cfm`) -/

/-- The contiguous factor `x[i .. i + m - 1]` (0-based start `i`, length `m`). -/
def factor {α : Type*} (x : List α) (i m : ℕ) : List α :=
  (x.drop i).take m

/-- Length of `factor x i m` when `i + m ≤ x.length`. -/
theorem factor_length {α : Type*} {x : List α} {i m : ℕ} (h : i + m ≤ x.length) :
    (factor x i m).length = m := by
  simp only [factor, List.length_take, List.length_drop]
  omega

/-- Indexing into `factor x i m`. -/
theorem factor_getElem {α : Type*} (x : List α) (i m k : ℕ) (hk : k < (factor x i m).length) :
    (factor x i m)[k] =
      x[i + k]'(by simp only [factor, List.length_take, List.length_drop] at hk; omega) := by
  simp [factor]

/-- All 1-based starting positions `j ∈ {1, ..., n - m + 1}` where `t[j .. j + m - 1] ≈_CF p`
(`def:cfm`, `main.tex:391-394`). -/
def cfmOccurrences {α β : Type*} [LinearOrder α] [LinearOrder β]
    (p : List α) (t : List β) : List ℕ :=
  if p.length ≤ t.length then
    (List.range (t.length - p.length + 1)).filterMap fun j =>
      if cartesianForest (factor t j p.length) = cartesianForest p then some (j + 1) else none
  else []

/-- The total number of exact Cartesian Forest matches of `p` in `t` (`algo:meta`,
`main.tex:408`). -/
def cfmCount {α β : Type*} [LinearOrder α] [LinearOrder β]
    (p : List α) (t : List β) : ℕ :=
  (cfmOccurrences p t).length

/-- Explicit `filterMap` characterization of `cfmOccurrences p t` when `p.length ≤ t.length`. -/
theorem cfmOccurrences_of_le {α β : Type*} [LinearOrder α] [LinearOrder β]
    {p : List α} {t : List β} (hle : p.length ≤ t.length) :
    cfmOccurrences p t =
      (List.range (t.length - p.length + 1)).filterMap fun j =>
        if cartesianForest (factor t j p.length) = cartesianForest p then
          some (j + 1)
        else none := by
  simp only [cfmOccurrences, hle, ↓reduceIte]

/-- `cfmOccurrences p t` is empty when `t.length < p.length`. -/
theorem cfmOccurrences_of_gt {α β : Type*} [LinearOrder α] [LinearOrder β]
    {p : List α} {t : List β} (hgt : t.length < p.length) :
    cfmOccurrences p t = [] := by
  have hnot : ¬p.length ≤ t.length := by omega
  simp only [cfmOccurrences, hnot, ↓reduceIte]

/-- `cfmCount p t` equals `(cfmOccurrences p t).length`. -/
theorem cfmCount_eq_length {α β : Type*} [LinearOrder α] [LinearOrder β]
    (p : List α) (t : List β) :
    cfmCount p t = (cfmOccurrences p t).length := by rfl

/-- Membership characterization for `cfmOccurrences`. -/
theorem mem_cfmOccurrences_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (p : List α) (t : List β) (pos : ℕ) :
    pos ∈ cfmOccurrences p t ↔
      1 ≤ pos ∧ pos + p.length ≤ t.length + 1 ∧
      CartesianForestEquiv (factor t (pos - 1) p.length) p := by
  unfold cfmOccurrences CartesianForestEquiv
  by_cases hle : p.length ≤ t.length
  · simp only [hle, ↓reduceIte, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨j, hj, hif⟩
      split_ifs at hif with heq
      · cases hif
        exact ⟨by omega, by omega, by simpa using heq⟩
    · rintro ⟨h1, h2, heq⟩
      refine ⟨pos - 1, by omega, ?_⟩
      simp [heq, Nat.sub_add_cancel h1]
  · simp only [hle, ↓reduceIte, List.not_mem_nil, false_iff, not_and]
    intro h1 h2 _
    omega

end Papers.arxiv_2506_02704
