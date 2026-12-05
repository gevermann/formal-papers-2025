module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroto Fujimaru, Shunsuke Inenaga, "On the
   sensitivity of CDAWG-grammars", arXiv:2503.02415, https://arxiv.org/abs/2503.02415. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.List.Infix
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.TakeDrop

/-!
# Core Definitions for CDAWG and CDAWG-Grammar Sensitivity

This module defines the basic string-combinatorial objects, maximal substrings, maximal repeats,
compact directed acyclic word graphs (CDAWGs), single-character edit operations, crossing
occurrences, and the partition `Q, N₁, N₂, N₃, N₃A, N₃B` of `MR(T')` from Fujimaru and Inenaga,
*On the sensitivity of CDAWG-grammars* (`arXiv:2503.02415`).
-/

namespace Papers.arxiv_2503_02415

public section

variable {α : Type*}

/-! ## Substrings, Positions, and Maximality -/

/-- `OccursAt T x j` holds when `x` occurs in `T` starting at 0-indexed position `j`. -/
@[expose] def OccursAt (T x : List α) (j : ℕ) : Prop :=
  j + x.length ≤ T.length ∧ (T.drop j).take x.length = x

instance instDecidableOccursAt [DecidableEq α] (T x : List α) (j : ℕ) :
    Decidable (OccursAt T x j) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The set of 0-indexed starting positions `BegPos(x, T)` of `x` in `T`. -/
@[expose] def begPos [DecidableEq α] (T x : List α) : Finset ℕ :=
  (Finset.range (T.length + 1)).filter (OccursAt T x)

/-- The set of 0-indexed half-open ending positions `EndPos(x, T)` of `x` in `T`. -/
@[expose] def endPos [DecidableEq α] (T x : List α) : Finset ℕ :=
  (Finset.range (T.length + 1)).filter fun k => x.length ≤ k ∧ OccursAt T x (k - x.length)

/-- Computable finset of all substrings of `T`. -/
@[expose] def substrings [DecidableEq α] (T : List α) : Finset (List α) :=
  (Finset.range (T.length + 1) ×ˢ Finset.range (T.length + 1)).image fun p =>
    (T.drop p.1).take p.2

/-- The set of distinct characters occurring immediately to the left of `x` in `T`. -/
@[expose] def leftExts [DecidableEq α] (T x : List α) : Finset α :=
  T.toFinset.filter fun a => (a :: x) <:+: T

/-- The set of distinct characters occurring immediately to the right of `x` in `T`. -/
@[expose] def rightExts [DecidableEq α] (T x : List α) : Finset α :=
  T.toFinset.filter fun a => (x ++ [a]) <:+: T

/-- `LeftMax T x` holds when `x` is a left-maximal substring of `T`: either `x` has at least two
distinct left-extensions in `T`, or `x` is a prefix of `T`. -/
@[expose] def LeftMax [DecidableEq α] (T x : List α) : Prop :=
  x <:+: T ∧ (2 ≤ (leftExts T x).card ∨ x <+: T)

instance instDecidableLeftMax [DecidableEq α] (T x : List α) :
    Decidable (LeftMax T x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `RightMax T x` holds when `x` is a right-maximal substring of `T`: either `x` has at least two
distinct right-extensions in `T`, or `x` is a suffix of `T`. -/
@[expose] def RightMax [DecidableEq α] (T x : List α) : Prop :=
  x <:+: T ∧ (2 ≤ (rightExts T x).card ∨ x <:+ T)

instance instDecidableRightMax [DecidableEq α] (T x : List α) :
    Decidable (RightMax T x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `Maximal T x` holds when `x ∈ M(T) = LeftM(T) ∩ RightM(T)`. -/
@[expose] def Maximal [DecidableEq α] (T x : List α) : Prop :=
  LeftMax T x ∧ RightMax T x

instance instDecidableMaximal [DecidableEq α] (T x : List α) :
    Decidable (Maximal T x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `MaximalRepeat T x` holds when `x ∈ MR(T) = M(T) \ {T}`. -/
@[expose] def MaximalRepeat [DecidableEq α] (T x : List α) : Prop :=
  Maximal T x ∧ x ≠ T

instance instDecidableMaximalRepeat [DecidableEq α] (T x : List α) :
    Decidable (MaximalRepeat T x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `LeftM(T)` as a finite set. -/
@[expose] def leftMaxSet [DecidableEq α] (T : List α) : Finset (List α) :=
  (substrings T).filter (LeftMax T)

/-- `RightM(T)` as a finite set. -/
@[expose] def rightMaxSet [DecidableEq α] (T : List α) : Finset (List α) :=
  (substrings T).filter (RightMax T)

/-- `M(T)` as a finite set. -/
@[expose] def maximalSet [DecidableEq α] (T : List α) : Finset (List α) :=
  (substrings T).filter (Maximal T)

/-- `MR(T)` as a finite set. -/
@[expose] def maximalRepeatSet [DecidableEq α] (T : List α) : Finset (List α) :=
  (maximalSet T).erase T

/-- `HasUniqueEndMarker T endMarker` means `T = w ++ [endMarker]` with `w` nonempty and
`endMarker ∉ w`, corresponding to a nonempty string terminated by a unique end-marker `$`. -/
@[expose] def HasUniqueEndMarker (T : List α) (endMarker : α) : Prop :=
  ∃ w : List α, w ≠ [] ∧ endMarker ∉ w ∧ T = w ++ [endMarker]

/-! ## Right- and Left-Representatives (`rexp` and `lexp`) -/

private theorem exists_rightMax_ext_length [DecidableEq α] (T x : List α) (j : ℕ)
    (hj : OccursAt T x j) :
    ∃ l, x.length ≤ l ∧ l ≤ T.length - j ∧ RightMax T ((T.drop j).take l) := by
  refine ⟨T.length - j, by have := hj.1; omega, le_rfl, ?_⟩
  have htake : (T.drop j).take (T.length - j) = T.drop j := by
    rw [List.take_of_length_le]; simp
  rw [htake]
  exact ⟨(List.drop_suffix j T).isInfix, Or.inr (List.drop_suffix j T)⟩

/-- Right-representative `rexp_T(x)`: the shortest right-maximal substring of `T` having `x` as a
prefix (returns `x` if `x` is not a substring of `T`). -/
@[expose] def rexp [DecidableEq α] (T x : List α) : List α :=
  if h : (begPos T x).Nonempty then
    let j := (begPos T x).min' h
    let lens := (Finset.Icc x.length (T.length - j)).filter fun l =>
      RightMax T ((T.drop j).take l)
    if hl : lens.Nonempty then
      (T.drop j).take (lens.min' hl)
    else x
  else x

private theorem exists_leftMax_ext_length [DecidableEq α] (T x : List α) (k : ℕ)
    (hklen : x.length ≤ k) (_hk : OccursAt T x (k - x.length)) :
    ∃ l, x.length ≤ l ∧ l ≤ k ∧ LeftMax T ((T.drop (k - l)).take l) := by
  refine ⟨k, hklen, le_rfl, ?_⟩
  simp only [Nat.sub_self, List.drop_zero]
  exact ⟨(List.take_prefix k T).isInfix, Or.inr (List.take_prefix k T)⟩

/-- Left-representative `lexp_T(x)`: the shortest left-maximal substring of `T` having `x` as a
suffix (returns `x` if `x` is not a substring of `T`). -/
@[expose] def lexp [DecidableEq α] (T x : List α) : List α :=
  if h : (endPos T x).Nonempty then
    let k := (endPos T x).min' h
    let lens := (Finset.Icc x.length k).filter fun l =>
      LeftMax T ((T.drop (k - l)).take l)
    if hl : lens.Nonempty then
      (T.drop (k - lens.min' hl)).take (lens.min' hl)
    else x
  else x

/-! ## CDAWG Structure and Quantities -/

/-- The out-degree `d_T(x)` of a node `x` in `CDAWG(T)`, equal to the number of distinct
right-extensions of `x` in `T`. -/
@[expose] def outDeg [DecidableEq α] (T x : List α) : ℕ :=
  (rightExts T x).card

/-- The edge set `E_T` of `CDAWG(T)`, indexed faithfully (including parallel edges with distinct
initial characters) by pairs `(u, a)` where `u ∈ MR(T)` and `u ++ [a]` is a substring of `T`. -/
@[expose] def cdawgEdges [DecidableEq α] (T : List α) : Finset (List α × α) :=
  ((maximalRepeatSet T).product T.toFinset).filter fun e => (e.1 ++ [e.2]) <:+: T

/-- The target node `lexp_T(rexp_T(u ++ [a]))` of a CDAWG edge `(u, a)`. -/
@[expose] def edgeTarget [DecidableEq α] (T : List α) (u : List α) (a : α) : List α :=
  lexp T (rexp T (u ++ [a]))

/-- The edge label `β` of a CDAWG edge `(u, a)`, so that `u ++ β = rexp_T(u ++ [a])`. -/
@[expose] def edgeLabel [DecidableEq α] (T : List α) (u : List α) (a : α) : List α :=
  (rexp T (u ++ [a])).drop u.length

/-- The size `e(T) = |E_T|` of `CDAWG(T)`. -/
@[expose] def cdawgSize [DecidableEq α] (T : List α) : ℕ :=
  (cdawgEdges T).card

/-- The set of incoming CDAWG edges to node `v`. -/
@[expose] def inEdges [DecidableEq α] (T v : List α) : Finset (List α × α) :=
  (cdawgEdges T).filter fun e => edgeTarget T e.1 e.2 = v

/-- The set `I_T(v)` of parent nodes of `v` in `CDAWG(T)`. -/
@[expose] def parents [DecidableEq α] (T v : List α) : Finset (List α) :=
  (inEdges T v).image Prod.fst

/-- The in-degree of node `v` in `CDAWG(T)` (counting parallel edges with multiplicity). -/
@[expose] def inDeg [DecidableEq α] (T v : List α) : ℕ :=
  (inEdges T v).card

/-- The set of nodes of `CDAWG(T)` having in-degree exactly 1. -/
@[expose] def inDegOneSet [DecidableEq α] (T : List α) : Finset (List α) :=
  (maximalSet T).filter fun v => inDeg T v = 1

/-- The number `v^(1)(T)` of nodes in `CDAWG(T)` with in-degree 1. -/
@[expose] def inDegOneCount [DecidableEq α] (T : List α) : ℕ :=
  (inDegOneSet T).card

/-! ## Single-Character Edits, Crossing Occurrences, and `MR(T')` Partition -/

/-- The three kinds of single-character edit operations on strings. -/
inductive EditKind (α : Type*) where
  | ins (c : α)
  | del (a : α)
  | sub (a c : α)
  deriving @[expose] DecidableEq

/-- A single-character edit operation between two strings `orig` and `edited` both terminated by
the same unique end-marker `endMarker` and having length at least 2. -/
@[ext]
structure SingleEdit (α : Type*) where
  /-- Prefix strictly before the edit position. -/
  left : List α
  /-- Suffix strictly after the edit position (terminated by `endMarker`). -/
  right : List α
  /-- Whether the edit is an insertion, deletion, or substitution. -/
  kind : EditKind α
  /-- The unique end-marker character `$`. -/
  endMarker : α
  /-- `right` is nonempty (at least `[endMarker]`). -/
  right_nonempty : right ≠ []
  /-- `right` terminates with `endMarker`. -/
  endMarker_at_end : right.getLast right_nonempty = endMarker
  /-- `endMarker` does not appear in `left`. -/
  endMarker_not_mem_left : endMarker ∉ left
  /-- `endMarker` does not appear before the last position of `right`. -/
  endMarker_not_mem_right_init : endMarker ∉ right.dropLast
  /-- Validity of the edit characters and length `≥ 2` on both strings. -/
  kind_valid : match kind with
    | .ins c => c ≠ endMarker ∧ left ++ right ≠ [endMarker]
    | .del a => a ≠ endMarker ∧ left ++ right ≠ [endMarker]
    | .sub a c => a ≠ c ∧ a ≠ endMarker ∧ c ≠ endMarker

namespace SingleEdit

/-- The original string `T` before the edit. -/
@[expose] def orig (e : SingleEdit α) : List α :=
  match e.kind with
  | .ins _ => e.left ++ e.right
  | .del a => e.left ++ a :: e.right
  | .sub a _ => e.left ++ a :: e.right

/-- The edited string `T'` after the edit. -/
@[expose] def edited (e : SingleEdit α) : List α :=
  match e.kind with
  | .ins c => e.left ++ c :: e.right
  | .del _ => e.left ++ e.right
  | .sub _ c => e.left ++ c :: e.right

/-- The 0-indexed edit start boundary `p = |left|`. -/
@[expose] def p (e : SingleEdit α) : ℕ := e.left.length

/-- The 0-indexed boundary in `orig` where `right` begins. -/
@[expose] def q (e : SingleEdit α) : ℕ :=
  match e.kind with
  | .ins _ => e.left.length
  | .del _ => e.left.length + 1
  | .sub _ _ => e.left.length + 1

/-- The 0-indexed boundary in `edited` where `right` begins. -/
@[expose] def qp (e : SingleEdit α) : ℕ :=
  match e.kind with
  | .ins _ => e.left.length + 1
  | .del _ => e.left.length
  | .sub _ _ => e.left.length + 1

/-- Unified crossing-occurrence predicate for a 0-indexed half-open interval `[j, k)` in `T'`:
matches Definition 1 of `main.tex` (touching from left, containing, or touching from right)
across insertion, deletion, and substitution. -/
@[expose] def IsCrossing (e : SingleEdit α) (j k : ℕ) : Prop :=
  j ≤ e.qp ∧ e.p ≤ k

instance instDecidableIsCrossing (e : SingleEdit α) (j k : ℕ) :
    Decidable (e.IsCrossing j k) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Crossing starting positions of `x` in `T'`. -/
@[expose] def crossingBegPos [DecidableEq α] (e : SingleEdit α) (x : List α) : Finset ℕ :=
  (begPos e.edited x).filter fun j => e.IsCrossing j (j + x.length)

/-- Right-extensions of `x` occurring at crossing occurrences of `x` in `T'`. -/
@[expose] def crossingRightExts [DecidableEq α] (e : SingleEdit α) (x : List α) : Finset α :=
  (rightExts e.edited x).filter fun a =>
    ∃ j ∈ e.crossingBegPos x, OccursAt e.edited (x ++ [a]) j

/-- Strictly-right-of-edit suffix `S(j, k) = T'[qp .. k)` (empty if `k ≤ qp`). -/
@[expose] def rightPart (e : SingleEdit α) (k : ℕ) : List α :=
  (e.edited.drop e.qp).take (k - e.qp)

/-- Strictly-left-of-edit prefix `P(j) = T'[j .. p)` (empty if `p ≤ j`). -/
@[expose] def leftPart (e : SingleEdit α) (j : ℕ) : List α :=
  (e.edited.drop j).take (e.p - j)

/-- `N = (M(T') \ M(T)) \ {T'} = MR(T') \ MR(T)`. -/
@[expose] def N [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  maximalRepeatSet e.edited \ maximalSet e.orig

/-- `Q = MR(T') \ N = MR(T') ∩ MR(T)`. -/
@[expose] def Q [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  maximalRepeatSet e.edited ∩ maximalRepeatSet e.orig

/-- `N₁ = N ∩ RightM(T)`. -/
@[expose] def N1 [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  e.N.filter (RightMax e.orig)

/-- `N₂ = N ∩ LeftM(T)`. -/
@[expose] def N2 [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  e.N.filter (LeftMax e.orig)

/-- `N₃ = N \ (N₁ ∪ N₂)`. -/
@[expose] def N3 [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  e.N \ (e.N1 ∪ e.N2)

/-- `N₃B`: elements of `N₃` whose right-extensions in `T'` all occur at crossing occurrences. -/
@[expose] def N3B [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  e.N3.filter fun x => rightExts e.edited x ⊆ e.crossingRightExts x

/-- `N₃A = N₃ \ N₃B`: elements of `N₃` with a right-extension occurring only at non-crossing
occurrences. -/
@[expose] def N3A [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  e.N3 \ e.N3B

/-- `Q₁`: elements of `Q` acquiring at least one new right-extension (`xa ∉ Substr(T)`). -/
@[expose] def Q1 [DecidableEq α] (e : SingleEdit α) : Finset (List α) :=
  e.Q.filter fun x => ∃ a ∈ rightExts e.edited x, ¬ (x ++ [a]) <:+: e.orig

end SingleEdit

/-! ## Fundamental Semantic API Lemmas -/

theorem occursAt_iff {T x : List α} {j : ℕ} :
    OccursAt T x j ↔ j + x.length ≤ T.length ∧ (T.drop j).take x.length = x := Iff.rfl

theorem rightMax_iff [DecidableEq α] {T x : List α} :
    RightMax T x ↔ x <:+: T ∧ (2 ≤ (rightExts T x).card ∨ x <:+ T) := Iff.rfl

theorem maximalRepeat_iff [DecidableEq α] {T x : List α} :
    MaximalRepeat T x ↔ Maximal T x ∧ x ≠ T := Iff.rfl

theorem outDeg_eq_card [DecidableEq α] (T x : List α) :
    outDeg T x = (rightExts T x).card := rfl

theorem cdawgEdges_eq_filter [DecidableEq α] (T : List α) :
    cdawgEdges T =
      ((maximalRepeatSet T).product T.toFinset).filter fun e => (e.1 ++ [e.2]) <:+: T := rfl

theorem edgeTarget_eq [DecidableEq α] (T u : List α) (a : α) :
    edgeTarget T u a = lexp T (rexp T (u ++ [a])) := rfl

theorem cdawgSize_eq_card [DecidableEq α] (T : List α) :
    cdawgSize T = (cdawgEdges T).card := rfl

theorem inEdges_eq_filter [DecidableEq α] (T v : List α) :
    inEdges T v = (cdawgEdges T).filter fun e => edgeTarget T e.1 e.2 = v := rfl

theorem inDeg_eq_card [DecidableEq α] (T v : List α) :
    inDeg T v = (inEdges T v).card := rfl

theorem inDegOneSet_eq_filter [DecidableEq α] (T : List α) :
    inDegOneSet T = (maximalSet T).filter fun v => inDeg T v = 1 := rfl

theorem mem_inDegOneSet [DecidableEq α] {T v : List α} :
    v ∈ inDegOneSet T ↔ v ∈ maximalSet T ∧ inDeg T v = 1 := Finset.mem_filter

theorem inDegOneCount_eq_card [DecidableEq α] (T : List α) :
    inDegOneCount T = (inDegOneSet T).card := rfl

theorem occursAt_iff_exists {T x : List α} {j : ℕ} :
    OccursAt T x j ↔ ∃ u v : List α, T = u ++ x ++ v ∧ u.length = j := by
  constructor
  · rintro ⟨hle, htake⟩
    refine ⟨T.take j, T.drop (j + x.length), ?_, List.length_take_of_le (by omega)⟩
    have h2 : T.drop j = x ++ T.drop (j + x.length) := by
      calc
        T.drop j = (T.drop j).take x.length ++ (T.drop j).drop x.length :=
          (List.take_append_drop _ _).symm
        _ = x ++ T.drop (j + x.length) := by rw [htake, List.drop_drop]
    calc
      T = T.take j ++ T.drop j := (List.take_append_drop j T).symm
      _ = T.take j ++ x ++ T.drop (j + x.length) := by rw [h2, List.append_assoc]
  · rintro ⟨u, v, rfl, rfl⟩
    refine ⟨by simp, ?_⟩
    rw [List.append_assoc, List.drop_left, List.take_left]

theorem infix_iff_exists_occursAt {T x : List α} :
    x <:+: T ↔ ∃ j, OccursAt T x j := by
  constructor
  · rintro ⟨u, v, h⟩
    exact ⟨u.length, occursAt_iff_exists.mpr ⟨u, v, h.symm, rfl⟩⟩
  · rintro ⟨j, hj⟩
    rcases occursAt_iff_exists.mp hj with ⟨u, v, hT, _⟩
    exact ⟨u, v, hT.symm⟩

theorem mem_begPos [DecidableEq α] {T x : List α} {j : ℕ} :
    j ∈ begPos T x ↔ OccursAt T x j := by
  simp only [begPos, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro h
  have := h.1
  omega

theorem mem_endPos [DecidableEq α] {T x : List α} {k : ℕ} :
    k ∈ endPos T x ↔ x.length ≤ k ∧ OccursAt T x (k - x.length) := by
  simp only [endPos, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨h1, h2⟩
  have := h2.1
  omega

theorem begPos_nonempty_iff [DecidableEq α] {T x : List α} :
    (begPos T x).Nonempty ↔ x <:+: T := by
  rw [Finset.Nonempty, infix_iff_exists_occursAt]
  simp [mem_begPos]

theorem endPos_nonempty_iff [DecidableEq α] {T x : List α} :
    (endPos T x).Nonempty ↔ x <:+: T := by
  rw [Finset.Nonempty, infix_iff_exists_occursAt]
  constructor
  · rintro ⟨k, hk⟩
    rw [mem_endPos] at hk
    exact ⟨k - x.length, hk.2⟩
  · rintro ⟨j, hj⟩
    refine ⟨j + x.length, mem_endPos.mpr ⟨Nat.le_add_left _ _, ?_⟩⟩
    simpa [Nat.add_sub_cancel] using hj

theorem mem_substrings [DecidableEq α] {T x : List α} :
    x ∈ substrings T ↔ x <:+: T := by
  simp only [substrings, Finset.mem_image, Prod.exists, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨j, l, ⟨_, _⟩, rfl⟩
    exact (List.take_prefix l (T.drop j)).isInfix.trans (List.drop_suffix j T).isInfix
  · intro hx
    rcases infix_iff_exists_occursAt.mp hx with ⟨j, hle, htake⟩
    exact ⟨j, x.length, ⟨by omega, by omega⟩, htake⟩

theorem mem_leftExts [DecidableEq α] {T x : List α} {a : α} :
    a ∈ leftExts T x ↔ (a :: x) <:+: T := by
  simp only [leftExts, Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
  intro h
  exact h.subset List.mem_cons_self

theorem mem_rightExts [DecidableEq α] {T x : List α} {a : α} :
    a ∈ rightExts T x ↔ (x ++ [a]) <:+: T := by
  simp only [rightExts, Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
  intro h
  exact h.subset (by simp)

theorem two_le_card_leftExts_iff [DecidableEq α] {T x : List α} :
    2 ≤ (leftExts T x).card ↔ ∃ a b : α, a ≠ b ∧ (a :: x) <:+: T ∧ (b :: x) <:+: T := by
  have hlt : 2 ≤ (leftExts T x).card ↔ 1 < (leftExts T x).card := Nat.succ_le_iff
  rw [hlt, Finset.one_lt_card]
  simp only [mem_leftExts]
  tauto

theorem two_le_card_rightExts_iff [DecidableEq α] {T x : List α} :
    2 ≤ (rightExts T x).card ↔ ∃ a b : α, a ≠ b ∧ (x ++ [a]) <:+: T ∧ (x ++ [b]) <:+: T := by
  have hlt : 2 ≤ (rightExts T x).card ↔ 1 < (rightExts T x).card := Nat.succ_le_iff
  rw [hlt, Finset.one_lt_card]
  simp only [mem_rightExts]
  tauto

theorem mem_leftMaxSet [DecidableEq α] {T x : List α} :
    x ∈ leftMaxSet T ↔ LeftMax T x := by
  simp only [leftMaxSet, Finset.mem_filter, mem_substrings]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem mem_rightMaxSet [DecidableEq α] {T x : List α} :
    x ∈ rightMaxSet T ↔ RightMax T x := by
  simp only [rightMaxSet, Finset.mem_filter, mem_substrings]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem mem_maximalSet [DecidableEq α] {T x : List α} :
    x ∈ maximalSet T ↔ Maximal T x := by
  simp only [maximalSet, Finset.mem_filter, mem_substrings]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

theorem mem_maximalRepeatSet [DecidableEq α] {T x : List α} :
    x ∈ maximalRepeatSet T ↔ MaximalRepeat T x := by
  simp [maximalRepeatSet, mem_maximalSet, MaximalRepeat, and_comm]

theorem occursAt_prefix {T x y : List α} {j : ℕ}
    (hpre : x <+: y) (hy : OccursAt T y j) : OccursAt T x j := by
  rcases hpre with ⟨t, rfl⟩
  rcases occursAt_iff_exists.mp hy with ⟨u, v, hT, hu⟩
  exact occursAt_iff_exists.mpr ⟨u, t ++ v, by simpa [List.append_assoc] using hT, hu⟩

theorem occursAt_suffix {T x y : List α} {j : ℕ}
    (hsuf : x <:+ y) (hy : OccursAt T y j) :
    OccursAt T x (j + (y.length - x.length)) := by
  rcases hsuf with ⟨s, rfl⟩
  rcases occursAt_iff_exists.mp hy with ⟨u, v, hT, hu⟩
  refine occursAt_iff_exists.mpr ⟨u ++ s, v, ?_, ?_⟩
  · simpa [List.append_assoc] using hT
  · simp [hu, Nat.add_sub_cancel]

theorem occursAt_take {T x : List α} {j l : ℕ} (hx : OccursAt T x j) :
    OccursAt T (x.take l) j :=
  occursAt_prefix (List.take_prefix l x) hx

theorem occursAt_append_singleton_iff {T x : List α} {a : α} {j : ℕ} :
    OccursAt T (x ++ [a]) j ↔
      OccursAt T x j ∧ ∃ h : j + x.length < T.length, T[j + x.length]'h = a := by
  constructor
  · intro h
    rcases occursAt_iff_exists.mp h with ⟨u, v, hT, hu⟩
    have hx : OccursAt T x j :=
      occursAt_iff_exists.mpr ⟨u, a :: v, by simpa [List.append_assoc] using hT, hu⟩
    have hlt : j + x.length < T.length := by
      have := h.1; simp at this; omega
    refine ⟨hx, hlt, ?_⟩
    subst hT hu
    simp [List.append_assoc]
  · rintro ⟨hx, hlt, hget⟩
    rcases occursAt_iff_exists.mp hx with ⟨u, v, hT, hu⟩
    cases v with
    | nil =>
      have : T.length = j + x.length := by rw [hT]; simp [hu]
      omega
    | cons b v' =>
      have hba : b = a := by
        have h1 : T[j + x.length]'hlt = b := by
          subst hT hu; simp [List.append_assoc]
        exact h1.symm.trans hget
      subst hba
      exact occursAt_iff_exists.mpr ⟨u, v', by simpa [List.append_assoc] using hT, hu⟩

theorem occursAt_cons_iff {T x : List α} {a : α} {j : ℕ} :
    OccursAt T (a :: x) j ↔
      OccursAt T x (j + 1) ∧ ∃ h : j < T.length, T[j]'h = a := by
  constructor
  · intro h
    rcases occursAt_iff_exists.mp h with ⟨u, v, hT, hu⟩
    have hx : OccursAt T x (j + 1) :=
      occursAt_iff_exists.mpr ⟨u ++ [a], v, by simpa [List.append_assoc] using hT, by simp [hu]⟩
    have hlt : j < T.length := by
      have := h.1; simp at this; omega
    refine ⟨hx, hlt, ?_⟩
    subst hT hu
    simp [List.append_assoc]
  · rintro ⟨hx, hlt, hget⟩
    rcases occursAt_iff_exists.mp hx with ⟨u, v, hT, hu⟩
    have hne : u ≠ [] := by intro h0; rw [h0] at hu; simp at hu
    set b := u.getLast hne
    set u0 := u.dropLast
    have hdrop : u = u0 ++ [b] := (List.dropLast_append_getLast hne).symm
    have hlen_dl : u0.length = j := by simp [u0, hu]
    have hT' : T = u0 ++ b :: (x ++ v) := by
      rw [hT, hdrop]; simp [List.append_assoc]
    have hlast : b = a := by
      have h1 : T[j]'hlt = b := by
        subst hT'
        simp [hlen_dl]
      exact h1.symm.trans hget
    refine occursAt_iff_exists.mpr ⟨u0, v, ?_, hlen_dl⟩
    rw [hT', hlast]
    simp [List.append_assoc]

theorem begPos_subset_of_prefix [DecidableEq α] {T x y : List α} (h : x <+: y) :
    begPos T y ⊆ begPos T x := by
  intro j hj
  exact mem_begPos.mpr (occursAt_prefix h (mem_begPos.mp hj))

theorem endPos_subset_of_suffix [DecidableEq α] {T x y : List α} (h : x <:+ y) :
    endPos T y ⊆ endPos T x := by
  intro k hk
  rw [mem_endPos] at hk ⊢
  have hle : x.length ≤ y.length := h.length_le
  refine ⟨le_trans hle hk.1, ?_⟩
  have h1 := occursAt_suffix h hk.2
  have heq : k - y.length + (y.length - x.length) = k - x.length := by omega
  rwa [heq] at h1

theorem leftMax_prefix [DecidableEq α] {T x y : List α} (hpre : x <+: y) (hy : LeftMax T y) :
    LeftMax T x := by
  refine ⟨hpre.isInfix.trans hy.1, ?_⟩
  rcases hy.2 with h2 | hp
  · left
    rw [two_le_card_leftExts_iff] at h2 ⊢
    rcases h2 with ⟨a, b, hab, ha, hb⟩
    refine ⟨a, b, hab, ?_, ?_⟩
    · exact (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩).isInfix.trans ha
    · exact (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩).isInfix.trans hb
  · exact Or.inr (hpre.trans hp)

theorem rightMax_suffix [DecidableEq α] {T x y : List α} (hsuf : x <:+ y) (hy : RightMax T y) :
    RightMax T x := by
  refine ⟨hsuf.isInfix.trans hy.1, ?_⟩
  rcases hy.2 with h2 | hs
  · left
    rw [two_le_card_rightExts_iff] at h2 ⊢
    rcases h2 with ⟨a, b, hab, ha, hb⟩
    rcases hsuf with ⟨s, rfl⟩
    refine ⟨a, b, hab, ?_, ?_⟩
    · have h1 : x ++ [a] <:+ (s ++ x) ++ [a] := ⟨s, by rw [List.append_assoc]⟩
      exact h1.isInfix.trans ha
    · have h2 : x ++ [b] <:+ (s ++ x) ++ [b] := ⟨s, by rw [List.append_assoc]⟩
      exact h2.isInfix.trans hb
  · exact Or.inr (hsuf.trans hs)

theorem rightMax_nil [DecidableEq α] (T : List α) : RightMax T [] :=
  ⟨List.nil_infix, Or.inr List.nil_suffix⟩

theorem leftMax_nil [DecidableEq α] (T : List α) : LeftMax T [] :=
  ⟨List.nil_infix, Or.inr List.nil_prefix⟩

theorem maximal_nil [DecidableEq α] (T : List α) : Maximal T [] :=
  ⟨leftMax_nil T, rightMax_nil T⟩

theorem maximal_self [DecidableEq α] (T : List α) : Maximal T T :=
  ⟨⟨List.infix_refl T, Or.inr (List.prefix_refl T)⟩,
   ⟨List.infix_refl T, Or.inr (List.suffix_refl T)⟩⟩

theorem maximalRepeat_nil [DecidableEq α] {T : List α} (hT : T ≠ []) :
    MaximalRepeat T [] :=
  ⟨maximal_nil T, hT.symm⟩

/-! ## Exact Specification of `rexp` and `lexp` -/

private theorem begPos_step_of_not_rightMax [DecidableEq α] {T u : List α} {a : α}
    (hrm : ¬ RightMax T u) (hua : (u ++ [a]) <:+: T) :
    begPos T (u ++ [a]) = begPos T u := by
  apply Finset.Subset.antisymm (begPos_subset_of_prefix (List.prefix_append u [a]))
  intro j hj
  rw [mem_begPos] at hj ⊢
  have hu_in : u <:+: T := infix_iff_exists_occursAt.mpr ⟨j, hj⟩
  have hlt : j + u.length < T.length := by
    by_contra hge
    have heq : j + u.length = T.length := by have := hj.1; omega
    apply hrm
    refine ⟨hu_in, Or.inr ?_⟩
    rcases occursAt_iff_exists.mp hj with ⟨p, v, hT, hp⟩
    have hlenT : T.length = p.length + u.length + v.length := by rw [hT]; simp; omega
    have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hv
    exact ⟨p, by simpa using hT.symm⟩
  have hb_in : (u ++ [T[j + u.length]'hlt]) <:+: T :=
    infix_iff_exists_occursAt.mpr ⟨j, occursAt_append_singleton_iff.mpr ⟨hj, hlt, rfl⟩⟩
  have heq_char : T[j + u.length]'hlt = a := by
    by_contra hne
    apply hrm
    exact ⟨hu_in, Or.inl (two_le_card_rightExts_iff.mpr ⟨_, a, hne, hb_in, hua⟩)⟩
  exact occursAt_append_singleton_iff.mpr ⟨hj, hlt, heq_char⟩

private theorem endPos_step_of_not_leftMax [DecidableEq α] {T u : List α} {a : α}
    (hlm : ¬ LeftMax T u) (hau : (a :: u) <:+: T) :
    endPos T (a :: u) = endPos T u := by
  apply Finset.Subset.antisymm (endPos_subset_of_suffix (List.suffix_cons a u))
  intro k hk
  rw [mem_endPos] at hk ⊢
  have hu_in : u <:+: T := infix_iff_exists_occursAt.mpr ⟨k - u.length, hk.2⟩
  have hpos : 0 < k - u.length := by
    by_contra h0
    have hz : k - u.length = 0 := by omega
    apply hlm
    refine ⟨hu_in, Or.inr ?_⟩
    rcases occursAt_iff_exists.mp hk.2 with ⟨p, v, hT, hp⟩
    have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hp0
    exact ⟨v, by simpa using hT.symm⟩
  have hlt : k - u.length - 1 < T.length := by have := hk.2.1; omega
  have hsub : k - (a :: u).length = k - u.length - 1 := by simp; omega
  have hplus : k - u.length - 1 + 1 = k - u.length := by omega
  have hb_in : (T[k - u.length - 1]'hlt :: u) <:+: T :=
    infix_iff_exists_occursAt.mpr
      ⟨k - u.length - 1, occursAt_cons_iff.mpr ⟨hplus.symm ▸ hk.2, hlt, rfl⟩⟩
  have heq_char : T[k - u.length - 1]'hlt = a := by
    by_contra hne
    apply hlm
    exact ⟨hu_in, Or.inl (two_le_card_leftExts_iff.mpr ⟨_, a, hne, hb_in, hau⟩)⟩
  refine ⟨by simp; omega, ?_⟩
  rw [hsub]
  exact occursAt_cons_iff.mpr ⟨hplus.symm ▸ hk.2, hlt, heq_char⟩

/-- Complete specification of `rexp T x` for any substring `x` of `T`. -/
theorem rexp_spec [DecidableEq α] {T x : List α} (hx : x <:+: T) :
    x <+: rexp T x ∧ RightMax T (rexp T x) ∧ begPos T (rexp T x) = begPos T x := by
  have hne : (begPos T x).Nonempty := begPos_nonempty_iff.mpr hx
  set j := (begPos T x).min' hne
  have hj : OccursAt T x j := mem_begPos.mp (Finset.min'_mem _ hne)
  set lens := (Finset.Icc x.length (T.length - j)).filter fun l => RightMax T ((T.drop j).take l)
  have hne_l : lens.Nonempty := by
    rcases exists_rightMax_ext_length T x j hj with ⟨l, hl1, hl2, hrm⟩
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl1, hl2⟩, hrm⟩⟩
  set l0 := lens.min' hne_l
  have hl0_mem : l0 ∈ lens := Finset.min'_mem lens hne_l
  have hl0_bounds : x.length ≤ l0 ∧ l0 ≤ T.length - j :=
    Finset.mem_Icc.mp (Finset.mem_filter.mp hl0_mem).1
  have hl0_rm : RightMax T ((T.drop j).take l0) := (Finset.mem_filter.mp hl0_mem).2
  have hrexp_eq : rexp T x = (T.drop j).take l0 := by
    simp only [rexp, hne, ↓reduceDIte, j, lens, hne_l, l0]
  rw [hrexp_eq]
  have hpre : x <+: (T.drop j).take l0 := by
    have h1 : (T.drop j).take x.length <+: (T.drop j).take l0 :=
      List.take_prefix_take_left (l := T.drop j) hl0_bounds.1
    rwa [hj.2] at h1
  refine ⟨hpre, hl0_rm, ?_⟩
  suffices ∀ d, x.length + d ≤ l0 → begPos T ((T.drop j).take (x.length + d)) = begPos T x by
    have := this (l0 - x.length) (by omega)
    rwa [Nat.add_sub_cancel' hl0_bounds.1] at this
  intro d
  induction d with
  | zero => intro _; simp [hj.2]
  | succ d ih =>
    intro hle
    have hnot_rm : ¬ RightMax T ((T.drop j).take (x.length + d)) := by
      intro hrm
      have hmem : x.length + d ∈ lens :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hrm⟩
      have := Finset.min'_le lens _ hmem
      omega
    have hidx : j + (x.length + d) < T.length := by omega
    have hstep : (T.drop j).take (x.length + (d + 1)) =
        (T.drop j).take (x.length + d) ++ [T[j + (x.length + d)]'hidx] := by
      have h1 : x.length + (d + 1) = (x.length + d) + 1 := by omega
      rw [h1, List.take_add_one]
      have hlt_drop : x.length + d < (T.drop j).length := by simp; omega
      simp [List.getElem?_eq_getElem hlt_drop]
    have hsub : ((T.drop j).take (x.length + d) ++ [T[j + (x.length + d)]'hidx]) <:+: T := by
      rw [← hstep]
      exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix j T).isInfix
    rw [hstep, begPos_step_of_not_rightMax hnot_rm hsub, ih (by omega)]

/-- Complete specification of `lexp T x` for any substring `x` of `T`. -/
theorem lexp_spec [DecidableEq α] {T x : List α} (hx : x <:+: T) :
    x <:+ lexp T x ∧ LeftMax T (lexp T x) ∧ endPos T (lexp T x) = endPos T x := by
  have hne : (endPos T x).Nonempty := endPos_nonempty_iff.mpr hx
  set k := (endPos T x).min' hne
  have hk := mem_endPos.mp (Finset.min'_mem _ hne)
  set lens := (Finset.Icc x.length k).filter fun l => LeftMax T ((T.drop (k - l)).take l)
  have hne_l : lens.Nonempty := by
    rcases exists_leftMax_ext_length T x k hk.1 hk.2 with ⟨l, hl1, hl2, hlm⟩
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl1, hl2⟩, hlm⟩⟩
  set l0 := lens.min' hne_l
  have hl0_mem : l0 ∈ lens := Finset.min'_mem lens hne_l
  have hl0_bounds : x.length ≤ l0 ∧ l0 ≤ k :=
    Finset.mem_Icc.mp (Finset.mem_filter.mp hl0_mem).1
  have hl0_lm : LeftMax T ((T.drop (k - l0)).take l0) := (Finset.mem_filter.mp hl0_mem).2
  have hlexp_eq : lexp T x = (T.drop (k - l0)).take l0 := by
    simp only [lexp, hne, ↓reduceDIte, k, lens, hne_l, l0]
  rw [hlexp_eq]
  have hk_le : k ≤ T.length := by have := hk.2.1; omega
  have hsuf : x <:+ (T.drop (k - l0)).take l0 := by
    refine ⟨(T.drop (k - l0)).take (l0 - x.length), ?_⟩
    have hsplit : (T.drop (k - l0)).take ((l0 - x.length) + x.length) =
        (T.drop (k - l0)).take (l0 - x.length) ++
          ((T.drop (k - l0)).drop (l0 - x.length)).take x.length := List.take_add
    rw [Nat.sub_add_cancel hl0_bounds.1] at hsplit
    rw [hsplit, List.drop_drop]
    have heq : k - l0 + (l0 - x.length) = k - x.length := by omega
    rw [heq, hk.2.2]
  refine ⟨hsuf, hl0_lm, ?_⟩
  suffices ∀ d, x.length + d ≤ l0 →
      endPos T ((T.drop (k - (x.length + d))).take (x.length + d)) = endPos T x by
    have := this (l0 - x.length) (by omega)
    rwa [Nat.add_sub_cancel' hl0_bounds.1] at this
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.add_zero]
    rw [hk.2.2]
  | succ d ih =>
    intro hle
    have hnot_lm : ¬ LeftMax T ((T.drop (k - (x.length + d))).take (x.length + d)) := by
      intro hlm
      have hmem : x.length + d ∈ lens :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hlm⟩
      have := Finset.min'_le lens _ hmem
      omega
    have hidx : k - (x.length + (d + 1)) < T.length := by omega
    have hstep : (T.drop (k - (x.length + (d + 1)))).take (x.length + (d + 1)) =
        T[k - (x.length + (d + 1))]'hidx ::
          (T.drop (k - (x.length + d))).take (x.length + d) := by
      have h1 : x.length + (d + 1) = (x.length + d) + 1 := by omega
      have h2 : k - (x.length + (d + 1)) + 1 = k - (x.length + d) := by omega
      rw [List.drop_eq_getElem_cons hidx, h2]
      conv_lhs => arg 1; rw [h1]
      rw [List.take_succ_cons]
    have hsub : (T[k - (x.length + (d + 1))]'hidx ::
        (T.drop (k - (x.length + d))).take (x.length + d)) <:+: T := by
      rw [← hstep]
      exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ T).isInfix
    rw [hstep, endPos_step_of_not_leftMax hnot_lm hsub, ih (by omega)]

theorem rexp_prefix [DecidableEq α] {T x : List α} (hx : x <:+: T) : x <+: rexp T x :=
  (rexp_spec hx).1

theorem rexp_rightMax [DecidableEq α] {T x : List α} (hx : x <:+: T) : RightMax T (rexp T x) :=
  (rexp_spec hx).2.1

theorem begPos_rexp [DecidableEq α] {T x : List α} (hx : x <:+: T) :
    begPos T (rexp T x) = begPos T x :=
  (rexp_spec hx).2.2

theorem lexp_suffix [DecidableEq α] {T x : List α} (hx : x <:+: T) : x <:+ lexp T x :=
  (lexp_spec hx).1

theorem lexp_leftMax [DecidableEq α] {T x : List α} (hx : x <:+: T) : LeftMax T (lexp T x) :=
  (lexp_spec hx).2.1

theorem endPos_lexp [DecidableEq α] {T x : List α} (hx : x <:+: T) :
    endPos T (lexp T x) = endPos T x :=
  (lexp_spec hx).2.2

/-- If `x <+: y` and `y ∈ RightM(T)`, then `rexp_T(x) <+: y`. -/
theorem rexp_prefix_of_prefix_rightMax [DecidableEq α] {T x y : List α}
    (hpre : x <+: y) (hy : RightMax T y) : rexp T x <+: y := by
  have hx : x <:+: T := hpre.isInfix.trans hy.1
  obtain ⟨j, hj⟩ := infix_iff_exists_occursAt.mp hy.1
  have hjx : j ∈ begPos T x := mem_begPos.mpr (occursAt_prefix hpre hj)
  have hjr : OccursAt T (rexp T x) j := mem_begPos.mp ((begPos_rexp hx).symm ▸ hjx)
  by_cases hlen : (rexp T x).length ≤ y.length
  · have h1 : (T.drop j).take (rexp T x).length <+: (T.drop j).take y.length :=
      List.take_prefix_take_left (l := T.drop j) hlen
    rwa [hjr.2, hj.2] at h1
  · exfalso
    have hlt : y.length < (rexp T x).length := by omega
    have hyr : y <+: rexp T x := by
      have h1 : (T.drop j).take y.length <+: (T.drop j).take (rexp T x).length :=
        List.take_prefix_take_left (l := T.drop j) (le_of_lt hlt)
      rwa [hj.2, hjr.2] at h1
    rcases hyr with ⟨s, hs⟩
    cases s with
    | nil =>
      have heq : y = rexp T x := by simpa using hs
      rw [heq] at hlt
      exact Nat.lt_irrefl _ hlt
    | cons a s' =>
      have hya_beg : begPos T (y ++ [a]) = begPos T y := by
        apply Finset.Subset.antisymm (begPos_subset_of_prefix (List.prefix_append y [a]))
        have h1 : begPos T y ⊆ begPos T x := begPos_subset_of_prefix hpre
        have h2 : begPos T (rexp T x) ⊆ begPos T (y ++ [a]) := by
          apply begPos_subset_of_prefix
          exact ⟨s', by simpa [List.append_assoc] using hs⟩
        rw [begPos_rexp hx] at h2
        exact h1.trans h2
      rcases hy.2 with h2 | hsuf
      · rw [two_le_card_rightExts_iff] at h2
        rcases h2 with ⟨c, d, hcd, hc, hd⟩
        have hpick : ∃ b, b ≠ a ∧ (y ++ [b]) <:+: T :=
          if hca : c = a then ⟨d, hca ▸ hcd.symm, hd⟩ else ⟨c, hca, hc⟩
        rcases hpick with ⟨b, hba, hyb⟩
        rcases infix_iff_exists_occursAt.mp hyb with ⟨j', hj'⟩
        have hj'y : j' ∈ begPos T y :=
          mem_begPos.mpr (occursAt_prefix (List.prefix_append y [b]) hj')
        have hj'a : OccursAt T (y ++ [a]) j' := mem_begPos.mp (hya_beg.symm ▸ hj'y)
        rcases (occursAt_append_singleton_iff.mp hj').2 with ⟨_, hg1⟩
        rcases (occursAt_append_singleton_iff.mp hj'a).2 with ⟨_, hg2⟩
        exact hba (hg1.symm.trans hg2)
      · rcases hsuf with ⟨p, hp⟩
        have hjp : p.length ∈ begPos T y :=
          mem_begPos.mpr (occursAt_iff_exists.mpr ⟨p, [], by simpa using hp.symm, rfl⟩)
        have hjpa := (mem_begPos.mp (hya_beg.symm ▸ hjp)).1
        have hlenT : p.length + y.length = T.length := by rw [← hp]; simp
        simp only [List.length_append, List.length_singleton] at hjpa
        omega

/-- If `x <:+ y` and `y ∈ LeftM(T)`, then `lexp_T(x) <:+ y`. -/
theorem lexp_suffix_of_suffix_leftMax [DecidableEq α] {T x y : List α}
    (hsuf : x <:+ y) (hy : LeftMax T y) : lexp T x <:+ y := by
  have hx : x <:+: T := hsuf.isInfix.trans hy.1
  obtain ⟨j, hj⟩ := infix_iff_exists_occursAt.mp hy.1
  have hky : j + y.length ∈ endPos T y := by
    refine mem_endPos.mpr ⟨Nat.le_add_left _ _, ?_⟩
    simpa [Nat.add_sub_cancel] using hj
  have hkx : j + y.length ∈ endPos T x := endPos_subset_of_suffix hsuf hky
  have hkl : j + y.length ∈ endPos T (lexp T x) := (endPos_lexp hx).symm ▸ hkx
  have hkl' := mem_endPos.mp hkl
  by_cases hlen : (lexp T x).length ≤ y.length
  · set m := y.length - (lexp T x).length
    have hdrop : y.drop m = lexp T x := by
      have h3 : (T.drop j).take y.length = y := hj.2
      calc
        y.drop m = ((T.drop j).take y.length).drop m := by rw [h3]
        _ = ((T.drop j).drop m).take (y.length - m) := List.drop_take
        _ = (T.drop (j + m)).take (lexp T x).length := by
          rw [List.drop_drop]
          have : y.length - m = (lexp T x).length := by omega
          rw [this]
        _ = lexp T x := by
          have : j + m = j + y.length - (lexp T x).length := by omega
          rw [this]
          exact hkl'.2.2
    exact ⟨y.take m, by rw [← hdrop, List.take_append_drop]⟩
  · exfalso
    have hlt : y.length < (lexp T x).length := by omega
    set m := (lexp T x).length - y.length
    have hdrop : (lexp T x).drop m = y := by
      calc
        (lexp T x).drop m
            = ((T.drop (j + y.length - (lexp T x).length)).take (lexp T x).length).drop m := by
          rw [hkl'.2.2]
        _ = ((T.drop (j + y.length - (lexp T x).length)).drop m).take ((lexp T x).length - m) :=
          List.drop_take
        _ = (T.drop j).take y.length := by
          rw [List.drop_drop]
          have h1 : (lexp T x).length - m = y.length := by omega
          have h2 : j + y.length - (lexp T x).length + m = j := by have := hkl'.1; omega
          rw [h1, h2]
        _ = y := hj.2
    have hyl : y <:+ lexp T x := ⟨(lexp T x).take m, by rw [← hdrop, List.take_append_drop]⟩
    rcases hyl with ⟨s, hs⟩
    have hsne : s ≠ [] := by
      intro h0
      have heq : y = lexp T x := by simpa [h0] using hs
      rw [heq] at hlt
      exact Nat.lt_irrefl _ hlt
    set a := s.getLast hsne
    have hsplit : s = s.dropLast ++ [a] := (List.dropLast_append_getLast hsne).symm
    have hay_suf : (a :: y) <:+ lexp T x :=
      ⟨s.dropLast, by rw [← hs, hsplit]; simp [List.append_assoc]⟩
    have hay_end : endPos T (a :: y) = endPos T y := by
      apply Finset.Subset.antisymm (endPos_subset_of_suffix (List.suffix_cons a y))
      have h1 : endPos T y ⊆ endPos T x := endPos_subset_of_suffix hsuf
      have h2 : endPos T (lexp T x) ⊆ endPos T (a :: y) := endPos_subset_of_suffix hay_suf
      rw [endPos_lexp hx] at h2
      exact h1.trans h2
    rcases hy.2 with h2 | hpre
    · rw [two_le_card_leftExts_iff] at h2
      rcases h2 with ⟨c, d, hcd, hc, hd⟩
      have hpick : ∃ b, b ≠ a ∧ (b :: y) <:+: T :=
        if hca : c = a then ⟨d, hca ▸ hcd.symm, hd⟩ else ⟨c, hca, hc⟩
      rcases hpick with ⟨b, hba, hby⟩
      rcases infix_iff_exists_occursAt.mp hby with ⟨j', hj'⟩
      have hk'y : j' + 1 + y.length ∈ endPos T y := by
        refine mem_endPos.mpr ⟨by omega, ?_⟩
        have : j' + 1 + y.length - y.length = j' + 1 := by omega
        rw [this]
        exact (occursAt_cons_iff.mp hj').1
      have hk'a := mem_endPos.mp (hay_end.symm ▸ hk'y)
      have hsub : j' + 1 + y.length - (a :: y).length = j' := by simp; omega
      rw [hsub] at hk'a
      rcases (occursAt_cons_iff.mp hj').2 with ⟨_, hg1⟩
      rcases (occursAt_cons_iff.mp hk'a.2).2 with ⟨_, hg2⟩
      exact hba (hg1.symm.trans hg2)
    · rcases hpre with ⟨v, hv⟩
      have hkv : y.length ∈ endPos T y := by
        refine mem_endPos.mpr ⟨le_rfl, ?_⟩
        rw [Nat.sub_self]
        exact occursAt_iff_exists.mpr ⟨[], v, by simpa using hv.symm, rfl⟩
      have hka := (mem_endPos.mp (hay_end.symm ▸ hkv)).1
      simp only [List.length_cons] at hka
      omega

theorem rexp_eq_self [DecidableEq α] {T x : List α} (hx : RightMax T x) : rexp T x = x := by
  have h1 : x <+: rexp T x := rexp_prefix hx.1
  have h2 : rexp T x <+: x := rexp_prefix_of_prefix_rightMax (List.prefix_refl x) hx
  exact h2.eq_of_length (le_antisymm h2.length_le h1.length_le)

theorem lexp_eq_self [DecidableEq α] {T x : List α} (hx : LeftMax T x) : lexp T x = x := by
  have h1 : x <:+ lexp T x := lexp_suffix hx.1
  have h2 : lexp T x <:+ x := lexp_suffix_of_suffix_leftMax (List.suffix_refl x) hx
  exact h2.eq_of_length (le_antisymm h2.length_le h1.length_le)

theorem rexp_maximal [DecidableEq α] {T x : List α} (hx : LeftMax T x) : Maximal T (rexp T x) := by
  refine ⟨?_, rexp_rightMax hx.1⟩
  have hrm := rexp_rightMax hx.1
  refine ⟨hrm.1, ?_⟩
  rcases hx.2 with h2 | hpre
  · left
    rw [two_le_card_leftExts_iff] at h2 ⊢
    rcases h2 with ⟨a, b, hab, ha, hb⟩
    rcases infix_iff_exists_occursAt.mp ha with ⟨ja, hja⟩
    rcases infix_iff_exists_occursAt.mp hb with ⟨jb, hjb⟩
    have hja1 : OccursAt T (rexp T x) (ja + 1) :=
      mem_begPos.mp ((begPos_rexp hx.1).symm ▸ mem_begPos.mpr (occursAt_cons_iff.mp hja).1)
    have hjb1 : OccursAt T (rexp T x) (jb + 1) :=
      mem_begPos.mp ((begPos_rexp hx.1).symm ▸ mem_begPos.mpr (occursAt_cons_iff.mp hjb).1)
    refine ⟨a, b, hab, ?_, ?_⟩
    · exact infix_iff_exists_occursAt.mpr
        ⟨ja, occursAt_cons_iff.mpr ⟨hja1, (occursAt_cons_iff.mp hja).2⟩⟩
    · exact infix_iff_exists_occursAt.mpr
        ⟨jb, occursAt_cons_iff.mpr ⟨hjb1, (occursAt_cons_iff.mp hjb).2⟩⟩
  · right
    rcases hpre with ⟨v, hv⟩
    have h0 : 0 ∈ begPos T x :=
      mem_begPos.mpr (occursAt_iff_exists.mpr ⟨[], v, by simpa using hv.symm, rfl⟩)
    have h0r := occursAt_iff_exists.mp (mem_begPos.mp ((begPos_rexp hx.1).symm ▸ h0))
    rcases h0r with ⟨u, w, hT, hu⟩
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero hu
    subst hu0
    exact ⟨w, by simpa using hT.symm⟩

theorem lexp_maximal [DecidableEq α] {T x : List α} (hx : RightMax T x) : Maximal T (lexp T x) := by
  refine ⟨lexp_leftMax hx.1, ?_⟩
  have hlm := lexp_leftMax hx.1
  refine ⟨hlm.1, ?_⟩
  rcases hx.2 with h2 | hsuf
  · left
    rw [two_le_card_rightExts_iff] at h2 ⊢
    rcases h2 with ⟨a, b, hab, ha, hb⟩
    rcases infix_iff_exists_occursAt.mp ha with ⟨ja, hja⟩
    rcases infix_iff_exists_occursAt.mp hb with ⟨jb, hjb⟩
    have hka : ja + x.length ∈ endPos T (lexp T x) := by
      rw [endPos_lexp hx.1, mem_endPos]
      exact ⟨Nat.le_add_left _ _, by simpa [Nat.add_sub_cancel] using
        (occursAt_append_singleton_iff.mp hja).1⟩
    have hkb : jb + x.length ∈ endPos T (lexp T x) := by
      rw [endPos_lexp hx.1, mem_endPos]
      exact ⟨Nat.le_add_left _ _, by simpa [Nat.add_sub_cancel] using
        (occursAt_append_singleton_iff.mp hjb).1⟩
    have hka' := mem_endPos.mp hka
    have hkb' := mem_endPos.mp hkb
    refine ⟨a, b, hab, ?_, ?_⟩
    · refine infix_iff_exists_occursAt.mpr
        ⟨ja + x.length - (lexp T x).length, occursAt_append_singleton_iff.mpr ⟨hka'.2, ?_⟩⟩
      have heq : ja + x.length - (lexp T x).length + (lexp T x).length = ja + x.length := by omega
      simpa [heq] using (occursAt_append_singleton_iff.mp hja).2
    · refine infix_iff_exists_occursAt.mpr
        ⟨jb + x.length - (lexp T x).length, occursAt_append_singleton_iff.mpr ⟨hkb'.2, ?_⟩⟩
      have heq : jb + x.length - (lexp T x).length + (lexp T x).length = jb + x.length := by omega
      simpa [heq] using (occursAt_append_singleton_iff.mp hjb).2
  · right
    rcases hsuf with ⟨u, hu⟩
    have hlenT : T.length ∈ endPos T x := by
      refine mem_endPos.mpr ⟨by rw [← hu]; simp, ?_⟩
      have heq : T.length - x.length = u.length := by rw [← hu]; simp
      rw [heq]
      exact occursAt_iff_exists.mpr ⟨u, [], by simpa using hu.symm, rfl⟩
    have hlT := mem_endPos.mp ((endPos_lexp hx.1).symm ▸ hlenT)
    rcases occursAt_iff_exists.mp hlT.2 with ⟨p, v, hT, hp⟩
    have hlen_sum : T.length = p.length + (lexp T x).length + v.length := by
      have := congrArg List.length hT
      simp only [List.length_append] at this
      exact this
    have hv : v = [] := List.eq_nil_of_length_eq_zero (by have := hlT.1; omega)
    subst hv
    exact ⟨p, by simpa using hT.symm⟩

theorem edgeTarget_maximal [DecidableEq α] {T u : List α} {a : α}
    (hua : (u ++ [a]) <:+: T) : Maximal T (edgeTarget T u a) :=
  lexp_maximal (rexp_rightMax hua)

/-! ## Basic `SingleEdit` and `editDist = 1` Lemmas -/

namespace SingleEdit

theorem orig_hasUniqueEndMarker (e : SingleEdit α) :
    HasUniqueEndMarker e.orig e.endMarker := by
  have hlast : e.right = e.right.dropLast ++ [e.endMarker] := by
    rw [← e.endMarker_at_end]
    exact (List.dropLast_append_getLast e.right_nonempty).symm
  cases hk : e.kind with
  | ins c =>
    have hvalid := e.kind_valid
    rw [hk] at hvalid
    refine ⟨e.left ++ e.right.dropLast, ?_, ?_, ?_⟩
    · intro h0
      apply hvalid.2
      rw [hlast, ← List.append_assoc, h0, List.nil_append]
    · simp [e.endMarker_not_mem_left, e.endMarker_not_mem_right_init]
    · simp only [orig, hk]
      exact (congrArg (e.left ++ ·) hlast).trans (List.append_assoc _ _ _).symm
  | del a =>
    have hvalid := e.kind_valid
    rw [hk] at hvalid
    refine ⟨e.left ++ a :: e.right.dropLast, by simp, ?_, ?_⟩
    · simp [e.endMarker_not_mem_left, e.endMarker_not_mem_right_init, hvalid.1.symm]
    · simp only [orig, hk]
      exact (congrArg (fun r => e.left ++ a :: r) hlast).trans
        (by rw [List.append_assoc, List.cons_append])
  | sub a c =>
    have hvalid := e.kind_valid
    rw [hk] at hvalid
    refine ⟨e.left ++ a :: e.right.dropLast, by simp, ?_, ?_⟩
    · simp [e.endMarker_not_mem_left, e.endMarker_not_mem_right_init, hvalid.2.1.symm]
    · simp only [orig, hk]
      exact (congrArg (fun r => e.left ++ a :: r) hlast).trans
        (by rw [List.append_assoc, List.cons_append])

theorem edited_hasUniqueEndMarker (e : SingleEdit α) :
    HasUniqueEndMarker e.edited e.endMarker := by
  have hlast : e.right = e.right.dropLast ++ [e.endMarker] := by
    rw [← e.endMarker_at_end]
    exact (List.dropLast_append_getLast e.right_nonempty).symm
  cases hk : e.kind with
  | ins c =>
    have hvalid := e.kind_valid
    rw [hk] at hvalid
    refine ⟨e.left ++ c :: e.right.dropLast, by simp, ?_, ?_⟩
    · simp [e.endMarker_not_mem_left, e.endMarker_not_mem_right_init, hvalid.1.symm]
    · simp only [edited, hk]
      exact (congrArg (fun r => e.left ++ c :: r) hlast).trans
        (by rw [List.append_assoc, List.cons_append])
  | del a =>
    have hvalid := e.kind_valid
    rw [hk] at hvalid
    refine ⟨e.left ++ e.right.dropLast, ?_, ?_, ?_⟩
    · intro h0
      apply hvalid.2
      rw [hlast, ← List.append_assoc, h0, List.nil_append]
    · simp [e.endMarker_not_mem_left, e.endMarker_not_mem_right_init]
    · simp only [edited, hk]
      exact (congrArg (e.left ++ ·) hlast).trans (List.append_assoc _ _ _).symm
  | sub a c =>
    have hvalid := e.kind_valid
    rw [hk] at hvalid
    refine ⟨e.left ++ c :: e.right.dropLast, by simp, ?_, ?_⟩
    · simp [e.endMarker_not_mem_left, e.endMarker_not_mem_right_init, hvalid.2.2.symm]
    · simp only [edited, hk]
      exact (congrArg (fun r => e.left ++ c :: r) hlast).trans
        (by rw [List.append_assoc, List.cons_append])

theorem orig_ne_edited (e : SingleEdit α) : e.orig ≠ e.edited := by
  cases hk : e.kind with
  | ins c =>
    intro h
    have hlen := congrArg List.length h
    simp [orig, edited, hk] at hlen
  | del a =>
    intro h
    have hlen := congrArg List.length h
    simp [orig, edited, hk] at hlen
  | sub a c =>
    have hvalid := e.kind_valid
    rw [hk] at hvalid
    intro h
    simp only [orig, edited, hk, List.append_cancel_left_eq, List.cons.injEq, and_true] at h
    exact hvalid.1 h

theorem orig_ins {e : SingleEdit α} {c : α} (h : e.kind = .ins c) :
    e.orig = e.left ++ e.right := by simp [orig, h]

theorem orig_del {e : SingleEdit α} {a : α} (h : e.kind = .del a) :
    e.orig = e.left ++ a :: e.right := by simp [orig, h]

theorem orig_sub {e : SingleEdit α} {a c : α} (h : e.kind = .sub a c) :
    e.orig = e.left ++ a :: e.right := by simp [orig, h]

theorem edited_ins {e : SingleEdit α} {c : α} (h : e.kind = .ins c) :
    e.edited = e.left ++ c :: e.right := by simp [edited, h]

theorem edited_del {e : SingleEdit α} {a : α} (h : e.kind = .del a) :
    e.edited = e.left ++ e.right := by simp [edited, h]

theorem edited_sub {e : SingleEdit α} {a c : α} (h : e.kind = .sub a c) :
    e.edited = e.left ++ c :: e.right := by simp [edited, h]

theorem p_eq_length (e : SingleEdit α) : e.p = e.left.length := rfl

theorem q_ins {e : SingleEdit α} {c : α} (h : e.kind = .ins c) :
    e.q = e.left.length := by simp [q, h]

theorem q_del {e : SingleEdit α} {a : α} (h : e.kind = .del a) :
    e.q = e.left.length + 1 := by simp [q, h]

theorem q_sub {e : SingleEdit α} {a c : α} (h : e.kind = .sub a c) :
    e.q = e.left.length + 1 := by simp [q, h]

theorem qp_ins {e : SingleEdit α} {c : α} (h : e.kind = .ins c) :
    e.qp = e.left.length + 1 := by simp [qp, h]

theorem qp_del {e : SingleEdit α} {a : α} (h : e.kind = .del a) :
    e.qp = e.left.length := by simp [qp, h]

theorem qp_sub {e : SingleEdit α} {a c : α} (h : e.kind = .sub a c) :
    e.qp = e.left.length + 1 := by simp [qp, h]

theorem isCrossing_iff (e : SingleEdit α) {j k : ℕ} :
    e.IsCrossing j k ↔ j ≤ e.qp ∧ e.p ≤ k := Iff.rfl

theorem mem_crossingBegPos [DecidableEq α] {e : SingleEdit α} {x : List α} {j : ℕ} :
    j ∈ e.crossingBegPos x ↔ j ∈ begPos e.edited x ∧ e.IsCrossing j (j + x.length) :=
  Finset.mem_filter

theorem mem_crossingRightExts [DecidableEq α] {e : SingleEdit α} {x : List α} {a : α} :
    a ∈ e.crossingRightExts x ↔
      a ∈ rightExts e.edited x ∧ ∃ j ∈ e.crossingBegPos x, OccursAt e.edited (x ++ [a]) j :=
  Finset.mem_filter

theorem rightPart_eq (e : SingleEdit α) (k : ℕ) :
    e.rightPart k = (e.edited.drop e.qp).take (k - e.qp) := rfl

theorem leftPart_eq (e : SingleEdit α) (j : ℕ) :
    e.leftPart j = (e.edited.drop j).take (e.p - j) := rfl

theorem mem_N [DecidableEq α] {e : SingleEdit α} {x : List α} :
    x ∈ e.N ↔ x ∈ maximalRepeatSet e.edited ∧ x ∉ maximalSet e.orig := Finset.mem_sdiff

theorem mem_Q [DecidableEq α] {e : SingleEdit α} {x : List α} :
    x ∈ e.Q ↔ x ∈ maximalRepeatSet e.edited ∧ x ∈ maximalRepeatSet e.orig := Finset.mem_inter

theorem mem_N1 [DecidableEq α] {e : SingleEdit α} {x : List α} :
    x ∈ e.N1 ↔ x ∈ e.N ∧ RightMax e.orig x := Finset.mem_filter

theorem mem_N2 [DecidableEq α] {e : SingleEdit α} {x : List α} :
    x ∈ e.N2 ↔ x ∈ e.N ∧ LeftMax e.orig x := Finset.mem_filter

theorem N3_eq_sdiff [DecidableEq α] (e : SingleEdit α) :
    e.N3 = e.N \ (e.N1 ∪ e.N2) := rfl

theorem mem_N3 [DecidableEq α] {e : SingleEdit α} {x : List α} :
    x ∈ e.N3 ↔ x ∈ e.N ∧ x ∉ e.N1 ∪ e.N2 := Finset.mem_sdiff

theorem mem_N3B [DecidableEq α] {e : SingleEdit α} {x : List α} :
    x ∈ e.N3B ↔ x ∈ e.N3 ∧ rightExts e.edited x ⊆ e.crossingRightExts x := Finset.mem_filter

theorem N3A_eq_sdiff [DecidableEq α] (e : SingleEdit α) :
    e.N3A = e.N3 \ e.N3B := rfl

theorem mem_N3A [DecidableEq α] {e : SingleEdit α} {x : List α} :
    x ∈ e.N3A ↔ x ∈ e.N3 ∧ x ∉ e.N3B := Finset.mem_sdiff

theorem mem_Q1 [DecidableEq α] {e : SingleEdit α} {x : List α} :
    x ∈ e.Q1 ↔ x ∈ e.Q ∧ ∃ a ∈ rightExts e.edited x, ¬ (x ++ [a]) <:+: e.orig :=
  Finset.mem_filter

end SingleEdit

end

end Papers.arxiv_2503_02415
