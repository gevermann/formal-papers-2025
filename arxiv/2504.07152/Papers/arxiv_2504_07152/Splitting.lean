module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Roughan, "Evolutionary Generation
   of Random Surreal Numbers for Benchmarking", arXiv:2504.07152 (v1),
   https://arxiv.org/abs/2504.07152, DOI: https://doi.org/10.1145/3712255.3726584. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07152.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort

import Mathlib.Data.Finset.Max

/-!
# Initial Canonical Clade, Parent Sorting, and Ordered Splitting

This module formalizes the deterministic combinatorial primitives of Algorithm 1 in Section 3 of
Matthew Roughan, *"Evolutionary Generation of Random Surreal Numbers for Benchmarking"*
(`arXiv:2504.07152v1`), under standard Lean axioms:

## Main declarations

- `Papers.arxiv_2504_07152.initialCladeFinset`, `Papers.arxiv_2504_07152.initialClade`:
  the initial canonical clade `𝒞₀` consisting of all canonical Dalí forms of generation `≤ g0Max`
  in sorted dyadic order (`2 ^ (g0Max + 1) - 1` elements).
- `Papers.arxiv_2504_07152.splitForm`,
  `Papers.arxiv_2504_07152.generation_splitForm_of_ne_nil`,
  `Papers.arxiv_2504_07152.not_isNumeric_splitForm_zero_zero_one`:
  literal index-split construction `{P[0 .. s - 1] | P[s .. |P| - 1]}` from Algorithm 1, its
  split-independent generation formula `1 + max_{p ∈ P} g(p)`, and the duplicate-parent
  counterexample `{0 | 0}` at `P = [0, 0]`, `s = 1`.
- `Papers.arxiv_2504_07152.numericSplitForm`,
  `Papers.arxiv_2504_07152.generation_numericSplitForm_eq`,
  `Papers.arxiv_2504_07152.isNumeric_numericSplitForm`,
  `Papers.arxiv_2504_07152.numericSplitForm_eq_splitForm_of_not_le`:
  tie-safe ordered splitting preserving `PGame.IsNumeric` across Conway-value ties while keeping
  identical parent sets and generations and agreeing with `splitForm` at `s = 0`, `s = |P|`, and
  all strict interior cuts `¬ P[s] ≤ P[s - 1]`.
- `Papers.arxiv_2504_07152.sortParentVec`,
  `Papers.arxiv_2504_07152.pairwise_le_sortParentVec`:
  sorting finite tuples of parent pre-games into `(· ≤ ·)`-ordered lists.

## Source correspondence

- Section 3 (`paper.tex`, lines 310–337): Algorithm 1 initialization, parent sorting, and
  left/right parent list splitting. For notes on tie-safe interior splitting (`numericSplitForm`),
  see `README.md#formalization-notes`.
-/

public noncomputable section

universe u

namespace Papers.arxiv_2504_07152

open SetTheory

/-! ### 1. Initial canonical clade and literal ordered splitting -/

/-- The finite set of dyadic rationals whose canonical surreal form has generation `≤ g0Max`. -/
def initialCladeFinset (g0Max : ℕ) : Finset Dyadic := Dyadic.finsetOfSurrealBirthdayLE g0Max

theorem initialCladeFinset_def (g0Max : ℕ) :
    initialCladeFinset g0Max = Dyadic.finsetOfSurrealBirthdayLE g0Max := by rfl

@[simp, grind =] theorem mem_initialCladeFinset {q : Dyadic} {g0Max : ℕ} :
    q ∈ initialCladeFinset g0Max ↔ q.surrealBirthday ≤ g0Max := by
  rw [initialCladeFinset_def, Dyadic.mem_finsetOfSurrealBirthdayLE]

@[simp, grind =] theorem card_initialCladeFinset (g0Max : ℕ) :
    (initialCladeFinset g0Max).card = 2 ^ (g0Max + 1) - 1 := by
  rw [initialCladeFinset_def, Dyadic.card_finsetOfSurrealBirthdayLE]

/-- The initial clade `𝒞₀` of Algorithm 1, consisting of all canonical Dalí forms of generation
at most `g0Max` in sorted dyadic order. -/
def initialClade (g0Max : ℕ) : List PGame.{u} := ((initialCladeFinset g0Max).sort (· ≤ ·)).map dali

theorem initialClade_def (g0Max : ℕ) :
    (initialClade g0Max : List PGame.{u}) =
      ((initialCladeFinset g0Max).sort (· ≤ ·)).map dali := by rfl

@[simp, grind =] theorem length_initialClade (g0Max : ℕ) :
    (initialClade g0Max : List PGame.{u}).length = 2 ^ (g0Max + 1) - 1 := by
  rw [initialClade_def, List.length_map, Finset.length_sort, card_initialCladeFinset]

/-- The initial clade `initialClade g0Max` is always nonempty. -/
theorem initialClade_ne_nil (g0Max : ℕ) : (initialClade g0Max : List PGame.{u}) ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  rw [length_initialClade, List.length_nil] at hlen
  have hpow : 2 ≤ 2 ^ (g0Max + 1) := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_pos g0Max)
  omega

@[simp, grind =] theorem mem_initialClade_iff {x : PGame.{u}} {g0Max : ℕ} :
    x ∈ initialClade g0Max ↔ ∃ q : Dyadic, q.surrealBirthday ≤ g0Max ∧ dali q = x := by
  simp [initialClade_def, Finset.mem_sort]

/-- Canonical zero `0` belongs to `initialClade g0Max` for every `g0Max`. -/
theorem zero_mem_initialClade (g0Max : ℕ) : (0 : PGame.{u}) ∈ initialClade g0Max :=
  mem_initialClade_iff.mpr ⟨0, by simp, dali_zero⟩

/-- Every element of `initialClade g0Max` is short. -/
theorem isShort_of_mem_initialClade {x : PGame.{u}} {g0Max : ℕ}
    (hx : x ∈ initialClade g0Max) : PGame.IsShort x := by
  obtain ⟨_, _, rfl⟩ := mem_initialClade_iff.mp hx; infer_instance

/-- Every element of `initialClade g0Max` is numeric. -/
theorem isNumeric_of_mem_initialClade {x : PGame.{u}} {g0Max : ℕ}
    (hx : x ∈ initialClade g0Max) : PGame.IsNumeric x := by
  obtain ⟨_, _, rfl⟩ := mem_initialClade_iff.mp hx; infer_instance

/-- Every element of `initialClade g0Max` has generation at most `g0Max`. -/
theorem generation_le_of_mem_initialClade {x : PGame.{u}} {g0Max : ℕ}
    (hx : x ∈ initialClade g0Max) : generation x ≤ g0Max := by
  obtain ⟨_, hq, rfl⟩ := mem_initialClade_iff.mp hx; rwa [generation_dali]

/-- Given an ordered parent list `P` and a split index `s ∈ {0, …, |P|}`, constructs the pre-game
`{P[0 .. s - 1] | P[s .. |P| - 1]}` literally as written in Algorithm 1. -/
def splitForm (P : List PGame.{u}) (s : Fin (P.length + 1)) : PGame.{u} :=
  PGame.mk (ULift.{u} (Fin (P.take s.val).length)) (ULift.{u} (Fin (P.drop s.val).length))
    (fun i ↦ (P.take s.val)[i.down]) (fun j ↦ (P.drop s.val)[j.down])

theorem splitForm_def (P : List PGame.{u}) (s : Fin (P.length + 1)) :
    splitForm P s =
      PGame.mk (ULift.{u} (Fin (P.take s.val).length)) (ULift.{u} (Fin (P.drop s.val).length))
        (fun i ↦ (P.take s.val)[i.down]) (fun j ↦ (P.drop s.val)[j.down]) := by rfl

theorem leftMoves_splitForm (P : List PGame.{u}) (s : Fin (P.length + 1)) :
    (splitForm P s).LeftMoves = ULift.{u} (Fin (P.take s.val).length) := by rfl

theorem rightMoves_splitForm (P : List PGame.{u}) (s : Fin (P.length + 1)) :
    (splitForm P s).RightMoves = ULift.{u} (Fin (P.drop s.val).length) := by rfl

/-- Canonical equivalence between `(splitForm P s).LeftMoves` and `Fin (P.take s.val).length`. -/
def equivLeftMovesSplitForm (P : List PGame.{u}) (s : Fin (P.length + 1)) :
    (splitForm P s).LeftMoves ≃ Fin (P.take s.val).length :=
  (Equiv.cast (leftMoves_splitForm P s)).trans Equiv.ulift

/-- Canonical equivalence between `(splitForm P s).RightMoves` and `Fin (P.drop s.val).length`. -/
def equivRightMovesSplitForm (P : List PGame.{u}) (s : Fin (P.length + 1)) :
    (splitForm P s).RightMoves ≃ Fin (P.drop s.val).length :=
  (Equiv.cast (rightMoves_splitForm P s)).trans Equiv.ulift

@[simp, grind =] theorem moveLeft_splitForm (P : List PGame.{u}) (s : Fin (P.length + 1))
    (i : (splitForm P s).LeftMoves) :
    (splitForm P s).moveLeft i = (P.take s.val)[equivLeftMovesSplitForm P s i] := by
  rw [PGame.moveLeft_of_eq_mk (splitForm_def P s) (leftMoves_splitForm P s)]; rfl

@[simp, grind =] theorem moveRight_splitForm (P : List PGame.{u}) (s : Fin (P.length + 1))
    (j : (splitForm P s).RightMoves) :
    (splitForm P s).moveRight j = (P.drop s.val)[equivRightMovesSplitForm P s j] := by
  rw [PGame.moveRight_of_eq_mk (splitForm_def P s) (rightMoves_splitForm P s)]; rfl

/-- Splitting at `s = 0` produces an empty left option set. -/
instance isEmpty_leftMoves_splitForm_zero (P : List PGame.{u}) :
    IsEmpty (splitForm P 0).LeftMoves :=
  (equivLeftMovesSplitForm P 0).isEmpty_congr.mpr (by simp)

/-- Splitting at `s = Fin.last P.length` produces an empty right option set. -/
instance isEmpty_rightMoves_splitForm_last (P : List PGame.{u}) :
    IsEmpty (splitForm P (Fin.last P.length)).RightMoves :=
  (equivRightMovesSplitForm P (Fin.last P.length)).isEmpty_congr.mpr (by simp)

/-- Immediate options of `splitForm P s` are precisely the members of `P`. -/
theorem isOption_splitForm_iff {q : PGame.{u}} {P : List PGame.{u}} {s : Fin (P.length + 1)} :
    PGame.IsOption q (splitForm P s) ↔ q ∈ P := by
  have hmem : q ∈ P ↔ q ∈ P.take s.val ∨ q ∈ P.drop s.val := by
    conv_lhs => rw [← List.take_append_drop s.val P]
    exact List.mem_append
  rw [PGame.isOption_iff, hmem]
  refine or_congr ?_ ?_
  · simp only [moveLeft_splitForm, List.mem_iff_getElem]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨(equivLeftMovesSplitForm P s i).val, (equivLeftMovesSplitForm P s i).isLt,
        hi⟩,
      fun ⟨n, hn, hq⟩ ↦ ⟨(equivLeftMovesSplitForm P s).symm ⟨n, hn⟩, by simp [hq]⟩⟩
  · simp only [moveRight_splitForm, List.mem_iff_getElem]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨(equivRightMovesSplitForm P s j).val,
        (equivRightMovesSplitForm P s j).isLt, hj⟩,
      fun ⟨n, hn, hq⟩ ↦ ⟨(equivRightMovesSplitForm P s).symm ⟨n, hn⟩, by simp [hq]⟩⟩

/-- `splitForm P s` is short whenever every parent in `P` is short. -/
theorem isShort_splitForm {P : List PGame.{u}} (hs : ∀ p ∈ P, PGame.IsShort p)
    (s : Fin (P.length + 1)) : PGame.IsShort (splitForm P s) := by
  rw [splitForm_def, PGame.isShort_mk_iff]
  exact ⟨inferInstance, inferInstance,
    fun i ↦ hs _ (List.mem_of_mem_take (List.getElem_mem _)),
    fun j ↦ hs _ (List.mem_of_mem_drop (List.getElem_mem _))⟩

/-- Splitting the empty parent list yields a form hereditarily identical to `0`. -/
theorem formIdentical_splitForm_nil (s : Fin (([] : List PGame.{u}).length + 1)) :
    FormIdentical (splitForm ([] : List PGame.{u}) s) 0 := by
  have hs0 : s = 0 := Fin.ext (by simp)
  subst hs0
  have hsl : (0 : Fin (([] : List PGame.{u}).length + 1)) =
      Fin.last ([] : List PGame.{u}).length := rfl
  exact formIdentical_zero_iff.mpr
    ⟨isEmpty_leftMoves_splitForm_zero [], hsl ▸ isEmpty_rightMoves_splitForm_last []⟩

@[simp, grind =] theorem generation_splitForm_nil (s : Fin (([] : List PGame.{u}).length + 1)) :
    generation (splitForm ([] : List PGame.{u}) s) = 0 :=
  (formIdentical_splitForm_nil s).generation_eq.trans generation_zero

@[simp, grind =] theorem foldr_max_generation_le_iff {P : List PGame.{u}} {k : ℕ} :
    (P.map generation).foldr max 0 ≤ k ↔ ∀ p ∈ P, generation p ≤ k := by
  induction P with
  | nil => simp
  | cons _ _ ih => simp [ih]

/-- For a nonempty list `P` of short pre-games, the generation of `splitForm P s` is
`1 + max_{p ∈ P} g(p)`, completely independent of the split index `s`. -/
theorem generation_splitForm_of_ne_nil {P : List PGame.{u}} (hP : P ≠ [])
    (hs : ∀ p ∈ P, PGame.IsShort p) (s : Fin (P.length + 1)) :
    generation (splitForm P s) = 1 + (P.map generation).foldr max 0 := by
  have _ : PGame.IsShort (splitForm P s) := isShort_splitForm hs s
  have hne : (parents (splitForm P s)).Nonempty := by
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil P hP
    exact ⟨p, mem_parents_iff_isOption.mpr (isOption_splitForm_iff.mpr hp)⟩
  rw [generation_eq_one_add_sup_parents (splitForm P s) hne]
  congr 1
  refine le_antisymm (Finset.sup'_le hne generation fun p hp ↦
    (foldr_max_generation_le_iff.mp le_rfl) p
      (isOption_splitForm_iff.mp (mem_parents_iff_isOption.mp hp))) ?_
  exact foldr_max_generation_le_iff.mpr fun p hp ↦
    Finset.le_sup' (f := generation) (mem_parents_iff_isOption.mpr (isOption_splitForm_iff.mpr hp))

/-- Every nonempty parent list produces a form of generation at least `1`. -/
theorem one_le_generation_splitForm_of_ne_nil {P : List PGame.{u}} (hP : P ≠ [])
    (hs : ∀ p ∈ P, PGame.IsShort p) (s : Fin (P.length + 1)) :
    1 ≤ generation (splitForm P s) := by
  rw [generation_splitForm_of_ne_nil hP hs s]; omega

/-- Splitting a list of numeric pre-games at `s = 0` always produces a numeric pre-game. -/
theorem isNumeric_splitForm_zero {P : List PGame.{u}} (hn : ∀ p ∈ P, PGame.IsNumeric p) :
    PGame.IsNumeric (splitForm P 0) :=
  PGame.isNumeric_iff.mpr ⟨fun i _ ↦ isEmptyElim i, fun i ↦ isEmptyElim i,
    fun j ↦ by rw [moveRight_splitForm]; exact hn _ (List.mem_of_mem_drop (List.getElem_mem _))⟩

/-- Splitting a list of numeric pre-games at `s = Fin.last P.length` always produces a numeric
pre-game. -/
theorem isNumeric_splitForm_last {P : List PGame.{u}} (hn : ∀ p ∈ P, PGame.IsNumeric p) :
    PGame.IsNumeric (splitForm P (Fin.last P.length)) :=
  PGame.isNumeric_iff.mpr ⟨fun _ j ↦ isEmptyElim j,
    fun i ↦ by rw [moveLeft_splitForm]; exact hn _ (List.mem_of_mem_take (List.getElem_mem _)),
    fun j ↦ isEmptyElim j⟩

/-- Splitting a strictly increasing list of numeric pre-games produces a numeric pre-game. -/
theorem isNumeric_splitForm_of_pairwise_lt {P : List PGame.{u}}
    (hn : ∀ p ∈ P, PGame.IsNumeric p) (hp : P.Pairwise (· < ·)) (s : Fin (P.length + 1)) :
    PGame.IsNumeric (splitForm P s) := by
  have happ : (P.take s.val ++ P.drop s.val).Pairwise (· < ·) := by rwa [List.take_append_drop]
  obtain ⟨_, _, hcross⟩ := List.pairwise_append.mp happ
  refine PGame.isNumeric_iff.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [moveLeft_splitForm, moveRight_splitForm]
    exact hcross _ (List.getElem_mem _) _ (List.getElem_mem _)
  · rw [moveLeft_splitForm]; exact hn _ (List.mem_of_mem_take (List.getElem_mem _))
  · rw [moveRight_splitForm]; exact hn _ (List.mem_of_mem_drop (List.getElem_mem _))

/-- Literal interior splitting of the duplicate parent list `[0, 0]` at `s = 1` yields `{0 | 0}`,
which is not numeric. -/
theorem not_isNumeric_splitForm_zero_zero_one :
    ¬ PGame.IsNumeric (splitForm ([0, 0] : List PGame.{u}) ⟨1, by decide⟩) := by
  intro h
  let i : (splitForm ([0, 0] : List PGame.{u}) ⟨1, by decide⟩).LeftMoves :=
    (equivLeftMovesSplitForm ([0, 0] : List PGame.{u}) ⟨1, by decide⟩).symm ⟨0, by decide⟩
  let j : (splitForm ([0, 0] : List PGame.{u}) ⟨1, by decide⟩).RightMoves :=
    (equivRightMovesSplitForm ([0, 0] : List PGame.{u}) ⟨1, by decide⟩).symm ⟨0, by decide⟩
  have hlt := PGame.IsNumeric.moveLeft_lt_moveRight _ i j
  simp only [i, j, moveLeft_splitForm, moveRight_splitForm, Equiv.apply_symm_apply] at hlt
  exact lt_irrefl (0 : PGame.{u}) hlt

/-! ### 2. Tie-safe numeric splitting and parent list sorting -/

private def leBool (a b : PGame.{u}) : Bool :=
  @decide (a ≤ b) (Classical.propDecidable _)

@[simp] private theorem leBool_eq_true_iff {a b : PGame.{u}} :
    leBool a b = true ↔ a ≤ b := by
  unfold leBool; exact @decide_eq_true_iff _ (Classical.propDecidable _)

@[simp] private theorem leBool_eq_false_iff {a b : PGame.{u}} :
    leBool a b = false ↔ ¬ a ≤ b := by
  unfold leBool; exact @decide_eq_false_iff_not _ (Classical.propDecidable _)

/-- Tie-safe ordered list split: agrees identically with `splitForm P s` at `s = 0`, at
`s = Fin.last P.length`, and whenever `P[s - 1] < P[s]`, while grouping Conway-value ties
`x ≤ P[s - 1]` into the left option list at interior cuts so `IsNumeric` is preserved. -/
def numericSplitForm (P : List PGame.{u}) (s : Fin (P.length + 1)) : PGame.{u} :=
  if h0 : s.val = 0 then splitForm P 0
  else if hL : s.val = P.length then splitForm P (Fin.last P.length)
  else
    let pivot := P[s.val - 1]'(by omega)
    PGame.mk (ULift.{u} (Fin (P.takeWhile (leBool · pivot)).length))
      (ULift.{u} (Fin (P.dropWhile (leBool · pivot)).length))
      (fun i ↦ (P.takeWhile (leBool · pivot))[i.down])
      (fun j ↦ (P.dropWhile (leBool · pivot))[j.down])

theorem numericSplitForm_def (P : List PGame.{u}) (s : Fin (P.length + 1)) :
    numericSplitForm P s =
      if h0 : s.val = 0 then splitForm P 0
      else if hL : s.val = P.length then splitForm P (Fin.last P.length)
      else
        let pivot := P[s.val - 1]'(by omega)
        PGame.mk
          (ULift.{u} (Fin
            (P.takeWhile (fun x ↦ @decide (x ≤ pivot) (Classical.propDecidable _))).length))
          (ULift.{u} (Fin
            (P.dropWhile (fun x ↦ @decide (x ≤ pivot) (Classical.propDecidable _))).length))
          (fun i ↦ (P.takeWhile (fun x ↦ @decide (x ≤ pivot) (Classical.propDecidable _)))[i.down])
          (fun j ↦
            (P.dropWhile (fun x ↦ @decide (x ≤ pivot) (Classical.propDecidable _)))[j.down]) := by
  rfl

@[simp, grind =] theorem numericSplitForm_zero (P : List PGame.{u}) :
    numericSplitForm P 0 = splitForm P 0 := by simp [numericSplitForm]

@[simp, grind =] theorem numericSplitForm_last (P : List PGame.{u}) :
    numericSplitForm P (Fin.last P.length) = splitForm P (Fin.last P.length) := by
  unfold numericSplitForm
  split_ifs with h0 hL
  · congr 1; exact Fin.ext h0.symm
  · rfl
  · exact absurd (Fin.val_last P.length) hL

/-- Immediate options of `numericSplitForm P s` are precisely the members of `P`. -/
theorem isOption_numericSplitForm_iff {q : PGame.{u}} {P : List PGame.{u}}
    {s : Fin (P.length + 1)} :
    PGame.IsOption q (numericSplitForm P s) ↔ q ∈ P := by
  unfold numericSplitForm
  split_ifs with h0 hL
  · exact isOption_splitForm_iff
  · exact isOption_splitForm_iff
  · dsimp only
    let pivot := P[s.val - 1]'(by omega)
    have hmem : q ∈ P ↔
        q ∈ P.takeWhile (leBool · pivot) ∨ q ∈ P.dropWhile (leBool · pivot) := by
      conv_lhs => rw [← List.takeWhile_append_dropWhile (p := (leBool · pivot)) (l := P)]
      exact List.mem_append
    rw [PGame.isOption_iff, hmem]
    refine or_congr ?_ ?_
    · simp only [PGame.leftMoves_mk, PGame.moveLeft_mk, List.mem_iff_getElem]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.down.val, i.down.isLt, hi⟩,
        fun ⟨n, hn, hq⟩ ↦ ⟨ULift.up ⟨n, hn⟩, hq⟩⟩
    · simp only [PGame.rightMoves_mk, PGame.moveRight_mk, List.mem_iff_getElem]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.down.val, j.down.isLt, hj⟩,
        fun ⟨n, hn, hq⟩ ↦ ⟨ULift.up ⟨n, hn⟩, hq⟩⟩

private theorem mem_of_mem_takeWhile {α : Type*} {p : α → Bool} {x : α} {l : List α}
    (hx : x ∈ l.takeWhile p) : x ∈ l ∧ p x = true := by
  induction l with
  | nil => simp at hx
  | cons a tl ih =>
    rw [List.takeWhile_cons] at hx
    split_ifs at hx with ha
    · rcases List.mem_cons.mp hx with rfl | hxtl
      · exact ⟨List.mem_cons_self, ha⟩
      · exact ⟨List.mem_cons_of_mem a (ih hxtl).1, (ih hxtl).2⟩
    · simp at hx

private theorem mem_of_mem_dropWhile {α : Type*} {p : α → Bool} {x : α} {l : List α}
    (hx : x ∈ l.dropWhile p) : x ∈ l := by
  have h := List.takeWhile_append_dropWhile (p := p) (l := l)
  exact h ▸ List.mem_append_right _ hx

private theorem not_le_of_mem_dropWhile {P : List PGame.{u}} {pivot : PGame.{u}}
    (hp : P.Pairwise (· ≤ ·)) {y : PGame.{u}}
    (hy : y ∈ P.dropWhile (leBool · pivot)) :
    ¬ y ≤ pivot := by
  induction P with
  | nil => simp at hy
  | cons a tl ih =>
    obtain ⟨hatl, htl⟩ := List.pairwise_cons.mp hp
    rw [List.dropWhile_cons] at hy
    split_ifs at hy with ha
    · exact ih htl hy
    · have ha' : ¬ a ≤ pivot := by simpa using ha
      rcases List.mem_cons.mp hy with rfl | hytl
      · exact ha'
      · exact fun hyp ↦ ha' ((hatl y hytl).trans hyp)

/-- `numericSplitForm P s` is short whenever every parent in `P` is short. -/
theorem isShort_numericSplitForm {P : List PGame.{u}} (hs : ∀ p ∈ P, PGame.IsShort p)
    (s : Fin (P.length + 1)) : PGame.IsShort (numericSplitForm P s) := by
  unfold numericSplitForm
  split_ifs with h0 hL
  · exact isShort_splitForm hs 0
  · exact isShort_splitForm hs (Fin.last P.length)
  · dsimp only
    rw [PGame.isShort_mk_iff]
    exact ⟨inferInstance, inferInstance,
      fun i ↦ hs _ (mem_of_mem_takeWhile (List.getElem_mem _)).1,
      fun j ↦ hs _ (mem_of_mem_dropWhile (List.getElem_mem _))⟩

/-- `numericSplitForm P s` has the exact same finite generation as `splitForm P s` for every list
`P` of short pre-games and every split index `s`. -/
theorem generation_numericSplitForm_eq {P : List PGame.{u}} (hs : ∀ p ∈ P, PGame.IsShort p)
    (s : Fin (P.length + 1)) :
    generation (numericSplitForm P s) = generation (splitForm P s) := by
  by_cases hP : P = []
  · subst hP
    have hs0 : s = 0 := Fin.ext (by simp)
    subst hs0; simp
  · have _ : PGame.IsShort (numericSplitForm P s) := isShort_numericSplitForm hs s
    have hne : (parents (numericSplitForm P s)).Nonempty := by
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil P hP
      exact ⟨p, mem_parents_iff_isOption.mpr (isOption_numericSplitForm_iff.mpr hp)⟩
    rw [generation_eq_one_add_sup_parents (numericSplitForm P s) hne,
      generation_splitForm_of_ne_nil hP hs s]
    congr 1
    refine le_antisymm (Finset.sup'_le hne generation fun p hp ↦
      (foldr_max_generation_le_iff.mp le_rfl) p
        (isOption_numericSplitForm_iff.mp (mem_parents_iff_isOption.mp hp))) ?_
    exact foldr_max_generation_le_iff.mpr fun p hp ↦
      Finset.le_sup' (f := generation)
        (mem_parents_iff_isOption.mpr (isOption_numericSplitForm_iff.mpr hp))

/-- `numericSplitForm P s` is unconditionally numeric whenever `P` is a `(· ≤ ·)`-sorted list of
numeric pre-games. -/
theorem isNumeric_numericSplitForm {P : List PGame.{u}}
    (hn : ∀ p ∈ P, PGame.IsNumeric p) (hp : P.Pairwise (· ≤ ·)) (s : Fin (P.length + 1)) :
    PGame.IsNumeric (numericSplitForm P s) := by
  unfold numericSplitForm
  split_ifs with h0 hL
  · exact isNumeric_splitForm_zero hn
  · exact isNumeric_splitForm_last hn
  · dsimp only
    let pivot := P[s.val - 1]'(by omega)
    have _ : PGame.IsNumeric pivot := hn _ (List.getElem_mem _)
    rw [PGame.isNumeric_mk_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ hn _ (mem_of_mem_takeWhile (List.getElem_mem _)).1,
      fun j ↦ hn _ (mem_of_mem_dropWhile (List.getElem_mem _))⟩
    have hx := mem_of_mem_takeWhile (p := (leBool · pivot)) (List.getElem_mem i.down.isLt)
    have hxle : (P.takeWhile (leBool · pivot))[i.down] ≤ pivot := leBool_eq_true_iff.mp hx.2
    have hynle : ¬ (P.dropWhile (leBool · pivot))[j.down] ≤ pivot :=
      not_le_of_mem_dropWhile hp (List.getElem_mem j.down.isLt)
    have _ : PGame.IsNumeric (P.dropWhile (leBool · pivot))[j.down] :=
      hn _ (mem_of_mem_dropWhile (List.getElem_mem _))
    exact hxle.trans_lt (PGame.IsNumeric.not_le_iff_lt.mp hynle)

private theorem mk_ulift_fin_eq {L₁ L₂ R₁ R₂ : List PGame.{u}} (hL : L₁ = L₂) (hR : R₁ = R₂) :
    PGame.mk (ULift.{u} (Fin L₁.length)) (ULift.{u} (Fin R₁.length))
      (fun i ↦ L₁[i.down]) (fun j ↦ R₁[j.down]) =
    PGame.mk (ULift.{u} (Fin L₂.length)) (ULift.{u} (Fin R₂.length))
      (fun i ↦ L₂[i.down]) (fun j ↦ R₂[j.down]) := by
  subst hL; subst hR; rfl

private theorem takeWhile_and_dropWhile_eq_of_not_le :
    ∀ {P : List PGame.{u}} {k : ℕ} (hk0 : 0 < k) (hkL : k < P.length),
      P.Pairwise (· ≤ ·) → ¬ P[k] ≤ P[k - 1] →
        P.takeWhile (leBool · P[k - 1]) = P.take k ∧
          P.dropWhile (leBool · P[k - 1]) = P.drop k
  | [], _, _, hkL, _, _ => by simp at hkL
  | [_], _, hk0, hkL, _, _ => by simp at hkL; omega
  | a :: b :: tl, 1, _, _, _, hlt => by
    have ha : leBool a a = true := leBool_eq_true_iff.mpr le_rfl
    have hb : leBool b a = false := leBool_eq_false_iff.mpr hlt
    change (a :: b :: tl).takeWhile (leBool · a) = [a] ∧
      (a :: b :: tl).dropWhile (leBool · a) = b :: tl
    simp only [List.takeWhile_cons, List.dropWhile_cons, ha, hb, ↓reduceIte]
    exact ⟨rfl, rfl⟩
  | a :: b :: tl, k + 2, _, hkL, hp, hlt => by
    have hkbt : k + 1 < (b :: tl).length := by simpa using hkL
    have hkb : k < (b :: tl).length := by omega
    obtain ⟨hatl, htl⟩ := List.pairwise_cons.mp hp
    have ha : leBool a ((b :: tl)[k]'hkb) = true :=
      leBool_eq_true_iff.mpr (hatl _ (List.getElem_mem hkb))
    have ih := takeWhile_and_dropWhile_eq_of_not_le (P := b :: tl) (k := k + 1) (by omega)
      hkbt htl hlt
    change (a :: b :: tl).takeWhile (leBool · ((b :: tl)[k]'hkb)) = a :: (b :: tl).take (k + 1) ∧
      (a :: b :: tl).dropWhile (leBool · ((b :: tl)[k]'hkb)) = (b :: tl).drop (k + 1)
    rw [List.takeWhile_cons, List.dropWhile_cons]
    simp only [ha, ↓reduceIte]
    exact ⟨congrArg (a :: ·) ih.1, ih.2⟩

/-- Whenever an interior cut `0 < s < |P|` on a `(· ≤ ·)`-sorted list `P` satisfies
`¬ P[s] ≤ P[s - 1]` (no Conway value tie across the cut), `numericSplitForm P s` equals the
literal `splitForm P s`. -/
theorem numericSplitForm_eq_splitForm_of_not_le {P : List PGame.{u}}
    (hp : P.Pairwise (· ≤ ·)) (s : Fin (P.length + 1)) (hs0 : 0 < s.val) (hsL : s.val < P.length)
    (hlt : ¬ P[s.val] ≤ P[s.val - 1]) :
    numericSplitForm P s = splitForm P s := by
  have htd := takeWhile_and_dropWhile_eq_of_not_le hs0 hsL hp hlt
  unfold numericSplitForm
  split_ifs with h0 hL
  · omega
  · omega
  · exact mk_ulift_fin_eq htd.1 htd.2

/-- Sorts a finite tuple of parent pre-games into a list ordered by `≤`. -/
def sortParentVec {k : ℕ} (v : Fin k → PGame.{u}) : List PGame.{u} :=
  (List.ofFn v).mergeSort leBool

theorem sortParentVec_def {k : ℕ} (v : Fin k → PGame.{u}) :
    sortParentVec v =
      (List.ofFn v).mergeSort (fun a b ↦ @decide (a ≤ b) (Classical.propDecidable _)) := by rfl

@[simp, grind =] theorem length_sortParentVec {k : ℕ} (v : Fin k → PGame.{u}) :
    (sortParentVec v).length = k := by
  rw [sortParentVec_def, List.length_mergeSort, List.length_ofFn]

@[simp, grind =] theorem mem_sortParentVec_iff {k : ℕ} {x : PGame.{u}} {v : Fin k → PGame.{u}} :
    x ∈ sortParentVec v ↔ ∃ i : Fin k, v i = x := by
  rw [sortParentVec_def, (List.mergeSort_perm _ _).mem_iff, List.mem_ofFn]

/-- When every entry of `v` is numeric, `sortParentVec v` is `(· ≤ ·)`-sorted. -/
theorem pairwise_le_sortParentVec {k : ℕ} {v : Fin k → PGame.{u}}
    (hv : ∀ i : Fin k, PGame.IsNumeric (v i)) :
    (sortParentVec v).Pairwise (· ≤ ·) := by
  let lSub : List {x : PGame.{u} // PGame.IsNumeric x} := List.ofFn fun i ↦ ⟨v i, hv i⟩
  let rSub : {x : PGame.{u} // PGame.IsNumeric x} → {x : PGame.{u} // PGame.IsNumeric x} → Bool :=
    fun a b ↦ leBool a.1 b.1
  have hmap : List.map Subtype.val (lSub.mergeSort rSub) = sortParentVec v := by
    rw [List.map_mergeSort (s := leBool) (fun _ _ _ _ ↦ rfl)]
    have hfn : List.map Subtype.val lSub = List.ofFn v := by simp [lSub, Function.comp_def]
    rw [hfn]; rfl
  have hpSub : (lSub.mergeSort rSub).Pairwise (fun a b ↦ rSub a b = true) :=
    List.pairwise_mergeSort
      (fun a b c hab hbc ↦ by
        simp only [rSub, leBool_eq_true_iff] at hab hbc ⊢; exact hab.trans hbc)
      (fun a b ↦ by
        have _ : PGame.IsNumeric a.1 := a.2
        have _ : PGame.IsNumeric b.1 := b.2
        have htot := PGame.IsNumeric.le_total a.1 b.1
        simp only [rSub, Bool.or_eq_true, leBool_eq_true_iff]; exact htot)
      lSub
  rw [← hmap, List.pairwise_map]
  exact hpSub.imp (by simp [rSub])

end Papers.arxiv_2504_07152
