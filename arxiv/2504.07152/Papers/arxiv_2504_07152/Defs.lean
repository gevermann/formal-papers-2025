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

public import PaperLib.SetTheory.Game.Dyadic
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.SetTheory.Cardinal.ToNat

import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.NormNum

/-!
# Surreal Forms, Keddie Form Identity, Finite Generations, and Canonical Dalí Forms

This module formalizes Section 2 of Matthew Roughan, *"Evolutionary Generation of Random Surreal
Numbers for Benchmarking"* (`arXiv:2504.07152v1`), under standard Lean axioms:

## Main declarations

- `Papers.arxiv_2504_07152.leftParentSet`, `Papers.arxiv_2504_07152.rightParentSet`,
  `Papers.arxiv_2504_07152.parentSet`, `Papers.arxiv_2504_07152.leftParents`,
  `Papers.arxiv_2504_07152.rightParents`, `Papers.arxiv_2504_07152.parents`: left, right, and
  combined parent sets and finite `Finset`s of short pre-game forms.
- `Papers.arxiv_2504_07152.FormIdentical`, `Papers.arxiv_2504_07152.formIdenticalSetoid`:
  Keddie's hereditary form identity (`x == y`) versus Conway value equivalence (`x.Equiv y`).
- `Papers.arxiv_2504_07152.generation`,
  `Papers.arxiv_2504_07152.generation_eq_one_add_sup_parents`,
  `Papers.arxiv_2504_07152.parents_eq_empty_iff_formIdentical_zero`,
  `Papers.arxiv_2504_07152.generation_eq_zero_iff_formIdentical_zero`,
  `Papers.arxiv_2504_07152.exists_subsequent_formIdentical_zero`,
  `Papers.arxiv_2504_07152.IsOlder`: finite generation `g(x)`, the recursive parent-maximum
  formula, the unique parentless / generation-`0` sink characterization, and age ordering.
- `Papers.arxiv_2504_07152.dali`, `Papers.arxiv_2504_07152.IsCanonicalForm`,
  `Papers.arxiv_2504_07152.card_canonicalForms_of_generation`: Dalí canonical dyadic forms and
  their `2 ^ k` generation counts.
- `Papers.arxiv_2504_07152.figOneForm`, `Papers.arxiv_2504_07152.figOneForm_equiv_three_halves`,
  `Papers.arxiv_2504_07152.generation_figOneForm`,
  `Papers.arxiv_2504_07152.not_formIdentical_figOneForm_three_halves`: the non-canonical value
  `3 / 2` DAG form `{1 / 2, 1 | 2}` from Figure 1.

## Source correspondence

- Section 2 (`paper.tex`, lines 159–272): Keddie's conventions (`==` vs `≡`), Figure 1,
  definitions of parents and generation `g(x)`, remark on `\bar{0}`, and canonical Dalí forms.
-/

public noncomputable section

universe u

namespace Papers.arxiv_2504_07152

open SetTheory

/-! ### 1. Parent sets and Keddie's hereditary form identity -/

/-- The set of left parents (left options) of a pre-game `x`. -/
def leftParentSet (x : PGame.{u}) : Set PGame.{u} := Set.range x.moveLeft

theorem leftParentSet_def (x : PGame.{u}) : leftParentSet x = Set.range x.moveLeft := by rfl

@[simp, grind =] theorem mem_leftParentSet {p x : PGame.{u}} :
    p ∈ leftParentSet x ↔ ∃ i : x.LeftMoves, x.moveLeft i = p := by rfl

/-- The set of right parents (right options) of a pre-game `x`. -/
def rightParentSet (x : PGame.{u}) : Set PGame.{u} := Set.range x.moveRight

theorem rightParentSet_def (x : PGame.{u}) : rightParentSet x = Set.range x.moveRight := by rfl

@[simp, grind =] theorem mem_rightParentSet {p x : PGame.{u}} :
    p ∈ rightParentSet x ↔ ∃ j : x.RightMoves, x.moveRight j = p := by rfl

/-- The combined set of parents `P(x) = P_L(x) ∪ P_R(x)` of a pre-game `x`. -/
def parentSet (x : PGame.{u}) : Set PGame.{u} := leftParentSet x ∪ rightParentSet x

theorem parentSet_def (x : PGame.{u}) : parentSet x = leftParentSet x ∪ rightParentSet x := by rfl

@[simp, grind =] theorem mem_parentSet {p x : PGame.{u}} :
    p ∈ parentSet x ↔ p ∈ leftParentSet x ∨ p ∈ rightParentSet x := by rfl

theorem mem_parentSet_iff_isOption {p x : PGame.{u}} :
    p ∈ parentSet x ↔ PGame.IsOption p x := by
  rw [mem_parentSet, mem_leftParentSet, mem_rightParentSet, PGame.isOption_iff]

/-- Finite set `P_L(x)` of left parents of a short pre-game `x`. -/
def leftParents (x : PGame.{u}) [PGame.IsShort x] : Finset PGame.{u} :=
  (Set.finite_range x.moveLeft).toFinset

theorem leftParents_def (x : PGame.{u}) [PGame.IsShort x] :
    leftParents x = (Set.finite_range x.moveLeft).toFinset := by rfl

@[simp, grind =] theorem mem_leftParents {p x : PGame.{u}} [PGame.IsShort x] :
    p ∈ leftParents x ↔ ∃ i : x.LeftMoves, x.moveLeft i = p := by simp [leftParents]

theorem leftParents_eq_empty_iff (x : PGame.{u}) [PGame.IsShort x] :
    leftParents x = ∅ ↔ IsEmpty x.LeftMoves := by
  rw [Finset.eq_empty_iff_forall_notMem]
  exact ⟨fun h ↦ ⟨fun i ↦ h (x.moveLeft i) (mem_leftParents.mpr ⟨i, rfl⟩)⟩,
    fun h _ hp ↦ by obtain ⟨i, _⟩ := mem_leftParents.mp hp; exact h.false i⟩

/-- Finite set `P_R(x)` of right parents of a short pre-game `x`. -/
def rightParents (x : PGame.{u}) [PGame.IsShort x] : Finset PGame.{u} :=
  (Set.finite_range x.moveRight).toFinset

theorem rightParents_def (x : PGame.{u}) [PGame.IsShort x] :
    rightParents x = (Set.finite_range x.moveRight).toFinset := by rfl

@[simp, grind =] theorem mem_rightParents {p x : PGame.{u}} [PGame.IsShort x] :
    p ∈ rightParents x ↔ ∃ j : x.RightMoves, x.moveRight j = p := by simp [rightParents]

theorem rightParents_eq_empty_iff (x : PGame.{u}) [PGame.IsShort x] :
    rightParents x = ∅ ↔ IsEmpty x.RightMoves := by
  rw [Finset.eq_empty_iff_forall_notMem]
  exact ⟨fun h ↦ ⟨fun j ↦ h (x.moveRight j) (mem_rightParents.mpr ⟨j, rfl⟩)⟩,
    fun h _ hp ↦ by obtain ⟨j, _⟩ := mem_rightParents.mp hp; exact h.false j⟩

/-- Finite set `P(x)` of all parents of a short pre-game `x`. -/
def parents (x : PGame.{u}) [PGame.IsShort x] : Finset PGame.{u} :=
  ((Set.finite_range x.moveLeft).union (Set.finite_range x.moveRight)).toFinset

theorem parents_def (x : PGame.{u}) [PGame.IsShort x] :
    parents x =
      ((Set.finite_range x.moveLeft).union (Set.finite_range x.moveRight)).toFinset := by rfl

@[simp, grind =] theorem mem_parents {p x : PGame.{u}} [PGame.IsShort x] :
    p ∈ parents x ↔
      (∃ i : x.LeftMoves, x.moveLeft i = p) ∨ (∃ j : x.RightMoves, x.moveRight j = p) := by
  simp [parents]

theorem mem_parents_iff_isOption {p x : PGame.{u}} [PGame.IsShort x] :
    p ∈ parents x ↔ PGame.IsOption p x := by rw [mem_parents, PGame.isOption_iff]

/-- The parent `Finset` coerces to the union of the left-parent and right-parent sets:
`P(x) = P_L(x) ∪ P_R(x)`. -/
theorem parents_eq_union (x : PGame.{u}) [PGame.IsShort x] :
    (parents x : Set PGame.{u}) =
      (leftParents x : Set PGame.{u}) ∪ (rightParents x : Set PGame.{u}) := by
  ext p; simp

/-- Keddie's hereditary form identity (`x == y`): two pre-game forms have hereditarily identical
left and right option sets. -/
def FormIdentical : PGame.{u} → PGame.{u} → Prop
  | PGame.mk xl xr xL xR, PGame.mk yl yr yL yR =>
    (∀ i : xl, ∃ i' : yl, FormIdentical (xL i) (yL i')) ∧
    (∀ i' : yl, ∃ i : xl, FormIdentical (xL i) (yL i')) ∧
    (∀ j : xr, ∃ j' : yr, FormIdentical (xR j) (yR j')) ∧
    (∀ j' : yr, ∃ j : xr, FormIdentical (xR j) (yR j'))

theorem formIdentical_iff {x y : PGame.{u}} :
    FormIdentical x y ↔
      (∀ i, ∃ i', FormIdentical (x.moveLeft i) (y.moveLeft i')) ∧
      (∀ i', ∃ i, FormIdentical (x.moveLeft i) (y.moveLeft i')) ∧
      (∀ j, ∃ j', FormIdentical (x.moveRight j) (y.moveRight j')) ∧
      (∀ j', ∃ j, FormIdentical (x.moveRight j) (y.moveRight j')) := by
  cases x; cases y; (conv_lhs => unfold FormIdentical); rfl

/-- Introduction rule for `FormIdentical` from bidirectional hereditary option matching. -/
theorem FormIdentical.mk {x y : PGame.{u}}
    (hL₁ : ∀ i, ∃ i', FormIdentical (x.moveLeft i) (y.moveLeft i'))
    (hL₂ : ∀ i', ∃ i, FormIdentical (x.moveLeft i) (y.moveLeft i'))
    (hR₁ : ∀ j, ∃ j', FormIdentical (x.moveRight j) (y.moveRight j'))
    (hR₂ : ∀ j', ∃ j, FormIdentical (x.moveRight j) (y.moveRight j')) :
    FormIdentical x y :=
  formIdentical_iff.mpr ⟨hL₁, hL₂, hR₁, hR₂⟩

/-- `FormIdentical` is reflexive. -/
@[refl] theorem FormIdentical.refl (x : PGame.{u}) : FormIdentical x x := by
  induction x with
  | mk xl xr xL xR ihL ihR =>
    exact .mk (fun i ↦ ⟨i, ihL i⟩) (fun i ↦ ⟨i, ihL i⟩) (fun j ↦ ⟨j, ihR j⟩) (fun j ↦ ⟨j, ihR j⟩)

/-- `FormIdentical` is symmetric. -/
@[symm] theorem FormIdentical.symm {x y : PGame.{u}} (h : FormIdentical x y) :
    FormIdentical y x := by
  induction x generalizing y with
  | mk xl xr xL xR ihL ihR =>
    obtain ⟨hL₁, hL₂, hR₁, hR₂⟩ := formIdentical_iff.mp h
    refine .mk (fun i' ↦ ?_) (fun i ↦ ?_) (fun j' ↦ ?_) (fun j ↦ ?_)
    · obtain ⟨i, hi⟩ := hL₂ i'; exact ⟨i, ihL i hi⟩
    · obtain ⟨i', hi'⟩ := hL₁ i; exact ⟨i', ihL i hi'⟩
    · obtain ⟨j, hj⟩ := hR₂ j'; exact ⟨j, ihR j hj⟩
    · obtain ⟨j', hj'⟩ := hR₁ j; exact ⟨j', ihR j hj'⟩

/-- `FormIdentical` is transitive. -/
@[trans] theorem FormIdentical.trans {x y z : PGame.{u}} (hxy : FormIdentical x y)
    (hyz : FormIdentical y z) : FormIdentical x z := by
  induction x generalizing y z with
  | mk xl xr xL xR ihL ihR =>
    obtain ⟨hL₁, hL₂, hR₁, hR₂⟩ := formIdentical_iff.mp hxy
    obtain ⟨gL₁, gL₂, gR₁, gR₂⟩ := formIdentical_iff.mp hyz
    refine .mk (fun i ↦ ?_) (fun k ↦ ?_) (fun j ↦ ?_) (fun k ↦ ?_)
    · obtain ⟨i', hi'⟩ := hL₁ i; obtain ⟨k, hk⟩ := gL₁ i'; exact ⟨k, ihL i hi' hk⟩
    · obtain ⟨i', hi'⟩ := gL₂ k; obtain ⟨i, hi⟩ := hL₂ i'; exact ⟨i, ihL i hi hi'⟩
    · obtain ⟨j', hj'⟩ := hR₁ j; obtain ⟨k, hk⟩ := gR₁ j'; exact ⟨k, ihR j hj' hk⟩
    · obtain ⟨j', hj'⟩ := gR₂ k; obtain ⟨j, hj⟩ := hR₂ j'; exact ⟨j, ihR j hj hj'⟩

/-- Setoid on `PGame.{u}` induced by Keddie's hereditary form identity `FormIdentical`. -/
def formIdenticalSetoid : Setoid PGame.{u} where
  r := FormIdentical
  iseqv := ⟨FormIdentical.refl, FormIdentical.symm, FormIdentical.trans⟩

@[simp, grind =] theorem formIdenticalSetoid_r {x y : PGame.{u}} :
    formIdenticalSetoid x y ↔ FormIdentical x y := by rfl

/-- Every tree relabelling induces `FormIdentical`. -/
theorem FormIdentical.of_relabelling {x y : PGame.{u}} (r : PGame.Relabelling x y) :
    FormIdentical x y := by
  induction r with
  | @mk x y L R _ _ ihL ihR =>
    refine .mk (fun i ↦ ⟨L i, ihL i⟩) (fun i' ↦ ⟨L.symm i', ?_⟩)
      (fun j ↦ ⟨R j, ?_⟩) (fun j' ↦ ⟨R.symm j', ihR j'⟩)
    · have h := ihL (L.symm i'); rwa [Equiv.apply_symm_apply] at h
    · have h := ihR (R j); rwa [Equiv.symm_apply_apply] at h

/-- Hereditarily identical forms have the same Conway game value (`x == y → x ≡ y`). -/
theorem FormIdentical.equiv {x y : PGame.{u}} (h : FormIdentical x y) : x.Equiv y := by
  induction x generalizing y with
  | mk xl xr xL xR ihL ihR =>
    obtain ⟨hL₁, hL₂, hR₁, hR₂⟩ := formIdentical_iff.mp h
    refine ⟨PGame.le_iff_forall_lf.mpr ⟨fun i ↦ ?_, fun j' ↦ ?_⟩,
      PGame.le_iff_forall_lf.mpr ⟨fun i' ↦ ?_, fun j ↦ ?_⟩⟩
    · obtain ⟨i', hi'⟩ := hL₁ i; exact PGame.lf_of_le_of_lf (ihL i hi').1 (PGame.moveLeft_lf y i')
    · obtain ⟨j, hj⟩ := hR₂ j'
      exact PGame.lf_of_lf_of_le (PGame.lf_moveRight (PGame.mk xl xr xL xR) j) (ihR j hj).1
    · obtain ⟨i, hi⟩ := hL₂ i'
      exact PGame.lf_of_le_of_lf (ihL i hi).2 (PGame.moveLeft_lf (PGame.mk xl xr xL xR) i)
    · obtain ⟨j', hj'⟩ := hR₁ j; exact PGame.lf_of_lf_of_le (PGame.lf_moveRight y j') (ihR j hj').2

/-- Hereditarily identical forms have equal ordinal birthdays. -/
theorem FormIdentical.birthday_eq {x y : PGame.{u}} (h : FormIdentical x y) :
    x.birthday = y.birthday := by
  induction x generalizing y with
  | mk xl xr xL xR ihL ihR =>
    obtain ⟨hL₁, hL₂, hR₁, hR₂⟩ := formIdentical_iff.mp h
    refine le_antisymm (PGame.birthday_le_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩)
      (PGame.birthday_le_iff.mpr ⟨fun i' ↦ ?_, fun j' ↦ ?_⟩)
    · obtain ⟨i', hi'⟩ := hL₁ i; exact (ihL i hi').trans_lt (PGame.birthday_moveLeft_lt y i')
    · obtain ⟨j', hj'⟩ := hR₁ j; exact (ihR j hj').trans_lt (PGame.birthday_moveRight_lt y j')
    · obtain ⟨i, hi⟩ := hL₂ i'; exact (ihL i hi).symm.trans_lt (PGame.birthday_moveLeft_lt _ i)
    · obtain ⟨j, hj⟩ := hR₂ j'; exact (ihR j hj).symm.trans_lt (PGame.birthday_moveRight_lt _ j)

private theorem FormIdentical.isNumeric {x y : PGame.{u}} (h : FormIdentical x y)
    (hx : PGame.IsNumeric x) : PGame.IsNumeric y := by
  induction x generalizing y with
  | mk xl xr xL xR ihL ihR =>
    obtain ⟨_, hL₂, _, hR₂⟩ := formIdentical_iff.mp h
    obtain ⟨hLR, hLx, hRx⟩ := PGame.isNumeric_mk_iff.mp hx
    refine PGame.isNumeric_iff.mpr ⟨fun i' j' ↦ ?_, fun i' ↦ ?_, fun j' ↦ ?_⟩
    · obtain ⟨i, hi⟩ := hL₂ i'; obtain ⟨j, hj⟩ := hR₂ j'
      have _ := hLx i; have _ := hRx j
      have _ := ihL i hi (hLx i); have _ := ihR j hj (hRx j)
      exact (hi.equiv.2.trans_lt (hLR i j)).trans_le hj.equiv.1
    · obtain ⟨i, hi⟩ := hL₂ i'; exact ihL i hi (hLx i)
    · obtain ⟨j, hj⟩ := hR₂ j'; exact ihR j hj (hRx j)

/-- Hereditary form identity preserves numericity. -/
theorem FormIdentical.isNumeric_iff {x y : PGame.{u}} (h : FormIdentical x y) :
    PGame.IsNumeric x ↔ PGame.IsNumeric y :=
  ⟨fun hx ↦ h.isNumeric hx, fun hy ↦ h.symm.isNumeric hy⟩

/-- Characterization of forms hereditarily identical to `0 = {|}`. -/
theorem formIdentical_zero_iff {x : PGame.{u}} :
    FormIdentical x 0 ↔ IsEmpty x.LeftMoves ∧ IsEmpty x.RightMoves := by
  rw [formIdentical_iff]
  refine ⟨fun ⟨hL₁, _, hR₁, _⟩ ↦ ⟨⟨fun i ↦ ?_⟩, ⟨fun j ↦ ?_⟩⟩,
    fun ⟨_, _⟩ ↦ ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩⟩
  · obtain ⟨i', _⟩ := hL₁ i; exact isEmptyElim i'
  · obtain ⟨j', _⟩ := hR₁ j; exact isEmptyElim j'

/-! ### 2. Finite generation, canonical Dalí forms, and Figure 1 -/

/-- The natural-number generation `g(x)` of a pre-game `x`, defined as the natural cardinality of
its ordinal birthday. For every short pre-game `x`, `(generation x : Ordinal) = x.birthday`. -/
def generation (x : PGame.{u}) : ℕ := Cardinal.toNat x.birthday.card

theorem generation_def (x : PGame.{u}) : generation x = Cardinal.toNat x.birthday.card := by rfl

@[simp, grind =] theorem natCast_generation_of_isShort (x : PGame.{u}) [PGame.IsShort x] :
    (generation x : Ordinal.{u}) = x.birthday := by
  obtain ⟨n, hn⟩ := PGame.IsShort.exists_nat_birthday x
  rw [generation_def, hn, Ordinal.card_nat, Cardinal.toNat_natCast]

@[simp, grind =] theorem generation_zero : generation (0 : PGame.{u}) = 0 := by simp [generation]

@[simp, grind =] theorem generation_one : generation (1 : PGame.{u}) = 1 := by simp [generation]

@[simp, grind =] theorem generation_neg (x : PGame.{u}) : generation (-x) = generation x := by
  simp [generation]

/-- Hereditarily identical forms have the same finite generation. -/
theorem FormIdentical.generation_eq {x y : PGame.{u}} (h : FormIdentical x y) :
    generation x = generation y := by rw [generation_def, generation_def, h.birthday_eq]

/-- Every immediate parent of a short pre-game has strictly smaller generation. -/
theorem generation_lt_of_isOption {p x : PGame.{u}} [PGame.IsShort x] (h : PGame.IsOption p x) :
    generation p < generation x := by
  have _ : PGame.IsShort p := PGame.IsShort.of_isOption h
  rw [← Nat.cast_lt (α := Ordinal.{u}), natCast_generation_of_isShort,
    natCast_generation_of_isShort]
  exact h.birthday_lt

/-- Recursive generation formula on short pre-games: for every short `x` with at least one parent,
`g(x) = 1 + max_{p ∈ P(x)} g(p)`. -/
theorem generation_eq_one_add_sup_parents (x : PGame.{u}) [PGame.IsShort x]
    (h : (parents x).Nonempty) :
    generation x = 1 + (parents x).sup' h generation := by
  refine le_antisymm ?_ ?_
  · rw [← Nat.cast_le (α := Ordinal.{u}), natCast_generation_of_isShort]
    refine PGame.birthday_le_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [← natCast_generation_of_isShort, Nat.cast_lt]
      exact Nat.lt_of_le_of_lt
        (Finset.le_sup' (f := generation) (mem_parents.mpr (Or.inl ⟨i, rfl⟩))) (by omega)
    · rw [← natCast_generation_of_isShort, Nat.cast_lt]
      exact Nat.lt_of_le_of_lt
        (Finset.le_sup' (f := generation) (mem_parents.mpr (Or.inr ⟨j, rfl⟩))) (by omega)
  · obtain ⟨p, hp, _⟩ := Finset.exists_mem_eq_sup' h generation
    have hlt := generation_lt_of_isOption (mem_parents_iff_isOption.mp hp)
    omega

/-- A short surreal form has no parents if and only if it is hereditarily identical to `0 = {|}`. -/
theorem parents_eq_empty_iff_formIdentical_zero (x : PGame.{u}) [PGame.IsShort x] :
    parents x = ∅ ↔ FormIdentical x 0 := by
  rw [← Finset.coe_eq_empty, parents_eq_union, Set.union_empty_iff, Finset.coe_eq_empty,
    Finset.coe_eq_empty, leftParents_eq_empty_iff, rightParents_eq_empty_iff,
    formIdentical_zero_iff]

/-- A short surreal form belongs to generation `0` if and only if it is hereditarily identical to
`0 = {|}`. -/
theorem generation_eq_zero_iff_formIdentical_zero (x : PGame.{u}) [PGame.IsShort x] :
    generation x = 0 ↔ FormIdentical x 0 := by
  rw [← Nat.cast_eq_zero (R := Ordinal.{u}), natCast_generation_of_isShort,
    PGame.birthday_eq_zero_iff, formIdentical_zero_iff]

private theorem exists_subsequent_zero_aux :
    ∀ (n : ℕ) {x : PGame.{u}} [PGame.IsShort x],
      generation x = n → 0 < n → ∃ y : PGame.{u}, PGame.Subsequent y x ∧ FormIdentical y 0
  | 0, _, _, _, h0 => absurd h0 (lt_irrefl 0)
  | n + 1, x, _, hgen, _ => by
    have hne : parents x ≠ ∅ := fun hemp ↦ by
      have h0 := (generation_eq_zero_iff_formIdentical_zero x).mpr
        ((parents_eq_empty_iff_formIdentical_zero x).mp hemp)
      omega
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hpOpt : PGame.IsOption p x := mem_parents_iff_isOption.mp hp
    have _ : PGame.IsShort p := PGame.IsShort.of_isOption hpOpt
    by_cases hp0 : generation p = 0
    · exact ⟨p, Relation.TransGen.single hpOpt,
        (generation_eq_zero_iff_formIdentical_zero p).mp hp0⟩
    · have hlt : generation p < n + 1 := hgen ▸ generation_lt_of_isOption hpOpt
      obtain ⟨y, hyp, hy0⟩ :=
        exists_subsequent_zero_aux (generation p) rfl (Nat.pos_of_ne_zero hp0)
      exact ⟨y, hyp.tail hpOpt, hy0⟩
termination_by n => n

/-- Every short pre-game of positive generation has at least one parentless sink descendant in its
hereditary option DAG, and every parentless descendant is hereditarily identical to `0 = {|}`. -/
theorem exists_subsequent_formIdentical_zero {x : PGame.{u}} [PGame.IsShort x]
    (hx : 0 < generation x) :
    (∃ y : PGame.{u}, PGame.Subsequent y x ∧ FormIdentical y 0) ∧
      ∀ (y : PGame.{u}) (hy : PGame.Subsequent y x),
        @parents y (PGame.IsShort.of_subsequent hy) = ∅ ↔ FormIdentical y 0 :=
  ⟨exists_subsequent_zero_aux (generation x) rfl hx, fun y hy ↦ by
    have _ : PGame.IsShort y := PGame.IsShort.of_subsequent hy
    exact parents_eq_empty_iff_formIdentical_zero y⟩

/-- A pre-game `x` is older (simpler) than `y` when `g(x) < g(y)`. -/
def IsOlder (x y : PGame.{u}) : Prop := generation x < generation y

theorem isOlder_def (x y : PGame.{u}) : IsOlder x y = (generation x < generation y) := by rfl

@[simp, grind =] theorem isOlder_iff {x y : PGame.{u}} :
    IsOlder x y ↔ generation x < generation y := by rfl

/-- The Dalí map `d : 𝒟 → 𝒮` sending a dyadic rational `q` to its canonical short surreal pre-game
form `q.toPGame`. -/
def dali (q : Dyadic) : PGame.{u} := q.toPGame

theorem dali_def (q : Dyadic) : (dali q : PGame.{u}) = q.toPGame := by rfl

@[simp, grind =] theorem dali_zero : (dali 0 : PGame.{u}) = 0 := by
  rw [dali_def, Dyadic.toPGame_zero]

@[simp, grind =] theorem dali_one : (dali 1 : PGame.{u}) = 1 := by
  rw [dali_def, Dyadic.toPGame_one]

@[simp, grind =] theorem dali_intCast (z : ℤ) : (dali (z : Dyadic) : PGame.{u}) = z.toPGame := by
  rw [dali_def, Dyadic.toPGame_intCast]

@[simp, grind =] theorem dali_neg (q : Dyadic) : (dali (-q) : PGame.{u}) = -dali q := by
  rw [dali_def, dali_def, Dyadic.toPGame_neg]

/-- Every canonical Dalí form `dali q` is short. -/
instance instIsShortDali (q : Dyadic) : PGame.IsShort (dali q : PGame.{u}) := by
  rw [dali_def]; infer_instance

/-- Every canonical Dalí form `dali q` is numeric. -/
instance instIsNumericDali (q : Dyadic) : PGame.IsNumeric (dali q : PGame.{u}) := by
  rw [dali_def]; infer_instance

@[simp, grind =] theorem generation_dali (q : Dyadic) :
    generation (dali q : PGame.{u}) = q.surrealBirthday := by
  rw [← Nat.cast_inj (R := Ordinal.{u}), natCast_generation_of_isShort, dali_def,
    Dyadic.birthday_toPGame]

@[simp, grind =] theorem surrealMk_dali (q : Dyadic) :
    Surreal.mk (dali q : PGame.{u}) = Dyadic.toSurreal q := by
  rw [← Dyadic.surrealMk_toPGame, Surreal.mk_eq_mk, dali_def]

@[simp, grind =] theorem dali_le_iff {a b : Dyadic} : (dali a : PGame.{u}) ≤ dali b ↔ a ≤ b := by
  rw [dali_def, dali_def, Dyadic.toPGame_le_iff]

@[simp, grind =] theorem dali_lt_iff {a b : Dyadic} : (dali a : PGame.{u}) < dali b ↔ a < b := by
  rw [dali_def, dali_def, Dyadic.toPGame_lt_iff]

@[simp, grind =] theorem dali_equiv_iff {a b : Dyadic} :
    (dali a : PGame.{u}).Equiv (dali b) ↔ a = b := by
  rw [dali_def, dali_def, Dyadic.toPGame_equiv_iff]

/-- Injectivity of the Dalí canonical form map `dali : Dyadic → PGame.{u}`. -/
theorem dali_injective : Function.Injective (dali : Dyadic → PGame.{u}) :=
  fun _ _ h ↦ dali_equiv_iff.mp (h ▸ PGame.Equiv.refl _)

/-- A pre-game `x` is a canonical Dalí form (`x ∈ 𝒞`) if `x = dali q` for some `q : Dyadic`. -/
def IsCanonicalForm (x : PGame.{u}) : Prop := ∃ q : Dyadic, x = dali q

theorem isCanonicalForm_def (x : PGame.{u}) :
    IsCanonicalForm x = (∃ q : Dyadic, x = dali q) := by rfl

@[simp, grind =] theorem isCanonicalForm_iff {x : PGame.{u}} :
    IsCanonicalForm x ↔ ∃ q : Dyadic, x = dali q := by rfl

/-- There are `2 ^ k` canonical dyadic surreal forms in generation `k`. -/
theorem card_canonicalForms_of_generation (k : ℕ) :
    (Dyadic.finsetOfSurrealBirthday k).card = 2 ^ k ∧
      ∀ q ∈ Dyadic.finsetOfSurrealBirthday k, generation (dali q : PGame.{u}) = k :=
  ⟨Dyadic.card_finsetOfSurrealBirthday k, fun q hq ↦ by
    rw [generation_dali, Dyadic.mem_finsetOfSurrealBirthday.mp hq]⟩

/-- The non-canonical short surreal form `{1 / 2, 1 | 2}` of value `3 / 2` depicted in Figure 1. -/
def figOneForm : PGame.{u} := (dali (Dyadic.ofOdd 3 1 rfl)).insertLeft PGame.half

theorem figOneForm_def :
    (figOneForm : PGame.{u}) = (dali (Dyadic.ofOdd 3 1 rfl)).insertLeft PGame.half := by rfl

/-- `figOneForm` is short. -/
instance instIsShortFigOneForm : PGame.IsShort (figOneForm : PGame.{u}) := by
  rw [figOneForm_def, PGame.insertLeft_def, PGame.isShort_mk_iff]
  refine ⟨inferInstance, inferInstance, fun o ↦ ?_, fun j ↦ PGame.IsShort.moveRight _ j⟩
  cases o <;> simp only [Option.elim] <;> infer_instance

private theorem half_lt_three_halves :
    (PGame.half : PGame.{u}) < dali (Dyadic.ofOdd 3 1 rfl) := by
  have h1 : Dyadic.ofIntWithPrec 1 1 = Dyadic.ofOdd 1 1 rfl := rfl
  have h3 : Dyadic.ofIntWithPrec 3 1 = Dyadic.ofOdd 3 1 rfl := rfl
  rw [← Dyadic.toPGame_half, dali_def, Dyadic.toPGame_lt_iff, ← h1, ← h3,
    ← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
    Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
  norm_num

/-- `figOneForm` is numeric. -/
instance instIsNumericFigOneForm : PGame.IsNumeric (figOneForm : PGame.{u}) := by
  rw [figOneForm_def, PGame.insertLeft_def, PGame.isNumeric_mk_iff]
  refine ⟨fun o j ↦ ?_, fun o ↦ ?_, fun j ↦ PGame.IsNumeric.moveRight _ j⟩
  · cases o with
    | none => exact half_lt_three_halves.trans (PGame.IsNumeric.lt_moveRight _ j)
    | some i => exact PGame.IsNumeric.moveLeft_lt_moveRight _ i j
  · cases o <;> simp only [Option.elim] <;> infer_instance

/-- `figOneForm` has Conway value `3 / 2`: it is value-equivalent to `dali (3 / 2)`. -/
theorem figOneForm_equiv_three_halves :
    (figOneForm : PGame.{u}).Equiv (dali (Dyadic.ofOdd 3 1 rfl)) := by
  rw [figOneForm_def]
  exact PGame.insertLeft_equiv_of_lf (PGame.IsNumeric.lf_iff_lt.mpr half_lt_three_halves)

/-- `figOneForm` has generation `3`. -/
theorem generation_figOneForm : generation (figOneForm : PGame.{u}) = 3 := by
  have h32 : (dali (Dyadic.ofOdd 3 1 rfl) : PGame.{u}).birthday = ((3 : ℕ) : Ordinal.{u}) := by
    rw [dali_def, Dyadic.birthday_toPGame]
    exact congrArg Nat.cast (by rw [Dyadic.surrealBirthday_def]; decide)
  have hhalf : (PGame.half : PGame.{u}).birthday = ((2 : ℕ) : Ordinal.{u}) := by
    rw [← Dyadic.toPGame_half, Dyadic.birthday_toPGame]
    exact congrArg Nat.cast (by rw [Dyadic.surrealBirthday_def]; decide)
  rw [← Nat.cast_inj (R := Ordinal.{u}), natCast_generation_of_isShort, figOneForm_def,
    PGame.insertLeft_def]
  let z : PGame.{u} := PGame.mk (Option (dali (Dyadic.ofOdd 3 1 rfl) : PGame.{u}).LeftMoves)
    (dali (Dyadic.ofOdd 3 1 rfl) : PGame.{u}).RightMoves
    (fun o ↦ o.elim PGame.half (dali (Dyadic.ofOdd 3 1 rfl) : PGame.{u}).moveLeft)
    (dali (Dyadic.ofOdd 3 1 rfl) : PGame.{u}).moveRight
  change z.birthday = ((3 : ℕ) : Ordinal.{u})
  refine le_antisymm (PGame.birthday_le_iff.mpr ⟨fun o ↦ ?_, fun j ↦ ?_⟩) ?_
  · cases o with
    | none =>
      change (PGame.half : PGame.{u}).birthday < ((3 : ℕ) : Ordinal.{u})
      rw [hhalf]; exact Nat.cast_lt.mpr (by decide)
    | some i =>
      change ((dali (Dyadic.ofOdd 3 1 rfl) : PGame.{u}).moveLeft i).birthday <
        ((3 : ℕ) : Ordinal.{u})
      exact (PGame.birthday_moveLeft_lt (dali (Dyadic.ofOdd 3 1 rfl)) i).trans_eq h32
  · change ((dali (Dyadic.ofOdd 3 1 rfl) : PGame.{u}).moveRight j).birthday <
      ((3 : ℕ) : Ordinal.{u})
    exact (PGame.birthday_moveRight_lt (dali (Dyadic.ofOdd 3 1 rfl)) j).trans_eq h32
  · rw [← h32]
    exact PGame.birthday_le_iff.mpr
      ⟨fun i ↦ PGame.birthday_moveLeft_lt z (some i), fun j ↦ PGame.birthday_moveRight_lt z j⟩

/-- `figOneForm` is value-equivalent (`≡`) to `dali (3 / 2)` without being hereditarily form
identical (`==`) to `dali (3 / 2)`. -/
theorem not_formIdentical_figOneForm_three_halves :
    ¬ FormIdentical (figOneForm : PGame.{u}) (dali (Dyadic.ofOdd 3 1 rfl)) := by
  intro h
  have h1 : Dyadic.ofIntWithPrec ((3 : ℤ) / 2) (0 : ℕ) = ((1 : ℤ) : Dyadic) := by
    rw [← Dyadic.toRat_inj, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow, Dyadic.toRat_intCast]
    norm_num
  have h32_eq : (dali (Dyadic.ofOdd 3 1 rfl) : PGame.{u}) =
      PGame.mk PUnit PUnit (fun _ ↦ 1)
        (fun _ ↦ (Dyadic.ofIntWithPrec ((3 : ℤ) / 2 + 1) (0 : ℕ)).toPGame) := by
    rw [dali_def]
    have h0 := Dyadic.toPGame_ofOdd_succ.{u} 3 0 (by decide)
    rw [h1, Dyadic.toPGame_intCast, Int.toPGame_one] at h0; exact h0
  rw [figOneForm_def, PGame.insertLeft_def] at h
  obtain ⟨i', hi'⟩ := (formIdentical_iff.mp h).1 none
  simp only [Option.elim, PGame.moveLeft_mk] at hi'
  rw [PGame.moveLeft_of_eq_mk h32_eq
    ((congrArg PGame.LeftMoves h32_eq).trans (PGame.leftMoves_mk _ _ _ _))] at hi'
  have hgen := hi'.generation_eq
  have hhalf : generation (PGame.half : PGame.{u}) = 2 := by
    rw [← Dyadic.toPGame_half, ← dali_def, generation_dali, Dyadic.surrealBirthday_def]; decide
  rw [hhalf, generation_one] at hgen; omega

end Papers.arxiv_2504_07152
