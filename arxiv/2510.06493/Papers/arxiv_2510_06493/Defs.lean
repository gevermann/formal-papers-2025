module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Nilsson, "The Pattern Complexity of
   the Sierpiński Triangle", arXiv:2510.06493, https://arxiv.org/abs/2510.06493. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card

import PaperLib.Data.Nat.Popcount

/-!
# Core Definitions for Pattern Complexity of the Sierpiński Triangle

This module defines triangular grid pattern shapes, the substitution $\mu$, the super-tiles
$T_n = \mu^n(\Delta_1)$, the limiting Sierpiński triangle $T$, subpattern extraction, pattern
sets $P(\alpha, T, n)$, super-tile phase subsets $P_{r,c}(\alpha, T, n)$, and special boundary
patterns, together with the bitwise / Pascal-mod-2 characterization and $D_3$ symmetry of $T_k$.

## Main declarations

* `PatternShape`: the five shapes $\mathcal{A}$ (upward/downward, optional corner cuts).
* `TriPattern`: finite triangular patterns of a given shape and size.
* `substUp`, `substDown`: the substitution rule $\mu$ on upward and downward patterns.
* `sierpinskiSuperTile`, `sierpinskiTriangle`: $T_n$ and the infinite Sierpiński triangle $T$.
* `sierpinskiSuperTile_reflect`, `sierpinskiSuperTile_rot120`: dihedral $D_3$ symmetry of $T_n$.
* `extractPattern`, `patternSet`, `phasePatternSet`, `patternCount`: pattern sets and counts
  $A_n, B_n, C_n, D_n, A'_n$.

## Source correspondence

* Equation `(1)` (`eq:DefOfMu`) and Section 2 (`SierpinskiComplexity.tex`, lines 62–377).
* Section 3 (`I`, `P_{r,c}`, special pattern notations, lines 472–692).
* Section 4 (`A_n, B_n, C_n, D_n, A'_n`, lines 973–986).
-/

public section

namespace Papers.arxiv_2510_06493

/-- The five subpattern shapes $\mathcal{A}$: uncut upward, upward with top corner cut, upward
with both lower corners cut, upward with all three corners cut, and uncut downward. -/
inductive PatternShape : Type
  | upFull
  | upTop
  | upLower
  | upAll
  | downFull
  deriving DecidableEq, Repr

/-- Enumerate all five shapes as a finite list. -/
def PatternShape.all : List PatternShape :=
  [.upFull, .upTop, .upLower, .upAll, .downFull]

instance : Fintype PatternShape where
  elems := ⟨PatternShape.all, by unfold PatternShape.all; decide⟩
  complete x := by unfold PatternShape.all; cases x <;> decide

/-- `true` for the four upward-oriented pattern shapes and `false` for `downFull`. -/
def PatternShape.isUpward : PatternShape → Bool
  | .downFull => false
  | _ => true

@[simp]
lemma PatternShape.isUpward_upFull : PatternShape.upFull.isUpward = true := by rfl

@[simp]
lemma PatternShape.isUpward_upTop : PatternShape.upTop.isUpward = true := by rfl

@[simp]
lemma PatternShape.isUpward_upLower : PatternShape.upLower.isUpward = true := by rfl

@[simp]
lemma PatternShape.isUpward_upAll : PatternShape.upAll.isUpward = true := by rfl

@[simp]
lemma PatternShape.isUpward_downFull : PatternShape.downFull.isUpward = false := by rfl

/-- Membership of unit-triangle coordinates `(i, j)` in a pattern of shape `α` and size `n`. -/
def inShape (α : PatternShape) (n i j : ℕ) : Prop :=
  match α with
  | .upFull => i < n ∧ j ≤ 2 * i
  | .upTop => i < n ∧ j ≤ 2 * i ∧ ¬ (i = 0 ∧ j = 0)
  | .upLower => i < n ∧ j ≤ 2 * i ∧ ¬ (i = n - 1 ∧ (j = 0 ∨ j = 2 * (n - 1)))
  | .upAll => i < n ∧ j ≤ 2 * i ∧ ¬ (i = 0 ∧ j = 0) ∧
      ¬ (i = n - 1 ∧ (j = 0 ∨ j = 2 * (n - 1)))
  | .downFull => i < n ∧ j ≤ 2 * (n - 1 - i)

@[simp]
lemma inShape_upFull (n i j : ℕ) : inShape .upFull n i j ↔ i < n ∧ j ≤ 2 * i := by rfl

@[simp]
lemma inShape_upTop (n i j : ℕ) :
    inShape .upTop n i j ↔ i < n ∧ j ≤ 2 * i ∧ ¬ (i = 0 ∧ j = 0) := by rfl

@[simp]
lemma inShape_upLower (n i j : ℕ) :
    inShape .upLower n i j ↔
      i < n ∧ j ≤ 2 * i ∧ ¬ (i = n - 1 ∧ (j = 0 ∨ j = 2 * (n - 1))) := by rfl

@[simp]
lemma inShape_upAll (n i j : ℕ) :
    inShape .upAll n i j ↔
      i < n ∧ j ≤ 2 * i ∧ ¬ (i = 0 ∧ j = 0) ∧
        ¬ (i = n - 1 ∧ (j = 0 ∨ j = 2 * (n - 1))) := by rfl

@[simp]
lemma inShape_downFull (n i j : ℕ) :
    inShape .downFull n i j ↔ i < n ∧ j ≤ 2 * (n - 1 - i) := by rfl

instance instDecidableInShape (α : PatternShape) (n i j : ℕ) :
    Decidable (inShape α n i j) := by
  cases α
  · exact decidable_of_iff' _ (inShape_upFull n i j)
  · exact decidable_of_iff' _ (inShape_upTop n i j)
  · exact decidable_of_iff' _ (inShape_upLower n i j)
  · exact decidable_of_iff' _ (inShape_upAll n i j)
  · exact decidable_of_iff' _ (inShape_downFull n i j)

lemma inShape_lt_height {α : PatternShape} {n i j : ℕ} (h : inShape α n i j) : i < n := by
  cases α <;> simp only [inShape_upFull, inShape_upTop, inShape_upLower, inShape_upAll,
    inShape_downFull] at h <;> exact h.1

lemma inShape_le_width {α : PatternShape} {n i j : ℕ} (h : inShape α n i j) : j ≤ 2 * n := by
  cases α <;> simp only [inShape_upFull, inShape_upTop, inShape_upLower, inShape_upAll,
    inShape_downFull] at h <;> omega

lemma inShape_upFull_of_inShape {α : PatternShape} (hup : α.isUpward = true) {n i j : ℕ}
    (h : inShape α n i j) : inShape .upFull n i j := by
  cases α
  · exact h
  · rw [inShape_upTop] at h; rw [inShape_upFull]; exact ⟨h.1, h.2.1⟩
  · rw [inShape_upLower] at h; rw [inShape_upFull]; exact ⟨h.1, h.2.1⟩
  · rw [inShape_upAll] at h; rw [inShape_upFull]; exact ⟨h.1, h.2.1⟩
  · simp at hup

/-- Whether unit triangle `(i, j)` in a pattern of shape `α` is upward-oriented (`true`) or
downward-oriented (`false`). -/
def isUpwardCell (α : PatternShape) (_i j : ℕ) : Bool :=
  if α.isUpward then decide (j % 2 = 0) else decide (j % 2 = 1)

lemma isUpwardCell_def (α : PatternShape) (i j : ℕ) :
    isUpwardCell α i j =
      if α.isUpward then decide (j % 2 = 0) else decide (j % 2 = 1) := by rfl

@[simp]
lemma isUpwardCell_of_isUpward {α : PatternShape} (h : α.isUpward = true) (i j : ℕ) :
    isUpwardCell α i j = decide (j % 2 = 0) := by
  simp [isUpwardCell_def, h]

@[simp]
lemma isUpwardCell_downFull (i j : ℕ) :
    isUpwardCell .downFull i j = decide (j % 2 = 1) := by rfl

/-- A finite triangular grid pattern of shape `α` and size `n`, assigning each valid unit
triangle a fill state (`true` = filled, `false` = unfilled) and normalizing out-of-shape cells
to `false`. -/
@[ext]
structure TriPattern (α : PatternShape) (n : ℕ) : Type where
  /-- Fill state at grid position `(i, j)`. -/
  cell : ℕ → ℕ → Bool
  /-- Positions outside the shape `α` of size `n` are normalized to `false`. -/
  cell_eq_false_of_not_mem : ∀ i j, ¬ inShape α n i j → cell i j = false

/-- Construct a `TriPattern` from any cell predicate, masking outside `inShape α n`. -/
def TriPattern.mkOf (α : PatternShape) (n : ℕ) (f : ℕ → ℕ → Bool) : TriPattern α n where
  cell i j := if inShape α n i j then f i j else false
  cell_eq_false_of_not_mem i j h := by simp [h]

lemma TriPattern.mkOf_cell_eq_ite (α : PatternShape) (n : ℕ) (f : ℕ → ℕ → Bool) (i j : ℕ) :
    (TriPattern.mkOf α n f).cell i j = if inShape α n i j then f i j else false := by rfl

@[simp]
lemma TriPattern.mkOf_cell_of_mem {α : PatternShape} {n : ℕ} {f : ℕ → ℕ → Bool} {i j : ℕ}
    (h : inShape α n i j) : (TriPattern.mkOf α n f).cell i j = f i j := by
  rw [TriPattern.mkOf_cell_eq_ite, ite_eq_left h]

@[simp]
lemma TriPattern.mkOf_cell_of_not_mem {α : PatternShape} {n : ℕ} {f : ℕ → ℕ → Bool} {i j : ℕ}
    (h : ¬ inShape α n i j) : (TriPattern.mkOf α n f).cell i j = false := by
  rw [TriPattern.mkOf_cell_eq_ite, ite_eq_right h]

lemma TriPattern.ext_iff_fin {α : PatternShape} {n : ℕ} {p q : TriPattern α n} :
    p = q ↔ ∀ i : Fin n, ∀ j : Fin (2 * n + 1), p.cell i.1 j.1 = q.cell i.1 j.1 := by
  constructor
  · rintro rfl _ _; rfl
  · intro h
    ext i j
    by_cases hij : inShape α n i j
    · exact h ⟨i, inShape_lt_height hij⟩ ⟨j, Nat.lt_succ_of_le (inShape_le_width hij)⟩
    · rw [p.cell_eq_false_of_not_mem i j hij, q.cell_eq_false_of_not_mem i j hij]

instance instDecidableEqTriPattern (α : PatternShape) (n : ℕ) :
    DecidableEq (TriPattern α n) := fun p q ↦
  decidable_of_iff (∀ i : Fin n, ∀ j : Fin (2 * n + 1), p.cell i.1 j.1 = q.cell i.1 j.1)
    TriPattern.ext_iff_fin.symm

/-- Equivalence between `TriPattern α n` and bounded masked Boolean tables. -/
def TriPattern.equivSubtype (α : PatternShape) (n : ℕ) :
    TriPattern α n ≃
      { f : Fin n → Fin (2 * n + 1) → Bool //
        ∀ i j, ¬ inShape α n i.1 j.1 → f i j = false } where
  toFun p :=
    ⟨fun i j ↦ p.cell i.1 j.1, fun i j hij ↦ p.cell_eq_false_of_not_mem i.1 j.1 hij⟩
  invFun f :=
    TriPattern.mkOf α n fun i j ↦
      if hi : i < n then if hj : j < 2 * n + 1 then f.1 ⟨i, hi⟩ ⟨j, hj⟩ else false else false
  left_inv p := by
    ext i j
    dsimp only
    by_cases hij : inShape α n i j
    · have hi : i < n := inShape_lt_height hij
      have hj : j < 2 * n + 1 := Nat.lt_succ_of_le (inShape_le_width hij)
      rw [TriPattern.mkOf_cell_of_mem hij, dite_eq_left hi, dite_eq_left hj]
    · rw [TriPattern.mkOf_cell_of_not_mem hij, p.cell_eq_false_of_not_mem i j hij]
  right_inv f := by
    ext i j
    dsimp only
    by_cases hij : inShape α n i.1 j.1
    · rw [TriPattern.mkOf_cell_of_mem hij, dite_eq_left i.2, dite_eq_left j.2]
    · rw [TriPattern.mkOf_cell_of_not_mem hij, f.2 i j hij]

instance instFintypeTriPattern (α : PatternShape) (n : ℕ) : Fintype (TriPattern α n) :=
  Fintype.ofEquiv _ (TriPattern.equivSubtype α n).symm

/-- Reindex a `TriPattern` along an equality of sizes. -/
def TriPattern.castSize {α : PatternShape} {m n : ℕ} (h : m = n) (p : TriPattern α m) :
    TriPattern α n :=
  h ▸ p

@[simp]
lemma TriPattern.castSize_cell {α : PatternShape} {m n : ℕ} (h : m = n)
    (p : TriPattern α m) (i j : ℕ) : (p.castSize h).cell i j = p.cell i j := by
  subst h; rfl

/-- The local $2 \times 2$ substitution rule $\mu$ on a single unit triangle `(isUp, filled)`
at local fine coordinates `(δr, δc)`. -/
def unitSubst (isUp filled : Bool) (δr δc : ℕ) : Bool :=
  if isUp then
    if filled then
      decide ((δr = 0 ∧ δc = 0) ∨ (δr = 1 ∧ (δc = 0 ∨ δc = 2)))
    else false
  else false

lemma unitSubst_def (isUp filled : Bool) (δr δc : ℕ) :
    unitSubst isUp filled δr δc =
      if isUp then
        if filled then
          decide ((δr = 0 ∧ δc = 0) ∨ (δr = 1 ∧ (δc = 0 ∨ δc = 2)))
        else false
      else false := by rfl

@[simp]
lemma unitSubst_false_right (isUp : Bool) (δr δc : ℕ) :
    unitSubst isUp false δr δc = false := by
  cases isUp <;> simp [unitSubst_def]

@[simp]
lemma unitSubst_false_left (filled : Bool) (δr δc : ℕ) :
    unitSubst false filled δr δc = false := by
  simp [unitSubst_def]

@[simp]
lemma unitSubst_true_true (δr δc : ℕ) :
    unitSubst true true δr δc =
      decide ((δr = 0 ∧ δc = 0) ∨ (δr = 1 ∧ (δc = 0 ∨ δc = 2))) := by rfl

/-- Action of the substitution $\mu$ on an upward-oriented grid `g : ℕ → ℕ → Bool`. -/
def substUpGrid (g : ℕ → ℕ → Bool) (r' c' : ℕ) : Bool :=
  if c' % 2 = 1 then false
  else if r' % 2 = 0 ∧ (c' / 2) % 2 = 1 then false
  else g (r' / 2) (2 * ((c' / 2) / 2))

lemma substUpGrid_def (g : ℕ → ℕ → Bool) (r' c' : ℕ) :
    substUpGrid g r' c' =
      if c' % 2 = 1 then false
      else if r' % 2 = 0 ∧ (c' / 2) % 2 = 1 then false
      else g (r' / 2) (2 * ((c' / 2) / 2)) := by rfl

@[simp]
lemma substUpGrid_odd_col (g : ℕ → ℕ → Bool) (r' c' : ℕ) (hc : c' % 2 = 1) :
    substUpGrid g r' c' = false := by
  rw [substUpGrid_def, ite_eq_left hc]

@[simp]
lemma substUpGrid_even_two_mod_four (g : ℕ → ℕ → Bool) (s t : ℕ) :
    substUpGrid g (2 * s) (4 * t + 2) = false := by
  rw [substUpGrid_def, ite_eq_right (by omega), ite_eq_left (by omega)]

@[simp]
lemma substUpGrid_even_four_mul (g : ℕ → ℕ → Bool) (s t : ℕ) :
    substUpGrid g (2 * s) (4 * t) = g s (2 * t) := by
  rw [substUpGrid_def, ite_eq_right (by omega), ite_eq_right (by omega),
    show 2 * s / 2 = s by omega, show 4 * t / 2 / 2 = t by omega]

@[simp]
lemma substUpGrid_odd_four_mul (g : ℕ → ℕ → Bool) (s t : ℕ) :
    substUpGrid g (2 * s + 1) (4 * t) = g s (2 * t) := by
  rw [substUpGrid_def, ite_eq_right (by omega), ite_eq_right (by omega),
    show (2 * s + 1) / 2 = s by omega, show 4 * t / 2 / 2 = t by omega]

@[simp]
lemma substUpGrid_odd_four_mul_add_two (g : ℕ → ℕ → Bool) (s t : ℕ) :
    substUpGrid g (2 * s + 1) (4 * t + 2) = g s (2 * t) := by
  rw [substUpGrid_def, ite_eq_right (by omega), ite_eq_right (by omega),
    show (2 * s + 1) / 2 = s by omega, show (4 * t + 2) / 2 / 2 = t by omega]

lemma substUpGrid_eq_unitSubst_up (g : ℕ → ℕ → Bool) (s t δr δc : ℕ) (hδr : δr < 2)
    (hδc : δc ≤ 2 * δr) :
    substUpGrid g (2 * s + δr) (4 * t + δc) = unitSubst true (g s (2 * t)) δr δc := by
  rcases Nat.lt_trichotomy δr 1 with h0 | rfl | h2
  · have hδr0 : δr = 0 := by omega
    have hδc0 : δc = 0 := by omega
    subst hδr0; subst hδc0
    cases h : g s (2 * t) <;> simp [h]
  · rcases (by omega : δc = 0 ∨ δc = 1 ∨ δc = 2) with rfl | rfl | rfl
    · cases h : g s (2 * t) <;> simp [h]
    · have ho : (4 * t + 1) % 2 = 1 := by omega
      rw [substUpGrid_odd_col g _ _ ho]
      cases g s (2 * t) <;> simp
    · cases h : g s (2 * t) <;> simp [h]
  · omega

lemma substUpGrid_eq_unitSubst_down (g : ℕ → ℕ → Bool) (s t δr δc : ℕ) (hδr : δr < 2)
    (hδc : δc ≤ 2 * (1 - δr)) :
    substUpGrid g (2 * s + δr) (4 * t + 1 + 2 * δr + δc) = false := by
  rcases (by omega : δr = 0 ∨ δr = 1) with rfl | rfl
  · rcases (by omega : δc = 0 ∨ δc = 1 ∨ δc = 2) with rfl | rfl | rfl
    · exact substUpGrid_odd_col g _ _ (by omega)
    · rw [show 2 * s + 0 = 2 * s by omega, show 4 * t + 1 + 2 * 0 + 1 = 4 * t + 2 by omega]
      exact substUpGrid_even_two_mod_four g s t
    · exact substUpGrid_odd_col g _ _ (by omega)
  · have hδc0 : δc = 0 := by omega
    subst hδc0
    exact substUpGrid_odd_col g _ _ (by omega)

/-- Substitution $\mu$ on an uncut upward pattern of size `n`, producing size `2 * n`. -/
def substUp {n : ℕ} (x : TriPattern .upFull n) : TriPattern .upFull (2 * n) :=
  TriPattern.mkOf .upFull (2 * n) (substUpGrid x.cell)

lemma substUp_cell {n : ℕ} (x : TriPattern .upFull n) (r c : ℕ) :
    (substUp x).cell r c =
      if inShape .upFull (2 * n) r c then substUpGrid x.cell r c else false := by rfl

@[simp]
lemma substUp_cell_of_mem {n : ℕ} (x : TriPattern .upFull n) {r c : ℕ}
    (h : inShape .upFull (2 * n) r c) :
    (substUp x).cell r c = substUpGrid x.cell r c := by
  rw [substUp_cell, ite_eq_left h]

@[simp]
lemma substUp_cell_of_not_mem {n : ℕ} (x : TriPattern .upFull n) {r c : ℕ}
    (h : ¬ inShape .upFull (2 * n) r c) :
    (substUp x).cell r c = false := by
  rw [substUp_cell, ite_eq_right h]

/-- Action of the substitution $\mu$ on a downward-oriented grid `g : ℕ → ℕ → Bool`. -/
def substDownGrid (g : ℕ → ℕ → Bool) (r' c' : ℕ) : Bool :=
  if c' % 2 = 0 then false
  else if r' % 2 = 0 ∧ (c' / 2) % 2 = 0 then false
  else g (r' / 2) (2 * ((c' / 2) / 2) + 1)

lemma substDownGrid_def (g : ℕ → ℕ → Bool) (r' c' : ℕ) :
    substDownGrid g r' c' =
      if c' % 2 = 0 then false
      else if r' % 2 = 0 ∧ (c' / 2) % 2 = 0 then false
      else g (r' / 2) (2 * ((c' / 2) / 2) + 1) := by rfl

@[simp]
lemma substDownGrid_even_col (g : ℕ → ℕ → Bool) (r' c' : ℕ) (hc : c' % 2 = 0) :
    substDownGrid g r' c' = false := by
  rw [substDownGrid_def, ite_eq_left hc]

@[simp]
lemma substDownGrid_even_one_mod_four (g : ℕ → ℕ → Bool) (s t : ℕ) :
    substDownGrid g (2 * s) (4 * t + 1) = false := by
  rw [substDownGrid_def, ite_eq_right (by omega), ite_eq_left (by omega)]

@[simp]
lemma substDownGrid_even_three_mod_four (g : ℕ → ℕ → Bool) (s t : ℕ) :
    substDownGrid g (2 * s) (4 * t + 3) = g s (2 * t + 1) := by
  rw [substDownGrid_def, ite_eq_right (by omega), ite_eq_right (by omega),
    show 2 * s / 2 = s by omega, show (4 * t + 3) / 2 / 2 = t by omega]

@[simp]
lemma substDownGrid_odd_one_mod_four (g : ℕ → ℕ → Bool) (s t : ℕ) :
    substDownGrid g (2 * s + 1) (4 * t + 1) = g s (2 * t + 1) := by
  rw [substDownGrid_def, ite_eq_right (by omega), ite_eq_right (by omega),
    show (2 * s + 1) / 2 = s by omega, show (4 * t + 1) / 2 / 2 = t by omega]

@[simp]
lemma substDownGrid_odd_three_mod_four (g : ℕ → ℕ → Bool) (s t : ℕ) :
    substDownGrid g (2 * s + 1) (4 * t + 3) = g s (2 * t + 1) := by
  rw [substDownGrid_def, ite_eq_right (by omega), ite_eq_right (by omega),
    show (2 * s + 1) / 2 = s by omega, show (4 * t + 3) / 2 / 2 = t by omega]

/-- Substitution $\mu$ on an uncut downward pattern of size `n`, producing size `2 * n`. -/
def substDown {n : ℕ} (x : TriPattern .downFull n) : TriPattern .downFull (2 * n) :=
  TriPattern.mkOf .downFull (2 * n) (substDownGrid x.cell)

lemma substDown_cell {n : ℕ} (x : TriPattern .downFull n) (r c : ℕ) :
    (substDown x).cell r c =
      if inShape .downFull (2 * n) r c then substDownGrid x.cell r c else false := by rfl

@[simp]
lemma substDown_cell_of_mem {n : ℕ} (x : TriPattern .downFull n) {r c : ℕ}
    (h : inShape .downFull (2 * n) r c) :
    (substDown x).cell r c = substDownGrid x.cell r c := by
  rw [substDown_cell, ite_eq_left h]

@[simp]
lemma substDown_cell_of_not_mem {n : ℕ} (x : TriPattern .downFull n) {r c : ℕ}
    (h : ¬ inShape .downFull (2 * n) r c) :
    (substDown x).cell r c = false := by
  rw [substDown_cell, ite_eq_right h]

/-- The $n$-th super-tile $T_n := \mu^n(\Delta_1)$ of size $2^n$. -/
def sierpinskiSuperTile : (n : ℕ) → TriPattern .upFull (2 ^ n)
  | 0 => TriPattern.mkOf .upFull 1 fun _ _ ↦ true
  | n + 1 => (substUp (sierpinskiSuperTile n)).castSize (by ring)

lemma sierpinskiSuperTile_zero :
    sierpinskiSuperTile 0 = TriPattern.mkOf .upFull 1 fun _ _ ↦ true := by rfl

lemma sierpinskiSuperTile_succ (n : ℕ) :
    sierpinskiSuperTile (n + 1) = (substUp (sierpinskiSuperTile n)).castSize (by ring) := by rfl

@[simp]
lemma sierpinskiSuperTile_succ_cell (n r c : ℕ) :
    (sierpinskiSuperTile (n + 1)).cell r c = (substUp (sierpinskiSuperTile n)).cell r c := by
  rw [sierpinskiSuperTile_succ, TriPattern.castSize_cell]

private lemma land_div_two_eq_iff (r k : ℕ) :
    (r &&& k = k) ↔
      ((r / 2) &&& (k / 2) = k / 2) ∧ ¬ (r % 2 = 0 ∧ k % 2 = 1) := by
  constructor
  · intro h
    refine ⟨Nat.eq_of_testBit_eq fun i ↦ ?_, ?_⟩
    · have hi := congrArg (fun x ↦ x.testBit (i + 1)) h
      simp only [Nat.testBit_and, Nat.testBit_div_two] at hi ⊢
      exact hi
    · rintro ⟨hr0, hk1⟩
      have h0 := congrArg (fun x ↦ x.testBit 0) h
      simp only [Nat.testBit_zero] at h0
      have h0p : k % 2 = 1 → r % 2 = 1 := by simpa using h0
      omega
  · rintro ⟨hdiv, hmod⟩
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp only [Nat.testBit_zero]
      by_cases hk : k % 2 = 1
      · have hr : r % 2 = 1 := by omega
        simp [hr, hk]
      · simp [hk]
    | succ i =>
      have hi := congrArg (fun x ↦ x.testBit i) hdiv
      simp only [Nat.testBit_and, Nat.testBit_div_two] at hi ⊢
      exact hi

private lemma land_eq_zero_div_two_iff (a b : ℕ) :
    (a &&& b = 0) ↔ ((a / 2) &&& (b / 2) = 0) ∧ ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
  constructor
  · intro h
    refine ⟨Nat.eq_of_testBit_eq fun i ↦ ?_, ?_⟩
    · have hi := congrArg (fun x ↦ x.testBit (i + 1)) h
      simp only [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_div_two] at hi ⊢
      exact hi
    · rintro ⟨ha1, hb1⟩
      have h0 := congrArg (fun x ↦ x.testBit 0) h
      simp only [Nat.testBit_zero] at h0
      have h0p : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by simpa using h0
      exact h0p ⟨ha1, hb1⟩
  · rintro ⟨hdiv, hmod⟩
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp only [Nat.testBit_zero]
      by_cases ha : a % 2 = 1
      · have hb : b % 2 ≠ 1 := fun h ↦ hmod ⟨ha, h⟩
        simp [ha, hb]
      · simp [ha]
    | succ i =>
      have hi := congrArg (fun x ↦ x.testBit i) hdiv
      simp only [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_div_two] at hi ⊢
      exact hi

private lemma land_eq_self_iff_land_sub_eq_zero :
    ∀ r k : ℕ, k ≤ r → ((r &&& k = k) ↔ (k &&& (r - k) = 0)) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro k hk
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hk0 : k = 0 := by omega
      subst hk0; simp
    · rw [land_div_two_eq_iff, land_eq_zero_div_two_iff]
      by_cases hbad : r % 2 = 0 ∧ k % 2 = 1
      · have hsub1 : (r - k) % 2 = 1 := by omega
        simp [hbad, hsub1]
      · have hdiv_le : k / 2 ≤ r / 2 := Nat.div_le_div_right hk
        have hsub_div : (r - k) / 2 = r / 2 - k / 2 := by omega
        have hno1 : ¬ (k % 2 = 1 ∧ (r - k) % 2 = 1) := by omega
        have hr_lt : r / 2 < r := Nat.div_lt_self hr (by norm_num)
        rw [hsub_div, ih (r / 2) hr_lt (k / 2) hdiv_le]
        simp [hbad, hno1]

/-- Exact bitwise characterization of $T_n$: `(r, c)` is filled iff `r < 2 ^ n`, `c ≤ 2 * r`,
`c` is even, and `(r &&& (c / 2)) = c / 2`. -/
theorem sierpinskiSuperTile_cell (n r c : ℕ) :
    (sierpinskiSuperTile n).cell r c =
      decide (r < 2 ^ n ∧ c ≤ 2 * r ∧ c % 2 = 0 ∧ (r &&& (c / 2)) = c / 2) := by
  induction n generalizing r c with
  | zero =>
    by_cases h : r = 0 ∧ c = 0
    · obtain ⟨rfl, rfl⟩ := h
      rw [sierpinskiSuperTile_zero, TriPattern.mkOf_cell_of_mem (by simp)]
      simp
    · have hnot : ¬ inShape .upFull 1 r c := by simp; omega
      have hfalse : ¬ (r < 2 ^ 0 ∧ c ≤ 2 * r ∧ c % 2 = 0 ∧ (r &&& (c / 2)) = c / 2) := by
        simp; omega
      rw [sierpinskiSuperTile_zero, TriPattern.mkOf_cell_of_not_mem hnot, decide_eq_false hfalse]
  | succ n ih =>
    rw [sierpinskiSuperTile_succ_cell]
    by_cases hin : inShape .upFull (2 * 2 ^ n) r c
    · rw [substUp_cell_of_mem _ hin]
      have hin' : r < 2 ^ (n + 1) ∧ c ≤ 2 * r := by
        rw [inShape_upFull] at hin
        exact ⟨by rw [Nat.pow_succ']; exact hin.1, hin.2⟩
      rw [substUpGrid_def]
      split_ifs with hc1 hrc
      · have hne : c % 2 ≠ 0 := by omega
        simp [hne]
      · have hnot : ¬ (r &&& (c / 2) = c / 2) := by
          rw [land_div_two_eq_iff]
          exact fun h ↦ h.2 hrc
        simp [hnot]
      · have hc0 : c % 2 = 0 := by omega
        have hnot : ¬ (r % 2 = 0 ∧ (c / 2) % 2 = 1) := hrc
        rw [ih (r / 2) (2 * ((c / 2) / 2))]
        have h1 : r / 2 < 2 ^ n ↔ r < 2 ^ (n + 1) := by
          rw [Nat.pow_succ']; omega
        have h2 : 2 * ((c / 2) / 2) ≤ 2 * (r / 2) := by omega
        have h3 : (2 * ((c / 2) / 2)) % 2 = 0 := by omega
        have h4 : (2 * ((c / 2) / 2)) / 2 = (c / 2) / 2 := by omega
        rw [decide_eq_decide]
        simp only [hin'.1, hin'.2, hc0, true_and, h1, h2, h3, h4]
        exact (and_iff_left hnot).symm.trans (land_div_two_eq_iff r (c / 2)).symm
    · have hfalse : ¬ (r < 2 ^ (n + 1) ∧ c ≤ 2 * r ∧ c % 2 = 0 ∧ (r &&& (c / 2)) = c / 2) := by
        simp only [inShape_upFull, not_and, not_le] at hin
        intro ⟨hr, hc, _⟩
        have hr' : r < 2 * 2 ^ n := by rw [Nat.pow_succ'] at hr; exact hr
        exact (hin hr').not_ge hc
      rw [substUp_cell, ite_eq_right hin, decide_eq_false hfalse]

/-- The infinite Sierpiński triangle $T$, defined as the limit of the super-tiles $T_n$. -/
def sierpinskiTriangle (r c : ℕ) : Bool :=
  (sierpinskiSuperTile (r + 1)).cell r c

lemma sierpinskiTriangle_def (r c : ℕ) :
    sierpinskiTriangle r c = (sierpinskiSuperTile (r + 1)).cell r c := by rfl

lemma sierpinskiTriangle_eq_superTile (n r c : ℕ) (hr : r < 2 ^ n) :
    sierpinskiTriangle r c = (sierpinskiSuperTile n).cell r c := by
  have hr1 : r < 2 ^ (r + 1) := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num : 1 < 2))
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r))
  rw [sierpinskiTriangle_def, sierpinskiSuperTile_cell, sierpinskiSuperTile_cell]
  simp [hr, hr1]

theorem sierpinskiTriangle_eq_bitwise (r c : ℕ) :
    sierpinskiTriangle r c = decide (c ≤ 2 * r ∧ c % 2 = 0 ∧ (r &&& (c / 2)) = c / 2) := by
  have hr1 : r < 2 ^ (r + 1) := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num : 1 < 2))
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r))
  rw [sierpinskiTriangle_def, sierpinskiSuperTile_cell]
  simp [hr1]

@[simp]
lemma sierpinskiTriangle_odd_col (r c : ℕ) (hc : c % 2 = 1) :
    sierpinskiTriangle r c = false := by
  rw [sierpinskiTriangle_eq_bitwise]
  simp [hc]

lemma sierpinskiTriangle_eq_false_of_gt {r c : ℕ} (hc : 2 * r < c) :
    sierpinskiTriangle r c = false := by
  rw [sierpinskiTriangle_eq_bitwise]
  simp [hc.not_ge]

/-- Equivalence between `sierpinskiTriangle` and Pascal's triangle modulo `2`. -/
theorem sierpinskiTriangle_eq_odd_choose (r c : ℕ) :
    sierpinskiTriangle r c = decide (c ≤ 2 * r ∧ c % 2 = 0 ∧ Odd (r.choose (c / 2))) := by
  rw [sierpinskiTriangle_eq_bitwise, decide_eq_decide]
  constructor
  · rintro ⟨hc, hc2, hland⟩
    refine ⟨hc, hc2, ?_⟩
    have hle : c / 2 ≤ r := by omega
    rw [← Nat.add_sub_cancel' hle, Nat.odd_choose_add_iff_land_eq_zero]
    exact (land_eq_self_iff_land_sub_eq_zero r (c / 2) hle).mp hland
  · rintro ⟨hc, hc2, hodd⟩
    refine ⟨hc, hc2, ?_⟩
    have hle : c / 2 ≤ r := by omega
    rw [← Nat.add_sub_cancel' hle, Nat.odd_choose_add_iff_land_eq_zero] at hodd
    exact (land_eq_self_iff_land_sub_eq_zero r (c / 2) hle).mpr hodd

/-- $T$ is a fixed point of the substitution $\mu$: `substUpGrid T = T`. -/
@[simp]
theorem substUpGrid_sierpinskiTriangle (r c : ℕ) :
    substUpGrid sierpinskiTriangle r c = sierpinskiTriangle r c := by
  have hlt : r / 2 < 2 ^ (r + 1) := by
    have hr1 : r < 2 ^ (r + 1) := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num : 1 < 2))
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r))
    omega
  have hr2 : r < 2 ^ (r + 2) := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num : 1 < 2))
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  by_cases hc : c ≤ 2 * r
  · have hin : inShape .upFull (2 * 2 ^ (r + 1)) r c := by
      rw [inShape_upFull]
      exact ⟨by rw [← Nat.pow_succ']; exact hr2, hc⟩
    rw [sierpinskiTriangle_eq_superTile (r + 2) r c hr2, sierpinskiSuperTile_succ_cell,
      substUp_cell_of_mem _ hin, substUpGrid_def, substUpGrid_def]
    split_ifs <;> simp [sierpinskiTriangle_eq_superTile (r + 1) _ _ hlt]
  · rw [sierpinskiTriangle_eq_false_of_gt (by omega), substUpGrid_def]
    split_ifs with hc1 hrc
    · rfl
    · rfl
    · have hgt : 2 * (r / 2) < 2 * ((c / 2) / 2) := by omega
      exact sierpinskiTriangle_eq_false_of_gt hgt

/-- Local $2 \times 2$ super-tile identities for $T$ used throughout Section 3 and Section 4. -/
@[simp]
lemma sierpinskiTriangle_even_two_mod_four (s t : ℕ) :
    sierpinskiTriangle (2 * s) (4 * t + 2) = false := by
  rw [← substUpGrid_sierpinskiTriangle, substUpGrid_even_two_mod_four]

@[simp]
lemma sierpinskiTriangle_even_four_mul (s t : ℕ) :
    sierpinskiTriangle (2 * s) (4 * t) = sierpinskiTriangle s (2 * t) := by
  rw [← substUpGrid_sierpinskiTriangle (2 * s) (4 * t), substUpGrid_even_four_mul]

@[simp]
lemma sierpinskiTriangle_odd_four_mul (s t : ℕ) :
    sierpinskiTriangle (2 * s + 1) (4 * t) = sierpinskiTriangle s (2 * t) := by
  rw [← substUpGrid_sierpinskiTriangle (2 * s + 1) (4 * t), substUpGrid_odd_four_mul]

@[simp]
lemma sierpinskiTriangle_odd_four_mul_add_two (s t : ℕ) :
    sierpinskiTriangle (2 * s + 1) (4 * t + 2) = sierpinskiTriangle s (2 * t) := by
  rw [← substUpGrid_sierpinskiTriangle (2 * s + 1) (4 * t + 2), substUpGrid_odd_four_mul_add_two]

/-- Left-right reflection symmetry of the super-tile $T_k$. -/
theorem sierpinskiSuperTile_reflect (k r c : ℕ) (hr : r < 2 ^ k) (hc : c ≤ 2 * r) :
    (sierpinskiSuperTile k).cell r (2 * r - c) = (sierpinskiSuperTile k).cell r c := by
  rw [sierpinskiSuperTile_cell, sierpinskiSuperTile_cell, decide_eq_decide]
  simp only [hr, hc, true_and, Nat.sub_le (2 * r) c]
  by_cases hce : c % 2 = 0
  · have hce' : (2 * r - c) % 2 = 0 := by omega
    have hdiv : (2 * r - c) / 2 = r - c / 2 := by omega
    simp only [hce, hce', true_and, hdiv]
    have hle : c / 2 ≤ r := by omega
    have h1 := sierpinskiTriangle_eq_odd_choose r (2 * (r - c / 2))
    have h2 := sierpinskiTriangle_eq_odd_choose r c
    rw [sierpinskiTriangle_eq_bitwise] at h1 h2
    have h1' : (r &&& (r - c / 2)) = r - c / 2 ↔ Odd (r.choose (r - c / 2)) := by
      simpa [show 2 * (r - c / 2) ≤ 2 * r by omega] using h1
    have h2' : (r &&& (c / 2)) = c / 2 ↔ Odd (r.choose (c / 2)) := by
      simpa [hc, hce] using h2
    rw [h1', h2', Nat.choose_symm hle]
  · have hco' : (2 * r - c) % 2 ≠ 0 := by omega
    simp [hce, hco']

/-- $120^\circ$ cyclic barycentric symmetry of the super-tile $T_k$. -/
theorem sierpinskiSuperTile_rot120 (k r c : ℕ) (hr : r < 2 ^ k) (hc : c ≤ 2 * r)
    (heven : c % 2 = 0) :
    (sierpinskiSuperTile k).cell (2 ^ k - 1 - c / 2) (2 * (r - c / 2)) =
      (sierpinskiSuperTile k).cell r c := by
  have hle : c / 2 ≤ r := by omega
  have hr_le : r ≤ 2 ^ k - 1 := Nat.le_sub_one_of_lt hr
  have hk_le : c / 2 ≤ 2 ^ k - 1 := hle.trans hr_le
  have hr' : 2 ^ k - 1 - c / 2 < 2 ^ k := by omega
  have hc' : 2 * (r - c / 2) ≤ 2 * (2 ^ k - 1 - c / 2) := by omega
  rw [sierpinskiSuperTile_cell, sierpinskiSuperTile_cell, decide_eq_decide]
  simp only [hr, hr', hc, hc', heven, true_and,
    show (2 * (r - c / 2)) % 2 = 0 by omega,
    show (2 * (r - c / 2)) / 2 = r - c / 2 by omega]
  set a := 2 ^ k - 1 - r
  set b := c / 2
  set d := r - c / 2
  have hsub1 : (2 ^ k - 1 - b) - d = a := by omega
  have hsum_bd : b + d < 2 ^ k := by omega
  have h1 : (r &&& b = b) ↔ a.popcount + b.popcount + d.popcount = k := by
    have hre : r - b = d := rfl
    rw [land_eq_self_iff_land_sub_eq_zero r b hle, hre, Nat.and_comm]
    rw [← Nat.popcount_add_eq_iff_land_eq_zero]
    have hp := Nat.popcount_two_pow_sub_one_sub (k := k) hsum_bd
    have hcmp : 2 ^ k - 1 - (d + b) = a := by omega
    rw [Nat.add_comm b d, hcmp] at hp
    omega
  have h2 : ((2 ^ k - 1 - b) &&& d = d) ↔ a.popcount + b.popcount + d.popcount = k := by
    rw [land_eq_self_iff_land_sub_eq_zero (2 ^ k - 1 - b) d (by omega), hsub1, Nat.and_comm]
    rw [← Nat.popcount_add_eq_iff_land_eq_zero]
    have hp := Nat.popcount_two_pow_sub_one_sub (k := k) (show a + d < 2 ^ k by omega)
    have hcmp : 2 ^ k - 1 - (a + d) = b := by omega
    rw [hcmp] at hp
    omega
  exact h2.trans h1.symm

/-- Extract the subpattern `g[α, R, C, m]` from a grid `g : ℕ → ℕ → Bool`. For upward shapes,
local `(i, j)` maps to `(R + i, C + j)`; for `downFull`, `(i, j)` maps to
`(R + i, C + 2 * i + j)`. -/
def extractPattern (g : ℕ → ℕ → Bool) (α : PatternShape) (R C m : ℕ) : TriPattern α m :=
  TriPattern.mkOf α m fun i j ↦
    if α.isUpward then g (R + i) (C + j) else g (R + i) (C + 2 * i + j)

lemma extractPattern_cell (g : ℕ → ℕ → Bool) (α : PatternShape) (R C m i j : ℕ) :
    (extractPattern g α R C m).cell i j =
      if inShape α m i j then
        if α.isUpward then g (R + i) (C + j) else g (R + i) (C + 2 * i + j)
      else false := by rfl

@[simp]
lemma extractPattern_cell_of_upward {g : ℕ → ℕ → Bool} {α : PatternShape}
    (hup : α.isUpward = true) {R C m i j : ℕ} (hij : inShape α m i j) :
    (extractPattern g α R C m).cell i j = g (R + i) (C + j) := by
  rw [extractPattern_cell, ite_eq_left hij, ite_eq_left hup]

@[simp]
lemma extractPattern_cell_downFull {g : ℕ → ℕ → Bool} {R C m i j : ℕ}
    (hij : inShape .downFull m i j) :
    (extractPattern g .downFull R C m).cell i j = g (R + i) (C + 2 * i + j) := by
  rw [extractPattern_cell, ite_eq_left hij, ite_eq_right (by decide)]

@[simp]
lemma extractPattern_cell_of_not_mem {g : ℕ → ℕ → Bool} {α : PatternShape}
    {R C m i j : ℕ} (hij : ¬ inShape α m i j) :
    (extractPattern g α R C m).cell i j = false := by
  rw [extractPattern_cell, ite_eq_right hij]

/-- Validity of anchor `(R, C)` for placing a pattern of shape `α` and size `m` inside the
infinite upward triangular grid `T`. -/
def IsValidGridPos (α : PatternShape) (R C m : ℕ) : Prop :=
  if α.isUpward then C % 2 = 0 ∧ C ≤ 2 * R else C % 2 = 1 ∧ C + 2 * (m - 1) ≤ 2 * R

lemma IsValidGridPos_def (α : PatternShape) (R C m : ℕ) :
    IsValidGridPos α R C m =
      if α.isUpward then C % 2 = 0 ∧ C ≤ 2 * R else C % 2 = 1 ∧ C + 2 * (m - 1) ≤ 2 * R := by
  rfl

@[simp]
lemma isValidGridPos_of_isUpward {α : PatternShape} (hup : α.isUpward = true) (R C m : ℕ) :
    IsValidGridPos α R C m ↔ C % 2 = 0 ∧ C ≤ 2 * R := by
  rw [IsValidGridPos_def, ite_eq_left hup]

@[simp]
lemma isValidGridPos_downFull (R C m : ℕ) :
    IsValidGridPos .downFull R C m ↔ C % 2 = 1 ∧ C + 2 * (m - 1) ≤ 2 * R := by
  rw [IsValidGridPos_def, ite_eq_right (by decide)]

/-- Validity of anchor `(R, C)` for placing a pattern of shape `α` and size `m` inside an
upward container of size `M` (such as `T_k` with `M = 2 ^ k`). -/
def IsValidSuperTilePos (α : PatternShape) (M R C m : ℕ) : Prop :=
  IsValidGridPos α R C m ∧ R + m ≤ M

lemma isValidSuperTilePos_def (α : PatternShape) (M R C m : ℕ) :
    IsValidSuperTilePos α M R C m = (IsValidGridPos α R C m ∧ R + m ≤ M) := by rfl

@[simp]
lemma isValidSuperTilePos_iff (α : PatternShape) (M R C m : ℕ) :
    IsValidSuperTilePos α M R C m ↔ IsValidGridPos α R C m ∧ R + m ≤ M := by
  rw [isValidSuperTilePos_def]

instance instDecidableIsValidGridPos (α : PatternShape) (R C m : ℕ) :
    Decidable (IsValidGridPos α R C m) := by
  cases hup : α.isUpward
  · have hd : α = .downFull := by cases α <;> simp_all
    subst hd
    exact decidable_of_iff' _ (isValidGridPos_downFull R C m)
  · exact decidable_of_iff' _ (isValidGridPos_of_isUpward hup R C m)

instance instDecidableIsValidSuperTilePos (α : PatternShape) (M R C m : ℕ) :
    Decidable (IsValidSuperTilePos α M R C m) :=
  decidable_of_iff' _ (isValidSuperTilePos_iff α M R C m)

/-- The set $P(\alpha, T_k, m)$ of subpatterns of shape `α` and size `m` occurring in $T_k$. -/
def patternSetInSuperTile (α : PatternShape) (k m : ℕ) : Set (TriPattern α m) :=
  { u | ∃ R C, IsValidSuperTilePos α (2 ^ k) R C m ∧
      u = extractPattern (sierpinskiSuperTile k).cell α R C m }

lemma mem_patternSetInSuperTile {α : PatternShape} {k m : ℕ} {u : TriPattern α m} :
    u ∈ patternSetInSuperTile α k m ↔
      ∃ R C, IsValidSuperTilePos α (2 ^ k) R C m ∧
        u = extractPattern (sierpinskiSuperTile k).cell α R C m := by rfl

/-- Finite computable version of $P(\alpha, T_k, m)$ as a `Finset`. -/
def patternFinsetInSuperTile (α : PatternShape) (k m : ℕ) : Finset (TriPattern α m) :=
  ((Finset.range (2 ^ k + 1) ×ˢ Finset.range (2 * 2 ^ k + 1)).filter
    (fun p ↦ IsValidSuperTilePos α (2 ^ k) p.1 p.2 m)).image
      (fun p ↦ extractPattern (sierpinskiSuperTile k).cell α p.1 p.2 m)

lemma mem_patternFinsetInSuperTile {α : PatternShape} {k m : ℕ} {u : TriPattern α m} :
    u ∈ patternFinsetInSuperTile α k m ↔ u ∈ patternSetInSuperTile α k m := by
  simp only [patternFinsetInSuperTile, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, mem_patternSetInSuperTile]
  constructor
  · rintro ⟨⟨R, C⟩, ⟨_, hpos⟩, rfl⟩
    exact ⟨R, C, hpos, rfl⟩
  · rintro ⟨R, C, hpos, rfl⟩
    refine ⟨(R, C), ⟨⟨⟨?_, ?_⟩, hpos⟩, rfl⟩⟩
    · have := hpos.2; omega
    · rcases hpos with ⟨hg, hr⟩
      cases hup : α.isUpward
      · have hd : α = .downFull := by cases α <;> simp_all
        subst hd
        rw [isValidGridPos_downFull] at hg
        omega
      · rw [isValidGridPos_of_isUpward hup] at hg
        omega

/-- The set $P(\alpha, T, m)$ of subpatterns of shape `α` and size `m` occurring in $T$. -/
def patternSet (α : PatternShape) (m : ℕ) : Set (TriPattern α m) :=
  { u | ∃ R C, IsValidGridPos α R C m ∧ u = extractPattern sierpinskiTriangle α R C m }

lemma mem_patternSet {α : PatternShape} {m : ℕ} {u : TriPattern α m} :
    u ∈ patternSet α m ↔
      ∃ R C, IsValidGridPos α R C m ∧ u = extractPattern sierpinskiTriangle α R C m := by rfl

/-- The four super-tile phase index pairs $I = \{(0, 0), (1, 0), (1, 2), (2, 2)\}$. -/
def phaseIndices : Finset (ℕ × ℕ) :=
  {(0, 0), (1, 0), (1, 2), (2, 2)}

lemma phaseIndices_def : phaseIndices = {(0, 0), (1, 0), (1, 2), (2, 2)} := by rfl

@[simp]
lemma mem_phaseIndices {p : ℕ × ℕ} :
    p ∈ phaseIndices ↔ p = (0, 0) ∨ p = (1, 0) ∨ p = (1, 2) ∨ p = (2, 2) := by
  simp [phaseIndices_def]

/-- The super-tile phase subset $P_{r,c}(\alpha, T, m) \subseteq P(\alpha, T, m)$, consisting of
patterns appearing at coordinates congruent to `(r, c)` modulo `(2, 4)` relative to the
$2 \times 2$ super-tile grid of $T = \mu(T)$. -/
def phasePatternSet (r c : ℕ) (α : PatternShape) (m : ℕ) : Set (TriPattern α m) :=
  if α.isUpward then
    { u | ∃ R C, IsValidGridPos α R C m ∧ R % 2 = r % 2 ∧ C % 4 = c % 4 ∧
        u = extractPattern sierpinskiTriangle α R C m }
  else
    { u | ∃ R C, IsValidGridPos α R C m ∧ R % 2 = r % 2 ∧ C % 4 = (1 + 2 * r + c) % 4 ∧
        u = extractPattern sierpinskiTriangle α R C m }

lemma mem_phasePatternSet_upward {r c : ℕ} {α : PatternShape} (hup : α.isUpward = true)
    {m : ℕ} {u : TriPattern α m} :
    u ∈ phasePatternSet r c α m ↔
      ∃ R C, IsValidGridPos α R C m ∧ R % 2 = r % 2 ∧ C % 4 = c % 4 ∧
        u = extractPattern sierpinskiTriangle α R C m := by
  rw [phasePatternSet, ite_eq_left hup]; rfl

lemma mem_phasePatternSet_downFull {r c m : ℕ} {u : TriPattern .downFull m} :
    u ∈ phasePatternSet r c .downFull m ↔
      ∃ R C, IsValidGridPos .downFull R C m ∧ R % 2 = r % 2 ∧
        C % 4 = (1 + 2 * r + c) % 4 ∧ u = extractPattern sierpinskiTriangle .downFull R C m := by
  rw [phasePatternSet, ite_eq_right (by decide)]; rfl

lemma phasePatternSet_subset_patternSet (r c : ℕ) (α : PatternShape) (m : ℕ) :
    phasePatternSet r c α m ⊆ patternSet α m := by
  intro u hu
  cases hup : α.isUpward
  · have hd : α = .downFull := by cases α <;> simp_all
    subst hd
    rw [mem_phasePatternSet_downFull] at hu
    rcases hu with ⟨R, C, hpos, _, _, rfl⟩
    exact ⟨R, C, hpos, rfl⟩
  · rw [mem_phasePatternSet_upward hup] at hu
    rcases hu with ⟨R, C, hpos, _, _, rfl⟩
    exact ⟨R, C, hpos, rfl⟩

/-- Number of distinct patterns of shape `α` and size `n` in $T$. -/
noncomputable def patternCount (α : PatternShape) (n : ℕ) : ℕ :=
  (patternSet α n).ncard

lemma patternCount_def (α : PatternShape) (n : ℕ) :
    patternCount α n = (patternSet α n).ncard := by rfl

/-- $A_n = |P(\Delta, T, n)|$, number of distinct uncut upward patterns of size `n` in $T$. -/
noncomputable def countA (n : ℕ) : ℕ := patternCount .upFull n

/-- $B_n = |P(\Delta_{\mathrm{top}}, T, n)|$, number of top-cut upward patterns of size `n`. -/
noncomputable def countB (n : ℕ) : ℕ := patternCount .upTop n

/-- $C_n = |P(\Delta_{\mathrm{lower}}, T, n)|$, number of lower-cut upward patterns of size `n`. -/
noncomputable def countC (n : ℕ) : ℕ := patternCount .upLower n

/-- $D_n = |P(\Delta_{\mathrm{all}}, T, n)|$, number of all-corner-cut upward patterns of `n`. -/
noncomputable def countD (n : ℕ) : ℕ := patternCount .upAll n

/-- $A'_n = |P(\nabla, T, n)|$, number of uncut downward patterns of size `n` in $T$. -/
noncomputable def countA' (n : ℕ) : ℕ := patternCount .downFull n

@[simp] lemma countA_eq (n : ℕ) : countA n = patternCount .upFull n := by rfl
@[simp] lemma countB_eq (n : ℕ) : countB n = patternCount .upTop n := by rfl
@[simp] lemma countC_eq (n : ℕ) : countC n = patternCount .upLower n := by rfl
@[simp] lemma countD_eq (n : ℕ) : countD n = patternCount .upAll n := by rfl
@[simp] lemma countA'_eq (n : ℕ) : countA' n = patternCount .downFull n := by rfl

/-- The all-unfilled pattern of shape `α` and size `n`. -/
def unfilledPattern (α : PatternShape) (n : ℕ) : TriPattern α n :=
  TriPattern.mkOf α n fun _ _ ↦ false

@[simp]
lemma unfilledPattern_cell (α : PatternShape) (n i j : ℕ) :
    (unfilledPattern α n).cell i j = false := by
  by_cases h : inShape α n i j
  · rw [unfilledPattern, TriPattern.mkOf_cell_of_mem h]
  · rw [unfilledPattern, TriPattern.mkOf_cell_of_not_mem h]

/-- Pattern of shape `α` and size `n` filled only at the top cell `(0, 0)`. -/
def topCornerPattern (α : PatternShape) (n : ℕ) : TriPattern α n :=
  TriPattern.mkOf α n fun i j ↦ decide (i = 0 ∧ j = 0)

@[simp]
lemma topCornerPattern_cell (α : PatternShape) (n i j : ℕ) :
    (topCornerPattern α n).cell i j =
      if inShape α n i j then decide (i = 0 ∧ j = 0) else false := by rfl

/-- Pattern of shape `α` and size `n` filled only at the bottom-left corner `(n - 1, 0)`. -/
def botLeftCornerPattern (α : PatternShape) (n : ℕ) : TriPattern α n :=
  TriPattern.mkOf α n fun i j ↦ decide (i = n - 1 ∧ j = 0)

@[simp]
lemma botLeftCornerPattern_cell (α : PatternShape) (n i j : ℕ) :
    (botLeftCornerPattern α n).cell i j =
      if inShape α n i j then decide (i = n - 1 ∧ j = 0) else false := by rfl

/-- Pattern of shape `α` and size `n` filled only at the bottom-right corner
`(n - 1, 2 * (n - 1))`. -/
def botRightCornerPattern (α : PatternShape) (n : ℕ) : TriPattern α n :=
  TriPattern.mkOf α n fun i j ↦ decide (i = n - 1 ∧ j = 2 * (n - 1))

@[simp]
lemma botRightCornerPattern_cell (α : PatternShape) (n i j : ℕ) :
    (botRightCornerPattern α n).cell i j =
      if inShape α n i j then decide (i = n - 1 ∧ j = 2 * (n - 1)) else false := by rfl

/-- Pattern of shape `α` and size `n` filled only at the two upward cells `(1, 0)` and `(1, 2)`
below the cut top corner. -/
def topCutPairPattern (α : PatternShape) (n : ℕ) : TriPattern α n :=
  TriPattern.mkOf α n fun i j ↦ decide (i = 1 ∧ (j = 0 ∨ j = 2))

@[simp]
lemma topCutPairPattern_cell (α : PatternShape) (n i j : ℕ) :
    (topCutPairPattern α n).cell i j =
      if inShape α n i j then decide (i = 1 ∧ (j = 0 ∨ j = 2)) else false := by rfl

/-- Pattern of shape `α` and size `n` filled only at the two upward cells `(n - 2, 0)` and
`(n - 1, 2)` adjacent to the cut bottom-left corner. -/
def botLeftCutPairPattern (α : PatternShape) (n : ℕ) : TriPattern α n :=
  TriPattern.mkOf α n fun i j ↦ decide ((i = n - 2 ∧ j = 0) ∨ (i = n - 1 ∧ j = 2))

@[simp]
lemma botLeftCutPairPattern_cell (α : PatternShape) (n i j : ℕ) :
    (botLeftCutPairPattern α n).cell i j =
      if inShape α n i j then
        decide ((i = n - 2 ∧ j = 0) ∨ (i = n - 1 ∧ j = 2))
      else false := by rfl

/-- Pattern of shape `α` and size `n` filled only at the two upward cells `(n - 2, 2 * (n - 2))`
and `(n - 1, 2 * (n - 2))` adjacent to the cut bottom-right corner. -/
def botRightCutPairPattern (α : PatternShape) (n : ℕ) : TriPattern α n :=
  TriPattern.mkOf α n fun i j ↦
    decide ((i = n - 2 ∧ j = 2 * (n - 2)) ∨ (i = n - 1 ∧ j = 2 * (n - 2)))

@[simp]
lemma botRightCutPairPattern_cell (α : PatternShape) (n i j : ℕ) :
    (botRightCutPairPattern α n).cell i j =
      if inShape α n i j then
        decide ((i = n - 2 ∧ j = 2 * (n - 2)) ∨ (i = n - 1 ∧ j = 2 * (n - 2)))
      else false := by rfl

/-- Downward pattern of size `n` with all upward cells along the top edge (`i = 0`, `j` odd)
filled. -/
def downTopEdgePattern (n : ℕ) : TriPattern .downFull n :=
  TriPattern.mkOf .downFull n fun i j ↦ decide (i = 0 ∧ j % 2 = 1)

@[simp]
lemma downTopEdgePattern_cell (n i j : ℕ) :
    (downTopEdgePattern n).cell i j =
      if inShape .downFull n i j then decide (i = 0 ∧ j % 2 = 1) else false := by rfl

/-- Downward pattern of size `n` with all upward cells along the left edge (`j = 1`, `i < n - 1`)
filled. -/
def downLeftEdgePattern (n : ℕ) : TriPattern .downFull n :=
  TriPattern.mkOf .downFull n fun _ j ↦ decide (j = 1)

@[simp]
lemma downLeftEdgePattern_cell (n i j : ℕ) :
    (downLeftEdgePattern n).cell i j =
      if inShape .downFull n i j then decide (j = 1) else false := by rfl

/-- Downward pattern of size `n` with all upward cells along the right edge
(`j + 1 = 2 * (n - 1 - i)`) filled. -/
def downRightEdgePattern (n : ℕ) : TriPattern .downFull n :=
  TriPattern.mkOf .downFull n fun i j ↦ decide (j + 1 = 2 * (n - 1 - i))

@[simp]
lemma downRightEdgePattern_cell (n i j : ℕ) :
    (downRightEdgePattern n).cell i j =
      if inShape .downFull n i j then decide (j + 1 = 2 * (n - 1 - i)) else false := by rfl

end Papers.arxiv_2510_06493

end
