module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krattenthaler, "Refined
   enumeration of two-rowed set-valued standard tableaux via two-coloured Motzkin paths",
   arXiv:2501.09208v2, https://arxiv.org/abs/2501.09208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import TauCeti.Combinatorics.Young.OfRowLens

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Set-Valued Standard Tableaux, Two-Coloured Motzkin Paths, and Lemma 8

This module formalizes Section 2 of Christian Krattenthaler, *"Refined enumeration of two-rowed
set-valued standard tableaux via two-coloured Motzkin paths"* (`arXiv:2501.09208v2`, lines
2357–2555) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_09208.SkewSetValuedStandardTableau` and `SetValuedStandardTableau`.
* `Papers.arxiv_2501_09208.twoRowShape` and `Papers.arxiv_2501_09208.firstRowShape`.
* `Papers.arxiv_2501_09208.TwoColMotzkinStep`, `TwoColMotzkinPath`, `IsAdmissible`,
  `NoUmberAtZero`, and `AdmissibleMotzkinPath`.
* `Papers.arxiv_2501_09208.tableauToMotzkin`, `motzkinToTableau`,
  `skewTableauSigmaEquivMotzkin`, `skewTableauEquivMotzkinDownCount`,
  `straightTableauSigmaEquivMotzkin`, and `lemma8Equiv`, with cardinality corollaries and
  Figure 3 benchmark verification.

## Source correspondence

* Section 2 (lines 2357–2477): set-valued standard tableaux and two-coloured Motzkin paths.
* Lemma 8 (lines 2483–2554) and Figure 3 (lines 2514–2551): bijection between tableaux of
  shape `(e + t, e) / (f, 0)` and admissible two-coloured Motzkin paths from `(0, f)` to `(n, t)`.
-/

public section

namespace Papers.arxiv_2501_09208

open Finset

/-! ### Skew and straight set-valued standard tableaux -/

/-- A set-valued standard tableau of skew shape `outer / inner` with total entry set `Fin n`. -/
@[ext]
structure SkewSetValuedStandardTableau (inner outer : YoungDiagram) (n : ℕ) where
  le : inner ≤ outer
  /-- Set of entries assigned to each skew cell. -/
  entry : ↥(outer.cells \ inner.cells) → Finset (Fin n)
  nonempty' : ∀ c, (entry c).Nonempty
  disjoint' : Pairwise fun c₁ c₂ ↦ Disjoint (entry c₁) (entry c₂)
  biUnion_eq_univ' : Finset.univ.biUnion entry = Finset.univ
  strict_order' : ∀ c₁ c₂ : ↥(outer.cells \ inner.cells),
    c₁ ≠ c₂ → c₁.1.1 ≤ c₂.1.1 → c₁.1.2 ≤ c₂.1.2 →
      ∀ a ∈ entry c₁, ∀ b ∈ entry c₂, a < b

namespace SkewSetValuedStandardTableau

variable {inner outer : YoungDiagram} {n : ℕ}

theorem nonempty (T : SkewSetValuedStandardTableau inner outer n)
    (c : ↥(outer.cells \ inner.cells)) : (T.entry c).Nonempty := T.nonempty' c
theorem disjoint (T : SkewSetValuedStandardTableau inner outer n)
    {c₁ c₂ : ↥(outer.cells \ inner.cells)} (h : c₁ ≠ c₂) :
    Disjoint (T.entry c₁) (T.entry c₂) := T.disjoint' h
theorem biUnion_eq_univ (T : SkewSetValuedStandardTableau inner outer n) :
    Finset.univ.biUnion T.entry = Finset.univ := T.biUnion_eq_univ'
theorem strict_order (T : SkewSetValuedStandardTableau inner outer n)
    {c₁ c₂ : ↥(outer.cells \ inner.cells)} (hne : c₁ ≠ c₂)
    (hr : c₁.1.1 ≤ c₂.1.1) (hc : c₁.1.2 ≤ c₂.1.2)
    {a b : Fin n} (ha : a ∈ T.entry c₁) (hb : b ∈ T.entry c₂) : a < b :=
  T.strict_order' c₁ c₂ hne hr hc a ha b hb

instance instDecidableEq : DecidableEq (SkewSetValuedStandardTableau inner outer n) :=
  fun T₁ T₂ => decidable_of_iff (T₁.entry = T₂.entry) SkewSetValuedStandardTableau.ext_iff.symm

noncomputable instance instFintype : Fintype (SkewSetValuedStandardTableau inner outer n) := by
  classical
  let eqv : SkewSetValuedStandardTableau inner outer n ≃
      { f : ↥(outer.cells \ inner.cells) → Finset (Fin n) // inner ≤ outer ∧
        (∀ c, (f c).Nonempty) ∧ (Pairwise fun c₁ c₂ => Disjoint (f c₁) (f c₂)) ∧
        (Finset.univ.biUnion f = Finset.univ) ∧
        (∀ c₁ c₂ : ↥(outer.cells \ inner.cells), c₁ ≠ c₂ → c₁.1.1 ≤ c₂.1.1 → c₁.1.2 ≤ c₂.1.2 →
          ∀ a ∈ f c₁, ∀ b ∈ f c₂, a < b) } :=
    { toFun := fun T => ⟨T.entry, T.le, T.nonempty', T.disjoint', T.biUnion_eq_univ',
        T.strict_order'⟩
      invFun := fun s => ⟨s.2.1, s.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2⟩
      left_inv := fun T => by cases T; rfl
      right_inv := fun s => by rcases s with ⟨f, h⟩; rfl }
  exact Fintype.ofEquiv _ eqv.symm

/-- Every entry `i : Fin n` occurs in a unique skew cell of `T`. -/
theorem existsUnique_mem_entry (T : SkewSetValuedStandardTableau inner outer n) (i : Fin n) :
    ∃! c : ↥(outer.cells \ inner.cells), i ∈ T.entry c := by
  have hi : i ∈ Finset.univ.biUnion T.entry := T.biUnion_eq_univ' ▸ Finset.mem_univ i
  rcases Finset.mem_biUnion.mp hi with ⟨c, -, hc⟩
  exact ⟨c, hc, fun c' hc' => by
    by_contra hne; exact Finset.disjoint_left.mp (T.disjoint' hne) hc' hc⟩

/-- The unique skew cell of `T` containing the entry `i : Fin n`. -/
def cellOf (T : SkewSetValuedStandardTableau inner outer n) (i : Fin n) :
    ↥(outer.cells \ inner.cells) :=
  Finset.choose (fun c => i ∈ T.entry c) Finset.univ (by
    simpa [Finset.mem_univ, true_and] using T.existsUnique_mem_entry i)

theorem mem_entry_cellOf (T : SkewSetValuedStandardTableau inner outer n) (i : Fin n) :
    i ∈ T.entry (T.cellOf i) :=
  (Finset.choose_spec (fun c => i ∈ T.entry c) Finset.univ _).2

@[simp, grind =]
theorem mem_entry_cellOf_iff (T : SkewSetValuedStandardTableau inner outer n)
    {i : Fin n} {c : ↥(outer.cells \ inner.cells)} : i ∈ T.entry c ↔ T.cellOf i = c :=
  ⟨fun h => (T.existsUnique_mem_entry i).unique (T.mem_entry_cellOf i) h,
   fun h => by simpa [h] using T.mem_entry_cellOf i⟩

theorem cellOf_mem_entry (T : SkewSetValuedStandardTableau inner outer n)
    {i : Fin n} {c : ↥(outer.cells \ inner.cells)} (h : i ∈ T.entry c) :
    T.cellOf i = c := (T.mem_entry_cellOf_iff).mp h
theorem entry_eq_filter_cellOf (T : SkewSetValuedStandardTableau inner outer n)
    (c : ↥(outer.cells \ inner.cells)) :
    T.entry c = Finset.univ.filter fun i : Fin n => T.cellOf i = c := by ext i; simp
theorem ext_cellOf {T₁ T₂ : SkewSetValuedStandardTableau inner outer n}
    (h : ∀ i : Fin n, T₁.cellOf i = T₂.cellOf i) : T₁ = T₂ := by ext c i; simp [h]
theorem strict_order_cellOf (T : SkewSetValuedStandardTableau inner outer n)
    {i j : Fin n} (hne : T.cellOf i ≠ T.cellOf j)
    (hr : (T.cellOf i).1.1 ≤ (T.cellOf j).1.1)
    (hc : (T.cellOf i).1.2 ≤ (T.cellOf j).1.2) : i < j :=
  T.strict_order hne hr hc (T.mem_entry_cellOf i) (T.mem_entry_cellOf j)

theorem card_sdiff_le (T : SkewSetValuedStandardTableau inner outer n) :
    (outer.cells \ inner.cells).card ≤ n := by
  have hcard :
      (Finset.univ : Finset ↥(outer.cells \ inner.cells)).card ≤
        (Finset.univ.biUnion T.entry).card := by
    rw [Finset.card_biUnion (fun c₁ _ c₂ _ h => T.disjoint' h)]
    calc (Finset.univ : Finset ↥(outer.cells \ inner.cells)).card
        = ∑ _c : ↥(outer.cells \ inner.cells), 1 := by simp
      _ ≤ ∑ c : ↥(outer.cells \ inner.cells), (T.entry c).card :=
          Finset.sum_le_sum fun c _ => Finset.card_pos.mpr (T.nonempty' c)
  rw [T.biUnion_eq_univ'] at hcard; simpa using hcard

/-- The number of entries of `T` lying in row `r`. -/
def rowEntryCount (T : SkewSetValuedStandardTableau inner outer n) (r : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => (T.cellOf i).1.1 = r).card

theorem rowEntryCount_def (T : SkewSetValuedStandardTableau inner outer n) (r : ℕ) :
    T.rowEntryCount r = (Finset.univ.filter fun i : Fin n => (T.cellOf i).1.1 = r).card := by
  rw [rowEntryCount]

theorem rowEntryCount_eq_sum_card (T : SkewSetValuedStandardTableau inner outer n) (r : ℕ) :
    T.rowEntryCount r =
      ∑ c ∈ (Finset.univ : Finset ↥(outer.cells \ inner.cells)).filter (fun c => c.1.1 = r),
        (T.entry c).card := by
  rw [rowEntryCount_def]
  have hset : (Finset.univ.filter fun i : Fin n => (T.cellOf i).1.1 = r) =
      ((Finset.univ : Finset ↥(outer.cells \ inner.cells)).filter
        fun c => c.1.1 = r).biUnion T.entry := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      mem_entry_cellOf_iff]
    exact ⟨fun hi => ⟨T.cellOf i, hi, rfl⟩, fun ⟨_, hc, h⟩ => h ▸ hc⟩
  rw [hset, Finset.card_biUnion]; intro c₁ _ c₂ _ hne; exact T.disjoint' hne

end SkewSetValuedStandardTableau

/-- A straight-shape set-valued standard tableau of shape `μ` with entries `Fin n`. -/
abbrev SetValuedStandardTableau (μ : YoungDiagram) (n : ℕ) := SkewSetValuedStandardTableau ⊥ μ n

/-! ### Two-rowed Young diagrams -/

private theorem twoRow_antitone (e t : ℕ) : Antitone ![e + t, e] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
private theorem firstRow_antitone (f : ℕ) : Antitone ![f, 0] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- The two-row Young diagram `(e + t, e)`. -/
def twoRowShape (e t : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![e + t, e] (twoRow_antitone e t)
/-- The single-row Young diagram `(f, 0)`. -/
def firstRowShape (f : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![f, 0] (firstRow_antitone f)

@[simp] theorem rowLen_twoRowShape_zero (e t : ℕ) : (twoRowShape e t).rowLen 0 = e + t := by
  simpa [twoRowShape] using YoungDiagram.rowLen_ofRowLensFin ![e + t, e] (twoRow_antitone e t) 0
@[simp] theorem rowLen_twoRowShape_one (e t : ℕ) : (twoRowShape e t).rowLen 1 = e := by
  simpa [twoRowShape] using YoungDiagram.rowLen_ofRowLensFin ![e + t, e] (twoRow_antitone e t) 1
@[simp] theorem rowLen_twoRowShape_of_le (e t : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    (twoRowShape e t).rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le ![e + t, e] (twoRow_antitone e t) hi
@[simp] theorem rowLen_firstRowShape_zero (f : ℕ) : (firstRowShape f).rowLen 0 = f := by
  simpa [firstRowShape] using YoungDiagram.rowLen_ofRowLensFin ![f, 0] (firstRow_antitone f) 0
@[simp] theorem rowLen_firstRowShape_one (f : ℕ) : (firstRowShape f).rowLen 1 = 0 := by
  simpa [firstRowShape] using YoungDiagram.rowLen_ofRowLensFin ![f, 0] (firstRow_antitone f) 1
@[simp] theorem rowLen_firstRowShape_of_le (f : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    (firstRowShape f).rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le ![f, 0] (firstRow_antitone f) hi

@[simp] theorem mem_twoRowShape_iff {e t : ℕ} {c : ℕ × ℕ} :
    c ∈ twoRowShape e t ↔ (c.1 = 0 ∧ c.2 < e + t) ∨ (c.1 = 1 ∧ c.2 < e) := by
  rw [YoungDiagram.mem_iff_lt_rowLen]; rcases c with ⟨r, k⟩; dsimp only
  match r with
  | 0 => simp | 1 => simp | r + 2 => simp [rowLen_twoRowShape_of_le e t (Nat.le_add_left 2 r)]

@[simp] theorem mem_firstRowShape_iff {f : ℕ} {c : ℕ × ℕ} :
    c ∈ firstRowShape f ↔ c.1 = 0 ∧ c.2 < f := by
  rw [YoungDiagram.mem_iff_lt_rowLen]; rcases c with ⟨r, k⟩; dsimp only
  match r with
  | 0 => simp | 1 => simp | r + 2 => simp [rowLen_firstRowShape_of_le f (Nat.le_add_left 2 r)]

@[simp] theorem firstRowShape_zero : firstRowShape 0 = ⊥ := by ext c; simp

@[simp] theorem firstRowShape_le_twoRowShape_iff {f e t : ℕ} :
    firstRowShape f ≤ twoRowShape e t ↔ f ≤ e + t := by
  refine ⟨fun h => ?_, fun h c hc => ?_⟩
  · by_cases hf : f = 0
    · simp [hf]
    · have hmem' := h (show (0, f - 1) ∈ firstRowShape f by simp; omega)
      simp only [mem_twoRowShape_iff, true_and] at hmem'; omega
  · simp only [mem_firstRowShape_iff] at hc
    exact mem_twoRowShape_iff.mpr (Or.inl ⟨hc.1, hc.2.trans_le h⟩)

theorem mem_sdiff_twoRowShape_firstRowShape_iff {f e t : ℕ} {c : ℕ × ℕ} :
    c ∈ (twoRowShape e t).cells \ (firstRowShape f).cells ↔
      (c.1 = 0 ∧ f ≤ c.2 ∧ c.2 < e + t) ∨ (c.1 = 1 ∧ c.2 < e) := by
  simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, mem_twoRowShape_iff, mem_firstRowShape_iff]
  omega

theorem rowEntryCount_zero_add_one_of_le_twoRowShape {inner : YoungDiagram} {e t n : ℕ}
    (T : SkewSetValuedStandardTableau inner (twoRowShape e t) n) :
    T.rowEntryCount 0 + T.rowEntryCount 1 = n := by
  rw [SkewSetValuedStandardTableau.rowEntryCount_def,
    SkewSetValuedStandardTableau.rowEntryCount_def]
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => (T.cellOf i).1.1 = 0)
      (Finset.univ.filter fun i : Fin n => (T.cellOf i).1.1 = 1) := by
    rw [Finset.disjoint_left]; intro i hi0 hi1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi0 hi1; omega
  have hunion : (Finset.univ.filter fun i : Fin n => (T.cellOf i).1.1 = 0) ∪
      (Finset.univ.filter fun i : Fin n => (T.cellOf i).1.1 = 1) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases mem_twoRowShape_iff.mp (Finset.mem_sdiff.mp (T.cellOf i).2).1 with ⟨h, _⟩ | ⟨h, _⟩ <;>
      [exact Or.inl h; exact Or.inr h]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

@[simp] theorem rowEntryCount_zero_add_one {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) :
    T.rowEntryCount 0 + T.rowEntryCount 1 = n := rowEntryCount_zero_add_one_of_le_twoRowShape T

theorem secondRow_le_entries {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) : e ≤ n := by
  have hinj : Function.Injective (fun j : Fin e =>
      (⟨(1, j.1), mem_sdiff_twoRowShape_firstRowShape_iff.mpr (Or.inr ⟨rfl, j.2⟩)⟩ :
        ↥((twoRowShape e t).cells \ (firstRowShape f).cells))) :=
    fun _ _ h => Fin.ext (congrArg (fun x => x.1.2) h)
  have hle : e ≤ ((twoRowShape e t).cells \ (firstRowShape f).cells).card := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
  exact hle.trans T.card_sdiff_le

/-! ### Two-coloured Motzkin paths -/

/-- Steps of a two-coloured Motzkin path: up, down, umber horizontal, and denim horizontal. -/
inductive TwoColMotzkinStep | up | down | umber | denim
  deriving DecidableEq, Repr

namespace TwoColMotzkinStep

instance instFintype : Fintype TwoColMotzkinStep :=
  let eqv : TwoColMotzkinStep ≃ Fin 4 :=
    { toFun := fun s => match s with | .up => 0 | .down => 1 | .umber => 2 | .denim => 3
      invFun := fun i => match i with | 0 => .up | 1 => .down | 2 => .umber | 3 => .denim
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  Fintype.ofEquiv (Fin 4) eqv.symm

/-- Vertical height change of a two-coloured Motzkin step. -/
@[expose] def delta : TwoColMotzkinStep → ℤ
  | .up => 1 | .down => -1 | .umber => 0 | .denim => 0

theorem delta_def (s : TwoColMotzkinStep) :
    s.delta = match s with | .up => 1 | .down => -1 | .umber => 0 | .denim => 0 := rfl

@[simp, grind =] theorem delta_up : TwoColMotzkinStep.up.delta = 1 := rfl
@[simp, grind =] theorem delta_down : TwoColMotzkinStep.down.delta = -1 := rfl
@[simp, grind =] theorem delta_umber : TwoColMotzkinStep.umber.delta = 0 := rfl
@[simp, grind =] theorem delta_denim : TwoColMotzkinStep.denim.delta = 0 := rfl

end TwoColMotzkinStep

/-- Height after the first `k` steps of `s` starting at height `f`. -/
@[expose] def motzkinHeight {n : ℕ} (s : Fin n → TwoColMotzkinStep) (f k : ℕ) : ℤ :=
  (f : ℤ) + ∑ i : Fin n with i.1 < k, (s i).delta

theorem motzkinHeight_def {n : ℕ} (s : Fin n → TwoColMotzkinStep) (f k : ℕ) :
    motzkinHeight s f k = (f : ℤ) + ∑ i : Fin n with i.1 < k, (s i).delta := rfl

/-- A two-coloured Motzkin path from `(0, f)` to `(n, t)` staying weakly above the `x`-axis. -/
@[ext]
structure TwoColMotzkinPath (f t n : ℕ) where
  /-- Sequence of `n` two-coloured Motzkin steps. -/
  steps : Fin n → TwoColMotzkinStep
  height_nonneg' : ∀ k ≤ n, 0 ≤ motzkinHeight steps f k
  height_end' : motzkinHeight steps f n = (t : ℤ)

namespace TwoColMotzkinPath

variable {f t n : ℕ}

instance instDecidableEq : DecidableEq (TwoColMotzkinPath f t n) :=
  fun P₁ P₂ => decidable_of_iff (P₁.steps = P₂.steps) TwoColMotzkinPath.ext_iff.symm

instance instFintype : Fintype (TwoColMotzkinPath f t n) :=
  let eqv : TwoColMotzkinPath f t n ≃
      { s : Fin n → TwoColMotzkinStep //
        (∀ k ≤ n, 0 ≤ motzkinHeight s f k) ∧ motzkinHeight s f n = (t : ℤ) } :=
    { toFun := fun P => ⟨P.steps, P.height_nonneg', P.height_end'⟩
      invFun := fun s => ⟨s.1, s.2.1, s.2.2⟩
      left_inv := fun P => by cases P; rfl
      right_inv := fun s => by rcases s with ⟨s, h⟩; rfl }
  Fintype.ofEquiv _ eqv.symm

/-- Height of `P` after `k` steps. -/
@[expose] def height (P : TwoColMotzkinPath f t n) (k : ℕ) : ℤ := motzkinHeight P.steps f k
theorem height_def (P : TwoColMotzkinPath f t n) (k : ℕ) :
    P.height k = (f : ℤ) + ∑ i : Fin n with i.1 < k, (P.steps i).delta := rfl
@[simp] theorem height_zero (P : TwoColMotzkinPath f t n) : P.height 0 = f := by simp [height_def]
theorem height_nonneg (P : TwoColMotzkinPath f t n) {k : ℕ} (hk : k ≤ n) : 0 ≤ P.height k :=
  P.height_nonneg' k hk
@[simp] theorem height_end (P : TwoColMotzkinPath f t n) : P.height n = t := P.height_end'

/-- Number of up-steps in `P`. -/
@[expose] def upCount (P : TwoColMotzkinPath f t n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => P.steps i = .up).card
/-- Number of down-steps in `P`. -/
@[expose] def downCount (P : TwoColMotzkinPath f t n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => P.steps i = .down).card
/-- Number of umber horizontal steps in `P`. -/
@[expose] def umberCount (P : TwoColMotzkinPath f t n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => P.steps i = .umber).card
/-- Number of denim horizontal steps in `P`. -/
@[expose] def denimCount (P : TwoColMotzkinPath f t n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => P.steps i = .denim).card

theorem upCount_def (P : TwoColMotzkinPath f t n) :
    P.upCount = (Finset.univ.filter fun i : Fin n => P.steps i = .up).card := rfl
theorem downCount_def (P : TwoColMotzkinPath f t n) :
    P.downCount = (Finset.univ.filter fun i : Fin n => P.steps i = .down).card := rfl
theorem umberCount_def (P : TwoColMotzkinPath f t n) :
    P.umberCount = (Finset.univ.filter fun i : Fin n => P.steps i = .umber).card := rfl
theorem denimCount_def (P : TwoColMotzkinPath f t n) :
    P.denimCount = (Finset.univ.filter fun i : Fin n => P.steps i = .denim).card := rfl

@[simp] theorem upCount_add_downCount_add_umberCount_add_denimCount (P : TwoColMotzkinPath f t n) :
    P.upCount + P.downCount + P.umberCount + P.denimCount = n := by
  rw [upCount_def, downCount_def, umberCount_def, denimCount_def]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := P.steps) (s := Finset.univ)
    (t := Finset.univ) fun _ _ => Finset.mem_univ _
  have h4 : (Finset.univ : Finset TwoColMotzkinStep) = {.up, .down, .umber, .denim} := by
    ext s; cases s <;> simp
  rw [h4] at hsum
  simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_insert, Finset.mem_insert,
    Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true, Finset.sum_singleton] at hsum
  omega

private theorem sum_delta_filter_lt (s : Fin n → TwoColMotzkinStep) (p : Fin n → Prop)
    [DecidablePred p] :
    (∑ i : Fin n with p i, (s i).delta) =
      ((Finset.univ.filter fun i => p i ∧ s i = .up).card : ℤ) -
        ((Finset.univ.filter fun i => p i ∧ s i = .down).card : ℤ) := by
  have hsplit : ∀ i : Fin n, (s i).delta =
      (if s i = .up then (1 : ℤ) else 0) - (if s i = .down then (1 : ℤ) else 0) :=
    fun i => by cases s i <;> simp
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hcard : ∀ st : TwoColMotzkinStep,
      ∑ i ∈ Finset.univ.filter p, (if s i = st then (1 : ℤ) else 0) =
        ((Finset.univ.filter fun i => p i ∧ s i = st).card : ℤ) := fun st => by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.filter_filter]
  rw [hcard .up, hcard .down]

theorem height_eq_int_counts (P : TwoColMotzkinPath f t n) :
    (f : ℤ) + (P.upCount : ℤ) - (P.downCount : ℤ) = (t : ℤ) := by
  have hend := P.height_end; rw [height_def] at hend
  have hsum := sum_delta_filter_lt P.steps (fun i : Fin n => i.1 < n)
  have hall : ∀ (st : TwoColMotzkinStep),
      (Finset.univ.filter fun i : Fin n => i.1 < n ∧ P.steps i = st) =
        Finset.univ.filter fun i : Fin n => P.steps i = st := fun st => by ext i; simp
  rw [hall .up, hall .down] at hsum; rw [upCount_def, downCount_def]; omega

theorem upCount_add_fst_eq_snd_add_downCount (P : TwoColMotzkinPath f t n) :
    P.upCount + f = t + P.downCount := by have h := P.height_eq_int_counts; omega
theorem upCount_eq_of_downCount (P : TwoColMotzkinPath f t n) {e : ℕ} (h : P.downCount = e) :
    P.upCount + f = e + t := by have hb := P.upCount_add_fst_eq_snd_add_downCount; omega
theorem le_add_of_downCount (P : TwoColMotzkinPath f t n) {e : ℕ} (h : P.downCount = e) :
    f ≤ e + t := by have hb := P.upCount_eq_of_downCount h; omega
theorem upCount_eq_sub_of_downCount (P : TwoColMotzkinPath f t n) {e : ℕ} (h : P.downCount = e) :
    P.upCount = e + t - f := by have hb := P.upCount_eq_of_downCount h; omega

/-- Admissibility condition for two-coloured Motzkin paths. -/
@[expose] def IsAdmissible (P : TwoColMotzkinPath f t n) : Prop :=
  (∀ i : Fin n, P.steps i = .umber → ∃ j : Fin n, j < i ∧ P.steps j = .up) ∧
  (∀ i : Fin n, P.steps i = .umber → P.height i.1 ≠ 0) ∧
  (∀ i : Fin n, P.steps i = .denim → ∃ j : Fin n, j < i ∧ P.steps j = .down)

theorem isAdmissible_def (P : TwoColMotzkinPath f t n) : P.IsAdmissible ↔
    (∀ i : Fin n, P.steps i = .umber → ∃ j : Fin n, j < i ∧ P.steps j = .up) ∧
    (∀ i : Fin n, P.steps i = .umber → P.height i.1 ≠ 0) ∧
    (∀ i : Fin n, P.steps i = .denim → ∃ j : Fin n, j < i ∧ P.steps j = .down) := Iff.rfl

theorem isAdmissible_iff_pos_height (P : TwoColMotzkinPath f t n) : P.IsAdmissible ↔
    (∀ i : Fin n, P.steps i = .umber → ∃ j : Fin n, j < i ∧ P.steps j = .up) ∧
    (∀ i : Fin n, P.steps i = .umber → 0 < P.height i.1) ∧
    (∀ i : Fin n, P.steps i = .denim → ∃ j : Fin n, j < i ∧ P.steps j = .down) :=
  and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun h i hi => lt_of_le_of_ne (P.height_nonneg i.2.le) (h i hi).symm,
     fun h i hi => ne_of_gt (h i hi)⟩

instance instDecidablePredIsAdmissible : DecidablePred (@IsAdmissible f t n) :=
  fun P => inferInstanceAs (Decidable (
    (∀ i : Fin n, P.steps i = .umber → ∃ j : Fin n, j < i ∧ P.steps j = .up) ∧
    (∀ i : Fin n, P.steps i = .umber → P.height i.1 ≠ 0) ∧
    (∀ i : Fin n, P.steps i = .denim → ∃ j : Fin n, j < i ∧ P.steps j = .down)))

/-- Predicate characterizing Motzkin paths from `(0, 0)` to `(n, 0)` with no `umber` horizontal
step on the `x`-axis (height `0`). -/
@[expose] def NoUmberAtZero (P : TwoColMotzkinPath 0 0 n) : Prop :=
  ∀ i : Fin n, P.steps i = .umber → P.height i.1 ≠ 0

theorem noUmberAtZero_def (P : TwoColMotzkinPath 0 0 n) :
    P.NoUmberAtZero ↔ ∀ i : Fin n, P.steps i = .umber → P.height i.1 ≠ 0 := Iff.rfl

theorem noUmberAtZero_iff_pos_height (P : TwoColMotzkinPath 0 0 n) :
    P.NoUmberAtZero ↔ ∀ i : Fin n, P.steps i = .umber → 0 < P.height i.1 :=
  ⟨fun h i hi => lt_of_le_of_ne (P.height_nonneg i.2.le) (h i hi).symm,
   fun h i hi => ne_of_gt (h i hi)⟩

instance instDecidablePredNoUmberAtZero : DecidablePred (@NoUmberAtZero n) :=
  fun P => inferInstanceAs (Decidable (∀ i : Fin n, P.steps i = .umber → P.height i.1 ≠ 0))

theorem exists_up_of_height_pos_zero {P : TwoColMotzkinPath 0 0 n} {i : Fin n}
    (hpos : 0 < P.height i.1) : ∃ j : Fin n, j < i ∧ P.steps j = .up := by
  rw [height_def, Nat.cast_zero, zero_add, sum_delta_filter_lt] at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega :
    0 < (Finset.univ.filter fun j : Fin n => j.1 < i.1 ∧ P.steps j = .up).card)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact ⟨j, hj.1, hj.2⟩

theorem isAdmissible_iff_noUmberAtZero_of_zero (P : TwoColMotzkinPath 0 0 n) :
    P.IsAdmissible ↔ P.NoUmberAtZero ∧
      (∀ i : Fin n, P.steps i = .denim → ∃ j : Fin n, j < i ∧ P.steps j = .down) := by
  rw [isAdmissible_iff_pos_height, noUmberAtZero_iff_pos_height]
  exact ⟨fun ⟨_, h2, h3⟩ => ⟨h2, h3⟩,
    fun ⟨h2, h3⟩ => ⟨fun i hi => exists_up_of_height_pos_zero (h2 i hi), h2, h3⟩⟩

end TwoColMotzkinPath

/-- Admissible two-coloured Motzkin paths from `(0, f)` to `(n, t)`. -/
abbrev AdmissibleMotzkinPath (f t n : ℕ) := {P : TwoColMotzkinPath f t n // P.IsAdmissible}

/-! ### Prefix step counters -/

private def stepBefore {n : ℕ} (st : TwoColMotzkinStep) (s : Fin n → TwoColMotzkinStep)
    (i : Fin n) : ℕ := (Finset.univ.filter fun j : Fin n => j < i ∧ s j = st).card

private def stepUpTo {n : ℕ} (st : TwoColMotzkinStep) (s : Fin n → TwoColMotzkinStep)
    (i : Fin n) : ℕ := (Finset.univ.filter fun j : Fin n => j ≤ i ∧ s j = st).card

private theorem stepUpTo_eq_stepBefore_add {n : ℕ} (st : TwoColMotzkinStep)
    (s : Fin n → TwoColMotzkinStep) (i : Fin n) :
    stepUpTo st s i = stepBefore st s i + if s i = st then 1 else 0 := by
  rw [stepUpTo, stepBefore]; by_cases hi : s i = st
  · have hsplit : (Finset.univ.filter fun j : Fin n => j ≤ i ∧ s j = st) =
        insert i (Finset.univ.filter fun j : Fin n => j < i ∧ s j = st) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hj, hs⟩
        rcases lt_or_eq_of_le hj with hlt | rfl <;> [exact Or.inr ⟨hlt, hs⟩; exact Or.inl rfl]
      · rintro (rfl | ⟨hlt, hs⟩) <;> [exact ⟨le_rfl, hi⟩; exact ⟨hlt.le, hs⟩]
    rw [hsplit, Finset.card_insert_of_notMem (by simp)]; simp [hi]
  · have hsame : (Finset.univ.filter fun j : Fin n => j ≤ i ∧ s j = st) =
        Finset.univ.filter fun j : Fin n => j < i ∧ s j = st := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hj, hs⟩ =>
        ⟨(lt_or_eq_of_le hj).resolve_right (fun he => absurd (he ▸ hs) hi), hs⟩,
        fun ⟨h, hs⟩ => ⟨h.le, hs⟩⟩
    rw [hsame]; simp [hi]

private theorem stepUpTo_mono {n : ℕ} (st : TwoColMotzkinStep) (s : Fin n → TwoColMotzkinStep)
    {a b : Fin n} (hab : a ≤ b) : stepUpTo st s a ≤ stepUpTo st s b :=
  Finset.card_le_card fun _ hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact ⟨hj.1.trans hab, hj.2⟩

private theorem stepUpTo_le_stepBefore_of_lt {n : ℕ} (st : TwoColMotzkinStep)
    (s : Fin n → TwoColMotzkinStep) {a b : Fin n} (hab : a < b) :
    stepUpTo st s a ≤ stepBefore st s b :=
  Finset.card_le_card fun _ hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨lt_of_le_of_lt hj.1 hab, hj.2⟩

private theorem stepUpTo_le_card {n : ℕ} (st : TwoColMotzkinStep)
    (s : Fin n → TwoColMotzkinStep) (i : Fin n) :
    stepUpTo st s i ≤ (Finset.univ.filter fun j : Fin n => s j = st).card :=
  Finset.card_le_card fun _ hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.2

private theorem motzkinHeight_eq_of_lt {n : ℕ} (s : Fin n → TwoColMotzkinStep) (f k : ℕ) :
    motzkinHeight s f k = (f : ℤ) +
      ((Finset.univ.filter fun j : Fin n => j.1 < k ∧ s j = .up).card : ℤ) -
      ((Finset.univ.filter fun j : Fin n => j.1 < k ∧ s j = .down).card : ℤ) := by
  rw [motzkinHeight_def, TwoColMotzkinPath.sum_delta_filter_lt]; omega

private theorem motzkinHeight_fin_val {n : ℕ} (s : Fin n → TwoColMotzkinStep) (f : ℕ) (i : Fin n) :
    motzkinHeight s f i.1 = (f : ℤ) + (stepBefore .up s i : ℤ) - (stepBefore .down s i : ℤ) := by
  rw [motzkinHeight_eq_of_lt, stepBefore, stepBefore]; rfl

private theorem motzkinHeight_fin_succ {n : ℕ} (s : Fin n → TwoColMotzkinStep) (f : ℕ)
    (i : Fin n) :
    motzkinHeight s f (i.1 + 1) = (f : ℤ) + (stepUpTo .up s i : ℤ) - (stepUpTo .down s i : ℤ) := by
  rw [motzkinHeight_eq_of_lt, stepUpTo, stepUpTo]
  simp_rw [show ∀ j : Fin n, j.1 < i.1 + 1 ↔ j ≤ i from fun _ => Nat.lt_succ_iff]

private theorem exists_step_with_stepBefore {n : ℕ} (st : TwoColMotzkinStep)
    (s : Fin n → TwoColMotzkinStep) {q : ℕ}
    (hq : q < (Finset.univ.filter fun i : Fin n => s i = st).card) :
    ∃ i : Fin n, s i = st ∧ stepBefore st s i = q := by
  let U := Finset.univ.filter fun i : Fin n => s i = st
  have hlt_lt : ∀ x y : Fin n, s x = st → x < y → stepBefore st s x < stepBefore st s y :=
    fun x y hx hxy => Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨hj.1.trans hxy, hj.2⟩).mpr ⟨x, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hxy, hx⟩, by simp⟩)
  have hbij : Set.InjOn (stepBefore st s) U := fun a ha b hb hab => by
    simp only [U, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hlt_lt a b ha hlt; omega
    · have := hlt_lt b a hb hlt; omega
  have himg : U.image (stepBefore st s) ⊆ Finset.range U.card := fun m hm => by
    rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_range.mpr (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩).mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, by simp⟩))
  have heq := Finset.eq_of_subset_of_card_le himg
    (by rw [Finset.card_range, Finset.card_image_of_injOn hbij])
  rcases Finset.mem_image.mp (heq ▸ Finset.mem_range.mpr hq) with ⟨i, hi, hqi⟩
  simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact ⟨i, hi, hqi⟩

private theorem mem_iff_lt_card_of_downward {S : Finset ℕ}
    (hdown : ∀ a b, a < b → b ∈ S → a ∈ S) (q : ℕ) : q ∈ S ↔ q < S.card := by
  constructor
  · intro hq
    have hle := Finset.card_le_card (show Finset.range (q + 1) ⊆ S from fun x hx =>
      (lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))).elim
        (fun hlt => hdown x q hlt hq) (fun he => he ▸ hq))
    rwa [Finset.card_range] at hle
  · intro hlt; by_contra hq
    have hle := Finset.card_le_card (show S ⊆ Finset.range q from fun x hx =>
      Finset.mem_range.mpr (by
        by_contra hqx
        exact (lt_or_eq_of_le (Nat.le_of_not_lt hqx)).elim
          (fun hlt' => hq (hdown q x hlt' hx)) (fun he => hq (he ▸ hx))))
    rw [Finset.card_range] at hle; omega

/-! ### Forward map: tableau to admissible Motzkin path -/

private def tableauToMotzkinSteps {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) :
    Fin n → TwoColMotzkinStep := fun i =>
  let c := T.cellOf i
  if c.1.1 = 0 then if i = (T.entry c).min' (T.nonempty' c) then .up else .umber
  else if i = (T.entry c).min' (T.nonempty' c) then .down else .denim

private theorem tableauToMotzkinSteps_row {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) (i : Fin n) :
    (T.cellOf i).1.1 = 0 ∨ (T.cellOf i).1.1 = 1 := by
  rcases mem_sdiff_twoRowShape_firstRowShape_iff.mp (T.cellOf i).2 with ⟨h, _⟩ | ⟨h, _⟩ <;>
    [exact Or.inl h; exact Or.inr h]

private theorem tableauToMotzkinSteps_eq_up_iff {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) (i : Fin n) :
    tableauToMotzkinSteps T i = .up ↔
      (T.cellOf i).1.1 = 0 ∧ i = (T.entry (T.cellOf i)).min' (T.nonempty' (T.cellOf i)) := by
  constructor
  · intro h; dsimp only [tableauToMotzkinSteps] at h; split_ifs at h; exact ⟨‹_ = 0›, ‹_›⟩
  · rintro ⟨h1, h2⟩; dsimp only [tableauToMotzkinSteps]; split_ifs; rfl

private theorem tableauToMotzkinSteps_eq_down_iff {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) (i : Fin n) :
    tableauToMotzkinSteps T i = .down ↔
      (T.cellOf i).1.1 = 1 ∧ i = (T.entry (T.cellOf i)).min' (T.nonempty' (T.cellOf i)) := by
  have hrow := tableauToMotzkinSteps_row T i
  constructor
  · intro h; dsimp only [tableauToMotzkinSteps] at h; split_ifs at h; exact ⟨by omega, ‹i = _›⟩
  · rintro ⟨h1, h2⟩; dsimp only [tableauToMotzkinSteps]
    have hne : (T.cellOf i).1.1 ≠ 0 := by omega
    split_ifs <;> [exact absurd ‹_ = 0› hne; rfl]

private theorem tableauToMotzkinSteps_eq_umber_iff {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) (i : Fin n) :
    tableauToMotzkinSteps T i = .umber ↔
      (T.cellOf i).1.1 = 0 ∧ i ≠ (T.entry (T.cellOf i)).min' (T.nonempty' (T.cellOf i)) := by
  constructor
  · intro h; dsimp only [tableauToMotzkinSteps] at h; split_ifs at h; exact ⟨‹_ = 0›, ‹i ≠ _›⟩
  · rintro ⟨h1, h2⟩; dsimp only [tableauToMotzkinSteps]; split_ifs; rfl

private theorem tableauToMotzkinSteps_eq_denim_iff {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) (i : Fin n) :
    tableauToMotzkinSteps T i = .denim ↔
      (T.cellOf i).1.1 = 1 ∧ i ≠ (T.entry (T.cellOf i)).min' (T.nonempty' (T.cellOf i)) := by
  have hrow := tableauToMotzkinSteps_row T i
  constructor
  · intro h; dsimp only [tableauToMotzkinSteps] at h; split_ifs at h; exact ⟨by omega, ‹i ≠ _›⟩
  · rintro ⟨h1, h2⟩; dsimp only [tableauToMotzkinSteps]
    have hne : (T.cellOf i).1.1 ≠ 0 := by omega
    split_ifs <;> [exact absurd ‹_ = 0› hne; rfl]

private def rowMinLtSet {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n)
    (r start len k : ℕ) : Finset ℕ :=
  (Finset.range len).filter fun q : ℕ =>
    ∃ hmem : (r, start + q) ∈ (twoRowShape e t).cells \ (firstRowShape f).cells,
      ((T.entry ⟨(r, start + q), hmem⟩).min' (T.nonempty' _)).1 < k

private theorem rowMinLtSet_downward {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) (r start len k : ℕ)
    (hmem_ok : ∀ q < len, (r, start + q) ∈ (twoRowShape e t).cells \ (firstRowShape f).cells) :
    ∀ a b, a < b → b ∈ rowMinLtSet T r start len k → a ∈ rowMinLtSet T r start len k := by
  intro a b hab hb
  simp only [rowMinLtSet, Finset.mem_filter, Finset.mem_range] at hb ⊢
  rcases hb with ⟨hb_lt, hmem_b, hmin_b⟩
  have hmem_a := hmem_ok a (hab.trans hb_lt)
  refine ⟨hab.trans hb_lt, hmem_a, ?_⟩
  have hne : (⟨(r, start + a), hmem_a⟩ :
      ↥((twoRowShape e t).cells \ (firstRowShape f).cells)) ≠ ⟨(r, start + b), hmem_b⟩ := by
    intro h; have := congrArg (fun x => x.1.2) h; dsimp only at this; omega
  exact lt_trans (T.strict_order hne le_rfl (by dsimp only; omega)
    (Finset.min'_mem _ (T.nonempty' _)) (Finset.min'_mem _ (T.nonempty' _))) hmin_b

private theorem step_lt_card_eq_rowMinLtSet {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n)
    (r start len k : ℕ) (st : TwoColMotzkinStep)
    (hst : ∀ j : Fin n, tableauToMotzkinSteps T j = st ↔
      (T.cellOf j).1.1 = r ∧ j = (T.entry (T.cellOf j)).min' (T.nonempty' (T.cellOf j)))
    (hbound : ∀ c : ↥((twoRowShape e t).cells \ (firstRowShape f).cells),
      c.1.1 = r → start ≤ c.1.2 ∧ c.1.2 < start + len)
    (hmem_ok : ∀ q < len, (r, start + q) ∈ (twoRowShape e t).cells \ (firstRowShape f).cells) :
    (Finset.univ.filter fun j : Fin n => j.1 < k ∧ tableauToMotzkinSteps T j = st).card =
      (rowMinLtSet T r start len k).card := by
  refine Finset.card_bij (fun j _ => (T.cellOf j).1.2 - start) ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases (hst j).mp hj.2 with ⟨hr, hmin⟩; obtain ⟨hs1, hs2⟩ := hbound (T.cellOf j) hr
    have hmem' := hmem_ok ((T.cellOf j).1.2 - start) (by omega)
    have hceq : (⟨(r, start + ((T.cellOf j).1.2 - start)), hmem'⟩ :
        ↥((twoRowShape e t).cells \ (firstRowShape f).cells)) = T.cellOf j := by
      ext1; ext <;> simp [hr, Nat.add_sub_cancel' hs1]
    simp only [rowMinLtSet, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hmem', ?_⟩; simp only [hceq, ← hmin]; exact hj.1
  · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    rcases (hst j₁).mp hj₁.2 with ⟨hr₁, hmin₁⟩; rcases (hst j₂).mp hj₂.2 with ⟨hr₂, hmin₂⟩
    have hs₁ := (hbound (T.cellOf j₁) hr₁).1; have hs₂ := (hbound (T.cellOf j₂) hr₂).1
    have hcell : T.cellOf j₁ = T.cellOf j₂ := by ext1; ext <;> [omega; omega]
    rw [hmin₁, hmin₂]; congr 1; simp [hcell]
  · intro q hq; simp only [rowMinLtSet, Finset.mem_filter, Finset.mem_range] at hq
    rcases hq with ⟨_, hmem, hlt⟩
    set c : ↥((twoRowShape e t).cells \ (firstRowShape f).cells) := ⟨(r, start + q), hmem⟩
    set j := (T.entry c).min' (T.nonempty' c)
    have hcof : T.cellOf j = c := T.cellOf_mem_entry (Finset.min'_mem _ _)
    refine ⟨j, ?_, by simp [hcof, c]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hlt, (hst j).mpr ⟨by simp [hcof, c], by simp [hcof, j]⟩⟩

private theorem row0_bound {f e t n : ℕ}
    (_T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n)
    (c : ↥((twoRowShape e t).cells \ (firstRowShape f).cells)) (hc : c.1.1 = 0) :
    f ≤ c.1.2 ∧ c.1.2 < f + (e + t - f) := by
  rcases mem_sdiff_twoRowShape_firstRowShape_iff.mp c.2 with ⟨_, h1, h2⟩ | ⟨h1, _⟩ <;> omega

private theorem row0_mem_ok {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n)
    {q : ℕ} (hq : q < e + t - f) :
    (0, f + q) ∈ (twoRowShape e t).cells \ (firstRowShape f).cells := by
  have _ := firstRowShape_le_twoRowShape_iff.mp T.le
  exact mem_sdiff_twoRowShape_firstRowShape_iff.mpr (Or.inl ⟨rfl, Nat.le_add_right f q, by omega⟩)

private theorem row1_bound {f e t : ℕ}
    (c : ↥((twoRowShape e t).cells \ (firstRowShape f).cells)) (hc : c.1.1 = 1) :
    0 ≤ c.1.2 ∧ c.1.2 < 0 + e := by
  rcases mem_sdiff_twoRowShape_firstRowShape_iff.mp c.2 with ⟨h0, _⟩ | ⟨_, h2⟩ <;> omega

private theorem row1_mem_ok {f e t : ℕ} {q : ℕ} (hq : q < e) :
    (1, 0 + q) ∈ (twoRowShape e t).cells \ (firstRowShape f).cells :=
  mem_sdiff_twoRowShape_firstRowShape_iff.mpr (Or.inr ⟨rfl, by omega⟩)

private theorem rowMinLtSet_n {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n)
    (r start len : ℕ)
    (hmem_ok : ∀ q < len, (r, start + q) ∈ (twoRowShape e t).cells \ (firstRowShape f).cells) :
    rowMinLtSet T r start len n = Finset.range len := by
  ext q; simp only [rowMinLtSet, Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
  intro hq; exact ⟨hmem_ok q hq, ((T.entry ⟨(r, start + q), hmem_ok q hq⟩).min' _).2⟩

private theorem tableauToMotzkin_height_nonneg {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n)
    (k : ℕ) (_hk : k ≤ n) : 0 ≤ motzkinHeight (tableauToMotzkinSteps T) f k := by
  rw [motzkinHeight_eq_of_lt,
    step_lt_card_eq_rowMinLtSet T 0 f (e + t - f) k .up
      (tableauToMotzkinSteps_eq_up_iff T) (row0_bound T) (fun q hq => row0_mem_ok T hq),
    step_lt_card_eq_rowMinLtSet T 1 0 e k .down
      (tableauToMotzkinSteps_eq_down_iff T) row1_bound (fun q hq => row1_mem_ok hq)]
  by_contra hlt
  set u := (rowMinLtSet T 0 f (e + t - f) k).card
  have hmem1 := (mem_iff_lt_card_of_downward
    (rowMinLtSet_downward T 1 0 e k fun q hq => row1_mem_ok hq) (f + u)).mpr (by omega)
  simp only [rowMinLtSet, Finset.mem_filter, Finset.mem_range, zero_add] at hmem1
  rcases hmem1 with ⟨hfu_e, hmem_c1, hmin_c1⟩
  have _ := firstRowShape_le_twoRowShape_iff.mp T.le
  have hmem_c0 := row0_mem_ok T (q := u) (by omega)
  have hne : (⟨(0, f + u), hmem_c0⟩ :
      ↥((twoRowShape e t).cells \ (firstRowShape f).cells)) ≠ ⟨(1, f + u), hmem_c1⟩ := by
    intro h; have := congrArg (fun x => x.1.1) h; dsimp only at this; omega
  have hmin_lt := T.strict_order hne (by dsimp only; omega) (by dsimp only; exact le_rfl)
    (Finset.min'_mem _ (T.nonempty' _)) (Finset.min'_mem _ (T.nonempty' _))
  have hu_lt := (mem_iff_lt_card_of_downward
    (rowMinLtSet_downward T 0 f (e + t - f) k fun q hq => row0_mem_ok T hq) u).mp
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem_c0, lt_trans hmin_lt hmin_c1⟩)
  omega

private theorem tableauToMotzkin_height_end {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) :
    motzkinHeight (tableauToMotzkinSteps T) f n = (t : ℤ) := by
  have hle := firstRowShape_le_twoRowShape_iff.mp T.le
  rw [motzkinHeight_eq_of_lt,
    step_lt_card_eq_rowMinLtSet T 0 f (e + t - f) n .up
      (tableauToMotzkinSteps_eq_up_iff T) (row0_bound T) (fun q hq => row0_mem_ok T hq),
    step_lt_card_eq_rowMinLtSet T 1 0 e n .down
      (tableauToMotzkinSteps_eq_down_iff T) row1_bound (fun q hq => row1_mem_ok hq),
    rowMinLtSet_n T 0 f (e + t - f) (fun q hq => row0_mem_ok T hq),
    rowMinLtSet_n T 1 0 e (fun q hq => row1_mem_ok hq),
    Finset.card_range, Finset.card_range]
  omega

private theorem tableauToMotzkin_admissible {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) :
    let P : TwoColMotzkinPath f t n :=
      ⟨tableauToMotzkinSteps T, tableauToMotzkin_height_nonneg T, tableauToMotzkin_height_end T⟩
    P.IsAdmissible := by
  dsimp only; refine ⟨?_, ?_, ?_⟩
  · intro i hi; rcases (tableauToMotzkinSteps_eq_umber_iff T i).mp hi with ⟨hr, hne⟩
    set c := T.cellOf i; set j := (T.entry c).min' (T.nonempty' c)
    have hcj : T.cellOf j = c := T.cellOf_mem_entry (Finset.min'_mem _ _)
    exact ⟨j, lt_of_le_of_ne (Finset.min'_le _ i (T.mem_entry_cellOf i)) (Ne.symm hne),
      (tableauToMotzkinSteps_eq_up_iff T j).mpr ⟨by simp [hcj, c, hr], by simp [hcj, j]⟩⟩
  · intro i hi hht; rcases (tableauToMotzkinSteps_eq_umber_iff T i).mp hi with ⟨hr, hne⟩
    set c := T.cellOf i; obtain ⟨hcol1, hcol2⟩ := row0_bound T c hr; set q := c.1.2 - f
    have hlt := lt_of_le_of_ne (Finset.min'_le _ i (T.mem_entry_cellOf i)) (Ne.symm hne)
    have hcq : c.1 = (0, f + q) := by ext <;> simp [hr, q, Nat.add_sub_cancel' hcol1]
    have hmem0 := row0_mem_ok T (q := q) (by omega)
    have hc_eq : (⟨(0, f + q), hmem0⟩ :
        ↥((twoRowShape e t).cells \ (firstRowShape f).cells)) = c := by ext1; exact hcq.symm
    have hq_lt := (mem_iff_lt_card_of_downward
      (rowMinLtSet_downward T 0 f (e + t - f) i.1 fun r hr' => row0_mem_ok T hr') q).mp
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem0, by simpa [hc_eq] using hlt⟩)
    rw [TwoColMotzkinPath.height_def, ← motzkinHeight_def, motzkinHeight_eq_of_lt,
      step_lt_card_eq_rowMinLtSet T 0 f (e + t - f) i.1 .up
        (tableauToMotzkinSteps_eq_up_iff T) (row0_bound T) (fun r hr' => row0_mem_ok T hr'),
      step_lt_card_eq_rowMinLtSet T 1 0 e i.1 .down
        (tableauToMotzkinSteps_eq_down_iff T) row1_bound (fun r hr' => row1_mem_ok hr')] at hht
    have hfq_mem := (mem_iff_lt_card_of_downward
      (rowMinLtSet_downward T 1 0 e i.1 fun r hr' => row1_mem_ok hr') (f + q)).mpr (by omega)
    simp only [rowMinLtSet, Finset.mem_filter, Finset.mem_range, zero_add] at hfq_mem
    rcases hfq_mem with ⟨_, hmem1, hmin1⟩
    have hne_c : c ≠ ⟨(1, f + q), hmem1⟩ := by
      intro h; have := congrArg (fun x => x.1.1) h; dsimp only at this; omega
    have hi_lt : i.1 < ((T.entry ⟨(1, f + q), hmem1⟩).min' (T.nonempty' _)).1 :=
      T.strict_order hne_c (by rw [hr]; exact Nat.zero_le 1) (by dsimp only; omega)
        (T.mem_entry_cellOf i) (Finset.min'_mem _ (T.nonempty' _))
    omega
  · intro i hi; rcases (tableauToMotzkinSteps_eq_denim_iff T i).mp hi with ⟨hr, hne⟩
    set c := T.cellOf i; set j := (T.entry c).min' (T.nonempty' c)
    have hcj : T.cellOf j = c := T.cellOf_mem_entry (Finset.min'_mem _ _)
    exact ⟨j, lt_of_le_of_ne (Finset.min'_le _ i (T.mem_entry_cellOf i)) (Ne.symm hne),
      (tableauToMotzkinSteps_eq_down_iff T j).mpr ⟨by simp [hcj, c, hr], by simp [hcj, j]⟩⟩

/-- Maps a skew set-valued standard tableau of shape `(e + t, e) / (f, 0)` to its
corresponding admissible two-coloured Motzkin path from `(0, f)` to `(n, t)`. -/
def tableauToMotzkin {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) :
    AdmissibleMotzkinPath f t n :=
  ⟨⟨tableauToMotzkinSteps T, tableauToMotzkin_height_nonneg T, tableauToMotzkin_height_end T⟩,
    tableauToMotzkin_admissible T⟩

@[simp] theorem tableauToMotzkin_steps {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) (i : Fin n) :
    (tableauToMotzkin T).1.steps i =
      let c := T.cellOf i
      if c.1.1 = 0 then if i = (T.entry c).min' (T.nonempty' c) then .up else .umber
      else if i = (T.entry c).min' (T.nonempty' c) then .down else .denim := by
  rw [tableauToMotzkin]; rfl

@[simp] theorem tableauToMotzkin_downCount {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) :
    (tableauToMotzkin T).1.downCount = e := by
  rw [TwoColMotzkinPath.downCount_def]
  have heq : (Finset.univ.filter fun i : Fin n => (tableauToMotzkin T).1.steps i = .down) =
      Finset.univ.filter fun i : Fin n => i.1 < n ∧ tableauToMotzkinSteps T i = .down := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, i.2]
    rw [tableauToMotzkin_steps]; rfl
  rw [heq, step_lt_card_eq_rowMinLtSet T 1 0 e n .down
      (tableauToMotzkinSteps_eq_down_iff T) row1_bound (fun q hq => row1_mem_ok hq),
    rowMinLtSet_n T 1 0 e (fun q hq => row1_mem_ok hq), Finset.card_range]

@[simp] theorem tableauToMotzkin_upCount {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) :
    (tableauToMotzkin T).1.upCount + f = e + t :=
  (tableauToMotzkin T).1.upCount_eq_of_downCount (tableauToMotzkin_downCount T)

private theorem rowEntryCount_eq_step_add {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n)
    (r : ℕ) (s₁ s₂ : TwoColMotzkinStep) (hs : s₁ ≠ s₂)
    (hiff : ∀ i : Fin n, (T.cellOf i).1.1 = r ↔
      tableauToMotzkinSteps T i = s₁ ∨ tableauToMotzkinSteps T i = s₂) :
    T.rowEntryCount r =
      (Finset.univ.filter fun i : Fin n => (tableauToMotzkin T).1.steps i = s₁).card +
        (Finset.univ.filter fun i : Fin n => (tableauToMotzkin T).1.steps i = s₂).card := by
  have hsplit : (Finset.univ.filter fun i : Fin n => (T.cellOf i).1.1 = r) =
      (Finset.univ.filter fun i : Fin n => (tableauToMotzkin T).1.steps i = s₁) ∪
        (Finset.univ.filter fun i : Fin n => (tableauToMotzkin T).1.steps i = s₂) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rw [hiff i]; simp [tableauToMotzkin_steps, tableauToMotzkinSteps]
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => (tableauToMotzkin T).1.steps i = s₁)
      (Finset.univ.filter fun i : Fin n => (tableauToMotzkin T).1.steps i = s₂) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hs (h1.symm.trans h2)
  rw [SkewSetValuedStandardTableau.rowEntryCount_def, hsplit, Finset.card_union_of_disjoint hdisj]

@[simp] theorem tableauToMotzkin_umberCount {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) :
    (tableauToMotzkin T).1.umberCount + e + t = T.rowEntryCount 0 + f := by
  have hrow := rowEntryCount_eq_step_add T 0 .up .umber (by decide) fun i => by
    rw [tableauToMotzkinSteps_eq_up_iff, tableauToMotzkinSteps_eq_umber_iff]; tauto
  rw [← TwoColMotzkinPath.upCount_def, ← TwoColMotzkinPath.umberCount_def] at hrow
  have hup := tableauToMotzkin_upCount T; omega

@[simp] theorem tableauToMotzkin_denimCount {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) :
    (tableauToMotzkin T).1.denimCount + e = T.rowEntryCount 1 := by
  have hrow := rowEntryCount_eq_step_add T 1 .down .denim (by decide) fun i => by
    rw [tableauToMotzkinSteps_eq_down_iff, tableauToMotzkinSteps_eq_denim_iff]; tauto
  rw [← TwoColMotzkinPath.downCount_def, ← TwoColMotzkinPath.denimCount_def] at hrow
  have hdn := tableauToMotzkin_downCount T; omega

/-! ### Inverse map: admissible Motzkin path to tableau -/

private def motzkinCellRaw {f t n : ℕ} (P : AdmissibleMotzkinPath f t n) (i : Fin n) : ℕ × ℕ :=
  match P.1.steps i with
  | .up => (0, f + stepBefore .up P.1.steps i)
  | .umber => (0, f + stepBefore .up P.1.steps i - 1)
  | .down => (1, stepBefore .down P.1.steps i)
  | .denim => (1, stepBefore .down P.1.steps i - 1)

private theorem motzkinCellRaw_row0 {f t n : ℕ} (P : AdmissibleMotzkinPath f t n) {i : Fin n}
    (hi : P.1.steps i = .up ∨ P.1.steps i = .umber) :
    1 ≤ stepUpTo .up P.1.steps i ∧
      motzkinCellRaw P i = (0, f + stepUpTo .up P.1.steps i - 1) := by
  have hu := stepUpTo_eq_stepBefore_add .up P.1.steps i
  rcases hi with h | h
  · simp [h] at hu; refine ⟨by omega, ?_⟩; simp [motzkinCellRaw, h, hu]
  · obtain ⟨j, hjlt, hju⟩ := P.2.1 i h
    have hpos : 0 < stepBefore .up P.1.steps i :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt, hju⟩⟩
    have hne : P.1.steps i ≠ .up := by rw [h]; decide
    simp [hne] at hu; refine ⟨by omega, ?_⟩; simp [motzkinCellRaw, h, hu]

private theorem motzkinCellRaw_row1 {f t n : ℕ} (P : AdmissibleMotzkinPath f t n) {i : Fin n}
    (hi : P.1.steps i = .down ∨ P.1.steps i = .denim) :
    1 ≤ stepUpTo .down P.1.steps i ∧
      motzkinCellRaw P i = (1, stepUpTo .down P.1.steps i - 1) := by
  have hd := stepUpTo_eq_stepBefore_add .down P.1.steps i
  rcases hi with h | h
  · simp [h] at hd; refine ⟨by omega, ?_⟩; simp [motzkinCellRaw, h, hd]
  · obtain ⟨j, hjlt, hjd⟩ := P.2.2.2 i h
    have hpos : 0 < stepBefore .down P.1.steps i :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt, hjd⟩⟩
    have hne : P.1.steps i ≠ .down := by rw [h]; decide
    simp [hne] at hd; refine ⟨by omega, ?_⟩; simp [motzkinCellRaw, h, hd]

private theorem motzkinCellRaw_mem {f t n : ℕ} (P : AdmissibleMotzkinPath f t n) (i : Fin n) :
    motzkinCellRaw P i ∈ (twoRowShape P.1.downCount t).cells \ (firstRowShape f).cells := by
  rw [mem_sdiff_twoRowShape_firstRowShape_iff]
  have hbal := P.1.upCount_eq_of_downCount (e := P.1.downCount) rfl
  have hup_le : stepUpTo .up P.1.steps i ≤ P.1.upCount := by
    rw [TwoColMotzkinPath.upCount_def]; exact stepUpTo_le_card .up P.1.steps i
  have hdown_le : stepUpTo .down P.1.steps i ≤ P.1.downCount := by
    rw [TwoColMotzkinPath.downCount_def]; exact stepUpTo_le_card .down P.1.steps i
  cases hs : P.1.steps i
  · obtain ⟨_, h2⟩ := motzkinCellRaw_row0 P (Or.inl hs); rw [h2]
    exact Or.inl ⟨rfl, by omega, by omega⟩
  · obtain ⟨_, h2⟩ := motzkinCellRaw_row1 P (Or.inl hs); rw [h2]
    exact Or.inr ⟨rfl, by omega⟩
  · obtain ⟨_, h2⟩ := motzkinCellRaw_row0 P (Or.inr hs); rw [h2]
    exact Or.inl ⟨rfl, by omega, by omega⟩
  · obtain ⟨_, h2⟩ := motzkinCellRaw_row1 P (Or.inr hs); rw [h2]
    exact Or.inr ⟨rfl, by omega⟩

private def motzkinCell {f t n : ℕ} (P : AdmissibleMotzkinPath f t n) (i : Fin n) :
    ↥((twoRowShape P.1.downCount t).cells \ (firstRowShape f).cells) :=
  ⟨motzkinCellRaw P i, motzkinCellRaw_mem P i⟩

private theorem motzkinCellRaw_fst_eq_zero_iff {f t n : ℕ} (P : AdmissibleMotzkinPath f t n)
    (i : Fin n) : (motzkinCellRaw P i).1 = 0 ↔ P.1.steps i = .up ∨ P.1.steps i = .umber := by
  cases hs : P.1.steps i <;> simp [motzkinCellRaw, hs]

private theorem motzkinCellRaw_fst_eq_one_iff {f t n : ℕ} (P : AdmissibleMotzkinPath f t n)
    (i : Fin n) : (motzkinCellRaw P i).1 = 1 ↔ P.1.steps i = .down ∨ P.1.steps i = .denim := by
  cases hs : P.1.steps i <;> simp [motzkinCellRaw, hs]

/-- Maps an admissible two-coloured Motzkin path from `(0, f)` to `(n, t)` to the
corresponding skew set-valued standard tableau of shape
`(P.downCount + t, P.downCount) / (f, 0)`. -/
def motzkinToTableau {f t n : ℕ} (P : AdmissibleMotzkinPath f t n) :
    SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape P.1.downCount t) n where
  le := firstRowShape_le_twoRowShape_iff.mpr (P.1.le_add_of_downCount rfl)
  entry c := Finset.univ.filter fun i : Fin n => motzkinCell P i = c
  nonempty' c := by
    have hm := mem_sdiff_twoRowShape_firstRowShape_iff.mp c.2
    have hbal := P.1.upCount_eq_of_downCount (e := P.1.downCount) rfl
    rcases hm with ⟨hr0, hfcol, hcollt⟩ | ⟨hr1, hcollt⟩
    · have hq : c.1.2 - f < (Finset.univ.filter fun j : Fin n => P.1.steps j = .up).card := by
        rw [← TwoColMotzkinPath.upCount_def]; omega
      obtain ⟨i, hup, hbef⟩ := exists_step_with_stepBefore .up P.1.steps hq
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
      ext1; ext <;> simp [motzkinCell, motzkinCellRaw, hup, hr0, hbef, Nat.add_sub_cancel' hfcol]
    · have hq : c.1.2 < (Finset.univ.filter fun j : Fin n => P.1.steps j = .down).card := by
        rw [← TwoColMotzkinPath.downCount_def]; exact hcollt
      obtain ⟨i, hdn, hbef⟩ := exists_step_with_stepBefore .down P.1.steps hq
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
      ext1; ext <;> simp [motzkinCell, motzkinCellRaw, hdn, hr1, hbef]
  disjoint' c₁ c₂ hne := by
    dsimp only; rw [Finset.disjoint_left]; intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hne (hi₁.symm.trans hi₂)
  biUnion_eq_univ' := by
    ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
    exact ⟨motzkinCell P i, rfl⟩
  strict_order' c₁ c₂ hne hr hc a ha b hb := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    by_contra hnot
    have hba : b ≤ a := Nat.le_of_not_lt hnot
    have hlt_ba : b < a :=
      (lt_or_eq_of_le hba).resolve_right (fun h => hne (by subst h; exact ha.symm.trans hb))
    have ha_cell : motzkinCellRaw P a = c₁.1 := congrArg Subtype.val ha
    have hb_cell : motzkinCellRaw P b = c₂.1 := congrArg Subtype.val hb
    have hrow₁ : c₁.1.1 = 0 ∨ c₁.1.1 = 1 := by
      rcases mem_sdiff_twoRowShape_firstRowShape_iff.mp c₁.2 with ⟨h, _⟩ | ⟨h, _⟩ <;>
        [exact Or.inl h; exact Or.inr h]
    have hrow₂ : c₂.1.1 = 0 ∨ c₂.1.1 = 1 := by
      rcases mem_sdiff_twoRowShape_firstRowShape_iff.mp c₂.2 with ⟨h, _⟩ | ⟨h, _⟩ <;>
        [exact Or.inl h; exact Or.inr h]
    rcases hrow₁ with hr1 | hr1 <;> rcases hrow₂ with hr2 | hr2
    · obtain ⟨_, h2a⟩ :=
        motzkinCellRaw_row0 P ((motzkinCellRaw_fst_eq_zero_iff P a).mp (by rw [ha_cell, hr1]))
      obtain ⟨_, h2b⟩ :=
        motzkinCellRaw_row0 P ((motzkinCellRaw_fst_eq_zero_iff P b).mp (by rw [hb_cell, hr2]))
      have hc12 : c₁.1.2 < c₂.1.2 :=
        lt_of_le_of_ne hc fun h => hne (Subtype.ext (Prod.ext (hr1.trans hr2.symm) h))
      have hmono := stepUpTo_mono .up P.1.steps hba
      rw [← ha_cell, h2a, ← hb_cell, h2b] at hc12; dsimp only at hc12; omega
    · have ha_s := (motzkinCellRaw_fst_eq_zero_iff P a).mp (by rw [ha_cell, hr1])
      have hb_s := (motzkinCellRaw_fst_eq_one_iff P b).mp (by rw [hb_cell, hr2])
      obtain ⟨_, h2a⟩ := motzkinCellRaw_row0 P ha_s
      obtain ⟨_, h2b⟩ := motzkinCellRaw_row1 P hb_s
      have hht_b := P.1.height_nonneg (k := b.1 + 1) b.2
      rw [TwoColMotzkinPath.height_def, ← motzkinHeight_def, motzkinHeight_fin_succ] at hht_b
      have hup_le := stepUpTo_le_stepBefore_of_lt .up P.1.steps hlt_ba
      have hdn_le := stepUpTo_le_stepBefore_of_lt .down P.1.steps hlt_ba
      have hua := stepUpTo_eq_stepBefore_add .up P.1.steps a
      rw [← ha_cell, h2a, ← hb_cell, h2b] at hc; dsimp only at hc
      rcases ha_s with hsa | hsa
      · simp [hsa] at hua; omega
      · have hht_a := P.1.height_nonneg a.2.le
        rw [TwoColMotzkinPath.height_def, ← motzkinHeight_def, motzkinHeight_fin_val] at hht_a
        have hadm := P.2.2.1 a hsa
        rw [TwoColMotzkinPath.height_def, ← motzkinHeight_def, motzkinHeight_fin_val] at hadm
        have hne_up : P.1.steps a ≠ .up := by rw [hsa]; decide
        simp [hne_up] at hua; omega
    · omega
    · obtain ⟨_, h2a⟩ :=
        motzkinCellRaw_row1 P ((motzkinCellRaw_fst_eq_one_iff P a).mp (by rw [ha_cell, hr1]))
      obtain ⟨_, h2b⟩ :=
        motzkinCellRaw_row1 P ((motzkinCellRaw_fst_eq_one_iff P b).mp (by rw [hb_cell, hr2]))
      have hc12 : c₁.1.2 < c₂.1.2 :=
        lt_of_le_of_ne hc fun h => hne (Subtype.ext (Prod.ext (hr1.trans hr2.symm) h))
      have hmono := stepUpTo_mono .down P.1.steps hba
      rw [← ha_cell, h2a, ← hb_cell, h2b] at hc12; dsimp only at hc12; omega

private theorem motzkinToTableau_cellOf {f t n : ℕ}
    (P : AdmissibleMotzkinPath f t n) (i : Fin n) :
    (motzkinToTableau P).cellOf i = motzkinCell P i :=
  SkewSetValuedStandardTableau.cellOf_mem_entry _ (by simp [motzkinToTableau])

private theorem motzkinToTableau_rowEntryCount_eq {f t n : ℕ} (P : AdmissibleMotzkinPath f t n)
    (r : ℕ) (s₁ s₂ : TwoColMotzkinStep) (hs : s₁ ≠ s₂)
    (hiff : ∀ i : Fin n, (motzkinCellRaw P i).1 = r ↔ P.1.steps i = s₁ ∨ P.1.steps i = s₂) :
    (motzkinToTableau P).rowEntryCount r =
      (Finset.univ.filter fun i : Fin n => P.1.steps i = s₁).card +
        (Finset.univ.filter fun i : Fin n => P.1.steps i = s₂).card := by
  rw [SkewSetValuedStandardTableau.rowEntryCount_def]
  have hset : (Finset.univ.filter fun i : Fin n => ((motzkinToTableau P).cellOf i).1.1 = r) =
      (Finset.univ.filter fun i : Fin n => P.1.steps i = s₁) ∪
        (Finset.univ.filter fun i : Fin n => P.1.steps i = s₂) := by
    ext i; simp only [motzkinToTableau_cellOf, motzkinCell, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_union]; exact hiff i
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => P.1.steps i = s₁)
      (Finset.univ.filter fun i : Fin n => P.1.steps i = s₂) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hs (h1.symm.trans h2)
  rw [hset, Finset.card_union_of_disjoint hdisj]

@[simp] theorem motzkinToTableau_rowEntryCount_zero {f t n : ℕ} (P : AdmissibleMotzkinPath f t n) :
    (motzkinToTableau P).rowEntryCount 0 + f = P.1.umberCount + P.1.downCount + t := by
  have h := motzkinToTableau_rowEntryCount_eq P 0 .up .umber (by decide)
    (motzkinCellRaw_fst_eq_zero_iff P)
  rw [← TwoColMotzkinPath.upCount_def, ← TwoColMotzkinPath.umberCount_def] at h
  have hbal := P.1.upCount_eq_of_downCount (e := P.1.downCount) rfl; omega

@[simp] theorem motzkinToTableau_rowEntryCount_one {f t n : ℕ} (P : AdmissibleMotzkinPath f t n) :
    (motzkinToTableau P).rowEntryCount 1 = P.1.denimCount + P.1.downCount := by
  have h := motzkinToTableau_rowEntryCount_eq P 1 .down .denim (by decide)
    (motzkinCellRaw_fst_eq_one_iff P)
  rw [← TwoColMotzkinPath.downCount_def, ← TwoColMotzkinPath.denimCount_def] at h; omega

/-! ### Left and right inverse proofs and Lemma 8 equivalences -/

private theorem motzkinToTableau_min_up {f t n : ℕ} (P : AdmissibleMotzkinPath f t n)
    {i : Fin n} (hs : P.1.steps i = .up) :
    i = ((motzkinToTableau P).entry (motzkinCell P i)).min'
      ((motzkinToTableau P).nonempty' _) := by
  set T := motzkinToTableau P
  apply le_antisymm
  · apply Finset.le_min'; intro j hj
    have hjcell : motzkinCell P j = motzkinCell P i := by
      simpa [T, motzkinToTableau_cellOf] using (T.mem_entry_cellOf_iff).mp hj
    have hj_s : P.1.steps j = .up ∨ P.1.steps j = .umber :=
      (motzkinCellRaw_fst_eq_zero_iff P j).mp (by
        simpa [motzkinCell, motzkinCellRaw, hs] using congrArg (fun x => x.1.1) hjcell)
    obtain ⟨_, h2j⟩ := motzkinCellRaw_row0 P hj_s
    obtain ⟨_, h2i⟩ := motzkinCellRaw_row0 P (Or.inl hs)
    have hcol := congrArg (fun x => x.1.2) hjcell; simp only [motzkinCell, h2j, h2i] at hcol
    by_contra hji
    have hle := stepUpTo_le_stepBefore_of_lt .up P.1.steps (Nat.lt_of_not_le hji)
    have hui := stepUpTo_eq_stepBefore_add .up P.1.steps i
    simp [hs] at hui; omega
  · exact Finset.min'_le _ _ (by simp [T, motzkinToTableau])

private theorem motzkinToTableau_min_down {f t n : ℕ} (P : AdmissibleMotzkinPath f t n)
    {i : Fin n} (hs : P.1.steps i = .down) :
    i = ((motzkinToTableau P).entry (motzkinCell P i)).min'
      ((motzkinToTableau P).nonempty' _) := by
  set T := motzkinToTableau P
  apply le_antisymm
  · apply Finset.le_min'; intro j hj
    have hjcell : motzkinCell P j = motzkinCell P i := by
      simpa [T, motzkinToTableau_cellOf] using (T.mem_entry_cellOf_iff).mp hj
    have hj_s : P.1.steps j = .down ∨ P.1.steps j = .denim :=
      (motzkinCellRaw_fst_eq_one_iff P j).mp (by
        simpa [motzkinCell, motzkinCellRaw, hs] using congrArg (fun x => x.1.1) hjcell)
    obtain ⟨_, h2j⟩ := motzkinCellRaw_row1 P hj_s
    obtain ⟨_, h2i⟩ := motzkinCellRaw_row1 P (Or.inl hs)
    have hcol := congrArg (fun x => x.1.2) hjcell; simp only [motzkinCell, h2j, h2i] at hcol
    by_contra hji
    have hle := stepUpTo_le_stepBefore_of_lt .down P.1.steps (Nat.lt_of_not_le hji)
    have hdi := stepUpTo_eq_stepBefore_add .down P.1.steps i
    simp [hs] at hdi; omega
  · exact Finset.min'_le _ _ (by simp [T, motzkinToTableau])

private theorem motzkinToTableau_not_min_of_exists {f t n : ℕ} (P : AdmissibleMotzkinPath f t n)
    {i : Fin n} (st : TwoColMotzkinStep) (hst : P.1.steps i ≠ st)
    (hex : ∃ j : Fin n, j < i ∧ P.1.steps j = st)
    (hstep_eq : ∀ j : Fin n, P.1.steps j = st →
      stepUpTo st P.1.steps j = stepUpTo st P.1.steps i → motzkinCell P j = motzkinCell P i) :
    i ≠ ((motzkinToTableau P).entry (motzkinCell P i)).min'
      ((motzkinToTableau P).nonempty' _) := by
  let S := Finset.univ.filter fun j : Fin n => j < i ∧ P.1.steps j = st
  obtain ⟨j₀, hj₀lt, hj₀s⟩ := hex
  have hS : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀lt, hj₀s⟩⟩
  let j₁ := S.max' hS; have hj₁_mem := Finset.max'_mem S hS
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁_mem
  have hu_eq : stepUpTo st P.1.steps j₁ = stepUpTo st P.1.steps i := by
    have hset : (Finset.univ.filter fun j : Fin n => j ≤ j₁ ∧ P.1.steps j = st) =
        Finset.univ.filter fun j : Fin n => j ≤ i ∧ P.1.steps j = st := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hj, hjs⟩ => ⟨hj.trans hj₁_mem.1.le, hjs⟩, fun ⟨hj, hjs⟩ =>
        ⟨Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (lt_or_eq_of_le hj).resolve_right (fun he => absurd (he ▸ hjs) hst), hjs⟩), hjs⟩⟩
    rw [stepUpTo, stepUpTo, hset]
  have hj₁_in : j₁ ∈ (motzkinToTableau P).entry (motzkinCell P i) := by
    simp only [motzkinToTableau, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hstep_eq j₁ hj₁_mem.2 hu_eq
  intro heq
  have hle := Finset.min'_le ((motzkinToTableau P).entry (motzkinCell P i)) j₁ hj₁_in
  rw [← heq] at hle; exact absurd hle (not_le_of_gt hj₁_mem.1)

/-- `tableauToMotzkin` is left-inverse to `motzkinToTableau`. -/
theorem tableauToMotzkin_motzkinToTableau {f t n : ℕ} (P : AdmissibleMotzkinPath f t n) :
    tableauToMotzkin (motzkinToTableau P) = P := by
  ext i; rw [tableauToMotzkin_steps]; dsimp only; rw [motzkinToTableau_cellOf]
  cases hs : P.1.steps i
  · have hrow : (motzkinCell P i).1.1 = 0 := by
      rw [motzkinCell, (motzkinCellRaw_fst_eq_zero_iff P i).mpr (Or.inl hs)]
    have hmin := motzkinToTableau_min_up P hs; split_ifs; rfl
  · have hrow : (motzkinCell P i).1.1 = 1 := by
      rw [motzkinCell, (motzkinCellRaw_fst_eq_one_iff P i).mpr (Or.inl hs)]
    have hne0 : (motzkinCell P i).1.1 ≠ 0 := by omega
    have hmin := motzkinToTableau_min_down P hs
    split_ifs <;> [exact absurd ‹_ = 0› hne0; rfl]
  · have hrow : (motzkinCell P i).1.1 = 0 := by
      rw [motzkinCell, (motzkinCellRaw_fst_eq_zero_iff P i).mpr (Or.inr hs)]
    have hne := motzkinToTableau_not_min_of_exists P .up (by rw [hs]; decide) (P.2.1 i hs)
      fun j hju hu => Subtype.ext (by
        obtain ⟨_, h2j⟩ := motzkinCellRaw_row0 P (Or.inl hju)
        obtain ⟨_, h2i⟩ := motzkinCellRaw_row0 P (Or.inr hs)
        simp only [motzkinCell]; rw [h2j, h2i, hu])
    split_ifs; rfl
  · have hrow : (motzkinCell P i).1.1 = 1 := by
      rw [motzkinCell, (motzkinCellRaw_fst_eq_one_iff P i).mpr (Or.inr hs)]
    have hne0 : (motzkinCell P i).1.1 ≠ 0 := by omega
    have hne := motzkinToTableau_not_min_of_exists P .down (by rw [hs]; decide) (P.2.2.2 i hs)
      fun j hjd hd => Subtype.ext (by
        obtain ⟨_, h2j⟩ := motzkinCellRaw_row1 P (Or.inl hjd)
        obtain ⟨_, h2i⟩ := motzkinCellRaw_row1 P (Or.inr hs)
        simp only [motzkinCell]; rw [h2j, h2i, hd])
    split_ifs <;> [exact absurd ‹_ = 0› hne0; rfl]

private theorem rowMinLtSet_succ {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n)
    (r start len : ℕ) {i : Fin n} (hr : (T.cellOf i).1.1 = r)
    (hbound : start ≤ (T.cellOf i).1.2 ∧ (T.cellOf i).1.2 < start + len)
    (hmem_ok : ∀ q < len, (r, start + q) ∈ (twoRowShape e t).cells \ (firstRowShape f).cells) :
    rowMinLtSet T r start len (i.1 + 1) = Finset.range ((T.cellOf i).1.2 - start + 1) := by
  set c := T.cellOf i; set q := c.1.2 - start
  ext s; simp only [rowMinLtSet, Finset.mem_filter, Finset.mem_range]; constructor
  · rintro ⟨_, hmem, hmin⟩; by_contra hs_not
    have hne_c : c ≠ ⟨(r, start + s), hmem⟩ := by
      intro h; have := congrArg (fun x => x.1.2) h; dsimp only at this; omega
    have hlt_min : i.1 < ((T.entry ⟨(r, start + s), hmem⟩).min' (T.nonempty' _)).1 :=
      T.strict_order hne_c (by rw [hr]) (by dsimp only; omega)
        (T.mem_entry_cellOf i) (Finset.min'_mem _ (T.nonempty' _))
    omega
  · intro hs_lt; have hmem := hmem_ok s (by omega); refine ⟨by omega, hmem, ?_⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs_lt) with hlt_s | rfl
    · have hne_c : (⟨(r, start + s), hmem⟩ :
          ↥((twoRowShape e t).cells \ (firstRowShape f).cells)) ≠ c := by
        intro h; have := congrArg (fun x => x.1.2) h; dsimp only at this; omega
      exact Nat.lt_succ_of_lt (T.strict_order hne_c (by rw [hr]) (by dsimp only; omega)
        (Finset.min'_mem _ (T.nonempty' _)) (T.mem_entry_cellOf i))
    · have hc_eq : (⟨(r, start + q), hmem⟩ :
          ↥((twoRowShape e t).cells \ (firstRowShape f).cells)) = c := by
        ext1; ext <;> simp [hr, q, Nat.add_sub_cancel' hbound.1]
      have hmin_lt : ((T.entry c).min' (T.nonempty' c)).1 < i.1 + 1 :=
        Nat.lt_succ_of_le (Finset.min'_le _ _ (T.mem_entry_cellOf i))
      simpa [hc_eq] using hmin_lt

private theorem motzkinToTableau_tableauToMotzkin_cell {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) (i : Fin n) :
    ((motzkinToTableau (tableauToMotzkin T)).cellOf i).1 = (T.cellOf i).1 := by
  rw [motzkinToTableau_cellOf, motzkinCell]; dsimp only; set P := tableauToMotzkin T
  rcases mem_sdiff_twoRowShape_firstRowShape_iff.mp (T.cellOf i).2 with
      ⟨hr0, hfcol, hcollt⟩ | ⟨hr1, hcollt⟩
  · have hstep : P.1.steps i = .up ∨ P.1.steps i = .umber := by
      simp only [P, tableauToMotzkin_steps]
      split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    obtain ⟨_, hraw⟩ := motzkinCellRaw_row0 P hstep
    have hup_eq : stepUpTo .up P.1.steps i = (rowMinLtSet T 0 f (e + t - f) (i.1 + 1)).card := by
      have hset : (Finset.univ.filter fun j : Fin n => j ≤ i ∧ P.1.steps j = .up) =
          Finset.univ.filter fun j : Fin n => j.1 < i.1 + 1 ∧ tableauToMotzkinSteps T j = .up := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, tableauToMotzkin_steps]
        exact and_congr_left fun _ => Nat.lt_succ_iff.symm
      rw [stepUpTo, hset, step_lt_card_eq_rowMinLtSet T 0 f (e + t - f) (i.1 + 1) .up
        (tableauToMotzkinSteps_eq_up_iff T) (row0_bound T) (fun q hq => row0_mem_ok T hq)]
    rw [hraw, hup_eq, rowMinLtSet_succ T 0 f (e + t - f) hr0 (row0_bound T _ hr0)
      (fun q hq => row0_mem_ok T hq), Finset.card_range]
    ext <;> [exact hr0.symm; omega]
  · have hstep : P.1.steps i = .down ∨ P.1.steps i = .denim := by
      simp only [P, tableauToMotzkin_steps]
      have hne0 : (T.cellOf i).1.1 ≠ 0 := by omega
      split_ifs <;> [contradiction; contradiction; exact Or.inl rfl; exact Or.inr rfl]
    obtain ⟨_, hraw⟩ := motzkinCellRaw_row1 P hstep
    have hdn_eq : stepUpTo .down P.1.steps i = (rowMinLtSet T 1 0 e (i.1 + 1)).card := by
      have hset : (Finset.univ.filter fun j : Fin n => j ≤ i ∧ P.1.steps j = .down) =
          Finset.univ.filter fun j : Fin n =>
            j.1 < i.1 + 1 ∧ tableauToMotzkinSteps T j = .down := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, tableauToMotzkin_steps]
        exact and_congr_left fun _ => Nat.lt_succ_iff.symm
      rw [stepUpTo, hset, step_lt_card_eq_rowMinLtSet T 1 0 e (i.1 + 1) .down
        (tableauToMotzkinSteps_eq_down_iff T) row1_bound (fun q hq => row1_mem_ok hq)]
    rw [hraw, hdn_eq, rowMinLtSet_succ T 1 0 e hr1 (row1_bound _ hr1)
      (fun q hq => row1_mem_ok hq), Finset.card_range]
    ext <;> [exact hr1.symm; omega]

private theorem sigma_eq_of_cellOf_eq {f t n e₁ e₂ : ℕ} (he : e₁ = e₂)
    {T₁ : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e₁ t) n}
    {T₂ : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e₂ t) n}
    (h : ∀ i : Fin n, (T₁.cellOf i).1 = (T₂.cellOf i).1) :
    (⟨e₁, T₁⟩ : Σ e : ℕ, SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) =
      ⟨e₂, T₂⟩ := by
  subst he; congr 1; exact SkewSetValuedStandardTableau.ext_cellOf fun i => Subtype.ext (h i)

private theorem boundedSigma_eq_of_cellOf_eq {f t n : ℕ} {e₁ e₂ : Fin (n + 1)}
    (he : e₁.1 = e₂.1)
    {T₁ : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e₁.1 t) n}
    {T₂ : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e₂.1 t) n}
    (h : ∀ i : Fin n, (T₁.cellOf i).1 = (T₂.cellOf i).1) :
    (⟨e₁, T₁⟩ : Σ e : Fin (n + 1),
      SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e.1 t) n) = ⟨e₂, T₂⟩ := by
  rcases e₁ with ⟨k₁, hk₁⟩; rcases e₂ with ⟨k₂, hk₂⟩; dsimp only at he; subst he
  congr 1; exact SkewSetValuedStandardTableau.ext_cellOf fun i => Subtype.ext (h i)

private def castTableau {f t n e₁ e₂ : ℕ} (he : e₁ = e₂)
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e₁ t) n) :
    SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e₂ t) n := he ▸ T

private theorem castTableau_cellOf {f t n e₁ e₂ : ℕ} (he : e₁ = e₂)
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e₁ t) n) (i : Fin n) :
    ((castTableau he T).cellOf i).1 = (T.cellOf i).1 := by subst he; rfl

private theorem castTableau_rowEntryCount {f t n e₁ e₂ : ℕ} (he : e₁ = e₂)
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e₁ t) n) (r : ℕ) :
    (castTableau he T).rowEntryCount r = T.rowEntryCount r := by subst he; rfl

private theorem tableauToMotzkin_castTableau {f t n e₁ e₂ : ℕ} (he : e₁ = e₂)
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e₁ t) n) :
    tableauToMotzkin (castTableau he T) = tableauToMotzkin T := by subst he; rfl

/-- Inverse identity at fixed `e`: transporting `motzkinToTableau (tableauToMotzkin T)` back to
shape `(e + t, e) / (f, 0)` recovers `T`. -/
theorem motzkinToTableau_tableauToMotzkin {f e t n : ℕ}
    (T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) :
    tableauToMotzkin_downCount T ▸ motzkinToTableau (tableauToMotzkin T) = T := by
  apply SkewSetValuedStandardTableau.ext_cellOf; intro i
  exact Subtype.ext ((castTableau_cellOf (tableauToMotzkin_downCount T) _ i).trans
    (motzkinToTableau_tableauToMotzkin_cell T i))

/-- Cumulative bijection between skew set-valued standard tableaux of shape `(e + t, e) / (f, 0)`
over all `e : ℕ` and admissible two-coloured Motzkin paths from `(0, f)` to `(n, t)`. -/
def skewTableauSigmaEquivMotzkin (f t n : ℕ) :
    (Σ e : ℕ, SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) ≃
      AdmissibleMotzkinPath f t n where
  toFun p := tableauToMotzkin p.2
  invFun P := ⟨P.1.downCount, motzkinToTableau P⟩
  left_inv p := by
    rcases p with ⟨e, T⟩
    exact sigma_eq_of_cellOf_eq (tableauToMotzkin_downCount T)
      (motzkinToTableau_tableauToMotzkin_cell T)
  right_inv P := tableauToMotzkin_motzkinToTableau P

/-- Bijection between skew set-valued standard tableaux of shape `(e + t, e) / (f, 0)` and
admissible two-coloured Motzkin paths from `(0, f)` to `(n, t)` with `e` down-steps. -/
def skewTableauEquivMotzkinDownCount (f t e n : ℕ) :
    SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n ≃
      {P : AdmissibleMotzkinPath f t n // P.1.downCount = e} where
  toFun T := ⟨tableauToMotzkin T, tableauToMotzkin_downCount T⟩
  invFun P := castTableau P.2 (motzkinToTableau P.1)
  left_inv T := motzkinToTableau_tableauToMotzkin T
  right_inv P := by
    rcases P with ⟨P, hP⟩; ext1
    exact (tableauToMotzkin_castTableau hP (motzkinToTableau P)).trans
      (tableauToMotzkin_motzkinToTableau P)

private def castLeft {d₁ d₂ outer : YoungDiagram} {n : ℕ} (hd : d₁ = d₂)
    (T : SkewSetValuedStandardTableau d₁ outer n) : SkewSetValuedStandardTableau d₂ outer n :=
  hd ▸ T

private theorem castLeft_castLeft {d₁ d₂ outer : YoungDiagram} {n : ℕ} (hd : d₁ = d₂)
    (T : SkewSetValuedStandardTableau d₁ outer n) : castLeft hd.symm (castLeft hd T) = T := by
  subst hd; rfl

/-- Cumulative bijection for straight-shape set-valued standard tableaux `(e + t, e)`. -/
def straightTableauSigmaEquivMotzkin (t n : ℕ) :
    (Σ e : ℕ, SetValuedStandardTableau (twoRowShape e t) n) ≃ AdmissibleMotzkinPath 0 t n :=
  let eqvBot :
      (Σ e : ℕ, SetValuedStandardTableau (twoRowShape e t) n) ≃
        (Σ e : ℕ, SkewSetValuedStandardTableau (firstRowShape 0) (twoRowShape e t) n) :=
    Equiv.sigmaCongrRight fun _ =>
      { toFun := castLeft firstRowShape_zero.symm
        invFun := castLeft firstRowShape_zero
        left_inv := castLeft_castLeft firstRowShape_zero.symm
        right_inv := castLeft_castLeft firstRowShape_zero }
  eqvBot.trans (skewTableauSigmaEquivMotzkin 0 t n)

/-- Refined bijection between skew set-valued standard tableaux of shape
`(e + t, e) / (f, 0)` and admissible two-coloured Motzkin paths from `(0, f)` to `(n, t)`. -/
def lemma8Equiv (f t e c d n : ℕ) (hn : c + d + 2 * e + t = n + f) :
    {T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n //
      T.rowEntryCount 0 + f = c + e + t ∧ T.rowEntryCount 1 = d + e} ≃
    {P : AdmissibleMotzkinPath f t n //
      P.1.umberCount = c ∧ P.1.downCount = e ∧ P.1.denimCount = d} where
  toFun T :=
    ⟨tableauToMotzkin T.1, by
      have hdown := tableauToMotzkin_downCount T.1
      have humb := tableauToMotzkin_umberCount T.1
      have hden := tableauToMotzkin_denimCount T.1
      rcases T.2 with ⟨h0, h1⟩; exact ⟨by omega, hdown, by omega⟩⟩
  invFun P :=
    ⟨castTableau P.2.2.1 (motzkinToTableau P.1), by
      rcases P.2 with ⟨hc, he, hd⟩
      have h0 : (castTableau he (motzkinToTableau P.1)).rowEntryCount 0 + f = c + e + t := by
        rw [castTableau_rowEntryCount, motzkinToTableau_rowEntryCount_zero, hc, he]
      have hsum := rowEntryCount_zero_add_one (castTableau he (motzkinToTableau P.1))
      exact ⟨h0, by omega⟩⟩
  left_inv T := by ext1; exact motzkinToTableau_tableauToMotzkin T.1
  right_inv P := by
    rcases P with ⟨P, hP⟩; ext1
    exact (tableauToMotzkin_castTableau hP.2.1 (motzkinToTableau P)).trans
      (tableauToMotzkin_motzkinToTableau P)

/-! ### Cardinality corollaries -/

theorem card_skewSetValuedStandardTableau_eq_card_admissibleMotzkinPath
    (f t e c d n : ℕ) (hn : c + d + 2 * e + t = n + f) :
    Fintype.card {T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n //
      T.rowEntryCount 0 + f = c + e + t ∧ T.rowEntryCount 1 = d + e} =
    Fintype.card {P : AdmissibleMotzkinPath f t n //
      P.1.umberCount = c ∧ P.1.downCount = e ∧ P.1.denimCount = d} :=
  Fintype.card_congr (lemma8Equiv f t e c d n hn)

theorem card_skewTableau_eq_card_admissibleMotzkinPath_downCount (f t e n : ℕ) :
    Fintype.card (SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) =
      Fintype.card {P : AdmissibleMotzkinPath f t n // P.1.downCount = e} :=
  Fintype.card_congr (skewTableauEquivMotzkinDownCount f t e n)

/-- Bijection between all two-row skew tableaux of fixed difference `t` and admissible paths. -/
def skewTableauBoundedSigmaEquivMotzkin (f t n : ℕ) :
    (Σ e : Fin (n + 1),
      SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e.1 t) n) ≃
      AdmissibleMotzkinPath f t n where
  toFun p := tableauToMotzkin p.2
  invFun P :=
    ⟨⟨P.1.downCount, Nat.lt_succ_of_le (secondRow_le_entries (motzkinToTableau P))⟩,
      motzkinToTableau P⟩
  left_inv p := by
    rcases p with ⟨e, T⟩
    exact boundedSigma_eq_of_cellOf_eq (tableauToMotzkin_downCount T)
      (motzkinToTableau_tableauToMotzkin_cell T)
  right_inv P := tableauToMotzkin_motzkinToTableau P

theorem card_sigma_skewSetValuedStandardTableau_eq_card_admissibleMotzkinPath (f t n : ℕ) :
    Fintype.card (Σ e : Fin (n + 1),
      SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e.1 t) n) =
    Fintype.card (AdmissibleMotzkinPath f t n) :=
  Fintype.card_congr (skewTableauBoundedSigmaEquivMotzkin f t n)

theorem sum_card_skewSetValuedStandardTableau_eq_card_admissibleMotzkinPath (f t n : ℕ) :
    ∑ e ∈ Finset.range (n + 1),
      Fintype.card (SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n) =
    Fintype.card (AdmissibleMotzkinPath f t n) := by
  rw [← card_sigma_skewSetValuedStandardTableau_eq_card_admissibleMotzkinPath f t n,
    Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]

theorem sum_card_setValuedStandardTableau_eq_card_admissibleMotzkinPath (t n : ℕ) :
    ∑ e ∈ Finset.range (n + 1),
      Fintype.card (SetValuedStandardTableau (twoRowShape e t) n) =
    Fintype.card (AdmissibleMotzkinPath 0 t n) := by
  rw [← sum_card_skewSetValuedStandardTableau_eq_card_admissibleMotzkinPath 0 t n]
  refine Finset.sum_congr rfl fun e _ => ?_; rw [firstRowShape_zero]

/-! ### Non-degenerate benchmark examples -/

private def fig3Entry (c : ↥((twoRowShape 3 1).cells \ (firstRowShape 2).cells)) : Finset (Fin 9) :=
  match c.1 with
  | (0, 2) => {2, 3} | (0, 3) => {7} | (1, 0) => {0} | (1, 1) => {1, 4, 5, 6}
  | (1, 2) => {8} | _ => {0}

private abbrev Fig3Cell := ↥((twoRowShape 3 1).cells \ (firstRowShape 2).cells)

private def f3c (r c : ℕ) (h : (r = 0 ∧ 2 ≤ c ∧ c < 4) ∨ (r = 1 ∧ c < 3)) : Fig3Cell :=
  ⟨(r, c), mem_sdiff_twoRowShape_firstRowShape_iff.mpr h⟩
private def c02 : Fig3Cell := f3c 0 2 (Or.inl ⟨rfl, by omega, by omega⟩)
private def c03 : Fig3Cell := f3c 0 3 (Or.inl ⟨rfl, by omega, by omega⟩)
private def c10 : Fig3Cell := f3c 1 0 (Or.inr ⟨rfl, by omega⟩)
private def c11 : Fig3Cell := f3c 1 1 (Or.inr ⟨rfl, by omega⟩)
private def c12 : Fig3Cell := f3c 1 2 (Or.inr ⟨rfl, by omega⟩)

private theorem fig3Entry_eq (c : Fig3Cell) :
    (c.1 = (0, 2) ∧ fig3Entry c = {2, 3}) ∨ (c.1 = (0, 3) ∧ fig3Entry c = {7}) ∨
    (c.1 = (1, 0) ∧ fig3Entry c = {0}) ∨ (c.1 = (1, 1) ∧ fig3Entry c = {1, 4, 5, 6}) ∨
    (c.1 = (1, 2) ∧ fig3Entry c = {8}) := by
  have hc := mem_sdiff_twoRowShape_firstRowShape_iff.mp c.2
  rcases c with ⟨⟨r, k⟩, _⟩; dsimp only at hc
  rcases hc with ⟨rfl, hk1, hk2⟩ | ⟨rfl, hk⟩
  · rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;>
      [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr (Or.inl ⟨rfl, rfl⟩)]
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      [exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩));
       exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)));
       exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))]

/-- Non-degenerate benchmark skew tableau of shape `(4, 3) / (2, 0)` with `9` entries. -/
def fig3Tableau : SkewSetValuedStandardTableau (firstRowShape 2) (twoRowShape 3 1) 9 where
  le := firstRowShape_le_twoRowShape_iff.mpr (by omega)
  entry := fig3Entry
  nonempty' c := by
    rcases fig3Entry_eq c with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  disjoint' c₁ c₂ hne := by
    rcases fig3Entry_eq c₁ with ⟨hc1, he1⟩ | ⟨hc1, he1⟩ | ⟨hc1, he1⟩ | ⟨hc1, he1⟩ | ⟨hc1, he1⟩ <;>
    rcases fig3Entry_eq c₂ with ⟨hc2, he2⟩ | ⟨hc2, he2⟩ | ⟨hc2, he2⟩ | ⟨hc2, he2⟩ | ⟨hc2, he2⟩ <;>
      first | exact absurd (Subtype.ext (hc1.trans hc2.symm)) hne | (rw [he1, he2]; decide)
  biUnion_eq_univ' := by
    ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    fin_cases i <;>
      first | (refine ⟨c10, ?_⟩; simp [fig3Entry, c10, f3c]; done) |
        (refine ⟨c11, ?_⟩; simp [fig3Entry, c11, f3c]; done) |
        (refine ⟨c02, ?_⟩; simp [fig3Entry, c02, f3c]; done) |
        (refine ⟨c03, ?_⟩; simp [fig3Entry, c03, f3c]; done) |
        (refine ⟨c12, ?_⟩; simp [fig3Entry, c12, f3c])
  strict_order' c₁ c₂ hne hr hc a ha b hb := by
    rcases fig3Entry_eq c₁ with ⟨hc1, he1⟩ | ⟨hc1, he1⟩ | ⟨hc1, he1⟩ | ⟨hc1, he1⟩ | ⟨hc1, he1⟩ <;>
    rcases fig3Entry_eq c₂ with ⟨hc2, he2⟩ | ⟨hc2, he2⟩ | ⟨hc2, he2⟩ | ⟨hc2, he2⟩ | ⟨hc2, he2⟩ <;>
      first
      | exact absurd (Subtype.ext (hc1.trans hc2.symm)) hne
      | (rw [hc1, hc2] at hr hc; dsimp only at hr hc; omega)
      | (rw [he1] at ha; rw [he2] at hb; revert a b; decide)

/-- Admissible two-coloured Motzkin path corresponding to `fig3Tableau`. -/
def fig3Path : AdmissibleMotzkinPath 2 1 9 :=
  ⟨⟨![.down, .down, .up, .umber, .denim, .denim, .denim, .up, .down], by decide, by decide⟩,
    by decide⟩

private theorem fig3_step {i : Fin 9} (c : Fig3Cell) (s : Finset (Fin 9)) (m : Fin 9)
    (hi : i ∈ fig3Entry c) (he : fig3Entry c = s) (hm : m ∈ s ∧ ∀ y ∈ s, m ≤ y) :
    (tableauToMotzkin fig3Tableau).1.steps i =
      if c.1.1 = 0 then (if i = m then .up else .umber)
      else (if i = m then .down else .denim) := by
  have hmin : (fig3Tableau.entry c).min' (fig3Tableau.nonempty' c) = m := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (by change m ∈ fig3Entry c; exact he ▸ hm.1)
    · apply Finset.le_min'; intro y hy
      change y ∈ fig3Entry c at hy; rw [he] at hy; exact hm.2 y hy
  rw [tableauToMotzkin_steps]; dsimp only
  rw [fig3Tableau.cellOf_mem_entry (show i ∈ fig3Tableau.entry c from hi), hmin]

/-- Verification of the forward bijection and counts on the benchmark tableau. -/
theorem tableauToMotzkin_fig3Tableau :
    tableauToMotzkin fig3Tableau = fig3Path ∧
      fig3Tableau.rowEntryCount 0 + 2 = 1 + 3 + 1 ∧
      fig3Tableau.rowEntryCount 1 = 3 + 3 ∧
      fig3Path.1.umberCount = 1 ∧ fig3Path.1.downCount = 3 ∧ fig3Path.1.denimCount = 3 := by
  have hpath : tableauToMotzkin fig3Tableau = fig3Path := by
    ext i; fin_cases i
    · exact (fig3_step c10 {0} 0 (by decide) rfl (by decide)).trans rfl
    · exact (fig3_step c11 {1, 4, 5, 6} 1 (by decide) rfl (by decide)).trans rfl
    · exact (fig3_step c02 {2, 3} 2 (by decide) rfl (by decide)).trans rfl
    · exact (fig3_step c02 {2, 3} 2 (by decide) rfl (by decide)).trans rfl
    · exact (fig3_step c11 {1, 4, 5, 6} 1 (by decide) rfl (by decide)).trans rfl
    · exact (fig3_step c11 {1, 4, 5, 6} 1 (by decide) rfl (by decide)).trans rfl
    · exact (fig3_step c11 {1, 4, 5, 6} 1 (by decide) rfl (by decide)).trans rfl
    · exact (fig3_step c03 {7} 7 (by decide) rfl (by decide)).trans rfl
    · exact (fig3_step c12 {8} 8 (by decide) rfl (by decide)).trans rfl
  have hu : fig3Path.1.umberCount = 1 := by decide
  have hd : fig3Path.1.downCount = 3 := by decide
  have hde : fig3Path.1.denimCount = 3 := by decide
  have hr0 := tableauToMotzkin_umberCount fig3Tableau
  have hr1 := tableauToMotzkin_denimCount fig3Tableau
  rw [hpath, hu] at hr0; rw [hpath, hde] at hr1
  exact ⟨hpath, by omega, by omega, hu, hd, hde⟩

/-- Nonemptiness witness for a non-degenerate skew-shape instance of `lemma8Equiv`. -/
theorem fig3_nonempty_lemma8 :
    Nonempty {T : SkewSetValuedStandardTableau (firstRowShape 2) (twoRowShape 3 1) 9 //
      T.rowEntryCount 0 + 2 = 1 + 3 + 1 ∧ T.rowEntryCount 1 = 3 + 3} :=
  ⟨⟨fig3Tableau, tableauToMotzkin_fig3Tableau.2.1, tableauToMotzkin_fig3Tableau.2.2.1⟩⟩

/-- Nonemptiness witness for a non-degenerate straight-shape parameter choice (`f = 0`). -/
theorem straight_nonempty_lemma8 :
    Nonempty {P : AdmissibleMotzkinPath 0 1 5 //
      P.1.umberCount = 1 ∧ P.1.downCount = 1 ∧ P.1.denimCount = 1} :=
  ⟨⟨⟨⟨![.up, .umber, .down, .up, .denim], by decide, by decide⟩, by decide⟩,
    by decide, by decide, by decide⟩⟩

end Papers.arxiv_2501_09208
