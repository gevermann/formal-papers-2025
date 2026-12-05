module

/- Source paper attribution (adapted work):
   Adapted from: Manisha Garg and Igor Mineyev,
   "On zero-divisors and units in group rings of torsion-free CAT(0) groups",
   arXiv:2501.07646 (v2, 2025-09-08), https://arxiv.org/abs/2501.07646v2.
   Copyright (c) 2025 Manisha Garg and Igor Mineyev, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0, Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original authors is implied.
-/

public import Papers.arxiv_2501_07646.DecreasingConditions
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Prod.Lex.Basic

/-!
# Left Alignment of 2-Cells and Isomorphism Preservation

Max-used index trackers (`usedLeftCount`, `usedRightCount`), canonical `2`-cell ordering
(`orderedPairOfTwoCell`), explicit swap-based left-aligning permutations (`alignPairPerm`,
`leftAlignPermA`, `leftAlignPermB`), the left-aligned copy `leftAlignCell`, permutation-choice
independence and canonical uniqueness, preservation of subpartition, taiko, color-count,
middle-link, and validity invariants under left alignment, the `2 * m.choose 2 * n.choose 2`
count of `2`-cells, and a concrete `Fin 3 × Fin 3` witness showing that sequential left alignment
does not yield a unique representative of an entire subpartition up to isomorphism, following
Section 3.2 of Manisha Garg and Igor Mineyev, *"On zero-divisors and units in group rings of
torsion-free CAT(0) groups"*, `arXiv:2501.07646v2` under standard Lean axioms.

## Main declarations

- **Adding a `2`-cell and used-index trackers**:
  `Papers.arxiv_2501_07646.ProductSubstructure.addTwoCell`,
  `Papers.arxiv_2501_07646.ProductSubstructure.usedLeftCount`,
  `Papers.arxiv_2501_07646.ProductSubstructure.usedRightCount`.
- **Canonical ordering and left alignment**:
  `Papers.arxiv_2501_07646.orderedPairOfTwoCell`,
  `Papers.arxiv_2501_07646.alignPairPerm`,
  `Papers.arxiv_2501_07646.ProductSubstructure.newLeftIndices`,
  `Papers.arxiv_2501_07646.ProductSubstructure.newRightIndices`,
  `Papers.arxiv_2501_07646.ProductSubstructure.targetLeftSlots`,
  `Papers.arxiv_2501_07646.ProductSubstructure.targetRightSlots`,
  `Papers.arxiv_2501_07646.ProductSubstructure.IsLeftAlignPerm`,
  `Papers.arxiv_2501_07646.ProductSubstructure.leftAlignPermA`,
  `Papers.arxiv_2501_07646.ProductSubstructure.leftAlignPermB`,
  `Papers.arxiv_2501_07646.ProductSubstructure.leftAlignCell`,
  `Papers.arxiv_2501_07646.ProductSubstructure.IsLeftAlignedCell`,
  `Papers.arxiv_2501_07646.ProductSubstructure.leftAlignCell_eq_of_isLeftAlignPerm`,
  `Papers.arxiv_2501_07646.ProductSubstructure.existsUnique_leftAlignCell_of_isLeftAlignPerm`,
  `Papers.arxiv_2501_07646.ProductSubstructure.leftAlignCell_eq_self_of_lt`,
  `Papers.arxiv_2501_07646.ProductSubstructure.leftAlignCell_of_ge_used`,
  `Papers.arxiv_2501_07646.ProductSubstructure.leftAlignCell_bot`.
- **Isomorphism and validity invariance**:
  `Papers.arxiv_2501_07646.ProductSubstructure.subpartitionIso_addTwoCell_leftAlignCell`,
  `Papers.arxiv_2501_07646.ProductSubstructure.taikoIso_addTwoCell_leftAlignCell`,
  `Papers.arxiv_2501_07646.ProductSubstructure.numColors_addTwoCell_leftAlignCell`,
  `Papers.arxiv_2501_07646.ProductSubstructure.nonempty_middleLink_iso_addTwoCell_leftAlignCell`,
  `Papers.arxiv_2501_07646.ProductSubstructure.isValid_addTwoCell_leftAlignCell_iff`.
- **Counting and non-uniqueness remark**:
  `Papers.arxiv_2501_07646.card_twoCells`,
  `Papers.arxiv_2501_07646.ProductSubstructure.IsSequentiallyLeftAligned`,
  `Papers.arxiv_2501_07646.exists_ne_isSequentiallyLeftAligned_subpartitionIso`.

## Source correspondence

- `main.tex` (`arXiv:2501.07646v2`, Section 3.2, lines 817--1188,
  and `flushleft_S1_process.tex`):
  - Max-used index trackers (lines 819--829): `usedLeftCount`, `usedRightCount`.
  - `\label{convention:empty_interval}` and `\label{def:left-alignment}` (lines 832--893):
    `orderedPairOfTwoCell`, `newLeftIndices`, `newRightIndices`, `targetLeftSlots`,
    `targetRightSlots`, `IsLeftAlignPerm`, `leftAlignPermA`, `leftAlignPermB`, `leftAlignCell`,
    `mem_leftAlignCell_bounds`, `leftAlignCell_eq_of_isLeftAlignPerm`.
  - `\label{ex:left-align-trivial}` and `\label{ex:left-align-first-iteration}` (lines 896--929):
    `leftAlignCell_eq_self_of_lt`, `leftAlignCell_of_ge_used`, `leftAlignCell_bot`.
  - `\label{lemma:isomorphic_left_aligned_cells}` (lines 973--985):
    `subpartitionIso_addTwoCell_leftAlignCell`.
  - `\label{cor:unique-left-aligned-cell}` (lines 988--995):
    `existsUnique_leftAlignCell_of_isLeftAlignPerm`,
    `eq_leftAlignCell_of_isLeftAlignedCell_of_order`.
  - `\label{lemma:left-align-isomorphic-partitions}` (lines 1002--1062):
    `taikoIso_addTwoCell_leftAlignCell`, `exists_orientation_taikoIso_addTwoCell_leftAlignCell`,
    `numColors_addTwoCell_leftAlignCell`.
  - `\label{cor:L1-left-align}` (lines 1126--1134):
    `middleLinkIso_addTwoCell_leftAlignCell`, `nonempty_middleLink_iso_addTwoCell_leftAlignCell`.
  - `\label{cor:isomorphismvalidsubpartition}` applied to left alignment (lines 1144--1151):
    `isValid_addTwoCell_leftAlignCell_iff`.
  - Remark on duplicates and `2`-cell count (lines 1155--1161):
    `card_twoCells`, `IsSequentiallyLeftAligned`,
    `exists_ne_isSequentiallyLeftAligned_subpartitionIso`.

## Source discrepancies

None.
-/

public section

namespace Papers.arxiv_2501_07646

open SimpleGraph

private lemma mem_finsetCongr_iff' {α β : Type*} (e : α ≃ β) {s : Finset α} {y : β} :
    y ∈ e.finsetCongr s ↔ e.symm y ∈ s := by
  rw [Equiv.finsetCongr_apply, Finset.mem_map]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
    fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

private lemma apply_mem_finsetCongr_iff' {α β : Type*} (e : α ≃ β) {s : Finset α} {x : α} :
    e x ∈ e.finsetCongr s ↔ x ∈ s := by
  rw [mem_finsetCongr_iff', e.symm_apply_apply]

private lemma finsetCongr_pair {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (x y : α) : e.finsetCongr ({x, y} : Finset α) = {e x, e y} := by
  ext z; simp only [mem_finsetCongr_iff', Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ h.imp (fun hx ↦ by rw [← hx, e.apply_symm_apply])
      (fun hy ↦ by rw [← hy, e.apply_symm_apply]),
    fun h ↦ h.imp (fun hx ↦ by simp [hx]) (fun hy ↦ by simp [hy])⟩

/-- Any bijection `eA × eB` preserves the `k`-cell predicate `IsKCell k`. -/
theorem isKCell_finsetCongr {A A' B B' : Type*} (eA : A ≃ A') (eB : B ≃ B') {k : ℕ}
    {C : Finset (A × B)} (hk : IsKCell k C) :
    IsKCell k ((eA.prodCongr eB).finsetCongr C) := by
  rw [isKCell_iff] at hk ⊢
  refine ⟨?_, by rw [Equiv.finsetCongr_apply, Finset.card_map, hk.2]⟩
  rw [isDisjointVertexCell_iff] at hk ⊢
  intro x hx y hy hne
  rw [mem_finsetCongr_iff'] at hx hy
  obtain ⟨h1, h2⟩ := hk.1 hx hy fun h ↦ hne ((eA.prodCongr eB).symm.injective h)
  exact ⟨fun h ↦ h1 (by simp [h]), fun h ↦ h2 (by simp [h])⟩

namespace ProductSubstructure

section AddTwoCell
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Insert a disjoint `2`-cell `C` into a product substructure `P`, forming `P ∪ {C}`. -/
def addTwoCell [DecidableEq A] [DecidableEq B] (P : ProductSubstructure A B)
    (C : Finset (A × B)) (hdisj : ∀ D ∈ P.cells, Disjoint C D) (h2 : IsKCell 2 C) :
    ProductSubstructure A B where
  cells := insert C P.cells
  pairwiseDisjoint := by
    intro X hX Y hY hne
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hX hY
    rcases hX with rfl | hX <;> rcases hY with rfl | hY
    · exact (hne rfl).elim
    · exact hdisj Y hY
    · exact (hdisj X hX).symm
    · exact P.pairwiseDisjoint hX hY hne
  nonempty_of_mem X hX := by
    rcases Finset.mem_insert.mp hX with rfl | hX
    · exact Finset.card_pos.mp (by rw [h2.2]; omega)
    · exact P.nonempty_of_mem hX
  disjointVertex X hX := by
    rcases Finset.mem_insert.mp hX with rfl | hX
    · exact h2.1
    · exact P.disjointVertex hX

lemma cells_addTwoCell_def [DecidableEq A] [DecidableEq B] (P : ProductSubstructure A B)
    (C : Finset (A × B)) (hdisj : ∀ D ∈ P.cells, Disjoint C D) (h2 : IsKCell 2 C) :
    (P.addTwoCell C hdisj h2).cells = insert C P.cells := by rfl

@[simp, grind =] theorem cells_addTwoCell [DecidableEq A] [DecidableEq B]
    (P : ProductSubstructure A B) (C : Finset (A × B)) (hdisj : ∀ D ∈ P.cells, Disjoint C D)
    (h2 : IsKCell 2 C) :
    (P.addTwoCell C hdisj h2).cells = insert C P.cells := by rfl

@[grind =] theorem mem_cells_addTwoCell_iff [DecidableEq A] [DecidableEq B]
    (P : ProductSubstructure A B) (C : Finset (A × B)) (hdisj : ∀ D ∈ P.cells, Disjoint C D)
    (h2 : IsKCell 2 C) {X : Finset (A × B)} :
    X ∈ (P.addTwoCell C hdisj h2).cells ↔ X = C ∨ X ∈ P.cells := by
  rw [cells_addTwoCell, Finset.mem_insert]

/-- `P` is a subpartition of `P.addTwoCell C hdisj h2`. -/
theorem le_addTwoCell [DecidableEq A] [DecidableEq B] (P : ProductSubstructure A B)
    (C : Finset (A × B)) (hdisj : ∀ D ∈ P.cells, Disjoint C D) (h2 : IsKCell 2 C) :
    P ≤ P.addTwoCell C hdisj h2 :=
  Finset.subset_insert C P.cells

/-- If `σ` and `τ` fix every coordinate occurring in `P.cells`, then `P.mapEquiv σ τ = P`. -/
theorem mapEquiv_eq_self_of_fixed (P : ProductSubstructure A B) (σ : Equiv.Perm A)
    (τ : Equiv.Perm B) (hfix : ∀ C ∈ P.cells, ∀ p ∈ C, σ p.1 = p.1 ∧ τ p.2 = p.2) :
    P.mapEquiv σ τ = P := by
  have hcell (C : Finset (A × B)) (hC : C ∈ P.cells) :
      (σ.prodCongr τ).finsetCongr C = C := by
    ext ⟨a, b⟩
    simp only [mem_finsetCongr_iff', Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := hfix C hC _ h
      rw [σ.apply_symm_apply] at h1; rw [τ.apply_symm_apply] at h2
      rw [h1, h2]; exact h
    · obtain ⟨h1, h2⟩ := hfix C hC (a, b) h
      have hs : σ.symm a = a := σ.injective (by rw [σ.apply_symm_apply, h1])
      have ht : τ.symm b = b := τ.injective (by rw [τ.apply_symm_apply, h2])
      rw [hs, ht]; exact h
  ext X
  rw [mem_cells_mapEquiv_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq := hcell _ h
    have hx : (σ.prodCongr τ).finsetCongr ((σ.symm.prodCongr τ.symm).finsetCongr X) = X := by
      ext ⟨_, _⟩; simp
    rw [hx] at heq; rwa [heq]
  · have heq := hcell X h
    have hx : (σ.symm.prodCongr τ.symm).finsetCongr X = X := by
      calc (σ.symm.prodCongr τ.symm).finsetCongr X
          = (σ.symm.prodCongr τ.symm).finsetCongr ((σ.prodCongr τ).finsetCongr X) := by rw [heq]
        _ = X := by ext ⟨_, _⟩; simp
    rwa [hx]

/-- A permutation pair fixing `P` maps any `P`-disjoint cell to a `P`-disjoint cell. -/
theorem disjoint_finsetCongr_of_mapEquiv_eq_self {P : ProductSubstructure A B} {σ : Equiv.Perm A}
    {τ : Equiv.Perm B} (hP : P.mapEquiv σ τ = P) {C : Finset (A × B)}
    (hdisj : ∀ D ∈ P.cells, Disjoint C D) :
    ∀ D ∈ P.cells, Disjoint ((σ.prodCongr τ).finsetCongr C) D := by
  intro D hD
  rw [← hP, mem_cells_mapEquiv_iff] at hD
  rw [Finset.disjoint_left]
  intro p hpC hpD
  rw [mem_finsetCongr_iff'] at hpC
  have hpD' : (σ.symm.prodCongr τ.symm) p ∈ (σ.symm.prodCongr τ.symm).finsetCongr D :=
    (apply_mem_finsetCongr_iff' (σ.symm.prodCongr τ.symm)).mpr hpD
  exact Finset.disjoint_left.mp (hdisj _ hD) hpC hpD'

/-- Transporting `P.addTwoCell C` along a permutation pair fixing `P` yields
`P.addTwoCell ((σ, τ) · C)`. -/
theorem mapEquiv_addTwoCell_of_fixed [DecidableEq A] [DecidableEq B] {P : ProductSubstructure A B}
    {σ : Equiv.Perm A} {τ : Equiv.Perm B} (hP : P.mapEquiv σ τ = P) {C : Finset (A × B)}
    (hdisj : ∀ D ∈ P.cells, Disjoint C D) (h2 : IsKCell 2 C) :
    (P.addTwoCell C hdisj h2).mapEquiv σ τ =
      P.addTwoCell ((σ.prodCongr τ).finsetCongr C)
        (disjoint_finsetCongr_of_mapEquiv_eq_self hP hdisj) (isKCell_finsetCongr σ τ h2) := by
  ext X
  simp only [mem_cells_mapEquiv_iff, mem_cells_addTwoCell_iff]
  have hiff : (σ.symm.prodCongr τ.symm).finsetCongr X = C ↔ X = (σ.prodCongr τ).finsetCongr C := by
    constructor <;> intro h
    · ext ⟨_, _⟩; rw [← h]; simp
    · ext ⟨_, _⟩; rw [h]; simp
  have hmem : (σ.symm.prodCongr τ.symm).finsetCongr X ∈ P.cells ↔ X ∈ P.cells := by
    rw [← mem_cells_mapEquiv_iff σ τ, hP]
  rw [hiff, hmem]

end AddTwoCell

section UsedCounts
variable {m n : ℕ}

/-- Highest `1`-based `A`-index `i_P` appearing in `P` (`0` when `P = ⊥`); equivalently, every
`(a, b)` in a cell of `P` satisfies `a.val < P.usedLeftCount`. -/
def usedLeftCount (P : ProductSubstructure (Fin m) (Fin n)) : ℕ :=
  P.cells.sup fun C ↦ C.sup fun p ↦ p.1.val + 1

/-- Highest `1`-based `B`-index `j_P` appearing in `P` (`0` when `P = ⊥`); equivalently, every
`(a, b)` in a cell of `P` satisfies `b.val < P.usedRightCount`. -/
def usedRightCount (P : ProductSubstructure (Fin m) (Fin n)) : ℕ :=
  P.cells.sup fun C ↦ C.sup fun p ↦ p.2.val + 1

lemma usedLeftCount_def (P : ProductSubstructure (Fin m) (Fin n)) :
    P.usedLeftCount = P.cells.sup fun C ↦ C.sup fun p ↦ p.1.val + 1 := by rfl

lemma usedRightCount_def (P : ProductSubstructure (Fin m) (Fin n)) :
    P.usedRightCount = P.cells.sup fun C ↦ C.sup fun p ↦ p.2.val + 1 := by rfl

@[simp, grind =] theorem usedLeftCount_bot :
    (⊥ : ProductSubstructure (Fin m) (Fin n)).usedLeftCount = 0 := by
  rw [usedLeftCount_def, cells_bot]; rfl

@[simp, grind =] theorem usedRightCount_bot :
    (⊥ : ProductSubstructure (Fin m) (Fin n)).usedRightCount = 0 := by
  rw [usedRightCount_def, cells_bot]; rfl

/-- Upper-bound characterization of `usedLeftCount`. -/
theorem usedLeftCount_le_iff {P : ProductSubstructure (Fin m) (Fin n)} {k : ℕ} :
    P.usedLeftCount ≤ k ↔ ∀ C ∈ P.cells, ∀ p ∈ C, p.1.val < k := by
  rw [usedLeftCount_def, Finset.sup_le_iff]
  refine forall₂_congr fun C _ ↦ ?_
  rw [Finset.sup_le_iff]
  exact forall₂_congr fun p _ ↦ Nat.succ_le_iff

/-- Upper-bound characterization of `usedRightCount`. -/
theorem usedRightCount_le_iff {P : ProductSubstructure (Fin m) (Fin n)} {k : ℕ} :
    P.usedRightCount ≤ k ↔ ∀ C ∈ P.cells, ∀ p ∈ C, p.2.val < k := by
  rw [usedRightCount_def, Finset.sup_le_iff]
  refine forall₂_congr fun C _ ↦ ?_
  rw [Finset.sup_le_iff]
  exact forall₂_congr fun p _ ↦ Nat.succ_le_iff

/-- Every `A`-coordinate occurring in a cell of `P` is strictly less than `P.usedLeftCount`. -/
theorem lt_usedLeftCount_of_mem_cells {P : ProductSubstructure (Fin m) (Fin n)}
    {C : Finset (Fin m × Fin n)} (hC : C ∈ P.cells) {p : Fin m × Fin n} (hp : p ∈ C) :
    p.1.val < P.usedLeftCount :=
  usedLeftCount_le_iff.mp le_rfl C hC p hp

/-- Every `B`-coordinate occurring in a cell of `P` is strictly less than `P.usedRightCount`. -/
theorem lt_usedRightCount_of_mem_cells {P : ProductSubstructure (Fin m) (Fin n)}
    {C : Finset (Fin m × Fin n)} (hC : C ∈ P.cells) {p : Fin m × Fin n} (hp : p ∈ C) :
    p.2.val < P.usedRightCount :=
  usedRightCount_le_iff.mp le_rfl C hC p hp

/-- `P.usedLeftCount ≤ m`. -/
theorem usedLeftCount_le (P : ProductSubstructure (Fin m) (Fin n)) : P.usedLeftCount ≤ m :=
  usedLeftCount_le_iff.mpr fun _ _ p _ ↦ p.1.isLt

/-- `P.usedRightCount ≤ n`. -/
theorem usedRightCount_le (P : ProductSubstructure (Fin m) (Fin n)) : P.usedRightCount ≤ n :=
  usedRightCount_le_iff.mpr fun _ _ p _ ↦ p.2.isLt

/-- Monotonicity of `usedLeftCount` under subpartition inclusion. -/
theorem usedLeftCount_mono {P₁ P₂ : ProductSubstructure (Fin m) (Fin n)} (hle : P₁ ≤ P₂) :
    P₁.usedLeftCount ≤ P₂.usedLeftCount :=
  usedLeftCount_le_iff.mpr fun _ hC _ hp ↦ lt_usedLeftCount_of_mem_cells (hle hC) hp

/-- Monotonicity of `usedRightCount` under subpartition inclusion. -/
theorem usedRightCount_mono {P₁ P₂ : ProductSubstructure (Fin m) (Fin n)} (hle : P₁ ≤ P₂) :
    P₁.usedRightCount ≤ P₂.usedRightCount :=
  usedRightCount_le_iff.mpr fun _ hC _ hp ↦ lt_usedRightCount_of_mem_cells (hle hC) hp

/-- If `P` has at least one cell, `P.usedLeftCount` is attained as `p.1.val + 1` in some cell. -/
theorem exists_mem_eq_usedLeftCount_of_nonempty {P : ProductSubstructure (Fin m) (Fin n)}
    (hne : P.cells.Nonempty) :
    ∃ C ∈ P.cells, ∃ p ∈ C, p.1.val + 1 = P.usedLeftCount := by
  obtain ⟨C, hC, hCeq⟩ := Finset.exists_mem_eq_sup P.cells hne
    (fun C ↦ C.sup fun p ↦ p.1.val + 1)
  obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup C (P.nonempty_of_mem hC) (fun p ↦ p.1.val + 1)
  exact ⟨C, hC, p, hp, hpeq.symm.trans hCeq.symm⟩

/-- If `P` has at least one cell, `P.usedRightCount` is attained as `p.2.val + 1` in some cell. -/
theorem exists_mem_eq_usedRightCount_of_nonempty {P : ProductSubstructure (Fin m) (Fin n)}
    (hne : P.cells.Nonempty) :
    ∃ C ∈ P.cells, ∃ p ∈ C, p.2.val + 1 = P.usedRightCount := by
  obtain ⟨C, hC, hCeq⟩ := Finset.exists_mem_eq_sup P.cells hne
    (fun C ↦ C.sup fun p ↦ p.2.val + 1)
  obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup C (P.nonempty_of_mem hC) (fun p ↦ p.2.val + 1)
  exact ⟨C, hC, p, hp, hpeq.symm.trans hCeq.symm⟩

/-- Any permutation pair `(σ, τ)` fixing all `A`-indices `< P.usedLeftCount` and all `B`-indices
`< P.usedRightCount` fixes `P`. -/
theorem mapEquiv_eq_self_of_fixes_lt_used (P : ProductSubstructure (Fin m) (Fin n))
    {σ : Equiv.Perm (Fin m)} {τ : Equiv.Perm (Fin n)}
    (hσ : ∀ a : Fin m, a.val < P.usedLeftCount → σ a = a)
    (hτ : ∀ b : Fin n, b.val < P.usedRightCount → τ b = b) :
    P.mapEquiv σ τ = P :=
  P.mapEquiv_eq_self_of_fixed σ τ fun _ hC _ hp ↦
    ⟨hσ _ (lt_usedLeftCount_of_mem_cells hC hp), hτ _ (lt_usedRightCount_of_mem_cells hC hp)⟩

end UsedCounts

end ProductSubstructure

section OrderedTwoCell
variable {m n : ℕ}

/-- Canonical ordered pair `((a₁, b₁), (a₂, b₂))` representing a `2`-cell `C ⊆ Fin m × Fin n`
with `a₁ < a₂` and `b₁ ≠ b₂`. -/
def orderedPairOfTwoCell (C : Finset (Fin m × Fin n)) (h2 : IsKCell 2 C) :
    (Fin m × Fin n) × (Fin m × Fin n) :=
  let L : Finset (Fin m ×ₗ Fin n) := C.image toLex
  have hL : L.Nonempty := (Finset.card_pos.mp (by rw [h2.2]; omega)).image toLex
  (ofLex (L.min' hL), ofLex (L.max' hL))

lemma orderedPairOfTwoCell_def (C : Finset (Fin m × Fin n)) (h2 : IsKCell 2 C) :
    orderedPairOfTwoCell C h2 =
      let L : Finset (Fin m ×ₗ Fin n) := C.image toLex
      have hL : L.Nonempty := (Finset.card_pos.mp (by rw [h2.2]; omega)).image toLex
      (ofLex (L.min' hL), ofLex (L.max' hL)) := by rfl

/-- The first element of `orderedPairOfTwoCell C h2` belongs to `C`. -/
theorem orderedPairOfTwoCell_fst_mem (C : Finset (Fin m × Fin n)) (h2 : IsKCell 2 C) :
    (orderedPairOfTwoCell C h2).1 ∈ C := by
  rw [orderedPairOfTwoCell_def]
  have hmem := Finset.min'_mem (C.image toLex)
    ((Finset.card_pos.mp (by rw [h2.2]; omega)).image toLex)
  rcases Finset.mem_image.mp hmem with ⟨p, hp, hpeq⟩
  simpa [← hpeq] using hp

/-- The second element of `orderedPairOfTwoCell C h2` belongs to `C`. -/
theorem orderedPairOfTwoCell_snd_mem (C : Finset (Fin m × Fin n)) (h2 : IsKCell 2 C) :
    (orderedPairOfTwoCell C h2).2 ∈ C := by
  rw [orderedPairOfTwoCell_def]
  have hmem := Finset.max'_mem (C.image toLex)
    ((Finset.card_pos.mp (by rw [h2.2]; omega)).image toLex)
  rcases Finset.mem_image.mp hmem with ⟨p, hp, hpeq⟩
  simpa [← hpeq] using hp

private lemma orderedPairOfTwoCell_ne (C : Finset (Fin m × Fin n)) (h2 : IsKCell 2 C) :
    (orderedPairOfTwoCell C h2).1 ≠ (orderedPairOfTwoCell C h2).2 := by
  intro heq
  rw [orderedPairOfTwoCell_def] at heq
  dsimp only at heq
  set L : Finset (Fin m ×ₗ Fin n) := C.image toLex
  have hL : L.Nonempty := (Finset.card_pos.mp (by rw [h2.2]; omega)).image toLex
  have hcard : L.card = 2 := by
    rw [Finset.card_image_of_injective C toLex.injective, h2.2]
  have hm : L.min' hL = L.max' hL := ofLex.injective heq
  have hsub : L ⊆ {L.min' hL} := fun x hx ↦
    Finset.mem_singleton.mpr (le_antisymm (hm ▸ Finset.le_max' L x hx) (Finset.min'_le L x hx))
  have := Finset.card_le_card hsub
  simp [hcard] at this

/-- The `A`-coordinates of `orderedPairOfTwoCell C h2` are strictly increasing (`a₁ < a₂`). -/
theorem orderedPairOfTwoCell_fst_lt (C : Finset (Fin m × Fin n)) (h2 : IsKCell 2 C) :
    (orderedPairOfTwoCell C h2).1.1 < (orderedPairOfTwoCell C h2).2.1 := by
  have hne := orderedPairOfTwoCell_ne C h2
  have hdv := h2.1 (orderedPairOfTwoCell_fst_mem C h2) (orderedPairOfTwoCell_snd_mem C h2) hne
  have hle : toLex (orderedPairOfTwoCell C h2).1 ≤ toLex (orderedPairOfTwoCell C h2).2 := by
    rw [orderedPairOfTwoCell_def]
    dsimp only
    set L : Finset (Fin m ×ₗ Fin n) := C.image toLex
    have hL : L.Nonempty := (Finset.card_pos.mp (by rw [h2.2]; omega)).image toLex
    simpa using Finset.min'_le L (L.max' hL) (Finset.max'_mem L hL)
  rcases lt_or_eq_of_le hle with hlt | heq
  · rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨h1, _⟩
    · exact h1
    · exact (hdv.1 h1).elim
  · exact (hne (toLex.injective heq)).elim

/-- The `B`-coordinates of `orderedPairOfTwoCell C h2` are distinct (`b₁ ≠ b₂`). -/
theorem orderedPairOfTwoCell_snd_ne (C : Finset (Fin m × Fin n)) (h2 : IsKCell 2 C) :
    (orderedPairOfTwoCell C h2).1.2 ≠ (orderedPairOfTwoCell C h2).2.2 :=
  (h2.1 (orderedPairOfTwoCell_fst_mem C h2) (orderedPairOfTwoCell_snd_mem C h2)
    (orderedPairOfTwoCell_ne C h2)).2

/-- Reconstructing `C` as a two-element finset from `orderedPairOfTwoCell C h2`. -/
@[simp] theorem orderedPairOfTwoCell_toFinset (C : Finset (Fin m × Fin n)) (h2 : IsKCell 2 C) :
    ({(orderedPairOfTwoCell C h2).1, (orderedPairOfTwoCell C h2).2} : Finset (Fin m × Fin n)) =
      C := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact orderedPairOfTwoCell_fst_mem C h2
    · rw [Finset.mem_singleton.mp hx]; exact orderedPairOfTwoCell_snd_mem C h2
  · rw [Finset.card_pair (orderedPairOfTwoCell_ne C h2), h2.2]

/-- Any representation `C = {p₁, p₂}` with `p₁.1 < p₂.1` equals `orderedPairOfTwoCell C h2`. -/
theorem orderedPairOfTwoCell_eq_of_pair {C : Finset (Fin m × Fin n)} (h2 : IsKCell 2 C)
    {p₁ p₂ : Fin m × Fin n} (hC : C = {p₁, p₂}) (hlt : p₁.1 < p₂.1) :
    orderedPairOfTwoCell C h2 = (p₁, p₂) := by
  subst hC
  have hm1 := orderedPairOfTwoCell_fst_mem {p₁, p₂} h2
  have hm2 := orderedPairOfTwoCell_snd_mem {p₁, p₂} h2
  have hord := orderedPairOfTwoCell_fst_lt {p₁, p₂} h2
  rw [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
  rcases hm1 with h1 | h1 <;> rcases hm2 with h2' | h2'
  · rw [h1, h2'] at hord; exact (lt_irrefl _ hord).elim
  · exact Prod.ext h1 h2'
  · rw [h1, h2'] at hord; exact (lt_asymm hlt hord).elim
  · rw [h1, h2'] at hord; exact (lt_irrefl _ hord).elim

/-- Evaluation of `orderedPairOfTwoCell` on an explicit ordered pair `{p₁, p₂}`. -/
@[simp] theorem orderedPairOfTwoCell_pair {p₁ p₂ : Fin m × Fin n} (hlt : p₁.1 < p₂.1)
    (h2 : IsKCell 2 ({p₁, p₂} : Finset (Fin m × Fin n))) :
    orderedPairOfTwoCell ({p₁, p₂} : Finset (Fin m × Fin n)) h2 = (p₁, p₂) :=
  orderedPairOfTwoCell_eq_of_pair h2 rfl hlt

/-- Existence of a `2`-cell in `Fin m × Fin n` forces `2 ≤ m`. -/
theorem two_le_left_of_isKCell_two {C : Finset (Fin m × Fin n)} (h2 : IsKCell 2 C) : 2 ≤ m := by
  have hlt := orderedPairOfTwoCell_fst_lt C h2
  have h2lt := (orderedPairOfTwoCell C h2).2.1.isLt
  have : (orderedPairOfTwoCell C h2).1.1.val < (orderedPairOfTwoCell C h2).2.1.val := hlt
  omega

/-- Existence of a `2`-cell in `Fin m × Fin n` forces `2 ≤ n`. -/
theorem two_le_right_of_isKCell_two {C : Finset (Fin m × Fin n)} (h2 : IsKCell 2 C) : 2 ≤ n := by
  have hne := orderedPairOfTwoCell_snd_ne C h2
  have h1 := (orderedPairOfTwoCell C h2).1.2.isLt
  have h2lt := (orderedPairOfTwoCell C h2).2.2.isLt
  have hval : (orderedPairOfTwoCell C h2).1.2.val ≠ (orderedPairOfTwoCell C h2).2.2.val :=
    fun h ↦ hne (Fin.ext h)
  omega

end OrderedTwoCell

section AlignPairPerm
variable {d : ℕ}

/-- Explicit permutation of `Fin d` constructed from at most two transpositions that fixes all
indices `< k` and maps the new indices among `(x₁, x₂)` (in order) to the contiguous block
starting at `k`. -/
def alignPairPerm (k : ℕ) (x₁ x₂ : Fin d) (hne : x₁ ≠ x₂) : Equiv.Perm (Fin d) :=
  if h1 : x₁.val < k then
    if h2 : x₂.val < k then Equiv.refl (Fin d)
    else Equiv.swap ⟨k, by omega⟩ x₂
  else
    if h2 : x₂.val < k then Equiv.swap ⟨k, by omega⟩ x₁
    else
      have hk0 : k < d := by omega
      have hval : x₁.val ≠ x₂.val := fun h ↦ hne (Fin.ext h)
      have hk1 : k + 1 < d := by omega
      let s₁ : Equiv.Perm (Fin d) := Equiv.swap ⟨k, hk0⟩ x₁
      s₁.trans (Equiv.swap ⟨k + 1, hk1⟩ (s₁ x₂))

/-- `alignPairPerm k x₁ x₂ hne` fixes every index strictly less than `k`. -/
theorem alignPairPerm_of_lt (k : ℕ) {x₁ x₂ : Fin d} (hne : x₁ ≠ x₂) {x : Fin d} (hx : x.val < k) :
    alignPairPerm k x₁ x₂ hne x = x := by
  dsimp only [alignPairPerm]
  split_ifs with h1 h2 h2
  · rfl
  · have hne1 : x ≠ ⟨k, by omega⟩ := fun h ↦ by simp [h] at hx
    have hne2 : x ≠ x₂ := fun h ↦ by subst h; omega
    exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  · have hne1 : x ≠ ⟨k, by omega⟩ := fun h ↦ by simp [h] at hx
    have hne2 : x ≠ x₁ := fun h ↦ by subst h; omega
    exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  · have hk0 : k < d := by omega
    have hval : x₁.val ≠ x₂.val := fun h ↦ hne (Fin.ext h)
    have hk1 : k + 1 < d := by omega
    have hx_ne_k : x ≠ ⟨k, hk0⟩ := fun h ↦ by simp [h] at hx
    have hx_ne_x1 : x ≠ x₁ := fun h ↦ by subst h; omega
    have hs1x : Equiv.swap ⟨k, hk0⟩ x₁ x = x := Equiv.swap_apply_of_ne_of_ne hx_ne_k hx_ne_x1
    have hx_ne_k1 : x ≠ ⟨k + 1, hk1⟩ := fun h ↦ by simp [h] at hx
    have hx_ne_s1x2 : x ≠ Equiv.swap ⟨k, hk0⟩ x₁ x₂ := by
      intro h
      have : x = x₂ := (Equiv.swap ⟨k, hk0⟩ x₁).injective (hs1x.trans h)
      subst this; omega
    simp only [Equiv.trans_apply, hs1x]
    exact Equiv.swap_apply_of_ne_of_ne hx_ne_k1 hx_ne_s1x2

/-- Image value of `x₁` under `alignPairPerm k x₁ x₂ hne`. -/
theorem alignPairPerm_fst_val (k : ℕ) {x₁ x₂ : Fin d} (hne : x₁ ≠ x₂) :
    (alignPairPerm k x₁ x₂ hne x₁).val = if x₁.val < k then x₁.val else k := by
  dsimp only [alignPairPerm]
  split_ifs with h1 h2 h2
  · rfl
  · have hne1 : x₁ ≠ ⟨k, by omega⟩ := fun h ↦ by simp [h] at h1
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne]
  · simp
  · have hk0 : k < d := by omega
    have hval : x₁.val ≠ x₂.val := fun h ↦ hne (Fin.ext h)
    have hk1 : k + 1 < d := by omega
    have hs1x1 : Equiv.swap ⟨k, hk0⟩ x₁ x₁ = ⟨k, hk0⟩ := Equiv.swap_apply_right _ _
    have hk_ne_k1 : (⟨k, hk0⟩ : Fin d) ≠ ⟨k + 1, hk1⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hk_ne_s1x2 : (⟨k, hk0⟩ : Fin d) ≠ Equiv.swap ⟨k, hk0⟩ x₁ x₂ := fun h ↦
      hne ((Equiv.swap ⟨k, hk0⟩ x₁).injective (hs1x1.trans h))
    simp only [Equiv.trans_apply, hs1x1, Equiv.swap_apply_of_ne_of_ne hk_ne_k1 hk_ne_s1x2]

/-- Image value of `x₂` under `alignPairPerm k x₁ x₂ hne`. -/
theorem alignPairPerm_snd_val (k : ℕ) {x₁ x₂ : Fin d} (hne : x₁ ≠ x₂) :
    (alignPairPerm k x₁ x₂ hne x₂).val =
      if x₂.val < k then x₂.val else if x₁.val < k then k else k + 1 := by
  dsimp only [alignPairPerm]
  split_ifs with h1 h2 h2
  · rfl
  · simp
  · have hne1 : x₂ ≠ ⟨k, by omega⟩ := fun h ↦ by simp [h] at h2
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne.symm]
  · simp

/-- `alignPairPerm` preserves strict order `x₁ < x₂`. -/
theorem alignPairPerm_lt_of_lt (k : ℕ) {x₁ x₂ : Fin d} (hlt : x₁ < x₂) :
    alignPairPerm k x₁ x₂ hlt.ne x₁ < alignPairPerm k x₁ x₂ hlt.ne x₂ := by
  change (alignPairPerm k x₁ x₂ hlt.ne x₁).val < (alignPairPerm k x₁ x₂ hlt.ne x₂).val
  rw [alignPairPerm_fst_val, alignPairPerm_snd_val]
  have hval : x₁.val < x₂.val := hlt
  split_ifs <;> omega

end AlignPairPerm

namespace ProductSubstructure

section LeftAlignment
variable {m n : ℕ}

/-- Set `N_A` of new `A`-indices in `C` exceeding `i_P` (`a.val ≥ P.usedLeftCount`). -/
def newLeftIndices (P : ProductSubstructure (Fin m) (Fin n)) (C : Finset (Fin m × Fin n)) :
    Finset (Fin m) :=
  (C.image Prod.fst).filter fun a ↦ P.usedLeftCount ≤ a.val

/-- Set `N_B` of new `B`-indices in `C` exceeding `j_P` (`b.val ≥ P.usedRightCount`). -/
def newRightIndices (P : ProductSubstructure (Fin m) (Fin n)) (C : Finset (Fin m × Fin n)) :
    Finset (Fin n) :=
  (C.image Prod.snd).filter fun b ↦ P.usedRightCount ≤ b.val

/-- Target `A`-slots `T_A = {i_P + 1, ..., i_P + r}` (0-based), obeying the empty-interval
convention when `r = 0`. -/
def targetLeftSlots (P : ProductSubstructure (Fin m) (Fin n)) (C : Finset (Fin m × Fin n)) :
    Finset (Fin m) :=
  Finset.univ.filter fun a ↦
    P.usedLeftCount ≤ a.val ∧ a.val < P.usedLeftCount + (P.newLeftIndices C).card

/-- Target `B`-slots `T_B = {j_P + 1, ..., j_P + s}` (0-based), obeying the empty-interval
convention when `s = 0`. -/
def targetRightSlots (P : ProductSubstructure (Fin m) (Fin n)) (C : Finset (Fin m × Fin n)) :
    Finset (Fin n) :=
  Finset.univ.filter fun b ↦
    P.usedRightCount ≤ b.val ∧ b.val < P.usedRightCount + (P.newRightIndices C).card

lemma newLeftIndices_def (P : ProductSubstructure (Fin m) (Fin n)) (C : Finset (Fin m × Fin n)) :
    P.newLeftIndices C = (C.image Prod.fst).filter fun a ↦ P.usedLeftCount ≤ a.val := by rfl

lemma newRightIndices_def (P : ProductSubstructure (Fin m) (Fin n)) (C : Finset (Fin m × Fin n)) :
    P.newRightIndices C = (C.image Prod.snd).filter fun b ↦ P.usedRightCount ≤ b.val := by rfl

lemma targetLeftSlots_def (P : ProductSubstructure (Fin m) (Fin n)) (C : Finset (Fin m × Fin n)) :
    P.targetLeftSlots C = Finset.univ.filter fun a ↦
      P.usedLeftCount ≤ a.val ∧ a.val < P.usedLeftCount + (P.newLeftIndices C).card := by rfl

lemma targetRightSlots_def (P : ProductSubstructure (Fin m) (Fin n)) (C : Finset (Fin m × Fin n)) :
    P.targetRightSlots C = Finset.univ.filter fun b ↦
      P.usedRightCount ≤ b.val ∧ b.val < P.usedRightCount + (P.newRightIndices C).card := by rfl

@[simp, grind =] theorem mem_newLeftIndices_iff {P : ProductSubstructure (Fin m) (Fin n)}
    {C : Finset (Fin m × Fin n)} {a : Fin m} :
    a ∈ P.newLeftIndices C ↔ (∃ b : Fin n, (a, b) ∈ C) ∧ P.usedLeftCount ≤ a.val := by
  rw [newLeftIndices_def, Finset.mem_filter, Finset.mem_image]
  exact and_congr_left fun _ ↦ ⟨fun ⟨p, hp, hpa⟩ ↦ ⟨p.2, by simpa [← hpa] using hp⟩,
    fun ⟨b, hb⟩ ↦ ⟨(a, b), hb, rfl⟩⟩

@[simp, grind =] theorem mem_newRightIndices_iff {P : ProductSubstructure (Fin m) (Fin n)}
    {C : Finset (Fin m × Fin n)} {b : Fin n} :
    b ∈ P.newRightIndices C ↔ (∃ a : Fin m, (a, b) ∈ C) ∧ P.usedRightCount ≤ b.val := by
  rw [newRightIndices_def, Finset.mem_filter, Finset.mem_image]
  exact and_congr_left fun _ ↦ ⟨fun ⟨p, hp, hpb⟩ ↦ ⟨p.1, by simpa [← hpb] using hp⟩,
    fun ⟨a, ha⟩ ↦ ⟨(a, b), ha, rfl⟩⟩

@[simp, grind =] theorem mem_targetLeftSlots_iff {P : ProductSubstructure (Fin m) (Fin n)}
    {C : Finset (Fin m × Fin n)} {a : Fin m} :
    a ∈ P.targetLeftSlots C ↔
      P.usedLeftCount ≤ a.val ∧ a.val < P.usedLeftCount + (P.newLeftIndices C).card := by
  rw [targetLeftSlots_def, Finset.mem_filter]; simp

@[simp, grind =] theorem mem_targetRightSlots_iff {P : ProductSubstructure (Fin m) (Fin n)}
    {C : Finset (Fin m × Fin n)} {b : Fin n} :
    b ∈ P.targetRightSlots C ↔
      P.usedRightCount ≤ b.val ∧ b.val < P.usedRightCount + (P.newRightIndices C).card := by
  rw [targetRightSlots_def, Finset.mem_filter]; simp

/-- For a `2`-cell `C`, the number `r` of new `A`-indices satisfies `r ≤ 2`. -/
theorem card_newLeftIndices_le_two (P : ProductSubstructure (Fin m) (Fin n))
    {C : Finset (Fin m × Fin n)} (h2 : IsKCell 2 C) : (P.newLeftIndices C).card ≤ 2 := by
  rw [newLeftIndices_def]
  exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (le_of_eq h2.2))

/-- For a `2`-cell `C`, the number `s` of new `B`-indices satisfies `s ≤ 2`. -/
theorem card_newRightIndices_le_two (P : ProductSubstructure (Fin m) (Fin n))
    {C : Finset (Fin m × Fin n)} (h2 : IsKCell 2 C) : (P.newRightIndices C).card ≤ 2 := by
  rw [newRightIndices_def]
  exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (le_of_eq h2.2))

private lemma add_card_ge_le {d k : ℕ} (hkd : k ≤ d) (s : Finset (Fin d))
    (hs : ∀ x ∈ s, k ≤ x.val) : k + s.card ≤ d := by
  have hsub : s ⊆ Finset.univ.filter fun x : Fin d ↦ k ≤ x.val := fun x hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, hs x hx⟩
  have hcard_lt : (Finset.univ.filter fun x : Fin d ↦ x.val < k).card = k := by
    trans (Finset.univ : Finset (Fin k)).card
    · refine Finset.card_bij (fun x hx ↦ ⟨x.val, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro i _
        exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hkd⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩
    · exact Finset.card_fin k
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
    (p := fun x : Fin d ↦ x.val < k)
  have hneg : (Finset.univ.filter fun x : Fin d ↦ ¬ x.val < k) =
      (Finset.univ.filter fun x : Fin d ↦ k ≤ x.val) := by
    ext x; simp [not_lt]
  rw [hcard_lt, hneg, Finset.card_fin] at hsum
  have := Finset.card_le_card hsub; omega

/-- `P.usedLeftCount + (P.newLeftIndices C).card ≤ m`. -/
theorem usedLeftCount_add_card_newLeftIndices_le (P : ProductSubstructure (Fin m) (Fin n))
    (C : Finset (Fin m × Fin n)) :
    P.usedLeftCount + (P.newLeftIndices C).card ≤ m :=
  add_card_ge_le P.usedLeftCount_le (P.newLeftIndices C) fun _ ha ↦
    (mem_newLeftIndices_iff.mp ha).2

/-- `P.usedRightCount + (P.newRightIndices C).card ≤ n`. -/
theorem usedRightCount_add_card_newRightIndices_le (P : ProductSubstructure (Fin m) (Fin n))
    (C : Finset (Fin m × Fin n)) :
    P.usedRightCount + (P.newRightIndices C).card ≤ n :=
  add_card_ge_le P.usedRightCount_le (P.newRightIndices C) fun _ hb ↦
    (mem_newRightIndices_iff.mp hb).2

/-- The number of target `A`-slots equals the number of new `A`-indices (`|T_A| = r`). -/
theorem card_targetLeftSlots_eq (P : ProductSubstructure (Fin m) (Fin n))
    (C : Finset (Fin m × Fin n)) :
    (P.targetLeftSlots C).card = (P.newLeftIndices C).card := by
  have hle := P.usedLeftCount_add_card_newLeftIndices_le C
  rw [← Finset.card_fin (P.newLeftIndices C).card]
  refine Finset.card_bij (fun a ha ↦ ⟨a.val - P.usedLeftCount, by
      have hm1 := (mem_targetLeftSlots_iff.mp ha).1
      have hm2 := (mem_targetLeftSlots_iff.mp ha).2
      omega⟩) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a₁ ha₁ a₂ ha₂ h
    have h1 := (mem_targetLeftSlots_iff.mp ha₁).1
    have h2 := (mem_targetLeftSlots_iff.mp ha₂).1
    have hv := congrArg Fin.val h
    dsimp at hv
    exact Fin.ext (by omega)
  · intro i _
    refine ⟨⟨P.usedLeftCount + i.val, by omega⟩,
      mem_targetLeftSlots_iff.mpr ⟨by simp, by simp [i.isLt]⟩, ?_⟩
    apply Fin.ext; simp

/-- The number of target `B`-slots equals the number of new `B`-indices (`|T_B| = s`). -/
theorem card_targetRightSlots_eq (P : ProductSubstructure (Fin m) (Fin n))
    (C : Finset (Fin m × Fin n)) :
    (P.targetRightSlots C).card = (P.newRightIndices C).card := by
  have hle := P.usedRightCount_add_card_newRightIndices_le C
  rw [← Finset.card_fin (P.newRightIndices C).card]
  refine Finset.card_bij (fun b hb ↦ ⟨b.val - P.usedRightCount, by
      have hm1 := (mem_targetRightSlots_iff.mp hb).1
      have hm2 := (mem_targetRightSlots_iff.mp hb).2
      omega⟩) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro b₁ hb₁ b₂ hb₂ h
    have h1 := (mem_targetRightSlots_iff.mp hb₁).1
    have h2 := (mem_targetRightSlots_iff.mp hb₂).1
    have hv := congrArg Fin.val h
    dsimp at hv
    exact Fin.ext (by omega)
  · intro i _
    refine ⟨⟨P.usedRightCount + i.val, by omega⟩,
      mem_targetRightSlots_iff.mpr ⟨by simp, by simp [i.isLt]⟩, ?_⟩
    apply Fin.ext; simp

/-- Predicate specifying when `(σ, τ) ∈ Perm (Fin m) × Perm (Fin n)` satisfies conditions
(d)(i)--(ii) of left alignment for a `2`-cell `C` relative to `P`. -/
def IsLeftAlignPerm (P : ProductSubstructure (Fin m) (Fin n)) (C : Finset (Fin m × Fin n))
    (h2 : IsKCell 2 C) (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) : Prop :=
  let p := orderedPairOfTwoCell C h2
  (∀ a : Fin m, a.val < P.usedLeftCount → σ a = a) ∧
  (P.usedLeftCount ≤ p.1.1.val → (σ p.1.1).val = P.usedLeftCount) ∧
  (P.usedLeftCount ≤ p.2.1.val →
    (σ p.2.1).val = if p.1.1.val < P.usedLeftCount then P.usedLeftCount else P.usedLeftCount + 1) ∧
  (∀ b : Fin n, b.val < P.usedRightCount → τ b = b) ∧
  (P.usedRightCount ≤ p.1.2.val → (τ p.1.2).val = P.usedRightCount) ∧
  (P.usedRightCount ≤ p.2.2.val →
    (τ p.2.2).val =
      if p.1.2.val < P.usedRightCount then P.usedRightCount else P.usedRightCount + 1)

lemma isLeftAlignPerm_def (P : ProductSubstructure (Fin m) (Fin n)) (C : Finset (Fin m × Fin n))
    (h2 : IsKCell 2 C) (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    P.IsLeftAlignPerm C h2 σ τ =
      let p := orderedPairOfTwoCell C h2
      ((∀ a : Fin m, a.val < P.usedLeftCount → σ a = a) ∧
      (P.usedLeftCount ≤ p.1.1.val → (σ p.1.1).val = P.usedLeftCount) ∧
      (P.usedLeftCount ≤ p.2.1.val →
        (σ p.2.1).val =
          if p.1.1.val < P.usedLeftCount then P.usedLeftCount else P.usedLeftCount + 1) ∧
      (∀ b : Fin n, b.val < P.usedRightCount → τ b = b) ∧
      (P.usedRightCount ≤ p.1.2.val → (τ p.1.2).val = P.usedRightCount) ∧
      (P.usedRightCount ≤ p.2.2.val →
        (τ p.2.2).val =
          if p.1.2.val < P.usedRightCount then P.usedRightCount else P.usedRightCount + 1)) := by
  rfl

/-- Canonical `A`-permutation left-aligning a `2`-cell `C` relative to `P`. -/
def leftAlignPermA (P : ProductSubstructure (Fin m) (Fin n)) (C : Finset (Fin m × Fin n))
    (h2 : IsKCell 2 C) : Equiv.Perm (Fin m) :=
  alignPairPerm P.usedLeftCount (orderedPairOfTwoCell C h2).1.1 (orderedPairOfTwoCell C h2).2.1
    (orderedPairOfTwoCell_fst_lt C h2).ne

/-- Canonical `B`-permutation left-aligning a `2`-cell `C` relative to `P`. -/
def leftAlignPermB (P : ProductSubstructure (Fin m) (Fin n)) (C : Finset (Fin m × Fin n))
    (h2 : IsKCell 2 C) : Equiv.Perm (Fin n) :=
  alignPairPerm P.usedRightCount (orderedPairOfTwoCell C h2).1.2 (orderedPairOfTwoCell C h2).2.2
    (orderedPairOfTwoCell_snd_ne C h2)

lemma leftAlignPermA_def (P : ProductSubstructure (Fin m) (Fin n)) (C : Finset (Fin m × Fin n))
    (h2 : IsKCell 2 C) :
    P.leftAlignPermA C h2 =
      alignPairPerm P.usedLeftCount (orderedPairOfTwoCell C h2).1.1
        (orderedPairOfTwoCell C h2).2.1 (orderedPairOfTwoCell_fst_lt C h2).ne := by rfl

lemma leftAlignPermB_def (P : ProductSubstructure (Fin m) (Fin n)) (C : Finset (Fin m × Fin n))
    (h2 : IsKCell 2 C) :
    P.leftAlignPermB C h2 =
      alignPairPerm P.usedRightCount (orderedPairOfTwoCell C h2).1.2
        (orderedPairOfTwoCell C h2).2.2 (orderedPairOfTwoCell_snd_ne C h2) := by rfl

/-- The canonical permutation pair `(leftAlignPermA, leftAlignPermB)` satisfies
`IsLeftAlignPerm`. -/
theorem isLeftAlignPerm_leftAlignPerm (P : ProductSubstructure (Fin m) (Fin n))
    (C : Finset (Fin m × Fin n)) (h2 : IsKCell 2 C) :
    P.IsLeftAlignPerm C h2 (P.leftAlignPermA C h2) (P.leftAlignPermB C h2) := by
  rw [isLeftAlignPerm_def, leftAlignPermA_def, leftAlignPermB_def]
  refine ⟨fun _ ha ↦ alignPairPerm_of_lt _ _ ha,
    fun h ↦ by simp only [alignPairPerm_fst_val, not_lt.mpr h, ↓reduceIte],
    fun h ↦ by simp only [alignPairPerm_snd_val, not_lt.mpr h, ↓reduceIte],
    fun _ hb ↦ alignPairPerm_of_lt _ _ hb,
    fun h ↦ by simp only [alignPairPerm_fst_val, not_lt.mpr h, ↓reduceIte],
    fun h ↦ by simp only [alignPairPerm_snd_val, not_lt.mpr h, ↓reduceIte]⟩

/-- Any left-aligning permutation pair `(σ, τ)` fixes `P`. -/
theorem mapEquiv_eq_self_of_isLeftAlignPerm {P : ProductSubstructure (Fin m) (Fin n)}
    {C : Finset (Fin m × Fin n)} {h2 : IsKCell 2 C} {σ : Equiv.Perm (Fin m)}
    {τ : Equiv.Perm (Fin n)} (h : P.IsLeftAlignPerm C h2 σ τ) :
    P.mapEquiv σ τ = P :=
  P.mapEquiv_eq_self_of_fixes_lt_used h.1 h.2.2.2.1

/-- The canonical left-aligning permutation pair fixes `P`. -/
@[simp] theorem mapEquiv_leftAlignPerm_eq_self (P : ProductSubstructure (Fin m) (Fin n))
    (C : Finset (Fin m × Fin n)) (h2 : IsKCell 2 C) :
    P.mapEquiv (P.leftAlignPermA C h2) (P.leftAlignPermB C h2) = P :=
  mapEquiv_eq_self_of_isLeftAlignPerm (P.isLeftAlignPerm_leftAlignPerm C h2)

/-- Any left-aligning permutation `σ` maps `newLeftIndices P C` into `targetLeftSlots P C`. -/
theorem image_newLeftIndices_eq_targetLeftSlots {P : ProductSubstructure (Fin m) (Fin n)}
    {C : Finset (Fin m × Fin n)} {h2 : IsKCell 2 C} {σ : Equiv.Perm (Fin m)}
    {τ : Equiv.Perm (Fin n)} (h : P.IsLeftAlignPerm C h2 σ τ) :
    (P.newLeftIndices C).image σ = P.targetLeftSlots C := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rw [mem_newLeftIndices_iff] at ha
    rcases ha with ⟨⟨b, hab⟩, hge⟩
    rw [← orderedPairOfTwoCell_toFinset C h2, Finset.mem_insert, Finset.mem_singleton] at hab
    set p := orderedPairOfTwoCell C h2
    have hlt := orderedPairOfTwoCell_fst_lt C h2
    have hm1 : p.1.1 ∈ P.newLeftIndices C ↔ P.usedLeftCount ≤ p.1.1.val := by
      rw [mem_newLeftIndices_iff]
      exact ⟨And.right, fun h' ↦ ⟨⟨p.1.2, orderedPairOfTwoCell_fst_mem C h2⟩, h'⟩⟩
    have hm2 : p.2.1 ∈ P.newLeftIndices C ↔ P.usedLeftCount ≤ p.2.1.val := by
      rw [mem_newLeftIndices_iff]
      exact ⟨And.right, fun h' ↦ ⟨⟨p.2.2, orderedPairOfTwoCell_snd_mem C h2⟩, h'⟩⟩
    rw [mem_targetLeftSlots_iff]
    rcases hab with hp1 | hp2
    · have ha1 : a = p.1.1 := congrArg Prod.fst hp1
      subst ha1
      have hcard : 1 ≤ (P.newLeftIndices C).card :=
        Finset.one_le_card.mpr ⟨p.1.1, hm1.mpr hge⟩
      have hval : (σ p.1.1).val = P.usedLeftCount := h.2.1 hge
      omega
    · have ha2 : a = p.2.1 := congrArg Prod.fst hp2
      subst ha2
      have hval : (σ p.2.1).val =
          if p.1.1.val < P.usedLeftCount then P.usedLeftCount else P.usedLeftCount + 1 :=
        h.2.2.1 hge
      by_cases h1lt : p.1.1.val < P.usedLeftCount
      · have hcard : 1 ≤ (P.newLeftIndices C).card :=
          Finset.one_le_card.mpr ⟨p.2.1, hm2.mpr hge⟩
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1lt hc] at hval
        omega
      · have h1ge : P.usedLeftCount ≤ p.1.1.val := not_lt.mp h1lt
        have hsub : ({p.1.1, p.2.1} : Finset (Fin m)) ⊆ P.newLeftIndices C := fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hm1.mpr h1ge
          · rw [Finset.mem_singleton.mp hz]; exact hm2.mpr hge
        have hcard : 2 ≤ (P.newLeftIndices C).card := by
          rw [← Finset.card_pair hlt.ne]; exact Finset.card_le_card hsub
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1lt] at hval
        omega
  · rw [Finset.card_image_of_injective _ σ.injective, P.card_targetLeftSlots_eq C]

/-- Any left-aligning permutation `τ` maps `newRightIndices P C` into `targetRightSlots P C`. -/
theorem image_newRightIndices_eq_targetRightSlots {P : ProductSubstructure (Fin m) (Fin n)}
    {C : Finset (Fin m × Fin n)} {h2 : IsKCell 2 C} {σ : Equiv.Perm (Fin m)}
    {τ : Equiv.Perm (Fin n)} (h : P.IsLeftAlignPerm C h2 σ τ) :
    (P.newRightIndices C).image τ = P.targetRightSlots C := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    rw [mem_newRightIndices_iff] at hb
    rcases hb with ⟨⟨a, hab⟩, hge⟩
    rw [← orderedPairOfTwoCell_toFinset C h2, Finset.mem_insert, Finset.mem_singleton] at hab
    set p := orderedPairOfTwoCell C h2
    have hne := orderedPairOfTwoCell_snd_ne C h2
    have hm1 : p.1.2 ∈ P.newRightIndices C ↔ P.usedRightCount ≤ p.1.2.val := by
      rw [mem_newRightIndices_iff]
      exact ⟨And.right, fun h' ↦ ⟨⟨p.1.1, orderedPairOfTwoCell_fst_mem C h2⟩, h'⟩⟩
    have hm2 : p.2.2 ∈ P.newRightIndices C ↔ P.usedRightCount ≤ p.2.2.val := by
      rw [mem_newRightIndices_iff]
      exact ⟨And.right, fun h' ↦ ⟨⟨p.2.1, orderedPairOfTwoCell_snd_mem C h2⟩, h'⟩⟩
    rw [mem_targetRightSlots_iff]
    rcases hab with hp1 | hp2
    · have hb1 : b = p.1.2 := congrArg Prod.snd hp1
      subst hb1
      have hcard : 1 ≤ (P.newRightIndices C).card :=
        Finset.one_le_card.mpr ⟨p.1.2, hm1.mpr hge⟩
      have hval : (τ p.1.2).val = P.usedRightCount := h.2.2.2.2.1 hge
      omega
    · have hb2 : b = p.2.2 := congrArg Prod.snd hp2
      subst hb2
      have hval : (τ p.2.2).val =
          if p.1.2.val < P.usedRightCount then P.usedRightCount else P.usedRightCount + 1 :=
        h.2.2.2.2.2 hge
      by_cases h1lt : p.1.2.val < P.usedRightCount
      · have hcard : 1 ≤ (P.newRightIndices C).card :=
          Finset.one_le_card.mpr ⟨p.2.2, hm2.mpr hge⟩
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1lt hc] at hval
        omega
      · have h1ge : P.usedRightCount ≤ p.1.2.val := not_lt.mp h1lt
        have hsub : ({p.1.2, p.2.2} : Finset (Fin n)) ⊆ P.newRightIndices C := fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hm1.mpr h1ge
          · rw [Finset.mem_singleton.mp hz]; exact hm2.mpr hge
        have hcard : 2 ≤ (P.newRightIndices C).card := by
          rw [← Finset.card_pair hne]; exact Finset.card_le_card hsub
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1lt] at hval
        omega
  · rw [Finset.card_image_of_injective _ τ.injective, P.card_targetRightSlots_eq C]

/-- The left-aligned copy `A_P(C)` of a `2`-cell `C` relative to `P`. -/
def leftAlignCell (P : ProductSubstructure (Fin m) (Fin n)) (C : Finset (Fin m × Fin n))
    (h2 : IsKCell 2 C) : Finset (Fin m × Fin n) :=
  ((P.leftAlignPermA C h2).prodCongr (P.leftAlignPermB C h2)).finsetCongr C

lemma leftAlignCell_def (P : ProductSubstructure (Fin m) (Fin n)) (C : Finset (Fin m × Fin n))
    (h2 : IsKCell 2 C) :
    P.leftAlignCell C h2 =
      ((P.leftAlignPermA C h2).prodCongr (P.leftAlignPermB C h2)).finsetCongr C := by rfl

/-- Independence of `leftAlignCell P C h2` from the choice of left-aligning permutations
`(σ, τ)`. -/
theorem leftAlignCell_eq_of_isLeftAlignPerm {P : ProductSubstructure (Fin m) (Fin n)}
    {C : Finset (Fin m × Fin n)} {h2 : IsKCell 2 C} {σ : Equiv.Perm (Fin m)}
    {τ : Equiv.Perm (Fin n)} (h : P.IsLeftAlignPerm C h2 σ τ) :
    (σ.prodCongr τ).finsetCongr C = P.leftAlignCell C h2 := by
  have hcan := P.isLeftAlignPerm_leftAlignPerm C h2
  set p := orderedPairOfTwoCell C h2
  have ha1 : σ p.1.1 = P.leftAlignPermA C h2 p.1.1 := by
    by_cases hlt : p.1.1.val < P.usedLeftCount
    · rw [h.1 _ hlt, hcan.1 _ hlt]
    · exact Fin.ext ((h.2.1 (not_lt.mp hlt)).trans (hcan.2.1 (not_lt.mp hlt)).symm)
  have ha2 : σ p.2.1 = P.leftAlignPermA C h2 p.2.1 := by
    by_cases hlt : p.2.1.val < P.usedLeftCount
    · rw [h.1 _ hlt, hcan.1 _ hlt]
    · exact Fin.ext ((h.2.2.1 (not_lt.mp hlt)).trans (hcan.2.2.1 (not_lt.mp hlt)).symm)
  have hb1 : τ p.1.2 = P.leftAlignPermB C h2 p.1.2 := by
    by_cases hlt : p.1.2.val < P.usedRightCount
    · rw [h.2.2.2.1 _ hlt, hcan.2.2.2.1 _ hlt]
    · exact Fin.ext ((h.2.2.2.2.1 (not_lt.mp hlt)).trans (hcan.2.2.2.2.1 (not_lt.mp hlt)).symm)
  have hb2 : τ p.2.2 = P.leftAlignPermB C h2 p.2.2 := by
    by_cases hlt : p.2.2.val < P.usedRightCount
    · rw [h.2.2.2.1 _ hlt, hcan.2.2.2.1 _ hlt]
    · exact Fin.ext ((h.2.2.2.2.2 (not_lt.mp hlt)).trans (hcan.2.2.2.2.2 (not_lt.mp hlt)).symm)
  rw [leftAlignCell_def]
  conv_lhs => arg 2; rw [← orderedPairOfTwoCell_toFinset C h2]
  conv_rhs => arg 2; rw [← orderedPairOfTwoCell_toFinset C h2]
  rw [finsetCongr_pair, finsetCongr_pair]
  simp only [Equiv.prodCongr_apply]
  dsimp only [Prod.map]
  rw [ha1, ha2, hb1, hb2]

/-- The left-aligned copy of a `2`-cell is again a `2`-cell. -/
theorem isKCell_leftAlignCell (P : ProductSubstructure (Fin m) (Fin n))
    {C : Finset (Fin m × Fin n)} (h2 : IsKCell 2 C) :
    IsKCell 2 (P.leftAlignCell C h2) := by
  rw [leftAlignCell_def]; exact isKCell_finsetCongr _ _ h2

/-- Left alignment preserves disjointness from all cells of `P`. -/
theorem disjoint_leftAlignCell {P : ProductSubstructure (Fin m) (Fin n)}
    {C : Finset (Fin m × Fin n)} (hdisj : ∀ D ∈ P.cells, Disjoint C D) (h2 : IsKCell 2 C) :
    ∀ D ∈ P.cells, Disjoint (P.leftAlignCell C h2) D := by
  rw [leftAlignCell_def]
  exact disjoint_finsetCongr_of_mapEquiv_eq_self (P.mapEquiv_leftAlignPerm_eq_self C h2) hdisj

/-- Ordered pair of `P.leftAlignCell C h2` is the coordinatewise image of
`orderedPairOfTwoCell C h2` under `(leftAlignPermA, leftAlignPermB)`. -/
theorem orderedPairOfTwoCell_leftAlignCell (P : ProductSubstructure (Fin m) (Fin n))
    (C : Finset (Fin m × Fin n)) (h2 : IsKCell 2 C) :
    orderedPairOfTwoCell (P.leftAlignCell C h2) (P.isKCell_leftAlignCell h2) =
      ((P.leftAlignPermA C h2 (orderedPairOfTwoCell C h2).1.1,
        P.leftAlignPermB C h2 (orderedPairOfTwoCell C h2).1.2),
       (P.leftAlignPermA C h2 (orderedPairOfTwoCell C h2).2.1,
        P.leftAlignPermB C h2 (orderedPairOfTwoCell C h2).2.2)) := by
  refine orderedPairOfTwoCell_eq_of_pair (P.isKCell_leftAlignCell h2) ?_ ?_
  · rw [leftAlignCell_def]
    conv_lhs => arg 2; rw [← orderedPairOfTwoCell_toFinset C h2]
    rw [finsetCongr_pair]; rfl
  · rw [leftAlignPermA_def]
    exact alignPairPerm_lt_of_lt P.usedLeftCount (orderedPairOfTwoCell_fst_lt C h2)

/-- Coordinate bounds for elements of `leftAlignCell P C h2`:
`p.1.val < P.usedLeftCount + r` and `p.2.val < P.usedRightCount + s`. -/
theorem mem_leftAlignCell_bounds (P : ProductSubstructure (Fin m) (Fin n))
    (C : Finset (Fin m × Fin n)) (h2 : IsKCell 2 C) {p : Fin m × Fin n}
    (hp : p ∈ P.leftAlignCell C h2) :
    p.1.val < P.usedLeftCount + (P.newLeftIndices C).card ∧
      p.2.val < P.usedRightCount + (P.newRightIndices C).card := by
  rw [leftAlignCell_def, mem_finsetCongr_iff'] at hp
  set σ := P.leftAlignPermA C h2; set τ := P.leftAlignPermB C h2
  have hcan := P.isLeftAlignPerm_leftAlignPerm C h2
  refine ⟨?_, ?_⟩
  · by_cases hlt : (σ.symm p.1).val < P.usedLeftCount
    · have heq : σ (σ.symm p.1) = σ.symm p.1 := hcan.1 _ hlt
      rw [σ.apply_symm_apply] at heq; rw [heq]; omega
    · have hmem : σ.symm p.1 ∈ P.newLeftIndices C :=
        mem_newLeftIndices_iff.mpr ⟨⟨τ.symm p.2, hp⟩, not_lt.mp hlt⟩
      have him : p.1 ∈ P.targetLeftSlots C := by
        rw [← image_newLeftIndices_eq_targetLeftSlots hcan]
        exact Finset.mem_image.mpr ⟨σ.symm p.1, hmem, σ.apply_symm_apply p.1⟩
      exact (mem_targetLeftSlots_iff.mp him).2
  · by_cases hlt : (τ.symm p.2).val < P.usedRightCount
    · have heq : τ (τ.symm p.2) = τ.symm p.2 := hcan.2.2.2.1 _ hlt
      rw [τ.apply_symm_apply] at heq; rw [heq]; omega
    · have hmem : τ.symm p.2 ∈ P.newRightIndices C :=
        mem_newRightIndices_iff.mpr ⟨⟨σ.symm p.1, hp⟩, not_lt.mp hlt⟩
      have him : p.2 ∈ P.targetRightSlots C := by
        rw [← image_newRightIndices_eq_targetRightSlots hcan]
        exact Finset.mem_image.mpr ⟨τ.symm p.2, hmem, τ.apply_symm_apply p.2⟩
      exact (mem_targetRightSlots_iff.mp him).2

/-- Coarse coordinate bounds `p.1.val < P.usedLeftCount + 2` and `p.2.val < P.usedRightCount + 2`
for elements of `leftAlignCell P C h2`. -/
theorem mem_leftAlignCell_lt_add_two (P : ProductSubstructure (Fin m) (Fin n))
    (C : Finset (Fin m × Fin n)) (h2 : IsKCell 2 C) {p : Fin m × Fin n}
    (hp : p ∈ P.leftAlignCell C h2) :
    p.1.val < P.usedLeftCount + 2 ∧ p.2.val < P.usedRightCount + 2 := by
  obtain ⟨h1, h2'⟩ := P.mem_leftAlignCell_bounds C h2 hp
  have hr := P.card_newLeftIndices_le_two h2
  have hs := P.card_newRightIndices_le_two h2
  omega

/-- Left alignment is idempotent:
`leftAlignCell P (leftAlignCell P C h2) _ = leftAlignCell P C h2`. -/
@[simp] theorem leftAlignCell_leftAlignCell (P : ProductSubstructure (Fin m) (Fin n))
    (C : Finset (Fin m × Fin n)) (h2 : IsKCell 2 C) :
    P.leftAlignCell (P.leftAlignCell C h2) (P.isKCell_leftAlignCell h2) = P.leftAlignCell C h2 := by
  have hrefl : P.IsLeftAlignPerm (P.leftAlignCell C h2) (P.isKCell_leftAlignCell h2)
      (Equiv.refl (Fin m)) (Equiv.refl (Fin n)) := by
    rw [isLeftAlignPerm_def, orderedPairOfTwoCell_leftAlignCell]
    have hcan := P.isLeftAlignPerm_leftAlignPerm C h2
    have h1a : (P.leftAlignPermA C h2 (orderedPairOfTwoCell C h2).1.1).val < P.usedLeftCount ↔
        (orderedPairOfTwoCell C h2).1.1.val < P.usedLeftCount := by
      rw [leftAlignPermA_def, alignPairPerm_fst_val]; split_ifs <;> omega
    have h1b : (P.leftAlignPermB C h2 (orderedPairOfTwoCell C h2).1.2).val < P.usedRightCount ↔
        (orderedPairOfTwoCell C h2).1.2.val < P.usedRightCount := by
      rw [leftAlignPermB_def, alignPairPerm_fst_val]; split_ifs <;> omega
    refine ⟨fun _ _ ↦ rfl, fun hge ↦ ?_, fun hge ↦ ?_, fun _ _ ↦ rfl, fun hge ↦ ?_, fun hge ↦ ?_⟩
    · exact hcan.2.1 (not_lt.mp fun hlt ↦ (not_lt.mpr hge) (h1a.mpr hlt))
    · have hp2 : P.usedLeftCount ≤ (orderedPairOfTwoCell C h2).2.1.val := not_lt.mp fun hlt ↦ by
        have heq := hcan.1 _ hlt
        dsimp only at hge
        rw [heq] at hge
        omega
      simpa [h1a] using hcan.2.2.1 hp2
    · exact hcan.2.2.2.2.1 (not_lt.mp fun hlt ↦ (not_lt.mpr hge) (h1b.mpr hlt))
    · have hp2 : P.usedRightCount ≤ (orderedPairOfTwoCell C h2).2.2.val := not_lt.mp fun hlt ↦ by
        have heq := hcan.2.2.2.1 _ hlt
        dsimp only at hge
        rw [heq] at hge
        omega
      simpa [h1b] using hcan.2.2.2.2.2 hp2
  have heq := leftAlignCell_eq_of_isLeftAlignPerm hrefl
  have hid : ((Equiv.refl (Fin m)).prodCongr (Equiv.refl (Fin n))).finsetCongr
      (P.leftAlignCell C h2) = P.leftAlignCell C h2 := by
    ext ⟨_, _⟩; simp
  exact heq.symm.trans hid

/-- A `2`-cell `C` is left-aligned relative to `P` if `P.leftAlignCell C h2 = C`. -/
def IsLeftAlignedCell (P : ProductSubstructure (Fin m) (Fin n)) (C : Finset (Fin m × Fin n)) :
    Prop :=
  ∃ h2 : IsKCell 2 C, P.leftAlignCell C h2 = C

lemma isLeftAlignedCell_def (P : ProductSubstructure (Fin m) (Fin n))
    (C : Finset (Fin m × Fin n)) :
    P.IsLeftAlignedCell C = ∃ h2 : IsKCell 2 C, P.leftAlignCell C h2 = C := by rfl

@[simp, grind =] theorem isLeftAlignedCell_iff {P : ProductSubstructure (Fin m) (Fin n)}
    {C : Finset (Fin m × Fin n)} :
    P.IsLeftAlignedCell C ↔ ∃ h2 : IsKCell 2 C, P.leftAlignCell C h2 = C := by rfl

/-- `P.leftAlignCell C h2` is always left-aligned relative to `P`. -/
theorem isLeftAlignedCell_leftAlignCell (P : ProductSubstructure (Fin m) (Fin n))
    (C : Finset (Fin m × Fin n)) (h2 : IsKCell 2 C) :
    P.IsLeftAlignedCell (P.leftAlignCell C h2) :=
  ⟨P.isKCell_leftAlignCell h2, P.leftAlignCell_leftAlignCell C h2⟩

/-- A `2`-cell `C` is left-aligned relative to `P` iff `(Equiv.refl, Equiv.refl)` is a
left-aligning permutation pair for `C`. -/
theorem isLeftAlignedCell_iff_refl {P : ProductSubstructure (Fin m) (Fin n)}
    {C : Finset (Fin m × Fin n)} (h2 : IsKCell 2 C) :
    P.IsLeftAlignedCell C ↔ P.IsLeftAlignPerm C h2 (Equiv.refl (Fin m)) (Equiv.refl (Fin n)) := by
  refine ⟨fun ⟨_, heq⟩ ↦ ?_, fun hrefl ↦ ⟨h2, ?_⟩⟩
  · have h := leftAlignCell_leftAlignCell P C h2
    have hcan := P.isLeftAlignPerm_leftAlignPerm C h2
    have hord := orderedPairOfTwoCell_leftAlignCell P C h2
    rw [isLeftAlignPerm_def]; set p := orderedPairOfTwoCell C h2
    have hp_eq : p = ((P.leftAlignPermA C h2 p.1.1, P.leftAlignPermB C h2 p.1.2),
        (P.leftAlignPermA C h2 p.2.1, P.leftAlignPermB C h2 p.2.2)) :=
      (by congr 1 : orderedPairOfTwoCell (P.leftAlignCell C h2)
        (P.isKCell_leftAlignCell h2) = p).symm.trans hord
    exact ⟨fun _ _ ↦ rfl, fun hge ↦ (congrArg (fun x ↦ x.1.1.val) hp_eq).trans (hcan.2.1 hge),
      fun hge ↦ (congrArg (fun x ↦ x.2.1.val) hp_eq).trans (hcan.2.2.1 hge),
      fun _ _ ↦ rfl, fun hge ↦ (congrArg (fun x ↦ x.1.2.val) hp_eq).trans (hcan.2.2.2.2.1 hge),
      fun hge ↦ (congrArg (fun x ↦ x.2.2.val) hp_eq).trans (hcan.2.2.2.2.2 hge)⟩
  · have hid : ((Equiv.refl (Fin m)).prodCongr (Equiv.refl (Fin n))).finsetCongr C = C := by
      ext ⟨_, _⟩; simp
    exact (leftAlignCell_eq_of_isLeftAlignPerm hrefl).symm.trans hid

/-- Canonical uniqueness of the left-aligned representative of `C` over all left-aligning
permutation pairs `(σ, τ)` (Corollary `cor:unique-left-aligned-cell`). -/
theorem existsUnique_leftAlignCell_of_isLeftAlignPerm (P : ProductSubstructure (Fin m) (Fin n))
    (C : Finset (Fin m × Fin n)) (h2 : IsKCell 2 C) :
    ∃! C' : Finset (Fin m × Fin n),
      ∃ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
        P.IsLeftAlignPerm C h2 σ τ ∧ C' = (σ.prodCongr τ).finsetCongr C :=
  ⟨P.leftAlignCell C h2,
    ⟨P.leftAlignPermA C h2, P.leftAlignPermB C h2, P.isLeftAlignPerm_leftAlignPerm C h2, rfl⟩,
    fun _ ⟨_, _, hperm, hC'⟩ ↦ hC'.trans (leftAlignCell_eq_of_isLeftAlignPerm hperm)⟩

/-- If `(σ, τ)` fixes all indices `< usedLeftCount`/`< usedRightCount`, preserves the order of
the `A`-coordinates of `C`, and maps `C` to a left-aligned cell relative to `P`, then the image
equals `P.leftAlignCell C h2`. -/
theorem eq_leftAlignCell_of_isLeftAlignedCell_of_order {P : ProductSubstructure (Fin m) (Fin n)}
    {C : Finset (Fin m × Fin n)} {h2 : IsKCell 2 C} {σ : Equiv.Perm (Fin m)}
    {τ : Equiv.Perm (Fin n)}
    (hσ : ∀ a : Fin m, a.val < P.usedLeftCount → σ a = a)
    (hτ : ∀ b : Fin n, b.val < P.usedRightCount → τ b = b)
    (hord : σ (orderedPairOfTwoCell C h2).1.1 < σ (orderedPairOfTwoCell C h2).2.1)
    (hla : P.IsLeftAlignedCell ((σ.prodCongr τ).finsetCongr C)) :
    (σ.prodCongr τ).finsetCongr C = P.leftAlignCell C h2 := by
  have h2' : IsKCell 2 ((σ.prodCongr τ).finsetCongr C) := isKCell_finsetCongr σ τ h2
  have hrefl := (isLeftAlignedCell_iff_refl h2').mp hla
  rw [isLeftAlignPerm_def] at hrefl
  have hop : orderedPairOfTwoCell ((σ.prodCongr τ).finsetCongr C) h2' =
      ((σ (orderedPairOfTwoCell C h2).1.1, τ (orderedPairOfTwoCell C h2).1.2),
       (σ (orderedPairOfTwoCell C h2).2.1, τ (orderedPairOfTwoCell C h2).2.2)) := by
    refine orderedPairOfTwoCell_eq_of_pair h2' ?_ hord
    conv_lhs => arg 2; rw [← orderedPairOfTwoCell_toFinset C h2]
    rw [finsetCongr_pair]; rfl
  rw [hop] at hrefl
  have hgeA (a : Fin m) : P.usedLeftCount ≤ a.val ↔ P.usedLeftCount ≤ (σ a).val := by
    constructor <;> intro hge
    · by_contra hlt; have hlt' := not_le.mp hlt
      have : σ a = a := σ.injective (hσ (σ a) hlt')
      rw [this] at hlt'; omega
    · by_contra hlt; have hlt' := not_le.mp hlt; rw [hσ a hlt'] at hge; omega
  have hgeB (b : Fin n) : P.usedRightCount ≤ b.val ↔ P.usedRightCount ≤ (τ b).val := by
    constructor <;> intro hge
    · by_contra hlt; have hlt' := not_le.mp hlt
      have : τ b = b := τ.injective (hτ (τ b) hlt')
      rw [this] at hlt'; omega
    · by_contra hlt; have hlt' := not_le.mp hlt; rw [hτ b hlt'] at hge; omega
  have hltA (a : Fin m) : (σ a).val < P.usedLeftCount ↔ a.val < P.usedLeftCount := by
    rw [← not_le, ← not_le, ← hgeA]
  have hltB (b : Fin n) : (τ b).val < P.usedRightCount ↔ b.val < P.usedRightCount := by
    rw [← not_le, ← not_le, ← hgeB]
  refine leftAlignCell_eq_of_isLeftAlignPerm ?_
  rw [isLeftAlignPerm_def]
  exact ⟨hσ, fun hge ↦ hrefl.2.1 ((hgeA _).mp hge),
    fun hge ↦ by simpa [hltA] using hrefl.2.2.1 ((hgeA _).mp hge),
    hτ, fun hge ↦ hrefl.2.2.2.2.1 ((hgeB _).mp hge),
    fun hge ↦ by simpa [hltB] using hrefl.2.2.2.2.2 ((hgeB _).mp hge)⟩

end LeftAlignment

section Examples
variable {m n : ℕ}

/-- Example `ex:left-align-trivial` (part 1): if all indices of `C` are already `< usedLeftCount`
and `< usedRightCount`, then `P.leftAlignCell C h2 = C`. -/
theorem leftAlignCell_eq_self_of_lt (P : ProductSubstructure (Fin m) (Fin n))
    {C : Finset (Fin m × Fin n)} (h2 : IsKCell 2 C)
    (hlt : ∀ p ∈ C, p.1.val < P.usedLeftCount ∧ p.2.val < P.usedRightCount) :
    P.leftAlignCell C h2 = C := by
  have hm1 := hlt _ (orderedPairOfTwoCell_fst_mem C h2)
  have hm2 := hlt _ (orderedPairOfTwoCell_snd_mem C h2)
  have hrefl : P.IsLeftAlignPerm C h2 (Equiv.refl (Fin m)) (Equiv.refl (Fin n)) := by
    rw [isLeftAlignPerm_def]
    exact ⟨fun _ _ ↦ rfl, fun h ↦ by omega, fun h ↦ by omega,
      fun _ _ ↦ rfl, fun h ↦ by omega, fun h ↦ by omega⟩
  exact ((isLeftAlignedCell_iff_refl h2).mpr hrefl).2

/-- Example `ex:left-align-trivial` (part 2): if every element of `C` has both coordinates
`≥ usedLeftCount` and `≥ usedRightCount`, then `P.leftAlignCell C h2` equals
`{(usedLeftCount, usedRightCount), (usedLeftCount + 1, usedRightCount + 1)}`. -/
theorem leftAlignCell_of_ge_used (P : ProductSubstructure (Fin m) (Fin n))
    {C : Finset (Fin m × Fin n)} (h2 : IsKCell 2 C)
    (hge : ∀ p ∈ C, P.usedLeftCount ≤ p.1.val ∧ P.usedRightCount ≤ p.2.val)
    (hm0 : P.usedLeftCount < m) (hm1 : P.usedLeftCount + 1 < m)
    (hn0 : P.usedRightCount < n) (hn1 : P.usedRightCount + 1 < n) :
    P.leftAlignCell C h2 =
      {((⟨P.usedLeftCount, hm0⟩ : Fin m), (⟨P.usedRightCount, hn0⟩ : Fin n)),
       ((⟨P.usedLeftCount + 1, hm1⟩ : Fin m), (⟨P.usedRightCount + 1, hn1⟩ : Fin n))} := by
  have h1 := hge _ (orderedPairOfTwoCell_fst_mem C h2)
  have h2' := hge _ (orderedPairOfTwoCell_snd_mem C h2)
  have hcan := P.isLeftAlignPerm_leftAlignPerm C h2
  rw [leftAlignCell_def]
  conv_lhs => arg 2; rw [← orderedPairOfTwoCell_toFinset C h2]
  rw [finsetCongr_pair]; simp only [Equiv.prodCongr_apply]; dsimp only [Prod.map]
  have ha1 : P.leftAlignPermA C h2 (orderedPairOfTwoCell C h2).1.1 = ⟨P.usedLeftCount, hm0⟩ :=
    Fin.ext (hcan.2.1 h1.1)
  have ha2 : P.leftAlignPermA C h2 (orderedPairOfTwoCell C h2).2.1 = ⟨P.usedLeftCount + 1, hm1⟩ :=
    Fin.ext (by simpa [not_lt.mpr h1.1] using hcan.2.2.1 h2'.1)
  have hb1 : P.leftAlignPermB C h2 (orderedPairOfTwoCell C h2).1.2 = ⟨P.usedRightCount, hn0⟩ :=
    Fin.ext (hcan.2.2.2.2.1 h1.2)
  have hb2 : P.leftAlignPermB C h2 (orderedPairOfTwoCell C h2).2.2 =
      ⟨P.usedRightCount + 1, hn1⟩ :=
    Fin.ext (by simpa [not_lt.mpr h1.2] using hcan.2.2.2.2.2 h2'.2)
  rw [ha1, ha2, hb1, hb2]

/-- Example `ex:left-align-first-iteration`: relative to the empty subpartition `⊥`, left alignment
maps every `2`-cell `C ⊆ Fin m × Fin n` to `{(0, 0), (1, 1)}` (i.e., `{(a_1, b_1), (a_2, b_2)}` in
1-based indexing). Note that `main.tex` line 918 illustrates this step using inverse-permutation
form `σ(1) = i_1` and `σ⁻¹(i_1) = 1`; the resulting left-aligned cell is identical. -/
theorem leftAlignCell_bot {C : Finset (Fin m × Fin n)} (h2 : IsKCell 2 C) :
    (⊥ : ProductSubstructure (Fin m) (Fin n)).leftAlignCell C h2 =
      {((⟨0, lt_of_lt_of_le (by omega) (two_le_left_of_isKCell_two h2)⟩ : Fin m),
        (⟨0, lt_of_lt_of_le (by omega) (two_le_right_of_isKCell_two h2)⟩ : Fin n)),
       ((⟨1, two_le_left_of_isKCell_two h2⟩ : Fin m),
        (⟨1, two_le_right_of_isKCell_two h2⟩ : Fin n))} := by
  have hm := two_le_left_of_isKCell_two h2
  have hn := two_le_right_of_isKCell_two h2
  simpa only [usedLeftCount_bot, usedRightCount_bot, zero_add] using
    (⊥ : ProductSubstructure (Fin m) (Fin n)).leftAlignCell_of_ge_used h2
      (fun _ _ ↦ ⟨Nat.zero_le _, Nat.zero_le _⟩) (by simp; omega) (by simp; omega)
      (by simp; omega) (by simp; omega)

end Examples

section IsomorphismAndValidity
variable {m n : ℕ}

/-- Transporting `P.addTwoCell C` along the canonical left-aligning permutation pair produces
`P.addTwoCell (P.leftAlignCell C h2)`. -/
theorem mapEquiv_addTwoCell_leftAlignPerm (P : ProductSubstructure (Fin m) (Fin n))
    (C : Finset (Fin m × Fin n)) (hdisj : ∀ D ∈ P.cells, Disjoint C D) (h2 : IsKCell 2 C) :
    (P.addTwoCell C hdisj h2).mapEquiv (P.leftAlignPermA C h2) (P.leftAlignPermB C h2) =
      P.addTwoCell (P.leftAlignCell C h2) (P.disjoint_leftAlignCell hdisj h2)
        (P.isKCell_leftAlignCell h2) := by
  simpa only [leftAlignCell_def] using
    mapEquiv_addTwoCell_of_fixed (P.mapEquiv_leftAlignPerm_eq_self C h2) hdisj h2

/-- Lemma `lemma:isomorphic_left_aligned_cells`: `P ∪ {C}` and `P ∪ {A_P(C)}` are isomorphic
subpartitions. -/
theorem subpartitionIso_addTwoCell_leftAlignCell (P : ProductSubstructure (Fin m) (Fin n))
    (C : Finset (Fin m × Fin n)) (hdisj : ∀ D ∈ P.cells, Disjoint C D) (h2 : IsKCell 2 C) :
    (P.addTwoCell C hdisj h2).SubpartitionIso
      (P.addTwoCell (P.leftAlignCell C h2) (P.disjoint_leftAlignCell hdisj h2)
        (P.isKCell_leftAlignCell h2)) := by
  rw [subpartitionIso_iff]
  exact ⟨P.leftAlignPermA C h2, P.leftAlignPermB C h2,
    (P.mapEquiv_addTwoCell_leftAlignPerm C hdisj h2).symm⟩

/-- Lemma `lemma:left-align-isomorphic-partitions` (taiko isomorphism): any orientations of
`P ∪ {C}` and `P ∪ {A_P(C)}` yield isomorphic taikos. -/
theorem taikoIso_addTwoCell_leftAlignCell (P : ProductSubstructure (Fin m) (Fin n))
    (C : Finset (Fin m × Fin n)) (hdisj : ∀ D ∈ P.cells, Disjoint C D) (h2 : IsKCell 2 C)
    (O' : (P.addTwoCell C hdisj h2).Orientation)
    (O'' : (P.addTwoCell (P.leftAlignCell C h2) (P.disjoint_leftAlignCell hdisj h2)
      (P.isKCell_leftAlignCell h2)).Orientation) :
    O'.TaikoIso O'' :=
  (O'.taikoIso_iff_subpartitionIso O'').mpr
    (P.subpartitionIso_addTwoCell_leftAlignCell C hdisj h2)

/-- Lemma `lemma:left-align-isomorphic-partitions` (orientability equivalence): `P ∪ {C}` is
orientable iff `P ∪ {A_P(C)}` is orientable. -/
theorem isOrientable_addTwoCell_leftAlignCell_iff (P : ProductSubstructure (Fin m) (Fin n))
    (C : Finset (Fin m × Fin n)) (hdisj : ∀ D ∈ P.cells, Disjoint C D) (h2 : IsKCell 2 C) :
    (P.addTwoCell C hdisj h2).IsOrientable ↔
      (P.addTwoCell (P.leftAlignCell C h2) (P.disjoint_leftAlignCell hdisj h2)
        (P.isKCell_leftAlignCell h2)).IsOrientable :=
  (P.subpartitionIso_addTwoCell_leftAlignCell C hdisj h2).isOrientable_iff

/-- Lemma `lemma:left-align-isomorphic-partitions` (existential form): any orientation of
`P ∪ {C}` admits an orientation of `P ∪ {A_P(C)}` with isomorphic taiko. -/
theorem exists_orientation_taikoIso_addTwoCell_leftAlignCell
    (P : ProductSubstructure (Fin m) (Fin n)) (C : Finset (Fin m × Fin n))
    (hdisj : ∀ D ∈ P.cells, Disjoint C D) (h2 : IsKCell 2 C)
    (O' : (P.addTwoCell C hdisj h2).Orientation) :
    ∃ O'' : (P.addTwoCell (P.leftAlignCell C h2) (P.disjoint_leftAlignCell hdisj h2)
      (P.isKCell_leftAlignCell h2)).Orientation, O'.TaikoIso O'' := by
  obtain ⟨O''⟩ := (P.isOrientable_addTwoCell_leftAlignCell_iff C hdisj h2).mp ⟨O'⟩
  exact ⟨O'', P.taikoIso_addTwoCell_leftAlignCell C hdisj h2 O' O''⟩

/-- Lemma `lemma:left-align-isomorphic-partitions` (color count): `P ∪ {C}` and `P ∪ {A_P(C)}`
have the same number of horizontal color classes. -/
theorem numColors_addTwoCell_leftAlignCell (P : ProductSubstructure (Fin m) (Fin n))
    (C : Finset (Fin m × Fin n)) (hdisj : ∀ D ∈ P.cells, Disjoint C D) (h2 : IsKCell 2 C) :
    (P.addTwoCell C hdisj h2).numColors =
      (P.addTwoCell (P.leftAlignCell C h2) (P.disjoint_leftAlignCell hdisj h2)
        (P.isKCell_leftAlignCell h2)).numColors :=
  (P.subpartitionIso_addTwoCell_leftAlignCell C hdisj h2).numColors_eq

/-- Corollary `cor:L1-left-align`: `P ∪ {C}` and `P ∪ {A_P(C)}` have isomorphic middle links. -/
theorem middleLinkIso_addTwoCell_leftAlignCell (P : ProductSubstructure (Fin m) (Fin n))
    (C : Finset (Fin m × Fin n)) (hdisj : ∀ D ∈ P.cells, Disjoint C D) (h2 : IsKCell 2 C)
    (O' : (P.addTwoCell C hdisj h2).Orientation)
    (O'' : (P.addTwoCell (P.leftAlignCell C h2) (P.disjoint_leftAlignCell hdisj h2)
      (P.isKCell_leftAlignCell h2)).Orientation) :
    O'.MiddleLinkIso O'' :=
  (P.taikoIso_addTwoCell_leftAlignCell C hdisj h2 O' O'').middleLinkIso

/-- Corollary `cor:L1-left-align` (graph-isomorphism form): `O'.middleLink ≃g O''.middleLink`. -/
theorem nonempty_middleLink_iso_addTwoCell_leftAlignCell (P : ProductSubstructure (Fin m) (Fin n))
    (C : Finset (Fin m × Fin n)) (hdisj : ∀ D ∈ P.cells, Disjoint C D) (h2 : IsKCell 2 C)
    (O' : (P.addTwoCell C hdisj h2).Orientation)
    (O'' : (P.addTwoCell (P.leftAlignCell C h2) (P.disjoint_leftAlignCell hdisj h2)
      (P.isKCell_leftAlignCell h2)).Orientation) :
    Nonempty (O'.middleLink ≃g O''.middleLink) :=
  (P.taikoIso_addTwoCell_leftAlignCell C hdisj h2 O' O'').nonempty_middleLink_iso

/-- Corollary `cor:isomorphismvalidsubpartition` applied to left alignment: `P ∪ {C}` is valid iff
`P ∪ {A_P(C)}` is valid. -/
theorem isValid_addTwoCell_leftAlignCell_iff (P : ProductSubstructure (Fin m) (Fin n))
    (C : Finset (Fin m × Fin n)) (hdisj : ∀ D ∈ P.cells, Disjoint C D) (h2 : IsKCell 2 C) :
    (P.addTwoCell C hdisj h2).IsValid ↔
      (P.addTwoCell (P.leftAlignCell C h2) (P.disjoint_leftAlignCell hdisj h2)
        (P.isKCell_leftAlignCell h2)).IsValid :=
  (P.subpartitionIso_addTwoCell_leftAlignCell C hdisj h2).isValid_iff

/-- Inductive predicate characterizing subpartitions built from `⊥` by a sequence of left-aligned
`2`-cell additions. -/
inductive IsSequentiallyLeftAligned : ProductSubstructure (Fin m) (Fin n) → Prop
  | bot : IsSequentiallyLeftAligned ⊥
  | step {P : ProductSubstructure (Fin m) (Fin n)} (hP : IsSequentiallyLeftAligned P)
      (C : Finset (Fin m × Fin n)) (hdisj : ∀ D ∈ P.cells, Disjoint C D) (h2 : IsKCell 2 C)
      (hla : P.IsLeftAlignedCell C) :
      IsSequentiallyLeftAligned (P.addTwoCell C hdisj h2)

end IsomorphismAndValidity

end ProductSubstructure

section CountingAndNonUniqueness

/-- Decidability of the disjoint-vertex condition on finite subsets of `A × B`. -/
scoped instance instDecidableIsDisjointVertexCell {A B : Type*} [DecidableEq A] [DecidableEq B]
    (C : Finset (A × B)) : Decidable (IsDisjointVertexCell C) :=
  decidable_of_iff (∀ e₁ ∈ C, ∀ e₂ ∈ C, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)
    isDisjointVertexCell_iff.symm

/-- Decidability of the `k`-cell predicate on finite subsets of `A × B`. -/
scoped instance instDecidableIsKCell {A B : Type*} [DecidableEq A] [DecidableEq B]
    (k : ℕ) (C : Finset (A × B)) : Decidable (IsKCell k C) :=
  decidable_of_iff (IsDisjointVertexCell C ∧ C.card = k) isKCell_iff.symm

private lemma card_filter_lt_fin (m : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2).card = m.choose 2 := by
  have hbij :
      ((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2).card =
        ((Finset.univ : Finset (Fin m)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin m))) ?_ ?_ ?_
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hlt.ne⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
      have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := by rw [← heq]; simp
      have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
      · rw [h11, h21] at h1; exact (lt_irrefl _ h1).elim
      · exact Prod.ext h11 h22
      · rw [h12, h21] at h1; exact (lt_asymm h2 h1).elim
      · rw [h12, h22] at h1; exact (lt_irrefl _ h1).elim
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨x, y, hne, rfl⟩ := Finset.card_eq_two.mp hs.2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm y x⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_fin]

/-- Remark on duplicates (lines 1158--1159): the number of `2`-cells in `Fin m × Fin n` is
`2 * m.choose 2 * n.choose 2`. -/
theorem card_twoCells (m n : ℕ) :
    ((Finset.univ : Finset (Finset (Fin m × Fin n))).filter fun C ↦ IsKCell 2 C).card =
      2 * m.choose 2 * n.choose 2 := by
  let sA : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 < p.2
  let sB : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).offDiag
  have hbij :
      (sA ×ˢ sB).card =
        ((Finset.univ : Finset (Finset (Fin m × Fin n))).filter fun C ↦ IsKCell 2 C).card := by
    refine Finset.card_bij (fun q _ ↦ ({(q.1.1, q.2.1), (q.1.2, q.2.2)} : Finset (Fin m × Fin n)))
      ?_ ?_ ?_
    · intro q hq
      rcases Finset.mem_product.mp hq with ⟨hA, hB⟩
      have hlt : q.1.1 < q.1.2 := (Finset.mem_filter.mp hA).2
      have hneB : q.2.1 ≠ q.2.2 := (Finset.mem_offDiag.mp hB).2.2
      have hneP : (q.1.1, q.2.1) ≠ (q.1.2, q.2.2) := fun h ↦ hlt.ne (congrArg Prod.fst h)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact ⟨isDisjointVertexCell_pair hlt.ne hneB, Finset.card_pair hneP⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      have h1A : q₁.1.1 < q₁.1.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hq₁).1).2
      have h2A : q₂.1.1 < q₂.1.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hq₂).1).2
      have h1B : q₁.2.1 ≠ q₁.2.2 := (Finset.mem_offDiag.mp (Finset.mem_product.mp hq₁).2).2.2
      have hne1 : (q₁.1.1, q₁.2.1) ≠ (q₁.1.2, q₁.2.2) := fun h ↦ h1A.ne (congrArg Prod.fst h)
      have hk1 : IsKCell 2 ({(q₁.1.1, q₁.2.1), (q₁.1.2, q₁.2.2)} : Finset (Fin m × Fin n)) :=
        ⟨isDisjointVertexCell_pair h1A.ne h1B, Finset.card_pair hne1⟩
      have op1 := orderedPairOfTwoCell_pair (m := m) (n := n) h1A hk1
      have op2 := orderedPairOfTwoCell_eq_of_pair hk1 heq h2A
      have hpair := op1.symm.trans op2
      exact Prod.ext
        (Prod.ext (congrArg (fun x ↦ x.1.1) hpair) (congrArg (fun x ↦ x.2.1) hpair))
        (Prod.ext (congrArg (fun x ↦ x.1.2) hpair) (congrArg (fun x ↦ x.2.2) hpair))
    · intro C hC
      have hk : IsKCell 2 C := (Finset.mem_filter.mp hC).2
      set p := orderedPairOfTwoCell C hk
      have hA : (p.1.1, p.2.1) ∈ sA :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, orderedPairOfTwoCell_fst_lt C hk⟩
      have hB : (p.1.2, p.2.2) ∈ sB :=
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
          orderedPairOfTwoCell_snd_ne C hk⟩
      exact ⟨((p.1.1, p.2.1), (p.1.2, p.2.2)), Finset.mem_product.mpr ⟨hA, hB⟩,
        orderedPairOfTwoCell_toFinset C hk⟩
  rw [← hbij, Finset.card_product, card_filter_lt_fin]
  have hBcard : sB.card = 2 * n.choose 2 := by
    rw [Finset.offDiag_card, Finset.card_fin, Nat.choose_two_right]
    have heven : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by simp; ring⟩
    rw [Nat.mul_div_cancel' heven, Nat.mul_sub_left_distrib, mul_one]
  rw [hBcard]; ring

/-- Remark on non-uniqueness (lines 1155--1157): sequential left alignment does not by itself
produce a unique representative of a whole subpartition up to isomorphism. On `Fin 3 × Fin 3`,
adding `{(0, 2), (2, 1)}` versus `{(1, 2), (2, 0)}` to `{{(0, 0), (1, 1)}}` yields two distinct
sequentially left-aligned subpartitions that are isomorphic via `(swap 0 1, swap 0 1)`. -/
theorem exists_ne_isSequentiallyLeftAligned_subpartitionIso :
    ∃ P₁ P₂ : ProductSubstructure (Fin 3) (Fin 3),
      P₁.IsSequentiallyLeftAligned ∧ P₂.IsSequentiallyLeftAligned ∧
      P₁ ≠ P₂ ∧ P₁.SubpartitionIso P₂ := by
  let C₁ : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1)}
  let C₂ : Finset (Fin 3 × Fin 3) := {(0, 2), (2, 1)}
  let C₂' : Finset (Fin 3 × Fin 3) := {(1, 2), (2, 0)}
  have h2_1 : IsKCell 2 C₁ := ⟨isDisjointVertexCell_pair (by decide) (by decide), by decide⟩
  have h2_2 : IsKCell 2 C₂ := ⟨isDisjointVertexCell_pair (by decide) (by decide), by decide⟩
  have h2_2' : IsKCell 2 C₂' := ⟨isDisjointVertexCell_pair (by decide) (by decide), by decide⟩
  have hdisj1 : ∀ D ∈ (⊥ : ProductSubstructure (Fin 3) (Fin 3)).cells, Disjoint C₁ D := by simp
  let P₀ : ProductSubstructure (Fin 3) (Fin 3) :=
    (⊥ : ProductSubstructure (Fin 3) (Fin 3)).addTwoCell C₁ hdisj1 h2_1
  have hla1 : (⊥ : ProductSubstructure (Fin 3) (Fin 3)).IsLeftAlignedCell C₁ := by
    refine ⟨h2_1, ?_⟩
    simpa [C₁] using ProductSubstructure.leftAlignCell_bot h2_1
  have hseq0 : P₀.IsSequentiallyLeftAligned :=
    ProductSubstructure.IsSequentiallyLeftAligned.step .bot C₁ hdisj1 h2_1 hla1
  have huL : P₀.usedLeftCount = 2 := by
    simp [P₀, ProductSubstructure.usedLeftCount_def, C₁]
  have huR : P₀.usedRightCount = 2 := by
    simp [P₀, ProductSubstructure.usedRightCount_def, C₁]
  have hdisj2 : ∀ D ∈ P₀.cells, Disjoint C₂ D := fun D hD ↦ by
    simp only [P₀, ProductSubstructure.cells_addTwoCell, ProductSubstructure.cells_bot,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hD
    rw [hD]; decide
  have hdisj2' : ∀ D ∈ P₀.cells, Disjoint C₂' D := fun D hD ↦ by
    simp only [P₀, ProductSubstructure.cells_addTwoCell, ProductSubstructure.cells_bot,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hD
    rw [hD]; decide
  have hla2 : P₀.IsLeftAlignedCell C₂ := by
    rw [ProductSubstructure.isLeftAlignedCell_iff_refl h2_2,
      ProductSubstructure.isLeftAlignPerm_def, orderedPairOfTwoCell_pair (by decide) h2_2,
      huL, huR]
    refine ⟨fun _ _ ↦ rfl, by decide, by decide, fun _ _ ↦ rfl, by decide, by decide⟩
  have hla2' : P₀.IsLeftAlignedCell C₂' := by
    rw [ProductSubstructure.isLeftAlignedCell_iff_refl h2_2',
      ProductSubstructure.isLeftAlignPerm_def, orderedPairOfTwoCell_pair (by decide) h2_2',
      huL, huR]
    refine ⟨fun _ _ ↦ rfl, by decide, by decide, fun _ _ ↦ rfl, by decide, by decide⟩
  let P₁ := P₀.addTwoCell C₂ hdisj2 h2_2
  let P₂ := P₀.addTwoCell C₂' hdisj2' h2_2'
  refine ⟨P₁, P₂, .step hseq0 C₂ hdisj2 h2_2 hla2, .step hseq0 C₂' hdisj2' h2_2' hla2', ?_, ?_⟩
  · intro heq
    have hmem : C₂ ∈ P₂.cells := heq ▸ by simp [P₁]
    simp only [P₂, P₀, ProductSubstructure.cells_addTwoCell, ProductSubstructure.cells_bot,
      Finset.mem_insert] at hmem
    rcases hmem with h | h <;> exact absurd h (by decide)
  · let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    rw [ProductSubstructure.subpartitionIso_iff]; refine ⟨s, s, ?_⟩
    have hP0 : P₀.mapEquiv s s = P₀ := by
      ext X
      simp only [ProductSubstructure.mem_cells_mapEquiv_iff, P₀,
        ProductSubstructure.cells_addTwoCell, ProductSubstructure.cells_bot,
        Finset.mem_insert, Finset.notMem_empty, or_false]
      have hC1 : (s.prodCongr s).finsetCongr C₁ = C₁ := by
        rw [finsetCongr_pair]; simp [C₁, s, Finset.pair_comm]
      have hinv (X : Finset (Fin 3 × Fin 3)) :
          (s.prodCongr s).finsetCongr ((s.symm.prodCongr s.symm).finsetCongr X) = X := by
        ext ⟨_, _⟩; simp
      constructor <;> intro h
      · exact (hinv X).symm.trans ((congrArg (s.prodCongr s).finsetCongr h).trans hC1)
      · rw [h]; exact (congrArg (s.symm.prodCongr s.symm).finsetCongr hC1.symm).trans
          (by ext ⟨_, _⟩; simp)
    have hC2 : (s.prodCongr s).finsetCongr C₂ = C₂' := by rw [finsetCongr_pair]; decide
    refine (ProductSubstructure.ext ?_).symm
    simpa only [P₁, P₂, ProductSubstructure.cells_addTwoCell, hC2] using
      congrArg ProductSubstructure.cells (ProductSubstructure.mapEquiv_addTwoCell_of_fixed hP0
        hdisj2 h2_2)

end CountingAndNonUniqueness

end Papers.arxiv_2501_07646
