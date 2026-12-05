module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albin Jaldevik, Jan Snellman, "Poset
   probability in two-row partition posets", arXiv:2501.11073 (v5),
   https://arxiv.org/abs/2501.11073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.SkewDecomposition
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Papers.arxiv_2501_11073.Defs
public import Papers.arxiv_2501_11073.PartitionPosets
public import TauCeti.Combinatorics.Young.HookLength.Basic

import PaperLib.Combinatorics.Young.SkewAitken
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Papers.arxiv_2501_11073.BlockingIdeals
import Papers.arxiv_2501_11073.TwoRowAitken
import Papers.arxiv_2501_11073.TwoRowLimits

/-!
# Blocking Ideals and Expansions for Two-Row Partition Posets

Formalization of Section 4.2 (`thm-tworows`, `blocking_ideals.tex:1227-1253`) and concrete
examples from `table:tworows` (`blocking_ideals.tex:1152-1222`) of Albin Jaldevik and Jan
Snellman, "Poset probability in two-row partition posets" (`arXiv:2501.11073v5`), inside
`namespace Papers.arxiv_2501_11073` under standard Lean axioms.
-/

namespace Papers.arxiv_2501_11073

open scoped Nat

public section

/-! ### Private cell-poset, insertion, sum, and column-drop helpers -/

private lemma cellPoset_le_iff {lam : YoungDiagram} (x y : CellPoset lam) :
    x ≤ y ↔ x.1.1 ≤ y.1.1 ∧ x.1.2 ≤ y.1.2 :=
  Prod.le_def

private lemma cellPoset_lt_iff {lam : YoungDiagram} (x y : CellPoset lam) :
    x < y ↔ (x.1.1 ≤ y.1.1 ∧ x.1.2 ≤ y.1.2) ∧ ¬ (y.1.1 ≤ x.1.1 ∧ y.1.2 ≤ x.1.2) := by
  rw [lt_iff_le_not_ge, cellPoset_le_iff, cellPoset_le_iff]

private lemma sum_attach_range_eq_add_Ico {b : ℕ} (hb : 1 ≤ b) (f : ∀ t, t < b → ℕ) :
    (∑ t ∈ (Finset.range b).attach, f t.1 (Finset.mem_range.mp t.2)) =
      f 0 hb + ∑ t ∈ (Finset.Ico 1 b).attach, f t.1 (Finset.mem_Ico.mp t.2).2 := by
  let g : ℕ → ℕ := fun t ↦ if ht : t < b then f t ht else 0
  have h1 : (∑ t ∈ (Finset.range b).attach, f t.1 (Finset.mem_range.mp t.2)) =
      ∑ t ∈ Finset.range b, g t := (Finset.sum_congr rfl fun t _ ↦ by
    simp only [g, Finset.mem_range.mp t.2, ↓reduceDIte]).trans (Finset.sum_attach _ g)
  have h2 : (∑ t ∈ (Finset.Ico 1 b).attach, f t.1 (Finset.mem_Ico.mp t.2).2) =
      ∑ t ∈ Finset.Ico 1 b, g t := (Finset.sum_congr rfl fun t _ ↦ by
    simp only [g, (Finset.mem_Ico.mp t.2).2, ↓reduceDIte]).trans (Finset.sum_attach _ g)
  rw [h1, h2, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hb]
  simp only [g, show (0 : ℕ) < b from hb, ↓reduceDIte]

private lemma insertCellDiagram_twoRow_row0 {a t : ℕ} (ha : 1 ≤ a) (ht : t ≤ a - 1)
    (hlow : IsLowerSet (insert (0, a - 1) (twoRowDiagram (a - 1) t ht : Set (ℕ × ℕ)))) :
    insertCellDiagram (twoRowDiagram (a - 1) t ht) (0, a - 1) hlow =
      twoRowDiagram a t (by omega) := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, mem_insertCellDiagram, mem_twoRowDiagram, Prod.ext_iff]; omega

private lemma insertCellDiagram_twoRow_row1 {a t : ℕ} (ha : 1 ≤ a) (ht : a ≤ t)
    (hlow : IsLowerSet (insert (1, a - 1) (twoRowDiagram t (a - 1) (by omega) : Set (ℕ × ℕ)))) :
    insertCellDiagram (twoRowDiagram t (a - 1) (by omega)) (1, a - 1) hlow =
      twoRowDiagram t a ht := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, mem_insertCellDiagram, mem_twoRowDiagram, Prod.ext_iff]; omega

private lemma skewStandardCount_twoRow_dropCols {lam₁ lam₂ a t : ℕ} (h : lam₂ ≤ lam₁)
    (hta : t ≤ a) (ha1 : a ≤ lam₁) (ht2 : t ≤ lam₂) :
    (twoRowDiagram a t hta).skewStandardCount (twoRowDiagram lam₁ lam₂ h) =
      (oneRowDiagram (a - t)).skewStandardCount
        (twoRowDiagram (lam₁ - t) (lam₂ - t) (by omega)) := by
  let μ := twoRowDiagram a t hta; let lam := twoRowDiagram lam₁ lam₂ h
  have hk : ∀ i < lam.colLen 0, t ≤ μ.rowLen i := fun i hi ↦ by
    have : i < 2 := lt_of_lt_of_le hi (colLen_twoRowDiagram_zero_le lam₁ lam₂ h)
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [μ, hta]
  have hdrop := YoungDiagram.skewStandardCount_dropCols
    ((twoRowDiagram_le_iff hta h).mpr ⟨ha1, ht2⟩) hk
  rw [show μ.dropCols t = oneRowDiagram (a - t) from by
      ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, YoungDiagram.mem_dropCols, mem_twoRowDiagram,
        mem_oneRowDiagram, μ]; omega,
    show lam.dropCols t = twoRowDiagram (lam₁ - t) (lam₂ - t) (by omega) from by
      ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, YoungDiagram.mem_dropCols,
        mem_twoRowDiagram, lam]; omega] at hdrop
  exact hdrop.symm

/-! ### Row separation for incomparable cells in two-row diagrams -/

/-- Section 4.2 (`thm-tworows`): incomparable cells in a two-row partition poset lie in
different rows. -/
theorem incomparable_twoRowDiagram_row_ne {lam₁ lam₂ : ℕ} (h : lam₂ ≤ lam₁)
    {α β : CellPoset (twoRowDiagram lam₁ lam₂ h)} (hinc : Incomparable α β) :
    α.1.1 ≠ β.1.1 := by
  have hα := (mem_twoRowDiagram lam₁ lam₂ h α.1).mp α.2
  have hβ := (mem_twoRowDiagram lam₁ lam₂ h β.1).mp β.2
  rw [incomparable_iff, cellPoset_le_iff, cellPoset_le_iff] at hinc; omega

/-! ### Case 1: `α = (0, a - 1)` in row 0, `β = (1, b - 1)` in row 1 -/

/-- Section 4.2 (`thm-tworows`, Case 1): for `1 ≤ b < a ≤ λ₁` and `b ≤ λ₂`, `(0, a - 1)` and
`(1, b - 1)` are incomparable in `CellPoset (twoRowDiagram lam₁ lam₂ h)`. -/
theorem incomparable_twoRow_row0 {lam₁ lam₂ a b : ℕ} (h : lam₂ ≤ lam₁) (hb : 1 ≤ b) (hba : b < a)
    {α β : CellPoset (twoRowDiagram lam₁ lam₂ h)} (hα : α.1 = (0, a - 1)) (hβ : β.1 = (1, b - 1)) :
    Incomparable α β := by
  rw [incomparable_iff, cellPoset_le_iff, cellPoset_le_iff, hα, hβ]; omega

/-- Section 4.2 (`thm-tworows`, Case 1): `constantIdeal` for `(0, a - 1)` is `(a - 1)`. -/
theorem mem_constantIdeal_twoRow_row0 {lam₁ lam₂ a : ℕ} (h : lam₂ ≤ lam₁)
    {α : CellPoset (twoRowDiagram lam₁ lam₂ h)} (hα : α.1 = (0, a - 1))
    (c : CellPoset (twoRowDiagram lam₁ lam₂ h)) :
    c ∈ constantIdeal (CellPoset (twoRowDiagram lam₁ lam₂ h)) α ↔ c.1 ∈ oneRowDiagram (a - 1) := by
  rw [mem_constantIdeal_iff, cellPoset_lt_iff, hα, mem_oneRowDiagram]; omega

/-- Section 4.2 (`thm-tworows`, Case 1): `variablePart` for `(0, a - 1)` and `(1, b - 1)`
consists of `(1, j)` with `j < b - 1`. -/
theorem mem_variablePart_twoRow_row0 {lam₁ lam₂ a b : ℕ} (h : lam₂ ≤ lam₁) (hba : b < a)
    {α β : CellPoset (twoRowDiagram lam₁ lam₂ h)} (hα : α.1 = (0, a - 1)) (hβ : β.1 = (1, b - 1))
    (c : CellPoset (twoRowDiagram lam₁ lam₂ h)) :
    c ∈ variablePart (CellPoset (twoRowDiagram lam₁ lam₂ h)) α β ↔ c.1.1 = 1 ∧ c.1.2 < b - 1 := by
  rw [mem_variablePart_iff, cellPoset_le_iff, cellPoset_le_iff, cellPoset_le_iff, hα, hβ]
  rcases (mem_twoRowDiagram lam₁ lam₂ h c.1).mp c.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Section 4.2 (`thm-tworows`, Case 1): `completeIdeal` for `(0, a - 1)` and `(1, b - 1)` is
`(a - 1, b - 1)`. -/
theorem mem_completeIdeal_twoRow_row0 {lam₁ lam₂ a b : ℕ} (h : lam₂ ≤ lam₁) (hba : b < a)
    {α β : CellPoset (twoRowDiagram lam₁ lam₂ h)} (hα : α.1 = (0, a - 1)) (hβ : β.1 = (1, b - 1))
    (c : CellPoset (twoRowDiagram lam₁ lam₂ h)) :
    c ∈ completeIdeal (CellPoset (twoRowDiagram lam₁ lam₂ h)) α β ↔
      c.1 ∈ twoRowDiagram (a - 1) (b - 1) (by omega) := by
  rw [mem_completeIdeal_iff, cellPoset_le_iff, cellPoset_le_iff, hα, hβ, mem_twoRowDiagram]
  rcases (mem_twoRowDiagram lam₁ lam₂ h c.1).mp c.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private lemma twoRowDiagram_mem_blockingDiagrams_row0 {lam₁ lam₂ a b t : ℕ} (h : lam₂ ≤ lam₁)
    (hb : 1 ≤ b) (hba : b < a) (ha1 : a ≤ lam₁) (hb2 : b ≤ lam₂) (ht : t < b) :
    twoRowDiagram (a - 1) t (by omega) ∈
      BlockingDiagrams (twoRowDiagram lam₁ lam₂ h) (0, a - 1) (1, b - 1) := by
  rw [mem_blockingDiagrams_iff, twoRowDiagram_le_iff, mem_twoRowDiagram, mem_twoRowDiagram]
  refine ⟨⟨by omega, by omega⟩, by omega, by omega, fun x y hyx hx ↦ ?_⟩
  rcases Prod.le_def.mp hyx with ⟨_, _⟩
  rcases hx with rfl | hxT
  · simp only [SetLike.mem_coe, mem_twoRowDiagram, Set.mem_insert_iff, Prod.ext_iff]; omega
  · exact Or.inr ((twoRowDiagram (a - 1) t (by omega)).isLowerSet hyx hxT)

private lemma exists_eq_twoRowDiagram_of_mem_blockingDiagrams_row0 {lam₁ lam₂ a b : ℕ}
    (h : lam₂ ≤ lam₁) (hb : 1 ≤ b) (hba : b < a) {T : YoungDiagram}
    (hT : T ∈ BlockingDiagrams (twoRowDiagram lam₁ lam₂ h) (0, a - 1) (1, b - 1)) :
    ∃ (t : ℕ) (ht : t < b), T = twoRowDiagram (a - 1) t (by omega) := by
  rcases mem_blockingDiagrams_iff.mp hT with ⟨hT_le, hα, hβ, hlow⟩
  refine ⟨T.rowLen 1, not_le.mp fun hge ↦ hβ (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)), ?_⟩
  ext ⟨i, j⟩; rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_twoRowDiagram]
  refine ⟨fun hij ↦ ?_, ?_⟩
  · rcases (mem_twoRowDiagram lam₁ lam₂ h (i, j)).mp (hT_le hij) with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have := YoungDiagram.mem_iff_lt_rowLen.mp hij
      have := not_lt.mp fun hgt ↦ hα (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
      exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr ⟨rfl, YoungDiagram.mem_iff_lt_rowLen.mp hij⟩
  · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩)
    · exact (hlow (Prod.le_def.mpr ⟨le_rfl, by omega⟩ : ((0, j) : ℕ × ℕ) ≤ (0, a - 1))
        (Set.mem_insert _ _)).resolve_left fun heq ↦ absurd (Prod.ext_iff.mp heq).2 (by omega)
    · exact YoungDiagram.mem_iff_lt_rowLen.mpr hj

/-- Section 4.2 (`thm-tworows`, Case 1): characterization of `BlockingDiagrams` for `(0, a - 1)`
and `(1, b - 1)`. -/
theorem mem_blockingDiagrams_twoRow_row0 {lam₁ lam₂ a b : ℕ} (h : lam₂ ≤ lam₁)
    (hb : 1 ≤ b) (hba : b < a) (ha1 : a ≤ lam₁) (hb2 : b ≤ lam₂)
    {α β : CellPoset (twoRowDiagram lam₁ lam₂ h)} (hα : α.1 = (0, a - 1)) (hβ : β.1 = (1, b - 1))
    (T : YoungDiagram) :
    T ∈ BlockingDiagrams (twoRowDiagram lam₁ lam₂ h) α.1 β.1 ↔
      ∃ (t : ℕ) (ht : t < b), T = twoRowDiagram (a - 1) t (by omega) := by
  rw [hα, hβ]
  exact ⟨exists_eq_twoRowDiagram_of_mem_blockingDiagrams_row0 h hb hba,
    fun ⟨t, ht, heq⟩ ↦ heq ▸ twoRowDiagram_mem_blockingDiagrams_row0 h hb hba ha1 hb2 ht⟩

/-- Section 4.2 (`thm-tworows`, Case 1): equivalence `Fin b ≃ ↥(BlockingDiagrams lam α.1 β.1)`. -/
def blockingDiagramsTwoRowRow0Equiv {lam₁ lam₂ a b : ℕ} (h : lam₂ ≤ lam₁)
    (hb : 1 ≤ b) (hba : b < a) (ha1 : a ≤ lam₁) (hb2 : b ≤ lam₂)
    (α β : CellPoset (twoRowDiagram lam₁ lam₂ h)) (hα : α.1 = (0, a - 1)) (hβ : β.1 = (1, b - 1)) :
    Fin b ≃ ↥(BlockingDiagrams (twoRowDiagram lam₁ lam₂ h) α.1 β.1) where
  toFun k := ⟨twoRowDiagram (a - 1) k.1 (by omega),
    hα ▸ hβ ▸ twoRowDiagram_mem_blockingDiagrams_row0 h hb hba ha1 hb2 k.2⟩
  invFun T := ⟨T.1.rowLen 1, by
    obtain ⟨t, ht, heq⟩ := exists_eq_twoRowDiagram_of_mem_blockingDiagrams_row0 h hb hba
      (show T.1 ∈ BlockingDiagrams _ (0, a - 1) (1, b - 1) from hα ▸ hβ ▸ T.2)
    rw [heq, rowLen_twoRowDiagram_one]; exact ht⟩
  left_inv k := Fin.ext (rowLen_twoRowDiagram_one (a - 1) k.1 (by omega))
  right_inv T := Subtype.ext (by
    obtain ⟨t, _, heq⟩ := exists_eq_twoRowDiagram_of_mem_blockingDiagrams_row0 h hb hba
      (show T.1 ∈ BlockingDiagrams _ (0, a - 1) (1, b - 1) from hα ▸ hβ ▸ T.2)
    simp only [show T.1.rowLen 1 = t by rw [heq, rowLen_twoRowDiagram_one]]; exact heq.symm)

@[simp] theorem blockingDiagramsTwoRowRow0Equiv_apply {lam₁ lam₂ a b : ℕ} (h : lam₂ ≤ lam₁)
    (hb : 1 ≤ b) (hba : b < a) (ha1 : a ≤ lam₁) (hb2 : b ≤ lam₂)
    (α β : CellPoset (twoRowDiagram lam₁ lam₂ h)) (hα : α.1 = (0, a - 1)) (hβ : β.1 = (1, b - 1))
    (k : Fin b) :
    (blockingDiagramsTwoRowRow0Equiv h hb hba ha1 hb2 α β hα hβ k).1 =
      twoRowDiagram (a - 1) k.1 (by omega) := by
  rw [blockingDiagramsTwoRowRow0Equiv]; rfl

/-- Section 4.2 (`thm-tworows`, Case 1, unreduced blocking expansion). -/
theorem linExtBeforeCount_twoRow_row0 {lam₁ lam₂ a b : ℕ} (h : lam₂ ≤ lam₁)
    (hb : 1 ≤ b) (hba : b < a) (ha1 : a ≤ lam₁) (hb2 : b ≤ lam₂)
    {α β : CellPoset (twoRowDiagram lam₁ lam₂ h)} (hα : α.1 = (0, a - 1)) (hβ : β.1 = (1, b - 1)) :
    linExtBeforeCount (CellPoset (twoRowDiagram lam₁ lam₂ h)) α β =
      ∑ t ∈ (Finset.range b).attach,
        TauCeti.standardCount
            (twoRowDiagram (a - 1) t.1 (by have := Finset.mem_range.mp t.2; omega)) *
          (twoRowDiagram a t.1 (by have := Finset.mem_range.mp t.2; omega)).skewStandardCount
            (twoRowDiagram lam₁ lam₂ h) := by
  let lam := twoRowDiagram lam₁ lam₂ h
  rw [cor_part_refine lam (incomparable_twoRow_row0 h hb hba hα hβ)]; symm
  refine Finset.sum_bij
    (fun t _ ↦ ⟨twoRowDiagram (a - 1) t.1 (by have := Finset.mem_range.mp t.2; omega),
      (finite_blockingDiagrams lam α.1 β.1).mem_toFinset.mpr
        (hα ▸ hβ ▸ twoRowDiagram_mem_blockingDiagrams_row0 h hb hba ha1 hb2
          (Finset.mem_range.mp t.2))⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun t₁ _ t₂ _ heq ↦ Subtype.ext (by
      have hrow := congrArg (fun x ↦ x.1.rowLen 1) heq; dsimp only at hrow
      rw [rowLen_twoRowDiagram_one, rowLen_twoRowDiagram_one] at hrow; exact hrow))
    (fun T _ ↦ by
      obtain ⟨t, ht, heq⟩ := exists_eq_twoRowDiagram_of_mem_blockingDiagrams_row0 h hb hba
        (show T.1 ∈ BlockingDiagrams lam (0, a - 1) (1, b - 1) from
          hα ▸ hβ ▸ (finite_blockingDiagrams lam α.1 β.1).mem_toFinset.mp T.2)
      exact ⟨⟨t, Finset.mem_range.mpr ht⟩, Finset.mem_attach _ _, Subtype.ext heq.symm⟩)
    (fun t _ ↦ by
      have ht : t.1 < b := Finset.mem_range.mp t.2; rcases α with ⟨_, _⟩; dsimp only at hα
      subst hα; rw [insertCellDiagram_twoRow_row0 (by omega) (by omega)])

/-- Section 4.2 (`thm-tworows`, Case 1, reduced blocking expansion). -/
theorem linExtBeforeCount_twoRow_row0_reduced {lam₁ lam₂ a b : ℕ} (h : lam₂ ≤ lam₁)
    (hb : 1 ≤ b) (hba : b < a) (ha1 : a ≤ lam₁) (hb2 : b ≤ lam₂)
    {α β : CellPoset (twoRowDiagram lam₁ lam₂ h)} (hα : α.1 = (0, a - 1)) (hβ : β.1 = (1, b - 1)) :
    linExtBeforeCount (CellPoset (twoRowDiagram lam₁ lam₂ h)) α β =
      (oneRowDiagram a).skewStandardCount (twoRowDiagram lam₁ lam₂ h) +
        ∑ t ∈ (Finset.Ico 1 b).attach,
          TauCeti.standardCount
              (twoRowDiagram (a - 1) t.1 (by have := (Finset.mem_Ico.mp t.2).2; omega)) *
            (oneRowDiagram (a - t.1)).skewStandardCount
              (twoRowDiagram (lam₁ - t.1) (lam₂ - t.1) (by omega)) := by
  rw [linExtBeforeCount_twoRow_row0 h hb hba ha1 hb2 hα hβ,
    sum_attach_range_eq_add_Ico hb (fun t ht ↦
      TauCeti.standardCount (twoRowDiagram (a - 1) t (by omega)) *
        (twoRowDiagram a t (by omega)).skewStandardCount (twoRowDiagram lam₁ lam₂ h)),
    show twoRowDiagram (a - 1) 0 _ = oneRowDiagram (a - 1) from (oneRowDiagram_def _).symm,
    show twoRowDiagram a 0 (by omega) = oneRowDiagram a from (oneRowDiagram_def a).symm,
    standardCount_oneRow (a - 1), one_mul]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
  have htb := (Finset.mem_Ico.mp t.2).2
  rw [skewStandardCount_twoRow_dropCols h (by omega) ha1 (by omega)]

/-! ### Case 2: `α = (1, a - 1)` in row 1, `β = (0, b - 1)` in row 0 -/

/-- Section 4.2 (`thm-tworows`, Case 2): for `1 ≤ a < b ≤ λ₁` and `a ≤ λ₂`, `(1, a - 1)` and
`(0, b - 1)` are incomparable in `CellPoset (twoRowDiagram lam₁ lam₂ h)`. -/
theorem incomparable_twoRow_row1 {lam₁ lam₂ a b : ℕ} (h : lam₂ ≤ lam₁) (ha : 1 ≤ a) (hab : a < b)
    {α β : CellPoset (twoRowDiagram lam₁ lam₂ h)} (hα : α.1 = (1, a - 1)) (hβ : β.1 = (0, b - 1)) :
    Incomparable α β := by
  rw [incomparable_iff, cellPoset_le_iff, cellPoset_le_iff, hα, hβ]; omega

/-- Section 4.2 (`thm-tworows`, Case 2): `constantIdeal` for `(1, a - 1)` (`1 ≤ a`) is
`(a, a - 1)`. -/
theorem mem_constantIdeal_twoRow_row1 {lam₁ lam₂ a : ℕ} (h : lam₂ ≤ lam₁) (ha : 1 ≤ a)
    {α : CellPoset (twoRowDiagram lam₁ lam₂ h)} (hα : α.1 = (1, a - 1))
    (c : CellPoset (twoRowDiagram lam₁ lam₂ h)) :
    c ∈ constantIdeal (CellPoset (twoRowDiagram lam₁ lam₂ h)) α ↔
      c.1 ∈ twoRowDiagram a (a - 1) (by omega) := by
  rw [mem_constantIdeal_iff, cellPoset_lt_iff, hα, mem_twoRowDiagram]
  rcases (mem_twoRowDiagram lam₁ lam₂ h c.1).mp c.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Section 4.2 (`thm-tworows`, Case 2): `variablePart` for `(1, a - 1)` and `(0, b - 1)`
consists of `(0, j)` with `a ≤ j < b - 1`. -/
theorem mem_variablePart_twoRow_row1 {lam₁ lam₂ a b : ℕ} (h : lam₂ ≤ lam₁) (ha : 1 ≤
    a) (hab : a < b)
    {α β : CellPoset (twoRowDiagram lam₁ lam₂ h)} (hα : α.1 = (1, a - 1)) (hβ : β.1 = (0, b - 1))
    (c : CellPoset (twoRowDiagram lam₁ lam₂ h)) :
    c ∈ variablePart (CellPoset (twoRowDiagram lam₁ lam₂ h)) α β ↔
      c.1.1 = 0 ∧ a ≤ c.1.2 ∧ c.1.2 < b - 1 := by
  rw [mem_variablePart_iff, cellPoset_le_iff, cellPoset_le_iff, cellPoset_le_iff, hα, hβ]
  rcases (mem_twoRowDiagram lam₁ lam₂ h c.1).mp c.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Section 4.2 (`thm-tworows`, Case 2): `completeIdeal` for `(1, a - 1)` and `(0, b - 1)` is
`(b - 1, a - 1)`. -/
theorem mem_completeIdeal_twoRow_row1 {lam₁ lam₂ a b : ℕ} (h : lam₂ ≤ lam₁) (hab : a < b)
    {α β : CellPoset (twoRowDiagram lam₁ lam₂ h)} (hα : α.1 = (1, a - 1)) (hβ : β.1 = (0, b - 1))
    (c : CellPoset (twoRowDiagram lam₁ lam₂ h)) :
    c ∈ completeIdeal (CellPoset (twoRowDiagram lam₁ lam₂ h)) α β ↔
      c.1 ∈ twoRowDiagram (b - 1) (a - 1) (by omega) := by
  rw [mem_completeIdeal_iff, cellPoset_le_iff, cellPoset_le_iff, hα, hβ, mem_twoRowDiagram]
  rcases (mem_twoRowDiagram lam₁ lam₂ h c.1).mp c.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private lemma twoRowDiagram_mem_blockingDiagrams_row1 {lam₁ lam₂ a b t : ℕ} (h : lam₂ ≤ lam₁)
    (ha : 1 ≤ a) (hb1 : b ≤ lam₁) (ha2 : a ≤ lam₂) (ht : t ∈ Finset.Ico a b) :
    twoRowDiagram t (a - 1) (by have := (Finset.mem_Ico.mp ht).1; omega) ∈
      BlockingDiagrams (twoRowDiagram lam₁ lam₂ h) (1, a - 1) (0, b - 1) := by
  obtain ⟨hat, htb⟩ := Finset.mem_Ico.mp ht
  rw [mem_blockingDiagrams_iff, twoRowDiagram_le_iff, mem_twoRowDiagram, mem_twoRowDiagram]
  refine ⟨⟨by omega, by omega⟩, by omega, by omega, fun x y hyx hx ↦ ?_⟩
  rcases Prod.le_def.mp hyx with ⟨_, _⟩
  rcases hx with rfl | hxT
  · simp only [SetLike.mem_coe, mem_twoRowDiagram, Set.mem_insert_iff, Prod.ext_iff]; omega
  · exact Or.inr ((twoRowDiagram t (a - 1) (by omega)).isLowerSet hyx hxT)

private lemma exists_eq_twoRowDiagram_of_mem_blockingDiagrams_row1 {lam₁ lam₂ a b : ℕ}
    (h : lam₂ ≤ lam₁) (ha : 1 ≤ a) (hab : a < b) {T : YoungDiagram}
    (hT : T ∈ BlockingDiagrams (twoRowDiagram lam₁ lam₂ h) (1, a - 1) (0, b - 1)) :
    ∃ (t : ℕ) (ht : t ∈ Finset.Ico a b),
      T = twoRowDiagram t (a - 1) (by have := (Finset.mem_Ico.mp ht).1; omega) := by
  rcases mem_blockingDiagrams_iff.mp hT with ⟨hT_le, hα, hβ, hlow⟩
  have ht_lt : T.rowLen 0 < b :=
    not_le.mp fun hge ↦ hβ (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
  have ht_ge : a ≤ T.rowLen 0 := not_lt.mp fun hlt ↦
    (hlow (Prod.le_def.mpr ⟨by omega, by omega⟩ : ((0, T.rowLen 0) : ℕ × ℕ) ≤ (1, a - 1))
      (Set.mem_insert _ _)).elim (fun heq ↦ absurd (Prod.ext_iff.mp heq).1 (by omega))
      fun hmem ↦ lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp hmem)
  refine ⟨T.rowLen 0, Finset.mem_Ico.mpr ⟨ht_ge, ht_lt⟩, ?_⟩
  ext ⟨i, j⟩; rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_twoRowDiagram]
  refine ⟨fun hij ↦ ?_, ?_⟩
  · rcases (mem_twoRowDiagram lam₁ lam₂ h (i, j)).mp (hT_le hij) with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl ⟨rfl, YoungDiagram.mem_iff_lt_rowLen.mp hij⟩
    · have := YoungDiagram.mem_iff_lt_rowLen.mp hij
      have := not_lt.mp fun hgt ↦ hα (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
      exact Or.inr ⟨rfl, by omega⟩
  · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩)
    · exact YoungDiagram.mem_iff_lt_rowLen.mpr hj
    · exact (hlow (Prod.le_def.mpr ⟨le_rfl, by omega⟩ : ((1, j) : ℕ × ℕ) ≤ (1, a - 1))
        (Set.mem_insert _ _)).resolve_left fun heq ↦ absurd (Prod.ext_iff.mp heq).2 (by omega)

/-- Section 4.2 (`thm-tworows`, Case 2): characterization of `BlockingDiagrams` for `(1, a - 1)`
and `(0, b - 1)`. -/
theorem mem_blockingDiagrams_twoRow_row1 {lam₁ lam₂ a b : ℕ} (h : lam₂ ≤ lam₁)
    (ha : 1 ≤ a) (hab : a < b) (hb1 : b ≤ lam₁) (ha2 : a ≤ lam₂)
    {α β : CellPoset (twoRowDiagram lam₁ lam₂ h)} (hα : α.1 = (1, a - 1)) (hβ : β.1 = (0, b - 1))
    (T : YoungDiagram) :
    T ∈ BlockingDiagrams (twoRowDiagram lam₁ lam₂ h) α.1 β.1 ↔
      ∃ (t : ℕ) (ht : t ∈ Finset.Ico a b),
        T = twoRowDiagram t (a - 1) (by have := (Finset.mem_Ico.mp ht).1; omega) := by
  rw [hα, hβ]
  exact ⟨exists_eq_twoRowDiagram_of_mem_blockingDiagrams_row1 h ha hab,
    fun ⟨t, ht, heq⟩ ↦ heq ▸ twoRowDiagram_mem_blockingDiagrams_row1 h ha hb1 ha2 ht⟩

/-- Section 4.2 (`thm-tworows`, Case 2): equivalence
`Fin (b - a) ≃ ↥(BlockingDiagrams lam α.1 β.1)`. -/
def blockingDiagramsTwoRowRow1Equiv {lam₁ lam₂ a b : ℕ} (h : lam₂ ≤ lam₁)
    (ha : 1 ≤ a) (hab : a < b) (hb1 : b ≤ lam₁) (ha2 : a ≤ lam₂)
    (α β : CellPoset (twoRowDiagram lam₁ lam₂ h)) (hα : α.1 = (1, a - 1)) (hβ : β.1 = (0, b - 1)) :
    Fin (b - a) ≃ ↥(BlockingDiagrams (twoRowDiagram lam₁ lam₂ h) α.1 β.1) where
  toFun k := ⟨twoRowDiagram (a + k.1) (a - 1) (by omega),
    hα ▸ hβ ▸ twoRowDiagram_mem_blockingDiagrams_row1 h ha hb1 ha2
      (Finset.mem_Ico.mpr ⟨Nat.le_add_right a k.1, Nat.add_lt_of_lt_sub' k.2⟩)⟩
  invFun T := ⟨T.1.rowLen 0 - a, by
    obtain ⟨t, ht, heq⟩ := exists_eq_twoRowDiagram_of_mem_blockingDiagrams_row1 h ha hab
      (show T.1 ∈ BlockingDiagrams _ (1, a - 1) (0, b - 1) from hα ▸ hβ ▸ T.2)
    have ht' := Finset.mem_Ico.mp ht; rw [heq, rowLen_twoRowDiagram_zero]; omega⟩
  left_inv k := Fin.ext (by dsimp only; rw [rowLen_twoRowDiagram_zero]; omega)
  right_inv T := Subtype.ext (by
    obtain ⟨t, ht, heq⟩ := exists_eq_twoRowDiagram_of_mem_blockingDiagrams_row1 h ha hab
      (show T.1 ∈ BlockingDiagrams _ (1, a - 1) (0, b - 1) from hα ▸ hβ ▸ T.2)
    have ht' := (Finset.mem_Ico.mp ht).1
    have hrow : T.1.rowLen 0 = t := by rw [heq, rowLen_twoRowDiagram_zero]
    simp only [show a + (T.1.rowLen 0 - a) = t by omega]; exact heq.symm)

@[simp] theorem blockingDiagramsTwoRowRow1Equiv_apply {lam₁ lam₂ a b : ℕ} (h : lam₂ ≤ lam₁)
    (ha : 1 ≤ a) (hab : a < b) (hb1 : b ≤ lam₁) (ha2 : a ≤ lam₂)
    (α β : CellPoset (twoRowDiagram lam₁ lam₂ h)) (hα : α.1 = (1, a - 1)) (hβ : β.1 = (0, b - 1))
    (k : Fin (b - a)) :
    (blockingDiagramsTwoRowRow1Equiv h ha hab hb1 ha2 α β hα hβ k).1 =
      twoRowDiagram (a + k.1) (a - 1) (by omega) := by
  rw [blockingDiagramsTwoRowRow1Equiv]; rfl

/-- Section 4.2 (`thm-tworows`, Case 2, unreduced blocking expansion). -/
theorem linExtBeforeCount_twoRow_row1 {lam₁ lam₂ a b : ℕ} (h : lam₂ ≤ lam₁)
    (ha : 1 ≤ a) (hab : a < b) (hb1 : b ≤ lam₁) (ha2 : a ≤ lam₂)
    {α β : CellPoset (twoRowDiagram lam₁ lam₂ h)} (hα : α.1 = (1, a - 1)) (hβ : β.1 = (0, b - 1)) :
    linExtBeforeCount (CellPoset (twoRowDiagram lam₁ lam₂ h)) α β =
      ∑ t ∈ (Finset.Ico a b).attach,
        TauCeti.standardCount
            (twoRowDiagram t.1 (a - 1) (by have := (Finset.mem_Ico.mp t.2).1; omega)) *
          (twoRowDiagram t.1 a (by have := (Finset.mem_Ico.mp t.2).1; omega)).skewStandardCount
            (twoRowDiagram lam₁ lam₂ h) := by
  let lam := twoRowDiagram lam₁ lam₂ h
  rw [cor_part_refine lam (incomparable_twoRow_row1 h ha hab hα hβ)]; symm
  refine Finset.sum_bij
    (fun t _ ↦ ⟨twoRowDiagram t.1 (a - 1) (by have := (Finset.mem_Ico.mp t.2).1; omega),
      (finite_blockingDiagrams lam α.1 β.1).mem_toFinset.mpr
        (hα ▸ hβ ▸ twoRowDiagram_mem_blockingDiagrams_row1 h ha hb1 ha2 t.2)⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun t₁ _ t₂ _ heq ↦ Subtype.ext (by
      have hrow := congrArg (fun x ↦ x.1.rowLen 0) heq; dsimp only at hrow
      rw [rowLen_twoRowDiagram_zero, rowLen_twoRowDiagram_zero] at hrow; exact hrow))
    (fun T _ ↦ by
      obtain ⟨t, ht, heq⟩ := exists_eq_twoRowDiagram_of_mem_blockingDiagrams_row1 h ha hab
        (show T.1 ∈ BlockingDiagrams lam (1, a - 1) (0, b - 1) from
          hα ▸ hβ ▸ (finite_blockingDiagrams lam α.1 β.1).mem_toFinset.mp T.2)
      exact ⟨⟨t, ht⟩, Finset.mem_attach _ _, Subtype.ext heq.symm⟩)
    (fun t _ ↦ by
      have hat : a ≤ t.1 := (Finset.mem_Ico.mp t.2).1; rcases α with ⟨_, _⟩; dsimp only at hα
      subst hα; rw [insertCellDiagram_twoRow_row1 ha hat])

/-- Section 4.2 (`thm-tworows`, Case 2, reduced blocking expansion). -/
theorem linExtBeforeCount_twoRow_row1_reduced {lam₁ lam₂ a b : ℕ} (h : lam₂ ≤ lam₁)
    (ha : 1 ≤ a) (hab : a < b) (hb1 : b ≤ lam₁) (ha2 : a ≤ lam₂)
    {α β : CellPoset (twoRowDiagram lam₁ lam₂ h)} (hα : α.1 = (1, a - 1)) (hβ : β.1 = (0, b - 1)) :
    linExtBeforeCount (CellPoset (twoRowDiagram lam₁ lam₂ h)) α β =
      ∑ t ∈ (Finset.Ico a b).attach,
        TauCeti.standardCount
            (twoRowDiagram t.1 (a - 1) (by have := (Finset.mem_Ico.mp t.2).1; omega)) *
          (oneRowDiagram (t.1 - a)).skewStandardCount
            (twoRowDiagram (lam₁ - a) (lam₂ - a) (by omega)) := by
  rw [linExtBeforeCount_twoRow_row1 h ha hab hb1 ha2 hα hβ]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [skewStandardCount_twoRow_dropCols h (Finset.mem_Ico.mp t.2).1
    (by have := (Finset.mem_Ico.mp t.2).2; omega) ha2]

/-! ### Concrete `table:tworows` verification and non-vacuity (`λ = (7, 6)`) -/

private lemma standardCount_twoRow_eval (lam₁ lam₂ N : ℕ) (h : lam₂ ≤ lam₁ := by omega)
    (heq : (lam₁ + lam₂)! * (1 + lam₁ - lam₂) = N * ((lam₁ + 1)! * lam₂ !) := by decide) :
    TauCeti.standardCount (twoRowDiagram lam₁ lam₂ h) = N :=
  Nat.eq_of_mul_eq_mul_right (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    ((standardCount_twoRow_mul lam₁ lam₂ h).trans heq)

private lemma skewStandardCount_twoRow_oneRow_eval (lam₁ lam₂ μ₁ N : ℕ)
    (h : lam₂ ≤ lam₁ := by omega) (hμ : μ₁ < lam₂ := by omega)
    (heq : ((lam₁ + lam₂ - μ₁)! : ℚ) *
      (1 / (((lam₁ - μ₁)! : ℚ) * (lam₂ ! : ℚ)) -
        1 / (((lam₁ + 1)! : ℚ) * ((lam₂ - μ₁ - 1)! : ℚ))) = (N : ℚ) := by
      norm_num [Nat.factorial]) :
    (oneRowDiagram μ₁).skewStandardCount (twoRowDiagram lam₁ lam₂ h) = N := by
  exact_mod_cast (skewStandardCount_twoRow_oneRow_of_lt (K := ℚ) h hμ).trans heq

private lemma attach_range_three :
    (Finset.range 3).attach = {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by decide

private lemma attach_Ico_one_three :
    (Finset.Ico 1 3).attach = {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide

private lemma attach_Ico_three_five :
    (Finset.Ico 3 5).attach = {⟨3, by decide⟩, ⟨4, by decide⟩} := by decide

/-- Concrete `table:tworows` spot-check (`λ = (7, 6)`, `α = (0, 4)`, `β = (1, 2)`): `3` blocking
diagrams, unreduced and reduced expansions, and `e(P_{(7, 6)}; (0, 4) < (1, 2)) = 233`. -/
theorem table_tworows_seven_six_row0 :
    let lam := twoRowDiagram 7 6 (by omega)
    let α : CellPoset lam :=
      ⟨(0, 4), (mem_twoRowDiagram 7 6 (by omega) (0, 4)).mpr (Or.inl ⟨rfl, by decide⟩)⟩
    let β : CellPoset lam :=
      ⟨(1, 2), (mem_twoRowDiagram 7 6 (by omega) (1, 2)).mpr (Or.inr ⟨rfl, by decide⟩)⟩
    Incomparable α β ∧ Nonempty (Fin 3 ≃ ↥(BlockingDiagrams lam α.1 β.1)) ∧
      linExtBeforeCount (CellPoset lam) α β =
        TauCeti.standardCount (twoRowDiagram 4 0 (by omega)) *
          (twoRowDiagram 5 0 (by omega)).skewStandardCount lam +
        TauCeti.standardCount (twoRowDiagram 4 1 (by omega)) *
          (twoRowDiagram 5 1 (by omega)).skewStandardCount lam +
        TauCeti.standardCount (twoRowDiagram 4 2 (by omega)) *
          (twoRowDiagram 5 2 (by omega)).skewStandardCount lam ∧
      linExtBeforeCount (CellPoset lam) α β =
        (oneRowDiagram 5).skewStandardCount lam +
          TauCeti.standardCount (twoRowDiagram 4 1 (by omega)) *
            (oneRowDiagram 4).skewStandardCount (twoRowDiagram 6 5 (by omega)) +
          TauCeti.standardCount (twoRowDiagram 4 2 (by omega)) *
            (oneRowDiagram 3).skewStandardCount (twoRowDiagram 5 4 (by omega)) ∧
      linExtBeforeCount (CellPoset lam) α β = 233 := by
  intro lam α β
  refine ⟨incomparable_twoRow_row0 (a := 5) (b := 3) (by omega) (by omega) (by omega) rfl rfl,
    ⟨blockingDiagramsTwoRowRow0Equiv (a := 5) (b := 3) (by omega) (by omega) (by omega)
      (by omega) (by omega) α β rfl rfl⟩, ?_, ?_, ?_⟩
  · rw [linExtBeforeCount_twoRow_row0 (a := 5) (b := 3) (by omega) (by omega) (by omega)
      (by omega) (by omega) rfl rfl, attach_range_three, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    simp only [Nat.reduceSub]; ring
  · rw [linExtBeforeCount_twoRow_row0_reduced (a := 5) (b := 3) (by omega) (by omega) (by omega)
      (by omega) (by omega) rfl rfl, attach_Ico_one_three, Finset.sum_pair (by decide)]
    simp only [Nat.reduceSub, add_assoc]; rfl
  · rw [linExtBeforeCount_twoRow_row0_reduced (a := 5) (b := 3) (by omega) (by omega) (by omega)
      (by omega) (by omega) rfl rfl, attach_Ico_one_three, Finset.sum_pair (by decide)]
    simp only [Nat.reduceSub, standardCount_twoRow_eval 4 1 4, standardCount_twoRow_eval 4 2 9,
      skewStandardCount_twoRow_oneRow_eval 7 6 5 27, skewStandardCount_twoRow_oneRow_eval 6 5 4 20,
      skewStandardCount_twoRow_oneRow_eval 5 4 3 14]; norm_num

/-- Concrete `thm-tworows` Case 2 (`eq-bbeforeaexp`) spot-check (`λ = (7, 6)`, `α = (1, 2)`,
`β = (0, 4)`): `2` blocking diagrams, unreduced and reduced expansions, and
`e(P_{(7, 6)}; (1, 2) < (0, 4)) = 196`. -/
theorem table_tworows_seven_six_row1 :
    let lam := twoRowDiagram 7 6 (by omega)
    let α : CellPoset lam :=
      ⟨(1, 2), (mem_twoRowDiagram 7 6 (by omega) (1, 2)).mpr (Or.inr ⟨rfl, by decide⟩)⟩
    let β : CellPoset lam :=
      ⟨(0, 4), (mem_twoRowDiagram 7 6 (by omega) (0, 4)).mpr (Or.inl ⟨rfl, by decide⟩)⟩
    Incomparable α β ∧ Nonempty (Fin 2 ≃ ↥(BlockingDiagrams lam α.1 β.1)) ∧
      linExtBeforeCount (CellPoset lam) α β =
        TauCeti.standardCount (twoRowDiagram 3 2 (by omega)) *
          (twoRowDiagram 3 3 (by omega)).skewStandardCount lam +
        TauCeti.standardCount (twoRowDiagram 4 2 (by omega)) *
          (twoRowDiagram 4 3 (by omega)).skewStandardCount lam ∧
      linExtBeforeCount (CellPoset lam) α β =
        TauCeti.standardCount (twoRowDiagram 3 2 (by omega)) *
          (oneRowDiagram 0).skewStandardCount (twoRowDiagram 4 3 (by omega)) +
        TauCeti.standardCount (twoRowDiagram 4 2 (by omega)) *
          (oneRowDiagram 1).skewStandardCount (twoRowDiagram 4 3 (by omega)) ∧
      linExtBeforeCount (CellPoset lam) α β = 196 := by
  intro lam α β
  refine ⟨incomparable_twoRow_row1 (a := 3) (b := 5) (by omega) (by omega) (by omega) rfl rfl,
    ⟨blockingDiagramsTwoRowRow1Equiv (a := 3) (b := 5) (by omega) (by omega) (by omega)
      (by omega) (by omega) α β rfl rfl⟩, ?_, ?_, ?_⟩
  · rw [linExtBeforeCount_twoRow_row1 (a := 3) (b := 5) (by omega) (by omega) (by omega)
      (by omega) (by omega) rfl rfl, attach_Ico_three_five, Finset.sum_pair (by decide)]
  · rw [linExtBeforeCount_twoRow_row1_reduced (a := 3) (b := 5) (by omega) (by omega) (by omega)
      (by omega) (by omega) rfl rfl, attach_Ico_three_five, Finset.sum_pair (by decide)]
    simp only [Nat.reduceSub]
  · rw [linExtBeforeCount_twoRow_row1_reduced (a := 3) (b := 5) (by omega) (by omega) (by omega)
      (by omega) (by omega) rfl rfl, attach_Ico_three_five, Finset.sum_pair (by decide)]
    simp only [Nat.reduceSub, standardCount_twoRow_eval 3 2 5, standardCount_twoRow_eval 4 2 9,
      skewStandardCount_twoRow_oneRow_eval 4 3 0 14, skewStandardCount_twoRow_oneRow_eval 4 3 1 14]

/-- Concrete non-vacuity and poset probability check for `λ = (7, 6)`, `α = (0, 4)`,
`β = (1, 2)`: `e(P_{(7, 6)}) = 429`, `Pr = 233 / 429` and `196 / 429`. -/
theorem table_tworows_seven_six_prob :
    let lam := twoRowDiagram 7 6 (by omega)
    let α : CellPoset lam :=
      ⟨(0, 4), (mem_twoRowDiagram 7 6 (by omega) (0, 4)).mpr (Or.inl ⟨rfl, by decide⟩)⟩
    let β : CellPoset lam :=
      ⟨(1, 2), (mem_twoRowDiagram 7 6 (by omega) (1, 2)).mpr (Or.inr ⟨rfl, by decide⟩)⟩
    linExtCount (CellPoset lam) = 429 ∧
      posetProb (CellPoset lam) α β = 233 / 429 ∧
      posetProb (CellPoset lam) β α = 196 / 429 := by
  intro lam α β
  have htot : linExtCount (CellPoset lam) = 429 := by
    rw [linExtCount_eq_add_incomparable table_tworows_seven_six_row0.1,
      table_tworows_seven_six_row0.2.2.2.2, table_tworows_seven_six_row1.2.2.2.2]
  exact ⟨htot, by rw [posetProb_def, table_tworows_seven_six_row0.2.2.2.2, htot]; norm_num,
    by rw [posetProb_def, table_tworows_seven_six_row1.2.2.2.2, htot]; norm_num⟩

end

end Papers.arxiv_2501_11073
