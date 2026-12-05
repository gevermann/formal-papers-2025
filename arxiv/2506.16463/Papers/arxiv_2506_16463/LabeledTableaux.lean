module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molly Lynch, Michael Weselcouch,
   "Generalized Hockey Stick Theorem", arXiv:2506.16463 (v1), https://arxiv.org/abs/2506.16463.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16463.Preliminaries

/-!
# Young Diagrams, Labeled Tableaux, and Tableau Surgery

Formalizes Section 2.3 (`\label{YD}`, and
tableau surgery) of Molly Lynch and Michael Weselcouch, *Generalized Hockey Stick Theorem*
(`arXiv:2506.16463`, `main.tex` lines 234–298) under standard
Lean axioms, including the `r = 0` boundary-case disproof (`not_prop_numberLT`), non-empty-shape
witness (`card_labeledTableaux_one_zero`), and uniform enumeration (`card_labeledTableaux`).
-/

@[expose] public section

namespace Papers.arxiv_2506_16463

open scoped BigOperators Finset

/-! ### Section 2.3: Young Diagrams and Labeled Tableaux -/

namespace LabeledTableau

/-- Definitional unfolding of `LabeledTableau.shape`. -/
theorem shape_def (t : LabeledTableau) : t.shape = t.rows.map fun s ↦ s.card + 1 := rfl
/-- The number of parts in `t.shape` equals `t.rows.length`. -/
@[simp] theorem shape_length (t : LabeledTableau) :
    t.shape.length = t.rows.length := by rw [shape_def, List.length_map]
/-- The empty tableau has empty shape. -/
@[simp] theorem shape_nil : (⟨[]⟩ : LabeledTableau).shape = [] := rfl
/-- Prepending a row `s` prepends `s.card + 1` to the shape. -/
@[simp] theorem shape_cons (s : Finset ℕ) (rest : List (Finset ℕ)) :
    (⟨s :: rest⟩ : LabeledTableau).shape = (s.card + 1) :: (⟨rest⟩ : LabeledTableau).shape := rfl
/-- Every part of `t.shape` is at least `1`. -/
theorem one_le_mem_shape (t : LabeledTableau) : ∀ a ∈ t.shape, 1 ≤ a := by
  intro a ha; rw [shape_def, List.mem_map] at ha; rcases ha with ⟨s, _, rfl⟩; omega
/-- Total number of boxes in `t.shape`. -/
theorem shape_sum (t : LabeledTableau) :
    t.shape.sum = (t.rows.map Finset.card).sum + t.rows.length := by
  rcases t with ⟨rs⟩; induction rs with
  | nil => rw [shape_def]; simp
  | cons s rest ih => rw [shape_def] at ih ⊢; simp at ih ⊢; omega

/-- The `Composition t.shape.sum` determined by `t.shape`. -/
def toComposition (t : LabeledTableau) : Composition t.shape.sum :=
  ⟨t.shape, fun ha ↦ t.one_le_mem_shape _ ha, rfl⟩
/-- Definitional unfolding of `LabeledTableau.toComposition`. -/
theorem toComposition_def (t : LabeledTableau) :
    t.toComposition = ⟨t.shape, fun ha ↦ t.one_le_mem_shape _ ha, rfl⟩ := rfl
/-- The block list of `t.toComposition` is `t.shape`. -/
@[simp] theorem toComposition_blocks (t : LabeledTableau) : t.toComposition.blocks = t.shape := rfl
/-- The number of parts of `t.toComposition` is `t.rows.length`. -/
@[simp] theorem toComposition_length (t : LabeledTableau) :
    t.toComposition.length = t.rows.length := t.shape_length
/-- The composition diagram `Finset (ℕ × ℕ)` of boxes of `t`. -/
def compDiagram (t : LabeledTableau) : Finset (ℕ × ℕ) := t.toComposition.compDiagram
/-- Definitional unfolding of `LabeledTableau.compDiagram`. -/
theorem compDiagram_def (t : LabeledTableau) : t.compDiagram = t.toComposition.compDiagram := rfl
/-- Membership characterization for `t.compDiagram`. -/
@[simp] theorem mem_compDiagram_iff (t : LabeledTableau) (p : ℕ × ℕ) :
    p ∈ t.compDiagram ↔ p.1 < t.rows.length ∧ p.2 < t.shape.getD p.1 0 := by
  rw [compDiagram_def, Composition.mem_compDiagram_iff, toComposition_length, toComposition_blocks]

/-- Definitional unfolding of `LabeledTableau.sign`. -/
theorem sign_def (t : LabeledTableau) : t.sign = compSign t.shape := rfl
/-- The empty tableau has sign `1`. -/
@[simp] theorem sign_nil : (⟨[]⟩ : LabeledTableau).sign = 1 := by
  rw [sign_def, shape_nil, compSign_nil]

/-- Definitional unfolding of `LabeledTableau.rowSet`. -/
theorem rowSet_def (t : LabeledTableau) (i : ℕ) : t.rowSet i = t.rows.getD i ∅ := rfl
/-- Every row of the empty tableau is empty. -/
@[simp] theorem rowSet_nil (i : ℕ) : (⟨[]⟩ : LabeledTableau).rowSet i = ∅ := rfl
/-- Row `0` of `⟨s :: rest⟩` is `s`. -/
@[simp] theorem rowSet_zero_cons (s : Finset ℕ) (rest : List (Finset ℕ)) :
    (⟨s :: rest⟩ : LabeledTableau).rowSet 0 = s := rfl
/-- Row `i + 1` of `⟨s :: rest⟩` is row `i` of `⟨rest⟩`. -/
@[simp] theorem rowSet_succ_cons (s : Finset ℕ) (rest : List (Finset ℕ)) (i : ℕ) :
    (⟨s :: rest⟩ : LabeledTableau).rowSet (i + 1) = (⟨rest⟩ : LabeledTableau).rowSet i := rfl
/-- Out-of-bounds rows of `t` are empty. -/
theorem rowSet_eq_empty_of_length_le {t : LabeledTableau} {i : ℕ} (hi : t.rows.length ≤ i) :
    t.rowSet i = ∅ := by
  simp [rowSet_def, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

/-- Definitional unfolding of `LabeledTableau.rowSize`. -/
theorem rowSize_def (t : LabeledTableau) (i : ℕ) : t.rowSize i = t.shape.getD i 0 := rfl
/-- Every row of the empty tableau has size `0`. -/
@[simp] theorem rowSize_nil (i : ℕ) : (⟨[]⟩ : LabeledTableau).rowSize i = 0 := rfl
/-- Row `0` of `⟨s :: rest⟩` has size `s.card + 1`. -/
@[simp] theorem rowSize_zero_cons (s : Finset ℕ) (rest : List (Finset ℕ)) :
    (⟨s :: rest⟩ : LabeledTableau).rowSize 0 = s.card + 1 := rfl
/-- Row `i + 1` of `⟨s :: rest⟩` has size equal to row `i` of `⟨rest⟩`. -/
@[simp] theorem rowSize_succ_cons (s : Finset ℕ) (rest : List (Finset ℕ)) (i : ℕ) :
    (⟨s :: rest⟩ : LabeledTableau).rowSize (i + 1) = (⟨rest⟩ : LabeledTableau).rowSize i := rfl
/-- For `i < t.rows.length`, `t.rowSize i = (t.rowSet i).card + 1`. -/
theorem rowSize_eq_card_add_one {t : LabeledTableau} {i : ℕ} (hi : i < t.rows.length) :
    t.rowSize i = (t.rowSet i).card + 1 := by
  simp [rowSize_def, rowSet_def, shape_def, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi]
/-- Out-of-bounds rows have size `0`. -/
theorem rowSize_eq_zero_of_length_le {t : LabeledTableau} {i : ℕ} (hi : t.rows.length ≤ i) :
    t.rowSize i = 0 := by
  rw [rowSize_def, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by simpa [shape_length] using hi), Option.getD_none]
/-- Row `0` has at least `2` boxes if and only if its label set is nonempty. -/
theorem two_le_rowSize_iff {t : LabeledTableau} : 2 ≤ t.rowSize 0 ↔ (t.rowSet 0).Nonempty := by
  rcases t with ⟨_ | ⟨s, rest⟩⟩ <;> simp [Finset.nonempty_iff_ne_empty]
/-- If row `0` has size at least `2`, then `t.rows` is nonempty. -/
theorem rows_ne_nil_of_two_le_rowSize {t : LabeledTableau} (h : 2 ≤ t.rowSize 0) :
    t.rows ≠ [] := by
  rcases t with ⟨_ | ⟨s, rest⟩⟩
  · simp at h
  · exact List.cons_ne_nil s rest

/-- Definitional unfolding of `LabeledTableau.firstLabel`. -/
theorem firstLabel_def (t : LabeledTableau) :
    t.firstLabel =
      match t.rows with | [] => 0 | s :: _ => if h : s.Nonempty then s.min' h else 0 := rfl
/-- The empty tableau has `firstLabel = 0`. -/
@[simp] theorem firstLabel_nil : (⟨[]⟩ : LabeledTableau).firstLabel = 0 := rfl
private lemma firstLabel_cons_of_nonempty (s : Finset ℕ) (rest : List (Finset ℕ))
    (hs : s.Nonempty) : (⟨s :: rest⟩ : LabeledTableau).firstLabel = s.min' hs := by
  rw [firstLabel_def]; simp [hs]
/-- When row `0` has at least one label, `t.firstLabel` equals `(t.rowSet 0).min'`. -/
theorem firstLabel_eq_min' {t : LabeledTableau} (h : (t.rowSet 0).Nonempty) :
    t.firstLabel = (t.rowSet 0).min' h := by
  rcases t with ⟨_ | ⟨s, rest⟩⟩
  · simp at h
  · exact firstLabel_cons_of_nonempty s rest h
/-- When row `0` is nonempty, `t.firstLabel` belongs to `t.rowSet 0`. -/
theorem firstLabel_mem_rowSet {t : LabeledTableau} (h : (t.rowSet 0).Nonempty) :
    t.firstLabel ∈ t.rowSet 0 := by rw [firstLabel_eq_min' h]; exact Finset.min'_mem _ h
/-- Every label in row `0` is at least `t.firstLabel`. -/
theorem firstLabel_le_of_mem_rowSet {t : LabeledTableau} {a : ℕ} (ha : a ∈ t.rowSet 0) :
    t.firstLabel ≤ a := by rw [firstLabel_eq_min' ⟨a, ha⟩]; exact Finset.min'_le _ a ha

/-- Definitional unfolding of `LabeledTableau.rowSorted`. -/
theorem rowSorted_def (t : LabeledTableau) (i : ℕ) :
    t.rowSorted i = (t.rowSet i).sort (· ≤ ·) := rfl
/-- The length of `t.rowSorted i` equals `(t.rowSet i).card`. -/
@[simp] theorem rowSorted_length (t : LabeledTableau) (i : ℕ) :
    (t.rowSorted i).length = (t.rowSet i).card := Finset.length_sort _
/-- Membership in `t.rowSorted i` coincides with membership in `t.rowSet i`. -/
@[simp] theorem mem_rowSorted_iff (t : LabeledTableau) (i x : ℕ) :
    x ∈ t.rowSorted i ↔ x ∈ t.rowSet i := Finset.mem_sort _
/-- The sorted row list `t.rowSorted i` is strictly increasing. -/
theorem rowSorted_sortedLT (t : LabeledTableau) (i : ℕ) : (t.rowSorted i).SortedLT :=
  Finset.sortedLT_sort _

/-- Definitional unfolding of `LabeledTableau.diagramCellLabel`. -/
theorem diagramCellLabel_def (t : LabeledTableau) (p : ℕ × ℕ) :
    t.diagramCellLabel p = if p.2 = 0 then none else (t.rowSorted p.1)[p.2 - 1]? := rfl
/-- Column `0` of `t.diagramCellLabel` is always `none`. -/
@[simp] theorem diagramCellLabel_zero_col (t : LabeledTableau) (i : ℕ) :
    t.diagramCellLabel (i, 0) = none := rfl
/-- When row `0` has at least `2` boxes, the entry at `(0, 1)` is `some t.firstLabel`. -/
theorem diagramCellLabel_zero_one (t : LabeledTableau) (h : 2 ≤ t.rowSize 0) :
    t.diagramCellLabel (0, 1) = some t.firstLabel := by
  have hne := t.two_le_rowSize_iff.mp h
  have hlen : 0 < (t.rowSorted 0).length := by rw [rowSorted_length, Finset.card_pos]; exact hne
  rw [diagramCellLabel_def]
  simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, List.getElem?_eq_getElem hlen,
    Option.some.injEq]
  exact (Finset.min'_eq_sorted_zero (s := t.rowSet 0) (h := hne) ▸
    firstLabel_eq_min' hne).symm

end LabeledTableau

/-- Definitional unfolding of `IsLabeledDiagramFilling`. -/
theorem isLabeledDiagramFilling_iff (α : List ℕ) (r : ℕ) (f : ℕ × ℕ → Option ℕ) :
    IsLabeledDiagramFilling α r f ↔
      (∀ i, f (i, 0) = none) ∧
        (∀ i j, ¬ (i < α.length ∧ j < α.getD i 0) → f (i, j) = none) ∧
        (∀ i j, i < α.length → 1 ≤ j → j < α.getD i 0 → ∃ x < r, f (i, j) = some x) ∧
        (∀ i j₁ j₂ x₁ x₂, i < α.length → 1 ≤ j₁ → j₁ < j₂ → j₂ < α.getD i 0 →
          f (i, j₁) = some x₁ → f (i, j₂) = some x₂ → x₁ < x₂) := Iff.rfl

/-- Definitional unfolding of `IsCompDiagramFilling`. -/
theorem isCompDiagramFilling_iff {k : ℕ} (c : Composition k) (r : ℕ)
    (f : c.compDiagram → Option ℕ) :
    IsCompDiagramFilling c r f ↔
      (∀ (i : ℕ) (h : (i, 0) ∈ c.compDiagram), f ⟨(i, 0), h⟩ = none) ∧
        (∀ (i j : ℕ) (h : (i, j) ∈ c.compDiagram), 1 ≤ j → ∃ x < r, f ⟨(i, j), h⟩ = some x) ∧
        (∀ (i j₁ j₂ x₁ x₂ : ℕ) (h₁ : (i, j₁) ∈ c.compDiagram) (h₂ : (i, j₂) ∈ c.compDiagram),
          1 ≤ j₁ → j₁ < j₂ → f ⟨(i, j₁), h₁⟩ = some x₁ → f ⟨(i, j₂), h₂⟩ = some x₂ → x₁ < x₂) :=
  Iff.rfl

/-- Definitional unfolding of `labeledTableaux`. -/
theorem labeledTableaux_def (α : List ℕ) (r : ℕ) :
    labeledTableaux α r =
      match α with
      | [] => {⟨[]⟩}
      | a :: as =>
        if 1 ≤ a then
          ((Finset.range r).powersetCard (a - 1)).biUnion fun s ↦
            (labeledTableaux as r).image fun t ↦ ⟨s :: t.rows⟩
        else ∅ := by cases α <;> rfl
/-- For the empty shape `[]`, `labeledTableaux [] r` is `{⟨[]⟩}`. -/
@[simp] theorem labeledTableaux_nil (r : ℕ) : labeledTableaux [] r = {⟨[]⟩} := rfl
/-- Recursive decomposition of `labeledTableaux (a :: as) r`. -/
theorem labeledTableaux_cons (a : ℕ) (as : List ℕ) (r : ℕ) :
    labeledTableaux (a :: as) r =
      if 1 ≤ a then
        ((Finset.range r).powersetCard (a - 1)).biUnion fun s ↦
          (labeledTableaux as r).image fun t ↦ ⟨s :: t.rows⟩
      else ∅ := rfl

/-- Membership characterization for `labeledTableaux α r`. -/
@[simp, grind =]
theorem mem_labeledTableaux_iff {t : LabeledTableau} {α : List ℕ} {r : ℕ} :
    t ∈ labeledTableaux α r ↔ t.shape = α ∧ ∀ s ∈ t.rows, ∀ x ∈ s, x < r := by
  induction α generalizing t with
  | nil =>
    simp only [labeledTableaux_nil, Finset.mem_singleton, LabeledTableau.ext_iff,
      LabeledTableau.shape_def, List.map_eq_nil_iff]
    exact ⟨fun h ↦ by simp [h], fun ⟨h, _⟩ ↦ h⟩
  | cons a as ih =>
    rw [labeledTableaux_cons]; split_ifs with ha
    · simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_iff,
        Finset.mem_range, Finset.mem_image, ih]
      constructor
      · rintro ⟨s, ⟨hsr, _⟩, u, ⟨⟨hushape, hur⟩, rfl⟩⟩
        exact ⟨by simp [hushape]; omega,
          fun q hq x hx ↦ (List.mem_cons.mp hq).elim (fun h ↦ hsr (h ▸ hx)) (hur q · x hx)⟩
      · rintro ⟨hshape, hlt⟩; rcases t with ⟨_ | ⟨s, rest⟩⟩
        · simp at hshape
        · simp only [LabeledTableau.shape_cons, List.cons.injEq] at hshape
          refine ⟨s, ⟨fun x hx ↦ hlt s List.mem_cons_self x hx, by omega⟩, ⟨rest⟩,
            ⟨⟨hshape.2, fun q hq x hx ↦ hlt q (List.mem_cons_of_mem s hq) x hx⟩, rfl⟩⟩
    · simp only [Finset.notMem_empty, false_iff]
      exact fun ⟨hshape, _⟩ ↦ ha (t.one_le_mem_shape a (hshape ▸ List.mem_cons_self))

/-- When `t ∈ labeledTableaux α r` and `2 ≤ t.rowSize 0`, `t.firstLabel < r`. -/
theorem LabeledTableau.firstLabel_lt {t : LabeledTableau} {α : List ℕ} {r : ℕ}
    (ht : t ∈ labeledTableaux α r) (h : 2 ≤ t.rowSize 0) : t.firstLabel < r := by
  have hmem : t.firstLabel ∈ t.rowSet 0 := t.firstLabel_mem_rowSet (t.two_le_rowSize_iff.mp h)
  rcases t with ⟨_ | ⟨s, rest⟩⟩; · simp at hmem
  · exact (mem_labeledTableaux_iff.mp ht).2 s List.mem_cons_self _ hmem

/-- Every `t ∈ labeledTableaux α r` induces a valid diagram filling `t.diagramCellLabel`. -/
theorem LabeledTableau.isLabeledDiagramFilling_diagramCellLabel {t : LabeledTableau}
    {α : List ℕ} {r : ℕ} (ht : t ∈ labeledTableaux α r) :
    IsLabeledDiagramFilling α r t.diagramCellLabel := by
  rcases mem_labeledTableaux_iff.mp ht with ⟨hshape, hlt⟩
  have hlen : t.rows.length = α.length := by rw [← t.shape_length, hshape]
  have hsize : ∀ i, t.rowSize i = α.getD i 0 := fun i ↦ by rw [rowSize_def, hshape]
  refine ⟨fun i ↦ rfl, ?_, ?_, ?_⟩
  · intro i j hnot; rw [diagramCellLabel_def]; dsimp only
    split_ifs
    · rfl
    · by_cases hi : i < t.rows.length
      · have hs := t.rowSize_eq_card_add_one hi; rw [hsize i] at hs
        exact List.getElem?_eq_none (by rw [rowSorted_length]; omega)
      · rw [rowSorted_def, t.rowSet_eq_empty_of_length_le (Nat.le_of_not_lt hi),
          Finset.sort_empty]; rfl
  · intro i j hi hj1 hjlt
    have hi_rows : i < t.rows.length := hi.trans_eq hlen.symm
    have hs := t.rowSize_eq_card_add_one hi_rows; rw [hsize i] at hs
    have hsort_lt : j - 1 < (t.rowSorted i).length := by rw [rowSorted_length]; omega
    refine ⟨(t.rowSorted i)[j - 1]'hsort_lt, hlt (t.rowSet i) ?_ _
      ((t.mem_rowSorted_iff i _).mp (List.getElem_mem hsort_lt)), ?_⟩
    · rw [rowSet_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_rows,
        Option.getD_some]; exact List.getElem_mem hi_rows
    · rw [diagramCellLabel_def]; dsimp only
      rw [ite_eq_right (by omega), List.getElem?_eq_getElem hsort_lt]
  · intro i j₁ j₂ x₁ x₂ hi hj1 hj12 hj2lt hf1 hf2
    have hs := t.rowSize_eq_card_add_one (hi.trans_eq hlen.symm); rw [hsize i] at hs
    rw [diagramCellLabel_def] at hf1 hf2; dsimp only at hf1 hf2
    rw [ite_eq_right (by omega),
      List.getElem?_eq_getElem (by rw [rowSorted_length]; omega), Option.some.injEq] at hf1
    rw [ite_eq_right (by omega),
      List.getElem?_eq_getElem (by rw [rowSorted_length]; omega), Option.some.injEq] at hf2
    rw [← hf1, ← hf2]; exact (t.rowSorted_sortedLT i).getElem_lt_getElem_of_lt (by omega)

private lemma rowList_from_filling_pairwise {α : List ℕ} {r : ℕ} {f : ℕ × ℕ → Option ℕ}
    (hf : IsLabeledDiagramFilling α r f) {i : ℕ} (hi : i < α.length) :
    ((List.range (α.getD i 0 - 1)).map fun k ↦ (f (i, k + 1)).getD 0).Pairwise (· < ·) := by
  rcases hf with ⟨_, _, hflt, hfmono⟩; rw [List.pairwise_iff_getElem]; intro k₁ k₂ hk₁ hk₂ hlt
  simp only [List.length_map, List.length_range] at hk₂
  simp only [List.getElem_map, List.getElem_range]
  obtain ⟨x₁, _, hx₁⟩ := hflt i (k₁ + 1) hi (by omega) (by omega)
  obtain ⟨x₂, _, hx₂⟩ := hflt i (k₂ + 1) hi (by omega) (by omega)
  rw [hx₁, hx₂]; exact hfmono i (k₁ + 1) (k₂ + 1) x₁ x₂ hi (by omega) (by omega) (by omega) hx₁ hx₂

/-- Canonical bijection between `labeledTableaux α r` and `IsLabeledDiagramFilling α r` when
every part of `α` is at least `1`. -/
def labeledTableauxEquivDiagramFilling (α : List ℕ) (r : ℕ) (hpos : ∀ a ∈ α, 1 ≤ a) :
    {t : LabeledTableau // t ∈ labeledTableaux α r} ≃
      {f : ℕ × ℕ → Option ℕ // IsLabeledDiagramFilling α r f} where
  toFun t := ⟨t.1.diagramCellLabel, t.1.isLabeledDiagramFilling_diagramCellLabel t.2⟩
  invFun f :=
    let rowList : ℕ → List ℕ := fun i ↦
      (List.range (α.getD i 0 - 1)).map fun k ↦ (f.1 (i, k + 1)).getD 0
    ⟨⟨(List.range α.length).map fun i ↦ (rowList i).toFinset⟩,
      mem_labeledTableaux_iff.mpr ⟨by
        rw [LabeledTableau.shape_def, List.map_map]
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
        simp only [List.length_map, List.length_range] at hi₁
        have hnodup := (rowList_from_filling_pairwise f.2 hi₁).imp ne_of_lt
        have ha := hpos _ (List.getElem_mem hi₂)
        simp only [Function.comp_def, List.getElem_map, List.getElem_range]
        rw [List.toFinset_card_of_nodup hnodup]
        simp only [List.length_map, List.length_range, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi₂, Option.getD_some]; omega,
      fun s hs x hx ↦ by
        simp only [List.mem_map, List.mem_range] at hs; rcases hs with ⟨i, hi, rfl⟩
        simp only [rowList, List.mem_toFinset, List.mem_map, List.mem_range] at hx
        rcases hx with ⟨k, _, rfl⟩
        obtain ⟨y, hyr, hy⟩ := f.2.2.2.1 i (k + 1) hi (by omega) (by omega)
        simpa [hy] using hyr⟩⟩
  left_inv t := by
    apply Subtype.ext; apply LabeledTableau.ext
    rcases mem_labeledTableaux_iff.mp t.2 with ⟨hshape, _⟩
    refine List.ext_getElem (by simp [← t.1.shape_length, hshape]) fun i hi₁ hi₂ ↦ ?_
    simp only [List.length_map, List.length_range] at hi₁
    have hget : α.getD i 0 = (t.1.rowSet i).card + 1 := by
      rw [← t.1.rowSize_eq_card_add_one hi₂, LabeledTableau.rowSize_def, hshape]
    have hlist_eq : ((List.range (α.getD i 0 - 1)).map fun k ↦
        (t.1.diagramCellLabel (i, k + 1)).getD 0) = t.1.rowSorted i := by
      refine List.ext_getElem (by rw [List.length_map, List.length_range, hget,
          LabeledTableau.rowSorted_length]; omega) fun k hk₁ hk₂ ↦ ?_
      simp only [List.getElem_map, List.getElem_range, LabeledTableau.diagramCellLabel_def,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        List.getElem?_eq_getElem hk₂, Option.getD_some]
    simp only [List.getElem_map, List.getElem_range]
    rw [hlist_eq, LabeledTableau.rowSorted_def, Finset.sort_toFinset, LabeledTableau.rowSet_def,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
  right_inv f := by
    apply Subtype.ext; funext ⟨i, j⟩
    rcases f with ⟨f, hf0, hfout, hflt, hfmono⟩
    simp only [LabeledTableau.diagramCellLabel_def]
    split_ifs with hj0
    · rw [hj0, hf0 i]
    · let rowList : ℕ → List ℕ := fun i ↦
        (List.range (α.getD i 0 - 1)).map fun k ↦ (f (i, k + 1)).getD 0
      set rows := (List.range α.length).map fun i ↦ (rowList i).toFinset
      by_cases hi : i < α.length
      · have hrowSet : LabeledTableau.rowSet ⟨rows⟩ i = (rowList i).toFinset := by
          rw [LabeledTableau.rowSet_def, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp [rows, hi]), Option.getD_some]; simp [rows]
        have hp := rowList_from_filling_pairwise ⟨hf0, hfout, hflt, hfmono⟩ hi
        have hsort : LabeledTableau.rowSorted ⟨rows⟩ i = rowList i := by
          rw [LabeledTableau.rowSorted_def, hrowSet]
          exact (List.toFinset_sort (· ≤ ·) (hp.imp ne_of_lt)).mpr (hp.imp le_of_lt)
        rw [hsort]
        by_cases hjlt : j < α.getD i 0
        · have hk : j - 1 < (rowList i).length := by
            rw [List.length_map, List.length_range]; omega
          rw [List.getElem?_eq_getElem hk]
          simp only [rowList, List.getElem_map, List.getElem_range]
          obtain ⟨x, _, hx⟩ := hflt i j hi (by omega) hjlt
          rw [show j - 1 + 1 = j by omega, hx, Option.getD_some]
        · exact (List.getElem?_eq_none
            (by rw [List.length_map, List.length_range]; omega)).trans
            (hfout i j fun h ↦ hjlt h.2).symm
      · rw [LabeledTableau.rowSorted_def,
          LabeledTableau.rowSet_eq_empty_of_length_le (by simp [rows]; omega),
          Finset.sort_empty, List.getElem?_nil, hfout i j fun h ↦ hi h.1]

/-- Definitional unfolding of `labeledTableauxEquivDiagramFilling`. -/
theorem labeledTableauxEquivDiagramFilling_def (α : List ℕ) (r : ℕ) (hpos : ∀ a ∈ α, 1 ≤ a)
    (t : {t : LabeledTableau // t ∈ labeledTableaux α r}) :
    (labeledTableauxEquivDiagramFilling α r hpos t).1 = t.1.diagramCellLabel := rfl
/-- Evaluating `labeledTableauxEquivDiagramFilling` returns `t.1.diagramCellLabel`. -/
@[simp] theorem labeledTableauxEquivDiagramFilling_apply (α : List ℕ) (r : ℕ)
    (hpos : ∀ a ∈ α, 1 ≤ a) (t : {t : LabeledTableau // t ∈ labeledTableaux α r}) :
    (labeledTableauxEquivDiagramFilling α r hpos t : ℕ × ℕ → Option ℕ) =
      t.1.diagramCellLabel := rfl

/-- Canonical bijection between `labeledTableaux c.blocks r` and `IsCompDiagramFilling c r`
directly on the composition Young diagram `c.compDiagram`. -/
def labeledTableauxEquivCompDiagramFilling {k : ℕ} (c : Composition k) (r : ℕ) :
    {t : LabeledTableau // t ∈ labeledTableaux c.blocks r} ≃
      {f : c.compDiagram → Option ℕ // IsCompDiagramFilling c r f} :=
  let e := labeledTableauxEquivDiagramFilling c.blocks r (fun _ ha ↦ c.one_le_blocks ha)
  { toFun := fun t ↦ ⟨fun p ↦ (e t).1 p.1, fun i _ ↦ (e t).2.1 i,
      fun i j h hj ↦
        have h' := (c.mem_compDiagram_iff (i, j)).mp h; (e t).2.2.2.1 i j h'.1 hj h'.2,
      fun i j₁ j₂ x₁ x₂ h₁ h₂ hj₁ hj₁₂ hx₁ hx₂ ↦
        have h₁' := (c.mem_compDiagram_iff (i, j₁)).mp h₁
        have h₂' := (c.mem_compDiagram_iff (i, j₂)).mp h₂
        (e t).2.2.2.2 i j₁ j₂ x₁ x₂ h₁'.1 hj₁ hj₁₂ h₂'.2 hx₁ hx₂⟩
    invFun := fun g ↦ e.symm ⟨fun p ↦ if h : p ∈ c.compDiagram then g.1 ⟨p, h⟩ else none,
      fun i ↦ by
        by_cases h : (i, 0) ∈ c.compDiagram
        · exact (dite_eq_left h).trans (g.2.1 i h)
        · exact dite_eq_right h,
      fun i j hnot ↦ dite_eq_right (fun hmem ↦ hnot ((c.mem_compDiagram_iff (i, j)).mp hmem)),
      fun i j hi hj hjlt ↦ by
        have h := (c.mem_compDiagram_iff (i, j)).mpr ⟨hi, hjlt⟩
        dsimp only; rw [dite_eq_left h]; exact g.2.2.1 i j h hj,
      fun i j₁ j₂ x₁ x₂ hi hj₁ hj₁₂ hj₂lt hx₁ hx₂ ↦ by
        have h₁ := (c.mem_compDiagram_iff (i, j₁)).mpr ⟨hi, Nat.lt_trans hj₁₂ hj₂lt⟩
        have h₂ := (c.mem_compDiagram_iff (i, j₂)).mpr ⟨hi, hj₂lt⟩
        dsimp only at hx₁ hx₂; rw [dite_eq_left h₁] at hx₁; rw [dite_eq_left h₂] at hx₂
        exact g.2.2.2 i j₁ j₂ x₁ x₂ h₁ h₂ hj₁ hj₁₂ hx₁ hx₂⟩
    left_inv := fun t ↦ by
      apply e.injective; rw [e.apply_symm_apply]; apply Subtype.ext; funext p
      by_cases h : p ∈ c.compDiagram; · exact dite_eq_left h
      · exact (dite_eq_right h).trans
          ((e t).2.2.1 p.1 p.2 (by simpa [Composition.mem_compDiagram_iff] using h)).symm
    right_inv := fun g ↦ by
      apply Subtype.ext; funext ⟨p, hp⟩
      dsimp only; rw [e.apply_symm_apply]; exact dite_eq_left hp }

/-- Concrete labeled tableau of shape `(4, 5, 3)` with labels `< 4`. -/
def exampleTableau : LabeledTableau := ⟨[{0, 2, 3}, {0, 1, 2, 3}, {1, 3}]⟩
/-- Definitional unfolding of `exampleTableau`. -/
theorem exampleTableau_def : exampleTableau = ⟨[{0, 2, 3}, {0, 1, 2, 3}, {1, 3}]⟩ := rfl
/-- `exampleTableau` belongs to `labeledTableaux [4, 5, 3] 4`. -/
theorem exampleTableau_mem :
    exampleTableau ∈ labeledTableaux [4, 5, 3] 4 := by rw [mem_labeledTableaux_iff]; decide
/-- The first label of `exampleTableau` is `0`. -/
theorem exampleTableau_firstLabel : exampleTableau.firstLabel = 0 := by decide
/-- The sign of `exampleTableau` is `-1`. -/
theorem exampleTableau_sign : exampleTableau.sign = -1 := by decide
/-- Counterexample: for `r = 0` and shape `[2]`, `labeledTableaux [2] 0` has cardinality `0`. -/
theorem card_labeledTableaux_zero_counterexample : (labeledTableaux [2] 0).card = 0 := by decide

/-- Explicit disproof of Proposition `\label{numberLT}` at `r = 0` via `c = (2) ⊨ 2`. -/
theorem not_prop_numberLT :
    ¬ (∀ (k : ℕ) (c : Composition k), (labeledTableaux c.blocks 0).card = 1) := by
  intro h; have hc := h 2 ⟨[2], by simp, by simp⟩
  change (labeledTableaux [2] 0).card = 1 at hc
  rw [card_labeledTableaux_zero_counterexample] at hc; exact Nat.zero_ne_one hc

/-- Direct `Composition.compDiagram` witness for the `r = 0` boundary case: no valid
`IsCompDiagramFilling` exists for `c = (2) ⊨ 2` and `r = 0`. -/
theorem isEmpty_compDiagramFilling_two_zero :
    IsEmpty
      {f : (⟨[2], by simp, by simp⟩ : Composition 2).compDiagram → Option ℕ //
        IsCompDiagramFilling ⟨[2], by simp, by simp⟩ 0 f} := by
  have : IsEmpty {t : LabeledTableau // t ∈ labeledTableaux [2] 0} :=
    ⟨fun t ↦ by
      have h0 : labeledTableaux [2] 0 = ∅ :=
        Finset.card_eq_zero.mp card_labeledTableaux_zero_counterexample
      have ht : t.1 ∈ (∅ : Finset LabeledTableau) := h0 ▸ t.2
      exact Finset.notMem_empty t.1 ht⟩
  exact Equiv.isEmpty (labeledTableauxEquivCompDiagramFilling _ 0).symm

/-- When `r = 0` and every part of `α` equals `1`, `(labeledTableaux α 0).card = 1`. -/
theorem card_labeledTableaux_zero_of_all_one {α : List ℕ} (h1 : ∀ a ∈ α, a = 1) :
    (labeledTableaux α 0).card = 1 := by
  induction α with
  | nil => simp
  | cons a as ih =>
    have ha1 : a = 1 := h1 a List.mem_cons_self; subst ha1
    rw [labeledTableaux_cons, ite_eq_left (by decide)]
    simp only [Nat.sub_self, Finset.range_zero, Finset.powersetCard_zero, Finset.singleton_biUnion]
    rw [Finset.card_image_of_injective _ (fun t₁ t₂ h ↦
      LabeledTableau.ext (List.cons.inj (LabeledTableau.ext_iff.mp h)).2)]
    exact ih fun x hx ↦ h1 x (List.mem_cons_of_mem 1 hx)

/-- Witness at `α = [1]` and `r = 0`: `|\Lambda((1), 0)| = 1` and its unique element does not
have empty shape. -/
theorem card_labeledTableaux_one_zero :
    (labeledTableaux [1] 0).card = 1 ∧ ∀ t ∈ labeledTableaux [1] 0, t.shape ≠ [] := by
  refine ⟨card_labeledTableaux_zero_of_all_one (by simp), fun t ht ↦ ?_⟩
  rw [(mem_labeledTableaux_iff.mp ht).1]; exact List.cons_ne_nil 1 []

/-- Exact enumeration of `labeledTableaux α r` for all `α` with parts `≥ 1` and all `r ≥ 0`. -/
theorem card_labeledTableaux {α : List ℕ} {r : ℕ} (hpos : ∀ a ∈ α, 1 ≤ a) :
    (labeledTableaux α r).card = ∏ j : Fin α.length, r.choose (α[j] - 1) := by
  induction α with
  | nil => simp
  | cons a as ih =>
    have ha : 1 ≤ a := hpos a List.mem_cons_self
    rw [labeledTableaux_cons, ite_eq_left ha, Finset.card_biUnion]
    · have hsum : ∀ s ∈ (Finset.range r).powersetCard (a - 1),
          ((labeledTableaux as r).image fun t : LabeledTableau ↦
            (⟨s :: t.rows⟩ : LabeledTableau)).card = (labeledTableaux as r).card := fun s _ ↦
        Finset.card_image_of_injective _
          fun t₁ t₂ h ↦ LabeledTableau.ext (List.cons.inj (LabeledTableau.ext_iff.mp h)).2
      rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_range,
        smul_eq_mul, ih fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)]
      exact (Fin.prod_univ_succ fun j : Fin (as.length + 1) ↦ r.choose ((a :: as)[j] - 1)).symm
    · intro s₁ _ s₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro t ht₁ ht₂; simp only [Finset.mem_image] at ht₁ ht₂
      rcases ht₁ with ⟨u₁, _, rfl⟩; rcases ht₂ with ⟨u₂, _, heq⟩
      exact hne (List.cons.inj (LabeledTableau.ext_iff.mp heq)).1.symm

/-- Definitional unfolding of `tableauCons`. -/
theorem tableauCons_def (t : LabeledTableau) (a : ℕ) : tableauCons t a = ⟨{a} :: t.rows⟩ := rfl
/-- The rows of `tableauCons t a` are `{a} :: t.rows`. -/
@[simp] theorem tableauCons_rows (t : LabeledTableau) (a : ℕ) :
    (tableauCons t a).rows = {a} :: t.rows := rfl
/-- The shape of `tableauCons t a` is `compUp t.shape`. -/
@[simp] theorem tableauCons_shape (t : LabeledTableau) (a : ℕ) :
    (tableauCons t a).shape = compUp t.shape := by
  simp only [tableauCons_def, LabeledTableau.shape_def, compUp_def, List.map_cons,
    Finset.card_singleton]
/-- The first label of `tableauCons t a` is `a`. -/
@[simp] theorem tableauCons_firstLabel (t : LabeledTableau) (a : ℕ) :
    (tableauCons t a).firstLabel = a := by
  rw [tableauCons_def, LabeledTableau.firstLabel_def]; simp
/-- Row `0` of `tableauCons t a` is `{a}`. -/
@[simp] theorem tableauCons_rowSet_zero (t : LabeledTableau) (a : ℕ) :
    (tableauCons t a).rowSet 0 = {a} := rfl
/-- Row `i + 1` of `tableauCons t a` is row `i` of `t`. -/
@[simp] theorem tableauCons_rowSet_succ (t : LabeledTableau) (a i : ℕ) :
    (tableauCons t a).rowSet (i + 1) = t.rowSet i := rfl
/-- Row `0` of `tableauCons t a` has size `2`. -/
@[simp] theorem tableauCons_rowSize_zero (t : LabeledTableau) (a : ℕ) :
    (tableauCons t a).rowSize 0 = 2 := by
  rw [tableauCons_def, LabeledTableau.rowSize_def]; simp
/-- Row `i + 1` of `tableauCons t a` has size `t.rowSize i`. -/
@[simp] theorem tableauCons_rowSize_succ (t : LabeledTableau) (a i : ℕ) :
    (tableauCons t a).rowSize (i + 1) = t.rowSize i := rfl
/-- `tableauCons t a` negates the sign of `t`. -/
@[simp] theorem tableauCons_sign (t : LabeledTableau) (a : ℕ) :
    (tableauCons t a).sign = -t.sign := by
  rw [LabeledTableau.sign_def, tableauCons_shape]; exact compSign_compUp t.one_le_mem_shape
/-- Membership characterization for `tableauCons t a` in `labeledTableaux (compUp α) r`. -/
theorem tableauCons_mem_labeledTableaux_iff (t : LabeledTableau) (α : List ℕ) (a r : ℕ) :
    tableauCons t a ∈ labeledTableaux (compUp α) r ↔ t ∈ labeledTableaux α r ∧ a < r := by
  simp only [mem_labeledTableaux_iff, tableauCons_shape, compUp_def, List.cons.injEq, true_and,
    tableauCons_rows]
  exact ⟨fun ⟨hshape, hlt⟩ ↦ ⟨⟨hshape, fun s hs x hx ↦ hlt s (List.mem_cons_of_mem {a} hs) x hx⟩,
    hlt {a} List.mem_cons_self a (Finset.mem_singleton_self a)⟩,
    fun ⟨⟨hshape, hlt⟩, har⟩ ↦ ⟨hshape, fun s hs x hx ↦ (List.mem_cons.mp hs).elim
      (fun h ↦ by subst h; exact (Finset.mem_singleton.mp hx) ▸ har) (hlt s · x hx)⟩⟩

/-- Definitional unfolding of `tableauInsertFirst`. -/
theorem tableauInsertFirst_def (t : LabeledTableau) (a : ℕ) :
    tableauInsertFirst t a =
      match t.rows with | [] => ⟨[]⟩ | s :: rest => ⟨insert a s :: rest⟩ := rfl
/-- `tableauInsertFirst ⟨[]⟩ a = ⟨[]⟩`. -/
@[simp] theorem tableauInsertFirst_nil (a : ℕ) : tableauInsertFirst ⟨[]⟩ a = ⟨[]⟩ := rfl
/-- `tableauInsertFirst ⟨s :: rest⟩ a = ⟨insert a s :: rest⟩`. -/
@[simp] theorem tableauInsertFirst_cons (s : Finset ℕ) (rest : List (Finset ℕ)) (a : ℕ) :
    tableauInsertFirst ⟨s :: rest⟩ a = ⟨insert a s :: rest⟩ := rfl
/-- When `t.rows ≠ []`, `(tableauInsertFirst t a).rows = insert a (t.rowSet 0) :: t.rows.tail`. -/
theorem tableauInsertFirst_rows_of_ne_nil {t : LabeledTableau} (ht : t.rows ≠ []) (a : ℕ) :
    (tableauInsertFirst t a).rows = insert a (t.rowSet 0) :: t.rows.tail := by
  cases t with | mk rs => cases rs with | nil => exact absurd rfl ht | cons _ _ => rfl
/-- When `a ∉ t.rowSet 0`, `(tableauInsertFirst t a).shape = compRight t.shape`. -/
theorem tableauInsertFirst_shape {t : LabeledTableau} {a : ℕ} (ha : a ∉ t.rowSet 0) :
    (tableauInsertFirst t a).shape = compRight t.shape := by
  rcases t with ⟨_ | ⟨s, rest⟩⟩; · rfl
  · simp only [LabeledTableau.rowSet_zero_cons] at ha; simp [Finset.card_insert_of_notMem ha]
/-- When `t.rows ≠ []`, row `0` of `tableauInsertFirst t a` is `insert a (t.rowSet 0)`. -/
@[simp] theorem tableauInsertFirst_rowSet_zero {t : LabeledTableau} (ht : t.rows ≠ []) (a : ℕ) :
    (tableauInsertFirst t a).rowSet 0 = insert a (t.rowSet 0) := by
  cases t with | mk rs => cases rs with | nil => exact absurd rfl ht | cons _ _ => rfl
/-- Row `i + 1` of `tableauInsertFirst t a` equals row `i + 1` of `t`. -/
@[simp] theorem tableauInsertFirst_rowSet_succ (t : LabeledTableau) (a i : ℕ) :
    (tableauInsertFirst t a).rowSet (i + 1) = t.rowSet (i + 1) := by
  rcases t with ⟨_ | ⟨s, rest⟩⟩ <;> rfl
/-- When `t.rows ≠ []` and `a ∉ t.rowSet 0`, row `0` has size `t.rowSize 0 + 1`. -/
@[simp] theorem tableauInsertFirst_rowSize_zero {t : LabeledTableau} (ht : t.rows ≠ []) {a : ℕ}
    (ha : a ∉ t.rowSet 0) : (tableauInsertFirst t a).rowSize 0 = t.rowSize 0 + 1 := by
  rcases t with ⟨_ | ⟨s, rest⟩⟩; · exact absurd rfl ht
  · simp only [LabeledTableau.rowSet_zero_cons] at ha; simp [Finset.card_insert_of_notMem ha]
/-- Row `i + 1` of `tableauInsertFirst t a` has size `t.rowSize (i + 1)`. -/
@[simp] theorem tableauInsertFirst_rowSize_succ (t : LabeledTableau) (a i : ℕ) :
    (tableauInsertFirst t a).rowSize (i + 1) = t.rowSize (i + 1) := by
  rcases t with ⟨_ | ⟨s, rest⟩⟩ <;> rfl
/-- When `t.rows ≠ []` and `a ≤ t.firstLabel ∨ t.rowSet 0 = ∅`,
`(tableauInsertFirst t a).firstLabel = a`. -/
theorem tableauInsertFirst_firstLabel {t : LabeledTableau} (ht : t.rows ≠ []) {a : ℕ}
    (ha : a ≤ t.firstLabel ∨ t.rowSet 0 = ∅) :
    (tableauInsertFirst t a).firstLabel = a := by
  rcases t with ⟨_ | ⟨s, rest⟩⟩; · exact absurd rfl ht
  · simp only [LabeledTableau.rowSet_zero_cons] at ha
    by_cases hs : s.Nonempty
    · have hle : a ≤ s.min' hs := ha.elim
        (fun h ↦ by rw [LabeledTableau.firstLabel_def] at h; simpa [hs] using h)
        (fun h ↦ absurd (h ▸ hs) Finset.not_nonempty_empty)
      rw [tableauInsertFirst_cons, LabeledTableau.firstLabel_def]
      simp [Finset.insert_nonempty, Finset.min'_insert a s hs, min_eq_left hle]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, tableauInsertFirst_cons,
        LabeledTableau.firstLabel_def]
      simp
/-- When `t.rows ≠ []` and `a ∉ t.rowSet 0`, `tableauInsertFirst t a` negates `t.sign`. -/
theorem tableauInsertFirst_sign {t : LabeledTableau} (ht : t.rows ≠ []) {a : ℕ}
    (ha : a ∉ t.rowSet 0) : (tableauInsertFirst t a).sign = -t.sign := by
  rw [LabeledTableau.sign_def, tableauInsertFirst_shape ha]
  exact compSign_compRight t.one_le_mem_shape fun h ↦ ht ((List.map_eq_nil_iff).mp h)
/-- If `t ∈ labeledTableaux α r`, `α ≠ []`, `a ∉ t.rowSet 0`, and `a < r`, then
`tableauInsertFirst t a ∈ labeledTableaux (compRight α) r`. -/
theorem tableauInsertFirst_mem_labeledTableaux {t : LabeledTableau} {α : List ℕ} {r a : ℕ}
    (ht : t ∈ labeledTableaux α r) (hα : α ≠ []) (ha : a ∉ t.rowSet 0) (har : a < r) :
    tableauInsertFirst t a ∈ labeledTableaux (compRight α) r := by
  rcases mem_labeledTableaux_iff.mp ht with ⟨hshape, hlt⟩
  rw [mem_labeledTableaux_iff]; refine ⟨by rw [tableauInsertFirst_shape ha, hshape], ?_⟩
  rcases t with ⟨_ | ⟨s, rest⟩⟩; · exact absurd hshape.symm hα
  · intro q hq x hx; rcases List.mem_cons.mp hq with rfl | hq
    · exact (Finset.mem_insert.mp hx).elim (· ▸ har) (hlt s List.mem_cons_self x)
    · exact hlt q (List.mem_cons_of_mem s hq) x hx

/-- Definitional unfolding of `tableauDiagDown`. -/
theorem tableauDiagDown_def (t : LabeledTableau) :
    tableauDiagDown t =
      match t.rows with
      | [] => ⟨[]⟩
      | s :: rest =>
        if h : 1 < s.card then ⟨s.erase (s.min' (Finset.card_pos.mp (by omega))) :: rest⟩
        else ⟨rest⟩ := rfl
/-- `tableauDiagDown ⟨[]⟩ = ⟨[]⟩`. -/
@[simp] theorem tableauDiagDown_nil : tableauDiagDown ⟨[]⟩ = ⟨[]⟩ := rfl
/-- The shape of `tableauDiagDown t` is `compDiagDown t.shape`. -/
@[simp] theorem tableauDiagDown_shape (t : LabeledTableau) :
    (tableauDiagDown t).shape = compDiagDown t.shape := by
  rcases t with ⟨_ | ⟨s, rest⟩⟩; · rfl
  · simp only [tableauDiagDown_def, LabeledTableau.shape_cons, compDiagDown_cons]
    split_ifs
    · simp [Finset.card_erase_of_mem (Finset.min'_mem s (Finset.card_pos.mp (by omega)))]; omega
    · omega
    · omega
    · rfl
/-- When `2 < t.rowSize 0`, `tableauDiagDown t` removes `t.firstLabel` from row `0`. -/
theorem tableauDiagDown_rows_of_two_lt_rowSize {t : LabeledTableau} (h : 2 < t.rowSize 0) :
    (tableauDiagDown t).rows = (t.rowSet 0).erase t.firstLabel :: t.rows.tail := by
  rcases t with ⟨_ | ⟨s, rest⟩⟩; · simp at h
  · simp only [LabeledTableau.rowSize_zero_cons] at h
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    rw [tableauDiagDown_def]; dsimp only
    rw [dite_eq_left (by omega : 1 < s.card), LabeledTableau.rowSet_zero_cons, List.tail_cons,
      LabeledTableau.firstLabel_cons_of_nonempty s rest hs]
/-- When `t.rows ≠ []` and `t.rowSize 0 ≤ 2`, `tableauDiagDown t` drops row `0`. -/
theorem tableauDiagDown_rows_of_rowSize_le_two {t : LabeledTableau} (ht : t.rows ≠ [])
    (h : t.rowSize 0 ≤ 2) : (tableauDiagDown t).rows = t.rows.tail := by
  rcases t with ⟨_ | ⟨s, rest⟩⟩; · exact absurd rfl ht
  · simp only [LabeledTableau.rowSize_zero_cons] at h
    simp [tableauDiagDown_def, show ¬ 1 < s.card by omega]
/-- When `2 < t.rowSize 0`, `(tableauDiagDown t).rowSet 0 = (t.rowSet 0).erase t.firstLabel`. -/
@[simp] theorem tableauDiagDown_rowSet_zero_of_two_lt_rowSize {t : LabeledTableau}
    (h : 2 < t.rowSize 0) :
    (tableauDiagDown t).rowSet 0 = (t.rowSet 0).erase t.firstLabel := by
  rw [LabeledTableau.rowSet_def, tableauDiagDown_rows_of_two_lt_rowSize h]; rfl
/-- When `2 < t.rowSize 0`, row `i + 1` of `tableauDiagDown t` equals row `i + 1` of `t`. -/
@[simp] theorem tableauDiagDown_rowSet_succ_of_two_lt_rowSize {t : LabeledTableau}
    (h : 2 < t.rowSize 0) (i : ℕ) : (tableauDiagDown t).rowSet (i + 1) = t.rowSet (i + 1) := by
  rcases t with ⟨_ | ⟨s, rest⟩⟩; · simp at h
  · rw [LabeledTableau.rowSet_def, tableauDiagDown_rows_of_two_lt_rowSize h]; rfl
/-- When `t.rows ≠ []` and `t.rowSize 0 ≤ 2`, `(tableauDiagDown t).rowSet i = t.rowSet (i + 1)`. -/
@[simp] theorem tableauDiagDown_rowSet_of_rowSize_le_two {t : LabeledTableau} (ht : t.rows ≠ [])
    (h : t.rowSize 0 ≤ 2) (i : ℕ) : (tableauDiagDown t).rowSet i = t.rowSet (i + 1) := by
  rcases t with ⟨_ | ⟨s, rest⟩⟩; · exact absurd rfl ht
  · rw [LabeledTableau.rowSet_def, tableauDiagDown_rows_of_rowSize_le_two ht h]; rfl
/-- When `2 < t.rowSize 0`, `(tableauDiagDown t).rowSize 0 = t.rowSize 0 - 1`. -/
@[simp] theorem tableauDiagDown_rowSize_zero_of_two_lt_rowSize {t : LabeledTableau}
    (h : 2 < t.rowSize 0) : (tableauDiagDown t).rowSize 0 = t.rowSize 0 - 1 := by
  rcases t with ⟨_ | ⟨s, rest⟩⟩; · simp at h
  · simp only [LabeledTableau.rowSize_zero_cons] at h
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    simp [tableauDiagDown_def, show 1 < s.card by omega,
      Finset.card_erase_of_mem (Finset.min'_mem s hs)]; omega
/-- When `2 < t.rowSize 0`, `(tableauDiagDown t).rowSize (i + 1) = t.rowSize (i + 1)`. -/
@[simp] theorem tableauDiagDown_rowSize_succ_of_two_lt_rowSize {t : LabeledTableau}
    (h : 2 < t.rowSize 0) (i : ℕ) :
    (tableauDiagDown t).rowSize (i + 1) = t.rowSize (i + 1) := by
  rcases t with ⟨_ | ⟨s, rest⟩⟩; · simp at h
  · rw [LabeledTableau.rowSize_def, LabeledTableau.shape_def,
      tableauDiagDown_rows_of_two_lt_rowSize h]; rfl
/-- When `t.rows ≠ []` and `t.rowSize 0 ≤ 2`,
`(tableauDiagDown t).rowSize i = t.rowSize (i + 1)`. -/
@[simp] theorem tableauDiagDown_rowSize_of_rowSize_le_two {t : LabeledTableau} (ht : t.rows ≠ [])
    (h : t.rowSize 0 ≤ 2) (i : ℕ) : (tableauDiagDown t).rowSize i = t.rowSize (i + 1) := by
  rcases t with ⟨_ | ⟨s, rest⟩⟩; · exact absurd rfl ht
  · rw [LabeledTableau.rowSize_def, LabeledTableau.shape_def,
      tableauDiagDown_rows_of_rowSize_le_two ht h]; rfl
/-- When `2 < t.rowSize 0`, removing `t.firstLabel` strictly increases `firstLabel`. -/
theorem firstLabel_lt_tableauDiagDown_firstLabel {t : LabeledTableau} (h : 2 < t.rowSize 0) :
    t.firstLabel < (tableauDiagDown t).firstLabel := by
  have hne_down : ((tableauDiagDown t).rowSet 0).Nonempty := by
    rw [← LabeledTableau.two_le_rowSize_iff,
      tableauDiagDown_rowSize_zero_of_two_lt_rowSize h]; omega
  have hmem := LabeledTableau.firstLabel_mem_rowSet hne_down
  rw [tableauDiagDown_rowSet_zero_of_two_lt_rowSize h, Finset.mem_erase] at hmem
  exact lt_of_le_of_ne (t.firstLabel_le_of_mem_rowSet hmem.2) hmem.1.symm
/-- When `2 ≤ t.rowSize 0`, `tableauDiagDown t` negates `t.sign`. -/
theorem tableauDiagDown_sign {t : LabeledTableau} (h : 2 ≤ t.rowSize 0) :
    (tableauDiagDown t).sign = -t.sign := by
  rcases t with ⟨_ | ⟨s, rest⟩⟩; · simp at h
  · rw [LabeledTableau.sign_def, tableauDiagDown_shape]
    exact compSign_compDiagDown (⟨s :: rest⟩ : LabeledTableau).one_le_mem_shape (by simpa using h)
/-- If `t ∈ labeledTableaux α r`, then `tableauDiagDown t ∈ labeledTableaux (compDiagDown α) r`. -/
theorem tableauDiagDown_mem_labeledTableaux {t : LabeledTableau} {α : List ℕ} {r : ℕ}
    (ht : t ∈ labeledTableaux α r) : tableauDiagDown t ∈ labeledTableaux (compDiagDown α) r := by
  rcases mem_labeledTableaux_iff.mp ht with ⟨hshape, hlt⟩
  rw [mem_labeledTableaux_iff]; refine ⟨by rw [tableauDiagDown_shape, hshape], ?_⟩
  rcases t with ⟨_ | ⟨s, rest⟩⟩; · simp
  · rw [tableauDiagDown_def]; dsimp only
    split_ifs
    · intro q hq x hx; rcases List.mem_cons.mp hq with rfl | hq
      · exact hlt s List.mem_cons_self x (Finset.mem_of_mem_erase hx)
      · exact hlt q (List.mem_cons_of_mem s hq) x hx
    · exact fun q hq x hx ↦ hlt q (List.mem_cons_of_mem s hq) x hx

/-- `tableauDiagDown` is a left inverse to `tableauCons`. -/
@[simp] theorem tableauDiagDown_tableauCons (t : LabeledTableau) (a : ℕ) :
    tableauDiagDown (tableauCons t a) = t := by
  rw [tableauCons_def, tableauDiagDown_def]; simp
/-- When `2 ≤ t.rowSize 0` and `a < t.firstLabel`,
`tableauDiagDown (tableauInsertFirst t a) = t`. -/
theorem tableauDiagDown_tableauInsertFirst {t : LabeledTableau} (hsize : 2 ≤ t.rowSize 0)
    {a : ℕ} (ha : a < t.firstLabel) : tableauDiagDown (tableauInsertFirst t a) = t := by
  rcases t with ⟨_ | ⟨s, rest⟩⟩; · simp at hsize
  · simp only [LabeledTableau.rowSize_zero_cons] at hsize
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    rw [LabeledTableau.firstLabel_cons_of_nonempty s rest hs] at ha
    have hnot_mem : a ∉ s := fun hmem ↦ by have := Finset.min'_le s a hmem; omega
    rw [tableauInsertFirst_cons, tableauDiagDown_def]; dsimp only
    rw [dite_eq_left (by rw [Finset.card_insert_of_notMem hnot_mem]; omega),
      show (insert a s).min' (Finset.insert_nonempty a s) = a by
        rw [Finset.min'_insert a s hs]; exact min_eq_left (by omega),
      Finset.erase_insert hnot_mem]
/-- When `t.rowSize 0 = 2`, `tableauCons (tableauDiagDown t) t.firstLabel = t`. -/
theorem tableauCons_tableauDiagDown {t : LabeledTableau} (hsize : t.rowSize 0 = 2) :
    tableauCons (tableauDiagDown t) t.firstLabel = t := by
  rcases t with ⟨_ | ⟨s, rest⟩⟩; · simp at hsize
  · simp only [LabeledTableau.rowSize_zero_cons] at hsize
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
    rw [LabeledTableau.firstLabel_cons_of_nonempty _ rest (Finset.singleton_nonempty b),
      Finset.min'_singleton, tableauDiagDown_def]
    dsimp only; rw [dite_eq_right (by simp), tableauCons_def]
/-- When `2 < t.rowSize 0`, `tableauInsertFirst (tableauDiagDown t) t.firstLabel = t`. -/
theorem tableauInsertFirst_tableauDiagDown {t : LabeledTableau} (hsize : 2 < t.rowSize 0) :
    tableauInsertFirst (tableauDiagDown t) t.firstLabel = t := by
  rcases t with ⟨_ | ⟨s, rest⟩⟩; · simp at hsize
  · simp only [LabeledTableau.rowSize_zero_cons] at hsize
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    rw [tableauDiagDown_def]; dsimp only
    rw [dite_eq_left (by omega : 1 < s.card), tableauInsertFirst_cons,
      LabeledTableau.firstLabel_cons_of_nonempty s rest hs,
      Finset.insert_erase (Finset.min'_mem s hs)]

/-- Worked witness for `tableauCons exampleTableau 1`. -/
theorem exampleTableau_tableauCons_one :
    tableauCons exampleTableau 1 = ⟨[{1}, {0, 2, 3}, {0, 1, 2, 3}, {1, 3}]⟩ := rfl
/-- Worked witness for `tableauInsertFirst exampleTableau 1`. -/
theorem exampleTableau_tableauInsertFirst_one :
    tableauInsertFirst exampleTableau 1 = ⟨[{0, 1, 2, 3}, {0, 1, 2, 3}, {1, 3}]⟩ := by
  refine LabeledTableau.ext ?_; rw [exampleTableau, tableauInsertFirst_cons]
  rw [show insert 1 ({0, 2, 3} : Finset ℕ) = {0, 1, 2, 3} by decide]
/-- Worked witness for `tableauDiagDown exampleTableau`. -/
theorem exampleTableau_tableauDiagDown :
    tableauDiagDown exampleTableau = ⟨[{2, 3}, {0, 1, 2, 3}, {1, 3}]⟩ := by
  refine LabeledTableau.ext ?_; rw [exampleTableau, tableauDiagDown_def]
  simp [show ({0, 2, 3} : Finset ℕ).min' (by decide) = 0 by decide,
    show ({0, 2, 3} : Finset ℕ).erase 0 = {2, 3} by decide]
/-- Membership witnesses for the worked tableau operations on `exampleTableau`. -/
theorem exampleTableau_ops_mem :
    tableauCons exampleTableau 1 ∈ labeledTableaux [2, 4, 5, 3] 4 ∧
      tableauInsertFirst exampleTableau 1 ∈ labeledTableaux [5, 5, 3] 4 ∧
      tableauDiagDown exampleTableau ∈ labeledTableaux [3, 5, 3] 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [exampleTableau_tableauCons_one, mem_labeledTableaux_iff]; decide
  · rw [exampleTableau_tableauInsertFirst_one, mem_labeledTableaux_iff]; decide
  · rw [exampleTableau_tableauDiagDown, mem_labeledTableaux_iff]; decide

end Papers.arxiv_2506_16463
