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

public import Papers.arxiv_2501_07646.LeftAlignment

import Papers.arxiv_2501_07646.DecreasingConditions

/-!
# Search DAG and Structural Properties

Formalization of the search directed acyclic graph (`searchDAG`), its valid left-aligned vertices
(`ProductSubstructure.IsValidLeftAligned`, `SearchDAGVertex`), de-duplicated aligned candidate
`2`-cells and children (`alignedCellCandidates`, `alignedChildrenFinset`, `searchDAGChildren`),
strict cell-count monotonicity, acyclicity, reachability from the root, and canonical
lexicographic `B`-slot tie-breaking, following
Sections 3.3--3.4 of Manisha Garg and Igor Mineyev, *"On zero-divisors and units in group rings of
torsion-free CAT(0) groups"*, `arXiv:2501.07646v2` under standard Lean axioms.

## Main declarations

- **Instances and valid left-aligned vertices**:
  `Papers.arxiv_2501_07646.ProductSubstructure.instDecidableEq`,
  `Papers.arxiv_2501_07646.ProductSubstructure.instFintype`,
  `Papers.arxiv_2501_07646.ProductSubstructure.IsValidLeftAligned`,
  `Papers.arxiv_2501_07646.ProductSubstructure.isValidLeftAligned_bot`,
  `Papers.arxiv_2501_07646.ProductSubstructure.isEven_of_isSequentiallyLeftAligned`,
  `Papers.arxiv_2501_07646.ProductSubstructure.isValidLeftAligned_addTwoCell_leftAlignCell`.
- **Search DAG definition and children**:
  `Papers.arxiv_2501_07646.SearchDAGVertex`,
  `Papers.arxiv_2501_07646.searchDAGRoot`,
  `Papers.arxiv_2501_07646.searchDAG`,
  `Papers.arxiv_2501_07646.ProductSubstructure.alignedCellCandidates`,
  `Papers.arxiv_2501_07646.ProductSubstructure.alignedChildrenFinset`,
  `Papers.arxiv_2501_07646.searchDAGChildren`.
- **DAG structural properties and tie-breaking**:
  `Papers.arxiv_2501_07646.card_cells_eq_succ_of_searchDAG_adj`,
  `Papers.arxiv_2501_07646.card_cells_of_arrowWalk_searchDAG`,
  `Papers.arxiv_2501_07646.searchDAG_acyclic`,
  `Papers.arxiv_2501_07646.not_transGen_searchDAG_adj_self`,
  `Papers.arxiv_2501_07646.searchDAG_reachable_from_root`,
  `Papers.arxiv_2501_07646.ProductSubstructure.orderedPairOfTwoCell_leftAlignCell_lex_tieBreak`,
  `Papers.arxiv_2501_07646.ProductSubstructure.two_mul_card_cells_le_of_isEven`.

## Source correspondence

- `main.tex` (`arXiv:2501.07646v2`):
  - Section 3.3 (Definition 36, Proposition 37, lines 1192--1253):
    `IsValidLeftAligned`, `SearchDAGVertex`, `searchDAGRoot`, `searchDAG`,
    `alignedCellCandidates`, `alignedChildrenFinset`, `searchDAGChildren`,
    `card_cells_eq_succ_of_searchDAG_adj`, `searchDAG_acyclic`, `searchDAG_reachable_from_root`.
  - Section 3.4 (lines 1255--1280):
    `orderedPairOfTwoCell_leftAlignCell_lex_tieBreak`,
    `orderedPairOfTwoCell_leftAlignCell_of_ge_used`, `two_mul_card_cells_le_of_isEven`.
-/

public section

namespace Papers.arxiv_2501_07646

/-- Proof-irrelevant congruence for `ProductSubstructure.addTwoCell`. -/
lemma addTwoCell_eq_of_eq {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {P : ProductSubstructure A B}
    {C₁ C₂ : Finset (A × B)} (h : C₁ = C₂)
    {hd₁ : ∀ D ∈ P.cells, Disjoint C₁ D} {hd₂ : ∀ D ∈ P.cells, Disjoint C₂ D}
    {h2₁ : IsKCell 2 C₁} {h2₂ : IsKCell 2 C₂} :
    P.addTwoCell C₁ hd₁ h2₁ = P.addTwoCell C₂ hd₂ h2₂ :=
  ProductSubstructure.ext (by simp [h])

namespace ProductSubstructure

section Instances
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Decidable equality on `ProductSubstructure A B` inherited from `cells`. -/
instance instDecidableEq [DecidableEq A] [DecidableEq B] :
    DecidableEq (ProductSubstructure A B) := fun P Q ↦
  decidable_of_iff (P.cells = Q.cells) ⟨ProductSubstructure.ext, fun h ↦ congrArg cells h⟩

/-- Finite type instance on `ProductSubstructure A B` via injection into
`Finset (Finset (A × B))`. -/
noncomputable instance instFintype : Fintype (ProductSubstructure A B) := by
  classical exact Fintype.ofInjective cells fun _ _ h ↦ ProductSubstructure.ext h

end Instances

section ValidLeftAligned
variable {m n : ℕ}

/-- A product substructure on `Fin m × Fin n` is a vertex of the search DAG iff it is valid and
sequentially left-aligned. -/
def IsValidLeftAligned (P : ProductSubstructure (Fin m) (Fin n)) : Prop :=
  P.IsValid ∧ P.IsSequentiallyLeftAligned

/-- Unfolding lemma for `IsValidLeftAligned`. -/
lemma isValidLeftAligned_def (P : ProductSubstructure (Fin m) (Fin n)) :
    P.IsValidLeftAligned = (P.IsValid ∧ P.IsSequentiallyLeftAligned) := by rfl

/-- Characterization of `IsValidLeftAligned`. -/
@[simp, grind =] theorem isValidLeftAligned_iff {P : ProductSubstructure (Fin m) (Fin n)} :
    P.IsValidLeftAligned ↔ P.IsValid ∧ P.IsSequentiallyLeftAligned := by rfl

/-- The empty product substructure `⊥` is valid and sequentially left-aligned. -/
theorem isValidLeftAligned_bot :
    (⊥ : ProductSubstructure (Fin m) (Fin n)).IsValidLeftAligned :=
  ⟨isValid_bot, .bot⟩

/-- Every sequentially left-aligned subpartition consists solely of `2`-cells. -/
theorem isEven_of_isSequentiallyLeftAligned {P : ProductSubstructure (Fin m) (Fin n)}
    (hseq : P.IsSequentiallyLeftAligned) : P.IsEven := by
  induction hseq with
  | bot => intro C hC; simp at hC
  | step _ C _ h2 _ ih =>
    intro D hD; rw [mem_cells_addTwoCell_iff] at hD
    exact hD.elim (fun h ↦ h ▸ h2.2) (ih D)

/-- Extending a valid left-aligned subpartition by a valid left-aligned `2`-cell produces a valid
left-aligned subpartition. -/
theorem isValidLeftAligned_addTwoCell_leftAlignCell
    {P : ProductSubstructure (Fin m) (Fin n)} (hP : P.IsValidLeftAligned)
    {C : Finset (Fin m × Fin n)} (hdisj : ∀ D ∈ P.cells, Disjoint C D) (h2 : IsKCell 2 C)
    (hval : (P.addTwoCell (P.leftAlignCell C h2) (P.disjoint_leftAlignCell hdisj h2)
      (P.isKCell_leftAlignCell h2)).IsValid) :
    (P.addTwoCell (P.leftAlignCell C h2) (P.disjoint_leftAlignCell hdisj h2)
      (P.isKCell_leftAlignCell h2)).IsValidLeftAligned :=
  ⟨hval, .step hP.2 _ _ _ (P.isLeftAlignedCell_leftAlignCell C h2)⟩

end ValidLeftAligned

end ProductSubstructure

section SearchDAGDef

/-- Classical decidability of `ProductSubstructure.IsValidLeftAligned`. -/
noncomputable scoped instance instDecidableIsValidLeftAligned {m n : ℕ}
    (P : ProductSubstructure (Fin m) (Fin n)) : Decidable P.IsValidLeftAligned := by
  classical exact Classical.propDecidable _

/-- Classical decidability of `ProductSubstructure.IsValid`. -/
noncomputable scoped instance instDecidableIsValid {A B : Type*} [Fintype A] [Fintype B]
    (P : ProductSubstructure A B) : Decidable P.IsValid := by
  classical exact Classical.propDecidable _

/-- Vertex type of the search DAG on `Fin m × Fin n`. -/
abbrev SearchDAGVertex (m n : ℕ) :=
  {P : ProductSubstructure (Fin m) (Fin n) // P.IsValidLeftAligned}

/-- Extensionality for `SearchDAGVertex m n`. -/
theorem SearchDAGVertex.ext {m n : ℕ} {u v : SearchDAGVertex m n} (h : u.1 = v.1) : u = v :=
  Subtype.ext h

/-- Root vertex `⊥` of the search DAG on `Fin m × Fin n`. -/
def searchDAGRoot (m n : ℕ) : SearchDAGVertex m n :=
  ⟨⊥, ProductSubstructure.isValidLeftAligned_bot⟩

/-- Underlying product substructure of `searchDAGRoot m n`. -/
lemma searchDAGRoot_val (m n : ℕ) :
    (searchDAGRoot m n).1 = (⊥ : ProductSubstructure (Fin m) (Fin n)) := by rfl

/-- Search directed acyclic graph: `u → v` iff `v` is obtained from `u` by inserting a valid
left-aligned copy `u.leftAlignCell C h2` of some disjoint `2`-cell `C`. -/
def searchDAG (m n : ℕ) : Digraph (SearchDAGVertex m n) where
  Adj u v :=
    ∃ (C : Finset (Fin m × Fin n)) (_ : ∀ D ∈ u.1.cells, Disjoint C D) (h2 : IsKCell 2 C),
      let C' := u.1.leftAlignCell C h2
      (u.1.addTwoCell C' (u.1.disjoint_leftAlignCell ‹_› h2)
        (u.1.isKCell_leftAlignCell h2)).IsValid ∧
        v.1 = u.1.addTwoCell C' (u.1.disjoint_leftAlignCell ‹_› h2)
          (u.1.isKCell_leftAlignCell h2)

/-- Classical decidability of adjacency in `searchDAG m n`. -/
noncomputable scoped instance instDecidableSearchDAGAdj {m n : ℕ}
    (u v : SearchDAGVertex m n) : Decidable ((searchDAG m n).Adj u v) := by
  classical exact Classical.propDecidable _

/-- Unfolding lemma for `(searchDAG m n).Adj`. -/
lemma searchDAG_adj_def {m n : ℕ} (u v : SearchDAGVertex m n) :
    (searchDAG m n).Adj u v =
      (∃ (C : Finset (Fin m × Fin n)) (hdisj : ∀ D ∈ u.1.cells, Disjoint C D)
        (h2 : IsKCell 2 C),
        let C' := u.1.leftAlignCell C h2
        (u.1.addTwoCell C' (u.1.disjoint_leftAlignCell hdisj h2)
          (u.1.isKCell_leftAlignCell h2)).IsValid ∧
          v.1 = u.1.addTwoCell C' (u.1.disjoint_leftAlignCell hdisj h2)
            (u.1.isKCell_leftAlignCell h2)) := by rfl

/-- Adjacency characterization for `searchDAG m n`. -/
@[simp, grind =] theorem searchDAG_adj_iff {m n : ℕ} (u v : SearchDAGVertex m n) :
    (searchDAG m n).Adj u v ↔
      ∃ (C : Finset (Fin m × Fin n)) (hdisj : ∀ D ∈ u.1.cells, Disjoint C D)
        (h2 : IsKCell 2 C),
        let C' := u.1.leftAlignCell C h2
        (u.1.addTwoCell C' (u.1.disjoint_leftAlignCell hdisj h2)
          (u.1.isKCell_leftAlignCell h2)).IsValid ∧
          v.1 = u.1.addTwoCell C' (u.1.disjoint_leftAlignCell hdisj h2)
            (u.1.isKCell_leftAlignCell h2) := by rfl

/-- Simplified characterization of adjacency in `searchDAG m n` using `v.2.1`. -/
theorem searchDAG_adj_iff_eq {m n : ℕ} {u v : SearchDAGVertex m n} :
    (searchDAG m n).Adj u v ↔
      ∃ (C : Finset (Fin m × Fin n)) (hdisj : ∀ D ∈ u.1.cells, Disjoint C D)
        (h2 : IsKCell 2 C),
        v.1 = u.1.addTwoCell (u.1.leftAlignCell C h2) (u.1.disjoint_leftAlignCell hdisj h2)
          (u.1.isKCell_leftAlignCell h2) := by
  rw [searchDAG_adj_iff]
  exact ⟨fun ⟨C, hdisj, h2, _, heq⟩ ↦ ⟨C, hdisj, h2, heq⟩,
    fun ⟨C, hdisj, h2, heq⟩ ↦ ⟨C, hdisj, h2, heq ▸ v.2.1, heq⟩⟩

end SearchDAGDef

namespace ProductSubstructure

section AlignedChildren
variable {m n : ℕ}

/-- De-duplicated finite set of left-aligned candidate `2`-cells disjoint from `P.cells`. -/
noncomputable def alignedCellCandidates (P : ProductSubstructure (Fin m) (Fin n)) :
    Finset (Finset (Fin m × Fin n)) := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin m × Fin n))).filter
    fun C ↦ IsKCell 2 C ∧ ∀ D ∈ P.cells, Disjoint C D).attach.image
    fun ⟨C, hC⟩ ↦ P.leftAlignCell C (Finset.mem_filter.mp hC).2.1

/-- Membership characterization of `alignedCellCandidates P`. -/
@[simp, grind =] theorem mem_alignedCellCandidates_iff
    {P : ProductSubstructure (Fin m) (Fin n)} {C' : Finset (Fin m × Fin n)} :
    C' ∈ P.alignedCellCandidates ↔
      ∃ (C : Finset (Fin m × Fin n)) (_ : ∀ D ∈ P.cells, Disjoint C D) (h2 : IsKCell 2 C),
        C' = P.leftAlignCell C h2 := by
  classical
  rw [alignedCellCandidates, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨C, hC⟩, _, rfl⟩
    have hf := (Finset.mem_filter.mp hC).2; exact ⟨C, hf.2, hf.1, rfl⟩
  · rintro ⟨C, hdisj, h2, rfl⟩
    have hC : C ∈ (Finset.univ : Finset (Finset (Fin m × Fin n))).filter
        (fun C ↦ IsKCell 2 C ∧ ∀ D ∈ P.cells, Disjoint C D) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ C, h2, hdisj⟩
    exact ⟨⟨C, hC⟩, Finset.mem_attach _ _, rfl⟩

/-- Equivalent characterization via `IsLeftAlignedCell`. -/
theorem mem_alignedCellCandidates_iff_isLeftAlignedCell
    {P : ProductSubstructure (Fin m) (Fin n)} {C' : Finset (Fin m × Fin n)} :
    C' ∈ P.alignedCellCandidates ↔ P.IsLeftAlignedCell C' ∧ ∀ D ∈ P.cells, Disjoint C' D := by
  rw [mem_alignedCellCandidates_iff]
  refine ⟨fun ⟨C, hdisj, h2, hCeq⟩ ↦ hCeq ▸ ⟨P.isLeftAlignedCell_leftAlignCell C h2,
      P.disjoint_leftAlignCell hdisj h2⟩, fun ⟨hla, hdisj⟩ ↦ ?_⟩
  obtain ⟨h2, halign⟩ := isLeftAlignedCell_iff.mp hla
  exact ⟨C', hdisj, h2, halign.symm⟩

/-- Every element of `P.alignedCellCandidates` is disjoint from all cells of `P`. -/
theorem disjoint_of_mem_alignedCellCandidates {P : ProductSubstructure (Fin m) (Fin n)}
    {C' : Finset (Fin m × Fin n)} (hC' : C' ∈ P.alignedCellCandidates) :
    ∀ D ∈ P.cells, Disjoint C' D :=
  (mem_alignedCellCandidates_iff_isLeftAlignedCell.mp hC').2

/-- Every element of `P.alignedCellCandidates` is a `2`-cell. -/
theorem isKCell_of_mem_alignedCellCandidates {P : ProductSubstructure (Fin m) (Fin n)}
    {C' : Finset (Fin m × Fin n)} (hC' : C' ∈ P.alignedCellCandidates) :
    IsKCell 2 C' :=
  (isLeftAlignedCell_iff.mp (mem_alignedCellCandidates_iff_isLeftAlignedCell.mp hC').1).1

/-- De-duplicated finite set of valid left-aligned child `ProductSubstructure`s of `P`. -/
noncomputable def alignedChildrenFinset (P : ProductSubstructure (Fin m) (Fin n)) :
    Finset (ProductSubstructure (Fin m) (Fin n)) :=
  (P.alignedCellCandidates.attach.image fun ⟨C', hC'⟩ ↦
    P.addTwoCell C' (P.disjoint_of_mem_alignedCellCandidates hC')
      (P.isKCell_of_mem_alignedCellCandidates hC')).filter ProductSubstructure.IsValid

/-- Unfolding lemma for `alignedChildrenFinset`. -/
lemma alignedChildrenFinset_def (P : ProductSubstructure (Fin m) (Fin n)) :
    P.alignedChildrenFinset =
      (P.alignedCellCandidates.attach.image fun ⟨C', hC'⟩ ↦
        P.addTwoCell C' (P.disjoint_of_mem_alignedCellCandidates hC')
          (P.isKCell_of_mem_alignedCellCandidates hC')).filter
          ProductSubstructure.IsValid := by rfl

/-- Membership characterization of `alignedChildrenFinset P`. -/
@[simp, grind =] theorem mem_alignedChildrenFinset_iff
    {P P' : ProductSubstructure (Fin m) (Fin n)} :
    P' ∈ P.alignedChildrenFinset ↔
      ∃ (C : Finset (Fin m × Fin n)) (hdisj : ∀ D ∈ P.cells, Disjoint C D) (h2 : IsKCell 2 C),
        let C' := P.leftAlignCell C h2
        (P.addTwoCell C' (P.disjoint_leftAlignCell hdisj h2)
          (P.isKCell_leftAlignCell h2)).IsValid ∧
          P' = P.addTwoCell C' (P.disjoint_leftAlignCell hdisj h2)
            (P.isKCell_leftAlignCell h2) := by
  rw [alignedChildrenFinset_def, Finset.mem_filter, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨⟨C', hC'⟩, _, rfl⟩, hval⟩
    obtain ⟨C, hdisj, h2, hCeq⟩ := mem_alignedCellCandidates_iff.mp hC'
    have heq : P.addTwoCell C' (P.disjoint_of_mem_alignedCellCandidates hC')
        (P.isKCell_of_mem_alignedCellCandidates hC') =
        P.addTwoCell (P.leftAlignCell C h2) (P.disjoint_leftAlignCell hdisj h2)
          (P.isKCell_leftAlignCell h2) := addTwoCell_eq_of_eq hCeq
    exact ⟨C, hdisj, h2, heq ▸ hval, heq⟩
  · rintro ⟨C, hdisj, h2, hval, rfl⟩
    have hmem : P.leftAlignCell C h2 ∈ P.alignedCellCandidates :=
      mem_alignedCellCandidates_iff.mpr ⟨C, hdisj, h2, rfl⟩
    have heq : P.addTwoCell (P.leftAlignCell C h2)
        (P.disjoint_of_mem_alignedCellCandidates hmem)
        (P.isKCell_of_mem_alignedCellCandidates hmem) =
        P.addTwoCell (P.leftAlignCell C h2) (P.disjoint_leftAlignCell hdisj h2)
          (P.isKCell_leftAlignCell h2) := addTwoCell_eq_of_eq rfl
    exact ⟨⟨⟨P.leftAlignCell C h2, hmem⟩, Finset.mem_attach _ _, rfl⟩, heq ▸ hval⟩

end AlignedChildren

end ProductSubstructure

section SearchDAGProps

/-- Finite set of out-neighbors of `u` in `searchDAG m n`. -/
noncomputable def searchDAGChildren {m n : ℕ} (u : SearchDAGVertex m n) :
    Finset (SearchDAGVertex m n) :=
  (Finset.univ : Finset (SearchDAGVertex m n)).filter fun v ↦ (searchDAG m n).Adj u v

/-- Unfolding lemma for `searchDAGChildren`. -/
lemma searchDAGChildren_def {m n : ℕ} (u : SearchDAGVertex m n) :
    searchDAGChildren u =
      (Finset.univ : Finset (SearchDAGVertex m n)).filter fun v ↦ (searchDAG m n).Adj u v := by
  rfl

/-- Membership characterization of `searchDAGChildren`. -/
@[simp, grind =] theorem mem_searchDAGChildren_iff {m n : ℕ} {u v : SearchDAGVertex m n} :
    v ∈ searchDAGChildren u ↔ (searchDAG m n).Adj u v := by
  rw [searchDAGChildren_def, Finset.mem_filter]; simp

/-- Along any `searchDAG` edge `u → v`, the number of cells increases by `1`. -/
theorem card_cells_eq_succ_of_searchDAG_adj {m n : ℕ} {u v : SearchDAGVertex m n}
    (hadj : (searchDAG m n).Adj u v) : v.1.cells.card = u.1.cells.card + 1 := by
  obtain ⟨C, hdisj, h2, _, heq⟩ := (searchDAG_adj_iff u v).mp hadj
  have hnot : u.1.leftAlignCell C h2 ∉ u.1.cells := fun hmem ↦ by
    have hbot : u.1.leftAlignCell C h2 = ∅ :=
      disjoint_self.mp (u.1.disjoint_leftAlignCell hdisj h2 _ hmem)
    have hc : (u.1.leftAlignCell C h2).card = 2 := (u.1.isKCell_leftAlignCell h2).2
    rw [hbot, Finset.card_empty] at hc; omega
  rw [heq, ProductSubstructure.cells_addTwoCell, Finset.card_insert_of_notMem hnot]

/-- Along any directed walk `w` in `searchDAG m n` from `u` to `v`,
`v.1.cells.card = u.1.cells.card + w.length`. -/
theorem card_cells_of_arrowWalk_searchDAG {m n : ℕ} {u v : SearchDAGVertex m n}
    (w : TauCeti.ArrowWalk (searchDAG m n).AdjHom u v) :
    v.1.cells.card = u.1.cells.card + w.length := by
  induction w with
  | nil => simp
  | cons p e ih =>
    have hc := card_cells_eq_succ_of_searchDAG_adj e.down
    have hlen : TauCeti.ArrowWalk.length (Q := (searchDAG m n).AdjHom)
        (@Quiver.Path.cons _ ⟨(searchDAG m n).AdjHom⟩ _ _ _ p e) =
      TauCeti.ArrowWalk.length (Q := (searchDAG m n).AdjHom) p + 1 := rfl
    rw [hlen]; omega

/-- Along any reflexive-transitive path in `searchDAG m n`, cell count is nondecreasing. -/
theorem card_cells_le_of_reflTransGen_searchDAG {m n : ℕ} {u v : SearchDAGVertex m n}
    (h : Relation.ReflTransGen (searchDAG m n).Adj u v) :
    u.1.cells.card ≤ v.1.cells.card := by
  obtain ⟨w⟩ := (Digraph.nonempty_arrowWalk_iff_reflTransGen (D := searchDAG m n)).mpr h
  have hc := card_cells_of_arrowWalk_searchDAG w; omega

/-- Any walk of positive length in `searchDAG m n` has distinct endpoints. -/
theorem searchDAG_acyclic {m n : ℕ} {u v : SearchDAGVertex m n}
    (w : TauCeti.ArrowWalk (searchDAG m n).AdjHom u v) (hlen : 0 < w.length) : u ≠ v := by
  intro heq; subst heq; have hc := card_cells_of_arrowWalk_searchDAG w; omega

/-- The search DAG has no directed cycles. -/
theorem not_transGen_searchDAG_adj_self {m n : ℕ} (u : SearchDAGVertex m n) :
    ¬ Relation.TransGen (searchDAG m n).Adj u u := by
  intro h; obtain ⟨v, huv, hvu⟩ := Relation.TransGen.tail'_iff.mp h
  obtain ⟨p⟩ := (Digraph.nonempty_arrowWalk_iff_reflTransGen (D := searchDAG m n)).mpr huv
  have hc := card_cells_of_arrowWalk_searchDAG p
  have hsucc := card_cells_eq_succ_of_searchDAG_adj hvu; omega

/-- No closed directed walk in `searchDAG m n` is a directed cycle. -/
theorem not_arrowWalk_isCycle_searchDAG {m n : ℕ} {u : SearchDAGVertex m n}
    (c : TauCeti.ArrowWalk (searchDAG m n).AdjHom u u) : ¬ c.IsCycle := fun hc ↦
  searchDAG_acyclic c (TauCeti.ArrowWalk.isCycle_def c |>.mp hc).1 rfl

/-- Every vertex of `searchDAG m n` is reachable from `searchDAGRoot m n`. -/
theorem searchDAG_reachable_from_root {m n : ℕ} (v : SearchDAGVertex m n) :
    Relation.ReflTransGen (searchDAG m n).Adj (searchDAGRoot m n) v := by
  rcases v with ⟨P, hval, hseq⟩
  suffices h : ∀ (P : ProductSubstructure (Fin m) (Fin n)) (hseq : P.IsSequentiallyLeftAligned)
      (hval : P.IsValid),
      Relation.ReflTransGen (searchDAG m n).Adj (searchDAGRoot m n) ⟨P, hval, hseq⟩ from
    h P hseq hval
  intro P hseq
  induction hseq with
  | bot => intro _; exact Relation.ReflTransGen.refl
  | @step P₀ hseq₀ C hdisj h2 hla ih =>
    intro hval'
    have hval₀ : P₀.IsValid := hval'.mono (P₀.le_addTwoCell C hdisj h2)
    have hadj : (searchDAG m n).Adj ⟨P₀, hval₀, hseq₀⟩
        ⟨P₀.addTwoCell C hdisj h2, hval', .step hseq₀ C hdisj h2 hla⟩ := by
      rw [searchDAG_adj_iff_eq]
      obtain ⟨_, halign⟩ := ProductSubstructure.isLeftAlignedCell_iff.mp hla
      exact ⟨C, hdisj, h2, addTwoCell_eq_of_eq halign.symm⟩
    exact (ih hval₀).tail hadj

/-- Every vertex of `searchDAG m n` admits a directed `ArrowWalk` from `searchDAGRoot m n`. -/
theorem searchDAG_arrowWalk_from_root {m n : ℕ} (v : SearchDAGVertex m n) :
    Nonempty (TauCeti.ArrowWalk (searchDAG m n).AdjHom (searchDAGRoot m n) v) :=
  (Digraph.nonempty_arrowWalk_iff_reflTransGen (D := searchDAG m n)).mpr
    (searchDAG_reachable_from_root v)

end SearchDAGProps

namespace ProductSubstructure

section TieBreak
variable {m n : ℕ}

/-- Canonical lexicographic `B`-slot tie-break: when both `B`-coordinates of `C` are
`≥ P.usedRightCount`, `leftAlignCell P C h2` orders them as `j_P < j_P + 1`. -/
theorem orderedPairOfTwoCell_leftAlignCell_lex_tieBreak
    (P : ProductSubstructure (Fin m) (Fin n)) (C : Finset (Fin m × Fin n)) (h2 : IsKCell 2 C)
    (hb1 : P.usedRightCount ≤ (orderedPairOfTwoCell C h2).1.2.val)
    (hb2 : P.usedRightCount ≤ (orderedPairOfTwoCell C h2).2.2.val) :
    (orderedPairOfTwoCell (P.leftAlignCell C h2) (P.isKCell_leftAlignCell h2)).1.2 <
      (orderedPairOfTwoCell (P.leftAlignCell C h2) (P.isKCell_leftAlignCell h2)).2.2 := by
  rw [orderedPairOfTwoCell_leftAlignCell]
  have hcan := P.isLeftAlignPerm_leftAlignPerm C h2
  rw [isLeftAlignPerm_def] at hcan
  change (P.leftAlignPermB C h2 (orderedPairOfTwoCell C h2).1.2).val <
    (P.leftAlignPermB C h2 (orderedPairOfTwoCell C h2).2.2).val
  rw [hcan.2.2.2.2.1 hb1, hcan.2.2.2.2.2 hb2,
    ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hb1)]
  omega

/-- When all coordinates of `C` are `≥ usedLeftCount` and `≥ usedRightCount`, the ordered pair of
`P.leftAlignCell C h2` has coordinates `(i_P, j_P)` and `(i_P + 1, j_P + 1)` (0-based). -/
theorem orderedPairOfTwoCell_leftAlignCell_of_ge_used
    (P : ProductSubstructure (Fin m) (Fin n)) (C : Finset (Fin m × Fin n)) (h2 : IsKCell 2 C)
    (hge : ∀ p ∈ C, P.usedLeftCount ≤ p.1.val ∧ P.usedRightCount ≤ p.2.val) :
    let q := orderedPairOfTwoCell (P.leftAlignCell C h2) (P.isKCell_leftAlignCell h2)
    q.1.1.val = P.usedLeftCount ∧ q.1.2.val = P.usedRightCount ∧
      q.2.1.val = P.usedLeftCount + 1 ∧ q.2.2.val = P.usedRightCount + 1 := by
  have h1 := hge _ (orderedPairOfTwoCell_fst_mem C h2)
  have h2' := hge _ (orderedPairOfTwoCell_snd_mem C h2)
  have hcan := P.isLeftAlignPerm_leftAlignPerm C h2
  rw [isLeftAlignPerm_def] at hcan; rw [orderedPairOfTwoCell_leftAlignCell]
  refine ⟨hcan.2.1 h1.1, hcan.2.2.2.2.1 h1.2, ?_, ?_⟩
  · simpa [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h1.1)] using hcan.2.2.1 h2'.1
  · simpa [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h1.2)] using
      hcan.2.2.2.2.2 h2'.2

/-- Every `2`-cell subpartition `P` on `Fin m × Fin n` satisfies `2 * P.cells.card ≤ m * n`. -/
theorem two_mul_card_cells_le_of_isEven {P : ProductSubstructure (Fin m) (Fin n)}
    (heven : P.IsEven) : 2 * P.cells.card ≤ m * n := by
  classical
  have hsum : ∑ C ∈ P.cells, C.card = 2 * P.cells.card := by
    rw [Finset.sum_congr rfl heven, Finset.sum_const, smul_eq_mul, mul_comm]
  have hbi := Finset.card_biUnion (t := id) P.pairwiseDisjoint
  have hle : (P.cells.biUnion id).card ≤ m * n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (P.cells.biUnion id)
  change (P.cells.biUnion id).card = ∑ C ∈ P.cells, C.card at hbi
  omega

end TieBreak

end ProductSubstructure

end Papers.arxiv_2501_07646
