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

public import Papers.arxiv_2501_07646.MiddleLink

/-!
# Equivalence Transport and Permutation Isomorphisms

Order-preserving equivalence transport of product substructures, horizontal graphs, color classes,
orientations, and middle-link simple graphs across bijections `(eA : A ≃ A')` and `(eB : B ≃ B')`,
together with permutation isomorphisms of subpartitions (`SubpartitionIso`), taikos with
per-color direction flips (`TaikoIsoData`, `TaikoIso`), and middle links (`MiddleLinkIsoData`,
`MiddleLinkIso`), following Section 2.7 and Section 3.2 of Manisha Garg and Igor Mineyev,
*"On zero-divisors and units in group rings of torsion-free CAT(0) groups"*, `arXiv:2501.07646v2`
under standard Lean axioms.

## Main declarations

- **Equivalence transport**: `Papers.arxiv_2501_07646.ProductSubstructure.mapEquiv`,
  `Papers.arxiv_2501_07646.ProductSubstructure.undirHorizGraphAIso`,
  `Papers.arxiv_2501_07646.ProductSubstructure.undirHorizGraphBIso`,
  `Papers.arxiv_2501_07646.ProductSubstructure.horizEdgeMapEquiv`,
  `Papers.arxiv_2501_07646.ProductSubstructure.colorMapEquiv`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.mapEquiv`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.middleLinkMapIso`.
- **Subpartition, taiko, and middle-link isomorphisms**:
  `Papers.arxiv_2501_07646.ProductSubstructure.SubpartitionIso`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.TaikoIsoData`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.TaikoIso`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.taikoIso_iff_subpartitionIso`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.MiddleLinkIsoData`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.MiddleLinkIso`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.TaikoIsoData.toMiddleLinkIsoData`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.TaikoIsoData.middleLinkGraphIso`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.TaikoIso.isValid_iff`.

## Source correspondence

- `main.tex` (`arXiv:2501.07646v2`):
  - Section 2.7 (Definitions 17--19, lines 643--741): `mapEquiv`, `SubpartitionIso`,
    `TaikoIsoData`,
    `TaikoIso`, `MiddleLinkIsoData`, `MiddleLinkIso`.
  - Section 3.2 (Lemma 31 and Corollary 34,
    lines 1065--1151): `TaikoIsoData.toMiddleLinkIsoData`, `TaikoIsoData.middleLinkGraphIso`,
    `TaikoIso.middleLinkIso`, `TaikoIso.isValid_iff`, `SubpartitionIso.isValid_iff`.
-/

public section

open scoped ENNReal Sym2

namespace Papers.arxiv_2501_07646

open SimpleGraph

private lemma mem_finsetCongr_iff {α β : Type*} (e : α ≃ β) {s : Finset α} {y : β} :
    y ∈ e.finsetCongr s ↔ e.symm y ∈ s := by
  rw [Equiv.finsetCongr_apply, Finset.mem_map]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
    fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

private lemma apply_mem_finsetCongr_iff {α β : Type*} (e : α ≃ β) {s : Finset α} {x : α} :
    e x ∈ e.finsetCongr s ↔ x ∈ s := by
  rw [mem_finsetCongr_iff, e.symm_apply_apply]

private lemma card_finsetCongr {α β : Type*} (e : α ≃ β) (s : Finset α) :
    (e.finsetCongr s).card = s.card := by
  rw [Equiv.finsetCongr_apply, Finset.card_map]

private lemma isDisjointVertexCell_finsetCongr {A A' B B' : Type*}
    (eA : A ≃ A') (eB : B ≃ B') {C : Finset (A × B)} (hC : IsDisjointVertexCell C) :
    IsDisjointVertexCell ((eA.prodCongr eB).finsetCongr C) := by
  rw [isDisjointVertexCell_iff] at hC ⊢
  intro x hx y hy hne
  rw [mem_finsetCongr_iff] at hx hy
  obtain ⟨h1, h2⟩ := hC hx hy fun h ↦ hne ((eA.prodCongr eB).symm.injective h)
  exact ⟨fun h ↦ h1 (by simp [h]), fun h ↦ h2 (by simp [h])⟩

private lemma isOrientationOf_comap {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Digraph W} (hD : D.IsOrientationOf H) (e : V ≃ W)
    (he : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) :
    (⟨fun u v ↦ D.Adj (e u) (e v)⟩ : Digraph V).IsOrientationOf G := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨by ext u v; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj,
      iff_false, not_and]; exact hD.isOriented.not_adj_symm,
    by
      ext u v; simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj, he]
      exact ⟨fun h ↦ h.elim hD.adj_of_adj fun h' ↦ (hD.adj_of_adj h').symm,
        hD.adj_or_adj_of_adj⟩⟩

namespace ProductSubstructure

section MapEquiv
variable {A A' A'' B B' B'' : Type*}
  [Fintype A] [Fintype A'] [Fintype A''] [Fintype B] [Fintype B'] [Fintype B'']

private def mapCellsRaw (eA : A ≃ A') (eB : B ≃ B') (P : ProductSubstructure A B) :
    ProductSubstructure A' B' where
  cells := ((eA.prodCongr eB).finsetCongr).finsetCongr P.cells
  pairwiseDisjoint X hX Y hY hne := by
    rw [Finset.mem_coe, mem_finsetCongr_iff] at hX hY
    have hdisj : Disjoint (((eA.prodCongr eB).finsetCongr).symm X)
        (((eA.prodCongr eB).finsetCongr).symm Y) := P.pairwiseDisjoint hX hY fun h ↦
      hne (((eA.prodCongr eB).finsetCongr).symm.injective h)
    change Disjoint X Y; rw [Finset.disjoint_left] at hdisj ⊢
    intro z hzX hzY
    have hx : (eA.prodCongr eB).symm z ∈ ((eA.prodCongr eB).finsetCongr).symm X := by
      rw [Equiv.finsetCongr_symm, mem_finsetCongr_iff, Equiv.symm_symm, Equiv.apply_symm_apply]
      exact hzX
    have hy : (eA.prodCongr eB).symm z ∈ ((eA.prodCongr eB).finsetCongr).symm Y := by
      rw [Equiv.finsetCongr_symm, mem_finsetCongr_iff, Equiv.symm_symm, Equiv.apply_symm_apply]
      exact hzY
    exact hdisj hx hy
  nonempty_of_mem C' hC' := by
    rw [mem_finsetCongr_iff] at hC'; obtain ⟨x, hx⟩ := P.nonempty_of_mem hC'
    rw [Equiv.finsetCongr_symm, mem_finsetCongr_iff, Equiv.symm_symm] at hx
    exact ⟨eA.prodCongr eB x, hx⟩
  disjointVertex C' hC' := by
    rw [mem_finsetCongr_iff] at hC'
    simpa using isDisjointVertexCell_finsetCongr eA eB (P.disjointVertex hC')

/-- Order isomorphism transporting product substructures across `(eA : A ≃ A')` and
`(eB : B ≃ B')`. -/
def mapEquiv (eA : A ≃ A') (eB : B ≃ B') :
    ProductSubstructure A B ≃o ProductSubstructure A' B' where
  toFun := mapCellsRaw eA eB
  invFun := mapCellsRaw eA.symm eB.symm
  left_inv P := by
    ext C; simp only [mapCellsRaw, mem_finsetCongr_iff]
    have hC : ((eA.prodCongr eB).finsetCongr).symm
        (((eA.symm.prodCongr eB.symm).finsetCongr).symm C) = C := by
      ext ⟨_, _⟩
      rw [Equiv.finsetCongr_symm, mem_finsetCongr_iff, Equiv.finsetCongr_symm,
        mem_finsetCongr_iff, Equiv.symm_symm, Equiv.symm_symm]
      simp
    rw [hC]
  right_inv P' := by
    ext C'; simp only [mapCellsRaw, mem_finsetCongr_iff]
    have hC' : ((eA.symm.prodCongr eB.symm).finsetCongr).symm
        (((eA.prodCongr eB).finsetCongr).symm C') = C' := by
      ext ⟨_, _⟩
      rw [Equiv.finsetCongr_symm, mem_finsetCongr_iff, Equiv.finsetCongr_symm,
        mem_finsetCongr_iff, Equiv.symm_symm, Equiv.symm_symm]
      simp
    rw [hC']
  map_rel_iff' {P₁ P₂} := by
    simp only [Equiv.coe_fn_mk, le_iff_cells_subset, mapCellsRaw, Finset.subset_iff]
    refine ⟨fun h C hC ↦ ?_, fun h C' hC' ↦ ?_⟩
    · have h' := @h ((eA.prodCongr eB).finsetCongr C)
      simp only [apply_mem_finsetCongr_iff] at h'; exact h' hC
    · rw [mem_finsetCongr_iff] at hC' ⊢; exact h hC'

lemma cells_mapEquiv_def (eA : A ≃ A') (eB : B ≃ B') (P : ProductSubstructure A B) :
    (P.mapEquiv eA eB).cells = ((eA.prodCongr eB).finsetCongr).finsetCongr P.cells := by rfl

@[simp, grind =] theorem cells_mapEquiv (eA : A ≃ A') (eB : B ≃ B')
    (P : ProductSubstructure A B) :
    (P.mapEquiv eA eB).cells = ((eA.prodCongr eB).finsetCongr).finsetCongr P.cells := by rfl

@[grind =] theorem mem_cells_mapEquiv_iff (eA : A ≃ A') (eB : B ≃ B')
    {P : ProductSubstructure A B} {C' : Finset (A' × B')} :
    C' ∈ (P.mapEquiv eA eB).cells ↔ (eA.symm.prodCongr eB.symm).finsetCongr C' ∈ P.cells := by
  rw [cells_mapEquiv, mem_finsetCongr_iff, Equiv.finsetCongr_symm]; rfl

theorem finsetCongr_mem_cells_mapEquiv_iff (eA : A ≃ A') (eB : B ≃ B')
    {P : ProductSubstructure A B} {C : Finset (A × B)} :
    (eA.prodCongr eB).finsetCongr C ∈ (P.mapEquiv eA eB).cells ↔ C ∈ P.cells := by
  rw [cells_mapEquiv, apply_mem_finsetCongr_iff]

@[simp] theorem mapEquiv_refl :
    mapEquiv (Equiv.refl A) (Equiv.refl B) = OrderIso.refl (ProductSubstructure A B) := by
  ext P C; rw [mem_cells_mapEquiv_iff]
  have hC : ((Equiv.refl A).symm.prodCongr (Equiv.refl B).symm).finsetCongr C = C := by
    ext ⟨_, _⟩; simp
  rw [hC]; rfl

theorem mapEquiv_refl_apply (P : ProductSubstructure A B) :
    P.mapEquiv (Equiv.refl A) (Equiv.refl B) = P := by
  rw [mapEquiv_refl]; exact OrderIso.refl_apply P

@[simp] theorem mapEquiv_symm (eA : A ≃ A') (eB : B ≃ B') :
    (mapEquiv eA eB).symm = mapEquiv eA.symm eB.symm := by rfl

theorem mapEquiv_symm_apply (eA : A ≃ A') (eB : B ≃ B') (P : ProductSubstructure A B) :
    (P.mapEquiv eA eB).mapEquiv eA.symm eB.symm = P := (mapEquiv eA eB).left_inv P

@[simp] theorem mapEquiv_mapEquiv (eA : A ≃ A') (eB : B ≃ B') (eA' : A' ≃ A'') (eB' : B' ≃ B'')
    (P : ProductSubstructure A B) :
    (P.mapEquiv eA eB).mapEquiv eA' eB' = P.mapEquiv (eA.trans eA') (eB.trans eB') := by
  ext C''; simp only [mem_cells_mapEquiv_iff]
  have hC : (eA.symm.prodCongr eB.symm).finsetCongr
      ((eA'.symm.prodCongr eB'.symm).finsetCongr C'') =
      ((eA.trans eA').symm.prodCongr (eB.trans eB').symm).finsetCongr C'' := by
    ext ⟨_, _⟩; simp
  rw [hC]

@[simp] theorem mapEquiv_trans (eA : A ≃ A') (eB : B ≃ B') (eA' : A' ≃ A'') (eB' : B' ≃ B'') :
    (mapEquiv eA eB).trans (mapEquiv eA' eB') = mapEquiv (eA.trans eA') (eB.trans eB') := by
  ext P C''; simp

theorem mapEquiv_bot (eA : A ≃ A') (eB : B ≃ B') :
    (⊥ : ProductSubstructure A B).mapEquiv eA eB = ⊥ := (mapEquiv eA eB).map_bot

theorem card_cells_mapEquiv (eA : A ≃ A') (eB : B ≃ B') (P : ProductSubstructure A B) :
    (P.mapEquiv eA eB).cells.card = P.cells.card := by rw [cells_mapEquiv, card_finsetCongr]

@[grind =] theorem mem_vertEdges_mapEquiv_iff (eA : A ≃ A') (eB : B ≃ B')
    {P : ProductSubstructure A B} {e' : A' × B'} :
    e' ∈ (P.mapEquiv eA eB).vertEdges ↔ (eA.symm e'.1, eB.symm e'.2) ∈ P.vertEdges := by
  simp only [mem_vertEdges_iff]
  refine ⟨fun ⟨C', hC', he'⟩ ↦ ⟨(eA.symm.prodCongr eB.symm).finsetCongr C',
      (mem_cells_mapEquiv_iff eA eB).mp hC', by rw [mem_finsetCongr_iff]; simpa using he'⟩,
    fun ⟨C, hC, he⟩ ↦ ⟨(eA.prodCongr eB).finsetCongr C,
      (finsetCongr_mem_cells_mapEquiv_iff eA eB).mpr hC, by rw [mem_finsetCongr_iff]; exact he⟩⟩

@[simp] theorem vertEdges_mapEquiv (eA : A ≃ A') (eB : B ≃ B') (P : ProductSubstructure A B) :
    (P.mapEquiv eA eB).vertEdges = (eA.prodCongr eB) '' P.vertEdges := by
  ext ⟨a', b'⟩
  simp only [mem_vertEdges_mapEquiv_iff, Set.mem_image, Prod.exists, Equiv.prodCongr_apply]
  exact ⟨fun h ↦ ⟨eA.symm a', eB.symm b', h,
      Prod.ext (eA.apply_symm_apply a') (eB.apply_symm_apply b')⟩,
    by rintro ⟨a, b, h, heq⟩; cases heq; simpa using h⟩

private lemma undirHorizGraphA_adj_mapEquiv_imp (eA : A ≃ A') (eB : B ≃ B')
    {P : ProductSubstructure A B} {a₁ a₂ : A} (h : P.undirHorizGraphA.Adj a₁ a₂) :
    (P.mapEquiv eA eB).undirHorizGraphA.Adj (eA a₁) (eA a₂) := by
  obtain ⟨b₁, b₂, C, hC, hc, h1, h2, hne⟩ := h
  exact ⟨eB b₁, eB b₂, (eA.prodCongr eB).finsetCongr C,
    (finsetCongr_mem_cells_mapEquiv_iff eA eB).mpr hC, (card_finsetCongr _ C).trans hc,
    (apply_mem_finsetCongr_iff (eA.prodCongr eB) (x := (a₁, b₁))).mpr h1,
    (apply_mem_finsetCongr_iff (eA.prodCongr eB) (x := (a₂, b₂))).mpr h2,
    fun heq ↦ hne ((eA.prodCongr eB).injective heq)⟩

private lemma undirHorizGraphB_adj_mapEquiv_imp (eA : A ≃ A') (eB : B ≃ B')
    {P : ProductSubstructure A B} {b₁ b₂ : B} (h : P.undirHorizGraphB.Adj b₁ b₂) :
    (P.mapEquiv eA eB).undirHorizGraphB.Adj (eB b₁) (eB b₂) := by
  obtain ⟨a₁, a₂, C, hC, hc, h1, h2, hne⟩ := h
  exact ⟨eA a₁, eA a₂, (eA.prodCongr eB).finsetCongr C,
    (finsetCongr_mem_cells_mapEquiv_iff eA eB).mpr hC, (card_finsetCongr _ C).trans hc,
    (apply_mem_finsetCongr_iff (eA.prodCongr eB) (x := (a₁, b₁))).mpr h1,
    (apply_mem_finsetCongr_iff (eA.prodCongr eB) (x := (a₂, b₂))).mpr h2,
    fun heq ↦ hne ((eA.prodCongr eB).injective heq)⟩

theorem undirHorizGraphA_mapEquiv_apply_adj (eA : A ≃ A') (eB : B ≃ B')
    (P : ProductSubstructure A B) (a₁ a₂ : A) :
    (P.mapEquiv eA eB).undirHorizGraphA.Adj (eA a₁) (eA a₂) ↔ P.undirHorizGraphA.Adj a₁ a₂ :=
  ⟨fun h ↦ by simpa using undirHorizGraphA_adj_mapEquiv_imp eA.symm eB.symm h,
   undirHorizGraphA_adj_mapEquiv_imp eA eB⟩

theorem undirHorizGraphA_mapEquiv_adj (eA : A ≃ A') (eB : B ≃ B')
    (P : ProductSubstructure A B) (a₁' a₂' : A') :
    (P.mapEquiv eA eB).undirHorizGraphA.Adj a₁' a₂' ↔
      P.undirHorizGraphA.Adj (eA.symm a₁') (eA.symm a₂') := by
  conv_lhs => rw [← eA.apply_symm_apply a₁', ← eA.apply_symm_apply a₂']
  exact undirHorizGraphA_mapEquiv_apply_adj eA eB P _ _

theorem undirHorizGraphB_mapEquiv_apply_adj (eA : A ≃ A') (eB : B ≃ B')
    (P : ProductSubstructure A B) (b₁ b₂ : B) :
    (P.mapEquiv eA eB).undirHorizGraphB.Adj (eB b₁) (eB b₂) ↔ P.undirHorizGraphB.Adj b₁ b₂ :=
  ⟨fun h ↦ by simpa using undirHorizGraphB_adj_mapEquiv_imp eA.symm eB.symm h,
   undirHorizGraphB_adj_mapEquiv_imp eA eB⟩

theorem undirHorizGraphB_mapEquiv_adj (eA : A ≃ A') (eB : B ≃ B')
    (P : ProductSubstructure A B) (b₁' b₂' : B') :
    (P.mapEquiv eA eB).undirHorizGraphB.Adj b₁' b₂' ↔
      P.undirHorizGraphB.Adj (eB.symm b₁') (eB.symm b₂') := by
  conv_lhs => rw [← eB.apply_symm_apply b₁', ← eB.apply_symm_apply b₂']
  exact undirHorizGraphB_mapEquiv_apply_adj eA eB P _ _

/-- Graph isomorphism on undirected horizontal `A`-graphs induced by `(eA, eB)`. -/
def undirHorizGraphAIso (eA : A ≃ A') (eB : B ≃ B') (P : ProductSubstructure A B) :
    P.undirHorizGraphA ≃g (P.mapEquiv eA eB).undirHorizGraphA where
  toEquiv := eA; map_rel_iff' := undirHorizGraphA_mapEquiv_apply_adj eA eB P _ _

lemma undirHorizGraphAIso_def (eA : A ≃ A') (eB : B ≃ B') (P : ProductSubstructure A B) :
    P.undirHorizGraphAIso eA eB = ⟨eA, undirHorizGraphA_mapEquiv_apply_adj eA eB P _ _⟩ := by rfl

@[simp, grind =] theorem undirHorizGraphAIso_apply (eA : A ≃ A') (eB : B ≃ B')
    (P : ProductSubstructure A B) (a : A) : P.undirHorizGraphAIso eA eB a = eA a := by rfl

/-- Graph isomorphism on undirected horizontal `B`-graphs induced by `(eA, eB)`. -/
def undirHorizGraphBIso (eA : A ≃ A') (eB : B ≃ B') (P : ProductSubstructure A B) :
    P.undirHorizGraphB ≃g (P.mapEquiv eA eB).undirHorizGraphB where
  toEquiv := eB; map_rel_iff' := undirHorizGraphB_mapEquiv_apply_adj eA eB P _ _

lemma undirHorizGraphBIso_def (eA : A ≃ A') (eB : B ≃ B') (P : ProductSubstructure A B) :
    P.undirHorizGraphBIso eA eB = ⟨eB, undirHorizGraphB_mapEquiv_apply_adj eA eB P _ _⟩ := by rfl

@[simp, grind =] theorem undirHorizGraphBIso_apply (eA : A ≃ A') (eB : B ≃ B')
    (P : ProductSubstructure A B) (b : B) : P.undirHorizGraphBIso eA eB b = eB b := by rfl

/-- Transport of horizontal `A`-edges under `mapEquiv`. -/
theorem mem_edgeSet_mapEquivA (eA : A ≃ A') (eB : B ≃ B') {P : ProductSubstructure A B}
    {e : Sym2 A} (he : e ∈ P.undirHorizGraphA.edgeSet) :
    Sym2.map eA e ∈ (P.mapEquiv eA eB).undirHorizGraphA.edgeSet := by
  induction e using Sym2.ind with | h a₁ a₂ =>
  exact (undirHorizGraphA_mapEquiv_apply_adj eA eB P a₁ a₂).mpr he

private lemma mem_edgeSet_unmapA (eA : A ≃ A') (eB : B ≃ B') {P : ProductSubstructure A B}
    {e' : Sym2 A'} (he' : e' ∈ (P.mapEquiv eA eB).undirHorizGraphA.edgeSet) :
    Sym2.map eA.symm e' ∈ P.undirHorizGraphA.edgeSet := by
  induction e' using Sym2.ind with | h a₁' a₂' =>
  exact (undirHorizGraphA_mapEquiv_adj eA eB P a₁' a₂').mp he'

/-- Transport of horizontal `B`-edges under `mapEquiv`. -/
theorem mem_edgeSet_mapEquivB (eA : A ≃ A') (eB : B ≃ B') {P : ProductSubstructure A B}
    {e : Sym2 B} (he : e ∈ P.undirHorizGraphB.edgeSet) :
    Sym2.map eB e ∈ (P.mapEquiv eA eB).undirHorizGraphB.edgeSet := by
  induction e using Sym2.ind with | h b₁ b₂ =>
  exact (undirHorizGraphB_mapEquiv_apply_adj eA eB P b₁ b₂).mpr he

private lemma mem_edgeSet_unmapB (eA : A ≃ A') (eB : B ≃ B') {P : ProductSubstructure A B}
    {e' : Sym2 B'} (he' : e' ∈ (P.mapEquiv eA eB).undirHorizGraphB.edgeSet) :
    Sym2.map eB.symm e' ∈ P.undirHorizGraphB.edgeSet := by
  induction e' using Sym2.ind with | h b₁' b₂' =>
  exact (undirHorizGraphB_mapEquiv_adj eA eB P b₁' b₂').mp he'

/-- Bijection between horizontal edge sets `P.HorizEdge` and `(P.mapEquiv eA eB).HorizEdge`. -/
def horizEdgeMapEquiv (eA : A ≃ A') (eB : B ≃ B') (P : ProductSubstructure A B) :
    P.HorizEdge ≃ (P.mapEquiv eA eB).HorizEdge where
  toFun
    | Sum.inl ⟨e, he⟩ => Sum.inl ⟨Sym2.map eA e, mem_edgeSet_mapEquivA eA eB he⟩
    | Sum.inr ⟨e, he⟩ => Sum.inr ⟨Sym2.map eB e, mem_edgeSet_mapEquivB eA eB he⟩
  invFun
    | Sum.inl ⟨e', he'⟩ => Sum.inl ⟨Sym2.map eA.symm e', mem_edgeSet_unmapA eA eB he'⟩
    | Sum.inr ⟨e', he'⟩ => Sum.inr ⟨Sym2.map eB.symm e', mem_edgeSet_unmapB eA eB he'⟩
  left_inv := by rintro (⟨e, he⟩ | ⟨e, he⟩) <;> simp [Sym2.map_map]
  right_inv := by rintro (⟨e', he'⟩ | ⟨e', he'⟩) <;> simp [Sym2.map_map]

lemma horizEdgeMapEquiv_def (eA : A ≃ A') (eB : B ≃ B') (P : ProductSubstructure A B)
    (e : P.HorizEdge) :
    P.horizEdgeMapEquiv eA eB e = match e with
      | Sum.inl ⟨x, hx⟩ => Sum.inl ⟨Sym2.map eA x, mem_edgeSet_mapEquivA eA eB hx⟩
      | Sum.inr ⟨y, hy⟩ => Sum.inr ⟨Sym2.map eB y, mem_edgeSet_mapEquivB eA eB hy⟩ := by rfl

@[simp, grind =] theorem horizEdgeMapEquiv_inl (eA : A ≃ A') (eB : B ≃ B')
    (P : ProductSubstructure A B) (e : Sym2 A) (he : e ∈ P.undirHorizGraphA.edgeSet) :
    P.horizEdgeMapEquiv eA eB (Sum.inl ⟨e, he⟩) =
      Sum.inl ⟨Sym2.map eA e, mem_edgeSet_mapEquivA eA eB he⟩ := by rfl

@[simp, grind =] theorem horizEdgeMapEquiv_inr (eA : A ≃ A') (eB : B ≃ B')
    (P : ProductSubstructure A B) (e : Sym2 B) (he : e ∈ P.undirHorizGraphB.edgeSet) :
    P.horizEdgeMapEquiv eA eB (Sum.inr ⟨e, he⟩) =
      Sum.inr ⟨Sym2.map eB e, mem_edgeSet_mapEquivB eA eB he⟩ := by rfl

private lemma cellLinked_horizEdgeMapEquiv_imp (eA : A ≃ A') (eB : B ≃ B')
    {P : ProductSubstructure A B} {e₁ e₂ : P.HorizEdge} (h : P.CellLinked e₁ e₂) :
    (P.mapEquiv eA eB).CellLinked (P.horizEdgeMapEquiv eA eB e₁)
      (P.horizEdgeMapEquiv eA eB e₂) := by
  rw [cellLinked_def] at h ⊢
  rcases h with ⟨a, a', b, b', C, hC, hc, h1, h2, hne, rfl, rfl⟩ |
      ⟨a, a', b, b', C, hC, hc, h1, h2, hne, rfl, rfl⟩
  · exact .inl ⟨eA a, eA a', eB b, eB b', (eA.prodCongr eB).finsetCongr C,
      (finsetCongr_mem_cells_mapEquiv_iff eA eB).mpr hC, (card_finsetCongr _ C).trans hc,
      (apply_mem_finsetCongr_iff _ (x := (a, b))).mpr h1,
      (apply_mem_finsetCongr_iff _ (x := (a', b'))).mpr h2,
      fun heq ↦ hne ((eA.prodCongr eB).injective heq), rfl, rfl⟩
  · exact .inr ⟨eA a, eA a', eB b, eB b', (eA.prodCongr eB).finsetCongr C,
      (finsetCongr_mem_cells_mapEquiv_iff eA eB).mpr hC, (card_finsetCongr _ C).trans hc,
      (apply_mem_finsetCongr_iff _ (x := (a, b))).mpr h1,
      (apply_mem_finsetCongr_iff _ (x := (a', b'))).mpr h2,
      fun heq ↦ hne ((eA.prodCongr eB).injective heq), rfl, rfl⟩

private lemma cellLinked_horizEdgeMapEquiv_symm_imp (eA : A ≃ A') (eB : B ≃ B')
    {P : ProductSubstructure A B} {e₁' e₂' : (P.mapEquiv eA eB).HorizEdge}
    (h : (P.mapEquiv eA eB).CellLinked e₁' e₂') :
    P.CellLinked ((P.horizEdgeMapEquiv eA eB).symm e₁')
      ((P.horizEdgeMapEquiv eA eB).symm e₂') := by
  rw [cellLinked_def] at h ⊢
  rcases h with ⟨a', a'', b', b'', C', hC', hc', h1', h2', hne', rfl, rfl⟩ |
      ⟨a', a'', b', b'', C', hC', hc', h1', h2', hne', rfl, rfl⟩
  · exact .inl ⟨eA.symm a', eA.symm a'', eB.symm b', eB.symm b'',
      (eA.symm.prodCongr eB.symm).finsetCongr C', (mem_cells_mapEquiv_iff eA eB).mp hC',
      (card_finsetCongr _ C').trans hc', by rw [mem_finsetCongr_iff]; simpa using h1',
      by rw [mem_finsetCongr_iff]; simpa using h2',
      fun heq ↦ hne' ((eA.symm.prodCongr eB.symm).injective heq), rfl, rfl⟩
  · exact .inr ⟨eA.symm a', eA.symm a'', eB.symm b', eB.symm b'',
      (eA.symm.prodCongr eB.symm).finsetCongr C', (mem_cells_mapEquiv_iff eA eB).mp hC',
      (card_finsetCongr _ C').trans hc', by rw [mem_finsetCongr_iff]; simpa using h1',
      by rw [mem_finsetCongr_iff]; simpa using h2',
      fun heq ↦ hne' ((eA.symm.prodCongr eB.symm).injective heq), rfl, rfl⟩

/-- Equivalence of horizontal edge-linking across `horizEdgeMapEquiv`. -/
@[simp] theorem cellLinked_horizEdgeMapEquiv_iff (eA : A ≃ A') (eB : B ≃ B')
    (P : ProductSubstructure A B) (e₁ e₂ : P.HorizEdge) :
    (P.mapEquiv eA eB).CellLinked (P.horizEdgeMapEquiv eA eB e₁)
      (P.horizEdgeMapEquiv eA eB e₂) ↔ P.CellLinked e₁ e₂ :=
  ⟨fun h ↦ by simpa using cellLinked_horizEdgeMapEquiv_symm_imp eA eB h,
   cellLinked_horizEdgeMapEquiv_imp eA eB⟩

private lemma eqvGen_horizEdgeMapEquiv {P : ProductSubstructure A B} (eA : A ≃ A') (eB : B ≃ B')
    {e₁ e₂ : P.HorizEdge} (h : Relation.EqvGen P.CellLinked e₁ e₂) :
    Relation.EqvGen (P.mapEquiv eA eB).CellLinked (P.horizEdgeMapEquiv eA eB e₁)
      (P.horizEdgeMapEquiv eA eB e₂) := by
  induction h with
  | rel _ _ hr => exact .rel _ _ (cellLinked_horizEdgeMapEquiv_imp eA eB hr)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

private lemma eqvGen_horizEdgeMapEquiv_symm {P : ProductSubstructure A B} (eA : A ≃ A')
    (eB : B ≃ B') {e₁' e₂' : (P.mapEquiv eA eB).HorizEdge}
    (h : Relation.EqvGen (P.mapEquiv eA eB).CellLinked e₁' e₂') :
    Relation.EqvGen P.CellLinked ((P.horizEdgeMapEquiv eA eB).symm e₁')
      ((P.horizEdgeMapEquiv eA eB).symm e₂') := by
  induction h with
  | rel _ _ hr => exact .rel _ _ (cellLinked_horizEdgeMapEquiv_symm_imp eA eB hr)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- Bijection between horizontal color sets `P.Color` and `(P.mapEquiv eA eB).Color`. -/
def colorMapEquiv (eA : A ≃ A') (eB : B ≃ B') (P : ProductSubstructure A B) :
    P.Color ≃ (P.mapEquiv eA eB).Color where
  toFun := Quotient.lift (fun e ↦ (P.mapEquiv eA eB).colorMap (P.horizEdgeMapEquiv eA eB e))
    fun _ _ h ↦ Quotient.sound (eqvGen_horizEdgeMapEquiv eA eB h)
  invFun := Quotient.lift (fun e' ↦ P.colorMap ((P.horizEdgeMapEquiv eA eB).symm e'))
    fun _ _ h ↦ Quotient.sound (eqvGen_horizEdgeMapEquiv_symm eA eB h)
  left_inv c := by induction c using Quotient.ind with | _ e => exact congrArg P.colorMap (by simp)
  right_inv c' := by
    induction c' using Quotient.ind with | _ e' =>
    exact congrArg (P.mapEquiv eA eB).colorMap (by simp)

lemma colorMapEquiv_colorMap_def (eA : A ≃ A') (eB : B ≃ B') (P : ProductSubstructure A B)
    (e : P.HorizEdge) :
    P.colorMapEquiv eA eB (P.colorMap e) =
      (P.mapEquiv eA eB).colorMap (P.horizEdgeMapEquiv eA eB e) := by rfl

@[simp, grind =] theorem colorMapEquiv_colorMap (eA : A ≃ A') (eB : B ≃ B')
    (P : ProductSubstructure A B) (e : P.HorizEdge) :
    P.colorMapEquiv eA eB (P.colorMap e) =
      (P.mapEquiv eA eB).colorMap (P.horizEdgeMapEquiv eA eB e) := by rfl

/-- Evaluation of `colorMapEquiv` on an `A`-edge `s(a₁, a₂)`. -/
theorem colorMapEquiv_colorMap_inl (eA : A ≃ A') (eB : B ≃ B')
    (P : ProductSubstructure A B) {a₁ a₂ : A} (h : P.undirHorizGraphA.Adj a₁ a₂) :
    P.colorMapEquiv eA eB (P.colorMap (Sum.inl ⟨s(a₁, a₂), h⟩)) =
      (P.mapEquiv eA eB).colorMap
        (Sum.inl ⟨s(eA a₁, eA a₂), (P.undirHorizGraphA_mapEquiv_apply_adj eA eB a₁ a₂).mpr h⟩) := by
  have he : s(a₁, a₂) ∈ P.undirHorizGraphA.edgeSet := by simpa using h
  change P.colorMapEquiv eA eB (P.colorMap (Sum.inl ⟨s(a₁, a₂), he⟩)) = _
  rw [colorMapEquiv_colorMap_def, horizEdgeMapEquiv_inl]
  exact congrArg ((P.mapEquiv eA eB).colorMap ∘ Sum.inl)
    (Subtype.ext (Sym2.map_mk eA a₁ a₂))

/-- Evaluation of `colorMapEquiv` on a `B`-edge `s(b₁, b₂)`. -/
theorem colorMapEquiv_colorMap_inr (eA : A ≃ A') (eB : B ≃ B')
    (P : ProductSubstructure A B) {b₁ b₂ : B} (h : P.undirHorizGraphB.Adj b₁ b₂) :
    P.colorMapEquiv eA eB (P.colorMap (Sum.inr ⟨s(b₁, b₂), h⟩)) =
      (P.mapEquiv eA eB).colorMap
        (Sum.inr ⟨s(eB b₁, eB b₂), (P.undirHorizGraphB_mapEquiv_apply_adj eA eB b₁ b₂).mpr h⟩) := by
  have he : s(b₁, b₂) ∈ P.undirHorizGraphB.edgeSet := by simpa using h
  change P.colorMapEquiv eA eB (P.colorMap (Sum.inr ⟨s(b₁, b₂), he⟩)) = _
  rw [colorMapEquiv_colorMap_def, horizEdgeMapEquiv_inr]
  exact congrArg ((P.mapEquiv eA eB).colorMap ∘ Sum.inr)
    (Subtype.ext (Sym2.map_mk eB b₁ b₂))

@[simp, grind =] theorem colorMapEquiv_symm_colorMap (eA : A ≃ A') (eB : B ≃ B')
    (P : ProductSubstructure A B) (e' : (P.mapEquiv eA eB).HorizEdge) :
    (P.colorMapEquiv eA eB).symm ((P.mapEquiv eA eB).colorMap e') =
      P.colorMap ((P.horizEdgeMapEquiv eA eB).symm e') := by rfl

@[simp] theorem numColors_mapEquiv (eA : A ≃ A') (eB : B ≃ B') (P : ProductSubstructure A B) :
    (P.mapEquiv eA eB).numColors = P.numColors := by
  rw [numColors_def, numColors_def]; exact Fintype.card_congr (P.colorMapEquiv eA eB).symm

/-- Transport an orientation of `P` across `(eA : A ≃ A')` and `(eB : B ≃ B')`. -/
def Orientation.mapEquiv (eA : A ≃ A') (eB : B ≃ B') {P : ProductSubstructure A B}
    (O : P.Orientation) : (P.mapEquiv eA eB).Orientation where
  horizA := ⟨fun a₁' a₂' ↦ O.horizA.Adj (eA.symm a₁') (eA.symm a₂')⟩
  horizB := ⟨fun b₁' b₂' ↦ O.horizB.Adj (eB.symm b₁') (eB.symm b₂')⟩
  isOrientationA := isOrientationOf_comap O.isOrientationA eA.symm
    (P.undirHorizGraphA_mapEquiv_adj eA eB)
  isOrientationB := isOrientationOf_comap O.isOrientationB eB.symm
    (P.undirHorizGraphB_mapEquiv_adj eA eB)
  compat C' hC' hc' a₁' a₂' b₁' b₂' h1' h2' hne' := by
    have hC := (mem_cells_mapEquiv_iff eA eB).mp hC'
    have hc : ((eA.symm.prodCongr eB.symm).finsetCongr C').card = 2 :=
      (card_finsetCongr _ C').trans hc'
    have h1 : (eA.symm a₁', eB.symm b₁') ∈ (eA.symm.prodCongr eB.symm).finsetCongr C' := by
      rw [mem_finsetCongr_iff]; simpa using h1'
    have h2 : (eA.symm a₂', eB.symm b₂') ∈ (eA.symm.prodCongr eB.symm).finsetCongr C' := by
      rw [mem_finsetCongr_iff]; simpa using h2'
    exact O.compat hC hc h1 h2 fun heq ↦ hne' ((eA.symm.prodCongr eB.symm).injective heq)

lemma Orientation.mapEquiv_horizA_def (eA : A ≃ A') (eB : B ≃ B') {P : ProductSubstructure A B}
    (O : P.Orientation) :
    (O.mapEquiv eA eB).horizA = ⟨fun a₁' a₂' ↦ O.horizA.Adj (eA.symm a₁') (eA.symm a₂')⟩ := by rfl

lemma Orientation.mapEquiv_horizB_def (eA : A ≃ A') (eB : B ≃ B') {P : ProductSubstructure A B}
    (O : P.Orientation) :
    (O.mapEquiv eA eB).horizB = ⟨fun b₁' b₂' ↦ O.horizB.Adj (eB.symm b₁') (eB.symm b₂')⟩ := by rfl

@[simp, grind =] theorem Orientation.mapEquiv_horizA_adj (eA : A ≃ A') (eB : B ≃ B')
    {P : ProductSubstructure A B} (O : P.Orientation) (a₁' a₂' : A') :
    (O.mapEquiv eA eB).horizA.Adj a₁' a₂' ↔ O.horizA.Adj (eA.symm a₁') (eA.symm a₂') := by rfl

theorem Orientation.mapEquiv_horizA_apply_adj (eA : A ≃ A') (eB : B ≃ B')
    {P : ProductSubstructure A B} (O : P.Orientation) (a₁ a₂ : A) :
    (O.mapEquiv eA eB).horizA.Adj (eA a₁) (eA a₂) ↔ O.horizA.Adj a₁ a₂ := by simp

@[simp, grind =] theorem Orientation.mapEquiv_horizB_adj (eA : A ≃ A') (eB : B ≃ B')
    {P : ProductSubstructure A B} (O : P.Orientation) (b₁' b₂' : B') :
    (O.mapEquiv eA eB).horizB.Adj b₁' b₂' ↔ O.horizB.Adj (eB.symm b₁') (eB.symm b₂') := by rfl

theorem Orientation.mapEquiv_horizB_apply_adj (eA : A ≃ A') (eB : B ≃ B')
    {P : ProductSubstructure A B} (O : P.Orientation) (b₁ b₂ : B) :
    (O.mapEquiv eA eB).horizB.Adj (eB b₁) (eB b₂) ↔ O.horizB.Adj b₁ b₂ := by simp

private def unmapOrientation (eA : A ≃ A') (eB : B ≃ B') {P : ProductSubstructure A B}
    (O' : (P.mapEquiv eA eB).Orientation) : P.Orientation where
  horizA := ⟨fun a₁ a₂ ↦ O'.horizA.Adj (eA a₁) (eA a₂)⟩
  horizB := ⟨fun b₁ b₂ ↦ O'.horizB.Adj (eB b₁) (eB b₂)⟩
  isOrientationA := isOrientationOf_comap O'.isOrientationA eA
    (fun a₁ a₂ ↦ (P.undirHorizGraphA_mapEquiv_apply_adj eA eB a₁ a₂).symm)
  isOrientationB := isOrientationOf_comap O'.isOrientationB eB
    (fun b₁ b₂ ↦ (P.undirHorizGraphB_mapEquiv_apply_adj eA eB b₁ b₂).symm)
  compat C hC hc a₁ a₂ b₁ b₂ h1 h2 hne :=
    O'.compat ((finsetCongr_mem_cells_mapEquiv_iff eA eB).mpr hC)
      ((card_finsetCongr _ C).trans hc)
      ((apply_mem_finsetCongr_iff _ (x := (a₁, b₁))).mpr h1)
      ((apply_mem_finsetCongr_iff _ (x := (a₂, b₂))).mpr h2)
      fun heq ↦ hne ((eA.prodCongr eB).injective heq)

/-- Bijection between `P.Orientation` and `(P.mapEquiv eA eB).Orientation`. -/
def orientationMapEquiv (eA : A ≃ A') (eB : B ≃ B') (P : ProductSubstructure A B) :
    P.Orientation ≃ (P.mapEquiv eA eB).Orientation where
  toFun := Orientation.mapEquiv eA eB
  invFun := unmapOrientation eA eB
  left_inv O := by ext <;> simp [unmapOrientation]
  right_inv O' := by ext <;> simp [unmapOrientation]

lemma orientationMapEquiv_def (eA : A ≃ A') (eB : B ≃ B') (P : ProductSubstructure A B)
    (O : P.Orientation) : P.orientationMapEquiv eA eB O = O.mapEquiv eA eB := by rfl

@[simp, grind =] theorem orientationMapEquiv_apply (eA : A ≃ A') (eB : B ≃ B')
    (P : ProductSubstructure A B) (O : P.Orientation) :
    P.orientationMapEquiv eA eB O = O.mapEquiv eA eB := by rfl

private lemma hasIncidentArcTag_mapEquiv_iff (eA : A ≃ A') (eB : B ≃ B')
    {P : ProductSubstructure A B} (O : P.Orientation) (v w : A ⊕ B) (m : P.MiddleVert) :
    (O.mapEquiv eA eB).HasIncidentArcTag ((eA.sumCongr eB) v) ((eA.sumCongr eB) w)
      (P.colorMapEquiv eA eB m.1, m.2) ↔ O.HasIncidentArcTag v w m := by
  rcases v with a₁ | b₁ <;> rcases w with a₂ | b₂ <;> rcases m with ⟨c, _ | _⟩
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Orientation.hasIncidentArcTag_inl_inl_inDir,
      Orientation.mapEquiv_horizA_apply_adj]
    refine ⟨fun ⟨h', ha, hc⟩ ↦ ⟨(P.undirHorizGraphA_mapEquiv_apply_adj eA eB a₂ a₁).mp h', ha,
        (P.colorMapEquiv eA eB).injective (by
          rw [colorMapEquiv_colorMap_inl]; exact hc)⟩,
      fun ⟨h, ha, hc⟩ ↦ ⟨(P.undirHorizGraphA_mapEquiv_apply_adj eA eB a₂ a₁).mpr h, ha,
        by rw [← hc, colorMapEquiv_colorMap_inl]⟩⟩
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Orientation.hasIncidentArcTag_inl_inl_outDir,
      Orientation.mapEquiv_horizA_apply_adj]
    refine ⟨fun ⟨h', ha, hc⟩ ↦ ⟨(P.undirHorizGraphA_mapEquiv_apply_adj eA eB a₁ a₂).mp h', ha,
        (P.colorMapEquiv eA eB).injective (by
          rw [colorMapEquiv_colorMap_inl]; exact hc)⟩,
      fun ⟨h, ha, hc⟩ ↦ ⟨(P.undirHorizGraphA_mapEquiv_apply_adj eA eB a₁ a₂).mpr h, ha,
        by rw [← hc, colorMapEquiv_colorMap_inl]⟩⟩
  · simp
  · simp
  · simp
  · simp
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, Orientation.hasIncidentArcTag_inr_inr_inDir,
      Orientation.mapEquiv_horizB_apply_adj]
    refine ⟨fun ⟨h', hb, hc⟩ ↦ ⟨(P.undirHorizGraphB_mapEquiv_apply_adj eA eB b₂ b₁).mp h', hb,
        (P.colorMapEquiv eA eB).injective (by
          rw [colorMapEquiv_colorMap_inr]; exact hc)⟩,
      fun ⟨h, hb, hc⟩ ↦ ⟨(P.undirHorizGraphB_mapEquiv_apply_adj eA eB b₂ b₁).mpr h, hb,
        by rw [← hc, colorMapEquiv_colorMap_inr]⟩⟩
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, Orientation.hasIncidentArcTag_inr_inr_outDir,
      Orientation.mapEquiv_horizB_apply_adj]
    refine ⟨fun ⟨h', hb, hc⟩ ↦ ⟨(P.undirHorizGraphB_mapEquiv_apply_adj eA eB b₁ b₂).mp h', hb,
        (P.colorMapEquiv eA eB).injective (by
          rw [colorMapEquiv_colorMap_inr]; exact hc)⟩,
      fun ⟨h, hb, hc⟩ ↦ ⟨(P.undirHorizGraphB_mapEquiv_apply_adj eA eB b₁ b₂).mpr h, hb,
        by rw [← hc, colorMapEquiv_colorMap_inr]⟩⟩

private lemma middleAdj_mapEquiv_iff (eA : A ≃ A') (eB : B ≃ B') {P : ProductSubstructure A B}
    (O : P.Orientation) (v : A ⊕ B) (m : P.MiddleVert) :
    (O.mapEquiv eA eB).MiddleAdj ((eA.sumCongr eB) v) (P.colorMapEquiv eA eB m.1, m.2) ↔
      O.MiddleAdj v m := by
  rw [(O.mapEquiv eA eB).middleAdj_iff_exists_arcTag, O.middleAdj_iff_exists_arcTag]
  exact (eA.sumCongr eB).symm.exists_congr_left.trans
    (exists_congr fun w ↦ by simpa using hasIncidentArcTag_mapEquiv_iff eA eB O v w m)

/-- Graph isomorphism between middle-link simple graphs induced by `(eA : A ≃ A')` and
`(eB : B ≃ B')`. -/
def Orientation.middleLinkMapIso (eA : A ≃ A') (eB : B ≃ B') {P : ProductSubstructure A B}
    (O : P.Orientation) : O.middleLink ≃g (O.mapEquiv eA eB).middleLink where
  toEquiv := (eA.sumCongr eB).sumCongr ((P.colorMapEquiv eA eB).prodCongr (Equiv.refl MiddleDir))
  map_rel_iff' := by
    rintro (v₁ | ⟨c₁, d₁⟩) (v₂ | ⟨c₂, d₂⟩)
    · simp
    · simpa [Prod.map_apply] using middleAdj_mapEquiv_iff eA eB O v₁ (c₂, d₂)
    · simpa [Prod.map_apply] using middleAdj_mapEquiv_iff eA eB O v₂ (c₁, d₁)
    · simp

lemma Orientation.middleLinkMapIso_toEquiv (eA : A ≃ A') (eB : B ≃ B')
    {P : ProductSubstructure A B} (O : P.Orientation) :
    (O.middleLinkMapIso eA eB).toEquiv =
      (eA.sumCongr eB).sumCongr ((P.colorMapEquiv eA eB).prodCongr (Equiv.refl MiddleDir)) := by
  rfl

@[simp, grind =] theorem Orientation.middleLinkMapIso_inl (eA : A ≃ A') (eB : B ≃ B')
    {P : ProductSubstructure A B} (O : P.Orientation) (v : A ⊕ B) :
    O.middleLinkMapIso eA eB (Sum.inl v) = Sum.inl ((eA.sumCongr eB) v) := by rfl

@[simp, grind =] theorem Orientation.middleLinkMapIso_inr (eA : A ≃ A') (eB : B ≃ B')
    {P : ProductSubstructure A B} (O : P.Orientation) (m : P.MiddleVert) :
    O.middleLinkMapIso eA eB (Sum.inr m) = Sum.inr (P.colorMapEquiv eA eB m.1, m.2) := by rfl

@[simp] theorem Orientation.hasNoFold_mapEquiv_iff (eA : A ≃ A') (eB : B ≃ B')
    {P : ProductSubstructure A B} (O : P.Orientation) :
    (O.mapEquiv eA eB).HasNoFold ↔ O.HasNoFold := by
  rw [(O.mapEquiv eA eB).hasNoFold_iff_arcTag_inj, O.hasNoFold_iff_arcTag_inj]
  let f := eA.sumCongr eB; let g := (P.colorMapEquiv eA eB).prodCongr (Equiv.refl MiddleDir)
  refine ⟨fun hinj v w₁ w₂ m h₁ h₂ ↦ f.injective (hinj (m := g m)
      ((hasIncidentArcTag_mapEquiv_iff eA eB O v w₁ m).mpr h₁)
      ((hasIncidentArcTag_mapEquiv_iff eA eB O v w₂ m).mpr h₂)),
    fun hinj v' w₁' w₂' m' h₁' h₂' ↦ f.symm.injective (hinj
      ((hasIncidentArcTag_mapEquiv_iff eA eB O (f.symm v') (f.symm w₁') (g.symm m')).mp
        (by simpa [f, g] using h₁'))
      ((hasIncidentArcTag_mapEquiv_iff eA eB O (f.symm v') (f.symm w₂') (g.symm m')).mp
        (by simpa [f, g] using h₂')))⟩

@[simp] theorem Orientation.hasNoPattern_mapEquiv_iff (eA : A ≃ A') (eB : B ≃ B')
    {P : ProductSubstructure A B} (O : P.Orientation) :
    (O.mapEquiv eA eB).HasNoPattern ↔ O.HasNoPattern := by
  let f := eA.sumCongr eB; let g := (P.colorMapEquiv eA eB).prodCongr (Equiv.refl MiddleDir)
  refine ⟨fun hnp v₁ v₂ p ⟨w₁, w₂, hw, m₁, m₂, hp, ht₁, ht₂⟩ ⟨u₁, u₂, hu, n₁, n₂, hq, hs₁, hs₂⟩ ↦
      f.injective (hnp ⟨f w₁, f w₂, fun h ↦ hw (f.injective h), g m₁, g m₂, rfl,
        (hasIncidentArcTag_mapEquiv_iff eA eB O v₁ w₁ m₁).mpr ht₁,
        (hasIncidentArcTag_mapEquiv_iff eA eB O v₁ w₂ m₂).mpr ht₂⟩
      ⟨f u₁, f u₂, fun h ↦ hu (f.injective h), g n₁, g n₂,
        by simpa using congrArg (Sym2.map g) (hp.symm.trans hq),
        (hasIncidentArcTag_mapEquiv_iff eA eB O v₂ u₁ n₁).mpr hs₁,
        (hasIncidentArcTag_mapEquiv_iff eA eB O v₂ u₂ n₂).mpr hs₂⟩),
    fun hnp v₁' v₂' p' ⟨w₁', w₂', hw, m₁', m₂', hp, ht₁, ht₂⟩
        ⟨u₁', u₂', hu, n₁', n₂', hq, hs₁, hs₂⟩ ↦
      f.symm.injective (hnp ⟨f.symm w₁', f.symm w₂', fun h ↦ hw (f.symm.injective h),
          g.symm m₁', g.symm m₂', rfl,
          (hasIncidentArcTag_mapEquiv_iff eA eB O _ _ (g.symm m₁')).mp (by simpa [f, g] using ht₁),
          (hasIncidentArcTag_mapEquiv_iff eA eB O _ _ (g.symm m₂')).mp (by simpa [f, g] using ht₂)⟩
        ⟨f.symm u₁', f.symm u₂', fun h ↦ hu (f.symm.injective h), g.symm n₁', g.symm n₂',
          by simpa using congrArg (Sym2.map g.symm) (hp.symm.trans hq),
          (hasIncidentArcTag_mapEquiv_iff eA eB O _ _ (g.symm n₁')).mp (by simpa [f, g] using hs₁),
          (hasIncidentArcTag_mapEquiv_iff eA eB O _ _ (g.symm n₂')).mp
            (by simpa [f, g] using hs₂)⟩)⟩

theorem Orientation.ugirth_horizAB_mapEquiv (eA : A ≃ A') (eB : B ≃ B')
    {P : ProductSubstructure A B} (O : P.Orientation) :
    ugirth (O.mapEquiv eA eB).horizAB = ugirth O.horizAB := by
  rw [(O.mapEquiv eA eB).ugirth_horizAB, O.ugirth_horizAB,
    (P.undirHorizGraphAIso eA eB).egirth_eq, (P.undirHorizGraphBIso eA eB).egirth_eq]

@[simp] theorem Orientation.egirth_middleLink_mapEquiv (eA : A ≃ A') (eB : B ≃ B')
    {P : ProductSubstructure A B} (O : P.Orientation) :
    (O.mapEquiv eA eB).middleLink.egirth = O.middleLink.egirth :=
  (O.middleLinkMapIso eA eB).egirth_eq.symm

@[simp] theorem Orientation.halfGirth_middleLink_mapEquiv (eA : A ≃ A') (eB : B ≃ B')
    {P : ProductSubstructure A B} (O : P.Orientation) :
    halfGirth (O.mapEquiv eA eB).middleLink = halfGirth O.middleLink :=
  (halfGirth_eq_of_iso (O.middleLinkMapIso eA eB)).symm

@[simp] theorem Orientation.multiMiddleLinkHalfGirth_mapEquiv (eA : A ≃ A') (eB : B ≃ B')
    {P : ProductSubstructure A B} (O : P.Orientation) :
    (O.mapEquiv eA eB).multiMiddleLinkHalfGirth = O.multiMiddleLinkHalfGirth := by
  classical
  rw [(O.mapEquiv eA eB).multiMiddleLinkHalfGirth_def, O.multiMiddleLinkHalfGirth_def,
    O.hasNoFold_mapEquiv_iff eA eB, O.halfGirth_middleLink_mapEquiv eA eB]

@[simp] theorem Orientation.hasGirthPair_mapEquiv_iff (eA : A ≃ A') (eB : B ≃ B')
    {P : ProductSubstructure A B} (O : P.Orientation) (p q : ℕ) :
    (O.mapEquiv eA eB).HasGirthPair p q ↔ O.HasGirthPair p q := by
  rw [Orientation.hasGirthPair_def, Orientation.hasGirthPair_def,
    O.ugirth_horizAB_mapEquiv eA eB, O.halfGirth_middleLink_mapEquiv eA eB]

@[simp] theorem Orientation.hasTripleGirth_mapEquiv_iff (eA : A ≃ A') (eB : B ≃ B')
    {P : ProductSubstructure A B} (O : P.Orientation) :
    (O.mapEquiv eA eB).HasTripleGirth ↔ O.HasTripleGirth := by
  rw [Orientation.hasTripleGirth_def, Orientation.hasTripleGirth_def]
  simp only [Orientation.hasGirthPair_mapEquiv_iff]

theorem isFullPartition_mapEquiv_iff (eA : A ≃ A') (eB : B ≃ B')
    (P : ProductSubstructure A B) : (P.mapEquiv eA eB).IsFullPartition ↔ P.IsFullPartition := by
  simp only [isFullPartition_iff, ← mem_vertEdges_iff, mem_vertEdges_mapEquiv_iff]
  exact ⟨fun h ⟨a, b⟩ ↦ by simpa using h (eA a, eB b), fun h ⟨a', b'⟩ ↦ h _⟩

theorem isEven_mapEquiv_iff (eA : A ≃ A') (eB : B ≃ B') (P : ProductSubstructure A B) :
    (P.mapEquiv eA eB).IsEven ↔ P.IsEven := by
  simp only [isEven_iff]
  refine ⟨fun h C hC ↦ ?_, fun h C' hC' ↦ ?_⟩
  · simpa [card_finsetCongr] using
      h ((eA.prodCongr eB).finsetCongr C) ((finsetCongr_mem_cells_mapEquiv_iff eA eB).mpr hC)
  · simpa [card_finsetCongr] using h _ ((mem_cells_mapEquiv_iff eA eB).mp hC')

theorem isOdd_mapEquiv_iff (eA : A ≃ A') (eB : B ≃ B') (P : ProductSubstructure A B) :
    (P.mapEquiv eA eB).IsOdd ↔ P.IsOdd := by
  let ec := (eA.prodCongr eB).finsetCongr
  have hiff (C : Finset (A × B)) :
      (ec C ∈ (P.mapEquiv eA eB).cells ∧ (ec C).card = 1) ↔ C ∈ P.cells ∧ C.card = 1 := by
    rw [finsetCongr_mem_cells_mapEquiv_iff, card_finsetCongr]
  simp only [isOdd_iff]
  refine ⟨fun ⟨⟨C₀', hC₀', huniq'⟩, hcards'⟩ ↦ ?_, fun ⟨⟨C₀, hC₀, huniq⟩, hcards⟩ ↦ ?_⟩
  · refine ⟨⟨ec.symm C₀', (hiff _).mp ?_, fun C hC ↦ ?_⟩, fun C hC ↦ ?_⟩
    · simpa [ec] using hC₀'
    · exact ec.injective (by simpa [ec] using huniq' (ec C) ((hiff C).mpr hC))
    · simpa [ec, card_finsetCongr] using
        hcards' (ec C) ((finsetCongr_mem_cells_mapEquiv_iff eA eB).mpr hC)
  · refine ⟨⟨ec C₀, (hiff C₀).mpr hC₀, fun C' hC' ↦ ?_⟩, fun C' hC' ↦ ?_⟩
    · simpa [ec] using congrArg ec (huniq (ec.symm C') ((hiff _).mp (by simpa [ec] using hC')))
    · have hc' : ((eA.symm.prodCongr eB.symm).finsetCongr C').card = 1 ∨
          ((eA.symm.prodCongr eB.symm).finsetCongr C').card = 2 :=
        hcards _ ((mem_cells_mapEquiv_iff eA eB).mp hC')
      simpa [card_finsetCongr] using hc'

theorem isEvenOrOdd_mapEquiv_iff (eA : A ≃ A') (eB : B ≃ B')
    (P : ProductSubstructure A B) : (P.mapEquiv eA eB).IsEvenOrOdd ↔ P.IsEvenOrOdd := by
  rw [isEvenOrOdd_iff, isEvenOrOdd_iff, isEven_mapEquiv_iff eA eB P, isOdd_mapEquiv_iff]

theorem isOrientable_mapEquiv_iff (eA : A ≃ A') (eB : B ≃ B')
    (P : ProductSubstructure A B) : (P.mapEquiv eA eB).IsOrientable ↔ P.IsOrientable := by
  rw [isOrientable_iff, isOrientable_iff]; exact (P.orientationMapEquiv eA eB).symm.nonempty_congr

theorem satisfiesT2_mapEquiv_iff (eA : A ≃ A') (eB : B ≃ B')
    (P : ProductSubstructure A B) : (P.mapEquiv eA eB).SatisfiesT2 ↔ P.SatisfiesT2 := by
  rw [satisfiesT2_iff, satisfiesT2_iff]
  exact (P.orientationMapEquiv eA eB).symm.exists_congr_left.trans (by simp)

theorem isValid_mapEquiv_iff (eA : A ≃ A') (eB : B ≃ B') (P : ProductSubstructure A B) :
    (P.mapEquiv eA eB).IsValid ↔ P.IsValid := by
  rw [isValid_iff, isValid_iff]
  exact (P.orientationMapEquiv eA eB).symm.exists_congr_left.trans (by simp)

end MapEquiv

section Isomorphisms
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Subpartition isomorphism: existence of permutations `(σ, τ) ∈ Perm A × Perm B` mapping `P` to
`P'`. -/
def SubpartitionIso (P P' : ProductSubstructure A B) : Prop :=
  ∃ (σ : Equiv.Perm A) (τ : Equiv.Perm B), P' = P.mapEquiv σ τ

lemma subpartitionIso_def (P P' : ProductSubstructure A B) :
    P.SubpartitionIso P' = ∃ (σ : Equiv.Perm A) (τ : Equiv.Perm B), P' = P.mapEquiv σ τ := by rfl

@[simp, grind =] theorem subpartitionIso_iff {P P' : ProductSubstructure A B} :
    P.SubpartitionIso P' ↔ ∃ (σ : Equiv.Perm A) (τ : Equiv.Perm B), P' = P.mapEquiv σ τ := by rfl

theorem SubpartitionIso.refl (P : ProductSubstructure A B) : P.SubpartitionIso P :=
  ⟨Equiv.refl A, Equiv.refl B, by simp⟩

theorem SubpartitionIso.symm {P P' : ProductSubstructure A B} (h : P.SubpartitionIso P') :
    P'.SubpartitionIso P := by
  rcases h with ⟨σ, τ, rfl⟩; exact ⟨σ.symm, τ.symm, (P.mapEquiv_symm_apply σ τ).symm⟩

theorem SubpartitionIso.trans {P₁ P₂ P₃ : ProductSubstructure A B}
    (h₁ : P₁.SubpartitionIso P₂) (h₂ : P₂.SubpartitionIso P₃) : P₁.SubpartitionIso P₃ := by
  rcases h₁ with ⟨σ₁, τ₁, rfl⟩; rcases h₂ with ⟨σ₂, τ₂, rfl⟩
  exact ⟨σ₁.trans σ₂, τ₁.trans τ₂, P₁.mapEquiv_mapEquiv σ₁ τ₁ σ₂ τ₂⟩

theorem SubpartitionIso.card_cells_eq {P P' : ProductSubstructure A B} (h : P.SubpartitionIso P') :
    P.cells.card = P'.cells.card := by rcases h with ⟨σ, τ, rfl⟩; simp

theorem SubpartitionIso.numColors_eq {P P' : ProductSubstructure A B} (h : P.SubpartitionIso P') :
    P.numColors = P'.numColors := by rcases h with ⟨σ, τ, rfl⟩; simp

theorem SubpartitionIso.isFullPartition_iff {P P' : ProductSubstructure A B}
    (h : P.SubpartitionIso P') : P.IsFullPartition ↔ P'.IsFullPartition := by
  rcases h with ⟨σ, τ, rfl⟩; exact (P.isFullPartition_mapEquiv_iff σ τ).symm

theorem SubpartitionIso.isEven_iff {P P' : ProductSubstructure A B} (h : P.SubpartitionIso P') :
    P.IsEven ↔ P'.IsEven := by rcases h with ⟨σ, τ, rfl⟩; exact (P.isEven_mapEquiv_iff σ τ).symm

theorem SubpartitionIso.isOdd_iff {P P' : ProductSubstructure A B} (h : P.SubpartitionIso P') :
    P.IsOdd ↔ P'.IsOdd := by rcases h with ⟨σ, τ, rfl⟩; exact (P.isOdd_mapEquiv_iff σ τ).symm

theorem SubpartitionIso.isEvenOrOdd_iff {P P' : ProductSubstructure A B}
    (h : P.SubpartitionIso P') : P.IsEvenOrOdd ↔ P'.IsEvenOrOdd := by
  rcases h with ⟨σ, τ, rfl⟩; exact (P.isEvenOrOdd_mapEquiv_iff σ τ).symm

theorem SubpartitionIso.isOrientable_iff {P P' : ProductSubstructure A B}
    (h : P.SubpartitionIso P') : P.IsOrientable ↔ P'.IsOrientable := by
  rcases h with ⟨σ, τ, rfl⟩; exact (P.isOrientable_mapEquiv_iff σ τ).symm

theorem SubpartitionIso.satisfiesT2_iff {P P' : ProductSubstructure A B}
    (h : P.SubpartitionIso P') : P.SatisfiesT2 ↔ P'.SatisfiesT2 := by
  rcases h with ⟨σ, τ, rfl⟩; exact (P.satisfiesT2_mapEquiv_iff σ τ).symm

/-- Subpartition isomorphism preserves validity. -/
theorem SubpartitionIso.isValid_iff {P P' : ProductSubstructure A B} (h : P.SubpartitionIso P') :
    P.IsValid ↔ P'.IsValid := by rcases h with ⟨σ, τ, rfl⟩; exact (P.isValid_mapEquiv_iff σ τ).symm

/-- Witness data `(σ, τ, ρ, ε)` for a taiko isomorphism with per-color direction flips (`true` for
`+1` preserving direction, `false` for `-1` reversing direction). -/
structure Orientation.TaikoIsoData {P P' : ProductSubstructure A B}
    (O : P.Orientation) (O' : P'.Orientation) where
  /-- Permutation on `A`. -/
  permA : Equiv.Perm A
  /-- Permutation on `B`. -/
  permB : Equiv.Perm B
  /-- Bijection between horizontal color classes. -/
  colorEquiv : P.Color ≃ P'.Color
  /-- Per-color orientation sign (`true` keeps direction, `false` reverses direction). -/
  sign : P.Color → Bool
  /-- Vertical cell transport `P' = P.mapEquiv permA permB`. -/
  map_substructure : P' = P.mapEquiv permA permB
  /-- Horizontal arc transport on `A` with per-color flips. -/
  map_horizA : ∀ ⦃a₁ a₂ : A⦄ (h : P.undirHorizGraphA.Adj a₁ a₂), O.horizA.Adj a₁ a₂ →
    ∃ h' : P'.undirHorizGraphA.Adj (permA a₁) (permA a₂),
      (if sign (P.colorMap (Sum.inl ⟨s(a₁, a₂), h⟩)) then O'.horizA.Adj (permA a₁) (permA a₂)
        else O'.horizA.Adj (permA a₂) (permA a₁)) ∧
      P'.colorMap (Sum.inl ⟨s(permA a₁, permA a₂), h'⟩) =
        colorEquiv (P.colorMap (Sum.inl ⟨s(a₁, a₂), h⟩))
  /-- Horizontal arc transport on `B` with per-color flips. -/
  map_horizB : ∀ ⦃b₁ b₂ : B⦄ (h : P.undirHorizGraphB.Adj b₁ b₂), O.horizB.Adj b₁ b₂ →
    ∃ h' : P'.undirHorizGraphB.Adj (permB b₁) (permB b₂),
      (if sign (P.colorMap (Sum.inr ⟨s(b₁, b₂), h⟩)) then O'.horizB.Adj (permB b₁) (permB b₂)
        else O'.horizB.Adj (permB b₂) (permB b₁)) ∧
      P'.colorMap (Sum.inr ⟨s(permB b₁, permB b₂), h'⟩) =
        colorEquiv (P.colorMap (Sum.inr ⟨s(b₁, b₂), h⟩))

/-- Taiko isomorphism predicate between oriented product substructures `O` and `O'`. -/
def Orientation.TaikoIso {P P' : ProductSubstructure A B}
    (O : P.Orientation) (O' : P'.Orientation) : Prop := Nonempty (TaikoIsoData O O')

lemma Orientation.taikoIso_def {P P' : ProductSubstructure A B}
    (O : P.Orientation) (O' : P'.Orientation) :
    O.TaikoIso O' = Nonempty (TaikoIsoData O O') := by rfl

@[simp, grind =] theorem Orientation.taikoIso_iff {P P' : ProductSubstructure A B}
    {O : P.Orientation} {O' : P'.Orientation} :
    O.TaikoIso O' ↔ Nonempty (TaikoIsoData O O') := by rfl

/-- Canonical flip-free `TaikoIsoData` from `O` to `O.mapEquiv σ τ`. -/
def Orientation.taikoIsoDataMapEquiv (σ : Equiv.Perm A) (τ : Equiv.Perm B)
    {P : ProductSubstructure A B} (O : P.Orientation) : TaikoIsoData O (O.mapEquiv σ τ) where
  permA := σ; permB := τ; colorEquiv := P.colorMapEquiv σ τ; sign := fun _ ↦ true
  map_substructure := rfl
  map_horizA a₁ a₂ h ha := ⟨(P.undirHorizGraphA_mapEquiv_apply_adj σ τ a₁ a₂).mpr h,
    by simpa using ha, (P.colorMapEquiv_colorMap_inl σ τ h).symm⟩
  map_horizB b₁ b₂ h hb := ⟨(P.undirHorizGraphB_mapEquiv_apply_adj σ τ b₁ b₂).mpr h,
    by simpa using hb, (P.colorMapEquiv_colorMap_inr σ τ h).symm⟩

/-- Every transported orientation `O.mapEquiv σ τ` is taiko-isomorphic to `O`. -/
theorem Orientation.taikoIso_mapEquiv (σ : Equiv.Perm A) (τ : Equiv.Perm B)
    {P : ProductSubstructure A B} (O : P.Orientation) : O.TaikoIso (O.mapEquiv σ τ) :=
  ⟨O.taikoIsoDataMapEquiv σ τ⟩

/-- Inverse `TaikoIsoData` reversing `(permA, permB, colorEquiv)` and transporting signs. -/
def Orientation.TaikoIsoData.symm {P P' : ProductSubstructure A B}
    {O : P.Orientation} {O' : P'.Orientation} (d : TaikoIsoData O O') :
    TaikoIsoData O' O where
  permA := d.permA.symm; permB := d.permB.symm
  colorEquiv := d.colorEquiv.symm; sign c' := d.sign (d.colorEquiv.symm c')
  map_substructure := (P.mapEquiv_symm_apply d.permA d.permB).symm.trans
    (congrArg (ProductSubstructure.mapEquiv d.permA.symm d.permB.symm) d.map_substructure.symm)
  map_horizA a₁' a₂' h' ha' := by
    have h : P.undirHorizGraphA.Adj (d.permA.symm a₁') (d.permA.symm a₂') := by
      have h'' := h'
      rw [d.map_substructure, P.undirHorizGraphA_mapEquiv_adj d.permA d.permB] at h''
      exact h''
    refine ⟨h, ?_⟩
    set c₀ := P.colorMap (Sum.inl ⟨s(d.permA.symm a₁', d.permA.symm a₂'), h⟩)
    rcases O.isOrientationA.adj_or_adj_of_adj h with ha | ha
    · obtain ⟨h₁, hdir, hcol⟩ := d.map_horizA h ha
      have heq : P'.colorMap (Sum.inl ⟨s(a₁', a₂'), h'⟩) = d.colorEquiv c₀ :=
        (congrArg (P'.colorMap ∘ Sum.inl) (Subtype.ext (by simp) :
          (⟨s(a₁', a₂'), h'⟩ : {e // e ∈ P'.undirHorizGraphA.edgeSet}) =
            ⟨s(d.permA (d.permA.symm a₁'), d.permA (d.permA.symm a₂')), h₁⟩)).trans hcol
      rw [heq, d.colorEquiv.symm_apply_apply]; refine ⟨?_, rfl⟩
      cases hs : d.sign c₀
      · simp only [c₀, hs, Bool.false_eq_true, ↓reduceIte] at hdir
        exact (O'.isOrientationA.isOriented.not_adj_symm ha' (by simpa using hdir)).elim
      · simpa using ha
    · have hc_symm : P.colorMap (Sum.inl ⟨s(d.permA.symm a₂', d.permA.symm a₁'), h.symm⟩) = c₀ :=
        congrArg (P.colorMap ∘ Sum.inl) (Subtype.ext Sym2.eq_swap)
      obtain ⟨h₁, hdir, hcol⟩ := d.map_horizA h.symm ha
      have heq : P'.colorMap (Sum.inl ⟨s(a₁', a₂'), h'⟩) = d.colorEquiv c₀ := by
        rw [hc_symm] at hcol
        exact (congrArg (P'.colorMap ∘ Sum.inl) (Subtype.ext (by simp [Sym2.eq_swap]) :
          (⟨s(a₁', a₂'), h'⟩ : {e // e ∈ P'.undirHorizGraphA.edgeSet}) =
            ⟨s(d.permA (d.permA.symm a₂'), d.permA (d.permA.symm a₁')), h₁⟩)).trans hcol
      rw [heq, d.colorEquiv.symm_apply_apply]; refine ⟨?_, rfl⟩
      cases hs : d.sign c₀
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ha
      · rw [hc_symm] at hdir; simp only [hs, ↓reduceIte] at hdir
        exact (O'.isOrientationA.isOriented.not_adj_symm ha' (by simpa using hdir)).elim
  map_horizB b₁' b₂' h' hb' := by
    have h : P.undirHorizGraphB.Adj (d.permB.symm b₁') (d.permB.symm b₂') := by
      have h'' := h'
      rw [d.map_substructure, P.undirHorizGraphB_mapEquiv_adj d.permA d.permB] at h''
      exact h''
    refine ⟨h, ?_⟩
    set c₀ := P.colorMap (Sum.inr ⟨s(d.permB.symm b₁', d.permB.symm b₂'), h⟩)
    rcases O.isOrientationB.adj_or_adj_of_adj h with hb | hb
    · obtain ⟨h₁, hdir, hcol⟩ := d.map_horizB h hb
      have heq : P'.colorMap (Sum.inr ⟨s(b₁', b₂'), h'⟩) = d.colorEquiv c₀ :=
        (congrArg (P'.colorMap ∘ Sum.inr) (Subtype.ext (by simp) :
          (⟨s(b₁', b₂'), h'⟩ : {e // e ∈ P'.undirHorizGraphB.edgeSet}) =
            ⟨s(d.permB (d.permB.symm b₁'), d.permB (d.permB.symm b₂')), h₁⟩)).trans hcol
      rw [heq, d.colorEquiv.symm_apply_apply]; refine ⟨?_, rfl⟩
      cases hs : d.sign c₀
      · simp only [c₀, hs, Bool.false_eq_true, ↓reduceIte] at hdir
        exact (O'.isOrientationB.isOriented.not_adj_symm hb' (by simpa using hdir)).elim
      · simpa using hb
    · have hc_symm : P.colorMap (Sum.inr ⟨s(d.permB.symm b₂', d.permB.symm b₁'), h.symm⟩) = c₀ :=
        congrArg (P.colorMap ∘ Sum.inr) (Subtype.ext Sym2.eq_swap)
      obtain ⟨h₁, hdir, hcol⟩ := d.map_horizB h.symm hb
      have heq : P'.colorMap (Sum.inr ⟨s(b₁', b₂'), h'⟩) = d.colorEquiv c₀ := by
        rw [hc_symm] at hcol
        exact (congrArg (P'.colorMap ∘ Sum.inr) (Subtype.ext (by simp [Sym2.eq_swap]) :
          (⟨s(b₁', b₂'), h'⟩ : {e // e ∈ P'.undirHorizGraphB.edgeSet}) =
            ⟨s(d.permB (d.permB.symm b₂'), d.permB (d.permB.symm b₁')), h₁⟩)).trans hcol
      rw [heq, d.colorEquiv.symm_apply_apply]; refine ⟨?_, rfl⟩
      cases hs : d.sign c₀
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hb
      · rw [hc_symm] at hdir; simp only [hs, ↓reduceIte] at hdir
        exact (O'.isOrientationB.isOriented.not_adj_symm hb' (by simpa using hdir)).elim

/-- For any `O : P.Orientation` and `O' : P'.Orientation`,
`O.TaikoIso O' ↔ P.SubpartitionIso P'`. -/
theorem Orientation.taikoIso_iff_subpartitionIso {P P' : ProductSubstructure A B}
    (O : P.Orientation) (O' : P'.Orientation) : O.TaikoIso O' ↔ P.SubpartitionIso P' := by
  refine ⟨fun ⟨d⟩ ↦ ⟨d.permA, d.permB, d.map_substructure⟩, ?_⟩
  rintro ⟨σ, τ, rfl⟩
  let O₁ := O.mapEquiv σ τ; let ρ := P.colorMapEquiv σ τ
  refine ⟨{
    permA := σ, permB := τ, colorEquiv := ρ, sign := fun c ↦ O₁.colorAgrees O' (ρ c)
    map_substructure := rfl
    map_horizA := fun a₁ a₂ h ha ↦ by
      have h' := (P.undirHorizGraphA_mapEquiv_apply_adj σ τ a₁ a₂).mpr h
      have hcol : (P.mapEquiv σ τ).colorMap (Sum.inl ⟨s(σ a₁, σ a₂), h'⟩) =
          ρ (P.colorMap (Sum.inl ⟨s(a₁, a₂), h⟩)) :=
        (P.colorMapEquiv_colorMap_inl σ τ h).symm
      refine ⟨h', ?_, hcol⟩; rw [← hcol]
      cases hs : O₁.colorAgrees O' ((P.mapEquiv σ τ).colorMap (Sum.inl ⟨s(σ a₁, σ a₂), h'⟩))
      · exact (((O₁.colorAgrees_colorMap_eq_false_iff O' _).mp hs) (σ a₁) (σ a₂) rfl).mp
          ((O.mapEquiv_horizA_apply_adj σ τ a₁ a₂).mpr ha)
      · exact (((O₁.colorAgrees_colorMap_eq_true_iff O' _).mp hs) (σ a₁) (σ a₂) rfl).mp
          ((O.mapEquiv_horizA_apply_adj σ τ a₁ a₂).mpr ha)
    map_horizB := fun b₁ b₂ h hb ↦ by
      have h' := (P.undirHorizGraphB_mapEquiv_apply_adj σ τ b₁ b₂).mpr h
      have hcol : (P.mapEquiv σ τ).colorMap (Sum.inr ⟨s(τ b₁, τ b₂), h'⟩) =
          ρ (P.colorMap (Sum.inr ⟨s(b₁, b₂), h⟩)) :=
        (P.colorMapEquiv_colorMap_inr σ τ h).symm
      refine ⟨h', ?_, hcol⟩; rw [← hcol]
      cases hs : O₁.colorAgrees O' ((P.mapEquiv σ τ).colorMap (Sum.inr ⟨s(τ b₁, τ b₂), h'⟩))
      · exact (((O₁.colorAgrees_colorMap_eq_false_iff O' _).mp hs) (τ b₁) (τ b₂) rfl).mp
          ((O.mapEquiv_horizB_apply_adj σ τ b₁ b₂).mpr hb)
      · exact (((O₁.colorAgrees_colorMap_eq_true_iff O' _).mp hs) (τ b₁) (τ b₂) rfl).mp
          ((O.mapEquiv_horizB_apply_adj σ τ b₁ b₂).mpr hb) }⟩

theorem Orientation.TaikoIso.refl {P : ProductSubstructure A B} (O : P.Orientation) :
    O.TaikoIso O := (O.taikoIso_iff_subpartitionIso O).mpr (SubpartitionIso.refl P)

theorem Orientation.TaikoIso.symm {P P' : ProductSubstructure A B}
    {O : P.Orientation} {O' : P'.Orientation} (h : O.TaikoIso O') : O'.TaikoIso O :=
  h.map TaikoIsoData.symm

theorem Orientation.TaikoIso.trans {P₁ P₂ P₃ : ProductSubstructure A B}
    {O₁ : P₁.Orientation} {O₂ : P₂.Orientation} {O₃ : P₃.Orientation}
    (h₁ : O₁.TaikoIso O₂) (h₂ : O₂.TaikoIso O₃) : O₁.TaikoIso O₃ :=
  (O₁.taikoIso_iff_subpartitionIso O₃).mpr
    (((O₁.taikoIso_iff_subpartitionIso O₂).mp h₁).trans
      ((O₂.taikoIso_iff_subpartitionIso O₃).mp h₂))

/-- Taiko isomorphism preserves product-substructure validity. -/
theorem Orientation.TaikoIso.isValid_iff {P P' : ProductSubstructure A B}
    {O : P.Orientation} {O' : P'.Orientation} (h : O.TaikoIso O') :
    P.IsValid ↔ P'.IsValid := ((O.taikoIso_iff_subpartitionIso O').mp h).isValid_iff

/-- Induced bijection `P.MiddleVert ≃ P'.MiddleVert` swapping `(c, inDir)` and `(c, outDir)` on
colors with `d.sign c = false`. -/
def Orientation.TaikoIsoData.middleVertEquiv {P P' : ProductSubstructure A B}
    {O : P.Orientation} {O' : P'.Orientation} (d : TaikoIsoData O O') :
    P.MiddleVert ≃ P'.MiddleVert where
  toFun m := (d.colorEquiv m.1, if d.sign m.1 then m.2 else m.2.swap)
  invFun m' :=
    (d.colorEquiv.symm m'.1, if d.sign (d.colorEquiv.symm m'.1) then m'.2 else m'.2.swap)
  left_inv := fun ⟨c, _⟩ ↦ by dsimp only; simp; cases d.sign c <;> simp
  right_inv := fun ⟨c', _⟩ ↦ by dsimp only; cases d.sign (d.colorEquiv.symm c') <;> simp

lemma Orientation.TaikoIsoData.middleVertEquiv_def {P P' : ProductSubstructure A B}
    {O : P.Orientation} {O' : P'.Orientation} (d : TaikoIsoData O O') (m : P.MiddleVert) :
    d.middleVertEquiv m = (d.colorEquiv m.1, if d.sign m.1 then m.2 else m.2.swap) := by rfl

@[simp, grind =] theorem Orientation.TaikoIsoData.middleVertEquiv_apply
    {P P' : ProductSubstructure A B} {O : P.Orientation} {O' : P'.Orientation}
    (d : TaikoIsoData O O') (c : P.Color) (s : MiddleDir) :
    d.middleVertEquiv (c, s) = (d.colorEquiv c, if d.sign c then s else s.swap) := by rfl

/-- Induced bijection on middle-link vertices `(A ⊕ B) ⊕ P.MiddleVert ≃ (A ⊕ B) ⊕ P'.MiddleVert`. -/
def Orientation.TaikoIsoData.middleLinkVertEquiv {P P' : ProductSubstructure A B}
    {O : P.Orientation} {O' : P'.Orientation} (d : TaikoIsoData O O') :
    ((A ⊕ B) ⊕ P.MiddleVert) ≃ ((A ⊕ B) ⊕ P'.MiddleVert) :=
  Equiv.sumCongr (Equiv.sumCongr d.permA d.permB) d.middleVertEquiv

lemma Orientation.TaikoIsoData.middleLinkVertEquiv_def {P P' : ProductSubstructure A B}
    {O : P.Orientation} {O' : P'.Orientation} (d : TaikoIsoData O O') :
    d.middleLinkVertEquiv = Equiv.sumCongr (Equiv.sumCongr d.permA d.permB) d.middleVertEquiv := by
  rfl

@[simp, grind =] theorem Orientation.TaikoIsoData.middleLinkVertEquiv_inl
    {P P' : ProductSubstructure A B} {O : P.Orientation} {O' : P'.Orientation}
    (d : TaikoIsoData O O') (v : A ⊕ B) :
    d.middleLinkVertEquiv (Sum.inl v) = Sum.inl (Equiv.sumCongr d.permA d.permB v) := by rfl

@[simp, grind =] theorem Orientation.TaikoIsoData.middleLinkVertEquiv_inr
    {P P' : ProductSubstructure A B} {O : P.Orientation} {O' : P'.Orientation}
    (d : TaikoIsoData O O') (m : P.MiddleVert) :
    d.middleLinkVertEquiv (Sum.inr m) = Sum.inr (d.middleVertEquiv m) := by rfl

/-- Witness data for a middle-link isomorphism compatible with a taiko isomorphism. -/
structure Orientation.MiddleLinkIsoData {P P' : ProductSubstructure A B}
    (O : P.Orientation) (O' : P'.Orientation) extends TaikoIsoData O O' where
  /-- The extended vertex bijection preserves and reflects middle-link adjacency. -/
  map_adj_iff : ∀ u v : (A ⊕ B) ⊕ P.MiddleVert,
    O'.middleLink.Adj (toTaikoIsoData.middleLinkVertEquiv u)
      (toTaikoIsoData.middleLinkVertEquiv v) ↔ O.middleLink.Adj u v

/-- Graph isomorphism `O.middleLink ≃g O'.middleLink` packaged by `MiddleLinkIsoData`. -/
def Orientation.MiddleLinkIsoData.graphIso {P P' : ProductSubstructure A B}
    {O : P.Orientation} {O' : P'.Orientation} (m : MiddleLinkIsoData O O') :
    O.middleLink ≃g O'.middleLink where
  toEquiv := m.toTaikoIsoData.middleLinkVertEquiv; map_rel_iff' := m.map_adj_iff _ _

lemma Orientation.MiddleLinkIsoData.graphIso_toEquiv {P P' : ProductSubstructure A B}
    {O : P.Orientation} {O' : P'.Orientation} (m : MiddleLinkIsoData O O') :
    m.graphIso.toEquiv = m.toTaikoIsoData.middleLinkVertEquiv := by rfl

@[simp, grind =] theorem Orientation.MiddleLinkIsoData.graphIso_apply
    {P P' : ProductSubstructure A B} {O : P.Orientation} {O' : P'.Orientation}
    (m : MiddleLinkIsoData O O') (u : (A ⊕ B) ⊕ P.MiddleVert) :
    m.graphIso u = m.toTaikoIsoData.middleLinkVertEquiv u := by rfl

/-- Middle-link isomorphism predicate between oriented product substructures `O` and `O'`. -/
def Orientation.MiddleLinkIso {P P' : ProductSubstructure A B}
    (O : P.Orientation) (O' : P'.Orientation) : Prop := Nonempty (MiddleLinkIsoData O O')

lemma Orientation.middleLinkIso_def {P P' : ProductSubstructure A B}
    (O : P.Orientation) (O' : P'.Orientation) :
    O.MiddleLinkIso O' = Nonempty (MiddleLinkIsoData O O') := by rfl

@[simp, grind =] theorem Orientation.middleLinkIso_iff {P P' : ProductSubstructure A B}
    {O : P.Orientation} {O' : P'.Orientation} :
    O.MiddleLinkIso O' ↔ Nonempty (MiddleLinkIsoData O O') := by rfl

private lemma hasIncidentArcTag_taikoIsoData_imp {P P' : ProductSubstructure A B}
    {O : P.Orientation} {O' : P'.Orientation} (d : Orientation.TaikoIsoData O O')
    {v w : A ⊕ B} {m : P.MiddleVert} (ht : O.HasIncidentArcTag v w m) :
    O'.HasIncidentArcTag (Equiv.sumCongr d.permA d.permB v) (Equiv.sumCongr d.permA d.permB w)
      (d.middleVertEquiv m) := by
  rcases m with ⟨c, s⟩; rcases v with a₁ | b₁ <;> rcases w with a₂ | b₂ <;> cases s
  · rcases ht with ⟨h, ha, rfl⟩; obtain ⟨h', hdir, hcol⟩ := d.map_horizA h ha
    cases hs : d.sign (P.colorMap (Sum.inl ⟨s(a₂, a₁), h⟩))
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hdir
      simp only [Equiv.sumCongr_apply, Sum.map_inl,
        Orientation.TaikoIsoData.middleVertEquiv_apply, hs, Bool.false_eq_true, ↓reduceIte,
        MiddleDir.swap_inDir, Orientation.hasIncidentArcTag_inl_inl_outDir]
      exact ⟨h'.symm, hdir,
        (congrArg (P'.colorMap ∘ Sum.inl) (Subtype.ext Sym2.eq_swap)).trans hcol⟩
    · simp only [hs, ↓reduceIte] at hdir
      simp only [Equiv.sumCongr_apply, Sum.map_inl,
        Orientation.TaikoIsoData.middleVertEquiv_apply, hs, ↓reduceIte,
        Orientation.hasIncidentArcTag_inl_inl_inDir]
      exact ⟨h', hdir, hcol⟩
  · rcases ht with ⟨h, ha, rfl⟩; obtain ⟨h', hdir, hcol⟩ := d.map_horizA h ha
    cases hs : d.sign (P.colorMap (Sum.inl ⟨s(a₁, a₂), h⟩))
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hdir
      simp only [Equiv.sumCongr_apply, Sum.map_inl,
        Orientation.TaikoIsoData.middleVertEquiv_apply, hs, Bool.false_eq_true, ↓reduceIte,
        MiddleDir.swap_outDir, Orientation.hasIncidentArcTag_inl_inl_inDir]
      exact ⟨h'.symm, hdir,
        (congrArg (P'.colorMap ∘ Sum.inl) (Subtype.ext Sym2.eq_swap)).trans hcol⟩
    · simp only [hs, ↓reduceIte] at hdir
      simp only [Equiv.sumCongr_apply, Sum.map_inl,
        Orientation.TaikoIsoData.middleVertEquiv_apply, hs, ↓reduceIte,
        Orientation.hasIncidentArcTag_inl_inl_outDir]
      exact ⟨h', hdir, hcol⟩
  · exact ht.elim
  · exact ht.elim
  · exact ht.elim
  · exact ht.elim
  · rcases ht with ⟨h, hb, rfl⟩; obtain ⟨h', hdir, hcol⟩ := d.map_horizB h hb
    cases hs : d.sign (P.colorMap (Sum.inr ⟨s(b₂, b₁), h⟩))
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hdir
      simp only [Equiv.sumCongr_apply, Sum.map_inr,
        Orientation.TaikoIsoData.middleVertEquiv_apply, hs, Bool.false_eq_true, ↓reduceIte,
        MiddleDir.swap_inDir, Orientation.hasIncidentArcTag_inr_inr_outDir]
      exact ⟨h'.symm, hdir,
        (congrArg (P'.colorMap ∘ Sum.inr) (Subtype.ext Sym2.eq_swap)).trans hcol⟩
    · simp only [hs, ↓reduceIte] at hdir
      simp only [Equiv.sumCongr_apply, Sum.map_inr,
        Orientation.TaikoIsoData.middleVertEquiv_apply, hs, ↓reduceIte,
        Orientation.hasIncidentArcTag_inr_inr_inDir]
      exact ⟨h', hdir, hcol⟩
  · rcases ht with ⟨h, hb, rfl⟩; obtain ⟨h', hdir, hcol⟩ := d.map_horizB h hb
    cases hs : d.sign (P.colorMap (Sum.inr ⟨s(b₁, b₂), h⟩))
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hdir
      simp only [Equiv.sumCongr_apply, Sum.map_inr,
        Orientation.TaikoIsoData.middleVertEquiv_apply, hs, Bool.false_eq_true, ↓reduceIte,
        MiddleDir.swap_outDir, Orientation.hasIncidentArcTag_inr_inr_inDir]
      exact ⟨h'.symm, hdir,
        (congrArg (P'.colorMap ∘ Sum.inr) (Subtype.ext Sym2.eq_swap)).trans hcol⟩
    · simp only [hs, ↓reduceIte] at hdir
      simp only [Equiv.sumCongr_apply, Sum.map_inr,
        Orientation.TaikoIsoData.middleVertEquiv_apply, hs, ↓reduceIte,
        Orientation.hasIncidentArcTag_inr_inr_outDir]
      exact ⟨h', hdir, hcol⟩

private lemma middleAdj_taikoIsoData_iff {P P' : ProductSubstructure A B}
    {O : P.Orientation} {O' : P'.Orientation} (d : Orientation.TaikoIsoData O O')
    (v : A ⊕ B) (m : P.MiddleVert) :
    O'.MiddleAdj (Equiv.sumCongr d.permA d.permB v) (d.middleVertEquiv m) ↔ O.MiddleAdj v m := by
  rw [O'.middleAdj_iff_exists_arcTag, O.middleAdj_iff_exists_arcTag]
  refine ⟨fun ⟨w', hw'⟩ ↦ ⟨(Equiv.sumCongr d.permA d.permB).symm w', ?_⟩,
    fun ⟨w, hw⟩ ↦ ⟨Equiv.sumCongr d.permA d.permB w, hasIncidentArcTag_taikoIsoData_imp d hw⟩⟩
  have h := hasIncidentArcTag_taikoIsoData_imp d.symm hw'
  have hm : d.symm.middleVertEquiv (d.middleVertEquiv m) = m := by
    rcases m with ⟨c, _⟩; simp [Orientation.TaikoIsoData.symm]; cases d.sign c <;> simp
  rw [hm] at h; simpa [Orientation.TaikoIsoData.symm] using h

/-- Every taiko isomorphism canonically extends to a middle-link isomorphism. -/
def Orientation.TaikoIsoData.toMiddleLinkIsoData {P P' : ProductSubstructure A B}
    {O : P.Orientation} {O' : P'.Orientation} (d : TaikoIsoData O O') :
    MiddleLinkIsoData O O' where
  toTaikoIsoData := d
  map_adj_iff := by
    rintro (v₁ | m₁) (v₂ | m₂)
    · simp
    · simpa using middleAdj_taikoIsoData_iff d v₁ m₂
    · simpa using middleAdj_taikoIsoData_iff d v₂ m₁
    · simp

/-- Graph isomorphism `O.middleLink ≃g O'.middleLink` induced by `d : TaikoIsoData O O'`. -/
def Orientation.TaikoIsoData.middleLinkGraphIso {P P' : ProductSubstructure A B}
    {O : P.Orientation} {O' : P'.Orientation} (d : TaikoIsoData O O') :
    O.middleLink ≃g O'.middleLink := d.toMiddleLinkIsoData.graphIso

lemma Orientation.TaikoIsoData.middleLinkGraphIso_def {P P' : ProductSubstructure A B}
    {O : P.Orientation} {O' : P'.Orientation} (d : TaikoIsoData O O') :
    d.middleLinkGraphIso = d.toMiddleLinkIsoData.graphIso := by rfl

@[simp, grind =] theorem Orientation.TaikoIsoData.middleLinkGraphIso_apply
    {P P' : ProductSubstructure A B} {O : P.Orientation} {O' : P'.Orientation}
    (d : TaikoIsoData O O') (u : (A ⊕ B) ⊕ P.MiddleVert) :
    d.middleLinkGraphIso u = d.middleLinkVertEquiv u := by rfl

/-- Taiko isomorphism implies middle-link isomorphism. -/
theorem Orientation.TaikoIso.middleLinkIso {P P' : ProductSubstructure A B}
    {O : P.Orientation} {O' : P'.Orientation} (h : O.TaikoIso O') : O.MiddleLinkIso O' :=
  h.map TaikoIsoData.toMiddleLinkIsoData

/-- Taiko isomorphism implies `Nonempty (O.middleLink ≃g O'.middleLink)`. -/
theorem Orientation.TaikoIso.nonempty_middleLink_iso {P P' : ProductSubstructure A B}
    {O : P.Orientation} {O' : P'.Orientation} (h : O.TaikoIso O') :
    Nonempty (O.middleLink ≃g O'.middleLink) := h.map TaikoIsoData.middleLinkGraphIso

end Isomorphisms

end ProductSubstructure

end Papers.arxiv_2501_07646
