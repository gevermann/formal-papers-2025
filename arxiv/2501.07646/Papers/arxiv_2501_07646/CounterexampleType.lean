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

public import Papers.arxiv_2501_07646.Isomorphism
public import Papers.arxiv_2501_07646.MiddleLinkBound

/-!
# Counterexample Product Structures of Type $(m, n)$ and Transpose Symmetry

Counterexample product-structure predicate `IsCounterexampleStructure`, transpose order isomorphism
exchanging the support sets $A$ and $B$ on structures, orientations, and middle links, equivalence
transport invariance of `IsCounterexampleStructure`, the type-`(m, n)` existence predicate
`HasCounterexampleOfType`, and degenerate boundary cases `1 × 1`, `0 × n`, `m × 0`, `1 × n`
(`n ≥ 2`), and `m × 1` (`m ≥ 2`), following Section 1 and
Section 4 (`\label{thm:noexampletypemn}`, lines 1372--1374) of Manisha Garg and Igor Mineyev,
*"On zero-divisors and units in group rings of torsion-free CAT(0) groups"*, `arXiv:2501.07646v2`
under standard Lean axioms.

## Main declarations

- **Counterexample predicate and transpose symmetry**:
  `ProductSubstructure.IsCounterexampleStructure`, `ProductSubstructure.transpose`,
  `ProductSubstructure.Orientation.transpose`, `ProductSubstructure.isValid_transpose_iff`,
  `ProductSubstructure.isCounterexampleStructure_transpose_iff`,
  `ProductSubstructure.Orientation.hasGirthPair_transpose_iff`,
  `ProductSubstructure.isCounterexampleStructure_mapEquiv_iff` (in `Papers.arxiv_2501_07646`).
- **Type `(m, n)` predicate and boundary cases**:
  `HasCounterexampleOfType`, `hasCounterexampleOfType_card_iff`,
  `hasCounterexampleOfType_iff_of_card`, `hasCounterexampleOfType_comm`,
  `hasCounterexampleOfType_one_one`, `hasCounterexampleOfType_zero_left`,
  `hasCounterexampleOfType_zero_right`, `not_hasCounterexampleOfType_one_left`,
  `not_hasCounterexampleOfType_one_right` (in `Papers.arxiv_2501_07646`).

## Source correspondence

- `main.tex` (`arXiv:2501.07646v2`):
  - Section 1 (lines 165--168) and Section 4 (lines 1372--1374):
    `ProductSubstructure.IsCounterexampleStructure`, `HasCounterexampleOfType`,
    `hasCounterexampleOfType_comm`.

## Source discrepancies

- In Section 4 (lines 1372--1374) and `\label{thm:noexampletypemn}` (lines 166--168), the
  definition of a counterexample of type $(m, n)$ requires a full even-or-odd partition of
  $A \times B$ satisfying $\mathsf{T}_1$--$\mathsf{T}_4$ without repeating the support-size
  assumption $m, n \ge 2$ stated in `\label{thm:27}` (line 637). Under the literal positive-integer
  definition, the degenerate $1 \times 1$ singleton structure `singletonOddPartition` satisfies
  `HasCounterexampleOfType 1 1` (while Lean's empty `Fin 0` type also satisfies
  `HasCounterexampleOfType 0 n` and `HasCounterexampleOfType m 0`, though `main.tex` line 207
  assumes nonempty finite sets), whereas for $m = 1, n \ge 2$ and $n = 1, m \ge 2$ no
  counterexample exists (`not_hasCounterexampleOfType_one_left`,
  `not_hasCounterexampleOfType_one_right`).
-/

public section

open scoped ENNReal Sym2

namespace Papers.arxiv_2501_07646
namespace ProductSubstructure
section CounterexampleAndTranspose
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Counterexample product-structure predicate: `P` is a full even-or-odd partition of `A × B`
satisfying the combinatorial validity conditions $\mathsf{T}_1$--$\mathsf{T}_4$. -/
def IsCounterexampleStructure (P : ProductSubstructure A B) : Prop :=
  P.IsFullPartition ∧ P.IsEvenOrOdd ∧ P.IsValid

lemma isCounterexampleStructure_def (P : ProductSubstructure A B) :
    P.IsCounterexampleStructure = (P.IsFullPartition ∧ P.IsEvenOrOdd ∧ P.IsValid) := by rfl

@[simp, grind =] theorem isCounterexampleStructure_iff {P : ProductSubstructure A B} :
    P.IsCounterexampleStructure ↔ P.IsFullPartition ∧ P.IsEvenOrOdd ∧ P.IsValid := .rfl

private lemma disjoint_map_of_disjoint {α β : Type*} (f : α ↪ β) {s t : Finset α}
    (h : Disjoint s t) : Disjoint (s.map f) (t.map f) := by
  classical
  refine Finset.disjoint_left.mpr fun _ hy₁ hy₂ ↦ ?_
  rcases Finset.mem_map.mp hy₁ with ⟨x₁, hx₁, rfl⟩
  rcases Finset.mem_map.mp hy₂ with ⟨_, hx₂, heq⟩
  exact Finset.disjoint_left.mp h hx₁ (f.injective heq ▸ hx₂)

/-- Order isomorphism `ProductSubstructure A B ≃o ProductSubstructure B A` swapping `(a, b)` and
`(b, a)` in every cell of `P`. -/
def transpose : ProductSubstructure A B ≃o ProductSubstructure B A where
  toFun P :=
    { cells := P.cells.map (Equiv.finsetCongr (Equiv.prodComm A B)).toEmbedding
      pairwiseDisjoint C₁ hC₁ C₂ hC₂ hne := by
        rcases Finset.mem_map.mp hC₁ with ⟨D₁, hD₁, rfl⟩
        rcases Finset.mem_map.mp hC₂ with ⟨D₂, hD₂, rfl⟩
        exact disjoint_map_of_disjoint _ (P.pairwiseDisjoint hD₁ hD₂ fun h ↦ hne (congrArg _ h))
      nonempty_of_mem _ hC := by
        rcases Finset.mem_map.mp hC with ⟨D, hD, rfl⟩; exact (P.nonempty_of_mem hD).map
      disjointVertex _ hC := by
        rcases Finset.mem_map.mp hC with ⟨D, hD, rfl⟩
        rw [isDisjointVertexCell_iff]
        intro _ he₁ _ he₂ hne
        rcases Finset.mem_map.mp he₁ with ⟨x₁, hx₁, rfl⟩
        rcases Finset.mem_map.mp he₂ with ⟨x₂, hx₂, rfl⟩
        exact (isDisjointVertexCell_iff.mp (P.disjointVertex hD) hx₁ hx₂
          fun h ↦ hne (congrArg _ h)).symm }
  invFun P :=
    { cells := P.cells.map (Equiv.finsetCongr (Equiv.prodComm B A)).toEmbedding
      pairwiseDisjoint C₁ hC₁ C₂ hC₂ hne := by
        rcases Finset.mem_map.mp hC₁ with ⟨D₁, hD₁, rfl⟩
        rcases Finset.mem_map.mp hC₂ with ⟨D₂, hD₂, rfl⟩
        exact disjoint_map_of_disjoint _ (P.pairwiseDisjoint hD₁ hD₂ fun h ↦ hne (congrArg _ h))
      nonempty_of_mem _ hC := by
        rcases Finset.mem_map.mp hC with ⟨D, hD, rfl⟩; exact (P.nonempty_of_mem hD).map
      disjointVertex _ hC := by
        rcases Finset.mem_map.mp hC with ⟨D, hD, rfl⟩
        rw [isDisjointVertexCell_iff]
        intro _ he₁ _ he₂ hne
        rcases Finset.mem_map.mp he₁ with ⟨x₁, hx₁, rfl⟩
        rcases Finset.mem_map.mp he₂ with ⟨x₂, hx₂, rfl⟩
        exact (isDisjointVertexCell_iff.mp (P.disjointVertex hD) hx₁ hx₂
          fun h ↦ hne (congrArg _ h)).symm }
  left_inv P := ProductSubstructure.ext (Finset.ext fun C ↦ by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
    refine ⟨fun ⟨_, ⟨E, hE, heq₁⟩, heq₂⟩ ↦ ?_, fun hC ↦ ⟨_, ⟨C, hC, rfl⟩, ?_⟩⟩
    · subst heq₁; subst heq₂; convert hE using 1; ext ⟨a, b⟩; simp
    · ext ⟨a, b⟩; simp)
  right_inv P := ProductSubstructure.ext (Finset.ext fun C ↦ by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
    refine ⟨fun ⟨_, ⟨E, hE, heq₁⟩, heq₂⟩ ↦ ?_, fun hC ↦ ⟨_, ⟨C, hC, rfl⟩, ?_⟩⟩
    · subst heq₁; subst heq₂; convert hE using 1; ext ⟨b, a⟩; simp
    · ext ⟨b, a⟩; simp)
  map_rel_iff' {_ _} := by
    rw [le_iff_cells_subset, le_iff_cells_subset]; exact Finset.map_subset_map

@[simp, grind =] theorem cells_transpose (P : ProductSubstructure A B) :
    P.transpose.cells = P.cells.map (Equiv.finsetCongr (Equiv.prodComm A B)).toEmbedding := by rfl

lemma cells_transpose_def (P : ProductSubstructure A B) :
    P.transpose.cells = P.cells.map (Equiv.finsetCongr (Equiv.prodComm A B)).toEmbedding := by rfl

/-- Membership in `P.transpose.cells` corresponds to swapped-pair membership in `P.cells`. -/
@[grind =] theorem mem_cells_transpose_iff {P : ProductSubstructure A B}
    {C : Finset (B × A)} :
    C ∈ P.transpose.cells ↔ C.map (Equiv.prodComm B A).toEmbedding ∈ P.cells := by
  rw [cells_transpose]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
  refine ⟨fun ⟨D, hD, heq⟩ ↦ ?_, fun h ↦ ⟨C.map (Equiv.prodComm B A).toEmbedding, h, ?_⟩⟩
  · subst heq; convert hD using 1; ext ⟨a, b⟩; simp
  · ext ⟨b, a⟩; simp

@[simp, grind =] theorem transpose_symm :
    (transpose : ProductSubstructure A B ≃o ProductSubstructure B A).symm = transpose :=
  OrderIso.ext rfl

@[simp, grind =] theorem transpose_transpose (P : ProductSubstructure A B) :
    P.transpose.transpose = P := by
  nth_rw 1 [← transpose_symm]
  exact transpose.symm_apply_apply P

@[simp] theorem undirHorizGraphA_transpose (P : ProductSubstructure A B) :
    P.transpose.undirHorizGraphA = P.undirHorizGraphB := by
  ext b b'; simp only [undirHorizGraphA_adj, undirHorizGraphB_adj]
  refine ⟨fun ⟨a, a', C, hC, hc, h1, h2, hne⟩ ↦
      ⟨a, a', C.map (Equiv.prodComm B A).toEmbedding, mem_cells_transpose_iff.mp hC,
        by simpa using hc, Finset.mem_map.mpr ⟨(b, a), h1, rfl⟩,
        Finset.mem_map.mpr ⟨(b', a'), h2, rfl⟩,
        fun h ↦ hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))⟩,
    fun ⟨a, a', C, hC, hc, h1, h2, hne⟩ ↦
      ⟨a, a', C.map (Equiv.prodComm A B).toEmbedding,
        by rw [mem_cells_transpose_iff]; convert hC using 1; ext ⟨x, y⟩; simp,
        by simpa using hc, Finset.mem_map.mpr ⟨(a, b), h1, rfl⟩,
        Finset.mem_map.mpr ⟨(a', b'), h2, rfl⟩,
        fun h ↦ hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))⟩⟩

@[simp] theorem undirHorizGraphB_transpose (P : ProductSubstructure A B) :
    P.transpose.undirHorizGraphB = P.undirHorizGraphA := by
  simpa using (undirHorizGraphA_transpose P.transpose).symm

/-- Transpose of an orientation `O : P.Orientation`, swapping `horizA` and `horizB`. -/
def Orientation.transpose {P : ProductSubstructure A B} (O : P.Orientation) :
    P.transpose.Orientation where
  horizA := O.horizB
  horizB := O.horizA
  isOrientationA := by rw [undirHorizGraphA_transpose]; exact O.isOrientationB
  isOrientationB := by rw [undirHorizGraphB_transpose]; exact O.isOrientationA
  compat C hC hc b b' a a' h1 h2 hne :=
    (O.compat (mem_cells_transpose_iff.mp hC) (by simpa using hc)
      (Finset.mem_map.mpr ⟨(b, a), h1, rfl⟩) (Finset.mem_map.mpr ⟨(b', a'), h2, rfl⟩)
      (fun h ↦ hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))).imp And.symm And.symm

@[simp, grind =] theorem Orientation.transpose_horizA {P : ProductSubstructure A B}
    (O : P.Orientation) : O.transpose.horizA = O.horizB := by rfl

@[simp, grind =] theorem Orientation.transpose_horizB {P : ProductSubstructure A B}
    (O : P.Orientation) : O.transpose.horizB = O.horizA := by rfl

/-- Orientability is invariant under `ProductSubstructure.transpose`. -/
@[grind =] theorem isOrientable_transpose_iff {P : ProductSubstructure A B} :
    P.transpose.IsOrientable ↔ P.IsOrientable :=
  ⟨fun ⟨O⟩ ↦ ⟨by simpa using O.transpose⟩, fun ⟨O⟩ ↦ ⟨O.transpose⟩⟩

private lemma isFullPartition_transpose {P : ProductSubstructure A B}
    (hfull : P.IsFullPartition) : P.transpose.IsFullPartition := fun ⟨b, a⟩ ↦ by
  obtain ⟨C, hC, hab⟩ := P.isFullPartition_iff.mp hfull (a, b)
  refine ⟨C.map (Equiv.prodComm A B).toEmbedding, ?_, Finset.mem_map.mpr ⟨(a, b), hab, rfl⟩⟩
  rw [mem_cells_transpose_iff]; convert hC using 1; ext ⟨x, y⟩; simp

/-- `IsFullPartition` is invariant under `ProductSubstructure.transpose`. -/
@[grind =] theorem isFullPartition_transpose_iff {P : ProductSubstructure A B} :
    P.transpose.IsFullPartition ↔ P.IsFullPartition :=
  ⟨fun h ↦ by simpa using isFullPartition_transpose h, isFullPartition_transpose⟩

private lemma isEven_transpose {P : ProductSubstructure A B} (heven : P.IsEven) :
    P.transpose.IsEven := fun _ hC ↦ by
  simpa using P.isEven_iff.mp heven _ (mem_cells_transpose_iff.mp hC)

/-- `IsEven` is invariant under `ProductSubstructure.transpose`. -/
@[grind =] theorem isEven_transpose_iff {P : ProductSubstructure A B} :
    P.transpose.IsEven ↔ P.IsEven :=
  ⟨fun h ↦ by simpa using isEven_transpose h, isEven_transpose⟩

private lemma isOdd_transpose {P : ProductSubstructure A B} (hodd : P.IsOdd) :
    P.transpose.IsOdd := by
  rw [isOdd_iff] at hodd ⊢
  obtain ⟨⟨C₀, ⟨hC₀, hc₀⟩, huniq⟩, hcards⟩ := hodd
  refine ⟨⟨C₀.map (Equiv.prodComm A B).toEmbedding, ⟨?_, by simpa using hc₀⟩, ?_⟩,
    fun C hC ↦ by simpa using hcards _ (mem_cells_transpose_iff.mp hC)⟩
  · rw [mem_cells_transpose_iff]; convert hC₀ using 1; ext ⟨x, y⟩; simp
  · intro C ⟨hC, hc⟩
    have hmap := congrArg (Finset.map (Equiv.prodComm A B).toEmbedding)
      (huniq (C.map (Equiv.prodComm B A).toEmbedding)
        ⟨mem_cells_transpose_iff.mp hC, by simpa using hc⟩)
    convert hmap using 1; ext ⟨b, a⟩; simp

/-- `IsOdd` is invariant under `ProductSubstructure.transpose`. -/
@[grind =] theorem isOdd_transpose_iff {P : ProductSubstructure A B} :
    P.transpose.IsOdd ↔ P.IsOdd :=
  ⟨fun h ↦ by simpa using isOdd_transpose h, isOdd_transpose⟩

/-- `IsEvenOrOdd` is invariant under `ProductSubstructure.transpose`. -/
@[grind =] theorem isEvenOrOdd_transpose_iff {P : ProductSubstructure A B} :
    P.transpose.IsEvenOrOdd ↔ P.IsEvenOrOdd := by
  rw [isEvenOrOdd_iff, isEvenOrOdd_iff, isEven_transpose_iff, isOdd_transpose_iff]

private def horizEdgeTransposeEquiv (P : ProductSubstructure A B) :
    P.HorizEdge ≃ P.transpose.HorizEdge where
  toFun
    | Sum.inl ⟨e, he⟩ => Sum.inr ⟨e, by rwa [undirHorizGraphB_transpose]⟩
    | Sum.inr ⟨e, he⟩ => Sum.inl ⟨e, by rwa [undirHorizGraphA_transpose]⟩
  invFun
    | Sum.inl ⟨e, he⟩ => Sum.inr ⟨e, by rwa [undirHorizGraphA_transpose] at he⟩
    | Sum.inr ⟨e, he⟩ => Sum.inl ⟨e, by rwa [undirHorizGraphB_transpose] at he⟩
  left_inv := by rintro (⟨e, he⟩ | ⟨e, he⟩) <;> rfl
  right_inv := by rintro (⟨e, he⟩ | ⟨e, he⟩) <;> rfl

private lemma cellLinked_horizEdgeTranspose {P : ProductSubstructure A B}
    {e₁ e₂ : P.HorizEdge} (h : P.CellLinked e₁ e₂) :
    P.transpose.CellLinked (horizEdgeTransposeEquiv P e₁) (horizEdgeTransposeEquiv P e₂) := by
  have hstep {a a' : A} {b b' : B} {C : Finset (A × B)} (hC : C ∈ P.cells) (hc : C.card = 2)
      (h1 : (a, b) ∈ C) (h2 : (a', b') ∈ C) (hne : (a, b) ≠ (a', b')) :
      P.transpose.CellLinked
        (horizEdgeTransposeEquiv P (Sum.inl ⟨s(a, a'), ⟨b, b', C, hC, hc, h1, h2, hne⟩⟩))
        (horizEdgeTransposeEquiv P (Sum.inr ⟨s(b, b'), ⟨a, a', C, hC, hc, h1, h2, hne⟩⟩)) :=
    .inr ⟨b, b', a, a', C.map (Equiv.prodComm A B).toEmbedding,
      by rw [mem_cells_transpose_iff]; convert hC using 1; ext ⟨x, y⟩; simp,
      by simpa using hc, Finset.mem_map.mpr ⟨(a, b), h1, rfl⟩,
      Finset.mem_map.mpr ⟨(a', b'), h2, rfl⟩,
      fun h ↦ hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)), rfl, rfl⟩
  rcases h with ⟨_, _, _, _, _, hC, hc, h1, h2, hne, rfl, rfl⟩ |
      ⟨_, _, _, _, _, hC, hc, h1, h2, hne, rfl, rfl⟩
  exacts [hstep hC hc h1 h2 hne, (hstep hC hc h1 h2 hne).symm]

private lemma cellLinked_horizEdgeTranspose_symm {P : ProductSubstructure A B}
    {e₁ e₂ : P.transpose.HorizEdge} (h : P.transpose.CellLinked e₁ e₂) :
    P.CellLinked ((horizEdgeTransposeEquiv P).symm e₁) ((horizEdgeTransposeEquiv P).symm e₂) := by
  have hstep {b b' : B} {a a' : A} {C : Finset (B × A)} (hC : C ∈ P.transpose.cells)
      (hc : C.card = 2) (h1 : (b, a) ∈ C) (h2 : (b', a') ∈ C) (hne : (b, a) ≠ (b', a')) :
      P.CellLinked
        ((horizEdgeTransposeEquiv P).symm (Sum.inl ⟨s(b, b'), ⟨a, a', C, hC, hc, h1, h2, hne⟩⟩))
        ((horizEdgeTransposeEquiv P).symm (Sum.inr ⟨s(a, a'), ⟨b, b', C, hC, hc, h1, h2, hne⟩⟩)) :=
    .inr ⟨a, a', b, b', C.map (Equiv.prodComm B A).toEmbedding, mem_cells_transpose_iff.mp hC,
      by simpa using hc, Finset.mem_map.mpr ⟨(b, a), h1, rfl⟩,
      Finset.mem_map.mpr ⟨(b', a'), h2, rfl⟩,
      fun h ↦ hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)), rfl, rfl⟩
  rcases h with ⟨_, _, _, _, _, hC, hc, h1, h2, hne, rfl, rfl⟩ |
      ⟨_, _, _, _, _, hC, hc, h1, h2, hne, rfl, rfl⟩
  exacts [hstep hC hc h1 h2 hne, (hstep hC hc h1 h2 hne).symm]

private def colorTransposeEquiv (P : ProductSubstructure A B) : P.Color ≃ P.transpose.Color where
  toFun := Quotient.lift (fun e ↦ P.transpose.colorMap (horizEdgeTransposeEquiv P e)) fun _ _ h ↦ by
    induction h with
    | rel _ _ hxy =>
      rw [colorMap_def]
      exact Quotient.sound (Relation.EqvGen.rel _ _ (cellLinked_horizEdgeTranspose hxy))
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  invFun := Quotient.lift (fun e ↦ P.colorMap ((horizEdgeTransposeEquiv P).symm e)) fun _ _ h ↦ by
    induction h with
    | rel _ _ hxy =>
      rw [colorMap_def]
      exact Quotient.sound (Relation.EqvGen.rel _ _ (cellLinked_horizEdgeTranspose_symm hxy))
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  left_inv c := by
    induction c using Quotient.ind with | _ e =>
    change P.colorMap ((horizEdgeTransposeEquiv P).symm (horizEdgeTransposeEquiv P e)) =
      P.colorMap e
    rw [Equiv.symm_apply_apply]
  right_inv c := by
    induction c using Quotient.ind with | _ e =>
    change P.transpose.colorMap (horizEdgeTransposeEquiv P ((horizEdgeTransposeEquiv P).symm e)) =
      P.transpose.colorMap e
    rw [Equiv.apply_symm_apply]

private lemma middleAdj_transpose_iff {P : ProductSubstructure A B} (O : P.Orientation)
    (v : A ⊕ B) (c : P.Color) (d : MiddleDir) :
    O.transpose.MiddleAdj v.swap (colorTransposeEquiv P c, d) ↔ O.MiddleAdj v (c, d) := by
  rcases v with a | b <;> cases d <;>
    simp only [Sum.swap_inl, Sum.swap_inr,
      Orientation.middleAdj_inl_outDir, Orientation.middleAdj_inl_inDir,
      Orientation.middleAdj_inr_outDir, Orientation.middleAdj_inr_inDir,
      Orientation.transpose_horizA, Orientation.transpose_horizB]
  · exact ⟨fun ⟨a', ha, hd, hc⟩ ↦ ⟨a', by simpa using ha, hd, (colorTransposeEquiv P).injective hc⟩,
      fun ⟨a', ha, hd, hc⟩ ↦ ⟨a', by simpa using ha, hd, by rw [← hc]; rfl⟩⟩
  · exact ⟨fun ⟨a', ha, hd, hc⟩ ↦ ⟨a', by simpa using ha, hd, (colorTransposeEquiv P).injective hc⟩,
      fun ⟨a', ha, hd, hc⟩ ↦ ⟨a', by simpa using ha, hd, by rw [← hc]; rfl⟩⟩
  · exact ⟨fun ⟨b', hb, hd, hc⟩ ↦ ⟨b', by simpa using hb, hd, (colorTransposeEquiv P).injective hc⟩,
      fun ⟨b', hb, hd, hc⟩ ↦ ⟨b', by simpa using hb, hd, by rw [← hc]; rfl⟩⟩
  · exact ⟨fun ⟨b', hb, hd, hc⟩ ↦ ⟨b', by simpa using hb, hd, (colorTransposeEquiv P).injective hc⟩,
      fun ⟨b', hb, hd, hc⟩ ↦ ⟨b', by simpa using hb, hd, by rw [← hc]; rfl⟩⟩

private def middleLinkTransposeIso {P : ProductSubstructure A B} (O : P.Orientation) :
    O.middleLink ≃g O.transpose.middleLink where
  toEquiv := (Equiv.sumComm A B).sumCongr ((colorTransposeEquiv P).prodCongr (Equiv.refl MiddleDir))
  map_rel_iff' := by
    rintro (v₁ | ⟨c₁, d₁⟩) (v₂ | ⟨c₂, d₂⟩) <;> simp [middleAdj_transpose_iff]

private lemma isValid_transpose {P : ProductSubstructure A B} (hval : P.IsValid) :
    P.transpose.IsValid := by
  rw [isValid_iff_exists_hasNoFold_and_hasTripleGirth] at hval ⊢
  obtain ⟨O, ⟨hf1, hf2, hf3, hf4⟩, htg⟩ := hval
  refine ⟨O.transpose,
    ⟨fun b b₁ b₂ h₁ h₂ hb₁ hb₂ hc ↦ hf3 b b₁ b₂ (by simpa using h₁) (by simpa using h₂) hb₁ hb₂
        ((colorTransposeEquiv P).injective hc),
     fun b b₁ b₂ h₁ h₂ hb₁ hb₂ hc ↦ hf4 b b₁ b₂ (by simpa using h₁) (by simpa using h₂) hb₁ hb₂
        ((colorTransposeEquiv P).injective hc),
     fun a a₁ a₂ h₁ h₂ ha₁ ha₂ hc ↦ hf1 a a₁ a₂ (by simpa using h₁) (by simpa using h₂) ha₁ ha₂
        ((colorTransposeEquiv P).injective hc),
     fun a a₁ a₂ h₁ h₂ ha₁ ha₂ hc ↦ hf2 a a₁ a₂ (by simpa using h₁) (by simpa using h₂) ha₁ ha₂
        ((colorTransposeEquiv P).injective hc)⟩, ?_⟩
  have hug : ugirth O.transpose.horizAB = ugirth O.horizAB := by
    rw [O.transpose.ugirth_horizAB, O.ugirth_horizAB, undirHorizGraphA_transpose,
      undirHorizGraphB_transpose, min_comm]
  have hml : halfGirth O.transpose.middleLink = halfGirth O.middleLink :=
    (halfGirth_eq_of_iso (middleLinkTransposeIso O)).symm
  rw [Orientation.hasTripleGirth_def, Orientation.hasGirthPair_def,
    Orientation.hasGirthPair_def, Orientation.hasGirthPair_def] at htg ⊢
  rwa [hug, hml]

/-- Transpose invariance of combinatorial validity (`IsValid`). -/
@[grind =] theorem isValid_transpose_iff {P : ProductSubstructure A B} :
    P.transpose.IsValid ↔ P.IsValid :=
  ⟨fun h ↦ by simpa using isValid_transpose h, isValid_transpose⟩

/-- Transpose invariance of `IsCounterexampleStructure`. -/
@[grind =] theorem isCounterexampleStructure_transpose_iff {P : ProductSubstructure A B} :
    P.transpose.IsCounterexampleStructure ↔ P.IsCounterexampleStructure := by
  rw [isCounterexampleStructure_iff, isCounterexampleStructure_iff, isFullPartition_transpose_iff,
    isEvenOrOdd_transpose_iff, isValid_transpose_iff]

/-- Transpose invariance of `HasGirthPair p q`. -/
@[grind =] theorem Orientation.hasGirthPair_transpose_iff {P : ProductSubstructure A B}
    (O : P.Orientation) (p q : ℕ) :
    O.transpose.HasGirthPair p q ↔ O.HasGirthPair p q := by
  rw [O.transpose.hasGirthPair_def, O.hasGirthPair_def, O.transpose.ugirth_horizAB,
    O.ugirth_horizAB, undirHorizGraphA_transpose, undirHorizGraphB_transpose, min_comm,
    ← halfGirth_eq_of_iso (middleLinkTransposeIso O)]

end CounterexampleAndTranspose

section MapEquivTransport
variable {A A' B B' : Type*} [Fintype A] [Fintype A'] [Fintype B] [Fintype B']

/-- `IsCounterexampleStructure` is invariant under equivalence transport `(eA, eB)`. -/
@[grind =] theorem isCounterexampleStructure_mapEquiv_iff (eA : A ≃ A') (eB : B ≃ B')
    (P : ProductSubstructure A B) :
    (P.mapEquiv eA eB).IsCounterexampleStructure ↔ P.IsCounterexampleStructure := by
  rw [isCounterexampleStructure_iff, isCounterexampleStructure_iff,
    isFullPartition_mapEquiv_iff, isEvenOrOdd_mapEquiv_iff, isValid_mapEquiv_iff]

end MapEquivTransport
end ProductSubstructure

section TypeMN

/-- Existence of a counterexample structure of type `(m, n)` (a full even-or-odd partition of
`Fin m × Fin n` satisfying $\mathsf{T}_1$--$\mathsf{T}_4$). -/
def HasCounterexampleOfType (m n : ℕ) : Prop :=
  ∃ P : ProductSubstructure (Fin m) (Fin n), P.IsCounterexampleStructure

lemma hasCounterexampleOfType_def (m n : ℕ) :
    HasCounterexampleOfType m n =
      ∃ P : ProductSubstructure (Fin m) (Fin n), P.IsCounterexampleStructure := by rfl

@[simp, grind =] theorem hasCounterexampleOfType_iff {m n : ℕ} :
    HasCounterexampleOfType m n ↔
      ∃ P : ProductSubstructure (Fin m) (Fin n), P.IsCounterexampleStructure := .rfl

/-- Equivalence between `HasCounterexampleOfType (Fintype.card A) (Fintype.card B)` and existence
of a counterexample structure on arbitrary finite types `A` and `B`. -/
theorem hasCounterexampleOfType_card_iff (A B : Type*) [Fintype A] [Fintype B] :
    HasCounterexampleOfType (Fintype.card A) (Fintype.card B) ↔
      ∃ P : ProductSubstructure A B, P.IsCounterexampleStructure := by
  let eA := Fintype.equivFin A
  let eB := Fintype.equivFin B
  exact ⟨fun ⟨P, hP⟩ ↦ ⟨P.mapEquiv eA.symm eB.symm,
      (P.isCounterexampleStructure_mapEquiv_iff eA.symm eB.symm).mpr hP⟩,
    fun ⟨P, hP⟩ ↦ ⟨P.mapEquiv eA eB,
      (P.isCounterexampleStructure_mapEquiv_iff eA eB).mpr hP⟩⟩

/-- Equivalence between `HasCounterexampleOfType m n` and existence of a counterexample structure
on finite types `A, B` of cardinalities `m, n`. -/
theorem hasCounterexampleOfType_iff_of_card {A B : Type*} [Fintype A] [Fintype B] {m n : ℕ}
    (hA : Fintype.card A = m) (hB : Fintype.card B = n) :
    HasCounterexampleOfType m n ↔ ∃ P : ProductSubstructure A B, P.IsCounterexampleStructure := by
  subst hA; subst hB; exact hasCounterexampleOfType_card_iff A B

/-- Transpose symmetry: `HasCounterexampleOfType m n` holds if and only if
`HasCounterexampleOfType n m` holds. -/
theorem hasCounterexampleOfType_comm (m n : ℕ) :
    HasCounterexampleOfType m n ↔ HasCounterexampleOfType n m :=
  ⟨fun ⟨P, hP⟩ ↦ ⟨P.transpose, P.isCounterexampleStructure_transpose_iff.mpr hP⟩,
    fun ⟨P, hP⟩ ↦ ⟨P.transpose, P.isCounterexampleStructure_transpose_iff.mpr hP⟩⟩

/-- Degenerate `1 × 1` boundary case: `singletonOddPartition` witnesses
`HasCounterexampleOfType 1 1`. -/
theorem hasCounterexampleOfType_one_one : HasCounterexampleOfType 1 1 :=
  ⟨singletonOddPartition, isFullPartition_singletonOddPartition,
    isEvenOrOdd_singletonOddPartition, isValid_singletonOddPartition⟩

/-- Degenerate `0 × n` boundary case: the empty product structure on `Fin 0 × Fin n` vacuously
satisfies `HasCounterexampleOfType 0 n`. -/
theorem hasCounterexampleOfType_zero_left (n : ℕ) : HasCounterexampleOfType 0 n := by
  refine ⟨⊥, ProductSubstructure.isCounterexampleStructure_iff.mpr
    ⟨ProductSubstructure.isFullPartition_iff.mpr fun e ↦ Fin.elim0 e.1,
      ProductSubstructure.isEvenOrOdd_iff.mpr (.inl (ProductSubstructure.isEven_iff.mpr
        fun _ hC ↦ by simp at hC)), ?_⟩⟩
  rw [ProductSubstructure.isValid_iff_exists_hasNoFold_and_hasTripleGirth]
  have hA : (⊥ : ProductSubstructure (Fin 0) (Fin n)).undirHorizGraphA = ⊥ := by
    ext a; exact Fin.elim0 a
  have hB : (⊥ : ProductSubstructure (Fin 0) (Fin n)).undirHorizGraphB = ⊥ := by ext _ _; simp
  let O : (⊥ : ProductSubstructure (Fin 0) (Fin n)).Orientation :=
    { horizA := ⊥, horizB := ⊥
      isOrientationA := by
        rw [hA, Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
        exact ⟨by ext x; exact Fin.elim0 x, by ext x; exact Fin.elim0 x⟩
      isOrientationB := by
        rw [hB, Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
        exact ⟨by ext _ _; simp, by ext _ _; simp⟩
      compat := fun _ hC ↦ by simp at hC }
  refine ⟨O, ⟨fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a,
    fun _ _ _ _ _ hb ↦ by simp [O] at hb, fun _ _ _ _ _ hb ↦ by simp [O] at hb⟩, ?_⟩
  have hml : O.middleLink = ⊥ := by
    ext u v
    rcases u with (a | b) | ⟨c, _ | _⟩ <;> rcases v with (a' | b') | ⟨c', _ | _⟩ <;> simp [O]
  rw [O.hasTripleGirth_def]; refine .inl ?_
  rw [O.hasGirthPair_def, O.ugirth_horizAB, hA, hB, hml]; simp

/-- Degenerate `m × 0` boundary case: `HasCounterexampleOfType m 0` holds vacuously. -/
theorem hasCounterexampleOfType_zero_right (m : ℕ) : HasCounterexampleOfType m 0 :=
  (hasCounterexampleOfType_comm 0 m).mp (hasCounterexampleOfType_zero_left m)

/-- No counterexample of type `(1, n)` exists when `2 ≤ n`. -/
theorem not_hasCounterexampleOfType_one_left {n : ℕ} (hn : 2 ≤ n) :
    ¬ HasCounterexampleOfType 1 n := fun ⟨P, hP⟩ ↦
  P.not_isFullPartition_and_isEvenOrOdd_of_card_left_eq_one (Fintype.card_fin 1)
    (by simpa using hn) ⟨(P.isCounterexampleStructure_iff.mp hP).1,
      (P.isCounterexampleStructure_iff.mp hP).2.1⟩

/-- No counterexample of type `(m, 1)` exists when `2 ≤ m`. -/
theorem not_hasCounterexampleOfType_one_right {m : ℕ} (hm : 2 ≤ m) :
    ¬ HasCounterexampleOfType m 1 :=
  mt (hasCounterexampleOfType_comm m 1).mp (not_hasCounterexampleOfType_one_left hm)

end TypeMN

end Papers.arxiv_2501_07646
