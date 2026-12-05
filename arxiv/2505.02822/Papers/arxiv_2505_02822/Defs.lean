module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Breuer, Caroline J Klivans, "The
   Arboricity Polynomial", arXiv:2505.02822, https://arxiv.org/abs/2505.02822. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ForestArboricity.Basic
public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Matroid.Rank
public import PaperLib.Combinatorics.MatroidColoring.ListColoring
public import Mathlib.Data.Rat.Floor

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph

/-!
# Arboricity, Independent Covers, and the Nash–Williams / Edmonds Formula

This module formalizes Section 2 of *The Arboricity Polynomial* by Felix Breuer and Caroline J.
Klivans (`arXiv:2505.02822`), establishing independent covers, graph and matroid arboricity,
graphical-to-matroid bridges, the Nash–Williams / Edmonds min-max formula, the arboricity
counting function, isomorphism invariance, and the free-matroid and 3-cycle examples.

## Main declarations

- **Independent covers and bridges**: `IsGraphIndepCover`, `IsMultigraphIndepCover`,
  `IsIndepCover`, `isGraphIndepCover_iff_isMultigraphIndepCover`,
  `isMultigraphIndepCover_iff_isIndepCover_cycleMatroid`,
  `isGraphIndepCover_iff_isIndepCover_cycleMatroid`, `exists_isIndepCover_iff_colorable`,
  `exists_isGraphIndepCover_of_le`, `exists_isIndepCover_of_le`.
- **Arboricity definitions and bridges**: `graphArboricity`, `graphArboricity_def`,
  `graphArboricity_le_iff`, `graphArboricity_eq_arboricity`, `matroidArboricity`,
  `matroidArboricity_def`, `matroidArboricity_le_iff`, `matroidArboricity_le_iff_colorable`,
  `cast_matroidArboricity_eq_chromaticNumber`, `matroidArboricity_eq_chromaticNumber_toNat`,
  `matroidArboricity_cycleMatroid_eq_graphArboricity`, `matroidArboricity_cycleMatroid_eq`.
- **Nash–Williams / Edmonds formula**: `matroidArboricity_le_iff_forall_ncard_le_mul_rk`,
  `matroidArboricity_eq_sup_ceil`.
- **Arboricity counting function and examples**: `arboricityCount`, `arboricityCount_def`,
  `arboricityCount_eq_fintypeCard`, `IsIso.arboricityCount_eq`, `arboricityCount_freeOn`,
  `arboricityCount_freeOn_univ`, `cycleMatroid_ofSimpleGraph_eq_freeOn_of_isAcyclic`,
  `arboricityCount_cycleMatroid_of_isAcyclic`, `graphArboricity_le_of_isGraphIndepCover`,
  `two_le_graphArboricity_of_not_isAcyclic`, `graphArboricity_cycleGraph_three_witness`,
  `graphArboricity_cycleGraph_three`, `matroidArboricity_cycleMatroid_cycleGraph_three`.

## Source correspondence

Corresponds to Section 2 of `Arborarxiv.tex`:
- Independent covers and existence for `m ≥ |E|`: `IsGraphIndepCover`, `IsMultigraphIndepCover`,
  `IsIndepCover`, `exists_isGraphIndepCover_of_le`, `exists_isIndepCover_of_le`.
- Graph and matroid arboricity and `a(M(G)) = a(G)`: `graphArboricity`,
  `graphArboricity_eq_arboricity`, `matroidArboricity`,
  `matroidArboricity_eq_chromaticNumber_toNat`, `matroidArboricity_cycleMatroid_eq`.
- Example 2.3: `graphArboricity_le_of_isGraphIndepCover`,
  `two_le_graphArboricity_of_not_isAcyclic`, `graphArboricity_cycleGraph_three_witness`,
  `graphArboricity_cycleGraph_three`.
- Nash–Williams / Edmonds formula: `matroidArboricity_le_iff_forall_ncard_le_mul_rk`,
  `matroidArboricity_eq_sup_ceil`.
- Arboricity counting function and free matroid / acyclic graph example: `arboricityCount`,
  `arboricityCount_freeOn`, `arboricityCount_cycleMatroid_of_isAcyclic`.

## Formalization Notes

None for Section 2.
-/

@[expose] public section

open Set
open scoped Graph Matroid

namespace Papers.arxiv_2505_02822

/-! ### 1. Independent Covers and Equivalence Bridges -/

section IndepCovers

/-- An *independent cover* of a simple graph `G` with `m` parts is an edge coloring
`g : G.edgeSet → Fin m` whose color classes all induce acyclic subgraphs (forests). -/
def IsGraphIndepCover {V : Type*} (G : SimpleGraph V) (m : ℕ) (g : G.edgeSet → Fin m) : Prop :=
  ∀ t : Fin m, (SimpleGraph.fromEdgeSet {e | ∃ he : e ∈ G.edgeSet, g ⟨e, he⟩ = t}).IsAcyclic

/-- Definitional unfolding of `IsGraphIndepCover`. -/
theorem isGraphIndepCover_def {V : Type*} (G : SimpleGraph V) (m : ℕ) (g : G.edgeSet → Fin m) :
    IsGraphIndepCover G m g ↔
      ∀ t : Fin m, (SimpleGraph.fromEdgeSet {e | ∃ he : e ∈ G.edgeSet, g ⟨e, he⟩ = t}).IsAcyclic :=
  Iff.rfl

/-- Characterization of `IsGraphIndepCover` by acyclicity of every color fiber. -/
@[simp, grind =]
theorem isGraphIndepCover_iff {V : Type*} {G : SimpleGraph V} {m : ℕ} {g : G.edgeSet → Fin m} :
    IsGraphIndepCover G m g ↔
      ∀ t : Fin m, (SimpleGraph.fromEdgeSet {e | ∃ he : e ∈ G.edgeSet, g ⟨e, he⟩ = t}).IsAcyclic :=
  Iff.rfl

/-- An *independent cover* of a multigraph `G` with `m` parts is an edge coloring
`g : E(G) → Fin m` whose color classes all restrict `G` to forests. -/
def IsMultigraphIndepCover {V β : Type*} (G : Graph V β) (m : ℕ) (g : E(G) → Fin m) : Prop :=
  ∀ t : Fin m, (G.restrict {e | ∃ he : e ∈ E(G), g ⟨e, he⟩ = t}).IsForest

/-- Definitional unfolding of `IsMultigraphIndepCover`. -/
theorem isMultigraphIndepCover_def {V β : Type*} (G : Graph V β) (m : ℕ) (g : E(G) → Fin m) :
    IsMultigraphIndepCover G m g ↔
      ∀ t : Fin m, (G.restrict {e | ∃ he : e ∈ E(G), g ⟨e, he⟩ = t}).IsForest :=
  Iff.rfl

/-- Characterization of `IsMultigraphIndepCover` by forest restriction on every color fiber. -/
@[simp, grind =]
theorem isMultigraphIndepCover_iff {V β : Type*} {G : Graph V β} {m : ℕ} {g : E(G) → Fin m} :
    IsMultigraphIndepCover G m g ↔
      ∀ t : Fin m, (G.restrict {e | ∃ he : e ∈ E(G), g ⟨e, he⟩ = t}).IsForest :=
  Iff.rfl

/-- An *independent cover* of a matroid `M` with `m` parts is a map `g : M.E → Fin m` whose color
fibers are all independent in `M`. -/
def IsIndepCover {α : Type*} (M : Matroid α) (m : ℕ) (g : M.E → Fin m) : Prop :=
  ∀ t : Fin m, M.Indep {e | ∃ he : e ∈ M.E, g ⟨e, he⟩ = t}

/-- Definitional unfolding of `IsIndepCover`. -/
theorem isIndepCover_def {α : Type*} (M : Matroid α) (m : ℕ) (g : M.E → Fin m) :
    IsIndepCover M m g ↔ ∀ t : Fin m, M.Indep {e | ∃ he : e ∈ M.E, g ⟨e, he⟩ = t} :=
  Iff.rfl

/-- Characterization of `IsIndepCover` by independence of every color fiber. -/
@[simp, grind =]
theorem isIndepCover_iff {α : Type*} {M : Matroid α} {m : ℕ} {g : M.E → Fin m} :
    IsIndepCover M m g ↔ ∀ t : Fin m, M.Indep {e | ∃ he : e ∈ M.E, g ⟨e, he⟩ = t} :=
  Iff.rfl

private lemma ofSimpleGraph_restrict_eq {V : Type*} (G : SimpleGraph V) {S : Set (Sym2 V)}
    (hS : S ⊆ G.edgeSet) :
    (Graph.ofSimpleGraph G).restrict S = Graph.ofSimpleGraph (SimpleGraph.fromEdgeSet S) := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [Graph.restrict_isLink, Graph.ofSimpleGraph_isLink, SimpleGraph.edgeSet_fromEdgeSet,
    mem_sdiff]
  constructor
  · rintro ⟨heS, rfl, heG⟩
    exact ⟨rfl, heS, G.not_isDiag_of_mem_edgeSet heG⟩
  · rintro ⟨rfl, heS, -⟩
    exact ⟨heS, rfl, hS heS⟩

/-- A coloring of the edges of `Graph.ofSimpleGraph G` is a multigraph independent cover if and
only if its restriction along `Graph.edgeSet_ofSimpleGraph` is a simple-graph independent cover of
`G`. -/
theorem isGraphIndepCover_iff_isMultigraphIndepCover {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (g : E(Graph.ofSimpleGraph G) → Fin m) :
    IsGraphIndepCover G m (fun e ↦ g ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).symm.subset e.2⟩) ↔
      IsMultigraphIndepCover (Graph.ofSimpleGraph G) m g := by
  rw [isGraphIndepCover_iff, isMultigraphIndepCover_iff]
  refine forall_congr' fun t ↦ ?_
  let S : Set (Sym2 V) := {e | ∃ he : e ∈ E(Graph.ofSimpleGraph G), g ⟨e, he⟩ = t}
  have hS : S ⊆ G.edgeSet := fun e ⟨he, _⟩ ↦ (Graph.edgeSet_ofSimpleGraph G).subset he
  have hS_eq : {e | ∃ he : e ∈ G.edgeSet,
      g ⟨e, (Graph.edgeSet_ofSimpleGraph G).symm.subset he⟩ = t} = S := by
    ext e
    simp only [S, mem_ofPred_eq]
    exact ⟨fun ⟨he, h⟩ ↦ ⟨(Graph.edgeSet_ofSimpleGraph G).symm.subset he, h⟩,
      fun ⟨he, h⟩ ↦ ⟨(Graph.edgeSet_ofSimpleGraph G).subset he, h⟩⟩
  change (SimpleGraph.fromEdgeSet _).IsAcyclic ↔ ((Graph.ofSimpleGraph G).restrict S).IsForest
  rw [hS_eq, ofSimpleGraph_restrict_eq G hS, Graph.isForest_ofSimpleGraph_iff]

/-- A multigraph independent cover of `G` is equivalently a matroid independent cover of the cycle
matroid `G.cycleMatroid`. -/
theorem isMultigraphIndepCover_iff_isIndepCover_cycleMatroid {V β : Type*} (G : Graph V β)
    (m : ℕ) (g : E(G) → Fin m) :
    IsMultigraphIndepCover G m g ↔
      IsIndepCover G.cycleMatroid m
        (fun e ↦ g ⟨e.1, G.cycleMatroid_ground.subset e.2⟩) := by
  rw [isMultigraphIndepCover_iff, isIndepCover_iff]
  refine forall_congr' fun t ↦ ?_
  rw [Graph.cycleMatroid_indep_iff]
  have hEq : {e | ∃ he : e ∈ G.cycleMatroid.E,
      g ⟨e, G.cycleMatroid_ground.subset he⟩ = t} = {e | ∃ he : e ∈ E(G), g ⟨e, he⟩ = t} := by
    ext e
    simp only [mem_ofPred_eq]
    exact ⟨fun ⟨he, h⟩ ↦ ⟨G.cycleMatroid_ground.subset he, h⟩,
      fun ⟨he, h⟩ ↦ ⟨G.cycleMatroid_ground.symm.subset he, h⟩⟩
  rw [hEq]
  refine ⟨fun hF ↦ ⟨fun e ⟨he, _⟩ ↦ he, hF⟩, fun h ↦ h.2⟩

/-- Reverse-parameterized equivalence between multigraph independent covers of `G` and matroid
independent covers of `G.cycleMatroid`. -/
theorem isMultigraphIndepCover_iff_isIndepCover_cycleMatroid' {V β : Type*} (G : Graph V β)
    (m : ℕ) (g : G.cycleMatroid.E → Fin m) :
    IsMultigraphIndepCover G m (fun e ↦ g ⟨e.1, G.cycleMatroid_ground.symm.subset e.2⟩) ↔
      IsIndepCover G.cycleMatroid m g := by
  have h := isMultigraphIndepCover_iff_isIndepCover_cycleMatroid G m
    (fun e ↦ g ⟨e.1, G.cycleMatroid_ground.symm.subset e.2⟩)
  simpa using h

/-- Combining the simple-graph/multigraph and multigraph/cycle-matroid bridges: an independent
cover of `G` is equivalently an independent cover of `(Graph.ofSimpleGraph G).cycleMatroid`. -/
theorem isGraphIndepCover_iff_isIndepCover_cycleMatroid {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (g : (Graph.ofSimpleGraph G).cycleMatroid.E → Fin m) :
    IsGraphIndepCover G m
        (fun e ↦ g ⟨e.1, (Graph.ofSimpleGraph G).cycleMatroid_ground.symm.subset
          ((Graph.edgeSet_ofSimpleGraph G).symm.subset e.2)⟩) ↔
      IsIndepCover (Graph.ofSimpleGraph G).cycleMatroid m g := by
  have h1 := isGraphIndepCover_iff_isMultigraphIndepCover G m
    (fun e ↦ g ⟨e.1, (Graph.ofSimpleGraph G).cycleMatroid_ground.symm.subset e.2⟩)
  have h2 := isMultigraphIndepCover_iff_isIndepCover_cycleMatroid' (Graph.ofSimpleGraph G) m g
  exact h1.trans h2

/-- Edge-indexed version of `isGraphIndepCover_iff_isIndepCover_cycleMatroid`. -/
theorem isGraphIndepCover_iff_isIndepCover_cycleMatroid' {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (g : G.edgeSet → Fin m) :
    IsGraphIndepCover G m g ↔
      IsIndepCover (Graph.ofSimpleGraph G).cycleMatroid m
        (fun e ↦ g ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).subset
          ((Graph.ofSimpleGraph G).cycleMatroid_ground.subset e.2)⟩) := by
  rw [← isGraphIndepCover_iff_isIndepCover_cycleMatroid]

/-- Existence of an `m`-part independent cover of a matroid `M` is equivalent to `M.Colorable m`.
-/
theorem exists_isIndepCover_iff_colorable {α : Type*} (M : Matroid α) (m : ℕ) :
    (∃ g : M.E → Fin m, IsIndepCover M m g) ↔ M.Colorable m := by
  simp only [isIndepCover_iff]
  exact (Matroid.colorable_iff_exists_isColoring_coe M m).symm

/-- Whenever `m ≥ |E(G)|` on a finite simple graph `G`, mapping each edge to a distinct label in
`Fin m` yields an independent cover of `G`. -/
theorem exists_isGraphIndepCover_of_le {V : Type*} [Finite V] (G : SimpleGraph V)
    {m : ℕ} (hm : G.edgeSet.ncard ≤ m) :
    ∃ g : G.edgeSet → Fin m, IsGraphIndepCover G m g := by
  classical
  let eqv : G.edgeSet ≃ Fin (Nat.card G.edgeSet) := Finite.equivFin G.edgeSet
  have hcard : Nat.card G.edgeSet = G.edgeSet.ncard := Nat.card_coe_set_eq G.edgeSet
  let g : G.edgeSet → Fin m :=
    fun e ↦ ⟨(eqv e).1, lt_of_lt_of_le (eqv e).2 (hcard ▸ hm)⟩
  refine ⟨g, fun t v c hc ↦ ?_⟩
  have hinj : Function.Injective g := fun e₁ e₂ he ↦
    eqv.injective (Fin.ext (by simpa [g] using congrArg Fin.val he))
  let S : Set (Sym2 V) := {e | ∃ he : e ∈ G.edgeSet, g ⟨e, he⟩ = t}
  have hsub : S.Subsingleton := by
    rintro e₁ ⟨he₁, h₁⟩ e₂ ⟨he₂, h₂⟩
    exact congrArg Subtype.val (hinj (h₁.trans h₂.symm))
  have hle1 : c.edges.toFinset.card ≤ 1 := by
    rcases hsub.eq_empty_or_singleton with hS0 | ⟨e₀, hS0⟩
    · have hcE : ∀ e ∈ c.edges, e ∈ (SimpleGraph.fromEdgeSet S).edgeSet :=
        fun e he ↦ c.edges_subset_edgeSet he
      rw [hS0, SimpleGraph.fromEdgeSet_empty, SimpleGraph.edgeSet_bot] at hcE
      have hne := hc.not_nil
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil c.edges (by simp [hne])
      exact False.elim (hcE e he)
    · have hsubF : c.edges.toFinset ⊆ {e₀} := fun e he ↦ by
        rw [Finset.mem_singleton]
        have heS : e ∈ (SimpleGraph.fromEdgeSet S).edgeSet :=
          c.edges_subset_edgeSet (List.mem_toFinset.mp he)
        rw [SimpleGraph.edgeSet_fromEdgeSet, hS0] at heS
        exact mem_singleton_iff.mp heS.1
      exact (Finset.card_le_card hsubF).trans (Finset.card_singleton _).le
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hcard_c : c.edges.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hc.isTrail.edges_nodup, SimpleGraph.Walk.length_edges]
  omega

/-- Whenever `m ≥ |E(M)|` on a finite loopless matroid `M`, an independent cover of `M` with `m`
parts always exists. -/
theorem exists_isIndepCover_of_le {α : Type*} (M : Matroid α) [M.Finite] [M.Loopless]
    {m : ℕ} (hm : M.E.ncard ≤ m) :
    ∃ g : M.E → Fin m, IsIndepCover M m g :=
  (exists_isIndepCover_iff_colorable M m).mpr ((Matroid.Loopless.colorable_ncard M).mono hm)

end IndepCovers

/-! ### 2. Graph and Matroid Arboricity and Equivalence Bridges -/

section ArboricityDefs

/-- The *arboricity* of a simple graph `G`, defined as the minimum `m : ℕ` for which `G` admits an
independent cover with `m` parts. -/
noncomputable def graphArboricity {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | ∃ g : G.edgeSet → Fin m, IsGraphIndepCover G m g}

/-- Definitional expansion of `graphArboricity`. -/
theorem graphArboricity_def {V : Type*} (G : SimpleGraph V) :
    graphArboricity G = sInf {m : ℕ | ∃ g : G.edgeSet → Fin m, IsGraphIndepCover G m g} :=
  rfl

private lemma isGraphIndepCover_mono {V : Type*} {G : SimpleGraph V} {k m : ℕ} (hkm : k ≤ m)
    {g : G.edgeSet → Fin k} (hg : IsGraphIndepCover G k g) :
    IsGraphIndepCover G m (fun e ↦ ⟨(g e).1, lt_of_lt_of_le (g e).2 hkm⟩) := by
  intro t
  by_cases ht : t.1 < k
  · have hEq : {e | ∃ he : e ∈ G.edgeSet,
        (⟨(g ⟨e, he⟩).1, lt_of_lt_of_le (g ⟨e, he⟩).2 hkm⟩ : Fin m) = t} =
        {e | ∃ he : e ∈ G.edgeSet, g ⟨e, he⟩ = ⟨t.1, ht⟩} := by
      ext e
      simp only [mem_ofPred_eq, Fin.ext_iff]
    rw [hEq]
    exact hg ⟨t.1, ht⟩
  · have hEq : {e | ∃ he : e ∈ G.edgeSet,
        (⟨(g ⟨e, he⟩).1, lt_of_lt_of_le (g ⟨e, he⟩).2 hkm⟩ : Fin m) = t} = ∅ := by
      ext e
      simp only [mem_ofPred_eq, Fin.ext_iff, mem_empty_iff_false, iff_false, not_exists]
      intro he heq
      exact ht (heq ▸ (g ⟨e, he⟩).2)
    rw [hEq, SimpleGraph.fromEdgeSet_empty]
    exact SimpleGraph.isAcyclic_bot

/-- A finite simple graph `G` has `graphArboricity G ≤ k` if and only if `G` admits an
independent cover with `k` parts. -/
theorem graphArboricity_le_iff {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    graphArboricity G ≤ k ↔ ∃ g : G.edgeSet → Fin k, IsGraphIndepCover G k g := by
  refine ⟨fun hk ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  have hne : {m : ℕ | ∃ g : G.edgeSet → Fin m, IsGraphIndepCover G m g}.Nonempty :=
    ⟨G.edgeSet.ncard, exists_isGraphIndepCover_of_le G (le_refl G.edgeSet.ncard)⟩
  obtain ⟨g₀, hg₀⟩ := Nat.sInf_mem hne
  exact ⟨_, isGraphIndepCover_mono hk hg₀⟩

/-- On finite simple graphs, `graphArboricity` coincides with `SimpleGraph.arboricity`. -/
theorem graphArboricity_eq_arboricity {V : Type*} [Finite V] (G : SimpleGraph V) :
    graphArboricity G = PaperLib.SimpleGraph.arboricity G := by
  classical
  have hset : {m : ℕ | ∃ g : G.edgeSet → Fin m, IsGraphIndepCover G m g} =
      {k : ℕ | ∃ F : Fin k → SimpleGraph V,
        (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
          Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)} := by
    ext k
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨g, hg⟩
      let F : Fin k → SimpleGraph V :=
        fun i ↦ SimpleGraph.fromEdgeSet {e | ∃ he : e ∈ G.edgeSet, g ⟨e, he⟩ = i}
      refine ⟨F, hg, ?_, ?_, ?_⟩
      · intro i
        rw [SimpleGraph.fromEdgeSet_le]
        rintro e ⟨⟨he, _⟩, -⟩
        exact he
      · refine le_antisymm (iSup_le fun i ↦ ?_) ?_
        · rw [SimpleGraph.fromEdgeSet_le]
          rintro e ⟨⟨he, _⟩, -⟩
          exact he
        · intro u v huv
          rw [SimpleGraph.iSup_adj]
          have he : s(u, v) ∈ G.edgeSet := huv
          refine ⟨g ⟨s(u, v), he⟩, ?_⟩
          rw [SimpleGraph.fromEdgeSet_adj]
          exact ⟨⟨he, rfl⟩, G.ne_of_adj huv⟩
      · intro i j hij
        rw [Set.disjoint_left]
        intro e hei hej
        rw [SimpleGraph.edgeSet_fromEdgeSet] at hei hej
        obtain ⟨⟨heG₁, hi⟩, -⟩ := hei
        obtain ⟨⟨heG₂, hj⟩, -⟩ := hej
        exact hij (hi.symm.trans hj)
    · rintro ⟨F, hAcyc, _, hSup, _⟩
      have hex (e : G.edgeSet) : ∃ i : Fin k, e.1 ∈ (F i).edgeSet := by
        have he : e.1 ∈ (⨆ i, F i).edgeSet := hSup ▸ e.2
        rwa [SimpleGraph.edgeSet_iSup, mem_iUnion] at he
      let g : G.edgeSet → Fin k := fun e ↦ Classical.choose (hex e)
      refine ⟨g, fun t ↦ (hAcyc t).anti ?_⟩
      rw [SimpleGraph.fromEdgeSet_le]
      rintro e ⟨⟨he, hgt⟩, -⟩
      exact hgt ▸ Classical.choose_spec (hex ⟨e, he⟩)
  rw [graphArboricity_def, PaperLib.SimpleGraph.arboricity_def, hset]

/-- The *arboricity* of a matroid `M`, defined as the minimum `m : ℕ` for which `M` admits an
independent cover with `m` parts. -/
noncomputable def matroidArboricity {α : Type*} (M : Matroid α) : ℕ :=
  sInf {m : ℕ | ∃ g : M.E → Fin m, IsIndepCover M m g}

/-- Definitional expansion of `matroidArboricity`. -/
theorem matroidArboricity_def {α : Type*} (M : Matroid α) :
    matroidArboricity M = sInf {m : ℕ | ∃ g : M.E → Fin m, IsIndepCover M m g} :=
  rfl

/-- A finite loopless matroid `M` has `matroidArboricity M ≤ k` if and only if `M` admits an
independent cover with `k` parts. -/
theorem matroidArboricity_le_iff {α : Type*} (M : Matroid α) [M.Finite] [M.Loopless] {k : ℕ} :
    matroidArboricity M ≤ k ↔ ∃ g : M.E → Fin k, IsIndepCover M k g := by
  refine ⟨fun hk ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  have hne : {m : ℕ | ∃ g : M.E → Fin m, IsIndepCover M m g}.Nonempty :=
    ⟨M.E.ncard, exists_isIndepCover_of_le M (le_refl M.E.ncard)⟩
  obtain ⟨g₀, hg₀⟩ := Nat.sInf_mem hne
  exact (exists_isIndepCover_iff_colorable M k).mpr
    (((exists_isIndepCover_iff_colorable M (matroidArboricity M)).mp ⟨g₀, hg₀⟩).mono hk)

/-- A finite loopless matroid `M` has `matroidArboricity M ≤ k` if and only if `M.Colorable k`. -/
theorem matroidArboricity_le_iff_colorable {α : Type*} (M : Matroid α) [M.Finite] [M.Loopless]
    {k : ℕ} :
    matroidArboricity M ≤ k ↔ M.Colorable k :=
  (matroidArboricity_le_iff M).trans (exists_isIndepCover_iff_colorable M k)

/-- For a finite loopless matroid `M`, `(matroidArboricity M : ℕ∞) = M.chromaticNumber`. -/
theorem cast_matroidArboricity_eq_chromaticNumber {α : Type*} (M : Matroid α)
    [M.Finite] [M.Loopless] :
    (matroidArboricity M : ℕ∞) = M.chromaticNumber := by
  refine le_antisymm ?_ ?_
  · rw [M.le_chromaticNumber_iff]
    intro n hn
    rw [Nat.cast_le]
    exact (matroidArboricity_le_iff_colorable M).mpr hn
  · exact ((matroidArboricity_le_iff_colorable M).mp le_rfl).chromaticNumber_le

/-- For a finite loopless matroid `M`, `matroidArboricity M = M.chromaticNumber.toNat`. -/
theorem matroidArboricity_eq_chromaticNumber_toNat {α : Type*} (M : Matroid α)
    [M.Finite] [M.Loopless] :
    matroidArboricity M = M.chromaticNumber.toNat := by
  rw [← cast_matroidArboricity_eq_chromaticNumber M, ENat.toNat_natCast]

/-- The matroid arboricity of the cycle matroid of `Graph.ofSimpleGraph G` equals
`graphArboricity G`. -/
theorem matroidArboricity_cycleMatroid_eq_graphArboricity {V : Type*} (G : SimpleGraph V) :
    matroidArboricity (Graph.ofSimpleGraph G).cycleMatroid = graphArboricity G := by
  have hset : {m : ℕ | ∃ g : (Graph.ofSimpleGraph G).cycleMatroid.E → Fin m,
        IsIndepCover (Graph.ofSimpleGraph G).cycleMatroid m g} =
      {m : ℕ | ∃ g : G.edgeSet → Fin m, IsGraphIndepCover G m g} := by
    ext m
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨_, (isGraphIndepCover_iff_isIndepCover_cycleMatroid G m g).mpr hg⟩
    · rintro ⟨g, hg⟩
      exact ⟨_, (isGraphIndepCover_iff_isIndepCover_cycleMatroid' G m g).mp hg⟩
  rw [matroidArboricity_def, graphArboricity_def, hset]

/-- For a finite simple graph `G`, the matroid arboricity of its cycle matroid recovers the
arboricity of `G`: `a(M(G)) = a(G)`. -/
theorem matroidArboricity_cycleMatroid_eq {V : Type*} [Finite V] (G : SimpleGraph V) :
    matroidArboricity (Graph.ofSimpleGraph G).cycleMatroid = PaperLib.SimpleGraph.arboricity G :=
  (matroidArboricity_cycleMatroid_eq_graphArboricity G).trans (graphArboricity_eq_arboricity G)

end ArboricityDefs

/-! ### 3. The Nash–Williams / Edmonds Arboricity Formula -/

section NashWilliamsEdmonds

/-- **Nash–Williams / Edmonds criterion**: for a finite loopless matroid `M` and `k : ℕ`,
`matroidArboricity M ≤ k` if and only if `X.ncard ≤ k * M.rk X` for every `X ⊆ M.E`. -/
theorem matroidArboricity_le_iff_forall_ncard_le_mul_rk {α : Type*} (M : Matroid α)
    [M.Finite] [M.Loopless] {k : ℕ} :
    matroidArboricity M ≤ k ↔ ∀ X ⊆ M.E, X.ncard ≤ k * M.rk X :=
  (matroidArboricity_le_iff_colorable M).trans (Matroid.colorable_iff_forall_ncard_le_mul_rk M k)

/-- **Nash–Williams / Edmonds formula**: for a finite loopless matroid `M`, `matroidArboricity M`
equals the supremum of `⌈|X| / rk(X)⌉₊` over all nonempty subsets `X ⊆ M.E`. -/
theorem matroidArboricity_eq_sup_ceil {α : Type*} (M : Matroid α) [M.Finite] [M.Loopless] :
    matroidArboricity M =
      sSup {m : ℕ | ∃ X ⊆ M.E, X.Nonempty ∧
        m = Nat.ceil ((X.ncard : ℚ) / (M.rk X : ℚ))} := by
  let S : Set ℕ := {m : ℕ | ∃ X ⊆ M.E, X.Nonempty ∧
    m = Nat.ceil ((X.ncard : ℚ) / (M.rk X : ℚ))}
  have hrk_pos : ∀ X ⊆ M.E, X.Nonempty → 0 < M.rk X := by
    intro X hXE ⟨e, heX⟩
    have hind : M.Indep {e} := Matroid.indep_singleton.mpr (M.isNonloop_of_loopless (hXE heX))
    have h1 : 1 = M.rk {e} := by rw [hind.rk_eq_ncard, ncard_singleton]
    have hle : M.rk {e} ≤ M.rk X := M.rk_mono (singleton_subset_iff.mpr heX)
    omega
  have hBdd : BddAbove S := by
    refine ⟨M.E.ncard, ?_⟩
    rintro m ⟨X, hXE, hXne, rfl⟩
    have hrk : (1 : ℚ) ≤ (M.rk X : ℚ) := by exact_mod_cast hrk_pos X hXE hXne
    have hcard : X.ncard ≤ M.E.ncard := Set.ncard_le_ncard hXE M.ground_finite
    rw [Nat.ceil_le]
    calc (X.ncard : ℚ) / (M.rk X : ℚ) ≤ (X.ncard : ℚ) / 1 :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one hrk
      _ = (X.ncard : ℚ) := div_one _
      _ ≤ (M.E.ncard : ℚ) := by exact_mod_cast hcard
  have hle_iff : ∀ k : ℕ, matroidArboricity M ≤ k ↔ sSup S ≤ k := by
    intro k
    rw [matroidArboricity_le_iff_forall_ncard_le_mul_rk]
    constructor
    · intro h
      rcases S.eq_empty_or_nonempty with hS0 | hSne
      · simp [hS0]
      · refine csSup_le hSne ?_
        rintro m ⟨X, hXE, hXne, rfl⟩
        have hpos_q : (0 : ℚ) < (M.rk X : ℚ) := Nat.cast_pos.mpr (hrk_pos X hXE hXne)
        rw [Nat.ceil_le, div_le_iff₀ hpos_q]
        exact_mod_cast h X hXE
    · intro h X hXE
      by_cases hXne : X.Nonempty
      · have hm : Nat.ceil ((X.ncard : ℚ) / (M.rk X : ℚ)) ∈ S := ⟨X, hXE, hXne, rfl⟩
        have hle := (le_csSup hBdd hm).trans h
        have hpos_q : (0 : ℚ) < (M.rk X : ℚ) := Nat.cast_pos.mpr (hrk_pos X hXE hXne)
        rw [Nat.ceil_le, div_le_iff₀ hpos_q] at hle
        exact_mod_cast hle
      · rw [not_nonempty_iff_eq_empty.mp hXne, ncard_empty]
        exact Nat.zero_le _
  exact le_antisymm ((hle_iff _).mpr le_rfl) ((hle_iff _).mp le_rfl)

end NashWilliamsEdmonds

/-! ### 4. Arboricity Counting Function, Invariance, and Examples -/

section ArboricityCounting

/-- The *arboricity counting function* `arboricityCount M k`, counting the number of independent
covers `g : M.E → Fin k` of `M`. -/
noncomputable def arboricityCount {α : Type*} (M : Matroid α) (k : ℕ) : ℕ :=
  Nat.card {g : M.E → Fin k // IsIndepCover M k g}

/-- Definitional expansion of `arboricityCount`. -/
theorem arboricityCount_def {α : Type*} (M : Matroid α) (k : ℕ) :
    arboricityCount M k = Nat.card {g : M.E → Fin k // IsIndepCover M k g} :=
  rfl

/-- When `{g : M.E → Fin k // IsIndepCover M k g}` carries a `Fintype` instance,
`arboricityCount M k` equals its `Fintype.card`. -/
@[simp]
theorem arboricityCount_eq_fintypeCard {α : Type*} (M : Matroid α) (k : ℕ)
    [Fintype {g : M.E → Fin k // IsIndepCover M k g}] :
    arboricityCount M k = Fintype.card {g : M.E → Fin k // IsIndepCover M k g} :=
  Nat.card_eq_fintype_card

private def indepCoverEquivOfIso {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) (k : ℕ) :
    {g : M.E → Fin k // IsIndepCover M k g} ≃ {h : N.E → Fin k // IsIndepCover N k h} :=
  have himg (g : M.E → Fin k) (t : Fin k) :
      e.image {a | ∃ ha : a ∈ M.E, g ⟨a, ha⟩ = t} =
        {b | ∃ hb : b ∈ N.E, (g ∘ e.toEquiv.symm) ⟨b, hb⟩ = t} := by
    ext b
    simp only [Matroid.Iso.image_def, mem_image, mem_preimage, mem_ofPred_eq, Subtype.exists]
    constructor
    · rintro ⟨w, hwN, ⟨a, haM, ⟨_, hga⟩, heq⟩, rfl⟩
      refine ⟨hwN, ?_⟩
      change g (e.toEquiv.symm ⟨w, hwN⟩) = t
      rw [← heq, e.toEquiv.symm_apply_apply]
      exact hga
    · rintro ⟨hbN, hgb⟩
      let a := e.toEquiv.symm ⟨b, hbN⟩
      refine ⟨b, hbN, ⟨a.1, a.2, ⟨a.2, ?_⟩, ?_⟩, rfl⟩
      · simpa [a] using hgb
      · exact e.toEquiv.apply_symm_apply ⟨b, hbN⟩
  have hcov (g : M.E → Fin k) :
      IsIndepCover M k g ↔ IsIndepCover N k (g ∘ e.toEquiv.symm) := by
    refine forall_congr' fun t ↦ ?_
    have hsub : {a | ∃ ha : a ∈ M.E, g ⟨a, ha⟩ = t} ⊆ M.E := fun _ ⟨ha, _⟩ ↦ ha
    rw [← e.indep_image_iff hsub, himg g t]
  { toFun := fun ⟨g, hg⟩ ↦ ⟨g ∘ e.toEquiv.symm, (hcov g).mp hg⟩
    invFun := fun ⟨h, hh⟩ ↦ ⟨h ∘ e.toEquiv, (hcov (h ∘ e.toEquiv)).mpr <| by
      simpa [Function.comp_assoc] using hh⟩
    left_inv := fun ⟨g, _⟩ ↦ Subtype.ext <| funext fun a ↦ by simp
    right_inv := fun ⟨h, _⟩ ↦ Subtype.ext <| funext fun b ↦ by simp }

/-- Matroid isomorphism preserves the arboricity counting function `arboricityCount`. -/
theorem IsIso.arboricityCount_eq {α β : Type*} {M : Matroid α} {N : Matroid β}
    (h : M.IsIso N) (k : ℕ) :
    arboricityCount M k = arboricityCount N k :=
  h.elim fun e ↦ Nat.card_congr (indepCoverEquivOfIso e k)

/-- For a finite ground set `E`, every `g : E → Fin k` is an independent cover of
`Matroid.freeOn E`, so `arboricityCount (Matroid.freeOn E) k = k ^ E.ncard`. -/
theorem arboricityCount_freeOn {α : Type*} (E : Set α) [Finite E] (k : ℕ) :
    arboricityCount (Matroid.freeOn E) k = k ^ E.ncard := by
  have heqv : {g : (Matroid.freeOn E).E → Fin k // IsIndepCover (Matroid.freeOn E) k g} ≃
      (E → Fin k) :=
    { toFun := fun g ↦ g.1
      invFun := fun g ↦ ⟨g, fun _ ↦ Matroid.freeOn_indep fun _ ⟨he, _⟩ ↦ he⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [arboricityCount_def, Nat.card_congr heqv, Nat.card_fun, Nat.card_fin, Nat.card_coe_set_eq]

/-- On a `Fintype` ground type `α`, `arboricityCount (Matroid.freeOn Set.univ) k = k ^ |α|`. -/
theorem arboricityCount_freeOn_univ {α : Type*} [Fintype α] (k : ℕ) :
    arboricityCount (Matroid.freeOn (univ : Set α)) k = k ^ Fintype.card α := by
  rw [arboricityCount_freeOn, ncard_univ, Nat.card_eq_fintype_card]

/-- If a simple graph `G` is acyclic, then `(Graph.ofSimpleGraph G).cycleMatroid` is the free
matroid on `G.edgeSet`. -/
theorem cycleMatroid_ofSimpleGraph_eq_freeOn_of_isAcyclic {V : Type*} (G : SimpleGraph V)
    (hG : G.IsAcyclic) :
    (Graph.ofSimpleGraph G).cycleMatroid = Matroid.freeOn G.edgeSet := by
  rw [Matroid.eq_freeOn_iff, Graph.cycleMatroid_ground, Graph.edgeSet_ofSimpleGraph,
    Graph.cycleMatroid_indep_iff, Graph.edgeSet_ofSimpleGraph]
  refine ⟨rfl, Subset.rfl, ?_⟩
  rw [← Graph.edgeSet_ofSimpleGraph G, Graph.restrict_self, Graph.isForest_ofSimpleGraph_iff]
  exact hG

/-- For a finite acyclic simple graph `G`, `arboricityCount (Graph.ofSimpleGraph G).cycleMatroid k`
equals `k ^ |E(G)|`. -/
theorem arboricityCount_cycleMatroid_of_isAcyclic {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.IsAcyclic) (k : ℕ) :
    arboricityCount (Graph.ofSimpleGraph G).cycleMatroid k = k ^ G.edgeSet.ncard := by
  rw [cycleMatroid_ofSimpleGraph_eq_freeOn_of_isAcyclic G hG, arboricityCount_freeOn]

/-- Any `m`-part independent cover of a simple graph `G` yields `graphArboricity G ≤ m`. -/
theorem graphArboricity_le_of_isGraphIndepCover {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {g : G.edgeSet → Fin m} (hg : IsGraphIndepCover G m g) :
    graphArboricity G ≤ m :=
  Nat.sInf_le ⟨g, hg⟩

/-- Any finite simple graph containing a cycle (`¬ G.IsAcyclic`) has arboricity at least `2`. -/
theorem two_le_graphArboricity_of_not_isAcyclic {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : ¬ G.IsAcyclic) : 2 ≤ graphArboricity G := by
  by_contra hlt
  have hle : graphArboricity G ≤ 1 := Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)
  obtain ⟨g, hg⟩ := graphArboricity_le_iff.mp hle
  have hEq : {e | ∃ he : e ∈ G.edgeSet, g ⟨e, he⟩ = 0} = G.edgeSet := by
    ext e
    simp only [mem_ofPred_eq]
    exact ⟨fun ⟨he, _⟩ ↦ he, fun he ↦ ⟨he, Subsingleton.elim _ _⟩⟩
  have h0 : (SimpleGraph.fromEdgeSet G.edgeSet).IsAcyclic := by
    simpa [hEq] using hg 0
  rw [SimpleGraph.fromEdgeSet_edgeSet] at h0
  exact hG h0

/-- Explicit 3-forest and 2-forest decompositions witnessing `a(C_3) ≤ 3`, `a(C_3) ≤ 2`, and
`2 ≤ a(C_3)`, hence `graphArboricity (SimpleGraph.cycleGraph 3) = 2`. -/
theorem graphArboricity_cycleGraph_three_witness :
    ∃ (g₃ : (SimpleGraph.cycleGraph 3).edgeSet → Fin 3)
      (g₂ : (SimpleGraph.cycleGraph 3).edgeSet → Fin 2),
      IsGraphIndepCover (SimpleGraph.cycleGraph 3) 3 g₃ ∧
      IsGraphIndepCover (SimpleGraph.cycleGraph 3) 2 g₂ ∧
      graphArboricity (SimpleGraph.cycleGraph 3) = 2 := by
  classical
  let G := SimpleGraph.cycleGraph 3
  let g₃ : G.edgeSet → Fin 3 := fun e ↦
    if e.1 = s(0, 1) then 0 else if e.1 = s(1, 2) then 1 else 2
  let g₂ : G.edgeSet → Fin 2 := fun e ↦
    if e.1 = s(0, 1) then 0 else 1
  have hedge : ∀ e : Sym2 (Fin 3), e ∈ G.edgeSet →
      e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(0, 2) := by
    intro e he
    rcases e with ⟨u, v⟩
    change G.Adj u v at he
    fin_cases u <;> fin_cases v
    · exact absurd he (G.loopless.irrefl _)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (Sym2.eq_swap)
    · exact absurd he (G.loopless.irrefl _)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Sym2.eq_swap))
    · exact Or.inr (Or.inl (Sym2.eq_swap))
    · exact absurd he (G.loopless.irrefl _)
  have hg₃ : IsGraphIndepCover G 3 g₃ := fun t v c hc ↦ by
    have hsub : {e | ∃ he : e ∈ G.edgeSet, g₃ ⟨e, he⟩ = t}.Subsingleton := by
      rintro e₁ ⟨he₁, h₁⟩ e₂ ⟨he₂, h₂⟩
      rcases hedge e₁ he₁ with rfl | rfl | rfl <;>
        rcases hedge e₂ he₂ with rfl | rfl | rfl <;>
        fin_cases t <;>
        simp_all [g₃]
    have hcard : c.edges.toFinset.card ≤ 1 := Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ by
      have hs₁ := c.edges_subset_edgeSet (List.mem_toFinset.mp he₁)
      have hs₂ := c.edges_subset_edgeSet (List.mem_toFinset.mp he₂)
      rw [SimpleGraph.edgeSet_fromEdgeSet] at hs₁ hs₂
      exact hsub hs₁.1 hs₂.1
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hcard_c : c.edges.toFinset.card = c.length := by
      rw [List.toFinset_card_of_nodup hc.isTrail.edges_nodup, SimpleGraph.Walk.length_edges]
    omega
  have hg₂ : IsGraphIndepCover G 2 g₂ := fun t v c hc ↦ by
    fin_cases t
    · have hcE : ∀ e ∈ c.edges, e = s(0, 1) := fun e he ↦ by
        have hes := c.edges_subset_edgeSet he
        rw [SimpleGraph.edgeSet_fromEdgeSet] at hes
        rcases hes.1 with ⟨heG, hgt⟩
        rcases hedge e heG with rfl | rfl | rfl
        · rfl
        · simp [g₂] at hgt
        · simp [g₂] at hgt
      have hsubF : c.edges.toFinset ⊆ {s(0, 1)} := fun e he ↦
        Finset.mem_singleton.mpr (hcE e (List.mem_toFinset.mp he))
      have hcard : c.edges.toFinset.card ≤ 1 :=
        (Finset.card_le_card hsubF).trans (Finset.card_singleton _).le
      have hlen : 3 ≤ c.length := hc.three_le_length
      have hcard_c : c.edges.toFinset.card = c.length := by
        rw [List.toFinset_card_of_nodup hc.isTrail.edges_nodup, SimpleGraph.Walk.length_edges]
      omega
    · have hle : SimpleGraph.fromEdgeSet {e | ∃ he : e ∈ G.edgeSet, g₂ ⟨e, he⟩ = 1} ≤
          G.deleteEdges {s(0, 1)} := by
        intro u v huv
        rw [SimpleGraph.fromEdgeSet_adj] at huv
        rcases huv.1 with ⟨heG, hgt⟩
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨heG, fun hmem ↦ ?_⟩
        rw [mem_singleton_iff] at hmem
        simp [g₂, hmem] at hgt
      have h01 : s((0 : Fin 3), 1) ∈ G.edgeSet := G.mem_edgeSet.mpr (by decide)
      have hAcyc :=
        PaperLib.SimpleGraph.isAcyclic_cycleGraph_deleteEdges_singleton (n := 3) (by decide) h01
      exact hAcyc.anti hle c hc
  have hnot : ¬ G.IsAcyclic := SimpleGraph.not_isAcyclic_cycleGraph (n := 3) (by decide)
  have hle2 : graphArboricity G ≤ 2 := graphArboricity_le_of_isGraphIndepCover hg₂
  have hge2 : 2 ≤ graphArboricity G := two_le_graphArboricity_of_not_isAcyclic hnot
  exact ⟨g₃, g₂, hg₃, hg₂, Nat.le_antisymm hle2 hge2⟩

/-- Concrete witness: the triangle `SimpleGraph.cycleGraph 3` has `graphArboricity = 2`. -/
theorem graphArboricity_cycleGraph_three :
    graphArboricity (SimpleGraph.cycleGraph 3) = 2 := by
  obtain ⟨_, _, _, _, h⟩ := graphArboricity_cycleGraph_three_witness
  exact h

/-- Concrete witness: the cycle matroid of `SimpleGraph.cycleGraph 3` has `matroidArboricity = 2`.
-/
theorem matroidArboricity_cycleMatroid_cycleGraph_three :
    matroidArboricity (Graph.ofSimpleGraph (SimpleGraph.cycleGraph 3)).cycleMatroid = 2 := by
  rw [matroidArboricity_cycleMatroid_eq_graphArboricity, graphArboricity_cycleGraph_three]

end ArboricityCounting

end Papers.arxiv_2505_02822
