module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun J Manattu, Aparna Lakshmanan S,
   "Erd\H{o}s Conjecture and AR-Labeling", arXiv:2502.19182 (v1), https://arxiv.org/abs/2502.19182.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumDistinct
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card

/-!
# Definitions and Vertex-Labeling Equivalence for $AR$-Labelings

Core definitions for Arun J Manattu and Aparna Lakshmanan S, *Erdős Conjecture and $AR$-Labeling*
(`arXiv:2502.19182v1`), built directly on canonical Mathlib `SimpleGraph`,
`SimpleGraph.EdgeLabeling`, and `Finset.HasDistinctSubsetSums`:

* `Papers.arxiv_2502_19182.incidentEdges`: finset of edges `e : G.edgeSet` incident on a vertex
  `v`.
* `Papers.arxiv_2502_19182.IsARVertex`: a vertex `v` is an $AR$-vertex under an edge labeling
  `f : G.EdgeLabeling ℕ` when distinct subsets of incident edges have distinct label sums.
* `Papers.arxiv_2502_19182.IsARLabeling`, `Papers.arxiv_2502_19182.IsKBoundedARLabeling`,
  `Papers.arxiv_2502_19182.IsARGraph`, `Papers.arxiv_2502_19182.arIndex`,
  `Papers.arxiv_2502_19182.IsAlmostARGraph`: $AR$-labelings, $k$-bounded $AR$-labelings into
  `Finset.Icc 1 k`, $AR$-graphs, $AR$-index $ARI(G)$, and almost $AR$-graphs ($ARI(G) = m(G) + 1$).
* `Papers.arxiv_2502_19182.IsARVertexLabeling`, `Papers.arxiv_2502_19182.isARGraph_iff_vertex`:
  the vertex-labeling formulation $g : V(G) \to S(\{1, \dots, m(G)\})$ and its exact equivalence
  with `IsARGraph G` (`arXiv:2502.19182v1`, Section 1).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for paper-level errata).
-/

@[expose] public section

namespace Papers.arxiv_2502_19182

open SimpleGraph Finset

section BasicDefs

variable {V W : Type*}

/-- The finset of edges `e : G.edgeSet` incident to vertex `v`. -/
noncomputable def incidentEdges (G : SimpleGraph V) [Fintype G.edgeSet] (v : V) :
    Finset G.edgeSet :=
  @Finset.filter G.edgeSet (fun e : G.edgeSet ↦ v ∈ e.1)
    (Classical.decPred fun e : G.edgeSet ↦ v ∈ e.1) Finset.univ

@[simp, grind =]
theorem mem_incidentEdges {G : SimpleGraph V} [Fintype G.edgeSet] {v : V} {e : G.edgeSet} :
    e ∈ incidentEdges G v ↔ v ∈ e.1 := by
  simp [incidentEdges]

/-- Cardinality of `incidentEdges G v` equals `G.degree v`. -/
theorem card_incidentEdges_eq_degree {G : SimpleGraph V} [Fintype G.edgeSet]
    (v : V) [Fintype (G.neighborSet v)] :
    (incidentEdges G v).card = G.degree v := by
  classical
  rw [← G.card_incidenceFinset_eq_degree]
  refine Finset.card_bij (fun e _ ↦ e.1)
    (fun e he ↦ G.mem_incidenceFinset.2 ⟨e.2, mem_incidentEdges.1 he⟩)
    (fun e₁ _ e₂ _ h ↦ Subtype.ext h)
    (fun s hs ↦ ?_)
  have hs' := G.mem_incidenceFinset.1 hs
  exact ⟨⟨s, hs'.1⟩, mem_incidentEdges.2 hs'.2, rfl⟩

/-- Every edge in `G.edgeSet` is incident to some vertex. -/
theorem exists_mem_incidentEdges {G : SimpleGraph V} [Fintype G.edgeSet] (e : G.edgeSet) :
    ∃ v : V, e ∈ incidentEdges G v := by
  rcases e with ⟨s, hs⟩
  obtain ⟨v, w⟩ := s
  exact ⟨v, mem_incidentEdges.2 (Sym2.mem_mk_left v w)⟩

/-- Given an edge labeling `f : G.EdgeLabeling ℕ`, vertex `v` is an $AR$-vertex if distinct subsets
of edges incident to `v` have distinct edge-weight sums. -/
def IsARVertex (G : SimpleGraph V) [Fintype G.edgeSet] (f : G.EdgeLabeling ℕ) (v : V) : Prop :=
  ((incidentEdges G v).powerset : Set (Finset G.edgeSet)).InjOn (fun S ↦ ∑ e ∈ S, f e)

/-- Definitional unfolding of `IsARVertex`. -/
theorem isARVertex_def (G : SimpleGraph V) [Fintype G.edgeSet] (f : G.EdgeLabeling ℕ) (v : V) :
    IsARVertex G f v =
      ((incidentEdges G v).powerset : Set (Finset G.edgeSet)).InjOn (fun S ↦ ∑ e ∈ S, f e) :=
  rfl

/-- Elementwise characterization of `IsARVertex`. -/
@[simp, grind =]
theorem isARVertex_iff {G : SimpleGraph V} [Fintype G.edgeSet] {f : G.EdgeLabeling ℕ} {v : V} :
    IsARVertex G f v ↔
      ∀ ⦃S⦄, S ⊆ incidentEdges G v → ∀ ⦃T⦄, T ⊆ incidentEdges G v →
        (∑ e ∈ S, f e) = (∑ e ∈ T, f e) → S = T := by
  simp [IsARVertex, Set.InjOn]

/-- An $AR$-vertex assigns distinct labels to its incident edges. -/
theorem IsARVertex.injOn_incidentEdges {G : SimpleGraph V} [Fintype G.edgeSet]
    {f : G.EdgeLabeling ℕ} {v : V} (hv : IsARVertex G f v) :
    (incidentEdges G v : Set G.edgeSet).InjOn f := by
  intro e₁ he₁ e₂ he₂ heq
  have hS : ({e₁} : Finset G.edgeSet) ⊆ incidentEdges G v := Finset.singleton_subset_iff.2 he₁
  have hT : ({e₂} : Finset G.edgeSet) ⊆ incidentEdges G v := Finset.singleton_subset_iff.2 he₂
  let f' : G.edgeSet → ℕ := f
  have hsum : (∑ e ∈ ({e₁} : Finset G.edgeSet), f' e) = ∑ e ∈ ({e₂} : Finset G.edgeSet), f' e := by
    rw [Finset.sum_singleton, Finset.sum_singleton]
    exact heq
  exact Finset.singleton_injective (isARVertex_iff.1 hv hS hT hsum)

/-- Every edge incident to an $AR$-vertex receives a positive label. -/
theorem IsARVertex.pos_of_mem {G : SimpleGraph V} [Fintype G.edgeSet]
    {f : G.EdgeLabeling ℕ} {v : V} (hv : IsARVertex G f v) {e : G.edgeSet}
    (he : e ∈ incidentEdges G v) : 0 < f e := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  let f' : G.edgeSet → ℕ := f
  have hsum : (∑ x ∈ (∅ : Finset G.edgeSet), f' x) = ∑ x ∈ ({e} : Finset G.edgeSet), f' x := by
    rw [Finset.sum_empty, Finset.sum_singleton]
    exact h0.symm
  have hfin := isARVertex_iff.1 hv (Finset.empty_subset _) (Finset.singleton_subset_iff.2 he) hsum
  exact Finset.singleton_ne_empty e hfin.symm

/-- At an $AR$-vertex `v`, the image of its incident edges under `f` has distinct subset sums. -/
theorem IsARVertex.hasDistinctSubsetSums_image {G : SimpleGraph V} [Fintype G.edgeSet]
    {f : G.EdgeLabeling ℕ} {v : V} (hv : IsARVertex G f v) :
    ((incidentEdges G v).image (fun e ↦ f e)).HasDistinctSubsetSums := by
  classical
  let f' : G.edgeSet → ℕ := f
  rw [Finset.hasDistinctSubsetSums_iff]
  intro S hS T hT hsum
  obtain ⟨S', hS', rfl⟩ := Finset.subset_image_iff.1 hS
  obtain ⟨T', hT', rfl⟩ := Finset.subset_image_iff.1 hT
  have hinj := hv.injOn_incidentEdges
  have hsum' : (∑ e ∈ S', f' e) = ∑ e ∈ T', f' e := by
    have h1 : ∑ x ∈ S'.image f', x = ∑ e ∈ S', f' e :=
      Finset.sum_image fun x hx y hy hxy ↦ hinj (hS' hx) (hS' hy) hxy
    have h2 : ∑ x ∈ T'.image f', x = ∑ e ∈ T', f' e :=
      Finset.sum_image fun x hx y hy hxy ↦ hinj (hT' hx) (hT' hy) hxy
    exact h1.symm.trans (hsum.trans h2)
  rw [isARVertex_iff.1 hv hS' hT' hsum']

/-- Conversely, if `f` is injective on edges incident to `v` and the image label set has distinct
subset sums, then `v` is an $AR$-vertex. -/
theorem isARVertex_of_injOn_of_hasDistinctSubsetSums {G : SimpleGraph V} [Fintype G.edgeSet]
    {f : G.EdgeLabeling ℕ} {v : V} (hinj : (incidentEdges G v : Set G.edgeSet).InjOn f)
    (hsd : ((incidentEdges G v).image (fun e ↦ f e)).HasDistinctSubsetSums) :
    IsARVertex G f v := by
  classical
  let f' : G.edgeSet → ℕ := f
  rw [isARVertex_iff]
  intro S hS T hT hsum
  have hSimg : S.image f' ⊆ (incidentEdges G v).image f' := Finset.image_subset_image hS
  have hTimg : T.image f' ⊆ (incidentEdges G v).image f' := Finset.image_subset_image hT
  have hsum' : ∑ x ∈ S.image f', x = ∑ x ∈ T.image f', x := by
    have h1 : ∑ x ∈ S.image f', x = ∑ e ∈ S, f' e :=
      Finset.sum_image fun x hx y hy hxy ↦ hinj (hS hx) (hS hy) hxy
    have h2 : ∑ x ∈ T.image f', x = ∑ e ∈ T, f' e :=
      Finset.sum_image fun x hx y hy hxy ↦ hinj (hT hx) (hT hy) hxy
    exact h1.trans (hsum.trans h2.symm)
  have himgeq := Finset.hasDistinctSubsetSums_iff.1 hsd hSimg hTimg hsum'
  ext e
  constructor
  · intro he
    have hfe : f' e ∈ T.image f' := himgeq ▸ Finset.mem_image_of_mem f' he
    obtain ⟨e', he'T, he'eq⟩ := Finset.mem_image.1 hfe
    rwa [hinj (hT he'T) (hS he) he'eq] at he'T
  · intro he
    have hfe : f' e ∈ S.image f' := himgeq.symm ▸ Finset.mem_image_of_mem f' he
    obtain ⟨e', he'S, he'eq⟩ := Finset.mem_image.1 hfe
    rwa [hinj (hS he'S) (hT he) he'eq] at he'S

/-- Characterization of `IsARVertex` when `f` is injective on `G.edgeSet`. -/
theorem isARVertex_iff_hasDistinctSubsetSums_of_injective {G : SimpleGraph V} [Fintype G.edgeSet]
    {f : G.EdgeLabeling ℕ} (hinj : Function.Injective f) {v : V} :
    IsARVertex G f v ↔ ((incidentEdges G v).image (fun e ↦ f e)).HasDistinctSubsetSums :=
  ⟨IsARVertex.hasDistinctSubsetSums_image,
    isARVertex_of_injOn_of_hasDistinctSubsetSums hinj.injOn⟩

/-- An $AR$-labeling of `G` is an injective edge labeling `f : G.EdgeLabeling ℕ` under which every
vertex of `G` is an $AR$-vertex (which automatically forces all edge labels to be positive). -/
def IsARLabeling (G : SimpleGraph V) [Fintype G.edgeSet] (f : G.EdgeLabeling ℕ) : Prop :=
  Function.Injective f ∧ ∀ v : V, IsARVertex G f v

/-- Definitional unfolding of `IsARLabeling`. -/
theorem isARLabeling_def (G : SimpleGraph V) [Fintype G.edgeSet] (f : G.EdgeLabeling ℕ) :
    IsARLabeling G f = (Function.Injective f ∧ ∀ v : V, IsARVertex G f v) := rfl

@[simp, grind =]
theorem isARLabeling_iff {G : SimpleGraph V} [Fintype G.edgeSet] {f : G.EdgeLabeling ℕ} :
    IsARLabeling G f ↔ Function.Injective f ∧ ∀ v : V, IsARVertex G f v := Iff.rfl

/-- Every edge receives a positive label under an $AR$-labeling. -/
theorem IsARLabeling.pos {G : SimpleGraph V} [Fintype G.edgeSet] {f : G.EdgeLabeling ℕ}
    (hf : IsARLabeling G f) (e : G.edgeSet) : 0 < f e := by
  obtain ⟨v, hv⟩ := exists_mem_incidentEdges e
  exact (hf.2 v).pos_of_mem hv

/-- A $k$-bounded $AR$-labeling of `G` is an $AR$-labeling taking values in `{1, 2, ..., k}`. -/
def IsKBoundedARLabeling (G : SimpleGraph V) [Fintype G.edgeSet] (k : ℕ)
    (f : G.EdgeLabeling ℕ) : Prop :=
  IsARLabeling G f ∧ ∀ e : G.edgeSet, 1 ≤ f e ∧ f e ≤ k

/-- Definitional unfolding of `IsKBoundedARLabeling`. -/
theorem isKBoundedARLabeling_def (G : SimpleGraph V) [Fintype G.edgeSet] (k : ℕ)
    (f : G.EdgeLabeling ℕ) :
    IsKBoundedARLabeling G k f = (IsARLabeling G f ∧ ∀ e : G.edgeSet, 1 ≤ f e ∧ f e ≤ k) :=
  rfl

@[simp, grind =]
theorem isKBoundedARLabeling_iff {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ}
    {f : G.EdgeLabeling ℕ} :
    IsKBoundedARLabeling G k f ↔ IsARLabeling G f ∧ ∀ e : G.edgeSet, 1 ≤ f e ∧ f e ≤ k :=
  Iff.rfl

/-- Since every edge label under an $AR$-labeling is positive, `IsKBoundedARLabeling` simplifies
to `IsARLabeling` together with `∀ e, f e ≤ k`. -/
theorem isKBoundedARLabeling_iff_le {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ}
    {f : G.EdgeLabeling ℕ} :
    IsKBoundedARLabeling G k f ↔ IsARLabeling G f ∧ ∀ e : G.edgeSet, f e ≤ k :=
  ⟨fun ⟨hf, hb⟩ ↦ ⟨hf, fun e ↦ (hb e).2⟩, fun ⟨hf, hle⟩ ↦ ⟨hf, fun e ↦ ⟨hf.pos e, hle e⟩⟩⟩

/-- Monotonicity of `IsKBoundedARLabeling` in `k`. -/
theorem IsKBoundedARLabeling.mono {G : SimpleGraph V} [Fintype G.edgeSet] {k l : ℕ}
    {f : G.EdgeLabeling ℕ} (hf : IsKBoundedARLabeling G k f) (hkl : k ≤ l) :
    IsKBoundedARLabeling G l f :=
  ⟨hf.1, fun e ↦ ⟨(hf.2 e).1, (hf.2 e).2.trans hkl⟩⟩

/-- Existence of a $k$-bounded $AR$-labeling implies `G.edgeFinset.card ≤ k`. -/
theorem IsKBoundedARLabeling.card_edgeFinset_le {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ}
    {f : G.EdgeLabeling ℕ} (hf : IsKBoundedARLabeling G k f) : G.edgeFinset.card ≤ k := by
  classical
  have hinj : ((Finset.univ : Finset G.edgeSet) : Set G.edgeSet).InjOn f := fun _ _ _ _ h ↦ hf.1.1 h
  have hsub : (Finset.univ : Finset G.edgeSet).image (fun e ↦ f e) ⊆ Finset.Icc 1 k := by
    intro y hy
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_Icc.2 (hf.2 e)
  calc
    G.edgeFinset.card = Fintype.card G.edgeSet := G.edgeFinset_card
    _ = ((Finset.univ : Finset G.edgeSet).image (fun e ↦ f e)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 k).card := Finset.card_le_card hsub
    _ = k := by simp

/-- On a graph admitting a $k$-bounded $AR$-labeling with `k = G.edgeFinset.card`, the labels
biject `G.edgeSet` onto `Finset.Icc 1 G.edgeFinset.card`. -/
theorem IsKBoundedARLabeling.exists_edge_eq {G : SimpleGraph V} [Fintype G.edgeSet]
    {f : G.EdgeLabeling ℕ} (hf : IsKBoundedARLabeling G G.edgeFinset.card f)
    {x : ℕ} (hx1 : 1 ≤ x) (hxm : x ≤ G.edgeFinset.card) :
    ∃ e : G.edgeSet, f e = x := by
  classical
  have hinj : ((Finset.univ : Finset G.edgeSet) : Set G.edgeSet).InjOn f := fun _ _ _ _ h ↦ hf.1.1 h
  have hsub : (Finset.univ : Finset G.edgeSet).image (fun e ↦ f e) ⊆
      Finset.Icc 1 G.edgeFinset.card := by
    intro y hy
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_Icc.2 (hf.2 e)
  have hcard : (Finset.Icc 1 G.edgeFinset.card).card ≤
      ((Finset.univ : Finset G.edgeSet).image (fun e ↦ f e)).card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_univ, G.card_edgeSet, Nat.card_Icc]
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hxmem : x ∈ (Finset.univ : Finset G.edgeSet).image (fun e ↦ f e) := by
    rw [heq]
    exact Finset.mem_Icc.2 ⟨hx1, hxm⟩
  obtain ⟨e, _, he⟩ := Finset.mem_image.1 hxmem
  exact ⟨e, he⟩

/-- A graph `G` is an $AR$-graph if it admits an $AR$-labeling into `{1, 2, ..., m(G)}`. -/
def IsARGraph (G : SimpleGraph V) [Fintype G.edgeSet] : Prop :=
  ∃ f : G.EdgeLabeling ℕ, IsKBoundedARLabeling G G.edgeFinset.card f

/-- Definitional unfolding of `IsARGraph`. -/
theorem isARGraph_def (G : SimpleGraph V) [Fintype G.edgeSet] :
    IsARGraph G = ∃ f : G.EdgeLabeling ℕ, IsKBoundedARLabeling G G.edgeFinset.card f := rfl

@[simp, grind =]
theorem isARGraph_iff {G : SimpleGraph V} [Fintype G.edgeSet] :
    IsARGraph G ↔ ∃ f : G.EdgeLabeling ℕ, IsKBoundedARLabeling G G.edgeFinset.card f := Iff.rfl

/-- The $AR$-index `ARI(G)` of a finite graph `G`: the minimum `k` such that `G` admits a
$k$-bounded $AR$-labeling. -/
noncomputable def arIndex (G : SimpleGraph V) [Fintype G.edgeSet] : ℕ :=
  sInf {k : ℕ | ∃ f : G.EdgeLabeling ℕ, IsKBoundedARLabeling G k f}

/-- Definitional unfolding of `arIndex`. -/
theorem arIndex_def (G : SimpleGraph V) [Fintype G.edgeSet] :
    arIndex G = sInf {k : ℕ | ∃ f : G.EdgeLabeling ℕ, IsKBoundedARLabeling G k f} := rfl

/-- Upper bound `arIndex G ≤ k` from an explicit $k$-bounded $AR$-labeling. -/
theorem arIndex_le {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ}
    {f : G.EdgeLabeling ℕ} (hf : IsKBoundedARLabeling G k f) : arIndex G ≤ k :=
  Nat.sInf_le ⟨f, hf⟩

/-- A graph `G` is an almost $AR$-graph if `ARI(G) = m(G) + 1`. -/
def IsAlmostARGraph (G : SimpleGraph V) [Fintype G.edgeSet] : Prop :=
  arIndex G = G.edgeFinset.card + 1

/-- Definitional unfolding of `IsAlmostARGraph`. -/
theorem isAlmostARGraph_def (G : SimpleGraph V) [Fintype G.edgeSet] :
    IsAlmostARGraph G = (arIndex G = G.edgeFinset.card + 1) := rfl

@[simp, grind =]
theorem isAlmostARGraph_iff {G : SimpleGraph V} [Fintype G.edgeSet] :
    IsAlmostARGraph G ↔ arIndex G = G.edgeFinset.card + 1 := Iff.rfl

/-! ### Graph Isomorphism Invariance -/

private lemma mem_mapEdgeSet_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (v : V) (e : G.edgeSet) :
    φ v ∈ (φ.mapEdgeSet e).1 ↔ v ∈ e.1 := by
  change φ v ∈ Sym2.map φ e.1 ↔ v ∈ e.1
  constructor
  · intro h
    obtain ⟨w, hw, hweq⟩ := Sym2.mem_map.1 h
    exact φ.injective hweq ▸ hw
  · intro h
    exact Sym2.mem_map.2 ⟨v, h, rfl⟩

private lemma map_incidentEdges_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (φ : G ≃g H) (v : V) :
    (incidentEdges G v).map φ.mapEdgeSet.toEmbedding = incidentEdges H (φ v) := by
  ext e
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_incidentEdges]
  constructor
  · rintro ⟨e', he', rfl⟩
    exact (mem_mapEdgeSet_iff φ v e').2 he'
  · intro he
    refine ⟨φ.mapEdgeSet.symm e, ?_, φ.mapEdgeSet.apply_symm_apply e⟩
    have hmem : φ.symm (φ v) ∈ (φ.mapEdgeSet.symm e).1 := by
      have hsym : φ.symm (φ v) ∈ (φ.symm.mapEdgeSet e).1 ↔ φ v ∈ e.1 :=
        mem_mapEdgeSet_iff φ.symm (φ v) e
      exact hsym.2 he
    simpa [φ.symm_apply_apply] using hmem

private lemma pullback_symm_toHom_pullback_toHom {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (f : G.EdgeLabeling ℕ) :
    (f.pullback φ.symm.toHom).pullback φ.toHom = f := by
  refine EdgeLabeling.ext_get fun x y hadj ↦ ?_
  simp only [EdgeLabeling.get_eq, EdgeLabeling.pullback_apply]
  congr 1
  ext : 1
  simp only [SimpleGraph.Hom.mapEdgeSet_coe]
  rw [Sym2.map_map]
  simp

/-- Graph isomorphisms preserve $AR$-vertices under edge-labeling pullback. -/
theorem isARVertex_pullback_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (φ : G ≃g H) (f : H.EdgeLabeling ℕ) (v : V) :
    IsARVertex G (f.pullback φ.toHom) v ↔ IsARVertex H f (φ v) := by
  let f' : H.edgeSet → ℕ := f
  let pf' : G.edgeSet → ℕ := f.pullback φ.toHom
  have hmap_sum : ∀ U : Finset G.edgeSet,
      ∑ e ∈ U.map φ.mapEdgeSet.toEmbedding, f' e = ∑ e ∈ U, pf' e := fun U ↦ by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun e _ ↦ rfl
  rw [isARVertex_iff, isARVertex_iff]
  have himg := map_incidentEdges_eq φ v
  constructor
  · intro h S hS T hT hsum
    have hS_sub : S ⊆ (incidentEdges G v).map φ.mapEdgeSet.toEmbedding := himg.symm ▸ hS
    have hT_sub : T ⊆ (incidentEdges G v).map φ.mapEdgeSet.toEmbedding := himg.symm ▸ hT
    obtain ⟨S', hS', rfl⟩ := Finset.subset_map_iff.1 hS_sub
    obtain ⟨T', hT', rfl⟩ := Finset.subset_map_iff.1 hT_sub
    have hsum' : ∑ e ∈ S', pf' e = ∑ e ∈ T', pf' e :=
      (hmap_sum S').symm.trans (hsum.trans (hmap_sum T'))
    rw [h hS' hT' hsum']
  · intro h S hS T hT hsum
    have hS' : S.map φ.mapEdgeSet.toEmbedding ⊆ incidentEdges H (φ v) := by
      rw [← himg]
      exact Finset.map_subset_map.2 hS
    have hT' : T.map φ.mapEdgeSet.toEmbedding ⊆ incidentEdges H (φ v) := by
      rw [← himg]
      exact Finset.map_subset_map.2 hT
    have hsum' : ∑ e ∈ S.map φ.mapEdgeSet.toEmbedding, f' e =
        ∑ e ∈ T.map φ.mapEdgeSet.toEmbedding, f' e :=
      (hmap_sum S).trans (hsum.trans (hmap_sum T).symm)
    exact Finset.map_injective φ.mapEdgeSet.toEmbedding (h hS' hT' hsum')

/-- Graph isomorphisms preserve $AR$-labelings under edge-labeling pullback. -/
theorem isARLabeling_pullback_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (φ : G ≃g H) (f : H.EdgeLabeling ℕ) :
    IsARLabeling G (f.pullback φ.toHom) ↔ IsARLabeling H f := by
  rw [isARLabeling_iff, isARLabeling_iff]
  refine and_congr ?_ ?_
  · constructor
    · intro hinj e₁ e₂ heq
      have heq' : (f.pullback φ.toHom) (φ.mapEdgeSet.symm e₁) =
          (f.pullback φ.toHom) (φ.mapEdgeSet.symm e₂) := by
        change f (φ.mapEdgeSet (φ.mapEdgeSet.symm e₁)) = f (φ.mapEdgeSet (φ.mapEdgeSet.symm e₂))
        rw [φ.mapEdgeSet.apply_symm_apply e₁, φ.mapEdgeSet.apply_symm_apply e₂]
        exact heq
      exact φ.mapEdgeSet.symm.injective (hinj heq')
    · intro hinj e₁ e₂ heq
      exact φ.mapEdgeSet.injective (hinj heq)
  · constructor
    · intro h v
      have h1 := (isARVertex_pullback_iff φ f (φ.symm v)).1 (h (φ.symm v))
      simpa using h1
    · intro h v
      exact (isARVertex_pullback_iff φ f v).2 (h (φ v))

/-- Graph isomorphisms preserve `IsKBoundedARLabeling`. -/
theorem isKBoundedARLabeling_pullback_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (φ : G ≃g H) {k : ℕ} (f : H.EdgeLabeling ℕ) :
    IsKBoundedARLabeling G k (f.pullback φ.toHom) ↔ IsKBoundedARLabeling H k f := by
  rw [isKBoundedARLabeling_iff, isKBoundedARLabeling_iff]
  refine and_congr (isARLabeling_pullback_iff φ f) ?_
  constructor
  · intro hb e
    have h1 := hb (φ.mapEdgeSet.symm e)
    change 1 ≤ f (φ.mapEdgeSet (φ.mapEdgeSet.symm e)) ∧
      f (φ.mapEdgeSet (φ.mapEdgeSet.symm e)) ≤ k at h1
    rwa [φ.mapEdgeSet.apply_symm_apply e] at h1
  · intro hb e
    exact hb (φ.mapEdgeSet e)

/-- Graph isomorphisms preserve `IsARGraph`. -/
theorem Iso.isARGraph_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (φ : G ≃g H) :
    IsARGraph G ↔ IsARGraph H := by
  have hcard := φ.card_edgeFinset_eq
  rw [isARGraph_def G, isARGraph_def H, hcard]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.pullback φ.symm.toHom, ?_⟩
    exact (isKBoundedARLabeling_pullback_iff φ (f.pullback φ.symm.toHom)).1
      ((pullback_symm_toHom_pullback_toHom φ f).symm ▸ hf)
  · rintro ⟨f, hf⟩
    exact ⟨f.pullback φ.toHom, (isKBoundedARLabeling_pullback_iff φ f).2 hf⟩

/-- Graph isomorphisms preserve `arIndex`. -/
theorem Iso.arIndex_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (φ : G ≃g H) :
    arIndex G = arIndex H := by
  rw [arIndex_def, arIndex_def]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.pullback φ.symm.toHom, ?_⟩
    exact (isKBoundedARLabeling_pullback_iff φ (f.pullback φ.symm.toHom)).1
      ((pullback_symm_toHom_pullback_toHom φ f).symm ▸ hf)
  · rintro ⟨f, hf⟩
    exact ⟨f.pullback φ.toHom, (isKBoundedARLabeling_pullback_iff φ f).2 hf⟩

/-- Graph isomorphisms preserve `IsAlmostARGraph`. -/
theorem Iso.isAlmostARGraph_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (φ : G ≃g H) :
    IsAlmostARGraph G ↔ IsAlmostARGraph H := by
  have hcard := φ.card_edgeFinset_eq
  rw [isAlmostARGraph_def G, isAlmostARGraph_def H, Iso.arIndex_eq φ, hcard]

/-! ### Vertex-Labeling Formulation of `AR`-Graphs -/

/-- The vertex-labeling condition for $AR$-labelings: `g : V → Finset ℕ` maps
each vertex to a set with distinct subset sums inside `{1, ..., k}` such that adjacent vertices
share exactly one element and every `n ∈ ℕ` belongs to either `0` or `2` vertex label sets. -/
def IsARVertexLabeling [Fintype V] (G : SimpleGraph V) (k : ℕ) (g : V → Finset ℕ) : Prop :=
  (∀ v : V, (g v).HasDistinctSubsetSums ∧ g v ⊆ Finset.Icc 1 k) ∧
    (∀ ⦃u v : V⦄, G.Adj u v → (g u ∩ g v).card = 1) ∧
    (∀ n : ℕ, (Finset.univ.filter fun v : V ↦ n ∈ g v).card = 0 ∨
      (Finset.univ.filter fun v : V ↦ n ∈ g v).card = 2)

/-- Definitional unfolding of `IsARVertexLabeling`. -/
theorem isARVertexLabeling_def [Fintype V] (G : SimpleGraph V) (k : ℕ) (g : V → Finset ℕ) :
    IsARVertexLabeling G k g =
      ((∀ v : V, (g v).HasDistinctSubsetSums ∧ g v ⊆ Finset.Icc 1 k) ∧
        (∀ ⦃u v : V⦄, G.Adj u v → (g u ∩ g v).card = 1) ∧
        (∀ n : ℕ, (Finset.univ.filter fun v : V ↦ n ∈ g v).card = 0 ∨
          (Finset.univ.filter fun v : V ↦ n ∈ g v).card = 2)) :=
  rfl

@[simp, grind =]
theorem isARVertexLabeling_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} {g : V → Finset ℕ} :
    IsARVertexLabeling G k g ↔
      (∀ v : V, (g v).HasDistinctSubsetSums ∧ g v ⊆ Finset.Icc 1 k) ∧
        (∀ ⦃u v : V⦄, G.Adj u v → (g u ∩ g v).card = 1) ∧
        (∀ n : ℕ, (Finset.univ.filter fun v : V ↦ n ∈ g v).card = 0 ∨
          (Finset.univ.filter fun v : V ↦ n ∈ g v).card = 2) :=
  Iff.rfl

/-- An edge-bounded $AR$-graph admits an equivalent vertex-labeling formulation
`g : V → S({1, ..., m(G)})` with no extra hypothesis on non-adjacent vertices: injectivity onto
`{1, ..., m(G)}` forces `g v` to equal the incident edge-label set of `v`. -/
theorem isARGraph_iff_vertex [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    IsARGraph G ↔ ∃ g : V → Finset ℕ, IsARVertexLabeling G G.edgeFinset.card g := by
  classical
  constructor
  · rintro ⟨f, hf, hbound⟩
    let g : V → Finset ℕ := fun v ↦ (incidentEdges G v).image (fun e ↦ f e)
    refine ⟨g, ?_, ?_, ?_⟩
    · intro v
      refine ⟨(hf.2 v).hasDistinctSubsetSums_image, ?_⟩
      intro x hx
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_Icc.2 (hbound e)
    · intro u v huv
      have hinter : g u ∩ g v = {f ⟨s(u, v), huv⟩} := by
        ext x
        simp only [g, Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hx1, hx2⟩
          obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.1 hx1
          obtain ⟨e₂, he₂, hx⟩ := Finset.mem_image.1 hx2
          have heq : e₁ = e₂ := hf.1 hx.symm
          subst heq
          have hu1 : u ∈ e₁.1 := mem_incidentEdges.1 he₁
          have hv1 : v ∈ e₁.1 := mem_incidentEdges.1 he₂
          have hs : e₁.1 = s(u, v) := by
            rcases e₁ with ⟨s, hsG⟩
            obtain ⟨a, b⟩ := s
            rw [Sym2.mem_iff] at hu1 hv1
            rcases hu1 with h_ua | h_ub <;> rcases hv1 with h_va | h_vb
            · exact absurd (h_ua.trans h_va.symm) (G.ne_of_adj huv)
            · rw [h_ua, h_vb]
            · rw [h_ub, h_va, Sym2.eq_swap]
            · exact absurd (h_ub.trans h_vb.symm) (G.ne_of_adj huv)
          exact congrArg f (Subtype.ext hs)
        · rintro rfl
          refine ⟨Finset.mem_image.2 ⟨⟨s(u, v), huv⟩, ?_, rfl⟩,
            Finset.mem_image.2 ⟨⟨s(u, v), huv⟩, ?_, rfl⟩⟩
          · exact mem_incidentEdges.2 (Sym2.mem_mk_left u v)
          · exact mem_incidentEdges.2 (Sym2.mem_mk_right u v)
      rw [hinter, Finset.card_singleton]
    · intro n
      by_cases hn : ∃ e : G.edgeSet, f e = n
      · obtain ⟨⟨e, heG⟩, rfl⟩ := hn
        obtain ⟨u, v⟩ := e
        have huv : G.Adj u v := G.mem_edgeSet.1 heG
        have hne : u ≠ v := G.ne_of_adj huv
        have hset : (Finset.univ.filter fun w : V ↦ f ⟨s(u, v), heG⟩ ∈ g w) = {u, v} := by
          ext w
          simp only [g, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hw
            obtain ⟨e', hw', heq⟩ := Finset.mem_image.1 hw
            have hsub : e' = ⟨s(u, v), heG⟩ := hf.1 heq
            have hw'' : w ∈ e'.1 := mem_incidentEdges.1 hw'
            rw [hsub] at hw''
            simpa [Sym2.mem_iff] using hw''
          · intro hw
            rcases hw with hw | hw
            · rw [hw]
              exact Finset.mem_image.2 ⟨⟨s(u, v), heG⟩,
                mem_incidentEdges.2 (Sym2.mem_mk_left u v), rfl⟩
            · rw [hw]
              exact Finset.mem_image.2 ⟨⟨s(u, v), heG⟩,
                mem_incidentEdges.2 (Sym2.mem_mk_right u v), rfl⟩
        rw [hset, Finset.card_pair hne]
        exact Or.inr rfl
      · have hzero : (Finset.univ.filter fun w : V ↦ n ∈ g w) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro w _ hw
          obtain ⟨e, _, he⟩ := Finset.mem_image.1 hw
          exact hn ⟨e, he⟩
        rw [hzero, Finset.card_empty]
        exact Or.inl rfl
  · rintro ⟨g, hsd_bnd, hadj1, htwo⟩
    have hex_edge : ∀ e : G.edgeSet, ∃ x : ℕ,
        ∀ u v : V, e.1 = s(u, v) → g u ∩ g v = {x} := by
      intro e
      rcases e with ⟨s, hs⟩
      obtain ⟨a, b⟩ := s
      have hab : G.Adj a b := G.mem_edgeSet.1 hs
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (hadj1 hab)
      refine ⟨x, fun u v huv ↦ ?_⟩
      rcases Sym2.eq_iff.1 huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hx
      · rw [Finset.inter_comm]
        exact hx
    let f : G.EdgeLabeling ℕ := fun e ↦ (hex_edge e).choose
    have hf_mem : ∀ (e : G.edgeSet) {u : V}, u ∈ e.1 → f e ∈ g u := by
      intro e u hu
      rcases e with ⟨s, hs⟩
      obtain ⟨a, b⟩ := s
      have hspec : g a ∩ g b = {f ⟨s(a, b), hs⟩} := (hex_edge ⟨s(a, b), hs⟩).choose_spec a b rfl
      have hmem : f ⟨s(a, b), hs⟩ ∈ g a ∩ g b :=
        hspec ▸ Finset.mem_singleton_self (f ⟨s(a, b), hs⟩)
      rw [Finset.mem_inter] at hmem
      rcases Sym2.mem_iff.1 hu with rfl | rfl
      · exact hmem.1
      · exact hmem.2
    have hcount_le2 : ∀ n : ℕ, (Finset.univ.filter fun v : V ↦ n ∈ g v).card ≤ 2 := fun n ↦ by
      rcases htwo n with h0 | h2 <;> omega
    have hf_inj : Function.Injective f := by
      intro e₁ e₂ heq
      by_contra hne
      have hne_val : e₁.1 ≠ e₂.1 := fun h ↦ hne (Subtype.ext h)
      have hsubset : e₁.1.toFinset ∪ e₂.1.toFinset ⊆ Finset.univ.filter fun v : V ↦ f e₁ ∈ g v := by
        intro v hv
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ v, ?_⟩
        rcases Finset.mem_union.1 hv with h1 | h2
        · exact hf_mem e₁ (Sym2.mem_toFinset.1 h1)
        · rw [heq]
          exact hf_mem e₂ (Sym2.mem_toFinset.1 h2)
      have hcard1 : e₁.1.toFinset.card = 2 :=
        Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e₁.2)
      have hcard2 : e₂.1.toFinset.card = 2 :=
        Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e₂.2)
      have h3 : 3 ≤ (e₁.1.toFinset ∪ e₂.1.toFinset).card := by
        by_contra hlt
        have hle : (e₁.1.toFinset ∪ e₂.1.toFinset).card ≤ 2 := by omega
        have hle1 : e₁.1.toFinset.card ≤ (e₁.1.toFinset ∪ e₂.1.toFinset).card :=
          Finset.card_le_card Finset.subset_union_left
        have hcard_eq : (e₁.1.toFinset ∪ e₂.1.toFinset).card = 2 := by omega
        have heq1 : e₁.1.toFinset = e₁.1.toFinset ∪ e₂.1.toFinset :=
          Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
        have heq2 : e₂.1.toFinset = e₁.1.toFinset ∪ e₂.1.toFinset :=
          Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
        have heq_toFinset : e₁.1.toFinset = e₂.1.toFinset := heq1.trans heq2.symm
        rcases e₁ with ⟨s₁, hs₁⟩
        rcases e₂ with ⟨s₂, hs₂⟩
        obtain ⟨a, b⟩ := s₁
        obtain ⟨c, d⟩ := s₂
        have ha : a ∈ s(c, d).toFinset := by
          rw [← heq_toFinset]
          exact Sym2.mem_toFinset.2 (Sym2.mem_mk_left a b)
        have hb : b ∈ s(c, d).toFinset := by
          rw [← heq_toFinset]
          exact Sym2.mem_toFinset.2 (Sym2.mem_mk_right a b)
        have hab : a ≠ b := G.ne_of_adj (G.mem_edgeSet.1 hs₁)
        rw [Sym2.mem_toFinset, Sym2.mem_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact hne_val rfl
        · exact hne_val Sym2.eq_swap
        · exact absurd rfl hab
      have hcontr := (h3.trans (Finset.card_le_card hsubset)).trans (hcount_le2 (f e₁))
      omega
    have hf_bound : ∀ e : G.edgeSet, 1 ≤ f e ∧ f e ≤ G.edgeFinset.card := by
      intro e
      obtain ⟨v, hv⟩ := exists_mem_incidentEdges e
      exact Finset.mem_Icc.1 ((hsd_bnd v).2 (hf_mem e (mem_incidentEdges.1 hv)))
    have hsub_gv : ∀ v : V, (incidentEdges G v).image (fun e ↦ f e) ⊆ g v := by
      intro v x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
      exact hf_mem e (mem_incidentEdges.1 he)
    refine ⟨f, ⟨hf_inj, fun v ↦ ?_⟩, hf_bound⟩
    refine isARVertex_of_injOn_of_hasDistinctSubsetSums (hf_inj.injOn) ?_
    exact (hsd_bnd v).1.subset (hsub_gv v)

end BasicDefs

end Papers.arxiv_2502_19182
