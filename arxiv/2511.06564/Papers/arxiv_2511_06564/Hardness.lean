module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Approximating the
   Average-Case Graph Search Problem with Non-Uniform Costs", arXiv:2511.06564,
   https://arxiv.org/abs/2511.06564, DOI: https://doi.org/10.1007/978-981-95-7127-7_7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2511_06564.HardnessNP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# NP-Completeness of Decision Tree Search (Appendix B)

This module completes the formalization of Appendix B (`main.tex:833-880`) of Michał Szyfelbein's
*Approximating the Average-Case Graph Search Problem with Non-Uniform Costs* (`arXiv:2511.06564`),
proving polynomial-time many-one reductions (`Cslib.Complexity.PolyTimeReducible`) from the
edge-query, uniform-cost, positive-weight Tree Search Problem (Jacobs et al., 2010) to the
vertex-query Decision Tree Search Problem, preserving `Δ(T) ≤ 16` and doubling `diam(T) ≤ 4` to
`diam(T') ≤ 8`, and deducing `Cslib.Complexity.NPComplete` for both restricted classes.

## Main definitions

* `canonEdges`: canonical duplicate-free list of oriented pairs `(u, v)` (`u < v`) for edges of `G`.
* `rawSubdivideGraph`, `rawSubdivideInstance`: executable binary encoding of Szyfelbein's
  edge-subdivision reduction (`main.tex:847-851`).
* `subdivideInstanceDeg16`, `subdivideInstanceDiam4`: guarded polynomial-time many-one reductions
  for the `Δ(T) ≤ 16` and `diam(T) ≤ 4 ↦ diam(T') ≤ 8` regimes.

## Main results

* `rawSubdivideIso`: explicit graph isomorphism
  `subdivide G.induced ≃g (rawSubdivideGraph G).induced`.
* `polyTimeReducible_edgeToVertex_deg16`, `polyTimeReducible_edgeToVertex_diam8`: certified
  multi-tape Turing-machine polynomial-time many-one reductions (`main.tex:844-880`).
* `vertexTreeSearchDeg16_npComplete`, `vertexTreeSearchDiam8_npComplete`: **Appendix B Theorem**
  (`main.tex:836-838`), proving `NPComplete` for both `Δ(T) ≤ 16` and `diam(T) ≤ 8` given
  `NPHard` of the edge-query Tree Search problem from Jacobs et al. (2010).
* `hardness_reduction_nonvacuity_witness`: concrete joint witness on `K_2` confirming non-vacuity
  of both languages and reductions.
-/

public section

namespace Papers.arxiv_2511_06564

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section IsoTransportProperties

variable {V₁ V₂ : Type*}

/-- Graph isomorphisms preserve `IsTree`. -/
private theorem iso_isTree_iff [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    G₁.IsTree ↔ G₂.IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card, SimpleGraph.isTree_iff_connected_and_card]
  have hConn : G₁.Connected ↔ G₂.Connected := by
    constructor
    · intro h
      refine { preconnected := fun x y => ?_, nonempty := ⟨e h.nonempty.some⟩ }
      obtain ⟨w⟩ := h (e.symm x) (e.symm y)
      have h1 : e (e.symm x) = x := e.apply_symm_apply x
      have h2 : e (e.symm y) = y := e.apply_symm_apply y
      exact h1 ▸ h2 ▸ ⟨w.map e.toHom⟩
    · intro h
      refine { preconnected := fun x y => ?_, nonempty := ⟨e.symm h.nonempty.some⟩ }
      obtain ⟨w⟩ := h (e x) (e y)
      have h1 : e.symm (e x) = x := e.symm_apply_apply x
      have h2 : e.symm (e y) = y := e.symm_apply_apply y
      exact h1 ▸ h2 ▸ ⟨w.map e.symm.toHom⟩
  have hCardV : Nat.card V₁ = Nat.card V₂ := Nat.card_congr e.toEquiv
  have hCardE : Nat.card G₁.edgeSet = Nat.card G₂.edgeSet :=
    Nat.card_congr (e.mapEdgeSet)
  rw [hConn, hCardV, hCardE]

/-- Graph isomorphisms preserve `maxDegree`. -/
private theorem iso_maxDegree_eq [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) :
    G₁.maxDegree = G₂.maxDegree := by
  have hdeg : ∀ v : V₁, G₂.degree (e v) = G₁.degree v := fun v => by
    rw [SimpleGraph.degree, SimpleGraph.degree]
    refine Finset.card_bij (fun y _ => e.symm y) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      have := e.symm.map_rel_iff.mpr hy
      simpa using this
    · intro y₁ _ y₂ _ hEq
      exact e.symm.injective hEq
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      exact ⟨e x, by rw [SimpleGraph.mem_neighborFinset]; exact e.map_rel_iff.mpr hx,
        e.symm_apply_apply x⟩
  apply le_antisymm
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro v
    rw [← hdeg v]
    exact G₂.degree_le_maxDegree (e v)
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro y
    have h1 := hdeg (e.symm y)
    rw [e.apply_symm_apply] at h1
    rw [h1]
    exact G₁.degree_le_maxDegree (e.symm y)

/-- Graph homomorphisms do not increase extended distance. -/
private theorem edist_map_le {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ →g G₂) (u v : V₁) :
    G₂.edist (f u) (f v) ≤ G₁.edist u v := by
  by_cases hr : G₁.Reachable u v
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    rw [← hp, ← SimpleGraph.Walk.length_map f p]
    exact SimpleGraph.edist_le (p.map f)
  · rw [SimpleGraph.edist_eq_top_of_not_reachable hr]
    exact le_top

/-- Graph isomorphisms preserve `diam`. -/
private theorem iso_diam_eq {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    G₁.diam = G₂.diam := by
  have hedist : ∀ u v : V₁, G₂.edist (e u) (e v) = G₁.edist u v := fun u v =>
    le_antisymm (edist_map_le e.toHom u v) (by simp)
  have hediam : G₁.ediam = G₂.ediam := by
    apply le_antisymm
    · apply SimpleGraph.ediam_le_of_edist_le
      intro u v
      rw [← hedist u v]
      exact SimpleGraph.edist_le_ediam
    · apply SimpleGraph.ediam_le_of_edist_le
      intro x y
      have := hedist (e.symm x) (e.symm y)
      rw [e.apply_symm_apply, e.apply_symm_apply] at this
      rw [this]
      exact SimpleGraph.edist_le_ediam
  rw [SimpleGraph.diam, SimpleGraph.diam, hediam]

end IsoTransportProperties

section CanonicalEdgesAndSubdivision

/-- Canonical duplicate-free list of undirected edges `(u, v)` (`u < v`) of `G.induced`. -/
def canonEdges (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  G.distinctVertices.flatMap fun u =>
    (G.distinctVertices.filter fun v => decide (u < v) && G.adjBool u v).map fun v => (u, v)

/-- Membership in `canonEdges G` is exact. -/
theorem mem_canonEdges_iff {G : Cslib.Complexity.Graph} {u v : ℕ} :
    (u, v) ∈ canonEdges G ↔
      u ∈ G.vertices ∧ v ∈ G.vertices ∧ u < v ∧ G.toSimpleGraph.Adj u v := by
  simp only [canonEdges, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Cslib.Complexity.Graph.adjBool_eq_true_iff,
    Cslib.Complexity.Graph.mem_distinctVertices, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab, hadj⟩, rfl, rfl⟩
    exact ⟨ha, hb, hab, hadj⟩
  · rintro ⟨hu, hv, huv, hadj⟩
    exact ⟨u, hu, v, ⟨hv, huv, hadj⟩, rfl, rfl⟩

/-- `canonEdges G` has no duplicate entries. -/
theorem nodup_canonEdges (G : Cslib.Complexity.Graph) : (canonEdges G).Nodup := by
  unfold canonEdges
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · exact (G.nodup_distinctVertices.filter _).map fun _ _ h => (Prod.mk.inj h).2
  · exact (List.nodup_iff_pairwise_ne.mp G.nodup_distinctVertices).imp fun {a b} hab p hpa hpb => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpa
      obtain ⟨_, _, hEq⟩ := List.mem_map.mp hpb
      exact hab (Prod.mk.inj hEq).1.symm

/-- `canonEdges` is polynomial-time. -/
theorem computableInPolyTime_canonEdges :
    ComputableInPolyTime canonEdges encGraph (encList (encPair encNat encNat)) := by
  unfold canonEdges
  apply flatMapWithInput (encA := encNat) (encB := encPair encNat encNat)
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hFilt : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        p.1.distinctVertices.filter fun v => decide (p.2 < v) && p.1.adjBool p.2 v)
      (encPair encGraph encNat) (encList encNat) := by
    apply filterWithInput (encA := encNat)
      (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp (fst encGraph encNat))
    have hLt : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => decide (q.1.2 < q.2))
        (encPair (encPair encGraph encNat) encNat) encBool :=
      binary_lt' ((snd encGraph encNat).comp (fst (encPair encGraph encNat) encNat))
        (snd (encPair encGraph encNat) encNat)
    have hAdj : ComputableInPolyTime
        (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1.adjBool q.1.2 q.2)
        (encPair (encPair encGraph encNat) encNat) encBool :=
      Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp
        ((fst encGraph encNat).comp (fst (encPair encGraph encNat) encNat))
        ((snd encGraph encNat).comp (fst (encPair encGraph encNat) encNat))
        (snd (encPair encGraph encNat) encNat)
    exact bool_and' hLt hAdj
  exact mapWithInput hFilt
    (((snd encGraph encNat).comp (fst (encPair encGraph encNat) encNat)).prod
      (snd (encPair encGraph encNat) encNat))

/-- Binary-encoded edge-subdivision graph `T'` of `G`: original distinct vertices `u` get even
identifiers `2 * u` and the `i`-th canonical edge gets odd identifier `2 * i + 1`. -/
def rawSubdivideGraph (G : Cslib.Complexity.Graph) : Cslib.Complexity.Graph :=
  let vs := G.distinctVertices
  let es := canonEdges G
  { vertices := (vs.map fun u => 2 * u) ++ (es.zipIdx.map fun p => 2 * p.2 + 1)
    edges := es.zipIdx.flatMap fun p =>
      [(2 * p.1.1, 2 * p.2 + 1), (2 * p.1.2, 2 * p.2 + 1)] }

/-- Unchecked executable Szyfelbein subdivision reduction (`main.tex:847-851`). -/
def rawSubdivideInstance (inst : EdgeTreeSearchInstance) : VertexTreeSearchInstance :=
  let G := inst.1.1
  let wList := inst.1.2
  let K := inst.2
  let vs := G.distinctVertices
  let es := canonEdges G
  let cList' :=
    (vs.map fun u => (2 * u, K + 1)) ++ (es.zipIdx.map fun p => (2 * p.2 + 1, 1))
  let wList' :=
    (vs.map fun u => (2 * u, lookupNat wList u)) ++ (es.zipIdx.map fun p => (2 * p.2 + 1, 0))
  let W := (vs.map fun u => lookupNat wList u).sum
  (((rawSubdivideGraph G, cList'), wList'), K + W * (K + 1))

/-- Canonical NO instance of `VertexTreeSearch` (empty graph is not a tree). -/
def noVertexTreeInstance : VertexTreeSearchInstance :=
  (((⟨[], []⟩, []), []), 0)

/-- `noVertexTreeInstance` is never in `VertexTreeSearch`. -/
theorem noVertexTreeInstance_notMem : noVertexTreeInstance ∉ VertexTreeSearch := by
  intro h
  rw [mem_vertexTreeSearch_iff] at h
  obtain ⟨⟨_, hv⟩⟩ := h.1.connected.nonempty
  cases hv

/-- Executable polynomial-time test that every declared vertex of `G` has positive weight. -/
def allWeightsPosBool (G : Cslib.Complexity.Graph) (wList : List (ℕ × ℕ)) : Bool :=
  G.distinctVertices.all fun u => decide (0 < lookupNat wList u)

/-- `allWeightsPosBool G wList = true` iff every declared vertex has positive weight. -/
theorem allWeightsPosBool_eq_true_iff (G : Cslib.Complexity.Graph) (wList : List (ℕ × ℕ)) :
    allWeightsPosBool G wList = true ↔
      ∀ v : {v // v ∈ G.vertices}, 0 < lookupNat wList v.1 := by
  simp only [allWeightsPosBool, List.all_eq_true, decide_eq_true_eq,
    Cslib.Complexity.Graph.mem_distinctVertices]
  exact ⟨fun h v => h v.1 v.2, fun h u hu => h ⟨u, hu⟩⟩

/-- Guarded polynomial-time reduction for `Δ(T) ≤ 16` (`main.tex:844-880`). -/
def subdivideInstanceDeg16 (inst : EdgeTreeSearchInstance) : VertexTreeSearchInstance :=
  if isTreeBool inst.1.1 && allWeightsPosBool inst.1.1 inst.1.2 && maxDegLeBool 16 inst.1.1 then
    rawSubdivideInstance inst
  else
    noVertexTreeInstance

/-- Guarded polynomial-time reduction for `diam(T) ≤ 4 ↦ diam(T') ≤ 8` (`main.tex:844-880`). -/
def subdivideInstanceDiam4 (inst : EdgeTreeSearchInstance) : VertexTreeSearchInstance :=
  if isTreeBool inst.1.1 && allWeightsPosBool inst.1.1 inst.1.2 && diamLeBool 4 inst.1.1 then
    rawSubdivideInstance inst
  else
    noVertexTreeInstance

/-- Canonical ordered pair `(min a b, max a b)` representing an undirected edge of `G.induced`. -/
private def edgePair {G : Cslib.Complexity.Graph} (e : G.induced.edgeSet) : ℕ × ℕ :=
  Sym2.lift ⟨fun (a b : {v // v ∈ G.vertices}) => (min a.1 b.1, max a.1 b.1),
    fun a b => by simp [min_comm, max_comm]⟩ e.1

private theorem edgePair_mem_canonEdges {G : Cslib.Complexity.Graph} (e : G.induced.edgeSet) :
    edgePair e ∈ canonEdges G := by
  rcases e with ⟨eVal, heMem⟩
  induction eVal using Sym2.ind with
  | _ a b =>
    have hadj : G.toSimpleGraph.Adj a.1 b.1 := G.induced.mem_edgeSet.mp heMem
    have hne : a.1 ≠ b.1 := hadj.ne
    simp only [edgePair, Sym2.lift_mk]
    rw [mem_canonEdges_iff]
    by_cases hlt : a.1 ≤ b.1
    · rw [min_eq_left hlt, max_eq_right hlt]
      exact ⟨a.2, b.2, lt_of_le_of_ne hlt hne, hadj⟩
    · have hlt' : b.1 ≤ a.1 := le_of_not_ge hlt
      rw [min_eq_right hlt', max_eq_left hlt']
      exact ⟨b.2, a.2, lt_of_le_of_ne hlt' hne.symm, hadj.symm⟩

private theorem edgePair_injective {G : Cslib.Complexity.Graph} :
    Function.Injective (edgePair (G := G)) := by
  intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
  apply Subtype.ext
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      simp only [edgePair, Sym2.lift_mk, Prod.mk.injEq] at hEq
      obtain ⟨hmin, hmax⟩ := hEq
      rw [Sym2.eq_iff]
      by_cases hab : a.1 ≤ b.1 <;> by_cases hcd : c.1 ≤ d.1
      · rw [min_eq_left hab, min_eq_left hcd] at hmin
        rw [max_eq_right hab, max_eq_right hcd] at hmax
        exact Or.inl ⟨Subtype.ext hmin, Subtype.ext hmax⟩
      · have hdc : d.1 ≤ c.1 := le_of_not_ge hcd
        rw [min_eq_left hab, min_eq_right hdc] at hmin
        rw [max_eq_right hab, max_eq_left hdc] at hmax
        exact Or.inr ⟨Subtype.ext hmin, Subtype.ext hmax⟩
      · have hba : b.1 ≤ a.1 := le_of_not_ge hab
        rw [min_eq_right hba, min_eq_left hcd] at hmin
        rw [max_eq_left hba, max_eq_right hcd] at hmax
        exact Or.inr ⟨Subtype.ext hmax, Subtype.ext hmin⟩
      · have hba : b.1 ≤ a.1 := le_of_not_ge hab
        have hdc : d.1 ≤ c.1 := le_of_not_ge hcd
        rw [min_eq_right hba, min_eq_right hdc] at hmin
        rw [max_eq_left hba, max_eq_left hdc] at hmax
        exact Or.inl ⟨Subtype.ext hmax, Subtype.ext hmin⟩

/-- Helper characterizing membership in `(rawSubdivideGraph G).vertices`. -/
private theorem mem_rawSubdivideGraph_vertices_iff (G : Cslib.Complexity.Graph) (x : ℕ) :
    x ∈ (rawSubdivideGraph G).vertices ↔
      (∃ u ∈ G.vertices, x = 2 * u) ∨
        (∃ i < (canonEdges G).length, x = 2 * i + 1) := by
  simp only [rawSubdivideGraph, List.mem_append, List.mem_map,
    Cslib.Complexity.Graph.mem_distinctVertices]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨⟨p, i⟩, hmem, rfl⟩)
    · exact Or.inl ⟨u, hu, rfl⟩
    · have hget := List.mem_zipIdx_iff_getElem?.mp hmem
      simp only [List.getElem?_eq_some_iff] at hget
      exact Or.inr ⟨i, hget.1, rfl⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨u, hu, rfl⟩
    · right
      refine ⟨((canonEdges G)[i], i), ?_, rfl⟩
      rw [List.mem_zipIdx_iff_getElem?]
      simp [hi]

/-- Helper characterizing membership in `(rawSubdivideGraph G).edges`. -/
private theorem mem_rawSubdivideGraph_edges_iff (G : Cslib.Complexity.Graph) (x y : ℕ) :
    (x, y) ∈ (rawSubdivideGraph G).edges ↔
      ∃ i, ∃ hi : i < (canonEdges G).length,
        (x = 2 * ((canonEdges G)[i]'hi).1 ∨ x = 2 * ((canonEdges G)[i]'hi).2) ∧ y = 2 * i + 1 := by
  simp only [rawSubdivideGraph, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨p, i⟩, hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hget := List.mem_zipIdx_iff_getElem?.mp hmem
      simp only [List.getElem?_eq_some_iff] at hget
      obtain ⟨hi, hp⟩ := hget
      exact ⟨i, hi, Or.inl (by rw [hp]), rfl⟩
    · have hget := List.mem_zipIdx_iff_getElem?.mp hmem
      simp only [List.getElem?_eq_some_iff] at hget
      obtain ⟨hi, hp⟩ := hget
      exact ⟨i, hi, Or.inr (by rw [hp]), rfl⟩
  · rintro ⟨i, hi, h1 | h2, rfl⟩
    · refine ⟨((canonEdges G)[i], i), ?_, Or.inl ⟨h1, rfl⟩⟩
      rw [List.mem_zipIdx_iff_getElem?]; simp [hi]
    · refine ⟨((canonEdges G)[i], i), ?_, Or.inr ⟨h2, rfl⟩⟩
      rw [List.mem_zipIdx_iff_getElem?]; simp [hi]

/-- Membership of a vertex in an edge expressed via `edgePair`. -/
private theorem mem_edge_iff_edgePair {G : Cslib.Complexity.Graph}
    (v : {v // v ∈ G.vertices}) (e : G.induced.edgeSet) :
    v ∈ e.1 ↔ v.1 = (edgePair e).1 ∨ v.1 = (edgePair e).2 := by
  rcases e with ⟨eVal, heMem⟩
  induction eVal using Sym2.ind with
  | _ p q =>
    simp only [edgePair, Sym2.lift_mk, Sym2.mem_iff, Subtype.ext_iff]
    by_cases hpq : p.1 ≤ q.1
    · rw [min_eq_left hpq, max_eq_right hpq]
    · have hqp : q.1 ≤ p.1 := le_of_not_ge hpq
      rw [min_eq_right hqp, max_eq_left hqp, or_comm]

/-- Forward vertex map of `rawSubdivideIso`. -/
private def rawSubdivideToFun (G : Cslib.Complexity.Graph) :
    ({v // v ∈ G.vertices} ⊕ G.induced.edgeSet) → {x // x ∈ (rawSubdivideGraph G).vertices}
  | .inl v => ⟨2 * v.1, (mem_rawSubdivideGraph_vertices_iff G _).mpr (Or.inl ⟨v.1, v.2, rfl⟩)⟩
  | .inr e =>
    let i := (canonEdges G).idxOf (edgePair e)
    have hi : i < (canonEdges G).length := List.idxOf_lt_length_iff.mpr (edgePair_mem_canonEdges e)
    ⟨2 * i + 1, (mem_rawSubdivideGraph_vertices_iff G _).mpr (Or.inr ⟨i, hi, rfl⟩)⟩

private theorem rawSubdivideToFun_inl_val (G : Cslib.Complexity.Graph)
    (v : {v // v ∈ G.vertices}) :
    (rawSubdivideToFun G (.inl v)).1 = 2 * v.1 := rfl

private theorem rawSubdivideToFun_inr_val (G : Cslib.Complexity.Graph) (e : G.induced.edgeSet) :
    (rawSubdivideToFun G (.inr e)).1 = 2 * (canonEdges G).idxOf (edgePair e) + 1 := rfl

/-- Explicit graph isomorphism between the abstract subdivision graph `subdivide G.induced` and
the binary-encoded graph `(rawSubdivideGraph G).induced`. -/
def rawSubdivideIso (G : Cslib.Complexity.Graph) :
    subdivide G.induced ≃g (rawSubdivideGraph G).induced where
  toFun := rawSubdivideToFun G
  invFun x :=
    if heven : x.1 % 2 = 0 then
      have hu : x.1 / 2 ∈ G.vertices := by
        rcases (mem_rawSubdivideGraph_vertices_iff G x.1).mp x.2 with ⟨u, hu, hx⟩ | ⟨i, _, hx⟩
        · have : x.1 / 2 = u := by omega
          exact this ▸ hu
        · omega
      .inl ⟨x.1 / 2, hu⟩
    else
      have hi : x.1 / 2 < (canonEdges G).length := by
        rcases (mem_rawSubdivideGraph_vertices_iff G x.1).mp x.2 with ⟨u, _, hx⟩ | ⟨i, hi, hx⟩
        · omega
        · have : x.1 / 2 = i := by omega
          exact this ▸ hi
      let p := (canonEdges G)[x.1 / 2]'hi
      have hp : p ∈ canonEdges G := List.getElem_mem hi
      have hspec := mem_canonEdges_iff.mp hp
      .inr ⟨s(⟨p.1, hspec.1⟩, ⟨p.2, hspec.2.1⟩), G.induced.mem_edgeSet.mpr hspec.2.2.2⟩
  left_inv x := by
    cases x with
    | inl v =>
      dsimp only [rawSubdivideToFun]
      have h0 : (2 * v.1) % 2 = 0 := by omega
      simp only [h0, ↓reduceDIte]
      congr 1
      apply Subtype.ext
      dsimp only
      omega
    | inr e =>
      dsimp only [rawSubdivideToFun]
      have hi : (canonEdges G).idxOf (edgePair e) < (canonEdges G).length :=
        List.idxOf_lt_length_iff.mpr (edgePair_mem_canonEdges e)
      have h1 : (2 * (canonEdges G).idxOf (edgePair e) + 1) % 2 ≠ 0 := by omega
      simp only [h1, ↓reduceDIte]
      congr 1
      apply edgePair_injective
      have hdiv : (2 * (canonEdges G).idxOf (edgePair e) + 1) / 2 =
          (canonEdges G).idxOf (edgePair e) := by omega
      have hget : (canonEdges G)[(canonEdges G).idxOf (edgePair e)]'hi = edgePair e :=
        List.getElem_idxOf hi
      have hlt : ((canonEdges G)[(canonEdges G).idxOf (edgePair e)]'hi).1 <
          ((canonEdges G)[(canonEdges G).idxOf (edgePair e)]'hi).2 :=
        (mem_canonEdges_iff.mp (List.getElem_mem hi)).2.2.1
      have hLHS :
          edgePair (G := G)
            ⟨s(⟨((canonEdges G)[(2 * (canonEdges G).idxOf (edgePair e) + 1) / 2]'(by omega)).1,
                (mem_canonEdges_iff.mp (List.getElem_mem (by omega))).1⟩,
              ⟨((canonEdges G)[(2 * (canonEdges G).idxOf (edgePair e) + 1) / 2]'(by omega)).2,
                (mem_canonEdges_iff.mp (List.getElem_mem (by omega))).2.1⟩),
              G.induced.mem_edgeSet.mpr
                (mem_canonEdges_iff.mp (List.getElem_mem (by omega))).2.2.2⟩ = edgePair e := by
        simp only [hdiv]
        change (min ((canonEdges G)[(canonEdges G).idxOf (edgePair e)]'hi).1
            ((canonEdges G)[(canonEdges G).idxOf (edgePair e)]'hi).2,
          max ((canonEdges G)[(canonEdges G).idxOf (edgePair e)]'hi).1
            ((canonEdges G)[(canonEdges G).idxOf (edgePair e)]'hi).2) = edgePair e
        rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
        exact hget
      exact hLHS
  right_inv x := by
    dsimp only
    by_cases heven : x.1 % 2 = 0
    · simp only [heven, ↓reduceDIte, rawSubdivideToFun]
      apply Subtype.ext
      dsimp only
      omega
    · simp only [heven, ↓reduceDIte, rawSubdivideToFun]
      have hi : x.1 / 2 < (canonEdges G).length := by
        rcases (mem_rawSubdivideGraph_vertices_iff G x.1).mp x.2 with ⟨u, _, hx⟩ | ⟨i, hi, hx⟩
        · omega
        · have : x.1 / 2 = i := by omega
          exact this ▸ hi
      set p := (canonEdges G)[x.1 / 2]'hi
      have hlt : p.1 < p.2 := (mem_canonEdges_iff.mp (List.getElem_mem hi)).2.2.1
      have hPair :
          edgePair (G := G) ⟨s(⟨p.1, (mem_canonEdges_iff.mp (List.getElem_mem hi)).1⟩,
            ⟨p.2, (mem_canonEdges_iff.mp (List.getElem_mem hi)).2.1⟩),
            G.induced.mem_edgeSet.mpr (mem_canonEdges_iff.mp (List.getElem_mem hi)).2.2.2⟩ = p := by
        simp only [edgePair, Sym2.lift_mk]
        rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      have hIdx : (canonEdges G).idxOf p = x.1 / 2 :=
        (nodup_canonEdges G).idxOf_getElem (x.1 / 2) hi
      apply Subtype.ext
      dsimp only
      rw [hPair, hIdx]
      omega
  map_rel_iff' := by
    intro a b
    simp only [Equiv.coe_fn_mk, Cslib.Complexity.Graph.induced_adj]
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        rw [rawSubdivideToFun_inl_val, rawSubdivideToFun_inl_val,
          Cslib.Complexity.Graph.toSimpleGraph_adj, mem_rawSubdivideGraph_edges_iff,
          mem_rawSubdivideGraph_edges_iff]
        simp only [subdivide_not_adj_inl_inl, iff_false]
        rintro ⟨_, ⟨i, _, _, hEq⟩ | ⟨i, _, _, hEq⟩⟩ <;> omega
      | inr e =>
        rw [rawSubdivideToFun_inl_val, rawSubdivideToFun_inr_val, subdivide_adj_inl_inr,
          mem_edge_iff_edgePair, Cslib.Complexity.Graph.toSimpleGraph_adj,
          mem_rawSubdivideGraph_edges_iff, mem_rawSubdivideGraph_edges_iff]
        set i := (canonEdges G).idxOf (edgePair e)
        have hi : i < (canonEdges G).length :=
          List.idxOf_lt_length_iff.mpr (edgePair_mem_canonEdges e)
        have hget : (canonEdges G)[i]'hi = edgePair e := List.getElem_idxOf hi
        constructor
        · rintro ⟨_, ⟨j, hj, hEnd, hjEq⟩ | ⟨j, _, _, hjEq⟩⟩
          · have hij : j = i := by omega
            subst hij
            rw [hget] at hEnd
            rcases hEnd with h1 | h2 <;> [left; right] <;> omega
          · omega
        · intro h
          refine ⟨by omega, Or.inl ⟨i, hi, ?_, rfl⟩⟩
          rw [hget]
          rcases h with h1 | h2 <;> [left; right] <;> omega
    | inr e =>
      cases b with
      | inl u =>
        rw [rawSubdivideToFun_inr_val, rawSubdivideToFun_inl_val, subdivide_adj_inr_inl,
          mem_edge_iff_edgePair, Cslib.Complexity.Graph.toSimpleGraph_adj,
          mem_rawSubdivideGraph_edges_iff, mem_rawSubdivideGraph_edges_iff]
        set i := (canonEdges G).idxOf (edgePair e)
        have hi : i < (canonEdges G).length :=
          List.idxOf_lt_length_iff.mpr (edgePair_mem_canonEdges e)
        have hget : (canonEdges G)[i]'hi = edgePair e := List.getElem_idxOf hi
        constructor
        · rintro ⟨_, ⟨j, _, _, hjEq⟩ | ⟨j, hj, hEnd, hjEq⟩⟩
          · omega
          · have hij : j = i := by omega
            subst hij
            rw [hget] at hEnd
            rcases hEnd with h1 | h2 <;> [left; right] <;> omega
        · intro h
          refine ⟨by omega, Or.inr ⟨i, hi, ?_, rfl⟩⟩
          rw [hget]
          rcases h with h1 | h2 <;> [left; right] <;> omega
      | inr e₂ =>
        rw [rawSubdivideToFun_inr_val, rawSubdivideToFun_inr_val,
          Cslib.Complexity.Graph.toSimpleGraph_adj, mem_rawSubdivideGraph_edges_iff,
          mem_rawSubdivideGraph_edges_iff]
        simp only [subdivide_not_adj_inr_inr, iff_false]
        rintro ⟨_, ⟨j, _, h1 | h2, _⟩ | ⟨j, _, h1 | h2, _⟩⟩ <;> omega

/-- Key list of `cList'` in `rawSubdivideInstance` has no duplicate keys. -/
private theorem nodup_rawSubdivide_keys (G : Cslib.Complexity.Graph) :
    ((G.distinctVertices.map fun u => 2 * u) ++
      ((canonEdges G).zipIdx.map fun (p : (ℕ × ℕ) × ℕ) => 2 * p.2 + 1)).Nodup := by
  rw [List.nodup_append]
  refine ⟨G.nodup_distinctVertices.map fun _ _ h => by omega, ?_, ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    intro i j hEq
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add] at hEq
    exact Fin.ext (by omega)
  · intro x hx y hy hEq
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy
    omega

/-- Cost lookup on `rawSubdivideInstance inst` transported along `rawSubdivideIso` equals
`subdivideCost`. -/
private theorem lookupNat_rawSubdivide_cost (inst : EdgeTreeSearchInstance)
    (x : {v // v ∈ inst.1.1.vertices} ⊕ inst.1.1.induced.edgeSet) :
    lookupNat (rawSubdivideInstance inst).1.1.2 (rawSubdivideIso inst.1.1 x).1 =
      subdivideCost inst.1.1.induced inst.2 x := by
  have hKeys : ((rawSubdivideInstance inst).1.1.2.map Prod.fst).Nodup := by
    have hEq : (rawSubdivideInstance inst).1.1.2.map Prod.fst =
        (inst.1.1.distinctVertices.map fun u => 2 * u) ++
          ((canonEdges inst.1.1).zipIdx.map fun p => 2 * p.2 + 1) := by
      simp [rawSubdivideInstance, List.map_append, List.map_map, Function.comp_def]
    rw [hEq]
    exact nodup_rawSubdivide_keys inst.1.1
  cases x with
  | inl v =>
    apply lookupNat_eq_of_nodup hKeys
    rw [show (rawSubdivideIso inst.1.1 (.inl v)).1 = 2 * v.1 from rfl, subdivideCost_inl]
    simp only [rawSubdivideInstance, List.mem_append, List.mem_map]
    left
    exact ⟨v.1, inst.1.1.mem_distinctVertices.mpr v.2, rfl⟩
  | inr e =>
    set i := (canonEdges inst.1.1).idxOf (edgePair e)
    have hi : i < (canonEdges inst.1.1).length :=
      List.idxOf_lt_length_iff.mpr (edgePair_mem_canonEdges e)
    apply lookupNat_eq_of_nodup hKeys
    rw [show (rawSubdivideIso inst.1.1 (.inr e)).1 = 2 * i + 1 from rfl, subdivideCost_inr]
    simp only [rawSubdivideInstance, List.mem_append, List.mem_map]
    right
    refine ⟨((canonEdges inst.1.1)[i], i), ?_, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp [hi]

/-- Weight lookup on `rawSubdivideInstance inst` transported along `rawSubdivideIso` equals
`subdivideWeight`. -/
private theorem lookupNat_rawSubdivide_weight (inst : EdgeTreeSearchInstance)
    (x : {v // v ∈ inst.1.1.vertices} ⊕ inst.1.1.induced.edgeSet) :
    lookupNat (rawSubdivideInstance inst).1.2 (rawSubdivideIso inst.1.1 x).1 =
      subdivideWeight inst.1.1.induced (fun v => lookupNat inst.1.2 v.1) x := by
  have hKeys : ((rawSubdivideInstance inst).1.2.map Prod.fst).Nodup := by
    have hEq : (rawSubdivideInstance inst).1.2.map Prod.fst =
        (inst.1.1.distinctVertices.map fun u => 2 * u) ++
          ((canonEdges inst.1.1).zipIdx.map fun p => 2 * p.2 + 1) := by
      simp [rawSubdivideInstance, List.map_append, List.map_map, Function.comp_def]
    rw [hEq]
    exact nodup_rawSubdivide_keys inst.1.1
  cases x with
  | inl v =>
    apply lookupNat_eq_of_nodup hKeys
    rw [show (rawSubdivideIso inst.1.1 (.inl v)).1 = 2 * v.1 from rfl, subdivideWeight_inl]
    simp only [rawSubdivideInstance, List.mem_append, List.mem_map]
    left
    exact ⟨v.1, inst.1.1.mem_distinctVertices.mpr v.2, rfl⟩
  | inr e =>
    set i := (canonEdges inst.1.1).idxOf (edgePair e)
    have hi : i < (canonEdges inst.1.1).length :=
      List.idxOf_lt_length_iff.mpr (edgePair_mem_canonEdges e)
    apply lookupNat_eq_of_nodup hKeys
    rw [show (rawSubdivideIso inst.1.1 (.inr e)).1 = 2 * i + 1 from rfl, subdivideWeight_inr]
    simp only [rawSubdivideInstance, List.mem_append, List.mem_map]
    right
    refine ⟨((canonEdges inst.1.1)[i], i), ?_, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp [hi]

/-- Budget of `rawSubdivideInstance inst` equals `subdivideBudget`. -/
private theorem rawSubdivideInstance_budget (inst : EdgeTreeSearchInstance) :
    (rawSubdivideInstance inst).2 =
      subdivideBudget (fun v : {v // v ∈ inst.1.1.vertices} => lookupNat inst.1.2 v.1) inst.2 := by
  rw [subdivideBudget_eq, totalWeight_eq_sum]
  simp only [rawSubdivideInstance]
  congr 2
  rw [← List.sum_toFinset _ inst.1.1.nodup_distinctVertices]
  refine Finset.sum_bij
    (fun x hx => ⟨x, inst.1.1.mem_distinctVertices.mp (List.mem_toFinset.mp hx)⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun y _ => ⟨y.1, List.mem_toFinset.mpr (inst.1.1.mem_distinctVertices.mpr y.2), rfl⟩)
    (fun _ _ => rfl)

end CanonicalEdgesAndSubdivision

section PolyTimeReductions

/-- Helper: `2 * p.2 + 1` on `zipIdx` entries `(e, i)` converted from unary `i` to binary. -/
private theorem computableInPolyTime_oddSubId :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 2 * p.2 + 1)
      (encPair (encPair encNat encNat) encUnary) encNat := by
  have hUn : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 2 * p.2 + 1)
      (encPair (encPair encNat encNat) encUnary) encUnary :=
    unary_add' (unary_mul' (const 2) (snd (encPair encNat encNat) encUnary)) (const 1)
  exact unary_to_binary.comp hUn

/-- Helper: building the two incident subdivided edges for one indexed canonical edge. -/
private theorem computableInPolyTime_subEdgePair :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => [(2 * p.1.1, 2 * p.2 + 1), (2 * p.1.2, 2 * p.2 + 1)])
      (encPair (encPair encNat encNat) encUnary) (encList (encPair encNat encNat)) := by
  let encP := encPair (encPair encNat encNat) encUnary
  have hE1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 2 * p.1.1) encP encNat :=
    binary_mul' (const 2) ((fst encNat encNat).comp (fst (encPair encNat encNat) encUnary))
  have hE2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 2 * p.1.2) encP encNat :=
    binary_mul' (const 2) ((snd encNat encNat).comp (fst (encPair encNat encNat) encUnary))
  have hEdge1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (2 * p.1.1, 2 * p.2 + 1))
      encP (encPair encNat encNat) := hE1.prod computableInPolyTime_oddSubId
  have hEdge2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (2 * p.1.2, 2 * p.2 + 1))
      encP (encPair encNat encNat) := hE2.prod computableInPolyTime_oddSubId
  have hTail : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => [(2 * p.1.2, 2 * p.2 + 1)])
      encP (encList (encPair encNat encNat)) := by
    simpa only [Function.comp_def] using
      (cons (encPair encNat encNat)).comp (hEdge2.prod (const []))
  simpa only [Function.comp_def] using
    (cons (encPair encNat encNat)).comp (hEdge1.prod hTail)

/-- `rawSubdivideGraph` is polynomial-time. -/
theorem computableInPolyTime_rawSubdivideGraph :
    ComputableInPolyTime rawSubdivideGraph encGraph encGraph := by
  unfold rawSubdivideGraph
  have hVs : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices)
      encGraph (encList encNat) :=
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hZip : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => (canonEdges G).zipIdx)
      encGraph (encList (encPair (encPair encNat encNat) encUnary)) :=
    (zipIdx (encPair encNat encNat)).comp computableInPolyTime_canonEdges
  have hEvenVs : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => G.distinctVertices.map fun u => 2 * u)
      encGraph (encList encNat) :=
    mapWithInput hVs (binary_mul' (const 2) (snd encGraph encNat))
  have hOddVs : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => (canonEdges G).zipIdx.map fun p => 2 * p.2 + 1)
      encGraph (encList encNat) :=
    mapWithInput hZip (computableInPolyTime_oddSubId.comp (snd encGraph _))
  have hVerts : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (G.distinctVertices.map fun u => 2 * u) ++
          ((canonEdges G).zipIdx.map fun p => 2 * p.2 + 1))
      encGraph (encList encNat) :=
    (listAppend encNat).comp (hEvenVs.prod hOddVs)
  have hEdges : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (canonEdges G).zipIdx.flatMap fun p =>
          [(2 * p.1.1, 2 * p.2 + 1), (2 * p.1.2, 2 * p.2 + 1)])
      encGraph (encList (encPair encNat encNat)) := by
    apply flatMapWithInput hZip
    simpa only [Function.comp_def] using
      computableInPolyTime_subEdgePair.comp
        (snd encGraph (encPair (encPair encNat encNat) encUnary))
  exact encGraph_mk_polyTime hVerts hEdges

/-- `allWeightsPosBool` is polynomial-time. -/
theorem computableInPolyTime_allWeightsPosBool :
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) => allWeightsPosBool p.1 p.2)
      (encPair encGraph (encList (encPair encNat encNat))) encBool := by
  unfold allWeightsPosBool
  let encL := encList (encPair encNat encNat)
  have hVs : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) => p.1.distinctVertices)
      (encPair encGraph encL) (encList encNat) :=
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp (fst encGraph encL)
  apply allWithInput hVs
  exact binary_lt' (const 0)
    (computableInPolyTime_lookupNat_comp
      ((snd encGraph encL).comp (fst (encPair encGraph encL) encNat))
      (snd (encPair encGraph encL) encNat))

/-- `rawSubdivideInstance` is polynomial-time. -/
theorem computableInPolyTime_rawSubdivideInstance :
    ComputableInPolyTime rawSubdivideInstance encEdgeTreeSearch encVertexTreeSearch := by
  unfold rawSubdivideInstance
  let encL := encList (encPair encNat encNat)
  have hG : ComputableInPolyTime (fun inst : EdgeTreeSearchInstance => inst.1.1)
      encEdgeTreeSearch encGraph :=
    (fst encGraph encL).comp (fst (encPair encGraph encL) encNat)
  have hWList : ComputableInPolyTime (fun inst : EdgeTreeSearchInstance => inst.1.2)
      encEdgeTreeSearch encL :=
    (snd encGraph encL).comp (fst (encPair encGraph encL) encNat)
  have hK : ComputableInPolyTime (fun inst : EdgeTreeSearchInstance => inst.2)
      encEdgeTreeSearch encNat :=
    snd (encPair encGraph encL) encNat
  have hVs : ComputableInPolyTime (fun inst : EdgeTreeSearchInstance => inst.1.1.distinctVertices)
      encEdgeTreeSearch (encList encNat) :=
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hG
  have hZip :
      ComputableInPolyTime (fun inst : EdgeTreeSearchInstance => (canonEdges inst.1.1).zipIdx)
        encEdgeTreeSearch (encList (encPair (encPair encNat encNat) encUnary)) :=
    (zipIdx (encPair encNat encNat)).comp (computableInPolyTime_canonEdges.comp hG)
  have hGraph' : ComputableInPolyTime
      (fun inst : EdgeTreeSearchInstance => rawSubdivideGraph inst.1.1)
      encEdgeTreeSearch encGraph := by
    simpa only [Function.comp_def] using computableInPolyTime_rawSubdivideGraph.comp hG
  have hC1 : ComputableInPolyTime
      (fun inst : EdgeTreeSearchInstance =>
        inst.1.1.distinctVertices.map fun u => (2 * u, inst.2 + 1))
      encEdgeTreeSearch encL :=
    mapWithInput hVs
      ((binary_mul' (const 2) (snd encEdgeTreeSearch encNat)).prod
        (binary_add' (hK.comp (fst encEdgeTreeSearch encNat)) (const 1)))
  have hC2 : ComputableInPolyTime
      (fun inst : EdgeTreeSearchInstance =>
        (canonEdges inst.1.1).zipIdx.map fun p => (2 * p.2 + 1, 1))
      encEdgeTreeSearch encL :=
    mapWithInput hZip
      ((computableInPolyTime_oddSubId.comp (snd encEdgeTreeSearch _)).prod (const 1))
  have hCList' : ComputableInPolyTime
      (fun inst : EdgeTreeSearchInstance =>
        (inst.1.1.distinctVertices.map fun u => (2 * u, inst.2 + 1)) ++
          ((canonEdges inst.1.1).zipIdx.map fun p => (2 * p.2 + 1, 1)))
      encEdgeTreeSearch encL :=
    (listAppend (encPair encNat encNat)).comp (hC1.prod hC2)
  have hW1 : ComputableInPolyTime
      (fun inst : EdgeTreeSearchInstance =>
        inst.1.1.distinctVertices.map fun u => (2 * u, lookupNat inst.1.2 u))
      encEdgeTreeSearch encL :=
    mapWithInput hVs
      ((binary_mul' (const 2) (snd encEdgeTreeSearch encNat)).prod
        (computableInPolyTime_lookupNat_comp
          (hWList.comp (fst encEdgeTreeSearch encNat)) (snd encEdgeTreeSearch encNat)))
  have hW2 : ComputableInPolyTime
      (fun inst : EdgeTreeSearchInstance =>
        (canonEdges inst.1.1).zipIdx.map fun p => (2 * p.2 + 1, 0))
      encEdgeTreeSearch encL :=
    mapWithInput hZip
      ((computableInPolyTime_oddSubId.comp (snd encEdgeTreeSearch _)).prod (const 0))
  have hWList' : ComputableInPolyTime
      (fun inst : EdgeTreeSearchInstance =>
        (inst.1.1.distinctVertices.map fun u => (2 * u, lookupNat inst.1.2 u)) ++
          ((canonEdges inst.1.1).zipIdx.map fun p => (2 * p.2 + 1, 0)))
      encEdgeTreeSearch encL :=
    (listAppend (encPair encNat encNat)).comp (hW1.prod hW2)
  have hWTot : ComputableInPolyTime
      (fun inst : EdgeTreeSearchInstance =>
        (inst.1.1.distinctVertices.map fun u => lookupNat inst.1.2 u).sum)
      encEdgeTreeSearch encNat :=
    binary_sum.comp (mapWithInput hVs
      (computableInPolyTime_lookupNat_comp
        (hWList.comp (fst encEdgeTreeSearch encNat)) (snd encEdgeTreeSearch encNat)))
  have hBudget' : ComputableInPolyTime
      (fun inst : EdgeTreeSearchInstance =>
        inst.2 + (inst.1.1.distinctVertices.map fun u => lookupNat inst.1.2 u).sum * (inst.2 + 1))
      encEdgeTreeSearch encNat :=
    binary_add' hK (binary_mul' hWTot (binary_add' hK (const 1)))
  exact ((hGraph'.prod hCList').prod hWList').prod hBudget'

/-- Core membership equivalence on valid positive-weight tree instances (`main.tex:853-876`). -/
private theorem rawSubdivideInstance_mem_iff (inst : EdgeTreeSearchInstance)
    (hTree : inst.1.1.induced.IsTree)
    (hwPos : ∀ v : {v // v ∈ inst.1.1.vertices}, 0 < lookupNat inst.1.2 v.1) :
    inst ∈ EdgeTreeSearchPos ↔ rawSubdivideInstance inst ∈ VertexTreeSearch := by
  let G := inst.1.1
  let e := rawSubdivideIso G
  have hTree' : (rawSubdivideGraph G).induced.IsTree :=
    (iso_isTree_iff e).mp (subdivide_isTree hTree)
  rw [mem_edgeTreeSearchPos_iff, mem_vertexTreeSearch_iff]
  simp only [hTree, hwPos, implies_true, true_and]
  have hTreeRaw : (rawSubdivideInstance inst).1.1.1.induced.IsTree := hTree'
  simp only [hTreeRaw, true_and]
  rw [subdivide_yes_iff hTree hwPos inst.2, ← rawSubdivideInstance_budget inst]
  have hIso := exists_decisionTree_cost_le_of_iso e
    (fun v => lookupNat (rawSubdivideInstance inst).1.1.2 v.1)
    (fun v => lookupNat (rawSubdivideInstance inst).1.2 v.1)
    (rawSubdivideInstance inst).2
  have hFunC : (fun v => lookupNat (rawSubdivideInstance inst).1.1.2 (e v).1) =
      subdivideCost G.induced inst.2 := by
    funext x; exact lookupNat_rawSubdivide_cost inst x
  have hFunW : (fun v => lookupNat (rawSubdivideInstance inst).1.2 (e v).1) =
      subdivideWeight G.induced (fun v => lookupNat inst.1.2 v.1) := by
    funext x; exact lookupNat_rawSubdivide_weight inst x
  rw [hFunC, hFunW] at hIso
  exact hIso

/-- **Polynomial-time reduction (`Δ(T) ≤ 16` regime, `main.tex:844-880`)**:
positive-weight edge-query Tree Search on trees with `Δ(T) ≤ 16` reduces in polynomial time to
vertex-query Decision Tree Search on trees with `Δ(T) ≤ 16`. -/
theorem polyTimeReducible_edgeToVertex_deg16 :
    Cslib.Complexity.PolyTimeReducible encEdgeTreeSearch encVertexTreeSearch
      EdgeTreeSearchDeg16 VertexTreeSearchDeg16 := by
  refine ⟨subdivideInstanceDeg16, ?_, ?_⟩
  · unfold subdivideInstanceDeg16
    let encL := encList (encPair encNat encNat)
    have hG : ComputableInPolyTime (fun inst : EdgeTreeSearchInstance => inst.1.1)
        encEdgeTreeSearch encGraph :=
      (fst encGraph encL).comp (fst (encPair encGraph encL) encNat)
    have hCond : ComputableInPolyTime
        (fun inst : EdgeTreeSearchInstance =>
          isTreeBool inst.1.1 && allWeightsPosBool inst.1.1 inst.1.2 &&
            maxDegLeBool 16 inst.1.1)
        encEdgeTreeSearch encBool :=
      bool_and'
        (bool_and' (computableInPolyTime_isTreeBool.comp hG)
          (computableInPolyTime_allWeightsPosBool.comp (fst (encPair encGraph encL) encNat)))
        ((computableInPolyTime_maxDegLeBool 16).comp hG)
    exact ite' hCond computableInPolyTime_rawSubdivideInstance (const noVertexTreeInstance)
  · intro inst
    unfold subdivideInstanceDeg16
    by_cases hCond : (isTreeBool inst.1.1 && allWeightsPosBool inst.1.1 inst.1.2 &&
        maxDegLeBool 16 inst.1.1) = true
    · simp only [hCond, ↓reduceIte]
      simp only [Bool.and_eq_true, isTreeBool_eq_true_iff, allWeightsPosBool_eq_true_iff,
        maxDegLeBool_eq_true_iff] at hCond
      obtain ⟨⟨hTree, hwPos⟩, hDeg⟩ := hCond
      have hDeg' : (rawSubdivideInstance inst).1.1.1.induced.maxDegree ≤ 16 := by
        classical
        change (rawSubdivideGraph inst.1.1).induced.maxDegree ≤ 16
        rw [← iso_maxDegree_eq (rawSubdivideIso inst.1.1)]
        have hSubDeg := subdivide_maxDegree_le inst.1.1.induced
        omega
      rw [mem_edgeTreeSearchDeg16_iff, mem_vertexTreeSearchDeg16_iff]
      simp only [hDeg, hDeg', and_true]
      exact rawSubdivideInstance_mem_iff inst hTree hwPos
    · simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      have hNotL : inst ∉ EdgeTreeSearchDeg16 := by
        intro hMem
        rw [mem_edgeTreeSearchDeg16_iff, mem_edgeTreeSearchPos_iff] at hMem
        apply hCond
        simp only [Bool.and_eq_true, isTreeBool_eq_true_iff, allWeightsPosBool_eq_true_iff,
          maxDegLeBool_eq_true_iff]
        exact ⟨⟨hMem.1.1, hMem.1.2.1⟩, hMem.2⟩
      have hNotR : noVertexTreeInstance ∉ VertexTreeSearchDeg16 := fun h =>
        noVertexTreeInstance_notMem ((mem_vertexTreeSearchDeg16_iff.mp h).1)
      exact iff_of_false hNotL hNotR

/-- **Polynomial-time reduction (`diam(T) ≤ 4 ↦ diam(T') ≤ 8` regime, `main.tex:844-880`)**:
positive-weight edge-query Tree Search on trees with `diam(T) ≤ 4` reduces in polynomial time to
vertex-query Decision Tree Search on trees with `diam(T) ≤ 8`. -/
theorem polyTimeReducible_edgeToVertex_diam8 :
    Cslib.Complexity.PolyTimeReducible encEdgeTreeSearch encVertexTreeSearch
      EdgeTreeSearchDiam4 VertexTreeSearchDiam8 := by
  refine ⟨subdivideInstanceDiam4, ?_, ?_⟩
  · unfold subdivideInstanceDiam4
    let encL := encList (encPair encNat encNat)
    have hG : ComputableInPolyTime (fun inst : EdgeTreeSearchInstance => inst.1.1)
        encEdgeTreeSearch encGraph :=
      (fst encGraph encL).comp (fst (encPair encGraph encL) encNat)
    have hCond : ComputableInPolyTime
        (fun inst : EdgeTreeSearchInstance =>
          isTreeBool inst.1.1 && allWeightsPosBool inst.1.1 inst.1.2 &&
            diamLeBool 4 inst.1.1)
        encEdgeTreeSearch encBool :=
      bool_and'
        (bool_and' (computableInPolyTime_isTreeBool.comp hG)
          (computableInPolyTime_allWeightsPosBool.comp (fst (encPair encGraph encL) encNat)))
        ((computableInPolyTime_diamLeBool 4).comp hG)
    exact ite' hCond computableInPolyTime_rawSubdivideInstance (const noVertexTreeInstance)
  · intro inst
    unfold subdivideInstanceDiam4
    by_cases hCond : (isTreeBool inst.1.1 && allWeightsPosBool inst.1.1 inst.1.2 &&
        diamLeBool 4 inst.1.1) = true
    · simp only [hCond, ↓reduceIte]
      simp only [Bool.and_eq_true, isTreeBool_eq_true_iff, allWeightsPosBool_eq_true_iff] at hCond
      obtain ⟨⟨hTree, hwPos⟩, hDiamB⟩ := hCond
      have hDiam : inst.1.1.induced.diam ≤ 4 :=
        (diamLeBool_eq_true_iff 4 hTree.connected).mp hDiamB
      have hDiam' : (rawSubdivideInstance inst).1.1.1.induced.diam ≤ 8 := by
        change (rawSubdivideGraph inst.1.1).induced.diam ≤ 8
        rw [← iso_diam_eq (rawSubdivideIso inst.1.1), subdivide_diam_eq hTree]
        omega
      rw [mem_edgeTreeSearchDiam4_iff, mem_vertexTreeSearchDiam8_iff]
      simp only [hDiam, hDiam', and_true]
      exact rawSubdivideInstance_mem_iff inst hTree hwPos
    · simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      have hNotL : inst ∉ EdgeTreeSearchDiam4 := by
        intro hMem
        rw [mem_edgeTreeSearchDiam4_iff, mem_edgeTreeSearchPos_iff] at hMem
        apply hCond
        simp only [Bool.and_eq_true, isTreeBool_eq_true_iff, allWeightsPosBool_eq_true_iff]
        exact ⟨⟨hMem.1.1, hMem.1.2.1⟩,
          (diamLeBool_eq_true_iff 4 hMem.1.1.connected).mpr hMem.2⟩
      have hNotR : noVertexTreeInstance ∉ VertexTreeSearchDiam8 := fun h =>
        noVertexTreeInstance_notMem ((mem_vertexTreeSearchDiam8_iff.mp h).1)
      exact iff_of_false hNotL hNotR

/-- **Appendix B Theorem (Bounded-Degree Regime, `main.tex:836-838`)**:
given NP-hardness of positive-weight edge-query Tree Search on trees with `Δ(T) ≤ 16`
(Jacobs et al., 2010), the Decision Tree Search Problem restricted to trees with `Δ(T) ≤ 16` is
`NP`-complete. -/
theorem vertexTreeSearchDeg16_npComplete
    (hHard : Cslib.Complexity.NPHard encEdgeTreeSearch EdgeTreeSearchDeg16) :
    Cslib.Complexity.NPComplete encVertexTreeSearch VertexTreeSearchDeg16 :=
  ⟨vertexTreeSearchDeg16_mem_NP, hHard.trans polyTimeReducible_edgeToVertex_deg16⟩

/-- **Appendix B Theorem (Bounded-Diameter Regime, `main.tex:836-838`)**:
given NP-hardness of positive-weight edge-query Tree Search on trees with `diam(T) ≤ 4`
(Jacobs et al., 2010), the Decision Tree Search Problem restricted to trees with `diam(T) ≤ 8` is
`NP`-complete. -/
theorem vertexTreeSearchDiam8_npComplete
    (hHard : Cslib.Complexity.NPHard encEdgeTreeSearch EdgeTreeSearchDiam4) :
    Cslib.Complexity.NPComplete encVertexTreeSearch VertexTreeSearchDiam8 :=
  ⟨vertexTreeSearchDiam8_mem_NP, hHard.trans polyTimeReducible_edgeToVertex_diam8⟩

/-- Joint non-vacuity witness for Appendix B: the concrete 2-vertex tree `K_2` with unit weights
and budget `K = 2` belongs to both `EdgeTreeSearchDeg16` and `EdgeTreeSearchDiam4`, and its images
under `subdivideInstanceDeg16` and `subdivideInstanceDiam4` belong to `VertexTreeSearchDeg16` and
`VertexTreeSearchDiam8`. -/
theorem hardness_reduction_nonvacuity_witness :
    ∃ inst : EdgeTreeSearchInstance,
      inst ∈ EdgeTreeSearchDeg16 ∧
      inst ∈ EdgeTreeSearchDiam4 ∧
      subdivideInstanceDeg16 inst ∈ VertexTreeSearchDeg16 ∧
      subdivideInstanceDiam4 inst ∈ VertexTreeSearchDiam8 := by
  let G : Cslib.Complexity.Graph := ⟨[0, 1], [(0, 1)]⟩
  let wList : List (ℕ × ℕ) := [(0, 1), (1, 1)]
  let inst : EdgeTreeSearchInstance := ((G, wList), 2)
  have h0Mem : (0 : ℕ) ∈ G.vertices := by simp [G]
  have h1Mem : (1 : ℕ) ∈ G.vertices := by simp [G]
  let v0 : {v // v ∈ G.vertices} := ⟨0, h0Mem⟩
  let v1 : {v // v ∈ G.vertices} := ⟨1, h1Mem⟩
  have hv01 : v0 ≠ v1 := fun h => by
    have := congrArg Subtype.val h
    simp [v0, v1] at this
  have hCases : ∀ x : {v // v ∈ G.vertices}, x = v0 ∨ x = v1 := by
    rintro ⟨val, hval⟩
    simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hval
    rcases hval with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hadj : G.induced.Adj v0 v1 := by
    rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
    exact ⟨fun h => hv01 (Subtype.ext h), Or.inl (by simp [G, v0, v1])⟩
  have hConn : G.induced.Connected := by
    refine { preconnected := fun x y => ?_, nonempty := ⟨v0⟩ }
    rcases hCases x with rfl | rfl <;> rcases hCases y with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable hadj
    · exact SimpleGraph.Adj.reachable hadj.symm
    · exact SimpleGraph.Reachable.refl _
  have hUniv : (Finset.univ : Finset {v // v ∈ G.vertices}) = {v0, v1} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hCases x
  have hCardV : Nat.card {v // v ∈ G.vertices} = 2 := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, hUniv, Finset.card_pair hv01]
  have hEdgeSet : G.induced.edgeSet = {s(v0, v1)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_singleton_iff, Sym2.eq_iff]
      rcases hCases a with rfl | rfl <;> rcases hCases b with rfl | rfl
      · simp [SimpleGraph.irrefl, hv01]
      · simp only [true_and, true_or, iff_true]; exact hadj
      · simp only [true_and, or_true, iff_true]; exact hadj.symm
      · simp [SimpleGraph.irrefl, hv01.symm]
  have hTree : G.induced.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card, hCardV, hEdgeSet,
      Nat.card_coe_set_eq, Set.ncard_singleton]
    exact ⟨hConn, rfl⟩
  have hW0 : lookupNat wList 0 = 1 :=
    lookupNat_eq_of_nodup (by decide) (by simp [wList])
  have hW1 : lookupNat wList 1 = 1 :=
    lookupNat_eq_of_nodup (by decide) (by simp [wList])
  have hPos : ∀ v : {v // v ∈ G.vertices}, 0 < lookupNat wList v.1 := by
    intro v
    rcases hCases v with rfl | rfl
    · simp [v0, hW0]
    · simp [v1, hW1]
  have hDeg : G.induced.maxDegree ≤ 16 := by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro v
    have hle : G.induced.degree v ≤ Fintype.card {x // x ∈ G.vertices} := by
      rw [SimpleGraph.degree]
      exact Finset.card_le_univ _
    have hcard : Fintype.card {x // x ∈ G.vertices} = 2 := by
      rw [← Nat.card_eq_fintype_card, hCardV]
    omega
  have hDiam : G.induced.diam ≤ 4 := by
    have : Nonempty {v // v ∈ G.vertices} := ⟨v0⟩
    have hediam : G.induced.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hConn
    have hEd : G.induced.ediam ≤ 4 := by
      apply SimpleGraph.ediam_le_of_edist_le
      intro x y
      rcases hCases x with rfl | rfl <;> rcases hCases y with rfl | rfl
      · simp
      · exact (SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)).trans
          (by simp)
      · exact (SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil)).trans
          (by simp)
      · simp
    rw [SimpleGraph.diam]
    exact Nat.cast_le.mp ((ENat.natCast_toNat hediam).symm ▸ hEd)
  have hTreeB : isTreeBool G = true := (isTreeBool_eq_true_iff G).mpr hTree
  have hPosB : allWeightsPosBool G wList = true := (allWeightsPosBool_eq_true_iff G wList).mpr hPos
  have hDegB : maxDegLeBool 16 G = true := (maxDegLeBool_eq_true_iff 16 G).mpr hDeg
  have hDiamB : diamLeBool 4 G = true := (diamLeBool_eq_true_iff 4 hConn).mpr hDiam
  have hHalf0 : edgeHalf G.induced Finset.univ v0 v1 = {v0} := by
    ext x
    rw [Finset.mem_singleton]
    constructor
    · intro hx
      rcases hCases x with rfl | rfl
      · rfl
      · exact False.elim (Finset.disjoint_left.mp (disjoint_edgeHalf hTree.isAcyclic hadj) hx
          (self_mem_edgeHalf G.induced (Finset.mem_univ v1) v0))
    · rintro rfl
      exact self_mem_edgeHalf G.induced (Finset.mem_univ v0) v1
  have hHalf1 : edgeHalf G.induced Finset.univ v1 v0 = {v1} := by
    ext x
    rw [Finset.mem_singleton]
    constructor
    · intro hx
      rcases hCases x with rfl | rfl
      · exact False.elim (Finset.disjoint_left.mp (disjoint_edgeHalf hTree.isAcyclic hadj)
          (self_mem_edgeHalf G.induced (Finset.mem_univ v0) v1) hx)
      · rfl
    · rintro rfl
      exact self_mem_edgeHalf G.induced (Finset.mem_univ v1) v0
  let D : EdgeDecisionTree G.induced :=
    EdgeDecisionTreeOn.branch (isConnectedSubset_univ hTree.connected) v0 v1
      (Finset.mem_univ v0) (Finset.mem_univ v1) hadj
      (EdgeDecisionTreeOn.leaf v0 hHalf0) (EdgeDecisionTreeOn.leaf v1 hHalf1)
  have hCostD : edgeCost G.induced (fun v => lookupNat wList v.1) D ≤ 2 := by
    rw [edgeCost_eq_edgeCostOn, EdgeDecisionTreeOn.edgeCostOn_branch,
      EdgeDecisionTreeOn.edgeCostOn_leaf, EdgeDecisionTreeOn.edgeCostOn_leaf,
      add_zero, add_zero, setWeight_eq_sum, hUniv, Finset.sum_pair hv01]
    simp [v0, v1, hW0, hW1]
  have hMemPos : inst ∈ EdgeTreeSearchPos :=
    mem_edgeTreeSearchPos_iff.mpr ⟨hTree, hPos, D, hCostD⟩
  have hMemDeg : inst ∈ EdgeTreeSearchDeg16 :=
    mem_edgeTreeSearchDeg16_iff.mpr ⟨hMemPos, hDeg⟩
  have hMemDiam : inst ∈ EdgeTreeSearchDiam4 :=
    mem_edgeTreeSearchDiam4_iff.mpr ⟨hMemPos, hDiam⟩
  have hImgDeg : subdivideInstanceDeg16 inst ∈ VertexTreeSearchDeg16 := by
    have hCond : (isTreeBool G && allWeightsPosBool G wList && maxDegLeBool 16 G) = true := by
      simp [hTreeB, hPosB, hDegB]
    have hSub : subdivideInstanceDeg16 inst = rawSubdivideInstance inst := by
      simp [subdivideInstanceDeg16, inst, hCond]
    rw [hSub, mem_vertexTreeSearchDeg16_iff]
    refine ⟨(rawSubdivideInstance_mem_iff inst hTree hPos).mp hMemPos, ?_⟩
    classical
    change (rawSubdivideGraph G).induced.maxDegree ≤ 16
    rw [← iso_maxDegree_eq (rawSubdivideIso G)]
    have := subdivide_maxDegree_le G.induced
    omega
  have hImgDiam : subdivideInstanceDiam4 inst ∈ VertexTreeSearchDiam8 := by
    have hCond : (isTreeBool G && allWeightsPosBool G wList && diamLeBool 4 G) = true := by
      simp [hTreeB, hPosB, hDiamB]
    have hSub : subdivideInstanceDiam4 inst = rawSubdivideInstance inst := by
      simp [subdivideInstanceDiam4, inst, hCond]
    rw [hSub, mem_vertexTreeSearchDiam8_iff]
    refine ⟨(rawSubdivideInstance_mem_iff inst hTree hPos).mp hMemPos, ?_⟩
    change (rawSubdivideGraph G).induced.diam ≤ 8
    rw [← iso_diam_eq (rawSubdivideIso G), subdivide_diam_eq hTree]
    omega
  exact ⟨inst, hMemDeg, hMemDiam, hImgDeg, hImgDiam⟩

end PolyTimeReductions

end Papers.arxiv_2511_06564
