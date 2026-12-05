module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Henzinger, Evangelos Kosinas, Robin
   Münk, Harald Räcke, "Efficient Contractions of Dynamic Graphs -- with Applications",
   arXiv:2509.05157, https://arxiv.org/abs/2509.05157, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2025.36. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Multigraph
public import CslibFrontier.Foundations.Combinatorics.Multigraph.MinimumSpanningForest
public import CslibFrontier.Foundations.Combinatorics.WeightedCut
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Quotient

/-!
# Core Definitions for Dynamic Graph Contractions and NMC Sparsifiers

This module establishes the foundational graph-theoretic, cut-theoretic, contraction, and
asymptotic definitions for the Lean 4 formalization of Henzinger, Kosinas, Münk, and Räcke,
*Efficient Contractions of Dynamic Graphs -- with Applications* (`arXiv:2509.05157`,
`main.tex`, Section 2 `sec:preliminaries`).

## Main definitions

* `adjWeight`, `multigraphWeight`: canonical `Cslib.WeightedCut.IsMultigraph` weight matrices for
  `SimpleGraph` and `Cslib.Multigraph` (`ends : E → Sym2 V`) carriers.
* `joinsSetoid`, `contractMap`, `preservedEdges`, `contractedWeight`: edge-set contractions of a
  graph or multigraph, preserving parallel edges across distinct components and dropping loops.
* `IsNonTrivialVertexCut`, `IsMinCut`, `IsNonTrivialMinCut`, `IsNMCSparsifier`: trivial versus
  non-trivial minimum cuts and non-trivial minimum cut (NMC) sparsifiers.
* `IsKForestDecomposition`, `forestUnion`: Nagamochi–Ibaraki `k`-forest decompositions.
* `IsKEdgeConnectedOn`, `IsMaximalKEdgeConnected`: `k`-edge-connected induced subgraphs and
  maximal `k`-edge-connected subgraphs.
* `IsPolyLog`, `IsSubPoly`: polylogarithmic (`Õ(1)`) and subpolynomial (`n^{o(1)}`) growth bounds.

## Main results

* `isMultigraph_adjWeight`, `rowDeg_adjWeight`, `isMultigraph_multigraphWeight`: compatibility of
  simple graphs and edge-labeled multigraphs with `Cslib.WeightedCut`.
* `isContractionOf_contractedWeight`: edge-set contraction satisfies
  `Cslib.WeightedCut.IsContractionOf`, immediately yielding cut-value preservation along pullbacks.
* `isNMCSparsifier_of_disjoint_nonTrivialMinCuts`: contracting an edge set disjoint from every
  non-trivial minimum cut yields an NMC sparsifier.
-/

public section

namespace Papers.arxiv_2509_05157

open Finset
open Cslib.Multigraph Cslib.WeightedCut

private theorem exists_sym2_eq {V : Type*} (s : Sym2 V) : ∃ a b : V, s = s(a, b) :=
  Sym2.ind (fun a b => ⟨a, b, rfl⟩) s

/-! ### Simple graph and multigraph weight matrices -/

section WeightMatrices

variable {V E : Type*}

/-- Symmetric 0/1 adjacency weight matrix of a simple graph, bridging `SimpleGraph` with
`Cslib.WeightedCut`. -/
def adjWeight (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  if G.Adj u v then 1 else 0

/-- `adjWeight G u v = 1` when `G.Adj u v`. -/
theorem adjWeight_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) :
    adjWeight G u v = 1 := by
  simp [adjWeight, h]

/-- `adjWeight G u v = 0` when `¬G.Adj u v`. -/
theorem adjWeight_of_not_adj {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (h : ¬G.Adj u v) : adjWeight G u v = 0 := by
  simp [adjWeight, h]

/-- The adjacency weight matrix of a simple graph is a loopless symmetric multigraph. -/
theorem isMultigraph_adjWeight (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsMultigraph (adjWeight G) := by
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · simp only [adjWeight, SimpleGraph.adj_comm]
  · simp [adjWeight]

/-- Row degree in `adjWeight G` agrees with `SimpleGraph.degree`. -/
theorem rowDeg_adjWeight [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    rowDeg (adjWeight G) v = G.degree v := by
  classical
  rw [rowDeg, ← SimpleGraph.card_neighborFinset_eq_degree]
  have h : ∀ u : V, adjWeight G v u = if u ∈ G.neighborFinset v then 1 else 0 := by
    intro u
    simp [adjWeight, SimpleGraph.mem_neighborFinset]
  simp_rw [h, Finset.sum_boole, Nat.cast_id]
  congr 1
  ext u
  simp

/-- The doubled weight of `adjWeight G` equals twice the number of edges of `G`. -/
theorem totalDoubledWeight_adjWeight [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    totalDoubledWeight (adjWeight G) = 2 * G.edgeFinset.card := by
  rw [totalDoubledWeight]
  simp_rw [rowDeg_adjWeight]
  exact SimpleGraph.sum_degrees_eq_twice_card_edges G

/-- Cut edges of a simple graph `G` crossing a vertex subset `S`. -/
def simpleEdgeCut [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∃ u ∈ S, ∃ v ∈ Finset.univ \ S, e = s(u, v)

/-- Membership characterization for `simpleEdgeCut`. -/
theorem mem_simpleEdgeCut_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {u v : V} :
    s(u, v) ∈ simpleEdgeCut G S ↔
      G.Adj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) := by
  simp only [simpleEdgeCut, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    mem_sdiff, mem_univ, true_and, Sym2.eq_iff]
  constructor
  · rintro ⟨hadj, a, ha, b, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hadj, Or.inl ⟨ha, hb⟩⟩
    · exact ⟨hadj, Or.inr ⟨ha, hb⟩⟩
  · rintro ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · exact ⟨hadj, u, hu, v, hv, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hadj, v, hv, u, hu, Or.inr ⟨rfl, rfl⟩⟩

/-- The cardinality of `simpleEdgeCut G S` equals `Cslib.WeightedCut.cutWeight (adjWeight G) S`. -/
theorem card_simpleEdgeCut_eq_cutWeight [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    (simpleEdgeCut G S).card = cutWeight (adjWeight G) S := by
  rw [cutWeight]
  have hsum :
      ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, adjWeight G u v =
        ((S ×ˢ (Finset.univ \ S)).filter fun p => G.Adj p.1 p.2).card := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp [adjWeight]
  rw [hsum]
  symm
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product, mem_sdiff, mem_univ, true_and] at hp
    exact (mem_simpleEdgeCut_iff G).mpr ⟨hp.2, Or.inl ⟨hp.1.1, hp.1.2⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [mem_filter, mem_product, mem_sdiff, mem_univ, true_and] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso; exact hp₁.1.2 (h2 ▸ hp₂.1.1)
  · intro e he
    rcases exists_sym2_eq e with ⟨u, v, rfl⟩
    obtain ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ := (mem_simpleEdgeCut_iff G).mp he
    · exact ⟨(u, v), by simp [hu, hv, hadj], rfl⟩
    · exact ⟨(v, u), by simp [hu, hv, hadj.symm], Sym2.eq_swap⟩

/-- Edge-multiplicity matrix of a finite edge-labeled multigraph `ends : E → Sym2 V` on an active
edge set `E_all : Finset E`, ignoring self-loops (Section 2). -/
def multigraphWeight [DecidableEq V] (ends : E → Sym2 V) (E_all : Finset E) (u v : V) : ℕ :=
  if u = v then 0 else (E_all.filter fun e => ends e = s(u, v)).card

/-- `multigraphWeight` is a loopless symmetric multigraph weight matrix. -/
theorem isMultigraph_multigraphWeight [DecidableEq V] (ends : E → Sym2 V) (E_all : Finset E) :
    IsMultigraph (multigraphWeight ends E_all) := by
  refine ⟨fun u v => ?_, fun u => by simp [multigraphWeight]⟩
  by_cases h : u = v
  · subst h; simp [multigraphWeight]
  · have h' : v ≠ u := Ne.symm h
    simp only [multigraphWeight, h, h', ↓reduceIte, Sym2.eq_swap]

/-- Cut weight of `multigraphWeight ends E_all` counts edges of `E_all` crossing `S`. -/
theorem cutWeight_multigraphWeight [Fintype V] [DecidableEq V] (ends : E → Sym2 V)
    (E_all : Finset E) (S : Finset V) :
    cutWeight (multigraphWeight ends E_all) S =
      (E_all.filter fun e => ∃ u ∈ S, ∃ v ∈ Finset.univ \ S, ends e = s(u, v)).card := by
  classical
  rw [cutWeight]
  have hbij :
      ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, multigraphWeight ends E_all u v =
        ∑ p ∈ S ×ˢ (Finset.univ \ S), (E_all.filter fun e => ends e = s(p.1, p.2)).card := by
    rw [sum_product]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    have huv : u ≠ v := fun h => (mem_sdiff.mp hv).2 (h ▸ hu)
    simp [multigraphWeight, huv]
  rw [hbij]
  have hdisj :
      (↑(S ×ˢ (Finset.univ \ S)) : Set (V × V)).PairwiseDisjoint
        (fun p => E_all.filter fun e => ends e = s(p.1, p.2)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [mem_coe, mem_product, mem_sdiff, mem_univ, true_and] at hp₁ hp₂
    simp only [mem_filter] at he₁ he₂
    have heq : s(p₁.1, p₁.2) = s(p₂.1, p₂.2) := he₁.2.symm.trans he₂.2
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne (Prod.ext h1 h2)
    · exact hp₁.2 (h2 ▸ hp₂.1)
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext e
  simp only [mem_biUnion, mem_product, mem_filter, mem_sdiff, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨hu, hv⟩, heE, hend⟩
    exact ⟨heE, u, hu, v, hv, hend⟩
  · rintro ⟨heE, u, hu, v, hv, hend⟩
    exact ⟨u, v, ⟨hu, hv⟩, heE, hend⟩

/-- Total doubled weight of `multigraphWeight ends E_all` equals twice the number of non-loop edges
in `E_all`. -/
theorem totalDoubledWeight_multigraphWeight [Fintype V] [DecidableEq V] (ends : E → Sym2 V)
    (E_all : Finset E) :
    totalDoubledWeight (multigraphWeight ends E_all) =
      2 * (E_all.filter fun e => ¬(ends e).IsDiag).card := by
  classical
  have hrow : ∀ u : V, rowDeg (multigraphWeight ends E_all) u =
      (E_all.filter fun e => ¬(ends e).IsDiag ∧ u ∈ ends e).card := by
    intro u
    rw [rowDeg]
    have h1 :
        ∑ v : V, multigraphWeight ends E_all u v =
          ∑ v ∈ Finset.univ.erase u, (E_all.filter fun e => ends e = s(u, v)).card := by
      rw [← Finset.add_sum_erase _ _ (mem_univ u)]
      simp only [multigraphWeight, ↓reduceIte, zero_add]
      refine sum_congr rfl fun v hv => ?_
      have huv : u ≠ v := (ne_of_mem_erase hv).symm
      simp [huv]
    rw [h1]
    have hdisj : (↑(Finset.univ.erase u) : Set V).PairwiseDisjoint
        (fun v => E_all.filter fun e => ends e = s(u, v)) := by
      intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      simp only [mem_filter] at he₁ he₂
      have heq := he₁.2.symm.trans he₂.2
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact hne h2
      · exact hne (h2.trans h1)
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext e
    simp only [mem_biUnion, mem_erase, mem_univ, and_true, mem_filter]
    constructor
    · rintro ⟨v, hvu, heE, hend⟩
      refine ⟨heE, ?_, by rw [hend]; simp⟩
      rw [hend, Sym2.mk_isDiag_iff]
      exact hvu.symm
    · rintro ⟨heE, hnd, hu_mem⟩
      rcases exists_sym2_eq (ends e) with ⟨a, b, hab⟩
      rw [hab, Sym2.mem_iff] at hu_mem
      rw [hab, Sym2.mk_isDiag_iff] at hnd
      rcases hu_mem with rfl | rfl
      · exact ⟨b, Ne.symm hnd, heE, hab⟩
      · exact ⟨a, hnd, heE, hab.trans Sym2.eq_swap⟩
  rw [totalDoubledWeight]
  simp_rw [hrow]
  have hdouble :
      ∑ u : V, (E_all.filter fun e => ¬(ends e).IsDiag ∧ u ∈ ends e).card =
        ∑ e ∈ E_all.filter (fun e => ¬(ends e).IsDiag),
          (Finset.univ.filter fun u : V => u ∈ ends e).card := by
    simp_rw [card_filter]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases hnd : (ends e).IsDiag
    · simp [hnd]
    · simp [hnd]
  rw [hdouble]
  have htwo : ∀ e ∈ E_all.filter (fun e => ¬(ends e).IsDiag),
      (Finset.univ.filter fun u : V => u ∈ ends e).card = 2 := by
    intro e he
    have hnd := (mem_filter.mp he).2
    rcases exists_sym2_eq (ends e) with ⟨a, b, hab⟩
    rw [hab, Sym2.mk_isDiag_iff] at hnd
    have hset : Finset.univ.filter (fun u : V => u ∈ ends e) = {a, b} := by
      ext u
      simp [hab, Sym2.mem_iff]
    rw [hset, card_pair hnd]
  rw [sum_congr rfl htwo, sum_const, smul_eq_mul, mul_comm]

end WeightMatrices

/-! ### Contractions of graphs and multigraphs -/

section Contraction

variable {V E : Type*}

/-- Equivalence relation on vertices identifying connected components of `(V, E_con)`. -/
def joinsSetoid (ends : E → Sym2 V) (E_con : Set E) : Setoid V where
  r := Joins ends E_con
  iseqv := Joins.equivalence

/-- Canonical quotient map sending each vertex of `G` to its connected component in `G[E_con]`. -/
def contractMap (ends : E → Sym2 V) (E_con : Set E) : V → Quotient (joinsSetoid ends E_con) :=
  Quotient.mk (joinsSetoid ends E_con)

/-- The contraction map is surjective onto the quotient vertex set. -/
theorem contractMap_surjective (ends : E → Sym2 V) (E_con : Set E) :
    Function.Surjective (contractMap ends E_con) :=
  Quotient.mk_surjective

/-- Two vertices collapse to the same supernode iff they are joined by edges of `E_con`. -/
theorem contractMap_eq_iff (ends : E → Sym2 V) (E_con : Set E) {u v : V} :
    contractMap ends E_con u = contractMap ends E_con v ↔ Joins ends E_con u v :=
  Quotient.eq (r := joinsSetoid ends E_con)

/-- An edge is preserved in the contraction induced by `E_con` iff its endpoints lie in distinct
connected components of `(V, E_con)` (Section 2, `E_pre`). -/
def IsPreservedEdge (ends : E → Sym2 V) (E_con : Set E) (e : E) : Prop :=
  ∀ u v, ends e = s(u, v) → ¬Joins ends E_con u v

/-- Equivalent formulation of `IsPreservedEdge` via `contractMap`. -/
theorem isPreservedEdge_iff (ends : E → Sym2 V) (E_con : Set E) {e : E} {u v : V}
    (h : ends e = s(u, v)) :
    IsPreservedEdge ends E_con e ↔ contractMap ends E_con u ≠ contractMap ends E_con v := by
  rw [ne_eq, contractMap_eq_iff]
  constructor
  · intro hp; exact hp u v h
  · intro hne a b hab
    rcases Sym2.eq_iff.mp (h.symm.trans hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact fun hj => hne hj.symm

/-- Every edge in `E_con` is contracted (not preserved). -/
theorem not_isPreservedEdge_of_mem {ends : E → Sym2 V} {E_con : Set E} {e : E}
    (he : e ∈ E_con) : ¬IsPreservedEdge ends E_con e := by
  intro hp
  rcases exists_sym2_eq (ends e) with ⟨u, v, huv⟩
  exact hp u v huv (Joins.of_mem he huv)

/-- Self-loops are never preserved in any contraction. -/
theorem not_isPreservedEdge_of_isDiag {ends : E → Sym2 V} {E_con : Set E} {e : E}
    (hd : (ends e).IsDiag) : ¬IsPreservedEdge ends E_con e := by
  intro hp
  rcases exists_sym2_eq (ends e) with ⟨u, v, huv⟩
  rw [huv, Sym2.mk_isDiag_iff] at hd
  subst hd
  exact hp u u huv (Joins.refl u)

/-- Preserved edges of `E_all` under contracting `E_con`. -/
noncomputable def preservedEdges (ends : E → Sym2 V) (E_all : Finset E) (E_con : Set E) :
    Finset E := by
  classical
  exact E_all.filter (IsPreservedEdge ends E_con)

/-- Membership in `preservedEdges`. -/
theorem mem_preservedEdges_iff (ends : E → Sym2 V) (E_all : Finset E) (E_con : Set E) {e : E} :
    e ∈ preservedEdges ends E_all E_con ↔ e ∈ E_all ∧ IsPreservedEdge ends E_con e := by
  classical
  simp [preservedEdges]

/-- `preservedEdges` is a subset of `E_all`. -/
theorem preservedEdges_subset (ends : E → Sym2 V) (E_all : Finset E) (E_con : Set E) :
    preservedEdges ends E_all E_con ⊆ E_all := by
  intro e he
  exact ((mem_preservedEdges_iff ends E_all E_con).mp he).1

/-- `preservedEdges` is disjoint from `E_con`. -/
theorem disjoint_preservedEdges_con (ends : E → Sym2 V) (E_all : Finset E) (E_con : Set E)
    {e : E} (he : e ∈ preservedEdges ends E_all E_con) : e ∉ E_con := fun hcon =>
  not_isPreservedEdge_of_mem hcon ((mem_preservedEdges_iff ends E_all E_con).mp he).2

/-- Weight matrix of the contracted multigraph obtained from `(V, E_all)` by contracting `E_con`:
self-loops are ignored, and parallel edges between distinct components are summed. -/
def contractedWeight (ends : E → Sym2 V) (E_all : Finset E) (E_con : Set E)
    [DecidableEq (Quotient (joinsSetoid ends E_con))]
    (a b : Quotient (joinsSetoid ends E_con)) : ℕ :=
  multigraphWeight (Sym2.map (contractMap ends E_con) ∘ ends) E_all a b

/-- The contracted weight matrix counts only preserved edges between distinct components, and
satisfies `Cslib.WeightedCut.IsContractionOf` with respect to `multigraphWeight ends E_all`. -/
theorem isContractionOf_contractedWeight [Fintype V] [DecidableEq V] (ends : E → Sym2 V)
    (E_all : Finset E) (E_con : Set E)
    [DecidableEq (Quotient (joinsSetoid ends E_con))] :
    IsContractionOf (multigraphWeight ends E_all) (contractMap ends E_con)
      (contractedWeight ends E_all E_con) := by
  classical
  refine ⟨contractMap_surjective ends E_con, ?_, ?_⟩
  · exact isMultigraph_multigraphWeight (Sym2.map (contractMap ends E_con) ∘ ends) E_all
  · intro a b hab
    simp only [contractedWeight, multigraphWeight, hab, ↓reduceIte]
    let fa : Finset V := Finset.univ.filter fun u => contractMap ends E_con u = a
    let fb : Finset V := Finset.univ.filter fun v => contractMap ends E_con v = b
    have hprod :
        ∑ u ∈ fa, ∑ v ∈ fb, (if u = v then 0 else (E_all.filter fun e => ends e = s(u, v)).card) =
          ∑ p ∈ fa ×ˢ fb, (E_all.filter fun e => ends e = s(p.1, p.2)).card := by
      rw [sum_product]
      refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
      have huv : u ≠ v := by
        intro h; subst h
        exact hab ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2)
      simp [huv]
    change (E_all.filter fun e => (Sym2.map (contractMap ends E_con) ∘ ends) e = s(a, b)).card =
      ∑ u ∈ fa, ∑ v ∈ fb, (if u = v then 0 else (E_all.filter fun e => ends e = s(u, v)).card)
    rw [hprod]
    have hdisj : (↑(fa ×ˢ fb) : Set (V × V)).PairwiseDisjoint
        (fun p => E_all.filter fun e => ends e = s(p.1, p.2)) := by
      intro p₁ hp₁ p₂ hp₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      simp only [mem_coe, mem_product, mem_filter, mem_univ, true_and, fa, fb] at hp₁ hp₂
      simp only [mem_filter] at he₁ he₂
      rcases Sym2.eq_iff.mp (he₁.2.symm.trans he₂.2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (Prod.ext h1 h2)
      · exact hab (hp₁.1.symm.trans (by rw [h1]; exact hp₂.2))
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext e
    simp only [Function.comp_apply, mem_filter, mem_biUnion, mem_product, mem_univ, true_and,
      Prod.exists, fa, fb]
    constructor
    · rintro ⟨heE, hmap⟩
      rcases exists_sym2_eq (ends e) with ⟨u, v, huv⟩
      rw [huv, Sym2.map_mk, Sym2.eq_iff] at hmap
      rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨u, v, ⟨h1, h2⟩, heE, huv⟩
      · exact ⟨v, u, ⟨h2, h1⟩, heE, huv.trans Sym2.eq_swap⟩
    · rintro ⟨u, v, ⟨hu, hv⟩, heE, huv⟩
      exact ⟨heE, by rw [huv, Sym2.map_mk, hu, hv]⟩

/-- The total doubled weight of the contracted multigraph equals twice the number of preserved
edges. -/
theorem totalDoubledWeight_contractedWeight (ends : E → Sym2 V)
    (E_all : Finset E) (E_con : Set E)
    [Fintype (Quotient (joinsSetoid ends E_con))]
    [DecidableEq (Quotient (joinsSetoid ends E_con))] :
    totalDoubledWeight (contractedWeight ends E_all E_con) =
      2 * (preservedEdges ends E_all E_con).card := by
  classical
  have h := totalDoubledWeight_multigraphWeight
    (Sym2.map (contractMap ends E_con) ∘ ends) E_all
  change totalDoubledWeight (multigraphWeight (Sym2.map (contractMap ends E_con) ∘ ends) E_all) = _
  rw [h]
  congr 1
  congr 1
  ext e
  simp only [mem_filter, mem_preservedEdges_iff, Function.comp_apply]
  refine and_congr_right fun _ => ?_
  rcases exists_sym2_eq (ends e) with ⟨u, v, huv⟩
  rw [isPreservedEdge_iff ends E_con huv, huv, Sym2.map_mk, Sym2.mk_isDiag_iff]

end Contraction

/-! ### Trivial vs. non-trivial minimum cuts and NMC sparsifiers -/

section NMCSparsifier

variable {V U : Type*} [Fintype V] [DecidableEq V]

/-- A cut `(S, V \ S)` is **non-trivial** (Section 2) when both sides contain at least `2`
vertices. (Note: `Cslib.WeightedCut.IsNonTrivialCut S` denotes any proper cut `S ≠ ∅ ∧ S ≠ univ`,
which includes trivial singleton cuts.) -/
def IsNonTrivialVertexCut (S : Finset V) : Prop :=
  2 ≤ S.card ∧ 2 ≤ (Finset.univ \ S).card

/-- Characterization of `IsNonTrivialVertexCut`. -/
theorem isNonTrivialVertexCut_iff {S : Finset V} :
    IsNonTrivialVertexCut S ↔ 2 ≤ S.card ∧ 2 ≤ (Finset.univ \ S).card :=
  Iff.rfl

/-- Every non-trivial vertex cut is a proper cut (`Cslib.WeightedCut.IsNonTrivialCut`). -/
theorem IsNonTrivialVertexCut.isProper {S : Finset V} (h : IsNonTrivialVertexCut S) :
    IsNonTrivialCut S := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨Finset.card_pos.mp (by omega), ?_⟩
  intro huniv
  have h0 : (Finset.univ \ S).card = 0 := by simp [huniv]
  omega

/-- The complement of a non-trivial vertex cut is non-trivial. -/
theorem IsNonTrivialVertexCut.compl {S : Finset V} (h : IsNonTrivialVertexCut S) :
    IsNonTrivialVertexCut (Finset.univ \ S) := by
  refine ⟨h.2, ?_⟩
  have hcc : Finset.univ \ (Finset.univ \ S) = S := by ext x; simp
  rw [hcc]
  exact h.1

/-- A proper cut `S` is a **minimum cut** of `W` if its cut weight achieves `minCut W`. -/
def IsMinCut (W : V → V → ℕ) (S : Finset V) : Prop :=
  IsNonTrivialCut S ∧ cutWeight W S = minCut W

/-- Characterization of `IsMinCut`. -/
theorem isMinCut_iff {W : V → V → ℕ} {S : Finset V} :
    IsMinCut W S ↔ IsNonTrivialCut S ∧ cutWeight W S = minCut W :=
  Iff.rfl

/-- A **non-trivial minimum cut** of `W` is a non-trivial vertex cut achieving `minCut W`. -/
def IsNonTrivialMinCut (W : V → V → ℕ) (S : Finset V) : Prop :=
  IsNonTrivialVertexCut S ∧ cutWeight W S = minCut W

/-- Characterization of `IsNonTrivialMinCut`. -/
theorem isNonTrivialMinCut_iff {W : V → V → ℕ} {S : Finset V} :
    IsNonTrivialMinCut W S ↔ IsNonTrivialVertexCut S ∧ cutWeight W S = minCut W :=
  Iff.rfl

/-- Every non-trivial minimum cut is a minimum cut. -/
theorem IsNonTrivialMinCut.isMinCut {W : V → V → ℕ} {S : Finset V}
    (h : IsNonTrivialMinCut W S) : IsMinCut W S :=
  ⟨h.1.isProper, h.2⟩

/-- A **trivial minimum cut** has one side of cardinality `1`. -/
def IsTrivialMinCut (W : V → V → ℕ) (S : Finset V) : Prop :=
  IsMinCut W S ∧ (S.card = 1 ∨ (Finset.univ \ S).card = 1)

/-- Characterization of `IsTrivialMinCut`. -/
theorem isTrivialMinCut_iff {W : V → V → ℕ} {S : Finset V} :
    IsTrivialMinCut W S ↔ IsMinCut W S ∧ (S.card = 1 ∨ (Finset.univ \ S).card = 1) :=
  Iff.rfl

/-- Every minimum cut is either trivial or non-trivial. -/
theorem isMinCut_iff_trivial_or_nonTrivial {W : V → V → ℕ} {S : Finset V} :
    IsMinCut W S ↔ IsTrivialMinCut W S ∨ IsNonTrivialMinCut W S := by
  constructor
  · intro h
    have hpos1 : 1 ≤ S.card := Finset.card_pos.mpr h.1.1
    have hpos2 : 1 ≤ (Finset.univ \ S).card := by
      have hne : (Finset.univ \ S).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        exact h.1.2 (Finset.eq_univ_of_forall fun x => hsub (Finset.mem_univ x))
      exact Finset.card_pos.mpr hne
    by_cases h1 : S.card = 1
    · exact Or.inl ⟨h, Or.inl h1⟩
    · by_cases h2 : (Finset.univ \ S).card = 1
      · exact Or.inl ⟨h, Or.inr h2⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, h.2⟩
  · rintro (⟨h, _⟩ | h)
    · exact h
    · exact h.isMinCut

/-- A contraction `(π, W')` of `W` is a **non-trivial minimum cut (NMC) sparsifier** of `W`
(Sections 1–3) if `(π, W')` is a contraction of `W` (`IsContractionOf W π W'`, so every cut of
`W'` pulls back to a cut of `W` with the exact same cut weight) and every non-trivial minimum cut
of `W` is the pullback of a cut in `W'`. -/
structure IsNMCSparsifier [DecidableEq U] (W : V → V → ℕ) (π : V → U) (W' : U → U → ℕ) : Prop where
  /-- `W'` is obtained from `W` by contracting fibers of the surjection `π`. -/
  isContraction : IsContractionOf W π W'
  /-- Every non-trivial minimum cut of `W` is preserved as the pullback of a cut of `W'`. -/
  preserves_nonTrivialMinCut :
    ∀ S : Finset V, IsNonTrivialMinCut W S → ∃ B : Finset U, pullbackCut π B = S

/-- An NMC sparsifier preserves the exact cut weight of every non-trivial minimum cut of `W`. -/
theorem IsNMCSparsifier.exists_cutWeight_eq [Fintype U] [DecidableEq U] {W : V → V → ℕ}
    {π : V → U} {W' : U → U → ℕ} (h : IsNMCSparsifier W π W') {S : Finset V}
    (hS : IsNonTrivialMinCut W S) :
    ∃ B : Finset U, IsNonTrivialCut B ∧ pullbackCut π B = S ∧ cutWeight W' B = cutWeight W S := by
  obtain ⟨B, hB⟩ := h.preserves_nonTrivialMinCut S hS
  refine ⟨B, isNonTrivialCut_of_pullbackCut π (hB ▸ hS.1.isProper), hB, ?_⟩
  rw [← cutWeight_pullbackCut h.isContraction B, hB]

/-- Contracting an edge set `E_con` that crosses no non-trivial minimum cut of `(V, E_all)` yields
an NMC sparsifier. -/
theorem isNMCSparsifier_of_disjoint_nonTrivialMinCuts {E : Type*} (ends : E → Sym2 V)
    (E_all : Finset E) (E_con : Set E)
    [DecidableEq (Quotient (joinsSetoid ends E_con))]
    (hdisj : ∀ S : Finset V, IsNonTrivialMinCut (multigraphWeight ends E_all) S →
      ∀ e ∈ E_con, ∀ u v, ends e = s(u, v) → (u ∈ S ↔ v ∈ S)) :
    IsNMCSparsifier (multigraphWeight ends E_all) (contractMap ends E_con)
      (contractedWeight ends E_all E_con) := by
  refine ⟨isContractionOf_contractedWeight ends E_all E_con, fun S hS => ?_⟩
  refine ⟨S.image (contractMap ends E_con), ?_⟩
  ext x
  simp only [mem_pullbackCut, mem_image]
  constructor
  · rintro ⟨y, hyS, hyx⟩
    have hj : Joins ends E_con y x := (contractMap_eq_iff ends E_con).mp hyx
    clear hyx
    induction hj with
    | refl => exact hyS
    | @tail a b _ hstep ih =>
      obtain ⟨e, he, hab⟩ := hstep
      exact (hdisj S hS e he a b hab).mp ih
  · intro hxS
    exact ⟨x, hxS, rfl⟩

end NMCSparsifier

/-! ### `k`-forest decompositions and maximal `k`-edge-connected subgraphs -/

section ForestAndKEdge

variable {V E : Type*}

/-- Union of the `k` edge sets in a `k`-forest decomposition. -/
def forestUnion [DecidableEq E] {k : ℕ} (F : Fin k → Finset E) : Finset E :=
  Finset.univ.biUnion F

/-- Membership characterization for `forestUnion`. -/
theorem mem_forestUnion_iff [DecidableEq E] {k : ℕ} {F : Fin k → Finset E} {e : E} :
    e ∈ forestUnion F ↔ ∃ i : Fin k, e ∈ F i := by
  simp [forestUnion]

/-- `forestUnion` equals the indexed `Finset.biUnion`. -/
theorem forestUnion_eq_biUnion [DecidableEq E] {k : ℕ} (F : Fin k → Finset E) :
    forestUnion F = Finset.univ.biUnion F := by
  unfold forestUnion
  rfl

/-- A **`k`-forest decomposition** (Nagamochi–Ibaraki, Section 2) of a multigraph `(V, E_all)` is
a family of `k` edge sets `F₀, ..., F_{k-1}` such that each `F_i` is a spanning forest of
`E_all \ (F₀ ∪ ... ∪ F_{i-1})`. -/
def IsKForestDecomposition [DecidableEq E] (ends : E → Sym2 V) (E_all : Finset E) (k : ℕ)
    (F : Fin k → Finset E) : Prop :=
  ∀ i : Fin k,
    IsSpanningForest ends (E_all \ (Finset.univ.filter (· < i)).biUnion F) (F i)

/-- Characterization of `IsKForestDecomposition`. -/
theorem isKForestDecomposition_iff [DecidableEq E] {ends : E → Sym2 V} {E_all : Finset E}
    {k : ℕ} {F : Fin k → Finset E} :
    IsKForestDecomposition ends E_all k F ↔
      ∀ i : Fin k, IsSpanningForest ends (E_all \ (Finset.univ.filter (· < i)).biUnion F) (F i) :=
  Iff.rfl

/-- Each forest `F i` in a `k`-forest decomposition spans the remaining edges. -/
theorem IsKForestDecomposition.spanning [DecidableEq E] {ends : E → Sym2 V} {E_all : Finset E}
    {k : ℕ} {F : Fin k → Finset E} (hF : IsKForestDecomposition ends E_all k F) (i : Fin k) :
    IsSpanningForest ends (E_all \ (Finset.univ.filter (· < i)).biUnion F) (F i) :=
  hF i

/-- The induced multigraph weight matrix on a vertex subset `S : Finset V`. -/
def inducedWeight (W : V → V → ℕ) (S : Finset V) (u v : S) : ℕ :=
  W u.1 v.1

/-- Evaluation of `inducedWeight`. -/
theorem inducedWeight_eq (W : V → V → ℕ) (S : Finset V) (u v : S) :
    inducedWeight W S u v = W u.1 v.1 := by
  unfold inducedWeight
  rfl

/-- `inducedWeight` preserves `IsMultigraph`. -/
theorem isMultigraph_inducedWeight {W : V → V → ℕ} (hW : IsMultigraph W) (S : Finset V) :
    IsMultigraph (inducedWeight W S) :=
  ⟨fun u v => hW.1 u.1 v.1, fun u => hW.2 u.1⟩

/-- The induced subgraph `G[S]` is **`k`-edge-connected** (Section 2) when `S` is nonempty and
every proper bipartition of `S` has cut weight at least `k`. -/
def IsKEdgeConnectedOn [DecidableEq V] (W : V → V → ℕ) (k : ℕ) (S : Finset V) : Prop :=
  S.Nonempty ∧
    ∀ A : Finset S, IsNonTrivialCut A → k ≤ cutWeight (inducedWeight W S) A

/-- Characterization of `IsKEdgeConnectedOn`. -/
theorem isKEdgeConnectedOn_iff [DecidableEq V] {W : V → V → ℕ} {k : ℕ} {S : Finset V} :
    IsKEdgeConnectedOn W k S ↔
      S.Nonempty ∧ ∀ A : Finset S, IsNonTrivialCut A → k ≤ cutWeight (inducedWeight W S) A :=
  Iff.rfl

/-- A vertex set `S` induces a **maximal `k`-edge-connected subgraph** of `W` (Section 2) iff `S` is
inclusion-maximal among `k`-edge-connected vertex subsets of `W`. -/
def IsMaximalKEdgeConnected [DecidableEq V] (W : V → V → ℕ) (k : ℕ) (S : Finset V) : Prop :=
  Maximal (IsKEdgeConnectedOn W k) S

/-- Characterization of `IsMaximalKEdgeConnected`. -/
theorem isMaximalKEdgeConnected_iff [DecidableEq V] {W : V → V → ℕ} {k : ℕ} {S : Finset V} :
    IsMaximalKEdgeConnected W k S ↔ Maximal (IsKEdgeConnectedOn W k) S :=
  Iff.rfl

/-- Every singleton `{v}` is trivially `k`-edge-connected for all `k`. -/
theorem isKEdgeConnectedOn_singleton [DecidableEq V] (W : V → V → ℕ) (k : ℕ) (v : V) :
    IsKEdgeConnectedOn W k {v} := by
  refine ⟨Finset.singleton_nonempty v, fun A hA => ?_⟩
  exfalso
  obtain ⟨⟨a, ha⟩, hmem⟩ := hA.1
  have hAuniv : A = Finset.univ := by
    ext ⟨x, hx⟩
    simp only [mem_univ, iff_true]
    have hxv : x = v := Finset.mem_singleton.mp hx
    have hav : a = v := Finset.mem_singleton.mp ha
    have heq : (⟨x, hx⟩ : ({v} : Finset V)) = ⟨a, ha⟩ := Subtype.ext (hxv.trans hav.symm)
    rwa [heq]
  exact hA.2 hAuniv

end ForestAndKEdge

/-! ### Asymptotic notation (`Õ(1)` and `n^{o(1)}`) -/

section Asymptotics

/-- A function `f : ℕ → ℕ` is polylogarithmic (`Õ(1)`): `f n ≤ C * (log₂ n + 1)^d`. -/
def IsPolyLog (f : ℕ → ℕ) : Prop :=
  ∃ C d : ℕ, ∀ n : ℕ, f n ≤ C * (Nat.log 2 n + 1) ^ d

/-- Characterization of `IsPolyLog`. -/
theorem isPolyLog_iff {f : ℕ → ℕ} :
    IsPolyLog f ↔ ∃ C d : ℕ, ∀ n : ℕ, f n ≤ C * (Nat.log 2 n + 1) ^ d :=
  Iff.rfl

/-- A function `f : ℕ → ℕ` is subpolynomial (`n^{o(1)}`): for every `ε > 0`, there is `C ≥ 0`
such that `f n ≤ C * n ^ ε` for all `n ≥ 1`. -/
def IsSubPoly (f : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (f n : ℝ) ≤ C * (n : ℝ) ^ ε

/-- Characterization of `IsSubPoly`. -/
theorem isSubPoly_iff {f : ℕ → ℕ} :
    IsSubPoly f ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (f n : ℝ) ≤ C * (n : ℝ) ^ ε :=
  Iff.rfl

/-- Any constant function is polylogarithmic. -/
theorem isPolyLog_const (c : ℕ) : IsPolyLog (fun _ => c) :=
  ⟨c, 0, fun _ => by simp⟩

/-- `n ↦ Nat.log 2 n + 1` is polylogarithmic. -/
theorem isPolyLog_log : IsPolyLog (fun n => Nat.log 2 n + 1) :=
  ⟨1, 1, fun _ => by simp⟩

/-- Sum of two polylogarithmic functions is polylogarithmic. -/
theorem IsPolyLog.add {f g : ℕ → ℕ} (hf : IsPolyLog f) (hg : IsPolyLog g) :
    IsPolyLog (fun n => f n + g n) := by
  obtain ⟨C₁, d₁, hf⟩ := hf
  obtain ⟨C₂, d₂, hg⟩ := hg
  refine ⟨C₁ + C₂, max d₁ d₂, fun n => ?_⟩
  have hb : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
  have h1 : (Nat.log 2 n + 1) ^ d₁ ≤ (Nat.log 2 n + 1) ^ max d₁ d₂ :=
    Nat.pow_le_pow_right hb (le_max_left d₁ d₂)
  have h2 : (Nat.log 2 n + 1) ^ d₂ ≤ (Nat.log 2 n + 1) ^ max d₁ d₂ :=
    Nat.pow_le_pow_right hb (le_max_right d₁ d₂)
  calc f n + g n ≤ C₁ * (Nat.log 2 n + 1) ^ d₁ + C₂ * (Nat.log 2 n + 1) ^ d₂ :=
        Nat.add_le_add (hf n) (hg n)
    _ ≤ C₁ * (Nat.log 2 n + 1) ^ max d₁ d₂ + C₂ * (Nat.log 2 n + 1) ^ max d₁ d₂ :=
        Nat.add_le_add (Nat.mul_le_mul_left C₁ h1) (Nat.mul_le_mul_left C₂ h2)
    _ = (C₁ + C₂) * (Nat.log 2 n + 1) ^ max d₁ d₂ := by ring

/-- Product of two polylogarithmic functions is polylogarithmic. -/
theorem IsPolyLog.mul {f g : ℕ → ℕ} (hf : IsPolyLog f) (hg : IsPolyLog g) :
    IsPolyLog (fun n => f n * g n) := by
  obtain ⟨C₁, d₁, hf⟩ := hf
  obtain ⟨C₂, d₂, hg⟩ := hg
  refine ⟨C₁ * C₂, d₁ + d₂, fun n => ?_⟩
  calc f n * g n ≤ (C₁ * (Nat.log 2 n + 1) ^ d₁) * (C₂ * (Nat.log 2 n + 1) ^ d₂) :=
        Nat.mul_le_mul (hf n) (hg n)
    _ = C₁ * C₂ * (Nat.log 2 n + 1) ^ (d₁ + d₂) := by rw [pow_add]; ring

/-- Sum of two subpolynomial functions is subpolynomial. -/
theorem IsSubPoly.add {f g : ℕ → ℕ} (hf : IsSubPoly f) (hg : IsSubPoly g) :
    IsSubPoly (fun n => f n + g n) := by
  intro ε hε
  obtain ⟨C₁, hC₁, hf⟩ := hf ε hε
  obtain ⟨C₂, hC₂, hg⟩ := hg ε hε
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun n hn => ?_⟩
  push_cast
  linarith [hf n hn, hg n hn]

/-- Product of two subpolynomial functions is subpolynomial. -/
theorem IsSubPoly.mul {f g : ℕ → ℕ} (hf : IsSubPoly f) (hg : IsSubPoly g) :
    IsSubPoly (fun n => f n * g n) := by
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨C₁, hC₁, hf⟩ := hf (ε / 2) hε2
  obtain ⟨C₂, hC₂, hg⟩ := hg (ε / 2) hε2
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  have h1 := hf n hn
  have h2 := hg n hn
  calc ((f n * g n : ℕ) : ℝ) = (f n : ℝ) * (g n : ℝ) := by push_cast; rfl
    _ ≤ (C₁ * (n : ℝ) ^ (ε / 2)) * (C₂ * (n : ℝ) ^ (ε / 2)) :=
        mul_le_mul h1 h2 (Nat.cast_nonneg _) (mul_nonneg hC₁ (Real.rpow_nonneg hn0.le _))
    _ = C₁ * C₂ * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) := by ring
    _ = C₁ * C₂ * (n : ℝ) ^ ε := by
        rw [← Real.rpow_add hn0, add_halves]

/-- Every polylogarithmic function is subpolynomial (`Õ(1) ⊆ n^{o(1)}`). -/
theorem IsPolyLog.isSubPoly {f : ℕ → ℕ} (hf : IsPolyLog f) : IsSubPoly f := by
  obtain ⟨C, d, hf⟩ := hf
  intro ε hε
  rcases eq_or_ne d 0 with rfl | hd
  · refine ⟨C, Nat.cast_nonneg C, fun n hn => ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn1 hε.le
    calc (f n : ℝ) ≤ (C : ℝ) := by exact_mod_cast (by simpa using hf n)
      _ = (C : ℝ) * 1 := (mul_one _).symm
      _ ≤ (C : ℝ) * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg C)
  · have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    set δ : ℝ := ε / d
    have hδ : 0 < δ := div_pos hε hdpos
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    set A : ℝ := 1 + 1 / (δ * Real.log 2)
    have hA : 0 ≤ A := by positivity
    refine ⟨(C : ℝ) * A ^ d, mul_nonneg (Nat.cast_nonneg C) (pow_nonneg hA d), fun n hn => ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
    have hlog_le : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ A * (n : ℝ) ^ δ := by
      have h2pow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hnatlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
        have := Real.log_le_log (by positivity) h2pow
        rwa [Real.log_pow] at this
      have hexp : δ * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
        have hlin := Real.add_one_le_exp (δ * Real.log (n : ℝ))
        have hrpow : Real.exp (δ * Real.log (n : ℝ)) = (n : ℝ) ^ δ := by
          rw [Real.rpow_def_of_pos hn0, mul_comm]
        linarith
      have hlogn : (Nat.log 2 n : ℝ) ≤ (1 / (δ * Real.log 2)) * (n : ℝ) ^ δ := by
        have hmul : (Nat.log 2 n : ℝ) * (δ * Real.log 2) ≤ (n : ℝ) ^ δ := by
          calc (Nat.log 2 n : ℝ) * (δ * Real.log 2)
              = δ * ((Nat.log 2 n : ℝ) * Real.log 2) := by ring
            _ ≤ δ * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hnatlog hδ.le
            _ ≤ (n : ℝ) ^ δ := hexp
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (mul_pos hδ hlog2)]
        exact hmul
      have hrpow1 : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn1 hδ.le
      push_cast
      dsimp only [A]
      nlinarith
    have hpow_le : (((Nat.log 2 n + 1) ^ d : ℕ) : ℝ) ≤ A ^ d * (n : ℝ) ^ ε := by
      push_cast
      calc ((Nat.log 2 n : ℝ) + 1) ^ d ≤ (A * (n : ℝ) ^ δ) ^ d := by
            exact pow_le_pow_left₀ (by positivity) (by simpa using hlog_le) d
        _ = A ^ d * ((n : ℝ) ^ δ) ^ d := mul_pow A ((n : ℝ) ^ δ) d
        _ = A ^ d * (n : ℝ) ^ (δ * (d : ℝ)) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ δ) d, ← Real.rpow_mul hn0.le]
        _ = A ^ d * (n : ℝ) ^ ε := by
            congr 2; dsimp only [δ]; field_simp
    calc (f n : ℝ) ≤ (C : ℝ) * (((Nat.log 2 n + 1) ^ d : ℕ) : ℝ) := by
          exact_mod_cast hf n
      _ ≤ (C : ℝ) * (A ^ d * (n : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg C)
      _ = (C : ℝ) * A ^ d * (n : ℝ) ^ ε := by ring

end Asymptotics

end Papers.arxiv_2509_05157
