module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Ronitt Rubinfeld, Mihir
   Singhal, "Locally computing edge orientations", arXiv:2501.02136,
   https://arxiv.org/abs/2501.02136. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Combinatorics.Graph.Orientation.Basic
public import TauCeti.Combinatorics.Graph.Orientation.Indegree

import CslibFrontier.Probability.Minimax
import CslibFrontier.Probability.PMF.Event
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.Graph.Simple
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Core Definitions for Local Computation Algorithms on Graph Orientations

This module defines the graph-theoretic and algorithmic foundations for
*Locally computing edge orientations* (`arXiv:2501.02136`, Section 2):

## Main definitions
* `HasArboricityLe`: bounded arboricity (`G` covered by `α` forests).
* `outDegree`, `IsROrientation`: out-degree and `r`-orientation on `TauCeti`'s canonical
  `Graph.Orientation (Graph.ofSimpleGraph G)`.
* `GraphInput`: an `n`-vertex simple graph together with per-vertex adjacency lists.
* `GraphProbe`, `ProbeAnswer`, `ProbeTree`: interactive adaptive LCA query model supporting
  adjacency-matrix, adjacency-list, and degree probes (`arXiv:2501.02136`, Section 2.1).
* `EdgeQuery`, `EdgeDir`, `DetLCA`, `RandLCA`: deterministic and randomized LCAs, plus
  `DetLCA.toOrientation` and `DetLCA.toColoring`.

## Main results
* `HasArboricityLe.card_edgeFinset_le`, `HasArboricityLe.sum_degree_le`: edge and degree bounds
  for graphs of arboricity at most `α`.
* `yao_minimax`: Yao's minimax principle for randomized LCAs (`arXiv:2501.02136`, Theorem 2.1,
  ), derived directly from `Cslib.Probability.PMF.exists_errorProb_le`.
-/

public section

namespace Papers.arxiv_2501_02136

open SimpleGraph

/-! ### Arboricity and forest edge/degree bounds -/

/-- A simple graph `G` has arboricity at most `α` if its edges can be covered by `α` acyclic
subgraphs (forests). -/
def HasArboricityLe {V : Type*} (G : SimpleGraph V) (α : ℕ) : Prop :=
  ∃ F : Fin α → SimpleGraph V, (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G)

theorem hasArboricityLe_iff {V : Type*} {G : SimpleGraph V} {α : ℕ} :
    HasArboricityLe G α ↔
      ∃ F : Fin α → SimpleGraph V, (∀ i, (F i).IsAcyclic) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) :=
  Iff.rfl

theorem hasArboricityLe_zero_iff {V : Type*} {G : SimpleGraph V} :
    HasArboricityLe G 0 ↔ G = ⊥ := by
  constructor
  · rintro ⟨F, -, -, hsup⟩
    rw [← hsup]
    simp
  · rintro rfl
    refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
    simp

theorem hasArboricityLe_one_iff {V : Type*} {G : SimpleGraph V} :
    HasArboricityLe G 1 ↔ G.IsAcyclic := by
  constructor
  · rintro ⟨F, hacyc, -, hsup⟩
    have hF0 : F 0 = G := by
      rw [← hsup]
      ext u v
      simp
    simpa [hF0] using hacyc 0
  · intro hG
    refine ⟨fun _ ↦ G, fun _ ↦ hG, fun _ ↦ le_rfl, ?_⟩
    ext u v
    simp

theorem HasArboricityLe.mono_graph {V : Type*} {H G : SimpleGraph V} {α : ℕ}
    (hHG : H ≤ G) (hG : HasArboricityLe G α) : HasArboricityLe H α := by
  rcases hG with ⟨F, hacyc, -, hsup⟩
  refine ⟨fun i ↦ F i ⊓ H, fun i ↦ (hacyc i).anti inf_le_left, fun i ↦ inf_le_right, ?_⟩
  ext u v
  simp only [iSup_adj, inf_adj]
  constructor
  · rintro ⟨i, -, huv⟩
    exact huv
  · intro huv
    have hGuv : G.Adj u v := hHG huv
    rw [← hsup, iSup_adj] at hGuv
    rcases hGuv with ⟨i, hi⟩
    exact ⟨i, hi, huv⟩

theorem HasArboricityLe.induce {V : Type*} {G : SimpleGraph V} {α : ℕ}
    (hG : HasArboricityLe G α) (s : Set V) : HasArboricityLe (G.induce s) α := by
  rcases hG with ⟨F, hacyc, hle, hsup⟩
  refine ⟨fun i ↦ (F i).induce s, ?_, ?_, ?_⟩
  · intro i
    have hhom : (F i).induce s ↪g F i := Embedding.induce s
    intro v c hc
    exact hacyc i (c.map hhom.toHom) (hc.map hhom.injective)
  · intro i u v huv
    exact hle i huv
  · ext u v
    simp only [iSup_adj, induce_adj]
    rw [← hsup, iSup_adj]

private theorem isAcyclic_card_edgeFinset_le_aux :
    ∀ k : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = k → G.IsAcyclic → G.edgeFinset.card ≤ k - 1
  | 0, V, _, G, _, hcard, _ => by
      have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
      have hbot : G = ⊥ := Subsingleton.elim _ _
      simp [hbot]
  | k + 1, V, _, G, _, hcard, hG => by
      classical
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v, hv⟩ := hG.exists_degree_le_one
      have hv_lt : G.degree v < k + 1 := hcard ▸ G.degree_lt_card_verts v
      let W := {u : V // u ≠ v}
      let H : SimpleGraph W := G.induce {u : V | u ≠ v}
      have hWcard : Fintype.card W = k := by
        have h1 : Fintype.card W = Fintype.card V - 1 := by
          simp [W]
        omega
      have hHacyc : H.IsAcyclic := by
        have hhom : H ↪g G := Embedding.induce _
        intro u c hc
        exact hG (c.map hhom.toHom) (hc.map hhom.injective)
      have hIH := isAcyclic_card_edgeFinset_le_aux k H hWcard hHacyc
      have hsplit : G.edgeFinset.card ≤ H.edgeFinset.card + G.degree v := by
        have hpart : G.edgeFinset =
            (G.edgeFinset.filter fun e ↦ v ∈ e) ∪ (G.edgeFinset.filter fun e ↦ v ∉ e) := by
          ext e
          simp only [Finset.mem_union, Finset.mem_filter]
          tauto
        rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
        have hinc : (G.edgeFinset.filter fun e ↦ v ∈ e).card = G.degree v := by
          rw [← G.card_incidenceFinset_eq_degree v]
          congr 1
          ext e
          simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet,
            SimpleGraph.mem_edgeFinset]
        have hnoninc : (G.edgeFinset.filter fun e ↦ v ∉ e).card ≤ H.edgeFinset.card := by
          let f : Sym2 W → Sym2 V := Sym2.map Subtype.val
          have hsub : G.edgeFinset.filter (fun e ↦ v ∉ e) ⊆ H.edgeFinset.image f := by
            intro e he
            rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
            rcases he with ⟨heG, hnv⟩
            induction e using Sym2.ind with
            | _ a b =>
              have hav : a ≠ v := fun h ↦ hnv (by simp [h])
              have hbv : b ≠ v := fun h ↦ hnv (by simp [h])
              refine Finset.mem_image.mpr ⟨s(⟨a, hav⟩, ⟨b, hbv⟩), ?_, rfl⟩
              rw [SimpleGraph.mem_edgeFinset]
              exact heG
          exact (Finset.card_le_card hsub).trans Finset.card_image_le
        omega
      omega

/-- Every finite forest on `n` vertices has at most `n - 1` edges. -/
theorem isAcyclic_card_edgeFinset_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    G.edgeFinset.card ≤ Fintype.card V - 1 :=
  isAcyclic_card_edgeFinset_le_aux (Fintype.card V) G rfl hG

/-- Every finite graph of arboricity at most `α` on `n` vertices has at most `α * (n - 1)` edges. -/
theorem HasArboricityLe.card_edgeFinset_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {α : ℕ} (hG : HasArboricityLe G α) :
    G.edgeFinset.card ≤ α * (Fintype.card V - 1) := by
  classical
  rcases hG with ⟨F, hacyc, -, hsup⟩
  have hsub : G.edgeFinset ⊆ Finset.univ.biUnion fun i : Fin α ↦ (F i).edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset, ← hsup] at he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, iSup_adj] at he
      rcases he with ⟨i, hi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, SimpleGraph.mem_edgeFinset.mpr hi⟩
  calc G.edgeFinset.card
      ≤ (Finset.univ.biUnion fun i : Fin α ↦ (F i).edgeFinset).card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin α, (F i).edgeFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin α, (Fintype.card V - 1) :=
        Finset.sum_le_sum fun i _ ↦ isAcyclic_card_edgeFinset_le (hacyc i)
    _ = α * (Fintype.card V - 1) := by simp

/-- Every finite graph of arboricity at most `α` has sum of degrees at most `2 * α * (n - 1)`. -/
theorem HasArboricityLe.sum_degree_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {α : ℕ} (hG : HasArboricityLe G α) :
    ∑ v : V, G.degree v ≤ 2 * α * (Fintype.card V - 1) := by
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
  calc 2 * G.edgeFinset.card
      ≤ 2 * (α * (Fintype.card V - 1)) := Nat.mul_le_mul_left 2 hG.card_edgeFinset_le
    _ = 2 * α * (Fintype.card V - 1) := (Nat.mul_assoc 2 α _).symm

/-- Every finite graph of arboricity at most `α` has sum of degrees at most `2 * α * n`. -/
theorem HasArboricityLe.sum_degree_le_mul {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {α : ℕ} (hG : HasArboricityLe G α) :
    ∑ v : V, G.degree v ≤ 2 * α * Fintype.card V :=
  hG.sum_degree_le.trans (Nat.mul_le_mul_left (2 * α) (Nat.sub_le _ _))

/-- For `α > 0` and nonempty `V`, a graph of arboricity at most `α` has sum of degrees strictly
less than `2 * α * |V|`. -/
theorem HasArboricityLe.sum_degree_lt {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {α : ℕ} (hα : 0 < α)
    (hG : HasArboricityLe G α) :
    ∑ v : V, G.degree v < 2 * α * Fintype.card V := by
  have hlt : Fintype.card V - 1 < Fintype.card V := Nat.sub_lt Fintype.card_pos Nat.one_pos
  exact lt_of_le_of_lt hG.sum_degree_le (Nat.mul_lt_mul_of_pos_left hlt (by omega))

/-! ### Canonical `TauCeti` graph orientations and `r`-orientations -/

/-- The out-degree of a vertex `v` under a `TauCeti` orientation `o` of `Graph.ofSimpleGraph G`. -/
noncomputable def outDegree {V : Type*} [Finite V] {G : SimpleGraph V}
    (o : (Graph.ofSimpleGraph G).Orientation) (v : V) : ℕ := by
  classical
  let _ : Fintype (Graph.ofSimpleGraph G).edgeSet := Fintype.ofFinite _
  exact o.outdegree ⟨v, trivial⟩

theorem outDegree_eq_outdegree {V : Type*} [Finite V] {G : SimpleGraph V}
    (o : (Graph.ofSimpleGraph G).Orientation) (v : V)
    [Fintype (Graph.ofSimpleGraph G).edgeSet] :
    outDegree o v = o.outdegree ⟨v, trivial⟩ := by
  unfold outDegree
  congr!

/-- An orientation `o` of `G` is an `r`-orientation if every vertex has out-degree at most `r`
(`arXiv:2501.02136`, Section 1.1). -/
def IsROrientation {V : Type*} [Finite V] (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (r : ℝ) : Prop :=
  ∀ v : V, (outDegree o v : ℝ) ≤ r

theorem isROrientation_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    {o : (Graph.ofSimpleGraph G).Orientation} {r : ℝ} :
    IsROrientation G o r ↔ ∀ v : V, (outDegree o v : ℝ) ≤ r :=
  Iff.rfl

theorem IsROrientation.mono {V : Type*} [Finite V] {G : SimpleGraph V}
    {o : (Graph.ofSimpleGraph G).Orientation} {r r' : ℝ}
    (h : IsROrientation G o r) (hrr' : r ≤ r') : IsROrientation G o r' :=
  fun v ↦ (h v).trans hrr'

/-! ### Graph oracle input and interactive LCA probe model -/

/-- A graph input to an LCA on vertex set `Fin n`: a simple graph together with a bijection
(stored as an adjacency list) enumerating the neighbors of each vertex. -/
@[ext]
structure GraphInput (n : ℕ) where
  /-- The underlying undirected simple graph on `Fin n`. -/
  graph : SimpleGraph (Fin n)
  /-- Adjacency list oracle: `adjList v i` is `some w` for the `i`-th neighbor of `v`, and `none`
  for `i ≥ deg v`. -/
  adjList : Fin n → ℕ → Option (Fin n)
  /-- `adjList v i` is `some` if and only if `i` is strictly less than the degree of `v`. -/
  adjList_isSome_iff : ∀ v i, (adjList v i).isSome ↔ i < (graph.neighborSet v).ncard
  /-- Every entry in `adjList v` is an actual neighbor of `v` in `graph`. -/
  adjList_mem : ∀ v i w, adjList v i = some w → graph.Adj v w
  /-- No neighbor appears twice in `adjList v`. -/
  adjList_inj : ∀ v i j w, adjList v i = some w → adjList v j = some w → i = j

/-- The degree of vertex `v` in a `GraphInput`. -/
noncomputable def GraphInput.deg {n : ℕ} (G : GraphInput n) (v : Fin n) : ℕ :=
  (G.graph.neighborSet v).ncard

theorem GraphInput.deg_eq_degree {n : ℕ} (G : GraphInput n) [DecidableRel G.graph.Adj]
    (v : Fin n) : G.deg v = G.graph.degree v := by
  rw [GraphInput.deg, SimpleGraph.degree, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborSet]

theorem GraphInput.deg_le {n : ℕ} (G : GraphInput n) (v : Fin n) : G.deg v ≤ n := by
  classical
  rw [G.deg_eq_degree]
  exact (G.graph.degree_lt_card_verts v).le.trans (by simp)

theorem GraphInput.adjList_none_of_ge {n : ℕ} (G : GraphInput n) {v : Fin n} {i : ℕ}
    (hi : G.deg v ≤ i) : G.adjList v i = none := by
  rw [← Option.not_isSome_iff_eq_none, G.adjList_isSome_iff]
  exact Nat.not_lt.mpr hi

theorem GraphInput.adjList_isSome_of_lt {n : ℕ} (G : GraphInput n) {v : Fin n} {i : ℕ}
    (hi : i < G.deg v) : (G.adjList v i).isSome :=
  (G.adjList_isSome_iff v i).mpr hi

theorem GraphInput.exists_adjList_eq_some {n : ℕ} (G : GraphInput n) {v w : Fin n}
    (hvw : G.graph.Adj v w) : ∃ i < G.deg v, G.adjList v i = some w := by
  classical
  let f : Fin (G.deg v) → G.graph.neighborFinset v := fun i ↦
    let hw := Option.get _ (G.adjList_isSome_of_lt i.2)
    ⟨hw, (SimpleGraph.mem_neighborFinset G.graph v hw).mpr
      (G.adjList_mem v i.1 hw (Option.some_get _).symm)⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    have hval : Option.get _ (G.adjList_isSome_of_lt i.2) =
        Option.get _ (G.adjList_isSome_of_lt j.2) := congrArg Subtype.val hij
    have heq := G.adjList_inj v i.1 j.1 (Option.get _ (G.adjList_isSome_of_lt i.2))
      (Option.some_get _).symm (hval ▸ (Option.some_get _).symm)
    exact Fin.ext heq
  have hcard : Fintype.card (Fin (G.deg v)) = Fintype.card (G.graph.neighborFinset v) := by
    rw [Fintype.card_fin, Fintype.card_coe, ← SimpleGraph.degree, G.deg_eq_degree]
  have hsurj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩ |>.2
  obtain ⟨i, hi⟩ := hsurj ⟨w, (SimpleGraph.mem_neighborFinset G.graph v w).mpr hvw⟩
  refine ⟨i.1, i.2, ?_⟩
  have hval : Option.get _ (G.adjList_isSome_of_lt i.2) = w := congrArg Subtype.val hi
  simpa [hval] using (Option.some_get (G.adjList_isSome_of_lt i.2)).symm

/-- Construct a canonical `GraphInput n` from any `SimpleGraph (Fin n)` by sorting neighbors in
increasing vertex-ID order. -/
noncomputable def GraphInput.ofSimpleGraph {n : ℕ} (H : SimpleGraph (Fin n)) : GraphInput n := by
  classical
  let L : Fin n → List (Fin n) := fun v ↦ (H.neighborFinset v).sort (· ≤ ·)
  have hlen : ∀ v, (L v).length = (H.neighborSet v).ncard := by
    intro v
    rw [Finset.length_sort, ← SimpleGraph.degree]
    have : (H.neighborSet v).ncard = H.degree v := by
      rw [SimpleGraph.degree, ← Set.ncard_coe_finset]
      congr 1; ext w; simp [SimpleGraph.mem_neighborSet]
    exact this.symm
  refine
    { graph := H
      adjList := fun v i ↦ (L v)[i]?
      adjList_isSome_iff := fun v i ↦ by
        rw [← hlen v]
        simp
      adjList_mem := fun v i w hw ↦ by
        have hmem : w ∈ L v := List.mem_of_getElem? hw
        exact (SimpleGraph.mem_neighborFinset H v w).mp ((Finset.mem_sort (· ≤ ·)).mp hmem)
      adjList_inj := fun v i j w hi hj ↦ by
        have hnd : (L v).Nodup := Finset.sort_nodup (H.neighborFinset v) (· ≤ ·)
        rw [List.getElem?_eq_some_iff] at hi hj
        rcases hi with ⟨hi', rfl⟩
        rcases hj with ⟨hj', hval⟩
        exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) hval.symm) }

@[simp]
theorem GraphInput.ofSimpleGraph_graph {n : ℕ} (H : SimpleGraph (Fin n)) :
    (GraphInput.ofSimpleGraph H).graph = H := by
  simp [GraphInput.ofSimpleGraph]

instance GraphInput.instFinite (n : ℕ) : Finite (GraphInput n) := by
  let f : GraphInput n → SimpleGraph (Fin n) × (Fin n → Fin n → Option (Fin n)) :=
    fun G ↦ (G.graph, fun v i ↦ G.adjList v i.1)
  have hf : Function.Injective f := by
    intro G₁ G₂ h
    rcases Prod.ext_iff.mp h with ⟨hg, ha⟩
    apply GraphInput.ext
    · exact hg
    · funext v i
      by_cases hi : i < n
      · exact congrFun (congrFun ha v) ⟨i, hi⟩
      · have h1 : G₁.deg v ≤ i := (G₁.deg_le v).trans (Nat.not_lt.mp hi)
        have h2 : G₂.deg v ≤ i := (G₂.deg_le v).trans (Nat.not_lt.mp hi)
        rw [G₁.adjList_none_of_ge h1, G₂.adjList_none_of_ge h2]
  exact Finite.of_injective f hf

/-- A single oracle probe in the LCA model (`arXiv:2501.02136`, Section 2.1):
adjacency-matrix probe, adjacency-list probe, or degree probe. -/
inductive GraphProbe (n : ℕ) : Type
  | adjMatrix (u v : Fin n)
  | adjList (v : Fin n) (i : ℕ)
  | degree (v : Fin n)
  deriving DecidableEq

/-- The answer type returned by the graph oracle for a `GraphProbe`. -/
abbrev ProbeAnswer {n : ℕ} : GraphProbe n → Type
  | .adjMatrix _ _ => Bool
  | .adjList _ _ => Option (Fin n)
  | .degree _ => ℕ

/-- Evaluate a single `GraphProbe` against a `GraphInput`. -/
noncomputable def GraphInput.answer {n : ℕ} (G : GraphInput n) :
    (q : GraphProbe n) → ProbeAnswer q
  | .adjMatrix u v => by classical exact decide (G.graph.Adj u v)
  | .adjList v i => G.adjList v i
  | .degree v => G.deg v

@[simp]
theorem GraphInput.answer_adjMatrix {n : ℕ} (G : GraphInput n) (u v : Fin n)
    [Decidable (G.graph.Adj u v)] :
    G.answer (.adjMatrix u v) = decide (G.graph.Adj u v) := by
  classical
  simp only [GraphInput.answer]
  exact decide_eq_decide.mpr Iff.rfl

@[simp]
theorem GraphInput.answer_adjList {n : ℕ} (G : GraphInput n) (v : Fin n) (i : ℕ) :
    G.answer (.adjList v i) = G.adjList v i := by rfl

@[simp]
theorem GraphInput.answer_degree {n : ℕ} (G : GraphInput n) (v : Fin n) :
    G.answer (.degree v) = G.deg v := by rfl

/-- An adaptive deterministic probe tree making `GraphProbe` queries and returning an output in
`β`. -/
inductive ProbeTree (n : ℕ) (β : Type*) : Type _
  | ret (ans : β)
  | probe (q : GraphProbe n) (next : ProbeAnswer q → ProbeTree n β)

/-- Evaluate an adaptive `ProbeTree` on a `GraphInput`. -/
noncomputable def ProbeTree.eval {n : ℕ} {β : Type*} (G : GraphInput n) : ProbeTree n β → β
  | .ret ans => ans
  | .probe q next => (next (G.answer q)).eval G

@[simp]
theorem ProbeTree.eval_ret {n : ℕ} {β : Type*} (G : GraphInput n) (ans : β) :
    (ProbeTree.ret ans).eval G = ans := by rfl

@[simp]
theorem ProbeTree.eval_probe {n : ℕ} {β : Type*} (G : GraphInput n) (q : GraphProbe n)
    (next : ProbeAnswer q → ProbeTree n β) :
    (ProbeTree.probe q next).eval G = (next (G.answer q)).eval G := by rfl

/-- Count the exact number of oracle probes made by a `ProbeTree` on `G`. -/
noncomputable def ProbeTree.probeCount {n : ℕ} {β : Type*} (G : GraphInput n) : ProbeTree n β → ℕ
  | .ret _ => 0
  | .probe q next => 1 + (next (G.answer q)).probeCount G

@[simp]
theorem ProbeTree.probeCount_ret {n : ℕ} {β : Type*} (G : GraphInput n) (ans : β) :
    (ProbeTree.ret ans).probeCount G = 0 := by rfl

@[simp]
theorem ProbeTree.probeCount_probe {n : ℕ} {β : Type*} (G : GraphInput n) (q : GraphProbe n)
    (next : ProbeAnswer q → ProbeTree n β) :
    (ProbeTree.probe q next).probeCount G = 1 + (next (G.answer q)).probeCount G := by rfl

/-- Predicate asserting that a `ProbeTree` never makes adjacency-matrix probes (only adjacency-list
and degree probes, as in all upper-bound algorithms of `arXiv:2501.02136`, Section 2.1). -/
def ProbeTree.UsesOnlyListAndDegree {n : ℕ} {β : Type*} : ProbeTree n β → Prop
  | .ret _ => True
  | .probe (.adjMatrix _ _) _ => False
  | .probe (.adjList _ _) next => ∀ a, (next a).UsesOnlyListAndDegree
  | .probe (.degree _) next => ∀ a, (next a).UsesOnlyListAndDegree

@[simp]
theorem ProbeTree.usesOnlyListAndDegree_ret {n : ℕ} {β : Type*} (ans : β) :
    (ProbeTree.ret ans : ProbeTree n β).UsesOnlyListAndDegree := by trivial

theorem ProbeTree.usesOnlyListAndDegree_probe_adjList {n : ℕ} {β : Type*} (v : Fin n) (i : ℕ)
    (next : Option (Fin n) → ProbeTree n β) :
    (ProbeTree.probe (.adjList v i) next).UsesOnlyListAndDegree ↔
      ∀ a, (next a).UsesOnlyListAndDegree := by rfl

theorem ProbeTree.usesOnlyListAndDegree_probe_degree {n : ℕ} {β : Type*} (v : Fin n)
    (next : ℕ → ProbeTree n β) :
    (ProbeTree.probe (.degree v) next).UsesOnlyListAndDegree ↔
      ∀ a, (next a).UsesOnlyListAndDegree := by rfl

/-- Truncate a `ProbeTree` to at most `B` probes, returning `default` if the budget is exhausted. -/
def ProbeTree.truncate {n : ℕ} {β : Type*} : ℕ → β → ProbeTree n β → ProbeTree n β
  | _, _, .ret ans => .ret ans
  | 0, default, .probe _ _ => .ret default
  | B + 1, default, .probe q next => .probe q fun a ↦ (next a).truncate B default

@[simp]
theorem ProbeTree.truncate_ret {n : ℕ} {β : Type*} (B : ℕ) (default ans : β) :
    (ProbeTree.ret (n := n) ans).truncate B default = .ret ans := by
  cases B <;> rfl

@[simp]
theorem ProbeTree.truncate_zero_probe {n : ℕ} {β : Type*} (default : β) (q : GraphProbe n)
    (next : ProbeAnswer q → ProbeTree n β) :
    (ProbeTree.probe q next).truncate 0 default = .ret default := by rfl

@[simp]
theorem ProbeTree.truncate_succ_probe {n : ℕ} {β : Type*} (B : ℕ) (default : β) (q : GraphProbe n)
    (next : ProbeAnswer q → ProbeTree n β) :
    (ProbeTree.probe q next).truncate (B + 1) default =
      .probe q fun a ↦ (next a).truncate B default := by rfl

theorem ProbeTree.probeCount_truncate_le {n : ℕ} {β : Type*} (G : GraphInput n)
    (default : β) : ∀ (B : ℕ) (t : ProbeTree n β), (t.truncate B default).probeCount G ≤ B
  | 0, .ret _ => by simp [ProbeTree.truncate]
  | _ + 1, .ret _ => by simp [ProbeTree.truncate]
  | 0, .probe _ _ => by simp [ProbeTree.truncate]
  | B + 1, .probe q next => by
      simp only [ProbeTree.truncate, ProbeTree.probeCount_probe]
      have h := probeCount_truncate_le G default B (next (G.answer q))
      omega

theorem ProbeTree.eval_truncate_of_le {n : ℕ} {β : Type*} (G : GraphInput n)
    (default : β) : ∀ (B : ℕ) (t : ProbeTree n β),
      t.probeCount G ≤ B → (t.truncate B default).eval G = t.eval G
  | 0, .ret _, _ => by simp [ProbeTree.truncate]
  | _ + 1, .ret _, _ => by simp [ProbeTree.truncate]
  | 0, .probe _ _, h => by simp at h
  | B + 1, .probe q next, h => by
      simp only [ProbeTree.truncate, ProbeTree.eval_probe]
      simp only [ProbeTree.probeCount_probe] at h
      exact eval_truncate_of_le G default B (next (G.answer q)) (by omega)

theorem ProbeTree.usesOnlyListAndDegree_truncate {n : ℕ} {β : Type*} (default : β) :
    ∀ (B : ℕ) (t : ProbeTree n β),
      t.UsesOnlyListAndDegree → (t.truncate B default).UsesOnlyListAndDegree
  | 0, .ret _, _ => trivial
  | _ + 1, .ret _, _ => trivial
  | 0, .probe _ _, _ => trivial
  | _ + 1, .probe (.adjMatrix _ _) _, h => False.elim h
  | B + 1, .probe (.adjList _ _) next, h =>
      fun a ↦ usesOnlyListAndDegree_truncate default B (next a) (h a)
  | B + 1, .probe (.degree _) next, h =>
      fun a ↦ usesOnlyListAndDegree_truncate default B (next a) (h a)

/-- Map the output of a `ProbeTree` without changing its probe behavior. -/
def ProbeTree.map {n : ℕ} {β γ : Type*} (f : β → γ) : ProbeTree n β → ProbeTree n γ
  | .ret ans => .ret (f ans)
  | .probe q next => .probe q fun a ↦ (next a).map f

@[simp]
theorem ProbeTree.eval_map {n : ℕ} {β γ : Type*} (G : GraphInput n) (f : β → γ) :
    ∀ t : ProbeTree n β, (t.map f).eval G = f (t.eval G)
  | .ret _ => rfl
  | .probe q next => eval_map G f (next (G.answer q))

@[simp]
theorem ProbeTree.probeCount_map {n : ℕ} {β γ : Type*} (G : GraphInput n) (f : β → γ) :
    ∀ t : ProbeTree n β, (t.map f).probeCount G = t.probeCount G
  | .ret _ => rfl
  | .probe q next => congrArg (1 + ·) (probeCount_map G f (next (G.answer q)))

theorem ProbeTree.usesOnlyListAndDegree_map {n : ℕ} {β γ : Type*} (f : β → γ) :
    ∀ {t : ProbeTree n β}, t.UsesOnlyListAndDegree → (t.map f).UsesOnlyListAndDegree
  | .ret _, _ => trivial
  | .probe (.adjMatrix _ _) _, h => False.elim h
  | .probe (.adjList _ _) _, h => fun a ↦ usesOnlyListAndDegree_map f (h a)
  | .probe (.degree _) _, h => fun a ↦ usesOnlyListAndDegree_map f (h a)

/-- Sequence two `ProbeTree` computations (monadic bind). -/
def ProbeTree.bind {n : ℕ} {β γ : Type*} :
    ProbeTree n β → (β → ProbeTree n γ) → ProbeTree n γ
  | .ret ans, k => k ans
  | .probe q next, k => .probe q fun a ↦ (next a).bind k

@[simp]
theorem ProbeTree.eval_bind {n : ℕ} {β γ : Type*} (G : GraphInput n) :
    ∀ (t : ProbeTree n β) (k : β → ProbeTree n γ),
      (t.bind k).eval G = (k (t.eval G)).eval G
  | .ret _, _ => rfl
  | .probe q next, k => eval_bind G (next (G.answer q)) k

@[simp]
theorem ProbeTree.probeCount_bind {n : ℕ} {β γ : Type*} (G : GraphInput n) :
    ∀ (t : ProbeTree n β) (k : β → ProbeTree n γ),
      (t.bind k).probeCount G = t.probeCount G + (k (t.eval G)).probeCount G
  | .ret _, _ => by simp [ProbeTree.bind, ProbeTree.probeCount, ProbeTree.eval]
  | .probe q next, k => by
      simp only [ProbeTree.bind, ProbeTree.probeCount, ProbeTree.eval]
      rw [probeCount_bind G (next (G.answer q)) k, Nat.add_assoc]

theorem ProbeTree.usesOnlyListAndDegree_bind {n : ℕ} {β γ : Type*} :
    ∀ {t : ProbeTree n β} {k : β → ProbeTree n γ},
      t.UsesOnlyListAndDegree → (∀ b, (k b).UsesOnlyListAndDegree) →
      (t.bind k).UsesOnlyListAndDegree
  | .ret ans, _, _, hk => hk ans
  | .probe (.adjMatrix _ _) _, _, h, _ => False.elim h
  | .probe (.adjList _ _) _, _, h, hk => fun a ↦ usesOnlyListAndDegree_bind (h a) hk
  | .probe (.degree _) _, _, h, hk => fun a ↦ usesOnlyListAndDegree_bind (h a) hk

/-! ### Edge queries, deterministic LCAs, randomized LCAs, orientations, and colorings -/

/-- A canonical undirected edge query `(u, v)` with `u < v`, matching the convention
"Query edge `e = (u, v)`, where `u` has lower ID than `v`" (`arXiv:2501.02136`, Algorithms 1–3). -/
@[ext]
structure EdgeQuery (n : ℕ) where
  /-- Lower-ID endpoint. -/
  u : Fin n
  /-- Higher-ID endpoint. -/
  v : Fin n
  /-- Strict ID ordering `u < v`. -/
  lt : u < v
  deriving DecidableEq

instance EdgeQuery.instFintype (n : ℕ) : Fintype (EdgeQuery n) :=
  Fintype.ofEquiv {p : Fin n × Fin n // p.1 < p.2}
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun e ↦ ⟨(e.u, e.v), e.lt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Construct an `EdgeQuery n` from any two distinct vertices by sorting them. -/
def EdgeQuery.ofNe {n : ℕ} {a b : Fin n} (hab : a ≠ b) : EdgeQuery n :=
  if h : a < b then ⟨a, b, h⟩ else ⟨b, a, lt_of_le_of_ne (le_of_not_gt h) hab.symm⟩

theorem EdgeQuery.ofNe_of_lt {n : ℕ} {a b : Fin n} (h : a < b) :
    EdgeQuery.ofNe (ne_of_lt h) = ⟨a, b, h⟩ := by
  simp [EdgeQuery.ofNe, h]

theorem EdgeQuery.ofNe_of_gt {n : ℕ} {a b : Fin n} (h : b < a) :
    EdgeQuery.ofNe (ne_of_gt h) = ⟨b, a, h⟩ := by
  have hnot : ¬ a < b := not_lt.mpr (le_of_lt h)
  simp [EdgeQuery.ofNe, hnot]

theorem EdgeQuery.ofNe_symm {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    EdgeQuery.ofNe hab.symm = EdgeQuery.ofNe hab := by
  unfold EdgeQuery.ofNe
  by_cases h : a < b
  · have h' : ¬ b < a := not_lt.mpr (le_of_lt h)
    simp [h, h']
  · have h' : b < a := lt_of_le_of_ne (le_of_not_gt h) hab.symm
    simp [h, h']

/-- The `Sym2 (Fin n)` unordered pair represented by an `EdgeQuery`. -/
def EdgeQuery.toSym2 {n : ℕ} (e : EdgeQuery n) : Sym2 (Fin n) := s(e.u, e.v)

theorem EdgeQuery.toSym2_ofNe {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (EdgeQuery.ofNe hab).toSym2 = s(a, b) := by
  unfold EdgeQuery.ofNe EdgeQuery.toSym2
  split_ifs
  · rfl
  · exact Sym2.eq_swap

private theorem sym2_mk_out {α : Type*} (e : Sym2 α) : s(e.out.1, e.out.2) = e :=
  Quot.out_eq e

/-- Extract the unique `EdgeQuery` corresponding to a non-diagonal `Sym2 (Fin n)`. -/
noncomputable def edgeQueryOfSym2 {n : ℕ} (e : Sym2 (Fin n)) (he : ¬ e.IsDiag) : EdgeQuery n :=
  EdgeQuery.ofNe (show e.out.1 ≠ e.out.2 by
    intro h
    apply he
    rw [← sym2_mk_out e, h]
    exact Sym2.mk_isDiag_iff.mpr rfl)

theorem edgeQueryOfSym2_mk {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    edgeQueryOfSym2 s(a, b) (by simpa [Sym2.mk_isDiag_iff] using hab) = EdgeQuery.ofNe hab := by
  unfold edgeQueryOfSym2
  have hout := sym2_mk_out (s(a, b))
  rw [Sym2.eq_iff] at hout
  rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · ext <;> simp [EdgeQuery.ofNe, h1, h2]
  · rw [← EdgeQuery.ofNe_symm hab]
    ext <;> simp [EdgeQuery.ofNe, h1, h2]

/-- Direction assigned to an `EdgeQuery (u, v)` (`u < v`): `forward` orients `u → v` (tail `u`,
head `v`), and `backward` orients `v → u` (tail `v`, head `u`). -/
inductive EdgeDir : Type
  | forward
  | backward
  deriving DecidableEq

/-- A deterministic local computation algorithm (LCA) answering queries of type `Q` with outputs in
`β` on `n`-vertex graphs (`arXiv:2501.02136`, Section 2.1). -/
@[ext]
structure DetLCA (n : ℕ) (Q β : Type*) where
  /-- The adaptive probe tree run on query `q`. -/
  tree : Q → ProbeTree n β

/-- Evaluate a deterministic LCA on graph `G` and query `q`. -/
noncomputable def DetLCA.eval {n : ℕ} {Q β : Type*} (A : DetLCA n Q β)
    (G : GraphInput n) (q : Q) : β :=
  (A.tree q).eval G

@[simp]
theorem DetLCA.eval_mk {n : ℕ} {Q β : Type*} (t : Q → ProbeTree n β) (G : GraphInput n) (q : Q) :
    (DetLCA.mk t).eval G q = (t q).eval G := by rfl

/-- Number of probes used by deterministic LCA `A` on graph `G` and query `q`. -/
noncomputable def DetLCA.probeCount {n : ℕ} {Q β : Type*} (A : DetLCA n Q β)
    (G : GraphInput n) (q : Q) : ℕ :=
  (A.tree q).probeCount G

@[simp]
theorem DetLCA.probeCount_mk {n : ℕ} {Q β : Type*} (t : Q → ProbeTree n β)
    (G : GraphInput n) (q : Q) :
    (DetLCA.mk t).probeCount G q = (t q).probeCount G := by rfl

/-- Predicate asserting that `A` only makes adjacency-list and degree probes (no adjacency-matrix
probes). -/
def DetLCA.UsesOnlyListAndDegree {n : ℕ} {Q β : Type*} (A : DetLCA n Q β) : Prop :=
  ∀ q, (A.tree q).UsesOnlyListAndDegree

/-- Unfolding characterization of `DetLCA.UsesOnlyListAndDegree`. -/
theorem DetLCA.usesOnlyListAndDegree_iff {n : ℕ} {Q β : Type*} {A : DetLCA n Q β} :
    A.UsesOnlyListAndDegree ↔ ∀ q, (A.tree q).UsesOnlyListAndDegree :=
  Iff.rfl

/-- Truncate every query tree of `A` to at most `B` probes. -/
def DetLCA.truncate {n : ℕ} {Q β : Type*} (A : DetLCA n Q β) (B : ℕ) (default : β) :
    DetLCA n Q β :=
  ⟨fun q ↦ (A.tree q).truncate B default⟩

/-- Truncation preserves the list-and-degree-only probe restriction. -/
theorem DetLCA.usesOnlyListAndDegree_truncate {n : ℕ} {Q β : Type*} {A : DetLCA n Q β}
    (B : ℕ) (default : β) (h : A.UsesOnlyListAndDegree) :
    (A.truncate B default).UsesOnlyListAndDegree :=
  fun q ↦ ProbeTree.usesOnlyListAndDegree_truncate default B (A.tree q) (h q)

theorem DetLCA.probeCount_truncate_le {n : ℕ} {Q β : Type*} (A : DetLCA n Q β)
    (B : ℕ) (default : β) (G : GraphInput n) (q : Q) :
    (A.truncate B default).probeCount G q ≤ B :=
  ProbeTree.probeCount_truncate_le G default B (A.tree q)

theorem DetLCA.eval_truncate_of_le {n : ℕ} {Q β : Type*} (A : DetLCA n Q β)
    (B : ℕ) (default : β) (G : GraphInput n) (q : Q) (h : A.probeCount G q ≤ B) :
    (A.truncate B default).eval G q = A.eval G q :=
  ProbeTree.eval_truncate_of_le G default B (A.tree q) h

/-- A randomized LCA on `n`-vertex graphs: a probability distribution (`PMF`) over deterministic
LCAs (representing the shared randomness in `arXiv:2501.02136`, Section 2.1). -/
abbrev RandLCA (n : ℕ) (Q β : Type*) := PMF (DetLCA n Q β)

/-- Build the global `TauCeti` graph orientation induced by running edge-orientation LCA `A`
independently on every edge of `G`. -/
noncomputable def DetLCA.toOrientation {n : ℕ} (A : DetLCA n (EdgeQuery n) EdgeDir)
    (G : GraphInput n) : (Graph.ofSimpleGraph G.graph).Orientation where
  tail e :=
    let hnd : ¬ e.1.IsDiag := G.graph.not_isDiag_of_mem_edgeSet e.2
    let q := edgeQueryOfSym2 e.1 hnd
    match A.eval G q with
    | .forward => ⟨q.u, trivial⟩
    | .backward => ⟨q.v, trivial⟩
  head e :=
    let hnd : ¬ e.1.IsDiag := G.graph.not_isDiag_of_mem_edgeSet e.2
    let q := edgeQueryOfSym2 e.1 hnd
    match A.eval G q with
    | .forward => ⟨q.v, trivial⟩
    | .backward => ⟨q.u, trivial⟩
  isLink e := by
    dsimp only
    have he : e.1 ∈ G.graph.edgeSet := e.2
    have hnd : ¬ e.1.IsDiag := G.graph.not_isDiag_of_mem_edgeSet he
    set q := edgeQueryOfSym2 e.1 hnd
    have hsym : s(q.u, q.v) = e.1 := by
      have hne : e.1.out.1 ≠ e.1.out.2 := by
        intro h; apply hnd; rw [← sym2_mk_out e.1, h]; exact Sym2.mk_isDiag_iff.mpr rfl
      have h1 := EdgeQuery.toSym2_ofNe hne
      simpa [q, edgeQueryOfSym2, EdgeQuery.toSym2, sym2_mk_out] using h1
    have hadj : G.graph.Adj q.u q.v := by
      rw [← SimpleGraph.mem_edgeSet, hsym]
      exact he
    cases hdir : A.eval G q
    · exact ⟨hsym.symm, he⟩
    · exact ⟨by rw [← hsym, Sym2.eq_swap], he⟩

theorem DetLCA.toOrientation_tail_eq_of_lt {n : ℕ} (A : DetLCA n (EdgeQuery n) EdgeDir)
    (G : GraphInput n) {u v : Fin n} (huv : u < v) (hadj : G.graph.Adj u v) :
    (A.toOrientation G).tail ⟨s(u, v), hadj⟩ =
      match A.eval G ⟨u, v, huv⟩ with
      | .forward => ⟨u, trivial⟩
      | .backward => ⟨v, trivial⟩ := by
  dsimp only [DetLCA.toOrientation]
  rw [edgeQueryOfSym2_mk (ne_of_lt huv), EdgeQuery.ofNe_of_lt huv]
  cases A.eval G ⟨u, v, huv⟩ <;> rfl

/-- Helper expressing the out-degree of `v` under `A.toOrientation G` as the count of neighbors `w`
such that the edge `{v, w}` is oriented away from `v`. -/
theorem DetLCA.outDegree_toOrientation {n : ℕ} (A : DetLCA n (EdgeQuery n) EdgeDir)
    (G : GraphInput n) [DecidableRel G.graph.Adj] (v : Fin n) :
    outDegree (A.toOrientation G) v =
      (Finset.univ.filter fun w : Fin n ↦
        ∃ h : G.graph.Adj v w,
          (v < w ∧ A.eval G (EdgeQuery.ofNe h.ne) = .forward) ∨
          (w < v ∧ A.eval G (EdgeQuery.ofNe h.ne) = .backward)).card := by
  classical
  let _ : Fintype (Graph.ofSimpleGraph G.graph).edgeSet := Fintype.ofFinite _
  rw [outDegree_eq_outdegree, Graph.Orientation.outdegree_def]
  refine Finset.card_bij
    (fun (e : (Graph.ofSimpleGraph G.graph).edgeSet) _ ↦ ((A.toOrientation G).head e).1)
    ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hlink := (A.toOrientation G).isLink e
    have htail : ((A.toOrientation G).tail e).1 = v := congrArg Subtype.val he.2
    rw [htail] at hlink
    rcases hlink with ⟨heq, hmem⟩
    set w := ((A.toOrientation G).head e).1
    have hadj : G.graph.Adj v w := by
      rw [← SimpleGraph.mem_edgeSet, ← heq]
      exact hmem
    refine ⟨hadj, ?_⟩
    have he' : e = ⟨s(v, w), hadj⟩ := Subtype.ext heq
    rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
    · left
      refine ⟨hlt, ?_⟩
      rw [EdgeQuery.ofNe_of_lt hlt]
      have ht := A.toOrientation_tail_eq_of_lt G hlt hadj
      rw [← he', he.2] at ht
      cases hd : A.eval G ⟨v, w, hlt⟩
      · rfl
      · rw [hd] at ht
        exact absurd (congrArg Subtype.val ht) (ne_of_lt hlt)
    · right
      refine ⟨hgt, ?_⟩
      rw [← EdgeQuery.ofNe_symm hadj.ne, EdgeQuery.ofNe_of_lt hgt]
      have he2 : e = ⟨s(w, v), hadj.symm⟩ := Subtype.ext (by rw [heq, Sym2.eq_swap])
      have ht := A.toOrientation_tail_eq_of_lt G hgt hadj.symm
      rw [← he2, he.2] at ht
      cases hd : A.eval G ⟨w, v, hgt⟩
      · rw [hd] at ht
        exact absurd (congrArg Subtype.val ht) (ne_of_gt hgt)
      · rfl
  · intro e₁ he₁ e₂ he₂ hhead
    rw [Finset.mem_filter] at he₁ he₂
    have hlink₁ := (A.toOrientation G).isLink e₁
    have hlink₂ := (A.toOrientation G).isLink e₂
    rw [he₁.2] at hlink₁
    rw [he₂.2] at hlink₂
    apply Subtype.ext
    rw [hlink₁.1, hlink₂.1, hhead]
  · intro w hw
    rw [Finset.mem_filter] at hw
    rcases hw.2 with ⟨hadj, ⟨hlt, hdir⟩ | ⟨hgt, hdir⟩⟩
    · refine ⟨⟨s(v, w), hadj⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [A.toOrientation_tail_eq_of_lt G hlt hadj]
        rw [EdgeQuery.ofNe_of_lt hlt] at hdir
        simp [hdir]
      · dsimp only [DetLCA.toOrientation]
        rw [edgeQueryOfSym2_mk (ne_of_lt hlt), EdgeQuery.ofNe_of_lt hlt]
        rw [EdgeQuery.ofNe_of_lt hlt] at hdir
        simp [hdir]
    · refine ⟨⟨s(w, v), hadj.symm⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [A.toOrientation_tail_eq_of_lt G hgt hadj.symm]
        rw [← EdgeQuery.ofNe_symm hadj.ne, EdgeQuery.ofNe_of_lt hgt] at hdir
        simp [hdir]
      · dsimp only [DetLCA.toOrientation]
        rw [edgeQueryOfSym2_mk (ne_of_lt hgt), EdgeQuery.ofNe_of_lt hgt]
        rw [← EdgeQuery.ofNe_symm hadj.ne, EdgeQuery.ofNe_of_lt hgt] at hdir
        simp [hdir]

/-- Deterministic edge-orientation LCA `A` produces an `r`-orientation on `G`. -/
def DetLCA.IsROrientationOn {n : ℕ} (A : DetLCA n (EdgeQuery n) EdgeDir)
    (G : GraphInput n) (r : ℝ) : Prop :=
  IsROrientation G.graph (A.toOrientation G) r

/-- Every vertex has out-degree at most `r` under an `r`-orientation produced by `A`. -/
theorem DetLCA.IsROrientationOn.outDegree_le {n : ℕ} {A : DetLCA n (EdgeQuery n) EdgeDir}
    {G : GraphInput n} {r : ℝ} (h : A.IsROrientationOn G r) (v : Fin n) :
    (outDegree (A.toOrientation G) v : ℝ) ≤ r :=
  h v

/-- Constructor for `DetLCA.IsROrientationOn` from the per-vertex out-degree bound. -/
theorem DetLCA.isROrientationOn_iff {n : ℕ} {A : DetLCA n (EdgeQuery n) EdgeDir}
    {G : GraphInput n} {r : ℝ} :
    A.IsROrientationOn G r ↔ ∀ v : Fin n, (outDegree (A.toOrientation G) v : ℝ) ≤ r :=
  Iff.rfl

/-- Monotonicity of `DetLCA.IsROrientationOn` in the out-degree bound `r`. -/
theorem DetLCA.IsROrientationOn.mono {n : ℕ} {A : DetLCA n (EdgeQuery n) EdgeDir}
    {G : GraphInput n} {r r' : ℝ} (h : A.IsROrientationOn G r) (hrr' : r ≤ r') :
    A.IsROrientationOn G r' :=
  fun v ↦ (h v).trans hrr'

/-- Deterministic vertex-coloring LCA `A` produces a proper `k`-coloring on `G`. -/
def DetLCA.IsProperColoringOn {n k : ℕ} (A : DetLCA n (Fin n) (Fin k))
    (G : GraphInput n) : Prop :=
  ∀ u v : Fin n, G.graph.Adj u v → A.eval G u ≠ A.eval G v

/-- Characterization of `DetLCA.IsProperColoringOn`. -/
theorem DetLCA.isProperColoringOn_iff {n k : ℕ} {A : DetLCA n (Fin n) (Fin k)}
    {G : GraphInput n} :
    A.IsProperColoringOn G ↔ ∀ u v : Fin n, G.graph.Adj u v → A.eval G u ≠ A.eval G v :=
  Iff.rfl

/-- Convert a valid deterministic vertex-coloring LCA on `G` into a Mathlib
`SimpleGraph.Coloring`. -/
noncomputable def DetLCA.toColoring {n k : ℕ} (A : DetLCA n (Fin n) (Fin k))
    (G : GraphInput n) (h : A.IsProperColoringOn G) : G.graph.Coloring (Fin k) :=
  SimpleGraph.Coloring.mk (fun v ↦ A.eval G v) (fun {u v} huv ↦ h u v huv)

/-! ### Yao's minimax principle for LCAs (`arXiv:2501.02136`, Theorem 2.1, ) -/

/-- **Yao's minimax principle for LCAs** (`arXiv:2501.02136`, Theorem 2.1, ):
if a randomized LCA `A` with worst-case probe complexity at most `f` solves `Solves` with
probability at least `p` on every input in the support of distribution `D_in`, then there exists a
deterministic LCA `D` in the support of `A` with worst-case probe complexity at most `f` that solves
`Solves` with probability at least `p` on an input drawn from `D_in`. -/
theorem yao_minimax {n : ℕ} {Q β : Type*} {Solves : DetLCA n Q β → GraphInput n → Prop}
    {f : ℕ} {p : ℝ} (A : RandLCA n Q β)
    (hprobes : ∀ D ∈ A.support, ∀ G q, D.probeCount G q ≤ f)
    (D_in : PMF (GraphInput n))
    (hsucc : ∀ G ∈ D_in.support, p ≤ (A.toOuterMeasure {D | Solves D G}).toReal) :
    ∃ D ∈ A.support, (∀ G q, D.probeCount G q ≤ f) ∧
      p ≤ (D_in.toOuterMeasure {G | Solves D G}).toReal := by
  have herr : ∀ G ∈ D_in.support,
      Cslib.Probability.PMF.errorProb Solves A G ≤ 1 - p := by
    intro G hG
    have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl A {D | Solves D G}
    have hge := hsucc G hG
    have heq : Cslib.Probability.PMF.errorProb Solves A G =
        (A.toOuterMeasure {D | Solves D G}ᶜ).toReal := rfl
    linarith
  obtain ⟨D, hDmem, hDerr⟩ := Cslib.Probability.PMF.exists_errorProb_le D_in herr
  refine ⟨D, hDmem, hprobes D hDmem, ?_⟩
  have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl D_in {G | Solves D G}
  have heq : Cslib.Probability.PMF.errorProb (fun G D ↦ Solves D G) D_in D =
      (D_in.toOuterMeasure {G | Solves D G}ᶜ).toReal := rfl
  linarith

end Papers.arxiv_2501_02136
