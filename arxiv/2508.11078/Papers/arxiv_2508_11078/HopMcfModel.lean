module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacine Mokhtari, "A Heuristic Alternating
   Direction Method of Multipliers Framework for Distributed and Centralized Tree-Constrained
   Optimization: Applications to Hop-Constrained Spanning Tree Multicommodity Flow Design",
   arXiv:2508.11078 (2026-03-08), https://arxiv.org/abs/2508.11078. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements, formulations, and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied. See
   Papers/arxiv_2508_11078/README.md.
-/

public import Papers.arxiv_2508_11078.SpanningTreePolytope

/-!
# Hop-Constrained Spanning Tree Multicommodity Flow Model

This module formalizes Section 3.1 of Yacine Mokhtari, *A Heuristic Alternating
Direction Method of Multipliers Framework for Distributed and Centralized Tree-Constrained
Optimization: Applications to Hop-Constrained Spanning Tree Multicommodity Flow Design*
(`arXiv:2508.11078`, `interacttfssample.tex`): the Mixed-Integer
Linear/Nonlinear Programming (MINLP) formulation of the Hop-Constrained Spanning Tree
Multicommodity Flow (HCMST) problem over the bidirected arc set `G.Dart`, its flow-direction
reversal symmetry, unique path-dart indicator vectors on spanning trees, and the exact
combinatorial equivalence between `(eq:MCF)` feasibility/optimality and minimum-cost spanning trees
whose unique origin–destination commodity paths have hop length at most `d`.

## Main declarations

* **Bidirected arc flow operators and demand right-hand sides**:
  `Papers.arxiv_2508_11078.dartInflowMinusOutflow`,
  `Papers.arxiv_2508_11078.dartInflowMinusOutflow_def`,
  `Papers.arxiv_2508_11078.dartInflowMinusOutflow_eq_sum_neighborFinset`,
  `Papers.arxiv_2508_11078.sum_dartInflowMinusOutflow_eq_zero`,
  `Papers.arxiv_2508_11078.sum_subset_dartInflowMinusOutflow_eq_cut`,
  `Papers.arxiv_2508_11078.mcfDemandRhs`,
  `Papers.arxiv_2508_11078.mcfDemandRhs_def`,
  `Papers.arxiv_2508_11078.mcfDemandRhs_eq_cases`,
  `Papers.arxiv_2508_11078.sum_mcfDemandRhs_eq_zero`,
  `Papers.arxiv_2508_11078.reverseDartVec`,
  `Papers.arxiv_2508_11078.dartInflowMinusOutflow_reverseDartVec`.
* **Hop-constrained spanning tree MCF model**:
  `Papers.arxiv_2508_11078.edgeCanonicalDart`,
  `Papers.arxiv_2508_11078.IsMcfFlowConservation`,
  `Papers.arxiv_2508_11078.IsMcfEdgeActivation`,
  `Papers.arxiv_2508_11078.isMcfEdgeActivation_iff_forall_edge`,
  `Papers.arxiv_2508_11078.IsMcfHopBound`,
  `Papers.arxiv_2508_11078.IsMcfFeasible`,
  `Papers.arxiv_2508_11078.mcfFeasibleSet`,
  `Papers.arxiv_2508_11078.mcfObjective`,
  `Papers.arxiv_2508_11078.mcfObjective_eq_inner`,
  `Papers.arxiv_2508_11078.mcfObjective_spanningTreeVec`,
  `Papers.arxiv_2508_11078.isMcfFeasible_reverse_flow_iff`.
* **Unique path-dart indicators and combinatorial equivalence**:
  `Papers.arxiv_2508_11078.pathDartVec`,
  `Papers.arxiv_2508_11078.pathDartVec_def`,
  `Papers.arxiv_2508_11078.pathDartVec_apply`,
  `Papers.arxiv_2508_11078.pathDartVec_zero_or_one`,
  `Papers.arxiv_2508_11078.dartInflowMinusOutflow_pathDartVec`,
  `Papers.arxiv_2508_11078.pathDartVec_add_symm_le_spanningTreeVec`,
  `Papers.arxiv_2508_11078.sum_pathDartVec_eq_length`,
  `Papers.arxiv_2508_11078.isMcfFeasible_iff_spanningTree_hopBounded`,
  `Papers.arxiv_2508_11078.isMcfFeasible_iff_spanningTree_dist_le`,
  `Papers.arxiv_2508_11078.isMinOn_mcfObjective_mcfFeasibleSet_iff`,
  `Papers.arxiv_2508_11078.exists_fin_three_hop_mcf_witness`.

## Source correspondence

Formalizes Section 3.1 (`\label{eq:MCF}`, lines 430–478) of
`interacttfssample.tex` (`arXiv:2508.11078`):
* `\label{eq:MCF_obj}`: `mcfObjective`, `mcfObjective_eq_inner`, `mcfObjective_spanningTreeVec`,
  `isMinOn_mcfObjective_mcfFeasibleSet_iff`.
* `\label{eq:MCF_tree_size}`: `SatisfiesSubtourElimination` (imported from
  `SpanningTreePolytope.lean`) coupled into `IsMcfFeasible`.
* `\label{eq:MCF_flow_conservation}`: `dartInflowMinusOutflow`,
  `dartInflowMinusOutflow_eq_sum_neighborFinset`, `mcfDemandRhs`, `mcfDemandRhs_eq_cases`,
  `IsMcfFlowConservation`, `isMcfFeasible_reverse_flow_iff`.
* `\label{eq:MCF_edge_activation}`: `IsMcfEdgeActivation`,
  `isMcfEdgeActivation_iff_forall_edge`, `pathDartVec_add_symm_le_spanningTreeVec`.
* `\label{eq:MCF_diameter}` and `\label{eq:MCF_binary}`: `IsMcfHopBound`, `IsMcfFeasible`,
  `sum_pathDartVec_eq_length`, `isMcfFeasible_iff_spanningTree_hopBounded`,
  `isMcfFeasible_iff_spanningTree_dist_le`.

## Formalization Notes

* In `\label{eq:MCF_flow_conservation}` (`interacttfssample.tex`,
  lines 455–460, `arXiv:2508.11078`), the left-hand side writes inflow minus outflow
  `\sum_{j \in N^-(i)} y_{ji}^f - \sum_{j \in N^+(i)} y_{ij}^f` while setting the right-hand side
  to `+1` at `i = O(f)` and `-1` at `i = D(f)` (assuming implicitly `O(f) ≠ D(f)` in the 3-way
  piecewise formula). Under this sign convention, a `{0, 1}` flow satisfying conservation routes a
  unit directed path from `D(f)` to `O(f)`; reversing every dart (`y f a ↦ y f a.symm`,
  `isMcfFeasible_reverse_flow_iff`) exchanges `(O, D)` with `(D, O)` while preserving edge
  activation, the hop bound `d`, `{0, 1}` integrality, and undirected tree distances.
-/

@[expose] public section

namespace Papers.arxiv_2508_11078

open scoped BigOperators InnerProductSpace

/-! ### Bidirected Arc Flow Operators (`G.Dart`) and Flow-Reversal Symmetry -/

section BidirectedFlow

/-- Net dart inflow minus dart outflow at vertex `i` on the bidirected arc set `G.Dart`:
`(∑_{a : G.Dart, a.snd = i} yf a) - (∑_{a : G.Dart, a.fst = i} yf a)`. -/
def dartInflowMinusOutflow {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (yf : EuclideanSpace ℝ G.Dart) (i : V) : ℝ :=
  (∑ a : G.Dart, if a.snd = i then yf a else 0) -
    (∑ a : G.Dart, if a.fst = i then yf a else 0)

/-- Definitional formula for `dartInflowMinusOutflow`. -/
theorem dartInflowMinusOutflow_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (yf : EuclideanSpace ℝ G.Dart) (i : V) :
    dartInflowMinusOutflow G yf i =
      (∑ a : G.Dart, if a.snd = i then yf a else 0) -
        (∑ a : G.Dart, if a.fst = i then yf a else 0) := rfl

private lemma sum_dart_fst_eq_sum_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (yf : G.Dart → ℝ) (i : V) :
    (∑ a : G.Dart, if a.fst = i then yf a else 0) =
      ∑ j ∈ G.neighborFinset i,
        if h : G.Adj i j then yf ⟨(i, j), h⟩ else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun a _ ↦ a.snd)
    (fun a ha ↦ (G.mem_neighborFinset i a.snd).mpr ((Finset.mem_filter.mp ha).2 ▸ a.adj))
    (fun a₁ ha₁ a₂ ha₂ heq ↦ SimpleGraph.Dart.ext _ _ (Prod.ext
      (((Finset.mem_filter.mp ha₁).2).trans ((Finset.mem_filter.mp ha₂).2).symm) heq))
    (fun j hj ↦ ⟨⟨(i, j), (G.mem_neighborFinset i j).mp hj⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    (fun a ha ↦ ?_)
  obtain ⟨⟨x, y⟩, hadj⟩ := a
  have hxi : x = i := (Finset.mem_filter.mp ha).2
  subst hxi
  rw [dite_eq_left hadj]

private lemma sum_dart_snd_eq_sum_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (yf : G.Dart → ℝ) (i : V) :
    (∑ a : G.Dart, if a.snd = i then yf a else 0) =
      ∑ j ∈ G.neighborFinset i,
        if h : G.Adj j i then yf ⟨(j, i), h⟩ else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun a _ ↦ a.fst)
    (fun a ha ↦ (G.mem_neighborFinset i a.fst).mpr (((Finset.mem_filter.mp ha).2 ▸ a.adj).symm))
    (fun a₁ ha₁ a₂ ha₂ heq ↦ SimpleGraph.Dart.ext _ _ (Prod.ext heq
      (((Finset.mem_filter.mp ha₁).2).trans ((Finset.mem_filter.mp ha₂).2).symm)))
    (fun j hj ↦ ⟨⟨(j, i), ((G.mem_neighborFinset i j).mp hj).symm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    (fun a ha ↦ ?_)
  obtain ⟨⟨x, y⟩, hadj⟩ := a
  have hyi : y = i := (Finset.mem_filter.mp ha).2
  subst hyi
  rw [dite_eq_left hadj]

/-- Neighborhood-sum formula for `dartInflowMinusOutflow`, matching
`∑_{j ∈ N(i)} y_{ji} - ∑_{j ∈ N(i)} y_{ij}` in `\label{eq:MCF_flow_conservation}`. -/
theorem dartInflowMinusOutflow_eq_sum_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (yf : EuclideanSpace ℝ G.Dart) (i : V) :
    dartInflowMinusOutflow G yf i =
      (∑ j ∈ G.neighborFinset i, if h : G.Adj j i then yf ⟨(j, i), h⟩ else 0) -
        (∑ j ∈ G.neighborFinset i, if h : G.Adj i j then yf ⟨(i, j), h⟩ else 0) := by
  rw [dartInflowMinusOutflow_def, sum_dart_snd_eq_sum_neighborFinset,
    sum_dart_fst_eq_sum_neighborFinset]

/-- Summing `dartInflowMinusOutflow G yf i` over all vertices `i : V` yields `0`. -/
@[simp] theorem sum_dartInflowMinusOutflow_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (yf : EuclideanSpace ℝ G.Dart) :
    ∑ i : V, dartInflowMinusOutflow G yf i = 0 := by
  simp_rw [dartInflowMinusOutflow_def]
  rw [Finset.sum_sub_distrib, Finset.sum_comm,
    Finset.sum_comm (f := fun i a ↦ if a.fst = i then yf a else 0)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]

/-- **Subset Flow-Balance / Cut Identity**: summing `dartInflowMinusOutflow G yf i` over `i ∈ S`
equals the total flow entering `S` from `Sᶜ` minus the total flow leaving `S` to `Sᶜ` (internal
darts with both endpoints in `S` cancel). -/
theorem sum_subset_dartInflowMinusOutflow_eq_cut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (yf : EuclideanSpace ℝ G.Dart) (S : Finset V) :
    ∑ i ∈ S, dartInflowMinusOutflow G yf i =
      (∑ a : G.Dart, if a.fst ∉ S ∧ a.snd ∈ S then yf a else 0) -
        (∑ a : G.Dart, if a.fst ∈ S ∧ a.snd ∉ S then yf a else 0) := by
  simp_rw [dartInflowMinusOutflow_def, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := S), Finset.sum_comm (s := S)]
  simp only [Finset.sum_ite_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h1 : a.fst ∈ S <;> by_cases h2 : a.snd ∈ S <;> simp [h1, h2]

/-- Net demand right-hand side `(if i = O f then 1 else 0) - (if i = D f then 1 else 0)` for
commodity `f` at node `i`. -/
def mcfDemandRhs {V F : Type*} [DecidableEq V] (O D : F → V) (f : F) (i : V) : ℝ :=
  (if i = O f then (1 : ℝ) else 0) - (if i = D f then 1 else 0)

/-- Definitional formula for `mcfDemandRhs`. -/
theorem mcfDemandRhs_def {V F : Type*} [DecidableEq V] (O D : F → V) (f : F) (i : V) :
    mcfDemandRhs O D f i =
      (if i = O f then (1 : ℝ) else 0) - (if i = D f then 1 else 0) := rfl

/-- When `O f ≠ D f`, `mcfDemandRhs O D f i` matches the three-branch formula in
`\label{eq:MCF_flow_conservation}`: `1` at `O f`, `-1` at `D f`, and `0` elsewhere. -/
theorem mcfDemandRhs_eq_cases {V F : Type*} [DecidableEq V] (O D : F → V) {f : F}
    (hne : O f ≠ D f) (i : V) :
    mcfDemandRhs O D f i =
      if i = O f then 1 else if i = D f then -1 else 0 := by
  rw [mcfDemandRhs_def]
  by_cases hO : i = O f
  · subst hO
    simp [hne]
  · by_cases hD : i = D f
    · subst hD
      simp [hne.symm]
    · simp [hO, hD]

/-- When `O f = D f`, the net demand `mcfDemandRhs O D f i` vanishes identically. -/
@[simp] theorem mcfDemandRhs_of_eq {V F : Type*} [DecidableEq V] (O D : F → V) {f : F}
    (heq : O f = D f) (i : V) : mcfDemandRhs O D f i = 0 := by
  rw [mcfDemandRhs_def, heq, sub_self]

/-- Summing `mcfDemandRhs O D f i` over all vertices `i : V` yields `0`. -/
@[simp] theorem sum_mcfDemandRhs_eq_zero {V F : Type*} [Fintype V] [DecidableEq V]
    (O D : F → V) (f : F) : ∑ i : V, mcfDemandRhs O D f i = 0 := by
  simp [mcfDemandRhs_def]

/-- Reversing `O` and `D` negates `mcfDemandRhs`. -/
theorem mcfDemandRhs_swap {V F : Type*} [DecidableEq V] (O D : F → V) (f : F) (i : V) :
    mcfDemandRhs D O f i = -mcfDemandRhs O D f i := by
  rw [mcfDemandRhs_def, mcfDemandRhs_def]
  ring

/-- Dart-reversal operator `a ↦ yf a.symm` on `EuclideanSpace ℝ G.Dart`. -/
def reverseDartVec {V : Type*} {G : SimpleGraph V} (yf : EuclideanSpace ℝ G.Dart) :
    EuclideanSpace ℝ G.Dart :=
  WithLp.toLp 2 (fun a ↦ yf a.symm)

/-- Definitional formula for `reverseDartVec`. -/
theorem reverseDartVec_def {V : Type*} {G : SimpleGraph V} (yf : EuclideanSpace ℝ G.Dart) :
    reverseDartVec yf = WithLp.toLp 2 (fun a ↦ yf a.symm) := rfl

/-- Coordinate evaluation of `reverseDartVec`. -/
@[simp, grind =] theorem reverseDartVec_apply {V : Type*} {G : SimpleGraph V}
    (yf : EuclideanSpace ℝ G.Dart) (a : G.Dart) :
    reverseDartVec yf a = yf a.symm := rfl

/-- Applying `reverseDartVec` twice is the identity. -/
@[simp] theorem reverseDartVec_reverseDartVec {V : Type*} {G : SimpleGraph V}
    (yf : EuclideanSpace ℝ G.Dart) :
    reverseDartVec (reverseDartVec yf) = yf := by
  ext a
  simp

/-- Reversing all dart flows negates `dartInflowMinusOutflow` (converting inflow-minus-outflow into
outflow-minus-inflow). -/
@[simp] theorem dartInflowMinusOutflow_reverseDartVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (yf : EuclideanSpace ℝ G.Dart) (i : V) :
    dartInflowMinusOutflow G (reverseDartVec yf) i = -dartInflowMinusOutflow G yf i := by
  rw [dartInflowMinusOutflow_def, dartInflowMinusOutflow_def]
  have h1 : (∑ a : G.Dart, if a.snd = i then yf a.symm else 0) =
      ∑ a : G.Dart, if a.fst = i then yf a else 0 := by
    refine Fintype.sum_equiv (Equiv.ofBijective SimpleGraph.Dart.symm
      SimpleGraph.Dart.symm_involutive.bijective) _ _ fun a ↦ ?_
    simp [Equiv.ofBijective]
  have h2 : (∑ a : G.Dart, if a.fst = i then yf a.symm else 0) =
      ∑ a : G.Dart, if a.snd = i then yf a else 0 := by
    refine Fintype.sum_equiv (Equiv.ofBijective SimpleGraph.Dart.symm
      SimpleGraph.Dart.symm_involutive.bijective) _ _ fun a ↦ ?_
    simp [Equiv.ofBijective]
  simp only [reverseDartVec_apply, h1, h2]
  ring

/-- Summing `reverseDartVec yf` over all darts preserves the total dart sum. -/
theorem sum_reverseDartVec {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (yf : EuclideanSpace ℝ G.Dart) :
    ∑ a : G.Dart, reverseDartVec yf a = ∑ a : G.Dart, yf a := by
  refine Fintype.sum_equiv (Equiv.ofBijective SimpleGraph.Dart.symm
    SimpleGraph.Dart.symm_involutive.bijective) _ _ fun a ↦ ?_
  simp [Equiv.ofBijective]

end BidirectedFlow

/-! ### Hop-Constrained Spanning Tree MCF Model -/

section HopMcfModel

/-- Flow-conservation constraint: for every commodity `f : F`
and vertex `i : V`, `dartInflowMinusOutflow G (y f) i = mcfDemandRhs O D f i`. -/
def IsMcfFlowConservation {V F : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (O D : F → V) (y : F → EuclideanSpace ℝ G.Dart) : Prop :=
  ∀ (f : F) (i : V), dartInflowMinusOutflow G (y f) i = mcfDemandRhs O D f i

/-- Definitional formula for `IsMcfFlowConservation`. -/
theorem isMcfFlowConservation_def {V F : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (O D : F → V) (y : F → EuclideanSpace ℝ G.Dart) :
    IsMcfFlowConservation G O D y =
      ∀ (f : F) (i : V), dartInflowMinusOutflow G (y f) i = mcfDemandRhs O D f i := rfl

/-- Characterization of `IsMcfFlowConservation`. -/
@[simp, grind =] theorem isMcfFlowConservation_iff {V F : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {O D : F → V} {y : F → EuclideanSpace ℝ G.Dart} :
    IsMcfFlowConservation G O D y ↔
      ∀ (f : F) (i : V), dartInflowMinusOutflow G (y f) i = mcfDemandRhs O D f i := Iff.rfl

/-- Edge-activation coupling constraint: for every commodity
`f : F`, dart `a : G.Dart`, and undirected edge `e : G.edgeFinset` with `e.1 = a.edge`,
`y f a + y f a.symm ≤ w e`. -/
def IsMcfEdgeActivation {V F : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (y : F → EuclideanSpace ℝ G.Dart) (w : EuclideanSpace ℝ G.edgeFinset) : Prop :=
  ∀ (f : F) (a : G.Dart) (e : G.edgeFinset), e.1 = a.edge → y f a + y f a.symm ≤ w e

/-- Definitional formula for `IsMcfEdgeActivation`. -/
theorem isMcfEdgeActivation_def {V F : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (y : F → EuclideanSpace ℝ G.Dart) (w : EuclideanSpace ℝ G.edgeFinset) :
    IsMcfEdgeActivation G y w =
      ∀ (f : F) (a : G.Dart) (e : G.edgeFinset), e.1 = a.edge → y f a + y f a.symm ≤ w e := rfl

/-- Characterization of `IsMcfEdgeActivation`. -/
@[simp, grind =] theorem isMcfEdgeActivation_iff {V F : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] {y : F → EuclideanSpace ℝ G.Dart} {w : EuclideanSpace ℝ G.edgeFinset} :
    IsMcfEdgeActivation G y w ↔
      ∀ (f : F) (a : G.Dart) (e : G.edgeFinset), e.1 = a.edge → y f a + y f a.symm ≤ w e := Iff.rfl

/-- Canonical orientation dart `⟨e.1.out, ...⟩ : G.Dart` associated to an undirected edge
`e : G.edgeFinset`. -/
noncomputable def edgeCanonicalDart {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    (e : G.edgeFinset) : G.Dart :=
  ⟨e.1.out,
    G.mem_edgeSet.mp ((Sym2.mk_fst_out_snd_out e.1).symm ▸ SimpleGraph.mem_edgeFinset.mp e.2)⟩

/-- Definitional formula for `edgeCanonicalDart`. -/
theorem edgeCanonicalDart_def {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    (e : G.edgeFinset) :
    edgeCanonicalDart e =
      ⟨e.1.out, G.mem_edgeSet.mp ((Sym2.mk_fst_out_snd_out e.1).symm ▸
        SimpleGraph.mem_edgeFinset.mp e.2)⟩ := rfl

/-- The underlying undirected edge of `edgeCanonicalDart e` is `e.1`. -/
@[simp, grind =] theorem edgeCanonicalDart_edge {V : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] (e : G.edgeFinset) :
    (edgeCanonicalDart e).edge = e.1 :=
  Sym2.mk_fst_out_snd_out e.1

/-- Edge-indexed characterization of `IsMcfEdgeActivation`: checking `y f a + y f a.symm ≤ w e`
over all darts `a` with `e.1 = a.edge` is equivalent to checking `edgeCanonicalDart e` for each
undirected edge `e : G.edgeFinset`. -/
theorem isMcfEdgeActivation_iff_forall_edge {V F : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] {y : F → EuclideanSpace ℝ G.Dart} {w : EuclideanSpace ℝ G.edgeFinset} :
    IsMcfEdgeActivation G y w ↔
      ∀ (f : F) (e : G.edgeFinset),
        y f (edgeCanonicalDart e) + y f (edgeCanonicalDart e).symm ≤ w e := by
  rw [isMcfEdgeActivation_iff]
  refine ⟨fun h f e ↦ h f (edgeCanonicalDart e) e (edgeCanonicalDart_edge e).symm,
    fun h f a e hea ↦ ?_⟩
  have hedge : a.edge = (edgeCanonicalDart e).edge := by
    rw [edgeCanonicalDart_edge, hea]
  rcases (SimpleGraph.dart_edge_eq_iff a (edgeCanonicalDart e)).mp hedge with rfl | rfl
  · exact h f e
  · rw [SimpleGraph.Dart.symm_symm, add_comm]
    exact h f e

/-- Hop-bound constraint: for every commodity `f : F`, the total dart
flow `∑ a : G.Dart, y f a` is at most `(d : ℝ)`. -/
def IsMcfHopBound {V F : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (y : F → EuclideanSpace ℝ G.Dart) : Prop :=
  ∀ f : F, ∑ a : G.Dart, y f a ≤ (d : ℝ)

/-- Definitional formula for `IsMcfHopBound`. -/
theorem isMcfHopBound_def {V F : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (y : F → EuclideanSpace ℝ G.Dart) :
    IsMcfHopBound G d y = ∀ f : F, ∑ a : G.Dart, y f a ≤ (d : ℝ) := rfl

/-- Characterization of `IsMcfHopBound`. -/
@[simp, grind =] theorem isMcfHopBound_iff {V F : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {y : F → EuclideanSpace ℝ G.Dart} :
    IsMcfHopBound G d y ↔ ∀ f : F, ∑ a : G.Dart, y f a ≤ (d : ℝ) := Iff.rfl

/-- Full discrete feasibility predicate for the Hop-Constrained Spanning Tree Multicommodity Flow
model: subtour-elimination spanning-tree constraints, flow conservation, edge
activation, hop bound, and `{0, 1}`
binary integrality. -/
def IsMcfFeasible {V F : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (O D : F → V) (d : ℕ) (y : F → EuclideanSpace ℝ G.Dart)
    (z : EuclideanSpace ℝ G.edgeFinset) : Prop :=
  SatisfiesSubtourElimination G z ∧
    IsMcfFlowConservation G O D y ∧
    IsMcfEdgeActivation G y z ∧
    IsMcfHopBound G d y ∧
    (∀ (f : F) (a : G.Dart), y f a = 0 ∨ y f a = 1) ∧
    (∀ e : G.edgeFinset, z e = 0 ∨ z e = 1)

/-- Definitional formula for `IsMcfFeasible`. -/
theorem isMcfFeasible_def {V F : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (O D : F → V) (d : ℕ) (y : F → EuclideanSpace ℝ G.Dart)
    (z : EuclideanSpace ℝ G.edgeFinset) :
    IsMcfFeasible G O D d y z =
      (SatisfiesSubtourElimination G z ∧
        IsMcfFlowConservation G O D y ∧
        IsMcfEdgeActivation G y z ∧
        IsMcfHopBound G d y ∧
        (∀ (f : F) (a : G.Dart), y f a = 0 ∨ y f a = 1) ∧
        (∀ e : G.edgeFinset, z e = 0 ∨ z e = 1)) := rfl

/-- Characterization of `IsMcfFeasible`. -/
@[simp, grind =] theorem isMcfFeasible_iff {V F : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {O D : F → V} {d : ℕ}
    {y : F → EuclideanSpace ℝ G.Dart} {z : EuclideanSpace ℝ G.edgeFinset} :
    IsMcfFeasible G O D d y z ↔
      SatisfiesSubtourElimination G z ∧
        IsMcfFlowConservation G O D y ∧
        IsMcfEdgeActivation G y z ∧
        IsMcfHopBound G d y ∧
        (∀ (f : F) (a : G.Dart), y f a = 0 ∨ y f a = 1) ∧
        (∀ e : G.edgeFinset, z e = 0 ∨ z e = 1) := Iff.rfl

/-- Feasible set of pairs `(y, z)` for the discrete model `(eq:MCF)`. -/
def mcfFeasibleSet {V F : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (O D : F → V) (d : ℕ) :
    Set ((F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset) :=
  { p | IsMcfFeasible G O D d p.1 p.2 }

/-- Definitional formula for `mcfFeasibleSet`. -/
theorem mcfFeasibleSet_def {V F : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (O D : F → V) (d : ℕ) :
    mcfFeasibleSet G O D d = { p | IsMcfFeasible G O D d p.1 p.2 } := rfl

/-- Membership characterization for `mcfFeasibleSet`. -/
@[simp, grind =] theorem mem_mcfFeasibleSet_iff {V F : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {O D : F → V} {d : ℕ}
    {p : (F → EuclideanSpace ℝ G.Dart) × EuclideanSpace ℝ G.edgeFinset} :
    p ∈ mcfFeasibleSet G O D d ↔ IsMcfFeasible G O D d p.1 p.2 := Iff.rfl

/-- Objective function `∑ e : G.edgeFinset, c e * z e` of `\label{eq:MCF_obj}`. -/
def mcfObjective {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (c z : EuclideanSpace ℝ G.edgeFinset) : ℝ :=
  ∑ e : G.edgeFinset, c e * z e

/-- Definitional formula for `mcfObjective`. -/
theorem mcfObjective_def {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (c z : EuclideanSpace ℝ G.edgeFinset) :
    mcfObjective G c z = ∑ e : G.edgeFinset, c e * z e := rfl

/-- `mcfObjective G c z` equals the Euclidean inner product `⟪z, c⟫_ℝ`. -/
theorem mcfObjective_eq_inner {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (c z : EuclideanSpace ℝ G.edgeFinset) :
    mcfObjective G c z = ⟪z, c⟫_ℝ := by
  rw [mcfObjective_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp

/-- Evaluating `mcfObjective G c` on `spanningTreeVec G T` for `T ⊆ G.edgeSet` sums `c` over the
edges of `T`. -/
theorem mcfObjective_spanningTreeVec {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (c : EuclideanSpace ℝ G.edgeFinset) {T : Finset (Sym2 V)}
    (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet) :
    mcfObjective G c (spanningTreeVec G T) =
      ∑ e ∈ T, (if he : e ∈ G.edgeFinset then c ⟨e, he⟩ else 0) := by
  rw [mcfObjective_def]
  have h1 : ∑ e : G.edgeFinset, c e * spanningTreeVec G T e =
      ∑ e : G.edgeFinset,
        if e.1 ∈ T then (if he : e.1 ∈ G.edgeFinset then c ⟨e.1, he⟩ else 0) else 0 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases heT : e.1 ∈ T
    · rw [spanningTreeVec_apply, ite_eq_left heT, mul_one, ite_eq_left heT, dite_eq_left e.2]
    · rw [spanningTreeVec_apply, ite_eq_right heT, mul_zero, ite_eq_right heT]
  rw [h1]
  have hsub : T ⊆ G.edgeFinset := fun e he ↦ SimpleGraph.mem_edgeFinset.mpr (hTG he)
  rw [Finset.sum_coe_sort G.edgeFinset
    (fun e ↦ if e ∈ T then (if he : e ∈ G.edgeFinset then c ⟨e, he⟩ else 0) else 0),
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]

/-- Evaluating `mcfObjective G (edgeWeightVec G w)` on `spanningTreeVec G T` for `T ⊆ G.edgeSet`
equals `∑ e ∈ T, w e`. -/
theorem mcfObjective_edgeWeightVec_spanningTreeVec {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (w : Sym2 V → ℝ) {T : Finset (Sym2 V)}
    (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet) :
    mcfObjective G (edgeWeightVec G w) (spanningTreeVec G T) = ∑ e ∈ T, w e := by
  rw [mcfObjective_eq_inner, inner_spanningTreeVec_edgeWeightVec_eq_sum hTG w]

/-- **Flow-Reversal Symmetry of `(eq:MCF)`**: reversing every commodity's dart vector via
`f ↦ reverseDartVec (y f)` (`a ↦ y f a.symm`) exchanges `(O, D)` with `(D, O)` while preserving
edge activation, the hop bound `d`, and `{0, 1}` integrality. -/
theorem isMcfFeasible_reverse_flow_iff {V F : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (O D : F → V) (d : ℕ)
    (y : F → EuclideanSpace ℝ G.Dart) (z : EuclideanSpace ℝ G.edgeFinset) :
    IsMcfFeasible G D O d (fun f ↦ reverseDartVec (y f)) z ↔
      IsMcfFeasible G O D d y z := by
  have haux : ∀ (O' D' : F → V) (y' : F → EuclideanSpace ℝ G.Dart),
      IsMcfFeasible G O' D' d y' z →
        IsMcfFeasible G D' O' d (fun f ↦ reverseDartVec (y' f)) z := by
    rintro O' D' y' ⟨hsub, hcons, hact, hhop, hy01, hz01⟩
    refine ⟨hsub, fun f i ↦ ?_, fun f a e hea ↦ ?_, fun f ↦ ?_, fun f a ↦ ?_, hz01⟩
    · rw [dartInflowMinusOutflow_reverseDartVec, hcons f i, mcfDemandRhs_def, mcfDemandRhs_def]
      ring
    · simp only [reverseDartVec_apply, SimpleGraph.Dart.symm_symm, add_comm]
      exact hact f a e hea
    · rw [sum_reverseDartVec]
      exact hhop f
    · exact hy01 f a.symm
  refine ⟨fun h ↦ ?_, haux O D y⟩
  have hrev := haux D O (fun f ↦ reverseDartVec (y f)) h
  simpa only [reverseDartVec_reverseDartVec] using hrev

end HopMcfModel

/-! ### Unique Path-Dart Indicator Vectors on Spanning Subgraphs -/

section PathDartIndicator

/-- Dart indicator vector in `EuclideanSpace ℝ G.Dart` of a walk
`p : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk u v` for an edge subset `T ⊆ G.edgeSet`,
taking value `1` on darts of `p.mapLe _` in `G.Dart` and `0` otherwise. -/
def pathDartVec {V : Type*} [DecidableEq V] {G : SimpleGraph V} {T : Finset (Sym2 V)}
    (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet) {u v : V}
    (p : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk u v) : EuclideanSpace ℝ G.Dart :=
  WithLp.toLp 2 (fun a ↦
    if a ∈ (p.mapLe (G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hTG))).darts then (1 : ℝ)
      else 0)

/-- Definitional formula for `pathDartVec`. -/
theorem pathDartVec_def {V : Type*} [DecidableEq V] {G : SimpleGraph V} {T : Finset (Sym2 V)}
    (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet) {u v : V}
    (p : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk u v) :
    pathDartVec hTG p = WithLp.toLp 2 (fun a ↦
      if a ∈ (p.mapLe (G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hTG))).darts then (1 : ℝ)
        else 0) := rfl

/-- Coordinate evaluation of `pathDartVec`. -/
@[simp, grind =] theorem pathDartVec_apply {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {T : Finset (Sym2 V)} (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet) {u v : V}
    (p : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk u v) (a : G.Dart) :
    pathDartVec hTG p a =
      if a ∈ (p.mapLe (G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hTG))).darts then (1 : ℝ)
        else 0 := rfl

private lemma fromEdgeSet_le_of_subset_edgeSet {V : Type*} {G : SimpleGraph V}
    {T : Finset (Sym2 V)} (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet) :
    SimpleGraph.fromEdgeSet (T : Set (Sym2 V)) ≤ G :=
  G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hTG)

private lemma mem_map_prod_darts_iff_mem_mapLe {V : Type*} {G : SimpleGraph V}
    {T : Finset (Sym2 V)} (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet) {u v : V}
    (p : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk u v) (a : G.Dart) :
    (a.fst, a.snd) ∈ p.darts.map (fun d ↦ (d.fst, d.snd)) ↔
      a ∈ (p.mapLe (fromEdgeSet_le_of_subset_edgeSet hTG)).darts := by
  rw [SimpleGraph.Walk.darts_map, List.mem_map, List.mem_map]
  constructor
  · rintro ⟨d, hd, heq⟩
    refine ⟨d, hd, ?_⟩
    exact SimpleGraph.Dart.ext _ _ heq
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, hd, rfl⟩

/-- Characterization of `pathDartVec` coordinates via membership of `(a.fst, a.snd)` in
`p.darts.map (fun d ↦ (d.fst, d.snd))`. -/
theorem pathDartVec_apply_eq_ite_mem_map_prod {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {T : Finset (Sym2 V)} (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet) {u v : V}
    (p : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk u v) (a : G.Dart) :
    pathDartVec hTG p a =
      if (a.fst, a.snd) ∈ p.darts.map (fun d ↦ (d.fst, d.snd)) then (1 : ℝ) else 0 := by
  rw [pathDartVec_apply]
  exact ite_congr (propext (mem_map_prod_darts_iff_mem_mapLe hTG p a)).symm
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Every coordinate of `pathDartVec hTG p` is `0` or `1`. -/
theorem pathDartVec_zero_or_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {T : Finset (Sym2 V)} (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet) {u v : V}
    (p : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk u v) (a : G.Dart) :
    pathDartVec hTG p a = 0 ∨ pathDartVec hTG p a = 1 := by
  rw [pathDartVec_apply]
  split_ifs <;> simp

/-- Every `pathDartVec hTG p` lies in `unitCube G.Dart`. -/
theorem pathDartVec_mem_unitCube {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {T : Finset (Sym2 V)} (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet) {u v : V}
    (p : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk u v) :
    pathDartVec hTG p ∈ unitCube G.Dart := by
  rw [mem_unitCube_iff]
  intro a
  rcases pathDartVec_zero_or_one hTG p a with h0 | h1
  · rw [h0]; simp
  · rw [h1]; simp

/-- At the empty walk `Walk.nil`, `pathDartVec` is the zero vector. -/
@[simp] theorem pathDartVec_nil {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {T : Finset (Sym2 V)} (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet) (u : V) :
    pathDartVec hTG (SimpleGraph.Walk.nil :
      (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk u u) = 0 := by
  ext a
  simp

private lemma nodup_darts_mapLe_of_isTrail {V : Type*} {G : SimpleGraph V} {T : Finset (Sym2 V)}
    (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet) {u v : V}
    {p : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk u v} (hp : p.IsTrail) :
    (p.mapLe (fromEdgeSet_le_of_subset_edgeSet hTG)).darts.Nodup := by
  have hedges : (p.mapLe (fromEdgeSet_le_of_subset_edgeSet hTG)).edges.Nodup := by
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges]
    exact hp.edges_nodup
  exact List.Nodup.of_map SimpleGraph.Dart.edge hedges

private lemma pathDartVec_cons_eq_add_single {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {T : Finset (Sym2 V)} (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet) {u w v : V}
    (hadj : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Adj u w)
    {q : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk w v}
    (hnot : s(u, w) ∉ q.edges) :
    pathDartVec hTG (SimpleGraph.Walk.cons hadj q) =
      WithLp.toLp 2 (fun a : G.Dart ↦
        if a = ⟨(u, w), fromEdgeSet_le_of_subset_edgeSet hTG hadj⟩ then (1 : ℝ) else 0) +
        pathDartVec hTG q := by
  let d₀ : G.Dart := ⟨(u, w), fromEdgeSet_le_of_subset_edgeSet hTG hadj⟩
  let qG : G.Walk w v := q.mapLe (fromEdgeSet_le_of_subset_edgeSet hTG)
  have hd₀_not : d₀ ∉ qG.darts := by
    intro hmem
    have hedge : d₀.edge ∈ qG.edges := SimpleGraph.Walk.edge_mem_edges_of_mem_darts hmem
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at hedge
    exact hnot hedge
  ext a
  rw [PiLp.add_apply, pathDartVec_apply, pathDartVec_apply]
  have hcons : ((SimpleGraph.Walk.cons hadj q).mapLe
      (G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hTG))).darts = d₀ :: qG.darts := rfl
  have hqG : (q.mapLe (G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hTG))).darts = qG.darts := rfl
  rw [hcons, hqG]
  change (if a ∈ d₀ :: qG.darts then (1 : ℝ) else 0) =
    (if a = d₀ then 1 else 0) + (if a ∈ qG.darts then 1 else 0)
  by_cases ha : a = d₀
  · subst ha
    rw [ite_eq_left (List.mem_cons_self), ite_eq_left rfl, ite_eq_right hd₀_not, add_zero]
  · by_cases hmem : a ∈ qG.darts
    · rw [ite_eq_left (List.mem_cons_of_mem d₀ hmem), ite_eq_right ha, ite_eq_left hmem, zero_add]
    · have hneither : a ∉ d₀ :: qG.darts := fun h ↦ (List.mem_cons.mp h).elim ha hmem
      rw [ite_eq_right hneither, ite_eq_right ha, ite_eq_right hmem, add_zero]

/-- **Path Flow Conservation**: for any trail (and hence any simple path `p.IsPath`) from `D f` to
`O f` in `SimpleGraph.fromEdgeSet T`, `pathDartVec hTG p` satisfies flow conservation
`dartInflowMinusOutflow G (pathDartVec hTG p) i = mcfDemandRhs O D f i` at every vertex `i : V`. -/
theorem dartInflowMinusOutflow_pathDartVec_of_isTrail {V F : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (O D : F → V) (f : F) {T : Finset (Sym2 V)}
    (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet)
    {p : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk (D f) (O f)} (hp : p.IsTrail) :
    ∀ i : V, dartInflowMinusOutflow G (pathDartVec hTG p) i = mcfDemandRhs O D f i := by
  suffices ∀ {u v : V} (q : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk u v),
      q.IsTrail → ∀ i : V,
        dartInflowMinusOutflow G (pathDartVec hTG q) i =
          (if i = v then (1 : ℝ) else 0) - (if i = u then 1 else 0) by
    intro i
    rw [this p hp i, mcfDemandRhs_def]
  intro u v q hq
  induction q with
  | nil =>
    intro i
    rw [pathDartVec_nil, sub_self, dartInflowMinusOutflow_def]
    simp
  | @cons u w v hadj q' ih =>
    intro i
    obtain ⟨hq', hnot⟩ := (SimpleGraph.Walk.isTrail_cons hadj q').mp hq
    let d₀ : G.Dart := ⟨(u, w), fromEdgeSet_le_of_subset_edgeSet hTG hadj⟩
    let s₀ : EuclideanSpace ℝ G.Dart :=
      WithLp.toLp 2 (fun a : G.Dart ↦ if a = d₀ then (1 : ℝ) else 0)
    have hadd : ∀ x y : EuclideanSpace ℝ G.Dart,
        dartInflowMinusOutflow G (x + y) i =
          dartInflowMinusOutflow G x i + dartInflowMinusOutflow G y i := fun x y ↦ by
      simp only [dartInflowMinusOutflow_def, PiLp.add_apply]
      have h1 : (∑ a : G.Dart, if a.snd = i then x a + y a else 0) =
          (∑ a : G.Dart, if a.snd = i then x a else 0) +
            (∑ a : G.Dart, if a.snd = i then y a else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        split_ifs <;> ring
      have h2 : (∑ a : G.Dart, if a.fst = i then x a + y a else 0) =
          (∑ a : G.Dart, if a.fst = i then x a else 0) +
            (∑ a : G.Dart, if a.fst = i then y a else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        split_ifs <;> ring
      rw [h1, h2]
      ring
    have hs₀ : dartInflowMinusOutflow G s₀ i =
        (if i = w then (1 : ℝ) else 0) - (if i = u then 1 else 0) := by
      rw [dartInflowMinusOutflow_def]
      have h1 : (∑ a : G.Dart, if a.snd = i then s₀ a else 0) =
          if i = w then (1 : ℝ) else 0 := by
        have hite : ∀ a : G.Dart, (if a.snd = i then s₀ a else 0) =
            if a = d₀ then (if i = w then (1 : ℝ) else 0) else 0 := fun a ↦ by
          by_cases ha : a = d₀
          · subst ha
            simp [s₀, d₀, eq_comm]
          · simp [s₀, ha]
        simp_rw [hite]
        simp [Finset.sum_ite_eq']
      have h2 : (∑ a : G.Dart, if a.fst = i then s₀ a else 0) =
          if i = u then (1 : ℝ) else 0 := by
        have hite : ∀ a : G.Dart, (if a.fst = i then s₀ a else 0) =
            if a = d₀ then (if i = u then (1 : ℝ) else 0) else 0 := fun a ↦ by
          by_cases ha : a = d₀
          · subst ha
            simp [s₀, d₀, eq_comm]
          · simp [s₀, ha]
        simp_rw [hite]
        simp [Finset.sum_ite_eq']
      rw [h1, h2]
    rw [pathDartVec_cons_eq_add_single hTG hadj hnot, hadd, hs₀, ih hq' i]
    ring

/-- **Path Flow Conservation (`IsPath` specialization)**: for any simple path `p` from `D f` to
`O f` in `SimpleGraph.fromEdgeSet T`, `pathDartVec hTG p` satisfies flow conservation at every
vertex `i : V`. -/
theorem dartInflowMinusOutflow_pathDartVec {V F : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (O D : F → V) (f : F) {T : Finset (Sym2 V)}
    (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet)
    {p : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk (D f) (O f)} (hp : p.IsPath)
    (i : V) :
    dartInflowMinusOutflow G (pathDartVec hTG p) i = mcfDemandRhs O D f i :=
  dartInflowMinusOutflow_pathDartVec_of_isTrail O D f hTG hp.isTrail i

/-- **Path Edge Activation**: for any simple path `p` in `SimpleGraph.fromEdgeSet T`, `p` traverses
each undirected edge at most once in at most one direction, and only traverses edges in `T`:
`pathDartVec hTG p a + pathDartVec hTG p a.symm ≤ spanningTreeVec G T e` whenever `e.1 = a.edge`. -/
theorem pathDartVec_add_symm_le_spanningTreeVec {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {T : Finset (Sym2 V)}
    (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet) {u v : V}
    {p : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk u v} (hp : p.IsPath)
    (a : G.Dart) (e : G.edgeFinset) (hea : e.1 = a.edge) :
    pathDartVec hTG p a + pathDartVec hTG p a.symm ≤ spanningTreeVec G T e := by
  let q : G.Walk u v := p.mapLe (G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hTG))
  rw [pathDartVec_apply, pathDartVec_apply, spanningTreeVec_apply, hea]
  change (if a ∈ q.darts then (1 : ℝ) else 0) + (if a.symm ∈ q.darts then 1 else 0) ≤
    if a.edge ∈ T then 1 else 0
  have hnot_both : ¬ (a ∈ q.darts ∧ a.symm ∈ q.darts) := by
    rintro ⟨ha, has⟩
    have hedges_nd : q.edges.Nodup := by
      dsimp only [q]
      rw [SimpleGraph.Walk.edges_mapLe_eq_edges]
      exact hp.isTrail.edges_nodup
    obtain ⟨i, hi, hget_i⟩ := List.getElem_of_mem ha
    obtain ⟨j, hj, hget_j⟩ := List.getElem_of_mem has
    have hij_ne : i ≠ j := by
      intro hij
      subst hij
      exact a.symm_ne (hget_j.symm.trans hget_i)
    have hi' : i < q.edges.length := by simpa using hi
    have hj' : j < q.edges.length := by simpa using hj
    have hedge_eq : q.edges.get ⟨i, hi'⟩ = q.edges.get ⟨j, hj'⟩ := by
      simp only [List.get_eq_getElem]
      rw [SimpleGraph.Walk.getElem_edges_eq_edge_getElem_darts,
        SimpleGraph.Walk.getElem_edges_eq_edge_getElem_darts, hget_i, hget_j,
        SimpleGraph.Dart.edge_symm]
    have hfin_eq := (List.nodup_iff_injective_get.mp hedges_nd) hedge_eq
    exact hij_ne (congrArg Fin.val hfin_eq)
  have hmemT_of_mem : ∀ d : G.Dart, d ∈ q.darts → d.edge ∈ T := fun d hd ↦ by
    have he_mem : d.edge ∈ p.edges := by
      rw [← SimpleGraph.Walk.edges_mapLe_eq_edges
        (G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hTG)) p]
      exact SimpleGraph.Walk.edge_mem_edges_of_mem_darts hd
    have he_set : d.edge ∈ (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).edgeSet :=
      p.edges_subset_edgeSet he_mem
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left.mpr
      (Set.disjoint_left.mpr fun _ he' ↦ G.not_isDiag_of_mem_edgeSet (hTG he'))] at he_set
    exact Finset.mem_coe.mp he_set
  by_cases ha : a ∈ q.darts
  · have has : a.symm ∉ q.darts := fun hs ↦ hnot_both ⟨ha, hs⟩
    have heT : a.edge ∈ T := hmemT_of_mem a ha
    simp [ha, has, heT]
  · by_cases has : a.symm ∈ q.darts
    · have heT : a.edge ∈ T := SimpleGraph.Dart.edge_symm a ▸ hmemT_of_mem a.symm has
      simp [ha, has, heT]
    · by_cases heT : a.edge ∈ T <;> simp [ha, has, heT]

/-- **Path Hop Length Identity**: for any simple path `p` in `SimpleGraph.fromEdgeSet T`, the total
dart sum `∑ a : G.Dart, pathDartVec hTG p a` equals `(p.length : ℝ)`. -/
theorem sum_pathDartVec_eq_length {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Sym2 V)}
    (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet) {u v : V}
    {p : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk u v} (hp : p.IsPath) :
    ∑ a : G.Dart, pathDartVec hTG p a = (p.length : ℝ) := by
  let q : G.Walk u v := p.mapLe (G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hTG))
  have hnd : q.darts.Nodup := nodup_darts_mapLe_of_isTrail hTG hp.isTrail
  simp_rw [pathDartVec_apply]
  change (∑ a : G.Dart, if a ∈ q.darts then (1 : ℝ) else 0) = (p.length : ℝ)
  have hite : ∀ a : G.Dart,
      (if a ∈ q.darts then (1 : ℝ) else 0) = if a ∈ q.darts.toFinset then 1 else 0 :=
    fun a ↦ by simp
  simp_rw [hite]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_one, List.toFinset_card_of_nodup hnd, SimpleGraph.Walk.length_darts,
    SimpleGraph.Walk.length_mapLe]

/-- Reversing a walk `p.reverse` corresponds to `reverseDartVec (pathDartVec hTG p)` on dart
indicator vectors. -/
@[simp] theorem pathDartVec_reverse {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {T : Finset (Sym2 V)} (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet) {u v : V}
    (p : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk u v) :
    pathDartVec hTG p.reverse = reverseDartVec (pathDartVec hTG p) := by
  ext a
  rw [reverseDartVec_apply, pathDartVec_apply, pathDartVec_apply,
    ← SimpleGraph.Walk.reverse_mapLe]
  exact ite_congr (propext SimpleGraph.Walk.mem_darts_reverse) (fun _ ↦ rfl) (fun _ ↦ rfl)

end PathDartIndicator

/-! ### Main Combinatorial Equivalence and MST Hop-Bound Characterization -/

section CombinatorialEquivalence

private lemma flow_eq_on_tree_of_conservation_activation {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (Sym2 V)}
    (hT : G.IsSpanningTree (T : Set (Sym2 V))) {u v : V}
    {yf₁ yf₂ : EuclideanSpace ℝ G.Dart}
    (hcons₁ : ∀ i : V, dartInflowMinusOutflow G yf₁ i =
      (if i = v then (1 : ℝ) else 0) - (if i = u then 1 else 0))
    (hcons₂ : ∀ i : V, dartInflowMinusOutflow G yf₂ i =
      (if i = v then (1 : ℝ) else 0) - (if i = u then 1 else 0))
    (hact₁ : ∀ (a : G.Dart) (e : G.edgeFinset),
      e.1 = a.edge → yf₁ a + yf₁ a.symm ≤ spanningTreeVec G T e)
    (hact₂ : ∀ (a : G.Dart) (e : G.edgeFinset),
      e.1 = a.edge → yf₂ a + yf₂ a.symm ≤ spanningTreeVec G T e)
    (h01₁ : ∀ a : G.Dart, yf₁ a = 0 ∨ yf₁ a = 1)
    (h01₂ : ∀ a : G.Dart, yf₂ a = 0 ∨ yf₂ a = 1) :
    yf₁ = yf₂ := by
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (T : Set (Sym2 V))
  have hH_tree : H.IsTree := hT.2
  have hH_edge : H.edgeSet = (T : Set (Sym2 V)) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left.mpr
      (Set.disjoint_left.mpr fun _ he ↦ G.not_isDiag_of_mem_edgeSet (hT.1 he))]
  have h0_of_notMem : ∀ (yf : EuclideanSpace ℝ G.Dart),
      (∀ (a : G.Dart) (e : G.edgeFinset),
        e.1 = a.edge → yf a + yf a.symm ≤ spanningTreeVec G T e) →
      (∀ a : G.Dart, yf a = 0 ∨ yf a = 1) →
      ∀ a : G.Dart, a.edge ∉ T → yf a = 0 := fun yf hact h01 a haT ↦ by
    have hle := hact a ⟨a.edge, SimpleGraph.mem_edgeFinset.mpr a.edge_mem⟩ rfl
    rw [spanningTreeVec_apply, ite_eq_right haT] at hle
    have hn1 : 0 ≤ yf a := by rcases h01 a with h | h <;> linarith
    have hn2 : 0 ≤ yf a.symm := by rcases h01 a.symm with h | h <;> linarith
    linarith
  ext a₀
  by_cases haT : a₀.edge ∈ T
  · have hadjH : H.Adj a₀.fst a₀.snd := by
      rw [← H.mem_edgeSet, SimpleGraph.Dart.sym2Mk_fst_snd, hH_edge]
      exact haT
    have hbr : H.IsBridge s(a₀.fst, a₀.snd) :=
      SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hH_tree.isAcyclic hadjH
    let S : Finset V := H.edgeSide a₀.fst a₀.snd
    have hfst_S : a₀.fst ∈ S := H.self_mem_edgeSide a₀.fst a₀.snd
    have hsnd_notS : a₀.snd ∉ S := hbr.notMem_edgeSide
    have hcut_val : ∀ (yf : EuclideanSpace ℝ G.Dart),
        (∀ i : V, dartInflowMinusOutflow G yf i =
          (if i = v then (1 : ℝ) else 0) - (if i = u then 1 else 0)) →
        (∀ a : G.Dart, a.edge ∉ T → yf a = 0) →
        yf a₀.symm - yf a₀ = ∑ i ∈ S, ((if i = v then (1 : ℝ) else 0) -
          (if i = u then 1 else 0)) := fun yf hcons hzero ↦ by
      have hsumS : ∑ i ∈ S, dartInflowMinusOutflow G yf i =
          ∑ i ∈ S, ((if i = v then (1 : ℝ) else 0) - (if i = u then 1 else 0)) :=
        Finset.sum_congr rfl fun i _ ↦ hcons i
      rw [sum_subset_dartInflowMinusOutflow_eq_cut] at hsumS
      have hin : (∑ d : G.Dart, if d.fst ∉ S ∧ d.snd ∈ S then yf d else 0) = yf a₀.symm := by
        have hterm : ∀ d : G.Dart, (if d.fst ∉ S ∧ d.snd ∈ S then yf d else 0) =
            if d = a₀.symm then yf a₀.symm else 0 := fun d ↦ by
          by_cases hd : d = a₀.symm
          · subst hd
            simp [hsnd_notS, hfst_S]
          · rw [ite_eq_right hd]
            by_cases hcross : d.fst ∉ S ∧ d.snd ∈ S
            · rw [ite_eq_left hcross]
              by_cases hdT : d.edge ∈ T
              · have hadj_d : H.Adj d.fst d.snd := by
                  rw [← H.mem_edgeSet, SimpleGraph.Dart.sym2Mk_fst_snd, hH_edge]
                  exact hdT
                have heq_edge : s(d.fst, d.snd) = s(a₀.fst, a₀.snd) := by
                  by_contra hne
                  exact hcross.1 ((hadj_d.mem_edgeSide_iff hne).mpr hcross.2)
                rcases (SimpleGraph.dart_edge_eq_iff d a₀).mp heq_edge with rfl | rfl
                · exact (hcross.1 hfst_S).elim
                · exact (hd rfl).elim
              · exact hzero d hdT
            · exact ite_eq_right hcross
        simp_rw [hterm]
        simp [Finset.sum_ite_eq']
      have hout : (∑ d : G.Dart, if d.fst ∈ S ∧ d.snd ∉ S then yf d else 0) = yf a₀ := by
        have hterm : ∀ d : G.Dart, (if d.fst ∈ S ∧ d.snd ∉ S then yf d else 0) =
            if d = a₀ then yf a₀ else 0 := fun d ↦ by
          by_cases hd : d = a₀
          · subst hd
            simp [hfst_S, hsnd_notS]
          · rw [ite_eq_right hd]
            by_cases hcross : d.fst ∈ S ∧ d.snd ∉ S
            · rw [ite_eq_left hcross]
              by_cases hdT : d.edge ∈ T
              · have hadj_d : H.Adj d.fst d.snd := by
                  rw [← H.mem_edgeSet, SimpleGraph.Dart.sym2Mk_fst_snd, hH_edge]
                  exact hdT
                have heq_edge : s(d.fst, d.snd) = s(a₀.fst, a₀.snd) := by
                  by_contra hne
                  exact hcross.2 ((hadj_d.mem_edgeSide_iff hne).mp hcross.1)
                rcases (SimpleGraph.dart_edge_eq_iff d a₀).mp heq_edge with rfl | rfl
                · exact (hd rfl).elim
                · exact (hsnd_notS hcross.1).elim
              · exact hzero d hdT
            · exact ite_eq_right hcross
        simp_rw [hterm]
        simp [Finset.sum_ite_eq']
      rw [hin, hout] at hsumS
      exact hsumS
    have hdiff_eq : yf₁ a₀.symm - yf₁ a₀ = yf₂ a₀.symm - yf₂ a₀ :=
      (hcut_val yf₁ hcons₁ (h0_of_notMem yf₁ hact₁ h01₁)).trans
        (hcut_val yf₂ hcons₂ (h0_of_notMem yf₂ hact₂ h01₂)).symm
    have hle₁ : yf₁ a₀ + yf₁ a₀.symm ≤ 1 := by
      have h := hact₁ a₀ ⟨a₀.edge, SimpleGraph.mem_edgeFinset.mpr a₀.edge_mem⟩ rfl
      simpa [spanningTreeVec_apply, haT] using h
    have hle₂ : yf₂ a₀ + yf₂ a₀.symm ≤ 1 := by
      have h := hact₂ a₀ ⟨a₀.edge, SimpleGraph.mem_edgeFinset.mpr a₀.edge_mem⟩ rfl
      simpa [spanningTreeVec_apply, haT] using h
    rcases h01₁ a₀ with h1a | h1a <;> rcases h01₁ a₀.symm with h1s | h1s <;>
      rcases h01₂ a₀ with h2a | h2a <;> rcases h01₂ a₀.symm with h2s | h2s <;>
      linarith
  · rw [h0_of_notMem yf₁ hact₁ h01₁ a₀ haT, h0_of_notMem yf₂ hact₂ h01₂ a₀ haT]

/-- **Main Combinatorial Equivalence for `(eq:MCF)`**: a binary pair `(y, z)` satisfies
`IsMcfFeasible G O D d y z` if and only if `z = spanningTreeVec G T` for a spanning tree `T` of
`G` and, for every commodity `f : F`, `y f = pathDartVec hT.1 p` for a simple path `p` from `D f`
to `O f` in `SimpleGraph.fromEdgeSet T` of hop length `p.length ≤ d`. -/
theorem isMcfFeasible_iff_spanningTree_hopBounded {V F : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (O D : F → V) (d : ℕ)
    (y : F → EuclideanSpace ℝ G.Dart) (z : EuclideanSpace ℝ G.edgeFinset) :
    IsMcfFeasible G O D d y z ↔
      ∃ (T : Finset (Sym2 V)) (hT : G.IsSpanningTree (T : Set (Sym2 V))),
        z = spanningTreeVec G T ∧
        ∀ f : F, ∃ p : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk (D f) (O f),
          p.IsPath ∧ p.length ≤ d ∧ y f = pathDartVec hT.1 p := by
  constructor
  · rintro ⟨hsub, hcons, hact, hhop, hy01, hz01⟩
    obtain ⟨T, hT, rfl⟩ := (satisfiesSubtourElimination_zero_one_iff hz01).mp hsub
    refine ⟨T, hT, rfl, fun f ↦ ?_⟩
    obtain ⟨p, hp, -⟩ := hT.2.existsUnique_path (D f) (O f)
    have hy_eq : y f = pathDartVec hT.1 p :=
      flow_eq_on_tree_of_conservation_activation hT
        (fun i ↦ by rw [hcons f i, mcfDemandRhs_def])
        (fun i ↦ by rw [dartInflowMinusOutflow_pathDartVec O D f hT.1 hp i, mcfDemandRhs_def])
        (hact f)
        (pathDartVec_add_symm_le_spanningTreeVec hT.1 hp)
        (hy01 f)
        (pathDartVec_zero_or_one hT.1 p)
    have hlen_real : (p.length : ℝ) ≤ (d : ℝ) := by
      rw [← sum_pathDartVec_eq_length hT.1 hp, ← hy_eq]
      exact hhop f
    exact ⟨p, hp, Nat.cast_le.mp hlen_real, hy_eq⟩
  · rintro ⟨T, hT, rfl, hpaths⟩
    refine ⟨satisfiesSubtourElimination_of_mem_spanningTreeIndicatorSet ⟨T, hT, rfl⟩,
      fun f i ↦ ?_, fun f a e hea ↦ ?_, fun f ↦ ?_, fun f a ↦ ?_,
      spanningTreeVec_zero_or_one G T⟩
    · obtain ⟨p, hp, -, hyf⟩ := hpaths f
      rw [hyf]
      exact dartInflowMinusOutflow_pathDartVec O D f hT.1 hp i
    · obtain ⟨p, hp, -, hyf⟩ := hpaths f
      rw [hyf]
      exact pathDartVec_add_symm_le_spanningTreeVec hT.1 hp a e hea
    · obtain ⟨p, hp, hlen, hyf⟩ := hpaths f
      rw [hyf, sum_pathDartVec_eq_length hT.1 hp]
      exact_mod_cast hlen
    · obtain ⟨p, -, -, hyf⟩ := hpaths f
      rw [hyf]
      exact pathDartVec_zero_or_one hT.1 p a

private lemma isTree_length_eq_dist_of_isPath {V : Type*} {H : SimpleGraph V} (hH : H.IsTree)
    {u v : V} {p : H.Walk u v} (hp : p.IsPath) :
    p.length = H.dist u v := by
  obtain ⟨q, hq, hq_len⟩ := hH.connected.exists_path_of_dist u v
  have hpq : p = q := Subtype.ext_iff.mp ((hH.isAcyclic.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hq⟩)
  rw [hpq, hq_len]

/-- **Tree-Metric Projection Equivalence**: an edge-selection vector `z` admits a commodity flow
`y` satisfying `(eq:MCF)` if and only if `z = spanningTreeVec G T` for a spanning tree `T` of `G`
in which the tree graph distance `(SimpleGraph.fromEdgeSet T).dist (O f) (D f) ≤ d` for every
commodity `f : F`. -/
theorem isMcfFeasible_iff_spanningTree_dist_le {V F : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (O D : F → V) (d : ℕ)
    (z : EuclideanSpace ℝ G.edgeFinset) :
    (∃ y : F → EuclideanSpace ℝ G.Dart, IsMcfFeasible G O D d y z) ↔
      ∃ T : Finset (Sym2 V), G.IsSpanningTree (T : Set (Sym2 V)) ∧ z = spanningTreeVec G T ∧
        ∀ f : F, (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).dist (O f) (D f) ≤ d := by
  constructor
  · rintro ⟨y, hyz⟩
    obtain ⟨T, hT, rfl, hpaths⟩ :=
      (isMcfFeasible_iff_spanningTree_hopBounded G O D d y z).mp hyz
    refine ⟨T, hT, rfl, fun f ↦ ?_⟩
    obtain ⟨p, hp, hlen, -⟩ := hpaths f
    rw [SimpleGraph.dist_comm, ← isTree_length_eq_dist_of_isPath hT.2 hp]
    exact hlen
  · rintro ⟨T, hT, rfl, hdist⟩
    have hex : ∀ f : F, ∃ p : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk (D f) (O f),
        p.IsPath ∧ p.length ≤ d := fun f ↦ by
      obtain ⟨p, hp, -⟩ := hT.2.existsUnique_path (D f) (O f)
      refine ⟨p, hp, ?_⟩
      rw [isTree_length_eq_dist_of_isPath hT.2 hp, SimpleGraph.dist_comm]
      exact hdist f
    choose p hp hlen using hex
    refine ⟨fun f ↦ pathDartVec hT.1 (p f),
      (isMcfFeasible_iff_spanningTree_hopBounded G O D d _ _).mpr
        ⟨T, hT, rfl, fun f ↦ ⟨p f, hp f, hlen f, rfl⟩⟩⟩

/-- **Global Optimality Equivalence for `(eq:MCF)`**: a feasible pair `(y, z)` minimizes
`mcfObjective G c` over `mcfFeasibleSet G O D d` if and only if `z = spanningTreeVec G T` for a
minimum-cost hop-bounded spanning tree `T` (among all spanning trees of `G` routing every commodity
within `d` hops). -/
theorem isMinOn_mcfObjective_mcfFeasibleSet_iff {V F : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (O D : F → V) (d : ℕ)
    (c : EuclideanSpace ℝ G.edgeFinset)
    {y : F → EuclideanSpace ℝ G.Dart} {z : EuclideanSpace ℝ G.edgeFinset}
    (hyz : (y, z) ∈ mcfFeasibleSet G O D d) :
    IsMinOn (fun p ↦ mcfObjective G c p.2) (mcfFeasibleSet G O D d) (y, z) ↔
      ∃ T : Finset (Sym2 V), G.IsSpanningTree (T : Set (Sym2 V)) ∧ z = spanningTreeVec G T ∧
        (∀ f : F, (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).dist (O f) (D f) ≤ d) ∧
        ∀ T' : Finset (Sym2 V), G.IsSpanningTree (T' : Set (Sym2 V)) →
          (∀ f : F, (SimpleGraph.fromEdgeSet (T' : Set (Sym2 V))).dist (O f) (D f) ≤ d) →
          ∑ e ∈ T, (if he : e ∈ G.edgeFinset then c ⟨e, he⟩ else 0) ≤
            ∑ e ∈ T', (if he : e ∈ G.edgeFinset then c ⟨e, he⟩ else 0) := by
  obtain ⟨T, hT, rfl, hdist⟩ :=
    (isMcfFeasible_iff_spanningTree_dist_le G O D d z).mp ⟨y, hyz⟩
  rw [isMinOn_iff]
  constructor
  · intro hmin
    refine ⟨T, hT, rfl, hdist, fun T' hT' hdist' ↦ ?_⟩
    obtain ⟨y', hy'⟩ :=
      (isMcfFeasible_iff_spanningTree_dist_le G O D d (spanningTreeVec G T')).mpr
        ⟨T', hT', rfl, hdist'⟩
    have hle := hmin (y', spanningTreeVec G T') hy'
    simpa only [mcfObjective_spanningTreeVec G c hT.1,
      mcfObjective_spanningTreeVec G c hT'.1] using hle
  · rintro ⟨T₁, _, heqT, -, hopt⟩ ⟨y', z'⟩ hyz'
    have hTT₁ : T = T₁ := spanningTreeVec_injOn_isSpanningTree G hT ‹_› heqT
    subst hTT₁
    obtain ⟨T', hT', rfl, hdist'⟩ :=
      (isMcfFeasible_iff_spanningTree_dist_le G O D d z').mp ⟨y', hyz'⟩
    rw [mcfObjective_spanningTreeVec G c hT.1, mcfObjective_spanningTreeVec G c hT'.1]
    exact hopt T' hT' hdist'

end CombinatorialEquivalence

/-! ### Non-Vacuity Witness on `K_3` Separating Unconstrained MST from Hop-Constrained MCF -/

section Witness

/-- Non-vacuity and hop-separation witness on `⊤ : SimpleGraph (Fin 3)` (`K_3`) with hop bound
`d = 1` and single commodity `(O, D) = (0, 2)`: the unconstrained minimum spanning tree
`SimpleGraph.optSpanningTreeFinThree = {s(0, 1), s(1, 2)}` has strictly smaller cost (`3 < 5`)
under `SimpleGraph.triangleEdgeCost`, yet is infeasible for `d = 1` (tree distance `2 > 1`),
whereas the star spanning tree `SimpleGraph.suboptSpanningTreeFinThree = {s(0, 1), s(0, 2)}`
admits a feasible `{0, 1}` flow and achieves the global optimum of `(eq:MCF)`. -/
theorem exists_fin_three_hop_mcf_witness :
    ∃ (y_star : Unit → EuclideanSpace ℝ (⊤ : SimpleGraph (Fin 3)).Dart),
      let G : SimpleGraph (Fin 3) := ⊤
      let O : Unit → Fin 3 := fun _ ↦ 0
      let D : Unit → Fin 3 := fun _ ↦ 2
      let w : Sym2 (Fin 3) → ℝ := fun e ↦ (SimpleGraph.triangleEdgeCost e : ℝ)
      let c : EuclideanSpace ℝ G.edgeFinset := edgeWeightVec G w
      G.IsSpanningTree (SimpleGraph.suboptSpanningTreeFinThree : Set (Sym2 (Fin 3))) ∧
      IsMcfFeasible G O D 1 y_star (spanningTreeVec G SimpleGraph.suboptSpanningTreeFinThree) ∧
      IsMinOn (fun p ↦ mcfObjective G c p.2) (mcfFeasibleSet G O D 1)
        (y_star, spanningTreeVec G SimpleGraph.suboptSpanningTreeFinThree) ∧
      (¬ ∃ y : Unit → EuclideanSpace ℝ G.Dart,
        IsMcfFeasible G O D 1 y (spanningTreeVec G SimpleGraph.optSpanningTreeFinThree)) ∧
      mcfObjective G c (spanningTreeVec G SimpleGraph.optSpanningTreeFinThree) <
        mcfObjective G c (spanningTreeVec G SimpleGraph.suboptSpanningTreeFinThree) := by
  let G : SimpleGraph (Fin 3) := ⊤
  let O : Unit → Fin 3 := fun _ ↦ 0
  let D : Unit → Fin 3 := fun _ ↦ 2
  let w : Sym2 (Fin 3) → ℝ := fun e ↦ (SimpleGraph.triangleEdgeCost e : ℝ)
  let c : EuclideanSpace ℝ G.edgeFinset := edgeWeightVec G w
  have hT_star : G.IsSpanningTree (SimpleGraph.suboptSpanningTreeFinThree : Set (Sym2 (Fin 3))) :=
    SimpleGraph.isSpanningTree_suboptSpanningTreeFinThree
  have hT_opt : G.IsSpanningTree (SimpleGraph.optSpanningTreeFinThree : Set (Sym2 (Fin 3))) :=
    SimpleGraph.isSpanningTree_optSpanningTreeFinThree
  have hadj_star : (SimpleGraph.fromEdgeSet
      (SimpleGraph.suboptSpanningTreeFinThree : Set (Sym2 (Fin 3)))).Adj 2 0 := by
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨by simp [Sym2.eq_swap], by decide⟩
  let p_star : (SimpleGraph.fromEdgeSet
      (SimpleGraph.suboptSpanningTreeFinThree : Set (Sym2 (Fin 3)))).Walk 2 0 := hadj_star.toWalk
  let y_star : Unit → EuclideanSpace ℝ G.Dart := fun _ ↦ pathDartVec hT_star.1 p_star
  have hfeas_star : IsMcfFeasible G O D 1 y_star
      (spanningTreeVec G SimpleGraph.suboptSpanningTreeFinThree) :=
    (isMcfFeasible_iff_spanningTree_hopBounded G O D 1 y_star _).mpr
      ⟨SimpleGraph.suboptSpanningTreeFinThree, hT_star, rfl, fun _ ↦
        ⟨p_star, SimpleGraph.Walk.IsPath.of_adj hadj_star, by simp [p_star], rfl⟩⟩
  have hnot_feas_opt : ¬ ∃ y : Unit → EuclideanSpace ℝ G.Dart,
      IsMcfFeasible G O D 1 y (spanningTreeVec G SimpleGraph.optSpanningTreeFinThree) := by
    rintro ⟨y, hy⟩
    obtain ⟨T', hT', heq, hdist⟩ := (isMcfFeasible_iff_spanningTree_dist_le G O D 1 _).mp ⟨y, hy⟩
    have hTT' : T' = SimpleGraph.optSpanningTreeFinThree :=
      spanningTreeVec_injOn_isSpanningTree G hT' hT_opt heq.symm
    subst hTT'
    have hd1 : (SimpleGraph.fromEdgeSet
        (SimpleGraph.optSpanningTreeFinThree : Set (Sym2 (Fin 3)))).dist 0 2 ≤ 1 := hdist ()
    have hnadj_02 : ¬ (SimpleGraph.fromEdgeSet
        (SimpleGraph.optSpanningTreeFinThree : Set (Sym2 (Fin 3)))).Adj 0 2 := by
      rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, SimpleGraph.mem_optSpanningTreeFinThree_iff]
      decide
    have hgt1 := hT_opt.2.connected.one_lt_dist_of_ne_of_not_adj (by decide : (0 : Fin 3) ≠ 2)
      hnadj_02
    omega
  have hcost_star : mcfObjective G c
      (spanningTreeVec G SimpleGraph.suboptSpanningTreeFinThree) = 5 := by
    rw [mcfObjective_edgeWeightVec_spanningTreeVec G w hT_star.1,
      SimpleGraph.suboptSpanningTreeFinThree_def, Finset.sum_pair (by decide)]
    norm_num [w, SimpleGraph.triangleEdgeCost_apply]
  have hcost_opt : mcfObjective G c
      (spanningTreeVec G SimpleGraph.optSpanningTreeFinThree) = 3 := by
    rw [mcfObjective_edgeWeightVec_spanningTreeVec G w hT_opt.1,
      SimpleGraph.optSpanningTreeFinThree_def, Finset.sum_pair (by decide)]
    norm_num [w, SimpleGraph.triangleEdgeCost_apply]
  have hmin_star : IsMinOn (fun p ↦ mcfObjective G c p.2) (mcfFeasibleSet G O D 1)
      (y_star, spanningTreeVec G SimpleGraph.suboptSpanningTreeFinThree) := by
    refine (isMinOn_mcfObjective_mcfFeasibleSet_iff G O D 1 c
      (y := y_star) (z := spanningTreeVec G SimpleGraph.suboptSpanningTreeFinThree)
      hfeas_star).mpr ⟨SimpleGraph.suboptSpanningTreeFinThree, hT_star, rfl, fun _ ↦ ?_,
        fun T' hT' hdist' ↦ ?_⟩
    · rw [SimpleGraph.dist_comm, ← isTree_length_eq_dist_of_isPath hT_star.2
        (SimpleGraph.Walk.IsPath.of_adj hadj_star)]
      simp
    · have hadj_T' : (SimpleGraph.fromEdgeSet (T' : Set (Sym2 (Fin 3)))).Adj 0 2 := by
        by_contra hnadj
        have hgt := hT'.2.connected.one_lt_dist_of_ne_of_not_adj (by decide : (0 : Fin 3) ≠ 2) hnadj
        have hle : (SimpleGraph.fromEdgeSet (T' : Set (Sym2 (Fin 3)))).dist 0 2 ≤ 1 := hdist' ()
        omega
      have h02_mem : s(0, 2) ∈ T' := by
        rw [SimpleGraph.fromEdgeSet_adj] at hadj_T'
        exact Finset.mem_coe.mp hadj_T'.1
      have hT'_card : T'.card = 2 := by
        have hc := hT'.card_add_one
        rw [Fintype.card_fin] at hc
        omega
      obtain ⟨e₂, he₂_mem, he₂_ne⟩ : ∃ e₂ ∈ T', e₂ ≠ s(0, 2) := by
        have hcard_er : (T'.erase s(0, 2)).card = 1 := by
          rw [Finset.card_erase_of_mem h02_mem, hT'_card]
        obtain ⟨e₂, he₂⟩ := Finset.card_eq_one.mp hcard_er
        have hm : e₂ ∈ T'.erase s(0, 2) := he₂ ▸ Finset.mem_singleton_self e₂
        exact ⟨e₂, Finset.mem_of_mem_erase hm, Finset.ne_of_mem_erase hm⟩
      have hT'_eq : T' = {s(0, 2), e₂} := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_ |>.symm
        · exact Finset.insert_subset_iff.mpr ⟨h02_mem, Finset.singleton_subset_iff.mpr he₂_mem⟩
        · rw [Finset.card_pair he₂_ne.symm, hT'_card]
      have hsum_lhs : ∑ e ∈ SimpleGraph.suboptSpanningTreeFinThree,
          (if he : e ∈ G.edgeFinset then c ⟨e, he⟩ else 0) = 5 := by
        rw [← mcfObjective_spanningTreeVec G c hT_star.1, hcost_star]
      have hsum_rhs : ∑ e ∈ T', (if he : e ∈ G.edgeFinset then c ⟨e, he⟩ else 0) =
          w s(0, 2) + w e₂ := by
        rw [← mcfObjective_spanningTreeVec G c hT'.1,
          mcfObjective_edgeWeightVec_spanningTreeVec G w hT'.1, hT'_eq,
          Finset.sum_pair he₂_ne.symm]
      have hw02 : w s(0, 2) = 4 := by norm_num [w, SimpleGraph.triangleEdgeCost_apply]
      have hwe₂ : 1 ≤ w e₂ := by
        have he₂G : e₂ ∈ G.edgeSet := hT'.1 he₂_mem
        rcases Sym2.mk_surjective e₂ with ⟨⟨u, v⟩, rfl⟩
        have huv : u ≠ v := G.ne_of_adj (G.mem_edgeSet.mp he₂G)
        fin_cases u <;> fin_cases v <;>
          first | exact (huv rfl).elim | exact (he₂_ne rfl).elim |
            exact (he₂_ne Sym2.eq_swap).elim | norm_num [w, SimpleGraph.triangleEdgeCost_apply]
      rw [hsum_lhs, hsum_rhs, hw02]
      linarith
  refine ⟨y_star, hT_star, hfeas_star, hmin_star, hnot_feas_opt, ?_⟩
  rw [hcost_opt, hcost_star]
  norm_num

end Witness

end Papers.arxiv_2508_11078

end
