module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Veronica Phan, "A simple proof that the edge density of Fon-der-Flaass (3,4)-graph is >=
(7/16)(1-o(1))", arXiv:2507.17666v1 (2025-07-23), https://arxiv.org/abs/2507.17666v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2507_17666/README.md. -/

public import PaperLib.Combinatorics.Hypergraph.FonDerFlaass
public import PaperLib.Combinatorics.Hypergraph.Lagrangian
public import PaperLib.Combinatorics.Domination.Contraction

/-!
# Fon-der-Flaass `(3, 4)`-Graphs, Complement Hypergraphs, and Lagrangians (`arXiv:2507.17666`)

Core definitions and APIs for `arXiv:2507.17666`, recalling canonical `PaperLib` and `TauCeti`
declarations (`IsThreeFourGraph`, `directedC4`, `fdfHypergraph`, `complFdfHypergraph`,
`isThreeFourGraph_fdfHypergraph`, `deleteVertex`, `inducedEdgeCount`) and defining `bfHypergraph`
(`BF(G)`), `bfLagrangian` (`L_{BF}(G)`), and `cfLagrangian` (`L_{CF}(Γ)`).

## Formalization Notes
- In `main.tex` (Sections 1–2), "at most $1$ vertices" / "at least
  $2$ vertices" for `3`-vertex induced subgraphs mean `≤ 1` / `≥ 2` edges (`inducedEdgeCount`).
- "Simple directed graph" means an oriented digraph (`Digraph.IsOriented`), and
  `directedC4`-freeness is placed on `isThreeFourGraph_fdfHypergraph`.
-/

public section

open Finset

namespace Papers.arxiv_2507_17666

variable {V : Type*}

section CanonicalRecalls

/-- A `3`-uniform hypergraph `H` is a `(3, 4)`-graph if it has no strong independent `4`-set. -/
public abbrev IsThreeFourGraph (H : TauCeti.UniformHypergraph 3 V) : Prop := H.IsThreeFourGraph
/-- The directed `4`-cycle `0 → 1 → 2 → 3 → 0` on `Fin 4`. -/
public abbrev directedC4 : Digraph (Fin 4) := PaperLib.Digraph.directedCycleFour
/-- Adjacency characterization for `directedC4`. -/
lemma directedC4_adj (i j : Fin 4) : directedC4.Adj i j ↔ (i.val + 1) % 4 = j.val :=
  PaperLib.Digraph.directedCycleFour_adj i j
/-- The Fon-der-Flaass `3`-uniform hypergraph `F(Γ)` on finite `V`. -/
public noncomputable abbrev fdfHypergraph [Fintype V] (Γ : Digraph V) :
    TauCeti.UniformHypergraph 3 V := Γ.fdfHypergraph
/-- The complement Fon-der-Flaass `3`-uniform hypergraph `CF(Γ)` on finite `V`. -/
public noncomputable abbrev complFdfHypergraph [Fintype V] (Γ : Digraph V) :
    TauCeti.UniformHypergraph 3 V := Γ.complFdfHypergraph
/-- Hypergraph complementation `edgeCompl` takes `fdfHypergraph Γ` to `complFdfHypergraph Γ`. -/
lemma compl_fdfHypergraph_eq [Fintype V] [DecidableEq V] (Γ : Digraph V) :
    (fdfHypergraph Γ).edgeCompl = complFdfHypergraph Γ := Γ.compl_fdfHypergraph_eq
/-- Hypergraph complementation `edgeCompl` takes `complFdfHypergraph Γ` to `fdfHypergraph Γ`. -/
lemma compl_complFdfHypergraph_eq [Fintype V] [DecidableEq V] (Γ : Digraph V) :
    (complFdfHypergraph Γ).edgeCompl = fdfHypergraph Γ := Γ.compl_complFdfHypergraph_eq
/-- Partition of `3`-element subsets between `fdfHypergraph Γ` and `complFdfHypergraph Γ`. -/
lemma card_edges_fdfHypergraph_add_complFdfHypergraph [Fintype V] (Γ : Digraph V) :
    #(fdfHypergraph Γ).edges + #(complFdfHypergraph Γ).edges = (Fintype.card V).choose 3 :=
  Γ.card_edges_fdfHypergraph_add_complFdfHypergraph
/-- Every oriented `directedC4`-free digraph `Γ` produces a `(3, 4)`-graph `fdfHypergraph Γ`. -/
theorem isThreeFourGraph_fdfHypergraph [Fintype V] {Γ : Digraph V} (hΓ : Γ.IsOriented)
    (hC4 : IsEmpty (directedC4.Embedding Γ)) : IsThreeFourGraph (fdfHypergraph Γ) :=
  Γ.isThreeFourGraph_fdfHypergraph hΓ hC4
/-- Deleting vertex `b` from `G` yields the induced subgraph `G - b` on `{v : V // v ≠ b}`. -/
public abbrev deleteVertex (G : SimpleGraph V) (b : V) : SimpleGraph {v : V // v ≠ b} :=
  G.deleteVertex b
/-- The number of undirected edges of `G` with both endpoints in `S`. -/
public abbrev inducedEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  TauCeti.inducedEdgeCount G S

end CanonicalRecalls

section InducedEdgeCount

/-- On any `3`-element vertex finset `S`, the complete simple graph induces `3` edges. -/
lemma inducedEdgeCount_top_of_card_three [DecidableRel (⊤ : SimpleGraph V).Adj]
    {S : Finset V} (hS : #S = 3) : inducedEdgeCount (⊤ : SimpleGraph V) S = 3 := by
  change TauCeti.inducedEdgeCount (⊤ : SimpleGraph V) S = 3
  rw [TauCeti.inducedEdgeCount_def]
  have hind : (⊤ : SimpleGraph V).induce (S : Set V) = (⊤ : SimpleGraph S) :=
    SimpleGraph.induce_top (S : Set V)
  classical
  have hedge : ((⊤ : SimpleGraph V).induce (S : Set V)).edgeFinset =
      (⊤ : SimpleGraph S).edgeFinset := by ext e; simp [hind]
  rw [hedge, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  simp [hS]

private lemma inducedEdgeCount_triple_eq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    inducedEdgeCount G {a, b, c} =
      (if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) +
        (if G.Adj b c then 1 else 0) := by
  change TauCeti.inducedEdgeCount G {a, b, c} = _
  have h2 := TauCeti.two_mul_inducedEdgeCount G {a, b, c}
  have hsum : ∑ u ∈ ({a, b, c} : Finset V), (({a, b, c} : Finset V).filter (G.Adj u)).card =
      2 * ((if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) +
        (if G.Adj b c then 1 else 0)) := by
    rw [sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton,
      filter_insert, ite_eq_right (G.loopless.irrefl a), filter_insert, filter_singleton,
      filter_insert, filter_insert, ite_eq_right (G.loopless.irrefl b), filter_singleton,
      filter_insert, filter_insert, filter_singleton, ite_eq_right (G.loopless.irrefl c)]
    by_cases h1 : G.Adj a b <;> by_cases h2' : G.Adj a c <;> by_cases h3 : G.Adj b c <;>
      simp [h1, h2', h3, hab, hac, hbc, G.adj_comm]
  omega

/-- A `3`-element finset `S` spans `≥ 2` edges in `G` iff some vertex in `S` is adjacent to both
others. -/
lemma two_le_inducedEdgeCount_iff_three {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hS : #S = 3) :
    2 ≤ inducedEdgeCount G S ↔
      ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ G.Adj x y ∧ G.Adj x z := by
  classical
  rcases card_eq_three.mp hS with ⟨a, b, c, hab, hac, hbc, rfl⟩
  rw [inducedEdgeCount_triple_eq G hab hac hbc]
  constructor
  · intro hle
    by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj a c <;> by_cases h3 : G.Adj b c
    · exact ⟨a, by simp, b, by simp, c, by simp, hab, hbc, hac, h1, h2⟩
    · exact ⟨a, by simp, b, by simp, c, by simp, hab, hbc, hac, h1, h2⟩
    · exact ⟨b, by simp, a, by simp, c, by simp, hab.symm, hac, hbc, h1.symm, h3⟩
    · simp [h1, h2, h3] at hle
    · exact ⟨c, by simp, a, by simp, b, by simp, hac.symm, hab, hbc.symm, h2.symm, h3.symm⟩
    all_goals simp [h1, h2, h3] at hle
  · rintro ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, hadj1, hadj2⟩
    simp only [mem_insert, mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | exact absurd rfl hyz | exact absurd rfl hxz |
        (split_ifs <;> simp_all [G.adj_comm])

end InducedEdgeCount

section BFHypergraph

/-- The `3`-uniform hypergraph `BF(G)` of `3`-subsets of `V` spanning `≥ 2` edges in `G`. -/
noncomputable def bfHypergraph [Fintype V] (G : SimpleGraph V) :
    TauCeti.UniformHypergraph 3 V :=
  let _ := Classical.decRel G.Adj
  ⟨(univ.powersetCard 3).filter fun e ↦ 2 ≤ inducedEdgeCount G e,
    fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩

/-- Definitional unfolding of `bfHypergraph`. -/
lemma bfHypergraph_def [Fintype V] (G : SimpleGraph V) :
    bfHypergraph G = let _ := Classical.decRel G.Adj
      ⟨(univ.powersetCard 3).filter fun e ↦ 2 ≤ inducedEdgeCount G e,
        fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- Membership characterization for hyperedges of `bfHypergraph G`. -/
@[simp, grind =] lemma mem_bfHypergraph_edges_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {e : Finset V} :
    e ∈ (bfHypergraph G).edges ↔ #e = 3 ∧ 2 ≤ inducedEdgeCount G e := by
  classical
  change e ∈ (univ.powersetCard 3).filter _ ↔ _
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  convert Iff.rfl

/-- `BF(⊤)` is the complete `3`-uniform hypergraph. -/
@[simp] lemma bfHypergraph_top [Fintype V] :
    bfHypergraph (⊤ : SimpleGraph V) = TauCeti.UniformHypergraph.complete 3 V := by
  classical
  ext e
  simp only [mem_bfHypergraph_edges_iff, TauCeti.UniformHypergraph.mem_edges_complete]
  exact ⟨And.left, fun h ↦ ⟨h, by rw [inducedEdgeCount_top_of_card_three h]; decide⟩⟩

end BFHypergraph

section Lagrangians

/-- The Lagrangian `L_{BF}(G)` evaluated on vertex weights `w : V → ℝ`. -/
noncomputable def bfLagrangian [Fintype V] (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  let _ := Classical.decRel G.Adj
  (bfHypergraph G).lagrangianPoly w + ((1 : ℝ) / 2) * ∑ e ∈ G.edgeFinset,
    e.lift ⟨fun x y ↦ (w x) ^ 2 * w y + w x * (w y) ^ 2, fun _ _ ↦ by ring⟩ -
    ((1 : ℝ) / 2) * (∑ e ∈ G.edgeFinset, e.lift ⟨fun x y ↦ w x * w y, fun _ _ ↦ mul_comm _ _⟩) ^ 2

/-- Definitional unfolding of `bfLagrangian`. -/
lemma bfLagrangian_def [Fintype V] (G : SimpleGraph V) (w : V → ℝ) :
    bfLagrangian G w = let _ := Classical.decRel G.Adj
      (bfHypergraph G).lagrangianPoly w + ((1 : ℝ) / 2) * ∑ e ∈ G.edgeFinset,
        e.lift ⟨fun x y ↦ (w x) ^ 2 * w y + w x * (w y) ^ 2, fun _ _ ↦ by ring⟩ -
        ((1 : ℝ) / 2) * (∑ e ∈ G.edgeFinset,
          e.lift ⟨fun x y ↦ w x * w y, fun _ _ ↦ mul_comm _ _⟩) ^ 2 := by rfl

private lemma sum_edgeFinset_sym2_add_swap [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → ℝ) :
    ∑ e ∈ G.edgeFinset, e.lift ⟨fun x y ↦ f x y + f y x, fun _ _ ↦ add_comm _ _⟩ =
      ∑ x : V, ∑ y : V, if G.Adj x y then f x y else 0 := by
  classical
  have h1 : ∑ d : G.Dart, f d.fst d.snd = ∑ x : V, ∑ y : V, if G.Adj x y then f x y else 0 := by
    rw [← Fintype.sum_prod_type', ← sum_filter]
    refine sum_bij (fun d _ ↦ (d.fst, d.snd)) (fun d _ ↦ mem_filter.mpr ⟨mem_univ _, d.adj⟩)
      (fun _ _ _ _ h ↦ by ext1; simpa [Prod.ext_iff] using h)
      (fun p hp ↦ ⟨⟨p, (mem_filter.mp hp).2⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have h2 : ∑ d : G.Dart, f d.fst d.snd =
      ∑ e ∈ G.edgeFinset, e.lift ⟨fun x y ↦ f x y + f y x, fun _ _ ↦ add_comm _ _⟩ := by
    rw [← sum_fiberwise_of_maps_to (s := (univ : Finset G.Dart)) (t := G.edgeFinset)
      (g := SimpleGraph.Dart.edge) (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem)]
    refine sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ u v =>
      let d₀ : G.Dart := ⟨(u, v), G.mem_edgeFinset.mp he⟩
      have hfib : (univ.filter fun d : G.Dart ↦ d.edge = s(u, v)) = {d₀, d₀.symm} := d₀.edge_fiber
      rw [hfib, sum_pair d₀.symm_ne.symm]; rfl
  exact h2.symm.trans h1

/-- Double-sum expansion of `bfLagrangian G w` over ordered adjacent pairs `(x, y)`. -/
lemma bfLagrangian_eq_double_sum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) :
    bfLagrangian G w = (bfHypergraph G).lagrangianPoly w +
      ((1 : ℝ) / 2) * ∑ x : V, ∑ y : V, (if G.Adj x y then (w x) ^ 2 * w y else 0) -
      ((1 : ℝ) / 8) * (∑ x : V, ∑ y : V, if G.Adj x y then w x * w y else 0) ^ 2 := by
  rw [bfLagrangian_def, ← sum_edgeFinset_sym2_add_swap G (fun x y ↦ (w x) ^ 2 * w y),
    ← sum_edgeFinset_sym2_add_swap G (fun x y ↦ w x * w y)]
  have h1 : ∀ e : Sym2 V,
      e.lift ⟨fun x y ↦ (w x) ^ 2 * w y + (w y) ^ 2 * w x, fun _ _ ↦ add_comm _ _⟩ =
      e.lift ⟨fun x y ↦ (w x) ^ 2 * w y + w x * (w y) ^ 2, fun _ _ ↦ by ring⟩ :=
    Sym2.ind fun _ _ ↦ by simp; ring
  have h2 : ∀ e : Sym2 V, e.lift ⟨fun x y ↦ w x * w y + w y * w x, fun _ _ ↦ add_comm _ _⟩ =
      2 * e.lift ⟨fun x y ↦ w x * w y, fun _ _ ↦ mul_comm _ _⟩ :=
    Sym2.ind fun _ _ ↦ by simp; ring
  simp only [h2, ← mul_sum]; rw [sum_congr rfl fun e _ ↦ h1 e]; ring_nf; convert rfl

/-- The Lagrangian `L_{CF}(Γ)` evaluated on vertex weights `w : V → ℝ`. -/
noncomputable def cfLagrangian [Fintype V] (Γ : Digraph V) (w : V → ℝ) : ℝ :=
  let _ := Classical.decRel Γ.Adj
  (complFdfHypergraph Γ).lagrangianPoly w +
    ((1 : ℝ) / 2) * ∑ x : V, ∑ y : V, if Γ.Adj x y then (w x) ^ 2 * w y else 0

/-- Definitional unfolding of `cfLagrangian`. -/
lemma cfLagrangian_def [Fintype V] (Γ : Digraph V) (w : V → ℝ) :
    cfLagrangian Γ w = let _ := Classical.decRel Γ.Adj
      (complFdfHypergraph Γ).lagrangianPoly w +
        ((1 : ℝ) / 2) * ∑ x : V, ∑ y : V, if Γ.Adj x y then (w x) ^ 2 * w y else 0 := by rfl

/-- Evaluation of `cfLagrangian Γ w` using an explicit `[DecidableRel Γ.Adj]` instance. -/
lemma cfLagrangian_eq_sum [Fintype V] (Γ : Digraph V) [DecidableRel Γ.Adj] (w : V → ℝ) :
    cfLagrangian Γ w = (complFdfHypergraph Γ).lagrangianPoly w +
      ((1 : ℝ) / 2) * ∑ x : V, ∑ y : V, if Γ.Adj x y then (w x) ^ 2 * w y else 0 := by
  rw [cfLagrangian_def]
  refine congrArg _ (congrArg _ (sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_))
  by_cases h : Γ.Adj x y <;> simp [h]

end Lagrangians

end Papers.arxiv_2507_17666
