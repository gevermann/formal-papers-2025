module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csongor Beke, Anqi Li, Julian Sahasrabudhe,
   "The multicolour size Ramsey number of a path", arXiv:2511.16656,
   https://arxiv.org/abs/2511.16656v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16656.BallsBinsBasic
public import Papers.arxiv_2511_16656.PathColoring

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Bipartite Block Graphs, Expected Edge Bound (`obs:H`), and Chernoff Tail

This module formalizes the random bipartite block construction, path-freeness condition
`\eqref{eq:pk-free}`, expected-edge lower bound (`obs:H`), and multiplicative Chernoff
concentration bound from Section 3 of `arXiv:2511.16656` (v2).

## Main definitions and results

* `Papers.arxiv_2511_16656.crossGraph`: bipartite crossing subgraph between vertex sets `A`
  and `B`.
* `Papers.arxiv_2511_16656.partA`, `Papers.arxiv_2511_16656.bestBin`,
  `Papers.arxiv_2511_16656.partB`, `Papers.arxiv_2511_16656.bipartiteBlockGraph`: random
  block partition `A = ⋃ i, A_i`, greedy partner partition `B = ⋃ i, B_i`, and block subgraph
  `H = ⋃ i, G[A_i, B_i]`.
* `Papers.arxiv_2511_16656.not_pathGraph_isContained_bipartiteBlockGraph`: `P_k`-freeness of
  `bipartiteBlockGraph` when `|A_i| < k / 2 - 1` for all `i`.
* `Papers.arxiv_2511_16656.observation_H_expected_edges` (`obs:H`): lower bound
  `e(A, B) * W(q, Δ) ≤ 𝔼[e(H)]`.
* `Papers.arxiv_2511_16656.card_filter_partA_ge_le`: multiplicative Chernoff tail bound on
  uniformly random assignments `c : A → Fin q`.
-/

namespace Papers.arxiv_2511_16656

public section

open Finset SimpleGraph

/-! ### 1. Bipartite Crossing and Block Graphs (`obs:H`) -/

section BipartiteBlocks

/-- The bipartite crossing subgraph of `G` keeping only edges with one endpoint in `A` and the
other endpoint in `B`. -/
def crossGraph {V : Type*} (G : SimpleGraph V) (A B : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun v h ↦ G.loopless.irrefl v h.1⟩

/-- Characterization of adjacency in `crossGraph G A B`. -/
@[simp]
theorem crossGraph_adj {V : Type*} (G : SimpleGraph V) (A B : Finset V) (u v : V) :
    (crossGraph G A B).Adj u v ↔ G.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B)) :=
  Iff.rfl

/-- Decidable adjacency for `crossGraph G A B`. -/
instance instDecidableRelCrossGraphAdj {V : Type*} (G : SimpleGraph V) (A B : Finset V)
    [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (crossGraph G A B).Adj :=
  fun u v ↦ decidable_of_iff' _ (crossGraph_adj G A B u v)

/-- `crossGraph G A B` is a subgraph of `G`. -/
theorem crossGraph_le {V : Type*} (G : SimpleGraph V) (A B : Finset V) :
    crossGraph G A B ≤ G :=
  fun _ _ h ↦ (crossGraph_adj G A B _ _).mp h |>.1

private lemma sym2_mk_right_inj {V : Type*} (v : V) :
    Function.Injective (fun u : V ↦ s(u, v)) := by
  intro u₁ u₂ h
  rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, rfl⟩ <;> rfl

private lemma card_edgeFinset_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {A B : Finset V} (hdisj : Disjoint A B)
    (hbip : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B)) :
    #H.edgeFinset = ∑ v ∈ B, (H.neighborFinset v ∩ A).card := by
  let E : V → Finset (Sym2 V) := fun v ↦
    (H.neighborFinset v ∩ A).map ⟨fun u ↦ s(u, v), sym2_mk_right_inj v⟩
  have hdisjE : (B : Set V).PairwiseDisjoint E := by
    intro v₁ hv₁ v₂ hv₂ hne
    change Disjoint (E v₁) (E v₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [Finset.mem_map] at he₁ he₂
    rcases he₁ with ⟨u₁, hu₁, rfl⟩
    rcases he₂ with ⟨u₂, hu₂, hEq⟩
    have hu₁A : u₁ ∈ A := (Finset.mem_inter.mp hu₁).2
    have hu₂A : u₂ ∈ A := (Finset.mem_inter.mp hu₂).2
    rcases Sym2.eq_iff.mp hEq with ⟨_, hvEq⟩ | ⟨hu₂v₁, _⟩
    · exact hne hvEq.symm
    · exact Finset.disjoint_left.mp hdisj hu₂A (hu₂v₁ ▸ hv₁)
  have hbiUnion : H.edgeFinset = B.biUnion E := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_biUnion, Finset.mem_map,
      Finset.mem_inter, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk, E]
    constructor
    · intro hxy
      rcases hbip x y hxy with ⟨hxA, hyB⟩ | ⟨hyA, hxB⟩
      · exact ⟨y, hyB, x, ⟨hxy.symm, hxA⟩, rfl⟩
      · exact ⟨x, hxB, y, ⟨hxy, hyA⟩, Sym2.eq_swap⟩
    · rintro ⟨v, _, u, ⟨hvu, _⟩, hEq⟩
      rw [← mem_edgeSet, ← hEq, mem_edgeSet]
      exact hvu.symm
  rw [hbiUnion, Finset.card_biUnion hdisjE]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  exact Finset.card_map _

/-- Exact edge-count formula for `crossGraph G A B` when `A` and `B` are disjoint. -/
theorem card_edgeFinset_crossGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hdisj : Disjoint A B) :
    #(crossGraph G A B).edgeFinset = ∑ v ∈ B, (G.neighborFinset v ∩ A).card := by
  have hbip : ∀ u v, (crossGraph G A B).Adj u v → (u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B) :=
    fun _ _ h ↦ ((crossGraph_adj G A B _ _).mp h).2
  rw [card_edgeFinset_bipartite (crossGraph G A B) hdisj hbip]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  congr 1
  ext u
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, crossGraph_adj]
  constructor
  · rintro ⟨⟨hadj, _⟩, huA⟩
    exact ⟨hadj, huA⟩
  · rintro ⟨hadj, huA⟩
    exact ⟨⟨hadj, Or.inr ⟨huA, hv⟩⟩, huA⟩

/-- The `i`-th color part `A_i = {a ∈ A | c a = i}` of an assignment `c : A → Fin q`. -/
def partA {V : Type*} (A : Finset V) {q : ℕ} (c : A → Fin q) (i : Fin q) : Finset V :=
  (A.attach.filter fun a ↦ c a = i).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Membership characterization for `partA A c i`. -/
@[simp]
theorem mem_partA {V : Type*} (A : Finset V) {q : ℕ} (c : A → Fin q) (i : Fin q) (u : V) :
    u ∈ partA A c i ↔ ∃ hu : u ∈ A, c ⟨u, hu⟩ = i := by
  simp [partA]

/-- Every block `partA A c i` is a subset of `A`. -/
theorem partA_subset {V : Type*} (A : Finset V) {q : ℕ} (c : A → Fin q) (i : Fin q) :
    partA A c i ⊆ A := by
  intro u hu
  exact ((mem_partA A c i u).mp hu).1

/-- Distinct blocks `partA A c i` and `partA A c j` are disjoint. -/
theorem partA_disjoint {V : Type*} (A : Finset V) {q : ℕ} (c : A → Fin q)
    {i j : Fin q} (hij : i ≠ j) : Disjoint (partA A c i) (partA A c j) := by
  rw [Finset.disjoint_left]
  intro u hui huj
  obtain ⟨huA, hci⟩ := (mem_partA A c i u).mp hui
  obtain ⟨_, hcj⟩ := (mem_partA A c j u).mp huj
  exact hij (hci.symm.trans hcj)

/-- Cardinality of `partA A c i` as a filtered cardinality on the subtype `A`. -/
theorem card_partA_eq_card_filter {V : Type*} (A : Finset V) {q : ℕ}
    (c : A → Fin q) (i : Fin q) :
    (partA A c i).card = (Finset.univ.filter fun a : A ↦ c a = i).card := by
  dsimp only [partA]
  rw [Finset.card_map, Finset.attach_eq_univ]

/-- Greedy bin choice `bestBin` for a vertex `v` maximizing `|A_i ∩ N_G(v)|` over `i : Fin q`. -/
noncomputable def bestBin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (q : ℕ) (hq : 1 ≤ q)
    (c : A → Fin q) (v : V) : Fin q :=
  (Finset.exists_max_image Finset.univ
    (fun i : Fin q ↦ (partA A c i ∩ G.neighborFinset v).card)
    ⟨⟨0, hq⟩, Finset.mem_univ _⟩).choose

/-- Every bin `i` has at most `(partA A c (bestBin G A q hq c v) ∩ G.neighborFinset v).card`
neighbors of `v`. -/
theorem card_inter_le_bestBin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (q : ℕ) (hq : 1 ≤ q)
    (c : A → Fin q) (v : V) (i : Fin q) :
    (partA A c i ∩ G.neighborFinset v).card ≤
      (partA A c (bestBin G A q hq c v) ∩ G.neighborFinset v).card :=
  (Finset.exists_max_image Finset.univ
    (fun j : Fin q ↦ (partA A c j ∩ G.neighborFinset v).card)
    ⟨⟨0, hq⟩, Finset.mem_univ _⟩).choose_spec.2 i (Finset.mem_univ i)

/-- The best-bin intersection count equals the supremum over all `i : Fin q`. -/
theorem card_inter_bestBin_eq_sup {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (q : ℕ) (hq : 1 ≤ q)
    (c : A → Fin q) (v : V) :
    (partA A c (bestBin G A q hq c v) ∩ G.neighborFinset v).card =
      Finset.univ.sup (fun i : Fin q ↦ (partA A c i ∩ G.neighborFinset v).card) :=
  le_antisymm
    (Finset.le_sup (f := fun i : Fin q ↦ (partA A c i ∩ G.neighborFinset v).card)
      (Finset.mem_univ (bestBin G A q hq c v)))
    (Finset.sup_le fun i _ ↦ card_inter_le_bestBin G A q hq c v i)

/-- The `i`-th partner block `B_i = {v ∈ B | bestBin G A q hq c v = i}`. -/
noncomputable def partB {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (q : ℕ) (hq : 1 ≤ q)
    (c : A → Fin q) (i : Fin q) : Finset V :=
  B.filter fun v ↦ bestBin G A q hq c v = i

/-- Membership characterization for `partB G A B q hq c i`. -/
@[simp]
theorem mem_partB {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (q : ℕ) (hq : 1 ≤ q)
    (c : A → Fin q) (i : Fin q) (v : V) :
    v ∈ partB G A B q hq c i ↔ v ∈ B ∧ bestBin G A q hq c v = i := by
  simp [partB]

/-- Every block `partB G A B q hq c i` is a subset of `B`. -/
theorem partB_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (q : ℕ) (hq : 1 ≤ q)
    (c : A → Fin q) (i : Fin q) :
    partB G A B q hq c i ⊆ B :=
  Finset.filter_subset _ B

/-- Distinct partner blocks `partB G A B q hq c i` and `partB G A B q hq c j` are disjoint. -/
theorem partB_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (q : ℕ) (hq : 1 ≤ q)
    (c : A → Fin q) {i j : Fin q} (hij : i ≠ j) :
    Disjoint (partB G A B q hq c i) (partB G A B q hq c j) := by
  rw [Finset.disjoint_left]
  intro v hvi hvj
  exact hij (((mem_partB G A B q hq c i v).mp hvi).2.symm.trans
    ((mem_partB G A B q hq c j v).mp hvj).2)

/-- The bipartite block graph `H = ⋃ i : Fin q, G[A_i, B_i]` from `\eqref{eq:H-def}`. -/
noncomputable def bipartiteBlockGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (q : ℕ) (hq : 1 ≤ q)
    (c : A → Fin q) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ∃ i : Fin q,
    (u ∈ partA A c i ∧ v ∈ partB G A B q hq c i) ∨
    (v ∈ partA A c i ∧ u ∈ partB G A B q hq c i)
  symm := ⟨fun _ _ ⟨hadj, i, h⟩ ↦ ⟨hadj.symm, i, h.symm⟩⟩
  loopless := ⟨fun v ⟨hadj, _⟩ ↦ G.loopless.irrefl v hadj⟩

/-- Characterization of adjacency in `bipartiteBlockGraph G A B q hq c`. -/
@[simp]
theorem bipartiteBlockGraph_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (q : ℕ) (hq : 1 ≤ q)
    (c : A → Fin q) (u v : V) :
    (bipartiteBlockGraph G A B q hq c).Adj u v ↔ G.Adj u v ∧ ∃ i : Fin q,
      (u ∈ partA A c i ∧ v ∈ partB G A B q hq c i) ∨
      (v ∈ partA A c i ∧ u ∈ partB G A B q hq c i) :=
  Iff.rfl

/-- Decidable adjacency for `bipartiteBlockGraph G A B q hq c`. -/
noncomputable instance instDecidableRelBipartiteBlockGraphAdj {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (q : ℕ) (hq : 1 ≤ q) (c : A → Fin q) :
    DecidableRel (bipartiteBlockGraph G A B q hq c).Adj :=
  fun u v ↦ decidable_of_iff' _ (bipartiteBlockGraph_adj G A B q hq c u v)

/-- `bipartiteBlockGraph G A B q hq c` is a subgraph of `crossGraph G A B`. -/
theorem bipartiteBlockGraph_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (q : ℕ) (hq : 1 ≤ q)
    (c : A → Fin q) :
    bipartiteBlockGraph G A B q hq c ≤ crossGraph G A B := by
  intro u v hadj
  obtain ⟨hG, _, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ := (bipartiteBlockGraph_adj G A B q hq c u v).mp hadj
  · exact (crossGraph_adj G A B u v).mpr ⟨hG, Or.inl ⟨partA_subset A c _ hu,
      partB_subset G A B q hq c _ hv⟩⟩
  · exact (crossGraph_adj G A B u v).mpr ⟨hG, Or.inr ⟨partA_subset A c _ hv,
      partB_subset G A B q hq c _ hu⟩⟩

/-- `bipartiteBlockGraph G A B q hq c` is a subgraph of `G`. -/
theorem bipartiteBlockGraph_le_graph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (q : ℕ) (hq : 1 ≤ q)
    (c : A → Fin q) :
    bipartiteBlockGraph G A B q hq c ≤ G :=
  (bipartiteBlockGraph_le G A B q hq c).trans (crossGraph_le G A B)

/-- Exact edge-count formula for `bipartiteBlockGraph G A B q hq c` when `A` and `B` are
disjoint. -/
theorem card_edgeFinset_bipartiteBlockGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hdisj : Disjoint A B)
    (q : ℕ) (hq : 1 ≤ q) (c : A → Fin q) :
    #(bipartiteBlockGraph G A B q hq c).edgeFinset =
      ∑ v ∈ B, Finset.univ.sup (fun i : Fin q ↦ (partA A c i ∩ G.neighborFinset v).card) := by
  have hbip : ∀ u v, (bipartiteBlockGraph G A B q hq c).Adj u v →
      (u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B) :=
    fun u v h ↦ ((crossGraph_adj G A B u v).mp (bipartiteBlockGraph_le G A B q hq c h)).2
  rw [card_edgeFinset_bipartite (bipartiteBlockGraph G A B q hq c) hdisj hbip]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [← card_inter_bestBin_eq_sup G A q hq c v]
  congr 1
  ext u
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, bipartiteBlockGraph_adj, mem_partB]
  constructor
  · rintro ⟨⟨hadj, i, ⟨hvA, _⟩ | ⟨huA, _, rfl⟩⟩, _⟩
    · exact absurd (partA_subset A c i hvA) (Finset.disjoint_right.mp hdisj hv)
    · exact ⟨huA, hadj⟩
  · rintro ⟨huA, hadj⟩
    exact ⟨⟨hadj, bestBin G A q hq c v, Or.inr ⟨huA, hv, rfl⟩⟩, partA_subset A c _ huA⟩

/-- Path-freeness of `bipartiteBlockGraph` when every block `partA A c i` has size `< k / 2`. -/
theorem not_pathGraph_isContained_bipartiteBlockGraph_of_card_lt {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hdisj : Disjoint A B) {q k : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k) (c : A → Fin q)
    (hcard : ∀ i : Fin q, (partA A c i).card < k / 2) :
    ¬ (pathGraph k ⊑ bipartiteBlockGraph G A B q hq c) := by
  rintro ⟨f⟩
  let H := bipartiteBlockGraph G A B q hq c
  have h01 : H.Adj (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) :=
    f.toHom.map_adj (pathGraph_adj.mpr (Or.inl rfl))
  obtain ⟨_, i₀, h01_mem⟩ := (bipartiteBlockGraph_adj G A B q hq c _ _).mp h01
  have h0_mem : f ⟨0, by omega⟩ ∈ partA A c i₀ ∪ partB G A B q hq c i₀ := by
    rcases h01_mem with ⟨h0, _⟩ | ⟨_, h0⟩
    · exact Finset.mem_union_left _ h0
    · exact Finset.mem_union_right _ h0
  have hstep : ∀ u v : V, u ∈ partA A c i₀ ∪ partB G A B q hq c i₀ → H.Adj u v →
      v ∈ partA A c i₀ ∪ partB G A B q hq c i₀ := by
    intro u v hu hadj
    obtain ⟨_, j, huv⟩ := (bipartiteBlockGraph_adj G A B q hq c u v).mp hadj
    rcases Finset.mem_union.mp hu with huA | huB
    · rcases huv with ⟨huAj, hvBj⟩ | ⟨_, huBj⟩
      · have hij : i₀ = j := by
          by_contra hne
          exact Finset.disjoint_left.mp (partA_disjoint A c hne) huA huAj
        exact Finset.mem_union_right _ (hij ▸ hvBj)
      · exact absurd (partA_subset A c i₀ huA)
          (Finset.disjoint_right.mp hdisj (partB_subset G A B q hq c j huBj))
    · rcases huv with ⟨huAj, _⟩ | ⟨hvAj, huBj⟩
      · exact absurd (partA_subset A c j huAj)
          (Finset.disjoint_right.mp hdisj (partB_subset G A B q hq c i₀ huB))
      · have hij : i₀ = j := by
          by_contra hne
          exact Finset.disjoint_left.mp (partB_disjoint G A B q hq c hne) huB huBj
        exact Finset.mem_union_left _ (hij ▸ hvAj)
  have hmem_all : ∀ m : ℕ, ∀ hm : m < k,
      f ⟨m, hm⟩ ∈ partA A c i₀ ∪ partB G A B q hq c i₀ := by
    intro m
    induction m with
    | zero => intro _; exact h0_mem
    | succ m ih =>
      intro hm
      have hadj : H.Adj (f ⟨m, by omega⟩) (f ⟨m + 1, hm⟩) :=
        f.toHom.map_adj (pathGraph_adj.mpr (Or.inl rfl))
      exact hstep _ _ (ih (by omega)) hadj
  let S₀ : Finset V := partA A c i₀ ∪ partB G A B q hq c i₀
  let H₀ : SimpleGraph V := induceSpan H S₀
  have hf_sub : pathGraph k ⊑ H₀ := by
    refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
    intro u v huv
    exact (induceSpan_adj H S₀ (f u) (f v)).mpr
      ⟨f.toHom.map_adj huv, hmem_all u.val u.isLt, hmem_all v.val v.isLt⟩
  have hbip₀ : ∀ u v, H₀.Adj u v →
      (u ∈ partA A c i₀ ∧ v ∉ partA A c i₀) ∨
      (v ∈ partA A c i₀ ∧ u ∉ partA A c i₀) := by
    intro u v hadj
    obtain ⟨hHuv, huS, hvS⟩ := (induceSpan_adj H S₀ u v).mp hadj
    obtain ⟨_, j, huv⟩ := (bipartiteBlockGraph_adj G A B q hq c u v).mp hHuv
    rcases huv with ⟨huAj, hvBj⟩ | ⟨hvAj, huBj⟩
    · have huA : u ∈ partA A c i₀ := by
        rcases Finset.mem_union.mp huS with h | h
        · exact h
        · exact absurd (partA_subset A c j huAj)
            (Finset.disjoint_right.mp hdisj (partB_subset G A B q hq c i₀ h))
      have hv_notA : v ∉ partA A c i₀ := fun hvA ↦
        Finset.disjoint_left.mp hdisj (partA_subset A c i₀ hvA) (partB_subset G A B q hq c j hvBj)
      exact Or.inl ⟨huA, hv_notA⟩
    · have hvA : v ∈ partA A c i₀ := by
        rcases Finset.mem_union.mp hvS with h | h
        · exact h
        · exact absurd (partA_subset A c j hvAj)
            (Finset.disjoint_right.mp hdisj (partB_subset G A B q hq c i₀ h))
      have hu_notA : u ∉ partA A c i₀ := fun huA ↦
        Finset.disjoint_left.mp hdisj (partA_subset A c i₀ huA) (partB_subset G A B q hq c j huBj)
      exact Or.inr ⟨hvA, hu_notA⟩
  exact not_pathGraph_isContained_of_bipartite_card_lt hbip₀ (hcard i₀) hf_sub

-- Source correspondence: `\eqref{eq:pk-free}` for `bipartiteBlockGraph`
/-- Equation `\eqref{eq:pk-free}` for `bipartiteBlockGraph`: if `A` and `B` are disjoint, `2 ≤ k`,
and `((partA A c i).card : ℝ) < (k : ℝ) / 2 - 1` for every `i : Fin q`, then
`bipartiteBlockGraph G A B q hq c` contains no copy of `pathGraph k`. -/
theorem not_pathGraph_isContained_bipartiteBlockGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hdisj : Disjoint A B)
    {q k : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k) (c : A → Fin q)
    (hcard : ∀ i : Fin q, ((partA A c i).card : ℝ) < (k : ℝ) / 2 - 1) :
    ¬ (pathGraph k ⊑ bipartiteBlockGraph G A B q hq c) := by
  refine not_pathGraph_isContained_bipartiteBlockGraph_of_card_lt G hdisj hq hk c fun i ↦ ?_
  have hhalf : (k : ℝ) / 2 - 1 ≤ ((k / 2 : ℕ) : ℝ) := by
    have hk_eq : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) + ((k % 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod k 2).symm
    have hmod : ((k % 2 : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt k (by decide))
    linarith
  exact Nat.cast_lt.mp ((hcard i).trans_le hhalf)

private lemma sum_sup_card_inter_eq_ballsBinsMax {V : Type*} [DecidableEq V]
    (A S : Finset V) (hSA : S ⊆ A) {q : ℕ} (hq : 1 ≤ q) :
    (∑ c : A → Fin q,
        ((Finset.univ.sup (fun i : Fin q ↦ (partA A c i ∩ S).card) : ℕ) : ℝ)) =
      (q : ℝ) ^ A.card * ballsBinsMax q S.card := by
  classical
  let eS : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let σ : (A → Fin q) ≃ (Fin S.card → Fin q) × (↥(A \ S) → Fin q) :=
    { toFun := fun c ↦
        (fun j ↦ c ⟨(eS.symm j).1, hSA (eS.symm j).2⟩,
          fun y ↦ c ⟨y.1, Finset.sdiff_subset y.2⟩)
      invFun := fun p a ↦
        if ha : a.1 ∈ S then p.1 (eS ⟨a.1, ha⟩)
        else p.2 ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩
      left_inv := fun c ↦ by
        funext a
        dsimp
        split_ifs with ha
        · simp [Equiv.symm_apply_apply]
        · rfl
      right_inv := fun ⟨f, g⟩ ↦ by
        ext x <;> dsimp
        · rw [dite_eq_left_iff.mpr (fun h ↦ absurd (eS.symm x).2 h), Equiv.apply_symm_apply]
        · rw [dite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_sdiff.mp x.2).2)] }
  have hsup_eq : ∀ (f : Fin S.card → Fin q) (g : ↥(A \ S) → Fin q),
      Finset.univ.sup (fun i : Fin q ↦ (partA A (σ.symm (f, g)) i ∩ S).card) =
        maxBinLoad f := by
    intro f g
    rw [maxBinLoad_def]
    congr 1
    funext i
    rw [binLoad_def]
    refine Finset.card_bij
      (fun u hu ↦ eS ⟨u, (Finset.mem_inter.mp hu).2⟩) ?_ ?_ ?_
    · intro u hu
      obtain ⟨huA, huS⟩ := Finset.mem_inter.mp hu
      obtain ⟨huA', hci⟩ := (mem_partA A (σ.symm (f, g)) i u).mp huA
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [σ, huS] using hci
    · intro u₁ hu₁ u₂ hu₂ hEq
      exact congrArg Subtype.val (eS.injective hEq)
    · intro j hj
      have hjf : f j = i := (Finset.mem_filter.mp hj).2
      refine ⟨(eS.symm j).1, Finset.mem_inter.mpr ⟨?_, (eS.symm j).2⟩, ?_⟩
      · rw [mem_partA]
        refine ⟨hSA (eS.symm j).2, ?_⟩
        simpa [σ, (eS.symm j).2, Equiv.apply_symm_apply] using hjf
      · simp [Equiv.apply_symm_apply]
  calc
    ∑ c : A → Fin q,
        ((Finset.univ.sup (fun i : Fin q ↦ (partA A c i ∩ S).card) : ℕ) : ℝ)
      = ∑ p : (Fin S.card → Fin q) × (↥(A \ S) → Fin q),
          ((Finset.univ.sup (fun i : Fin q ↦ (partA A (σ.symm p) i ∩ S).card) : ℕ) : ℝ) :=
        Fintype.sum_equiv σ _ _ (fun c ↦ by rw [Equiv.symm_apply_apply])
    _ = ∑ g : ↥(A \ S) → Fin q, ∑ f : Fin S.card → Fin q, (maxBinLoad f : ℝ) := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
        rw [hsup_eq f g]
    _ = (q : ℝ) ^ (A \ S).card * ∑ f : Fin S.card → Fin q, (maxBinLoad f : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rfl
    _ = (q : ℝ) ^ (A \ S).card * ((q : ℝ) ^ S.card * ballsBinsMax q S.card) := by
        have hqpow : (q : ℝ) ^ S.card ≠ 0 := by positivity
        rw [ballsBinsMax_def, mul_div_cancel₀ _ hqpow]
    _ = (q : ℝ) ^ A.card * ballsBinsMax q S.card := by
        rw [← mul_assoc, ← pow_add, Finset.card_sdiff_add_card_eq_card hSA]

-- Source correspondence: `obs:H`
/-- Observation `obs:H`: when `A` and `B` are disjoint and every vertex `v ∈ B` has at most `Δ`
neighbors in `A`, the expected number of edges in `bipartiteBlockGraph G A B q hq c` over a
uniformly random assignment `c : A → Fin q` is at least `e(A, B) * W(q, Δ)`. -/
theorem observation_H_expected_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    {q Δ : ℕ} (hq : 1 ≤ q) (hdisj : Disjoint A B)
    (hdeg : ∀ v ∈ B, (G.neighborFinset v ∩ A).card ≤ Δ) :
    (#(crossGraph G A B).edgeFinset : ℝ) * ballsBinsNormalized q Δ ≤
      (∑ c : A → Fin q, (#(bipartiteBlockGraph G A B q hq c).edgeFinset : ℝ)) /
        (q : ℝ) ^ A.card := by
  have hsum_c :
      ∑ c : A → Fin q, (#(bipartiteBlockGraph G A B q hq c).edgeFinset : ℝ) =
        (q : ℝ) ^ A.card * ∑ v ∈ B, ballsBinsMax q (G.neighborFinset v ∩ A).card := by
    have hrewrite :
        ∑ c : A → Fin q, (#(bipartiteBlockGraph G A B q hq c).edgeFinset : ℝ) =
          ∑ c : A → Fin q, ∑ v ∈ B,
            ((Finset.univ.sup (fun i : Fin q ↦ (partA A c i ∩ G.neighborFinset v).card) : ℕ) :
              ℝ) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      exact_mod_cast card_edgeFinset_bipartiteBlockGraph G hdisj q hq c
    rw [hrewrite, Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hinter : ∀ c : A → Fin q, ∀ i : Fin q,
        partA A c i ∩ G.neighborFinset v = partA A c i ∩ (G.neighborFinset v ∩ A) := by
      intro c i
      ext u
      simp only [Finset.mem_inter]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, partA_subset A c i h1⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
    simp_rw [hinter]
    exact sum_sup_card_inter_eq_ballsBinsMax A (G.neighborFinset v ∩ A) Finset.inter_subset_right hq
  have hqpow : (q : ℝ) ^ A.card ≠ 0 := by positivity
  rw [hsum_c, mul_div_cancel_left₀ _ hqpow]
  rw [card_edgeFinset_crossGraph G hdisj, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  set d : ℕ := (G.neighborFinset v ∩ A).card
  by_cases hd0 : d = 0
  · simp [hd0, ballsBinsMax_zero_right]
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hmono := ballsBinsNormalized_mono_right hq hd1 (hdeg v hv)
    rw [ballsBinsNormalized_def q d, le_div_iff₀ hd_pos] at hmono
    linarith

end BipartiteBlocks

/-! ### 2. Binomial Concentration on `A → Fin q` -/

section Concentration

private lemma log_one_add_sub_two_thirds_mul_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ Real.log (1 + x) - 2 * x / 3 := by
  let g : ℝ → ℝ := fun u ↦ Real.log (1 + u) - 2 * u / 3
  have hg_hasDeriv : ∀ u : ℝ, -1 < u → HasDerivAt g ((1 + u)⁻¹ - 2 / 3) u := by
    intro u hu
    have hlog : HasDerivAt (fun v : ℝ ↦ Real.log (1 + v)) ((1 + u)⁻¹ * 1) u :=
      (Real.hasDerivAt_log (by linarith)).comp u ((hasDerivAt_id u).const_add 1)
    have hlin : HasDerivAt (fun v : ℝ ↦ 2 * v / 3) (2 * 1 / 3) u :=
      ((hasDerivAt_id u).const_mul 2).div_const 3
    have hsub := hlog.sub hlin
    have hrew : (1 + u)⁻¹ * 1 - 2 * 1 / 3 = (1 + u)⁻¹ - 2 / 3 := by ring
    rwa [hrew] at hsub
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    intro u hu
    exact (hg_hasDeriv u (by linarith [hu.1])).continuousAt.continuousWithinAt
  have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (hg_cont.mono (Set.Icc_subset_Icc_right (by norm_num))) ?_ ?_
    · intro u hu
      have hu' : u ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset hu
      exact (hg_hasDeriv u (by linarith [hu'.1])).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset hu
      rw [(hg_hasDeriv u (by linarith [hu'.1])).deriv]
      have hpos : 0 < 1 + u := by linarith [hu'.1]
      have hle : 1 + u ≤ 3 / 2 := by linarith [hu'.2]
      have hinv : (2 / 3 : ℝ) ≤ (1 + u)⁻¹ := by
        simpa [one_div] using inv_anti₀ hpos hle
      linarith
  have hg_anti : AntitoneOn g (Set.Icc (1 / 2) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) 1)
      (hg_cont.mono (Set.Icc_subset_Icc_left (by norm_num))) ?_ ?_
    · intro u hu
      have hu' : u ∈ Set.Icc (1 / 2 : ℝ) 1 := interior_subset hu
      exact (hg_hasDeriv u (by linarith [hu'.1])).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Set.Icc (1 / 2 : ℝ) 1 := interior_subset hu
      rw [(hg_hasDeriv u (by linarith [hu'.1])).deriv]
      have hle : 3 / 2 ≤ 1 + u := by linarith [hu'.1]
      have hinv : (1 + u)⁻¹ ≤ (2 / 3 : ℝ) := by
        simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2) hle
      linarith
  rcases le_or_gt x (1 / 2) with hx_half | hx_half
  · have hg0 : g 0 = 0 := by simp [g]
    rw [← hg0]
    exact hg_mono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx_half⟩ hx0
  · have hg1 : 0 ≤ g 1 := by
      have hlog2 := Real.log_two_gt_d9
      change 0 ≤ Real.log (1 + 1) - 2 * 1 / 3
      norm_num
      linarith
    exact hg1.trans (hg_anti ⟨hx_half.le, hx1⟩ ⟨by norm_num, le_rfl⟩ hx1)

private lemma sq_div_three_le_kl {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    δ ^ 2 / 3 ≤ (1 + δ) * Real.log (1 + δ) - δ := by
  let f : ℝ → ℝ := fun u ↦ (1 + u) * Real.log (1 + u) - u - u ^ 2 / 3
  have hf_hasDeriv : ∀ u : ℝ, -1 < u → HasDerivAt f (Real.log (1 + u) - 2 * u / 3) u := by
    intro u hu
    have hu_pos : 0 < 1 + u := by linarith
    have hadd : HasDerivAt (fun v : ℝ ↦ 1 + v) 1 u := (hasDerivAt_id u).const_add 1
    have hlog : HasDerivAt (fun v : ℝ ↦ Real.log (1 + v)) ((1 + u)⁻¹ * 1) u :=
      (Real.hasDerivAt_log hu_pos.ne').comp u hadd
    have hmul : HasDerivAt (fun v : ℝ ↦ (1 + v) * Real.log (1 + v))
        (1 * Real.log (1 + u) + (1 + u) * ((1 + u)⁻¹ * 1)) u :=
      hadd.mul hlog
    have hpow : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 3) ((2 : ℕ) * u ^ (2 - 1) / 3) u :=
      (hasDerivAt_pow 2 u).div_const 3
    have hderiv_eq : (1 * Real.log (1 + u) + (1 + u) * ((1 + u)⁻¹ * 1)) - 1 -
        ((2 : ℕ) * u ^ (2 - 1) / 3) = Real.log (1 + u) - 2 * u / 3 := by
      have hmul_inv : (1 + u) * (1 + u)⁻¹ = 1 := mul_inv_cancel₀ hu_pos.ne'
      norm_num
      linarith [hmul_inv]
    have hsub := (hmul.sub (hasDerivAt_id u)).sub hpow
    rwa [hderiv_eq] at hsub
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    intro u hu
    exact (hf_hasDeriv u (by linarith [hu.1])).continuousAt.continuousWithinAt
  have hf_mono : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hf_cont ?_ ?_
    · intro u hu
      have hu' : u ∈ Set.Icc (0 : ℝ) 1 := interior_subset hu
      exact (hf_hasDeriv u (by linarith [hu'.1])).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Set.Icc (0 : ℝ) 1 := interior_subset hu
      rw [(hf_hasDeriv u (by linarith [hu'.1])).deriv]
      exact log_one_add_sub_two_thirds_mul_nonneg hu'.1 hu'.2
  have hf0 : f 0 = 0 := by simp [f]
  have hle : f 0 ≤ f δ := hf_mono ⟨le_rfl, zero_le_one⟩ ⟨hδ0, hδ1⟩ hδ0
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

private lemma sum_exp_mul_card_partA {V : Type*} [DecidableEq V] (A : Finset V) {q : ℕ}
    (i : Fin q) {δ : ℝ} (hδ : 0 < δ) :
    ∑ c : A → Fin q, Real.exp (Real.log (1 + δ) * ((partA A c i).card : ℝ)) =
      ((q : ℝ) + δ) ^ A.card := by
  have h1δ : 0 < 1 + δ := by linarith
  have hexp_c : ∀ c : A → Fin q,
      Real.exp (Real.log (1 + δ) * ((partA A c i).card : ℝ)) =
        ∏ a : A, (if c a = i then 1 + δ else (1 : ℝ)) := by
    intro c
    have hcard : ((partA A c i).card : ℝ) = ∑ a : A, if c a = i then (1 : ℝ) else 0 := by
      rw [card_partA_eq_card_filter, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> simp
    rw [hcard, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    split_ifs
    · rw [mul_one, Real.exp_log h1δ]
    · rw [mul_zero, Real.exp_zero]
  have hprod_sum :
      (∑ c : A → Fin q, ∏ a : A, (if c a = i then 1 + δ else (1 : ℝ))) =
        ∏ _a : A, ∑ j : Fin q, (if j = i then 1 + δ else (1 : ℝ)) :=
    (Fintype.prod_sum fun (_ : A) (j : Fin q) ↦ if j = i then 1 + δ else (1 : ℝ)).symm
  have hinner : ∑ j : Fin q, (if j = i then 1 + δ else (1 : ℝ)) = (q : ℝ) + δ := by
    have hrew : ∀ j : Fin q,
        (if j = i then 1 + δ else (1 : ℝ)) = 1 + (if j = i then δ else 0) := by
      intro j
      split_ifs <;> ring
    simp_rw [hrew, Finset.sum_add_distrib]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]
  calc
    ∑ c : A → Fin q, Real.exp (Real.log (1 + δ) * ((partA A c i).card : ℝ))
      = ∑ c : A → Fin q, ∏ a : A, (if c a = i then 1 + δ else (1 : ℝ)) :=
        Finset.sum_congr rfl fun c _ ↦ hexp_c c
    _ = ∏ _a : A, ∑ j : Fin q, (if j = i then 1 + δ else (1 : ℝ)) := hprod_sum
    _ = ((q : ℝ) + δ) ^ A.card := by
        simp_rw [hinner]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-- Multiplicative Chernoff upper-tail bound for the size of `partA A c i` under a uniformly
random coloring `c : A → Fin q`. -/
theorem card_filter_partA_ge_le {V : Type*} [DecidableEq V] (A : Finset V) {q : ℕ} (hq : 1 ≤ q)
    (i : Fin q) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ((Finset.univ.filter fun c : A → Fin q ↦
        (1 + δ) * ((1 / (q : ℝ)) * A.card) ≤ ((partA A c i).card : ℝ)).card : ℝ) /
        (q : ℝ) ^ A.card ≤
      Real.exp (-(((1 / (q : ℝ)) * A.card) * δ ^ 2 / 3)) := by
  let S_bad : Finset (A → Fin q) :=
    Finset.univ.filter fun c : A → Fin q ↦
      (1 + δ) * ((1 / (q : ℝ)) * A.card) ≤ ((partA A c i).card : ℝ)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqpow_pos : (0 : ℝ) < (q : ℝ) ^ A.card := pow_pos hq_pos A.card
  by_cases hδ_eq : δ = 0
  · subst hδ_eq
    have hcard_le : S_bad.card ≤ q ^ A.card := by
      calc
        S_bad.card ≤ Fintype.card (A → Fin q) := Finset.card_le_univ S_bad
        _ = q ^ A.card := by rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    have hdiv : (S_bad.card : ℝ) / (q : ℝ) ^ A.card ≤ 1 := by
      rw [div_le_one hqpow_pos]
      exact_mod_cast hcard_le
    refine hdiv.trans_eq ?_
    simp
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ_eq)
    let t : ℝ := Real.log (1 + δ)
    have ht_pos : 0 < t := Real.log_pos (by linarith)
    let μ : ℝ := (1 / (q : ℝ)) * A.card
    have hμ_nonneg : 0 ≤ μ := by positivity
    have hmarkov :
        (S_bad.card : ℝ) * Real.exp (t * ((1 + δ) * μ)) ≤
          ∑ c : A → Fin q, Real.exp (t * ((partA A c i).card : ℝ)) := by
      calc
        (S_bad.card : ℝ) * Real.exp (t * ((1 + δ) * μ))
          = ∑ _c ∈ S_bad, Real.exp (t * ((1 + δ) * μ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ c ∈ S_bad, Real.exp (t * ((partA A c i).card : ℝ)) := by
              refine Finset.sum_le_sum fun c hc ↦ ?_
              have hc_bad : (1 + δ) * μ ≤ ((partA A c i).card : ℝ) :=
                (Finset.mem_filter.mp hc).2
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc_bad ht_pos.le)
        _ ≤ ∑ c : A → Fin q, Real.exp (t * ((partA A c i).card : ℝ)) :=
              Finset.sum_le_univ_sum_of_nonneg fun c ↦ (Real.exp_pos _).le
    have hmgf :
        ∑ c : A → Fin q, Real.exp (t * ((partA A c i).card : ℝ)) ≤
          (q : ℝ) ^ A.card * Real.exp (μ * δ) := by
      rw [sum_exp_mul_card_partA A i hδ_pos]
      have hbase : (q : ℝ) + δ ≤ (q : ℝ) * Real.exp (δ / q) := by
        have hlin : 1 + δ / (q : ℝ) ≤ Real.exp (δ / (q : ℝ)) := by
          linarith [Real.add_one_le_exp (δ / (q : ℝ))]
        have hmul : (q : ℝ) * (1 + δ / (q : ℝ)) ≤ (q : ℝ) * Real.exp (δ / (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hlin hq_pos.le
        have hrew : (q : ℝ) * (1 + δ / (q : ℝ)) = (q : ℝ) + δ := by
          field_simp [hq_pos.ne']
        rwa [hrew] at hmul
      calc
        ((q : ℝ) + δ) ^ A.card ≤ ((q : ℝ) * Real.exp (δ / (q : ℝ))) ^ A.card :=
            pow_le_pow_left₀ (by positivity) hbase A.card
        _ = (q : ℝ) ^ A.card * Real.exp (δ / (q : ℝ)) ^ A.card := mul_pow _ _ _
        _ = (q : ℝ) ^ A.card * Real.exp (μ * δ) := by
            rw [← Real.exp_nat_mul]
            congr 2
            dsimp only [μ]
            ring
    have hcombined :
        (S_bad.card : ℝ) * Real.exp (t * ((1 + δ) * μ)) ≤
          (q : ℝ) ^ A.card * Real.exp (μ * δ) :=
      hmarkov.trans hmgf
    have hexp_pos : 0 < Real.exp (t * ((1 + δ) * μ)) := Real.exp_pos _
    have hdiv_le :
        (S_bad.card : ℝ) / (q : ℝ) ^ A.card ≤
          Real.exp (μ * δ) / Real.exp (t * ((1 + δ) * μ)) := by
      rw [div_le_div_iff₀ hqpow_pos hexp_pos]
      rwa [mul_comm ((q : ℝ) ^ A.card) _] at hcombined
    have hkl := sq_div_three_le_kl hδ0 hδ1
    have hexp_mon :
        Real.exp (μ * δ - t * ((1 + δ) * μ)) ≤ Real.exp (-(μ * δ ^ 2 / 3)) := by
      refine Real.exp_le_exp.mpr ?_
      have harg : μ * δ - t * ((1 + δ) * μ) = -(μ * ((1 + δ) * t - δ)) := by ring
      rw [harg]
      have hmul_kl : μ * (δ ^ 2 / 3) ≤ μ * ((1 + δ) * t - δ) :=
        mul_le_mul_of_nonneg_left hkl hμ_nonneg
      linarith
    rw [← Real.exp_sub] at hdiv_le
    exact hdiv_le.trans hexp_mon

end Concentration

end

end Papers.arxiv_2511_16656
