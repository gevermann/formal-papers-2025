module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqi Zhou, Zhongyi Zhang, Jiong Guo, "An
   FPT Constant-Factor Approximation Algorithm for Correlation Clustering", arXiv:2503.00281,
   https://arxiv.org/abs/2503.00281. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Correlation Clustering (`arXiv:2503.00281`)

This module formalizes the signed-graph model, clusterings, disagreement counts, `δ`-goodness,
and `δ`-cleanliness from Sections 2 and 3 of:
Jianqi Zhou, Zhongyi Zhang, and Jiong Guo, *An FPT Constant-Factor Approximation Algorithm for
Correlation Clustering* (`arXiv:2503.00281`).

## Main definitions

* `Papers.arxiv_2503_00281.SignedGraph`: an undirected simple graph whose edges are partitioned
  into positive (`pos`), negative (`neg`), and empty (`emptyGraph`) edges.
* `Papers.arxiv_2503_00281.Clustering`: a finite partition (`Finpartition Finset.univ`) of the
  vertex set.
* `Papers.arxiv_2503_00281.SignedGraph.mistakes`: total number of positive and negative mistakes
  made by a clustering (`m_G(𝒞)`).
* `Papers.arxiv_2503_00281.SignedGraph.optMistakes`, `optMistakesRespecting`: optimal mistake
  counts over all clusterings and over clusterings keeping a bad-vertex set `B` in one cluster.
* `Papers.arxiv_2503_00281.SignedGraph.IsDeltaGoodVertex`, `IsDeltaGoodBadSet`, `IsDeltaClean`:
  the `δ`-good and `δ`-clean predicates for good vertices, bad sets, and clusters.
-/

public section

namespace Papers.arxiv_2503_00281

/-- The paper's standing cleanliness constant `δ = 1 / 65`. -/
@[expose] noncomputable def deltaParam : ℝ := 1 / 65

/-- Explicit value of `deltaParam`. -/
theorem deltaParam_eq : deltaParam = 1 / 65 := rfl

/-- An undirected simple graph with edges labeled positive (`⟨+⟩`), negative (`⟨-⟩`), or empty. -/
@[ext]
structure SignedGraph (V : Type*) where
  /-- The graph `G^{⟨+⟩}` of positive edges. -/
  pos : SimpleGraph V
  /-- The graph `G^{⟨-⟩}` of negative edges. -/
  neg : SimpleGraph V
  /-- Positive and negative edge sets are disjoint. -/
  disjoint : Disjoint pos neg

namespace SignedGraph

variable {V : Type*}

/-- Positive and negative adjacency are mutually exclusive. -/
theorem not_neg_adj_of_pos {G : SignedGraph V} {u v : V} (h : G.pos.Adj u v) : ¬ G.neg.Adj u v := by
  intro hn
  have hle : G.pos ⊓ G.neg = ⊥ := disjoint_iff.mp G.disjoint
  have hbot : (⊥ : SimpleGraph V).Adj u v := by
    rw [← hle]
    exact ⟨h, hn⟩
  exact hbot

/-- Negative and positive adjacency are mutually exclusive. -/
theorem not_pos_adj_of_neg {G : SignedGraph V} {u v : V} (h : G.neg.Adj u v) : ¬ G.pos.Adj u v :=
  fun hp => not_neg_adj_of_pos hp h

/-- The graph `G^0` of empty (missing) edges between distinct vertices. -/
@[expose] def emptyGraph (G : SignedGraph V) : SimpleGraph V :=
  (G.pos ⊔ G.neg)ᶜ

/-- Adjacency in the empty-edge graph `G^0`. -/
theorem emptyGraph_adj_iff (G : SignedGraph V) {u v : V} :
    G.emptyGraph.Adj u v ↔ u ≠ v ∧ ¬ G.pos.Adj u v ∧ ¬ G.neg.Adj u v := by
  simp only [emptyGraph, SimpleGraph.compl_adj, SimpleGraph.sup_adj, not_or]

/-- A signed graph is complete if every pair of distinct vertices is joined by a positive or
negative edge (no empty edges). -/
def IsComplete (G : SignedGraph V) : Prop :=
  G.emptyGraph = ⊥

/-- Characterization of completeness in terms of positive and negative adjacency. -/
theorem isComplete_iff (G : SignedGraph V) :
    G.IsComplete ↔ ∀ u v : V, u ≠ v → G.pos.Adj u v ∨ G.neg.Adj u v := by
  rw [IsComplete, SimpleGraph.eq_bot_iff_forall_not_adj]
  constructor
  · intro h u v huv
    have hna := h u v
    rw [emptyGraph_adj_iff] at hna
    by_contra hnone
    push Not at hnone
    exact hna ⟨huv, hnone.1, hnone.2⟩
  · intro h u v hadj
    rw [emptyGraph_adj_iff] at hadj
    rcases h u v hadj.1 with hp | hn
    · exact hadj.2.1 hp
    · exact hadj.2.2 hn

/-- The signed graph induced on a subset of vertices `U : Set V`. -/
@[expose, simps]
def induce (G : SignedGraph V) (U : Set V) : SignedGraph U where
  pos := G.pos.induce U
  neg := G.neg.induce U
  disjoint := by
    rw [disjoint_iff]
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.inf_adj, SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false, not_and]
    exact fun hp hn => G.not_neg_adj_of_pos hp hn

/-- The signed graph induced on a `Finset V`. -/
abbrev induceFinset (G : SignedGraph V) (U : Finset V) : SignedGraph U :=
  G.induce (U : Set V)

instance instDecidableRelInducePos (G : SignedGraph V) [DecidableRel G.pos.Adj] (U : Set V) :
    DecidableRel (G.induce U).pos.Adj :=
  fun u v => inferInstanceAs (Decidable (G.pos.Adj u.1 v.1))

instance instDecidableRelInduceNeg (G : SignedGraph V) [DecidableRel G.neg.Adj] (U : Set V) :
    DecidableRel (G.induce U).neg.Adj :=
  fun u v => inferInstanceAs (Decidable (G.neg.Adj u.1 v.1))

/-- A signed graph `G` with bad-vertex set `B` is good-complete if all distinct good vertices are
adjacent (positively or negatively) and all distinct bad vertices are positively adjacent. -/
structure IsGoodComplete (G : SignedGraph V) (B : Finset V) : Prop where
  /-- Every pair of distinct good vertices is joined by a positive or negative edge. -/
  good_adj : ∀ u v : V, u ∉ B → v ∉ B → u ≠ v → G.pos.Adj u v ∨ G.neg.Adj u v
  /-- Every pair of distinct bad vertices is joined by a positive edge. -/
  bad_pos : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → G.pos.Adj u v

/-- A reduced signed graph `ℍ` (as produced by Step 1 of `bad_cluster`) is good-complete and has
each good vertex incident to either only positive or only negative edges toward `B`. -/
structure IsReducedGraph (G : SignedGraph V) (B : Finset V) : Prop where
  /-- `G` is good-complete with respect to `B`. -/
  goodComplete : G.IsGoodComplete B
  /-- Each good vertex has either no positive edges or no negative edges to `B`. -/
  pure_sign : ∀ v : V, v ∉ B → (∀ b ∈ B, ¬ G.pos.Adj v b) ∨ (∀ b ∈ B, ¬ G.neg.Adj v b)

/-- A complete signed graph is good-complete with `B = ∅`. -/
theorem isGoodComplete_empty_of_isComplete {G : SignedGraph V} (hG : G.IsComplete) :
    G.IsGoodComplete ∅ :=
  ⟨fun u v _ _ huv => (G.isComplete_iff.mp hG) u v huv,
   fun _ hu => absurd hu (Finset.notMem_empty _)⟩

/-- A complete signed graph is reduced with `B = ∅`. -/
theorem isReducedGraph_empty_of_isComplete {G : SignedGraph V} (hG : G.IsComplete) :
    G.IsReducedGraph ∅ :=
  ⟨G.isGoodComplete_empty_of_isComplete hG,
   fun _ _ => Or.inl fun _ hb => absurd hb (Finset.notMem_empty _)⟩

/-- A vertex cover of `G^0` makes the remaining vertices induce a complete signed graph. -/
theorem isComplete_induceFinset_of_isVertexCover {G : SignedGraph V}
    {B : Finset V} (hB : G.emptyGraph.IsVertexCover (B : Set V)) {U : Finset V}
    (hU : Disjoint U B) : (G.induceFinset U).IsComplete := by
  rw [isComplete_iff]
  intro ⟨u, hu⟩ ⟨v, hv⟩ huv
  have hne : u ≠ v := fun h => huv (Subtype.ext h)
  by_contra hnone
  push Not at hnone
  have hemp : G.emptyGraph.Adj u v := (G.emptyGraph_adj_iff).mpr ⟨hne, hnone.1, hnone.2⟩
  rcases hB hemp with huB | hvB
  · exact Finset.disjoint_left.mp hU hu huB
  · exact Finset.disjoint_left.mp hU hv hvB

section EdgesBetween

/-- Ordered positive edges `(u, v) ∈ A × B` with `G.pos.Adj u v`. For disjoint `A` and `B`,
this has cardinality `|E^+(A, B)|`. -/
def posEdgesBetween (G : SignedGraph V) [DecidableRel G.pos.Adj] (A B : Finset V) :
    Finset (V × V) :=
  (A ×ˢ B).filter fun p => G.pos.Adj p.1 p.2

/-- Ordered negative edges `(u, v) ∈ A × B` with `G.neg.Adj u v`. For disjoint `A` and `B`,
this has cardinality `|E^-(A, B)|`. -/
def negEdgesBetween (G : SignedGraph V) [DecidableRel G.neg.Adj] (A B : Finset V) :
    Finset (V × V) :=
  (A ×ˢ B).filter fun p => G.neg.Adj p.1 p.2

@[simp]
theorem mem_posEdgesBetween (G : SignedGraph V) [DecidableRel G.pos.Adj] {A B : Finset V}
    {p : V × V} : p ∈ G.posEdgesBetween A B ↔ p.1 ∈ A ∧ p.2 ∈ B ∧ G.pos.Adj p.1 p.2 := by
  simp [posEdgesBetween, and_assoc]

@[simp]
theorem mem_negEdgesBetween (G : SignedGraph V) [DecidableRel G.neg.Adj] {A B : Finset V}
    {p : V × V} : p ∈ G.negEdgesBetween A B ↔ p.1 ∈ A ∧ p.2 ∈ B ∧ G.neg.Adj p.1 p.2 := by
  simp [negEdgesBetween, and_assoc]

@[simp]
theorem posEdgesBetween_empty_left (G : SignedGraph V) [DecidableRel G.pos.Adj] (B : Finset V) :
    G.posEdgesBetween ∅ B = ∅ := by
  ext p; simp

@[simp]
theorem negEdgesBetween_empty_left (G : SignedGraph V) [DecidableRel G.neg.Adj] (B : Finset V) :
    G.negEdgesBetween ∅ B = ∅ := by
  ext p; simp

/-- `posEdgesBetween` is bounded above by the product of cardinalities. -/
theorem card_posEdgesBetween_le (G : SignedGraph V) [DecidableRel G.pos.Adj] (A B : Finset V) :
    (G.posEdgesBetween A B).card ≤ A.card * B.card :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_product A B)

/-- `negEdgesBetween` is bounded above by the product of cardinalities. -/
theorem card_negEdgesBetween_le (G : SignedGraph V) [DecidableRel G.neg.Adj] (A B : Finset V) :
    (G.negEdgesBetween A B).card ≤ A.card * B.card :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_product A B)

/-- Monotonicity of `posEdgesBetween` in both arguments. -/
theorem card_posEdgesBetween_mono (G : SignedGraph V) [DecidableRel G.pos.Adj]
    {A₁ A₂ B₁ B₂ : Finset V} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    (G.posEdgesBetween A₁ B₁).card ≤ (G.posEdgesBetween A₂ B₂).card := by
  refine Finset.card_le_card fun p hp => ?_
  simp only [mem_posEdgesBetween] at hp ⊢
  exact ⟨hA hp.1, hB hp.2.1, hp.2.2⟩

/-- Monotonicity of `negEdgesBetween` in both arguments. -/
theorem card_negEdgesBetween_mono (G : SignedGraph V) [DecidableRel G.neg.Adj]
    {A₁ A₂ B₁ B₂ : Finset V} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    (G.negEdgesBetween A₁ B₁).card ≤ (G.negEdgesBetween A₂ B₂).card := by
  refine Finset.card_le_card fun p hp => ?_
  simp only [mem_negEdgesBetween] at hp ⊢
  exact ⟨hA hp.1, hB hp.2.1, hp.2.2⟩

/-- Subadditivity of `posEdgesBetween` on right-hand union. -/
theorem card_posEdgesBetween_union_right_le [DecidableEq V] (G : SignedGraph V)
    [DecidableRel G.pos.Adj] (A B₁ B₂ : Finset V) :
    (G.posEdgesBetween A (B₁ ∪ B₂)).card ≤
      (G.posEdgesBetween A B₁).card + (G.posEdgesBetween A B₂).card := by
  have hsub : G.posEdgesBetween A (B₁ ∪ B₂) ⊆
      G.posEdgesBetween A B₁ ∪ G.posEdgesBetween A B₂ := by
    intro p hp
    simp only [mem_posEdgesBetween, Finset.mem_union] at hp ⊢
    rcases hp.2.1 with h1 | h2
    · exact Or.inl ⟨hp.1, h1, hp.2.2⟩
    · exact Or.inr ⟨hp.1, h2, hp.2.2⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Subadditivity of `negEdgesBetween` on right-hand union. -/
theorem card_negEdgesBetween_union_right_le [DecidableEq V] (G : SignedGraph V)
    [DecidableRel G.neg.Adj] (A B₁ B₂ : Finset V) :
    (G.negEdgesBetween A (B₁ ∪ B₂)).card ≤
      (G.negEdgesBetween A B₁).card + (G.negEdgesBetween A B₂).card := by
  have hsub : G.negEdgesBetween A (B₁ ∪ B₂) ⊆
      G.negEdgesBetween A B₁ ∪ G.negEdgesBetween A B₂ := by
    intro p hp
    simp only [mem_negEdgesBetween, Finset.mem_union] at hp ⊢
    rcases hp.2.1 with h1 | h2
    · exact Or.inl ⟨hp.1, h1, hp.2.2⟩
    · exact Or.inr ⟨hp.1, h2, hp.2.2⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Additivity of `posEdgesBetween` over disjoint right-hand union. -/
theorem card_posEdgesBetween_union_right [DecidableEq V] (G : SignedGraph V)
    [DecidableRel G.pos.Adj] (A B₁ B₂ : Finset V) (hdisj : Disjoint B₁ B₂) :
    (G.posEdgesBetween A (B₁ ∪ B₂)).card =
      (G.posEdgesBetween A B₁).card + (G.posEdgesBetween A B₂).card := by
  have heq : G.posEdgesBetween A (B₁ ∪ B₂) =
      G.posEdgesBetween A B₁ ∪ G.posEdgesBetween A B₂ := by
    ext ⟨u, v⟩
    simp only [mem_posEdgesBetween, Finset.mem_union]
    tauto
  rw [heq, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro ⟨u, v⟩ h1 h2
  simp only [mem_posEdgesBetween] at h1 h2
  exact Finset.disjoint_left.mp hdisj h1.2.1 h2.2.1

/-- Additivity of `negEdgesBetween` over disjoint right-hand union. -/
theorem card_negEdgesBetween_union_right [DecidableEq V] (G : SignedGraph V)
    [DecidableRel G.neg.Adj] (A B₁ B₂ : Finset V) (hdisj : Disjoint B₁ B₂) :
    (G.negEdgesBetween A (B₁ ∪ B₂)).card =
      (G.negEdgesBetween A B₁).card + (G.negEdgesBetween A B₂).card := by
  have heq : G.negEdgesBetween A (B₁ ∪ B₂) =
      G.negEdgesBetween A B₁ ∪ G.negEdgesBetween A B₂ := by
    ext ⟨u, v⟩
    simp only [mem_negEdgesBetween, Finset.mem_union]
    tauto
  rw [heq, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro ⟨u, v⟩ h1 h2
  simp only [mem_negEdgesBetween] at h1 h2
  exact Finset.disjoint_left.mp hdisj h1.2.1 h2.2.1

end EdgesBetween

section FiniteNeighborhoods

variable [Fintype V]

/-- Positive neighborhood `N^+(u)` of a vertex `u`. -/
def posNeighbors (G : SignedGraph V) [DecidableRel G.pos.Adj] (u : V) : Finset V :=
  Finset.univ.filter fun v => G.pos.Adj u v

/-- Negative neighborhood `N^-(u)` of a vertex `u`. -/
def negNeighbors (G : SignedGraph V) [DecidableRel G.neg.Adj] (u : V) : Finset V :=
  Finset.univ.filter fun v => G.neg.Adj u v

/-- Empty neighborhood `N^0(u)` of a vertex `u`. -/
def emptyNeighbors [DecidableEq V] (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (u : V) : Finset V :=
  Finset.univ.filter fun v => u ≠ v ∧ ¬ G.pos.Adj u v ∧ ¬ G.neg.Adj u v

/-- Closed positive neighborhood `N^+[u] = N^+(u) ∪ {u}`. -/
def closedPosNeighbors [DecidableEq V] (G : SignedGraph V) [DecidableRel G.pos.Adj]
    (u : V) : Finset V :=
  insert u (G.posNeighbors u)

/-- Positive neighbors `N^+(S) = (⋃ v ∈ S, N^+(v)) \ S` of a vertex set `S`. -/
def posNeighborsSet [DecidableEq V] (G : SignedGraph V) [DecidableRel G.pos.Adj]
    (S : Finset V) : Finset V :=
  (S.biUnion fun v => G.posNeighbors v) \ S

/-- Negative neighbors `N^-(S) = (⋃ v ∈ S, N^-(v)) \ S` of a vertex set `S`. -/
def negNeighborsSet [DecidableEq V] (G : SignedGraph V) [DecidableRel G.neg.Adj]
    (S : Finset V) : Finset V :=
  (S.biUnion fun v => G.negNeighbors v) \ S

/-- Undirected positive edges with both endpoints in `C`. -/
def posEdgesWithin [DecidableEq V] (G : SignedGraph V) [DecidableRel G.pos.Adj] (C : Finset V) :
    Finset (Sym2 V) :=
  G.pos.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ C

/-- Undirected negative edges with both endpoints in `C`. -/
def negEdgesWithin [DecidableEq V] (G : SignedGraph V) [DecidableRel G.neg.Adj] (C : Finset V) :
    Finset (Sym2 V) :=
  G.neg.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ C

@[simp]
theorem mem_posNeighbors (G : SignedGraph V) [DecidableRel G.pos.Adj] {u v : V} :
    v ∈ G.posNeighbors u ↔ G.pos.Adj u v := by
  simp [posNeighbors]

@[simp]
theorem mem_negNeighbors (G : SignedGraph V) [DecidableRel G.neg.Adj] {u v : V} :
    v ∈ G.negNeighbors u ↔ G.neg.Adj u v := by
  simp [negNeighbors]

@[simp]
theorem mem_closedPosNeighbors [DecidableEq V] (G : SignedGraph V) [DecidableRel G.pos.Adj]
    {u v : V} : v ∈ G.closedPosNeighbors u ↔ v = u ∨ G.pos.Adj u v := by
  simp [closedPosNeighbors]

@[simp]
theorem mem_posNeighborsSet [DecidableEq V] (G : SignedGraph V) [DecidableRel G.pos.Adj]
    {S : Finset V} {v : V} :
    v ∈ G.posNeighborsSet S ↔ (∃ u ∈ S, G.pos.Adj u v) ∧ v ∉ S := by
  simp [posNeighborsSet]

@[simp]
theorem mem_negNeighborsSet [DecidableEq V] (G : SignedGraph V) [DecidableRel G.neg.Adj]
    {S : Finset V} {v : V} :
    v ∈ G.negNeighborsSet S ↔ (∃ u ∈ S, G.neg.Adj u v) ∧ v ∉ S := by
  simp [negNeighborsSet]

@[simp]
theorem mem_posEdgesWithin [DecidableEq V] (G : SignedGraph V) [DecidableRel G.pos.Adj]
    {C : Finset V} {e : Sym2 V} :
    e ∈ G.posEdgesWithin C ↔ e ∈ G.pos.edgeFinset ∧ ∀ v ∈ e, v ∈ C := by
  simp [posEdgesWithin]

@[simp]
theorem mem_negEdgesWithin [DecidableEq V] (G : SignedGraph V) [DecidableRel G.neg.Adj]
    {C : Finset V} {e : Sym2 V} :
    e ∈ G.negEdgesWithin C ↔ e ∈ G.neg.edgeFinset ∧ ∀ v ∈ e, v ∈ C := by
  simp [negEdgesWithin]

/-- Positive and negative neighborhoods of any vertex are disjoint. -/
theorem disjoint_posNeighbors_negNeighbors (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (u : V) : Disjoint (G.posNeighbors u) (G.negNeighbors u) := by
  rw [Finset.disjoint_left]
  intro v hp hn
  exact G.not_neg_adj_of_pos ((mem_posNeighbors G).mp hp) ((mem_negNeighbors G).mp hn)

private theorem card_biUnion_image_pair {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (f : α → Finset β) :
    (A.biUnion fun u => (f u).image (fun v => (u, v))).card = ∑ u ∈ A, (f u).card := by
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ => ?_
    exact Finset.card_image_of_injective _ fun _ _ hab => (Prod.mk.inj hab).2
  · intro u₁ _ u₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

/-- Cardinality of `posEdgesBetween A B` as a sum over `A`. -/
theorem card_posEdgesBetween_eq_sum_left [DecidableEq V] (G : SignedGraph V)
    [DecidableRel G.pos.Adj] (A B : Finset V) :
    (G.posEdgesBetween A B).card = ∑ u ∈ A, (G.posNeighbors u ∩ B).card := by
  have hbi : G.posEdgesBetween A B =
      A.biUnion fun u => (G.posNeighbors u ∩ B).image (fun v => (u, v)) := by
    ext ⟨u, v⟩
    simp only [mem_posEdgesBetween, Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter,
      mem_posNeighbors, Prod.mk.injEq]
    constructor
    · rintro ⟨hu, hv, hadj⟩
      exact ⟨u, hu, v, ⟨hadj, hv⟩, rfl, rfl⟩
    · rintro ⟨u', hu', v', ⟨hadj, hv'⟩, rfl, rfl⟩
      exact ⟨hu', hv', hadj⟩
  rw [hbi, card_biUnion_image_pair]

/-- Cardinality of `posEdgesBetween A B` as a sum over `B`. -/
theorem card_posEdgesBetween_eq_sum_right [DecidableEq V] (G : SignedGraph V)
    [DecidableRel G.pos.Adj] (A B : Finset V) :
    (G.posEdgesBetween A B).card = ∑ v ∈ B, (G.posNeighbors v ∩ A).card := by
  have hsym : (G.posEdgesBetween A B).card = (G.posEdgesBetween B A).card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [mem_posEdgesBetween, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [mem_posEdgesBetween, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
  rw [hsym, card_posEdgesBetween_eq_sum_left]

/-- Cardinality of `negEdgesBetween A B` as a sum over `A`. -/
theorem card_negEdgesBetween_eq_sum_left [DecidableEq V] (G : SignedGraph V)
    [DecidableRel G.neg.Adj] (A B : Finset V) :
    (G.negEdgesBetween A B).card = ∑ u ∈ A, (G.negNeighbors u ∩ B).card :=
  let G' : SignedGraph V := ⟨G.neg, G.pos, G.disjoint.symm⟩
  card_posEdgesBetween_eq_sum_left G' A B

/-- Cardinality of `negEdgesBetween A B` as a sum over `B`. -/
theorem card_negEdgesBetween_eq_sum_right [DecidableEq V] (G : SignedGraph V)
    [DecidableRel G.neg.Adj] (A B : Finset V) :
    (G.negEdgesBetween A B).card = ∑ v ∈ B, (G.negNeighbors v ∩ A).card :=
  let G' : SignedGraph V := ⟨G.neg, G.pos, G.disjoint.symm⟩
  card_posEdgesBetween_eq_sum_right G' A B

/-- Double-counting `2 * |negEdgesWithin C|` equals `|negEdgesBetween C C|`. -/
theorem two_mul_card_negEdgesWithin [DecidableEq V] (G : SignedGraph V) [DecidableRel G.neg.Adj]
    (C : Finset V) :
    2 * (G.negEdgesWithin C).card = (G.negEdgesBetween C C).card := by
  have hcard : (G.negEdgesBetween C C).card =
      ∑ e ∈ G.negEdgesWithin C, ((G.negEdgesBetween C C).filter fun p => s(p.1, p.2) = e).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨u, v⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter, mem_negEdgesWithin, mem_negEdgesBetween,
        SimpleGraph.mem_edgeFinset]
      constructor
      · intro h
        refine ⟨s(u, v), ⟨h.2.2, ?_⟩, h, rfl⟩
        intro w hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact h.1
        · exact h.2.1
      · rintro ⟨_, _, h, _⟩
        exact h
    · intro e₁ _ e₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact hne (hp₁.2.symm.trans hp₂.2)
  rw [hcard]
  have htwo : ∀ e ∈ G.negEdgesWithin C,
      ((G.negEdgesBetween C C).filter fun p => s(p.1, p.2) = e).card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_negEdgesWithin, SimpleGraph.mem_edgeFinset] at he
      have huv : G.neg.Adj u v := he.1
      have hne : u ≠ v := huv.ne
      have hu : u ∈ C := he.2 u (Sym2.mem_mk_left u v)
      have hv : v ∈ C := he.2 v (Sym2.mem_mk_right u v)
      have hset : ((G.negEdgesBetween C C).filter fun p => s(p.1, p.2) = s(u, v)) =
          {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, mem_negEdgesBetween, Sym2.eq_iff, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨hu, hv, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hv, hu, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair]
      intro hpair
      exact hne (Prod.mk.inj hpair).1
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Double-counting `2 * |posEdgesWithin C|` equals `|posEdgesBetween C C|`. -/
theorem two_mul_card_posEdgesWithin [DecidableEq V] (G : SignedGraph V) [DecidableRel G.pos.Adj]
    (C : Finset V) :
    2 * (G.posEdgesWithin C).card = (G.posEdgesBetween C C).card := by
  let G' : SignedGraph V := ⟨G.neg, G.pos, G.disjoint.symm⟩
  exact two_mul_card_negEdgesWithin G' C

/-- Split `negEdgesWithin C` into edges inside `B`, between `B` and `C \ B`, and inside `C \ B`,
for `B ⊆ C`. -/
theorem card_negEdgesWithin_split [DecidableEq V] (G : SignedGraph V) [DecidableRel G.neg.Adj]
    {B C : Finset V} (hBC : B ⊆ C) :
    (G.negEdgesWithin C).card =
      (G.negEdgesWithin B).card + (G.negEdgesBetween B (C \ B)).card +
      (G.negEdgesWithin (C \ B)).card := by
  let R := C \ B
  have h2 := two_mul_card_negEdgesWithin G C
  have h2B := two_mul_card_negEdgesWithin G B
  have h2R := two_mul_card_negEdgesWithin G R
  have hC : C = B ∪ R := (Finset.union_sdiff_of_subset hBC).symm
  have hdisj : Disjoint B R := Finset.disjoint_sdiff
  have hL : ∀ X : Finset V, (G.negEdgesBetween (B ∪ R) X).card =
      (G.negEdgesBetween B X).card + (G.negEdgesBetween R X).card := by
    intro X
    rw [card_negEdgesBetween_eq_sum_left, Finset.sum_union hdisj,
      ← card_negEdgesBetween_eq_sum_left, ← card_negEdgesBetween_eq_sum_left]
  have hsplit : (G.negEdgesBetween C C).card =
      (G.negEdgesBetween B B).card + (G.negEdgesBetween B R).card +
      (G.negEdgesBetween R B).card + (G.negEdgesBetween R R).card := by
    conv_lhs => rw [hC]
    rw [card_negEdgesBetween_union_right G (B ∪ R) B R hdisj, hL B, hL R]
    omega
  have hsym : (G.negEdgesBetween R B).card = (G.negEdgesBetween B R).card := by
    rw [card_negEdgesBetween_eq_sum_right, ← card_negEdgesBetween_eq_sum_left]
  change (G.negEdgesWithin C).card =
    (G.negEdgesWithin B).card + (G.negEdgesBetween B R).card + (G.negEdgesWithin R).card
  omega

/-- Every positive edge inside `C` has cardinality bounded by `|C| * (|C| - 1) / 2`. -/
theorem two_mul_card_posEdgesWithin_le [DecidableEq V] (G : SignedGraph V) [DecidableRel G.pos.Adj]
    (C : Finset V) : 2 * (G.posEdgesWithin C).card ≤ C.card * (C.card - 1) := by
  rw [two_mul_card_posEdgesWithin, card_posEdgesBetween_eq_sum_left]
  calc ∑ u ∈ C, (G.posNeighbors u ∩ C).card
      ≤ ∑ _u ∈ C, (C.card - 1) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hsub : G.posNeighbors u ∩ C ⊆ C.erase u := by
          intro v hv
          simp only [Finset.mem_inter, mem_posNeighbors, Finset.mem_erase] at hv ⊢
          exact ⟨hv.1.ne', hv.2⟩
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hu])
    _ = C.card * (C.card - 1) := by simp

end FiniteNeighborhoods

end SignedGraph

/-! ### Clusterings and Disagreements -/

/-- A clustering of a finite vertex set `V` is a `Finpartition` of `Finset.univ`. -/
abbrev Clustering (V : Type*) [Fintype V] [DecidableEq V] :=
  Finpartition (Finset.univ : Finset V)

section ClusteringAPI

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A clustering `𝒞` respects a vertex subset `B` if all vertices of `B` lie in the same cluster. -/
@[expose] def IsRespecting (B : Finset V) (𝒞 : Clustering V) : Prop :=
  ∀ u ∈ B, ∀ v ∈ B, 𝒞.part u = 𝒞.part v

instance instDecidableIsRespecting (B : Finset V) (𝒞 : Clustering V) :
    Decidable (IsRespecting B 𝒞) :=
  inferInstanceAs (Decidable (∀ u ∈ B, ∀ v ∈ B, 𝒞.part u = 𝒞.part v))

/-- Every clustering respects `∅`. -/
@[simp]
theorem isRespecting_empty (𝒞 : Clustering V) : IsRespecting ∅ 𝒞 :=
  fun _ hu => absurd hu (Finset.notMem_empty _)

/-- For nonempty `B`, `IsRespecting B 𝒞` holds iff `B` is contained in a single cluster of `𝒞`. -/
theorem isRespecting_iff_exists_subset {B : Finset V} (hB : B.Nonempty) (𝒞 : Clustering V) :
    IsRespecting B 𝒞 ↔ ∃ C ∈ 𝒞.parts, B ⊆ C := by
  constructor
  · intro h
    obtain ⟨b₀, hb₀⟩ := hB
    refine ⟨𝒞.part b₀, 𝒞.part_mem.mpr (Finset.mem_univ b₀), fun b hb => ?_⟩
    rw [← h b hb b₀ hb₀]
    exact 𝒞.mem_part (Finset.mem_univ b)
  · rintro ⟨C, hC, hBC⟩ u hu v hv
    rw [𝒞.part_eq_of_mem hC (hBC hu), 𝒞.part_eq_of_mem hC (hBC hv)]

/-- The indiscrete clustering placing all vertices in one cluster (when `V` is nonempty), or the
empty partition when `V` is empty. -/
def indiscreteClustering : Clustering V :=
  if h : (Finset.univ : Finset V).Nonempty then
    Finpartition.indiscrete h.ne_empty
  else
    (Finpartition.empty (Finset V)).copy (by
      have hemp : (Finset.univ : Finset V) = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      exact hemp.symm)

/-- The indiscrete clustering respects every vertex subset `B`. -/
theorem isRespecting_indiscreteClustering (B : Finset V) :
    IsRespecting B (indiscreteClustering : Clustering V) := by
  intro u hu v hv
  have hne : (Finset.univ : Finset V).Nonempty := ⟨u, Finset.mem_univ u⟩
  have hind : (indiscreteClustering : Clustering V) = Finpartition.indiscrete hne.ne_empty := by
    simp [indiscreteClustering, hne]
  rw [hind]
  have hpart : ∀ x : V, (Finpartition.indiscrete hne.ne_empty).part x = Finset.univ := by
    intro x
    exact Finpartition.part_eq_of_mem _ (Finset.mem_singleton_self _) (Finset.mem_univ x)
  rw [hpart u, hpart v]

/-- Positive mistakes of clustering `𝒞` in `G`: positive edges with endpoints in different
clusters. -/
def SignedGraph.posMistakes (G : SignedGraph V) [DecidableRel G.pos.Adj] (𝒞 : Clustering V) : ℕ :=
  (G.pos.edgeFinset.filter fun e =>
    Sym2.lift ⟨fun u v => decide (𝒞.part u ≠ 𝒞.part v), fun _ _ => by simp [ne_comm]⟩ e = true).card

/-- Negative mistakes of clustering `𝒞` in `G`: negative edges with endpoints in the same
cluster. -/
def SignedGraph.negMistakes (G : SignedGraph V) [DecidableRel G.neg.Adj] (𝒞 : Clustering V) : ℕ :=
  (G.neg.edgeFinset.filter fun e =>
    Sym2.lift ⟨fun u v => decide (𝒞.part u = 𝒞.part v), fun _ _ => by simp [eq_comm]⟩ e = true).card

/-- Total mistakes `m_G(𝒞)` made by clustering `𝒞` in signed graph `G`. -/
def SignedGraph.mistakes (G : SignedGraph V) [DecidableRel G.pos.Adj] [DecidableRel G.neg.Adj]
    (𝒞 : Clustering V) : ℕ :=
  G.posMistakes 𝒞 + G.negMistakes 𝒞

/-- Number of mistakes of clustering `𝒞` incident to vertex `v`: negative neighbors inside `𝒞(v)`
plus positive neighbors outside `𝒞(v)`. -/
def SignedGraph.vertexMistakes (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (𝒞 : Clustering V) (v : V) : ℕ :=
  (G.negNeighbors v ∩ 𝒞.part v).card + (G.posNeighbors v \ 𝒞.part v).card

/-- `mistakes` equals `posMistakes + negMistakes`. -/
theorem SignedGraph.mistakes_eq_add (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (𝒞 : Clustering V) :
    G.mistakes 𝒞 = G.posMistakes 𝒞 + G.negMistakes 𝒞 := by rfl

/-- `vertexMistakes` equals internal negative degree plus external positive degree. -/
theorem SignedGraph.vertexMistakes_eq_add (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (𝒞 : Clustering V) (v : V) :
    G.vertexMistakes 𝒞 v =
      (G.negNeighbors v ∩ 𝒞.part v).card + (G.posNeighbors v \ 𝒞.part v).card := by rfl

/-- Filter characterization of `posMistakes`. -/
theorem SignedGraph.posMistakes_eq_card_filter (G : SignedGraph V) [DecidableRel G.pos.Adj]
    (𝒞 : Clustering V) :
    G.posMistakes 𝒞 = (G.pos.edgeFinset.filter fun e =>
      Sym2.lift ⟨fun u v => decide (𝒞.part u ≠ 𝒞.part v),
        fun _ _ => by simp [ne_comm]⟩ e = true).card := by rfl

/-- Filter characterization of `negMistakes`. -/
theorem SignedGraph.negMistakes_eq_card_filter (G : SignedGraph V) [DecidableRel G.neg.Adj]
    (𝒞 : Clustering V) :
    G.negMistakes 𝒞 = (G.neg.edgeFinset.filter fun e =>
      Sym2.lift ⟨fun u v => decide (𝒞.part u = 𝒞.part v),
        fun _ _ => by simp [eq_comm]⟩ e = true).card := by rfl

/-- Sum over `Finset.univ` decomposed across the parts of a clustering. -/
theorem sum_univ_eq_sum_parts (𝒞 : Clustering V) {M : Type*} [AddCommMonoid M] (f : V → M) :
    ∑ v : V, f v = ∑ C ∈ 𝒞.parts, ∑ v ∈ C, f v := by
  have h := Finset.sum_biUnion (s := 𝒞.parts) (t := id) (f := f) 𝒞.supIndep.pairwiseDisjoint
  rw [𝒞.biUnion_parts] at h
  exact h

/-- Double-counting positive mistakes via ordered pairs across distinct clusters. -/
theorem SignedGraph.two_mul_posMistakes (G : SignedGraph V) [DecidableRel G.pos.Adj]
    (𝒞 : Clustering V) :
    2 * G.posMistakes 𝒞 = ∑ v : V, (G.posNeighbors v \ 𝒞.part v).card := by
  let P := (Finset.univ ×ˢ Finset.univ).filter fun p : V × V =>
    G.pos.Adj p.1 p.2 ∧ 𝒞.part p.1 ≠ 𝒞.part p.2
  have hP1 : P.card = ∑ v : V, (G.posNeighbors v \ 𝒞.part v).card := by
    have hbi : P = Finset.univ.biUnion fun u =>
        (G.posNeighbors u \ 𝒞.part u).image (fun v => (u, v)) := by
      ext ⟨u, v⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff, mem_posNeighbors, Prod.mk.injEq]
      constructor
      · rintro ⟨hadj, hne⟩
        refine ⟨u, v, ⟨hadj, fun hvu => hne ?_⟩, rfl, rfl⟩
        exact ((𝒞.mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ u)).mp hvu).symm
      · rintro ⟨u', v', ⟨hadj, hvn⟩, rfl, rfl⟩
        refine ⟨hadj, fun heq => hvn ?_⟩
        exact (𝒞.mem_part_iff_part_eq_part (Finset.mem_univ v') (Finset.mem_univ u')).mpr heq.symm
    rw [hbi, SignedGraph.card_biUnion_image_pair]
  rw [← hP1, posMistakes]
  let E := G.pos.edgeFinset.filter fun e =>
    Sym2.lift ⟨fun u v => decide (𝒞.part u ≠ 𝒞.part v), fun _ _ => by simp [ne_comm]⟩ e = true
  have hP2 : P.card = ∑ e ∈ E, (P.filter fun p => s(p.1, p.2) = e).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨u, v⟩
      simp only [P, E, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, SimpleGraph.mem_edgeFinset]
      constructor
      · intro h
        exact ⟨s(u, v), ⟨h.1, by simp [h.2]⟩, h, rfl⟩
      · rintro ⟨_, _, h, _⟩
        exact h
    · intro e₁ _ e₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact hne (hp₁.2.symm.trans hp₂.2)
  rw [hP2]
  have htwo : ∀ e ∈ E, (P.filter fun p => s(p.1, p.2) = e).card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [E, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
        decide_eq_true_eq] at he
      have hset : (P.filter fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨he.1, he.2⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨he.1.symm, he.2.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair]
      intro hpair
      exact he.1.ne (Prod.mk.inj hpair).1
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Double-counting negative mistakes via ordered pairs inside clusters. -/
theorem SignedGraph.two_mul_negMistakes (G : SignedGraph V) [DecidableRel G.neg.Adj]
    (𝒞 : Clustering V) :
    2 * G.negMistakes 𝒞 = ∑ v : V, (G.negNeighbors v ∩ 𝒞.part v).card := by
  let P := (Finset.univ ×ˢ Finset.univ).filter fun p : V × V =>
    G.neg.Adj p.1 p.2 ∧ 𝒞.part p.1 = 𝒞.part p.2
  have hP1 : P.card = ∑ v : V, (G.negNeighbors v ∩ 𝒞.part v).card := by
    have hbi : P = Finset.univ.biUnion fun u =>
        (G.negNeighbors u ∩ 𝒞.part u).image (fun v => (u, v)) := by
      ext ⟨u, v⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter, mem_negNeighbors, Prod.mk.injEq]
      constructor
      · rintro ⟨hadj, heq⟩
        refine ⟨u, v, ⟨hadj, ?_⟩, rfl, rfl⟩
        exact (𝒞.mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ u)).mpr heq.symm
      · rintro ⟨u', v', ⟨hadj, hvu⟩, rfl, rfl⟩
        refine ⟨hadj, ?_⟩
        exact ((𝒞.mem_part_iff_part_eq_part (Finset.mem_univ v') (Finset.mem_univ u')).mp hvu).symm
    rw [hbi, SignedGraph.card_biUnion_image_pair]
  rw [← hP1, negMistakes]
  let E := G.neg.edgeFinset.filter fun e =>
    Sym2.lift ⟨fun u v => decide (𝒞.part u = 𝒞.part v), fun _ _ => by simp [eq_comm]⟩ e = true
  have hP2 : P.card = ∑ e ∈ E, (P.filter fun p => s(p.1, p.2) = e).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨u, v⟩
      simp only [P, E, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, SimpleGraph.mem_edgeFinset]
      constructor
      · intro h
        exact ⟨s(u, v), ⟨h.1, by simp [h.2]⟩, h, rfl⟩
      · rintro ⟨_, _, h, _⟩
        exact h
    · intro e₁ _ e₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact hne (hp₁.2.symm.trans hp₂.2)
  rw [hP2]
  have htwo : ∀ e ∈ E, (P.filter fun p => s(p.1, p.2) = e).card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [E, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
        decide_eq_true_eq] at he
      have hset : (P.filter fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨he.1, he.2⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨he.1.symm, he.2.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair]
      intro hpair
      exact he.1.ne (Prod.mk.inj hpair).1
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Double-counting identity: `2 * m_G(𝒞) = ∑ v, vertexMistakes G 𝒞 v`. -/
theorem SignedGraph.two_mul_mistakes_eq_sum_vertexMistakes (G : SignedGraph V)
    [DecidableRel G.pos.Adj] [DecidableRel G.neg.Adj] (𝒞 : Clustering V) :
    2 * G.mistakes 𝒞 = ∑ v : V, G.vertexMistakes 𝒞 v := by
  simp only [mistakes, vertexMistakes, Finset.sum_add_distrib, ← two_mul_negMistakes,
    ← two_mul_posMistakes]
  omega

/-- Negative mistakes equal the sum of `negEdgesWithin` across all clusters of `𝒞`. -/
theorem SignedGraph.negMistakes_eq_sum_parts (G : SignedGraph V) [DecidableRel G.neg.Adj]
    (𝒞 : Clustering V) :
    G.negMistakes 𝒞 = ∑ C ∈ 𝒞.parts, (G.negEdgesWithin C).card := by
  have h2 : 2 * G.negMistakes 𝒞 = 2 * ∑ C ∈ 𝒞.parts, (G.negEdgesWithin C).card := by
    rw [two_mul_negMistakes, Finset.mul_sum, sum_univ_eq_sum_parts 𝒞]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [G.two_mul_card_negEdgesWithin C, G.card_negEdgesBetween_eq_sum_left C C]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [𝒞.part_eq_of_mem hC hv]
  omega

/-- Positive mistakes equal half the sum of `posEdgesBetween C (univ \ C)` across clusters `C`. -/
theorem SignedGraph.two_mul_posMistakes_eq_sum_parts (G : SignedGraph V) [DecidableRel G.pos.Adj]
    (𝒞 : Clustering V) :
    2 * G.posMistakes 𝒞 = ∑ C ∈ 𝒞.parts, (G.posEdgesBetween C (Finset.univ \ C)).card := by
  rw [two_mul_posMistakes, sum_univ_eq_sum_parts 𝒞]
  refine Finset.sum_congr rfl fun C hC => ?_
  rw [G.card_posEdgesBetween_eq_sum_left]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [𝒞.part_eq_of_mem hC hv]
  congr 1
  ext w
  simp [Finset.mem_inter, Finset.mem_sdiff]

/-- Positive edges crossing out of any cluster `C ∈ 𝒞.parts` are bounded by `posMistakes`. -/
theorem SignedGraph.card_posEdgesBetween_cluster_compl_le_posMistakes (G : SignedGraph V)
    [DecidableRel G.pos.Adj] (𝒞 : Clustering V) {C : Finset V} (hC : C ∈ 𝒞.parts) :
    (G.posEdgesBetween C (Finset.univ \ C)).card ≤ G.posMistakes 𝒞 := by
  rw [posMistakes]
  refine Finset.card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
  · intro ⟨u, v⟩ hp
    simp only [Finset.mem_coe, mem_posEdgesBetween, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at hp
    simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
      decide_eq_true_eq]
    refine ⟨hp.2.2, ?_⟩
    rw [𝒞.part_eq_of_mem hC hp.1]
    intro heq
    have hvC : v ∈ C := heq ▸ 𝒞.mem_part (Finset.mem_univ v)
    exact hp.2.1 hvC
  · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
    simp only [Finset.mem_coe, mem_posEdgesBetween, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at h₁ h₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h₁.1 h₂.2.1

/-- Negative edges within any cluster `C ∈ 𝒞.parts` are bounded by `negMistakes`. -/
theorem SignedGraph.card_negEdgesWithin_le_negMistakes (G : SignedGraph V) [DecidableRel G.neg.Adj]
    (𝒞 : Clustering V) {C : Finset V} (hC : C ∈ 𝒞.parts) :
    (G.negEdgesWithin C).card ≤ G.negMistakes 𝒞 := by
  rw [G.negMistakes_eq_sum_parts 𝒞]
  exact Finset.single_le_sum (f := fun D => (G.negEdgesWithin D).card)
    (fun _ _ => Nat.zero_le _) hC

/-- Positive edges between two disjoint sets `A, B` that lie in different clusters of `𝒞` are
bounded by `posMistakes G 𝒞`. -/
theorem SignedGraph.card_posEdgesBetween_le_posMistakes (G : SignedGraph V)
    [DecidableRel G.pos.Adj] (𝒞 : Clustering V) {A B : Finset V}
    (hsep : ∀ u ∈ A, ∀ v ∈ B, 𝒞.part u ≠ 𝒞.part v) :
    (G.posEdgesBetween A B).card ≤ G.posMistakes 𝒞 := by
  rw [posMistakes]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact hsep x hxA x hxB rfl
  refine Finset.card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
  · intro ⟨u, v⟩ hp
    simp only [Finset.mem_coe, mem_posEdgesBetween] at hp
    simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
      decide_eq_true_eq]
    exact ⟨hp.2.2, hsep u hp.1 v hp.2.1⟩
  · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
    simp only [Finset.mem_coe, mem_posEdgesBetween] at h₁ h₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h₁.1 (Finset.disjoint_right.mp hdisj h₂.2.1)

/-- Negative edges between two disjoint subsets of the same cluster are bounded by `negMistakes`. -/
theorem SignedGraph.card_negEdgesBetween_le_negMistakes (G : SignedGraph V)
    [DecidableRel G.neg.Adj] (𝒞 : Clustering V) {A B : Finset V} (hdisj : Disjoint A B)
    (hsame : ∀ u ∈ A, ∀ v ∈ B, 𝒞.part u = 𝒞.part v) :
    (G.negEdgesBetween A B).card ≤ G.negMistakes 𝒞 := by
  rw [negMistakes]
  refine Finset.card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
  · intro ⟨u, v⟩ hp
    simp only [Finset.mem_coe, mem_negEdgesBetween] at hp
    simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
      decide_eq_true_eq]
    exact ⟨hp.2.2, hsame u hp.1 v hp.2.1⟩
  · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
    simp only [Finset.mem_coe, mem_negEdgesBetween] at h₁ h₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h₁.1 (Finset.disjoint_right.mp hdisj h₂.2.1)

/-- Optimal mistake count `m_G(OPT(G))` over all clusterings of `G`. -/
noncomputable def SignedGraph.optMistakes (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] : ℕ :=
  sInf {m : ℕ | ∃ 𝒞 : Clustering V, G.mistakes 𝒞 = m}

/-- Optimal mistake count `m_G(OPT_B(G))` over clusterings keeping `B` in one cluster. -/
noncomputable def SignedGraph.optMistakesRespecting (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (B : Finset V) : ℕ :=
  sInf {m : ℕ | ∃ 𝒞 : Clustering V, IsRespecting B 𝒞 ∧ G.mistakes 𝒞 = m}

/-- There exists an optimal clustering achieving `G.optMistakes`. -/
theorem SignedGraph.exists_optClustering (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] : ∃ 𝒞 : Clustering V, G.mistakes 𝒞 = G.optMistakes := by
  have hne : {m : ℕ | ∃ 𝒞 : Clustering V, G.mistakes 𝒞 = m}.Nonempty :=
    ⟨G.mistakes indiscreteClustering, indiscreteClustering, rfl⟩
  exact Nat.sInf_mem hne

/-- `optMistakes` lower-bounds the mistakes of every clustering. -/
theorem SignedGraph.optMistakes_le (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (𝒞 : Clustering V) : G.optMistakes ≤ G.mistakes 𝒞 :=
  Nat.sInf_le ⟨𝒞, rfl⟩

/-- There exists an optimal `B`-respecting clustering achieving `G.optMistakesRespecting B`. -/
theorem SignedGraph.exists_optClusteringRespecting (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (B : Finset V) :
    ∃ 𝒞 : Clustering V, IsRespecting B 𝒞 ∧ G.mistakes 𝒞 = G.optMistakesRespecting B := by
  have hne : {m : ℕ | ∃ 𝒞 : Clustering V, IsRespecting B 𝒞 ∧ G.mistakes 𝒞 = m}.Nonempty :=
    ⟨G.mistakes indiscreteClustering, indiscreteClustering,
      isRespecting_indiscreteClustering B, rfl⟩
  exact Nat.sInf_mem hne

/-- `optMistakesRespecting` lower-bounds the mistakes of every `B`-respecting clustering. -/
theorem SignedGraph.optMistakesRespecting_le (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] {B : Finset V} {𝒞 : Clustering V} (h : IsRespecting B 𝒞) :
    G.optMistakesRespecting B ≤ G.mistakes 𝒞 :=
  Nat.sInf_le ⟨𝒞, h, rfl⟩

/-- `optMistakes G ≤ optMistakesRespecting G B`. -/
theorem SignedGraph.optMistakes_le_optMistakesRespecting (G : SignedGraph V)
    [DecidableRel G.pos.Adj] [DecidableRel G.neg.Adj] (B : Finset V) :
    G.optMistakes ≤ G.optMistakesRespecting B := by
  obtain ⟨𝒞, _, h𝒞⟩ := G.exists_optClusteringRespecting B
  exact h𝒞 ▸ G.optMistakes_le 𝒞

/-! ### `δ`-Goodness and `δ`-Cleanliness (`arXiv:2503.00281`, Section 3.2) -/

/-- A vertex `v` is `δ`-good with respect to `C` if `|N^-(v) ∩ C| ≤ δ |C|` and
`|N^+(v) ∩ Cᶜ| ≤ δ |C|`. -/
structure SignedGraph.IsDeltaGoodVertex (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (δ : ℝ) (C : Finset V) (v : V) : Prop where
  /-- Negative neighbors inside `C` are at most `δ |C|`. -/
  neg_le : ((G.negNeighbors v ∩ C).card : ℝ) ≤ δ * (C.card : ℝ)
  /-- Positive neighbors outside `C` are at most `δ |C|`. -/
  pos_le : ((G.posNeighbors v \ C).card : ℝ) ≤ δ * (C.card : ℝ)

/-- The bad-vertex set `B` is `δ`-good with respect to `C` (`B ⊆ C`) if
`|E^-(B, C \ B)| ≤ δ |B| |C|` and `|E^+(B, (V \ C) \ B)| ≤ δ |B| |C|`. -/
structure SignedGraph.IsDeltaGoodBadSet (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (δ : ℝ) (B C : Finset V) : Prop where
  /-- Negative edges between `B` and `C \ B` are at most `δ |B| |C|`. -/
  neg_le : ((G.negEdgesBetween B (C \ B)).card : ℝ) ≤ δ * (B.card : ℝ) * (C.card : ℝ)
  /-- Positive edges between `B` and `(V \ C) \ B` are at most `δ |B| |C|`. -/
  pos_le :
    ((G.posEdgesBetween B ((Finset.univ \ C) \ B)).card : ℝ) ≤ δ * (B.card : ℝ) * (C.card : ℝ)

/-- A cluster `C` is `δ`-clean (with respect to bad set `B`) if either `C ∩ B = ∅` and all
`v ∈ C` are `δ`-good w.r.t. `C`, or `B ⊆ C`, all `v ∈ C \ B` are `δ`-good w.r.t. `C`, and `B` is
`δ`-good w.r.t. `C`. -/
def SignedGraph.IsDeltaClean (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (δ : ℝ) (B C : Finset V) : Prop :=
  (Disjoint C B ∧ ∀ v ∈ C, G.IsDeltaGoodVertex δ C v) ∨
  (B ⊆ C ∧ (∀ v ∈ C \ B, G.IsDeltaGoodVertex δ C v) ∧ G.IsDeltaGoodBadSet δ B C)

/-- Equivalence unfolding `IsDeltaClean`. -/
theorem SignedGraph.isDeltaClean_iff (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (δ : ℝ) (B C : Finset V) :
    G.IsDeltaClean δ B C ↔
      (Disjoint C B ∧ ∀ v ∈ C, G.IsDeltaGoodVertex δ C v) ∨
      (B ⊆ C ∧ (∀ v ∈ C \ B, G.IsDeltaGoodVertex δ C v) ∧ G.IsDeltaGoodBadSet δ B C) := by
  rfl

/-- `δ`-goodness of a vertex is monotone in `δ`. -/
theorem SignedGraph.IsDeltaGoodVertex.mono {G : SignedGraph V} [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] {δ₁ δ₂ : ℝ} {C : Finset V} {v : V}
    (h : G.IsDeltaGoodVertex δ₁ C v) (hδ : δ₁ ≤ δ₂) : G.IsDeltaGoodVertex δ₂ C v :=
  ⟨h.neg_le.trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)),
   h.pos_le.trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))⟩

/-- `δ`-goodness of `B` is monotone in `δ`. -/
theorem SignedGraph.IsDeltaGoodBadSet.mono {G : SignedGraph V} [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] {δ₁ δ₂ : ℝ} {B C : Finset V}
    (h : G.IsDeltaGoodBadSet δ₁ B C) (hδ : δ₁ ≤ δ₂) : G.IsDeltaGoodBadSet δ₂ B C := by
  have hBC : (0 : ℝ) ≤ (B.card : ℝ) * (C.card : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · calc ((G.negEdgesBetween B (C \ B)).card : ℝ)
        ≤ δ₁ * (B.card : ℝ) * (C.card : ℝ) := h.neg_le
      _ = δ₁ * ((B.card : ℝ) * (C.card : ℝ)) := mul_assoc _ _ _
      _ ≤ δ₂ * ((B.card : ℝ) * (C.card : ℝ)) := mul_le_mul_of_nonneg_right hδ hBC
      _ = δ₂ * (B.card : ℝ) * (C.card : ℝ) := (mul_assoc _ _ _).symm
  · calc ((G.posEdgesBetween B ((Finset.univ \ C) \ B)).card : ℝ)
        ≤ δ₁ * (B.card : ℝ) * (C.card : ℝ) := h.pos_le
      _ = δ₁ * ((B.card : ℝ) * (C.card : ℝ)) := mul_assoc _ _ _
      _ ≤ δ₂ * ((B.card : ℝ) * (C.card : ℝ)) := mul_le_mul_of_nonneg_right hδ hBC
      _ = δ₂ * (B.card : ℝ) * (C.card : ℝ) := (mul_assoc _ _ _).symm

/-- `δ`-cleanliness is monotone in `δ`. -/
theorem SignedGraph.IsDeltaClean.mono {G : SignedGraph V} [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] {δ₁ δ₂ : ℝ} {B C : Finset V}
    (h : G.IsDeltaClean δ₁ B C) (hδ : δ₁ ≤ δ₂) : G.IsDeltaClean δ₂ B C := by
  rcases h with ⟨hd, hv⟩ | ⟨hBC, hv, hB⟩
  · exact Or.inl ⟨hd, fun v hvc => (hv v hvc).mono hδ⟩
  · exact Or.inr ⟨hBC, fun v hvc => (hv v hvc).mono hδ, hB.mono hδ⟩

/-- For `B ⊆ C`, `IsDeltaClean` unpacks to good-vertex and bad-set `δ`-goodness. -/
theorem SignedGraph.isDeltaClean_of_subset {G : SignedGraph V} [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] {δ : ℝ} {B C : Finset V} (hBC : B ⊆ C)
    (hclean : G.IsDeltaClean δ B C) :
    (∀ v ∈ C \ B, G.IsDeltaGoodVertex δ C v) ∧ G.IsDeltaGoodBadSet δ B C := by
  rcases hclean with ⟨hdisj, hv⟩ | ⟨_, hv, hB⟩
  · have hBe : B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro b hb
      exact Finset.disjoint_left.mp hdisj (hBC hb) hb
    subst hBe
    refine ⟨fun v hvc => hv v (Finset.sdiff_subset hvc), ⟨by simp, by simp⟩⟩
  · exact ⟨hv, hB⟩

/-- For `Disjoint C B`, `IsDeltaClean` unpacks to every `v ∈ C` being `δ`-good w.r.t. `C`. -/
theorem SignedGraph.isDeltaClean_of_disjoint {G : SignedGraph V} [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] {δ : ℝ} {B C : Finset V} (hdisj : Disjoint C B)
    (hclean : G.IsDeltaClean δ B C) : ∀ v ∈ C, G.IsDeltaGoodVertex δ C v := by
  rcases hclean with ⟨_, hv⟩ | ⟨_, hv, _⟩
  · exact hv
  · intro v hvC
    refine hv v (Finset.mem_sdiff.mpr ⟨hvC, ?_⟩)
    exact Finset.disjoint_left.mp hdisj hvC

end ClusteringAPI

end Papers.arxiv_2503_00281
