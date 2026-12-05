module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Bui, Luan Nguyen, Hoa T. Vu, "Fast and
   Simple Densest Subgraph with Predictions", arXiv:2505.12600,
   https://arxiv.org/abs/2505.12600. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Densest Subgraph with Predictions (`arXiv:2505.12600`)

This module defines the undirected subgraph density `d(H) = |E(H)| / |H|`, the clique-notion
density `g(H) = |E(H)|^2 / |H|`, the directed subgraph density
`d(S₁, S₂) = |E(S₁, S₂)| / √(|S₁| |S₂|)`, the greedy neighbor-count scores (`t`, `w_{S₁}`,
`w_{S₂}`), and top-`k` subset selection used in Algorithms 1 and 2 of
Thai Bui, Luan Nguyen, and Hoa T. Vu, *"Fast and Simple Densest Subgraph with Predictions"*
(`arXiv:2505.12600`).

## Main definitions

* `Papers.«arxiv-2505.12600».inducedEdgeCount`: number of edges `|E(H)|` induced by `H`.
* `Papers.«arxiv-2505.12600».subgraphDensity`: standard undirected density `|E(H)| / |H|`,
  bridged to `PaperLib`'s `SimpleGraph.inducedAverageDegree` and `SimpleGraph.maxAverageDegree`.
* `Papers.«arxiv-2505.12600».cliqueDensity`: quadratic density `g(H) = |E(H)|^2 / |H|`.
* `Papers.«arxiv-2505.12600».directedEdges`, `Papers.«arxiv-2505.12600».directedDensity`:
  directed cross-edge set `E(S₁, S₂)` and directed density `|E(S₁, S₂)| / √(|S₁| |S₂|)`.
* `Papers.«arxiv-2505.12600».undirectedScore`, `Papers.«arxiv-2505.12600».directedOutScore`,
  `Papers.«arxiv-2505.12600».directedInScore`: vertex scores `t(v)`, `w_{S₁}(v)`, `w_{S₂}(v)`.
* `Papers.«arxiv-2505.12600».IsTopKSubset`: specification of a top-`k` subset maximizing a score.

## Main results

* `Papers.«arxiv-2505.12600».subgraphDensity_eq_inducedAverageDegree_div_two`: links
  `subgraphDensity` to `PaperLib`'s `SimpleGraph.inducedAverageDegree`.
* `Papers.«arxiv-2505.12600».inducedEdgeCount_union_disjoint`: exact edge-count decomposition
  for disjoint unions of vertex subsets in simple graphs.
* `Papers.«arxiv-2505.12600».exists_isTopKSubset`,
  `Papers.«arxiv-2505.12600».sum_le_of_isTopKSubset`: existence and sum-optimality of top-`k`
  subsets.
-/

public section

namespace Papers.arxiv_2505_12600

open Finset

section Undirected

variable {V : Type*}

/-- Number of edges of a simple graph `G` with both endpoints in `H : Finset V`. -/
def inducedEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) : ℕ :=
  #(G.induce (H : Set V)).edgeFinset

/-- Standard undirected subgraph density `d(H) = |E(H)| / |H|` (Section 1, `main.tex:146`). -/
noncomputable def subgraphDensity (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) : ℝ :=
  (inducedEdgeCount G H : ℝ) / (#H : ℝ)

/-- Clique-notion subgraph density `g(H) = |E(H)|^2 / |H|` (Section 1, `main.tex:228`). -/
noncomputable def cliqueDensity (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) : ℝ :=
  (inducedEdgeCount G H : ℝ) ^ 2 / (#H : ℝ)

/-- `H` is a densest subgraph of `G` under the standard density `d(H) = |E(H)| / |H|`. -/
structure IsDensestSubgraph (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) : Prop where
  /-- The densest subgraph is nonempty. -/
  nonempty : H.Nonempty
  /-- No nonempty vertex subset has strictly higher density. -/
  le_of_nonempty : ∀ K : Finset V, K.Nonempty → subgraphDensity G K ≤ subgraphDensity G H

/-- `H` maximizes the clique-notion density `g(H) = |E(H)|^2 / |H|` among nonempty subsets. -/
structure IsCliqueDensestSubgraph (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    Prop where
  /-- The clique-density maximizer is nonempty. -/
  nonempty : H.Nonempty
  /-- No nonempty vertex subset has strictly higher clique-notion density. -/
  le_of_nonempty : ∀ K : Finset V, K.Nonempty → cliqueDensity G K ≤ cliqueDensity G H

/-- Formula for `subgraphDensity` as `|E(H)| / |H|`. -/
theorem subgraphDensity_eq_div (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    subgraphDensity G H = (inducedEdgeCount G H : ℝ) / (#H : ℝ) := by rfl

/-- Formula for `cliqueDensity` as `|E(H)|^2 / |H|`. -/
theorem cliqueDensity_eq_div (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    cliqueDensity G H = (inducedEdgeCount G H : ℝ) ^ 2 / (#H : ℝ) := by rfl

/-- Vertex score `t(v)` from Algorithm 1 (`main.tex:255`): for `v ∉ S`, the number of neighbors
of `v` in `S`; for `v ∈ S`, `0`. -/
def undirectedScore [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (v : V) : ℕ :=
  if v ∈ S then 0 else #(S.filter (G.Adj v))

/-- Handshaking identity on an induced subgraph: twice the induced edge count equals the sum of
internal degrees. -/
theorem two_mul_inducedEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    2 * inducedEdgeCount G H = ∑ v ∈ H, #(H.filter (G.Adj v)) := by
  have h1 := G.inducedAverageDegree_eq_two_mul_card_edgeFinset_div H
  have h2 := G.inducedAverageDegree_def H
  rcases H.eq_empty_or_nonempty with rfl | hne
  · have hempty : (G.induce ((∅ : Finset V) : Set V)).edgeFinset = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ u _ => exact absurd u.2 (by simp)
    simp [inducedEdgeCount, hempty]
  · have hpos : (#H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
    have heq : (2 * (#(G.induce (H : Set V)).edgeFinset : ℝ)) =
        ∑ v ∈ H, (#(H.filter (G.Adj v)) : ℝ) := by
      have hdiv : (2 * (#(G.induce (H : Set V)).edgeFinset : ℝ)) / (#H : ℝ) =
          (∑ v ∈ H, (#(H.filter (G.Adj v)) : ℝ)) / (#H : ℝ) := h1.symm.trans h2
      exact (div_left_inj₀ hpos).mp hdiv
    exact_mod_cast heq

/-- `inducedEdgeCount` on the empty vertex set is `0`. -/
@[simp]
theorem inducedEdgeCount_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    inducedEdgeCount G ∅ = 0 := by
  have h := two_mul_inducedEdgeCount G ∅
  simp only [sum_empty] at h
  omega

/-- `subgraphDensity` on the empty vertex set is `0`. -/
@[simp]
theorem subgraphDensity_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    subgraphDensity G ∅ = 0 := by
  simp [subgraphDensity]

/-- `subgraphDensity` is always nonnegative. -/
theorem subgraphDensity_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    0 ≤ subgraphDensity G H := by
  unfold subgraphDensity
  positivity

/-- `cliqueDensity` on the empty vertex set is `0`. -/
@[simp]
theorem cliqueDensity_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    cliqueDensity G ∅ = 0 := by
  simp [cliqueDensity]

/-- `cliqueDensity` is always nonnegative. -/
theorem cliqueDensity_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    0 ≤ cliqueDensity G H := by
  unfold cliqueDensity
  positivity

/-- Link between `subgraphDensity` and `PaperLib`'s `SimpleGraph.inducedAverageDegree`. -/
theorem subgraphDensity_eq_inducedAverageDegree_div_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) :
    subgraphDensity G H = G.inducedAverageDegree H / 2 := by
  rw [subgraphDensity, inducedEdgeCount, G.inducedAverageDegree_eq_two_mul_card_edgeFinset_div]
  ring

/-- `H` is a densest subgraph iff `H` is nonempty and its density equals `G.maxAverageDegree / 2`.
-/
theorem isDensestSubgraph_iff_maxAverageDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {H : Finset V} :
    IsDensestSubgraph G H ↔ H.Nonempty ∧ subgraphDensity G H = G.maxAverageDegree / 2 := by
  constructor
  · rintro ⟨hH, hmax⟩
    have : Nonempty V := ⟨hH.choose⟩
    obtain ⟨K, hK, hKeq⟩ := G.exists_inducedAverageDegree_eq_maxAverageDegree
    refine ⟨hH, le_antisymm ?_ ?_⟩
    · rw [subgraphDensity_eq_inducedAverageDegree_div_two]
      linarith [G.inducedAverageDegree_le_maxAverageDegree hH]
    · have hle := hmax K hK
      rw [subgraphDensity_eq_inducedAverageDegree_div_two, hKeq] at hle
      exact hle
  · rintro ⟨hH, heq⟩
    refine ⟨hH, fun K hK ↦ ?_⟩
    rw [heq, subgraphDensity_eq_inducedAverageDegree_div_two]
    linarith [G.inducedAverageDegree_le_maxAverageDegree hK]

/-- Every simple graph on a nonempty finite vertex set admits a densest subgraph. -/
theorem exists_isDensestSubgraph [Finite V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ H : Finset V, IsDensestSubgraph G H := by
  let _ := Fintype.ofFinite V
  obtain ⟨H, hH, hHeq⟩ := G.exists_inducedAverageDegree_eq_maxAverageDegree
  refine ⟨H, (isDensestSubgraph_iff_maxAverageDegree G).mpr ⟨hH, ?_⟩⟩
  rw [subgraphDensity_eq_inducedAverageDegree_div_two, hHeq]

/-- Every simple graph on a nonempty finite vertex set admits a clique-density maximizer. -/
theorem exists_isCliqueDensestSubgraph [Finite V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ H : Finset V, IsCliqueDensestSubgraph G H := by
  let _ := Fintype.ofFinite V
  let nonemptySets : Finset (Finset V) := Finset.univ.filter Finset.Nonempty
  have hne : nonemptySets.Nonempty :=
    ⟨Finset.univ, mem_filter.mpr ⟨mem_univ _, Finset.univ_nonempty⟩⟩
  obtain ⟨H, hHmem, hHmax⟩ := exists_max_image nonemptySets (cliqueDensity G) hne
  exact ⟨H, (mem_filter.mp hHmem).2, fun K hK ↦ hHmax K (mem_filter.mpr ⟨mem_univ K, hK⟩)⟩

/-- Symmetry of cross-neighborhood counts in a simple graph. -/
theorem sum_card_filter_adj_comm (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ u ∈ A, #(B.filter (G.Adj u)) = ∑ v ∈ B, #(A.filter (G.Adj v)) := by
  simp_rw [card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  simp [G.adj_comm]

/-- Edge-count decomposition for a disjoint union `A ∪ B` in a simple graph:
`|E(A ∪ B)| = |E(A)| + |E(B)| + ∑ v ∈ B, |{u ∈ A | G.Adj v u}|`. -/
theorem inducedEdgeCount_union_disjoint [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hAB : Disjoint A B) :
    inducedEdgeCount G (A ∪ B) =
      inducedEdgeCount G A + inducedEdgeCount G B + ∑ v ∈ B, #(A.filter (G.Adj v)) := by
  have htwice : 2 * inducedEdgeCount G (A ∪ B) =
      2 * inducedEdgeCount G A + 2 * inducedEdgeCount G B +
        2 * ∑ v ∈ B, #(A.filter (G.Adj v)) := by
    rw [two_mul_inducedEdgeCount, sum_union hAB]
    have hsplit : ∀ w : V, #((A ∪ B).filter (G.Adj w)) =
        #(A.filter (G.Adj w)) + #(B.filter (G.Adj w)) := fun w ↦ by
      rw [filter_union, card_union_of_disjoint (hAB.mono (filter_subset _ _) (filter_subset _ _))]
    simp_rw [hsplit, sum_add_distrib]
    rw [← two_mul_inducedEdgeCount G A, ← two_mul_inducedEdgeCount G B,
      sum_card_filter_adj_comm G A B]
    omega
  omega

/-- Monotonicity of `inducedEdgeCount` with respect to subset inclusion. -/
theorem inducedEdgeCount_mono (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hAB : A ⊆ B) :
    inducedEdgeCount G A ≤ inducedEdgeCount G B := by
  classical
  have hunion : B = A ∪ (B \ A) := (union_sdiff_of_subset hAB).symm
  rw [hunion, inducedEdgeCount_union_disjoint G disjoint_sdiff]
  omega

/-- Value of `undirectedScore` for a vertex in `S`. -/
@[simp]
theorem undirectedScore_of_mem [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {v : V} (hv : v ∈ S) :
    undirectedScore G S v = 0 := by
  simp [undirectedScore, hv]

/-- Value of `undirectedScore` for a vertex outside `S`. -/
theorem undirectedScore_of_not_mem [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {v : V} (hv : v ∉ S) :
    undirectedScore G S v = #(S.filter (G.Adj v)) := by
  simp [undirectedScore, hv]

end Undirected

section Directed

variable {V : Type*}

/-- Directed edge set `E(S₁, S₂) = { (u, v) ∈ S₁ × S₂ | D.Adj u v }` (`main.tex:154,242`). -/
def directedEdges (D : Digraph V) [DecidableRel D.Adj] (S₁ S₂ : Finset V) : Finset (V × V) :=
  (S₁ ×ˢ S₂).filter (fun e ↦ D.Adj e.1 e.2)

/-- Directed subgraph density `d(S₁, S₂) = |E(S₁, S₂)| / √(|S₁| |S₂|)` (`main.tex:152`). -/
noncomputable def directedDensity (D : Digraph V) [DecidableRel D.Adj] (S₁ S₂ : Finset V) : ℝ :=
  (#(directedEdges D S₁ S₂) : ℝ) / Real.sqrt ((#S₁ : ℝ) * (#S₂ : ℝ))

/-- `(S₁, S₂)` solves the directed densest subgraph problem over nonempty pairs `(A, B)`. -/
structure IsDirectedDensestSubgraph (D : Digraph V) [DecidableRel D.Adj]
    (S₁ S₂ : Finset V) : Prop where
  /-- The source side is nonempty. -/
  nonempty_left : S₁.Nonempty
  /-- The target side is nonempty. -/
  nonempty_right : S₂.Nonempty
  /-- No nonempty pair `(A, B)` has strictly higher directed density. -/
  le_of_nonempty : ∀ A B : Finset V, A.Nonempty → B.Nonempty →
    directedDensity D A B ≤ directedDensity D S₁ S₂

/-- Formula for `directedDensity` as `|E(S₁, S₂)| / √(|S₁| |S₂|)`. -/
theorem directedDensity_eq_div (D : Digraph V) [DecidableRel D.Adj] (S₁ S₂ : Finset V) :
    directedDensity D S₁ S₂ =
      (#(directedEdges D S₁ S₂) : ℝ) / Real.sqrt ((#S₁ : ℝ) * (#S₂ : ℝ)) := by rfl

/-- Membership characterization of `directedEdges`. -/
@[simp]
theorem mem_directedEdges (D : Digraph V) [DecidableRel D.Adj] {S₁ S₂ : Finset V} {e : V × V} :
    e ∈ directedEdges D S₁ S₂ ↔ e.1 ∈ S₁ ∧ e.2 ∈ S₂ ∧ D.Adj e.1 e.2 := by
  simp [directedEdges, and_assoc]

/-- Vertex score `w_{S₁}(v)` from Section 2.2 (`main.tex:385`): `0` if `v ∈ S₁`, else the number
of outgoing arcs `v → u` with `u ∈ S₂`. -/
def directedOutScore [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (S₁ S₂ : Finset V)
    (v : V) : ℕ :=
  if v ∈ S₁ then 0 else #(S₂.filter (D.Adj v))

/-- Vertex score `w_{S₂}(v)` from Section 2.2 (`main.tex:393`): `0` if `v ∈ S₂`, else the number
of incoming arcs `u → v` with `u ∈ S₁`. -/
def directedInScore [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (S₁ S₂ : Finset V)
    (v : V) : ℕ :=
  if v ∈ S₂ then 0 else #(S₁.filter (fun u ↦ D.Adj u v))

/-- `directedDensity` is always nonnegative. -/
theorem directedDensity_nonneg (D : Digraph V) [DecidableRel D.Adj] (S₁ S₂ : Finset V) :
    0 ≤ directedDensity D S₁ S₂ := by
  unfold directedDensity
  positivity

/-- `directedEdges` is empty when the left vertex set is empty. -/
@[simp]
theorem directedEdges_empty_left (D : Digraph V) [DecidableRel D.Adj] (S₂ : Finset V) :
    directedEdges D ∅ S₂ = ∅ := by
  simp [directedEdges]

/-- `directedEdges` is empty when the right vertex set is empty. -/
@[simp]
theorem directedEdges_empty_right (D : Digraph V) [DecidableRel D.Adj] (S₁ : Finset V) :
    directedEdges D S₁ ∅ = ∅ := by
  simp [directedEdges]

/-- Monotonicity of `directedEdges` in both arguments. -/
theorem directedEdges_mono (D : Digraph V) [DecidableRel D.Adj] {A₁ B₁ A₂ B₂ : Finset V}
    (h₁ : A₁ ⊆ B₁) (h₂ : A₂ ⊆ B₂) :
    directedEdges D A₁ A₂ ⊆ directedEdges D B₁ B₂ :=
  filter_subset_filter _ (product_subset_product h₁ h₂)

/-- Counting `directedEdges` by summing outgoing neighbors over `S₁`. -/
theorem card_directedEdges_eq_sum_out (D : Digraph V) [DecidableRel D.Adj] (S₁ S₂ : Finset V) :
    #(directedEdges D S₁ S₂) = ∑ u ∈ S₁, #(S₂.filter (D.Adj u)) := by
  simp only [directedEdges, card_filter, Finset.sum_product]

/-- Counting `directedEdges` by summing incoming neighbors over `S₂`. -/
theorem card_directedEdges_eq_sum_in (D : Digraph V) [DecidableRel D.Adj] (S₁ S₂ : Finset V) :
    #(directedEdges D S₁ S₂) = ∑ v ∈ S₂, #(S₁.filter (fun u ↦ D.Adj u v)) := by
  simp only [directedEdges, card_filter, Finset.sum_product_right]

/-- Disjoint union decomposition of `#(directedEdges D (A₁ ∪ B₁) (A₂ ∪ B₂))`. -/
theorem card_directedEdges_union_disjoint [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    {A₁ B₁ A₂ B₂ : Finset V} (h₁ : Disjoint A₁ B₁) (h₂ : Disjoint A₂ B₂) :
    #(directedEdges D (A₁ ∪ B₁) (A₂ ∪ B₂)) =
      #(directedEdges D A₁ A₂) + #(directedEdges D A₁ B₂) +
        #(directedEdges D B₁ A₂) + #(directedEdges D B₁ B₂) := by
  simp only [card_directedEdges_eq_sum_out]
  rw [sum_union h₁]
  have hsplit : ∀ u : V, #((A₂ ∪ B₂).filter (D.Adj u)) =
      #(A₂.filter (D.Adj u)) + #(B₂.filter (D.Adj u)) := fun u ↦ by
    rw [filter_union, card_union_of_disjoint (h₂.mono (filter_subset _ _) (filter_subset _ _))]
  simp_rw [hsplit, sum_add_distrib]
  omega

/-- Every digraph on a nonempty finite vertex set admits a directed densest subgraph. -/
theorem exists_isDirectedDensestSubgraph [Finite V] [Nonempty V] (D : Digraph V)
    [DecidableRel D.Adj] :
    ∃ S₁ S₂ : Finset V, IsDirectedDensestSubgraph D S₁ S₂ := by
  let _ := Fintype.ofFinite V
  let nonemptySets : Finset (Finset V) := Finset.univ.filter Finset.Nonempty
  have hne : nonemptySets.Nonempty :=
    ⟨Finset.univ, mem_filter.mpr ⟨mem_univ _, Finset.univ_nonempty⟩⟩
  let pairs : Finset (Finset V × Finset V) := nonemptySets ×ˢ nonemptySets
  have hpne : pairs.Nonempty := hne.product hne
  obtain ⟨⟨S₁, S₂⟩, hmem, hmax⟩ := exists_max_image pairs (fun p ↦ directedDensity D p.1 p.2) hpne
  rw [mem_product] at hmem
  exact ⟨S₁, S₂, (mem_filter.mp hmem.1).2, (mem_filter.mp hmem.2).2, fun A B hA hB ↦
    hmax (A, B) (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ A, hA⟩,
      mem_filter.mpr ⟨mem_univ B, hB⟩⟩)⟩

/-- Value of `directedOutScore` for `v ∈ S₁`. -/
@[simp]
theorem directedOutScore_of_mem [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    {S₁ S₂ : Finset V} {v : V} (hv : v ∈ S₁) :
    directedOutScore D S₁ S₂ v = 0 := by
  simp [directedOutScore, hv]

/-- Value of `directedOutScore` for `v ∉ S₁`. -/
theorem directedOutScore_of_not_mem [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    {S₁ S₂ : Finset V} {v : V} (hv : v ∉ S₁) :
    directedOutScore D S₁ S₂ v = #(S₂.filter (D.Adj v)) := by
  simp [directedOutScore, hv]

/-- Value of `directedInScore` for `v ∈ S₂`. -/
@[simp]
theorem directedInScore_of_mem [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    {S₁ S₂ : Finset V} {v : V} (hv : v ∈ S₂) :
    directedInScore D S₁ S₂ v = 0 := by
  simp [directedInScore, hv]

/-- Value of `directedInScore` for `v ∉ S₂`. -/
theorem directedInScore_of_not_mem [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    {S₁ S₂ : Finset V} {v : V} (hv : v ∉ S₂) :
    directedInScore D S₁ S₂ v = #(S₁.filter (fun u ↦ D.Adj u v)) := by
  simp [directedInScore, hv]

end Directed

section TopK

variable {V : Type*} [DecidableEq V]

/-- `U` is a top-`k` subset of `pool` with respect to `score`: `U ⊆ pool`, `#U = min k #pool`,
and every element of `U` has score at least that of every element in `pool \ U`. -/
structure IsTopKSubset (score : V → ℕ) (pool : Finset V) (k : ℕ) (U : Finset V) : Prop where
  /-- Selected elements lie inside the candidate pool. -/
  subset : U ⊆ pool
  /-- Exactly `min k |pool|` elements are selected. -/
  card_eq : #U = min k #pool
  /-- Every selected element scores at least as high as every unselected pool element. -/
  score_le : ∀ u ∈ U, ∀ v ∈ pool \ U, score v ≤ score u

/-- Every finite candidate pool admits a top-`k` subset under any integer score function. -/
theorem exists_isTopKSubset (score : V → ℕ) (pool : Finset V) (k : ℕ) :
    ∃ U : Finset V, IsTopKSubset score pool k U := by
  induction k generalizing pool with
  | zero =>
    exact ⟨∅, empty_subset _, by simp, fun _ hu ↦ absurd hu (notMem_empty _)⟩
  | succ k ih =>
    rcases pool.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, subset_rfl, by simp, fun _ hu ↦ absurd hu (notMem_empty _)⟩
    · obtain ⟨u, hu_mem, hu_max⟩ := exists_max_image pool score hne
      obtain ⟨U', hU'_sub, hU'_card, hU'_top⟩ := ih (pool.erase u)
      have hu_not_mem : u ∉ U' := fun h ↦ (mem_erase.mp (hU'_sub h)).1 rfl
      refine ⟨insert u U', ?_, ?_, ?_⟩
      · exact insert_subset hu_mem (hU'_sub.trans (erase_subset u pool))
      · rw [card_insert_of_notMem hu_not_mem, hU'_card, card_erase_of_mem hu_mem]
        have hpos : 1 ≤ #pool := hne.card_pos
        omega
      · intro x hx v hv
        rw [mem_sdiff, mem_insert, not_or] at hv
        rcases mem_insert.mp hx with rfl | hxU'
        · exact hu_max v hv.1
        · exact hU'_top x hxU' v (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv.2.1, hv.1⟩, hv.2.2⟩)

/-- A top-`k` subset maximizes the total score over all subsets of `pool` of cardinality at most
`k`. -/
theorem sum_le_of_isTopKSubset {score : V → ℕ} {pool U W : Finset V} {k : ℕ}
    (hU : IsTopKSubset score pool k U) (hW : W ⊆ pool) (hcard : #W ≤ k) :
    ∑ v ∈ W, score v ≤ ∑ v ∈ U, score v := by
  have hWU_card : #W ≤ #U := by
    rw [hU.card_eq]
    exact le_min hcard (card_le_card hW)
  have hdisjW : Disjoint (W \ U) (W ∩ U) := disjoint_sdiff_inter W U
  have hdisjU : Disjoint (U \ W) (W ∩ U) := by
    rw [inter_comm]
    exact disjoint_sdiff_inter U W
  have hsplitW : ∑ v ∈ W, score v = ∑ v ∈ W \ U, score v + ∑ v ∈ W ∩ U, score v := by
    rw [← sum_union hdisjW, sdiff_union_inter]
  have hsplitU : ∑ v ∈ U, score v = ∑ v ∈ U \ W, score v + ∑ v ∈ W ∩ U, score v := by
    rw [← sum_union hdisjU, inter_comm W U, sdiff_union_inter]
  rw [hsplitW, hsplitU]
  apply Nat.add_le_add_right
  rcases (W \ U).eq_empty_or_nonempty with hEmpty | hWU_ne
  · simp [hEmpty]
  · have hdiff_le : #(W \ U) ≤ #(U \ W) := by
      have h1 : #(W \ U) + #(W ∩ U) = #W := by
        rw [← card_union_of_disjoint hdisjW, sdiff_union_inter]
      have h2 : #(U \ W) + #(W ∩ U) = #U := by
        rw [← card_union_of_disjoint hdisjU, inter_comm W U, sdiff_union_inter]
      omega
    obtain ⟨w₀, hw₀_mem, hw₀_max⟩ := exists_max_image (W \ U) score hWU_ne
    have hw₀_pool : w₀ ∈ pool \ U := by
      rw [mem_sdiff] at hw₀_mem ⊢
      exact ⟨hW hw₀_mem.1, hw₀_mem.2⟩
    calc
      ∑ v ∈ W \ U, score v ≤ ∑ _v ∈ W \ U, score w₀ :=
        sum_le_sum fun v hv ↦ hw₀_max v hv
      _ = #(W \ U) * score w₀ := by rw [sum_const, smul_eq_mul]
      _ ≤ #(U \ W) * score w₀ := Nat.mul_le_mul_right _ hdiff_le
      _ = ∑ _u ∈ U \ W, score w₀ := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ U \ W, score u :=
        sum_le_sum fun u hu ↦ hU.score_le u (mem_sdiff.mp hu).1 w₀ hw₀_pool

end TopK

section PartialSolution

variable {V : Type*} [DecidableEq V]

/-- From recall `|S ∩ H*| ≥ (1 - ε) |H*|` on a nonempty `H*`, we have `0 ≤ ε`. -/
theorem eps_nonneg_of_recall {H S : Finset V} {ε : ℝ} (hH : H.Nonempty)
    (hrecall : (1 - ε) * (#H : ℝ) ≤ (#(S ∩ H) : ℝ)) :
    0 ≤ ε := by
  have hle : (#(S ∩ H) : ℝ) ≤ (#H : ℝ) := Nat.cast_le.mpr (card_le_card inter_subset_right)
  have hpos : (0 : ℝ) < (#H : ℝ) := Nat.cast_pos.mpr hH.card_pos
  nlinarith

/-- From recall `|S ∩ H*| ≥ (1 - ε) |H*|`, the missed part satisfies `|H* \ S| ≤ ε |H*|`. -/
theorem card_sdiff_le_of_recall {H S : Finset V} {ε : ℝ}
    (hrecall : (1 - ε) * (#H : ℝ) ≤ (#(S ∩ H) : ℝ)) :
    (#(H \ S) : ℝ) ≤ ε * (#H : ℝ) := by
  have hpart : #(H \ S) + #(S ∩ H) = #H := by
    rw [inter_comm S H, ← card_union_of_disjoint (disjoint_sdiff_inter H S), sdiff_union_inter]
  have hpartR : (#(H \ S) : ℝ) + (#(S ∩ H) : ℝ) = (#H : ℝ) := by exact_mod_cast hpart
  linarith

/-- From `|S \ H*| ≤ ε |H*|`, the predicted set has size at most `(1 + ε) |H*|`. -/
theorem card_predicted_le {H S : Finset V} {ε : ℝ}
    (hfp : (#(S \ H) : ℝ) ≤ ε * (#H : ℝ)) :
    (#S : ℝ) ≤ (1 + ε) * (#H : ℝ) := by
  have hpart : #(S \ H) + #(S ∩ H) = #S := by
    rw [← card_union_of_disjoint (disjoint_sdiff_inter S H), sdiff_union_inter]
  have hle : (#(S ∩ H) : ℝ) ≤ (#H : ℝ) := Nat.cast_le.mpr (card_le_card inter_subset_right)
  have hpartR : (#(S \ H) : ℝ) + (#(S ∩ H) : ℝ) = (#S : ℝ) := by exact_mod_cast hpart
  linarith

/-- For `ε < 1`, recall implies `(1 - ε) |H*| ≤ |S|` and hence `S` is nonempty whenever `H*` is. -/
theorem predicted_nonempty_of_recall {H S : Finset V} {ε : ℝ} (hH : H.Nonempty)
    (hε : ε < 1) (hrecall : (1 - ε) * (#H : ℝ) ≤ (#(S ∩ H) : ℝ)) :
    S.Nonempty := by
  have hle : (#(S ∩ H) : ℝ) ≤ (#S : ℝ) := Nat.cast_le.mpr (card_le_card inter_subset_left)
  have hpos : (0 : ℝ) < (#H : ℝ) := Nat.cast_pos.mpr hH.card_pos
  have hSpos : (0 : ℝ) < (#S : ℝ) := by nlinarith
  exact card_pos.mp (Nat.cast_pos.mp hSpos)

/-- Integrality-exact budget bound: for `0 ≤ ε < 1`,
`|H* \ S| ≤ ⌊(ε / (1 - ε)) * |S|⌋₊`. -/
theorem card_sdiff_le_floor_budget {H S : Finset V} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hrecall : (1 - ε) * (#H : ℝ) ≤ (#(S ∩ H) : ℝ)) :
    #(H \ S) ≤ Nat.floor (ε / (1 - ε) * (#S : ℝ)) := by
  apply Nat.le_floor
  have hmiss : (#(H \ S) : ℝ) ≤ ε * (#H : ℝ) := card_sdiff_le_of_recall hrecall
  have hSge : (1 - ε) * (#H : ℝ) ≤ (#S : ℝ) :=
    hrecall.trans (Nat.cast_le.mpr (card_le_card inter_subset_left))
  have h1m : 0 < 1 - ε := by linarith
  have hmul : ε / (1 - ε) * ((1 - ε) * (#H : ℝ)) ≤ ε / (1 - ε) * (#S : ℝ) :=
    mul_le_mul_of_nonneg_left hSge (div_nonneg hε0 h1m.le)
  have hsimp : ε / (1 - ε) * ((1 - ε) * (#H : ℝ)) = ε * (#H : ℝ) := by
    field_simp [h1m.ne']
  linarith

/-- Cardinality upper bound for the augmented set `S ∪ U`:
`|S ∪ U| ≤ ((1 + ε) / (1 - ε)) * |H*|` whenever `|U| ≤ ⌊(ε / (1 - ε)) * |S|⌋₊`. -/
theorem card_union_le_augmented {H S U : Finset V} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hfp : (#(S \ H) : ℝ) ≤ ε * (#H : ℝ))
    (hU : #U ≤ Nat.floor (ε / (1 - ε) * (#S : ℝ))) :
    (#(S ∪ U) : ℝ) ≤ (1 + ε) / (1 - ε) * (#H : ℝ) := by
  have h1m : 0 < 1 - ε := by linarith
  have hU_real : (#U : ℝ) ≤ ε / (1 - ε) * (#S : ℝ) :=
    (Nat.cast_le.mpr hU).trans
      (Nat.floor_le (mul_nonneg (div_nonneg hε0 h1m.le) (Nat.cast_nonneg _)))
  have hcard : (#(S ∪ U) : ℝ) ≤ (#S : ℝ) + (#U : ℝ) := by
    exact_mod_cast card_union_le S U
  have hS_le : (#S : ℝ) ≤ (1 + ε) * (#H : ℝ) := card_predicted_le hfp
  have hcomb : (#S : ℝ) + ε / (1 - ε) * (#S : ℝ) = (1 / (1 - ε)) * (#S : ℝ) := by
    field_simp [h1m.ne']
    ring
  have hstep : (1 / (1 - ε)) * (#S : ℝ) ≤ (1 / (1 - ε)) * ((1 + ε) * (#H : ℝ)) :=
    mul_le_mul_of_nonneg_left hS_le (div_nonneg zero_le_one h1m.le)
  have hfinal : (1 / (1 - ε)) * ((1 + ε) * (#H : ℝ)) = (1 + ε) / (1 - ε) * (#H : ℝ) := by
    ring
  linarith

/-- Pure real inequality underlying Theorems 1 and 2:
`1 - 3 ε ≤ (1 - ε)^2 / (1 + ε)` for all `ε ≥ 0`. -/
theorem one_sub_three_mul_le_sq_div {ε : ℝ} (hε : 0 ≤ ε) :
    1 - 3 * ε ≤ (1 - ε) ^ 2 / (1 + ε) := by
  have hpos : 0 < 1 + ε := by linarith
  rw [le_div_iff₀ hpos]
  nlinarith [sq_nonneg ε]

/-- Pure real inequality underlying Theorem 3:
`1 - 3 √ε ≤ (1 - 2 √ε) (1 - ε) / (1 + ε)` for all `0 ≤ ε`. -/
theorem one_sub_three_sqrt_le {ε : ℝ} (hε : 0 ≤ ε) :
    1 - 3 * Real.sqrt ε ≤ (1 - 2 * Real.sqrt ε) * (1 - ε) / (1 + ε) := by
  have hpos : 0 < 1 + ε := by linarith
  rw [le_div_iff₀ hpos]
  set t : ℝ := Real.sqrt ε
  have ht0 : 0 ≤ t := Real.sqrt_nonneg ε
  have ht2 : t ^ 2 = ε := Real.sq_sqrt hε
  rw [← ht2]
  have hdiff : (1 - 2 * t) * (1 - t ^ 2) - (1 - 3 * t) * (1 + t ^ 2) =
      t * ((1 - t) ^ 2 + 4 * t ^ 2) := by ring
  have hnn : 0 ≤ t * ((1 - t) ^ 2 + 4 * t ^ 2) := by positivity
  linarith

end PartialSolution

end Papers.arxiv_2505_12600
