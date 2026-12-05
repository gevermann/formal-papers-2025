module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Esson, Eleftherios Kastis, Bernd
   Schulze, "Orientation-Reversing Crystallographic Rigidity", arXiv:2502.14392,
   https://arxiv.org/abs/2502.14392, DOI: https://doi.org/10.1007/s00454-026-00873-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14392.Defs

import Mathlib.Tactic.Group

/-!
# Inclusion-Exclusion, Candidate $1$-Reductions, Star Reattachment, and Blockers

This module formalizes the shared combinatorial infrastructure of Section 5:
1. Subgraph union/intersection counting (`ncard_edgeSet_union_add_inter_of_two_mul_sub`) and
   connectivity of `(k, l)`-tight multigraphs (`connected_of_isKLTight_of_edgeSet_nonempty`).
2. Candidate $1$-reductions (`candidateOneRedLabelled`, `candidateOneRed`) removing a loopless
   degree-$3$ vertex `v₀` and adding a candidate edge between two neighbours with outward-gain
   ratio `(M.outwardGain v₀ e_i)⁻¹ * M.outwardGain v₀ e_j`, together with automatic verification of
   `IsGainedOneRedAt` once split-tightness holds.
3. Degree-$3$ star reattachment (`attachStar3`) adding `v₀` and its three incident edges back to a
   subgraph `H ≤ M.graph` with `v₀ ∉ V(H)`, including vertex/edge counts and potential-gluing
   balance transfer.
4. $(2, 1)$-tight, purely periodic (`χ`-balanced), and balanced blockers (`IsTight21Blocker`,
   `IsHomBalancedBlocker`, `IsPurelyPeriodicBlocker`, `IsBalancedBlocker`), their exact `iff`
   characterizations of condition failures on non-loop candidate $1$-reductions, and normalized
   endpoint potentials.

## Main declarations

* `ncard_edgeSet_union_add_inter_of_two_mul_sub`, `connected_of_isKLTight_of_edgeSet_nonempty`.
* `candidateOneRedLabelled`, `candidateOneRed`, `isSplitTight_candidateOneRed`,
  `isGainedOneRedAt_candidateOneRed`, `le_deleteVerts_singleton_of_notMem`.
* `attachStar3`, `attachStar3_le`, `ncard_attachStar3`,
  `isHomBalanced_attachStar3`, `isBalanced_attachStar3`.
* `IsTight21Blocker`, `IsHomBalancedBlocker`, `IsPurelyPeriodicBlocker`, `IsBalancedBlocker`,
  `not_isKLTight_candidateOneRedLabelled_iff`, `not_homBalanced_sparse_candidateOneRedLabelled_iff`,
  `not_balanced_sparse_candidateOneRedLabelled_iff`, `exists_potential_of_isHomBalancedBlocker`,
  `exists_potential_of_isBalancedBlocker`.

## Source correspondence (`arXiv:2502.14392`)

* `main.tex`: Lemma `\ref{SubraphInclusion}`,
  Lemma `\ref{ConnectedTight}`, and Definition `\ref{Blockers3}` (with surrounding equivalence
  characterizations of blockers).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_14392

open Set
open scoped Graph

/-! ### Inclusion-exclusion and connectivity of `(k, l)`-tight multigraphs -/

section SubgraphInclusionAndConnectivity

/-- Inclusion-exclusion edge count identity for subgraphs `G_A, G_B ≤ G` satisfying
`|E_A| + l_A = 2 * |V_A|` and `|E_B| + l_B = 2 * |V_B|`. -/
theorem ncard_edgeSet_union_add_inter_of_two_mul_sub {α β : Type*} {G G_A G_B : Graph α β}
    (hGA : G_A ≤ G) (hGB : G_B ≤ G)
    (hVA : V(G_A).Finite) (hVB : V(G_B).Finite) (hEA : E(G_A).Finite) (hEB : E(G_B).Finite)
    {l_A l_B : ℕ} (hcA : E(G_A).ncard + l_A = 2 * V(G_A).ncard)
    (hcB : E(G_B).ncard + l_B = 2 * V(G_B).ncard) :
    E((Graph.Compatible.of_le_le hGA hGB).union).ncard + E(G_A ⊓ G_B).ncard + l_A + l_B =
      2 * V((Graph.Compatible.of_le_le hGA hGB).union).ncard + 2 * V(G_A ⊓ G_B).ncard :=
  (Graph.Compatible.of_le_le hGA hGB).ncard_edgeSet_union_add_inter_add_eq hVA hVB hEA hEB hcA hcB

/-- For positive integers `k, l > 0`, every `(k, l)`-tight multigraph with at least one edge is
connected. -/
theorem connected_of_isKLTight_of_edgeSet_nonempty {α β : Type*} {G : Graph α β} {k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hG : G.IsKLTight k l) (hE : E(G).Nonempty) : G.Connected :=
  hG.connected_of_edgeSet_nonempty hk hl hE

end SubgraphInclusionAndConnectivity

/-! ### Candidate $1$-reductions and degree-$3$ star reattachment -/

section CandidateOneReductionAndStar

/-- Any subgraph `H ≤ G` avoiding `v₀` is a subgraph of `G.deleteVerts {v₀}`. -/
theorem le_deleteVerts_singleton_of_notMem {α β : Type*} {G H : Graph α β} {v₀ : α}
    (hHG : H ≤ G) (hv₀ : v₀ ∉ V(H)) : H ≤ G.deleteVerts {v₀} where
  vertexSet_mono x hx := by
    rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff]
    exact ⟨hHG.vertexSet_mono hx, fun hEq ↦ hv₀ (hEq ▸ hx)⟩
  isLink_mono f x y hxy := by
    rw [Graph.deleteVerts_isLink, mem_singleton_iff]
    exact ⟨hxy.mono hHG, fun hEq ↦ hv₀ (hEq ▸ hxy.left_mem),
      fun hEq ↦ hv₀ (hEq ▸ hxy.right_mem)⟩

/-- An edge `e` incident to `v₀` does not belong to `E(G.deleteVerts {v₀})`. -/
theorem notMem_edgeSet_deleteVerts_of_inc {α β : Type*} {G : Graph α β} {v₀ : α} {e : β}
    (hinc : G.Inc e v₀) : e ∉ E(G.deleteVerts {v₀}) := by
  intro hmem
  rw [Graph.edgeSet_deleteVerts, mem_ofPred_eq] at hmem
  obtain ⟨x, y, hxy, hxv, hyv⟩ := hmem
  rw [mem_singleton_iff] at hxv hyv
  rcases hinc.eq_or_eq_of_isLink hxy with rfl | rfl
  · exact hxv rfl
  · exact hyv rfl

/-- Candidate $1$-reduction as a `Graph.LabelledGraph`: deletes `v₀`, recycles the deleted incident
edge identifier `e_i.1` as the new edge directed from `v_i` to `v_j`, and assigns it the gain
`(M.outwardGain v₀ e_i)⁻¹ * M.outwardGain v₀ e_j`. -/
@[expose] noncomputable def candidateOneRedLabelled {α β Γ : Type*} [Group Γ]
    (M : Graph.GainGraph α β Γ) (v₀ : α) (e_i e_j : E(M.graph))
    (hinc_i : M.graph.Inc e_i.1 v₀) {v_i v_j : α}
    (hv_i : v_i ∈ V(M.graph.deleteVerts {v₀})) (hv_j : v_j ∈ V(M.graph.deleteVerts {v₀})) :
    Graph.LabelledGraph α β Γ :=
  let _ := Classical.decEq β
  let he_not := notMem_edgeSet_deleteVerts_of_inc hinc_i
  { graph := M.graph.deleteVertexAddEdge v₀ e_i.1 v_i v_j he_not hv_i hv_j
    orient := (M.deleteVertex v₀).orient.deleteVertexAddEdge he_not hv_i hv_j
    gain := fun f ↦
      if hf : f.1 = e_i.1 then (M.outwardGain v₀ e_i)⁻¹ * M.outwardGain v₀ e_j
      else M.gain ⟨f.1, Graph.deleteVerts_le.edgeSet_mono
        ((mem_insert_iff.mp f.2).resolve_left hf)⟩ }

@[simp]
theorem candidateOneRedLabelled_graph {α β Γ : Type*} [Group Γ]
    (M : Graph.GainGraph α β Γ) (v₀ : α) (e_i e_j : E(M.graph))
    (hinc_i : M.graph.Inc e_i.1 v₀) {v_i v_j : α}
    (hv_i : v_i ∈ V(M.graph.deleteVerts {v₀})) (hv_j : v_j ∈ V(M.graph.deleteVerts {v₀})) :
    (candidateOneRedLabelled M v₀ e_i e_j hinc_i hv_i hv_j).graph =
      M.graph.deleteVertexAddEdge v₀ e_i.1 v_i v_j
        (notMem_edgeSet_deleteVerts_of_inc hinc_i) hv_i hv_j := rfl

@[simp]
theorem candidateOneRedLabelled_gain_new {α β Γ : Type*} [Group Γ]
    (M : Graph.GainGraph α β Γ) (v₀ : α) (e_i e_j : E(M.graph))
    (hinc_i : M.graph.Inc e_i.1 v₀) {v_i v_j : α}
    (hv_i : v_i ∈ V(M.graph.deleteVerts {v₀})) (hv_j : v_j ∈ V(M.graph.deleteVerts {v₀}))
    (hmem : e_i.1 ∈ E((candidateOneRedLabelled M v₀ e_i e_j hinc_i hv_i hv_j).graph)) :
    (candidateOneRedLabelled M v₀ e_i e_j hinc_i hv_i hv_j).gain ⟨e_i.1, hmem⟩ =
      (M.outwardGain v₀ e_i)⁻¹ * M.outwardGain v₀ e_j := by
  dsimp [candidateOneRedLabelled]
  simp

theorem candidateOneRedLabelled_gain_old {α β Γ : Type*} [Group Γ]
    (M : Graph.GainGraph α β Γ) (v₀ : α) (e_i e_j : E(M.graph))
    (hinc_i : M.graph.Inc e_i.1 v₀) {v_i v_j : α}
    (hv_i : v_i ∈ V(M.graph.deleteVerts {v₀})) (hv_j : v_j ∈ V(M.graph.deleteVerts {v₀}))
    {f : E((candidateOneRedLabelled M v₀ e_i e_j hinc_i hv_i hv_j).graph)}
    (hf : f.1 ∈ E(M.graph.deleteVerts {v₀})) :
    (candidateOneRedLabelled M v₀ e_i e_j hinc_i hv_i hv_j).gain f =
      M.gain ⟨f.1, Graph.deleteVerts_le.edgeSet_mono hf⟩ := by
  have hne : f.1 ≠ e_i.1 := fun hEq ↦ notMem_edgeSet_deleteVerts_of_inc hinc_i (hEq ▸ hf)
  dsimp [candidateOneRedLabelled]
  simp [hne]

private lemma restrictSubgraph_congr {α β Γ : Type*} [Group Γ]
    {M : Graph.GainGraph α β Γ} {H₁ H₂ : Graph α β} (h : H₁ = H₂)
    (h₁ : H₁ ≤ M.graph) (h₂ : H₂ ≤ M.graph) :
    M.restrictSubgraph h₁ = M.restrictSubgraph h₂ := by
  subst h; rfl

/-- Restricting `candidateOneRedLabelled` to `M.graph.deleteVerts {v₀}` recovers
`(M.deleteVertex v₀).toLabelledGraph`. -/
theorem restrictSubgraph_candidateOneRedLabelled_deleteVerts {α β Γ : Type*} [Group Γ]
    (M : Graph.GainGraph α β Γ) (v₀ : α) (e_i e_j : E(M.graph))
    (hinc_i : M.graph.Inc e_i.1 v₀) {v_i v_j : α}
    (hv_i : v_i ∈ V(M.graph.deleteVerts {v₀})) (hv_j : v_j ∈ V(M.graph.deleteVerts {v₀})) :
    (candidateOneRedLabelled M v₀ e_i e_j hinc_i hv_i hv_j).restrictSubgraph
        (Graph.deleteVerts_le_deleteVertexAddEdge
          (notMem_edgeSet_deleteVerts_of_inc hinc_i) hv_i hv_j) =
      (M.deleteVertex v₀).toLabelledGraph := by
  refine Graph.LabelledGraph.ext_of_same_graph_orient rfl ?_ fun f hf₁ _ ↦ ?_
  · exact heq_of_eq (Graph.Orientation.restrict_deleteVertexAddEdge _ _ hv_i hv_j)
  · have hf_del : f ∈ E(M.graph.deleteVerts {v₀}) := hf₁
    change (candidateOneRedLabelled M v₀ e_i e_j hinc_i hv_i hv_j).gain ⟨f, _⟩ =
      M.gain ⟨f, Graph.deleteVerts_le.edgeSet_mono hf_del⟩
    exact candidateOneRedLabelled_gain_old M v₀ e_i e_j hinc_i hv_i hv_j hf_del

/-- Upgrade a `χ`-split-tight `candidateOneRedLabelled` to a validated `Graph.GainGraph`. -/
@[expose] noncomputable def candidateOneRed {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    (M : Graph.GainGraph α β Γ) (v₀ : α) (e_i e_j : E(M.graph))
    (hinc_i : M.graph.Inc e_i.1 v₀) {v_i v_j : α}
    (hv_i : v_i ∈ V(M.graph.deleteVerts {v₀})) (hv_j : v_j ∈ V(M.graph.deleteVerts {v₀}))
    (hL : (candidateOneRedLabelled M v₀ e_i e_j hinc_i hv_i hv_j).IsSplitTight χ) :
    Graph.GainGraph α β Γ :=
  (candidateOneRedLabelled M v₀ e_i e_j hinc_i hv_i hv_j).toGainGraphOfIsSplitTight hL

/-- `candidateOneRed` is automatically `χ`-split-tight. -/
theorem isSplitTight_candidateOneRed {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    (M : Graph.GainGraph α β Γ) (v₀ : α) (e_i e_j : E(M.graph))
    (hinc_i : M.graph.Inc e_i.1 v₀) {v_i v_j : α}
    (hv_i : v_i ∈ V(M.graph.deleteVerts {v₀})) (hv_j : v_j ∈ V(M.graph.deleteVerts {v₀}))
    (hL : (candidateOneRedLabelled M v₀ e_i e_j hinc_i hv_i hv_j).IsSplitTight χ) :
    (candidateOneRed M v₀ e_i e_j hinc_i hv_i hv_j hL).IsSplitTight χ :=
  Graph.LabelledGraph.isSplitTight_toGainGraphOfIsSplitTight _ hL

/-- `candidateOneRed` is a valid gained $1$-reduction of `M` at `v₀` whenever `e_i, e_j, e_k` are
the three distinct incident edges of `v₀` linking `v₀` to `v_i, v_j, v_k ∈ V(M.graph \ {v₀})`. -/
theorem isGainedOneRedAt_candidateOneRed {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M : Graph.GainGraph α β Γ} {v₀ : α} (hv₀ : v₀ ∈ V(M.graph))
    {e_i e_j e_k : E(M.graph)} (hij : e_i ≠ e_j) (hjk : e_j ≠ e_k) (hik : e_i ≠ e_k)
    (hinc : M.graph.incidenceSet v₀ = {e_i.1, e_j.1, e_k.1})
    {v_i v_j v_k : α}
    (hv_i : v_i ∈ V(M.graph.deleteVerts {v₀}))
    (hv_j : v_j ∈ V(M.graph.deleteVerts {v₀}))
    (hv_k : v_k ∈ V(M.graph.deleteVerts {v₀}))
    (hlink_i : M.graph.IsLink e_i.1 v₀ v_i)
    (hlink_j : M.graph.IsLink e_j.1 v₀ v_j)
    (hlink_k : M.graph.IsLink e_k.1 v₀ v_k)
    (hL : (candidateOneRedLabelled M v₀ e_i e_j hlink_i.inc_left hv_i hv_j).IsSplitTight χ) :
    IsGainedOneRedAt M (candidateOneRed M v₀ e_i e_j hlink_i.inc_left hv_i hv_j hL) v₀ := by
  let he_not := notMem_edgeSet_deleteVerts_of_inc hlink_i.inc_left
  let M_red := candidateOneRed M v₀ e_i e_j hlink_i.inc_left hv_i hv_j hL
  rw [isGainedOneRedAt_iff, isGainedOneExtAt_iff]
  have hv₀_not : v₀ ∉ V(M_red.graph) := by
    change v₀ ∉ V(M.graph.deleteVerts {v₀})
    simp
  have he_mem : e_i.1 ∈ E(M_red.graph) := by
    change e_i.1 ∈ insert e_i.1 E(M.graph.deleteVerts {v₀})
    exact mem_insert _ _
  let eNew : E(M_red.graph) := ⟨e_i.1, he_mem⟩
  have hdel_eq : M.deleteVertex v₀ = M_red.deleteEdge eNew.1 := by
    have hle : M.graph.deleteVerts {v₀} ≤ M_red.graph :=
      Graph.deleteVerts_le_deleteVertexAddEdge he_not hv_i hv_j
    have hsub : M_red.deleteEdge eNew.1 = M_red.restrictSubgraph hle :=
      restrictSubgraph_congr (Graph.deleteEdges_deleteVertexAddEdge he_not hv_i hv_j)
        Graph.deleteEdges_le hle
    rw [hsub]
    refine Graph.GainGraph.ext_of_same_graph_orient rfl ?_ fun f hf₁ _ ↦ ?_
    · exact heq_of_eq (Graph.Orientation.restrict_deleteVertexAddEdge _ he_not hv_i hv_j).symm
    · have hf_del : f ∈ E(M.graph.deleteVerts {v₀}) := hf₁
      change M.gain ⟨f, Graph.deleteVerts_le.edgeSet_mono hf_del⟩ =
        (candidateOneRedLabelled M v₀ e_i e_j hlink_i.inc_left hv_i hv_j).gain
          ⟨f, hle.edgeSet_mono hf_del⟩
      exact (candidateOneRedLabelled_gain_old M v₀ e_i e_j hlink_i.inc_left hv_i hv_j
        (f := ⟨f, hle.edgeSet_mono hf_del⟩) hf_del).symm
  have htail : (M_red.orient.tail eNew).1 = v_i :=
    Graph.Orientation.coe_deleteVertexAddEdge_tail_new _ he_not hv_i hv_j he_mem
  have hhead : (M_red.orient.head eNew).1 = v_j :=
    Graph.Orientation.coe_deleteVertexAddEdge_head_new _ he_not hv_i hv_j he_mem
  have hgain : M_red.gain eNew = (M.outwardGain v₀ e_i)⁻¹ * M.outwardGain v₀ e_j :=
    candidateOneRedLabelled_gain_new M v₀ e_i e_j hlink_i.inc_left hv_i hv_j he_mem
  exact ⟨hv₀, hv₀_not, eNew, e_i, e_j, e_k, ⟨v_k, hv_k⟩, hij, hjk, hik, hdel_eq, hinc,
    htail.symm ▸ hlink_i, hhead.symm ▸ hlink_j, hlink_k, hgain.symm⟩

/-- Reattach a degree-$3$ vertex `v₀` and its three incident edges `e₁, e₂, e₃` inside `G` to a
subgraph `H ≤ G`. -/
@[expose] def attachStar3 {α β : Type*} (G : Graph α β) (v₀ : α) (e₁ e₂ e₃ : β) (H : Graph α β) :
    Graph α β :=
  (G.induce (insert v₀ V(H))).restrict (E(H) ∪ {e₁, e₂, e₃})

/-- `attachStar3` is a subgraph of `G` whenever `v₀ ∈ V(G)` and `H ≤ G`. -/
theorem attachStar3_le {α β : Type*} {G H : Graph α β} {v₀ : α} {e₁ e₂ e₃ : β}
    (hv₀ : v₀ ∈ V(G)) (hHG : H ≤ G) : attachStar3 G v₀ e₁ e₂ e₃ H ≤ G :=
  Graph.restrict_le.trans (G.induce_le (insert_subset hv₀ hHG.vertexSet_mono))

@[simp]
theorem vertexSet_attachStar3 {α β : Type*} (G : Graph α β) (v₀ : α) (e₁ e₂ e₃ : β)
    (H : Graph α β) : V(attachStar3 G v₀ e₁ e₂ e₃ H) = insert v₀ V(H) := rfl

/-- Exact edge set of `attachStar3` when `e₁, e₂, e₃` link `v₀` to vertices in `V(H)`. -/
theorem edgeSet_attachStar3 {α β : Type*} {G H : Graph α β} {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β}
    (hHG : H ≤ G) (hv₁ : v₁ ∈ V(H)) (hv₂ : v₂ ∈ V(H)) (hv₃ : v₃ ∈ V(H))
    (hl₁ : G.IsLink e₁ v₀ v₁) (hl₂ : G.IsLink e₂ v₀ v₂) (hl₃ : G.IsLink e₃ v₀ v₃) :
    E(attachStar3 G v₀ e₁ e₂ e₃ H) = E(H) ∪ {e₁, e₂, e₃} := by
  refine Subset.antisymm (by simp [attachStar3]) fun f hf ↦ ?_
  simp only [attachStar3, Graph.edgeSet_restrict, Graph.edgeSet_induce, mem_inter_iff,
    mem_ofPred_eq]
  refine ⟨?_, hf⟩
  rcases hf with hfH | hfS
  · obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet hfH
    exact ⟨x, y, hxy.mono hHG, mem_insert_of_mem _ hxy.left_mem, mem_insert_of_mem _ hxy.right_mem⟩
  · simp only [mem_insert_iff, mem_singleton_iff] at hfS
    rcases hfS with rfl | rfl | rfl
    · exact ⟨v₀, v₁, hl₁, mem_insert _ _, mem_insert_of_mem _ hv₁⟩
    · exact ⟨v₀, v₂, hl₂, mem_insert _ _, mem_insert_of_mem _ hv₂⟩
    · exact ⟨v₀, v₃, hl₃, mem_insert _ _, mem_insert_of_mem _ hv₃⟩

/-- Vertex and edge cardinalities of `attachStar3` when `v₀ ∉ V(H)` and `e₁, e₂, e₃` are pairwise
distinct edges linking `v₀` to `v₁, v₂, v₃ ∈ V(H)`. -/
theorem ncard_attachStar3 {α β : Type*} {G H : Graph α β} {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β}
    (hHG : H ≤ G) (hVfin : V(H).Finite) (hEfin : E(H).Finite) (hv₀H : v₀ ∉ V(H))
    (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h13 : e₁ ≠ e₃)
    (hv₁ : v₁ ∈ V(H)) (hv₂ : v₂ ∈ V(H)) (hv₃ : v₃ ∈ V(H))
    (hl₁ : G.IsLink e₁ v₀ v₁) (hl₂ : G.IsLink e₂ v₀ v₂) (hl₃ : G.IsLink e₃ v₀ v₃) :
    V(attachStar3 G v₀ e₁ e₂ e₃ H).ncard = V(H).ncard + 1 ∧
      E(attachStar3 G v₀ e₁ e₂ e₃ H).ncard = E(H).ncard + 3 := by
  have hnot_mem : ∀ {e w}, G.IsLink e v₀ w → e ∉ E(H) := fun {e w} hl heH ↦ by
    obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet heH
    rcases hl.left_eq_or_eq (hxy.mono hHG) with rfl | rfl
    · exact hv₀H hxy.left_mem
    · exact hv₀H hxy.right_mem
  have hdisj : Disjoint E(H) {e₁, e₂, e₃} := by
    rw [disjoint_iff_forall_ne]
    rintro a ha b hb rfl
    simp only [mem_insert_iff, mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl
    · exact hnot_mem hl₁ ha
    · exact hnot_mem hl₂ ha
    · exact hnot_mem hl₃ ha
  have hS_fin : ({e₁, e₂, e₃} : Set β).Finite := toFinite _
  have hS_card : ({e₁, e₂, e₃} : Set β).ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [h12, h13]) (toFinite _),
      ncard_pair h23]
  refine ⟨by rw [vertexSet_attachStar3, ncard_insert_of_notMem hv₀H hVfin], ?_⟩
  rw [edgeSet_attachStar3 hHG hv₁ hv₂ hv₃ hl₁ hl₂ hl₃,
    ncard_union_eq hdisj hEfin hS_fin, hS_card]

private lemma factor_star_edge {α β Γ Δ : Type*} [Group Γ] [Group Δ]
    (M : Graph.GainGraph α β Γ) (f : Γ →* Δ) {K : Graph α β} (hKM : K ≤ M.graph)
    {v₀ w : α} (hv₀K : v₀ ∈ V(K)) (hwK : w ∈ V(K)) {e : E(M.graph)}
    (hl : M.graph.IsLink e.1 v₀ w) (hvw : v₀ ≠ w) (ηK : V(K) → Δ)
    (hη₀ : ηK ⟨v₀, hv₀K⟩ = 1) (hηw : ηK ⟨w, hwK⟩ = (f (M.outwardGain v₀ e))⁻¹)
    (heK : e.1 ∈ E(K)) :
    let eK : E(K) := ⟨e.1, heK⟩
    f ((M.restrictSubgraph hKM).gain eK) =
      ηK ((M.restrictSubgraph hKM).orient.tail eK) *
        (ηK ((M.restrictSubgraph hKM).orient.head eK))⁻¹ := by
  intro eK
  have he_eq : Set.inclusion hKM.edgeSet_mono eK = e := Subtype.ext rfl
  have ht_coe : ((M.restrictSubgraph hKM).orient.tail eK : α) = (M.orient.tail e).1 :=
    M.orient.coe_restrict_tail hKM eK
  have hh_coe : ((M.restrictSubgraph hKM).orient.head eK : α) = (M.orient.head e).1 :=
    M.orient.coe_restrict_head hKM eK
  rw [M.restrictSubgraph_gain hKM eK, he_eq]
  rcases (M.orient.isLink e).eq_and_eq_or_eq_and_eq hl with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · have hout : M.outwardGain v₀ e = M.gain e := M.outwardGain_of_tail_eq ht
    have hv₀_eq : ηK ((M.restrictSubgraph hKM).orient.tail eK) = 1 :=
      (congrArg ηK (Subtype.ext (ht_coe.trans ht))).trans hη₀
    have hw_eq : ηK ((M.restrictSubgraph hKM).orient.head eK) = (f (M.outwardGain v₀ e))⁻¹ :=
      (congrArg ηK (Subtype.ext (hh_coe.trans hh))).trans hηw
    rw [hv₀_eq, hw_eq, hout, inv_inv, one_mul]
  · have ht_ne : (M.orient.tail e).1 ≠ v₀ := ht ▸ hvw.symm
    have hout : M.outwardGain v₀ e = (M.gain e)⁻¹ := M.outwardGain_of_tail_ne ht_ne
    have hw_eq : ηK ((M.restrictSubgraph hKM).orient.tail eK) = (f (M.outwardGain v₀ e))⁻¹ :=
      (congrArg ηK (Subtype.ext (ht_coe.trans ht))).trans hηw
    have hv₀_eq : ηK ((M.restrictSubgraph hKM).orient.head eK) = 1 :=
      (congrArg ηK (Subtype.ext (hh_coe.trans hh))).trans hη₀
    rw [hw_eq, hv₀_eq, hout, map_inv, inv_inv, inv_one, mul_one]

/-- Potential-gluing criterion for `attachStar3`: if `η : V(H) → Δ` factors `f ∘ gain` on `H` and
takes values `(f (M.outwardGain v₀ e_r))⁻¹` at `v_r` (`r = 1, 2, 3`), then `attachStar3` is
`f`-balanced. -/
theorem isHomBalanced_attachStar3 {α β Γ Δ : Type*} [Group Γ] [Group Δ]
    (M : Graph.GainGraph α β Γ) (f : Γ →* Δ) {H : Graph α β} (hHM : H ≤ M.graph)
    {v₀ v₁ v₂ v₃ : α} (hv₀ : v₀ ∈ V(M.graph)) (hv₀H : v₀ ∉ V(H))
    (hv₁ : v₁ ∈ V(H)) (hv₂ : v₂ ∈ V(H)) (hv₃ : v₃ ∈ V(H))
    {e₁ e₂ e₃ : E(M.graph)}
    (hl₁ : M.graph.IsLink e₁.1 v₀ v₁) (hl₂ : M.graph.IsLink e₂.1 v₀ v₂)
    (hl₃ : M.graph.IsLink e₃.1 v₀ v₃)
    (η : V(H) → Δ)
    (hη : ∀ d : E(H), f ((M.restrictSubgraph hHM).gain d) =
      η ((M.restrictSubgraph hHM).orient.tail d) *
        (η ((M.restrictSubgraph hHM).orient.head d))⁻¹)
    (hη₁ : η ⟨v₁, hv₁⟩ = (f (M.outwardGain v₀ e₁))⁻¹)
    (hη₂ : η ⟨v₂, hv₂⟩ = (f (M.outwardGain v₀ e₂))⁻¹)
    (hη₃ : η ⟨v₃, hv₃⟩ = (f (M.outwardGain v₀ e₃))⁻¹) :
    (M.restrictSubgraph (attachStar3_le hv₀ hHM :
      attachStar3 M.graph v₀ e₁.1 e₂.1 e₃.1 H ≤ M.graph)).IsHomBalanced f := by
  classical
  let K := attachStar3 M.graph v₀ e₁.1 e₂.1 e₃.1 H
  have hKM : K ≤ M.graph := attachStar3_le hv₀ hHM
  rw [(M.restrictSubgraph hKM).isHomBalanced_iff_exists_potential f]
  let ηK : V(K) → Δ := fun x ↦
    if hx : x.1 ∈ V(H) then η ⟨x.1, hx⟩ else 1
  have hηK_H : ∀ (x : V(K)) (hx : x.1 ∈ V(H)), ηK x = η ⟨x.1, hx⟩ := fun x hx ↦ by
    simp [ηK, hx]
  have hηK_v₀ : ηK ⟨v₀, mem_insert _ _⟩ = 1 := by simp [ηK, hv₀H]
  refine ⟨ηK, fun d ↦ ?_⟩
  have hd_mem : d.1 ∈ E(H) ∪ {e₁.1, e₂.1, e₃.1} := by
    rw [← edgeSet_attachStar3 hHM hv₁ hv₂ hv₃ hl₁ hl₂ hl₃]
    exact d.2
  rcases hd_mem with hdH | hdS
  · let d' : E(H) := ⟨d.1, hdH⟩
    have ht_eq : ((M.restrictSubgraph hKM).orient.tail d : α) =
        ((M.restrictSubgraph hHM).orient.tail d' : α) :=
      (M.orient.coe_restrict_tail hKM d).trans (M.orient.coe_restrict_tail hHM d').symm
    have hh_eq : ((M.restrictSubgraph hKM).orient.head d : α) =
        ((M.restrictSubgraph hHM).orient.head d' : α) :=
      (M.orient.coe_restrict_head hKM d).trans (M.orient.coe_restrict_head hHM d').symm
    have htH : ((M.restrictSubgraph hKM).orient.tail d).1 ∈ V(H) :=
      ht_eq ▸ ((M.restrictSubgraph hHM).orient.tail d').2
    have hhH : ((M.restrictSubgraph hKM).orient.head d).1 ∈ V(H) :=
      hh_eq ▸ ((M.restrictSubgraph hHM).orient.head d').2
    rw [hηK_H _ htH, hηK_H _ hhH]
    have ht_sub : (⟨((M.restrictSubgraph hKM).orient.tail d).1, htH⟩ : V(H)) =
        (M.restrictSubgraph hHM).orient.tail d' := Subtype.ext ht_eq
    have hh_sub : (⟨((M.restrictSubgraph hKM).orient.head d).1, hhH⟩ : V(H)) =
        (M.restrictSubgraph hHM).orient.head d' := Subtype.ext hh_eq
    rw [ht_sub, hh_sub]
    have hgain_eq : (M.restrictSubgraph hKM).gain d = (M.restrictSubgraph hHM).gain d' := rfl
    rw [hgain_eq]
    exact hη d'
  · simp only [mem_insert_iff, mem_singleton_iff] at hdS
    rcases hdS with heq | heq | heq
    · have hd_eq : d = ⟨e₁.1, heq ▸ d.2⟩ := Subtype.ext heq
      rw [hd_eq]
      exact factor_star_edge M f hKM (mem_insert _ _) (mem_insert_of_mem _ hv₁) hl₁
        (fun h ↦ hv₀H (h ▸ hv₁)) ηK hηK_v₀ ((hηK_H _ hv₁).trans hη₁) _
    · have hd_eq : d = ⟨e₂.1, heq ▸ d.2⟩ := Subtype.ext heq
      rw [hd_eq]
      exact factor_star_edge M f hKM (mem_insert _ _) (mem_insert_of_mem _ hv₂) hl₂
        (fun h ↦ hv₀H (h ▸ hv₂)) ηK hηK_v₀ ((hηK_H _ hv₂).trans hη₂) _
    · have hd_eq : d = ⟨e₃.1, heq ▸ d.2⟩ := Subtype.ext heq
      rw [hd_eq]
      exact factor_star_edge M f hKM (mem_insert _ _) (mem_insert_of_mem _ hv₃) hl₃
        (fun h ↦ hv₀H (h ▸ hv₃)) ηK hηK_v₀ ((hηK_H _ hv₃).trans hη₃) _

/-- Global-balance specialization of `isHomBalanced_attachStar3`. -/
theorem isBalanced_attachStar3 {α β Γ : Type*} [Group Γ]
    (M : Graph.GainGraph α β Γ) {H : Graph α β} (hHM : H ≤ M.graph)
    {v₀ v₁ v₂ v₃ : α} (hv₀ : v₀ ∈ V(M.graph)) (hv₀H : v₀ ∉ V(H))
    (hv₁ : v₁ ∈ V(H)) (hv₂ : v₂ ∈ V(H)) (hv₃ : v₃ ∈ V(H))
    {e₁ e₂ e₃ : E(M.graph)}
    (hl₁ : M.graph.IsLink e₁.1 v₀ v₁) (hl₂ : M.graph.IsLink e₂.1 v₀ v₂)
    (hl₃ : M.graph.IsLink e₃.1 v₀ v₃)
    (η : V(H) → Γ)
    (hη : ∀ d : E(H), (M.restrictSubgraph hHM).gain d =
      η ((M.restrictSubgraph hHM).orient.tail d) *
        (η ((M.restrictSubgraph hHM).orient.head d))⁻¹)
    (hη₁ : η ⟨v₁, hv₁⟩ = (M.outwardGain v₀ e₁)⁻¹)
    (hη₂ : η ⟨v₂, hv₂⟩ = (M.outwardGain v₀ e₂)⁻¹)
    (hη₃ : η ⟨v₃, hv₃⟩ = (M.outwardGain v₀ e₃)⁻¹) :
    (M.restrictSubgraph (attachStar3_le hv₀ hHM :
      attachStar3 M.graph v₀ e₁.1 e₂.1 e₃.1 H ≤ M.graph)).IsBalanced := by
  rw [Graph.GainGraph.isBalanced_iff_isHomBalanced_id]
  exact isHomBalanced_attachStar3 M (MonoidHom.id Γ) hHM hv₀ hv₀H hv₁ hv₂ hv₃ hl₁ hl₂ hl₃
    η hη hη₁ hη₂ hη₃

end CandidateOneReductionAndStar

/-! ### Blockers for non-loop $1$-reductions and condition-failure characterizations -/

section Blockers

/-- A `(2, 1)`-tight blocker for the $1$-reduction at `v₀` adding an edge between `v_i` and `v_j`:
a `(2, 1)`-tight subgraph `G_ij ≤ M.graph` with `v_i, v_j ∈ V(G_ij)` and `v₀ ∉ V(G_ij)`. -/
def IsTight21Blocker {α β Γ : Type*} [Group Γ] (M : Graph.GainGraph α β Γ)
    (v₀ v_i v_j : α) (G_ij : Graph α β) : Prop :=
  G_ij ≤ M.graph ∧ G_ij.IsKLTight 2 1 ∧ v_i ∈ V(G_ij) ∧ v_j ∈ V(G_ij) ∧ v₀ ∉ V(G_ij)

theorem isTight21Blocker_def {α β Γ : Type*} [Group Γ] (M : Graph.GainGraph α β Γ)
    (v₀ v_i v_j : α) (G_ij : Graph α β) :
    IsTight21Blocker M v₀ v_i v_j G_ij =
      (G_ij ≤ M.graph ∧ G_ij.IsKLTight 2 1 ∧ v_i ∈ V(G_ij) ∧ v_j ∈ V(G_ij) ∧ v₀ ∉ V(G_ij)) := by
  rfl

@[simp]
theorem isTight21Blocker_iff {α β Γ : Type*} [Group Γ] {M : Graph.GainGraph α β Γ}
    {v₀ v_i v_j : α} {G_ij : Graph α β} :
    IsTight21Blocker M v₀ v_i v_j G_ij ↔
      G_ij ≤ M.graph ∧ G_ij.IsKLTight 2 1 ∧ v_i ∈ V(G_ij) ∧ v_j ∈ V(G_ij) ∧ v₀ ∉ V(G_ij) := by
  rw [isTight21Blocker_def]

/-- A `χ`-balanced (purely periodic) blocker for the $1$-reduction at `v₀` replacing `e_i, e_j` by
an edge between `v_i` and `v_j`: a `(2, 2)`-tight `χ`-balanced subgraph `G_ij ≤ M.graph` with
`v_i, v_j ∈ V(G_ij)`, `v₀ ∉ V(G_ij)`, and every Serre path in `G_ij` from `v_i` to `v_j` having
`χ`-gain equal to `χ ((M.outwardGain v₀ e_i)⁻¹ * M.outwardGain v₀ e_j)`. -/
def IsHomBalancedBlocker {α β Γ : Type*} [Group Γ] (χ : Γ →* ℤˣ)
    (M : Graph.GainGraph α β Γ) (v₀ : α) (e_i e_j : E(M.graph)) (v_i v_j : α)
    (G_ij : Graph α β) : Prop :=
  ∃ (hG : G_ij ≤ M.graph) (hvi : v_i ∈ V(G_ij)) (hvj : v_j ∈ V(G_ij)),
    G_ij.IsKLTight 2 2 ∧ (M.restrictSubgraph hG).IsHomBalanced χ ∧ v₀ ∉ V(G_ij) ∧
      ∀ p : (M.restrictSubgraph hG).toSerreGraph.Path ⟨v_i, hvi⟩ ⟨v_j, hvj⟩,
        χ ((M.restrictSubgraph hG).walkGain p) =
          χ ((M.outwardGain v₀ e_i)⁻¹ * M.outwardGain v₀ e_j)

theorem isHomBalancedBlocker_def {α β Γ : Type*} [Group Γ] (χ : Γ →* ℤˣ)
    (M : Graph.GainGraph α β Γ) (v₀ : α) (e_i e_j : E(M.graph)) (v_i v_j : α)
    (G_ij : Graph α β) :
    IsHomBalancedBlocker χ M v₀ e_i e_j v_i v_j G_ij =
      (∃ (hG : G_ij ≤ M.graph) (hvi : v_i ∈ V(G_ij)) (hvj : v_j ∈ V(G_ij)),
        G_ij.IsKLTight 2 2 ∧ (M.restrictSubgraph hG).IsHomBalanced χ ∧ v₀ ∉ V(G_ij) ∧
          ∀ p : (M.restrictSubgraph hG).toSerreGraph.Path ⟨v_i, hvi⟩ ⟨v_j, hvj⟩,
            χ ((M.restrictSubgraph hG).walkGain p) =
              χ ((M.outwardGain v₀ e_i)⁻¹ * M.outwardGain v₀ e_j)) := by rfl

/-- Purely periodic blocker for `H ≤ pmGroup`. -/
def IsPurelyPeriodicBlocker {α β : Type*}
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    (hH : H ≤ pmGroup) (M : Graph.GainGraph α β H) (v₀ : α) (e_i e_j : E(M.graph))
    (v_i v_j : α) (G_ij : Graph α β) : Prop :=
  IsHomBalancedBlocker (subgroupReflectionSignHom hH) M v₀ e_i e_j v_i v_j G_ij

theorem isPurelyPeriodicBlocker_def {α β : Type*}
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    (hH : H ≤ pmGroup) (M : Graph.GainGraph α β H) (v₀ : α) (e_i e_j : E(M.graph))
    (v_i v_j : α) (G_ij : Graph α β) :
    IsPurelyPeriodicBlocker hH M v₀ e_i e_j v_i v_j G_ij =
      IsHomBalancedBlocker (subgroupReflectionSignHom hH) M v₀ e_i e_j v_i v_j G_ij := by rfl

/-- A balanced blocker for the $1$-reduction at `v₀` replacing `e_i, e_j` by an edge between `v_i`
and `v_j`: a `(2, 3)`-tight balanced subgraph `G_ij ≤ M.graph` with `v_i, v_j ∈ V(G_ij)`,
`v₀ ∉ V(G_ij)`, and every Serre path in `G_ij` from `v_i` to `v_j` having net gain
`(M.outwardGain v₀ e_i)⁻¹ * M.outwardGain v₀ e_j`. -/
def IsBalancedBlocker {α β Γ : Type*} [Group Γ]
    (M : Graph.GainGraph α β Γ) (v₀ : α) (e_i e_j : E(M.graph)) (v_i v_j : α)
    (G_ij : Graph α β) : Prop :=
  ∃ (hG : G_ij ≤ M.graph) (hvi : v_i ∈ V(G_ij)) (hvj : v_j ∈ V(G_ij)),
    G_ij.IsKLTight 2 3 ∧ (M.restrictSubgraph hG).IsBalanced ∧ v₀ ∉ V(G_ij) ∧
      ∀ p : (M.restrictSubgraph hG).toSerreGraph.Path ⟨v_i, hvi⟩ ⟨v_j, hvj⟩,
        (M.restrictSubgraph hG).walkGain p =
          (M.outwardGain v₀ e_i)⁻¹ * M.outwardGain v₀ e_j

theorem isBalancedBlocker_def {α β Γ : Type*} [Group Γ]
    (M : Graph.GainGraph α β Γ) (v₀ : α) (e_i e_j : E(M.graph)) (v_i v_j : α)
    (G_ij : Graph α β) :
    IsBalancedBlocker M v₀ e_i e_j v_i v_j G_ij =
      (∃ (hG : G_ij ≤ M.graph) (hvi : v_i ∈ V(G_ij)) (hvj : v_j ∈ V(G_ij)),
        G_ij.IsKLTight 2 3 ∧ (M.restrictSubgraph hG).IsBalanced ∧ v₀ ∉ V(G_ij) ∧
          ∀ p : (M.restrictSubgraph hG).toSerreGraph.Path ⟨v_i, hvi⟩ ⟨v_j, hvj⟩,
            (M.restrictSubgraph hG).walkGain p =
              (M.outwardGain v₀ e_i)⁻¹ * M.outwardGain v₀ e_j) := by rfl

private lemma rescale_potential {α β Γ Δ : Type*} [Group Γ] [Group Δ] (f : Γ →* Δ)
    {M : Graph.GainGraph α β Γ} {v₀ : α} {e_i e_j : E(M.graph)} {v_i v_j : α}
    {G_ij : Graph α β} (hG : G_ij ≤ M.graph) (hvi : v_i ∈ V(G_ij)) (hvj : v_j ∈ V(G_ij))
    (hconn : G_ij.Connected) (hbal : (M.restrictSubgraph hG).IsHomBalanced f)
    (hpath : ∀ p : (M.restrictSubgraph hG).toSerreGraph.Path ⟨v_i, hvi⟩ ⟨v_j, hvj⟩,
      f ((M.restrictSubgraph hG).walkGain p) =
        f ((M.outwardGain v₀ e_i)⁻¹ * M.outwardGain v₀ e_j)) :
    ∃ η : V(G_ij) → Δ,
      (∀ d : E(G_ij), f ((M.restrictSubgraph hG).gain d) =
        η ((M.restrictSubgraph hG).orient.tail d) *
          (η ((M.restrictSubgraph hG).orient.head d))⁻¹) ∧
      η ⟨v_i, hvi⟩ = (f (M.outwardGain v₀ e_i))⁻¹ ∧
      η ⟨v_j, hvj⟩ = (f (M.outwardGain v₀ e_j))⁻¹ := by
  obtain ⟨η₀, hη₀⟩ := ((M.restrictSubgraph hG).isHomBalanced_iff_exists_potential f).mp hbal
  obtain ⟨p⟩ := ((M.restrictSubgraph hG).nonempty_serrePath_iff_reachable
    ⟨v_i, hvi⟩ ⟨v_j, hvj⟩).mpr (hconn.reachable hvi hvj)
  have hp_eq := Graph.GainGraph.IsHomBalanced.potential_eq_of_path
    (M.restrictSubgraph hG) f η₀ hη₀ p
  have hp_gain := hpath p
  rw [map_mul, map_inv] at hp_gain
  let η₁ : V(G_ij) → Δ := η₀
  change _ = η₁ ⟨v_i, hvi⟩ * (η₁ ⟨v_j, hvj⟩)⁻¹ at hp_eq
  let c : Δ := (η₁ ⟨v_j, hvj⟩)⁻¹ * (f (M.outwardGain v₀ e_j))⁻¹
  refine ⟨fun x ↦ η₁ x * c,
    fun d ↦ by rw [hη₀ d]; change η₀ _ * (η₀ _)⁻¹ = (η₀ _ * c) * (η₀ _ * c)⁻¹; group,
    ?_, by dsimp only [c]; group⟩
  calc
    η₁ ⟨v_i, hvi⟩ * c = (η₁ ⟨v_i, hvi⟩ * (η₁ ⟨v_j, hvj⟩)⁻¹) * (f (M.outwardGain v₀ e_j))⁻¹ := by
      dsimp only [c]; group
    _ = ((f (M.outwardGain v₀ e_i))⁻¹ * f (M.outwardGain v₀ e_j)) *
        (f (M.outwardGain v₀ e_j))⁻¹ := by rw [← hp_eq, hp_gain]
    _ = (f (M.outwardGain v₀ e_i))⁻¹ := by group

/-- Normalized endpoint potential for a `χ`-balanced blocker: there exists `η : V(G_ij) → ℤˣ`
factoring `χ ∘ gain` with `η v_i = (χ (M.outwardGain v₀ e_i))⁻¹` and
`η v_j = (χ (M.outwardGain v₀ e_j))⁻¹`. -/
theorem exists_potential_of_isHomBalancedBlocker {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M : Graph.GainGraph α β Γ} {v₀ : α} {e_i e_j : E(M.graph)} {v_i v_j : α}
    {G_ij : Graph α β} (hB : IsHomBalancedBlocker χ M v₀ e_i e_j v_i v_j G_ij) :
    ∃ (hG : G_ij ≤ M.graph) (hvi : v_i ∈ V(G_ij)) (hvj : v_j ∈ V(G_ij))
      (η : V(G_ij) → ℤˣ),
      (∀ d : E(G_ij), χ ((M.restrictSubgraph hG).gain d) =
        η ((M.restrictSubgraph hG).orient.tail d) *
          (η ((M.restrictSubgraph hG).orient.head d))⁻¹) ∧
      η ⟨v_i, hvi⟩ = (χ (M.outwardGain v₀ e_i))⁻¹ ∧
      η ⟨v_j, hvj⟩ = (χ (M.outwardGain v₀ e_j))⁻¹ := by
  rw [isHomBalancedBlocker_def] at hB
  obtain ⟨hG, hvi, hvj, ht, hbal, _, hpath⟩ := hB
  exact ⟨hG, hvi, hvj, rescale_potential χ hG hvi hvj ht.connected_two_two hbal hpath⟩

/-- Normalized endpoint potential for a balanced blocker: there exists `η : V(G_ij) → Γ` factoring
`(M.restrictSubgraph hG).gain` with `η v_i = (M.outwardGain v₀ e_i)⁻¹` and
`η v_j = (M.outwardGain v₀ e_j)⁻¹`. -/
theorem exists_potential_of_isBalancedBlocker {α β Γ : Type*} [Group Γ]
    {M : Graph.GainGraph α β Γ} {v₀ : α} {e_i e_j : E(M.graph)} {v_i v_j : α}
    {G_ij : Graph α β} (hB : IsBalancedBlocker M v₀ e_i e_j v_i v_j G_ij) :
    ∃ (hG : G_ij ≤ M.graph) (hvi : v_i ∈ V(G_ij)) (hvj : v_j ∈ V(G_ij))
      (η : V(G_ij) → Γ),
      (∀ d : E(G_ij), (M.restrictSubgraph hG).gain d =
        η ((M.restrictSubgraph hG).orient.tail d) *
          (η ((M.restrictSubgraph hG).orient.head d))⁻¹) ∧
      η ⟨v_i, hvi⟩ = (M.outwardGain v₀ e_i)⁻¹ ∧
      η ⟨v_j, hvj⟩ = (M.outwardGain v₀ e_j)⁻¹ := by
  rw [isBalancedBlocker_def] at hB
  obtain ⟨hG, hvi, hvj, ht, hbal, _, hpath⟩ := hB
  exact ⟨hG, hvi, hvj, rescale_potential (MonoidHom.id Γ) hG hvi hvj ht.connected_two_three
    ((M.restrictSubgraph hG).isBalanced_iff_isHomBalanced_id.mp hbal) hpath⟩

private lemma addEdgeSubgraph_props {α β : Type*} {G G₀ : Graph α β} {v₀ : α} {eNew : β}
    {v_i v_j : α} (he : eNew ∉ E(G.deleteVerts {v₀}))
    (hv_i : v_i ∈ V(G.deleteVerts {v₀})) (hv_j : v_j ∈ V(G.deleteVerts {v₀}))
    (hG₀ : G₀ ≤ G.deleteVerts {v₀}) (hvi₀ : v_i ∈ V(G₀)) (hvj₀ : v_j ∈ V(G₀)) :
    ∃ K : Graph α β,
      K ≤ G.deleteVertexAddEdge v₀ eNew v_i v_j he hv_i hv_j ∧
        V(K) = V(G₀) ∧ E(K) = insert eNew E(G₀) ∧ eNew ∉ E(G₀) := by
  let K := ((G.deleteVertexAddEdge v₀ eNew v_i v_j he hv_i hv_j).induce V(G₀)).restrict
    (insert eNew E(G₀))
  have he_not : eNew ∉ E(G₀) := fun hmem ↦ he (hG₀.edgeSet_mono hmem)
  have hKle : K ≤ G.deleteVertexAddEdge v₀ eNew v_i v_j he hv_i hv_j :=
    Graph.restrict_le.trans (Graph.induce_le hG₀.vertexSet_mono)
  have hEK : E(K) = insert eNew E(G₀) := by
    refine Subset.antisymm (by simp [K]) fun f hf ↦ ?_
    simp only [K, Graph.edgeSet_restrict, Graph.edgeSet_induce, mem_inter_iff, mem_ofPred_eq]
    refine ⟨?_, hf⟩
    rcases mem_insert_iff.mp hf with rfl | hf₀
    · exact ⟨v_i, v_j, by simp, hvi₀, hvj₀⟩
    · obtain ⟨x, y, hxy⟩ := G₀.exists_isLink_of_mem_edgeSet hf₀
      exact ⟨x, y, Or.inl (hxy.mono hG₀), hxy.left_mem, hxy.right_mem⟩
  exact ⟨K, hKle, rfl, hEK, he_not⟩

/-- **Blocker characterization for Condition 1 (`(2, 1)`-tightness)**: for a loopless degree-$3$
vertex `v₀` of a `χ`-split-tight gain graph `M` and neighbours `v_i, v_j`, the candidate
$1$-reduction fails `(2, 1)`-tightness iff it has a `(2, 1)`-tight blocker. -/
theorem not_isKLTight_candidateOneRedLabelled_iff {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ) {v₀ : α} (hv₀ : v₀ ∈ V(M.graph))
    (hd : M.graph.degree v₀ = 3) (hloop : M.graph.loopSet v₀ = ∅)
    (e_i e_j : E(M.graph)) (hinc_i : M.graph.Inc e_i.1 v₀) {v_i v_j : α}
    (hv_i : v_i ∈ V(M.graph.deleteVerts {v₀})) (hv_j : v_j ∈ V(M.graph.deleteVerts {v₀})) :
    ¬ (candidateOneRedLabelled M v₀ e_i e_j hinc_i hv_i hv_j).graph.IsKLTight 2 1 ↔
      ∃ G_ij : Graph α β, IsTight21Blocker M v₀ v_i v_j G_ij := by
  let he_not := notMem_edgeSet_deleteVerts_of_inc hinc_i
  let L := candidateOneRedLabelled M v₀ e_i e_j hinc_i hv_i hv_j
  have hVfinL : V(L.graph).Finite :=
    hM.1.isKLSparse.finite_vertexSet.subset Graph.deleteVerts_le.vertexSet_mono
  have hEfinL : E(L.graph).Finite :=
    (hM.1.isKLSparse.finite_edgeSet.subset Graph.deleteVerts_le.edgeSet_mono).insert e_i.1
  have hcntL := (hM.ncard_edgeSet_deleteVertexAddEdge_add_eq_of_degree_three_loopless hv₀ hd hloop
    he_not hv_i hv_j).2
  rw [Graph.isKLTight_iff, not_and_or]
  have hcnt_not : ¬ (E(L.graph).ncard + 1 ≠ 2 * V(L.graph).ncard) := not_not.mpr hcntL
  rw [or_iff_left hcnt_not, Graph.isKLSparse_iff_forall_subgraph hVfinL hEfinL]
  push Not
  constructor
  · rintro ⟨K, hKL, hKE, hKbad⟩
    rcases Graph.deleteVertexAddEdge_subgraph_dichotomy he_not hv_i hv_j hKL with
      ⟨_, hKdel⟩ | ⟨heK, hlinkK, hK₀del⟩
    · have hle := (hM.1.isKLSparse.mono_le (hKdel.trans Graph.deleteVerts_le)
        |>.ncard_edgeSet_add_le_of_nonempty hKE)
      omega
    · let K₀ := K.deleteEdges {e_i.1}
      have hK₀M : K₀ ≤ M.graph := hK₀del.trans Graph.deleteVerts_le
      have hviK₀ : v_i ∈ V(K₀) := hlinkK.left_mem
      have hvjK₀ : v_j ∈ V(K₀) := hlinkK.right_mem
      have hv₀K₀ : v₀ ∉ V(K₀) := fun hmem ↦ by
        have hm := hK₀del.vertexSet_mono hmem
        rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff] at hm
        exact hm.2 rfl
      have hEK : E(K).ncard = E(K₀).ncard + 1 := by
        have hEq : E(K₀) = E(K) \ {e_i.1} := by simp [K₀]
        have := ncard_sdiff_singleton_add_one heK (hEfinL.subset hKL.edgeSet_mono)
        rw [← hEq] at this; omega
      have hVK : V(K₀).ncard = V(K).ncard := rfl
      have hsp₀ : K₀.IsKLSparse 2 1 := hM.1.isKLSparse.mono_le hK₀M
      have hVK_pos : 1 ≤ V(K₀).ncard :=
        (ncard_pos (hVfinL.subset hK₀del.vertexSet_mono)).mpr ⟨v_i, hviK₀⟩
      have hle₀ := hsp₀.ncard_edgeSet_add_le_of_one_le (by omega) hVK_pos
      exact ⟨K₀, hK₀M, Graph.isKLTight_iff.mpr ⟨hsp₀, by omega⟩, hviK₀, hvjK₀, hv₀K₀⟩
  · rintro ⟨G_ij, hGM, ht, hvi, hvj, hv₀G⟩
    have hGdel := le_deleteVerts_singleton_of_notMem hGM hv₀G
    obtain ⟨K, hKle, hVK, hEK, he_notG⟩ :=
      addEdgeSubgraph_props he_not hv_i hv_j hGdel hvi hvj
    refine ⟨K, hKle, ⟨e_i.1, hEK ▸ mem_insert _ _⟩, ?_⟩
    rw [hVK, hEK, ncard_insert_of_notMem he_notG ht.isKLSparse.finite_edgeSet]
    have := ht.ncard_edgeSet_add_eq
    omega

private lemma not_homBalanced_sparse_aux {α β Γ Δ : Type*} [Group Γ] [Group Δ]
    (f : Γ →* Δ) {l : ℕ} (hl4 : l ≤ 4)
    {M : Graph.GainGraph α β Γ} (hVfinM : V(M.graph).Finite) (hEfinM : E(M.graph).Finite)
    (hM_sp : ∀ ⦃H : Graph α β⦄ (hHM : H ≤ M.graph),
      (M.restrictSubgraph hHM).IsHomBalanced f → H.IsKLSparse 2 l)
    {v₀ : α} (e_i e_j : E(M.graph)) (hinc_i : M.graph.Inc e_i.1 v₀)
    {v_i v_j : α} (hne : v_i ≠ v_j)
    (hv_i : v_i ∈ V(M.graph.deleteVerts {v₀})) (hv_j : v_j ∈ V(M.graph.deleteVerts {v₀}))
    (hconn_tight : ∀ G₀ : Graph α β, G₀.IsKLTight 2 l → G₀.Connected) :
    (¬ ∀ ⦃H : Graph α β⦄ (hHL : H ≤ (candidateOneRedLabelled M v₀ e_i e_j hinc_i hv_i hv_j).graph),
        ((candidateOneRedLabelled M v₀ e_i e_j hinc_i hv_i hv_j).restrictSubgraph hHL).IsHomBalanced
          f → H.IsKLSparse 2 l) ↔
      ∃ (G_ij : Graph α β) (hG : G_ij ≤ M.graph) (hvi : v_i ∈ V(G_ij)) (hvj : v_j ∈ V(G_ij)),
        G_ij.IsKLTight 2 l ∧ (M.restrictSubgraph hG).IsHomBalanced f ∧ v₀ ∉ V(G_ij) ∧
          ∀ p : (M.restrictSubgraph hG).toSerreGraph.Path ⟨v_i, hvi⟩ ⟨v_j, hvj⟩,
            f ((M.restrictSubgraph hG).walkGain p) =
              f ((M.outwardGain v₀ e_i)⁻¹ * M.outwardGain v₀ e_j) := by
  let he_not := notMem_edgeSet_deleteVerts_of_inc hinc_i
  let L := candidateOneRedLabelled M v₀ e_i e_j hinc_i hv_i hv_j
  have hVfinL : V(L.graph).Finite := hVfinM.subset Graph.deleteVerts_le.vertexSet_mono
  have hEfinL : E(L.graph).Finite :=
    (hEfinM.subset Graph.deleteVerts_le.edgeSet_mono).insert e_i.1
  push Not
  constructor
  · rintro ⟨K, hKL, hbalK, hnotSp⟩
    rw [Graph.isKLSparse_iff_forall_subgraph (hVfinL.subset hKL.vertexSet_mono)
      (hEfinL.subset hKL.edgeSet_mono)] at hnotSp
    push Not at hnotSp
    obtain ⟨H', hH'K, hH'E, hH'bad⟩ := hnotSp
    have hH'L : H' ≤ L.graph := hH'K.trans hKL
    have hbalH' : (L.restrictSubgraph hH'L).IsHomBalanced f := by
      obtain ⟨η, hη⟩ := ((L.restrictSubgraph hKL).isHomBalanced_iff_exists_potential f).mp hbalK
      rw [(L.restrictSubgraph hH'L).isHomBalanced_iff_exists_potential f]
      refine ⟨fun x ↦ η ⟨x.1, hH'K.vertexSet_mono x.2⟩, fun d ↦ ?_⟩
      let dK : E((L.restrictSubgraph hKL).graph) := ⟨d.1, hH'K.edgeSet_mono d.2⟩
      have hd := hη dK
      have ht_coe : ((L.restrictSubgraph hH'L).orient.tail d : α) =
          ((L.restrictSubgraph hKL).orient.tail dK : α) :=
        (L.coe_restrictSubgraph_tail hH'L d).trans (L.coe_restrictSubgraph_tail hKL dK).symm
      have hh_coe : ((L.restrictSubgraph hH'L).orient.head d : α) =
          ((L.restrictSubgraph hKL).orient.head dK : α) :=
        (L.coe_restrictSubgraph_head hH'L d).trans (L.coe_restrictSubgraph_head hKL dK).symm
      have hgain : (L.restrictSubgraph hH'L).gain d = (L.restrictSubgraph hKL).gain dK := rfl
      exact (congrArg f hgain).trans (hd.trans (congrArg₂ (fun x y ↦ x * y⁻¹)
        (congrArg η (Subtype.ext ht_coe.symm)) (congrArg η (Subtype.ext hh_coe.symm))))
    have transfer_old : ∀ {S : Graph α β} (hSH' : S ≤ H') (hSdel : S ≤ M.graph.deleteVerts {v₀})
        (η : V((L.restrictSubgraph hH'L).graph) → Δ)
        (_ : ∀ d : E((L.restrictSubgraph hH'L).graph), f ((L.restrictSubgraph hH'L).gain d) =
          η ((L.restrictSubgraph hH'L).orient.tail d) *
            (η ((L.restrictSubgraph hH'L).orient.head d))⁻¹),
        let hSM : S ≤ M.graph := hSdel.trans Graph.deleteVerts_le
        ∀ d : E(S), f ((M.restrictSubgraph hSM).gain d) =
          η ⟨((M.restrictSubgraph hSM).orient.tail d).1,
            hSH'.vertexSet_mono ((M.restrictSubgraph hSM).orient.tail d).2⟩ *
          (η ⟨((M.restrictSubgraph hSM).orient.head d).1,
            hSH'.vertexSet_mono ((M.restrictSubgraph hSM).orient.head d).2⟩)⁻¹ := by
      intro S hSH' hSdel η hη hSM d
      have hdH' : d.1 ∈ E(H') := hSH'.edgeSet_mono d.2
      have hd_del : d.1 ∈ E(M.graph.deleteVerts {v₀}) := hSdel.edgeSet_mono d.2
      let d' : E((L.restrictSubgraph hH'L).graph) := ⟨d.1, hdH'⟩
      let dL : E(L.graph) := ⟨d.1, hH'L.edgeSet_mono hdH'⟩
      have hgain_eq : (L.restrictSubgraph hH'L).gain d' = (M.restrictSubgraph hSM).gain d :=
        candidateOneRedLabelled_gain_old M v₀ e_i e_j hinc_i hv_i hv_j (f := dL) hd_del
      have ht_coe : ((L.restrictSubgraph hH'L).orient.tail d' : α) =
          ((M.restrictSubgraph hSM).orient.tail d : α) := by
        rw [L.coe_restrictSubgraph_tail hH'L d', M.coe_restrictSubgraph_tail hSM d]
        exact (Graph.Orientation.coe_deleteVertexAddEdge_tail_of_mem
          (M.deleteVertex v₀).orient he_not hv_i hv_j (e := dL) hd_del).trans
          (M.orient.coe_restrict_tail Graph.deleteVerts_le ⟨dL.1, hd_del⟩)
      have hh_coe : ((L.restrictSubgraph hH'L).orient.head d' : α) =
          ((M.restrictSubgraph hSM).orient.head d : α) := by
        rw [L.coe_restrictSubgraph_head hH'L d', M.coe_restrictSubgraph_head hSM d]
        exact (Graph.Orientation.coe_deleteVertexAddEdge_head_of_mem
          (M.deleteVertex v₀).orient he_not hv_i hv_j (e := dL) hd_del).trans
          (M.orient.coe_restrict_head Graph.deleteVerts_le ⟨dL.1, hd_del⟩)
      exact (congrArg f hgain_eq.symm).trans ((hη d').trans (congrArg₂ (fun x y ↦ x * y⁻¹)
        (congrArg η (Subtype.ext ht_coe)) (congrArg η (Subtype.ext hh_coe))))
    rcases Graph.deleteVertexAddEdge_subgraph_dichotomy he_not hv_i hv_j hH'L with
      ⟨_, hH'del⟩ | ⟨heH', hlinkH', hH₀del⟩
    · have hH'M : H' ≤ M.graph := hH'del.trans Graph.deleteVerts_le
      obtain ⟨η, hη⟩ := ((L.restrictSubgraph hH'L).isHomBalanced_iff_exists_potential f).mp hbalH'
      have hbalM : (M.restrictSubgraph hH'M).IsHomBalanced f :=
        ((M.restrictSubgraph hH'M).isHomBalanced_iff_exists_potential f).mpr
          ⟨fun x ↦ η ⟨x.1, x.2⟩, transfer_old le_rfl hH'del η hη⟩
      have hle := (hM_sp hH'M hbalM).ncard_edgeSet_add_le_of_nonempty hH'E
      omega
    · let G₀ := H'.deleteEdges {e_i.1}
      have hG₀M : G₀ ≤ M.graph := hH₀del.trans Graph.deleteVerts_le
      have hvi₀ : v_i ∈ V(G₀) := hlinkH'.left_mem
      have hvj₀ : v_j ∈ V(G₀) := hlinkH'.right_mem
      have hv₀₀ : v₀ ∉ V(G₀) := fun hmem ↦ by
        have hm := hH₀del.vertexSet_mono hmem
        rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff] at hm
        exact hm.2 rfl
      obtain ⟨η, hη⟩ := ((L.restrictSubgraph hH'L).isHomBalanced_iff_exists_potential f).mp hbalH'
      let η₀ : V(G₀) → Δ := fun x ↦ η ⟨x.1, x.2⟩
      have hη₀ : ∀ d : E(G₀), f ((M.restrictSubgraph hG₀M).gain d) =
          η₀ ((M.restrictSubgraph hG₀M).orient.tail d) *
            (η₀ ((M.restrictSubgraph hG₀M).orient.head d))⁻¹ :=
        transfer_old Graph.deleteEdges_le hH₀del η hη
      have hbal₀ : (M.restrictSubgraph hG₀M).IsHomBalanced f :=
        ((M.restrictSubgraph hG₀M).isHomBalanced_iff_exists_potential f).mpr ⟨η₀, hη₀⟩
      have hsp₀ : G₀.IsKLSparse 2 l := hM_sp hG₀M hbal₀
      have hV2 : 2 ≤ V(G₀).ncard := by
        have hsub : ({v_i, v_j} : Set α) ⊆ V(G₀) := pair_subset hvi₀ hvj₀
        simpa [ncard_pair hne] using
          ncard_le_ncard hsub (hVfinL.subset hH₀del.vertexSet_mono)
      have hle₀ := hsp₀.ncard_edgeSet_add_le_of_two_le hl4 hV2
      have hEH' : E(H').ncard = E(G₀).ncard + 1 := by
        have hEq : E(G₀) = E(H') \ {e_i.1} := by simp [G₀]
        have := ncard_sdiff_singleton_add_one heH' (hEfinL.subset hH'L.edgeSet_mono)
        rw [← hEq] at this; omega
      have hVG₀ : V(G₀).ncard = V(H').ncard := rfl
      have hcnt₀ : E(G₀).ncard + l = 2 * V(G₀).ncard := by omega
      let eNew' : E((L.restrictSubgraph hH'L).graph) := ⟨e_i.1, heH'⟩
      have hnew := hη eNew'
      have hnew_gain : (L.restrictSubgraph hH'L).gain eNew' =
          (M.outwardGain v₀ e_i)⁻¹ * M.outwardGain v₀ e_j :=
        candidateOneRedLabelled_gain_new M v₀ e_i e_j hinc_i hv_i hv_j (hH'L.edgeSet_mono heH')
      have hnew_t : (L.restrictSubgraph hH'L).orient.tail eNew' = ⟨v_i, hvi₀⟩ :=
        Subtype.ext ((L.coe_restrictSubgraph_tail hH'L eNew').trans
          (Graph.Orientation.coe_deleteVertexAddEdge_tail_new _ he_not hv_i hv_j _))
      have hnew_h : (L.restrictSubgraph hH'L).orient.head eNew' = ⟨v_j, hvj₀⟩ :=
        Subtype.ext ((L.coe_restrictSubgraph_head hH'L eNew').trans
          (Graph.Orientation.coe_deleteVertexAddEdge_head_new _ he_not hv_i hv_j _))
      rw [hnew_gain, hnew_t, hnew_h] at hnew
      refine ⟨G₀, hG₀M, hvi₀, hvj₀, Graph.isKLTight_iff.mpr ⟨hsp₀, hcnt₀⟩, hbal₀, hv₀₀,
        fun p ↦ ?_⟩
      have hp := Graph.GainGraph.IsHomBalanced.potential_eq_of_path
        (M.restrictSubgraph hG₀M) f η₀ hη₀ p
      exact hp.trans hnew.symm
  · rintro ⟨G_ij, hG, hvi, hvj, ht, hbal, hv₀G, hpath⟩
    obtain ⟨η, hη, hηi, hηj⟩ :=
      rescale_potential f hG hvi hvj (hconn_tight G_ij ht) hbal hpath
    have hGdel := le_deleteVerts_singleton_of_notMem hG hv₀G
    obtain ⟨K, hKle, hVK, hEK, he_notG⟩ :=
      addEdgeSubgraph_props he_not hv_i hv_j hGdel hvi hvj
    have hKL : K ≤ L.graph := hKle
    have he_memK : e_i.1 ∈ E(K) := by rw [hEK]; exact mem_insert _ _
    refine ⟨K, hKL, ?_, fun hspK ↦ ?_⟩
    · rw [(L.restrictSubgraph hKL).isHomBalanced_iff_exists_potential f]
      let ηK : V(K) → Δ := fun x ↦ η ⟨x.1, by rw [← hVK]; exact x.2⟩
      refine ⟨ηK, fun d ↦ ?_⟩
      have hd_cases : d.1 = e_i.1 ∨ d.1 ∈ E(G_ij) := by
        have hm : d.1 ∈ insert e_i.1 E(G_ij) := by rw [← hEK]; exact d.2
        exact mem_insert_iff.mp hm
      rcases hd_cases with hd_new | hd_old
      · let dNew : E((L.restrictSubgraph hKL).graph) := ⟨e_i.1, he_memK⟩
        have hd_eq : d = dNew := Subtype.ext hd_new
        rw [hd_eq, L.restrictSubgraph_gain,
          candidateOneRedLabelled_gain_new M v₀ e_i e_j hinc_i hv_i hv_j _]
        have ht_coe : ((L.restrictSubgraph hKL).orient.tail dNew : α) = v_i :=
          (L.coe_restrictSubgraph_tail hKL dNew).trans
            (Graph.Orientation.coe_deleteVertexAddEdge_tail_new _ he_not hv_i hv_j _)
        have hh_coe : ((L.restrictSubgraph hKL).orient.head dNew : α) = v_j :=
          (L.coe_restrictSubgraph_head hKL dNew).trans
            (Graph.Orientation.coe_deleteVertexAddEdge_head_new _ he_not hv_i hv_j _)
        have ht_val : ηK ((L.restrictSubgraph hKL).orient.tail dNew) = η ⟨v_i, hvi⟩ :=
          congrArg η (Subtype.ext ht_coe)
        have hh_val : ηK ((L.restrictSubgraph hKL).orient.head dNew) = η ⟨v_j, hvj⟩ :=
          congrArg η (Subtype.ext hh_coe)
        rw [ht_val, hh_val, hηi, hηj, map_mul, map_inv, inv_inv]
      · let d₀ : E(G_ij) := ⟨d.1, hd_old⟩
        let dL : E(L.graph) := ⟨d.1, hKL.edgeSet_mono d.2⟩
        have hd_del : d.1 ∈ E(M.graph.deleteVerts {v₀}) := hGdel.edgeSet_mono hd_old
        rw [L.restrictSubgraph_gain,
          candidateOneRedLabelled_gain_old M v₀ e_i e_j hinc_i hv_i hv_j (f := dL) hd_del]
        have ht_coe : ((L.restrictSubgraph hKL).orient.tail d : α) =
            ((M.restrictSubgraph hG).orient.tail d₀ : α) := by
          rw [L.coe_restrictSubgraph_tail hKL d, M.coe_restrictSubgraph_tail hG d₀]
          exact (Graph.Orientation.coe_deleteVertexAddEdge_tail_of_mem
            (M.deleteVertex v₀).orient he_not hv_i hv_j (e := dL) hd_del).trans
            (M.orient.coe_restrict_tail Graph.deleteVerts_le ⟨dL.1, hd_del⟩)
        have hh_coe : ((L.restrictSubgraph hKL).orient.head d : α) =
            ((M.restrictSubgraph hG).orient.head d₀ : α) := by
          rw [L.coe_restrictSubgraph_head hKL d, M.coe_restrictSubgraph_head hG d₀]
          exact (Graph.Orientation.coe_deleteVertexAddEdge_head_of_mem
            (M.deleteVertex v₀).orient he_not hv_i hv_j (e := dL) hd_del).trans
            (M.orient.coe_restrict_head Graph.deleteVerts_le ⟨dL.1, hd_del⟩)
        have ht_val : ηK ((L.restrictSubgraph hKL).orient.tail d) =
            η ((M.restrictSubgraph hG).orient.tail d₀) := congrArg η (Subtype.ext ht_coe)
        have hh_val : ηK ((L.restrictSubgraph hKL).orient.head d) =
            η ((M.restrictSubgraph hG).orient.head d₀) := congrArg η (Subtype.ext hh_coe)
        rw [ht_val, hh_val]
        exact hη d₀
    · have hle := hspK.ncard_edgeSet_add_le_of_nonempty ⟨e_i.1, he_memK⟩
      rw [hVK, hEK, ncard_insert_of_notMem he_notG ht.isKLSparse.finite_edgeSet] at hle
      have := ht.ncard_edgeSet_add_eq
      omega

/-- **Blocker characterization for Condition 2 (`χ`-balanced `(2, 2)`-sparsity)**: for distinct
neighbours `v_i ≠ v_j`, `candidateOneRedLabelled` has a `χ`-balanced subgraph violating
`(2, 2)`-sparsity iff it has a `χ`-balanced blocker. -/
theorem not_homBalanced_sparse_candidateOneRedLabelled_iff {α β Γ : Type*} [Group Γ]
    (χ : Γ →* ℤˣ) {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ) {v₀ : α}
    (e_i e_j : E(M.graph)) (hinc_i : M.graph.Inc e_i.1 v₀) {v_i v_j : α} (hne : v_i ≠ v_j)
    (hv_i : v_i ∈ V(M.graph.deleteVerts {v₀})) (hv_j : v_j ∈ V(M.graph.deleteVerts {v₀})) :
    (¬ ∀ ⦃H : Graph α β⦄ (hHL : H ≤ (candidateOneRedLabelled M v₀ e_i e_j hinc_i hv_i hv_j).graph),
        ((candidateOneRedLabelled M v₀ e_i e_j hinc_i hv_i hv_j).restrictSubgraph hHL).IsHomBalanced
          χ → H.IsKLSparse 2 2) ↔
      ∃ G_ij : Graph α β, IsHomBalancedBlocker χ M v₀ e_i e_j v_i v_j G_ij := by
  simpa only [isHomBalancedBlocker_def] using
    not_homBalanced_sparse_aux χ (by omega) hM.1.isKLSparse.finite_vertexSet
      hM.1.isKLSparse.finite_edgeSet hM.2.1 e_i e_j hinc_i hne hv_i hv_j
      fun _ ht ↦ ht.connected_two_two

/-- **Blocker characterization for Condition 3 (balanced `(2, 3)`-sparsity)**: for distinct
neighbours `v_i ≠ v_j`, `candidateOneRedLabelled` has a balanced subgraph violating
`(2, 3)`-sparsity iff it has a balanced blocker. -/
theorem not_balanced_sparse_candidateOneRedLabelled_iff {α β Γ : Type*} [Group Γ] {χ : Γ →* ℤˣ}
    {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ) {v₀ : α}
    (e_i e_j : E(M.graph)) (hinc_i : M.graph.Inc e_i.1 v₀) {v_i v_j : α} (hne : v_i ≠ v_j)
    (hv_i : v_i ∈ V(M.graph.deleteVerts {v₀})) (hv_j : v_j ∈ V(M.graph.deleteVerts {v₀})) :
    (¬ ∀ ⦃H : Graph α β⦄ (hHL : H ≤ (candidateOneRedLabelled M v₀ e_i e_j hinc_i hv_i hv_j).graph),
        ((candidateOneRedLabelled M v₀ e_i e_j hinc_i hv_i hv_j).restrictSubgraph hHL).IsBalanced →
          H.IsKLSparse 2 3) ↔
      ∃ G_ij : Graph α β, IsBalancedBlocker M v₀ e_i e_j v_i v_j G_ij := by
  have hiff := not_homBalanced_sparse_aux (MonoidHom.id Γ) (l := 3) (by omega)
    hM.1.isKLSparse.finite_vertexSet hM.1.isKLSparse.finite_edgeSet
    (fun H hHM hbal ↦
      hM.2.2 hHM ((M.restrictSubgraph hHM).isBalanced_iff_isHomBalanced_id.mpr hbal))
    e_i e_j hinc_i hne hv_i hv_j (fun _ ht ↦ ht.connected_two_three)
  refine Iff.trans ?_ (hiff.trans ?_)
  · refine not_congr (forall_congr' fun H ↦ forall_congr' fun hHL ↦ ?_)
    rw [((candidateOneRedLabelled M v₀ e_i e_j hinc_i hv_i hv_j).restrictSubgraph
      hHL).isBalanced_iff_isHomBalanced_id]
  · refine exists_congr fun G_ij ↦ ?_
    rw [isBalancedBlocker_def]
    refine exists_congr fun hG ↦ exists_congr fun hvi ↦ exists_congr fun hvj ↦
      and_congr_right' (and_congr (M.restrictSubgraph hG).isBalanced_iff_isHomBalanced_id.symm ?_)
    rfl

end Blockers

end Papers.arxiv_2502_14392
