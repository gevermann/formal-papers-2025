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

public import Papers.arxiv_2502_14392.Blockers

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Group

/-!
# $1$-Reductions on Degree-$3$ Vertices with Two Neighbours

This module formalizes the admissibility of gained $1$-reductions at any loopless degree-$3$
vertex `v₀` with exactly $2$ distinct neighbours `v₁ ≠ v₂` (one simple edge `e₁` to `v₁` and a
pair of parallel edges `e₂, e₃` to `v₂`) in a `χ`-split-tight gain multigraph:
1. Loop reduction when `χ (M.outwardGain v₀ e₂) ≠ χ (M.outwardGain v₀ e₃)` and `G - v₀ + e₂₃` is
   `(2, 1)`-tight (`isSplitTight_candidateOneRedLabelled_of_loop_of_isKLTight`).
2. Non-loop reduction to `G - v₀ + e₁₂` or `G - v₀ + e₁₃` when `χ`-components differ and
   `G - v₀ + e₂₃` is not `(2, 1)`-tight
   (`isSplitTight_candidateOneRedLabelled_or_of_not_isKLTight_loop`).
3. Structure of `(2, 3)`-sparse multigraphs satisfying `|E| = 2 * |V| - 4`
   (`connected_or_two_isolated_of_isKLSparse_two_three`).
4. Non-loop reduction to `G - v₀ + e₁₂` or `G - v₀ + e₁₃` when `e₂` and `e₃` have equal
   `χ`-components (`isSplitTight_candidateOneRedLabelled_or_of_chi_eq`), gluing normalized
   potentials across $2$-vertex blocker intersections.
5. Combined existence theorem for degree-$3$ vertices with $2$ distinct neighbours
   (`exists_isGainedOneRedAt_of_degree_three_two_neighbours`) and its `pmGroup` specialization.

## Main declarations

* `isSplitTight_candidateOneRedLabelled_of_loop_of_isKLTight`.
* `isSplitTight_candidateOneRedLabelled_or_of_not_isKLTight_loop`.
* `connected_or_two_isolated_of_isKLSparse_two_three`.
* `isSplitTight_candidateOneRedLabelled_or_of_chi_eq`.
* `exists_isGainedOneRedAt_of_degree_three_two_neighbours`,
  `exists_isGainedOneRedAt_isPmTight_of_degree_three_two_neighbours`.

## Source correspondence (`arXiv:2502.14392`)

* `main.tex`: Subsection `\ref{SubsubsectNeighbour2}`
  (lines 573–743), proving Lemma `\ref{Degree3Neighbour2Loop}`,
  Lemma `\ref{Degree3Neighbour2OverLoop}`, Lemma `\ref{ConnectedSmall}`,
  Lemma `\ref{Degree3Neighbour2MatchLoop}`, and Proposition `\ref{Degree3Neighbour2}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_14392

open Set
open scoped Graph

/-! ### Internal helpers on parallel outward gains, star bounds, and blocker intersections -/

section Helpers

private lemma restrictSubgraph_labelled_of_eq {α β Γ : Type*}
    {L₁ L₂ : Graph.LabelledGraph α β Γ} (hEq : L₁ = L₂) {H : Graph α β}
    (h₁ : H ≤ L₁.graph) (h₂ : H ≤ L₂.graph) :
    L₁.restrictSubgraph h₁ = L₂.restrictSubgraph h₂ := by
  subst hEq; rfl

private lemma restrictSubgraph_deleteVertex {α β Γ : Type*} [Group Γ]
    (M : Graph.GainGraph α β Γ) (v₀ : α) {H : Graph α β}
    (hH : H ≤ (M.deleteVertex v₀).graph) :
    (M.deleteVertex v₀).restrictSubgraph hH =
      M.restrictSubgraph (hH.trans Graph.deleteVerts_le) :=
  M.restrictSubgraph_restrictSubgraph Graph.deleteVerts_le hH

/-- Distinct parallel non-loop edges `e₂ ≠ e₃` between `v₀` and `v₂` in a validated `GainGraph`
have distinct outward gains from `v₀`. -/
private lemma outwardGain_ne_of_isLink_ne {α β Γ : Type*} [Group Γ]
    {M : Graph.GainGraph α β Γ} {v₀ v₂ : α}
    {e₂ e₃ : E(M.graph)} (h23 : e₂ ≠ e₃)
    (hl₂ : M.graph.IsLink e₂.1 v₀ v₂) (hl₃ : M.graph.IsLink e₃.1 v₀ v₂) :
    M.outwardGain v₀ e₂ ≠ M.outwardGain v₀ e₃ := by
  intro hg_eq
  let R := M.reorientOutward v₀
  have ht₂ : (R.orient.tail e₂).1 = v₀ := M.reorientOutward_tail_of_inc hl₂.inc_left
  have ht₃ : (R.orient.tail e₃).1 = v₀ := M.reorientOutward_tail_of_inc hl₃.inc_left
  have hh₂ : (R.orient.head e₂).1 = v₂ := by
    rw [M.reorientOutward_head_of_inc hl₂.inc_left]
    exact (hl₂.right_unique (M.isLink_otherEnd_of_inc hl₂.inc_left)).symm
  have hh₃ : (R.orient.head e₃).1 = v₂ := by
    rw [M.reorientOutward_head_of_inc hl₃.inc_left]
    exact (hl₃.right_unique (M.isLink_otherEnd_of_inc hl₃.inc_left)).symm
  have hgR : R.gain e₂ = R.gain e₃ := by
    rw [M.reorientOutward_gain_of_inc hl₂.inc_left, M.reorientOutward_gain_of_inc hl₃.inc_left]
    exact hg_eq
  exact h23 (R.eq_of_same_orient_gain_eq e₂ e₃
    (Subtype.ext (ht₂.trans ht₃.symm)) (Subtype.ext (hh₂.trans hh₃.symm)) hgR)

/-- Reattaching `v₀` and its three incident edges `e₁` (to `v₁`) and `e₂, e₃` (to `v₂`) to any
subgraph `H ≤ M.graph` avoiding `v₀` and containing `v₁, v₂` forces `|E(H)| + 2 ≤ 2 * |V(H)|`. -/
private lemma ncard_edgeSet_add_two_le_of_mem_v1_v2 {α β Γ : Type*} [Group Γ]
    {χ : Γ →* ℤˣ} {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ v₁ v₂ : α} (hv₀ : v₀ ∈ V(M.graph))
    {e₁ e₂ e₃ : E(M.graph)} (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h13 : e₁ ≠ e₃)
    (hl₁ : M.graph.IsLink e₁.1 v₀ v₁) (hl₂ : M.graph.IsLink e₂.1 v₀ v₂)
    (hl₃ : M.graph.IsLink e₃.1 v₀ v₂)
    {H : Graph α β} (hHM : H ≤ M.graph) (hv₀H : v₀ ∉ V(H))
    (hv₁H : v₁ ∈ V(H)) (hv₂H : v₂ ∈ V(H)) :
    E(H).ncard + 2 ≤ 2 * V(H).ncard := by
  have hVH_fin := hM.1.isKLSparse.finite_vertexSet.subset hHM.vertexSet_mono
  have hEH_fin := hM.1.isKLSparse.finite_edgeSet.subset hHM.edgeSet_mono
  have hKM : attachStar3 M.graph v₀ e₁.1 e₂.1 e₃.1 H ≤ M.graph := attachStar3_le hv₀ hHM
  obtain ⟨hVK, hEK⟩ := ncard_attachStar3 hHM hVH_fin hEH_fin hv₀H
    (Subtype.coe_ne_coe.mpr h12) (Subtype.coe_ne_coe.mpr h23) (Subtype.coe_ne_coe.mpr h13)
    hv₁H hv₂H hv₂H hl₁ hl₂ hl₃
  have hEK_ne : E(attachStar3 M.graph v₀ e₁.1 e₂.1 e₃.1 H).Nonempty :=
    ⟨e₁.1, (edgeSet_attachStar3 hHM hv₁H hv₂H hv₂H hl₁ hl₂ hl₃) ▸ Or.inr (mem_insert _ _)⟩
  have hle := (hM.1.isKLSparse.mono_le hKM).ncard_edgeSet_add_le_of_nonempty hEK_ne
  omega

/-- Every non-loop candidate $1$-reduction between `v₁` and `v₂` in the two-neighbour setting is
automatically `(2, 1)`-tight. -/
private lemma isKLTight_candidate_v1_v2 {α β Γ : Type*} [Group Γ]
    {χ : Γ →* ℤˣ} {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ v₁ v₂ : α} (hv₀ : v₀ ∈ V(M.graph)) (hd : M.graph.degree v₀ = 3)
    (hloop : M.graph.loopSet v₀ = ∅)
    (hv₁ : v₁ ∈ V(M.graph.deleteVerts {v₀})) (hv₂ : v₂ ∈ V(M.graph.deleteVerts {v₀}))
    {e₁ e₂ e₃ : E(M.graph)} (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h13 : e₁ ≠ e₃)
    (hl₁ : M.graph.IsLink e₁.1 v₀ v₁) (hl₂ : M.graph.IsLink e₂.1 v₀ v₂)
    (hl₃ : M.graph.IsLink e₃.1 v₀ v₂) (e_j : E(M.graph)) :
    (candidateOneRedLabelled M v₀ e₁ e_j hl₁.inc_left hv₁ hv₂).graph.IsKLTight 2 1 := by
  by_contra hnot
  obtain ⟨G_ij, hB⟩ := (not_isKLTight_candidateOneRedLabelled_iff hM hv₀ hd hloop
    e₁ e_j hl₁.inc_left hv₁ hv₂).mp hnot
  rw [isTight21Blocker_iff] at hB
  obtain ⟨hGM, ht, hv₁G, hv₂G, hv₀G⟩ := hB
  have hle := ncard_edgeSet_add_two_le_of_mem_v1_v2 hM hv₀ h12 h23 h13 hl₁ hl₂ hl₃
    hGM hv₀G hv₁G hv₂G
  have := ht.ncard_edgeSet_add_eq
  omega

/-- If two balanced blockers `G₁₂` (for `e₁, e₂`) and `G₁₃` (for `e₁, e₃`) share a connected
subgraph `H` containing both `v₁` and `v₂`, then `M.outwardGain v₀ e₂ = M.outwardGain v₀ e₃`. -/
private lemma outwardGain_eq_of_common_connected_subgraph {α β Γ : Type*} [Group Γ]
    {M : Graph.GainGraph α β Γ} {v₀ v₁ v₂ : α} {e₁ e₂ e₃ : E(M.graph)}
    {G₁₂ G₁₃ H : Graph α β}
    (hB₁₂ : IsBalancedBlocker M v₀ e₁ e₂ v₁ v₂ G₁₂)
    (hB₁₃ : IsBalancedBlocker M v₀ e₁ e₃ v₁ v₂ G₁₃)
    (hH₁₂ : H ≤ G₁₂) (hH₁₃ : H ≤ G₁₃) (hconn : H.Connected)
    (hv₁H : v₁ ∈ V(H)) (hv₂H : v₂ ∈ V(H)) :
    M.outwardGain v₀ e₂ = M.outwardGain v₀ e₃ := by
  obtain ⟨hG₁₂, hv₁_12, hv₂_12, η₁₂, hη₁₂, hη₁₂_v1, hη₁₂_v2⟩ :=
    exists_potential_of_isBalancedBlocker hB₁₂
  obtain ⟨hG₁₃, hv₁_13, hv₂_13, η₁₃, hη₁₃, hη₁₃_v1, hη₁₃_v2⟩ :=
    exists_potential_of_isBalancedBlocker hB₁₃
  have hHM : H ≤ M.graph := hH₁₂.trans hG₁₂
  obtain ⟨p⟩ := ((M.restrictSubgraph hHM).nonempty_serrePath_iff_reachable
    ⟨v₁, hv₁H⟩ ⟨v₂, hv₂H⟩).mpr (hconn.reachable hv₁H hv₂H)
  let η₁₂' : V((M.restrictSubgraph hHM).graph) → Γ := fun x ↦ η₁₂ ⟨x.1, hH₁₂.vertexSet_mono x.2⟩
  have hfactor₁₂ : ∀ d : E((M.restrictSubgraph hHM).graph),
      (MonoidHom.id Γ) ((M.restrictSubgraph hHM).gain d) =
        η₁₂' ((M.restrictSubgraph hHM).orient.tail d) *
          (η₁₂' ((M.restrictSubgraph hHM).orient.head d))⁻¹ := by
    intro d
    let d₁₂ : E(G₁₂) := ⟨d.1, hH₁₂.edgeSet_mono d.2⟩
    have hg : (M.restrictSubgraph hHM).gain d = (M.restrictSubgraph hG₁₂).gain d₁₂ := by
      rw [M.restrictSubgraph_gain hHM d, M.restrictSubgraph_gain hG₁₂ d₁₂]
    have ht : ((M.restrictSubgraph hHM).orient.tail d : α) =
        ((M.restrictSubgraph hG₁₂).orient.tail d₁₂ : α) :=
      (M.coe_restrictSubgraph_tail hHM d).trans (M.coe_restrictSubgraph_tail hG₁₂ d₁₂).symm
    have hh : ((M.restrictSubgraph hHM).orient.head d : α) =
        ((M.restrictSubgraph hG₁₂).orient.head d₁₂ : α) :=
      (M.coe_restrictSubgraph_head hHM d).trans (M.coe_restrictSubgraph_head hG₁₂ d₁₂).symm
    change (M.restrictSubgraph hHM).gain d = _
    rw [hg, hη₁₂ d₁₂]
    exact congrArg₂ (fun x y ↦ x * y⁻¹)
      (congrArg η₁₂ (Subtype.ext ht.symm)) (congrArg η₁₂ (Subtype.ext hh.symm))
  let η₁₃' : V((M.restrictSubgraph hHM).graph) → Γ := fun x ↦ η₁₃ ⟨x.1, hH₁₃.vertexSet_mono x.2⟩
  have hfactor₁₃ : ∀ d : E((M.restrictSubgraph hHM).graph),
      (MonoidHom.id Γ) ((M.restrictSubgraph hHM).gain d) =
        η₁₃' ((M.restrictSubgraph hHM).orient.tail d) *
          (η₁₃' ((M.restrictSubgraph hHM).orient.head d))⁻¹ := by
    intro d
    let d₁₃ : E(G₁₃) := ⟨d.1, hH₁₃.edgeSet_mono d.2⟩
    have hg : (M.restrictSubgraph hHM).gain d = (M.restrictSubgraph hG₁₃).gain d₁₃ := by
      rw [M.restrictSubgraph_gain hHM d, M.restrictSubgraph_gain hG₁₃ d₁₃]
    have ht : ((M.restrictSubgraph hHM).orient.tail d : α) =
        ((M.restrictSubgraph hG₁₃).orient.tail d₁₃ : α) :=
      (M.coe_restrictSubgraph_tail hHM d).trans (M.coe_restrictSubgraph_tail hG₁₃ d₁₃).symm
    have hh : ((M.restrictSubgraph hHM).orient.head d : α) =
        ((M.restrictSubgraph hG₁₃).orient.head d₁₃ : α) :=
      (M.coe_restrictSubgraph_head hHM d).trans (M.coe_restrictSubgraph_head hG₁₃ d₁₃).symm
    change (M.restrictSubgraph hHM).gain d = _
    rw [hg, hη₁₃ d₁₃]
    exact congrArg₂ (fun x y ↦ x * y⁻¹)
      (congrArg η₁₃ (Subtype.ext ht.symm)) (congrArg η₁₃ (Subtype.ext hh.symm))
  have hp₁₂ := Graph.GainGraph.IsHomBalanced.potential_eq_of_path
    (M.restrictSubgraph hHM) (MonoidHom.id Γ) η₁₂' hfactor₁₂ p
  have hp₁₃ := Graph.GainGraph.IsHomBalanced.potential_eq_of_path
    (M.restrictSubgraph hHM) (MonoidHom.id Γ) η₁₃' hfactor₁₃ p
  have hv₁_eq₁₂ : η₁₂' ⟨v₁, hv₁H⟩ = (M.outwardGain v₀ e₁)⁻¹ := hη₁₂_v1
  have hv₂_eq₁₂ : η₁₂' ⟨v₂, hv₂H⟩ = (M.outwardGain v₀ e₂)⁻¹ := hη₁₂_v2
  have hv₁_eq₁₃ : η₁₃' ⟨v₁, hv₁H⟩ = (M.outwardGain v₀ e₁)⁻¹ := hη₁₃_v1
  have hv₂_eq₁₃ : η₁₃' ⟨v₂, hv₂H⟩ = (M.outwardGain v₀ e₃)⁻¹ := hη₁₃_v2
  have hwalk_eq : η₁₂' ⟨v₁, hv₁H⟩ * (η₁₂' ⟨v₂, hv₂H⟩)⁻¹ =
      η₁₃' ⟨v₁, hv₁H⟩ * (η₁₃' ⟨v₂, hv₂H⟩)⁻¹ := hp₁₂.symm.trans hp₁₃
  rw [hv₁_eq₁₂, hv₂_eq₁₂, hv₁_eq₁₃, hv₂_eq₁₃, inv_inv, inv_inv] at hwalk_eq
  exact mul_left_cancel hwalk_eq

end Helpers

/-! ### Case 1: Different `χ`-components on parallel edges (`e₂, e₃`) -/

section DifferentChiComponents

/-- When the parallel edges `e₂, e₃` at `v₀` have different `χ`-components and the loop-adding
candidate $1$-reduction `G - v₀ + e₂₃` is `(2, 1)`-tight, `G - v₀ + e₂₃` is `χ`-split-tight. -/
theorem isSplitTight_candidateOneRedLabelled_of_loop_of_isKLTight {α β Γ : Type*} [Group Γ]
    {χ : Γ →* ℤˣ} {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ v₂ : α} (hv₂ : v₂ ∈ V(M.graph.deleteVerts {v₀}))
    {e₂ e₃ : E(M.graph)} (hl₂ : M.graph.IsLink e₂.1 v₀ v₂)
    (hχ_ne : χ (M.outwardGain v₀ e₂) ≠ χ (M.outwardGain v₀ e₃))
    (h21 : (candidateOneRedLabelled M v₀ e₂ e₃ hl₂.inc_left hv₂ hv₂).graph.IsKLTight 2 1) :
    (candidateOneRedLabelled M v₀ e₂ e₃ hl₂.inc_left hv₂ hv₂).IsSplitTight χ := by
  let he_not := notMem_edgeSet_deleteVerts_of_inc hl₂.inc_left
  let L := candidateOneRedLabelled M v₀ e₂ e₃ hl₂.inc_left hv₂ hv₂
  have hnot_homBal : ∀ {H : Graph α β} (hHL : H ≤ L.graph), e₂.1 ∈ E(H) →
      ¬ (L.restrictSubgraph hHL).IsHomBalanced χ := by
    intro H hHL heH hbal
    obtain ⟨η, hη⟩ := ((L.restrictSubgraph hHL).isHomBalanced_iff_exists_potential χ).mp hbal
    let eH : E((L.restrictSubgraph hHL).graph) := ⟨e₂.1, heH⟩
    have hg := hη eH
    rw [L.restrictSubgraph_gain hHL eH,
      candidateOneRedLabelled_gain_new M v₀ e₂ e₃ hl₂.inc_left hv₂ hv₂
        (hHL.edgeSet_mono heH)] at hg
    have ht_coe : ((L.restrictSubgraph hHL).orient.tail eH : α) = v₂ :=
      (L.coe_restrictSubgraph_tail hHL eH).trans
        (Graph.Orientation.coe_deleteVertexAddEdge_tail_new _ he_not hv₂ hv₂ _)
    have hh_coe : ((L.restrictSubgraph hHL).orient.head eH : α) = v₂ :=
      (L.coe_restrictSubgraph_head hHL eH).trans
        (Graph.Orientation.coe_deleteVertexAddEdge_head_new _ he_not hv₂ hv₂ _)
    have hsame : (L.restrictSubgraph hHL).orient.tail eH =
        (L.restrictSubgraph hHL).orient.head eH := Subtype.ext (ht_coe.trans hh_coe.symm)
    rw [hsame, mul_inv_cancel, map_mul, map_inv] at hg
    exact hχ_ne (inv_mul_eq_one.mp hg)
  have hdel_le : M.graph.deleteVerts {v₀} ≤ L.graph :=
    Graph.deleteVerts_le_deleteVertexAddEdge he_not hv₂ hv₂
  have hrestrict_eq : ∀ {H : Graph α β} (hHL : H ≤ L.graph)
      (hHdel : H ≤ M.graph.deleteVerts {v₀}),
      L.restrictSubgraph hHL =
        (M.restrictSubgraph (hHdel.trans Graph.deleteVerts_le)).toLabelledGraph := by
    intro H hHL hHdel
    have hH_dv : H ≤ (M.deleteVertex v₀).graph := hHdel
    have h1 : L.restrictSubgraph hHL = (L.restrictSubgraph hdel_le).restrictSubgraph hHdel :=
      (L.restrictSubgraph_restrictSubgraph hdel_le hHdel).symm
    have h2 : (L.restrictSubgraph hdel_le).restrictSubgraph hHdel =
        (M.deleteVertex v₀).toLabelledGraph.restrictSubgraph hH_dv :=
      restrictSubgraph_labelled_of_eq
        (restrictSubgraph_candidateOneRedLabelled_deleteVerts M v₀ e₂ e₃ hl₂.inc_left hv₂ hv₂)
        hHdel hH_dv
    rw [h1, h2, (M.deleteVertex v₀).toLabelledGraph_restrictSubgraph hH_dv,
      restrictSubgraph_deleteVertex M v₀ hH_dv]
  rw [Graph.LabelledGraph.isSplitTight_iff]
  refine ⟨h21, fun H hHL hbal ↦ ?_, fun H hHL hbal ↦ ?_⟩
  · rcases Graph.deleteVertexAddEdge_subgraph_dichotomy he_not hv₂ hv₂ hHL with
      ⟨_, hHdel⟩ | ⟨heH, _, _⟩
    · rw [hrestrict_eq hHL hHdel, Graph.GainGraph.isHomBalanced_toLabelledGraph_iff] at hbal
      exact hM.2.1 (hHdel.trans Graph.deleteVerts_le) hbal
    · exact (hnot_homBal hHL heH hbal).elim
  · rcases Graph.deleteVertexAddEdge_subgraph_dichotomy he_not hv₂ hv₂ hHL with
      ⟨_, hHdel⟩ | ⟨heH, _, _⟩
    · rw [hrestrict_eq hHL hHdel, Graph.GainGraph.isBalanced_toLabelledGraph_iff] at hbal
      exact hM.2.2 (hHdel.trans Graph.deleteVerts_le) hbal
    · obtain ⟨η, hη⟩ := (L.restrictSubgraph hHL).isBalanced_iff_exists_potential.mp hbal
      have hbalχ : (L.restrictSubgraph hHL).IsHomBalanced χ :=
        ((L.restrictSubgraph hHL).isHomBalanced_iff_exists_potential χ).mpr
          ⟨fun x ↦ χ (η x), fun d ↦ by rw [hη d, map_mul, map_inv]⟩
      exact (hnot_homBal hHL heH hbalχ).elim

/-- When the parallel edges `e₂, e₃` at `v₀` have different `χ`-components and `G - v₀ + e₂₃` is
not `(2, 1)`-tight, at least one of `G - v₀ + e₁₂` or `G - v₀ + e₁₃` is `χ`-split-tight. -/
theorem isSplitTight_candidateOneRedLabelled_or_of_not_isKLTight_loop {α β Γ : Type*} [Group Γ]
    {χ : Γ →* ℤˣ} {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ v₁ v₂ : α} (hv₀ : v₀ ∈ V(M.graph)) (hd : M.graph.degree v₀ = 3)
    (hloop : M.graph.loopSet v₀ = ∅)
    (hv₁ : v₁ ∈ V(M.graph.deleteVerts {v₀})) (hv₂ : v₂ ∈ V(M.graph.deleteVerts {v₀}))
    (hne12 : v₁ ≠ v₂)
    {e₁ e₂ e₃ : E(M.graph)} (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h13 : e₁ ≠ e₃)
    (hl₁ : M.graph.IsLink e₁.1 v₀ v₁) (hl₂ : M.graph.IsLink e₂.1 v₀ v₂)
    (hl₃ : M.graph.IsLink e₃.1 v₀ v₂)
    (hχ_ne : χ (M.outwardGain v₀ e₂) ≠ χ (M.outwardGain v₀ e₃))
    (hnot21 : ¬ (candidateOneRedLabelled M v₀ e₂ e₃ hl₂.inc_left hv₂ hv₂).graph.IsKLTight 2 1) :
    (candidateOneRedLabelled M v₀ e₁ e₂ hl₁.inc_left hv₁ hv₂).IsSplitTight χ ∨
      (candidateOneRedLabelled M v₀ e₁ e₃ hl₁.inc_left hv₁ hv₂).IsSplitTight χ := by
  obtain ⟨G₂₃, hB₂₃⟩ := (not_isKLTight_candidateOneRedLabelled_iff hM hv₀ hd hloop
    e₂ e₃ hl₂.inc_left hv₂ hv₂).mp hnot21
  rw [isTight21Blocker_iff] at hB₂₃
  obtain ⟨hG₂₃, ht₂₃, hv₂_23, _, hv₀_23⟩ := hB₂₃
  have h21_12 := isKLTight_candidate_v1_v2 hM hv₀ hd hloop hv₁ hv₂ h12 h23 h13 hl₁ hl₂ hl₃ e₂
  have h21_13 := isKLTight_candidate_v1_v2 hM hv₀ hd hloop hv₁ hv₂ h12 h23 h13 hl₁ hl₂ hl₃ e₃
  have cond2_1j : ∀ e_j : E(M.graph),
      ∀ ⦃H : Graph α β⦄
        (hHL : H ≤ (candidateOneRedLabelled M v₀ e₁ e_j hl₁.inc_left hv₁ hv₂).graph),
        ((candidateOneRedLabelled M v₀ e₁ e_j hl₁.inc_left hv₁ hv₂).restrictSubgraph
          hHL).IsHomBalanced χ → H.IsKLSparse 2 2 := by
    intro e_j
    by_contra hnot
    obtain ⟨G_1j, hB_1j⟩ := (not_homBalanced_sparse_candidateOneRedLabelled_iff χ hM
      e₁ e_j hl₁.inc_left hne12 hv₁ hv₂).mp hnot
    rw [isHomBalancedBlocker_def] at hB_1j
    obtain ⟨hG_1j, hv₁_1j, hv₂_1j, ht_1j, _, hv₀_1j, _⟩ := hB_1j
    let compat := Graph.Compatible.of_le_le hG_1j hG₂₃
    have hIE := ncard_edgeSet_union_add_inter_of_two_mul_sub hG_1j hG₂₃
      ht_1j.isKLSparse.finite_vertexSet ht₂₃.isKLSparse.finite_vertexSet
      ht_1j.isKLSparse.finite_edgeSet ht₂₃.isKLSparse.finite_edgeSet
      ht_1j.ncard_edgeSet_add_eq ht₂₃.ncard_edgeSet_add_eq
    have hV_inf_pos : 1 ≤ V(G_1j ⊓ G₂₃).ncard := by
      have hfin := ht_1j.isKLSparse.finite_vertexSet.subset
        (inf_le_left : G_1j ⊓ G₂₃ ≤ G_1j).vertexSet_mono
      exact (ncard_pos hfin).mpr ⟨v₂, by rw [Graph.vertexSet_inf]; exact ⟨hv₂_1j, hv₂_23⟩⟩
    have hE_inf := (ht_1j.isKLSparse.mono_le inf_le_left).ncard_edgeSet_add_le_of_one_le
      (by omega) hV_inf_pos
    have hU_le := ncard_edgeSet_add_two_le_of_mem_v1_v2 hM hv₀ h12 h23 h13 hl₁ hl₂ hl₃
      (Graph.IsSubgraph.union_le hG_1j hG₂₃)
      (by rw [compat.vertexSet_union, mem_union]; push Not; exact ⟨hv₀_1j, hv₀_23⟩)
      (by rw [compat.vertexSet_union]; exact Or.inl hv₁_1j)
      (by rw [compat.vertexSet_union]; exact Or.inl hv₂_1j)
    omega
  by_contra hneither
  rw [not_or] at hneither
  obtain ⟨hnot₁₂, hnot₁₃⟩ := hneither
  have hnot_bal₁₂ : ¬ ∀ ⦃H : Graph α β⦄
      (hHL : H ≤ (candidateOneRedLabelled M v₀ e₁ e₂ hl₁.inc_left hv₁ hv₂).graph),
      ((candidateOneRedLabelled M v₀ e₁ e₂ hl₁.inc_left hv₁ hv₂).restrictSubgraph hHL).IsBalanced →
        H.IsKLSparse 2 3 :=
    fun h3 ↦ hnot₁₂ (Graph.LabelledGraph.isSplitTight_iff _ _ |>.mpr ⟨h21_12, cond2_1j e₂, h3⟩)
  have hnot_bal₁₃ : ¬ ∀ ⦃H : Graph α β⦄
      (hHL : H ≤ (candidateOneRedLabelled M v₀ e₁ e₃ hl₁.inc_left hv₁ hv₂).graph),
      ((candidateOneRedLabelled M v₀ e₁ e₃ hl₁.inc_left hv₁ hv₂).restrictSubgraph hHL).IsBalanced →
        H.IsKLSparse 2 3 :=
    fun h3 ↦ hnot₁₃ (Graph.LabelledGraph.isSplitTight_iff _ _ |>.mpr ⟨h21_13, cond2_1j e₃, h3⟩)
  obtain ⟨G₁₂, hB₁₂⟩ := (not_balanced_sparse_candidateOneRedLabelled_iff hM
    e₁ e₂ hl₁.inc_left hne12 hv₁ hv₂).mp hnot_bal₁₂
  obtain ⟨G₁₃, hB₁₃⟩ := (not_balanced_sparse_candidateOneRedLabelled_iff hM
    e₁ e₃ hl₁.inc_left hne12 hv₁ hv₂).mp hnot_bal₁₃
  have inter_one : ∀ {G_1j : Graph α β} {e_j : E(M.graph)},
      IsBalancedBlocker M v₀ e₁ e_j v₁ v₂ G_1j →
      ∃ hG_1j : G_1j ≤ M.graph,
        V(G_1j ⊓ G₂₃).ncard = 1 ∧ E(G_1j ⊓ G₂₃) = ∅ ∧
        E((Graph.Compatible.of_le_le hG_1j hG₂₃).union).ncard + 2 =
          2 * V((Graph.Compatible.of_le_le hG_1j hG₂₃).union).ncard := by
    intro G_1j e_j hB
    rw [isBalancedBlocker_def] at hB
    obtain ⟨hG_1j, hv₁_1j, hv₂_1j, ht_1j, _, hv₀_1j, _⟩ := hB
    let c := Graph.Compatible.of_le_le hG_1j hG₂₃
    have hIE := ncard_edgeSet_union_add_inter_of_two_mul_sub hG_1j hG₂₃
      ht_1j.isKLSparse.finite_vertexSet ht₂₃.isKLSparse.finite_vertexSet
      ht_1j.isKLSparse.finite_edgeSet ht₂₃.isKLSparse.finite_edgeSet
      ht_1j.ncard_edgeSet_add_eq ht₂₃.ncard_edgeSet_add_eq
    have hU_le := ncard_edgeSet_add_two_le_of_mem_v1_v2 hM hv₀ h12 h23 h13 hl₁ hl₂ hl₃
      (Graph.IsSubgraph.union_le hG_1j hG₂₃)
      (by rw [c.vertexSet_union, mem_union]; push Not; exact ⟨hv₀_1j, hv₀_23⟩)
      (by rw [c.vertexSet_union]; exact Or.inl hv₁_1j)
      (by rw [c.vertexSet_union]; exact Or.inl hv₂_1j)
    have hV_inf_pos : 1 ≤ V(G_1j ⊓ G₂₃).ncard := by
      have hfin := ht_1j.isKLSparse.finite_vertexSet.subset
        (inf_le_left : G_1j ⊓ G₂₃ ≤ G_1j).vertexSet_mono
      exact (ncard_pos hfin).mpr ⟨v₂, by rw [Graph.vertexSet_inf]; exact ⟨hv₂_1j, hv₂_23⟩⟩
    have hV_inf_eq1 : V(G_1j ⊓ G₂₃).ncard = 1 := by
      by_contra hne1
      have hE_inf :=
        (ht_1j.isKLSparse.mono_le (inf_le_left : G_1j ⊓ G₂₃ ≤ G_1j)).ncard_edgeSet_add_le_of_two_le
          (by omega) (by omega)
      omega
    have hE_inf_empty : E(G_1j ⊓ G₂₃) = ∅ :=
      (ht_1j.isKLSparse.mono_le
        (inf_le_left : G_1j ⊓ G₂₃ ≤ G_1j)).edgeSet_eq_empty_of_ncard_vertexSet_eq_one
        (by omega) hV_inf_eq1
    have hE_inf_0 : E(G_1j ⊓ G₂₃).ncard = 0 := by rw [hE_inf_empty, ncard_empty]
    exact ⟨hG_1j, hV_inf_eq1, hE_inf_empty, by omega⟩
  obtain ⟨hG₁₂, _, _, hcnt_star⟩ := inter_one hB₁₂
  obtain ⟨hG₁₃, hV_13_23_1, hE_13_23_empty, _⟩ := inter_one hB₁₃
  have hB₁₂_copy := hB₁₂; rw [isBalancedBlocker_def] at hB₁₂_copy
  obtain ⟨_, hv₁_12, hv₂_12, ht₁₂, _, hv₀_12, _⟩ := hB₁₂_copy
  have hB₁₃_copy := hB₁₃; rw [isBalancedBlocker_def] at hB₁₃_copy
  obtain ⟨_, hv₁_13, hv₂_13, ht₁₃, _, hv₀_13, _⟩ := hB₁₃_copy
  let c₁₂ := Graph.Compatible.of_le_le hG₁₂ hG₂₃
  let G_star := c₁₂.union
  have hG_star : G_star ≤ M.graph := Graph.IsSubgraph.union_le hG₁₂ hG₂₃
  have hV_star_fin := hM.1.isKLSparse.finite_vertexSet.subset hG_star.vertexSet_mono
  have hE_star_fin := hM.1.isKLSparse.finite_edgeSet.subset hG_star.edgeSet_mono
  let c_star := Graph.Compatible.of_le_le hG_star hG₁₃
  have hIE_star := ncard_edgeSet_union_add_inter_of_two_mul_sub hG_star hG₁₃
    hV_star_fin ht₁₃.isKLSparse.finite_vertexSet hE_star_fin ht₁₃.isKLSparse.finite_edgeSet
    hcnt_star ht₁₃.ncard_edgeSet_add_eq
  have hv₁_star_13 : v₁ ∈ V(G_star ⊓ G₁₃) := by
    rw [Graph.vertexSet_inf, c₁₂.vertexSet_union]
    exact ⟨Or.inl hv₁_12, hv₁_13⟩
  have hv₂_star_13 : v₂ ∈ V(G_star ⊓ G₁₃) := by
    rw [Graph.vertexSet_inf, c₁₂.vertexSet_union]
    exact ⟨Or.inl hv₂_12, hv₂_13⟩
  have hV_star_13_ge2 : 2 ≤ V(G_star ⊓ G₁₃).ncard := by
    have hfin := ht₁₃.isKLSparse.finite_vertexSet.subset
      (inf_le_right : G_star ⊓ G₁₃ ≤ G₁₃).vertexSet_mono
    simpa [ncard_pair hne12] using
      ncard_le_ncard (pair_subset hv₁_star_13 hv₂_star_13) hfin
  have hE_star_13_le := (ht₁₃.isKLSparse.mono_le inf_le_right).ncard_edgeSet_add_le_of_two_le
    (by omega) hV_star_13_ge2
  have hU_star_le := ncard_edgeSet_add_two_le_of_mem_v1_v2 hM hv₀ h12 h23 h13 hl₁ hl₂ hl₃
    (Graph.IsSubgraph.union_le hG_star hG₁₃)
    (by rw [c_star.vertexSet_union, c₁₂.vertexSet_union, mem_union, mem_union]
        push Not; exact ⟨⟨hv₀_12, hv₀_23⟩, hv₀_13⟩)
    (by rw [c_star.vertexSet_union]; exact Or.inr hv₁_13)
    (by rw [c_star.vertexSet_union]; exact Or.inr hv₂_13)
  have htight_inf : (G_star ⊓ G₁₃).IsKLTight 2 3 :=
    Graph.isKLTight_iff.mpr ⟨ht₁₃.isKLSparse.mono_le inf_le_right, by omega⟩
  have hsub_G12 : G_star ⊓ G₁₃ ≤ G₁₂ :=
    { vertexSet_mono := fun x hx ↦ by
        rw [Graph.vertexSet_inf, c₁₂.vertexSet_union] at hx
        rcases hx.1 with hx₁₂ | hx₂₃
        · exact hx₁₂
        · obtain ⟨z, hz⟩ := ncard_eq_one.mp hV_13_23_1
          have hx_mem : x ∈ ({z} : Set α) := by
            rw [← hz, Graph.vertexSet_inf]; exact ⟨hx.2, hx₂₃⟩
          have hv₂_mem : v₂ ∈ ({z} : Set α) := by
            rw [← hz, Graph.vertexSet_inf]; exact ⟨hv₂_13, hv₂_23⟩
          have hxz : x = v₂ :=
            (mem_singleton_iff.mp hx_mem).trans (mem_singleton_iff.mp hv₂_mem).symm
          exact hxz ▸ hv₂_12
      isLink_mono := fun f x y hf ↦ by
        rw [Graph.inf_isLink, c₁₂.union_isLink] at hf
        rcases hf.1 with hf₁₂ | hf₂₃
        · exact hf₁₂
        · exfalso
          have hf_inf : (G₁₃ ⊓ G₂₃).IsLink f x y := Graph.inf_isLink.mpr ⟨hf.2, hf₂₃⟩
          exact notMem_empty f (hE_13_23_empty ▸ hf_inf.edge_mem) }
  have hout_eq := outwardGain_eq_of_common_connected_subgraph hB₁₂ hB₁₃
    hsub_G12 inf_le_right htight_inf.connected_two_three hv₁_star_13 hv₂_star_13
  exact hχ_ne (congrArg χ hout_eq)

end DifferentChiComponents

/-! ### Case 2: Equal `χ`-components on parallel edges (`e₂, e₃`) and two-neighbour reduction -/

section EqualChiComponentsAndMain

/-- A `(2, 3)`-sparse multigraph satisfying `|E| + 4 = 2 * |V|` is either connected or consists of
$2$ isolated vertices and no edges. -/
theorem connected_or_two_isolated_of_isKLSparse_two_three {α β : Type*} {H : Graph α β}
    (hsp : H.IsKLSparse 2 3) (hcnt : E(H).ncard + 4 = 2 * V(H).ncard) :
    H.Connected ∨ (V(H).ncard = 2 ∧ E(H) = ∅) :=
  Graph.connected_or_two_isolated_of_isKLSparse_two_three hsp hcnt

/-- When the parallel edges `e₂, e₃` at `v₀` have equal `χ`-components, at least one of
`G - v₀ + e₁₂` or `G - v₀ + e₁₃` is `χ`-split-tight. -/
theorem isSplitTight_candidateOneRedLabelled_or_of_chi_eq {α β Γ : Type*} [Group Γ]
    {χ : Γ →* ℤˣ} {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ v₁ v₂ : α} (hv₀ : v₀ ∈ V(M.graph)) (hd : M.graph.degree v₀ = 3)
    (hloop : M.graph.loopSet v₀ = ∅)
    (hv₁ : v₁ ∈ V(M.graph.deleteVerts {v₀})) (hv₂ : v₂ ∈ V(M.graph.deleteVerts {v₀}))
    (hne12 : v₁ ≠ v₂)
    {e₁ e₂ e₃ : E(M.graph)} (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h13 : e₁ ≠ e₃)
    (hl₁ : M.graph.IsLink e₁.1 v₀ v₁) (hl₂ : M.graph.IsLink e₂.1 v₀ v₂)
    (hl₃ : M.graph.IsLink e₃.1 v₀ v₂)
    (hχ_eq : χ (M.outwardGain v₀ e₂) = χ (M.outwardGain v₀ e₃)) :
    (candidateOneRedLabelled M v₀ e₁ e₂ hl₁.inc_left hv₁ hv₂).IsSplitTight χ ∨
      (candidateOneRedLabelled M v₀ e₁ e₃ hl₁.inc_left hv₁ hv₂).IsSplitTight χ := by
  have h21_12 := isKLTight_candidate_v1_v2 hM hv₀ hd hloop hv₁ hv₂ h12 h23 h13 hl₁ hl₂ hl₃ e₂
  have h21_13 := isKLTight_candidate_v1_v2 hM hv₀ hd hloop hv₁ hv₂ h12 h23 h13 hl₁ hl₂ hl₃ e₃
  have cond2_1j : ∀ (e_j : E(M.graph)),
      χ (M.outwardGain v₀ e_j) = χ (M.outwardGain v₀ e₂) →
      ∀ ⦃H : Graph α β⦄
        (hHL : H ≤ (candidateOneRedLabelled M v₀ e₁ e_j hl₁.inc_left hv₁ hv₂).graph),
        ((candidateOneRedLabelled M v₀ e₁ e_j hl₁.inc_left hv₁ hv₂).restrictSubgraph
          hHL).IsHomBalanced χ → H.IsKLSparse 2 2 := by
    intro e_j hχ_j
    by_contra hnot
    obtain ⟨G_1j, hB_1j⟩ := (not_homBalanced_sparse_candidateOneRedLabelled_iff χ hM
      e₁ e_j hl₁.inc_left hne12 hv₁ hv₂).mp hnot
    obtain ⟨hG_1j, hv₁_1j, hv₂_1j, η, hη, hη₁, hη_j⟩ :=
      exists_potential_of_isHomBalancedBlocker hB_1j
    rw [isHomBalancedBlocker_def] at hB_1j
    obtain ⟨_, _, _, ht_1j, _, hv₀_1j, _⟩ := hB_1j
    have hKM : attachStar3 M.graph v₀ e₁.1 e₂.1 e₃.1 G_1j ≤ M.graph := attachStar3_le hv₀ hG_1j
    have hbalK : (M.restrictSubgraph hKM).IsHomBalanced χ :=
      isHomBalanced_attachStar3 M χ hG_1j hv₀ hv₀_1j hv₁_1j hv₂_1j hv₂_1j hl₁ hl₂ hl₃
        η hη hη₁ (by rw [hη_j, hχ_j]) (by rw [hη_j, hχ_j, hχ_eq])
    obtain ⟨hVK, hEK⟩ := ncard_attachStar3 hG_1j ht_1j.isKLSparse.finite_vertexSet
      ht_1j.isKLSparse.finite_edgeSet hv₀_1j (Subtype.coe_ne_coe.mpr h12)
      (Subtype.coe_ne_coe.mpr h23) (Subtype.coe_ne_coe.mpr h13)
      hv₁_1j hv₂_1j hv₂_1j hl₁ hl₂ hl₃
    have := ht_1j.ncard_edgeSet_add_eq
    exact hM.not_isHomBalanced_of_ncard_eq hKM (by omega) hbalK
  by_contra hneither
  rw [not_or] at hneither
  obtain ⟨hnot₁₂, hnot₁₃⟩ := hneither
  have hnot_bal₁₂ : ¬ ∀ ⦃H : Graph α β⦄
      (hHL : H ≤ (candidateOneRedLabelled M v₀ e₁ e₂ hl₁.inc_left hv₁ hv₂).graph),
      ((candidateOneRedLabelled M v₀ e₁ e₂ hl₁.inc_left hv₁ hv₂).restrictSubgraph hHL).IsBalanced →
        H.IsKLSparse 2 3 :=
    fun h3 ↦ hnot₁₂
      (Graph.LabelledGraph.isSplitTight_iff _ _ |>.mpr ⟨h21_12, cond2_1j e₂ rfl, h3⟩)
  have hnot_bal₁₃ : ¬ ∀ ⦃H : Graph α β⦄
      (hHL : H ≤ (candidateOneRedLabelled M v₀ e₁ e₃ hl₁.inc_left hv₁ hv₂).graph),
      ((candidateOneRedLabelled M v₀ e₁ e₃ hl₁.inc_left hv₁ hv₂).restrictSubgraph hHL).IsBalanced →
        H.IsKLSparse 2 3 :=
    fun h3 ↦ hnot₁₃
      (Graph.LabelledGraph.isSplitTight_iff _ _ |>.mpr ⟨h21_13, cond2_1j e₃ hχ_eq.symm, h3⟩)
  obtain ⟨G₁₂, hB₁₂⟩ := (not_balanced_sparse_candidateOneRedLabelled_iff hM
    e₁ e₂ hl₁.inc_left hne12 hv₁ hv₂).mp hnot_bal₁₂
  obtain ⟨G₁₃, hB₁₃⟩ := (not_balanced_sparse_candidateOneRedLabelled_iff hM
    e₁ e₃ hl₁.inc_left hne12 hv₁ hv₂).mp hnot_bal₁₃
  obtain ⟨hG₁₂, hv₁_12, hv₂_12, η₁₂, hη₁₂, hη₁₂_v1, hη₁₂_v2⟩ :=
    exists_potential_of_isBalancedBlocker hB₁₂
  obtain ⟨hG₁₃, hv₁_13, hv₂_13, η₁₃, hη₁₃, hη₁₃_v1, hη₁₃_v2⟩ :=
    exists_potential_of_isBalancedBlocker hB₁₃
  have hB₁₂_copy := hB₁₂; rw [isBalancedBlocker_def] at hB₁₂_copy
  obtain ⟨_, _, _, ht₁₂, _, hv₀_12, _⟩ := hB₁₂_copy
  have hB₁₃_copy := hB₁₃; rw [isBalancedBlocker_def] at hB₁₃_copy
  obtain ⟨_, _, _, ht₁₃, _, hv₀_13, _⟩ := hB₁₃_copy
  let c := Graph.Compatible.of_le_le hG₁₂ hG₁₃
  let U := c.union
  let I := G₁₂ ⊓ G₁₃
  have hUM : U ≤ M.graph := Graph.IsSubgraph.union_le hG₁₂ hG₁₃
  have hv₀U : v₀ ∉ V(U) := by
    rw [c.vertexSet_union, mem_union]; push Not; exact ⟨hv₀_12, hv₀_13⟩
  have hv₁U : v₁ ∈ V(U) := by rw [c.vertexSet_union]; exact Or.inl hv₁_12
  have hv₂U : v₂ ∈ V(U) := by rw [c.vertexSet_union]; exact Or.inl hv₂_12
  have hv₁I : v₁ ∈ V(I) := by rw [Graph.vertexSet_inf]; exact ⟨hv₁_12, hv₁_13⟩
  have hv₂I : v₂ ∈ V(I) := by rw [Graph.vertexSet_inf]; exact ⟨hv₂_12, hv₂_13⟩
  have hVI_fin := ht₁₂.isKLSparse.finite_vertexSet.subset
    (inf_le_left : I ≤ G₁₂).vertexSet_mono
  have hVI_ge2 : 2 ≤ V(I).ncard := by
    simpa [ncard_pair hne12] using ncard_le_ncard (pair_subset hv₁I hv₂I) hVI_fin
  have hEI_le := (ht₁₂.isKLSparse.mono_le (inf_le_left : I ≤ G₁₂)).ncard_edgeSet_add_le_of_two_le
    (by omega) hVI_ge2
  have hEU_le := ncard_edgeSet_add_two_le_of_mem_v1_v2 hM hv₀ h12 h23 h13 hl₁ hl₂ hl₃
    hUM hv₀U hv₁U hv₂U
  have hIE := ncard_edgeSet_union_add_inter_of_two_mul_sub hG₁₂ hG₁₃
    ht₁₂.isKLSparse.finite_vertexSet ht₁₃.isKLSparse.finite_vertexSet
    ht₁₂.isKLSparse.finite_edgeSet ht₁₃.isKLSparse.finite_edgeSet
    ht₁₂.ncard_edgeSet_add_eq ht₁₃.ncard_edgeSet_add_eq
  have hout_ne := outwardGain_ne_of_isLink_ne h23 hl₂ hl₃
  by_cases hEI_tight : E(I).ncard + 3 = 2 * V(I).ncard
  · have hItight : I.IsKLTight 2 3 :=
      Graph.isKLTight_iff.mpr ⟨ht₁₂.isKLSparse.mono_le inf_le_left, hEI_tight⟩
    exact hout_ne (outwardGain_eq_of_common_connected_subgraph hB₁₂ hB₁₃
      inf_le_left inf_le_right hItight.connected_two_three hv₁I hv₂I)
  · have hEU_eq : E(U).ncard + 2 = 2 * V(U).ncard := by dsimp only [U, I, c] at *; omega
    have hEI_eq4 : E(I).ncard + 4 = 2 * V(I).ncard := by dsimp only [U, I, c] at *; omega
    rcases connected_or_two_isolated_of_isKLSparse_two_three
        (ht₁₂.isKLSparse.mono_le inf_le_left) hEI_eq4 with hIconn | ⟨hVI_2, _⟩
    · exact hout_ne (outwardGain_eq_of_common_connected_subgraph hB₁₂ hB₁₃
        inf_le_left inf_le_right hIconn hv₁I hv₂I)
    · have hVI_eq : V(I) = {v₁, v₂} := by
        refine (eq_of_subset_of_ncard_le (pair_subset hv₁I hv₂I) ?_ hVI_fin).symm
        rw [hVI_2, ncard_pair hne12]
      classical
      let ηU : V(U) → ℤˣ := fun x ↦
        if hx : x.1 ∈ V(G₁₂) then χ (η₁₂ ⟨x.1, hx⟩)
        else χ (η₁₃ ⟨x.1, (c.vertexSet_union.subset x.2).resolve_left hx⟩)
      have hηU_12 : ∀ (x : V(U)) (hx : x.1 ∈ V(G₁₂)), ηU x = χ (η₁₂ ⟨x.1, hx⟩) := by
        intro x hx; dsimp only [ηU]; simp [hx]
      have hηU_13 : ∀ (x : V(U)) (hx : x.1 ∈ V(G₁₃)), ηU x = χ (η₁₃ ⟨x.1, hx⟩) := by
        intro x hx
        by_cases hx12 : x.1 ∈ V(G₁₂)
        · rw [hηU_12 x hx12]
          have hxI : x.1 ∈ ({v₁, v₂} : Set α) := by
            rw [← hVI_eq, Graph.vertexSet_inf]; exact ⟨hx12, hx⟩
          rcases mem_insert_iff.mp hxI with hxv1 | hxv2
          · have hs12 : (⟨x.1, hx12⟩ : V(G₁₂)) = ⟨v₁, hv₁_12⟩ := Subtype.ext hxv1
            have hs13 : (⟨x.1, hx⟩ : V(G₁₃)) = ⟨v₁, hv₁_13⟩ := Subtype.ext hxv1
            rw [hs12, hs13, hη₁₂_v1, hη₁₃_v1]
          · rw [mem_singleton_iff] at hxv2
            have hs12 : (⟨x.1, hx12⟩ : V(G₁₂)) = ⟨v₂, hv₂_12⟩ := Subtype.ext hxv2
            have hs13 : (⟨x.1, hx⟩ : V(G₁₃)) = ⟨v₂, hv₂_13⟩ := Subtype.ext hxv2
            rw [hs12, hs13, hη₁₂_v2, hη₁₃_v2, map_inv, map_inv, hχ_eq]
        · dsimp only [ηU]; simp [hx12]
      have hηU_factor : ∀ d : E(U), χ ((M.restrictSubgraph hUM).gain d) =
          ηU ((M.restrictSubgraph hUM).orient.tail d) *
            (ηU ((M.restrictSubgraph hUM).orient.head d))⁻¹ := by
        intro d
        have hd_union : d.1 ∈ E(G₁₂) ∪ E(G₁₃) := by rw [← c.edgeSet_union]; exact d.2
        rcases hd_union with hd12 | hd13
        · let d₁₂ : E(G₁₂) := ⟨d.1, hd12⟩
          have hg : (M.restrictSubgraph hUM).gain d = (M.restrictSubgraph hG₁₂).gain d₁₂ := by
            rw [M.restrictSubgraph_gain hUM d, M.restrictSubgraph_gain hG₁₂ d₁₂]
          have ht_coe : ((M.restrictSubgraph hUM).orient.tail d : α) =
              ((M.restrictSubgraph hG₁₂).orient.tail d₁₂ : α) :=
            (M.coe_restrictSubgraph_tail hUM d).trans (M.coe_restrictSubgraph_tail hG₁₂ d₁₂).symm
          have hh_coe : ((M.restrictSubgraph hUM).orient.head d : α) =
              ((M.restrictSubgraph hG₁₂).orient.head d₁₂ : α) :=
            (M.coe_restrictSubgraph_head hUM d).trans (M.coe_restrictSubgraph_head hG₁₂ d₁₂).symm
          have ht_mem : ((M.restrictSubgraph hUM).orient.tail d : α) ∈ V(G₁₂) :=
            ht_coe.symm ▸ ((M.restrictSubgraph hG₁₂).orient.tail d₁₂).2
          have hh_mem : ((M.restrictSubgraph hUM).orient.head d : α) ∈ V(G₁₂) :=
            hh_coe.symm ▸ ((M.restrictSubgraph hG₁₂).orient.head d₁₂).2
          rw [hg, hη₁₂ d₁₂, map_mul, map_inv, hηU_12 _ ht_mem, hηU_12 _ hh_mem]
          exact congrArg₂ (fun x y ↦ χ (η₁₂ x) * (χ (η₁₂ y))⁻¹)
            (Subtype.ext ht_coe.symm) (Subtype.ext hh_coe.symm)
        · let d₁₃ : E(G₁₃) := ⟨d.1, hd13⟩
          have hg : (M.restrictSubgraph hUM).gain d = (M.restrictSubgraph hG₁₃).gain d₁₃ := by
            rw [M.restrictSubgraph_gain hUM d, M.restrictSubgraph_gain hG₁₃ d₁₃]
          have ht_coe : ((M.restrictSubgraph hUM).orient.tail d : α) =
              ((M.restrictSubgraph hG₁₃).orient.tail d₁₃ : α) :=
            (M.coe_restrictSubgraph_tail hUM d).trans (M.coe_restrictSubgraph_tail hG₁₃ d₁₃).symm
          have hh_coe : ((M.restrictSubgraph hUM).orient.head d : α) =
              ((M.restrictSubgraph hG₁₃).orient.head d₁₃ : α) :=
            (M.coe_restrictSubgraph_head hUM d).trans (M.coe_restrictSubgraph_head hG₁₃ d₁₃).symm
          have ht_mem : ((M.restrictSubgraph hUM).orient.tail d : α) ∈ V(G₁₃) :=
            ht_coe.symm ▸ ((M.restrictSubgraph hG₁₃).orient.tail d₁₃).2
          have hh_mem : ((M.restrictSubgraph hUM).orient.head d : α) ∈ V(G₁₃) :=
            hh_coe.symm ▸ ((M.restrictSubgraph hG₁₃).orient.head d₁₃).2
          rw [hg, hη₁₃ d₁₃, map_mul, map_inv, hηU_13 _ ht_mem, hηU_13 _ hh_mem]
          exact congrArg₂ (fun x y ↦ χ (η₁₃ x) * (χ (η₁₃ y))⁻¹)
            (Subtype.ext ht_coe.symm) (Subtype.ext hh_coe.symm)
      have hKM : attachStar3 M.graph v₀ e₁.1 e₂.1 e₃.1 U ≤ M.graph := attachStar3_le hv₀ hUM
      have hbalK : (M.restrictSubgraph hKM).IsHomBalanced χ :=
        isHomBalanced_attachStar3 M χ hUM hv₀ hv₀U hv₁U hv₂U hv₂U hl₁ hl₂ hl₃ ηU hηU_factor
          (by rw [hηU_12 ⟨v₁, hv₁U⟩ hv₁_12, hη₁₂_v1, map_inv])
          (by rw [hηU_12 ⟨v₂, hv₂U⟩ hv₂_12, hη₁₂_v2, map_inv])
          (by rw [hηU_12 ⟨v₂, hv₂U⟩ hv₂_12, hη₁₂_v2, map_inv, hχ_eq])
      have hVU_fin := hM.1.isKLSparse.finite_vertexSet.subset hUM.vertexSet_mono
      have hEU_fin := hM.1.isKLSparse.finite_edgeSet.subset hUM.edgeSet_mono
      obtain ⟨hVK, hEK⟩ := ncard_attachStar3 hUM hVU_fin hEU_fin hv₀U
        (Subtype.coe_ne_coe.mpr h12) (Subtype.coe_ne_coe.mpr h23) (Subtype.coe_ne_coe.mpr h13)
        hv₁U hv₂U hv₂U hl₁ hl₂ hl₃
      exact hM.not_isHomBalanced_of_ncard_eq hKM (by omega) hbalK

private lemma exists_two_nbr_reduction_oriented {α β Γ : Type*} [Group Γ]
    {χ : Γ →* ℤˣ} {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ v₁ v₂ : α} (hv₀ : v₀ ∈ V(M.graph)) (hd : M.graph.degree v₀ = 3)
    (hloop : M.graph.loopSet v₀ = ∅)
    (hv₁ : v₁ ∈ V(M.graph.deleteVerts {v₀})) (hv₂ : v₂ ∈ V(M.graph.deleteVerts {v₀}))
    (hne12 : v₁ ≠ v₂)
    {e₁ e₂ e₃ : E(M.graph)} (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h13 : e₁ ≠ e₃)
    (hinc : M.graph.incidenceSet v₀ = {e₁.1, e₂.1, e₃.1})
    (hl₁ : M.graph.IsLink e₁.1 v₀ v₁) (hl₂ : M.graph.IsLink e₂.1 v₀ v₂)
    (hl₃ : M.graph.IsLink e₃.1 v₀ v₂) :
    ∃ M_red : Graph.GainGraph α β Γ, IsGainedOneRedAt M M_red v₀ ∧ M_red.IsSplitTight χ := by
  have finish_nonloop :
      (candidateOneRedLabelled M v₀ e₁ e₂ hl₁.inc_left hv₁ hv₂).IsSplitTight χ ∨
        (candidateOneRedLabelled M v₀ e₁ e₃ hl₁.inc_left hv₁ hv₂).IsSplitTight χ →
      ∃ M_red : Graph.GainGraph α β Γ, IsGainedOneRedAt M M_red v₀ ∧ M_red.IsSplitTight χ := by
    rintro (hL₁₂ | hL₁₃)
    · exact ⟨candidateOneRed M v₀ e₁ e₂ hl₁.inc_left hv₁ hv₂ hL₁₂,
        isGainedOneRedAt_candidateOneRed hv₀ h12 h23 h13 hinc hv₁ hv₂ hv₂ hl₁ hl₂ hl₃ hL₁₂,
        isSplitTight_candidateOneRed M v₀ e₁ e₂ hl₁.inc_left hv₁ hv₂ hL₁₂⟩
    · have hinc' : M.graph.incidenceSet v₀ = {e₁.1, e₃.1, e₂.1} := by
        ext x; rw [hinc]; simp [or_comm]
      exact ⟨candidateOneRed M v₀ e₁ e₃ hl₁.inc_left hv₁ hv₂ hL₁₃,
        isGainedOneRedAt_candidateOneRed hv₀ h13 h23.symm h12 hinc' hv₁ hv₂ hv₂ hl₁ hl₃ hl₂ hL₁₃,
        isSplitTight_candidateOneRed M v₀ e₁ e₃ hl₁.inc_left hv₁ hv₂ hL₁₃⟩
  by_cases hχ : χ (M.outwardGain v₀ e₂) = χ (M.outwardGain v₀ e₃)
  · exact finish_nonloop (isSplitTight_candidateOneRedLabelled_or_of_chi_eq hM hv₀ hd hloop
      hv₁ hv₂ hne12 h12 h23 h13 hl₁ hl₂ hl₃ hχ)
  · by_cases h21 : (candidateOneRedLabelled M v₀ e₂ e₃ hl₂.inc_left hv₂ hv₂).graph.IsKLTight 2 1
    · have hL₂₃ := isSplitTight_candidateOneRedLabelled_of_loop_of_isKLTight hM hv₂ hl₂ hχ h21
      have hinc'' : M.graph.incidenceSet v₀ = {e₂.1, e₃.1, e₁.1} := by
        ext x; rw [hinc]; simp [or_left_comm, or_comm]
      exact ⟨candidateOneRed M v₀ e₂ e₃ hl₂.inc_left hv₂ hv₂ hL₂₃,
        isGainedOneRedAt_candidateOneRed hv₀ h23 h13.symm h12.symm hinc''
          hv₂ hv₂ hv₁ hl₂ hl₃ hl₁ hL₂₃,
        isSplitTight_candidateOneRed M v₀ e₂ e₃ hl₂.inc_left hv₂ hv₂ hL₂₃⟩
    · exact finish_nonloop (isSplitTight_candidateOneRedLabelled_or_of_not_isKLTight_loop hM hv₀ hd
        hloop hv₁ hv₂ hne12 h12 h23 h13 hl₁ hl₂ hl₃ hχ h21)

/-- Every loopless degree-$3$ vertex `v₀` with exactly $2$ distinct neighbours in a
`χ`-split-tight gain multigraph admits a gained $1$-reduction preserving `IsSplitTight`. -/
theorem exists_isGainedOneRedAt_of_degree_three_two_neighbours {α β Γ : Type*} [Group Γ]
    {χ : Γ →* ℤˣ} {M : Graph.GainGraph α β Γ} (hM : M.IsSplitTight χ)
    {v₀ : α} (hv₀ : v₀ ∈ V(M.graph)) (hd : M.graph.degree v₀ = 3)
    (hloop : M.graph.loopSet v₀ = ∅)
    (hnbr : {w : α | w ≠ v₀ ∧ M.graph.Adj v₀ w}.ncard = 2) :
    ∃ M_red : Graph.GainGraph α β Γ, IsGainedOneRedAt M M_red v₀ ∧ M_red.IsSplitTight χ := by
  let S := {w : α | w ≠ v₀ ∧ M.graph.Adj v₀ w}
  have hEfin := hM.1.isKLSparse.finite_edgeSet
  have hdeg := M.graph.degree_eq_incidenceCount_add_ncard_loopSet
    (hEfin.subset (M.graph.incidenceSet_subset_edgeSet v₀))
  rw [hloop, ncard_empty, add_zero, Graph.incidenceCount_def] at hdeg
  obtain ⟨f_a, f_b, f_c, hab, hac, hbc, hinc⟩ := ncard_eq_three.mp (hdeg.symm.trans hd)
  let a : E(M.graph) :=
    ⟨f_a, M.graph.incidenceSet_subset_edgeSet v₀ (hinc ▸ mem_insert f_a _)⟩
  let b : E(M.graph) :=
    ⟨f_b, M.graph.incidenceSet_subset_edgeSet v₀
      (hinc ▸ mem_insert_of_mem _ (mem_insert f_b _))⟩
  let c : E(M.graph) :=
    ⟨f_c, M.graph.incidenceSet_subset_edgeSet v₀
      (hinc ▸ mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton f_c)))⟩
  have hinc_a : M.graph.Inc a.1 v₀ :=
    (M.graph.mem_incidenceSet v₀ f_a).mp (hinc ▸ mem_insert f_a _)
  have hinc_b : M.graph.Inc b.1 v₀ :=
    (M.graph.mem_incidenceSet v₀ f_b).mp (hinc ▸ mem_insert_of_mem _ (mem_insert f_b _))
  have hinc_c : M.graph.Inc c.1 v₀ :=
    (M.graph.mem_incidenceSet v₀ f_c).mp
      (hinc ▸ mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton f_c)))
  have hnl : ∀ e : E(M.graph), ¬ M.graph.IsLoopAt e.1 v₀ := fun e hl ↦
    notMem_empty e.1 (hloop ▸ (M.graph.mem_loopSet v₀ e.1).mpr hl)
  let x_a := (M.otherEnd v₀ a).1
  let x_b := (M.otherEnd v₀ b).1
  let x_c := (M.otherEnd v₀ c).1
  have hl_a : M.graph.IsLink a.1 v₀ x_a := M.isLink_otherEnd_of_inc hinc_a
  have hl_b : M.graph.IsLink b.1 v₀ x_b := M.isLink_otherEnd_of_inc hinc_b
  have hl_c : M.graph.IsLink c.1 v₀ x_c := M.isLink_otherEnd_of_inc hinc_c
  have hx_del : ∀ {e : E(M.graph)}, M.graph.Inc e.1 v₀ →
      (M.otherEnd v₀ e).1 ∈ V(M.graph.deleteVerts {v₀}) := fun {e} he_inc ↦ by
    rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff]
    exact ⟨(M.otherEnd v₀ e).2, M.otherEnd_ne_of_not_isLoopAt he_inc (hnl e)⟩
  have hv_xa : x_a ∈ V(M.graph.deleteVerts {v₀}) := hx_del hinc_a
  have hv_xb : x_b ∈ V(M.graph.deleteVerts {v₀}) := hx_del hinc_b
  have hv_xc : x_c ∈ V(M.graph.deleteVerts {v₀}) := hx_del hinc_c
  have hS_eq : S = {x_a, x_b, x_c} := by
    refine Subset.antisymm (fun w hw ↦ ?_) ?_
    · obtain ⟨_, f, hfw⟩ := hw
      have hf_mem : f ∈ ({f_a, f_b, f_c} : Set β) := hinc ▸ hfw.inc_left
      rcases mem_insert_iff.mp hf_mem with rfl | hf_bc
      · exact mem_insert_iff.mpr (Or.inl (hfw.right_unique hl_a))
      · rcases mem_insert_iff.mp hf_bc with rfl | hf_c
        · exact mem_insert_of_mem _ (mem_insert_iff.mpr (Or.inl (hfw.right_unique hl_b)))
        · rw [mem_singleton_iff] at hf_c; subst hf_c
          exact mem_insert_of_mem _
            (mem_insert_of_mem _ (mem_singleton_iff.mpr (hfw.right_unique hl_c)))
    · intro w hw
      rcases mem_insert_iff.mp hw with rfl | hw_bc
      · exact ⟨M.otherEnd_ne_of_not_isLoopAt hinc_a (hnl a), ⟨a.1, hl_a⟩⟩
      · rcases mem_insert_iff.mp hw_bc with rfl | hw_c
        · exact ⟨M.otherEnd_ne_of_not_isLoopAt hinc_b (hnl b), ⟨b.1, hl_b⟩⟩
        · rw [mem_singleton_iff] at hw_c; subst hw_c
          exact ⟨M.otherEnd_ne_of_not_isLoopAt hinc_c (hnl c), ⟨c.1, hl_c⟩⟩
  have he_ab : a ≠ b := fun h ↦ hab (congrArg Subtype.val h)
  have he_ac : a ≠ c := fun h ↦ hac (congrArg Subtype.val h)
  have he_bc : b ≠ c := fun h ↦ hbc (congrArg Subtype.val h)
  by_cases h_ab : x_a = x_b
  · have h_ca : x_c ≠ x_a := fun h_eq ↦ by
      have hS1 : S = {x_a} := by rw [hS_eq, h_eq, ← h_ab]; simp
      have hcard1 : S.ncard = 1 := by rw [hS1, ncard_singleton]
      exact absurd (hcard1.symm.trans hnbr) (by decide)
    have hinc_cab : M.graph.incidenceSet v₀ = {c.1, a.1, b.1} := by
      dsimp only [a, b, c]; ext z; rw [hinc]; simp [or_left_comm, or_comm]
    have hl_b' : M.graph.IsLink b.1 v₀ x_a := by rwa [← h_ab] at hl_b
    exact exists_two_nbr_reduction_oriented hM hv₀ hd hloop hv_xc hv_xa h_ca
      he_ac.symm he_ab he_bc.symm hinc_cab hl_c hl_a hl_b'
  · have hx_c_mem : x_c ∈ ({x_a, x_b} : Set α) := by
      have hsub : ({x_a, x_b} : Set α) ⊆ S := by
        rw [hS_eq]; intro z hz
        rcases mem_insert_iff.mp hz with rfl | hzb
        · exact mem_insert _ _
        · rw [mem_singleton_iff] at hzb; subst hzb
          exact mem_insert_of_mem _ (mem_insert _ _)
      have hEq : ({x_a, x_b} : Set α) = S :=
        eq_of_subset_of_ncard_le hsub (by rw [hnbr, ncard_pair h_ab])
          (by rw [hS_eq]; exact toFinite _)
      rw [hEq, hS_eq]
      exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))
    rcases mem_insert_iff.mp hx_c_mem with h_ca | h_cb
    · have hinc_bca : M.graph.incidenceSet v₀ = {b.1, c.1, a.1} := by
        dsimp only [a, b, c]; ext z; rw [hinc]; simp [or_left_comm, or_comm]
      have hl_c' : M.graph.IsLink c.1 v₀ x_a := by rwa [h_ca] at hl_c
      exact exists_two_nbr_reduction_oriented hM hv₀ hd hloop hv_xb hv_xa
        (Ne.symm h_ab) he_bc he_ac.symm he_ab.symm hinc_bca hl_b hl_c' hl_a
    · rw [mem_singleton_iff] at h_cb
      have hl_c' : M.graph.IsLink c.1 v₀ x_b := by rwa [h_cb] at hl_c
      exact exists_two_nbr_reduction_oriented hM hv₀ hd hloop hv_xa hv_xb h_ab
        he_ab he_bc he_ac hinc hl_a hl_b hl_c'

/-- Every loopless degree-$3$ vertex with $2$ distinct neighbours in a `pm`-tight gain multigraph
admits a gained $1$-reduction preserving `IsPmTight`. -/
theorem exists_isGainedOneRedAt_isPmTight_of_degree_three_two_neighbours {α β : Type*}
    {M : Graph.GainGraph α β pmGroup} (hM : IsPmTight M)
    {v₀ : α} (hv₀ : v₀ ∈ V(M.graph)) (hd : M.graph.degree v₀ = 3)
    (hloop : M.graph.loopSet v₀ = ∅)
    (hnbr : {w : α | w ≠ v₀ ∧ M.graph.Adj v₀ w}.ncard = 2) :
    ∃ M_red : Graph.GainGraph α β pmGroup, IsGainedOneRedAt M M_red v₀ ∧ IsPmTight M_red := by
  obtain ⟨M_red, hred, htight⟩ := exists_isGainedOneRedAt_of_degree_three_two_neighbours
    ((isPmTight_iff_isSplitTight M).mp hM) hv₀ hd hloop hnbr
  exact ⟨M_red, hred, (isPmTight_iff_isSplitTight M_red).mpr htight⟩

end EqualChiComponentsAndMain

end Papers.arxiv_2502_14392
