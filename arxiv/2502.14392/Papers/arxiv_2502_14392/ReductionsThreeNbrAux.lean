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

import Mathlib.Tactic.Group

/-!
# Combinatorial and Gain-Gluing Lemmas for Three-Neighbour $1$-Reductions

This module establishes the combinatorial subgraph union/intersection counting lemmas, sparsity
preservation for unions of $(2, 3)$-sparse multigraphs, and gain-space / potential-gluing lemmas
used in the analysis of $1$-reductions at degree-$3$ vertices with three distinct neighbours.

## Main declarations

* `isKLTight_union_and_inf_of_nonempty_inter`: union and intersection of $(k, l)$-tight subgraphs
  with nonempty vertex intersection remain $(k, l)$-tight.
* `ncard_edgeSet_add_two_le_of_three_neighbours`,
  `not_isKLTight_two_one_containing_three_neighbours`,
  `not_both_isKLTight_two_one_of_three_neighbours`,
  `not_isKLTight_two_one_and_two_two_of_three_neighbours`: mutual exclusion of $(2, 1)$-tight and
  $(2, 2)$-tight subgraphs avoiding $v_0$ across pairs and triples of neighbours of $v_0$.
* `tight_two_three_pair_trichotomy`, `count_two_two_and_tight_two_two_pair_of_mem_union`,
  `count_two_two_and_tight_two_two_pair`, `count_two_two_and_tight_two_three_pair_of_mem_union`,
  `count_two_two_and_tight_two_three_pair`: union and intersection edge-count equations for pairs
  of $(2, 3)$-tight, $(2, 2)$-count, and $(2, 2)$-tight subgraphs avoiding $v_0$.
* `isBalanced_union_of_connected_inter`, `isHomBalanced_union_of_connected_inter`,
  `isPurelyPeriodic_union_of_connected_inter`: preservation of balance and pure periodicity under
  unions over connected intersections, together with potential-gluing helpers
  `glue_potentials_union`, `potentials_agree_of_connected_inf`, and
  `glue_three_potentials_of_singleton_inter`.
* `isKLSparse_two_three_union_of_inter_eq_one`, `isKLSparse_two_two_union_of_inter_eq_two`,
  `exists_mem_inter_of_walk_le_union`: $(2, 3)$- and $(2, 2)$-sparsity of unions over $1$- and
  $2$-vertex intersections, and vertex-cut separation for walks in compatible unions.

## Source correspondence (`arXiv:2502.14392`)

* `main.tex`: Lemma `\ref{Lattice}`, Lemma `\ref{subgraphs}`,
  Lemma `\ref{Tight23Pair}`, Lemma `\ref{Tight22Pair}`, Lemma `\ref{Count22Tight23}`,
  Lemma `\ref{UnionGainBalanced}`, Lemma `\ref{UnionGain}`, Lemma `\ref{Sparse23Pair}`, and
  Lemma `\ref{Sparse23PairSmall}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_14392

open Set
open scoped Graph

/-! ### Lattice closure and excluded blocker configurations -/

section SubgraphBounds

/-- If `G` is `(k, l)`-tight (`l ≤ k`) and `G_A, G_B ≤ G` are `(k, l)`-tight subgraphs whose
vertex sets intersect, then both `G_A ∪ G_B` and `G_A ⊓ G_B` are `(k, l)`-tight. -/
theorem isKLTight_union_and_inf_of_nonempty_inter {α β : Type*} {G G_A G_B : Graph α β}
    {k l : ℕ} (hlk : l ≤ k) (hG : G.IsKLTight k l)
    (hGA : G_A ≤ G) (hGB : G_B ≤ G) (htA : G_A.IsKLTight k l) (htB : G_B.IsKLTight k l)
    (hinter : (V(G_A) ∩ V(G_B)).Nonempty) :
    (Graph.Compatible.of_le_le hGA hGB).union.IsKLTight k l ∧ (G_A ⊓ G_B).IsKLTight k l :=
  Graph.IsKLTight.union_and_inf_isKLTight hlk hG.isKLSparse hGA hGB htA htB hinter

/-- In a `(2, 1)`-tight multigraph `G`, if `v₀` is linked to `v₁, v₂, v₃` by three pairwise
distinct edges `e₁, e₂, e₃`, then every subgraph `H ≤ G` with `v₀ ∉ V(H)` and
`v₁, v₂, v₃ ∈ V(H)` satisfies `|E(H)| + 2 ≤ 2 * |V(H)|`. -/
theorem ncard_edgeSet_add_two_le_of_three_neighbours {α β : Type*} {G H : Graph α β}
    {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β} (hG : G.IsKLTight 2 1)
    (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h13 : e₁ ≠ e₃)
    (hl₁ : G.IsLink e₁ v₀ v₁) (hl₂ : G.IsLink e₂ v₀ v₂) (hl₃ : G.IsLink e₃ v₀ v₃)
    (hHG : H ≤ G) (hv₀H : v₀ ∉ V(H))
    (hv₁ : v₁ ∈ V(H)) (hv₂ : v₂ ∈ V(H)) (hv₃ : v₃ ∈ V(H)) :
    E(H).ncard + 2 ≤ 2 * V(H).ncard := by
  have hVH : V(H).Finite := hG.isKLSparse.finite_vertexSet.subset hHG.vertexSet_mono
  have hEH : E(H).Finite := hG.isKLSparse.finite_edgeSet.subset hHG.edgeSet_mono
  let K := attachStar3 G v₀ e₁ e₂ e₃ H
  have hKG : K ≤ G := attachStar3_le hl₁.left_mem hHG
  obtain ⟨hVK, hEK⟩ :=
    ncard_attachStar3 hHG hVH hEH hv₀H h12 h23 h13 hv₁ hv₂ hv₃ hl₁ hl₂ hl₃
  change V(K).ncard = V(H).ncard + 1 at hVK
  change E(K).ncard = E(H).ncard + 3 at hEK
  have he₁K : e₁ ∈ E(K) := by
    rw [edgeSet_attachStar3 hHG hv₁ hv₂ hv₃ hl₁ hl₂ hl₃]
    exact Or.inr (mem_insert _ _)
  have hle := (hG.isKLSparse.mono_le hKG).ncard_edgeSet_add_le_of_nonempty ⟨e₁, he₁K⟩
  omega

private lemma notMem_of_le_deleteVerts_singleton {α β : Type*} {G H : Graph α β} {v₀ : α}
    (hH : H ≤ G.deleteVerts {v₀}) : v₀ ∉ V(H) := fun hmem ↦ by
  have hm := hH.vertexSet_mono hmem
  rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff] at hm
  exact hm.2 rfl

/-- In a `(2, 1)`-tight multigraph `G` where `v₀` has three pairwise distinct incident edges to
`v₁, v₂, v₃`, no subgraph `H ≤ G.deleteVerts {v₀}` containing `v₁, v₂, v₃` is `(2, 1)`-tight. -/
theorem not_isKLTight_two_one_containing_three_neighbours {α β : Type*} {G H : Graph α β}
    {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β} (hG : G.IsKLTight 2 1)
    (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h13 : e₁ ≠ e₃)
    (hl₁ : G.IsLink e₁ v₀ v₁) (hl₂ : G.IsLink e₂ v₀ v₂) (hl₃ : G.IsLink e₃ v₀ v₃)
    (hH : H ≤ G.deleteVerts {v₀})
    (hv₁ : v₁ ∈ V(H)) (hv₂ : v₂ ∈ V(H)) (hv₃ : v₃ ∈ V(H)) :
    ¬ H.IsKLTight 2 1 := by
  intro htH
  have hle := ncard_edgeSet_add_two_le_of_three_neighbours hG h12 h23 h13 hl₁ hl₂ hl₃
    (hH.trans Graph.deleteVerts_le) (notMem_of_le_deleteVerts_singleton hH) hv₁ hv₂ hv₃
  have hcnt := htH.ncard_edgeSet_add_eq
  omega

/-- If `G₁₂ ≤ G.deleteVerts {v₀}` is `(2, 1)`-tight with `v₁, v₂ ∈ V(G₁₂)`, then no subgraph
`G₂₃ ≤ G.deleteVerts {v₀}` with `v₂, v₃ ∈ V(G₂₃)` (nor any subgraph containing `v₁, v₃`) is
`(2, 1)`-tight. -/
theorem not_both_isKLTight_two_one_of_three_neighbours {α β : Type*} {G G₁₂ : Graph α β}
    {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β} (hG : G.IsKLTight 2 1)
    (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h13 : e₁ ≠ e₃)
    (hl₁ : G.IsLink e₁ v₀ v₁) (hl₂ : G.IsLink e₂ v₀ v₂) (hl₃ : G.IsLink e₃ v₀ v₃)
    (hG₁₂ : G₁₂ ≤ G.deleteVerts {v₀}) (ht₁₂ : G₁₂.IsKLTight 2 1)
    (hv₁ : v₁ ∈ V(G₁₂)) (hv₂ : v₂ ∈ V(G₁₂)) :
    (¬ ∃ G₁₃ ≤ G.deleteVerts {v₀}, G₁₃.IsKLTight 2 1 ∧ v₁ ∈ V(G₁₃) ∧ v₃ ∈ V(G₁₃)) ∧
      (¬ ∃ G₂₃ ≤ G.deleteVerts {v₀}, G₂₃.IsKLTight 2 1 ∧ v₂ ∈ V(G₂₃) ∧ v₃ ∈ V(G₂₃)) := by
  have haux : ∀ {w₁ w₂ w₃ : α} {f₁ f₂ f₃ : β}
      (hf12 : f₁ ≠ f₂) (hf23 : f₂ ≠ f₃) (hf13 : f₁ ≠ f₃)
      (hfl₁ : G.IsLink f₁ v₀ w₁) (hfl₂ : G.IsLink f₂ v₀ w₂) (hfl₃ : G.IsLink f₃ v₀ w₃)
      {H₁₂ H₂₃ : Graph α β} (hH₁₂ : H₁₂ ≤ G.deleteVerts {v₀}) (htH₁₂ : H₁₂.IsKLTight 2 1)
      (hw₁ : w₁ ∈ V(H₁₂)) (hw₂ : w₂ ∈ V(H₁₂))
      (hH₂₃ : H₂₃ ≤ G.deleteVerts {v₀}) (htH₂₃ : H₂₃.IsKLTight 2 1)
      (hw₂' : w₂ ∈ V(H₂₃)) (hw₃ : w₃ ∈ V(H₂₃)), False := by
    intro w₁ w₂ w₃ f₁ f₂ f₃ hf12 hf23 hf13 hfl₁ hfl₂ hfl₃ H₁₂ H₂₃ hH₁₂ htH₁₂ hw₁ hw₂
      hH₂₃ htH₂₃ hw₂' hw₃
    have hH₁₂G : H₁₂ ≤ G := hH₁₂.trans Graph.deleteVerts_le
    have hH₂₃G : H₂₃ ≤ G := hH₂₃.trans Graph.deleteVerts_le
    have htU := (isKLTight_union_and_inf_of_nonempty_inter (by omega) hG
      hH₁₂G hH₂₃G htH₁₂ htH₂₃ ⟨w₂, hw₂, hw₂'⟩).1
    have hUdel : (Graph.Compatible.of_le_le hH₁₂G hH₂₃G).union ≤ G.deleteVerts {v₀} :=
      Graph.IsSubgraph.union_le hH₁₂ hH₂₃
    have hvU := (Graph.Compatible.of_le_le hH₁₂G hH₂₃G).vertexSet_union
    exact not_isKLTight_two_one_containing_three_neighbours hG hf12 hf23 hf13 hfl₁ hfl₂ hfl₃
      hUdel (hvU ▸ Or.inl hw₁) (hvU ▸ Or.inl hw₂) (hvU ▸ Or.inr hw₃) htU
  refine ⟨?_, ?_⟩
  · rintro ⟨G₁₃, hG₁₃, ht₁₃, hv₁', hv₃⟩
    exact haux h12.symm h13 h23 hl₂ hl₁ hl₃ hG₁₂ ht₁₂ hv₂ hv₁ hG₁₃ ht₁₃ hv₁' hv₃
  · rintro ⟨G₂₃, hG₂₃, ht₂₃, hv₂', hv₃⟩
    exact haux h12 h23 h13 hl₁ hl₂ hl₃ hG₁₂ ht₁₂ hv₁ hv₂ hG₂₃ ht₂₃ hv₂' hv₃

/-- If `G₁₂ ≤ G.deleteVerts {v₀}` is `(2, 1)`-tight with `v₁, v₂ ∈ V(G₁₂)`, then no subgraph
`G₂₃ ≤ G.deleteVerts {v₀}` with `v₂, v₃ ∈ V(G₂₃)` (nor any subgraph containing `v₁, v₃`) is
`(2, 2)`-tight. -/
theorem not_isKLTight_two_one_and_two_two_of_three_neighbours {α β : Type*} {G G₁₂ : Graph α β}
    {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β} (hG : G.IsKLTight 2 1)
    (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h13 : e₁ ≠ e₃)
    (hl₁ : G.IsLink e₁ v₀ v₁) (hl₂ : G.IsLink e₂ v₀ v₂) (hl₃ : G.IsLink e₃ v₀ v₃)
    (hG₁₂ : G₁₂ ≤ G.deleteVerts {v₀}) (ht₁₂ : G₁₂.IsKLTight 2 1)
    (hv₁ : v₁ ∈ V(G₁₂)) (hv₂ : v₂ ∈ V(G₁₂)) :
    (¬ ∃ G₁₃ ≤ G.deleteVerts {v₀}, G₁₃.IsKLTight 2 2 ∧ v₁ ∈ V(G₁₃) ∧ v₃ ∈ V(G₁₃)) ∧
      (¬ ∃ G₂₃ ≤ G.deleteVerts {v₀}, G₂₃.IsKLTight 2 2 ∧ v₂ ∈ V(G₂₃) ∧ v₃ ∈ V(G₂₃)) := by
  have haux : ∀ {w₁ w₂ w₃ : α} {f₁ f₂ f₃ : β}
      (hf12 : f₁ ≠ f₂) (hf23 : f₂ ≠ f₃) (hf13 : f₁ ≠ f₃)
      (hfl₁ : G.IsLink f₁ v₀ w₁) (hfl₂ : G.IsLink f₂ v₀ w₂) (hfl₃ : G.IsLink f₃ v₀ w₃)
      {H₁₂ H₂₃ : Graph α β} (hH₁₂ : H₁₂ ≤ G.deleteVerts {v₀}) (htH₁₂ : H₁₂.IsKLTight 2 1)
      (hw₁ : w₁ ∈ V(H₁₂)) (hw₂ : w₂ ∈ V(H₁₂))
      (hH₂₃ : H₂₃ ≤ G.deleteVerts {v₀}) (htH₂₃ : H₂₃.IsKLTight 2 2)
      (hw₂' : w₂ ∈ V(H₂₃)) (hw₃ : w₃ ∈ V(H₂₃)), False := by
    intro w₁ w₂ w₃ f₁ f₂ f₃ hf12 hf23 hf13 hfl₁ hfl₂ hfl₃ H₁₂ H₂₃ hH₁₂ htH₁₂ hw₁ hw₂
      hH₂₃ htH₂₃ hw₂' hw₃
    have hH₁₂G : H₁₂ ≤ G := hH₁₂.trans Graph.deleteVerts_le
    have hH₂₃G : H₂₃ ≤ G := hH₂₃.trans Graph.deleteVerts_le
    let compat := Graph.Compatible.of_le_le hH₁₂G hH₂₃G
    have hcnt := ncard_edgeSet_union_add_inter_of_two_mul_sub hH₁₂G hH₂₃G
      htH₁₂.isKLSparse.finite_vertexSet htH₂₃.isKLSparse.finite_vertexSet
      htH₁₂.isKLSparse.finite_edgeSet htH₂₃.isKLSparse.finite_edgeSet
      htH₁₂.ncard_edgeSet_add_eq htH₂₃.ncard_edgeSet_add_eq
    have hi_pos : 1 ≤ V(H₁₂ ⊓ H₂₃).ncard := by
      rw [Graph.vertexSet_inf]
      exact (ncard_pos (htH₁₂.isKLSparse.finite_vertexSet.inter_of_left _)).mpr ⟨w₂, hw₂, hw₂'⟩
    have hi_le : E(H₁₂ ⊓ H₂₃).ncard + 2 ≤ 2 * V(H₁₂ ⊓ H₂₃).ncard :=
      (htH₂₃.isKLSparse.mono_le inf_le_right).ncard_edgeSet_add_le_of_one_le (by omega) hi_pos
    have hUdel : compat.union ≤ G.deleteVerts {v₀} := Graph.IsSubgraph.union_le hH₁₂ hH₂₃
    have hUG : compat.union ≤ G := hUdel.trans Graph.deleteVerts_le
    have hUsp : compat.union.IsKLSparse 2 1 := hG.isKLSparse.mono_le hUG
    have hvU := compat.vertexSet_union
    have hU_le := ncard_edgeSet_add_two_le_of_three_neighbours hG hf12 hf23 hf13 hfl₁ hfl₂ hfl₃
      hUG (notMem_of_le_deleteVerts_singleton hUdel)
      (hvU ▸ Or.inl hw₁) (hvU ▸ Or.inl hw₂) (hvU ▸ Or.inr hw₃)
    have hUtight : compat.union.IsKLTight 2 1 := Graph.isKLTight_iff.mpr ⟨hUsp, by omega⟩
    exact not_isKLTight_two_one_containing_three_neighbours hG hf12 hf23 hf13 hfl₁ hfl₂ hfl₃
      hUdel (hvU ▸ Or.inl hw₁) (hvU ▸ Or.inl hw₂) (hvU ▸ Or.inr hw₃) hUtight
  refine ⟨?_, ?_⟩
  · rintro ⟨G₁₃, hG₁₃, ht₁₃, hv₁', hv₃⟩
    exact haux h12.symm h13 h23 hl₂ hl₁ hl₃ hG₁₂ ht₁₂ hv₂ hv₁ hG₁₃ ht₁₃ hv₁' hv₃
  · rintro ⟨G₂₃, hG₂₃, ht₂₃, hv₂', hv₃⟩
    exact haux h12 h23 h13 hl₁ hl₂ hl₃ hG₁₂ ht₁₂ hv₁ hv₂ hG₂₃ ht₂₃ hv₂' hv₃

end SubgraphBounds

/-! ### Pairwise union and intersection edge-count equations -/

section PairCounts

/-- Trichotomy for the union and intersection of two `(2, 3)`-tight subgraphs `G₁₂, G₂₃ ≤ G`
avoiding `v₀` with `v₁, v₂ ∈ V(G₁₂)` and `v₂, v₃ ∈ V(G₂₃)`:
1. `1 < |V₁₂ ∩ V₂₃|`, `|E(G₁₂ ∪ G₂₃)| + 3 = 2|V(G₁₂ ∪ G₂₃)|`, and
   `|E(G₁₂ ⊓ G₂₃)| + 3 = 2|V(G₁₂ ⊓ G₂₃)|` (hence `(G₁₂ ⊓ G₂₃).IsKLTight 2 3`);
2. `1 < |V₁₂ ∩ V₂₃|`, `|E(G₁₂ ∪ G₂₃)| + 2 = 2|V(G₁₂ ∪ G₂₃)|`, and
   `|E(G₁₂ ⊓ G₂₃)| + 4 = 2|V(G₁₂ ⊓ G₂₃)|`; or
3. `|V₁₂ ∩ V₂₃| = 1`, `|E(G₁₂ ∪ G₂₃)| + 4 = 2|V(G₁₂ ∪ G₂₃)|`, and `E(G₁₂ ⊓ G₂₃) = ∅`. -/
theorem tight_two_three_pair_trichotomy {α β : Type*} {G G₁₂ G₂₃ : Graph α β}
    {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β} (hG : G.IsKLTight 2 1)
    (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h13 : e₁ ≠ e₃)
    (hl₁ : G.IsLink e₁ v₀ v₁) (hl₂ : G.IsLink e₂ v₀ v₂) (hl₃ : G.IsLink e₃ v₀ v₃)
    (hG₁₂ : G₁₂ ≤ G) (ht₁₂ : G₁₂.IsKLTight 2 3)
    (hv₁ : v₁ ∈ V(G₁₂)) (hv₂ : v₂ ∈ V(G₁₂)) (hv₀₁₂ : v₀ ∉ V(G₁₂))
    (hG₂₃ : G₂₃ ≤ G) (ht₂₃ : G₂₃.IsKLTight 2 3)
    (hv₂' : v₂ ∈ V(G₂₃)) (hv₃ : v₃ ∈ V(G₂₃)) (hv₀₂₃ : v₀ ∉ V(G₂₃)) :
    let U := (Graph.Compatible.of_le_le hG₁₂ hG₂₃).union
    (1 < (V(G₁₂) ∩ V(G₂₃)).ncard ∧
        E(U).ncard + 3 = 2 * V(U).ncard ∧
        E(G₁₂ ⊓ G₂₃).ncard + 3 = 2 * V(G₁₂ ⊓ G₂₃).ncard ∧
        (G₁₂ ⊓ G₂₃).IsKLTight 2 3) ∨
      (1 < (V(G₁₂) ∩ V(G₂₃)).ncard ∧
        E(U).ncard + 2 = 2 * V(U).ncard ∧
        E(G₁₂ ⊓ G₂₃).ncard + 4 = 2 * V(G₁₂ ⊓ G₂₃).ncard) ∨
      ((V(G₁₂) ∩ V(G₂₃)).ncard = 1 ∧
        E(U).ncard + 4 = 2 * V(U).ncard ∧
        E(G₁₂ ⊓ G₂₃) = ∅) := by
  intro U
  have hV₁₂ := ht₁₂.isKLSparse.finite_vertexSet
  have hV₂₃ := ht₂₃.isKLSparse.finite_vertexSet
  have hE₁₂ := ht₁₂.isKLSparse.finite_edgeSet
  have hE₂₃ := ht₂₃.isKLSparse.finite_edgeSet
  have hcnt := ncard_edgeSet_union_add_inter_of_two_mul_sub hG₁₂ hG₂₃ hV₁₂ hV₂₃ hE₁₂ hE₂₃
    ht₁₂.ncard_edgeSet_add_eq ht₂₃.ncard_edgeSet_add_eq
  change E(U).ncard + E(G₁₂ ⊓ G₂₃).ncard + 3 + 3 =
    2 * V(U).ncard + 2 * V(G₁₂ ⊓ G₂₃).ncard at hcnt
  have hi_sp : (G₁₂ ⊓ G₂₃).IsKLSparse 2 3 := ht₁₂.isKLSparse.mono_le inf_le_left
  have hi_pos : 1 ≤ (V(G₁₂) ∩ V(G₂₃)).ncard :=
    (ncard_pos (hV₁₂.inter_of_left _)).mpr ⟨v₂, hv₂, hv₂'⟩
  have hVinf : V(G₁₂ ⊓ G₂₃).ncard = (V(G₁₂) ∩ V(G₂₃)).ncard := by rw [Graph.vertexSet_inf]
  rcases eq_or_lt_of_le hi_pos with h1 | hgt1
  · have hE0 : E(G₁₂ ⊓ G₂₃) = ∅ :=
      hi_sp.edgeSet_eq_empty_of_ncard_vertexSet_eq_one (by omega) (hVinf.trans h1.symm)
    have hE0_card : E(G₁₂ ⊓ G₂₃).ncard = 0 := by rw [hE0, ncard_empty]
    exact Or.inr (Or.inr ⟨h1.symm, by omega, hE0⟩)
  · have hi_bound : E(G₁₂ ⊓ G₂₃).ncard + 3 ≤ 2 * V(G₁₂ ⊓ G₂₃).ncard :=
      hi_sp.ncard_edgeSet_add_le_of_two_le (by omega) (by omega)
    have hvU := (Graph.Compatible.of_le_le hG₁₂ hG₂₃).vertexSet_union
    have hv₀U : v₀ ∉ V(U) := by
      rw [hvU, mem_union, not_or]
      exact ⟨hv₀₁₂, hv₀₂₃⟩
    have hu_bound : E(U).ncard + 2 ≤ 2 * V(U).ncard :=
      ncard_edgeSet_add_two_le_of_three_neighbours hG h12 h23 h13 hl₁ hl₂ hl₃
        (Graph.IsSubgraph.union_le hG₁₂ hG₂₃) hv₀U
        (hvU ▸ Or.inl hv₁) (hvU ▸ Or.inl hv₂) (hvU ▸ Or.inr hv₃)
    rcases eq_or_lt_of_le hu_bound with hu_eq | hu_lt
    · exact Or.inr (Or.inl ⟨hgt1, hu_eq, by omega⟩)
    · have hi_eq : E(G₁₂ ⊓ G₂₃).ncard + 3 = 2 * V(G₁₂ ⊓ G₂₃).ncard := by omega
      exact Or.inl ⟨hgt1, by omega, hi_eq, Graph.isKLTight_iff.mpr ⟨hi_sp, hi_eq⟩⟩

/-- General `(2, 2)`-count + `(2, 2)`-tight pair lemma: if `G_A, G_B ≤ G` avoid `v₀`, cover
`{v₁, v₂, v₃}` in their union, have nonempty vertex intersection, and satisfy
`|E(G_A)| + 2 = 2|V(G_A)|` with `G_B` `(2, 2)`-tight, then both `G_A ∪ G_B` and `G_A ⊓ G_B` have
`(2, 2)`-edge-count and `G_A ⊓ G_B` is `(2, 2)`-tight. -/
theorem count_two_two_and_tight_two_two_pair_of_mem_union {α β : Type*} {G G_A G_B : Graph α β}
    {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β} (hG : G.IsKLTight 2 1)
    (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h13 : e₁ ≠ e₃)
    (hl₁ : G.IsLink e₁ v₀ v₁) (hl₂ : G.IsLink e₂ v₀ v₂) (hl₃ : G.IsLink e₃ v₀ v₃)
    (hGA : G_A ≤ G) (hcA : E(G_A).ncard + 2 = 2 * V(G_A).ncard) (hv₀A : v₀ ∉ V(G_A))
    (hGB : G_B ≤ G) (htB : G_B.IsKLTight 2 2) (hv₀B : v₀ ∉ V(G_B))
    (hinter : (V(G_A) ∩ V(G_B)).Nonempty)
    (hv₁ : v₁ ∈ V(G_A) ∪ V(G_B)) (hv₂ : v₂ ∈ V(G_A) ∪ V(G_B)) (hv₃ : v₃ ∈ V(G_A) ∪ V(G_B)) :
    let U := (Graph.Compatible.of_le_le hGA hGB).union
    E(U).ncard + 2 = 2 * V(U).ncard ∧
      E(G_A ⊓ G_B).ncard + 2 = 2 * V(G_A ⊓ G_B).ncard ∧
      (G_A ⊓ G_B).IsKLTight 2 2 := by
  intro U
  have hVA : V(G_A).Finite := hG.isKLSparse.finite_vertexSet.subset hGA.vertexSet_mono
  have hEA : E(G_A).Finite := hG.isKLSparse.finite_edgeSet.subset hGA.edgeSet_mono
  have hVB := htB.isKLSparse.finite_vertexSet
  have hEB := htB.isKLSparse.finite_edgeSet
  have hcnt := ncard_edgeSet_union_add_inter_of_two_mul_sub hGA hGB hVA hVB hEA hEB
    hcA htB.ncard_edgeSet_add_eq
  change E(U).ncard + E(G_A ⊓ G_B).ncard + 2 + 2 =
    2 * V(U).ncard + 2 * V(G_A ⊓ G_B).ncard at hcnt
  have hi_sp : (G_A ⊓ G_B).IsKLSparse 2 2 := htB.isKLSparse.mono_le inf_le_right
  have hi_pos : 1 ≤ V(G_A ⊓ G_B).ncard := by
    rw [Graph.vertexSet_inf]
    exact (ncard_pos (hVA.inter_of_left _)).mpr hinter
  have hi_bound : E(G_A ⊓ G_B).ncard + 2 ≤ 2 * V(G_A ⊓ G_B).ncard :=
    hi_sp.ncard_edgeSet_add_le_of_one_le (by omega) hi_pos
  have hvU := (Graph.Compatible.of_le_le hGA hGB).vertexSet_union
  have hv₀U : v₀ ∉ V(U) := by
    rw [hvU, mem_union, not_or]
    exact ⟨hv₀A, hv₀B⟩
  have hu_bound : E(U).ncard + 2 ≤ 2 * V(U).ncard :=
    ncard_edgeSet_add_two_le_of_three_neighbours hG h12 h23 h13 hl₁ hl₂ hl₃
      (Graph.IsSubgraph.union_le hGA hGB) hv₀U (hvU ▸ hv₁) (hvU ▸ hv₂) (hvU ▸ hv₃)
  have hi_eq : E(G_A ⊓ G_B).ncard + 2 = 2 * V(G_A ⊓ G_B).ncard := by omega
  exact ⟨by omega, hi_eq, Graph.isKLTight_iff.mpr ⟨hi_sp, hi_eq⟩⟩

/-- Specialization of `count_two_two_and_tight_two_two_pair_of_mem_union` when
`v₁, v₂ ∈ V(G₁₂)` and `v₂, v₃ ∈ V(G₂₃)`. -/
theorem count_two_two_and_tight_two_two_pair {α β : Type*} {G G₁₂ G₂₃ : Graph α β}
    {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β} (hG : G.IsKLTight 2 1)
    (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h13 : e₁ ≠ e₃)
    (hl₁ : G.IsLink e₁ v₀ v₁) (hl₂ : G.IsLink e₂ v₀ v₂) (hl₃ : G.IsLink e₃ v₀ v₃)
    (hG₁₂ : G₁₂ ≤ G) (hc₁₂ : E(G₁₂).ncard + 2 = 2 * V(G₁₂).ncard)
    (hv₁ : v₁ ∈ V(G₁₂)) (hv₂ : v₂ ∈ V(G₁₂)) (hv₀₁₂ : v₀ ∉ V(G₁₂))
    (hG₂₃ : G₂₃ ≤ G) (ht₂₃ : G₂₃.IsKLTight 2 2)
    (hv₂' : v₂ ∈ V(G₂₃)) (hv₃ : v₃ ∈ V(G₂₃)) (hv₀₂₃ : v₀ ∉ V(G₂₃)) :
    let U := (Graph.Compatible.of_le_le hG₁₂ hG₂₃).union
    E(U).ncard + 2 = 2 * V(U).ncard ∧
      E(G₁₂ ⊓ G₂₃).ncard + 2 = 2 * V(G₁₂ ⊓ G₂₃).ncard ∧
      (G₁₂ ⊓ G₂₃).IsKLTight 2 2 :=
  count_two_two_and_tight_two_two_pair_of_mem_union hG h12 h23 h13 hl₁ hl₂ hl₃
    hG₁₂ hc₁₂ hv₀₁₂ hG₂₃ ht₂₃ hv₀₂₃ ⟨v₂, hv₂, hv₂'⟩
    (Or.inl hv₁) (Or.inl hv₂) (Or.inr hv₃)

/-- General `(2, 2)`-count + `(2, 3)`-tight pair lemma: if `G_A, G_B ≤ G` avoid `v₀`, cover
`{v₁, v₂, v₃}` in their union, satisfy `1 < |V(G_A) ∩ V(G_B)|`, and have
`|E(G_A)| + 2 = 2|V(G_A)|` with `G_B` `(2, 3)`-tight, then `|E(G_A ∪ G_B)| + 2 = 2|V(G_A ∪ G_B)|`,
`|E(G_A ⊓ G_B)| + 3 = 2|V(G_A ⊓ G_B)|`, and `G_A ⊓ G_B` is `(2, 3)`-tight. -/
theorem count_two_two_and_tight_two_three_pair_of_mem_union {α β : Type*} {G G_A G_B : Graph α β}
    {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β} (hG : G.IsKLTight 2 1)
    (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h13 : e₁ ≠ e₃)
    (hl₁ : G.IsLink e₁ v₀ v₁) (hl₂ : G.IsLink e₂ v₀ v₂) (hl₃ : G.IsLink e₃ v₀ v₃)
    (hGA : G_A ≤ G) (hcA : E(G_A).ncard + 2 = 2 * V(G_A).ncard) (hv₀A : v₀ ∉ V(G_A))
    (hGB : G_B ≤ G) (htB : G_B.IsKLTight 2 3) (hv₀B : v₀ ∉ V(G_B))
    (hinter : 1 < (V(G_A) ∩ V(G_B)).ncard)
    (hv₁ : v₁ ∈ V(G_A) ∪ V(G_B)) (hv₂ : v₂ ∈ V(G_A) ∪ V(G_B)) (hv₃ : v₃ ∈ V(G_A) ∪ V(G_B)) :
    let U := (Graph.Compatible.of_le_le hGA hGB).union
    E(U).ncard + 2 = 2 * V(U).ncard ∧
      E(G_A ⊓ G_B).ncard + 3 = 2 * V(G_A ⊓ G_B).ncard ∧
      (G_A ⊓ G_B).IsKLTight 2 3 := by
  intro U
  have hVA : V(G_A).Finite := hG.isKLSparse.finite_vertexSet.subset hGA.vertexSet_mono
  have hEA : E(G_A).Finite := hG.isKLSparse.finite_edgeSet.subset hGA.edgeSet_mono
  have hVB := htB.isKLSparse.finite_vertexSet
  have hEB := htB.isKLSparse.finite_edgeSet
  have hcnt := ncard_edgeSet_union_add_inter_of_two_mul_sub hGA hGB hVA hVB hEA hEB
    hcA htB.ncard_edgeSet_add_eq
  change E(U).ncard + E(G_A ⊓ G_B).ncard + 2 + 3 =
    2 * V(U).ncard + 2 * V(G_A ⊓ G_B).ncard at hcnt
  have hi_sp : (G_A ⊓ G_B).IsKLSparse 2 3 := htB.isKLSparse.mono_le inf_le_right
  have hi_v2 : 2 ≤ V(G_A ⊓ G_B).ncard := by
    rw [Graph.vertexSet_inf]
    omega
  have hi_bound : E(G_A ⊓ G_B).ncard + 3 ≤ 2 * V(G_A ⊓ G_B).ncard :=
    hi_sp.ncard_edgeSet_add_le_of_two_le (by omega) hi_v2
  have hvU := (Graph.Compatible.of_le_le hGA hGB).vertexSet_union
  have hv₀U : v₀ ∉ V(U) := by
    rw [hvU, mem_union, not_or]
    exact ⟨hv₀A, hv₀B⟩
  have hu_bound : E(U).ncard + 2 ≤ 2 * V(U).ncard :=
    ncard_edgeSet_add_two_le_of_three_neighbours hG h12 h23 h13 hl₁ hl₂ hl₃
      (Graph.IsSubgraph.union_le hGA hGB) hv₀U (hvU ▸ hv₁) (hvU ▸ hv₂) (hvU ▸ hv₃)
  have hi_eq : E(G_A ⊓ G_B).ncard + 3 = 2 * V(G_A ⊓ G_B).ncard := by omega
  exact ⟨by omega, hi_eq, Graph.isKLTight_iff.mpr ⟨hi_sp, hi_eq⟩⟩

/-- Specialization of `count_two_two_and_tight_two_three_pair_of_mem_union` when
`v₁, v₂ ∈ V(G₁₂)` and `v₃ ∈ V(G₂₃)`. -/
theorem count_two_two_and_tight_two_three_pair {α β : Type*} {G G₁₂ G₂₃ : Graph α β}
    {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β} (hG : G.IsKLTight 2 1)
    (h12 : e₁ ≠ e₂) (h23 : e₂ ≠ e₃) (h13 : e₁ ≠ e₃)
    (hl₁ : G.IsLink e₁ v₀ v₁) (hl₂ : G.IsLink e₂ v₀ v₂) (hl₃ : G.IsLink e₃ v₀ v₃)
    (hG₁₂ : G₁₂ ≤ G) (hc₁₂ : E(G₁₂).ncard + 2 = 2 * V(G₁₂).ncard)
    (hv₁ : v₁ ∈ V(G₁₂)) (hv₂ : v₂ ∈ V(G₁₂)) (hv₀₁₂ : v₀ ∉ V(G₁₂))
    (hG₂₃ : G₂₃ ≤ G) (ht₂₃ : G₂₃.IsKLTight 2 3)
    (hv₃ : v₃ ∈ V(G₂₃)) (hv₀₂₃ : v₀ ∉ V(G₂₃))
    (hinter : 1 < (V(G₁₂) ∩ V(G₂₃)).ncard) :
    let U := (Graph.Compatible.of_le_le hG₁₂ hG₂₃).union
    E(U).ncard + 2 = 2 * V(U).ncard ∧
      E(G₁₂ ⊓ G₂₃).ncard + 3 = 2 * V(G₁₂ ⊓ G₂₃).ncard ∧
      (G₁₂ ⊓ G₂₃).IsKLTight 2 3 :=
  count_two_two_and_tight_two_three_pair_of_mem_union hG h12 h23 h13 hl₁ hl₂ hl₃
    hG₁₂ hc₁₂ hv₀₁₂ hG₂₃ ht₂₃ hv₀₂₃ hinter
    (Or.inl hv₁) (Or.inl hv₂) (Or.inr hv₃)

end PairCounts

/-! ### Balance, pure periodicity, and potential gluing on subgraph unions -/

section UnionGainAndPotentials

/-- If `G_A, G_B ≤ M.graph` are balanced subgraphs of `M` and `G_A ⊓ G_B` is connected, then
`G_A ∪ G_B` is balanced. -/
theorem isBalanced_union_of_connected_inter {α β Γ : Type*} [Group Γ]
    (M : Graph.GainGraph α β Γ) {G_A G_B : Graph α β}
    (hGA : G_A ≤ M.graph) (hGB : G_B ≤ M.graph)
    (hbalA : (M.restrictSubgraph hGA).IsBalanced)
    (hbalB : (M.restrictSubgraph hGB).IsBalanced)
    (hconn : (G_A ⊓ G_B).Connected) :
    (M.restrictSubgraph (Graph.IsSubgraph.union_le hGA hGB)).IsBalanced :=
  M.isBalanced_union_of_connected_inf hGA hGB hbalA hbalB hconn

/-- If `G_A, G_B ≤ M.graph` are `f`-balanced subgraphs of `M` and `G_A ⊓ G_B` is connected, then
`G_A ∪ G_B` is `f`-balanced. -/
theorem isHomBalanced_union_of_connected_inter {α β Γ Δ : Type*} [Group Γ] [Group Δ]
    (M : Graph.GainGraph α β Γ) (f : Γ →* Δ) {G_A G_B : Graph α β}
    (hGA : G_A ≤ M.graph) (hGB : G_B ≤ M.graph)
    (hbalA : (M.restrictSubgraph hGA).IsHomBalanced f)
    (hbalB : (M.restrictSubgraph hGB).IsHomBalanced f)
    (hconn : (G_A ⊓ G_B).Connected) :
    (M.restrictSubgraph (Graph.IsSubgraph.union_le hGA hGB)).IsHomBalanced f :=
  M.isHomBalanced_union_of_connected_inf f hGA hGB hbalA hbalB hconn

/-- For any subgroup `H ≤ pmGroup`, if `G_A, G_B ≤ M.graph` are purely periodic subgraphs of an
`H`-gain multigraph `M` and `G_A ⊓ G_B` is connected, then `G_A ∪ G_B` is purely periodic. -/
theorem isPurelyPeriodic_union_of_connected_inter {α β : Type*}
    {H : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))}
    (hH : H ≤ pmGroup) (M : Graph.GainGraph α β H) {G_A G_B : Graph α β}
    (hGA : G_A ≤ M.graph) (hGB : G_B ≤ M.graph)
    (hppA : IsPurelyPeriodic (M.restrictSubgraph hGA) H.subtype)
    (hppB : IsPurelyPeriodic (M.restrictSubgraph hGB) H.subtype)
    (hconn : (G_A ⊓ G_B).Connected) :
    IsPurelyPeriodic (M.restrictSubgraph (Graph.IsSubgraph.union_le hGA hGB)) H.subtype := by
  rw [isPurelyPeriodic_iff_isHomBalanced hH] at hppA hppB ⊢
  exact M.isHomBalanced_union_of_connected_inf (subgroupReflectionSignHom hH) hGA hGB
    hppA hppB hconn

/-- Glue two compatible `f`-potentials `η₁ : V(H₁) → Δ` and `η₂ : V(H₂) → Δ` agreeing on
`V(H₁) ∩ V(H₂)` into an `f`-potential on `H₁ ∪ H₂` preserving values on both `V(H₁)` and
`V(H₂)`. -/
theorem glue_potentials_union {α β Γ Δ : Type*} [Group Γ] [Group Δ]
    (M : Graph.GainGraph α β Γ) (f : Γ →* Δ) {H₁ H₂ : Graph α β}
    (hA : H₁ ≤ M.graph) (hB : H₂ ≤ M.graph)
    (η₁ : V(H₁) → Δ) (η₂ : V(H₂) → Δ)
    (hη₁ : ∀ d : E(H₁), f ((M.restrictSubgraph hA).gain d) =
      η₁ ((M.restrictSubgraph hA).orient.tail d) *
        (η₁ ((M.restrictSubgraph hA).orient.head d))⁻¹)
    (hη₂ : ∀ d : E(H₂), f ((M.restrictSubgraph hB).gain d) =
      η₂ ((M.restrictSubgraph hB).orient.tail d) *
        (η₂ ((M.restrictSubgraph hB).orient.head d))⁻¹)
    (hagree : ∀ (x : α) (hxA : x ∈ V(H₁)) (hxB : x ∈ V(H₂)), η₁ ⟨x, hxA⟩ = η₂ ⟨x, hxB⟩) :
    let hU : (Graph.Compatible.of_le_le hA hB).union ≤ M.graph := Graph.IsSubgraph.union_le hA hB
    ∃ ηU : V((Graph.Compatible.of_le_le hA hB).union) → Δ,
      (∀ d : E((Graph.Compatible.of_le_le hA hB).union),
        f ((M.restrictSubgraph hU).gain d) =
          ηU ((M.restrictSubgraph hU).orient.tail d) *
            (ηU ((M.restrictSubgraph hU).orient.head d))⁻¹) ∧
      (∀ (x : V((Graph.Compatible.of_le_le hA hB).union)) (hxA : x.1 ∈ V(H₁)),
        ηU x = η₁ ⟨x.1, hxA⟩) ∧
      (∀ (x : V((Graph.Compatible.of_le_le hA hB).union)) (hxB : x.1 ∈ V(H₂)),
        ηU x = η₂ ⟨x.1, hxB⟩) := by
  classical
  intro hU
  let compat := Graph.Compatible.of_le_le hA hB
  let ηU : V(compat.union) → Δ := fun v ↦
    if hv : v.1 ∈ V(H₁) then η₁ ⟨v.1, hv⟩
    else η₂ ⟨v.1, ((mem_union _ _ _).mp (compat.vertexSet_union ▸ v.2)).resolve_left hv⟩
  have hη_left : ∀ (v : V(compat.union)) (hv : v.1 ∈ V(H₁)), ηU v = η₁ ⟨v.1, hv⟩ :=
    fun v hv ↦ by simp [ηU, hv]
  have hη_right : ∀ (v : V(compat.union)) (hv : v.1 ∈ V(H₂)), ηU v = η₂ ⟨v.1, hv⟩ :=
    fun v hv ↦ by
      by_cases hv₁ : v.1 ∈ V(H₁)
      · rw [hη_left v hv₁, hagree v.1 hv₁ hv]
      · simp [ηU, hv₁]
  refine ⟨ηU, fun e ↦ ?_, hη_left, hη_right⟩
  have heU : e.1 ∈ E(H₁) ∪ E(H₂) := compat.edgeSet_union ▸ e.2
  rcases heU with he₁ | he₂
  · let e₁ : E(H₁) := ⟨e.1, he₁⟩
    have ht : ((M.restrictSubgraph hU).orient.tail e : α) =
        ((M.restrictSubgraph hA).orient.tail e₁ : α) :=
      (M.coe_restrictSubgraph_tail hU e).trans (M.coe_restrictSubgraph_tail hA e₁).symm
    have hh : ((M.restrictSubgraph hU).orient.head e : α) =
        ((M.restrictSubgraph hA).orient.head e₁ : α) :=
      (M.coe_restrictSubgraph_head hU e).trans (M.coe_restrictSubgraph_head hA e₁).symm
    have hηt : ηU ((M.restrictSubgraph hU).orient.tail e) =
        η₁ ((M.restrictSubgraph hA).orient.tail e₁) :=
      (hη_left _ (ht ▸ ((M.restrictSubgraph hA).orient.tail e₁).2)).trans
        (congrArg η₁ (Subtype.ext ht))
    have hηh : ηU ((M.restrictSubgraph hU).orient.head e) =
        η₁ ((M.restrictSubgraph hA).orient.head e₁) :=
      (hη_left _ (hh ▸ ((M.restrictSubgraph hA).orient.head e₁).2)).trans
        (congrArg η₁ (Subtype.ext hh))
    have hgain : (M.restrictSubgraph hU).gain e = (M.restrictSubgraph hA).gain e₁ := by
      rw [M.restrictSubgraph_gain, M.restrictSubgraph_gain]
    rw [hgain, hηt, hηh]
    exact hη₁ e₁
  · let e₂ : E(H₂) := ⟨e.1, he₂⟩
    have ht : ((M.restrictSubgraph hU).orient.tail e : α) =
        ((M.restrictSubgraph hB).orient.tail e₂ : α) :=
      (M.coe_restrictSubgraph_tail hU e).trans (M.coe_restrictSubgraph_tail hB e₂).symm
    have hh : ((M.restrictSubgraph hU).orient.head e : α) =
        ((M.restrictSubgraph hB).orient.head e₂ : α) :=
      (M.coe_restrictSubgraph_head hU e).trans (M.coe_restrictSubgraph_head hB e₂).symm
    have hηt : ηU ((M.restrictSubgraph hU).orient.tail e) =
        η₂ ((M.restrictSubgraph hB).orient.tail e₂) :=
      (hη_right _ (ht ▸ ((M.restrictSubgraph hB).orient.tail e₂).2)).trans
        (congrArg η₂ (Subtype.ext ht))
    have hηh : ηU ((M.restrictSubgraph hU).orient.head e) =
        η₂ ((M.restrictSubgraph hB).orient.head e₂) :=
      (hη_right _ (hh ▸ ((M.restrictSubgraph hB).orient.head e₂).2)).trans
        (congrArg η₂ (Subtype.ext hh))
    have hgain : (M.restrictSubgraph hU).gain e = (M.restrictSubgraph hB).gain e₂ := by
      rw [M.restrictSubgraph_gain, M.restrictSubgraph_gain]
    rw [hgain, hηt, hηh]
    exact hη₂ e₂

/-- If `H₁ ⊓ H₂` is connected and two `f`-potentials `η₁` on `H₁` and `η₂` on `H₂` agree at one
shared vertex `w ∈ V(H₁) ∩ V(H₂)`, then they agree on all of `V(H₁) ∩ V(H₂)`. -/
theorem potentials_agree_of_connected_inf {α β Γ Δ : Type*} [Group Γ] [Group Δ]
    (M : Graph.GainGraph α β Γ) (f : Γ →* Δ) {H₁ H₂ : Graph α β}
    (hA : H₁ ≤ M.graph) (hB : H₂ ≤ M.graph)
    (η₁ : V(H₁) → Δ) (η₂ : V(H₂) → Δ)
    (hη₁ : ∀ d : E(H₁), f ((M.restrictSubgraph hA).gain d) =
      η₁ ((M.restrictSubgraph hA).orient.tail d) *
        (η₁ ((M.restrictSubgraph hA).orient.head d))⁻¹)
    (hη₂ : ∀ d : E(H₂), f ((M.restrictSubgraph hB).gain d) =
      η₂ ((M.restrictSubgraph hB).orient.tail d) *
        (η₂ ((M.restrictSubgraph hB).orient.head d))⁻¹)
    (hconn : (H₁ ⊓ H₂).Connected)
    {w : α} (hwA : w ∈ V(H₁)) (hwB : w ∈ V(H₂)) (hw_eq : η₁ ⟨w, hwA⟩ = η₂ ⟨w, hwB⟩)
    (x : α) (hxA : x ∈ V(H₁)) (hxB : x ∈ V(H₂)) :
    η₁ ⟨x, hxA⟩ = η₂ ⟨x, hxB⟩ := by
  have hIA : H₁ ⊓ H₂ ≤ H₁ := inf_le_left
  have hIB : H₁ ⊓ H₂ ≤ H₂ := inf_le_right
  have hN : (M.restrictSubgraph hA).restrictSubgraph hIA =
      (M.restrictSubgraph hB).restrictSubgraph hIB := by
    rw [M.restrictSubgraph_restrictSubgraph hA hIA, M.restrictSubgraph_restrictSubgraph hB hIB]
  obtain ⟨p⟩ := (((M.restrictSubgraph hA).restrictSubgraph hIA).nonempty_serrePath_iff_reachable
    ⟨w, hwA, hwB⟩ ⟨x, hxA, hxB⟩).mpr (hconn.reachable ⟨hwA, hwB⟩ ⟨hxA, hxB⟩)
  have htr : ∀ {N₁ N₂ : Graph.GainGraph α β Γ} (hEq : N₁ = N₂) {a b : V(N₁.graph)}
      (pa : N₁.toSerreGraph.Path a b),
      ∃ pb : N₂.toSerreGraph.Path ⟨a.1, hEq ▸ a.2⟩ ⟨b.1, hEq ▸ b.2⟩,
        N₂.walkGain pb = N₁.walkGain pa := by
    rintro N₁ N₂ rfl a b pa
    exact ⟨pa, rfl⟩
  obtain ⟨q, hq⟩ := htr hN p
  have hgain_eq :
      (M.restrictSubgraph hB).walkGain ((M.restrictSubgraph hB).liftSerrePath hIB q) =
        (M.restrictSubgraph hA).walkGain ((M.restrictSubgraph hA).liftSerrePath hIA p) :=
    (((M.restrictSubgraph hB).walkGain_liftSerrePath hIB q).trans hq).trans
      ((M.restrictSubgraph hA).walkGain_liftSerrePath hIA p).symm
  have heqA := Graph.GainGraph.IsHomBalanced.potential_eq_of_path (M.restrictSubgraph hA) f η₁ hη₁
    ((M.restrictSubgraph hA).liftSerrePath hIA p)
  have heqB := Graph.GainGraph.IsHomBalanced.potential_eq_of_path (M.restrictSubgraph hB) f η₂ hη₂
    ((M.restrictSubgraph hB).liftSerrePath hIB q)
  change _ = η₁ ⟨w, hwA⟩ * (η₁ ⟨x, hxA⟩)⁻¹ at heqA
  change _ = η₂ ⟨w, hwB⟩ * (η₂ ⟨x, hxB⟩)⁻¹ at heqB
  have hcomb : η₁ ⟨w, hwA⟩ * (η₁ ⟨x, hxA⟩)⁻¹ = η₁ ⟨w, hwA⟩ * (η₂ ⟨x, hxB⟩)⁻¹ :=
    heqA.symm.trans ((congrArg f hgain_eq.symm).trans (heqB.trans (by rw [hw_eq])))
  exact inv_injective (mul_left_cancel hcomb)

private lemma eq_singleton_of_ncard_eq_one_of_mem {α : Type*} {S : Set α} {x : α}
    (h1 : S.ncard = 1) (hx : x ∈ S) : S = {x} := by
  obtain ⟨y, rfl⟩ := ncard_eq_one.mp h1
  rw [mem_singleton_iff.mp hx]

/-- Three-way potential gluing and edge counting when all pairwise intersections of `G₁₂, G₂₃, G₃₁`
have cardinality `1`: if `G₁₂, G₂₃ ≤ M.graph` are `(2, 3)`-tight and `G₃₁ ≤ M.graph` satisfies
`|E(G₃₁)| + l₃₁ = 2|V(G₃₁)|`, with normalized `f`-potentials agreeing at `v₁, v₂, v₃` (`v₁ ≠ v₃`),
then `(G₁₂ ∪ G₂₃) ∪ G₃₁` avoids `v₀`, satisfies `|E| + l₃₁ = 2|V|`, and carries a glued
`f`-potential with the same values at `v₁, v₂, v₃`. -/
theorem glue_three_potentials_of_singleton_inter {α β Γ Δ : Type*} [Group Γ] [Group Δ]
    (M : Graph.GainGraph α β Γ) (f : Γ →* Δ)
    (hVfinM : V(M.graph).Finite) (hEfinM : E(M.graph).Finite)
    {G₁₂ G₂₃ G₃₁ : Graph α β} {v₀ v₁ v₂ v₃ : α} (hne13 : v₁ ≠ v₃)
    (hG₁₂ : G₁₂ ≤ M.graph) (hG₂₃ : G₂₃ ≤ M.graph) (hG₃₁ : G₃₁ ≤ M.graph)
    (hv₀₁₂ : v₀ ∉ V(G₁₂)) (hv₀₂₃ : v₀ ∉ V(G₂₃)) (hv₀₃₁ : v₀ ∉ V(G₃₁))
    (hv₁_12 : v₁ ∈ V(G₁₂)) (hv₂_12 : v₂ ∈ V(G₁₂))
    (hv₂_23 : v₂ ∈ V(G₂₃)) (hv₃_23 : v₃ ∈ V(G₂₃))
    (hv₃_31 : v₃ ∈ V(G₃₁)) (hv₁_31 : v₁ ∈ V(G₃₁))
    (ht₁₂ : G₁₂.IsKLTight 2 3) (ht₂₃ : G₂₃.IsKLTight 2 3)
    {l₃₁ : ℕ} (hc₃₁ : E(G₃₁).ncard + l₃₁ = 2 * V(G₃₁).ncard)
    (hi12_23 : (V(G₁₂) ∩ V(G₂₃)).ncard = 1)
    (hi23_31 : (V(G₂₃) ∩ V(G₃₁)).ncard = 1)
    (hi31_12 : (V(G₃₁) ∩ V(G₁₂)).ncard = 1)
    {c₁ c₂ c₃ : Δ}
    (η₁₂ : V(G₁₂) → Δ) (η₂₃ : V(G₂₃) → Δ) (η₃₁ : V(G₃₁) → Δ)
    (hη₁₂ : ∀ d : E(G₁₂), f ((M.restrictSubgraph hG₁₂).gain d) =
      η₁₂ ((M.restrictSubgraph hG₁₂).orient.tail d) *
        (η₁₂ ((M.restrictSubgraph hG₁₂).orient.head d))⁻¹)
    (hη₂₃ : ∀ d : E(G₂₃), f ((M.restrictSubgraph hG₂₃).gain d) =
      η₂₃ ((M.restrictSubgraph hG₂₃).orient.tail d) *
        (η₂₃ ((M.restrictSubgraph hG₂₃).orient.head d))⁻¹)
    (hη₃₁ : ∀ d : E(G₃₁), f ((M.restrictSubgraph hG₃₁).gain d) =
      η₃₁ ((M.restrictSubgraph hG₃₁).orient.tail d) *
        (η₃₁ ((M.restrictSubgraph hG₃₁).orient.head d))⁻¹)
    (hη₁_12 : η₁₂ ⟨v₁, hv₁_12⟩ = c₁) (hη₂_12 : η₁₂ ⟨v₂, hv₂_12⟩ = c₂)
    (hη₂_23 : η₂₃ ⟨v₂, hv₂_23⟩ = c₂) (hη₃_23 : η₂₃ ⟨v₃, hv₃_23⟩ = c₃)
    (hη₃_31 : η₃₁ ⟨v₃, hv₃_31⟩ = c₃) (hη₁_31 : η₃₁ ⟨v₁, hv₁_31⟩ = c₁) :
    let hU₁₂ : (Graph.Compatible.of_le_le hG₁₂ hG₂₃).union ≤ M.graph :=
      Graph.IsSubgraph.union_le hG₁₂ hG₂₃
    let U := (Graph.Compatible.of_le_le hU₁₂ hG₃₁).union
    let hU : U ≤ M.graph := Graph.IsSubgraph.union_le hU₁₂ hG₃₁
    ∃ (hv₁U : v₁ ∈ V(U)) (hv₂U : v₂ ∈ V(U)) (hv₃U : v₃ ∈ V(U)) (ηU : V(U) → Δ),
      v₀ ∉ V(U) ∧
      E(U).ncard + l₃₁ = 2 * V(U).ncard ∧
      (∀ d : E(U), f ((M.restrictSubgraph hU).gain d) =
        ηU ((M.restrictSubgraph hU).orient.tail d) *
          (ηU ((M.restrictSubgraph hU).orient.head d))⁻¹) ∧
      ηU ⟨v₁, hv₁U⟩ = c₁ ∧ ηU ⟨v₂, hv₂U⟩ = c₂ ∧ ηU ⟨v₃, hv₃U⟩ = c₃ := by
  intro hU₁₂ U hU
  let U₁₂ := (Graph.Compatible.of_le_le hG₁₂ hG₂₃).union
  have hset12_23 : V(G₁₂) ∩ V(G₂₃) = {v₂} :=
    eq_singleton_of_ncard_eq_one_of_mem hi12_23 ⟨hv₂_12, hv₂_23⟩
  have hset23_31 : V(G₂₃) ∩ V(G₃₁) = {v₃} :=
    eq_singleton_of_ncard_eq_one_of_mem hi23_31 ⟨hv₃_23, hv₃_31⟩
  have hset12_31 : V(G₁₂) ∩ V(G₃₁) = {v₁} := by
    rw [inter_comm]
    exact eq_singleton_of_ncard_eq_one_of_mem hi31_12 ⟨hv₁_31, hv₁_12⟩
  obtain ⟨ηU₁₂, hηU₁₂, hleft₁₂, hright₁₂⟩ := glue_potentials_union M f hG₁₂ hG₂₃ η₁₂ η₂₃
    hη₁₂ hη₂₃ fun x hx₁₂ hx₂₃ ↦ by
      have hx : x = v₂ := mem_singleton_iff.mp (hset12_23 ▸ ⟨hx₁₂, hx₂₃⟩)
      subst hx
      exact hη₂_12.trans hη₂_23.symm
  have hvU₁₂ := (Graph.Compatible.of_le_le hG₁₂ hG₂₃).vertexSet_union
  have hagree_U₁₂_31 : ∀ (x : α) (hxU : x ∈ V(U₁₂)) (hx₃₁ : x ∈ V(G₃₁)),
      ηU₁₂ ⟨x, hxU⟩ = η₃₁ ⟨x, hx₃₁⟩ := fun x hxU hx₃₁ ↦ by
    have hx_or : x ∈ V(G₁₂) ∨ x ∈ V(G₂₃) := by
      change x ∈ V((Graph.Compatible.of_le_le hG₁₂ hG₂₃).union) at hxU
      rwa [hvU₁₂, mem_union] at hxU
    rcases hx_or with hx₁₂ | hx₂₃
    · have hx : x = v₁ := mem_singleton_iff.mp (hset12_31 ▸ ⟨hx₁₂, hx₃₁⟩)
      subst hx
      exact (hleft₁₂ _ hv₁_12).trans (hη₁_12.trans hη₁_31.symm)
    · have hx : x = v₃ := mem_singleton_iff.mp (hset23_31 ▸ ⟨hx₂₃, hx₃₁⟩)
      subst hx
      exact (hright₁₂ _ hv₃_23).trans (hη₃_23.trans hη₃_31.symm)
  obtain ⟨ηU, hηU, hleftU, _⟩ := glue_potentials_union M f hU₁₂ hG₃₁ ηU₁₂ η₃₁
    hηU₁₂ hη₃₁ hagree_U₁₂_31
  have hvU := (Graph.Compatible.of_le_le hU₁₂ hG₃₁).vertexSet_union
  have hv₁U₁₂ : v₁ ∈ V(U₁₂) := by rw [hvU₁₂]; exact Or.inl hv₁_12
  have hv₂U₁₂ : v₂ ∈ V(U₁₂) := by rw [hvU₁₂]; exact Or.inl hv₂_12
  have hv₃U₁₂ : v₃ ∈ V(U₁₂) := by rw [hvU₁₂]; exact Or.inr hv₃_23
  have hv₁U : v₁ ∈ V(U) := by rw [hvU]; exact Or.inl hv₁U₁₂
  have hv₂U : v₂ ∈ V(U) := by rw [hvU]; exact Or.inl hv₂U₁₂
  have hv₃U : v₃ ∈ V(U) := by rw [hvU]; exact Or.inl hv₃U₁₂
  have hv₀U : v₀ ∉ V(U) := by
    rw [hvU, hvU₁₂]
    simp [hv₀₁₂, hv₀₂₃, hv₀₃₁]
  have hE12_23 : E(G₁₂ ⊓ G₂₃) = ∅ :=
    (ht₁₂.isKLSparse.mono_le inf_le_left).edgeSet_eq_empty_of_ncard_vertexSet_eq_one (by omega)
      (by rw [Graph.vertexSet_inf, hi12_23])
  have hE12_31 : E(G₁₂ ⊓ G₃₁) = ∅ :=
    (ht₁₂.isKLSparse.mono_le inf_le_left).edgeSet_eq_empty_of_ncard_vertexSet_eq_one (by omega)
      (by rw [Graph.vertexSet_inf, hset12_31, ncard_singleton])
  have hE23_31 : E(G₂₃ ⊓ G₃₁) = ∅ :=
    (ht₂₃.isKLSparse.mono_le inf_le_left).edgeSet_eq_empty_of_ncard_vertexSet_eq_one (by omega)
      (by rw [Graph.vertexSet_inf, hi23_31])
  have hcnt₁₂ := ncard_edgeSet_union_add_inter_of_two_mul_sub hG₁₂ hG₂₃
    (hVfinM.subset hG₁₂.vertexSet_mono) (hVfinM.subset hG₂₃.vertexSet_mono)
    (hEfinM.subset hG₁₂.edgeSet_mono) (hEfinM.subset hG₂₃.edgeSet_mono)
    ht₁₂.ncard_edgeSet_add_eq ht₂₃.ncard_edgeSet_add_eq
  change E(U₁₂).ncard + E(G₁₂ ⊓ G₂₃).ncard + 3 + 3 =
    2 * V(U₁₂).ncard + 2 * V(G₁₂ ⊓ G₂₃).ncard at hcnt₁₂
  rw [hE12_23, ncard_empty, Graph.vertexSet_inf, hi12_23] at hcnt₁₂
  have hcU₁₂ : E(U₁₂).ncard + 4 = 2 * V(U₁₂).ncard := by omega
  have hcntU := ncard_edgeSet_union_add_inter_of_two_mul_sub hU₁₂ hG₃₁
    (hVfinM.subset hU₁₂.vertexSet_mono) (hVfinM.subset hG₃₁.vertexSet_mono)
    (hEfinM.subset hU₁₂.edgeSet_mono) (hEfinM.subset hG₃₁.edgeSet_mono)
    hcU₁₂ hc₃₁
  change E(U).ncard + E(U₁₂ ⊓ G₃₁).ncard + 4 + l₃₁ =
    2 * V(U).ncard + 2 * V(U₁₂ ⊓ G₃₁).ncard at hcntU
  have hEU_inf : E(U₁₂ ⊓ G₃₁) = ∅ := by
    rw [(Graph.Compatible.of_le_le hU₁₂ hG₃₁).edgeSet_inf,
      (Graph.Compatible.of_le_le hG₁₂ hG₂₃).edgeSet_union, union_inter_distrib_right,
      ← (Graph.Compatible.of_le_le hG₁₂ hG₃₁).edgeSet_inf,
      ← (Graph.Compatible.of_le_le hG₂₃ hG₃₁).edgeSet_inf, hE12_31, hE23_31, union_empty]
  have hVU_inf : V(U₁₂ ⊓ G₃₁).ncard = 2 := by
    rw [Graph.vertexSet_inf, hvU₁₂, union_inter_distrib_right, hset12_31, hset23_31,
      singleton_union, ncard_pair hne13]
  rw [hEU_inf, ncard_empty, hVU_inf] at hcntU
  refine ⟨hv₁U, hv₂U, hv₃U, ηU, hv₀U, by omega, hηU, ?_, ?_, ?_⟩
  · exact (hleftU _ hv₁U₁₂).trans ((hleft₁₂ _ hv₁_12).trans hη₁_12)
  · exact (hleftU _ hv₂U₁₂).trans ((hleft₁₂ _ hv₂_12).trans hη₂_12)
  · exact (hleftU _ hv₃U₁₂).trans ((hright₁₂ _ hv₃_23).trans hη₃_23)

end UnionGainAndPotentials

/-! ### Sparsity of unions of `(2, 3)`-sparse multigraphs and walk separation -/

section SparsePairUnions

/-- If `G_A` and `G_B` are compatible `(2, 3)`-sparse multigraphs with `|V_A ∩ V_B| = 1`, then
`G_A ∪ G_B` is `(2, 3)`-sparse. -/
theorem isKLSparse_two_three_union_of_inter_eq_one {α β : Type*} {G_A G_B : Graph α β}
    (h : G_A.Compatible G_B) (hGA : G_A.IsKLSparse 2 3) (hGB : G_B.IsKLSparse 2 3)
    (hinter : (V(G_A) ∩ V(G_B)).ncard = 1) :
    h.union.IsKLSparse 2 3 :=
  Graph.isKLSparse_two_three_union_of_ncard_inter_eq_one h hGA hGB hinter

/-- If `G_A` and `G_B` are compatible `(2, 3)`-sparse multigraphs with `|V_A ∩ V_B| = 2` and
`E(G_A ⊓ G_B) = ∅`, then `G_A ∪ G_B` is `(2, 2)`-sparse. -/
theorem isKLSparse_two_two_union_of_inter_eq_two {α β : Type*} {G_A G_B : Graph α β}
    (h : G_A.Compatible G_B) (hGA : G_A.IsKLSparse 2 3) (hGB : G_B.IsKLSparse 2 3)
    (hinterV : (V(G_A) ∩ V(G_B)).ncard = 2) (hinterE : E(G_A ⊓ G_B) = ∅) :
    h.union.IsKLSparse 2 2 :=
  Graph.isKLSparse_two_two_union_of_ncard_inter_eq_two h hGA hGB hinterV hinterE

/-- Any walk in a subgraph `H ≤ G_A ∪ G_B` starting in `V(G_A)` and ending in `V(G_B)` visits at
least one vertex of `V(H)` belonging to `V(G_A) ∩ V(G_B)`. -/
theorem exists_mem_inter_of_walk_le_union {α β : Type*} {G_A G_B H : Graph α β}
    (h : G_A.Compatible G_B) (hH : H ≤ h.union) {x y : α} (p : H.Walk x y)
    (hxH : x ∈ V(H)) (hxA : x ∈ V(G_A)) (hyB : y ∈ V(G_B)) :
    ∃ z ∈ V(H), z ∈ V(G_A) ∧ z ∈ V(G_B) := by
  induction p with
  | @nil u => exact ⟨u, hxH, hxA, hyB⟩
  | @cons u w _ e hl p ih =>
    rcases h.union_isLink.mp (hl.mono hH) with hlA | hlB
    · exact ih hl.right_mem hlA.right_mem hyB
    · exact ⟨u, hxH, hxA, hlB.left_mem⟩

end SparsePairUnions

end Papers.arxiv_2502_14392
