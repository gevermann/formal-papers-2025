module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Elvin, Hajrudin Fejzić, and
   Youngsu Kim, "On Wegner's 8-Coloring Theorem for Planar Graphs of Maximum Degree Three",
   arXiv:2511.09391v1 (wegner2025.tex), https://arxiv.org/abs/2511.09391.
   Original paper copyright (c) 2025 Gabriel Elvin, Hajrudin Fejzić, and Youngsu Kim, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2511_09391.Basic

import Papers.arxiv_2511_09391.CycleReduction

/-!
# 4-Cycle and 5-Cycle Reductions and Distance-2 8-Coloring Extensions

Formalizes Section 2 (*The 4-Cycle case*, `\label{4-cycle}`) and Section 3 (*The 5-Cycle case*,
`\label{5-cycle}`) of Elvin, Fejzić, and Kim (`arXiv:2511.09391v1`, `wegner2025.tex`).

Deleting an induced `4`-cycle or `5`-cycle `x` from a finite subcubic topologically planar graph `G`
and adding the diagonal chord `y 0 y 2` (or `y 0 y 3`) between external neighbors `y` preserves both
topological planarity and maximum degree at most `3`, and any `8`-coloring of the square of the
reduced graph extends to an `8`-coloring of `G.graphPower 2`.

## Main declarations

* `Papers.arxiv_2511_09391.fourCycleReducedGraph`,
  `Papers.arxiv_2511_09391.isTopologicallyPlanar_fourCycleReducedGraph`,
  `Papers.arxiv_2511_09391.ncard_neighborSet_fourCycleReducedGraph_le_three`,
  `Papers.arxiv_2511_09391.colorable_eight_of_fourCycleReducedGraph`: `4`-cycle reduced graph
  `(G - range x) + y_0 y_2` and recoloring extension.
* `Papers.arxiv_2511_09391.fiveCycleReducedGraph`,
  `Papers.arxiv_2511_09391.isTopologicallyPlanar_fiveCycleReducedGraph`,
  `Papers.arxiv_2511_09391.ncard_neighborSet_fiveCycleReducedGraph_le_three`,
  `Papers.arxiv_2511_09391.colorable_eight_of_fiveCycleReducedGraph`: `5`-cycle reduced graph
  `(G - range x) + y_0 y_3` and recoloring extension.

## Source correspondence

* `wegner2025.tex` (`arXiv:2511.09391v1`), Section 2 (*The 4-Cycle case*, `\label{4-cycle}`,
  lines 268–339): `fourCycleReducedGraph`, `fourCycleReducedGraph_def`,
  `fourCycleReducedGraph_adj`, `isTopologicallyPlanar_fourCycleReducedGraph`,
  `ncard_neighborSet_fourCycleReducedGraph_le_three`, `colorable_eight_of_fourCycleReducedGraph`.
* `wegner2025.tex` (`arXiv:2511.09391v1`), Section 3 (*The 5-Cycle case*, `\label{5-cycle}`,
  lines 340–361): `fiveCycleReducedGraph`, `fiveCycleReducedGraph_def`,
  `fiveCycleReducedGraph_adj`, `isTopologicallyPlanar_fiveCycleReducedGraph`,
  `ncard_neighborSet_fiveCycleReducedGraph_le_three`, `colorable_eight_of_fiveCycleReducedGraph`.
-/

public section

namespace Papers.arxiv_2511_09391

open Function Set SimpleGraph

/-! ### 1. The 4-Cycle Reduction and Recoloring Extension -/

section FourCycle

/-- Given a simple graph `G` on `V`, a 4-tuple `x : Fin 4 → V`, and external vertices
`y : Fin 4 → V` with `y 0 ∉ Set.range x` and `y 2 ∉ Set.range x`, the 4-cycle reduced graph
deletes `Set.range x` from `G` and adds the single chord between `y 0` and `y 2`. -/
def fourCycleReducedGraph {V : Type*} (G : SimpleGraph V) (x y : Fin 4 → V)
    (hy0 : y 0 ∉ Set.range x) (hy2 : y 2 ∉ Set.range x) :
    SimpleGraph ({v : V | v ∉ Set.range x} : Set V) :=
  G.induce {v : V | v ∉ Set.range x} ⊔ SimpleGraph.fromEdgeSet {s(⟨y 0, hy0⟩, ⟨y 2, hy2⟩)}

/-- Definitional unfolding of `fourCycleReducedGraph`. -/
theorem fourCycleReducedGraph_def {V : Type*} (G : SimpleGraph V) (x y : Fin 4 → V)
    (hy0 : y 0 ∉ Set.range x) (hy2 : y 2 ∉ Set.range x) :
    fourCycleReducedGraph G x y hy0 hy2 =
      G.induce {v : V | v ∉ Set.range x} ⊔ SimpleGraph.fromEdgeSet {s(⟨y 0, hy0⟩, ⟨y 2, hy2⟩)} := by
  rfl

/-- Adjacency characterization in `fourCycleReducedGraph`. -/
@[simp, grind =]
theorem fourCycleReducedGraph_adj {V : Type*} {G : SimpleGraph V} {x y : Fin 4 → V}
    {hy0 : y 0 ∉ Set.range x} {hy2 : y 2 ∉ Set.range x}
    {u v : ({v : V | v ∉ Set.range x} : Set V)} :
    (fourCycleReducedGraph G x y hy0 hy2).Adj u v ↔
      G.Adj u.1 v.1 ∨ s(u.1, v.1) = s(y 0, y 2) ∧ u ≠ v := by
  rw [fourCycleReducedGraph_def, sup_adj, induce_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
  refine or_congr_right (and_congr_left fun _ ↦ ?_); simp only [Sym2.eq_iff, Subtype.ext_iff]

/-- Deleting an induced 4-cycle `x` from a topologically planar graph `G` and adding the chord
`s(y 0, y 2)` between opposite external neighbors preserves topological planarity by routing the
new chord along the deleted path `y 0 - x 0 - x 3 - x 2 - y 2`. -/
theorem isTopologicallyPlanar_fourCycleReducedGraph {V : Type*} {G : SimpleGraph V}
    {x y : Fin 4 → V} {hy0 : y 0 ∉ Set.range x} {hy2 : y 2 ∉ Set.range x}
    (hplan : G.IsTopologicallyPlanar) (hx_inj : Function.Injective x)
    (hx_adj : ∀ i j : Fin 4, G.Adj (x i) (x j) ↔ j = i + 1 ∨ i = j + 1)
    (hy_adj : ∀ i : Fin 4, G.Adj (x i) (y i)) :
    (fourCycleReducedGraph G x y hy0 hy2).IsTopologicallyPlanar :=
  isTopologicallyPlanar_induce_sup_edge hy0 hy2 hplan fun hy02 ↦
    exists_four_edge_path hy0 hy2 hy02 ⟨0, rfl⟩ ⟨3, rfl⟩ ⟨2, rfl⟩
      (hx_inj.ne (by decide)) (hx_inj.ne (by decide)) (hx_inj.ne (by decide))
      (hy_adj 0).symm ((hx_adj 0 3).mpr (Or.inr rfl)) ((hx_adj 3 2).mpr (Or.inr rfl)) (hy_adj 2)

/-- Every vertex of `fourCycleReducedGraph` on a finite subcubic graph `G` has open neighborhood
cardinality at most `3`. -/
theorem ncard_neighborSet_fourCycleReducedGraph_le_three {V : Type*} [Finite V]
    {G : SimpleGraph V} {x y : Fin 4 → V} {hy0 : y 0 ∉ Set.range x} {hy2 : y 2 ∉ Set.range x}
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3) (hy_adj : ∀ i : Fin 4, G.Adj (x i) (y i))
    (u : ({v : V | v ∉ Set.range x} : Set V)) :
    ((fourCycleReducedGraph G x y hy0 hy2).neighborSet u).ncard ≤ 3 :=
  ncard_neighborSet_induce_sup_edge_le_three hy0 hy2 ⟨0, rfl⟩ ⟨2, rfl⟩ (hy_adj 0) (hy_adj 2) hdeg u

private lemma colorable_eight_of_fourCycle_wlog {V : Type*} [Finite V] {G : SimpleGraph V}
    {x y : Fin 4 → V} (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3) (hx_inj : Function.Injective x)
    (hx_adj : ∀ i j : Fin 4, G.Adj (x i) (x j) ↔ j = i + 1 ∨ i = j + 1)
    (hy_inj : Function.Injective y) (hy_disj : ∀ i j : Fin 4, y i ≠ x j)
    (hy_adj : ∀ i : Fin 4, G.Adj (x i) (y i)) {c₀ : V → Fin 8}
    (hc₀ : IsPartialDist2Coloring G {v : V | v ∉ Set.range x} c₀) (h02 : c₀ (y 0) ≠ c₀ (y 2))
    (hz0 : ∀ z ∉ Set.range x, G.Adj (y 0) z → c₀ z ≠ c₀ (y 2)) (h23 : c₀ (y 2) ≠ c₀ (y 3)) :
    (G.graphPower 2).Colorable 8 := by
  classical
  cases nonempty_fintype V
  let U₀ : Set V := {v : V | v ∉ Set.range x ∧ v ≠ y 1}
  obtain ⟨c₂, hc₂_ins, hc₂_on_U₀, hc₂_x0⟩ := exists_step12_cycle (U₀ := U₀) (k := 2)
    (by decide) (by decide) (by decide) hdeg hx_inj hx_adj hy_disj hy_adj (fun _ h ↦ h)
    (hc₀.mono fun _ hv ↦ hv.1) h02 h23 hz0
  let S : Set V := ({x 1, x 2, x 3}ᶜ : Set V)
  have hS_eq : insert (y 1) (insert (x 0) U₀) = S := by
    ext v; by_cases hv : v ∈ Set.range x
    · rcases hv with ⟨j, rfl⟩
      fin_cases j <;> simp [U₀, S, Set.mem_range, hx_inj.eq_iff, fun i k ↦ (hy_disj i k).symm]
    · have hv1 : ∀ j, x j ≠ v := fun j h ↦ hv ⟨j, h⟩
      have hv2 : ∀ j, v ≠ x j := fun j h ↦ hv ⟨j, h.symm⟩
      by_cases hy1 : v = y 1; · simp [S, hy1, hy_disj]
      simp [U₀, S, hy1, hv1, hv2]
  have hc₂ : IsPartialDist2Coloring G S c₂ := by rwa [← hS_eq]
  have hc₂_02 : c₂ (x 0) = c₂ (y 2) := hc₂_x0.trans
    (hc₂_on_U₀ (y 2) ⟨fun ⟨j, hj⟩ ↦ hy_disj 2 j hj.symm, hy_inj.ne (by decide)⟩).symm
  have hN := neighborSet_cycle_eq (by decide : ∀ i : Fin 4, i - 1 ≠ i + 1)
    hdeg hx_inj hx_adj hy_disj hy_adj
  let T₁ : Finset V := ((G.graphPower 2).neighborSet (x 1) ∩ S).toFinset
  let T₂ : Finset V := ((G.graphPower 2).neighborSet (x 2) ∩ S).toFinset
  let B₃ : Finset V := {y 3, y 2, y 0} ∪ (G.neighborSet (y 3) \ {x 3}).toFinset
  have hT₁_le7 : T₁.card ≤ 7 := card_toFinset_inter_le_seven hdeg
    (graphPower_two_adj_of_adj ((hx_adj 1 2).mpr (Or.inl rfl)))
    (graphPower_two_adj_of_adj_adj (hx_inj.ne (by decide))
      ((hx_adj 1 0).mpr (Or.inr rfl)) ((hx_adj 0 3).mpr (Or.inr rfl)))
    (hx_inj.ne (by decide)) (by simp [S]) (by simp [S])
  have hT₂_le7 : T₂.card ≤ 7 := card_toFinset_inter_le_seven hdeg
    (graphPower_two_adj_of_adj ((hx_adj 2 1).mpr (Or.inr rfl)))
    (graphPower_two_adj_of_adj ((hx_adj 2 3).mpr (Or.inl rfl)))
    (hx_inj.ne (by decide)) (by simp [S]) (by simp [S])
  have hx0_T₂ : x 0 ∈ T₂ := Set.mem_toFinset.mpr ⟨graphPower_two_adj_of_adj_adj
    (hx_inj.ne (by decide)) ((hx_adj 2 1).mpr (Or.inr rfl)) ((hx_adj 1 0).mpr (Or.inr rfl)),
    by simp [S, hx_inj.eq_iff]⟩
  have hy2_T₂ : y 2 ∈ T₂ := Set.mem_toFinset.mpr ⟨graphPower_two_adj_of_adj (hy_adj 2),
    by simp [S, hy_disj 2 1, hy_disj 2 2, hy_disj 2 3]⟩
  have hB₃_le5 : B₃.card ≤ 5 := by
    have ha := Finset.card_insert_le (y 3) ({y 2, y 0} : Finset V)
    have hb := Finset.card_insert_le (y 2) ({y 0} : Finset V)
    simp only [Finset.card_singleton] at hb
    have h2 : (G.neighborSet (y 3) \ {x 3}).toFinset.card ≤ 2 := by
      rw [← Set.ncard_eq_toFinset_card']
      exact ncard_neighborSet_sdiff_singleton_le_two hdeg (hy_adj 3).symm
    exact (Finset.card_union_le _ _).trans (by omega)
  refine hc₂.colorable_of_compl_triple
    (hx_inj.ne (by decide)) (hx_inj.ne (by decide)) (hx_inj.ne (by decide))
    (F₁ := T₁.image c₂) (F₂ := T₂.image c₂) (F₃ := B₃.image c₂)
    (fun v hv hadj ↦ Finset.mem_image.mpr ⟨v, Set.mem_toFinset.mpr ⟨hadj, hv⟩, rfl⟩)
    (fun v hv hadj ↦ Finset.mem_image.mpr ⟨v, Set.mem_toFinset.mpr ⟨hadj, hv⟩, rfl⟩) ?_
    (Finset.card_image_le.trans hT₁_le7)
    (card_image_le_six_of_eq hT₂_le7 hx0_T₂ hy2_T₂ (hy_disj 2 0).symm hc₂_02)
    (Finset.card_image_le.trans hB₃_le5)
  intro v hv hadj
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
  obtain ⟨hne3, h1 | ⟨z, hxz, hzv⟩⟩ := adj_or_exists_adj_adj_of_graphPower_two_adj hadj
  · have hv_mem : v ∈ G.neighborSet (x 3) := h1; rw [hN 3] at hv_mem
    rcases hv_mem with rfl | rfl | rfl
    · exact (hv.2.1 rfl).elim
    · exact Finset.mem_image.mpr ⟨y 2, by simp [B₃], hc₂_02.symm⟩
    · exact Finset.mem_image.mpr ⟨y 3, by simp [B₃], rfl⟩
  · have hz_mem : z ∈ G.neighborSet (x 3) := hxz; rw [hN 3] at hz_mem
    rcases hz_mem with rfl | rfl | rfl
    · have hv_mem : v ∈ G.neighborSet (x (3 - 1)) := hzv
      rw [show (3 - 1 : Fin 4) = 2 by decide, hN 2] at hv_mem
      exact hv_mem.elim (fun h ↦ (hv.1 h).elim) fun h ↦ h.elim (fun h' ↦ (hv.2.2 h').elim)
        fun h' ↦ Finset.mem_image.mpr ⟨y 2, by simp [B₃], h' ▸ rfl⟩
    · have hv_mem : v ∈ G.neighborSet (x (3 + 1)) := hzv
      rw [show (3 + 1 : Fin 4) = 0 by decide, hN 0] at hv_mem
      exact hv_mem.elim (fun h ↦ (hv.2.2 h).elim) fun h ↦ h.elim (fun h' ↦ (hv.1 h').elim)
        fun h' ↦ Finset.mem_image.mpr ⟨y 0, by simp [B₃], h' ▸ rfl⟩
    · exact Finset.mem_image.mpr ⟨v,
        Finset.mem_union_right _ (Set.mem_toFinset.mpr ⟨hzv, hne3.symm⟩), rfl⟩

/-- **4-Cycle Distance-2 Recoloring Extension**: if `G` is a finite subcubic simple graph with an
induced 4-cycle `x` and pairwise distinct external neighbors `y` disjoint from `Set.range x` such
that `¬ G.Adj (y 0) (y 2)`, then any 8-coloring of the distance-2 power of
`fourCycleReducedGraph G x y ...` extends to an 8-coloring of `G.graphPower 2`. -/
theorem colorable_eight_of_fourCycleReducedGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    {x y : Fin 4 → V} (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3)
    (hx_inj : Function.Injective x)
    (hx_adj : ∀ i j : Fin 4, G.Adj (x i) (x j) ↔ j = i + 1 ∨ i = j + 1)
    (hy_inj : Function.Injective y) (hy_disj : ∀ i j : Fin 4, y i ≠ x j)
    (hy_adj : ∀ i : Fin 4, G.Adj (x i) (y i)) (hnadj02 : ¬ G.Adj (y 0) (y 2)) :
    ((fourCycleReducedGraph G x y (fun ⟨j, hj⟩ ↦ hy_disj 0 j hj.symm)
      (fun ⟨j, hj⟩ ↦ hy_disj 2 j hj.symm)).graphPower 2).Colorable 8 →
      (G.graphPower 2).Colorable 8 := by
  intro hcol
  obtain ⟨c₀, hc₀, h02, hz0, hz2⟩ := exists_partialDist2Coloring_of_induce_sup_edge
    (by decide : ∀ i : Fin 4, i - 1 ≠ i + 1) hdeg hx_inj hx_adj hy_disj hy_adj
    (fun ⟨j, hj⟩ ↦ hy_disj 0 j hj.symm) (fun ⟨j, hj⟩ ↦ hy_disj 2 j hj.symm)
    (hy_inj.ne (by decide)) hnadj02 hcol
  by_cases h23 : c₀ (y 2) ≠ c₀ (y 3)
  · exact colorable_eight_of_fourCycle_wlog hdeg hx_inj hx_adj hy_inj hy_disj hy_adj hc₀ h02 hz0 h23
  · push Not at h23
    let τ : Fin 4 ≃ Fin 4 := Equiv.swap 0 2
    have hrng : Set.range (x ∘ τ) = Set.range x := range_comp_equiv τ x
    have hx'_adj : ∀ i j : Fin 4, G.Adj ((x ∘ τ) i) ((x ∘ τ) j) ↔ j = i + 1 ∨ i = j + 1 := by
      intro i j; rw [Function.comp_apply, Function.comp_apply, hx_adj]; revert i j; decide
    exact colorable_eight_of_fourCycle_wlog hdeg (hx_inj.comp τ.injective) hx'_adj
      (hy_inj.comp τ.injective) (fun i j ↦ hy_disj (τ i) (τ j)) (fun i ↦ hy_adj (τ i))
      (hrng.symm ▸ hc₀) h02.symm (fun z hz hadj ↦ hz2 z (hrng ▸ hz) hadj)
      (fun h03 ↦ h02 (h03.trans h23.symm))

end FourCycle

/-! ### 2. The 5-Cycle Reduction and Recoloring Extension -/

section FiveCycle

/-- Given a simple graph `G` on `V`, a 5-tuple `x : Fin 5 → V`, and external vertices
`y : Fin 5 → V` with `y 0 ∉ Set.range x` and `y 3 ∉ Set.range x`, the 5-cycle reduced graph
deletes `Set.range x` from `G` and adds the single chord between `y 0` and `y 3`. -/
def fiveCycleReducedGraph {V : Type*} (G : SimpleGraph V) (x y : Fin 5 → V)
    (hy0 : y 0 ∉ Set.range x) (hy3 : y 3 ∉ Set.range x) :
    SimpleGraph ({v : V | v ∉ Set.range x} : Set V) :=
  G.induce {v : V | v ∉ Set.range x} ⊔ SimpleGraph.fromEdgeSet {s(⟨y 0, hy0⟩, ⟨y 3, hy3⟩)}

/-- Definitional unfolding of `fiveCycleReducedGraph`. -/
theorem fiveCycleReducedGraph_def {V : Type*} (G : SimpleGraph V) (x y : Fin 5 → V)
    (hy0 : y 0 ∉ Set.range x) (hy3 : y 3 ∉ Set.range x) :
    fiveCycleReducedGraph G x y hy0 hy3 =
      G.induce {v : V | v ∉ Set.range x} ⊔ SimpleGraph.fromEdgeSet {s(⟨y 0, hy0⟩, ⟨y 3, hy3⟩)} := by
  rfl

/-- Adjacency characterization in `fiveCycleReducedGraph`. -/
@[simp, grind =]
theorem fiveCycleReducedGraph_adj {V : Type*} {G : SimpleGraph V} {x y : Fin 5 → V}
    {hy0 : y 0 ∉ Set.range x} {hy3 : y 3 ∉ Set.range x}
    {u v : ({v : V | v ∉ Set.range x} : Set V)} :
    (fiveCycleReducedGraph G x y hy0 hy3).Adj u v ↔
      G.Adj u.1 v.1 ∨ s(u.1, v.1) = s(y 0, y 3) ∧ u ≠ v := by
  rw [fiveCycleReducedGraph_def, sup_adj, induce_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
  refine or_congr_right (and_congr_left fun _ ↦ ?_); simp only [Sym2.eq_iff, Subtype.ext_iff]

/-- Deleting an induced 5-cycle `x` from a topologically planar graph `G` and adding the chord
`s(y 0, y 3)` between non-consecutive external neighbors preserves topological planarity by routing
the new chord along the deleted path `y 0 - x 0 - x 4 - x 3 - y 3`. -/
theorem isTopologicallyPlanar_fiveCycleReducedGraph {V : Type*} {G : SimpleGraph V}
    {x y : Fin 5 → V} {hy0 : y 0 ∉ Set.range x} {hy3 : y 3 ∉ Set.range x}
    (hplan : G.IsTopologicallyPlanar) (hx_inj : Function.Injective x)
    (hx_adj : ∀ i j : Fin 5, G.Adj (x i) (x j) ↔ j = i + 1 ∨ i = j + 1)
    (hy_adj : ∀ i : Fin 5, G.Adj (x i) (y i)) :
    (fiveCycleReducedGraph G x y hy0 hy3).IsTopologicallyPlanar :=
  isTopologicallyPlanar_induce_sup_edge hy0 hy3 hplan fun hy03 ↦
    exists_four_edge_path hy0 hy3 hy03 ⟨0, rfl⟩ ⟨4, rfl⟩ ⟨3, rfl⟩
      (hx_inj.ne (by decide)) (hx_inj.ne (by decide)) (hx_inj.ne (by decide))
      (hy_adj 0).symm ((hx_adj 0 4).mpr (Or.inr rfl)) ((hx_adj 4 3).mpr (Or.inr rfl)) (hy_adj 3)

/-- Every vertex of `fiveCycleReducedGraph` on a finite subcubic graph `G` has open neighborhood
cardinality at most `3`. -/
theorem ncard_neighborSet_fiveCycleReducedGraph_le_three {V : Type*} [Finite V]
    {G : SimpleGraph V} {x y : Fin 5 → V} {hy0 : y 0 ∉ Set.range x} {hy3 : y 3 ∉ Set.range x}
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3) (hy_adj : ∀ i : Fin 5, G.Adj (x i) (y i))
    (u : ({v : V | v ∉ Set.range x} : Set V)) :
    ((fiveCycleReducedGraph G x y hy0 hy3).neighborSet u).ncard ≤ 3 :=
  ncard_neighborSet_induce_sup_edge_le_three hy0 hy3 ⟨0, rfl⟩ ⟨3, rfl⟩ (hy_adj 0) (hy_adj 3) hdeg u

private lemma colorable_eight_of_fiveCycle_compl_triple {V : Type*} [Finite V] {G : SimpleGraph V}
    {x y : Fin 5 → V} (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3)
    (hx_inj : Function.Injective x)
    (hx_adj : ∀ i j : Fin 5, G.Adj (x i) (x j) ↔ j = i + 1 ∨ i = j + 1)
    (hy_inj : Function.Injective y) (hy_disj : ∀ i j : Fin 5, y i ≠ x j)
    (hy_adj : ∀ i : Fin 5, G.Adj (x i) (y i)) {c₄ : V → Fin 8}
    (hc₄ : IsPartialDist2Coloring G ({x 1, x 2, x 4}ᶜ : Set V) c₄)
    (hc₄_03 : c₄ (x 0) = c₄ (y 3))
    (hc₄_alt : c₄ (x 3) = c₄ (y 0) ∨ c₄ (y 0) = c₄ (y 4)) :
    (G.graphPower 2).Colorable 8 := by
  classical
  cases nonempty_fintype V
  let S : Set V := ({x 1, x 2, x 4}ᶜ : Set V)
  let T₁ : Finset V := ((G.graphPower 2).neighborSet (x 1) ∩ S).toFinset
  let T₂ : Finset V := ((G.graphPower 2).neighborSet (x 2) ∩ S).toFinset
  let T₃ : Finset V := ((G.graphPower 2).neighborSet (x 4) ∩ S).toFinset
  have hT₁_le7 : T₁.card ≤ 7 := card_toFinset_inter_le_seven hdeg
    (graphPower_two_adj_of_adj ((hx_adj 1 2).mpr (Or.inl rfl)))
    (graphPower_two_adj_of_adj_adj (hx_inj.ne (by decide))
      ((hx_adj 1 0).mpr (Or.inr rfl)) ((hx_adj 0 4).mpr (Or.inr rfl)))
    (hx_inj.ne (by decide)) (by simp [S]) (by simp [S])
  have hT₂_le7 : T₂.card ≤ 7 := card_toFinset_inter_le_seven hdeg
    (graphPower_two_adj_of_adj ((hx_adj 2 1).mpr (Or.inr rfl)))
    (graphPower_two_adj_of_adj_adj (hx_inj.ne (by decide))
      ((hx_adj 2 3).mpr (Or.inl rfl)) ((hx_adj 3 4).mpr (Or.inl rfl)))
    (hx_inj.ne (by decide)) (by simp [S]) (by simp [S])
  have hT₃_le7 : T₃.card ≤ 7 := card_toFinset_inter_le_seven hdeg
    (graphPower_two_adj_of_adj_adj (hx_inj.ne (by decide))
      ((hx_adj 4 0).mpr (Or.inl rfl)) ((hx_adj 0 1).mpr (Or.inl rfl)))
    (graphPower_two_adj_of_adj_adj (hx_inj.ne (by decide))
      ((hx_adj 4 3).mpr (Or.inr rfl)) ((hx_adj 3 2).mpr (Or.inr rfl)))
    (hx_inj.ne (by decide)) (by simp [S]) (by simp [S])
  have hx0_T₂ : x 0 ∈ T₂ := Set.mem_toFinset.mpr ⟨graphPower_two_adj_of_adj_adj
    (hx_inj.ne (by decide)) ((hx_adj 2 1).mpr (Or.inr rfl)) ((hx_adj 1 0).mpr (Or.inr rfl)),
    by simp [S, hx_inj.eq_iff]⟩
  have hy3_T₂ : y 3 ∈ T₂ := Set.mem_toFinset.mpr ⟨graphPower_two_adj_of_adj_adj
    (hy_disj 3 2).symm ((hx_adj 2 3).mpr (Or.inl rfl)) (hy_adj 3),
    by simp [S, hy_disj 3 1, hy_disj 3 2, hy_disj 3 4]⟩
  have hx0_T₃ : x 0 ∈ T₃ := Set.mem_toFinset.mpr
    ⟨graphPower_two_adj_of_adj ((hx_adj 4 0).mpr (Or.inl rfl)), by simp [S, hx_inj.eq_iff]⟩
  have hx3_T₃ : x 3 ∈ T₃ := Set.mem_toFinset.mpr
    ⟨graphPower_two_adj_of_adj ((hx_adj 4 3).mpr (Or.inr rfl)), by simp [S, hx_inj.eq_iff]⟩
  have hy0_T₃ : y 0 ∈ T₃ := Set.mem_toFinset.mpr ⟨graphPower_two_adj_of_adj_adj
    (hy_disj 0 4).symm ((hx_adj 4 0).mpr (Or.inl rfl)) (hy_adj 0),
    by simp [S, hy_disj 0 1, hy_disj 0 2, hy_disj 0 4]⟩
  have hy3_T₃ : y 3 ∈ T₃ := Set.mem_toFinset.mpr ⟨graphPower_two_adj_of_adj_adj
    (hy_disj 3 4).symm ((hx_adj 4 3).mpr (Or.inr rfl)) (hy_adj 3),
    by simp [S, hy_disj 3 1, hy_disj 3 2, hy_disj 3 4]⟩
  have hy4_T₃ : y 4 ∈ T₃ := Set.mem_toFinset.mpr
    ⟨graphPower_two_adj_of_adj (hy_adj 4), by simp [S, hy_disj 4 1, hy_disj 4 2, hy_disj 4 4]⟩
  have hF₃_le5 : (T₃.image c₄).card ≤ 5 := hc₄_alt.elim
    (card_image_le_five_of_two_eq hT₃_le7 hx0_T₃ hy3_T₃ hx3_T₃ hy0_T₃ (hx_inj.ne (by decide))
      (by simp [hy_disj 3 0, hy_disj 3 3]) (by simp [hy_disj 0 0, hy_disj 0 3]) hc₄_03)
    (card_image_le_five_of_two_eq hT₃_le7 hx0_T₃ hy3_T₃ hy0_T₃ hy4_T₃ (hy_disj 0 0).symm
      (by simp [hy_disj 3 0, hy_inj.eq_iff]) (by simp [hy_disj 4 0, hy_inj.eq_iff]) hc₄_03)
  exact hc₄.colorable_of_compl_triple
    (hx_inj.ne (by decide)) (hx_inj.ne (by decide)) (hx_inj.ne (by decide))
    (F₁ := T₁.image c₄) (F₂ := T₂.image c₄) (F₃ := T₃.image c₄)
    (fun v hv hadj ↦ Finset.mem_image.mpr ⟨v, Set.mem_toFinset.mpr ⟨hadj, hv⟩, rfl⟩)
    (fun v hv hadj ↦ Finset.mem_image.mpr ⟨v, Set.mem_toFinset.mpr ⟨hadj, hv⟩, rfl⟩)
    (fun v hv hadj ↦ Finset.mem_image.mpr ⟨v, Set.mem_toFinset.mpr ⟨hadj, hv⟩, rfl⟩)
    (Finset.card_image_le.trans hT₁_le7)
    (card_image_le_six_of_eq hT₂_le7 hx0_T₂ hy3_T₂ (hy_disj 3 0).symm hc₄_03) hF₃_le5

private lemma colorable_eight_of_fiveCycle_wlog {V : Type*} [Finite V]
    {G : SimpleGraph V} {x y : Fin 5 → V} (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3)
    (hx_inj : Function.Injective x)
    (hx_adj : ∀ i j : Fin 5, G.Adj (x i) (x j) ↔ j = i + 1 ∨ i = j + 1)
    (hy_inj : Function.Injective y) (hy_disj : ∀ i j : Fin 5, y i ≠ x j)
    (hy_adj : ∀ i : Fin 5, G.Adj (x i) (y i)) (hy_nadj31 : ¬ G.Adj (y 3) (y 1))
    {c₀ : V → Fin 8} (hc₀ : IsPartialDist2Coloring G {v : V | v ∉ Set.range x} c₀)
    (h03 : c₀ (y 0) ≠ c₀ (y 3)) (hz0 : ∀ z ∉ Set.range x, G.Adj (y 0) z → c₀ z ≠ c₀ (y 3))
    (hz3 : ∀ z ∉ Set.range x, G.Adj (y 3) z → c₀ z ≠ c₀ (y 0))
    (h34 : c₀ (y 3) ≠ c₀ (y 4)) : (G.graphPower 2).Colorable 8 := by
  classical
  have hN := neighborSet_cycle_eq (by decide : ∀ i : Fin 5, i - 1 ≠ i + 1)
    hdeg hx_inj hx_adj hy_disj hy_adj
  let U₀ : Set V := {v : V | v ∉ Set.range x ∧ v ≠ y 1 ∧ v ≠ y 2}
  obtain ⟨c₂, hc₂, hc₂_on_U₀, hc₂_x0⟩ := exists_step12_cycle (U₀ := U₀) (k := 3)
    (by decide) (by decide) (by decide) hdeg hx_inj hx_adj hy_disj hy_adj
    (fun _ h ↦ ⟨h.1, h.2.1⟩) (hc₀.mono fun _ hv ↦ hv.1) h03 h34 hz0
  let U₂ : Set V := insert (y 1) (insert (x 0) U₀)
  have hy0_U₀ : y 0 ∈ U₀ := by simp [U₀, Set.mem_range, hy_inj.eq_iff, fun j ↦ (hy_disj 0 j).symm]
  have hy3_U₀ : y 3 ∈ U₀ := by simp [U₀, Set.mem_range, hy_inj.eq_iff, fun j ↦ (hy_disj 3 j).symm]
  have hy4_U₀ : y 4 ∈ U₀ := by simp [U₀, Set.mem_range, hy_inj.eq_iff, fun j ↦ (hy_disj 4 j).symm]
  have hx3_not_U₂ : x 3 ∉ U₂ := by simp [U₂, U₀, Set.mem_range, hx_inj.eq_iff, (hy_disj 1 3).symm]
  have hstep3 : ∃ c₃ : V → Fin 8, IsPartialDist2Coloring G (insert (x 3) U₂) c₃ ∧
      c₃ (x 0) = c₃ (y 3) ∧ (c₃ (x 3) = c₃ (y 0) ∨ c₃ (y 0) = c₃ (y 4)) := by
    by_cases h04 : c₀ (y 0) ≠ c₀ (y 4)
    · refine ⟨Function.update c₂ (x 3) (c₀ (y 0)),
        hc₂.insert_of_forall_ne hx3_not_U₂ fun w hw_U₂ hadj ↦ ?_, ?_, Or.inl ?_⟩
      · obtain ⟨hne3, h1 | ⟨z, hxz, hzw⟩⟩ := adj_or_exists_adj_adj_of_graphPower_two_adj hadj
        · have hw_mem : w ∈ G.neighborSet (x 3) := h1; rw [hN 3] at hw_mem
          rcases hw_mem with rfl | rfl | rfl
          · simp [U₀, Set.mem_range, hx_inj.eq_iff, (hy_disj 1 2).symm] at hw_U₂
          · simp [U₀, Set.mem_range, hx_inj.eq_iff, (hy_disj 1 4).symm] at hw_U₂
          · rw [hc₂_on_U₀ (y 3) hy3_U₀]; exact h03
        · have hz_mem : z ∈ G.neighborSet (x 3) := hxz; rw [hN 3] at hz_mem
          rcases hz_mem with rfl | rfl | rfl
          · have hw_mem : w ∈ G.neighborSet (x (3 - 1)) := hzw
            rw [show (3 - 1 : Fin 5) = 2 by decide, hN 2] at hw_mem
            rcases hw_mem with rfl | rfl | rfl
            · simp [U₀, Set.mem_range, hx_inj.eq_iff, (hy_disj 1 1).symm] at hw_U₂
            · exact (hne3 rfl).elim
            · simp [U₀, hy_inj.eq_iff, hy_disj] at hw_U₂
          · have hw_mem : w ∈ G.neighborSet (x (3 + 1)) := hzw
            rw [show (3 + 1 : Fin 5) = 4 by decide, hN 4] at hw_mem
            rcases hw_mem with rfl | rfl | rfl
            · exact (hne3 rfl).elim
            · rw [show (4 + 1 : Fin 5) = 0 by decide, hc₂_x0]; exact h03
            · rw [hc₂_on_U₀ (y 4) hy4_U₀]; exact h04
          · rcases hw_U₂ with rfl | rfl | hw_U₀
            · exact (hy_nadj31 hzw).elim
            · have hy3_mem : y 3 ∈ G.neighborSet (x 0) := hzw.symm; rw [hN 0] at hy3_mem
              simp [hy_disj, hy_inj.eq_iff] at hy3_mem
            · rw [hc₂_on_U₀ w hw_U₀]; exact (hz3 w hw_U₀.1 hzw).symm
      · rw [Function.update_of_ne (hx_inj.ne (by decide)),
          Function.update_of_ne (hy_disj 3 3), hc₂_x0, hc₂_on_U₀ (y 3) hy3_U₀]
      · rw [Function.update_self, Function.update_of_ne (hy_disj 0 3), hc₂_on_U₀ (y 0) hy0_U₀]
    · push Not at h04
      have hx3_le7 : ((G.graphPower 2).neighborSet (x 3) ∩ U₂).ncard ≤ 7 :=
        ncard_inter_le_seven_of_two_notMem hdeg
          (graphPower_two_adj_of_adj ((hx_adj 3 2).mpr (Or.inr rfl)))
          (graphPower_two_adj_of_adj ((hx_adj 3 4).mpr (Or.inl rfl))) (hx_inj.ne (by decide))
          (by simp [U₂, U₀, Set.mem_range, hx_inj.eq_iff, (hy_disj 1 2).symm])
          (by simp [U₂, U₀, Set.mem_range, hx_inj.eq_iff, (hy_disj 1 4).symm])
      obtain ⟨c₃, hc₃, hc₃_eq⟩ :=
        hc₂.exists_insert_of_ncard_lt hx3_not_U₂ (Nat.lt_succ_of_le hx3_le7)
      refine ⟨c₃, hc₃, ?_, Or.inr ?_⟩
      · rw [hc₃_eq (x 0) (by simp), hc₃_eq (y 3) (by simp [hy3_U₀]),
          hc₂_x0, hc₂_on_U₀ (y 3) hy3_U₀]
      · rw [hc₃_eq (y 0) (by simp [hy0_U₀]), hc₃_eq (y 4) (by simp [hy4_U₀]),
          hc₂_on_U₀ (y 0) hy0_U₀, hc₂_on_U₀ (y 4) hy4_U₀, h04]
  obtain ⟨c₃, hc₃, hc₃_03, hc₃_alt⟩ := hstep3
  let U₃ : Set V := insert (x 3) U₂
  have hy2_le7 : ((G.graphPower 2).neighborSet (y 2) ∩ U₃).ncard ≤ 7 :=
    ncard_inter_le_seven_of_two_notMem hdeg (graphPower_two_adj_of_adj (hy_adj 2).symm)
      (graphPower_two_adj_of_adj_adj (hy_disj 2 1) (hy_adj 2).symm ((hx_adj 2 1).mpr (Or.inr rfl)))
      (hx_inj.ne (by decide))
      (by simp [U₃, U₂, U₀, Set.mem_range, hx_inj.eq_iff, (hy_disj 1 2).symm])
      (by simp [U₃, U₂, U₀, Set.mem_range, hx_inj.eq_iff, (hy_disj 1 1).symm])
  obtain ⟨c₄, hc₄_ins, hc₄_eq⟩ := hc₃.exists_insert_of_ncard_lt
    (by simp [U₂, U₀, hy_inj.eq_iff, hy_disj]) (Nat.lt_succ_of_le hy2_le7)
  have hS_eq : insert (y 2) U₃ = ({x 1, x 2, x 4}ᶜ : Set V) := by
    ext v; by_cases hv : v ∈ Set.range x
    · rcases hv with ⟨j, rfl⟩
      fin_cases j <;> simp [U₃, U₂, U₀, Set.mem_range, hx_inj.eq_iff, fun i k ↦ (hy_disj i k).symm]
    · have hv1 : ∀ j, x j ≠ v := fun j h ↦ hv ⟨j, h⟩
      have hv2 : ∀ j, v ≠ x j := fun j h ↦ hv ⟨j, h.symm⟩
      by_cases hy2v : v = y 2; · simp [hy2v, hy_disj]
      by_cases hy1v : v = y 1; · simp [U₃, U₂, hy1v, hy_disj]
      simp [U₃, U₂, U₀, hy2v, hy1v, hv1, hv2]
  refine colorable_eight_of_fiveCycle_compl_triple hdeg hx_inj hx_adj hy_inj hy_disj hy_adj
    (by rwa [← hS_eq]) ?_ ?_
  · rw [hc₄_eq (x 0) (by simp [U₂]), hc₄_eq (y 3) (by simp [U₂, hy3_U₀]), hc₃_03]
  · rw [hc₄_eq (x 3) (by simp), hc₄_eq (y 0) (by simp [U₂, hy0_U₀]),
      hc₄_eq (y 4) (by simp [U₂, hy4_U₀])]
    exact hc₃_alt

/-- **5-Cycle Distance-2 Recoloring Extension**: if `G` is a finite subcubic simple graph with an
induced 5-cycle `x` and pairwise distinct external neighbors `y` disjoint from `Set.range x` such
that `∀ i : Fin 5, ¬ G.Adj (y i) (y (i + 3))`, then any 8-coloring of the distance-2 power of
`fiveCycleReducedGraph G x y ...` extends to an 8-coloring of `G.graphPower 2`. -/
theorem colorable_eight_of_fiveCycleReducedGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    {x y : Fin 5 → V} (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3)
    (hx_inj : Function.Injective x)
    (hx_adj : ∀ i j : Fin 5, G.Adj (x i) (x j) ↔ j = i + 1 ∨ i = j + 1)
    (hy_inj : Function.Injective y) (hy_disj : ∀ i j : Fin 5, y i ≠ x j)
    (hy_adj : ∀ i : Fin 5, G.Adj (x i) (y i))
    (hy_nadj_diag : ∀ i : Fin 5, ¬ G.Adj (y i) (y (i + 3))) :
    ((fiveCycleReducedGraph G x y (fun ⟨j, hj⟩ ↦ hy_disj 0 j hj.symm)
      (fun ⟨j, hj⟩ ↦ hy_disj 3 j hj.symm)).graphPower 2).Colorable 8 →
      (G.graphPower 2).Colorable 8 := by
  intro hcol
  obtain ⟨c₀, hc₀, h03, hz0, hz3⟩ := exists_partialDist2Coloring_of_induce_sup_edge
    (by decide : ∀ i : Fin 5, i - 1 ≠ i + 1) hdeg hx_inj hx_adj hy_disj hy_adj
    (fun ⟨j, hj⟩ ↦ hy_disj 0 j hj.symm) (fun ⟨j, hj⟩ ↦ hy_disj 3 j hj.symm)
    (hy_inj.ne (by decide)) (hy_nadj_diag 0) hcol
  by_cases h34 : c₀ (y 3) ≠ c₀ (y 4)
  · exact colorable_eight_of_fiveCycle_wlog hdeg hx_inj hx_adj hy_inj hy_disj hy_adj
      (hy_nadj_diag 3) hc₀ h03 hz0 hz3 h34
  · push Not at h34
    let τ : Fin 5 ≃ Fin 5 := ⟨fun i ↦ 3 - i, fun i ↦ 3 - i, by decide, by decide⟩
    have hrng : Set.range (x ∘ τ) = Set.range x := range_comp_equiv τ x
    have hx'_adj : ∀ i j : Fin 5, G.Adj ((x ∘ τ) i) ((x ∘ τ) j) ↔ j = i + 1 ∨ i = j + 1 := by
      intro i j; rw [Function.comp_apply, Function.comp_apply, hx_adj]; revert i j; decide
    exact colorable_eight_of_fiveCycle_wlog hdeg (hx_inj.comp τ.injective) hx'_adj
      (hy_inj.comp τ.injective) (fun i j ↦ hy_disj (τ i) (τ j)) (fun i ↦ hy_adj (τ i))
      (fun hadj ↦ hy_nadj_diag 2 hadj.symm) (hrng.symm ▸ hc₀) h03.symm
      (fun z hz hadj ↦ hz3 z (hrng ▸ hz) hadj) (fun z hz hadj ↦ hz0 z (hrng ▸ hz) hadj)
      (fun h04 ↦ h03 (h04.trans h34.symm))

end FiveCycle

end Papers.arxiv_2511_09391

end
