module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Dupont-Bouillard, "Extended
   formulations for induced tree and path polytopes of chordal graphs", arXiv:2512.08554,
   https://arxiv.org/abs/2512.08554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08554.InducedPathsPolytope
import Papers.arxiv_2512_08554.PolyhedralTools
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Facet Characterization for Induced Path Inequalities (Theorem 2.15)

This module proves **Theorem 2.15** (`the:facetorbit`, `main.tex:816-840`) of arXiv:2512.08554:
for every finite graph `G`, vertex `w`, and clique `K ⊆ N(w)`, inequality (6) defines a facet of
`𝒫(G)` (equivalently, of `inducedPathPolytope G`) if and only if no connected component of
`Gᶜ[C_G(K ∪ {w})]` is bipartite.

## Main results

* `pathInequality_isFacet_iff_pathPolytopeSystem`: **Theorem 2.15** (`the:facetorbit`) for `𝒫(G)`.
* `pathInequality_isFacet_iff_inducedPathPolytope`: **Theorem 2.15** (`the:facetorbit`) for
  `inducedPathPolytope G`.
-/

public section

namespace Papers.arxiv_2512_08554

open Finset SimpleGraph
open scoped Matrix

/-! ### Forward Direction `(⇒)` and General Face Upper Bound -/

/-- Forward direction `(⇒)` of Theorem 2.15: if some connected component of `Gᶜ[C_G(K ∪ {w})]`
is bipartite, then `𝒫(G) ∩ {a_{w, K} ⬝ᵥ z = 0}` has affine dimension at most `|V| + |E| - 3`. -/
private theorem affineDim_face_le_of_exists_bipartite_component {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (w : V) (K : Finset V)
    (hKsub : (K : Set V) ⊆ G.neighborSet w) (hKcl : G.IsClique (K : Set V))
    (hbip : ∃ c : (Gᶜ.induce (commonNeighbors G (insert w (K : Set V)))).ConnectedComponent,
      c.toSimpleGraph.IsBipartite) :
    affineDim (pathPolytopeSystem G ∩ {z | pathInequalityVec G w K ⬝ᵥ z = 0}) ≤
      (Fintype.card V + Fintype.card G.edgeSet : ℤ) - 3 := by
  classical
  let Cset : Set V := commonNeighbors G (insert w (K : Set V))
  let Cfin : Finset V := commonNeighborsFinset G (insert w (K : Set V))
  let H : SimpleGraph Cset := Gᶜ.induce Cset
  obtain ⟨c, ⟨col⟩⟩ := hbip
  let S₀ : Finset V := Finset.univ.filter fun u ↦
    ∃ hu : u ∈ Cset, ∃ hc : (⟨u, hu⟩ : Cset) ∈ c, col ⟨⟨u, hu⟩, hc⟩ = 0
  let S₁ : Finset V := Finset.univ.filter fun u ↦
    ∃ hu : u ∈ Cset, ∃ hc : (⟨u, hu⟩ : Cset) ∈ c, col ⟨⟨u, hu⟩, hc⟩ = 1
  have hS_sub_C : ∀ u, (u ∈ S₀ ∨ u ∈ S₁) ↔ ∃ hu : u ∈ Cset, (⟨u, hu⟩ : Cset) ∈ c := by
    intro u
    simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hu, hc, _⟩ | ⟨hu, hc, _⟩) <;> exact ⟨hu, hc⟩
    · rintro ⟨hu, hc⟩
      rcases fin2_eq_zero_or_one (col ⟨⟨u, hu⟩, hc⟩) with h0 | h1
      · exact Or.inl ⟨hu, hc, h0⟩
      · exact Or.inr ⟨hu, hc, h1⟩
  have hS_disj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro u h0 h1
    obtain ⟨hu0, hc0, hcol0⟩ := (Finset.mem_filter.mp h0).2
    obtain ⟨hu1, hc1, hcol1⟩ := (Finset.mem_filter.mp h1).2
    have hpt : (⟨⟨u, hu0⟩, hc0⟩ : c) = ⟨⟨u, hu1⟩, hc1⟩ := rfl
    rw [hpt, hcol1] at hcol0
    exact Fin.zero_ne_one hcol0.symm
  have hS_clique : ∀ S : Finset V, (S = S₀ ∨ S = S₁) →
      ((K ∪ S : Finset V) : Set V) ⊆ G.neighborSet w ∧ G.IsClique ((K ∪ S : Finset V) : Set V) := by
    intro S hS
    have hSsubC : ∀ u ∈ S, ∃ hu : u ∈ Cset, (⟨u, hu⟩ : Cset) ∈ c := fun u hu ↦
      (hS_sub_C u).mp (by
        rcases hS with rfl | rfl
        · exact Or.inl hu
        · exact Or.inr hu)
    refine ⟨?_, ?_⟩
    · intro u hu
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with huK | huS
      · exact hKsub huK
      · obtain ⟨huC, _⟩ := hSsubC u huS
        exact ((mem_commonNeighbors_iff.mp huC).2 w (Set.mem_insert w _)).symm
    · intro a ha b hb hab
      rcases Finset.mem_union.mp (Finset.mem_coe.mp ha) with haK | haS <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hb) with hbK | hbS
      · exact hKcl haK hbK hab
      · obtain ⟨hbC, _⟩ := hSsubC b hbS
        exact ((mem_commonNeighbors_iff.mp hbC).2 a (Set.mem_insert_of_mem w haK)).symm
      · obtain ⟨haC, _⟩ := hSsubC a haS
        exact (mem_commonNeighbors_iff.mp haC).2 b (Set.mem_insert_of_mem w hbK)
      · by_contra hnot
        have hcomp : Gᶜ.Adj a b := ⟨hab, hnot⟩
        rcases hS with rfl | rfl
        · obtain ⟨haC, hac, hca⟩ := (Finset.mem_filter.mp haS).2
          obtain ⟨hbC, hbc, hcb⟩ := (Finset.mem_filter.mp hbS).2
          have hadjC : c.toSimpleGraph.Adj ⟨⟨a, haC⟩, hac⟩ ⟨⟨b, hbC⟩, hbc⟩ := hcomp
          exact col.valid hadjC (hca.trans hcb.symm)
        · obtain ⟨haC, hac, hca⟩ := (Finset.mem_filter.mp haS).2
          obtain ⟨hbC, hbc, hcb⟩ := (Finset.mem_filter.mp hbS).2
          have hadjC : c.toSimpleGraph.Adj ⟨⟨a, haC⟩, hac⟩ ⟨⟨b, hbC⟩, hbc⟩ := hcomp
          exact col.valid hadjC (hca.trans hcb.symm)
  have houtside_adj : ∀ {u v : V} (hu : u ∈ Cset) (hv : v ∈ Cset),
      (⟨u, hu⟩ : Cset) ∈ c → (⟨v, hv⟩ : Cset) ∉ c → G.Adj u v := by
    intro u v hu hv huc hvc
    have hne : u ≠ v := fun h ↦ hvc (by subst h; exact huc)
    by_contra hnot
    have hadj : H.Adj ⟨u, hu⟩ ⟨v, hv⟩ := ⟨hne, hnot⟩
    exact hvc (c.mem_supp_of_adj_mem_supp huc hadj)
  have hle_face : ∀ k,
      HasAffIndepCard (pathPolytopeSystem G ∩ {z | pathInequalityVec G w K ⬝ᵥ z = 0}) k →
        k ≤ Fintype.card V + Fintype.card G.edgeSet - 2 := by
    intro k hk
    by_cases hboth : S₀.Nonempty ∧ S₁.Nonempty
    · obtain ⟨⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩⟩ := hboth
      let K₀ := K ∪ S₀
      let K₁ := K ∪ S₁
      obtain ⟨hK₀sub, hK₀cl⟩ := hS_clique S₀ (Or.inl rfl)
      obtain ⟨hK₁sub, hK₁cl⟩ := hS_clique S₁ (Or.inr rfl)
      have hhas_opp₀ : ∀ x ∈ S₀, ∃ y ∈ S₁, ¬ G.Adj x y := by
        intro x hx
        obtain ⟨hxC, hxc, hxcol⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨hu₁C, hu₁c, hu₁col⟩ := (Finset.mem_filter.mp hu₁).2
        have hne : (⟨⟨x, hxC⟩, hxc⟩ : c) ≠ ⟨⟨u₁, hu₁C⟩, hu₁c⟩ := fun h ↦ by
          have := congrArg col h; rw [hxcol, hu₁col] at this; exact Fin.zero_ne_one this
        obtain ⟨p⟩ := c.connected_toSimpleGraph ⟨⟨x, hxC⟩, hxc⟩ ⟨⟨u₁, hu₁C⟩, hu₁c⟩
        cases p with
        | nil => exact absurd rfl hne
        | @cons _ y _ hxy _ =>
          have hycol : col y = 1 := by
            have hne' := col.valid hxy; rw [hxcol] at hne'
            exact (fin2_eq_zero_or_one (col y)).resolve_left hne'.symm
          exact ⟨y.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.1.2, y.2, hycol⟩, hxy.2⟩
      have hhas_opp₁ : ∀ x ∈ S₁, ∃ y ∈ S₀, ¬ G.Adj x y := by
        intro x hx
        obtain ⟨hxC, hxc, hxcol⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨hu₀C, hu₀c, hu₀col⟩ := (Finset.mem_filter.mp hu₀).2
        have hne : (⟨⟨x, hxC⟩, hxc⟩ : c) ≠ ⟨⟨u₀, hu₀C⟩, hu₀c⟩ := fun h ↦ by
          have := congrArg col h; rw [hxcol, hu₀col] at this; exact Fin.zero_ne_one this.symm
        obtain ⟨p⟩ := c.connected_toSimpleGraph ⟨⟨x, hxC⟩, hxc⟩ ⟨⟨u₀, hu₀C⟩, hu₀c⟩
        cases p with
        | nil => exact absurd rfl hne
        | @cons _ y _ hxy _ =>
          have hycol : col y = 0 := by
            have hne' := col.valid hxy; rw [hxcol] at hne'
            exact (fin2_eq_zero_or_one (col y)).resolve_right hne'.symm
          exact ⟨y.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.1.2, y.2, hycol⟩, hxy.2⟩
      have hC_eq₀ : commonNeighborsFinset G (insert w (K₀ : Set V)) = Cfin \ (S₀ ∪ S₁) := by
        ext x
        rw [mem_commonNeighborsFinset_iff, mem_commonNeighbors_iff, Finset.mem_sdiff,
          mem_commonNeighborsFinset_iff, Finset.mem_union]
        constructor
        · rintro ⟨hxnot, hxadj⟩
          have hxC : x ∈ Cset := mem_commonNeighbors_iff.mpr
            ⟨fun h ↦ hxnot (by
              rcases Set.mem_insert_iff.mp h with rfl | hK
              · exact Set.mem_insert _ _
              · exact Set.mem_insert_of_mem w
                  (Finset.mem_coe.mpr (Finset.mem_union_left _ hK))),
            fun y hy ↦ hxadj y (by
              rcases Set.mem_insert_iff.mp hy with rfl | hK
              · exact Set.mem_insert _ _
              · exact Set.mem_insert_of_mem w
                  (Finset.mem_coe.mpr (Finset.mem_union_left _ hK)))⟩
          refine ⟨hxC, fun hS ↦ ?_⟩
          rcases hS with hx0 | hx1
          · exact hxnot (Set.mem_insert_of_mem w
              (Finset.mem_coe.mpr (Finset.mem_union_right _ hx0)))
          · obtain ⟨y, hy0, hnot⟩ := hhas_opp₁ x hx1
            exact hnot (hxadj y (Set.mem_insert_of_mem w
              (Finset.mem_coe.mpr (Finset.mem_union_right _ hy0))))
        · rintro ⟨hxC, hxnotS⟩
          have hxnotc : (⟨x, hxC⟩ : Cset) ∉ c := fun hxc ↦ hxnotS ((hS_sub_C x).mpr ⟨hxC, hxc⟩)
          refine ⟨fun h ↦ ?_, fun y hy ↦ ?_⟩
          · rcases Set.mem_insert_iff.mp h with rfl | hyK₀
            · exact (mem_commonNeighbors_iff.mp hxC).1 (Set.mem_insert _ _)
            · rcases Finset.mem_union.mp (Finset.mem_coe.mp hyK₀) with hK | hS0
              · exact (mem_commonNeighbors_iff.mp hxC).1 (Set.mem_insert_of_mem w hK)
              · exact hxnotS (Or.inl hS0)
          · rcases Set.mem_insert_iff.mp hy with rfl | hyK₀
            · exact (mem_commonNeighbors_iff.mp hxC).2 y (Set.mem_insert _ _)
            · rcases Finset.mem_union.mp (Finset.mem_coe.mp hyK₀) with hK | hS0
              · exact (mem_commonNeighbors_iff.mp hxC).2 y (Set.mem_insert_of_mem w hK)
              · obtain ⟨hyC, hyc, _⟩ := (Finset.mem_filter.mp hS0).2
                exact (houtside_adj hyC hxC hyc hxnotc).symm
      have hC_eq₁ : commonNeighborsFinset G (insert w (K₁ : Set V)) = Cfin \ (S₀ ∪ S₁) := by
        ext x
        rw [mem_commonNeighborsFinset_iff, mem_commonNeighbors_iff, Finset.mem_sdiff,
          mem_commonNeighborsFinset_iff, Finset.mem_union]
        constructor
        · rintro ⟨hxnot, hxadj⟩
          have hxC : x ∈ Cset := mem_commonNeighbors_iff.mpr
            ⟨fun h ↦ hxnot (by
              rcases Set.mem_insert_iff.mp h with rfl | hK
              · exact Set.mem_insert _ _
              · exact Set.mem_insert_of_mem w
                  (Finset.mem_coe.mpr (Finset.mem_union_left _ hK))),
            fun y hy ↦ hxadj y (by
              rcases Set.mem_insert_iff.mp hy with rfl | hK
              · exact Set.mem_insert _ _
              · exact Set.mem_insert_of_mem w
                  (Finset.mem_coe.mpr (Finset.mem_union_left _ hK)))⟩
          refine ⟨hxC, fun hS ↦ ?_⟩
          rcases hS with hx0 | hx1
          · obtain ⟨y, hy1, hnot⟩ := hhas_opp₀ x hx0
            exact hnot (hxadj y (Set.mem_insert_of_mem w
              (Finset.mem_coe.mpr (Finset.mem_union_right _ hy1))))
          · exact hxnot (Set.mem_insert_of_mem w
              (Finset.mem_coe.mpr (Finset.mem_union_right _ hx1)))
        · rintro ⟨hxC, hxnotS⟩
          have hxnotc : (⟨x, hxC⟩ : Cset) ∉ c := fun hxc ↦ hxnotS ((hS_sub_C x).mpr ⟨hxC, hxc⟩)
          refine ⟨fun h ↦ ?_, fun y hy ↦ ?_⟩
          · rcases Set.mem_insert_iff.mp h with rfl | hyK₁
            · exact (mem_commonNeighbors_iff.mp hxC).1 (Set.mem_insert _ _)
            · rcases Finset.mem_union.mp (Finset.mem_coe.mp hyK₁) with hK | hS1
              · exact (mem_commonNeighbors_iff.mp hxC).1 (Set.mem_insert_of_mem w hK)
              · exact hxnotS (Or.inr hS1)
          · rcases Set.mem_insert_iff.mp hy with rfl | hyK₁
            · exact (mem_commonNeighbors_iff.mp hxC).2 y (Set.mem_insert _ _)
            · rcases Finset.mem_union.mp (Finset.mem_coe.mp hyK₁) with hK | hS1
              · exact (mem_commonNeighbors_iff.mp hxC).2 y (Set.mem_insert_of_mem w hK)
              · obtain ⟨hyC, hyc, _⟩ := (Finset.mem_filter.mp hS1).2
                exact (houtside_adj hyC hxC hyc hxnotc).symm
      have hsum_eq : ∀ z : ExtVec G,
          pathInequalityVec G w K₀ ⬝ᵥ z + pathInequalityVec G w K₁ ⬝ᵥ z =
            2 * (pathInequalityVec G w K ⬝ᵥ z) := by
        intro z
        rw [pathInequalityVec_dotProduct G w K₀ hK₀sub z,
          pathInequalityVec_dotProduct G w K₁ hK₁sub z,
          pathInequalityVec_dotProduct G w K hKsub z,
          pathInequalityLHS_eq, pathInequalityLHS_eq, pathInequalityLHS_eq, hC_eq₀, hC_eq₁]
        have hdisjK₀ : Disjoint K S₀ := by
          rw [Finset.disjoint_left]
          intro x hxK hx0
          obtain ⟨hxC, _, _⟩ := (Finset.mem_filter.mp hx0).2
          exact (mem_commonNeighbors_iff.mp hxC).1 (Set.mem_insert_of_mem w hxK)
        have hdisjK₁ : Disjoint K S₁ := by
          rw [Finset.disjoint_left]
          intro x hxK hx1
          obtain ⟨hxC, _, _⟩ := (Finset.mem_filter.mp hx1).2
          exact (mem_commonNeighbors_iff.mp hxC).1 (Set.mem_insert_of_mem w hxK)
        have hSsub : S₀ ∪ S₁ ⊆ Cfin := by
          intro x hx
          exact mem_commonNeighborsFinset_iff.mpr ((hS_sub_C x).mp (Finset.mem_union.mp hx)).1
        have hCsplit : ∑ u ∈ Cfin, edgeVal z w u =
            (∑ u ∈ Cfin \ (S₀ ∪ S₁), edgeVal z w u) +
              (∑ u ∈ S₀, edgeVal z w u) + ∑ u ∈ S₁, edgeVal z w u := by
          rw [← Finset.sum_sdiff hSsub, Finset.sum_union hS_disj]; ring
        have hK0sum : ∑ u ∈ K₀, edgeVal z w u =
            (∑ u ∈ K, edgeVal z w u) + ∑ u ∈ S₀, edgeVal z w u := Finset.sum_union hdisjK₀
        have hK1sum : ∑ u ∈ K₁, edgeVal z w u =
            (∑ u ∈ K, edgeVal z w u) + ∑ u ∈ S₁, edgeVal z w u := Finset.sum_union hdisjK₁
        rw [hK0sum, hK1sum, hCsplit]
        ring
      let Φ : ExtVec G →ₗ[ℝ] (Fin 3 → ℝ) :=
        { toFun := fun z i ↦ match i with
            | ⟨0, _⟩ => eulerFunctional G z
            | ⟨1, _⟩ => pathInequalityVec G w K₀ ⬝ᵥ z
            | ⟨2, _⟩ => pathInequalityVec G w K₁ ⬝ᵥ z
          map_add' := fun x y ↦ by
            funext i; fin_cases i
            · exact eulerFunctional_add G x y
            · exact dotProduct_add _ x y
            · exact dotProduct_add _ x y
          map_smul' := fun r x ↦ by
            funext i; fin_cases i
            · exact eulerFunctional_smul G r x
            · simp [dotProduct_smul]
            · simp [dotProduct_smul] }
      have hface_eq : ∀ z ∈ pathPolytopeSystem G ∩ {z | pathInequalityVec G w K ⬝ᵥ z = 0},
          Φ z = ![1, 0, 0] := by
        rintro z ⟨hzP, hzeq⟩
        have hzeq' : pathInequalityVec G w K ⬝ᵥ z = 0 := hzeq
        have h0le : pathInequalityVec G w K₀ ⬝ᵥ z ≤ 0 :=
          (isValidInequality_iff.mp
            (pathInequality_valid_pathPolytopeSystem G w K₀ hK₀sub hK₀cl)).2 z hzP
        have h1le : pathInequalityVec G w K₁ ⬝ᵥ z ≤ 0 :=
          (isValidInequality_iff.mp
            (pathInequality_valid_pathPolytopeSystem G w K₁ hK₁sub hK₁cl)).2 z hzP
        have hsum0 : pathInequalityVec G w K₀ ⬝ᵥ z + pathInequalityVec G w K₁ ⬝ᵥ z = 0 := by
          rw [hsum_eq z, hzeq', mul_zero]
        funext i; fin_cases i
        · exact (mem_pathPolytopeSystem_iff.mp hzP).2
        · change pathInequalityVec G w K₀ ⬝ᵥ z = 0; linarith
        · change pathInequalityVec G w K₁ ⬝ᵥ z = 0; linarith
      have hwu₀ : G.Adj w u₀ := hK₀sub (Finset.mem_union_right _ hu₀)
      have hwu₁ : G.Adj w u₁ := hK₁sub (Finset.mem_union_right _ hu₁)
      let e₀ : G.edgeSet := ⟨s(w, u₀), G.mem_edgeSet.mpr hwu₀⟩
      let e₁ : G.edgeSet := ⟨s(w, u₁), G.mem_edgeSet.mpr hwu₁⟩
      have hu₀_notK₁ : u₀ ∉ K₁ := fun h ↦ by
        rcases Finset.mem_union.mp h with hK | h1
        · obtain ⟨hu₀C, _, _⟩ := (Finset.mem_filter.mp hu₀).2
          exact (mem_commonNeighbors_iff.mp hu₀C).1 (Set.mem_insert_of_mem w hK)
        · exact Finset.disjoint_left.mp hS_disj hu₀ h1
      have hu₁_notK₀ : u₁ ∉ K₀ := fun h ↦ by
        rcases Finset.mem_union.mp h with hK | h0
        · obtain ⟨hu₁C, _, _⟩ := (Finset.mem_filter.mp hu₁).2
          exact (mem_commonNeighbors_iff.mp hu₁C).1 (Set.mem_insert_of_mem w hK)
        · exact Finset.disjoint_left.mp hS_disj h0 hu₁
      have heval_u₀ : Φ (Pi.single (.inl u₀) 1) = ![1, 0, 0] := by
        funext i; fin_cases i
        · exact eulerFunctional_single_inl G u₀ 1
        · change pathInequalityVec G w K₀ ⬝ᵥ Pi.single (.inl u₀) 1 = 0
          rw [pathInequalityVec_dot_single_inl G w K₀ hK₀sub u₀]; simp [hwu₀.ne.symm]
        · change pathInequalityVec G w K₁ ⬝ᵥ Pi.single (.inl u₀) 1 = 0
          rw [pathInequalityVec_dot_single_inl G w K₁ hK₁sub u₀]; simp [hwu₀.ne.symm]
      have heval_e₀ : Φ (Pi.single (.inr e₀) 1) = ![-1, 2, 0] := by
        funext i; fin_cases i
        · exact eulerFunctional_single_inr G e₀ 1
        · change pathInequalityVec G w K₀ ⬝ᵥ Pi.single (.inr e₀) 1 = 2
          rw [pathInequalityVec_dot_single_inr G w K₀ hK₀sub hwu₀, hC_eq₀]
          have hnotC : u₀ ∉ Cfin \ (S₀ ∪ S₁) := fun h ↦
            (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hu₀)
          simp [hnotC, K₀, hu₀]
        · change pathInequalityVec G w K₁ ⬝ᵥ Pi.single (.inr e₀) 1 = 0
          rw [pathInequalityVec_dot_single_inr G w K₁ hK₁sub hwu₀, hC_eq₁]
          have hnotC : u₀ ∉ Cfin \ (S₀ ∪ S₁) := fun h ↦
            (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hu₀)
          simp [hnotC, hu₀_notK₁]
      have heval_e₁ : Φ (Pi.single (.inr e₁) 1) = ![-1, 0, 2] := by
        funext i; fin_cases i
        · exact eulerFunctional_single_inr G e₁ 1
        · change pathInequalityVec G w K₀ ⬝ᵥ Pi.single (.inr e₁) 1 = 0
          rw [pathInequalityVec_dot_single_inr G w K₀ hK₀sub hwu₁, hC_eq₀]
          have hnotC : u₁ ∉ Cfin \ (S₀ ∪ S₁) := fun h ↦
            (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hu₁)
          simp [hnotC, hu₁_notK₀]
        · change pathInequalityVec G w K₁ ⬝ᵥ Pi.single (.inr e₁) 1 = 2
          rw [pathInequalityVec_dot_single_inr G w K₁ hK₁sub hwu₁, hC_eq₁]
          have hnotC : u₁ ∉ Cfin \ (S₀ ∪ S₁) := fun h ↦
            (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hu₁)
          simp [hnotC, K₁, hu₁]
      have hsurj : Function.Surjective Φ := by
        intro y
        refine ⟨(y 0 + y 1 / 2 + y 2 / 2) • Pi.single (.inl u₀) 1 +
            (y 1 / 2) • Pi.single (.inr e₀) 1 + (y 2 / 2) • Pi.single (.inr e₁) 1, ?_⟩
        rw [map_add, map_add, map_smul, map_smul, map_smul, heval_u₀, heval_e₀, heval_e₁]
        funext i; fin_cases i
        · simp; ring
        · simp
        · simp
      have h1 := hasAffIndepCard_le_of_surjective_eq Φ hsurj ![1, 0, 0] hface_eq hk
      have hcard : Fintype.card (ExtIdx G) = Fintype.card V + Fintype.card G.edgeSet :=
        Fintype.card_sum
      omega
    · obtain ⟨x₀, hx₀c⟩ := c.nonempty_supp
      let u₀ : V := x₀.1
      have hu₀C : u₀ ∈ Cset := x₀.2
      have hsing : ∀ y : Cset, y ∈ c → y = x₀ := by
        intro y hyc
        by_contra hne
        obtain ⟨p⟩ := c.connected_toSimpleGraph ⟨x₀, hx₀c⟩ ⟨y, hyc⟩
        cases p with
        | nil => exact hne rfl
        | @cons _ z _ hxz _ =>
          have hcol_ne := col.valid hxz
          rcases fin2_eq_zero_or_one (col ⟨x₀, hx₀c⟩) with h0 | h1
          · have hz1 : col z = 1 :=
              (fin2_eq_zero_or_one (col z)).resolve_left (h0 ▸ hcol_ne.symm)
            exact hboth ⟨⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀C, hx₀c, h0⟩⟩,
              ⟨z.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.1.2, z.2, hz1⟩⟩⟩
          · have hz0 : col z = 0 :=
              (fin2_eq_zero_or_one (col z)).resolve_right (h1 ▸ hcol_ne.symm)
            exact hboth ⟨⟨z.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.1.2, z.2, hz0⟩⟩,
              ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀C, hx₀c, h1⟩⟩⟩
      let K' : Finset V := insert u₀ K
      have hwu₀ : G.Adj w u₀ := ((mem_commonNeighbors_iff.mp hu₀C).2 w (Set.mem_insert w _)).symm
      have hu₀_notK : u₀ ∉ K := fun h ↦
        (mem_commonNeighbors_iff.mp hu₀C).1 (Set.mem_insert_of_mem w h)
      have hK'sub : (K' : Set V) ⊆ G.neighborSet w := by
        intro x hx
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxK
        · exact hwu₀
        · exact hKsub hxK
      have hK'cl : G.IsClique (K' : Set V) := by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | haK <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hbK
        · exact absurd rfl hab
        · exact (mem_commonNeighbors_iff.mp hu₀C).2 b (Set.mem_insert_of_mem w hbK)
        · exact ((mem_commonNeighbors_iff.mp hu₀C).2 a (Set.mem_insert_of_mem w haK)).symm
        · exact hKcl haK hbK hab
      have hC'_eq : commonNeighborsFinset G (insert w (K' : Set V)) = Cfin.erase u₀ := by
        ext x
        rw [mem_commonNeighborsFinset_iff, mem_commonNeighbors_iff, Finset.mem_erase,
          mem_commonNeighborsFinset_iff]
        constructor
        · rintro ⟨hxnot, hxadj⟩
          refine ⟨fun h ↦ hxnot (h ▸ Set.mem_insert_of_mem w (Finset.mem_insert_self u₀ K)),
            mem_commonNeighbors_iff.mpr ⟨fun h ↦ hxnot (by
              rcases Set.mem_insert_iff.mp h with rfl | hK
              · exact Set.mem_insert _ _
              · exact Set.mem_insert_of_mem w (Finset.mem_insert_of_mem hK)),
            fun y hy ↦ hxadj y (by
              rcases Set.mem_insert_iff.mp hy with rfl | hK
              · exact Set.mem_insert _ _
              · exact Set.mem_insert_of_mem w (Finset.mem_insert_of_mem hK))⟩⟩
        · rintro ⟨hxu₀, hxC⟩
          have hxnotc : (⟨x, hxC⟩ : Cset) ∉ c := fun hxc ↦
            hxu₀ (congrArg Subtype.val (hsing ⟨x, hxC⟩ hxc))
          refine ⟨fun h ↦ ?_, fun y hy ↦ ?_⟩
          · rcases Set.mem_insert_iff.mp h with rfl | hyK'
            · exact (mem_commonNeighbors_iff.mp hxC).1 (Set.mem_insert _ _)
            · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hyK') with rfl | hK
              · exact hxu₀ rfl
              · exact (mem_commonNeighbors_iff.mp hxC).1 (Set.mem_insert_of_mem w hK)
          · rcases Set.mem_insert_iff.mp hy with rfl | hyK'
            · exact (mem_commonNeighbors_iff.mp hxC).2 y (Set.mem_insert _ _)
            · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hyK') with rfl | hK
              · exact (houtside_adj hu₀C hxC hx₀c hxnotc).symm
              · exact (mem_commonNeighbors_iff.mp hxC).2 y (Set.mem_insert_of_mem w hK)
      let e₀ : G.edgeSet := ⟨s(w, u₀), G.mem_edgeSet.mpr hwu₀⟩
      have hdiff_eq : ∀ z : ExtVec G,
          pathInequalityVec G w K' ⬝ᵥ z = pathInequalityVec G w K ⬝ᵥ z + z (.inr e₀) := by
        intro z
        rw [pathInequalityVec_dotProduct G w K' hK'sub z,
          pathInequalityVec_dotProduct G w K hKsub z,
          pathInequalityLHS_eq, pathInequalityLHS_eq, hC'_eq, Finset.sum_insert hu₀_notK]
        have hu₀Cfin : u₀ ∈ Cfin := mem_commonNeighborsFinset_iff.mpr hu₀C
        have hCsplit := Finset.add_sum_erase Cfin (fun u ↦ edgeVal z w u) hu₀Cfin
        have he0 : edgeVal z w u₀ = z (.inr e₀) := edgeVal_of_adj z hwu₀
        linarith
      let Φ : ExtVec G →ₗ[ℝ] (Fin 3 → ℝ) :=
        { toFun := fun z i ↦ match i with
            | ⟨0, _⟩ => eulerFunctional G z
            | ⟨1, _⟩ => pathInequalityVec G w K' ⬝ᵥ z
            | ⟨2, _⟩ => z (.inr e₀)
          map_add' := fun x y ↦ by
            funext i; fin_cases i
            · exact eulerFunctional_add G x y
            · exact dotProduct_add _ x y
            · rfl
          map_smul' := fun r x ↦ by
            funext i; fin_cases i
            · exact eulerFunctional_smul G r x
            · simp [dotProduct_smul]
            · rfl }
      have hface_eq : ∀ z ∈ pathPolytopeSystem G ∩ {z | pathInequalityVec G w K ⬝ᵥ z = 0},
          Φ z = ![1, 0, 0] := by
        rintro z ⟨hzP, hzeq⟩
        have hzeq' : pathInequalityVec G w K ⬝ᵥ z = 0 := hzeq
        have hK'le : pathInequalityVec G w K' ⬝ᵥ z ≤ 0 :=
          (isValidInequality_iff.mp
            (pathInequality_valid_pathPolytopeSystem G w K' hK'sub hK'cl)).2 z hzP
        have he0_nn : 0 ≤ z (.inr e₀) :=
          (mem_pathCone_iff.mp (mem_pathPolytopeSystem_iff.mp hzP).1).2.1 e₀
        have hd := hdiff_eq z
        funext i; fin_cases i
        · exact (mem_pathPolytopeSystem_iff.mp hzP).2
        · change pathInequalityVec G w K' ⬝ᵥ z = 0; linarith
        · change z (.inr e₀) = 0; linarith
      have heval_u₀ : Φ (Pi.single (.inl u₀) 1) = ![1, 0, 0] := by
        funext i; fin_cases i
        · exact eulerFunctional_single_inl G u₀ 1
        · change pathInequalityVec G w K' ⬝ᵥ Pi.single (.inl u₀) 1 = 0
          rw [pathInequalityVec_dot_single_inl G w K' hK'sub u₀]; simp [hwu₀.ne.symm]
        · change (Pi.single (.inl u₀) (1 : ℝ) : ExtVec G) (.inr e₀) = 0; simp
      have heval_w : Φ (Pi.single (.inl w) 1) = ![1, -2, 0] := by
        funext i; fin_cases i
        · exact eulerFunctional_single_inl G w 1
        · change pathInequalityVec G w K' ⬝ᵥ Pi.single (.inl w) 1 = -2
          rw [pathInequalityVec_dot_single_inl G w K' hK'sub w]; simp
        · change (Pi.single (.inl w) (1 : ℝ) : ExtVec G) (.inr e₀) = 0; simp
      have heval_e₀ : Φ (Pi.single (.inr e₀) 1) = ![-1, 2, 1] := by
        funext i; fin_cases i
        · exact eulerFunctional_single_inr G e₀ 1
        · change pathInequalityVec G w K' ⬝ᵥ Pi.single (.inr e₀) 1 = 2
          rw [pathInequalityVec_dot_single_inr G w K' hK'sub hwu₀, hC'_eq]; simp [K']
        · change (Pi.single (.inr e₀) (1 : ℝ) : ExtVec G) (.inr e₀) = 1; simp
      have hsurj : Function.Surjective Φ := by
        intro y
        refine ⟨(y 0 + y 1 / 2) • Pi.single (.inl u₀) 1 +
            (-y 1 / 2 + y 2) • Pi.single (.inl w) 1 + y 2 • Pi.single (.inr e₀) 1, ?_⟩
        rw [map_add, map_add, map_smul, map_smul, map_smul, heval_u₀, heval_w, heval_e₀]
        funext i; fin_cases i
        · simp; ring
        · simp; ring
        · simp
      have h1 := hasAffIndepCard_le_of_surjective_eq Φ hsurj ![1, 0, 0] hface_eq hk
      have hcard : Fintype.card (ExtIdx G) = Fintype.card V + Fintype.card G.edgeSet :=
        Fintype.card_sum
      omega
  have hge2 : 2 ≤ Fintype.card V + Fintype.card G.edgeSet := by
    obtain ⟨x₀, _⟩ := c.nonempty_supp
    have hne : x₀.1 ≠ w := fun h ↦ by
      have hnot := (mem_commonNeighbors_iff.mp x₀.2).1
      rw [h] at hnot
      exact hnot (Set.mem_insert w _)
    have h2 : ({w, x₀.1} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_pair hne.symm] at h2
    omega
  have := affineDim_le_of_forall hle_face
  omega

/-- Upper bound `affineDim (𝒫(G) ∩ {a_{w, K} ⬝ᵥ z = 0}) ≤ |V| + |E| - 2` for every `w` and `K`. -/
private theorem affineDim_face_le_pred {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (w : V) (K : Finset V) (hKsub : (K : Set V) ⊆ G.neighborSet w) :
    affineDim (pathPolytopeSystem G ∩ {z | pathInequalityVec G w K ⬝ᵥ z = 0}) ≤
      (Fintype.card V + Fintype.card G.edgeSet : ℤ) - 2 := by
  classical
  by_cases h1 : ∃ v₀ : V, v₀ ≠ w
  · obtain ⟨v₀, hv₀⟩ := h1
    let Φ : ExtVec G →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun z i ↦ match i with
          | ⟨0, _⟩ => eulerFunctional G z
          | ⟨1, _⟩ => pathInequalityVec G w K ⬝ᵥ z
        map_add' := fun x y ↦ by
          funext i; fin_cases i
          · exact eulerFunctional_add G x y
          · exact dotProduct_add _ x y
        map_smul' := fun r x ↦ by
          funext i; fin_cases i
          · exact eulerFunctional_smul G r x
          · simp [dotProduct_smul] }
    have heval_v₀ : Φ (Pi.single (.inl v₀) 1) = ![1, 0] := by
      funext i; fin_cases i
      · exact eulerFunctional_single_inl G v₀ 1
      · change pathInequalityVec G w K ⬝ᵥ Pi.single (.inl v₀) 1 = 0
        rw [pathInequalityVec_dot_single_inl G w K hKsub v₀]; simp [hv₀]
    have heval_w : Φ (Pi.single (.inl w) 1) = ![1, -2] := by
      funext i; fin_cases i
      · exact eulerFunctional_single_inl G w 1
      · change pathInequalityVec G w K ⬝ᵥ Pi.single (.inl w) 1 = -2
        rw [pathInequalityVec_dot_single_inl G w K hKsub w]; simp
    have hsurj : Function.Surjective Φ := by
      intro y
      refine ⟨(y 0 + y 1 / 2) • Pi.single (.inl v₀) 1 + (-y 1 / 2) • Pi.single (.inl w) 1, ?_⟩
      rw [map_add, map_smul, map_smul, heval_v₀, heval_w]
      funext i; fin_cases i
      · simp; ring
      · simp
    have hle : ∀ k,
        HasAffIndepCard (pathPolytopeSystem G ∩ {z | pathInequalityVec G w K ⬝ᵥ z = 0}) k →
          k ≤ Fintype.card V + Fintype.card G.edgeSet - 1 := by
      intro k hk
      have hcard : Fintype.card (ExtIdx G) = Fintype.card V + Fintype.card G.edgeSet :=
        Fintype.card_sum
      have h2 := hasAffIndepCard_le_of_surjective_eq Φ hsurj ![1, 0]
        (by
          rintro z ⟨hzP, hzeq⟩
          funext i; fin_cases i
          · exact (mem_pathPolytopeSystem_iff.mp hzP).2
          · exact hzeq) hk
      omega
    have hge1 : 1 ≤ Fintype.card V + Fintype.card G.edgeSet := by
      have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩; omega
    have := affineDim_le_of_forall hle
    omega
  · push Not at h1
    have hV1 : Fintype.card V = 1 := by
      rw [Fintype.card_eq_one_iff]; exact ⟨w, h1⟩
    have hE0 : Fintype.card G.edgeSet = 0 := by
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨e, he⟩ ↦ by
        induction e using Sym2.ind with
        | _ a b => exact G.ne_of_adj he ((h1 a).trans (h1 b).symm)⟩
    have hempty : pathPolytopeSystem G ∩ {z | pathInequalityVec G w K ⬝ᵥ z = 0} = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hzP hdot
      have hKempty : K = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦
        G.ne_of_adj (hKsub hu) (h1 u).symm
      have hCempty : commonNeighborsFinset G (insert w (K : Set V)) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
          have hnot := (mem_commonNeighbors_iff.mp (mem_commonNeighborsFinset_iff.mp hu)).1
          rw [h1 u] at hnot
          exact hnot (Set.mem_insert w _)
      rw [pathInequalityVec_dotProduct G w K hKsub z, pathInequalityLHS_eq,
        hCempty, hKempty] at hdot
      simp only [Finset.sum_empty, mul_zero, add_zero, zero_sub] at hdot
      have heul := (mem_pathPolytopeSystem_iff.mp hzP).2
      rw [eulerFunctional_eq] at heul
      have hv : ∑ v : V, z (.inl v) = z (.inl w) := by
        rw [Finset.sum_eq_single w]
        · intro v _ hvw; exact absurd (h1 v) hvw
        · intro h; exact absurd (Finset.mem_univ w) h
      have he : ∑ e : G.edgeSet, z (.inr e) = 0 :=
        Finset.sum_eq_zero fun e _ ↦ (Fintype.card_eq_zero_iff.mp hE0).elim e
      rw [hv, he, sub_zero] at heul
      linarith
    rw [hempty, hV1, hE0]
    have hle : ∀ k, HasAffIndepCard (∅ : Set (ExtVec G)) k → k ≤ 0 := by
      intro k hk
      cases k with
      | zero => exact le_rfl
      | succ m =>
        obtain ⟨f, hf, _⟩ := hasAffIndepCard_iff.mp hk
        exact (hf 0).elim
    have := affineDim_le_of_forall hle
    omega

/-! ### Backward Direction `(⇐)` and Main Theorem 2.15 -/

/-- Backward direction `(⇐)` of Theorem 2.15: if no connected component of `Gᶜ[C_G(K ∪ {w})]`
is bipartite, then the face `inducedPathPolytope G ∩ {a_{w, K} ⬝ᵥ z = 0}` contains
`|V| + |E| - 1` affinely independent points (all extended incidence vectors of induced paths). -/
private theorem hasAffIndepCard_face_inducedPathPolytope_of_no_bipartite {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (w : V) (K : Finset V)
    (hKsub : (K : Set V) ⊆ G.neighborSet w)
    (hnb : ∀ c : (Gᶜ.induce (commonNeighbors G (insert w (K : Set V)))).ConnectedComponent,
      ¬ c.toSimpleGraph.IsBipartite) :
    HasAffIndepCard (inducedPathPolytope G ∩ {z | pathInequalityVec G w K ⬝ᵥ z = 0})
      (Fintype.card V + Fintype.card G.edgeSet - 1) := by
  classical
  let Cset : Set V := commonNeighbors G (insert w (K : Set V))
  let Cfin : Finset V := commonNeighborsFinset G (insert w (K : Set V))
  let H : SimpleGraph Cset := Gᶜ.induce Cset
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let Rfin : Finset V := (G.neighborFinset w) \ (K ∪ Cfin)
  have hex_nonadj : ∀ u ∈ Rfin, ∃ v ∈ K, ¬ G.Adj u v := by
    intro u hu
    obtain ⟨huN, hunot⟩ := Finset.mem_sdiff.mp hu
    have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp huN
    have hu_notK : u ∉ K := fun h ↦ hunot (Finset.mem_union_left _ h)
    have hu_notC : u ∉ Cset := fun h ↦
      hunot (Finset.mem_union_right _ (mem_commonNeighborsFinset_iff.mpr h))
    rw [mem_commonNeighbors_iff] at hu_notC
    push Not at hu_notC
    have hu_notin : u ∉ insert w (K : Set V) := by
      rintro (rfl | hK)
      · exact G.loopless.irrefl _ hwu
      · exact hu_notK hK
    obtain ⟨v, hv_ins, hnot⟩ := hu_notC hu_notin
    rcases Set.mem_insert_iff.mp hv_ins with rfl | hvK
    · exact absurd hwu.symm hnot
    · exact ⟨v, hvK, hnot⟩
  let pR (u : Rfin) : V := (hex_nonadj u.1 u.2).choose
  have hpR_K : ∀ u : Rfin, pR u ∈ K := fun u ↦ (hex_nonadj u.1 u.2).choose_spec.1
  have hpR_not : ∀ u : Rfin, ¬ G.Adj u.1 (pR u) := fun u ↦ (hex_nonadj u.1 u.2).choose_spec.2
  have hEc_ex : ∀ c : H.ConnectedComponent,
      ∃ E : Finset (Sym2 c), (∀ e ∈ E, e ∈ c.toSimpleGraph.edgeSet) ∧ E.card = Fintype.card c ∧
        ∀ α : Sym2 c → ℝ, (∀ u : c, ∑ e ∈ E, (if u ∈ e then α e else 0) = 0) →
          ∀ e ∈ E, α e = 0 :=
    fun c ↦ exists_fullRank_edgeFinset_of_connected_not_isBipartite
      c.connected_toSimpleGraph (hnb c)
  let Ec (c : H.ConnectedComponent) : Finset (Sym2 c) := (hEc_ex c).choose
  have hEc_sub : ∀ c : H.ConnectedComponent, ∀ e ∈ Ec c, e ∈ c.toSimpleGraph.edgeSet :=
    fun c ↦ (hEc_ex c).choose_spec.1
  have hEc_card : ∀ c : H.ConnectedComponent, (Ec c).card = Fintype.card c :=
    fun c ↦ (hEc_ex c).choose_spec.2.1
  have hEc_ind : ∀ (c : H.ConnectedComponent) (α : Sym2 c → ℝ),
      (∀ u : c, ∑ e ∈ Ec c, (if u ∈ e then α e else 0) = 0) → ∀ e ∈ Ec c, α e = 0 :=
    fun c ↦ (hEc_ex c).choose_spec.2.2
  let epG (e : G.edgeSet) : V × V :=
    ((pairFinset_of_edge e).choose, (pairFinset_of_edge e).choose_spec.choose)
  have hepG_adj : ∀ e : G.edgeSet, G.Adj (epG e).1 (epG e).2 :=
    fun e ↦ (pairFinset_of_edge e).choose_spec.choose_spec.1
  have hepG_eq : ∀ e : G.edgeSet, e.1 = s((epG e).1, (epG e).2) :=
    fun e ↦ (pairFinset_of_edge e).choose_spec.choose_spec.2
  let epC (c : H.ConnectedComponent) (e : Ec c) : c × c :=
    ((pairFinset_of_edge (G := c.toSimpleGraph) ⟨e.1, hEc_sub c e.1 e.2⟩).choose,
     (pairFinset_of_edge (G := c.toSimpleGraph) ⟨e.1, hEc_sub c e.1 e.2⟩).choose_spec.choose)
  have hepC_adj : ∀ (c : H.ConnectedComponent) (e : Ec c),
      c.toSimpleGraph.Adj (epC c e).1 (epC c e).2 := fun c e ↦
    (pairFinset_of_edge (G := c.toSimpleGraph) ⟨e.1, hEc_sub c e.1 e.2⟩).choose_spec.choose_spec.1
  have hepC_eq : ∀ (c : H.ConnectedComponent) (e : Ec c), e.1 = s((epC c e).1, (epC c e).2) :=
    fun c e ↦
      (pairFinset_of_edge (G := c.toSimpleGraph) ⟨e.1, hEc_sub c e.1 e.2⟩).choose_spec.choose_spec.2
  let B1 := {v : V // v ≠ w}
  let B2 := {e : G.edgeSet // w ∉ e.1}
  let B3 := {u : V // u ∈ K}
  let B4 := {u : V // u ∈ Rfin}
  let B5 := Σ c : H.ConnectedComponent, {e : Sym2 c // e ∈ Ec c}
  let Idx := B1 ⊕ B2 ⊕ B3 ⊕ B4 ⊕ B5
  let pathSet : Idx → Finset V := fun idx ↦ match idx with
    | .inl v => {v.1}
    | .inr (.inl e) => {(epG e.1).1, (epG e.1).2}
    | .inr (.inr (.inl u)) => {u.1, w}
    | .inr (.inr (.inr (.inl u))) => {u.1, w, pR u}
    | .inr (.inr (.inr (.inr ⟨c, e⟩))) => {(epC c e).1.1.1, w, (epC c e).2.1.1}
  let vec : Idx → ExtVec G := fun idx ↦ extIncidence G (pathSet idx)
  have hdisj_KC : Disjoint K Cfin := by
    rw [Finset.disjoint_left]
    intro u huK huC
    exact (mem_commonNeighbors_iff.mp (mem_commonNeighborsFinset_iff.mp huC)).1
      (Set.mem_insert_of_mem w huK)
  have htight_mem : ∀ idx : Idx,
      vec idx ∈ inducedPathPolytope G ∩ {z | pathInequalityVec G w K ⬝ᵥ z = 0} := by
    intro idx
    have hP_path : IsInducedPath G (pathSet idx) := by
      rcases idx with v | e | u | u | ⟨c, e⟩
      · exact isInducedPath_singleton G v.1
      · exact isInducedPath_pair (hepG_adj e.1)
      · exact isInducedPath_pair (hKsub u.2).symm
      · have hwu : G.Adj w u.1 := (G.mem_neighborFinset w u.1).mp (Finset.mem_sdiff.mp u.2).1
        have hwp : G.Adj w (pR u) := hKsub (hpR_K u)
        have hne : u.1 ≠ pR u := fun h ↦
          (Finset.mem_sdiff.mp u.2).2 (Finset.mem_union_left _ (h ▸ hpR_K u))
        exact isInducedPath_triple_middle hwu hwp hne (hpR_not u)
      · have hadj : Gᶜ.Adj (epC c e).1.1.1 (epC c e).2.1.1 := hepC_adj c e
        have hx : G.Adj w (epC c e).1.1.1 :=
          ((mem_commonNeighbors_iff.mp (epC c e).1.1.2).2 w (Set.mem_insert w _)).symm
        have hy : G.Adj w (epC c e).2.1.1 :=
          ((mem_commonNeighbors_iff.mp (epC c e).2.1.2).2 w (Set.mem_insert w _)).symm
        exact isInducedPath_triple_middle hx hy hadj.1 hadj.2
    refine ⟨?_, ?_⟩
    · rw [inducedPathPolytope_eq]
      exact subset_convexHull ℝ _ (mem_inducedPathVectors_iff.mpr ⟨pathSet idx, hP_path, rfl⟩)
    rw [Set.mem_ofPred_eq, pathInequalityVec_dotProduct G w K hKsub, pathInequalityLHS_eq]
    rcases idx with v | e | u | u | ⟨c, e⟩
    · have hw_not : w ∉ ({v.1} : Finset V) := by simp [v.2.symm]
      have h0 : ∀ x, edgeVal (extIncidence G {v.1}) w x = 0 := fun x ↦
        edgeVal_extIncidence_of_not fun h ↦ hw_not h.2.1
      simp [vec, pathSet, h0, extIncidence_inl_of_notMem G hw_not]
    · have hw_not : w ∉ ({(epG e.1).1, (epG e.1).2} : Finset V) := by
        intro h
        apply e.2
        rw [hepG_eq e.1, Sym2.mem_iff]
        simpa using h
      have h0 : ∀ x, edgeVal (extIncidence G {(epG e.1).1, (epG e.1).2}) w x = 0 := fun x ↦
        edgeVal_extIncidence_of_not fun h ↦ hw_not h.2.1
      simp [vec, pathSet, h0, extIncidence_inl_of_notMem G hw_not]
    · have hwu : G.Adj w u.1 := hKsub u.2
      have hsumC : ∑ x ∈ Cfin, edgeVal (extIncidence G ({u.1, w} : Finset V)) w x = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ edgeVal_extIncidence_of_not fun ⟨_, _, hxmem⟩ ↦ ?_
        rcases Finset.mem_insert.mp hxmem with rfl | hxw
        · exact Finset.disjoint_left.mp hdisj_KC u.2 hx
        · have hnot := (mem_commonNeighbors_iff.mp (mem_commonNeighborsFinset_iff.mp hx)).1
          rw [Finset.mem_singleton.mp hxw] at hnot
          exact hnot (Set.mem_insert w _)
      have hsumK : ∑ x ∈ K, edgeVal (extIncidence G ({u.1, w} : Finset V)) w x = 1 := by
        rw [Finset.sum_eq_single u.1]
        · exact edgeVal_extIncidence_of_mem hwu (by simp) (by simp)
        · intro x _ hxu
          exact edgeVal_extIncidence_of_not fun ⟨hwx, _, hxmem⟩ ↦ by
            rcases Finset.mem_insert.mp hxmem with rfl | hxw
            · exact hxu rfl
            · exact hwx.ne (Finset.mem_singleton.mp hxw).symm
        · intro hnot; exact absurd u.2 hnot
      change (∑ x ∈ Cfin, edgeVal (extIncidence G ({u.1, w} : Finset V)) w x) +
        2 * (∑ x ∈ K, edgeVal (extIncidence G ({u.1, w} : Finset V)) w x) -
        2 * extIncidence G ({u.1, w} : Finset V) (.inl w) = 0
      rw [hsumC, hsumK, extIncidence_inl_of_mem G (by simp)]; ring
    · have hwu : G.Adj w u.1 := (G.mem_neighborFinset w u.1).mp (Finset.mem_sdiff.mp u.2).1
      have hwp : G.Adj w (pR u) := hKsub (hpR_K u)
      have hu_notK : u.1 ∉ K := fun h ↦ (Finset.mem_sdiff.mp u.2).2 (Finset.mem_union_left _ h)
      have hu_notC : u.1 ∉ Cfin := fun h ↦ (Finset.mem_sdiff.mp u.2).2 (Finset.mem_union_right _ h)
      have hsumC : ∑ x ∈ Cfin, edgeVal (extIncidence G ({u.1, w, pR u} : Finset V)) w x = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ edgeVal_extIncidence_of_not fun ⟨hwx, _, hxmem⟩ ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
        rcases hxmem with rfl | rfl | rfl
        · exact hu_notC hx
        · exact G.loopless.irrefl _ hwx
        · exact Finset.disjoint_left.mp hdisj_KC (hpR_K u) hx
      have hsumK : ∑ x ∈ K, edgeVal (extIncidence G ({u.1, w, pR u} : Finset V)) w x = 1 := by
        rw [Finset.sum_eq_single (pR u)]
        · exact edgeVal_extIncidence_of_mem hwp (by simp) (by simp)
        · intro x hxK hxp
          exact edgeVal_extIncidence_of_not fun ⟨hwx, _, hxmem⟩ ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
            rcases hxmem with rfl | rfl | rfl
            · exact hu_notK hxK
            · exact G.loopless.irrefl _ hwx
            · exact hxp rfl
        · intro hnot; exact absurd (hpR_K u) hnot
      change (∑ x ∈ Cfin, edgeVal (extIncidence G ({u.1, w, pR u} : Finset V)) w x) +
        2 * (∑ x ∈ K, edgeVal (extIncidence G ({u.1, w, pR u} : Finset V)) w x) -
        2 * extIncidence G ({u.1, w, pR u} : Finset V) (.inl w) = 0
      rw [hsumC, hsumK, extIncidence_inl_of_mem G (by simp)]; ring
    · let a := (epC c e).1.1.1
      let b := (epC c e).2.1.1
      have haC : a ∈ Cfin := mem_commonNeighborsFinset_iff.mpr (epC c e).1.1.2
      have hbC : b ∈ Cfin := mem_commonNeighborsFinset_iff.mpr (epC c e).2.1.2
      have hwa : G.Adj w a :=
        ((mem_commonNeighbors_iff.mp (epC c e).1.1.2).2 w (Set.mem_insert w _)).symm
      have hwb : G.Adj w b :=
        ((mem_commonNeighbors_iff.mp (epC c e).2.1.2).2 w (Set.mem_insert w _)).symm
      have hab_ne : a ≠ b := (hepC_adj c e).1
      have hsumK : ∑ x ∈ K, edgeVal (extIncidence G ({a, w, b} : Finset V)) w x = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ edgeVal_extIncidence_of_not fun ⟨hwx, _, hxmem⟩ ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
        rcases hxmem with rfl | rfl | rfl
        · exact Finset.disjoint_left.mp hdisj_KC hx haC
        · exact G.loopless.irrefl _ hwx
        · exact Finset.disjoint_left.mp hdisj_KC hx hbC
      have hsumC : ∑ x ∈ Cfin, edgeVal (extIncidence G ({a, w, b} : Finset V)) w x = 2 := by
        have hsub : ({a, b} : Finset V) ⊆ Cfin := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact haC
          · exact (Finset.mem_singleton.mp hx') ▸ hbC
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair hab_ne,
            edgeVal_extIncidence_of_mem hwa (by simp) (by simp),
            edgeVal_extIncidence_of_mem hwb (by simp) (by simp)]
          ring
        · intro x _ hxnot
          exact edgeVal_extIncidence_of_not fun ⟨hwx, _, hxmem⟩ ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
            rcases hxmem with rfl | rfl | rfl
            · exact hxnot (by simp)
            · exact G.loopless.irrefl _ hwx
            · exact hxnot (by simp)
      change (∑ x ∈ Cfin, edgeVal (extIncidence G ({a, w, b} : Finset V)) w x) +
        2 * (∑ x ∈ K, edgeVal (extIncidence G ({a, w, b} : Finset V)) w x) -
        2 * extIncidence G ({a, w, b} : Finset V) (.inl w) = 0
      rw [hsumC, hsumK, extIncidence_inl_of_mem G (by simp)]; ring
  have hli : LinearIndependent ℝ vec := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum
    have hcoeff_at : ∀ idx₀ : ExtIdx G, ∑ i : Idx, coeff i * vec i idx₀ = 0 := by
      intro idx₀
      have h := congrFun hsum idx₀
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    have hsplit_sum : ∀ f : Idx → ℝ,
        ∑ i : Idx, f i =
          (∑ v : B1, f (.inl v)) + (∑ e : B2, f (.inr (.inl e))) +
          (∑ u : B3, f (.inr (.inr (.inl u)))) + (∑ u : B4, f (.inr (.inr (.inr (.inl u))))) +
          (∑ x : B5, f (.inr (.inr (.inr (.inr x))))) := by
      intro f
      simp only [Idx, Fintype.sum_sum_type]; ring
    have hedge_w : ∀ (W : Finset V) {z : V} (hwz : G.Adj w z),
        extIncidence G W (.inr ⟨s(w, z), G.mem_edgeSet.mpr hwz⟩) =
          if w ∈ W ∧ z ∈ W then 1 else 0 := by
      intro W z hwz
      have h1 : extIncidence G W (.inr ⟨s(w, z), G.mem_edgeSet.mpr hwz⟩) =
          edgeVal (extIncidence G W) w z := (edgeVal_of_adj (extIncidence G W) hwz).symm
      rw [h1, edgeVal_extIncidence]
      by_cases h : w ∈ W ∧ z ∈ W <;> simp [hwz, h]
    have hB5 : ∀ x : B5, coeff (.inr (.inr (.inr (.inr x)))) = 0 := by
      rintro ⟨c, e⟩
      let α : Sym2 c → ℝ := fun e' ↦
        if h : e' ∈ Ec c then coeff (.inr (.inr (.inr (.inr ⟨c, ⟨e', h⟩⟩)))) else 0
      have hα_zero : ∀ u : c, ∑ e' ∈ Ec c, (if u ∈ e' then α e' else 0) = 0 := by
        intro u
        have hwu : G.Adj w u.1.1 :=
          ((mem_commonNeighbors_iff.mp u.1.2).2 w (Set.mem_insert w _)).symm
        have huCfin : u.1.1 ∈ Cfin := mem_commonNeighborsFinset_iff.mpr u.1.2
        have h0 := hcoeff_at (.inr ⟨s(w, u.1.1), G.mem_edgeSet.mpr hwu⟩)
        rw [hsplit_sum] at h0
        have h1 : ∑ v : B1, coeff (.inl v) *
            vec (.inl v) (.inr ⟨s(w, u.1.1), G.mem_edgeSet.mpr hwu⟩) = 0 :=
          Finset.sum_eq_zero fun v _ ↦ by simp [vec, pathSet, extIncidence_singleton_inr_eq_zero]
        have h2 : ∑ e' : B2, coeff (.inr (.inl e')) *
            vec (.inr (.inl e')) (.inr ⟨s(w, u.1.1), G.mem_edgeSet.mpr hwu⟩) = 0 :=
          Finset.sum_eq_zero fun e' _ ↦ by
            have hwnot : w ∉ ({(epG e'.1).1, (epG e'.1).2} : Finset V) := fun h ↦
              e'.2 (by rw [hepG_eq e'.1, Sym2.mem_iff]; simpa using h)
            simp [vec, pathSet, hedge_w _ hwu, hwnot]
        have h3 : ∑ v : B3, coeff (.inr (.inr (.inl v))) *
            vec (.inr (.inr (.inl v))) (.inr ⟨s(w, u.1.1), G.mem_edgeSet.mpr hwu⟩) = 0 :=
          Finset.sum_eq_zero fun v _ ↦ by
            have hnot : u.1.1 ∉ ({v.1, w} : Finset V) := by
              intro h; rcases Finset.mem_insert.mp h with h1' | h2'
              · exact Finset.disjoint_left.mp hdisj_KC (h1' ▸ v.2) huCfin
              · exact hwu.ne (Finset.mem_singleton.mp h2').symm
            simp [vec, pathSet, hedge_w _ hwu, hnot]
        have h4 : ∑ v : B4, coeff (.inr (.inr (.inr (.inl v)))) *
            vec (.inr (.inr (.inr (.inl v)))) (.inr ⟨s(w, u.1.1), G.mem_edgeSet.mpr hwu⟩) = 0 :=
          Finset.sum_eq_zero fun v _ ↦ by
            have hnot : u.1.1 ∉ ({v.1, w, pR v} : Finset V) := by
              intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h1' | h2' | h3'
              · exact (Finset.mem_sdiff.mp v.2).2 (Finset.mem_union_right _ (h1' ▸ huCfin))
              · exact hwu.ne h2'.symm
              · exact Finset.disjoint_left.mp hdisj_KC (h3' ▸ hpR_K v) huCfin
            simp [vec, pathSet, hedge_w _ hwu, hnot]
        rw [h1, h2, h3, h4, zero_add, zero_add, zero_add, zero_add, Fintype.sum_sigma] at h0
        have hc_only : ∑ c' : H.ConnectedComponent, ∑ e' : {e // e ∈ Ec c'},
              coeff (.inr (.inr (.inr (.inr ⟨c', e'⟩)))) *
                vec (.inr (.inr (.inr (.inr ⟨c', e'⟩))))
                  (.inr ⟨s(w, u.1.1), G.mem_edgeSet.mpr hwu⟩) =
            ∑ e' ∈ Ec c, (if u ∈ e' then α e' else 0) := by
          rw [Finset.sum_eq_single c]
          · rw [← Finset.sum_attach (Ec c)]
            refine Finset.sum_congr rfl fun e' _ ↦ ?_
            have hiff : (w ∈ ({(epC c e').1.1.1, w, (epC c e').2.1.1} : Finset V) ∧
                u.1.1 ∈ ({(epC c e').1.1.1, w, (epC c e').2.1.1} : Finset V)) ↔ u ∈ e'.1 := by
              rw [hepC_eq c e', Sym2.mem_iff]
              simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, true_and]
              constructor
              · rintro (h | h | h)
                · exact Or.inl (Subtype.ext (Subtype.ext h))
                · exact absurd h hwu.ne.symm
                · exact Or.inr (Subtype.ext (Subtype.ext h))
              · rintro (rfl | rfl)
                · exact Or.inl rfl
                · exact Or.inr (Or.inr rfl)
            simp only [vec, pathSet, hedge_w _ hwu, α, e'.2, dite_true, hiff]
            split_ifs <;> ring
          · intro c' _ hc'ne
            refine Finset.sum_eq_zero fun e' _ ↦ ?_
            have hnot : u.1.1 ∉ ({(epC c' e').1.1.1, w, (epC c' e').2.1.1} : Finset V) := by
              intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h1' | h2' | h3'
              · have heq : u.1 = (epC c' e').1.1 := Subtype.ext h1'
                have hc1 : H.connectedComponentMk u.1 = c := u.2
                have hc2 : H.connectedComponentMk u.1 = c' := heq ▸ (epC c' e').1.2
                exact hc'ne (hc2.symm.trans hc1)
              · exact hwu.ne h2'.symm
              · have heq : u.1 = (epC c' e').2.1 := Subtype.ext h3'
                have hc1 : H.connectedComponentMk u.1 = c := u.2
                have hc2 : H.connectedComponentMk u.1 = c' := heq ▸ (epC c' e').2.2
                exact hc'ne (hc2.symm.trans hc1)
            simp [vec, pathSet, hedge_w _ hwu, hnot]
          · intro h; exact absurd (Finset.mem_univ c) h
        rw [hc_only] at h0
        exact h0
      have hres := hEc_ind c α hα_zero e.1 e.2
      simpa [α, e.2] using hres
    have hB4 : ∀ u : B4, coeff (.inr (.inr (.inr (.inl u)))) = 0 := by
      intro u
      have hwu : G.Adj w u.1 := (G.mem_neighborFinset w u.1).mp (Finset.mem_sdiff.mp u.2).1
      have hu_notK : u.1 ∉ K := fun h ↦ (Finset.mem_sdiff.mp u.2).2 (Finset.mem_union_left _ h)
      have h0 := hcoeff_at (.inr ⟨s(w, u.1), G.mem_edgeSet.mpr hwu⟩)
      rw [hsplit_sum] at h0
      have h1 : ∑ v : B1, coeff (.inl v) *
          vec (.inl v) (.inr ⟨s(w, u.1), G.mem_edgeSet.mpr hwu⟩) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by simp [vec, pathSet, extIncidence_singleton_inr_eq_zero]
      have h2 : ∑ e' : B2, coeff (.inr (.inl e')) *
          vec (.inr (.inl e')) (.inr ⟨s(w, u.1), G.mem_edgeSet.mpr hwu⟩) = 0 :=
        Finset.sum_eq_zero fun e' _ ↦ by
          have hwnot : w ∉ ({(epG e'.1).1, (epG e'.1).2} : Finset V) := fun h ↦
            e'.2 (by rw [hepG_eq e'.1, Sym2.mem_iff]; simpa using h)
          simp [vec, pathSet, hedge_w _ hwu, hwnot]
      have h3 : ∑ v : B3, coeff (.inr (.inr (.inl v))) *
          vec (.inr (.inr (.inl v))) (.inr ⟨s(w, u.1), G.mem_edgeSet.mpr hwu⟩) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by
          have hnot : u.1 ∉ ({v.1, w} : Finset V) := by
            intro h; rcases Finset.mem_insert.mp h with h1' | h2'
            · exact hu_notK (h1' ▸ v.2)
            · exact hwu.ne (Finset.mem_singleton.mp h2').symm
          simp [vec, pathSet, hedge_w _ hwu, hnot]
      have h5 : ∑ x : B5, coeff (.inr (.inr (.inr (.inr x)))) *
          vec (.inr (.inr (.inr (.inr x)))) (.inr ⟨s(w, u.1), G.mem_edgeSet.mpr hwu⟩) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp [hB5 x]
      have h4 : ∑ v : B4, coeff (.inr (.inr (.inr (.inl v)))) *
          vec (.inr (.inr (.inr (.inl v)))) (.inr ⟨s(w, u.1), G.mem_edgeSet.mpr hwu⟩) =
          coeff (.inr (.inr (.inr (.inl u)))) := by
        rw [Finset.sum_eq_single u]
        · simp [vec, pathSet, hedge_w _ hwu]
        · intro v _ hne
          have hnot : u.1 ∉ ({v.1, w, pR v} : Finset V) := by
            intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h1' | h2' | h3'
            · exact hne (Subtype.ext h1'.symm)
            · exact hwu.ne h2'.symm
            · exact hu_notK (h3' ▸ hpR_K v)
          simp [vec, pathSet, hedge_w _ hwu, hnot]
        · intro h; exact absurd (Finset.mem_univ u) h
      rw [h1, h2, h3, h4, h5] at h0; linarith
    have hB3 : ∀ u : B3, coeff (.inr (.inr (.inl u))) = 0 := by
      intro u
      have hwu : G.Adj w u.1 := hKsub u.2
      have h0 := hcoeff_at (.inr ⟨s(w, u.1), G.mem_edgeSet.mpr hwu⟩)
      rw [hsplit_sum] at h0
      have h1 : ∑ v : B1, coeff (.inl v) *
          vec (.inl v) (.inr ⟨s(w, u.1), G.mem_edgeSet.mpr hwu⟩) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by simp [vec, pathSet, extIncidence_singleton_inr_eq_zero]
      have h2 : ∑ e' : B2, coeff (.inr (.inl e')) *
          vec (.inr (.inl e')) (.inr ⟨s(w, u.1), G.mem_edgeSet.mpr hwu⟩) = 0 :=
        Finset.sum_eq_zero fun e' _ ↦ by
          have hwnot : w ∉ ({(epG e'.1).1, (epG e'.1).2} : Finset V) := fun h ↦
            e'.2 (by rw [hepG_eq e'.1, Sym2.mem_iff]; simpa using h)
          simp [vec, pathSet, hedge_w _ hwu, hwnot]
      have h4 : ∑ v : B4, coeff (.inr (.inr (.inr (.inl v)))) *
          vec (.inr (.inr (.inr (.inl v)))) (.inr ⟨s(w, u.1), G.mem_edgeSet.mpr hwu⟩) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by simp [hB4 v]
      have h5 : ∑ x : B5, coeff (.inr (.inr (.inr (.inr x)))) *
          vec (.inr (.inr (.inr (.inr x)))) (.inr ⟨s(w, u.1), G.mem_edgeSet.mpr hwu⟩) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp [hB5 x]
      have h3 : ∑ v : B3, coeff (.inr (.inr (.inl v))) *
          vec (.inr (.inr (.inl v))) (.inr ⟨s(w, u.1), G.mem_edgeSet.mpr hwu⟩) =
          coeff (.inr (.inr (.inl u))) := by
        rw [Finset.sum_eq_single u]
        · simp [vec, pathSet, hedge_w _ hwu]
        · intro v _ hne
          have hnot : u.1 ∉ ({v.1, w} : Finset V) := by
            intro h; rcases Finset.mem_insert.mp h with h1' | h2'
            · exact hne (Subtype.ext h1'.symm)
            · exact hwu.ne (Finset.mem_singleton.mp h2').symm
          simp [vec, pathSet, hedge_w _ hwu, hnot]
        · intro h; exact absurd (Finset.mem_univ u) h
      rw [h1, h2, h3, h4, h5] at h0; linarith
    have hB2 : ∀ e : B2, coeff (.inr (.inl e)) = 0 := by
      intro e
      have h0 := hcoeff_at (.inr e.1)
      rw [hsplit_sum] at h0
      have h1 : ∑ v : B1, coeff (.inl v) * vec (.inl v) (.inr e.1) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by simp [vec, pathSet, extIncidence_singleton_inr_eq_zero]
      have h3 : ∑ v : B3, coeff (.inr (.inr (.inl v))) *
          vec (.inr (.inr (.inl v))) (.inr e.1) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by simp [hB3 v]
      have h4 : ∑ v : B4, coeff (.inr (.inr (.inr (.inl v)))) *
          vec (.inr (.inr (.inr (.inl v)))) (.inr e.1) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by simp [hB4 v]
      have h5 : ∑ x : B5, coeff (.inr (.inr (.inr (.inr x)))) *
          vec (.inr (.inr (.inr (.inr x)))) (.inr e.1) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp [hB5 x]
      have h2 : ∑ e' : B2, coeff (.inr (.inl e')) * vec (.inr (.inl e')) (.inr e.1) =
          coeff (.inr (.inl e)) := by
        rw [Finset.sum_eq_single e]
        · simp [vec, pathSet, extIncidence_pair_inr_eq (hepG_adj e.1), hepG_eq e.1]
        · intro e' _ hne
          have hne' : e.1.1 ≠ s((epG e'.1).1, (epG e'.1).2) := by
            rw [← hepG_eq e'.1]; exact fun h' ↦ hne (Subtype.ext (Subtype.ext h'.symm))
          simp [vec, pathSet, extIncidence_pair_inr_eq (hepG_adj e'.1), hne']
        · intro h; exact absurd (Finset.mem_univ e) h
      rw [h1, h2, h3, h4, h5] at h0; linarith
    intro i
    rcases i with v | e | u | u | x
    · have h0 := hcoeff_at (.inl v.1)
      rw [hsplit_sum] at h0
      have h2 : ∑ e' : B2, coeff (.inr (.inl e')) * vec (.inr (.inl e')) (.inl v.1) = 0 :=
        Finset.sum_eq_zero fun e' _ ↦ by simp [hB2 e']
      have h3 : ∑ u : B3, coeff (.inr (.inr (.inl u))) *
          vec (.inr (.inr (.inl u))) (.inl v.1) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by simp [hB3 u]
      have h4 : ∑ u : B4, coeff (.inr (.inr (.inr (.inl u)))) *
          vec (.inr (.inr (.inr (.inl u)))) (.inl v.1) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by simp [hB4 u]
      have h5 : ∑ x : B5, coeff (.inr (.inr (.inr (.inr x)))) *
          vec (.inr (.inr (.inr (.inr x)))) (.inl v.1) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp [hB5 x]
      have h1 : ∑ v' : B1, coeff (.inl v') * vec (.inl v') (.inl v.1) = coeff (.inl v) := by
        rw [Finset.sum_eq_single v]
        · simp [vec, pathSet, extIncidence_inl]
        · intro v' _ hne
          have hvne : v.1 ≠ v'.1 := fun h ↦ hne (Subtype.ext h.symm)
          simp [vec, pathSet, extIncidence_inl, hvne]
        · intro h; exact absurd (Finset.mem_univ v) h
      rw [h1, h2, h3, h4, h5] at h0; linarith
    · exact hB2 e
    · exact hB3 u
    · exact hB4 u
    · exact hB5 x
  have hcard_B1 : Fintype.card B1 = Fintype.card V - 1 := by
    simp [B1, Fintype.card_subtype_compl]
  have hcard_B5 : Fintype.card B5 = Cfin.card := by
    calc Fintype.card B5
        = ∑ c : H.ConnectedComponent, Fintype.card {e : Sym2 c // e ∈ Ec c} := Fintype.card_sigma
      _ = ∑ c : H.ConnectedComponent, Fintype.card c :=
          Finset.sum_congr rfl fun c _ ↦ by rw [Fintype.card_coe, hEc_card c]
      _ = Fintype.card (Σ c : H.ConnectedComponent, c) := Fintype.card_sigma.symm
      _ = Fintype.card Cset := by
          refine Fintype.card_congr
            { toFun := fun p ↦ p.2.1
              invFun := fun x ↦ ⟨H.connectedComponentMk x, ⟨x, rfl⟩⟩
              left_inv := fun ⟨c, ⟨x, hx⟩⟩ ↦ by
                have hc : H.connectedComponentMk x = c := hx
                subst hc; rfl
              right_inv := fun _ ↦ rfl }
      _ = Cfin.card := by
          rw [← Fintype.card_coe Cfin]
          exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦
            mem_commonNeighborsFinset_iff.symm)
  have hcard_N : Fintype.card B3 + Fintype.card B4 + Fintype.card B5 =
      (G.neighborFinset w).card := by
    rw [Fintype.card_coe K, Fintype.card_coe Rfin, hcard_B5]
    have hsubN : K ∪ Cfin ⊆ G.neighborFinset w := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_union.mp hu with huK | huC
      · exact hKsub huK
      · exact ((mem_commonNeighbors_iff.mp (mem_commonNeighborsFinset_iff.mp huC)).2
          w (Set.mem_insert w _)).symm
    have hsum := Finset.card_sdiff_add_card_eq_card hsubN
    rw [Finset.card_union_of_disjoint hdisj_KC] at hsum
    change K.card + ((G.neighborFinset w) \ (K ∪ Cfin)).card + Cfin.card = _
    omega
  have hcard_E : Fintype.card B2 + (G.neighborFinset w).card = Fintype.card G.edgeSet := by
    have hinc_eq : Fintype.card {e : G.edgeSet // w ∈ e.1} = (G.neighborFinset w).card := by
      rw [← Fintype.card_coe (G.neighborFinset w)]
      refine Fintype.card_congr
        { toFun := fun e ↦
            have hex : ∃ u ∈ G.neighborFinset w, e.1.1 = s(w, u) := by
              rcases e with ⟨⟨e, he⟩, hwe⟩
              induction e using Sym2.ind with
              | _ a b =>
                rcases Sym2.mem_iff.mp hwe with rfl | rfl
                · exact ⟨b, (G.mem_neighborFinset w b).mpr he, rfl⟩
                · exact ⟨a, (G.mem_neighborFinset w a).mpr he.symm, Sym2.eq_swap⟩
            ⟨hex.choose, hex.choose_spec.1⟩
          invFun := fun u ↦
            ⟨⟨s(w, u.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset w u.1).mp u.2)⟩,
              Sym2.mem_mk_left w u.1⟩
          left_inv := fun e ↦ by
            apply Subtype.ext; apply Subtype.ext
            have hex : ∃ u ∈ G.neighborFinset w, e.1.1 = s(w, u) := by
              rcases e with ⟨⟨e, he⟩, hwe⟩
              induction e using Sym2.ind with
              | _ a b =>
                rcases Sym2.mem_iff.mp hwe with rfl | rfl
                · exact ⟨b, (G.mem_neighborFinset w b).mpr he, rfl⟩
                · exact ⟨a, (G.mem_neighborFinset w a).mpr he.symm, Sym2.eq_swap⟩
            exact hex.choose_spec.2.symm
          right_inv := fun u ↦ by
            apply Subtype.ext
            have hex : ∃ v ∈ G.neighborFinset w, s(w, u.1) = s(w, v) := ⟨u.1, u.2, rfl⟩
            have heq := hex.choose_spec.2
            rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h2⟩
            · exact h.symm
            · exact absurd h2.symm ((G.mem_neighborFinset w u.1).mp u.2).ne }
    have hcomp :
        Fintype.card B2 = Fintype.card G.edgeSet - Fintype.card {e : G.edgeSet // w ∈ e.1} :=
      Fintype.card_subtype_compl (fun e : G.edgeSet ↦ w ∈ e.1)
    have hle : Fintype.card {e : G.edgeSet // w ∈ e.1} ≤ Fintype.card G.edgeSet :=
      Fintype.card_subtype_le _
    omega
  have hcard_Idx : Fintype.card Idx = Fintype.card V + Fintype.card G.edgeSet - 1 := by
    have hposV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
    simp only [Idx, Fintype.card_sum]
    omega
  let eqv := (Fintype.equivFin Idx).trans (finCongr hcard_Idx)
  exact hasAffIndepCard_iff.mpr ⟨vec ∘ eqv.symm, fun i ↦ htight_mem _,
    affineIndependent_of_linearIndependent (hli.comp eqv.symm eqv.symm.injective)⟩

/-- **Theorem 2.15** (`the:facetorbit`, `main.tex:816-840`, for `𝒫(G)`):
Given any finite graph `G`, a vertex `w`, and a clique `K ⊆ N(w)`, the associated inequality (6)
defines a facet of `𝒫(G)` if and only if no connected component of `Gᶜ[C_G(K ∪ {w})]` is
bipartite. -/
theorem pathInequality_isFacet_iff_pathPolytopeSystem {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (w : V) (K : Finset V)
    (hKsub : (K : Set V) ⊆ G.neighborSet w) (hKcl : G.IsClique (K : Set V)) :
    IsFacetDefining (pathPolytopeSystem G) (pathInequalityVec G w K) 0 ↔
      ∀ c : (Gᶜ.induce (commonNeighbors G (insert w (K : Set V)))).ConnectedComponent,
        ¬ c.toSimpleGraph.IsBipartite := by
  have : Nonempty V := ⟨w⟩
  rw [isFacetDefining_iff, affineDim_pathPolytopeSystem G]
  constructor
  · rintro ⟨_, hdim⟩
    by_contra hnot
    push Not at hnot
    have hle := affineDim_face_le_of_exists_bipartite_component G w K hKsub hKcl hnot
    omega
  · intro hnb
    refine ⟨pathInequality_valid_pathPolytopeSystem G w K hKsub hKcl, ?_⟩
    have hupper := affineDim_face_le_pred G w K hKsub
    have hcard_P : HasAffIndepCard
        (pathPolytopeSystem G ∩ {z | pathInequalityVec G w K ⬝ᵥ z = 0})
        (Fintype.card V + Fintype.card G.edgeSet - 1) := by
      obtain ⟨f, hf, hind⟩ := hasAffIndepCard_iff.mp
        (hasAffIndepCard_face_inducedPathPolytope_of_no_bipartite G w K hKsub hnb)
      exact hasAffIndepCard_iff.mpr
        ⟨f, fun i ↦ ⟨inducedPathPolytope_subset_pathPolytopeSystem G (hf i).1, (hf i).2⟩, hind⟩
    have hlower := le_affineDim_of_hasAffIndepCard hcard_P
    have hposV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
    omega

/-- **Theorem 2.15** (`the:facetorbit`, `main.tex:816-840`, for `inducedPathPolytope G`):
Given any finite graph `G`, a vertex `w`, and a clique `K ⊆ N(w)`, the associated inequality (6)
defines a facet of the induced path polytope of `G` if and only if no connected component of
`Gᶜ[C_G(K ∪ {w})]` is bipartite. -/
theorem pathInequality_isFacet_iff_inducedPathPolytope {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (w : V) (K : Finset V)
    (hKsub : (K : Set V) ⊆ G.neighborSet w) (hKcl : G.IsClique (K : Set V)) :
    IsFacetDefining (inducedPathPolytope G) (pathInequalityVec G w K) 0 ↔
      ∀ c : (Gᶜ.induce (commonNeighbors G (insert w (K : Set V)))).ConnectedComponent,
        ¬ c.toSimpleGraph.IsBipartite := by
  have : Nonempty V := ⟨w⟩
  rw [isFacetDefining_iff, affineDim_inducedPathPolytope G]
  have hface_sub : inducedPathPolytope G ∩ {z | pathInequalityVec G w K ⬝ᵥ z = 0} ⊆
      pathPolytopeSystem G ∩ {z | pathInequalityVec G w K ⬝ᵥ z = 0} :=
    Set.inter_subset_inter_left _ (inducedPathPolytope_subset_pathPolytopeSystem G)
  have hdim_mono : affineDim (inducedPathPolytope G ∩ {z | pathInequalityVec G w K ⬝ᵥ z = 0}) ≤
      affineDim (pathPolytopeSystem G ∩ {z | pathInequalityVec G w K ⬝ᵥ z = 0}) := by
    rw [affineDim_eq, affineDim_eq]
    have hle : sSup {k : ℕ | HasAffIndepCard
          (inducedPathPolytope G ∩ {z | pathInequalityVec G w K ⬝ᵥ z = 0}) k} ≤
        sSup {k : ℕ | HasAffIndepCard
          (pathPolytopeSystem G ∩ {z | pathInequalityVec G w K ⬝ᵥ z = 0}) k} := by
      refine csSup_le ⟨0, hasAffIndepCard_zero _⟩ fun k hk ↦
        le_csSup (bddAbove_hasAffIndepCard _) ?_
      obtain ⟨f, hf, hind⟩ := hasAffIndepCard_iff.mp hk
      exact hasAffIndepCard_iff.mpr ⟨f, fun i ↦ hface_sub (hf i), hind⟩
    omega
  constructor
  · rintro ⟨_, hdim⟩
    by_contra hnot
    push Not at hnot
    have hle := affineDim_face_le_of_exists_bipartite_component G w K hKsub hKcl hnot
    omega
  · intro hnb
    refine ⟨pathInequality_valid_inducedPathPolytope G w K hKsub hKcl, ?_⟩
    have hupper := le_trans hdim_mono (affineDim_face_le_pred G w K hKsub)
    have hlower := le_affineDim_of_hasAffIndepCard
      (hasAffIndepCard_face_inducedPathPolytope_of_no_bipartite G w K hKsub hnb)
    have hposV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
    omega

end Papers.arxiv_2512_08554
