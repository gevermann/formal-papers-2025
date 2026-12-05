module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05861.Defs
public import Papers.arxiv_2504_05861.AxisAlignedBoxes1D

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: 3-Hop Spanners & Biclique Covers for Axis-Aligned Boxes (`arXiv:2504.05861`)

This module formalizes:
1. The slab divide-and-conquer recursion of Section 4 (`main.tex:773-807`), proving an
   `O_d(n * (log n)^{d - 1})` 3-hop spanner for any `n` axis-aligned boxes in `ℝ^d`.
2. A range-tree / slab biclique cover of weight `O_d((|U| + |V|) * (log (|U| + |V|))^d)` for
   bipartite intersection graphs of axis-aligned boxes in `ℝ^d` (used in `thm:2hop:fatbox`,
   Section 3.2, `main.tex:748-764`).

## Main results

* `exists_threeHopSpanner_bipartite_boxes`: `O_d((|U|+|V|) * (log(|U|+|V|)+1)^{d-1})` 3-hop
  spanner for bipartite axis-aligned box intersection graphs in `ℝ^d` (`d ≥ 1`).
* `thm_3hop_boxes`: Section 4 Theorem (`main.tex:773-807`) — every set of `n` axis-aligned boxes
  in `ℝ^d` (`d ≥ 1`) has a 3-hop spanner with `O_d(n * (log n)^{d - 1})` edges.
* `exists_biclique_cover_boxes`: biclique cover of weight `O_d((|U|+|V|) * (log(|U|+|V|)+1)^d)`
  for bipartite axis-aligned box intersection graphs in `ℝ^d`.
-/

public section

namespace Papers.arxiv_2504_05861

open SimpleGraph

/-- Inductive slab construction: for every `d ≥ 1`, any bipartite intersection graph of axis-aligned
boxes in `ℝ^d` on `S ⊆ U` and `T ⊆ V` admits a 3-hop spanner of size at most
`6 * 10 ^ (d - 1) * (2 * (S.card + T.card)) * (Nat.log 2 (2 * (S.card + T.card)) + d) ^ (d - 1)`. -/
theorem exists_threeHopSpanner_bipartite_boxes :
    ∀ (d : ℕ), 1 ≤ d →
      ∀ {U V : Type*}
        (B₁ : U → AxisAlignedBox d) (B₂ : V → AxisAlignedBox d) (S : Finset U) (T : Finset V),
        ∃ H : SimpleGraph (U ⊕ V),
          IsHopSpanner
            (bipartiteGraph fun u v ↦ u ∈ S ∧ v ∈ T ∧ ((B₁ u).toSet ∩ (B₂ v).toSet).Nonempty)
            3 H ∧
          H.edgeSet.ncard ≤
            6 * 10 ^ (d - 1) * (2 * (S.card + T.card)) *
              (Nat.log 2 (2 * (S.card + T.card)) + d) ^ (d - 1) := by
  intro d hd
  match d, hd with
  | 0, hd => omega
  | 1, _ =>
      intro U V B₁ B₂ S T
      obtain ⟨H, hH_span, hH_card⟩ := exists_threeHopSpanner_intervals_1d
        (fun u ↦ (B₁ u).lo 0) (fun u ↦ (B₁ u).hi 0)
        (fun v ↦ (B₂ v).lo 0) (fun v ↦ (B₂ v).hi 0)
        (fun u ↦ (B₁ u).le 0) (fun v ↦ (B₂ v).le 0) S T
      have hGeq :
          (bipartiteGraph fun u v ↦ u ∈ S ∧ v ∈ T ∧
            max ((B₁ u).lo 0) ((B₂ v).lo 0) ≤ min ((B₁ u).hi 0) ((B₂ v).hi 0)) =
          (bipartiteGraph fun u v ↦ u ∈ S ∧ v ∈ T ∧ ((B₁ u).toSet ∩ (B₂ v).toSet).Nonempty) := by
        ext x y
        rcases x with u | v <;> rcases y with u' | v'
        · rfl
        · simp only [bipartiteGraph_adj_inl_inr, AxisAlignedBox.nonempty_inter_iff,
          Fin.forall_fin_one]
        · simp only [bipartiteGraph_adj_inr_inl, AxisAlignedBox.nonempty_inter_iff,
          Fin.forall_fin_one]
        · rfl
      rw [hGeq] at hH_span
      refine ⟨H, hH_span, ?_⟩
      simp only [Nat.sub_self, pow_zero, mul_one]
      omega
  | d + 2, _ =>
      have ih_dim := @exists_threeHopSpanner_bipartite_boxes (d + 1) (by omega)
      intro U V B₁ B₂ S T
      classical
      have hslab : ∀ (K : ℕ) (S' : Finset U) (T' : Finset V) (a b : ℝ),
          (∀ u ∈ S', (a < (B₁ u).lo (Fin.last (d + 1)) ∧ (B₁ u).lo (Fin.last (d + 1)) < b) ∨
            (a < (B₁ u).hi (Fin.last (d + 1)) ∧ (B₁ u).hi (Fin.last (d + 1)) < b)) →
          (∀ v ∈ T', (a < (B₂ v).lo (Fin.last (d + 1)) ∧ (B₂ v).lo (Fin.last (d + 1)) < b) ∨
            (a < (B₂ v).hi (Fin.last (d + 1)) ∧ (B₂ v).hi (Fin.last (d + 1)) < b)) →
          slabEndpointCount B₁ B₂ S' T' a b = K →
          ∃ H : SimpleGraph (U ⊕ V),
            IsHopSpanner
              (bipartiteGraph fun u v ↦ u ∈ S' ∧ v ∈ T' ∧ ((B₁ u).toSet ∩ (B₂ v).toSet).Nonempty)
              3 H ∧
            H.edgeSet.ncard ≤ 6 * 10 ^ (d + 1) * K * (Nat.log 2 K + (d + 2)) ^ (d + 1) := by
        intro K
        induction K using Nat.strong_induction_on with
        | ind K ihK =>
          intro S' T' a b hS'short hT'short hK
          -- Each short box contributes ≥ 1 to K, so S'.card + T'.card ≤ K
          have hST_le_K : S'.card + T'.card ≤ K := by
            have hS_le : S'.card ≤
                (S'.filter fun u ↦ a < (B₁ u).lo (Fin.last (d + 1)) ∧
                  (B₁ u).lo (Fin.last (d + 1)) < b).card +
                (S'.filter fun u ↦ a < (B₁ u).hi (Fin.last (d + 1)) ∧
                  (B₁ u).hi (Fin.last (d + 1)) < b).card := by
              calc S'.card
                  ≤ ((S'.filter fun u ↦ a < (B₁ u).lo (Fin.last (d + 1)) ∧
                        (B₁ u).lo (Fin.last (d + 1)) < b) ∪
                      (S'.filter fun u ↦ a < (B₁ u).hi (Fin.last (d + 1)) ∧
                        (B₁ u).hi (Fin.last (d + 1)) < b)).card := by
                    refine Finset.card_le_card fun u hu ↦ ?_
                    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
                    rcases hS'short u hu with h | h
                    · exact Or.inl ⟨hu, h⟩
                    · exact Or.inr ⟨hu, h⟩
                _ ≤ _ := Finset.card_union_le _ _
            have hT_le : T'.card ≤
                (T'.filter fun v ↦ a < (B₂ v).lo (Fin.last (d + 1)) ∧
                  (B₂ v).lo (Fin.last (d + 1)) < b).card +
                (T'.filter fun v ↦ a < (B₂ v).hi (Fin.last (d + 1)) ∧
                  (B₂ v).hi (Fin.last (d + 1)) < b).card := by
              calc T'.card
                  ≤ ((T'.filter fun v ↦ a < (B₂ v).lo (Fin.last (d + 1)) ∧
                        (B₂ v).lo (Fin.last (d + 1)) < b) ∪
                      (T'.filter fun v ↦ a < (B₂ v).hi (Fin.last (d + 1)) ∧
                        (B₂ v).hi (Fin.last (d + 1)) < b)).card := by
                    refine Finset.card_le_card fun v hv ↦ ?_
                    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
                    rcases hT'short v hv with h | h
                    · exact Or.inl ⟨hv, h⟩
                    · exact Or.inr ⟨hv, h⟩
                _ ≤ _ := Finset.card_union_le _ _
            rw [← hK, slabEndpointCount_eq_sum_card]; omega
          by_cases hK0 : K = 0
          · have hS0 : S' = ∅ := Finset.card_eq_zero.mp (by omega)
            have hT0 : T' = ∅ := Finset.card_eq_zero.mp (by omega)
            subst hS0 hT0
            refine ⟨⊥, ?_, by simp⟩
            rw [isHopSpanner_iff_walk]
            refine ⟨bot_le, ?_⟩
            rintro (u | v) (u' | v') h
            · exact h.elim
            · exact (Finset.notMem_empty u h.1).elim
            · exact (Finset.notMem_empty u' h.1).elim
            · exact h.elim
          · -- K ≥ 1: build the finset E of K tagged endpoints in (a, b) and pick their median m
            let coord : (U ⊕ V) × Bool → ℝ := fun p ↦
              match p with
              | (Sum.inl u, false) => (B₁ u).lo (Fin.last (d + 1))
              | (Sum.inl u, true) => (B₁ u).hi (Fin.last (d + 1))
              | (Sum.inr v, false) => (B₂ v).lo (Fin.last (d + 1))
              | (Sum.inr v, true) => (B₂ v).hi (Fin.last (d + 1))
            let E1 : Finset ((U ⊕ V) × Bool) :=
              (S'.filter fun u ↦ a < (B₁ u).lo (Fin.last (d + 1)) ∧
                (B₁ u).lo (Fin.last (d + 1)) < b).image fun u ↦ (Sum.inl u, false)
            let E2 : Finset ((U ⊕ V) × Bool) :=
              (S'.filter fun u ↦ a < (B₁ u).hi (Fin.last (d + 1)) ∧
                (B₁ u).hi (Fin.last (d + 1)) < b).image fun u ↦ (Sum.inl u, true)
            let E3 : Finset ((U ⊕ V) × Bool) :=
              (T'.filter fun v ↦ a < (B₂ v).lo (Fin.last (d + 1)) ∧
                (B₂ v).lo (Fin.last (d + 1)) < b).image fun v ↦ (Sum.inr v, false)
            let E4 : Finset ((U ⊕ V) × Bool) :=
              (T'.filter fun v ↦ a < (B₂ v).hi (Fin.last (d + 1)) ∧
                (B₂ v).hi (Fin.last (d + 1)) < b).image fun v ↦ (Sum.inr v, true)
            let E : Finset ((U ⊕ V) × Bool) := (E1 ∪ E2) ∪ (E3 ∪ E4)
            have hE_card : E.card = K := by
              have hd12 : Disjoint E1 E2 := by
                rw [Finset.disjoint_left]; intro p h1 h2
                obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
                obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2; cases h2'
              have hd34 : Disjoint E3 E4 := by
                rw [Finset.disjoint_left]; intro p h1 h2
                obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
                obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2; cases h2'
              have hd1234 : Disjoint (E1 ∪ E2) (E3 ∪ E4) := by
                rw [Finset.disjoint_left]; intro p h1 h2
                rcases Finset.mem_union.mp h1 with h | h <;>
                  rcases Finset.mem_union.mp h2 with h' | h' <;>
                  (obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
                   obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h'; cases h2')
              rw [Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd12,
                Finset.card_union_of_disjoint hd34]
              rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
                Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
                Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
                Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)]
              rw [← hK, slabEndpointCount_eq_sum_card]; ring
            have hE_ne : E.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨m, ⟨e₀, he₀, hm_eq⟩, hm_left, hm_right⟩ := exists_median_finset E hE_ne coord
            rw [hE_card] at hm_left hm_right
            -- Note a < m < b since e₀ ∈ E
            have hm_ab : a < m ∧ m < b := by
              rw [← hm_eq]
              rcases Finset.mem_union.mp he₀ with h12 | h34
              · rcases Finset.mem_union.mp h12 with h1 | h2
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
                  exact (Finset.mem_filter.mp hu).2
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
                  exact (Finset.mem_filter.mp hu).2
              · rcases Finset.mem_union.mp h34 with h3 | h4
                · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h3
                  exact (Finset.mem_filter.mp hv).2
                · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h4
                  exact (Finset.mem_filter.mp hv).2
            -- Define the sub-families for the 2 recursive (d+2)-dim calls and 5 (d+1)-dim calls
            let S1s := S'.filter fun u ↦
              (a < (B₁ u).lo (Fin.last (d + 1)) ∧ (B₁ u).lo (Fin.last (d + 1)) < m) ∨
              (a < (B₁ u).hi (Fin.last (d + 1)) ∧ (B₁ u).hi (Fin.last (d + 1)) < m)
            let T1s := T'.filter fun v ↦
              (a < (B₂ v).lo (Fin.last (d + 1)) ∧ (B₂ v).lo (Fin.last (d + 1)) < m) ∨
              (a < (B₂ v).hi (Fin.last (d + 1)) ∧ (B₂ v).hi (Fin.last (d + 1)) < m)
            let S1l := S'.filter fun u ↦
              (B₁ u).lo (Fin.last (d + 1)) ≤ a ∧ m ≤ (B₁ u).hi (Fin.last (d + 1))
            let T1l := T'.filter fun v ↦
              (B₂ v).lo (Fin.last (d + 1)) ≤ a ∧ m ≤ (B₂ v).hi (Fin.last (d + 1))
            let S2s := S'.filter fun u ↦
              (m < (B₁ u).lo (Fin.last (d + 1)) ∧ (B₁ u).lo (Fin.last (d + 1)) < b) ∨
              (m < (B₁ u).hi (Fin.last (d + 1)) ∧ (B₁ u).hi (Fin.last (d + 1)) < b)
            let T2s := T'.filter fun v ↦
              (m < (B₂ v).lo (Fin.last (d + 1)) ∧ (B₂ v).lo (Fin.last (d + 1)) < b) ∨
              (m < (B₂ v).hi (Fin.last (d + 1)) ∧ (B₂ v).hi (Fin.last (d + 1)) < b)
            let S2l := S'.filter fun u ↦
              (B₁ u).lo (Fin.last (d + 1)) ≤ m ∧ b ≤ (B₁ u).hi (Fin.last (d + 1))
            let T2l := T'.filter fun v ↦
              (B₂ v).lo (Fin.last (d + 1)) ≤ m ∧ b ≤ (B₂ v).hi (Fin.last (d + 1))
            let Sm := S'.filter fun u ↦
              (B₁ u).lo (Fin.last (d + 1)) ≤ m ∧ m ≤ (B₁ u).hi (Fin.last (d + 1))
            let Tm := T'.filter fun v ↦
              (B₂ v).lo (Fin.last (d + 1)) ≤ m ∧ m ≤ (B₂ v).hi (Fin.last (d + 1))
            let K1 := slabEndpointCount B₁ B₂ S1s T1s a m
            let K2 := slabEndpointCount B₁ B₂ S2s T2s m b
            -- K1 ≤ (E.filter (coord < m)).card ≤ K / 2, and K2 ≤ (E.filter (m < coord)).card ≤ K /
            -- 2
            have hK1_le : K1 ≤ (E.filter fun p ↦ coord p < m).card := by
              let F1 : Finset ((U ⊕ V) × Bool) :=
                (S1s.filter fun u ↦ a < (B₁ u).lo (Fin.last (d + 1)) ∧
                (B₁ u).lo (Fin.last (d + 1)) < m).image fun u ↦ (Sum.inl u, false)
              let F2 : Finset ((U ⊕ V) × Bool) :=
                (S1s.filter fun u ↦ a < (B₁ u).hi (Fin.last (d + 1)) ∧
                (B₁ u).hi (Fin.last (d + 1)) < m).image fun u ↦ (Sum.inl u, true)
              let F3 : Finset ((U ⊕ V) × Bool) :=
                (T1s.filter fun v ↦ a < (B₂ v).lo (Fin.last (d + 1)) ∧
                (B₂ v).lo (Fin.last (d + 1)) < m).image fun v ↦ (Sum.inr v, false)
              let F4 : Finset ((U ⊕ V) × Bool) :=
                (T1s.filter fun v ↦ a < (B₂ v).hi (Fin.last (d + 1)) ∧
                (B₂ v).hi (Fin.last (d + 1)) < m).image fun v ↦ (Sum.inr v, true)
              have hcardF : ((F1 ∪ F2) ∪ (F3 ∪ F4)).card = K1 := by
                have hd12 : Disjoint F1 F2 := by
                  rw [Finset.disjoint_left]; intro p h1 h2
                  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
                  obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2; cases h2'
                have hd34 : Disjoint F3 F4 := by
                  rw [Finset.disjoint_left]; intro p h1 h2
                  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
                  obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2; cases h2'
                have hd1234 : Disjoint (F1 ∪ F2) (F3 ∪ F4) := by
                  rw [Finset.disjoint_left]; intro p h1 h2
                  rcases Finset.mem_union.mp h1 with h | h <;>
                    rcases Finset.mem_union.mp h2 with h' | h' <;>
                    (obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
                     obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h'; cases h2')
                rw [Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd12,
                  Finset.card_union_of_disjoint hd34,
                  Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
                  Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
                  Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
                  Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)]
                dsimp only [K1]; rw [slabEndpointCount_eq_sum_card]; ring
              rw [← hcardF]
              refine Finset.card_le_card fun p hp ↦ Finset.mem_filter.mpr ?_
              rcases Finset.mem_union.mp hp with h12 | h34
              · rcases Finset.mem_union.mp h12 with h1 | h2
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
                  have h1' := Finset.mem_filter.mp hu
                  have huS' := (Finset.mem_filter.mp h1'.1).1
                  exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
                      ⟨huS', h1'.2.1, h1'.2.2.trans hm_ab.2⟩, rfl⟩)), h1'.2.2⟩
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
                  have h2' := Finset.mem_filter.mp hu
                  have huS' := (Finset.mem_filter.mp h2'.1).1
                  exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
                      ⟨huS', h2'.2.1, h2'.2.2.trans hm_ab.2⟩, rfl⟩)), h2'.2.2⟩
              · rcases Finset.mem_union.mp h34 with h3 | h4
                · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h3
                  have h3' := Finset.mem_filter.mp hv
                  have hvT' := (Finset.mem_filter.mp h3'.1).1
                  exact ⟨Finset.mem_union_right _ (Finset.mem_union_left _
                    (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
                      ⟨hvT', h3'.2.1, h3'.2.2.trans hm_ab.2⟩, rfl⟩)), h3'.2.2⟩
                · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h4
                  have h4' := Finset.mem_filter.mp hv
                  have hvT' := (Finset.mem_filter.mp h4'.1).1
                  exact ⟨Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
                      ⟨hvT', h4'.2.1, h4'.2.2.trans hm_ab.2⟩, rfl⟩)), h4'.2.2⟩
            have hK2_le : K2 ≤ (E.filter fun p ↦ m < coord p).card := by
              let F1 : Finset ((U ⊕ V) × Bool) :=
                (S2s.filter fun u ↦ m < (B₁ u).lo (Fin.last (d + 1)) ∧
                (B₁ u).lo (Fin.last (d + 1)) < b).image fun u ↦ (Sum.inl u, false)
              let F2 : Finset ((U ⊕ V) × Bool) :=
                (S2s.filter fun u ↦ m < (B₁ u).hi (Fin.last (d + 1)) ∧
                (B₁ u).hi (Fin.last (d + 1)) < b).image fun u ↦ (Sum.inl u, true)
              let F3 : Finset ((U ⊕ V) × Bool) :=
                (T2s.filter fun v ↦ m < (B₂ v).lo (Fin.last (d + 1)) ∧
                (B₂ v).lo (Fin.last (d + 1)) < b).image fun v ↦ (Sum.inr v, false)
              let F4 : Finset ((U ⊕ V) × Bool) :=
                (T2s.filter fun v ↦ m < (B₂ v).hi (Fin.last (d + 1)) ∧
                (B₂ v).hi (Fin.last (d + 1)) < b).image fun v ↦ (Sum.inr v, true)
              have hcardF : ((F1 ∪ F2) ∪ (F3 ∪ F4)).card = K2 := by
                have hd12 : Disjoint F1 F2 := by
                  rw [Finset.disjoint_left]; intro p h1 h2
                  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
                  obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2; cases h2'
                have hd34 : Disjoint F3 F4 := by
                  rw [Finset.disjoint_left]; intro p h1 h2
                  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
                  obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2; cases h2'
                have hd1234 : Disjoint (F1 ∪ F2) (F3 ∪ F4) := by
                  rw [Finset.disjoint_left]; intro p h1 h2
                  rcases Finset.mem_union.mp h1 with h | h <;>
                    rcases Finset.mem_union.mp h2 with h' | h' <;>
                    (obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
                     obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h'; cases h2')
                rw [Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd12,
                  Finset.card_union_of_disjoint hd34,
                  Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
                  Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
                  Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
                  Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)]
                dsimp only [K2]; rw [slabEndpointCount_eq_sum_card]; ring
              rw [← hcardF]
              refine Finset.card_le_card fun p hp ↦ Finset.mem_filter.mpr ?_
              rcases Finset.mem_union.mp hp with h12 | h34
              · rcases Finset.mem_union.mp h12 with h1 | h2
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
                  have h1' := Finset.mem_filter.mp hu
                  have huS' := (Finset.mem_filter.mp h1'.1).1
                  exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
                      ⟨huS', hm_ab.1.trans h1'.2.1, h1'.2.2⟩, rfl⟩)), h1'.2.1⟩
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
                  have h2' := Finset.mem_filter.mp hu
                  have huS' := (Finset.mem_filter.mp h2'.1).1
                  exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
                      ⟨huS', hm_ab.1.trans h2'.2.1, h2'.2.2⟩, rfl⟩)), h2'.2.1⟩
              · rcases Finset.mem_union.mp h34 with h3 | h4
                · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h3
                  have h3' := Finset.mem_filter.mp hv
                  have hvT' := (Finset.mem_filter.mp h3'.1).1
                  exact ⟨Finset.mem_union_right _ (Finset.mem_union_left _
                    (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
                      ⟨hvT', hm_ab.1.trans h3'.2.1, h3'.2.2⟩, rfl⟩)), h3'.2.1⟩
                · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h4
                  have h4' := Finset.mem_filter.mp hv
                  have hvT' := (Finset.mem_filter.mp h4'.1).1
                  exact ⟨Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
                      ⟨hvT', hm_ab.1.trans h4'.2.1, h4'.2.2⟩, rfl⟩)), h4'.2.1⟩
            have hK1_half : K1 ≤ K / 2 := hK1_le.trans hm_left
            have hK2_half : K2 ≤ K / 2 := hK2_le.trans hm_right
            have hK1_lt : K1 < K := by omega
            have hK2_lt : K2 < K := by omega
            have hK12_sum : K1 + K2 ≤ K := by
              have hdisj : Disjoint (E.filter fun p ↦ coord p < m)
                  (E.filter fun p ↦ m < coord p) := by
                rw [Finset.disjoint_left]; intro p h1 h2
                linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
              have hun : (E.filter fun p ↦ coord p < m).card +
                  (E.filter fun p ↦ m < coord p).card ≤ E.card := by
                rw [← Finset.card_union_of_disjoint hdisj]
                exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
                  (Finset.filter_subset _ _))
              omega
            -- Two recursive (d+2)-dim calls on (a, m) and (m, b)
            obtain ⟨HL, hHL_span, hHL_card⟩ := ihK K1 hK1_lt S1s T1s a m
              (fun u hu ↦ (Finset.mem_filter.mp hu).2) (fun v hv ↦ (Finset.mem_filter.mp hv).2) rfl
            obtain ⟨HR, hHR_span, hHR_card⟩ := ihK K2 hK2_lt S2s T2s m b
              (fun u hu ↦ (Finset.mem_filter.mp hu).2) (fun v hv ↦ (Finset.mem_filter.mp hv).2) rfl
            -- Five lower-dimensional (d+1)-dim calls
            let B₁' : U → AxisAlignedBox (d + 1) := fun u ↦ dropLastBox (B₁ u)
            let B₂' : V → AxisAlignedBox (d + 1) := fun v ↦ dropLastBox (B₂ v)
            obtain ⟨Hm, hHm_span, hHm_card⟩ := ih_dim B₁' B₂' Sm Tm
            obtain ⟨H1a, hH1a_span, hH1a_card⟩ := ih_dim B₁' B₂' S1s T1l
            obtain ⟨H1b, hH1b_span, hH1b_card⟩ := ih_dim B₁' B₂' S1l T1s
            obtain ⟨H2a, hH2a_span, hH2a_card⟩ := ih_dim B₁' B₂' S2s T2l
            obtain ⟨H2b, hH2b_span, hH2b_card⟩ := ih_dim B₁' B₂' S2l T2s
            -- Take the union of the 7 spanners and verify 3-hop coverage and edge bound
            let Htot : SimpleGraph (U ⊕ V) := HL ⊔ HR ⊔ Hm ⊔ H1a ⊔ H1b ⊔ H2a ⊔ H2b
            let Gtot : SimpleGraph (U ⊕ V) :=
              bipartiteGraph fun u v ↦ u ∈ S' ∧ v ∈ T' ∧ ((B₁ u).toSet ∩ (B₂ v).toSet).Nonempty
            have hle_proj : ∀ (A : Finset U) (C : Finset V), A ⊆ S' → C ⊆ T' →
                (∀ u ∈ A, ∀ v ∈ C,
                  max ((B₁ u).lo (Fin.last (d + 1))) ((B₂ v).lo (Fin.last (d + 1))) ≤
                  min ((B₁ u).hi (Fin.last (d + 1))) ((B₂ v).hi (Fin.last (d + 1)))) →
                (bipartiteGraph fun u v ↦ u ∈ A ∧ v ∈ C ∧
                  ((B₁' u).toSet ∩ (B₂' v).toSet).Nonempty) ≤ Gtot := by
              intro A C hA hC hlast
              rintro (u | v) (u' | v') h
              · exact h.elim
              · exact ⟨hA h.1, hC h.2.1, (nonempty_inter_succ_iff (B₁ u) (B₂ v')).mpr
                  ⟨h.2.2, hlast u h.1 v' h.2.1⟩⟩
              · exact ⟨hA h.1, hC h.2.1, (nonempty_inter_succ_iff (B₁ u') (B₂ v)).mpr
                  ⟨h.2.2, hlast u' h.1 v h.2.1⟩⟩
              · exact h.elim
            have hHL_le : HL ≤ Gtot := hHL_span.le.trans (by
              rintro (u | v) (u' | v') h
              · exact h.elim
              · exact ⟨(Finset.mem_filter.mp h.1).1, (Finset.mem_filter.mp h.2.1).1, h.2.2⟩
              · exact ⟨(Finset.mem_filter.mp h.1).1, (Finset.mem_filter.mp h.2.1).1, h.2.2⟩
              · exact h.elim)
            have hHR_le : HR ≤ Gtot := hHR_span.le.trans (by
              rintro (u | v) (u' | v') h
              · exact h.elim
              · exact ⟨(Finset.mem_filter.mp h.1).1, (Finset.mem_filter.mp h.2.1).1, h.2.2⟩
              · exact ⟨(Finset.mem_filter.mp h.1).1, (Finset.mem_filter.mp h.2.1).1, h.2.2⟩
              · exact h.elim)
            have hHm_le : Hm ≤ Gtot := hHm_span.le.trans (hle_proj Sm Tm
              (Finset.filter_subset _ _) (Finset.filter_subset _ _) fun u hu v hv ↦ by
                have h1 := (Finset.mem_filter.mp hu).2
                have h2 := (Finset.mem_filter.mp hv).2
                exact max_le (le_min (h1.1.trans h1.2) (h1.1.trans h2.2))
                  (le_min (h2.1.trans h1.2) (h2.1.trans h2.2)))
            have hH1a_le : H1a ≤ Gtot := hH1a_span.le.trans (hle_proj S1s T1l
              (Finset.filter_subset _ _) (Finset.filter_subset _ _) fun u hu v hv ↦ by
                have h1 := (Finset.mem_filter.mp hu).2
                have h2 := (Finset.mem_filter.mp hv).2
                have hle1 := (B₁ u).le (Fin.last (d + 1))
                have hle2 := (B₂ v).le (Fin.last (d + 1))
                have hu1 : a < (B₁ u).hi (Fin.last (d + 1)) := by
                  rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
                have hu2 : (B₁ u).lo (Fin.last (d + 1)) < m := by
                  rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
                exact max_le (le_min hle1 (hu2.le.trans h2.2)) (le_min (h2.1.trans hu1.le) hle2))
            have hH1b_le : H1b ≤ Gtot := hH1b_span.le.trans (hle_proj S1l T1s
              (Finset.filter_subset _ _) (Finset.filter_subset _ _) fun u hu v hv ↦ by
                have h1 := (Finset.mem_filter.mp hu).2
                have h2 := (Finset.mem_filter.mp hv).2
                have hle1 := (B₁ u).le (Fin.last (d + 1))
                have hle2 := (B₂ v).le (Fin.last (d + 1))
                have hv1 : a < (B₂ v).hi (Fin.last (d + 1)) := by
                  rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
                have hv2 : (B₂ v).lo (Fin.last (d + 1)) < m := by
                  rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
                exact max_le (le_min hle1 (h1.1.trans hv1.le)) (le_min (hv2.le.trans h1.2) hle2))
            have hH2a_le : H2a ≤ Gtot := hH2a_span.le.trans (hle_proj S2s T2l
              (Finset.filter_subset _ _) (Finset.filter_subset _ _) fun u hu v hv ↦ by
                have h1 := (Finset.mem_filter.mp hu).2
                have h2 := (Finset.mem_filter.mp hv).2
                have hle1 := (B₁ u).le (Fin.last (d + 1))
                have hle2 := (B₂ v).le (Fin.last (d + 1))
                have hu1 : m < (B₁ u).hi (Fin.last (d + 1)) := by
                  rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
                have hu2 : (B₁ u).lo (Fin.last (d + 1)) < b := by
                  rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
                exact max_le (le_min hle1 (hu2.le.trans h2.2)) (le_min (h2.1.trans hu1.le) hle2))
            have hH2b_le : H2b ≤ Gtot := hH2b_span.le.trans (hle_proj S2l T2s
              (Finset.filter_subset _ _) (Finset.filter_subset _ _) fun u hu v hv ↦ by
                have h1 := (Finset.mem_filter.mp hu).2
                have h2 := (Finset.mem_filter.mp hv).2
                have hle1 := (B₁ u).le (Fin.last (d + 1))
                have hle2 := (B₂ v).le (Fin.last (d + 1))
                have hv1 : m < (B₂ v).hi (Fin.last (d + 1)) := by
                  rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
                have hv2 : (B₂ v).lo (Fin.last (d + 1)) < b := by
                  rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
                exact max_le (le_min hle1 (h1.1.trans hv1.le)) (le_min (hv2.le.trans h1.2) hle2))
            refine ⟨Htot, ?_, ?_⟩
            · rw [isHopSpanner_iff_walk]
              refine ⟨sup_le (sup_le (sup_le (sup_le (sup_le (sup_le hHL_le hHR_le) hHm_le)
                hH1a_le) hH1b_le) hH2a_le) hH2b_le, fun x y hxy ↦ ?_⟩
              have hpair : ∀ (u : U) (v : V), u ∈ S' → v ∈ T' →
                  ((B₁ u).toSet ∩ (B₂ v).toSet).Nonempty →
                  ∃ p : Htot.Walk (Sum.inl u) (Sum.inr v), p.length ≤ 3 := by
                intro u v huS hvT hinter
                obtain ⟨hproj, hlast⟩ := (nonempty_inter_succ_iff (B₁ u) (B₂ v)).mp hinter
                have hcases := slab_interval_cases (m := m) ((B₁ u).le (Fin.last (d + 1)))
                  ((B₂ v).le (Fin.last (d + 1))) (hS'short u huS) (hT'short v hvT) hlast
                rcases hcases with hm_c | h11 | h12 | h13 | h21 | h22 | h23
                · obtain ⟨p, hp⟩ := (isHopSpanner_iff_walk.mp hHm_span).2 (Sum.inl u) (Sum.inr v)
                    ⟨Finset.mem_filter.mpr ⟨huS, hm_c.1, hm_c.2.1⟩,
                     Finset.mem_filter.mpr ⟨hvT, hm_c.2.2.1, hm_c.2.2.2⟩, hproj⟩
                  have hle : Hm ≤ Htot :=
                    le_sup_right.trans
                      (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
                  exact ⟨p.map (Hom.ofLE hle), by simpa using hp⟩
                · obtain ⟨p, hp⟩ := (isHopSpanner_iff_walk.mp hHL_span).2 (Sum.inl u) (Sum.inr v)
                    ⟨Finset.mem_filter.mpr ⟨huS, h11.1⟩, Finset.mem_filter.mpr ⟨hvT, h11.2⟩,
                     hinter⟩
                  have hle : HL ≤ Htot :=
                    le_sup_left.trans
                      (le_sup_left.trans
                        (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))))
                  exact ⟨p.map (Hom.ofLE hle), by simpa using hp⟩
                · obtain ⟨p, hp⟩ := (isHopSpanner_iff_walk.mp hH1a_span).2 (Sum.inl u) (Sum.inr v)
                    ⟨Finset.mem_filter.mpr ⟨huS, h12.1⟩, Finset.mem_filter.mpr ⟨hvT, h12.2⟩, hproj⟩
                  have hle : H1a ≤ Htot :=
                    le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
                  exact ⟨p.map (Hom.ofLE hle), by simpa using hp⟩
                · obtain ⟨p, hp⟩ := (isHopSpanner_iff_walk.mp hH1b_span).2 (Sum.inl u) (Sum.inr v)
                    ⟨Finset.mem_filter.mpr ⟨huS, h13.1⟩, Finset.mem_filter.mpr ⟨hvT, h13.2⟩, hproj⟩
                  have hle : H1b ≤ Htot := le_sup_right.trans (le_sup_left.trans le_sup_left)
                  exact ⟨p.map (Hom.ofLE hle), by simpa using hp⟩
                · obtain ⟨p, hp⟩ := (isHopSpanner_iff_walk.mp hHR_span).2 (Sum.inl u) (Sum.inr v)
                    ⟨Finset.mem_filter.mpr ⟨huS, h21.1⟩, Finset.mem_filter.mpr ⟨hvT, h21.2⟩,
                     hinter⟩
                  have hle : HR ≤ Htot :=
                    le_sup_right.trans
                      (le_sup_left.trans
                        (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))))
                  exact ⟨p.map (Hom.ofLE hle), by simpa using hp⟩
                · obtain ⟨p, hp⟩ := (isHopSpanner_iff_walk.mp hH2a_span).2 (Sum.inl u) (Sum.inr v)
                    ⟨Finset.mem_filter.mpr ⟨huS, h22.1⟩, Finset.mem_filter.mpr ⟨hvT, h22.2⟩, hproj⟩
                  exact ⟨p.map (Hom.ofLE (le_sup_right.trans le_sup_left)),
                    by simpa using hp⟩
                · obtain ⟨p, hp⟩ := (isHopSpanner_iff_walk.mp hH2b_span).2 (Sum.inl u) (Sum.inr v)
                    ⟨Finset.mem_filter.mpr ⟨huS, h23.1⟩, Finset.mem_filter.mpr ⟨hvT, h23.2⟩, hproj⟩
                  exact ⟨p.map (Hom.ofLE le_sup_right), by simpa using hp⟩
              rcases x with u | v <;> rcases y with u' | v'
              · exact hxy.elim
              · exact hpair u v' hxy.1 hxy.2.1 hxy.2.2
              · obtain ⟨p, hp⟩ := hpair u' v hxy.1 hxy.2.1 hxy.2.2
                exact ⟨p.reverse, by simpa using hp⟩
              · exact hxy.elim
            · -- Edge count recurrence
              have hrec_bound : ∀ {Ki : ℕ} {Hi : SimpleGraph (U ⊕ V)},
                  Ki ≤ K / 2 →
                  Hi.edgeSet.ncard ≤ 6 * 10 ^ (d + 1) * Ki * (Nat.log 2 Ki + (d + 2)) ^ (d + 1) →
                  Hi.edgeSet.ncard ≤ 6 * 10 ^ (d + 1) * Ki * (Nat.log 2 K + (d + 1)) ^ (d + 1) := by
                intro Ki Hi hKi hcard
                by_cases hK2 : 2 ≤ K
                · have hlog : Nat.log 2 Ki + (d + 2) ≤ Nat.log 2 K + (d + 1) := by
                    have h1 := Nat.log_mono_right (b := 2) hKi
                    have h2 := nat_log_two_div_two_add_one hK2
                    omega
                  exact hcard.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog (d + 1)))
                · have hKi0 : Ki = 0 := by omega
                  subst hKi0; simpa using hcard
              have hlow_bound : ∀ {A : Finset U} {C : Finset V} {Hi : SimpleGraph (U ⊕ V)},
                  A ⊆ S' → C ⊆ T' →
                  Hi.edgeSet.ncard ≤
                    6 * 10 ^ d * (2 * (A.card + C.card)) *
                      (Nat.log 2 (2 * (A.card + C.card)) + (d + 1)) ^ d →
                  Hi.edgeSet.ncard ≤
                    6 * 10 ^ d * (2 * K) * (Nat.log 2 K + (d + 2)) ^ d := by
                intro A C Hi hA hC hcard
                have hAC : 2 * (A.card + C.card) ≤ 2 * K := by
                  have h1 := Finset.card_le_card hA
                  have h2 := Finset.card_le_card hC
                  omega
                have hlog : Nat.log 2 (2 * (A.card + C.card)) + (d + 1) ≤
                  Nat.log 2 K + (d + 2) := by
                  have h1 := Nat.log_mono_right (b := 2) hAC
                  have h2 := nat_log_two_two_mul (by omega : 1 ≤ K)
                  omega
                exact hcard.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hAC)
                  (Nat.pow_le_pow_left hlog d))
              have bL := hrec_bound hK1_half hHL_card
              have bR := hrec_bound hK2_half hHR_card
              have bm := hlow_bound (Finset.filter_subset _ _) (Finset.filter_subset _ _) hHm_card
              have b1a := hlow_bound (Finset.filter_subset _ _) (Finset.filter_subset _ _) hH1a_card
              have b1b := hlow_bound (Finset.filter_subset _ _) (Finset.filter_subset _ _) hH1b_card
              have b2a := hlow_bound (Finset.filter_subset _ _) (Finset.filter_subset _ _) hH2a_card
              have b2b := hlow_bound (Finset.filter_subset _ _) (Finset.filter_subset _ _) hH2b_card
              have hsup_le : Htot.edgeSet.ncard ≤
                  HL.edgeSet.ncard + HR.edgeSet.ncard + Hm.edgeSet.ncard +
                  H1a.edgeSet.ncard + H1b.edgeSet.ncard + H2a.edgeSet.ncard +
                    H2b.edgeSet.ncard := by
                have h1 := edgeSet_ncard_sup_le (HL ⊔ HR ⊔ Hm ⊔ H1a ⊔ H1b ⊔ H2a) H2b
                have h2 := edgeSet_ncard_sup_le (HL ⊔ HR ⊔ Hm ⊔ H1a ⊔ H1b) H2a
                have h3 := edgeSet_ncard_sup_le (HL ⊔ HR ⊔ Hm ⊔ H1a) H1b
                have h4 := edgeSet_ncard_sup_le (HL ⊔ HR ⊔ Hm) H1a
                have h5 := edgeSet_ncard_sup_le (HL ⊔ HR) Hm
                have h6 := edgeSet_ncard_sup_le HL HR
                dsimp only [Htot]; omega
              have hLR : HL.edgeSet.ncard + HR.edgeSet.ncard ≤
                  6 * 10 ^ (d + 1) * K * (Nat.log 2 K + (d + 1)) ^ (d + 1) := by
                calc HL.edgeSet.ncard + HR.edgeSet.ncard
                    ≤ 6 * 10 ^ (d + 1) * (K1 + K2) * (Nat.log 2 K + (d + 1)) ^ (d + 1) := by
                      have := Nat.add_le_add bL bR
                      linarith
                  _ ≤ 6 * 10 ^ (d + 1) * K * (Nat.log 2 K + (d + 1)) ^ (d + 1) :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK12_sum)
              have h5low : Hm.edgeSet.ncard + H1a.edgeSet.ncard + H1b.edgeSet.ncard +
                  H2a.edgeSet.ncard + H2b.edgeSet.ncard ≤
                  6 * 10 ^ (d + 1) * K * (Nat.log 2 K + (d + 2)) ^ d := by
                have hsum5 : Hm.edgeSet.ncard + H1a.edgeSet.ncard + H1b.edgeSet.ncard +
                    H2a.edgeSet.ncard + H2b.edgeSet.ncard ≤
                    5 * (6 * 10 ^ d * (2 * K) * (Nat.log 2 K + (d + 2)) ^ d) := by omega
                have heq5 : 5 * (6 * 10 ^ d * (2 * K) * (Nat.log 2 K + (d + 2)) ^ d) =
                    6 * 10 ^ (d + 1) * K * (Nat.log 2 K + (d + 2)) ^ d := by ring
                omega
              have hpow := pow_add_succ_pow_le (Nat.log 2 K + (d + 1)) d
              have hstep : 6 * 10 ^ (d + 1) * K * (Nat.log 2 K + (d + 1)) ^ (d + 1) +
                  6 * 10 ^ (d + 1) * K * (Nat.log 2 K + (d + 2)) ^ d ≤
                  6 * 10 ^ (d + 1) * K * (Nat.log 2 K + (d + 2)) ^ (d + 1) := by
                rw [← mul_add]
                exact Nat.mul_le_mul_left _ (by simpa [Nat.add_assoc] using hpow)
              omega
      -- Apply hslab to an enclosing slab (a, b) containing all endpoints of S and T
      obtain ⟨a, b, hSa, hTb⟩ := exists_enclosing_slab B₁ B₂ S T
      have hKeq : slabEndpointCount B₁ B₂ S T a b = 2 * (S.card + T.card) := by
        rw [slabEndpointCount_eq_sum_card]
        have h1 : (S.filter fun u ↦ a < (B₁ u).lo (Fin.last (d + 1)) ∧
            (B₁ u).lo (Fin.last (d + 1)) < b) = S := by
          rw [Finset.filter_eq_self]
          intro u hu; exact ⟨(hSa u hu).1, ((B₁ u).le _).trans_lt (hSa u hu).2⟩
        have h2 : (S.filter fun u ↦ a < (B₁ u).hi (Fin.last (d + 1)) ∧
            (B₁ u).hi (Fin.last (d + 1)) < b) = S := by
          rw [Finset.filter_eq_self]
          intro u hu; exact ⟨(hSa u hu).1.trans_le ((B₁ u).le _), (hSa u hu).2⟩
        have h3 : (T.filter fun v ↦ a < (B₂ v).lo (Fin.last (d + 1)) ∧
            (B₂ v).lo (Fin.last (d + 1)) < b) = T := by
          rw [Finset.filter_eq_self]
          intro v hv; exact ⟨(hTb v hv).1, ((B₂ v).le _).trans_lt (hTb v hv).2⟩
        have h4 : (T.filter fun v ↦ a < (B₂ v).hi (Fin.last (d + 1)) ∧
            (B₂ v).hi (Fin.last (d + 1)) < b) = T := by
          rw [Finset.filter_eq_self]
          intro v hv; exact ⟨(hTb v hv).1.trans_le ((B₂ v).le _), (hTb v hv).2⟩
        rw [h1, h2, h3, h4]; ring
      obtain ⟨H, hH_span, hH_card⟩ := hslab (2 * (S.card + T.card)) S T a b
        (fun u hu ↦ Or.inl ⟨(hSa u hu).1, ((B₁ u).le _).trans_lt (hSa u hu).2⟩)
        (fun v hv ↦ Or.inl ⟨(hTb v hv).1, ((B₂ v).le _).trans_lt (hTb v hv).2⟩) hKeq
      exact ⟨H, hH_span, hH_card⟩

/-- **Section 4 Theorem** (`main.tex:773-807`): for every constant dimension `d ≥ 1`, there exists
`C > 0` such that the intersection graph of any `n ≥ 2` axis-aligned boxes in `ℝ^d` admits a
3-hop spanner with at most `C * n * (Real.log n) ^ (d - 1)` edges. -/
theorem thm_3hop_boxes (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type*} [Fintype V] (B : V → AxisAlignedBox d),
      2 ≤ Fintype.card V →
      ∃ H : SimpleGraph V,
        IsHopSpanner (intersectionGraph fun v ↦ (B v).toSet) 3 H ∧
        (H.edgeSet.ncard : ℝ) ≤
          C * (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ)) ^ (d - 1) := by
  refine ⟨24 * 10 ^ (d - 1) * ((10 + 2 * (d : ℝ)) ^ (d - 1)), by positivity, fun {V} _ B hn ↦ ?_⟩
  classical
  obtain ⟨H₂, hH₂_span, hH₂_card⟩ :=
    exists_threeHopSpanner_bipartite_boxes d hd B B Finset.univ Finset.univ
  have hGeq :
      (bipartiteGraph fun u v : V ↦ u ∈ (Finset.univ : Finset V) ∧ v ∈ (Finset.univ : Finset V) ∧
        ((B u).toSet ∩ (B v).toSet).Nonempty) =
      bipartiteGraph (fun u v : V ↦ ((B u).toSet ∩ (B v).toSet).Nonempty) := by
    ext x y; rcases x with u | v <;> rcases y with u' | v' <;> simp
  rw [hGeq] at hH₂_span
  obtain ⟨H, hH_span, hH_card⟩ := exists_hopSpanner_of_bipartite_double
    (intersectionGraph fun v ↦ (B v).toSet)
    (fun u v huv ↦ by simp [intersectionGraph_adj, huv]) hH₂_span
  refine ⟨H, hH_span, ?_⟩
  set n := Fintype.card V
  have hcard : H.edgeSet.ncard ≤
      6 * 10 ^ (d - 1) * (4 * n) * (Nat.log 2 (4 * n) + d) ^ (d - 1) := by
    have h1 := hH_card.trans hH₂_card
    have h2 : 2 * ((Finset.univ : Finset V).card + (Finset.univ : Finset V).card) = 4 * n := by
      simp only [Finset.card_univ, n]; ring
    rwa [h2] at h1
  -- Bound Nat.log 2 (4 * n) + d ≤ (6 + 2 * d) * Real.log n for n ≥ 2
  have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    hlog2_gt.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hnatlog : (Nat.log 2 (4 * n) : ℝ) ≤ 2 * Real.log (n : ℝ) + 4 := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 (4 * n)) ≤ (4 * n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : 4 * n ≠ 0)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hlog
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, Real.log_pow]
      have hlog2_lt1 : Real.log 2 ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have := Real.exp_one_gt_d9
        linarith
      push_cast
      linarith
    nlinarith [show (0 : ℝ) ≤ (Nat.log 2 (4 * n) : ℝ) by positivity]
  have hfactor : ((Nat.log 2 (4 * n) : ℝ) + (d : ℝ)) ≤ (10 + 2 * (d : ℝ)) * Real.log (n : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]
  have hcast : (H.edgeSet.ncard : ℝ) ≤
      24 * 10 ^ (d - 1) * (n : ℝ) * ((Nat.log 2 (4 * n) : ℝ) + (d : ℝ)) ^ (d - 1) := by
    have h1 : (H.edgeSet.ncard : ℝ) ≤
        (6 * 10 ^ (d - 1) * (4 * n) * (Nat.log 2 (4 * n) + d) ^ (d - 1) : ℕ) := by
      exact_mod_cast hcard
    push_cast at h1
    linarith
  calc (H.edgeSet.ncard : ℝ)
      ≤ 24 * 10 ^ (d - 1) * (n : ℝ) * ((Nat.log 2 (4 * n) : ℝ) + (d : ℝ)) ^ (d - 1) := hcast
    _ ≤ 24 * 10 ^ (d - 1) * (n : ℝ) * ((10 + 2 * (d : ℝ)) * Real.log (n : ℝ)) ^ (d - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfactor (d - 1)) (by positivity)
    _ = 24 * 10 ^ (d - 1) * ((10 + 2 * (d : ℝ)) ^ (d - 1)) *
          (n : ℝ) * (Real.log (n : ℝ)) ^ (d - 1) := by rw [mul_pow]; ring

/-! ### 4. Biclique Cover of Weight `O_d((|U| + |V|) (log(|U| + |V|))^d)` for Boxes -/

/-- Range-tree / slab **biclique cover** for the bipartite intersection graph of axis-aligned boxes
in `ℝ^d`: returns a list of pairs `(A, B)` of subsets of `S` and `T` such that every pair
`(u, v) ∈ A × B` intersects, every intersecting pair `(u, v) ∈ S × T` is covered, and the total
biclique weight `∑ (|A| + |B|)` is at most
`10 ^ d * (2 * (S.card + T.card)) * (Nat.log 2 (2 * (S.card + T.card)) + (d + 1)) ^ d`. -/
theorem exists_biclique_cover_boxes :
    ∀ (d : ℕ) {U V : Type*}
      (B₁ : U → AxisAlignedBox d) (B₂ : V → AxisAlignedBox d) (S : Finset U) (T : Finset V),
      ∃ cov : List (Finset U × Finset V),
        (∀ p ∈ cov, p.1 ⊆ S ∧ p.2 ⊆ T ∧
          ∀ u ∈ p.1, ∀ v ∈ p.2, ((B₁ u).toSet ∩ (B₂ v).toSet).Nonempty) ∧
        (∀ u ∈ S, ∀ v ∈ T, ((B₁ u).toSet ∩ (B₂ v).toSet).Nonempty →
          ∃ p ∈ cov, u ∈ p.1 ∧ v ∈ p.2) ∧
        (cov.map fun p ↦ p.1.card + p.2.card).sum ≤
          10 ^ d * (2 * (S.card + T.card)) *
            (Nat.log 2 (2 * (S.card + T.card)) + (d + 1)) ^ d := by
  intro d
  match d with
  | 0 =>
      intro U V B₁ B₂ S T
      refine ⟨[(S, T)], ?_, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_singleton] at hp; subst hp
        refine ⟨Finset.Subset.refl S, Finset.Subset.refl T, fun u _ v _ ↦ ?_⟩
        rw [AxisAlignedBox.nonempty_inter_iff]; intro i; exact Fin.elim0 i
      · intro u hu v hv _
        exact ⟨(S, T), List.mem_singleton_self _, hu, hv⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_zero,
          one_mul, mul_one]
        omega
  | d + 1 =>
      have ih_dim := @exists_biclique_cover_boxes d
      intro U V B₁ B₂ S T
      classical
      have hslab : ∀ (K : ℕ) (S' : Finset U) (T' : Finset V) (a b : ℝ),
          (∀ u ∈ S', (a < (B₁ u).lo (Fin.last d) ∧ (B₁ u).lo (Fin.last d) < b) ∨
            (a < (B₁ u).hi (Fin.last d) ∧ (B₁ u).hi (Fin.last d) < b)) →
          (∀ v ∈ T', (a < (B₂ v).lo (Fin.last d) ∧ (B₂ v).lo (Fin.last d) < b) ∨
            (a < (B₂ v).hi (Fin.last d) ∧ (B₂ v).hi (Fin.last d) < b)) →
          slabEndpointCount B₁ B₂ S' T' a b = K →
          ∃ cov : List (Finset U × Finset V),
            (∀ p ∈ cov, p.1 ⊆ S' ∧ p.2 ⊆ T' ∧
              ∀ u ∈ p.1, ∀ v ∈ p.2, ((B₁ u).toSet ∩ (B₂ v).toSet).Nonempty) ∧
            (∀ u ∈ S', ∀ v ∈ T', ((B₁ u).toSet ∩ (B₂ v).toSet).Nonempty →
              ∃ p ∈ cov, u ∈ p.1 ∧ v ∈ p.2) ∧
            (cov.map fun p ↦ p.1.card + p.2.card).sum ≤
              10 ^ (d + 1) * K * (Nat.log 2 K + (d + 2)) ^ (d + 1) := by
        intro K
        induction K using Nat.strong_induction_on with
        | ind K ihK =>
          intro S' T' a b hS'short hT'short hK
          have hST_le_K : S'.card + T'.card ≤ K := by
            have hS_le : S'.card ≤
                (S'.filter fun u ↦ a < (B₁ u).lo (Fin.last d) ∧
                  (B₁ u).lo (Fin.last d) < b).card +
                (S'.filter fun u ↦ a < (B₁ u).hi (Fin.last d) ∧
                  (B₁ u).hi (Fin.last d) < b).card := by
              calc S'.card
                  ≤ ((S'.filter fun u ↦ a < (B₁ u).lo (Fin.last d) ∧
                        (B₁ u).lo (Fin.last d) < b) ∪
                      (S'.filter fun u ↦ a < (B₁ u).hi (Fin.last d) ∧
                        (B₁ u).hi (Fin.last d) < b)).card := by
                    refine Finset.card_le_card fun u hu ↦ ?_
                    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
                    rcases hS'short u hu with h | h
                    · exact Or.inl ⟨hu, h⟩
                    · exact Or.inr ⟨hu, h⟩
                _ ≤ _ := Finset.card_union_le _ _
            have hT_le : T'.card ≤
                (T'.filter fun v ↦ a < (B₂ v).lo (Fin.last d) ∧
                  (B₂ v).lo (Fin.last d) < b).card +
                (T'.filter fun v ↦ a < (B₂ v).hi (Fin.last d) ∧
                  (B₂ v).hi (Fin.last d) < b).card := by
              calc T'.card
                  ≤ ((T'.filter fun v ↦ a < (B₂ v).lo (Fin.last d) ∧
                        (B₂ v).lo (Fin.last d) < b) ∪
                      (T'.filter fun v ↦ a < (B₂ v).hi (Fin.last d) ∧
                        (B₂ v).hi (Fin.last d) < b)).card := by
                    refine Finset.card_le_card fun v hv ↦ ?_
                    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
                    rcases hT'short v hv with h | h
                    · exact Or.inl ⟨hv, h⟩
                    · exact Or.inr ⟨hv, h⟩
                _ ≤ _ := Finset.card_union_le _ _
            rw [← hK, slabEndpointCount_eq_sum_card]; omega
          by_cases hK0 : K = 0
          · have hS0 : S' = ∅ := Finset.card_eq_zero.mp (by omega)
            subst hS0
            exact ⟨[], by simp, fun u hu ↦ absurd hu (Finset.notMem_empty _), by simp⟩
          · let coord : (U ⊕ V) × Bool → ℝ := fun p ↦
              match p with
              | (Sum.inl u, false) => (B₁ u).lo (Fin.last d)
              | (Sum.inl u, true) => (B₁ u).hi (Fin.last d)
              | (Sum.inr v, false) => (B₂ v).lo (Fin.last d)
              | (Sum.inr v, true) => (B₂ v).hi (Fin.last d)
            let E1 : Finset ((U ⊕ V) × Bool) := (S'.filter fun u ↦ a < (B₁ u).lo (Fin.last d) ∧
              (B₁ u).lo (Fin.last d) < b).image fun u ↦ (Sum.inl u, false)
            let E2 : Finset ((U ⊕ V) × Bool) := (S'.filter fun u ↦ a < (B₁ u).hi (Fin.last d) ∧
              (B₁ u).hi (Fin.last d) < b).image fun u ↦ (Sum.inl u, true)
            let E3 : Finset ((U ⊕ V) × Bool) := (T'.filter fun v ↦ a < (B₂ v).lo (Fin.last d) ∧
              (B₂ v).lo (Fin.last d) < b).image fun v ↦ (Sum.inr v, false)
            let E4 : Finset ((U ⊕ V) × Bool) := (T'.filter fun v ↦ a < (B₂ v).hi (Fin.last d) ∧
              (B₂ v).hi (Fin.last d) < b).image fun v ↦ (Sum.inr v, true)
            let E := (E1 ∪ E2) ∪ (E3 ∪ E4)
            have hE_card : E.card = K := by
              have hd12 : Disjoint E1 E2 := by
                rw [Finset.disjoint_left]; intro p h1 h2
                obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
                obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2; cases h2'
              have hd34 : Disjoint E3 E4 := by
                rw [Finset.disjoint_left]; intro p h1 h2
                obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
                obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2; cases h2'
              have hd1234 : Disjoint (E1 ∪ E2) (E3 ∪ E4) := by
                rw [Finset.disjoint_left]; intro p h1 h2
                rcases Finset.mem_union.mp h1 with h | h <;>
                  rcases Finset.mem_union.mp h2 with h' | h' <;>
                  (obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
                   obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h'; cases h2')
              rw [Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd12,
                Finset.card_union_of_disjoint hd34,
                Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
                Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
                Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
                Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)]
              rw [← hK, slabEndpointCount_eq_sum_card]; ring
            obtain ⟨m, ⟨e₀, he₀, hm_eq⟩, hm_left, hm_right⟩ :=
              exists_median_finset E (Finset.card_pos.mp (by omega)) coord
            rw [hE_card] at hm_left hm_right
            have hm_ab : a < m ∧ m < b := by
              rw [← hm_eq]
              rcases Finset.mem_union.mp he₀ with h12 | h34
              · rcases Finset.mem_union.mp h12 with h1 | h2
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1; exact (Finset.mem_filter.mp hu).2
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2; exact (Finset.mem_filter.mp hu).2
              · rcases Finset.mem_union.mp h34 with h3 | h4
                · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h3; exact (Finset.mem_filter.mp hv).2
                · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h4; exact (Finset.mem_filter.mp hv).2
            let S1s := S'.filter fun u ↦
              (a < (B₁ u).lo (Fin.last d) ∧ (B₁ u).lo (Fin.last d) < m) ∨
              (a < (B₁ u).hi (Fin.last d) ∧ (B₁ u).hi (Fin.last d) < m)
            let T1s := T'.filter fun v ↦
              (a < (B₂ v).lo (Fin.last d) ∧ (B₂ v).lo (Fin.last d) < m) ∨
              (a < (B₂ v).hi (Fin.last d) ∧ (B₂ v).hi (Fin.last d) < m)
            let S1l := S'.filter fun u ↦
              (B₁ u).lo (Fin.last d) ≤ a ∧ m ≤ (B₁ u).hi (Fin.last d)
            let T1l := T'.filter fun v ↦
              (B₂ v).lo (Fin.last d) ≤ a ∧ m ≤ (B₂ v).hi (Fin.last d)
            let S2s := S'.filter fun u ↦
              (m < (B₁ u).lo (Fin.last d) ∧ (B₁ u).lo (Fin.last d) < b) ∨
              (m < (B₁ u).hi (Fin.last d) ∧ (B₁ u).hi (Fin.last d) < b)
            let T2s := T'.filter fun v ↦
              (m < (B₂ v).lo (Fin.last d) ∧ (B₂ v).lo (Fin.last d) < b) ∨
              (m < (B₂ v).hi (Fin.last d) ∧ (B₂ v).hi (Fin.last d) < b)
            let S2l := S'.filter fun u ↦
              (B₁ u).lo (Fin.last d) ≤ m ∧ b ≤ (B₁ u).hi (Fin.last d)
            let T2l := T'.filter fun v ↦
              (B₂ v).lo (Fin.last d) ≤ m ∧ b ≤ (B₂ v).hi (Fin.last d)
            let Sm := S'.filter fun u ↦
              (B₁ u).lo (Fin.last d) ≤ m ∧ m ≤ (B₁ u).hi (Fin.last d)
            let Tm := T'.filter fun v ↦
              (B₂ v).lo (Fin.last d) ≤ m ∧ m ≤ (B₂ v).hi (Fin.last d)
            let K1 := slabEndpointCount B₁ B₂ S1s T1s a m
            let K2 := slabEndpointCount B₁ B₂ S2s T2s m b
            have hK1_le : K1 ≤ (E.filter fun p ↦ coord p < m).card := by
              let F1 : Finset ((U ⊕ V) × Bool) := (S1s.filter fun u ↦ a < (B₁ u).lo (Fin.last d) ∧
                (B₁ u).lo (Fin.last d) < m).image fun u ↦ (Sum.inl u, false)
              let F2 : Finset ((U ⊕ V) × Bool) := (S1s.filter fun u ↦ a < (B₁ u).hi (Fin.last d) ∧
                (B₁ u).hi (Fin.last d) < m).image fun u ↦ (Sum.inl u, true)
              let F3 : Finset ((U ⊕ V) × Bool) := (T1s.filter fun v ↦ a < (B₂ v).lo (Fin.last d) ∧
                (B₂ v).lo (Fin.last d) < m).image fun v ↦ (Sum.inr v, false)
              let F4 : Finset ((U ⊕ V) × Bool) := (T1s.filter fun v ↦ a < (B₂ v).hi (Fin.last d) ∧
                (B₂ v).hi (Fin.last d) < m).image fun v ↦ (Sum.inr v, true)
              have hcardF : ((F1 ∪ F2) ∪ (F3 ∪ F4)).card = K1 := by
                have hd12 : Disjoint F1 F2 := by
                  rw [Finset.disjoint_left]; intro p h1 h2
                  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
                  obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2; cases h2'
                have hd34 : Disjoint F3 F4 := by
                  rw [Finset.disjoint_left]; intro p h1 h2
                  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
                  obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2; cases h2'
                have hd1234 : Disjoint (F1 ∪ F2) (F3 ∪ F4) := by
                  rw [Finset.disjoint_left]; intro p h1 h2
                  rcases Finset.mem_union.mp h1 with h | h <;>
                    rcases Finset.mem_union.mp h2 with h' | h' <;>
                    (obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
                     obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h'; cases h2')
                rw [Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd12,
                  Finset.card_union_of_disjoint hd34,
                  Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
                  Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
                  Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
                  Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)]
                dsimp only [K1]; rw [slabEndpointCount_eq_sum_card]; ring
              rw [← hcardF]
              refine Finset.card_le_card fun p hp ↦ Finset.mem_filter.mpr ?_
              rcases Finset.mem_union.mp hp with h12 | h34
              · rcases Finset.mem_union.mp h12 with h1 | h2
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
                  have h1' := Finset.mem_filter.mp hu
                  exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
                      ⟨(Finset.mem_filter.mp h1'.1).1, h1'.2.1, h1'.2.2.trans hm_ab.2⟩, rfl⟩)),
                    h1'.2.2⟩
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
                  have h2' := Finset.mem_filter.mp hu
                  exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
                      ⟨(Finset.mem_filter.mp h2'.1).1, h2'.2.1, h2'.2.2.trans hm_ab.2⟩, rfl⟩)),
                    h2'.2.2⟩
              · rcases Finset.mem_union.mp h34 with h3 | h4
                · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h3
                  have h3' := Finset.mem_filter.mp hv
                  exact ⟨Finset.mem_union_right _ (Finset.mem_union_left _
                    (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
                      ⟨(Finset.mem_filter.mp h3'.1).1, h3'.2.1, h3'.2.2.trans hm_ab.2⟩, rfl⟩)),
                    h3'.2.2⟩
                · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h4
                  have h4' := Finset.mem_filter.mp hv
                  exact ⟨Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
                      ⟨(Finset.mem_filter.mp h4'.1).1, h4'.2.1, h4'.2.2.trans hm_ab.2⟩, rfl⟩)),
                    h4'.2.2⟩
            have hK2_le : K2 ≤ (E.filter fun p ↦ m < coord p).card := by
              let F1 : Finset ((U ⊕ V) × Bool) := (S2s.filter fun u ↦ m < (B₁ u).lo (Fin.last d) ∧
                (B₁ u).lo (Fin.last d) < b).image fun u ↦ (Sum.inl u, false)
              let F2 : Finset ((U ⊕ V) × Bool) := (S2s.filter fun u ↦ m < (B₁ u).hi (Fin.last d) ∧
                (B₁ u).hi (Fin.last d) < b).image fun u ↦ (Sum.inl u, true)
              let F3 : Finset ((U ⊕ V) × Bool) := (T2s.filter fun v ↦ m < (B₂ v).lo (Fin.last d) ∧
                (B₂ v).lo (Fin.last d) < b).image fun v ↦ (Sum.inr v, false)
              let F4 : Finset ((U ⊕ V) × Bool) := (T2s.filter fun v ↦ m < (B₂ v).hi (Fin.last d) ∧
                (B₂ v).hi (Fin.last d) < b).image fun v ↦ (Sum.inr v, true)
              have hcardF : ((F1 ∪ F2) ∪ (F3 ∪ F4)).card = K2 := by
                have hd12 : Disjoint F1 F2 := by
                  rw [Finset.disjoint_left]; intro p h1 h2
                  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
                  obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2; cases h2'
                have hd34 : Disjoint F3 F4 := by
                  rw [Finset.disjoint_left]; intro p h1 h2
                  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
                  obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2; cases h2'
                have hd1234 : Disjoint (F1 ∪ F2) (F3 ∪ F4) := by
                  rw [Finset.disjoint_left]; intro p h1 h2
                  rcases Finset.mem_union.mp h1 with h | h <;>
                    rcases Finset.mem_union.mp h2 with h' | h' <;>
                    (obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
                     obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h'; cases h2')
                rw [Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd12,
                  Finset.card_union_of_disjoint hd34,
                  Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
                  Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
                  Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
                  Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)]
                dsimp only [K2]; rw [slabEndpointCount_eq_sum_card]; ring
              rw [← hcardF]
              refine Finset.card_le_card fun p hp ↦ Finset.mem_filter.mpr ?_
              rcases Finset.mem_union.mp hp with h12 | h34
              · rcases Finset.mem_union.mp h12 with h1 | h2
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
                  have h1' := Finset.mem_filter.mp hu
                  exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
                      ⟨(Finset.mem_filter.mp h1'.1).1, hm_ab.1.trans h1'.2.1, h1'.2.2⟩, rfl⟩)),
                    h1'.2.1⟩
                · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
                  have h2' := Finset.mem_filter.mp hu
                  exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
                      ⟨(Finset.mem_filter.mp h2'.1).1, hm_ab.1.trans h2'.2.1, h2'.2.2⟩, rfl⟩)),
                    h2'.2.1⟩
              · rcases Finset.mem_union.mp h34 with h3 | h4
                · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h3
                  have h3' := Finset.mem_filter.mp hv
                  exact ⟨Finset.mem_union_right _ (Finset.mem_union_left _
                    (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
                      ⟨(Finset.mem_filter.mp h3'.1).1, hm_ab.1.trans h3'.2.1, h3'.2.2⟩, rfl⟩)),
                    h3'.2.1⟩
                · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h4
                  have h4' := Finset.mem_filter.mp hv
                  exact ⟨Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
                      ⟨(Finset.mem_filter.mp h4'.1).1, hm_ab.1.trans h4'.2.1, h4'.2.2⟩, rfl⟩)),
                    h4'.2.1⟩
            have hK1_half : K1 ≤ K / 2 := hK1_le.trans hm_left
            have hK2_half : K2 ≤ K / 2 := hK2_le.trans hm_right
            have hK12_sum : K1 + K2 ≤ K := by
              have hdisj : Disjoint (E.filter fun p ↦ coord p < m)
                  (E.filter fun p ↦ m < coord p) := by
                rw [Finset.disjoint_left]; intro p h1 h2
                linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
              have hun : (E.filter fun p ↦ coord p < m).card +
                  (E.filter fun p ↦ m < coord p).card ≤ E.card := by
                rw [← Finset.card_union_of_disjoint hdisj]
                exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
                  (Finset.filter_subset _ _))
              omega
            obtain ⟨cL, hcL_ok, hcL_cov, hcL_wt⟩ := ihK K1 (by omega) S1s T1s a m
              (fun u hu ↦ (Finset.mem_filter.mp hu).2) (fun v hv ↦ (Finset.mem_filter.mp hv).2) rfl
            obtain ⟨cR, hcR_ok, hcR_cov, hcR_wt⟩ := ihK K2 (by omega) S2s T2s m b
              (fun u hu ↦ (Finset.mem_filter.mp hu).2) (fun v hv ↦ (Finset.mem_filter.mp hv).2) rfl
            let B₁' : U → AxisAlignedBox d := fun u ↦ dropLastBox (B₁ u)
            let B₂' : V → AxisAlignedBox d := fun v ↦ dropLastBox (B₂ v)
            obtain ⟨cm, hcm_ok, hcm_cov, hcm_wt⟩ := ih_dim B₁' B₂' Sm Tm
            obtain ⟨c1a, hc1a_ok, hc1a_cov, hc1a_wt⟩ := ih_dim B₁' B₂' S1s T1l
            obtain ⟨c1b, hc1b_ok, hc1b_cov, hc1b_wt⟩ := ih_dim B₁' B₂' S1l T1s
            obtain ⟨c2a, hc2a_ok, hc2a_cov, hc2a_wt⟩ := ih_dim B₁' B₂' S2s T2l
            obtain ⟨c2b, hc2b_ok, hc2b_cov, hc2b_wt⟩ := ih_dim B₁' B₂' S2l T2s
            let cov := cL ++ cR ++ cm ++ c1a ++ c1b ++ c2a ++ c2b
            refine ⟨cov, ?_, ?_, ?_⟩
            · intro p hp
              have hlift : ∀ {A : Finset U} {C : Finset V} {c : List (Finset U × Finset V)},
                  A ⊆ S' → C ⊆ T' →
                  (∀ u ∈ A, ∀ v ∈ C,
                    max ((B₁ u).lo (Fin.last d)) ((B₂ v).lo (Fin.last d)) ≤
                    min ((B₁ u).hi (Fin.last d)) ((B₂ v).hi (Fin.last d))) →
                  (∀ q ∈ c, q.1 ⊆ A ∧ q.2 ⊆ C ∧
                    ∀ u ∈ q.1, ∀ v ∈ q.2, ((B₁' u).toSet ∩ (B₂' v).toSet).Nonempty) →
                  p ∈ c → p.1 ⊆ S' ∧ p.2 ⊆ T' ∧
                    ∀ u ∈ p.1, ∀ v ∈ p.2, ((B₁ u).toSet ∩ (B₂ v).toSet).Nonempty := by
                intro A C c hA hC hlast hok hpc
                obtain ⟨h1, h2, h3⟩ := hok p hpc
                exact ⟨h1.trans hA, h2.trans hC, fun u hu v hv ↦
                  (nonempty_inter_succ_iff (B₁ u) (B₂ v)).mpr ⟨h3 u hu v hv,
                    hlast u (h1 hu) v (h2 hv)⟩⟩
              simp only [cov, List.mem_append] at hp
              rcases hp with (((((hL | hR) | hm_) | h1a) | h1b) | h2a) | h2b
              · obtain ⟨h1, h2, h3⟩ := hcL_ok p hL
                exact ⟨h1.trans (Finset.filter_subset _ _), h2.trans (Finset.filter_subset _ _), h3⟩
              · obtain ⟨h1, h2, h3⟩ := hcR_ok p hR
                exact ⟨h1.trans (Finset.filter_subset _ _), h2.trans (Finset.filter_subset _ _), h3⟩
              · exact hlift (Finset.filter_subset _ _) (Finset.filter_subset _ _)
                  (fun u hu v hv ↦ by
                    have h1 := (Finset.mem_filter.mp hu).2; have h2 := (Finset.mem_filter.mp hv).2
                    exact max_le (le_min (h1.1.trans h1.2) (h1.1.trans h2.2))
                      (le_min (h2.1.trans h1.2) (h2.1.trans h2.2))) hcm_ok hm_
              · exact hlift (Finset.filter_subset _ _) (Finset.filter_subset _ _)
                  (fun u hu v hv ↦ by
                    have h1 := (Finset.mem_filter.mp hu).2; have h2 := (Finset.mem_filter.mp hv).2
                    have hle1 := (B₁ u).le (Fin.last d); have hle2 := (B₂ v).le (Fin.last d)
                    have hu1 : a < (B₁ u).hi (Fin.last d) := by
                      rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
                    have hu2 : (B₁ u).lo (Fin.last d) < m := by
                      rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
                    exact max_le (le_min hle1 (hu2.le.trans h2.2))
                      (le_min (h2.1.trans hu1.le) hle2))
                  hc1a_ok h1a
              · exact hlift (Finset.filter_subset _ _) (Finset.filter_subset _ _)
                  (fun u hu v hv ↦ by
                    have h1 := (Finset.mem_filter.mp hu).2; have h2 := (Finset.mem_filter.mp hv).2
                    have hle1 := (B₁ u).le (Fin.last d); have hle2 := (B₂ v).le (Fin.last d)
                    have hv1 : a < (B₂ v).hi (Fin.last d) := by
                      rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
                    have hv2 : (B₂ v).lo (Fin.last d) < m := by
                      rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
                    exact max_le (le_min hle1 (h1.1.trans hv1.le))
                      (le_min (hv2.le.trans h1.2) hle2))
                  hc1b_ok h1b
              · exact hlift (Finset.filter_subset _ _) (Finset.filter_subset _ _)
                  (fun u hu v hv ↦ by
                    have h1 := (Finset.mem_filter.mp hu).2; have h2 := (Finset.mem_filter.mp hv).2
                    have hle1 := (B₁ u).le (Fin.last d); have hle2 := (B₂ v).le (Fin.last d)
                    have hu1 : m < (B₁ u).hi (Fin.last d) := by
                      rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
                    have hu2 : (B₁ u).lo (Fin.last d) < b := by
                      rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
                    exact max_le (le_min hle1 (hu2.le.trans h2.2))
                      (le_min (h2.1.trans hu1.le) hle2))
                  hc2a_ok h2a
              · exact hlift (Finset.filter_subset _ _) (Finset.filter_subset _ _)
                  (fun u hu v hv ↦ by
                    have h1 := (Finset.mem_filter.mp hu).2; have h2 := (Finset.mem_filter.mp hv).2
                    have hle1 := (B₁ u).le (Fin.last d); have hle2 := (B₂ v).le (Fin.last d)
                    have hv1 : m < (B₂ v).hi (Fin.last d) := by
                      rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
                    have hv2 : (B₂ v).lo (Fin.last d) < b := by
                      rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
                    exact max_le (le_min hle1 (h1.1.trans hv1.le))
                      (le_min (hv2.le.trans h1.2) hle2))
                  hc2b_ok h2b
            · intro u huS v hvT hinter
              obtain ⟨hproj, hlast⟩ := (nonempty_inter_succ_iff (B₁ u) (B₂ v)).mp hinter
              have hcases := slab_interval_cases (m := m) ((B₁ u).le (Fin.last d))
                ((B₂ v).le (Fin.last d)) (hS'short u huS) (hT'short v hvT) hlast
              rcases hcases with hm_c | h11 | h12 | h13 | h21 | h22 | h23
              · obtain ⟨p, hp, hu, hv⟩ := hcm_cov u (Finset.mem_filter.mpr ⟨huS, hm_c.1, hm_c.2.1⟩)
                  v (Finset.mem_filter.mpr ⟨hvT, hm_c.2.2.1, hm_c.2.2.2⟩) hproj
                exact ⟨p, by simp [cov, hp], hu, hv⟩
              · obtain ⟨p, hp, hu, hv⟩ := hcL_cov u (Finset.mem_filter.mpr ⟨huS, h11.1⟩)
                  v (Finset.mem_filter.mpr ⟨hvT, h11.2⟩) hinter
                exact ⟨p, by simp [cov, hp], hu, hv⟩
              · obtain ⟨p, hp, hu, hv⟩ := hc1a_cov u (Finset.mem_filter.mpr ⟨huS, h12.1⟩)
                  v (Finset.mem_filter.mpr ⟨hvT, h12.2⟩) hproj
                exact ⟨p, by simp [cov, hp], hu, hv⟩
              · obtain ⟨p, hp, hu, hv⟩ := hc1b_cov u (Finset.mem_filter.mpr ⟨huS, h13.1⟩)
                  v (Finset.mem_filter.mpr ⟨hvT, h13.2⟩) hproj
                exact ⟨p, by simp [cov, hp], hu, hv⟩
              · obtain ⟨p, hp, hu, hv⟩ := hcR_cov u (Finset.mem_filter.mpr ⟨huS, h21.1⟩)
                  v (Finset.mem_filter.mpr ⟨hvT, h21.2⟩) hinter
                exact ⟨p, by simp [cov, hp], hu, hv⟩
              · obtain ⟨p, hp, hu, hv⟩ := hc2a_cov u (Finset.mem_filter.mpr ⟨huS, h22.1⟩)
                  v (Finset.mem_filter.mpr ⟨hvT, h22.2⟩) hproj
                exact ⟨p, by simp [cov, hp], hu, hv⟩
              · obtain ⟨p, hp, hu, hv⟩ := hc2b_cov u (Finset.mem_filter.mpr ⟨huS, h23.1⟩)
                  v (Finset.mem_filter.mpr ⟨hvT, h23.2⟩) hproj
                exact ⟨p, by simp [cov, hp], hu, hv⟩
            · have hrec_b : ∀ {Ki : ℕ} {ci : List (Finset U × Finset V)}, Ki ≤ K / 2 →
                  (ci.map fun p ↦ p.1.card + p.2.card).sum ≤
                    10 ^ (d + 1) * Ki * (Nat.log 2 Ki + (d + 2)) ^ (d + 1) →
                  (ci.map fun p ↦ p.1.card + p.2.card).sum ≤
                    10 ^ (d + 1) * Ki * (Nat.log 2 K + (d + 1)) ^ (d + 1) := by
                intro Ki ci hKi hwt
                by_cases hK2 : 2 ≤ K
                · have hlog : Nat.log 2 Ki + (d + 2) ≤ Nat.log 2 K + (d + 1) := by
                    have h1 := Nat.log_mono_right (b := 2) hKi
                    have h2 := nat_log_two_div_two_add_one hK2
                    omega
                  exact hwt.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog (d + 1)))
                · have hKi0 : Ki = 0 := by omega
                  subst hKi0; simpa using hwt
              have hlow_b : ∀ {A : Finset U} {C : Finset V} {ci : List (Finset U × Finset V)},
                  A ⊆ S' → C ⊆ T' →
                  (ci.map fun p ↦ p.1.card + p.2.card).sum ≤
                    10 ^ d * (2 * (A.card + C.card)) *
                      (Nat.log 2 (2 * (A.card + C.card)) + (d + 1)) ^ d →
                  (ci.map fun p ↦ p.1.card + p.2.card).sum ≤
                    10 ^ d * (2 * K) * (Nat.log 2 K + (d + 2)) ^ d := by
                intro A C ci hA hC hwt
                have hAC : 2 * (A.card + C.card) ≤ 2 * K := by
                  have h1 := Finset.card_le_card hA; have h2 := Finset.card_le_card hC; omega
                have hlog : Nat.log 2 (2 * (A.card + C.card)) + (d + 1) ≤
                  Nat.log 2 K + (d + 2) := by
                  have h1 := Nat.log_mono_right (b := 2) hAC
                  have h2 := nat_log_two_two_mul (by omega : 1 ≤ K); omega
                exact hwt.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hAC)
                  (Nat.pow_le_pow_left hlog d))
              have bL := hrec_b hK1_half hcL_wt
              have bR := hrec_b hK2_half hcR_wt
              have bm := hlow_b (Finset.filter_subset _ _) (Finset.filter_subset _ _) hcm_wt
              have b1a := hlow_b (Finset.filter_subset _ _) (Finset.filter_subset _ _) hc1a_wt
              have b1b := hlow_b (Finset.filter_subset _ _) (Finset.filter_subset _ _) hc1b_wt
              have b2a := hlow_b (Finset.filter_subset _ _) (Finset.filter_subset _ _) hc2a_wt
              have b2b := hlow_b (Finset.filter_subset _ _) (Finset.filter_subset _ _) hc2b_wt
              simp only [cov, List.map_append, List.sum_append]
              have hLR : (cL.map fun p ↦ p.1.card + p.2.card).sum +
                  (cR.map fun p ↦ p.1.card + p.2.card).sum ≤
                  10 ^ (d + 1) * K * (Nat.log 2 K + (d + 1)) ^ (d + 1) := by
                calc (cL.map fun p ↦ p.1.card + p.2.card).sum +
                      (cR.map fun p ↦ p.1.card + p.2.card).sum
                    ≤ 10 ^ (d + 1) * (K1 + K2) * (Nat.log 2 K + (d + 1)) ^ (d + 1) := by
                      have := Nat.add_le_add bL bR; linarith
                  _ ≤ 10 ^ (d + 1) * K * (Nat.log 2 K + (d + 1)) ^ (d + 1) :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK12_sum)
              have h5low : (cm.map fun p ↦ p.1.card + p.2.card).sum +
                  (c1a.map fun p ↦ p.1.card + p.2.card).sum +
                  (c1b.map fun p ↦ p.1.card + p.2.card).sum +
                  (c2a.map fun p ↦ p.1.card + p.2.card).sum +
                  (c2b.map fun p ↦ p.1.card + p.2.card).sum ≤
                  10 ^ (d + 1) * K * (Nat.log 2 K + (d + 2)) ^ d := by
                have hsum5 : (cm.map fun p ↦ p.1.card + p.2.card).sum +
                    (c1a.map fun p ↦ p.1.card + p.2.card).sum +
                    (c1b.map fun p ↦ p.1.card + p.2.card).sum +
                    (c2a.map fun p ↦ p.1.card + p.2.card).sum +
                    (c2b.map fun p ↦ p.1.card + p.2.card).sum ≤
                    5 * (10 ^ d * (2 * K) * (Nat.log 2 K + (d + 2)) ^ d) := by omega
                have heq5 : 5 * (10 ^ d * (2 * K) * (Nat.log 2 K + (d + 2)) ^ d) =
                    10 ^ (d + 1) * K * (Nat.log 2 K + (d + 2)) ^ d := by ring
                omega
              have hpow := pow_add_succ_pow_le (Nat.log 2 K + (d + 1)) d
              have hstep : 10 ^ (d + 1) * K * (Nat.log 2 K + (d + 1)) ^ (d + 1) +
                  10 ^ (d + 1) * K * (Nat.log 2 K + (d + 2)) ^ d ≤
                  10 ^ (d + 1) * K * (Nat.log 2 K + (d + 2)) ^ (d + 1) := by
                rw [← mul_add]
                exact Nat.mul_le_mul_left _ (by simpa [Nat.add_assoc] using hpow)
              omega
      obtain ⟨a, b, hSa, hTb⟩ := exists_enclosing_slab B₁ B₂ S T
      have hKeq : slabEndpointCount B₁ B₂ S T a b = 2 * (S.card + T.card) := by
        rw [slabEndpointCount_eq_sum_card]
        have h1 : (S.filter fun u ↦ a < (B₁ u).lo (Fin.last d) ∧
            (B₁ u).lo (Fin.last d) < b) = S := by
          rw [Finset.filter_eq_self]; intro u hu
          exact ⟨(hSa u hu).1, ((B₁ u).le _).trans_lt (hSa u hu).2⟩
        have h2 : (S.filter fun u ↦ a < (B₁ u).hi (Fin.last d) ∧
            (B₁ u).hi (Fin.last d) < b) = S := by
          rw [Finset.filter_eq_self]; intro u hu
          exact ⟨(hSa u hu).1.trans_le ((B₁ u).le _), (hSa u hu).2⟩
        have h3 : (T.filter fun v ↦ a < (B₂ v).lo (Fin.last d) ∧
            (B₂ v).lo (Fin.last d) < b) = T := by
          rw [Finset.filter_eq_self]; intro v hv
          exact ⟨(hTb v hv).1, ((B₂ v).le _).trans_lt (hTb v hv).2⟩
        have h4 : (T.filter fun v ↦ a < (B₂ v).hi (Fin.last d) ∧
            (B₂ v).hi (Fin.last d) < b) = T := by
          rw [Finset.filter_eq_self]; intro v hv
          exact ⟨(hTb v hv).1.trans_le ((B₂ v).le _), (hTb v hv).2⟩
        rw [h1, h2, h3, h4]; ring
      exact hslab (2 * (S.card + T.card)) S T a b
        (fun u hu ↦ Or.inl ⟨(hSa u hu).1, ((B₁ u).le _).trans_lt (hSa u hu).2⟩)
        (fun v hv ↦ Or.inl ⟨(hTb v hv).1, ((B₂ v).le _).trans_lt (hTb v hv).2⟩) hKeq

end Papers.arxiv_2504_05861
