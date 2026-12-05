module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, L. Sunil Chandran,
   "Vertex-Based Localization of Turán's Theorem", arXiv:2504.02806,
   https://arxiv.org/abs/2504.02806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_02806.ExtremalStructure

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Elimination of Exceptional Induced Subgraphs X and Y (Cases 2 and 3)

This module formalizes Cases 2 (`G' ≅ X`, lines 602–631) and 3 (`G' ≅ Y`, lines 632–657) in
Section 2.2.3 of *Vertex-Based Localization of Turán's Theorem*
(`arXiv:2504.02806`), proving under standard Lean axioms that removing a maximum clique `C` from
a vertex-localized extremal graph `G` can never leave an induced subgraph isomorphic to either the
paraglider graph `X = \overline{P_2 \cup P_3}` or `Y = \overline{P_3}`.

## Main declarations

- `not_extremal_of_induce_isParagliderGraph`: no vertex-localized extremal graph `G` with maximum
  clique `C` (`u ∈ C`) can have `G.induce ((C : Set V)ᶜ)` isomorphic to `paragliderGraph`.
- `not_extremal_of_induce_isPathThreeComplGraph`: no vertex-localized extremal graph `G` with
  maximum clique `C` (`u ∈ C`) can have `G.induce ((C : Set V)ᶜ)` isomorphic to
  `pathThreeComplGraph`.

## Source correspondence

- Section 2.2.3, Case 2 (`G' ≅ X`, Subcases 2.1 and 2.2):
  `not_extremal_of_induce_isParagliderGraph`.
- Section 2.2.3, Case 3 (`G' ≅ Y`, Subcases 3.1 and 3.2):
  `not_extremal_of_induce_isPathThreeComplGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_02806

open Finset Fintype SimpleGraph

/-! ### 1. Cardinality, Induced Clique Number, and Weight-Profile Formulas -/

private lemma card_compl_eq_sub {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C : Finset V} {u : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) :
    Fintype.card ↥((C : Set V)ᶜ) = Fintype.card V - vertexCliqueWeight G u := by
  have hcu : vertexCliqueWeight G u = G.cliqueNum :=
    vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hu
  have hcardC : #C = vertexCliqueWeight G u := hC.card_eq.trans hcu.symm
  change Fintype.card {x : V // x ∉ C} = Fintype.card V - vertexCliqueWeight G u
  rw [Fintype.card_subtype_compl (fun x ↦ x ∈ C), Fintype.card_coe, hcardC]

private lemma card_eq_card_compl_add {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C : Finset V} {u : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) :
    Fintype.card V = Fintype.card ↥((C : Set V)ᶜ) + vertexCliqueWeight G u := by
  have hle : vertexCliqueWeight G u ≤ Fintype.card V := vertexCliqueWeight_le_card G u
  rw [card_compl_eq_sub hC hu]
  omega

private lemma card_sub_weight_real {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C : Finset V} {u : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) :
    (Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ) =
      (Fintype.card ↥((C : Set V)ᶜ) : ℝ) := by
  have hcast : (Fintype.card V : ℝ) =
      (Fintype.card ↥((C : Set V)ᶜ) : ℝ) + (vertexCliqueWeight G u : ℝ) := by
    exact_mod_cast card_eq_card_compl_add hC hu
  linarith

private lemma cliqueNum_le_vertexCliqueWeight_of_induce_iso {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} {C : Finset V} {u : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C)
    (e : G.induce ((C : Set V)ᶜ) ≃g H) :
    H.cliqueNum ≤ vertexCliqueWeight G u := by
  obtain ⟨s, hs⟩ := H.exists_isNClique_cliqueNum
  let s' : Finset ↥((C : Set V)ᶜ) := s.map e.symm.toEquiv.toEmbedding
  have hs' : (G.induce ((C : Set V)ᶜ)).IsClique (s' : Set ↥((C : Set V)ᶜ)) := by
    intro a ha b hb hab
    simp only [s', Finset.coe_map, Set.mem_image, Finset.mem_coe,
      Function.Embedding.coeFn_mk] at ha hb
    rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    exact e.symm.map_rel_iff.mpr (hs.isClique hx hy fun h ↦ hab (congrArg e.symm h))
  calc
    H.cliqueNum = #s' := by rw [Finset.card_map, hs.card_eq]
    _ ≤ (G.induce ((C : Set V)ᶜ)).cliqueNum := hs'.card_le_cliqueNum
    _ ≤ G.cliqueNum := G.cliqueNum_induce_le ((C : Set V)ᶜ)
    _ = vertexCliqueWeight G u := (vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hu).symm

private lemma induce_weight_sum_diff_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {u : V}
    (hExt : IsVertexLocalizedExtremal G) (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) :
    (Fintype.card ↥((C : Set V)ᶜ) : ℝ) / 2 *
        (∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) -
      (Fintype.card ↥((C : Set V)ᶜ) : ℝ) / 2 *
        (∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight (G.induce ((C : Set V)ᶜ)) v : ℝ) - 1) /
            (vertexCliqueWeight (G.induce ((C : Set V)ᶜ)) v : ℝ)) < 1 := by
  have hdiff := extremal_induce_diff_lt_one hExt hC hu
  rwa [card_sub_weight_real hC hu] at hdiff

private lemma sum_compl_ge_of_uniform {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C : Finset V} {t k : ℕ}
    (hk1 : 1 ≤ k) (hkt : k ≤ t)
    (hunif : ∀ v : V, vertexCliqueWeight G v = t) :
    (Fintype.card ↥((C : Set V)ᶜ) : ℝ) * (((k : ℝ) - 1) / (k : ℝ)) ≤
      ∑ v : ↥((C : Set V)ᶜ),
        ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ) := by
  calc
    (Fintype.card ↥((C : Set V)ᶜ) : ℝ) * (((k : ℝ) - 1) / (k : ℝ))
        = ∑ _v : ↥((C : Set V)ᶜ), (((k : ℝ) - 1) / (k : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [hunif v.1]
          exact sub_one_div_mono hk1 hkt

private lemma sum_compl_ge_of_one_light {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C : Finset V} {v₀ : V} {t k : ℕ}
    (hk2 : 2 ≤ k) (hkt : k ≤ t) (hv₀C : v₀ ∉ C)
    (hv₀_wt : vertexCliqueWeight G v₀ = t - 1)
    (hother : ∀ v : V, v ≠ v₀ → vertexCliqueWeight G v = t) :
    (((k - 1 : ℕ) : ℝ) - 1) / ((k - 1 : ℕ) : ℝ) +
        ((Fintype.card ↥((C : Set V)ᶜ) - 1 : ℕ) : ℝ) * (((k : ℝ) - 1) / (k : ℝ)) ≤
      ∑ v : ↥((C : Set V)ᶜ),
        ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ) := by
  let s₀ : ↥((C : Set V)ᶜ) := ⟨v₀, hv₀C⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀)]
  have h_s₀ :
      (((k - 1 : ℕ) : ℝ) - 1) / ((k - 1 : ℕ) : ℝ) ≤
        ((vertexCliqueWeight G s₀.1 : ℝ) - 1) / (vertexCliqueWeight G s₀.1 : ℝ) := by
    change (((k - 1 : ℕ) : ℝ) - 1) / ((k - 1 : ℕ) : ℝ) ≤
      ((vertexCliqueWeight G v₀ : ℝ) - 1) / (vertexCliqueWeight G v₀ : ℝ)
    rw [hv₀_wt]
    exact sub_one_div_mono (by omega) (by omega)
  have h_rest :
      ((Fintype.card ↥((C : Set V)ᶜ) - 1 : ℕ) : ℝ) * (((k : ℝ) - 1) / (k : ℝ)) ≤
        ∑ v ∈ Finset.univ.erase s₀,
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ) := by
    have hcard_erase : #(Finset.univ.erase s₀) = Fintype.card ↥((C : Set V)ᶜ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ s₀), Finset.card_univ]
    calc
      ((Fintype.card ↥((C : Set V)ᶜ) - 1 : ℕ) : ℝ) * (((k : ℝ) - 1) / (k : ℝ))
          = ∑ _v ∈ Finset.univ.erase s₀, (((k : ℝ) - 1) / (k : ℝ)) := by
            rw [Finset.sum_const, hcard_erase, nsmul_eq_mul]
      _ ≤ ∑ v ∈ Finset.univ.erase s₀,
            ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ) := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            have hv_ne : v.1 ≠ v₀ := fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h)
            rw [hother v.1 hv_ne]
            exact sub_one_div_mono (by omega) hkt
  linarith

private lemma edgeFinset_card_of_uniform {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {u : V} {t : ℕ}
    (hExt : IsVertexLocalizedExtremal G) (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C)
    (ht : vertexCliqueWeight G u = t)
    (hunif : ∀ v : V, vertexCliqueWeight G v = t) :
    #G.edgeFinset =
      t.choose 2 + #(G.induce ((C : Set V)ᶜ)).edgeFinset +
        Fintype.card ↥((C : Set V)ᶜ) * (t - 1) := by
  have hC_card : #C = t :=
    hC.card_eq.trans ((vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hu).symm.trans ht)
  have hcross :
      (∑ v : ↥((C : Set V)ᶜ), #(C.filter (G.Adj v.1))) =
        Fintype.card ↥((C : Set V)ᶜ) * (t - 1) := by
    have hcongr :
        (∑ v : ↥((C : Set V)ᶜ), #(C.filter (G.Adj v.1))) =
          ∑ _v : ↥((C : Set V)ᶜ), (t - 1) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [extremal_cross_neighbor_card hExt hC hu v, hunif v.1]
    rw [hcongr, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [card_edgeFinset_partition G C hC.isClique, hC_card, hcross]

private lemma vertexLocalizedBound_of_uniform {V : Type*} [Fintype V]
    {G : SimpleGraph V} {t : ℕ}
    (hunif : ∀ v : V, vertexCliqueWeight G v = t) :
    vertexLocalizedBound G =
      (Fintype.card V : ℝ) / 2 * ((Fintype.card V : ℝ) * (((t : ℝ) - 1) / (t : ℝ))) := by
  rw [vertexLocalizedBound_def]
  congr 1
  have hcongr :
      (∑ v : V, ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)) =
        ∑ _v : V, (((t : ℝ) - 1) / (t : ℝ)) := by
    refine Finset.sum_congr rfl fun v _ ↦ by rw [hunif v]
  rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma edgeFinset_card_of_one_light {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {u v₀ : V} {t : ℕ}
    (hExt : IsVertexLocalizedExtremal G) (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C)
    (ht : vertexCliqueWeight G u = t) (hv₀C : v₀ ∉ C)
    (hv₀_wt : vertexCliqueWeight G v₀ = t - 1)
    (hother : ∀ v : V, v ≠ v₀ → vertexCliqueWeight G v = t) :
    #G.edgeFinset =
      t.choose 2 + #(G.induce ((C : Set V)ᶜ)).edgeFinset +
        ((t - 1 - 1) + (Fintype.card ↥((C : Set V)ᶜ) - 1) * (t - 1)) := by
  have hC_card : #C = t :=
    hC.card_eq.trans ((vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hu).symm.trans ht)
  let s₀ : ↥((C : Set V)ᶜ) := ⟨v₀, hv₀C⟩
  have hcross :
      (∑ v : ↥((C : Set V)ᶜ), #(C.filter (G.Adj v.1))) =
        (t - 1 - 1) + (Fintype.card ↥((C : Set V)ᶜ) - 1) * (t - 1) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀)]
    have hs₀_deg : #(C.filter (G.Adj s₀.1)) = t - 1 - 1 := by
      rw [extremal_cross_neighbor_card hExt hC hu s₀]
      exact congrArg (· - 1) hv₀_wt
    have hrest_deg :
        (∑ v ∈ Finset.univ.erase s₀, #(C.filter (G.Adj v.1))) =
          (Fintype.card ↥((C : Set V)ᶜ) - 1) * (t - 1) := by
      have hcongr :
          (∑ v ∈ Finset.univ.erase s₀, #(C.filter (G.Adj v.1))) =
            ∑ _v ∈ Finset.univ.erase s₀, (t - 1) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hv_ne : v.1 ≠ v₀ := fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h)
        rw [extremal_cross_neighbor_card hExt hC hu v, hother v.1 hv_ne]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s₀),
        Finset.card_univ, smul_eq_mul]
    rw [hs₀_deg, hrest_deg]
  rw [card_edgeFinset_partition G C hC.isClique, hC_card, hcross]

private lemma vertexLocalizedBound_of_one_light {V : Type*} [Fintype V]
    {G : SimpleGraph V} {v₀ : V} {t : ℕ}
    (hv₀_wt : vertexCliqueWeight G v₀ = t - 1)
    (hother : ∀ v : V, v ≠ v₀ → vertexCliqueWeight G v = t) :
    vertexLocalizedBound G =
      (Fintype.card V : ℝ) / 2 *
        ((((t - 1 : ℕ) : ℝ) - 1) / ((t - 1 : ℕ) : ℝ) +
          ((Fintype.card V - 1 : ℕ) : ℝ) * (((t : ℝ) - 1) / (t : ℝ))) := by
  classical
  rw [vertexLocalizedBound_def]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
  have hrest :
      (∑ v ∈ Finset.univ.erase v₀,
          ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)) =
        ((Fintype.card V - 1 : ℕ) : ℝ) * (((t : ℝ) - 1) / (t : ℝ)) := by
    have hcongr :
        (∑ v ∈ Finset.univ.erase v₀,
            ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)) =
          ∑ _v ∈ Finset.univ.erase v₀, (((t : ℝ) - 1) / (t : ℝ)) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [hother v (Finset.mem_erase.mp hv).1]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v₀),
      Finset.card_univ, nsmul_eq_mul]
  rw [hv₀_wt, hrest]

/-! ### 2. Case 2 (`G' ≅ X`): Eliminating Induced Paraglider Subgraphs -/

private lemma vertexLocalizedBound_eq_of_isParagliderGraph {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hH : IsParagliderGraph H) :
    vertexLocalizedBound H = 95 / 12 := by
  rw [isParagliderGraph_iff] at hH
  rcases hH with ⟨e⟩
  rw [← vertexLocalizedBound_congr e, vertexLocalizedBound_paragliderGraph]

private lemma weight_sum_eq_of_isParagliderGraph {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hH : IsParagliderGraph H) :
    (∑ v : W, ((vertexCliqueWeight H v : ℝ) - 1) / (vertexCliqueWeight H v : ℝ)) = 19 / 6 := by
  have hcard : (Fintype.card W : ℝ) = 5 := by exact_mod_cast hH.card_eq
  have hvlb := vertexLocalizedBound_eq_of_isParagliderGraph hH
  rw [vertexLocalizedBound_def, hcard] at hvlb
  linarith

private lemma three_le_weight_of_induce_isParagliderGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} {C : Finset V} {u : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C)
    (hG' : IsParagliderGraph (G.induce ((C : Set V)ᶜ))) :
    3 ≤ vertexCliqueWeight G u := by
  rw [isParagliderGraph_iff] at hG'
  rcases hG' with ⟨e⟩
  have hle := cliqueNum_le_vertexCliqueWeight_of_induce_iso hC hu e
  rwa [paragliderGraph_cliqueNum] at hle

private lemma subcase_paraglider_one_light {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G) {C : Finset V} {u v₀ : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C)
    (hG' : IsParagliderGraph (G.induce ((C : Set V)ᶜ)))
    (hv₀C : v₀ ∉ C)
    (hv₀_wt : vertexCliqueWeight G v₀ = vertexCliqueWeight G u - 1)
    (hother : ∀ v : V, v ≠ v₀ → vertexCliqueWeight G v = vertexCliqueWeight G u) :
    False := by
  classical
  have ht_ge3 : 3 ≤ vertexCliqueWeight G u :=
    three_le_weight_of_induce_isParagliderGraph hC hu hG'
  have hcardS : Fintype.card ↥((C : Set V)ᶜ) = 5 := hG'.card_eq
  by_cases ht4 : 4 ≤ vertexCliqueWeight G u
  · have hdiff := induce_weight_sum_diff_lt_one hExt hC hu
    have hlow := sum_compl_ge_of_one_light (C := C) (by decide : 2 ≤ 4) ht4 hv₀C hv₀_wt hother
    rw [weight_sum_eq_of_isParagliderGraph hG', hcardS] at hdiff
    rw [hcardS] at hlow
    norm_num at hdiff hlow
    linarith
  · have ht3 : vertexCliqueWeight G u = 3 := by omega
    have hcardV : Fintype.card V = 8 := by
      rw [card_eq_card_compl_add hC hu, hcardS, ht3]
    have hv₀_wt3 : vertexCliqueWeight G v₀ = 3 - 1 := hv₀_wt.trans (congrArg (· - 1) ht3)
    have hother3 : ∀ v : V, v ≠ v₀ → vertexCliqueWeight G v = 3 :=
      fun v hv ↦ (hother v hv).trans ht3
    have hedge : #G.edgeFinset = 19 := by
      rw [edgeFinset_card_of_one_light hExt hC hu ht3 hv₀C hv₀_wt3 hother3,
        hG'.card_edgeFinset_eq, hcardS]
      decide
    have hvlb : vertexLocalizedBound G = 62 / 3 := by
      rw [vertexLocalizedBound_of_one_light hv₀_wt3 hother3, hcardV]
      norm_num
    have hfl : Int.floor (vertexLocalizedBound G) = 20 := by
      rw [hvlb, Int.floor_eq_iff]
      constructor <;> norm_num
    have hExt_eq := (isVertexLocalizedExtremal_iff G).mp hExt
    rw [hedge, hfl] at hExt_eq
    omega

private lemma subcase_paraglider_uniform {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G) {C : Finset V} {u : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C)
    (hG' : IsParagliderGraph (G.induce ((C : Set V)ᶜ)))
    (hunif : ∀ v : V, vertexCliqueWeight G v = vertexCliqueWeight G u) :
    False := by
  classical
  have ht_ge3 : 3 ≤ vertexCliqueWeight G u :=
    three_le_weight_of_induce_isParagliderGraph hC hu hG'
  have hcardS : Fintype.card ↥((C : Set V)ᶜ) = 5 := hG'.card_eq
  by_cases ht4 : 4 ≤ vertexCliqueWeight G u
  · have hdiff := induce_weight_sum_diff_lt_one hExt hC hu
    have hlow := sum_compl_ge_of_uniform (C := C) (by decide : 1 ≤ 4) ht4 hunif
    rw [weight_sum_eq_of_isParagliderGraph hG', hcardS] at hdiff
    rw [hcardS] at hlow
    norm_num at hdiff hlow
    linarith
  · have ht3 : vertexCliqueWeight G u = 3 := by omega
    have hcardV : Fintype.card V = 8 := by
      rw [card_eq_card_compl_add hC hu, hcardS, ht3]
    have hunif3 : ∀ v : V, vertexCliqueWeight G v = 3 := fun v ↦ (hunif v).trans ht3
    have hedge : #G.edgeFinset = 20 := by
      rw [edgeFinset_card_of_uniform hExt hC hu ht3 hunif3, hG'.card_edgeFinset_eq, hcardS]
      decide
    have hvlb : vertexLocalizedBound G = 64 / 3 := by
      rw [vertexLocalizedBound_of_uniform hunif3, hcardV]
      norm_num
    have hfl : Int.floor (vertexLocalizedBound G) = 21 := by
      rw [hvlb, Int.floor_eq_iff]
      constructor <;> norm_num
    have hExt_eq := (isVertexLocalizedExtremal_iff G).mp hExt
    rw [hedge, hfl] at hExt_eq
    omega

/-- No vertex-localized extremal graph `G` has an induced complement `G.induce ((C : Set V)ᶜ)`
of a maximum clique `C` (`u ∈ C`) isomorphic to the paraglider graph
`X = \overline{P_2 \cup P_3}`. -/
theorem not_extremal_of_induce_isParagliderGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G) {C : Finset V} {u : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C)
    (hG' : IsParagliderGraph (G.induce ((C : Set V)ᶜ))) :
    False := by
  rcases claim_extremal_weights hExt hC hu with hunif | ⟨v₀, hv₀C, hv₀_wt, hother⟩
  · exact subcase_paraglider_uniform hExt hC hu hG' hunif
  · exact subcase_paraglider_one_light hExt hC hu hG' hv₀C hv₀_wt hother

/-! ### 3. Case 3 (`G' ≅ Y`): Eliminating Induced `\overline{P_3}` Subgraphs -/

private lemma vertexLocalizedBound_eq_of_isPathThreeComplGraph {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hH : IsPathThreeComplGraph H) :
    vertexLocalizedBound H = 3 / 2 := by
  rw [isPathThreeComplGraph_iff] at hH
  rcases hH with ⟨e⟩
  rw [← vertexLocalizedBound_congr e, vertexLocalizedBound_pathThreeComplGraph]

private lemma weight_sum_eq_of_isPathThreeComplGraph {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hH : IsPathThreeComplGraph H) :
    (∑ v : W, ((vertexCliqueWeight H v : ℝ) - 1) / (vertexCliqueWeight H v : ℝ)) = 1 := by
  have hcard : (Fintype.card W : ℝ) = 3 := by exact_mod_cast hH.card_eq
  have hvlb := vertexLocalizedBound_eq_of_isPathThreeComplGraph hH
  rw [vertexLocalizedBound_def, hcard] at hvlb
  linarith

private lemma two_le_weight_of_induce_isPathThreeComplGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} {C : Finset V} {u : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C)
    (hG' : IsPathThreeComplGraph (G.induce ((C : Set V)ᶜ))) :
    2 ≤ vertexCliqueWeight G u := by
  rw [isPathThreeComplGraph_iff] at hG'
  rcases hG' with ⟨e⟩
  have hle := cliqueNum_le_vertexCliqueWeight_of_induce_iso hC hu e
  rwa [pathThreeComplGraph_cliqueNum] at hle

private lemma subcase_pathThreeCompl_one_light {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G) {C : Finset V} {u v₀ : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C)
    (hG' : IsPathThreeComplGraph (G.induce ((C : Set V)ᶜ)))
    (hv₀C : v₀ ∉ C)
    (hv₀_wt : vertexCliqueWeight G v₀ = vertexCliqueWeight G u - 1)
    (hother : ∀ v : V, v ≠ v₀ → vertexCliqueWeight G v = vertexCliqueWeight G u) :
    False := by
  classical
  have ht_ge2 : 2 ≤ vertexCliqueWeight G u :=
    two_le_weight_of_induce_isPathThreeComplGraph hC hu hG'
  have hcardS : Fintype.card ↥((C : Set V)ᶜ) = 3 := hG'.card_eq
  by_cases ht3 : 3 ≤ vertexCliqueWeight G u
  · have hdiff := induce_weight_sum_diff_lt_one hExt hC hu
    have hlow := sum_compl_ge_of_one_light (C := C) (by decide : 2 ≤ 3) ht3 hv₀C hv₀_wt hother
    rw [weight_sum_eq_of_isPathThreeComplGraph hG', hcardS] at hdiff
    rw [hcardS] at hlow
    norm_num at hdiff hlow
    linarith
  · have ht2 : vertexCliqueWeight G u = 2 := by omega
    have hv₀_one : vertexCliqueWeight G v₀ = 1 := by omega
    have hisol : ∀ w : V, ¬ G.Adj v₀ w := (vertexCliqueWeight_eq_one_iff G v₀).mp hv₀_one
    have hC_card : #C = 2 :=
      hC.card_eq.trans ((vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hu).symm.trans ht2)
    have hne_bot : G ≠ ⊥ := by
      obtain ⟨w, hwC, hwu⟩ := Finset.exists_mem_ne (by omega : 1 < #C) u
      have hadj : G.Adj u w := hC.isClique hu hwC hwu.symm
      intro hbot
      rw [hbot] at hadj
      exact bot_adj u w |>.mp hadj
    have hcardV : Fintype.card V = 5 := by
      rw [card_eq_card_compl_add hC hu, hcardS, ht2]
    have hnY : ¬ IsPathThreeComplGraph G := by
      intro hGY
      have h3 : Fintype.card V = 3 := hGY.card_eq
      omega
    have hconn : G.Connected := claim_connected_of_extremal hExt hne_bot hnY
    have hv₀_ne_u : v₀ ≠ u := fun heq ↦ hv₀C (heq ▸ hu)
    obtain ⟨p⟩ := hconn.preconnected v₀ u
    cases p with
    | nil => exact hv₀_ne_u rfl
    | cons hadj _ => exact hisol _ hadj

private lemma subcase_pathThreeCompl_uniform {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G) {C : Finset V} {u : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C)
    (hG' : IsPathThreeComplGraph (G.induce ((C : Set V)ᶜ)))
    (hunif : ∀ v : V, vertexCliqueWeight G v = vertexCliqueWeight G u) :
    False := by
  classical
  have ht_ge2 : 2 ≤ vertexCliqueWeight G u :=
    two_le_weight_of_induce_isPathThreeComplGraph hC hu hG'
  have hcardS : Fintype.card ↥((C : Set V)ᶜ) = 3 := hG'.card_eq
  by_cases ht3 : 3 ≤ vertexCliqueWeight G u
  · have hdiff := induce_weight_sum_diff_lt_one hExt hC hu
    have hlow := sum_compl_ge_of_uniform (C := C) (by decide : 1 ≤ 3) ht3 hunif
    rw [weight_sum_eq_of_isPathThreeComplGraph hG', hcardS] at hdiff
    rw [hcardS] at hlow
    norm_num at hdiff hlow
    linarith
  · have ht2 : vertexCliqueWeight G u = 2 := by omega
    have hcardV : Fintype.card V = 5 := by
      rw [card_eq_card_compl_add hC hu, hcardS, ht2]
    have hunif2 : ∀ v : V, vertexCliqueWeight G v = 2 := fun v ↦ (hunif v).trans ht2
    have hedge : #G.edgeFinset = 5 := by
      rw [edgeFinset_card_of_uniform hExt hC hu ht2 hunif2, hG'.card_edgeFinset_eq, hcardS]
      decide
    have hvlb : vertexLocalizedBound G = 25 / 4 := by
      rw [vertexLocalizedBound_of_uniform hunif2, hcardV]
      norm_num
    have hfl : Int.floor (vertexLocalizedBound G) = 6 := by
      rw [hvlb, Int.floor_eq_iff]
      constructor <;> norm_num
    have hExt_eq := (isVertexLocalizedExtremal_iff G).mp hExt
    rw [hedge, hfl] at hExt_eq
    omega

/-- No vertex-localized extremal graph `G` has an induced complement `G.induce ((C : Set V)ᶜ)`
of a maximum clique `C` (`u ∈ C`) isomorphic to `Y = \overline{P_3}`. -/
theorem not_extremal_of_induce_isPathThreeComplGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G) {C : Finset V} {u : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C)
    (hG' : IsPathThreeComplGraph (G.induce ((C : Set V)ᶜ))) :
    False := by
  rcases claim_extremal_weights hExt hC hu with hunif | ⟨v₀, hv₀C, hv₀_wt, hother⟩
  · exact subcase_pathThreeCompl_uniform hExt hC hu hG' hunif
  · exact subcase_pathThreeCompl_one_light hExt hC hu hG' hv₀C hv₀_wt hother

end Papers.arxiv_2504_02806
