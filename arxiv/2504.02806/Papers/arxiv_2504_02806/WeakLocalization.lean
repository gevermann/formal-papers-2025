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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localization of the Weak Turán Theorem

This module formalizes Subsection 2.3 of
*Vertex-Based Localization of Turán's Theorem* (`arXiv:2504.02806`), characterizing equality in the
unfloored vertex-localized Turán bound `|E(G)| ≤ (n / 2) ∑_{v ∈ V(G)} (c(v) - 1) / c(v)` by
regular Turán graphs, and recovering the weak Turán theorem directly from
vertex localization, proved under standard Lean axioms.

## Main declarations

- `isVertexLocalizedExtremal_of_weak_eq`: equality in the unfloored vertex-localized bound implies
  `IsVertexLocalizedExtremal`.
- `weak_vertex_localized_eq_induce`, `weak_vertex_localized_eq_eqn30`,
  `weak_vertex_localized_eq_eqn31`, `weak_vertex_localized_eq_weight`,
  `weak_vertex_localized_eq_induce_weight`, `weak_vertex_localized_eq_cross_neighbor_card`:
  structural equalities along a maximum clique `C` forced when
  `(#G.edgeFinset : ℝ) = vertexLocalizedBound G`.
- `weak_vertex_localized_eq_iff_isRegularTuranGraph`, `weak_vertex_localized_turan_theorem`:
  unfloored vertex-localized Turán bound and its sharp characterization by `IsRegularTuranGraph`.
- `vertexCliqueWeight_le_of_cliqueFree`, `recover_weak_turan_from_vertex_localization`: direct
  recovery of the weak Turán theorem for `K_{r+1}`-free graphs from
  `weak_vertex_localized_turan_theorem`.

## Source correspondence

- `\label{eqn30}`: `weak_vertex_localized_eq_eqn30`, `weak_vertex_localized_eq_weight`.
- `\label{eqn31}`: `weak_vertex_localized_eq_eqn31`, `weak_vertex_localized_eq_induce_weight`.
- `\label{wturanlocal}`: `weak_vertex_localized_eq_induce`,
  `weak_vertex_localized_eq_cross_neighbor_card`,
  `weak_vertex_localized_eq_iff_isRegularTuranGraph`, `weak_vertex_localized_turan_theorem`.
- `\label{wturan}` recovery: `vertexCliqueWeight_le_of_cliqueFree`,
  `recover_weak_turan_from_vertex_localization`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_02806

open Finset Fintype SimpleGraph

/-! ### 1. Unfloored Equality Chain along a Maximum Clique -/

/-- Any finite simple graph attaining equality in the unfloored bound `vertexLocalizedBound G` is
also extremal for the floored vertex-localized bound `IsVertexLocalizedExtremal G`. -/
theorem isVertexLocalizedExtremal_of_weak_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (heq : (#G.edgeFinset : ℝ) = vertexLocalizedBound G) :
    IsVertexLocalizedExtremal G := by
  rw [isVertexLocalizedExtremal_iff, ← heq, Int.floor_natCast]

private lemma card_compl_finset_eq {V : Type*} [Fintype V] [DecidableEq V] (C : Finset V) :
    Fintype.card ↥((C : Set V)ᶜ) = Fintype.card V - #C := by
  change Fintype.card {x // x ∉ C} = Fintype.card V - #C
  rw [Fintype.card_subtype_compl (fun x ↦ x ∈ C), Fintype.card_coe]

private lemma card_compl_real_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C : Finset V} {u : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) :
    (Fintype.card ↥((C : Set V)ᶜ) : ℝ) =
      (Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ) := by
  have hcu : vertexCliqueWeight G u = G.cliqueNum :=
    vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hu
  have hcard : #C = vertexCliqueWeight G u := hC.card_eq.trans hcu.symm
  rw [card_compl_finset_eq C, Nat.cast_sub C.card_le_univ, hcard]

private lemma sum_compl_add_sum_mem {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset V) (f : V → ℝ) :
    (∑ v : ↥((C : Set V)ᶜ), f v.1) + ∑ v ∈ C, f v = ∑ v : V, f v := by
  have hcompl : (∑ v : ↥((C : Set V)ᶜ), f v.1) = ∑ v ∈ Finset.univ \ C, f v := by
    refine Finset.sum_bij (fun (v : ↥((C : Set V)ᶜ)) _ ↦ v.1)
      (fun v _ ↦ Finset.mem_sdiff.mpr ⟨mem_univ _, v.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
    intro x hx
    rw [mem_sdiff] at hx
    exact ⟨⟨x, hx.2⟩, mem_univ _, rfl⟩
  rw [hcompl, Finset.sum_sdiff (Finset.subset_univ C)]

/-- Bundle of real-valued equalities forced along a maximum clique `C` containing `u` when
`(#G.edgeFinset : ℝ) = vertexLocalizedBound G`. -/
private structure WeakExtremalDecompositionEq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (u : V) : Prop where
  induce_eq :
    (#(G.induce ((C : Set V)ᶜ)).edgeFinset : ℝ) =
      vertexLocalizedBound (G.induce ((C : Set V)ᶜ))
  induce_sum_eq :
    vertexLocalizedBound (G.induce ((C : Set V)ᶜ)) =
      ((Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ)) / 2 *
        ∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)
  cross_sum_eq :
    ((∑ v : ↥((C : Set V)ᶜ), #(C.filter (G.Adj v.1)) : ℕ) : ℝ) =
      ((∑ v : ↥((C : Set V)ᶜ), (vertexCliqueWeight G v.1 - 1) : ℕ) : ℝ)
  weight_sum_eq :
    (∑ v : ↥((C : Set V)ᶜ),
        (vertexCliqueWeight G v.1 : ℝ) *
          (((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ))) =
      (vertexCliqueWeight G u : ℝ) *
        ∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)
  final_sum_eq :
    (vertexCliqueWeight G u : ℝ) / 2 *
        (∑ v : V, ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)) =
      (vertexCliqueWeight G u : ℝ) / 2 *
        ((Fintype.card V : ℝ) *
          (((vertexCliqueWeight G u : ℝ) - 1) / (vertexCliqueWeight G u : ℝ)))

private lemma weak_extremal_decomposition_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {u : V}
    (heq : (#G.edgeFinset : ℝ) = vertexLocalizedBound G)
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) :
    WeakExtremalDecompositionEq G C u := by
  set f : V → ℝ := fun v ↦ ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)
  set A : ℝ := ((Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ)) / 2 *
    ∑ v : ↥((C : Set V)ᶜ), f v.1
  set B : ℝ := (vertexCliqueWeight G u : ℝ) * ∑ v : ↥((C : Set V)ᶜ), f v.1
  have hcu : vertexCliqueWeight G u = G.cliqueNum :=
    vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hu
  have hpart : (#G.edgeFinset : ℝ) =
      (((#C).choose 2 : ℕ) : ℝ) + (#(G.induce ((C : Set V)ᶜ)).edgeFinset : ℝ) +
        ((∑ v : ↥((C : Set V)ᶜ), #(C.filter (G.Adj v.1)) : ℕ) : ℝ) := by
    exact_mod_cast card_edgeFinset_partition G C hC.isClique
  have h1 : (#(G.induce ((C : Set V)ᶜ)).edgeFinset : ℝ) ≤
      vertexLocalizedBound (G.induce ((C : Set V)ᶜ)) :=
    vertex_localized_weak_le _
  have h2 : vertexLocalizedBound (G.induce ((C : Set V)ᶜ)) ≤ A := by
    rw [vertexLocalizedBound_def, card_compl_real_eq hC hu]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦
      sub_one_div_mono (one_le_vertexCliqueWeight _ v)
        (vertexCliqueWeight_induce_le G ((C : Set V)ᶜ) v)) ?_
    have hle : (vertexCliqueWeight G u : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast vertexCliqueWeight_le_card G u
    linarith
  have h3 : ((∑ v : ↥((C : Set V)ᶜ), #(C.filter (G.Adj v.1)) : ℕ) : ℝ) ≤
      ((∑ v : ↥((C : Set V)ᶜ), (vertexCliqueWeight G v.1 - 1) : ℕ) : ℝ) := by
    exact_mod_cast cross_edges_le_sum hC.isClique
  have h3_rw : ((∑ v : ↥((C : Set V)ᶜ), (vertexCliqueWeight G v.1 - 1) : ℕ) : ℝ) =
      ∑ v : ↥((C : Set V)ᶜ), (vertexCliqueWeight G v.1 : ℝ) * f v.1 :=
    sum_weight_sub_one_eq_weighted_sum G C
  have h4 : (∑ v : ↥((C : Set V)ᶜ), (vertexCliqueWeight G v.1 : ℝ) * f v.1) ≤ B := by
    dsimp only [B]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hle : (vertexCliqueWeight G v.1 : ℝ) ≤ (vertexCliqueWeight G u : ℝ) := by
      rw [hcu]
      exact_mod_cast vertexCliqueWeight_le_cliqueNum G v.1
    exact mul_le_mul_of_nonneg_right hle (sub_one_div_nonneg (one_le_vertexCliqueWeight G v.1))
  have hcomb : (((#C).choose 2 : ℕ) : ℝ) + A + B =
      (Fintype.card V : ℝ) / 2 * (∑ v : ↥((C : Set V)ᶜ), f v.1) +
        (vertexCliqueWeight G u : ℝ) / 2 * ∑ v : V, f v := by
    have hcl : (((#C).choose 2 : ℕ) : ℝ) = (vertexCliqueWeight G u : ℝ) / 2 * ∑ v ∈ C, f v :=
      clique_choose_two_eq_weighted_sum hC hu
    have hsplit := sum_compl_add_sum_mem C f
    dsimp only [A, B]
    rw [hcl]
    linear_combination (vertexCliqueWeight G u : ℝ) / 2 * hsplit
  have h5 : (vertexCliqueWeight G u : ℝ) / 2 * ∑ v : V, f v ≤
      (vertexCliqueWeight G u : ℝ) / 2 * ((Fintype.card V : ℝ) * f u) := by
    have hsum_le : ∑ v : V, f v ≤ (Fintype.card V : ℝ) * f u := by
      have hle : ∑ v : V, f v ≤ ∑ _v : V, f u :=
        Finset.sum_le_sum fun v _ ↦ sub_one_div_mono (one_le_vertexCliqueWeight G v)
          (hcu ▸ vertexCliqueWeight_le_cliqueNum G v)
      simpa [nsmul_eq_mul] using hle
    exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hrhs : (Fintype.card V : ℝ) / 2 * (∑ v : ↥((C : Set V)ᶜ), f v.1) +
      (vertexCliqueWeight G u : ℝ) / 2 * ((Fintype.card V : ℝ) * f u) =
      vertexLocalizedBound G := by
    have hC_sum : ∑ v ∈ C, f v = (vertexCliqueWeight G u : ℝ) * f u := by
      have hcongr : ∑ v ∈ C, f v = ∑ _v ∈ C, f u :=
        Finset.sum_congr rfl fun v hv ↦ by
          have hv_eq := (vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hv).trans hcu.symm
          simp [f, hv_eq]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hC.card_eq, hcu]
    have hcu_prod : (vertexCliqueWeight G u : ℝ) / 2 * ((Fintype.card V : ℝ) * f u) =
        (Fintype.card V : ℝ) / 2 * ∑ v ∈ C, f v := by
      rw [hC_sum]
      ring
    rw [hcu_prod, ← mul_add, sum_compl_add_sum_mem C f, vertexLocalizedBound_def]
  dsimp only [f, A, B] at hpart h1 h2 h3 h3_rw h4 hcomb h5 hrhs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- If `G` attains equality in `vertexLocalizedBound G` and `C` is a maximum clique of `G`
containing `u`, then the induced subgraph `G.induce ((C : Set V)ᶜ)` also attains equality in its
own unfloored vertex-localized bound. -/
theorem weak_vertex_localized_eq_induce {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {u : V}
    (heq : (#G.edgeFinset : ℝ) = vertexLocalizedBound G)
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) :
    (#(G.induce ((C : Set V)ᶜ)).edgeFinset : ℝ) =
      vertexLocalizedBound (G.induce ((C : Set V)ᶜ)) :=
  (weak_extremal_decomposition_eq heq hC hu).induce_eq

/-- If `G` attains equality in `vertexLocalizedBound G` and `C` is a maximum clique of `G`
containing `u`, then `c(u) ∑_{v ∉ C} (c(v) - 1) / c(v) = ∑_{v ∉ C} c(v) ((c(v) - 1) / c(v))`. -/
theorem weak_vertex_localized_eq_eqn30 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {u : V}
    (heq : (#G.edgeFinset : ℝ) = vertexLocalizedBound G)
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) :
    (vertexCliqueWeight G u : ℝ) *
        ∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ) =
      ∑ v : ↥((C : Set V)ᶜ),
        (vertexCliqueWeight G v.1 : ℝ) *
          (((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) :=
  (weak_extremal_decomposition_eq heq hC hu).weight_sum_eq.symm

/-- If `G` attains equality in `vertexLocalizedBound G` and `C` is a maximum clique of `G`
containing `u`, then replacing `c_{G'}(v)` by `c(v)` in the unfloored induced-subgraph bound leaves
the value unchanged. -/
theorem weak_vertex_localized_eq_eqn31 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {u : V}
    (heq : (#G.edgeFinset : ℝ) = vertexLocalizedBound G)
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) :
    ((Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ)) / 2 *
        ∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight (G.induce ((C : Set V)ᶜ)) v : ℝ) - 1) /
            (vertexCliqueWeight (G.induce ((C : Set V)ᶜ)) v : ℝ) =
      ((Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ)) / 2 *
        ∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ) := by
  have h := (weak_extremal_decomposition_eq heq hC hu).induce_sum_eq
  rw [vertexLocalizedBound_def, card_compl_real_eq hC hu] at h
  exact h

/-- If `G` attains equality in `vertexLocalizedBound G` and `C` is a maximum clique of `G`
containing `u`, then every vertex of `G` has vertex clique weight equal to `c(u)`. -/
theorem weak_vertex_localized_eq_weight {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {u : V}
    (heq : (#G.edgeFinset : ℝ) = vertexLocalizedBound G)
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) (v : V) :
    vertexCliqueWeight G v = vertexCliqueWeight G u := by
  classical
  set f : V → ℝ := fun w ↦ ((vertexCliqueWeight G w : ℝ) - 1) / (vertexCliqueWeight G w : ℝ)
  have hfin := (weak_extremal_decomposition_eq heq hC hu).final_sum_eq
  change (vertexCliqueWeight G u : ℝ) / 2 * (∑ w : V, f w) =
    (vertexCliqueWeight G u : ℝ) / 2 * ((Fintype.card V : ℝ) * f u) at hfin
  have hcu_pos : 0 < vertexCliqueWeight G u := vertexCliqueWeight_pos G u
  have hcu_half_ne : ((vertexCliqueWeight G u : ℝ) / 2) ≠ 0 := by positivity
  have hsum_eq : ∑ w : V, f w = ∑ _w : V, f u := by
    simpa [nsmul_eq_mul] using mul_left_cancel₀ hcu_half_ne hfin
  have hcu : vertexCliqueWeight G u = G.cliqueNum :=
    vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hu
  have hle_all : ∀ w : V, vertexCliqueWeight G w ≤ vertexCliqueWeight G u := fun w ↦
    hcu ▸ vertexCliqueWeight_le_cliqueNum G w
  have hf_eq : f v = f u := by
    rw [Finset.sum_eq_sum_iff_of_le] at hsum_eq
    · exact hsum_eq v (Finset.mem_univ v)
    · exact fun w _ ↦ sub_one_div_mono (one_le_vertexCliqueWeight G w) (hle_all w)
  by_contra hne
  exact (sub_one_div_lt_of_lt (one_le_vertexCliqueWeight G v)
    (lt_of_le_of_ne (hle_all v) hne)).ne hf_eq

/-- If `G` attains equality in `vertexLocalizedBound G` and `C` is a maximum clique of `G`
containing `u`, then every vertex `v ∉ C` retains its full clique weight inside
`G.induce ((C : Set V)ᶜ)`. -/
theorem weak_vertex_localized_eq_induce_weight {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {u : V}
    (heq : (#G.edgeFinset : ℝ) = vertexLocalizedBound G)
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) (v : ↥((C : Set V)ᶜ)) :
    vertexCliqueWeight (G.induce ((C : Set V)ᶜ)) v = vertexCliqueWeight G v.1 := by
  classical
  let S := (C : Set V)ᶜ
  let G' := G.induce S
  have hS_ne : Nonempty S := ⟨v⟩
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) / 2 := by
    have hpos : 0 < Fintype.card S := Fintype.card_pos
    positivity
  have h31 := weak_vertex_localized_eq_eqn31 heq hC hu
  rw [← card_compl_real_eq hC hu] at h31
  have hsum_eq := mul_left_cancel₀ hS_pos.ne' h31
  have hf_eq :
      ((vertexCliqueWeight G' v : ℝ) - 1) / (vertexCliqueWeight G' v : ℝ) =
        ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ) := by
    rw [Finset.sum_eq_sum_iff_of_le] at hsum_eq
    · exact hsum_eq v (Finset.mem_univ v)
    · exact fun w _ ↦ sub_one_div_mono
        (one_le_vertexCliqueWeight G' w) (vertexCliqueWeight_induce_le G S w)
  by_contra hne
  exact (sub_one_div_lt_of_lt (one_le_vertexCliqueWeight G' v)
    (lt_of_le_of_ne (vertexCliqueWeight_induce_le G S v) hne)).ne hf_eq

/-- If `G` attains equality in `vertexLocalizedBound G` and `C` is a maximum clique of `G`
containing `u`, then every vertex `v ∉ C` has exactly `c(v) - 1` neighbors inside `C`. -/
theorem weak_vertex_localized_eq_cross_neighbor_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {u : V}
    (heq : (#G.edgeFinset : ℝ) = vertexLocalizedBound G)
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) (v : ↥((C : Set V)ᶜ)) :
    #(C.filter (G.Adj v.1)) = vertexCliqueWeight G v.1 - 1 :=
  extremal_cross_neighbor_card (isVertexLocalizedExtremal_of_weak_eq heq) hC hu v

/-! ### 2. Extremal Characterization and Weak Vertex-Localized Turán Theorem -/

private lemma weak_eq_of_isRegularTuranGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hReg : IsRegularTuranGraph G) :
    (#G.edgeFinset : ℝ) = vertexLocalizedBound G := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have hempty : G.edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
    rw [hempty, vertexLocalizedBound_def, Fintype.card_eq_zero]
    simp
  · obtain ⟨r, hr1, hrn, hdvd, ⟨e⟩⟩ := isRegularTuranGraph_iff_exists_le.mp hReg
    have hr0 : 0 < r := hr1
    have hmod : Fintype.card V % r = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hedge_nat : #G.edgeFinset = turanNumber (Fintype.card V) r := by
      simpa [turanNumber] using e.card_edgeFinset_eq
    have hch : Nat.choose 0 2 = 0 := rfl
    have hedge_real : (#G.edgeFinset : ℝ) =
        ((Fintype.card V : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ)) := by
      rw [hedge_nat, turanNumber_eq_paper_real hr0, hmod, hch, Nat.cast_zero]
      ring
    rw [hedge_real, ← vertexLocalizedBound_congr e, vertexLocalizedBound_turanGraph hr1 hrn]

private lemma isRegularTuranGraph_of_weak_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (heq : (#G.edgeFinset : ℝ) = vertexLocalizedBound G) :
    IsRegularTuranGraph G := by
  have h_ind :
      ∀ (n : ℕ) (W : Type _) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
        Fintype.card W = n → (#H.edgeFinset : ℝ) = vertexLocalizedBound H →
          IsRegularTuranGraph H := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ H _ hcard hHeq
      classical
      by_cases hn : n ≤ 1
      · have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (hcard ▸ hn)
        have hbot : H = ⊥ := by
          ext x y
          simp only [bot_adj, iff_false]
          exact fun hadj ↦ H.ne_of_adj hadj (Subsingleton.elim x y)
        exact hbot ▸ isRegularTuranGraph_bot
      · by_cases htop : H = ⊤
        · exact htop ▸ isRegularTuranGraph_top
        · have hn_pos : 0 < n := by omega
          have hW_ne : Nonempty W := Fintype.card_pos_iff.mp (hcard ▸ hn_pos)
          obtain ⟨C, hC⟩ := H.exists_isNClique_cliqueNum
          have hcn_pos : 0 < H.cliqueNum := by
            obtain ⟨w⟩ := hW_ne
            exact (one_le_vertexCliqueWeight H w).trans (vertexCliqueWeight_le_cliqueNum H w)
          obtain ⟨u, hu⟩ := Finset.card_pos.mp (hC.card_eq.symm ▸ hcn_pos)
          let r := vertexCliqueWeight H u
          have hr1 : 1 ≤ r := one_le_vertexCliqueWeight H u
          have hcn_r : H.cliqueNum = r :=
            (vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hu).symm
          have hC_card : #C = r := hC.card_eq.trans hcn_r
          let S := (C : Set W)ᶜ
          let H' := H.induce S
          have hS_ne : Nonempty S := nonempty_compl_of_ne_top htop hC
          have hS_card_eq : Fintype.card S = Fintype.card W - r := by
            rw [card_compl_finset_eq C, hC_card]
          have hr_le_W : r ≤ Fintype.card W := hC_card ▸ C.card_le_univ
          have hS_lt : Fintype.card S < n := by omega
          have hH'_eq : (#H'.edgeFinset : ℝ) = vertexLocalizedBound H' :=
            weak_vertex_localized_eq_induce hHeq hC hu
          have hReg' : IsRegularTuranGraph H' := ih (Fintype.card S) hS_lt S H' rfl hH'_eq
          obtain ⟨r', hr'1, hr'S, hdvd_S, ⟨e'⟩⟩ :=
            @isRegularTuranGraph_iff_exists_le S _ hS_ne H' |>.mp hReg'
          obtain ⟨v₀⟩ := hS_ne
          have hr'_eq_r : r' = r := by
            have h1 := vertexCliqueWeight_congr e' v₀
            rw [vertexCliqueWeight_turanGraph hr'1 hr'S (e' v₀)] at h1
            exact h1.trans ((weak_vertex_localized_eq_induce_weight hHeq hC hu v₀).trans
              (weak_vertex_localized_eq_weight hHeq hC hu v₀.1))
          subst hr'_eq_r
          have hcross : ∀ v : S, #(C.filter (H.Adj v.1)) = r - 1 := fun v ↦ by
            rw [weak_vertex_localized_eq_cross_neighbor_card hHeq hC hu v,
              weak_vertex_localized_eq_weight hHeq hC hu v.1]
          have hFTG : IsFloorTuranGraph H :=
            isFloorTuranGraph_of_induce_turanGraph_cross
              (isVertexLocalizedExtremal_of_weak_eq hHeq) hr1 hr'S hC hcn_r ⟨e'⟩ hcross
          obtain ⟨r'', hr''1, hr''W, ⟨eH⟩, -⟩ := isFloorTuranGraph_iff_exists_le.mp hFTG
          have hr''_eq_r : r'' = r := by
            have h1 := vertexCliqueWeight_congr eH u
            rw [vertexCliqueWeight_turanGraph hr''1 hr''W (eH u)] at h1
            exact h1
          subst hr''_eq_r
          have hW_add : Fintype.card W = Fintype.card S + r := by omega
          exact ⟨r, hr1, hW_add ▸ Nat.dvd_add hdvd_S (dvd_refl r), ⟨eH⟩⟩
  exact h_ind (Fintype.card V) V G rfl heq

/-- A finite simple graph `G` attains equality in the unfloored vertex-localized bound
`(#G.edgeFinset : ℝ) = vertexLocalizedBound G` if and only if `G` is a regular Turán graph. -/
theorem weak_vertex_localized_eq_iff_isRegularTuranGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (#G.edgeFinset : ℝ) = vertexLocalizedBound G ↔ IsRegularTuranGraph G :=
  ⟨isRegularTuranGraph_of_weak_eq, weak_eq_of_isRegularTuranGraph⟩

/-- Unfloored vertex-localized Turán theorem: every finite simple graph `G` satisfies
`(#G.edgeFinset : ℝ) ≤ (Fintype.card V / 2) ∑_{v : V} (c(v) - 1) / c(v)`, with equality if and
only if `G` is a regular Turán graph. -/
theorem weak_vertex_localized_turan_theorem {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (#G.edgeFinset : ℝ) ≤ vertexLocalizedBound G ∧
      ((#G.edgeFinset : ℝ) = vertexLocalizedBound G ↔ IsRegularTuranGraph G) :=
  ⟨vertex_localized_weak_le G, weak_vertex_localized_eq_iff_isRegularTuranGraph G⟩

/-! ### 3. Direct Recovery of the Weak Turán Theorem -/

/-- In any `K_{r+1}`-free finite simple graph `G`, every vertex has clique weight at most `r`. -/
theorem vertexCliqueWeight_le_of_cliqueFree {V : Type*} [Finite V]
    {G : SimpleGraph V} {r : ℕ} (hcf : G.CliqueFree (r + 1)) (v : V) :
    vertexCliqueWeight G v ≤ r := by
  by_contra! hlt
  obtain ⟨s, -, hs⟩ := exists_isNClique_vertexCliqueWeight G v
  have hsub : r + 1 ≤ #s := hs.card_eq.symm ▸ hlt
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hsub
  exact hcf t ⟨hs.isClique.subset ht_sub, ht_card⟩

/-- Recovery of the weak Turán theorem directly from `weak_vertex_localized_turan_theorem`:
every `K_{r+1}`-free finite simple graph `G` (`r > 0`) satisfies
`|E(G)| ≤ n ^ 2 * (r - 1) / (2 * r)`, with equality if and only if
`G ≃g turanGraph n r` and `r ∣ n`. -/
theorem recover_weak_turan_from_vertex_localization {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hr : 0 < r) (hcf : G.CliqueFree (r + 1)) :
    (#G.edgeFinset : ℝ) ≤
        ((Fintype.card V : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ)) ∧
      ((#G.edgeFinset : ℝ) =
          ((Fintype.card V : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ)) ↔
        Nonempty (G ≃g turanGraph (Fintype.card V) r) ∧ r ∣ Fintype.card V) := by
  obtain ⟨hloc_le, hloc_eq⟩ := weak_vertex_localized_turan_theorem G
  have hvlb_le : vertexLocalizedBound G ≤
      ((Fintype.card V : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ)) := by
    rw [vertexLocalizedBound_def]
    have hsum_le :
        (∑ v : V, ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)) ≤
          (Fintype.card V : ℝ) * (((r : ℝ) - 1) / (r : ℝ)) := by
      have hle :
          (∑ v : V, ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)) ≤
            ∑ _v : V, (((r : ℝ) - 1) / (r : ℝ)) :=
        Finset.sum_le_sum fun v _ ↦ sub_one_div_mono (one_le_vertexCliqueWeight G v)
          (vertexCliqueWeight_le_of_cliqueFree hcf v)
      simpa [nsmul_eq_mul] using hle
    calc
      (Fintype.card V : ℝ) / 2 *
          (∑ v : V, ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ))
        ≤ (Fintype.card V : ℝ) / 2 * ((Fintype.card V : ℝ) * (((r : ℝ) - 1) / (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((Fintype.card V : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ)) := by ring
  refine ⟨hloc_le.trans hvlb_le, ?_⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · have hempty : G.edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
    have hn0 : Fintype.card V = 0 := Fintype.card_eq_zero
    rw [hempty, hn0]
    simp only [Finset.card_empty, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul, zero_div, dvd_zero, and_true, true_iff]
    exact ⟨⟨Equiv.equivOfIsEmpty V (Fin 0), fun {x} ↦ isEmptyElim x⟩⟩
  · have hn_pos : 0 < Fintype.card V := Fintype.card_pos
    constructor
    · intro heq
      have hG_eq : (#G.edgeFinset : ℝ) = vertexLocalizedBound G := by linarith
      have hvlb_eq : vertexLocalizedBound G =
          ((Fintype.card V : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ)) := by linarith
      obtain ⟨r', hr'1, hr'n, hdvd', ⟨e'⟩⟩ :=
        isRegularTuranGraph_iff_exists_le.mp (hloc_eq.mp hG_eq)
      obtain ⟨v₀⟩ := hV
      have hn_half_ne : ((Fintype.card V : ℝ) / 2) ≠ 0 := by positivity
      have hsum_eq :
          (∑ v : V, ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)) =
            ∑ _v : V, (((r : ℝ) - 1) / (r : ℝ)) := by
        have hrhs_rw : ((Fintype.card V : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ)) =
            (Fintype.card V : ℝ) / 2 * ((Fintype.card V : ℝ) * (((r : ℝ) - 1) / (r : ℝ))) := by
          ring
        rw [vertexLocalizedBound_def, hrhs_rw] at hvlb_eq
        simpa [nsmul_eq_mul] using mul_left_cancel₀ hn_half_ne hvlb_eq
      have hv₀_frac :
          ((vertexCliqueWeight G v₀ : ℝ) - 1) / (vertexCliqueWeight G v₀ : ℝ) =
            ((r : ℝ) - 1) / (r : ℝ) := by
        rw [Finset.sum_eq_sum_iff_of_le] at hsum_eq
        · exact hsum_eq v₀ (Finset.mem_univ v₀)
        · exact fun v _ ↦ sub_one_div_mono
            (one_le_vertexCliqueWeight G v) (vertexCliqueWeight_le_of_cliqueFree hcf v)
      have hv₀_eq_r : vertexCliqueWeight G v₀ = r := by
        by_contra hne
        exact (sub_one_div_lt_of_lt (one_le_vertexCliqueWeight G v₀)
          (lt_of_le_of_ne (vertexCliqueWeight_le_of_cliqueFree hcf v₀) hne)).ne hv₀_frac
      have hr'_eq_r : r' = r := by
        have h1 := vertexCliqueWeight_congr e' v₀
        rw [vertexCliqueWeight_turanGraph hr'1 hr'n (e' v₀), hv₀_eq_r] at h1
        exact h1
      subst hr'_eq_r
      exact ⟨⟨e'⟩, hdvd'⟩
    · rintro ⟨⟨e⟩, hdvd⟩
      have hrn : r ≤ Fintype.card V := Nat.le_of_dvd hn_pos hdvd
      have hG_eq : (#G.edgeFinset : ℝ) = vertexLocalizedBound G :=
        hloc_eq.mpr ⟨r, hr, hdvd, ⟨e⟩⟩
      rw [hG_eq, ← vertexLocalizedBound_congr e, vertexLocalizedBound_turanGraph hr hrn]

end Papers.arxiv_2504_02806
