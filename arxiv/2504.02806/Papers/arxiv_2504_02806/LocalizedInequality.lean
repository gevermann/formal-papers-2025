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

public import Papers.arxiv_2504_02806.VertexCliqueWeight

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertex-Localized Turán Inequality and Equality Conditions

This module formalizes the edge-partition bounds, the inductive proof of the vertex-localized
Turán inequality, and the necessary equality conditions for extremal graphs from
*Vertex-Based Localization of Turán's Theorem* (`arXiv:2504.02806`, Section 2.2.1 and the setup
of Section 2.2.3), proved under standard Lean axioms.

## Main declarations

- `card_edgeFinset_partition`, `clique_choose_two_eq_weighted_sum`,
  `card_filter_adj_add_one_le_vertexCliqueWeight`, `cross_edges_le_sum`,
  `sum_weight_sub_one_eq_weighted_sum`, `cross_edges_le_weighted_sum`: decomposition of
  `#G.edgeFinset` along a clique `C` and bounds on internal and cross edges.
- `vertex_localized_turan_le`, `vertex_localized_turan_real_le`, `vertex_localized_weak_le`:
  the main vertex-localized Turán inequality
  `|E(G)| ≤ ⌊(n / 2) ∑_{v ∈ V(G)} (c(v) - 1) / c(v)⌋` and its real-valued corollaries.
- `extremal_induce_extremal`, `extremal_induce_floor_eq`, `extremal_induce_diff_lt_one`,
  `extremal_cross_neighbor_card`, `extremal_weight_sum_floor_eq`,
  `extremal_weight_sum_diff_lt_one`, `extremal_fract_sum_lt_one`: necessary conditions forced
  when `IsVertexLocalizedExtremal G` holds and `C` is a maximum clique containing `u`.

## Source correspondence

- `\label{eq3}`, `\label{ineq6}`:
  `card_edgeFinset_partition`, `clique_choose_two_eq_weighted_sum`,
  `card_filter_adj_add_one_le_vertexCliqueWeight`, `cross_edges_le_weighted_sum`,
  `vertex_localized_turan_le`.
- `\label{1ineq2}`,
  `\label{1ineq5}`: `extremal_induce_extremal`, `extremal_induce_floor_eq`,
  `extremal_induce_diff_lt_one`, `extremal_cross_neighbor_card`, `extremal_weight_sum_floor_eq`,
  `extremal_weight_sum_diff_lt_one`, `extremal_fract_sum_lt_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_02806

open Finset Fintype SimpleGraph

/-! ### 1. Edge Partition and Cross-Edge Weight Bounds along a Clique -/

private lemma card_filter_all_mem_eq_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (hC : G.IsClique (C : Set V)) :
    #(G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ C)) = (#C).choose 2 := by
  classical
  have htop : #(⊤ : SimpleGraph C).edgeFinset = (#C).choose 2 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]
  rw [← htop]
  symm
  refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
  · intro e he
    rw [mem_edgeFinset] at he
    rw [mem_filter, mem_edgeFinset]
    refine Sym2.ind (fun a b hab ↦ ?_) e he
    rw [mem_edgeSet] at hab
    rw [Sym2.map_mk, mem_edgeSet]
    refine ⟨hC a.2 b.2 (Subtype.coe_ne_coe.mpr hab), fun x hx ↦ ?_⟩
    simp only [Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact a.2
    · exact b.2
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    rw [mem_filter, mem_edgeFinset] at he
    rcases he with ⟨hadj, hall⟩
    refine Sym2.ind (fun x y hxy hxyC ↦ ?_) e hadj hall
    rw [mem_edgeSet] at hxy
    have hx : x ∈ C := hxyC x (Sym2.mem_mk_left x y)
    have hy : y ∈ C := hxyC y (Sym2.mem_mk_right x y)
    refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, by simp⟩
    rw [mem_edgeFinset, mem_edgeSet]
    intro h_eq
    exact G.ne_of_adj hxy (congrArg Subtype.val h_eq)

private lemma card_filter_all_notMem_eq_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    #(G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∉ C)) =
      #(G.induce ((C : Set V)ᶜ)).edgeFinset := by
  classical
  symm
  refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
  · intro e he
    rw [mem_edgeFinset] at he
    rw [mem_filter, mem_edgeFinset]
    refine Sym2.ind (fun a b hab ↦ ?_) e he
    rw [mem_edgeSet] at hab
    rw [Sym2.map_mk, mem_edgeSet]
    refine ⟨hab, fun x hx ↦ ?_⟩
    simp only [Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact a.2
    · exact b.2
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    rw [mem_filter, mem_edgeFinset] at he
    rcases he with ⟨hadj, hnone⟩
    refine Sym2.ind (fun x y hxy hxyC ↦ ?_) e hadj hnone
    rw [mem_edgeSet] at hxy
    have hx : x ∈ (C : Set V)ᶜ := hxyC x (Sym2.mem_mk_left x y)
    have hy : y ∈ (C : Set V)ᶜ := hxyC y (Sym2.mem_mk_right x y)
    refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, by simp⟩
    rw [mem_edgeFinset, mem_edgeSet]
    exact hxy

private lemma card_filter_cross_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    #(G.edgeFinset.filter
        (fun e ↦ ¬ (∀ x ∈ e, x ∈ C) ∧ ¬ (∀ x ∈ e, x ∉ C))) =
      ∑ v : ↥((C : Set V)ᶜ), #(C.filter (G.Adj v.1)) := by
  classical
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun p _ ↦ s(p.1.1, p.2)) ?_ ?_ ?_
  · rintro ⟨v, w⟩ hp
    rw [mem_sigma, mem_filter] at hp
    rcases hp with ⟨-, hwC, hadj⟩
    have hvC : v.1 ∉ C := v.2
    rw [mem_filter, mem_edgeFinset, mem_edgeSet]
    refine ⟨hadj, ?_, ?_⟩
    · intro hall
      exact hvC (hall v.1 (Sym2.mem_mk_left v.1 w))
    · intro hnone
      exact hnone w (Sym2.mem_mk_right v.1 w) hwC
  · rintro ⟨v₁, w₁⟩ hp₁ ⟨v₂, w₂⟩ hp₂ h_eq
    rw [mem_sigma, mem_filter] at hp₁ hp₂
    rw [Sym2.eq_iff] at h_eq
    rcases h_eq with ⟨hv, hw⟩ | ⟨hvw, _⟩
    · have hv' : v₁ = v₂ := Subtype.ext hv
      subst hv'
      subst hw
      rfl
    · exfalso
      exact v₁.2 (hvw ▸ hp₂.2.1)
  · intro e he
    rw [mem_filter, mem_edgeFinset] at he
    rcases he with ⟨hadj, hnotC, hnotOut⟩
    refine Sym2.ind (fun x y hxy h1 h2 ↦ ?_) e hadj hnotC hnotOut
    rw [mem_edgeSet] at hxy
    by_cases hx : x ∈ C
    · have hy : y ∉ C := by
        intro hyC
        refine h1 fun z hz ↦ ?_
        simp only [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact hx
        · exact hyC
      refine ⟨⟨⟨y, hy⟩, x⟩, ?_, Sym2.eq_swap⟩
      rw [mem_sigma, mem_filter]
      exact ⟨mem_univ _, hx, hxy.symm⟩
    · have hy : y ∈ C := by
        by_contra hyC
        refine h2 fun z hz ↦ ?_
        simp only [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact hx
        · exact hyC
      refine ⟨⟨⟨x, hx⟩, y⟩, ?_, rfl⟩
      rw [mem_sigma, mem_filter]
      exact ⟨mem_univ _, hy, hxy⟩

/-- **Edge partition along a clique**: for any clique `C` in `G`, the edges of `G`
partition into the `(#C).choose 2` edges inside `C`, the edges of the induced subgraph
`G.induce ((C : Set V)ᶜ)`, and the cross-edges between `C` and `(C : Set V)ᶜ`. -/
theorem card_edgeFinset_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (hC : G.IsClique (C : Set V)) :
    #G.edgeFinset =
      (#C).choose 2 + #(G.induce ((C : Set V)ᶜ)).edgeFinset +
        ∑ v : ↥((C : Set V)ᶜ), #(C.filter (G.Adj v.1)) := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not
    (s := G.edgeFinset) (p := fun e ↦ ∀ x ∈ e, x ∈ C)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := G.edgeFinset.filter (fun e ↦ ¬ ∀ x ∈ e, x ∈ C))
    (p := fun e ↦ ∀ x ∈ e, x ∉ C)
  simp only [Finset.filter_filter] at h2
  have hQ :
      (G.edgeFinset.filter (fun e ↦ (¬ ∀ x ∈ e, x ∈ C) ∧ ∀ x ∈ e, x ∉ C)) =
        G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∉ C) := by
    ext e
    simp only [mem_filter, mem_edgeFinset]
    refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ?_, h.2⟩⟩
    refine Sym2.ind (fun x y _ hnone hall ↦ ?_) e h.1 h.2
    exact hnone x (Sym2.mem_mk_left x y) (hall x (Sym2.mem_mk_left x y))
  rw [hQ] at h2
  rw [← h1, ← h2, card_filter_all_mem_eq_choose_two G C hC,
    card_filter_all_notMem_eq_induce G C, card_filter_cross_eq_sum G C]
  omega

/-- **Clique edge count as a weighted sum**: for a maximum clique `C` of `G` and
any `u ∈ C`, `(#C).choose 2` equals `(c(u) / 2) ∑_{v ∈ C} (c(v) - 1) / c(v)`. -/
theorem clique_choose_two_eq_weighted_sum {V : Type*} [Finite V]
    {G : SimpleGraph V} {C : Finset V} {u : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) :
    (((#C).choose 2 : ℕ) : ℝ) =
      (vertexCliqueWeight G u : ℝ) / 2 *
        ∑ v ∈ C, ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ) := by
  have hcu : vertexCliqueWeight G u = G.cliqueNum :=
    vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hu
  have hcard : #C = vertexCliqueWeight G u := hC.card_eq.trans hcu.symm
  have hcu_pos : 0 < vertexCliqueWeight G u := vertexCliqueWeight_pos G u
  have hcu_ne : (vertexCliqueWeight G u : ℝ) ≠ 0 := by exact_mod_cast hcu_pos.ne'
  have hsum :
      (∑ v ∈ C, ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)) =
        (vertexCliqueWeight G u : ℝ) *
          (((vertexCliqueWeight G u : ℝ) - 1) / (vertexCliqueWeight G u : ℝ)) := by
    have hcongr :
        (∑ v ∈ C, ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)) =
          ∑ _v ∈ C, (((vertexCliqueWeight G u : ℝ) - 1) / (vertexCliqueWeight G u : ℝ)) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv_eq : vertexCliqueWeight G v = vertexCliqueWeight G u :=
        (vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hv).trans hcu.symm
      rw [hv_eq]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard]
  have hchoose : 2 * (vertexCliqueWeight G u).choose 2 =
      vertexCliqueWeight G u * (vertexCliqueWeight G u - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
  have hchoose_r : 2 * (((vertexCliqueWeight G u).choose 2 : ℕ) : ℝ) =
      (vertexCliqueWeight G u : ℝ) * ((vertexCliqueWeight G u : ℝ) - 1) := by
    have h1 : ((2 * (vertexCliqueWeight G u).choose 2 : ℕ) : ℝ) =
        ((vertexCliqueWeight G u * (vertexCliqueWeight G u - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast hchoose
    have hcu1 : 1 ≤ vertexCliqueWeight G u := hcu_pos
    push_cast [hcu1] at h1
    exact h1
  rw [hsum, mul_div_cancel₀ _ hcu_ne, hcard]
  linarith

/-- **Cross-neighborhood bound**: for a clique `C` and any vertex `v ∉ C`,
the neighbors of `v` inside `C` together with `v` form a clique, so
`#(C.filter (G.Adj v)) + 1 ≤ c(v)`. -/
theorem card_filter_adj_add_one_le_vertexCliqueWeight {V : Type*} [Finite V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V}
    (hC : G.IsClique (C : Set V)) (v : ↥((C : Set V)ᶜ)) :
    #(C.filter (G.Adj v.1)) + 1 ≤ vertexCliqueWeight G v.1 := by
  classical
  set Nv := C.filter (G.Adj v.1)
  have hv_notMem : v.1 ∉ Nv := by
    simp only [Nv, mem_filter]
    exact fun h ↦ v.2 h.1
  have hcl : G.IsClique ((insert v.1 Nv : Finset V) : Set V) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Nv, mem_filter] at ha hb
    rcases ha with rfl | ⟨haC, hva⟩
    · rcases hb with rfl | ⟨-, hvb⟩
      · exact False.elim (hab rfl)
      · exact hvb
    · rcases hb with rfl | ⟨hbC, -⟩
      · exact hva.symm
      · exact hC haC hbC hab
  have hcard : #(insert v.1 Nv) = #Nv + 1 := Finset.card_insert_of_notMem hv_notMem
  rw [← hcard]
  exact card_le_vertexCliqueWeight_of_isClique (Finset.mem_insert_self v.1 Nv) hcl

/-- Natural-number upper bound on the cross-edge count between `C` and `(C : Set V)ᶜ`. -/
theorem cross_edges_le_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V}
    (hC : G.IsClique (C : Set V)) :
    ∑ v : ↥((C : Set V)ᶜ), #(C.filter (G.Adj v.1)) ≤
      ∑ v : ↥((C : Set V)ᶜ), (vertexCliqueWeight G v.1 - 1) := by
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have h := card_filter_adj_add_one_le_vertexCliqueWeight hC v
  omega

/-- Rewriting `∑_{v ∉ C} (c(v) - 1)` in `ℝ` as `∑_{v ∉ C} c(v) ((c(v) - 1) / c(v))`. -/
theorem sum_weight_sub_one_eq_weighted_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Finset V) :
    ((∑ v : ↥((C : Set V)ᶜ), (vertexCliqueWeight G v.1 - 1) : ℕ) : ℝ) =
      ∑ v : ↥((C : Set V)ᶜ),
        (vertexCliqueWeight G v.1 : ℝ) *
          (((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) := by
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h1 : 1 ≤ vertexCliqueWeight G v.1 := one_le_vertexCliqueWeight G v.1
  have hne : (vertexCliqueWeight G v.1 : ℝ) ≠ 0 := by
    exact_mod_cast (vertexCliqueWeight_pos G v.1).ne'
  rw [Nat.cast_sub h1, Nat.cast_one, mul_div_cancel₀ _ hne]

/-- **Cross-edge weighted upper bound**: the cross-edge count between `C` and
`(C : Set V)ᶜ` is bounded above in `ℝ` by `∑_{v ∉ C} c(v) ((c(v) - 1) / c(v))`. -/
theorem cross_edges_le_weighted_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V}
    (hC : G.IsClique (C : Set V)) :
    ((∑ v : ↥((C : Set V)ᶜ), #(C.filter (G.Adj v.1)) : ℕ) : ℝ) ≤
      ∑ v : ↥((C : Set V)ᶜ),
        (vertexCliqueWeight G v.1 : ℝ) *
          (((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) := by
  rw [← sum_weight_sub_one_eq_weighted_sum G C]
  exact_mod_cast cross_edges_le_sum hC

/-! ### 2. Inductive Inequality Chain and Main Bound -/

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
  have hle : #C ≤ Fintype.card V := C.card_le_univ
  rw [card_compl_finset_eq C, Nat.cast_sub hle, hcard]

private lemma sum_compl_add_sum_mem {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset V) (f : V → ℝ) :
    (∑ v : ↥((C : Set V)ᶜ), f v.1) + ∑ v ∈ C, f v = ∑ v : V, f v := by
  have hcompl : (∑ v : ↥((C : Set V)ᶜ), f v.1) = ∑ v ∈ Finset.univ \ C, f v := by
    refine Finset.sum_bij (fun (v : ↥((C : Set V)ᶜ)) _ ↦ v.1) ?_ ?_ ?_ ?_
    · intro v _
      exact Finset.mem_sdiff.mpr ⟨mem_univ _, v.2⟩
    · intro v₁ _ v₂ _ h
      exact Subtype.ext h
    · intro x hx
      rw [mem_sdiff] at hx
      exact ⟨⟨x, hx.2⟩, mem_univ _, rfl⟩
    · intro _ _
      rfl
  rw [hcompl, Finset.sum_sdiff (Finset.subset_univ C)]

private lemma induce_bound_le_compl_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C : Finset V} {u : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) :
    vertexLocalizedBound (G.induce ((C : Set V)ᶜ)) ≤
      ((Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ)) / 2 *
        ∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ) := by
  rw [vertexLocalizedBound_def, card_compl_real_eq hC hu]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ ?_) ?_
  · exact sub_one_div_mono
      (one_le_vertexCliqueWeight (G.induce ((C : Set V)ᶜ)) v)
      (vertexCliqueWeight_induce_le G ((C : Set V)ᶜ) v)
  · have hcu : vertexCliqueWeight G u = G.cliqueNum :=
      vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hu
    have hle : (vertexCliqueWeight G u : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast vertexCliqueWeight_le_card G u
    linarith

private lemma compl_weighted_sum_le_cu_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C : Finset V} {u : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) :
    (∑ v : ↥((C : Set V)ᶜ),
        (vertexCliqueWeight G v.1 : ℝ) *
          (((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ))) ≤
      (vertexCliqueWeight G u : ℝ) *
        ∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hle : (vertexCliqueWeight G v.1 : ℝ) ≤ (vertexCliqueWeight G u : ℝ) := by
    have hv : vertexCliqueWeight G v.1 ≤ G.cliqueNum := vertexCliqueWeight_le_cliqueNum G v.1
    rw [vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hu]
    exact_mod_cast hv
  exact mul_le_mul_of_nonneg_right hle (sub_one_div_nonneg (one_le_vertexCliqueWeight G v.1))

private lemma real_chain_combine {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C : Finset V} {u : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) :
    (((#C).choose 2 : ℕ) : ℝ) +
      ((Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ)) / 2 *
        (∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) +
      (vertexCliqueWeight G u : ℝ) *
        (∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) =
      (Fintype.card V : ℝ) / 2 *
        (∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) +
      (vertexCliqueWeight G u : ℝ) / 2 *
        ∑ v : V, ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ) := by
  set f : V → ℝ := fun v ↦ ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)
  have hcl : (((#C).choose 2 : ℕ) : ℝ) = (vertexCliqueWeight G u : ℝ) / 2 * ∑ v ∈ C, f v :=
    clique_choose_two_eq_weighted_sum hC hu
  have hsplit := sum_compl_add_sum_mem C f
  change (((#C).choose 2 : ℕ) : ℝ) +
      ((Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ)) / 2 * (∑ v : ↥((C : Set V)ᶜ), f v.1) +
      (vertexCliqueWeight G u : ℝ) * (∑ v : ↥((C : Set V)ᶜ), f v.1) =
    (Fintype.card V : ℝ) / 2 * (∑ v : ↥((C : Set V)ᶜ), f v.1) +
      (vertexCliqueWeight G u : ℝ) / 2 * ∑ v : V, f v
  rw [hcl]
  linear_combination (vertexCliqueWeight G u : ℝ) / 2 * hsplit

private lemma real_chain_final_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C : Finset V} {u : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) :
    (Fintype.card V : ℝ) / 2 *
        (∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) +
      (vertexCliqueWeight G u : ℝ) / 2 *
        ∑ v : V, ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ) ≤
      vertexLocalizedBound G := by
  set f : V → ℝ := fun v ↦ ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)
  have hcu : vertexCliqueWeight G u = G.cliqueNum :=
    vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hu
  have hsum_le : ∑ v : V, f v ≤ (Fintype.card V : ℝ) * f u := by
    have hle : ∑ v : V, f v ≤ ∑ _v : V, f u := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      refine sub_one_div_mono (one_le_vertexCliqueWeight G v) ?_
      rw [hcu]
      exact vertexCliqueWeight_le_cliqueNum G v
    simpa [nsmul_eq_mul] using hle
  have hcu_prod : (vertexCliqueWeight G u : ℝ) / 2 * ((Fintype.card V : ℝ) * f u) =
      (Fintype.card V : ℝ) / 2 * ∑ v ∈ C, f v := by
    have hC_sum : ∑ v ∈ C, f v = (vertexCliqueWeight G u : ℝ) * f u := by
      have hcongr : ∑ v ∈ C, f v = ∑ _v ∈ C, f u := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hv_eq : vertexCliqueWeight G v = vertexCliqueWeight G u :=
          (vertexCliqueWeight_eq_cliqueNum_of_isNClique hC hv).trans hcu.symm
        simp [f, hv_eq]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hC.card_eq, hcu]
    rw [hC_sum]
    ring
  have hstep1 :
      (Fintype.card V : ℝ) / 2 * (∑ v : ↥((C : Set V)ᶜ), f v.1) +
        (vertexCliqueWeight G u : ℝ) / 2 * ∑ v : V, f v ≤
      (Fintype.card V : ℝ) / 2 * (∑ v : ↥((C : Set V)ᶜ), f v.1) +
        (vertexCliqueWeight G u : ℝ) / 2 * ((Fintype.card V : ℝ) * f u) := by
    refine add_le_add_right (mul_le_mul_of_nonneg_left hsum_le (by positivity)) _
  rw [hcu_prod, ← mul_add, sum_compl_add_sum_mem C f] at hstep1
  simpa [vertexLocalizedBound_def, f] using hstep1

private lemma inductive_step_of_induce_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V} {u : V}
    (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C)
    (hIH : (#(G.induce ((C : Set V)ᶜ)).edgeFinset : ℤ) ≤
      Int.floor (vertexLocalizedBound (G.induce ((C : Set V)ᶜ)))) :
    (#G.edgeFinset : ℤ) ≤ Int.floor (vertexLocalizedBound G) := by
  let S := (C : Set V)ᶜ
  let G' := G.induce S
  let f : V → ℝ := fun v ↦ ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)
  let A : ℝ := ((Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ)) / 2 * ∑ v : S, f v.1
  let B : ℝ := (vertexCliqueWeight G u : ℝ) * ∑ v : S, f v.1
  have hpart : (#G.edgeFinset : ℤ) =
      ((#C).choose 2 : ℤ) + (#G'.edgeFinset : ℤ) +
        ((∑ v : S, #(C.filter (G.Adj v.1)) : ℕ) : ℤ) := by
    exact_mod_cast card_edgeFinset_partition G C hC.isClique
  have h_ineq12 : Int.floor (vertexLocalizedBound G') ≤ Int.floor A :=
    Int.floor_mono (induce_bound_le_compl_sum hC hu)
  have h_cross_int :
      ((∑ v : S, #(C.filter (G.Adj v.1)) : ℕ) : ℤ) ≤
        ((∑ v : S, (vertexCliqueWeight G v.1 - 1) : ℕ) : ℤ) := by
    exact_mod_cast cross_edges_le_sum hC.isClique
  have h_cross_floor :
      ((∑ v : S, (vertexCliqueWeight G v.1 - 1) : ℕ) : ℤ) ≤ Int.floor B := by
    have hle_real : ((∑ v : S, (vertexCliqueWeight G v.1 - 1) : ℕ) : ℝ) ≤ B := by
      rw [sum_weight_sub_one_eq_weighted_sum G C]
      exact compl_weighted_sum_le_cu_mul hC hu
    rw [Int.le_floor]
    exact_mod_cast hle_real
  have h_ineq5 :
      ((#C).choose 2 : ℤ) + Int.floor A + Int.floor B ≤
        Int.floor ((((#C).choose 2 : ℕ) : ℝ) + A + B) := by
    have hfl : Int.floor A + Int.floor B ≤ Int.floor (A + B) := by
      rw [Int.le_floor]
      push_cast
      exact add_le_add (Int.floor_le A) (Int.floor_le B)
    have hshift : Int.floor ((((#C).choose 2 : ℕ) : ℝ) + A + B) =
        ((#C).choose 2 : ℤ) + Int.floor (A + B) := by
      rw [add_assoc, ← Int.cast_natCast, Int.floor_intCast_add]
    rw [hshift]
    omega
  have h_ineq6 :
      Int.floor ((((#C).choose 2 : ℕ) : ℝ) + A + B) ≤ Int.floor (vertexLocalizedBound G) := by
    refine Int.floor_mono ?_
    calc
      (((#C).choose 2 : ℕ) : ℝ) + A + B
          = (Fintype.card V : ℝ) / 2 * (∑ v : S, f v.1) +
              (vertexCliqueWeight G u : ℝ) / 2 * ∑ v : V, f v :=
            real_chain_combine hC hu
      _ ≤ vertexLocalizedBound G := real_chain_final_le hC hu
  dsimp only [S, G', f, A, B] at hpart h_ineq12 h_cross_int h_cross_floor h_ineq5 h_ineq6
  omega

/-- **Main vertex-localized Turán inequality**: for every finite simple graph
`G`, `|E(G)| ≤ ⌊(n / 2) ∑_{v ∈ V(G)} (c(v) - 1) / c(v)⌋`. -/
theorem vertex_localized_turan_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (#G.edgeFinset : ℤ) ≤ Int.floor (vertexLocalizedBound G) := by
  classical
  have h_ind :
      ∀ (n : ℕ) (W : Type _) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
        Fintype.card W = n → (#H.edgeFinset : ℤ) ≤ Int.floor (vertexLocalizedBound H) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ H _ hcard
      classical
      by_cases hn : n ≤ 1
      · have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (hcard ▸ hn)
        have hempty : H.edgeFinset = ∅ := by
          ext e
          simp only [Finset.notMem_empty, iff_false, mem_edgeFinset]
          refine Sym2.ind (fun x y hxy ↦ ?_) e
          rw [mem_edgeSet] at hxy
          exact H.ne_of_adj hxy (Subsingleton.elim x y)
        simp only [hempty, Finset.card_empty, Nat.cast_zero]
        exact Int.floor_nonneg.mpr (vertexLocalizedBound_nonneg H)
      · have hn_pos : 0 < n := by omega
        have hW_ne : Nonempty W := Fintype.card_pos_iff.mp (hcard ▸ hn_pos)
        obtain ⟨C, hC⟩ := H.exists_isNClique_cliqueNum
        have hcn_pos : 0 < H.cliqueNum := by
          obtain ⟨w⟩ := hW_ne
          exact (one_le_vertexCliqueWeight H w).trans (vertexCliqueWeight_le_cliqueNum H w)
        have hC_ne : C.Nonempty := Finset.card_pos.mp (hC.card_eq.symm ▸ hcn_pos)
        obtain ⟨u, hu⟩ := hC_ne
        have hS_lt : Fintype.card ↥((C : Set W)ᶜ) < n := by
          rw [card_compl_finset_eq C, hcard, hC.card_eq]
          have hle : H.cliqueNum ≤ n := hcard ▸ (hC.card_eq ▸ C.card_le_univ)
          omega
        exact inductive_step_of_induce_le H hC hu
          (ih _ hS_lt _ (H.induce ((C : Set W)ᶜ)) rfl)
  exact h_ind (Fintype.card V) V G rfl

/-- Real-valued form of the vertex-localized Turán inequality:
`|E(G)| ≤ ⌊(n / 2) ∑_{v ∈ V(G)} (c(v) - 1) / c(v)⌋` in `ℝ`. -/
theorem vertex_localized_turan_real_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (#G.edgeFinset : ℝ) ≤ Int.floor (vertexLocalizedBound G) := by
  exact_mod_cast vertex_localized_turan_le G

/-- Weak (unfloored) vertex-localized Turán bound:
`|E(G)| ≤ (n / 2) ∑_{v ∈ V(G)} (c(v) - 1) / c(v)`. -/
theorem vertex_localized_weak_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (#G.edgeFinset : ℝ) ≤ vertexLocalizedBound G :=
  (vertex_localized_turan_real_le G).trans (Int.floor_le _)

/-! ### 3. Necessary Equality Conditions for Extremal Graphs -/

private lemma sub_lt_one_of_floor_eq {x y : ℝ} (h : Int.floor x = Int.floor y) :
    y - x < 1 := by
  have hx : (Int.floor x : ℝ) ≤ x := Int.floor_le x
  have hy : y < (Int.floor y : ℝ) + 1 := Int.lt_floor_add_one y
  rw [h] at hx
  linarith

/-- Structure capturing the exact chain of equalities forced at each step of
`\label{Proof of Ineq}` when `IsVertexLocalizedExtremal G` holds. -/
private structure ExtremalDecompositionEq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (u : V) : Prop where
  induce_eq :
    (#(G.induce ((C : Set V)ᶜ)).edgeFinset : ℤ) =
      Int.floor (vertexLocalizedBound (G.induce ((C : Set V)ᶜ)))
  floor_induce_eq :
    Int.floor (vertexLocalizedBound (G.induce ((C : Set V)ᶜ))) =
      Int.floor (((Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ)) / 2 *
        ∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ))
  cross_sum_eq :
    ((∑ v : ↥((C : Set V)ᶜ), #(C.filter (G.Adj v.1)) : ℕ) : ℤ) =
      ((∑ v : ↥((C : Set V)ᶜ), (vertexCliqueWeight G v.1 - 1) : ℕ) : ℤ)
  weight_floor_eq :
    ((∑ v : ↥((C : Set V)ᶜ), (vertexCliqueWeight G v.1 - 1) : ℕ) : ℤ) =
      Int.floor ((vertexCliqueWeight G u : ℝ) *
        ∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ))
  floor_add_eq :
    ((#C).choose 2 : ℤ) +
      Int.floor (((Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ)) / 2 *
        ∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) +
      Int.floor ((vertexCliqueWeight G u : ℝ) *
        ∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) =
      Int.floor ((((#C).choose 2 : ℕ) : ℝ) +
        ((Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ)) / 2 *
          (∑ v : ↥((C : Set V)ᶜ),
            ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) +
        (vertexCliqueWeight G u : ℝ) *
          (∑ v : ↥((C : Set V)ᶜ),
            ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)))

private lemma extremal_decomposition_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {u : V}
    (hExt : IsVertexLocalizedExtremal G) (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) :
    ExtremalDecompositionEq G C u := by
  let S := (C : Set V)ᶜ
  let G' := G.induce S
  let f : V → ℝ := fun v ↦ ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)
  let A : ℝ := ((Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ)) / 2 * ∑ v : S, f v.1
  let B : ℝ := (vertexCliqueWeight G u : ℝ) * ∑ v : S, f v.1
  have hpart : (#G.edgeFinset : ℤ) =
      ((#C).choose 2 : ℤ) + (#G'.edgeFinset : ℤ) +
        ((∑ v : S, #(C.filter (G.Adj v.1)) : ℕ) : ℤ) := by
    exact_mod_cast card_edgeFinset_partition G C hC.isClique
  have h1 : (#G'.edgeFinset : ℤ) ≤ Int.floor (vertexLocalizedBound G') :=
    vertex_localized_turan_le G'
  have h2 : Int.floor (vertexLocalizedBound G') ≤ Int.floor A :=
    Int.floor_mono (induce_bound_le_compl_sum hC hu)
  have h3 : ((∑ v : S, #(C.filter (G.Adj v.1)) : ℕ) : ℤ) ≤
      ((∑ v : S, (vertexCliqueWeight G v.1 - 1) : ℕ) : ℤ) := by
    exact_mod_cast cross_edges_le_sum hC.isClique
  have h4 : ((∑ v : S, (vertexCliqueWeight G v.1 - 1) : ℕ) : ℤ) ≤ Int.floor B := by
    have hle_real : ((∑ v : S, (vertexCliqueWeight G v.1 - 1) : ℕ) : ℝ) ≤ B := by
      rw [sum_weight_sub_one_eq_weighted_sum G C]
      exact compl_weighted_sum_le_cu_mul hC hu
    rw [Int.le_floor]
    exact_mod_cast hle_real
  have h5 :
      ((#C).choose 2 : ℤ) + Int.floor A + Int.floor B ≤
        Int.floor ((((#C).choose 2 : ℕ) : ℝ) + A + B) := by
    have hfl : Int.floor A + Int.floor B ≤ Int.floor (A + B) := by
      rw [Int.le_floor]
      push_cast
      exact add_le_add (Int.floor_le A) (Int.floor_le B)
    have hshift : Int.floor ((((#C).choose 2 : ℕ) : ℝ) + A + B) =
        ((#C).choose 2 : ℤ) + Int.floor (A + B) := by
      rw [add_assoc, ← Int.cast_natCast, Int.floor_intCast_add]
    rw [hshift]
    omega
  have h6 :
      Int.floor ((((#C).choose 2 : ℕ) : ℝ) + A + B) ≤ Int.floor (vertexLocalizedBound G) := by
    refine Int.floor_mono ?_
    calc
      (((#C).choose 2 : ℕ) : ℝ) + A + B
          = (Fintype.card V : ℝ) / 2 * (∑ v : S, f v.1) +
              (vertexCliqueWeight G u : ℝ) / 2 * ∑ v : V, f v :=
            real_chain_combine hC hu
      _ ≤ vertexLocalizedBound G := real_chain_final_le hC hu
  rw [isVertexLocalizedExtremal_iff] at hExt
  dsimp only [S, G', f, A, B] at hpart h1 h2 h3 h4 h5 h6
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **First equality in `\label{ineq12}`**: if `G` is extremal and `C` is a maximum clique of `G`,
then the induced subgraph `G.induce ((C : Set V)ᶜ)` is also vertex-localized extremal. -/
theorem extremal_induce_extremal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {u : V}
    (hExt : IsVertexLocalizedExtremal G) (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) :
    IsVertexLocalizedExtremal (G.induce ((C : Set V)ᶜ)) :=
  (extremal_decomposition_eq hExt hC hu).induce_eq

/-- **Floor equality**: in an extremal graph `G` with maximum clique `C`
containing `u`, replacing `c_{G'}(v)` by `c(v)` in the induced-subgraph bound leaves the integer
floor unchanged. -/
theorem extremal_induce_floor_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {u : V}
    (hExt : IsVertexLocalizedExtremal G) (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) :
    Int.floor (((Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ)) / 2 *
        ∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight (G.induce ((C : Set V)ᶜ)) v : ℝ) - 1) /
            (vertexCliqueWeight (G.induce ((C : Set V)ᶜ)) v : ℝ)) =
      Int.floor (((Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ)) / 2 *
        ∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) := by
  have h := (extremal_decomposition_eq hExt hC hu).floor_induce_eq
  rw [vertexLocalizedBound_def, card_compl_real_eq hC hu] at h
  exact h

/-- **Difference bound**: the increase in the induced-subgraph localized bound
from replacing `c_{G'}(v)` with `c(v)` is strictly less than `1`. -/
theorem extremal_induce_diff_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {u : V}
    (hExt : IsVertexLocalizedExtremal G) (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) :
    (((Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ)) / 2 *
        ∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) -
      (((Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ)) / 2 *
        ∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight (G.induce ((C : Set V)ᶜ)) v : ℝ) - 1) /
            (vertexCliqueWeight (G.induce ((C : Set V)ᶜ)) v : ℝ)) < 1 :=
  sub_lt_one_of_floor_eq (extremal_induce_floor_eq hExt hC hu)

/-- **Cross-neighborhood equality**: in an extremal graph `G` with maximum
clique `C`, every vertex `v ∉ C` is adjacent to exactly `c(v) - 1` vertices of `C`. -/
theorem extremal_cross_neighbor_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {u : V}
    (hExt : IsVertexLocalizedExtremal G) (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C)
    (v : ↥((C : Set V)ᶜ)) :
    #(C.filter (G.Adj v.1)) = vertexCliqueWeight G v.1 - 1 := by
  classical
  have hsum : ∑ w : ↥((C : Set V)ᶜ), #(C.filter (G.Adj w.1)) =
      ∑ w : ↥((C : Set V)ᶜ), (vertexCliqueWeight G w.1 - 1) := by
    exact_mod_cast (extremal_decomposition_eq hExt hC hu).cross_sum_eq
  rw [Finset.sum_eq_sum_iff_of_le] at hsum
  · exact hsum v (Finset.mem_univ v)
  · intro w _
    have h := card_filter_adj_add_one_le_vertexCliqueWeight hC.isClique w
    omega

/-- **Weight-sum floor equality**: in an extremal graph `G` with maximum clique
`C` containing `u`, `⌊c(u) ∑_{v ∉ C} (c(v) - 1) / c(v)⌋ = ∑_{v ∉ C} c(v) (c(v) - 1) / c(v)`. -/
theorem extremal_weight_sum_floor_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {u : V}
    (hExt : IsVertexLocalizedExtremal G) (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) :
    (Int.floor ((vertexCliqueWeight G u : ℝ) *
        ∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) : ℝ) =
      ∑ v : ↥((C : Set V)ᶜ),
        (vertexCliqueWeight G v.1 : ℝ) *
          (((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) := by
  have h := (extremal_decomposition_eq hExt hC hu).weight_floor_eq
  rw [← sum_weight_sub_one_eq_weighted_sum G C]
  exact_mod_cast h.symm

/-- **Weight-sum difference bound**:
`c(u) ∑_{v ∉ C} (c(v) - 1) / c(v) - ∑_{v ∉ C} c(v) (c(v) - 1) / c(v) < 1`. -/
theorem extremal_weight_sum_diff_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {u : V}
    (hExt : IsVertexLocalizedExtremal G) (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) :
    ((vertexCliqueWeight G u : ℝ) *
        ∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) -
      (∑ v : ↥((C : Set V)ᶜ),
        (vertexCliqueWeight G v.1 : ℝ) *
          (((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ))) < 1 := by
  have hfl := extremal_weight_sum_floor_eq hExt hC hu
  have hlt := Int.lt_floor_add_one ((vertexCliqueWeight G u : ℝ) *
    ∑ v : ↥((C : Set V)ᶜ),
      ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ))
  linarith

/-- **Fractional-part bound**: in an extremal graph `G` with maximum clique `C`
containing `u`, the fractional parts of `((n - c(u)) / 2) ∑_{v ∉ C} (c(v) - 1) / c(v)` and
`c(u) ∑_{v ∉ C} (c(v) - 1) / c(v)` sum to strictly less than `1`. -/
theorem extremal_fract_sum_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {u : V}
    (hExt : IsVertexLocalizedExtremal G) (hC : G.IsNClique G.cliqueNum C) (hu : u ∈ C) :
    Int.fract (((Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ)) / 2 *
        ∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) +
      Int.fract ((vertexCliqueWeight G u : ℝ) *
        ∑ v : ↥((C : Set V)ᶜ),
          ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)) < 1 := by
  let A : ℝ := ((Fintype.card V : ℝ) - (vertexCliqueWeight G u : ℝ)) / 2 *
    ∑ v : ↥((C : Set V)ᶜ),
      ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)
  let B : ℝ := (vertexCliqueWeight G u : ℝ) *
    ∑ v : ↥((C : Set V)ᶜ),
      ((vertexCliqueWeight G v.1 : ℝ) - 1) / (vertexCliqueWeight G v.1 : ℝ)
  have hadd := (extremal_decomposition_eq hExt hC hu).floor_add_eq
  change ((#C).choose 2 : ℤ) + Int.floor A + Int.floor B =
    Int.floor ((((#C).choose 2 : ℕ) : ℝ) + A + B) at hadd
  have hshift :
      Int.floor ((((#C).choose 2 : ℕ) : ℝ) + A + B) =
        ((#C).choose 2 : ℤ) + Int.floor (A + B) := by
    rw [add_assoc, ← Int.cast_natCast, Int.floor_intCast_add]
  have hfloor_eq : Int.floor A + Int.floor B = Int.floor (A + B) := by
    omega
  have hfloor_real : (Int.floor A : ℝ) + (Int.floor B : ℝ) = (Int.floor (A + B) : ℝ) := by
    exact_mod_cast hfloor_eq
  have hfract_lt : Int.fract (A + B) < 1 := Int.fract_lt_one (A + B)
  change (A - (Int.floor A : ℝ)) + (B - (Int.floor B : ℝ)) < 1
  change A + B - (Int.floor (A + B) : ℝ) < 1 at hfract_lt
  linarith

end Papers.arxiv_2504_02806
