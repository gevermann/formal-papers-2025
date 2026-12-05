/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johnny Lim, "Closed Walks Of Low Dimension
   And Twisted Moments On Self-Loop Graphs", arXiv:2509.17035, https://arxiv.org/abs/2509.17035.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_17035.ClosedFourWalks
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import PaperLib.Combinatorics.SpectralGraph.FourCycleTrace

/-!
# Closed Four-Walks on Path, Tree, Star, and Cycle Self-Loop Graphs

Formalization of Examples 2.17–2.19 (Section 2.3) of `arXiv:2509.17035` (`v9-FINAL_21Sept_.tex`,
dated `2025-09-21`, *Closed Walks Of Low Dimension And Twisted Moments On Self-Loop Graphs* by
Johnny Lim).

## Main declarations

- **Loop component counts**: `loopPathComponentCount`, `loopPathComponentCount_def`,
  `loopPathComponentCount_empty`, `loopPathComponentCount_bot`, `isolatedLoopCount`,
  `isolatedLoopCount_def`, `isolatedLoopCount_empty`, `isolatedLoopCount_bot`,
  `isolatedLoopCount_eq_card_filter_loopSameDeg_eq_zero`.
- **Path graphs `(P_n)_S`** (`\label{expPn}`, Case 2 generalized to `2 ≤ n`):
  `degree_pathGraph`, `sum_sq_degree_pathGraph`, `sum_degree_mem_pathGraph`,
  `selfLoopClosedWalkCount_pathGraph_four_of_nonadj`,
  `sum_loopCrossDeg_pathGraph_of_no_endpoints`,
  `selfLoopClosedWalkCount_pathGraph_four_of_no_endpoints`, `*_pathGraph_eight_witness₁`,
  `*_pathGraph_eight_witness₂`.
- **Stars, paths, and trees ($n \ge 5$)** (Ex. 2.18, `5 ≤ Fintype.card V` entailed jointly):
  `sum_sq_degree_pathGraph_lt_tree`, `sum_sq_degree_tree_lt_star`,
  `firstZagrebIndex_pathGraph_lt_tree`, `firstZagrebIndex_tree_lt_star`,
  `selfLoopClosedWalkCount_star_four_of_notMem`, `selfLoopClosedWalkCount_star_four_of_mem`,
  `selfLoopClosedWalkCount_tree_four_empty_bounds`.
- **Cycle graphs `(C_n)_S`** (Ex. 2.19, Cases 1–3): `sum_sq_degree_cycleGraph`,
  `card_edgeFinset_cycleGraph`, `fourCliqueCount_cycleGraph`,
  `nonCliqueFourCycleCount_cycleGraph`, `sum_loopCrossDeg_cycleGraph`,
  `selfLoopClosedWalkCount_cycleGraph_four_of_five_le`,
  `selfLoopClosedWalkCount_cycleGraph_four_eq_four`,
  `selfLoopClosedWalkCount_cycleGraph_three_card_one`,
  `selfLoopClosedWalkCount_cycleGraph_three_card_two`,
  `selfLoopClosedWalkCount_cycleGraph_three_card_three`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2509_17035

open SimpleGraph

/-! ### 1. Loop Component Counts -/

section LoopComponents

/-- The number `n_{P'_k}` of connected components of `G.induce (S : Set V)` on at least `2`
vertices that are isomorphic to a path graph `pathGraph k`. -/
noncomputable def loopPathComponentCount {V : Type*} (G : SimpleGraph V) (S : Finset V) : ℕ :=
  Nat.card {C : (G.induce (S : Set V)).ConnectedComponent //
    2 ≤ Nat.card C ∧ Nonempty (C.toSimpleGraph ≃g pathGraph (Nat.card C))}

/-- Definitional expansion of `loopPathComponentCount`. -/
theorem loopPathComponentCount_def {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    loopPathComponentCount G S =
      Nat.card {C : (G.induce (S : Set V)).ConnectedComponent //
        2 ≤ Nat.card C ∧ Nonempty (C.toSimpleGraph ≃g pathGraph (Nat.card C))} := by rfl

/-- With no loops (`S = ∅`), `loopPathComponentCount G ∅ = 0`. -/
@[simp]
theorem loopPathComponentCount_empty {V : Type*} (G : SimpleGraph V) :
    loopPathComponentCount G ∅ = 0 := by
  have : IsEmpty {C : (G.induce ((∅ : Finset V) : Set V)).ConnectedComponent //
      2 ≤ Nat.card C ∧ Nonempty (C.toSimpleGraph ≃g pathGraph (Nat.card C))} :=
    ⟨fun ⟨C, _⟩ ↦ by obtain ⟨x, _⟩ := C.exists_rep; exact Finset.notMem_empty x.1 x.2⟩
  rw [loopPathComponentCount_def, Nat.card_of_isEmpty]

private lemma card_component_bot {V : Type*} (S : Finset V)
    (C : ((⊥ : SimpleGraph V).induce (S : Set V)).ConnectedComponent) : Nat.card C = 1 := by
  obtain ⟨x, rfl⟩ := C.exists_rep
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨Subsingleton.intro fun y z ↦ Subtype.ext ?_, ⟨⟨x, rfl⟩⟩⟩
  have hy : ((⊥ : SimpleGraph V).induce (S : Set V)).Reachable y.1 x :=
    ConnectedComponent.exact y.2
  have hz : ((⊥ : SimpleGraph V).induce (S : Set V)).Reachable z.1 x :=
    ConnectedComponent.exact z.2
  exact (by simpa [induce_bot, reachable_bot] using hy : y.1 = x).trans
    (by simpa [induce_bot, reachable_bot] using hz : z.1 = x).symm

/-- On the edgeless graph `⊥`, `loopPathComponentCount` vanishes identically. -/
@[simp]
theorem loopPathComponentCount_bot {V : Type*} (S : Finset V) :
    loopPathComponentCount (⊥ : SimpleGraph V) S = 0 := by
  have : IsEmpty {C : ((⊥ : SimpleGraph V).induce (S : Set V)).ConnectedComponent //
      2 ≤ Nat.card C ∧ Nonempty (C.toSimpleGraph ≃g pathGraph (Nat.card C))} :=
    ⟨fun ⟨C, h2, _⟩ ↦ by have := card_component_bot S C; omega⟩
  rw [loopPathComponentCount_def, Nat.card_of_isEmpty]

/-- The number `σ_{na}` of isolated vertices (size-`1` connected components) in
`G.induce (S : Set V)`. -/
noncomputable def isolatedLoopCount {V : Type*} (G : SimpleGraph V) (S : Finset V) : ℕ :=
  Nat.card {C : (G.induce (S : Set V)).ConnectedComponent // Nat.card C = 1}

/-- Definitional expansion of `isolatedLoopCount`. -/
theorem isolatedLoopCount_def {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    isolatedLoopCount G S =
      Nat.card {C : (G.induce (S : Set V)).ConnectedComponent // Nat.card C = 1} := by rfl

/-- With no loops (`S = ∅`), `isolatedLoopCount G ∅ = 0`. -/
@[simp]
theorem isolatedLoopCount_empty {V : Type*} (G : SimpleGraph V) :
    isolatedLoopCount G ∅ = 0 := by
  have : IsEmpty {C : (G.induce ((∅ : Finset V) : Set V)).ConnectedComponent // Nat.card C = 1} :=
    ⟨fun ⟨C, _⟩ ↦ by obtain ⟨x, _⟩ := C.exists_rep; exact Finset.notMem_empty x.1 x.2⟩
  rw [isolatedLoopCount_def, Nat.card_of_isEmpty]

private lemma degree_induce_finset_eq_loopSameDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : ↥(S : Set V))
    [Fintype ↑((G.induce (S : Set V)).neighborSet x)] :
    (G.induce (S : Set V)).degree x = loopSameDeg G S x.1 := by
  classical
  let H := G.induce (S : Set V)
  rw [← H.card_neighborFinset_eq_degree, loopSameDeg_of_mem x.2]
  refine Finset.card_bij (fun y _ ↦ y.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro y hy; rw [H.mem_neighborFinset, induce_adj] at hy
    exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x.1 y.1).mpr hy, y.2⟩
  · intro w hw; rw [Finset.mem_filter, G.mem_neighborFinset] at hw
    exact ⟨⟨w, hw.2⟩, (H.mem_neighborFinset x ⟨w, hw.2⟩).mpr hw.1, rfl⟩

/-- On any finite graph `G`, `isolatedLoopCount G S = #{v ∈ S | loopSameDeg G S v = 0}`. -/
theorem isolatedLoopCount_eq_card_filter_loopSameDeg_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    isolatedLoopCount G S = #{v ∈ S | loopSameDeg G S v = 0} := by
  classical
  let H := G.induce (S : Set V)
  have hdeg0_iff : ∀ x : ↥(S : Set V),
      Nat.card (H.connectedComponentMk x) = 1 ↔ loopSameDeg G S x.1 = 0 := fun x ↦ by
    rw [← degree_induce_finset_eq_loopSameDeg G S x]
    constructor
    · intro h1; by_contra hne
      obtain ⟨y, hy⟩ := H.degree_pos_iff_nonempty.mp (Nat.pos_of_ne_zero hne)
      have hmem2 : y ∈ H.connectedComponentMk x := (ConnectedComponent.mem_supp_iff _ _).mpr
        (ConnectedComponent.connectedComponentMk_eq_of_adj (G := H) hy).symm
      have hne_xy : (⟨x, rfl⟩ : H.connectedComponentMk x) ≠ ⟨y, hmem2⟩ := fun h ↦
        (H.ne_of_adj hy) (congrArg (fun z : H.connectedComponentMk x ↦ z.1) h)
      have hlt := @Fintype.one_lt_card _ _ ⟨_, _, hne_xy⟩
      rw [← Nat.card_eq_fintype_card] at hlt; omega
    · intro h0; rw [Nat.card_eq_one_iff_unique]
      refine ⟨Subsingleton.intro fun a b ↦ Subtype.ext ?_, ⟨⟨x, rfl⟩⟩⟩
      have hnil : ∀ z : ↥(S : Set V), H.Reachable x z → z = x := fun z ⟨p⟩ ↦ by
        cases p with | nil => rfl | cons hadj _ =>
          have hmem := (H.mem_neighborFinset x _).mpr hadj
          have hne_emp : H.neighborFinset x = ∅ :=
            Finset.card_eq_zero.mp (by rw [H.card_neighborFinset_eq_degree, h0])
          rw [hne_emp] at hmem; exact absurd hmem (Finset.notMem_empty _)
      exact (hnil a.1 (ConnectedComponent.exact a.2.symm)).trans
        (hnil b.1 (ConnectedComponent.exact b.2.symm)).symm
  rw [isolatedLoopCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun C _ ↦ (C : H.ConnectedComponent).exists_rep.choose.1) ?_ ?_ ?_
  · intro C hC
    have hmk : H.connectedComponentMk C.exists_rep.choose = C := C.exists_rep.choose_spec
    exact Finset.mem_filter.mpr ⟨C.exists_rep.choose.2,
      (hdeg0_iff _).mp (hmk.symm ▸ (Finset.mem_filter.mp hC).2)⟩
  · intro C₁ _ C₂ _ heq
    rw [← C₁.exists_rep.choose_spec, ← C₂.exists_rep.choose_spec, Subtype.ext heq]
  · intro v hv; rw [Finset.mem_filter] at hv
    let x : ↥(S : Set V) := ⟨v, hv.1⟩; let C := H.connectedComponentMk x
    have hC1 : Nat.card C = 1 := (hdeg0_iff x).mpr hv.2
    refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC1⟩, ?_⟩
    exact congrArg (fun p : C ↦ p.1.1) ((Nat.card_eq_one_iff_unique.mp hC1).1.elim
      ⟨C.exists_rep.choose, C.exists_rep.choose_spec⟩ ⟨x, rfl⟩)

/-- On the edgeless graph `⊥`, `isolatedLoopCount (⊥ : SimpleGraph V) S = S.card`. -/
@[simp]
theorem isolatedLoopCount_bot {V : Type*} (S : Finset V) :
    isolatedLoopCount (⊥ : SimpleGraph V) S = S.card := by
  classical
  let H := (⊥ : SimpleGraph V).induce (S : Set V)
  let e : {C : H.ConnectedComponent // Nat.card C = 1} ≃ ↥(S : Set V) :=
    { toFun := fun C ↦ C.1.exists_rep.choose
      invFun := fun x ↦ ⟨H.connectedComponentMk x, card_component_bot S _⟩
      left_inv := fun C ↦ Subtype.ext C.1.exists_rep.choose_spec
      right_inv := fun x ↦ by
        have h : ((⊥ : SimpleGraph V).induce (S : Set V)).Reachable
            (H.connectedComponentMk x).exists_rep.choose x :=
          ConnectedComponent.exact (H.connectedComponentMk x).exists_rep.choose_spec
        simpa [induce_bot, reachable_bot] using h }
  rw [isolatedLoopCount_def, Nat.card_congr e, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma card_edgeFinset_eq_card_of_connected_of_not_isAcyclic_of_degree_le_two {W : Type*}
    [Fintype W] {K : SimpleGraph W} [DecidableRel K.Adj] (hconn : K.Connected)
    (hnot : ¬ K.IsAcyclic) (hdeg : ∀ w : W, K.degree w ≤ 2) : #K.edgeFinset = Fintype.card W := by
  classical
  rw [isAcyclic_iff_forall_not_isCycle] at hnot; push Not at hnot
  obtain ⟨v₀, c, hc⟩ := hnot
  have hc_nbr_pair : ∀ u (hu : u ∈ c.support),
      ({(c.rotate u hu).snd, (c.rotate u hu).penultimate} : Finset W) ⊆ K.neighborFinset u := by
    intro u hu y hy; have hc' := hc.rotate hu
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact (K.mem_neighborFinset u _).mpr ((c.rotate u hu).adj_snd hc'.not_nil)
    · rw [Finset.mem_singleton.mp hy']
      exact (K.mem_neighborFinset u _).mpr ((c.rotate u hu).adj_penultimate hc'.not_nil).symm
  have hc_deg : ∀ u ∈ c.support, K.degree u = 2 := fun u hu ↦ by
    have hcard := Finset.card_le_card (hc_nbr_pair u hu)
    rw [Finset.card_pair (hc.rotate hu).snd_ne_penultimate,
      K.card_neighborFinset_eq_degree] at hcard
    exact le_antisymm (hdeg u) hcard
  have hc_nbr : ∀ u ∈ c.support, ∀ y : W, K.Adj u y → y ∈ c.support := fun u hu y huy ↦ by
    have hc' := hc.rotate hu
    have heq := Finset.eq_of_subset_of_card_le (hc_nbr_pair u hu) (by
      rw [Finset.card_pair hc'.snd_ne_penultimate, K.card_neighborFinset_eq_degree, hc_deg u hu])
    have hy_mem : y ∈ ({(c.rotate u hu).snd, (c.rotate u hu).penultimate} : Finset W) :=
      heq.symm ▸ (K.mem_neighborFinset u y).mpr huy
    rcases Finset.mem_insert.mp hy_mem with rfl | hy'
    · exact (c.mem_support_rotate_iff u hu).mp ((c.rotate u hu).getVert_mem_support 1)
    · rw [Finset.mem_singleton.mp hy']
      exact (c.mem_support_rotate_iff u hu).mp
        ((c.rotate u hu).getVert_mem_support ((c.rotate u hu).length - 1))
  have hall : ∀ w : W, w ∈ c.support := fun w ↦ by
    by_contra hw; obtain ⟨p⟩ := hconn v₀ w
    obtain ⟨d, _, ha, hb⟩ :=
      p.exists_boundary_dart {y | y ∈ c.support} (Walk.start_mem_support c) hw
    exact hb (hc_nbr d.fst ha d.snd d.adj)
  have hsum : ∑ w : W, K.degree w = 2 * Fintype.card W := by
    have ht : ∀ w : W, K.degree w = 2 := fun w ↦ hc_deg w (hall w); simp [ht, mul_comm]
  have h2 := K.sum_degrees_eq_twice_card_edges; omega

private lemma sum_loopCrossDeg_eq_two_mul_components_of_degree_eq_two {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj]
    (hdeg : ∀ v ∈ S, G.degree v = 2) :
    ∑ v ∈ S, loopCrossDeg G S v = 2 * (loopPathComponentCount G S + isolatedLoopCount G S) := by
  classical
  let H := G.induce (S : Set V)
  have hsame : ∑ v ∈ S, loopSameDeg G S v = 2 * #H.edgeFinset := by
    rw [← Finset.sum_coe_sort S (fun v ↦ loopSameDeg G S v)]
    simp_rw [← degree_induce_finset_eq_loopSameDeg G S]; exact H.sum_degrees_eq_twice_card_edges
  have hcross_sum : ∑ v ∈ S, loopCrossDeg G S v + 2 * #H.edgeFinset = 2 * S.card := by
    have hsplit : ∑ v ∈ S, (loopCrossDeg G S v + loopSameDeg G S v) = ∑ _v ∈ S, 2 :=
      Finset.sum_congr rfl fun v hv ↦ by rw [loopCrossDeg_add_loopSameDeg_eq_degree hv, hdeg v hv]
    rw [Finset.sum_add_distrib, hsame, Finset.sum_const, smul_eq_mul] at hsplit; omega
  have hcomp_deg : ∀ C : H.ConnectedComponent, ∀ x : C, C.toSimpleGraph.degree x ≤ 2 :=
    fun C x ↦ by
      rw [← C.toSimpleGraph.ncard_neighborSet, ← hdeg x.1.1 x.1.2, ← G.ncard_neighborSet]
      exact Set.ncard_le_ncard_of_injOn (fun y : C ↦ y.1.1) (fun _ hy ↦ hy)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)) (G.neighborSet x.1.1).toFinite
  have hcomp_le : ∀ C : H.ConnectedComponent, #C.toSimpleGraph.edgeFinset ≤ Nat.card C :=
    fun C ↦ by
      have h1 := C.toSimpleGraph.sum_degrees_eq_twice_card_edges
      have h2 : ∑ w : C, C.toSimpleGraph.degree w ≤ ∑ _w : C, 2 :=
        Finset.sum_le_sum fun w _ ↦ hcomp_deg C w
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
        at h2 ⊢
      omega
  have hcomp_val : ∀ C : H.ConnectedComponent, Nat.card C - #C.toSimpleGraph.edgeFinset =
      if (2 ≤ Nat.card C ∧ Nonempty (C.toSimpleGraph ≃g pathGraph (Nat.card C))) ∨
          Nat.card C = 1 then 1 else 0 := fun C ↦ by
    have hpos : 1 ≤ Nat.card C := by
      rw [← C.ncard_supp]
      exact Nat.succ_le_of_lt ((Set.ncard_pos (hs := Set.toFinite _)).mpr C.nonempty_supp)
    by_cases hacyc : C.toSimpleGraph.IsAcyclic
    · have htree : C.toSimpleGraph.IsTree := ⟨C.connected_toSimpleGraph, hacyc⟩
      have he : #C.toSimpleGraph.edgeFinset + 1 = Nat.card C := by
        simpa [Nat.card_eq_fintype_card] using htree.card_edgeFinset
      rw [show Nat.card C - #C.toSimpleGraph.edgeFinset = 1 by omega]
      by_cases h1 : Nat.card C = 1
      · split_ifs with hcond <;> [rfl; exact absurd (Or.inr h1) hcond]
      · have hiso : Nonempty (C.toSimpleGraph ≃g pathGraph (Nat.card C)) := by
          rw [Nat.card_eq_fintype_card]
          exact htree.nonempty_iso_pathGraph_of_degree_le_two (hcomp_deg C)
        split_ifs with hcond <;> [rfl; exact absurd (Or.inl ⟨by omega, hiso⟩) hcond]
    · have he : #C.toSimpleGraph.edgeFinset = Nat.card C := by
        simpa [Nat.card_eq_fintype_card] using
          card_edgeFinset_eq_card_of_connected_of_not_isAcyclic_of_degree_le_two
            C.connected_toSimpleGraph hacyc (hcomp_deg C)
      rw [show Nat.card C - #C.toSimpleGraph.edgeFinset = 0 by omega]
      split_ifs with hcond
      · exfalso; rcases hcond with ⟨_, ⟨φ⟩⟩ | h1
        · exact hacyc ((φ.isAcyclic_iff).mpr (isAcyclic_pathGraph (Nat.card C)))
        · have : Subsingleton C := (Nat.card_eq_one_iff_unique.mp h1).1
          exact hacyc IsAcyclic.of_subsingleton
      · rfl
  have hdiff_sum : S.card - #H.edgeFinset =
      ∑ C : H.ConnectedComponent, (Nat.card C - #C.toSimpleGraph.edgeFinset) := by
    have hV := H.sum_connectedComponent_ncard_supp
    have hE := H.sum_connectedComponent_ncard_edgeSet
    simp only [ConnectedComponent.ncard_supp, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hV
    simp only [← coe_edgeFinset, Set.ncard_coe_finset] at hE
    have hadd : ∑ C : H.ConnectedComponent, (Nat.card C - #C.toSimpleGraph.edgeFinset) +
        #H.edgeFinset = S.card := by
      rw [← hE, ← Finset.sum_add_distrib]
      have ht : ∑ C : H.ConnectedComponent,
          (Nat.card C - #C.toSimpleGraph.edgeFinset + #C.toSimpleGraph.edgeFinset) =
            ∑ C : H.ConnectedComponent, Nat.card C :=
        Finset.sum_congr rfl fun C _ ↦ Nat.sub_add_cancel (hcomp_le C)
      rw [ht, hV]
    omega
  have hdisj : Disjoint
      (Finset.univ.filter fun C : H.ConnectedComponent ↦
        2 ≤ Nat.card C ∧ Nonempty (C.toSimpleGraph ≃g pathGraph (Nat.card C)))
      (Finset.univ.filter fun C : H.ConnectedComponent ↦ Nat.card C = 1) := by
    rw [Finset.disjoint_left]; intro C h1 h2; rw [Finset.mem_filter] at h1 h2; omega
  have hsum_ite : ∑ C : H.ConnectedComponent, (Nat.card C - #C.toSimpleGraph.edgeFinset) =
      loopPathComponentCount G S + isolatedLoopCount G S := by
    simp_rw [hcomp_val]
    rw [loopPathComponentCount_def, isolatedLoopCount_def, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype,
      ← Finset.card_union_of_disjoint hdisj, ← Finset.filter_or, Finset.card_filter]
  omega

end LoopComponents

/-! ### 2. Path Graphs $(P_n)_S$ -/

section PathGraphExample

/-- For `2 ≤ n`, endpoints of `pathGraph n` have degree `1` and interior vertices have
degree `2`. -/
theorem degree_pathGraph {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    (pathGraph n).degree v = if v.val = 0 ∨ v.val + 1 = n then 1 else 2 := by
  rw [← (pathGraph n).card_neighborFinset_eq_degree]
  by_cases hv0 : v.val = 0
  · have hset : (pathGraph n).neighborFinset v = {⟨1, by omega⟩} := by
      ext w; rw [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
      dsimp; omega
    rw [hset, Finset.card_singleton]; split_ifs <;> simp_all
  · by_cases hvn : v.val + 1 = n
    · have hset : (pathGraph n).neighborFinset v = {⟨n - 2, by omega⟩} := by
        ext w; rw [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
        dsimp; omega
      rw [hset, Finset.card_singleton]; split_ifs <;> simp_all
    · have hne : (⟨v.val - 1, by omega⟩ : Fin n) ≠ ⟨v.val + 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hset : (pathGraph n).neighborFinset v =
          {⟨v.val - 1, by omega⟩, ⟨v.val + 1, by omega⟩} := by
        ext w; rw [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
          Fin.ext_iff, Fin.ext_iff]; dsimp; omega
      rw [hset, Finset.card_pair hne]; split_ifs <;> simp_all

/-- For `2 ≤ n`, `∑ v : Fin n, (pathGraph n).degree v ^ 2 = 4 * n - 6`. -/
theorem sum_sq_degree_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    ∑ v : Fin n, (pathGraph n).degree v ^ 2 = 4 * n - 6 := by
  have h1 : ∀ v : Fin n, (pathGraph n).degree v ^ 2 =
      if v.val = 0 ∨ v.val + 1 = n then 1 else 4 := fun v ↦ by
    rw [degree_pathGraph hn v]; split_ifs <;> norm_num
  have hpair : (Finset.univ.filter fun v : Fin n ↦ v.val = 0 ∨ v.val + 1 = n) =
      ({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]; omega
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hsub : ∑ v : Fin n, (if v.val = 0 ∨ v.val + 1 = n then 3 else 0) = 6 := by
    rw [← Finset.sum_filter, hpair, Finset.sum_pair hne]
  have hadd : ∑ v : Fin n, (pathGraph n).degree v ^ 2 + 6 = 4 * n := by
    simp_rw [h1]; rw [← hsub, ← Finset.sum_add_distrib]
    have h4 : ∑ v : Fin n, ((if v.val = 0 ∨ v.val + 1 = n then 1 else 4) +
        (if v.val = 0 ∨ v.val + 1 = n then 3 else 0)) = ∑ _v : Fin n, 4 :=
      Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> norm_num
    rw [h4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
  omega

/-- For `2 ≤ n`, `∑_{v ∈ S} d_{P_n}(v) = 2 * σ_{ne} + σ_e`. -/
theorem sum_degree_mem_pathGraph {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin n)) :
    ∑ v ∈ S, (pathGraph n).degree v =
      2 * #{v ∈ S | 0 < v.val ∧ v.val + 1 < n} +
        #{v ∈ S | v.val = 0 ∨ v.val + 1 = n} := by
  have hsum : ∑ v ∈ S, (pathGraph n).degree v =
      ∑ v ∈ S, ((if 0 < v.val ∧ v.val + 1 < n then 2 else 0) +
        (if v.val = 0 ∨ v.val + 1 = n then 1 else 0)) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [degree_pathGraph hn v]; have hvlt := v.isLt
    by_cases h : v.val = 0 ∨ v.val + 1 = n
    · simp [h, show ¬ (0 < v.val ∧ v.val + 1 < n) by omega]
    · simp [h, show 0 < v.val ∧ v.val + 1 < n by omega]
  rw [hsum, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_comm, mul_one]

private lemma loopTriangle_four_counts_zero_of_isAcyclic {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) (S : Finset V) :
    loopTriangleCount G S 1 = 0 ∧ loopTriangleCount G S 2 = 0 ∧
      loopTriangleCount G S 3 = 0 ∧ nonCliqueFourCycleCount G = 0 ∧ fourCliqueCount G = 0 := by
  have hcf3 : G.CliqueFree 3 := hG.cliqueFree_three
  have h4cl : fourCliqueCount G = 0 := by
    rw [fourCliqueCount_def, Finset.card_eq_zero, cliqueFinset_eq_empty_iff]
    exact hG.cliqueFree (by decide : 3 ≤ 4)
  have hc4 : G.cycleCount 4 = 0 := by
    rw [cycleCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro γ _; obtain ⟨u, w, hw, _⟩ := γ.exists_ofWalk_eq; exact hG w hw
  have hnc4 : nonCliqueFourCycleCount G = 0 := by
    have h := cycleCount_four_eq_nonCliqueFourCycleCount_add_three_mul_fourCliqueCount G
    rw [hc4, h4cl] at h; omega
  exact ⟨loopTriangleCount_eq_zero_of_cliqueFree_three hcf3 S 1,
    loopTriangleCount_eq_zero_of_cliqueFree_three hcf3 S 2,
    loopTriangleCount_eq_zero_of_cliqueFree_three hcf3 S 3, hnc4, h4cl⟩

private lemma card_edgeFinset_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    #(pathGraph n).edgeFinset = n - 1 := by
  have h := (isTree_pathGraph.mpr (by omega : n ≠ 0)).card_edgeFinset
  rw [Fintype.card_fin] at h; omega

private lemma degree_mem_pathGraph_of_no_endpoints {n : ℕ} (hn : 2 ≤ n) {S : Finset (Fin n)}
    (h0 : ⟨0, by omega⟩ ∉ S) (hlast : ⟨n - 1, by omega⟩ ∉ S) {v : Fin n} (hv : v ∈ S) :
    (pathGraph n).degree v = 2 := by
  rw [degree_pathGraph hn v]; split_ifs with h
  · rcases h with hv0 | hvn
    · exact absurd ((Fin.ext hv0 : v = ⟨0, by omega⟩) ▸ hv) h0
    · exact absurd ((Fin.ext (by dsimp; omega) : v = ⟨n - 1, by omega⟩) ▸ hv) hlast
  · rfl

/-- **Closed $4$-walk count on `(P_n)_S` with pairwise non-adjacent loops (`2 ≤ n`)**. -/
theorem selfLoopClosedWalkCount_pathGraph_four_of_nonadj {n : ℕ} (hn : 2 ≤ n)
    (S : Finset (Fin n)) (hS : ∀ u ∈ S, ∀ v ∈ S, ¬ (pathGraph n).Adj u v) :
    selfLoopClosedWalkCount (pathGraph n) S 4 =
      2 * (3 * n - 5) + S.card +
        4 * (2 * #{v ∈ S | 0 < v.val ∧ v.val + 1 < n} +
          #{v ∈ S | v.val = 0 ∨ v.val + 1 = n}) := by
  have hcross : ∑ v ∈ S, loopCrossDeg (pathGraph n) S v = ∑ v ∈ S, (pathGraph n).degree v := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [← loopCrossDeg_add_loopSameDeg_eq_degree hv]
    have hsame : loopSameDeg (pathGraph n) S v = 0 := by
      rw [loopSameDeg_of_mem hv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw hwS; exact hS v hv w hwS ((mem_neighborFinset _ _ _).mp hw)
    omega
  obtain ⟨ht1, ht2, ht3, hnc4, h4cl⟩ :=
    loopTriangle_four_counts_zero_of_isAcyclic (isAcyclic_pathGraph n) S
  have h4 := selfLoopClosedWalkCount_four (pathGraph n) S
  rw [sum_sq_degree_pathGraph hn, card_edgeFinset_pathGraph hn, hcross,
    sum_degree_mem_pathGraph hn S, ht1, ht2, ht3, hnc4, h4cl] at h4
  have hsub1 : (4 * n - 6) - (n - 1) = 3 * n - 5 := by omega
  rw [hsub1] at h4; omega

/-- **Cut-degree sum on `(P_n)_S` with no endpoint loops (`2 ≤ n`)**. -/
theorem sum_loopCrossDeg_pathGraph_of_no_endpoints {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin n))
    (h0 : ⟨0, by omega⟩ ∉ S) (hlast : ⟨n - 1, by omega⟩ ∉ S) :
    ∑ v ∈ S, loopCrossDeg (pathGraph n) S v =
      2 * (loopPathComponentCount (pathGraph n) S + isolatedLoopCount (pathGraph n) S) :=
  sum_loopCrossDeg_eq_two_mul_components_of_degree_eq_two (pathGraph n) S fun _ hv ↦
    degree_mem_pathGraph_of_no_endpoints hn h0 hlast hv

/-- **Closed $4$-walk count on `(P_n)_S` with no endpoint loops (`2 ≤ n`)**. -/
theorem selfLoopClosedWalkCount_pathGraph_four_of_no_endpoints {n : ℕ} (hn : 2 ≤ n)
    (S : Finset (Fin n)) (h0 : ⟨0, by omega⟩ ∉ S) (hlast : ⟨n - 1, by omega⟩ ∉ S) :
    selfLoopClosedWalkCount (pathGraph n) S 4 =
      2 * (3 * n - 5) + 13 * S.card -
        4 * (loopPathComponentCount (pathGraph n) S + isolatedLoopCount (pathGraph n) S) := by
  have hdeg : ∑ v ∈ S, (pathGraph n).degree v = 2 * S.card := by
    have ht : ∀ v ∈ S, (pathGraph n).degree v = 2 := fun _ hv ↦
      degree_mem_pathGraph_of_no_endpoints hn h0 hlast hv
    rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul, mul_comm]
  obtain ⟨ht1, ht2, ht3, hnc4, h4cl⟩ :=
    loopTriangle_four_counts_zero_of_isAcyclic (isAcyclic_pathGraph n) S
  have hcross := sum_loopCrossDeg_pathGraph_of_no_endpoints hn S h0 hlast
  have hle_cross : 2 * (loopPathComponentCount (pathGraph n) S +
      isolatedLoopCount (pathGraph n) S) ≤ 2 * S.card := by
    rw [← hcross]; have h := sum_loopCrossDeg_mem_le_sum_degree (pathGraph n) S; omega
  have h4 := selfLoopClosedWalkCount_four (pathGraph n) S
  rw [sum_sq_degree_pathGraph hn, card_edgeFinset_pathGraph hn, hdeg, hcross,
    ht1, ht2, ht3, hnc4, h4cl] at h4
  have hsub1 : (4 * n - 6) - (n - 1) = 3 * n - 5 := by omega
  rw [hsub1] at h4; omega

/-- Witness `Q₁` on `P₈` with loop set `{1, 2, 4, 6}`: `n_{P'_k} = 1` and `σ_{na} = 2`. -/
theorem loopPathComponentCount_pathGraph_eight_witness₁ :
    loopPathComponentCount (pathGraph 8) {1, 2, 4, 6} = 1 ∧
      isolatedLoopCount (pathGraph 8) {1, 2, 4, 6} = 2 := by
  have hcross : ∑ v ∈ ({1, 2, 4, 6} : Finset (Fin 8)),
      loopCrossDeg (pathGraph 8) {1, 2, 4, 6} v = 6 := by simp_rw [loopCrossDeg_def]; decide
  have hsum := sum_loopCrossDeg_pathGraph_of_no_endpoints (by decide : 2 ≤ 8) {1, 2, 4, 6}
    (by decide) (by decide)
  rw [hcross] at hsum
  have hiso : isolatedLoopCount (pathGraph 8) {1, 2, 4, 6} = 2 := by
    rw [isolatedLoopCount_eq_card_filter_loopSameDeg_eq_zero]; simp_rw [loopSameDeg_def]; decide
  exact ⟨by omega, hiso⟩

/-- Witness `Q₁` on `P₈` with loop set `{1, 2, 4, 6}`: `w₄^{cl}(Q₁) = 78`. -/
theorem selfLoopClosedWalkCount_pathGraph_eight_witness₁ :
    selfLoopClosedWalkCount (pathGraph 8) {1, 2, 4, 6} 4 = 78 := by
  rw [selfLoopClosedWalkCount_pathGraph_four_of_no_endpoints (by decide : 2 ≤ 8) _
    (by decide) (by decide), loopPathComponentCount_pathGraph_eight_witness₁.1,
    loopPathComponentCount_pathGraph_eight_witness₁.2]; decide

/-- Witness `Q₂` on `P₈` with loop set `{1, 2, 4, 5, 6}`: `n_{P'_k} = 2` and `σ_{na} = 0`. -/
theorem loopPathComponentCount_pathGraph_eight_witness₂ :
    loopPathComponentCount (pathGraph 8) {1, 2, 4, 5, 6} = 2 ∧
      isolatedLoopCount (pathGraph 8) {1, 2, 4, 5, 6} = 0 := by
  have hcross : ∑ v ∈ ({1, 2, 4, 5, 6} : Finset (Fin 8)),
      loopCrossDeg (pathGraph 8) {1, 2, 4, 5, 6} v = 4 := by simp_rw [loopCrossDeg_def]; decide
  have hsum := sum_loopCrossDeg_pathGraph_of_no_endpoints (by decide : 2 ≤ 8) {1, 2, 4, 5, 6}
    (by decide) (by decide)
  rw [hcross] at hsum
  have hiso : isolatedLoopCount (pathGraph 8) {1, 2, 4, 5, 6} = 0 := by
    rw [isolatedLoopCount_eq_card_filter_loopSameDeg_eq_zero]; simp_rw [loopSameDeg_def]; decide
  exact ⟨by omega, hiso⟩

/-- Witness `Q₂` on `P₈` with loop set `{1, 2, 4, 5, 6}`: `w₄^{cl}(Q₂) = 95`. -/
theorem selfLoopClosedWalkCount_pathGraph_eight_witness₂ :
    selfLoopClosedWalkCount (pathGraph 8) {1, 2, 4, 5, 6} 4 = 95 := by
  rw [selfLoopClosedWalkCount_pathGraph_four_of_no_endpoints (by decide : 2 ≤ 8) _
    (by decide) (by decide), loopPathComponentCount_pathGraph_eight_witness₂.1,
    loopPathComponentCount_pathGraph_eight_witness₂.2]; decide

end PathGraphExample

/-! ### 3. Stars, Paths, and Trees of Order $n \ge 5$ -/

section TreeInequalitiesAndStars

private lemma sum_degrees_isTree_int {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) :
    ∑ v : V, (T.degree v : ℤ) = 2 * ((Fintype.card V : ℤ) - 1) := by
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  have hedge := hT.card_edgeFinset
  have hsum : ∑ v : V, T.degree v = 2 * (Fintype.card V - 1) := by
    rw [T.sum_degrees_eq_twice_card_edges]; omega
  have h := congrArg (Nat.cast : ℕ → ℤ) hsum
  push_cast [Nat.cast_sub h1] at h; exact h

private lemma iso_star_of_degree_card_sub_one {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {c : V} (hc : T.degree c = Fintype.card V - 1) :
    Nonempty (T ≃g completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))) := by
  classical
  have hsub : T.neighborFinset c ⊆ Finset.univ.erase c := fun w hw ↦ by
    rw [T.mem_neighborFinset] at hw; exact Finset.mem_erase.mpr ⟨hw.ne', Finset.mem_univ w⟩
  have heq : T.neighborFinset c = Finset.univ.erase c := Finset.eq_of_subset_of_card_le hsub (by
    rw [T.card_neighborFinset_eq_degree, hc, Finset.card_erase_of_mem (Finset.mem_univ c),
      Finset.card_univ])
  have hadj_c : ∀ v : V, v ≠ c → T.Adj c v := fun v hv ↦
    (T.mem_neighborFinset c v).mp (heq ▸ Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)
  have hno_edge : ∀ u v : V, u ≠ c → v ≠ c → ¬ T.Adj u v := fun u v hu hv huv ↦
    hT.isAcyclic _ (Walk.isCycle_of_length_eq_three
      (w := Walk.cons (hadj_c u hu) (Walk.cons huv (Walk.cons (hadj_c v hv).symm .nil))) rfl)
  let φ : (Finset.univ.erase c : Finset V) ≃ Fin (Fintype.card V - 1) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ,
        Fintype.card_fin])
  let e : V ≃ Fin 1 ⊕ Fin (Fintype.card V - 1) :=
    { toFun := fun v ↦
        if hv : v = c then .inl 0
        else .inr (φ ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩⟩)
      invFun := fun | .inl _ => c | .inr j => (φ.symm j).1
      left_inv := fun v ↦ by by_cases hv : v = c <;> simp [hv]
      right_inv := fun
        | .inl a => by simp [Subsingleton.elim a 0]
        | .inr j => by
          have hne : (φ.symm j).1 ≠ c := (Finset.mem_erase.mp (φ.symm j).2).1; simp [hne] }
  refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
  by_cases hu : u = c <;> by_cases hv : v = c
  · subst hu hv; simp [e]
  · subst hu; simp [e, hv, hadj_c v hv]
  · subst hv; simp [e, hu, (hadj_c u hu).symm]
  · simp [e, hu, hv, hno_edge u v hu hv]

/-- For any finite tree `T` not isomorphic to `pathGraph (Fintype.card V)`, the degree-square sum
of `pathGraph (Fintype.card V)` is strictly smaller than that of `T`. -/
theorem sum_sq_degree_pathGraph_lt_tree {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree)
    (hnot_path : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) :
    ∑ v : Fin (Fintype.card V), (pathGraph (Fintype.card V)).degree v ^ 2 <
      ∑ v : V, T.degree v ^ 2 := by
  classical
  have hmax_deg : ∃ v₀ : V, 3 ≤ T.degree v₀ := by
    by_contra! hle
    exact hnot_path (hT.nonempty_iso_pathGraph_of_degree_le_two fun v ↦ by
      exact Nat.lt_succ_iff.mp (hle v))
  obtain ⟨v₀, hv₀⟩ := hmax_deg
  have hn4 : 4 ≤ Fintype.card V := by have := T.degree_lt_card_verts v₀; omega
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg_pos : ∀ v : V, 1 ≤ T.degree v := fun v ↦
    hT.connected.preconnected.degree_pos_of_nontrivial v
  let L : Finset V := Finset.univ.filter fun v ↦ T.degree v = 1
  have hv₀_notL : v₀ ∉ L := by simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hsum_int := sum_degrees_isTree_int hT
  have hz_sum : ∑ v : V, ((T.degree v : ℤ) - 2) = -2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_int]; ring
  have hL_ge : 3 ≤ L.card := by
    have hsplit : ∑ v : V, ((T.degree v : ℤ) - 2) = ∑ v ∈ L, ((T.degree v : ℤ) - 2) +
        ((T.degree v₀ : ℤ) - 2) + ∑ v ∈ (Finset.univ \ insert v₀ L), ((T.degree v : ℤ) - 2) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (insert v₀ L)), Finset.sum_insert hv₀_notL]; ring
    have hL_val : ∑ v ∈ L, ((T.degree v : ℤ) - 2) = -(L.card : ℤ) := by
      have ht : ∀ v ∈ L, ((T.degree v : ℤ) - 2) = -1 := fun v hv ↦ by
        rw [(Finset.mem_filter.mp hv).2]; norm_num
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]; ring
    have hrest_nn : 0 ≤ ∑ v ∈ (Finset.univ \ insert v₀ L), ((T.degree v : ℤ) - 2) := by
      refine Finset.sum_nonneg fun v hv ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hv
      have hv1 : T.degree v ≠ 1 := fun h1 ↦ hv.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩)
      have hvpos := hdeg_pos v; omega
    rw [hz_sum, hL_val] at hsplit; omega
  have hsq_ge : (4 : ℤ) ≤ ∑ v : V, ((T.degree v : ℤ) - 2) ^ 2 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ (insert v₀ L)), Finset.sum_insert hv₀_notL]
    have hL_val : ∑ v ∈ L, ((T.degree v : ℤ) - 2) ^ 2 = (L.card : ℤ) := by
      have ht : ∀ v ∈ L, ((T.degree v : ℤ) - 2) ^ 2 = 1 := fun v hv ↦ by
        rw [(Finset.mem_filter.mp hv).2]; norm_num
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hv₀_sq : (1 : ℤ) ≤ ((T.degree v₀ : ℤ) - 2) ^ 2 := by nlinarith
    have hrest_nn : 0 ≤ ∑ v ∈ (Finset.univ \ insert v₀ L), ((T.degree v : ℤ) - 2) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hsq_expand : ∑ v : V, ((T.degree v : ℤ) - 2) ^ 2 =
      ∑ v : V, (T.degree v : ℤ) ^ 2 - 4 * (Fintype.card V : ℤ) + 8 := by
    have ht : ∀ v : V, ((T.degree v : ℤ) - 2) ^ 2 =
        (T.degree v : ℤ) ^ 2 - 4 * (T.degree v : ℤ) + 4 := fun _ ↦ by ring
    simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_int]; ring
  rw [hsq_expand] at hsq_ge
  rw [sum_sq_degree_pathGraph (by omega : 2 ≤ Fintype.card V)]
  zify [show 6 ≤ 4 * Fintype.card V by omega]; omega

/-- For any finite tree `T` not isomorphic to `completeBipartiteGraph (Fin 1) (Fin (n - 1))`,
the degree-square sum of `T` is strictly smaller than that of the star. -/
theorem sum_sq_degree_tree_lt_star {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj]
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))).Adj]
    (hT : T.IsTree)
    (hnot_star : ¬ Nonempty (T ≃g completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1)))) :
    ∑ v : V, T.degree v ^ 2 <
      ∑ w : Fin 1 ⊕ Fin (Fintype.card V - 1),
        (completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))).degree w ^ 2 := by
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  have hne_max : ∀ c : V, T.degree c ≠ Fintype.card V - 1 := fun c hc ↦
    hnot_star (iso_star_of_degree_card_sub_one hT hc)
  have hle_sub2 : ∀ v : V, T.degree v ≤ Fintype.card V - 2 := fun v ↦ by
    have hlt := T.degree_lt_card_verts v; have hne := hne_max v; omega
  have hn2 : 2 ≤ Fintype.card V := by
    by_contra! hlt; obtain ⟨v⟩ := hT.connected.nonempty
    have hdeg0 : T.degree v = 0 := by have := T.degree_lt_card_verts v; omega
    exact hne_max v (by omega)
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg_pos : ∀ v : V, 1 ≤ T.degree v := fun v ↦
    hT.connected.preconnected.degree_pos_of_nontrivial v
  have hsum_int := sum_degrees_isTree_int hT
  have hn4 : 4 ≤ Fintype.card V := by
    have hle : ∑ v : V, T.degree v ≤ ∑ _v : V, (Fintype.card V - 2) :=
      Finset.sum_le_sum fun v _ ↦ hle_sub2 v
    have hsum_deg : ∑ v : V, T.degree v = 2 * (Fintype.card V - 1) := by
      have h := hT.card_edgeFinset; rw [T.sum_degrees_eq_twice_card_edges]; omega
    rw [hsum_deg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    by_contra! hlt; interval_cases Fintype.card V <;> omega
  have hnn : (0 : ℤ) ≤ ∑ v : V,
      (((Fintype.card V : ℤ) - 2 - T.degree v) * ((T.degree v : ℤ) - 1)) :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (by have := hle_sub2 v; omega)
      (by have := hdeg_pos v; omega)
  have hexp : ∑ v : V, (((Fintype.card V : ℤ) - 2 - T.degree v) * ((T.degree v : ℤ) - 1)) =
      ((Fintype.card V : ℤ) - 1) * ∑ v : V, (T.degree v : ℤ) -
        (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 2) - ∑ v : V, (T.degree v : ℤ) ^ 2 := by
    have ht : ∀ v : V, ((Fintype.card V : ℤ) - 2 - T.degree v) * ((T.degree v : ℤ) - 1) =
        ((Fintype.card V : ℤ) - 1) * T.degree v - ((Fintype.card V : ℤ) - 2) -
          (T.degree v : ℤ) ^ 2 := fun _ ↦ by ring
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]; ring
  rw [hexp, hsum_int] at hnn
  rw [(card_edgeFinset_and_sum_sq_completeBipartiteGraph 1 (Fintype.card V - 1)).2]
  zify [h1]; nlinarith

/-- First Zagreb index version of `sum_sq_degree_pathGraph_lt_tree`. -/
theorem firstZagrebIndex_pathGraph_lt_tree {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hnot_path : ¬ Nonempty (T ≃g pathGraph (Fintype.card V))) :
    (pathGraph (Fintype.card V)).firstZagrebIndex < T.firstZagrebIndex := by
  rw [← sum_sq_degree_eq_firstZagrebIndex (pathGraph (Fintype.card V)),
    ← sum_sq_degree_eq_firstZagrebIndex T]
  exact_mod_cast sum_sq_degree_pathGraph_lt_tree T hT hnot_path

/-- First Zagreb index version of `sum_sq_degree_tree_lt_star`. -/
theorem firstZagrebIndex_tree_lt_star {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))).Adj] (hT : T.IsTree)
    (hnot_star : ¬ Nonempty (T ≃g completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1)))) :
    T.firstZagrebIndex <
      (completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))).firstZagrebIndex := by
  rw [← sum_sq_degree_eq_firstZagrebIndex
      (completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))),
    ← sum_sq_degree_eq_firstZagrebIndex T]
  exact_mod_cast sum_sq_degree_tree_lt_star T hT hnot_star

/-- **Self-loop star formula with unlooped center**:
`w₄^{cl}((S_n)_S) = 2 * (n - 1)^2 + 5 * σ_B` when `.inl 0 ∉ S`. -/
theorem selfLoopClosedWalkCount_star_four_of_notMem {n : ℕ}
    (S : Finset (Fin 1 ⊕ Fin (n - 1))) (h0 : Sum.inl 0 ∉ S) :
    selfLoopClosedWalkCount (completeBipartiteGraph (Fin 1) (Fin (n - 1))) S 4 =
      2 * (n - 1) ^ 2 + 5 * (S.preimage Sum.inr Sum.inr_injective.injOn).card := by
  have hSA : (S.preimage Sum.inl Sum.inl_injective.injOn).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro a ha; rw [Subsingleton.elim a 0] at ha; exact h0 (by simpa using ha)
  rw [selfLoopClosedWalkCount_completeBipartiteGraph_four, hSA]; ring

/-- **Self-loop star formula with looped center (`1 ≤ n`)**:
`w₄^{cl}((S_n)_S) = 2 * (n - 1)^2 + 9 * σ_B + 4 * n - 3` when `.inl 0 ∈ S`. -/
theorem selfLoopClosedWalkCount_star_four_of_mem {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (Fin 1 ⊕ Fin (n - 1))) (h0 : Sum.inl 0 ∈ S) :
    selfLoopClosedWalkCount (completeBipartiteGraph (Fin 1) (Fin (n - 1))) S 4 =
      2 * (n - 1) ^ 2 + 9 * (S.preimage Sum.inr Sum.inr_injective.injOn).card + 4 * n - 3 := by
  have hSA : (S.preimage Sum.inl Sum.inl_injective.injOn).card = 1 := by
    rw [show S.preimage Sum.inl Sum.inl_injective.injOn = {0} from
      by ext a; rw [Subsingleton.elim a 0]; simp [h0], Finset.card_singleton]
  rw [selfLoopClosedWalkCount_completeBipartiteGraph_four, hSA]; omega

/-- **Loopless closed $4$-walk bounds for trees**:
`2 * (3 * n - 5) < w₄^{cl}(T) < 2 * (n - 1)^2`. -/
theorem selfLoopClosedWalkCount_tree_four_empty_bounds {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree)
    (hnot_path : ¬ Nonempty (T ≃g pathGraph (Fintype.card V)))
    (hnot_star : ¬ Nonempty (T ≃g completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1)))) :
    2 * (3 * Fintype.card V - 5) < selfLoopClosedWalkCount T ∅ 4 ∧
      selfLoopClosedWalkCount T ∅ 4 < 2 * (Fintype.card V - 1) ^ 2 := by
  classical
  have hlt1 := sum_sq_degree_pathGraph_lt_tree T hT hnot_path
  have hlt2 := sum_sq_degree_tree_lt_star T hT hnot_star
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  have hedge : #T.edgeFinset = Fintype.card V - 1 := by have h := hT.card_edgeFinset; omega
  have hmax : ∃ v₀ : V, 3 ≤ T.degree v₀ := by
    by_contra! hle
    exact hnot_path (hT.nonempty_iso_pathGraph_of_degree_le_two fun v ↦ by
      exact Nat.lt_succ_iff.mp (hle v))
  obtain ⟨v₀, hv₀⟩ := hmax
  have hn4 : 4 ≤ Fintype.card V := by have := T.degree_lt_card_verts v₀; omega
  rw [sum_sq_degree_pathGraph (by omega : 2 ≤ Fintype.card V)] at hlt1
  rw [(card_edgeFinset_and_sum_sq_completeBipartiteGraph 1 (Fintype.card V - 1)).2] at hlt2
  obtain ⟨_, _, _, hnc4, h4cl⟩ := loopTriangle_four_counts_zero_of_isAcyclic hT.isAcyclic ∅
  rw [selfLoopClosedWalkCount_four_empty T, hnc4, h4cl, hedge]
  have hle_e : Fintype.card V - 1 ≤ ∑ v : V, T.degree v ^ 2 :=
    hedge ▸ card_edgeFinset_le_sum_sq_degree T
  omega

end TreeInequalitiesAndStars

/-! ### 4. Cycle Self-Loop Graphs $(C_n)_S$ -/

section CycleGraphExample

/-- For `3 ≤ n`, `∑ v : Fin n, (cycleGraph n).degree v ^ 2 = 4 * n`. -/
theorem sum_sq_degree_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ∑ v : Fin n, (cycleGraph n).degree v ^ 2 = 4 * n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have ht : ∀ v : Fin (m + 3), (cycleGraph (m + 3)).degree v ^ 2 = 4 := fun v ↦ by
    rw [cycleGraph_degree_three_le]; norm_num
  simp [ht, mul_comm]

/-- For `3 ≤ n`, `#(cycleGraph n).edgeFinset = n`. -/
theorem card_edgeFinset_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    #(cycleGraph n).edgeFinset = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h; omega

private lemma cycleGraph_adj_iff_val {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} :
    (cycleGraph n).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val + 1 = n) ∨ (v.val = 0 ∧ u.val + 1 = n) := by
  rw [cycleGraph_adj']
  have hsub_val : ∀ a b : Fin n, (a - b).val = 1 ↔
      a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val + 1 = n) := fun a b ↦ by
    rcases le_or_gt b a with hle | hlt
    · rw [Fin.sub_val_of_le hle]; omega
    · rw [Fin.coe_sub_iff_lt.mpr hlt]; omega
  rw [hsub_val u v, hsub_val v u]; omega

private lemma cliqueFree_three_cycleGraph' {n : ℕ} (hn : 4 ≤ n) : (cycleGraph n).CliqueFree 3 := by
  intro s hs; obtain ⟨a, b, c, hab, hac, hbc, hseq⟩ := Finset.card_eq_three.mp hs.card_eq
  subst hseq
  have h1 := (cycleGraph_adj_iff_val (by omega)).mp (hs.isClique (by simp) (by simp) hab)
  have h2 := (cycleGraph_adj_iff_val (by omega)).mp (hs.isClique (by simp) (by simp) hac)
  have h3 := (cycleGraph_adj_iff_val (by omega)).mp (hs.isClique (by simp) (by simp) hbc)
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; omega

/-- Every cycle graph `cycleGraph n` has `fourCliqueCount = 0`. -/
@[simp]
theorem fourCliqueCount_cycleGraph (n : ℕ) : fourCliqueCount (cycleGraph n) = 0 := by
  rw [fourCliqueCount_def, Finset.card_eq_zero, cliqueFinset_eq_empty_iff]
  by_cases hn4 : 4 ≤ n
  · exact (cliqueFree_three_cycleGraph' hn4).mono (by decide : 3 ≤ 4)
  · intro s hs; have hle := Finset.card_le_univ s; rw [hs.card_eq, Fintype.card_fin] at hle; omega

/-- For `5 ≤ n`, `cycleGraph n` has `nonCliqueFourCycleCount = 0`. -/
theorem nonCliqueFourCycleCount_cycleGraph {n : ℕ} (hn : 5 ≤ n) :
    nonCliqueFourCycleCount (cycleGraph n) = 0 := by
  have h4 := (cycleGraph n).four_mul_cycleCount_four_eq_sum_choose_two
  have hpair : ∀ u v : Fin n, u ≠ v →
      #((cycleGraph n).neighborFinset u ∩ (cycleGraph n).neighborFinset v) ≤ 1 := by
    intro u v huv; rw [Finset.card_le_one]; intro x hx y hy
    rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hx hy
    have hux := (cycleGraph_adj_iff_val (by omega)).mp hx.1
    have hvx := (cycleGraph_adj_iff_val (by omega)).mp hx.2
    have huy := (cycleGraph_adj_iff_val (by omega)).mp hy.1
    have hvy := (cycleGraph_adj_iff_val (by omega)).mp hy.2
    have hu := u.isLt; have hv := v.isLt; have hx' := x.isLt; have hy' := y.isLt
    have huv' : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
    by_contra hxy; have hxy' : x.val ≠ y.val := fun h ↦ hxy (Fin.ext h)
    rcases hux with h | h | h | h <;> rcases huy with h' | h' | h' | h' <;> omega
  have hsum0 : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
      (#((cycleGraph n).neighborFinset u ∩ (cycleGraph n).neighborFinset v)).choose 2 = 0 :=
    Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v hv ↦
      Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (hpair u v (Finset.mem_erase.mp hv).1.symm)
        (by decide))
  rw [hsum0] at h4
  have hc4 : (cycleGraph n).cycleCount 4 = 0 := by omega
  have hdecomp := cycleCount_four_eq_nonCliqueFourCycleCount_add_three_mul_fourCliqueCount
    (cycleGraph n)
  rw [hc4, fourCliqueCount_cycleGraph] at hdecomp; omega

/-- **Cut-degree sum on `(C_n)_S` (`3 ≤ n`)**:
`∑_{v ∈ S} n₁(v) = 2 * (n_{P'_k} + σ_{na})`. -/
theorem sum_loopCrossDeg_cycleGraph {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    ∑ v ∈ S, loopCrossDeg (cycleGraph n) S v =
      2 * (loopPathComponentCount (cycleGraph n) S + isolatedLoopCount (cycleGraph n) S) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact sum_loopCrossDeg_eq_two_mul_components_of_degree_eq_two (cycleGraph (m + 3)) S fun _ _ ↦
    cycleGraph_degree_three_le

private lemma selfLoopClosedWalkCount_cycleGraph_four_of_four_le {n : ℕ} (hn : 4 ≤ n)
    (S : Finset (Fin n)) :
    selfLoopClosedWalkCount (cycleGraph n) S 4 =
      6 * n + 13 * S.card + 8 * nonCliqueFourCycleCount (cycleGraph n) -
        4 * (loopPathComponentCount (cycleGraph n) S + isolatedLoopCount (cycleGraph n) S) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hdeg : ∑ v ∈ S, (cycleGraph (m + 4)).degree v = 2 * S.card := by
    have ht : ∀ v ∈ S, (cycleGraph (m + 4)).degree v = 2 := fun _ _ ↦ cycleGraph_degree_three_le
    rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcf := cliqueFree_three_cycleGraph' hn
  have hcross := sum_loopCrossDeg_cycleGraph (by omega : 3 ≤ m + 4) S
  have hle_cross : 2 * (loopPathComponentCount (cycleGraph (m + 4)) S +
      isolatedLoopCount (cycleGraph (m + 4)) S) ≤ 2 * S.card := by
    rw [← hcross]; have h := sum_loopCrossDeg_mem_le_sum_degree (cycleGraph (m + 4)) S; omega
  have h4 := selfLoopClosedWalkCount_four (cycleGraph (m + 4)) S
  rw [sum_sq_degree_cycleGraph (by omega), card_edgeFinset_cycleGraph (by omega), hdeg, hcross,
    loopTriangleCount_eq_zero_of_cliqueFree_three hcf S 1,
    loopTriangleCount_eq_zero_of_cliqueFree_three hcf S 2,
    loopTriangleCount_eq_zero_of_cliqueFree_three hcf S 3, fourCliqueCount_cycleGraph] at h4
  omega

/-- **Closed $4$-walk count on `(C_n)_S` for `5 ≤ n`**:
`w₄^{cl}((C_n)_S) = 6 * n + 13 * |S| - 4 * (n_{P'_k} + σ_{na})`. -/
theorem selfLoopClosedWalkCount_cycleGraph_four_of_five_le {n : ℕ} (hn : 5 ≤ n)
    (S : Finset (Fin n)) :
    selfLoopClosedWalkCount (cycleGraph n) S 4 =
      6 * n + 13 * S.card -
        4 * (loopPathComponentCount (cycleGraph n) S + isolatedLoopCount (cycleGraph n) S) := by
  rw [selfLoopClosedWalkCount_cycleGraph_four_of_four_le (by omega) S,
    nonCliqueFourCycleCount_cycleGraph hn, mul_zero, add_zero]

/-- **Closed $4$-walk count on `(C_4)_S`**:
`w₄^{cl}((C_4)_S) = 32 + 13 * |S| - 4 * (n_{P'_k} + σ_{na})`. -/
theorem selfLoopClosedWalkCount_cycleGraph_four_eq_four (S : Finset (Fin 4)) :
    selfLoopClosedWalkCount (cycleGraph 4) S 4 =
      32 + 13 * S.card -
        4 * (loopPathComponentCount (cycleGraph 4) S + isolatedLoopCount (cycleGraph 4) S) := by
  rw [selfLoopClosedWalkCount_cycleGraph_four_of_four_le (le_refl 4) S,
    fourCliqueCount_and_nonCliqueFourCycleCount_cycleGraph_four.2]; omega

private lemma cycleGraph_three_summary (S : Finset (Fin 3)) (hpos : 1 ≤ S.card) :
    loopTriangleCount (cycleGraph 3) S S.card = 1 ∧
      isolatedLoopCount (cycleGraph 3) S = (if S.card = 1 then 1 else 0) ∧
      2 * (loopPathComponentCount (cycleGraph 3) S + isolatedLoopCount (cycleGraph 3) S) =
        S.card * (3 - S.card) ∧
      selfLoopClosedWalkCount (cycleGraph 3) S 4 =
        S.card + 18 + (12 * S.card - 2 * (S.card * (3 - S.card))) + 8 * S.card := by
  have hle3 : S.card ≤ 3 := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hcl : (cycleGraph 3).cliqueFinset 3 = {Finset.univ} := by
    ext s; rw [mem_cliqueFinset_iff, Finset.mem_singleton]
    refine ⟨fun hs ↦ Finset.eq_univ_of_card s (by simpa using hs.card_eq), ?_⟩
    rintro rfl; rw [cycleGraph_three_eq_top]; exact ⟨fun _ _ _ _ h ↦ h, by simp⟩
  have htri : ∀ r, loopTriangleCount (cycleGraph 3) S r = if S.card = r then 1 else 0 :=
    fun r ↦ by rw [loopTriangleCount_def, hcl, Finset.filter_singleton]; split_ifs <;> simp_all
  have hsame : ∀ v ∈ S, loopSameDeg (cycleGraph 3) S v = S.card - 1 := fun v hv ↦ by
    rw [loopSameDeg_of_mem hv]
    have hset : {w ∈ (cycleGraph 3).neighborFinset v | w ∈ S} = S.erase v := by
      ext w; rw [Finset.mem_filter, mem_neighborFinset, Finset.mem_erase, cycleGraph_three_eq_top,
        top_adj]
      exact ⟨fun ⟨hvw, hw⟩ ↦ ⟨hvw.symm, hw⟩, fun ⟨hwv, hw⟩ ↦ ⟨hwv.symm, hw⟩⟩
    rw [hset, Finset.card_erase_of_mem hv]
  have hiso : isolatedLoopCount (cycleGraph 3) S = if S.card = 1 then 1 else 0 := by
    rw [isolatedLoopCount_eq_card_filter_loopSameDeg_eq_zero]; split_ifs with h1
    · rw [show S.filter (fun v ↦ loopSameDeg (cycleGraph 3) S v = 0) = S from by
        ext v; rw [Finset.mem_filter, and_iff_left_iff_imp]; intro hv; rw [hsame v hv, h1], h1]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro v hv; rw [hsame v hv]; omega
  have hcross_val : ∑ v ∈ S, loopCrossDeg (cycleGraph 3) S v = S.card * (3 - S.card) := by
    have ht : ∀ v ∈ S, loopCrossDeg (cycleGraph 3) S v = 3 - S.card := fun v hv ↦ by
      have h := loopCrossDeg_add_loopSameDeg_eq_degree (G := cycleGraph 3) hv
      rw [cycleGraph_degree_three_le, hsame v hv] at h; omega
    rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul]
  have hnc4 : nonCliqueFourCycleCount (cycleGraph 3) = 0 := by
    rw [nonCliqueFourCycleCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro γ hγ; exfalso; have hle := γ.length_le_card
    rw [(mem_cyclesOfLength _ 4 γ).mp hγ, Fintype.card_fin] at hle; omega
  have hdeg : ∑ v ∈ S, (cycleGraph 3).degree v = 2 * S.card := by
    have ht : ∀ v ∈ S, (cycleGraph 3).degree v = 2 := fun _ _ ↦ cycleGraph_degree_three_le
    rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul, mul_comm]
  have h4 := selfLoopClosedWalkCount_four (cycleGraph 3) S
  rw [sum_sq_degree_cycleGraph (le_refl 3), card_edgeFinset_cycleGraph (le_refl 3), hdeg,
    hcross_val, htri 1, htri 2, htri 3, hnc4, fourCliqueCount_cycleGraph] at h4
  have htri_sum : (if S.card = 1 then 1 else 0) + 2 * (if S.card = 2 then 1 else 0) +
      3 * (if S.card = 3 then 1 else 0) = S.card := by interval_cases h : S.card <;> decide
  rw [htri_sum] at h4
  exact ⟨by simp [htri], hiso, (sum_loopCrossDeg_cycleGraph (le_refl 3) S).symm.trans hcross_val,
    by omega⟩

/-- **Closed $4$-walk count on `(C_3)_S` with `|S| = 1`**: `w₄^{cl}((C_3)_S) = 35`. -/
theorem selfLoopClosedWalkCount_cycleGraph_three_card_one (S : Finset (Fin 3)) (hS : S.card = 1) :
    loopPathComponentCount (cycleGraph 3) S = 0 ∧ isolatedLoopCount (cycleGraph 3) S = 1 ∧
      loopTriangleCount (cycleGraph 3) S 1 = 1 ∧
      selfLoopClosedWalkCount (cycleGraph 3) S 4 = 35 := by
  have h := cycleGraph_three_summary S (by omega); simp only [hS] at h; norm_num at h; omega

/-- **Closed $4$-walk count on `(C_3)_S` with `|S| = 2`**: `w₄^{cl}((C_3)_S) = 56`. -/
theorem selfLoopClosedWalkCount_cycleGraph_three_card_two (S : Finset (Fin 3)) (hS : S.card = 2) :
    loopPathComponentCount (cycleGraph 3) S = 1 ∧ isolatedLoopCount (cycleGraph 3) S = 0 ∧
      loopTriangleCount (cycleGraph 3) S 2 = 1 ∧
      selfLoopClosedWalkCount (cycleGraph 3) S 4 = 56 := by
  have h := cycleGraph_three_summary S (by omega); simp only [hS] at h; norm_num at h; omega

/-- **Closed $4$-walk count on `(C_3)_S` with `|S| = 3` (`S = univ`)**:
`w₄^{cl}((C_3)_S) = 81`. -/
theorem selfLoopClosedWalkCount_cycleGraph_three_card_three (S : Finset (Fin 3))
    (hS : S.card = 3) :
    loopPathComponentCount (cycleGraph 3) S = 0 ∧ isolatedLoopCount (cycleGraph 3) S = 0 ∧
      loopTriangleCount (cycleGraph 3) S 3 = 1 ∧
      selfLoopClosedWalkCount (cycleGraph 3) S 4 = 81 := by
  have h := cycleGraph_three_summary S (by omega); simp only [hS] at h; norm_num at h; omega

end CycleGraphExample

end Papers.arxiv_2509_17035
