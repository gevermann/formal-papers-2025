module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel Detherage, "Curvature of basis
   exchange walks", arXiv:2509.18510, https://arxiv.org/abs/2509.18510. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_18510.LowerBound
public import PaperLib.Combinatorics.SimpleGraph.BlockGraph.Cactus
public import PaperLib.Combinatorics.Graph.CycleMatroid

import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Positive Ollivier–Ricci Curvature for Disjoint-Circuit and Disjoint-Cycle Graphic Matroids

This module formalizes Section 4.4, Lemma 4.6 of Isabel Detherage,
*"Curvature of basis exchange walks"* (`arXiv:2509.18510`) under standard Lean axioms, at three
levels of generality:

1. **General pairwise-disjoint-circuit matroids**: for any finite positive-rank matroid `M` whose
   distinct circuits are pairwise disjoint, any adjacent bases `S ~ T` share a unique common
   fundamental circuit `C₁ = M.fundCircuit t S.val = M.fundCircuit s T.val`, every
   `u ∈ exchangeJ M S T` satisfies `M.upNeighbors S.val u = {u, t}`,
   `M.upNeighbors T.val u = {u, s}`, and `M.upNeighbors S.val u ∩ M.upNeighbors T.val u = {u}`,
   yielding `((1 / (M.rank : ℝ) : ℝ) : WithTop ℝ) ≤ ollivierRicci`
   (`ollivierRicci_ge_inv_rank_of_pairwise_disjoint_isCircuit`) and `0 < ollivierRicci`
   (`ollivierRicci_pos_of_pairwise_disjoint_isCircuit`).
2. **Simple graphic matroids**: `graphicMatroid_isCircuit_iff_isCycle` characterizes circuits of
   `G.graphicMatroid` as edge sets of simple cycles in `G`, yielding positive curvature for finite
   positive-rank simple graphs with edge-disjoint cycles
   (`ollivierRicci_graphicMatroid_of_edgeDisjoint_cycles_ge` and `_pos`) and for finite
   positive-rank cactus graphs (`ollivierRicci_graphicMatroid_isCactus_ge` and `_pos`).
3. **Multigraph cycle matroids**: via `Graph.cycleMatroid_isCircuit_iff`, positive curvature holds
   for finite positive-rank multigraphs with edge-disjoint cycles
   (`ollivierRicci_cycleMatroid_of_edgeDisjoint_cycles_ge` and `_pos`).

## Source correspondence

In `arXiv:2509.18510`, Section 4.4 (Graphic matroids, Lemma 4.6):
- General disjoint-circuit basis-exchange bound: `mem_upNeighbors_iff_mem_fundCircuit`,
  `isCircuit_sdiff_isBase_eq_singleton`,
  `ollivierRicci_ge_inv_rank_of_pairwise_disjoint_isCircuit`,
  `ollivierRicci_pos_of_pairwise_disjoint_isCircuit`.
- Simple graphic matroids & cactus specialization: `graphicMatroid_isCircuit_iff_isCycle`,
  `ollivierRicci_graphicMatroid_of_edgeDisjoint_cycles_ge`,
  `ollivierRicci_graphicMatroid_of_edgeDisjoint_cycles_pos`,
  `ollivierRicci_graphicMatroid_isCactus_ge`, `ollivierRicci_graphicMatroid_isCactus_pos`.
- Multigraph cycle matroids: `ollivierRicci_cycleMatroid_of_edgeDisjoint_cycles_ge`,
  `ollivierRicci_cycleMatroid_of_edgeDisjoint_cycles_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_18510

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Graph

section DisjointCircuitMatroid

variable {α : Type*}

/-- Up-neighborhood membership outside a base `B` is characterized by ground membership and
membership in the fundamental circuit: for `u ∈ B` and `x ∉ B`,
`x ∈ M.upNeighbors B u ↔ x ∈ M.E ∧ u ∈ M.fundCircuit x B`. -/
theorem mem_upNeighbors_iff_mem_fundCircuit {M : Matroid α} {B : Set α}
    (hB : M.IsBase B) {u x : α} (hu : u ∈ B) (hxB : x ∉ B) :
    x ∈ M.upNeighbors B u ↔ x ∈ M.E ∧ u ∈ M.fundCircuit x B := by
  have hxne : x ≠ u := fun h ↦ hxB (h ▸ hu)
  have hins : insert x B \ {u} = insert x (B \ {u}) :=
    (Set.insert_sdiff_singleton_comm hxne B).symm
  refine ⟨fun hxN ↦ ?_, fun ⟨hxE, huC⟩ ↦ ?_⟩
  · have hBx : M.IsBase (insert x (B \ {u})) := (Matroid.mem_upNeighbors_iff M B u x).mp hxN
    have hxE : x ∈ M.E := hBx.subset_ground (Set.mem_insert x _)
    have hxcl : x ∈ M.closure B := by rw [hB.closure_eq]; exact hxE
    refine ⟨hxE, (hB.indep.mem_fundCircuit_iff hxcl hxB).mpr ?_⟩
    rw [hins]
    exact hBx.indep
  · have hxcl : x ∈ M.closure B := by rw [hB.closure_eq]; exact hxE
    have hI : M.Indep (insert x B \ {u}) :=
      (hB.indep.mem_fundCircuit_iff hxcl hxB).mp huC
    rw [hins] at hI
    exact (Matroid.mem_upNeighbors_iff M B u x).mpr (hB.exchange_isBase_of_indep hxB hI)

/-- In a matroid whose distinct circuits are pairwise disjoint, every circuit `C` meets the
complement of any base `B` in a single element `x`, and `C = M.fundCircuit x B`. -/
theorem isCircuit_sdiff_isBase_eq_singleton {M : Matroid α}
    (hdisj : ∀ ⦃C₁ C₂ : Set α⦄, M.IsCircuit C₁ → M.IsCircuit C₂ → C₁ ≠ C₂ → Disjoint C₁ C₂)
    {B C : Set α} (hB : M.IsBase B) (hC : M.IsCircuit C) :
    ∃ x ∈ C, x ∉ B ∧ C \ B = {x} ∧ C = M.fundCircuit x B := by
  have hnotSub : ¬ C ⊆ B := fun hsub ↦ hC.not_indep (hB.indep.subset hsub)
  obtain ⟨x, hxC, hxB⟩ := Set.not_subset.mp hnotSub
  have hxE : x ∈ M.E := hC.subset_ground hxC
  have hFC : M.IsCircuit (M.fundCircuit x B) := hB.fundCircuit_isCircuit hxE hxB
  have hnd : ¬ Disjoint C (M.fundCircuit x B) :=
    Set.not_disjoint_iff.mpr ⟨x, hxC, M.mem_fundCircuit x B⟩
  have heq : C = M.fundCircuit x B := by_contra fun hne ↦ hnd (hdisj hC hFC hne)
  refine ⟨x, hxC, hxB, ?_, heq⟩
  ext y
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hyC, hyB⟩ ↦ ?_, ?_⟩
  · rw [heq] at hyC
    exact (M.fundCircuit_subset_insert x B hyC).elim id fun hy ↦ (hyB hy).elim
  · rintro rfl
    exact ⟨hxC, hxB⟩

private lemma upNeighbors_eq_pair_of_mem_fundCircuit {M : Matroid α}
    (hdisj : ∀ ⦃C₁ C₂ : Set α⦄, M.IsCircuit C₁ → M.IsCircuit C₂ → C₁ ≠ C₂ → Disjoint C₁ C₂)
    {B : Set α} (hB : M.IsBase B) {u t : α} (hu : u ∈ B) (htB : t ∉ B) (htE : t ∈ M.E)
    (huC : u ∈ M.fundCircuit t B) :
    M.upNeighbors B u = {u, t} := by
  have hCt : M.IsCircuit (M.fundCircuit t B) := hB.fundCircuit_isCircuit htE htB
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · by_cases hxB : x ∈ B
    · have hdj := Set.disjoint_left.mp (Matroid.disjoint_upNeighbors_sdiff hB hu) hx
      exact Or.inl (by_contra fun hxu ↦ hdj ⟨hxB, hxu⟩)
    · obtain ⟨hxE, huCx⟩ := (mem_upNeighbors_iff_mem_fundCircuit hB hu hxB).mp hx
      have hCx : M.IsCircuit (M.fundCircuit x B) := hB.fundCircuit_isCircuit hxE hxB
      have hnd : ¬ Disjoint (M.fundCircuit x B) (M.fundCircuit t B) :=
        Set.not_disjoint_iff.mpr ⟨u, huCx, huC⟩
      have heq : M.fundCircuit x B = M.fundCircuit t B :=
        by_contra fun hne ↦ hnd (hdisj hCx hCt hne)
      have hxCt : x ∈ M.fundCircuit t B := heq ▸ M.mem_fundCircuit x B
      exact Or.inr ((M.fundCircuit_subset_insert t B hxCt).elim id fun hxB' ↦ (hxB hxB').elim)
  · rintro (rfl | rfl)
    · exact Matroid.mem_upNeighbors_self hB hu
    · exact (mem_upNeighbors_iff_mem_fundCircuit hB hu htB).mpr ⟨htE, huC⟩

private lemma fundCircuit_swap_eq {M : Matroid α} {S T : M.BasisSet} {s t : α}
    (hsS : s ∈ S.val) (htT : t ∈ T.val) (htS : t ∉ S.val) (hst : S.val \ {s} = T.val \ {t}) :
    M.fundCircuit t S.val = M.fundCircuit s T.val := by
  have hCt : M.IsCircuit (M.fundCircuit t S.val) :=
    S.isBase.fundCircuit_isCircuit (T.subset_ground htT) htS
  have hins : insert t S.val = insert s T.val := by
    ext x
    simp only [Set.mem_insert_iff]
    refine ⟨?_, ?_⟩
    · rintro (rfl | hxS)
      · exact Or.inr htT
      · by_cases hxs : x = s
        · exact Or.inl hxs
        · have hxT : x ∈ T.val \ {t} := hst ▸ ⟨hxS, hxs⟩
          exact Or.inr hxT.1
    · rintro (rfl | hxT)
      · exact Or.inr hsS
      · by_cases hxt : x = t
        · exact Or.inl hxt
        · have hxS : x ∈ S.val \ {s} := hst.symm ▸ ⟨hxT, hxt⟩
          exact Or.inr hxS.1
  exact hCt.eq_fundCircuit_of_subset T.isBase.indep
    ((M.fundCircuit_subset_insert t S.val).trans hins.subset)

/-- **Lemma 4.6 (General disjoint-circuit matroid lower bound)**: if `M` is a finite matroid of
positive rank `k > 0` whose distinct circuits are pairwise disjoint, then the Ollivier–Ricci
curvature of its basis exchange walk satisfies `κ ≥ 1 / k`. -/
theorem ollivierRicci_ge_inv_rank_of_pairwise_disjoint_isCircuit (M : Matroid α) [M.Finite]
    (hrk : 0 < M.rank)
    (hdisj : ∀ ⦃C₁ C₂ : Set α⦄, M.IsCircuit C₁ → M.IsCircuit C₂ → C₁ ≠ C₂ → Disjoint C₁ C₂) :
    ((1 / (M.rank : ℝ) : ℝ) : WithTop ℝ) ≤
      ProbabilityTheory.Kernel.ollivierRicci
        (Matroid.BasisSet.basisExchangeGraph M) (M.basisExchangeWalk hrk) := by
  refine coe_le_ollivierRicci_of_forall_adj_jsum M hrk _ fun S T hadj ↦ ?_
  obtain ⟨s, t, hsS, hsT, htT, htS, hst_ne, _, ht, hst⟩ :=
    Matroid.BasisSet.exists_sdiff_eq_of_basisExchangeGraph_adj hadj
  have hC_swap : M.fundCircuit t S.val = M.fundCircuit s T.val :=
    fundCircuit_swap_eq hsS htT htS hst
  have hterm : ∀ u ∈ exchangeJFinset M S T,
      (2 + ((M.upNeighbors S.val u ∩ M.upNeighbors T.val u).ncard : ℝ)) /
        max ((M.upNeighbors S.val u).ncard : ℝ) ((M.upNeighbors T.val u).ncard : ℝ) =
        3 / 2 := by
    intro u hu
    obtain ⟨hu_inter, htN⟩ := (mem_exchangeJ_of_sdiff ht).mp (mem_exchangeJFinset.mp hu)
    have huC : u ∈ M.fundCircuit t S.val :=
      ((mem_upNeighbors_iff_mem_fundCircuit S.isBase hu_inter.1 htS).mp htN).2
    have hNS : M.upNeighbors S.val u = {u, t} :=
      upNeighbors_eq_pair_of_mem_fundCircuit hdisj S.isBase hu_inter.1 htS
        (T.subset_ground htT) huC
    have hNT : M.upNeighbors T.val u = {u, s} :=
      upNeighbors_eq_pair_of_mem_fundCircuit hdisj T.isBase hu_inter.2 hsT
        (S.subset_ground hsS) (hC_swap ▸ huC)
    have hut : u ≠ t := fun h ↦ htS (h ▸ hu_inter.1)
    have hus : u ≠ s := fun h ↦ hsT (h ▸ hu_inter.2)
    have hcS : (M.upNeighbors S.val u).ncard = 2 := by rw [hNS, Set.ncard_pair hut]
    have hcT : (M.upNeighbors T.val u).ncard = 2 := by rw [hNT, Set.ncard_pair hus]
    have hInter : M.upNeighbors S.val u ∩ M.upNeighbors T.val u = {u} := by
      rw [hNS, hNT]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨Or.inl rfl, Or.inl rfl⟩⟩
      rcases hx1 with rfl | rfl
      · rfl
      · rcases hx2 with h | h
        · exact h
        · exact (hst_ne h.symm).elim
    have hcInter : (M.upNeighbors S.val u ∩ M.upNeighbors T.val u).ncard = 1 := by
      rw [hInter, Set.ncard_singleton]
    rw [hcS, hcT, hcInter]
    norm_num
  have hsum : ∑ u ∈ exchangeJFinset M S T,
      (2 + ((M.upNeighbors S.val u ∩ M.upNeighbors T.val u).ncard : ℝ)) /
        max ((M.upNeighbors S.val u).ncard : ℝ) ((M.upNeighbors T.val u).ncard : ℝ) =
      ((exchangeJ M S T).ncard : ℝ) * (3 / 2) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_exchangeJFinset]
  rw [hsum]
  have hk_pos : (0 : ℝ) < M.rank := Nat.cast_pos.mpr hrk
  have hnonneg : (0 : ℝ) ≤ ((exchangeJ M S T).ncard : ℝ) / (2 * (M.rank : ℝ)) := by positivity
  linarith [show -((exchangeJ M S T).ncard : ℝ) / (M.rank : ℝ) + 1 / (M.rank : ℝ) +
      1 / (M.rank : ℝ) * (((exchangeJ M S T).ncard : ℝ) * (3 / 2)) =
    1 / (M.rank : ℝ) + ((exchangeJ M S T).ncard : ℝ) / (2 * (M.rank : ℝ)) by ring]

/-- **Lemma 4.6 (General disjoint-circuit positivity)**: if `M` is a finite matroid of positive
rank whose distinct circuits are pairwise disjoint, then the basis exchange walk has strictly
positive Ollivier–Ricci curvature (`0 < κ`). -/
theorem ollivierRicci_pos_of_pairwise_disjoint_isCircuit (M : Matroid α) [M.Finite]
    (hrk : 0 < M.rank)
    (hdisj : ∀ ⦃C₁ C₂ : Set α⦄, M.IsCircuit C₁ → M.IsCircuit C₂ → C₁ ≠ C₂ → Disjoint C₁ C₂) :
    0 < ProbabilityTheory.Kernel.ollivierRicci
      (Matroid.BasisSet.basisExchangeGraph M) (M.basisExchangeWalk hrk) := by
  have hk_pos : (0 : ℝ) < M.rank := Nat.cast_pos.mpr hrk
  have hpos : (0 : WithTop ℝ) < ((1 / (M.rank : ℝ) : ℝ) : WithTop ℝ) :=
    WithTop.coe_pos.mpr (by positivity)
  exact lt_of_lt_of_le hpos (ollivierRicci_ge_inv_rank_of_pairwise_disjoint_isCircuit M hrk hdisj)

end DisjointCircuitMatroid

section SimpleGraphGraphicMatroid

variable {V : Type*}

private lemma isCircuit_edges_of_isCycle {G : SimpleGraph V} {u : V} {p : G.Walk u u}
    (hp : p.IsCycle) :
    G.graphicMatroid.IsCircuit {e | e ∈ p.edges} := by
  classical
  let Cp : Set (Sym2 V) := {e | e ∈ p.edges}
  have hCpG : Cp ⊆ G.edgeSet := fun _ he ↦ p.edges_subset_edgeSet he
  have hFromEdge : ∀ d ∈ p.edges, d ∈ (SimpleGraph.fromEdgeSet Cp).edgeSet := fun d hd ↦ by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨hd, G.not_isDiag_of_mem_edgeSet (hCpG hd)⟩
  rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
  refine ⟨⟨fun hI ↦ ?_, hCpG⟩, fun e he ↦ ?_⟩
  · have hAcyc := (G.graphicMatroid_indep_iff.mp hI).2
    exact hAcyc (p.transfer (SimpleGraph.fromEdgeSet Cp) hFromEdge)
      ((SimpleGraph.Walk.isCycle_transfer (p := p) hFromEdge).mpr hp)
  · refine G.graphicMatroid_indep_iff.mpr ⟨Set.sdiff_subset.trans hCpG, ?_⟩
    induction e using Sym2.ind with | _ x y =>
    have hadj_sub : p.toSubgraph.Adj x y :=
      SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he
    have hx_supp : x ∈ p.support := SimpleGraph.Walk.mem_support_of_adj_toSubgraph hadj_sub
    let p₁ : G.Walk x x := p.rotate x hx_supp
    have hp₁ : p₁.IsCycle := hp.rotate hx_supp
    have hsub₁ : p₁.toSubgraph = p.toSubgraph := SimpleGraph.Walk.toSubgraph_rotate p hx_supp
    have hy_nb : y ∈ p₁.toSubgraph.neighborSet x := hsub₁.symm ▸ hadj_sub
    rw [hp₁.neighborSet_toSubgraph_endpoint] at hy_nb
    have hex_p₂ : ∃ p₂ : G.Walk x x, p₂.IsCycle ∧ p₂.snd = y ∧ p₂.toSubgraph = p.toSubgraph := by
      rcases hy_nb with rfl | rfl
      · exact ⟨p₁, hp₁, rfl, hsub₁⟩
      · refine ⟨p₁.reverse, hp₁.reverse, ?_, ?_⟩
        · rw [SimpleGraph.Walk.penultimate, ← SimpleGraph.Walk.getVert_reverse]
        · rw [SimpleGraph.Walk.toSubgraph_reverse, hsub₁]
    obtain ⟨p₂, hp₂, hsnd, hsub₂⟩ := hex_p₂
    cases p₂ with
    | nil => exact (SimpleGraph.Walk.not_isCycle_nil hp₂).elim
    | @cons _ y' _ hxy' t =>
      simp only [SimpleGraph.Walk.snd_cons] at hsnd
      subst hsnd
      have hnd : (s(x, y') :: t.edges).Nodup := hp₂.isTrail.edges_nodup
      have he_not_t : s(x, y') ∉ t.edges := (List.nodup_cons.mp hnd).1
      have hp₂_edges : ∀ d, d ∈ (SimpleGraph.Walk.cons hxy' t).edges ↔ d ∈ Cp := fun d ↦ by
        rw [← SimpleGraph.Walk.mem_edges_toSubgraph, hsub₂,
          SimpleGraph.Walk.mem_edges_toSubgraph]
        rfl
      have ht_edges : ∀ d ∈ t.edges, d ∈ (SimpleGraph.fromEdgeSet (Cp \ {s(x, y')})).edgeSet :=
        fun d hd ↦ by
          rw [SimpleGraph.edgeSet_fromEdgeSet]
          refine ⟨⟨(hp₂_edges d).mp (List.mem_cons_of_mem _ hd), fun hdeq ↦ he_not_t (hdeq ▸ hd)⟩,
            G.not_isDiag_of_mem_edgeSet (t.edges_subset_edgeSet hd)⟩
      let S : Set V := {z | z ∈ p.support}
      let H : SimpleGraph S := (SimpleGraph.fromEdgeSet (Cp \ {s(x, y')})).induce S
      have ht_supp : ∀ z, z ∈ t.support ↔ z ∈ S := fun z ↦ by
        have h1 : z ∈ (SimpleGraph.Walk.cons hxy' t).support ↔ z ∈ S := by
          rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hsub₂,
            SimpleGraph.Walk.mem_verts_toSubgraph]
          rfl
        rw [← h1, SimpleGraph.Walk.support_cons, List.mem_cons]
        exact ⟨Or.inr, fun h ↦ h.elim (fun hzx ↦ hzx ▸ t.end_mem_support) id⟩
      let t' : (SimpleGraph.fromEdgeSet (Cp \ {s(x, y')})).Walk y' x :=
        t.transfer (SimpleGraph.fromEdgeSet (Cp \ {s(x, y')})) ht_edges
      have ht'_supp : t'.support = t.support := SimpleGraph.Walk.support_transfer t ht_edges
      let t_H : H.Walk ⟨y', (ht_supp y').mp t.start_mem_support⟩
          ⟨x, (ht_supp x).mp t.end_mem_support⟩ :=
        t'.induce S fun z hz ↦ (ht_supp z).mp (ht'_supp ▸ hz)
      have : Nonempty S := ⟨⟨x, (ht_supp x).mp t.end_mem_support⟩⟩
      have hH_conn : H.Connected := by
        refine SimpleGraph.Connected.mk (fun u v ↦ ?_)
        have hu_mem : u ∈ t_H.support := by
          rw [SimpleGraph.Walk.support_induce, List.mem_attachWith]
          exact ht'_supp ▸ (ht_supp u.1).mpr u.2
        have hv_mem : v ∈ t_H.support := by
          rw [SimpleGraph.Walk.support_induce, List.mem_attachWith]
          exact ht'_supp ▸ (ht_supp v.1).mpr v.2
        exact (t_H.takeUntil u hu_mem).reachable.symm.trans (t_H.takeUntil v hv_mem).reachable
      have hS_fin : S.Finite := by
        simpa only [S] using (p.support.toFinset.finite_toSet.subset fun z hz ↦ by simpa using hz)
      have : Finite S := hS_fin.to_subtype
      have hS_card : Nat.card S = p.length := by
        rw [Nat.card_coe_set_eq]
        exact PaperLib.SimpleGraph.Walk.IsCycle.ncard_support_eq_length hp
      have hCp_fin : Cp.Finite := by
        simpa only [Cp] using (p.edges.toFinset.finite_toSet.subset fun d hd ↦ by simpa using hd)
      have hCp_card : Cp.ncard = p.length := by
        have hset : Cp = (p.edges.toFinset : Set (Sym2 V)) := by ext d; simp [Cp]
        rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.isTrail.edges_nodup,
          SimpleGraph.Walk.length_edges]
      have hCpe_card : (Cp \ {s(x, y')}).ncard + 1 = p.length := by
        rw [Set.ncard_sdiff_singleton_add_one he hCp_fin, hCp_card]
      have hH_edges_le : Nat.card H.edgeSet ≤ (Cp \ {s(x, y')}).ncard := by
        rw [Nat.card_coe_set_eq]
        refine Set.ncard_le_ncard_of_injOn (Sym2.map Subtype.val) ?_ ?_ hCp_fin.sdiff
        · intro f hf
          induction f using Sym2.ind with | _ a b =>
          rw [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj] at hf
          exact hf.1
        · intro a _ b _ hab
          exact Sym2.map.injective Subtype.val_injective hab
      have hH_le_card := hH_conn.card_vert_le_card_edgeSet_add_one
      have h3 : 3 ≤ p.length := hp.three_le_length
      have hH_tree : H.IsTree :=
        SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hH_conn, by omega⟩
      intro w c hc
      have hcS : ∀ z ∈ c.support, z ∈ S := fun z hz ↦ by
        obtain ⟨i, rfl, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
        have hlen : 3 ≤ c.length := hc.three_le_length
        have hadj_c : c.toSubgraph.Adj (c.getVert i)
            (c.getVert (if i < c.length then i + 1 else 1)) := by
          split_ifs with hlt
          · exact c.toSubgraph_adj_getVert hlt
          · have hi_eq : i = c.length := by omega
            have h0 : c.getVert i = c.getVert 0 := by
              rw [hi_eq, c.getVert_length, c.getVert_zero]
            rw [h0]
            exact c.toSubgraph_adj_getVert (by omega)
        have hedge_c : s(c.getVert i, c.getVert (if i < c.length then i + 1 else 1)) ∈ c.edges :=
          SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hadj_c
        have hedge_Cp : s(c.getVert i, c.getVert (if i < c.length then i + 1 else 1)) ∈ Cp := by
          have hsub := c.edges_subset_edgeSet hedge_c
          rw [SimpleGraph.edgeSet_fromEdgeSet] at hsub
          exact hsub.1.1
        exact SimpleGraph.Walk.mem_support_of_mem_edges hedge_Cp (Sym2.mem_mk_left _ _)
      have hmap : ((c.induce S hcS).map (SimpleGraph.Embedding.induce S).toHom) = c :=
        SimpleGraph.Walk.map_induce c hcS
      exact hH_tree.isAcyclic (c.induce S hcS) (SimpleGraph.Walk.IsCycle.of_map (hmap.symm ▸ hc))

/-- **Simple-graph circuit characterization**: a subset `C : Set (Sym2 V)` is a circuit of
`G.graphicMatroid` if and only if `C` is the edge set of a simple cycle in `G`. -/
theorem graphicMatroid_isCircuit_iff_isCycle (G : SimpleGraph V) {C : Set (Sym2 V)} :
    G.graphicMatroid.IsCircuit C ↔
      ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ {e | e ∈ p.edges} = C := by
  refine ⟨fun hC ↦ ?_, fun ⟨_, p, hp, hEq⟩ ↦ hEq ▸ isCircuit_edges_of_isCycle hp⟩
  have hCE : C ⊆ G.edgeSet := hC.subset_ground
  have hnotA : ¬ (SimpleGraph.fromEdgeSet C).IsAcyclic := fun hA ↦
    hC.not_indep (G.graphicMatroid_indep_iff.mpr ⟨hCE, hA⟩)
  obtain ⟨u, q, hq⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hnotA
  have hle : SimpleGraph.fromEdgeSet C ≤ G :=
    G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hCE)
  let p : G.Walk u u := q.mapLe hle
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_mapLe hle).mpr hq
  have hsub : {e | e ∈ p.edges} ⊆ C := fun e he ↦ by
    change e ∈ (q.mapLe hle).edges at he
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at he
    have hmem := q.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at hmem
    exact hmem.1
  exact ⟨u, p, hp, hC.eq_of_dep_subset (isCircuit_edges_of_isCycle hp).dep hsub⟩

/-- **Lemma 4.6 (Simple graphic matroid lower bound)**: if `G : SimpleGraph V` is a finite simple
graph with positive graphic-matroid rank in which any two cycles with distinct edge sets are
edge-disjoint, then the Ollivier–Ricci curvature of the basis exchange walk on `G.graphicMatroid`
satisfies `κ ≥ 1 / G.graphicMatroid.rank`. -/
theorem ollivierRicci_graphicMatroid_of_edgeDisjoint_cycles_ge {V : Type*} (G : SimpleGraph V)
    [Finite V] (hrk : 0 < G.graphicMatroid.rank)
    (hcycles : ∀ ⦃u v : V⦄ ⦃c₁ : G.Walk u u⦄ ⦃c₂ : G.Walk v v⦄,
      c₁.IsCycle → c₂.IsCycle → {e | e ∈ c₁.edges} ≠ {e | e ∈ c₂.edges} →
        Disjoint {e | e ∈ c₁.edges} {e | e ∈ c₂.edges}) :
    ((1 / (G.graphicMatroid.rank : ℝ) : ℝ) : WithTop ℝ) ≤
      ProbabilityTheory.Kernel.ollivierRicci
        (Matroid.BasisSet.basisExchangeGraph G.graphicMatroid)
        (G.graphicMatroid.basisExchangeWalk hrk) := by
  refine ollivierRicci_ge_inv_rank_of_pairwise_disjoint_isCircuit G.graphicMatroid hrk ?_
  intro C₁ C₂ hC₁ hC₂ hne
  obtain ⟨u, c₁, hc₁, rfl⟩ := (graphicMatroid_isCircuit_iff_isCycle G).mp hC₁
  obtain ⟨v, c₂, hc₂, rfl⟩ := (graphicMatroid_isCircuit_iff_isCycle G).mp hC₂
  exact hcycles hc₁ hc₂ hne

/-- **Lemma 4.6 (Simple graphic matroid positivity)**: the basis exchange walk on the graphic
matroid of a finite positive-rank simple graph with edge-disjoint cycles has strictly positive
Ollivier–Ricci curvature (`0 < κ`). -/
theorem ollivierRicci_graphicMatroid_of_edgeDisjoint_cycles_pos {V : Type*} (G : SimpleGraph V)
    [Finite V] (hrk : 0 < G.graphicMatroid.rank)
    (hcycles : ∀ ⦃u v : V⦄ ⦃c₁ : G.Walk u u⦄ ⦃c₂ : G.Walk v v⦄,
      c₁.IsCycle → c₂.IsCycle → {e | e ∈ c₁.edges} ≠ {e | e ∈ c₂.edges} →
        Disjoint {e | e ∈ c₁.edges} {e | e ∈ c₂.edges}) :
    0 < ProbabilityTheory.Kernel.ollivierRicci
      (Matroid.BasisSet.basisExchangeGraph G.graphicMatroid)
      (G.graphicMatroid.basisExchangeWalk hrk) := by
  have hk_pos : (0 : ℝ) < G.graphicMatroid.rank := Nat.cast_pos.mpr hrk
  have hpos : (0 : WithTop ℝ) < ((1 / (G.graphicMatroid.rank : ℝ) : ℝ) : WithTop ℝ) :=
    WithTop.coe_pos.mpr (by positivity)
  exact lt_of_lt_of_le hpos
    (ollivierRicci_graphicMatroid_of_edgeDisjoint_cycles_ge G hrk hcycles)

/-- **Lemma 4.6 (Cactus graph lower bound)**: for any finite positive-rank cactus graph `G`,
the Ollivier–Ricci curvature of the basis exchange walk on `G.graphicMatroid` satisfies
`κ ≥ 1 / G.graphicMatroid.rank`. -/
theorem ollivierRicci_graphicMatroid_isCactus_ge {V : Type*} (G : SimpleGraph V) [Finite V]
    (hcac : G.IsCactus) (hrk : 0 < G.graphicMatroid.rank) :
    ((1 / (G.graphicMatroid.rank : ℝ) : ℝ) : WithTop ℝ) ≤
      ProbabilityTheory.Kernel.ollivierRicci
        (Matroid.BasisSet.basisExchangeGraph G.graphicMatroid)
        (G.graphicMatroid.basisExchangeWalk hrk) := by
  refine ollivierRicci_graphicMatroid_of_edgeDisjoint_cycles_ge G hrk ?_
  intro u v c₁ c₂ hc₁ hc₂ hne
  have hsub_ne : c₁.toSubgraph ≠ c₂.toSubgraph := fun hsub ↦ by
    apply hne
    ext e
    change e ∈ c₁.edges ↔ e ∈ c₂.edges
    rw [← SimpleGraph.Walk.mem_edges_toSubgraph, hsub, SimpleGraph.Walk.mem_edges_toSubgraph]
  have hinter : ({x | x ∈ c₁.support} ∩ {x | x ∈ c₂.support}).Subsingleton :=
    (PaperLib.SimpleGraph.isCactus_iff_forall_cycle_inter_subsingleton.mp hcac).2 hc₁ hc₂ hsub_ne
  refine Set.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
  induction e using Sym2.ind with | _ x y =>
  have h₁ : c₁.toSubgraph.Adj x y := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he₁
  have h₂ : c₂.toSubgraph.Adj x y := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he₂
  have hxy : x ≠ y := G.ne_of_adj (c₁.toSubgraph.adj_sub h₁)
  have hx : x ∈ {z | z ∈ c₁.support} ∩ {z | z ∈ c₂.support} :=
    ⟨SimpleGraph.Walk.mem_support_of_adj_toSubgraph h₁,
      SimpleGraph.Walk.mem_support_of_adj_toSubgraph h₂⟩
  have hy : y ∈ {z | z ∈ c₁.support} ∩ {z | z ∈ c₂.support} :=
    ⟨SimpleGraph.Walk.mem_support_of_adj_toSubgraph h₁.symm,
      SimpleGraph.Walk.mem_support_of_adj_toSubgraph h₂.symm⟩
  exact hxy (hinter hx hy)

/-- **Lemma 4.6 (Cactus graph positivity)**: for any finite positive-rank cactus graph `G`,
the basis exchange walk on `G.graphicMatroid` has strictly positive Ollivier–Ricci curvature
(`0 < κ`). -/
theorem ollivierRicci_graphicMatroid_isCactus_pos {V : Type*} (G : SimpleGraph V) [Finite V]
    (hcac : G.IsCactus) (hrk : 0 < G.graphicMatroid.rank) :
    0 < ProbabilityTheory.Kernel.ollivierRicci
      (Matroid.BasisSet.basisExchangeGraph G.graphicMatroid)
      (G.graphicMatroid.basisExchangeWalk hrk) := by
  have hk_pos : (0 : ℝ) < G.graphicMatroid.rank := Nat.cast_pos.mpr hrk
  have hpos : (0 : WithTop ℝ) < ((1 / (G.graphicMatroid.rank : ℝ) : ℝ) : WithTop ℝ) :=
    WithTop.coe_pos.mpr (by positivity)
  exact lt_of_lt_of_le hpos (ollivierRicci_graphicMatroid_isCactus_ge G hcac hrk)

end SimpleGraphGraphicMatroid

section MultigraphCycleMatroid

/-- **Lemma 4.6 (Multigraph cycle matroid lower bound)**: for any multigraph `G : Graph α β`
with finite edge set `E(G)` and positive cycle-matroid rank in which any two cycles with distinct
edge sets are edge-disjoint, the Ollivier–Ricci curvature of the basis exchange walk on
`G.cycleMatroid` satisfies `κ ≥ 1 / G.cycleMatroid.rank`. -/
theorem ollivierRicci_cycleMatroid_of_edgeDisjoint_cycles_ge {α β : Type*} (G : Graph α β)
    [Finite E(G)] (hrk : 0 < G.cycleMatroid.rank)
    (hcycles : ∀ ⦃u v : α⦄ ⦃c₁ : G.Walk u u⦄ ⦃c₂ : G.Walk v v⦄,
      c₁.IsCycle → c₂.IsCycle → {e | e ∈ c₁.edges} ≠ {e | e ∈ c₂.edges} →
        Disjoint {e | e ∈ c₁.edges} {e | e ∈ c₂.edges}) :
    ((1 / (G.cycleMatroid.rank : ℝ) : ℝ) : WithTop ℝ) ≤
      ProbabilityTheory.Kernel.ollivierRicci
        (Matroid.BasisSet.basisExchangeGraph G.cycleMatroid)
        (G.cycleMatroid.basisExchangeWalk hrk) := by
  refine ollivierRicci_ge_inv_rank_of_pairwise_disjoint_isCircuit G.cycleMatroid hrk ?_
  intro C₁ C₂ hC₁ hC₂ hne
  obtain ⟨u, _, c₁, hc₁, rfl⟩ := Graph.cycleMatroid_isCircuit_iff.mp hC₁
  obtain ⟨v, _, c₂, hc₂, rfl⟩ := Graph.cycleMatroid_isCircuit_iff.mp hC₂
  exact hcycles hc₁ hc₂ hne

/-- **Lemma 4.6 (Multigraph cycle matroid positivity)**: the basis exchange walk on the cycle
matroid `G.cycleMatroid` of a finite-edge, positive-rank multigraph with edge-disjoint cycles has
strictly positive Ollivier–Ricci curvature (`0 < κ`). -/
theorem ollivierRicci_cycleMatroid_of_edgeDisjoint_cycles_pos {α β : Type*} (G : Graph α β)
    [Finite E(G)] (hrk : 0 < G.cycleMatroid.rank)
    (hcycles : ∀ ⦃u v : α⦄ ⦃c₁ : G.Walk u u⦄ ⦃c₂ : G.Walk v v⦄,
      c₁.IsCycle → c₂.IsCycle → {e | e ∈ c₁.edges} ≠ {e | e ∈ c₂.edges} →
        Disjoint {e | e ∈ c₁.edges} {e | e ∈ c₂.edges}) :
    0 < ProbabilityTheory.Kernel.ollivierRicci
      (Matroid.BasisSet.basisExchangeGraph G.cycleMatroid)
      (G.cycleMatroid.basisExchangeWalk hrk) := by
  have hk_pos : (0 : ℝ) < G.cycleMatroid.rank := Nat.cast_pos.mpr hrk
  have hpos : (0 : WithTop ℝ) < ((1 / (G.cycleMatroid.rank : ℝ) : ℝ) : WithTop ℝ) :=
    WithTop.coe_pos.mpr (by positivity)
  exact lt_of_lt_of_le hpos (ollivierRicci_cycleMatroid_of_edgeDisjoint_cycles_ge G hrk hcycles)

end MultigraphCycleMatroid

end Papers.arxiv_2509_18510

end
