module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, L. Sunil Chandran,
   "Vertex-Based Localization of Erdős-Gallai Theorems for Paths and Cycles", arXiv:2504.01501,
   https://arxiv.org/abs/2504.01501. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Vertex-Based Localization of Erdos-Gallai Theorems for Paths and Cycles
Authors: Rajat Adak, L. Sunil Chandran
Source: arXiv:2504.01501, https://arxiv.org/abs/2504.01501
Copyright: Copyright (c) 2025 Rajat Adak, L. Sunil Chandran (retained under CC BY 4.0)
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
         https://creativecommons.org/licenses/by/4.0/
         Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Warranty disclaimer: Provided "as is" without warranties or conditions of any kind
                     (see CC BY 4.0 Section 5).
Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from arXiv:2504.01501.
Non-endorsement: The original authors and licensors do not endorse this adapted work.
-/

public import Papers.arxiv_2504_01501.Transforms
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Cycle Weights and Sufficiency in Parent-Dominated Block Graphs (Section 2.2.4)

This module characterizes `vertexCycleWeight` on finite block graphs and proves the sufficiency
("If part") of Theorem 2.2 (`main.tex`, Section 2.2.4, Equations (14)–(15) `eq`, `eq:8`, and lines
415–433):

- `exists_isBlock_superset_cycle_support`: every simple cycle lies inside a single block of `G`;
- `vertexCycleWeight_eq_block_ncard_of_max`: in a block graph, `c(v)` equals the maximum
  cardinality among blocks containing `v`;
- `isParentDominatedBlockGraph_reRoot_of_max_block`: re-rooting a parent-dominated block graph at
  any maximum-order block preserves parent-domination;
- `two_mul_card_edgeFinset_eq_sum_of_isParentDominatedBlockGraph`: every parent-dominated block
  graph attains equality in Theorem 2.2 at any circumference-maximizing vertex `u`;
- `vertexCycleWeight_eq_graphCircumference_of_isParentDominatedBlockGraph_eq`: conversely,
  equality at `u` in a parent-dominated block graph forces `c(u) = graphCircumference G`.
-/

namespace Papers.arxiv_2504_01501

open SimpleGraph Finset

@[expose] public section

section BlockGraphCycleWeights

variable {V : Type*}

private lemma walk_support_head_cons {H : SimpleGraph V} {x y : V} (w : H.Walk x y) :
    w.support = x :: w.support.tail := by
  cases w <;> rfl

/-- Every simple cycle `c` in a finite graph has its entire support contained in a single block. -/
theorem exists_isBlock_superset_cycle_support [Finite V] {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) :
    ∃ B : Set V, G.IsBlock B ∧ ∀ z ∈ c.support, z ∈ B := by
  classical
  let S : Set V := {z : V | z ∈ c.support}
  have : Nonempty S := ⟨⟨u, Walk.start_mem_support c⟩⟩
  have : Fintype S := Fintype.ofFinite S
  have hS_conn : (G.induce S).Connected := by
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
    have hx_reach : (G.induce S).Reachable ⟨u, Walk.start_mem_support c⟩ ⟨x, hx⟩ :=
      ⟨(c.takeUntil x hx).induce S fun z hz ↦ Walk.support_takeUntil_subset_support c hx hz⟩
    have hy_reach : (G.induce S).Reachable ⟨u, Walk.start_mem_support c⟩ ⟨y, hy⟩ :=
      ⟨(c.takeUntil y hy).induce S fun z hz ↦ Walk.support_takeUntil_subset_support c hy hz⟩
    exact hx_reach.symm.trans hy_reach
  have hS_nocut : ∀ v : S, ¬ (G.induce S).IsCutVertex v := by
    intro v hcut
    rw [isCutVertex_iff_exists_forall_walk_mem_support] at hcut
    obtain ⟨a, b, hav, hbv, _, hall⟩ := hcut
    let c' := c.rotate a.1 a.2
    have hc' : c'.IsCycle := hc.rotate a.2
    have hrot_mem : ∀ z : V, z ∈ c'.support ↔ z ∈ c.support := by
      intro z
      have ha_tail : a.1 ∈ c'.support.tail := by
        generalize hc'_eq : c' = c''
        cases c'' with
        | nil => exact absurd hc'_eq hc'.ne_nil
        | cons _ p => exact Walk.end_mem_support p
      have hu_tail : u ∈ c.support.tail := by
        cases c with
        | nil => exact absurd rfl hc.ne_nil
        | cons _ p => exact Walk.end_mem_support p
      rw [walk_support_head_cons c', List.mem_cons, or_iff_right_of_imp (fun h ↦ h ▸ ha_tail),
        walk_support_head_cons c, List.mem_cons, or_iff_right_of_imp (fun h ↦ h ▸ hu_tail)]
      exact (Walk.support_rotate c a.1 a.2).mem_iff
    have hb_c' : b.1 ∈ c'.support := (hrot_mem b.1).mpr b.2
    let p₁ := c'.takeUntil b.1 hb_c'
    let d := c'.dropUntil b.1 hb_c'
    let p₂ := d.reverse
    have hp₁ : p₁.IsPath := hc'.isPath_takeUntil hb_c'
    have hnd := hc'.support_nodup
    have hsp_eq : p₁.support.tail ++ d.support.tail = c'.support.tail := by
      have h1 := congrArg (·.support) (Walk.take_spec c' hb_c')
      rw [Walk.support_append, walk_support_head_cons p₁, walk_support_head_cons c',
        List.cons_append] at h1
      exact (List.cons.inj h1).2
    have hd_path : d.IsPath := by
      refine Walk.IsPath.mk' ?_
      have hsub_tail : List.Sublist d.support c'.support.tail := by
        rw [← hsp_eq, walk_support_head_cons d]
        have hb_p₁ : b.1 ∈ p₁.support.tail := by
          have hb_in : b.1 ∈ p₁.support := Walk.end_mem_support p₁
          rw [walk_support_head_cons p₁, List.mem_cons] at hb_in
          refine hb_in.resolve_left fun h ↦ ?_
          have hba : b = a := Subtype.ext h
          subst hba
          have hm := hall .nil
          simp at hm
          exact hav hm.symm
        obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hb_p₁
        rw [hl, List.append_assoc, List.cons_append]
        exact ((List.sublist_append_right l₂ d.support.tail).cons_cons b.1).trans
          (List.sublist_append_right l₁ _)
      exact hsub_tail.nodup hnd
    have hp₂ : p₂.IsPath := hd_path.reverse
    have hp₁_sub : ∀ z ∈ p₁.support, z ∈ S :=
      fun z hz ↦ (hrot_mem z).mp (Walk.support_takeUntil_subset_support c' hb_c' hz)
    have hp₂_sub : ∀ z ∈ p₂.support, z ∈ S := by
      intro z hz
      rw [Walk.support_reverse, List.mem_reverse] at hz
      exact (hrot_mem z).mp (Walk.support_dropUntil_subset_support c' hb_c' hz)
    let w₁ : (G.induce S).Walk a b := p₁.induce S hp₁_sub
    let w₂ : (G.induce S).Walk a b := p₂.induce S hp₂_sub
    have hv₁ : (v : V) ∈ p₁.support := by
      have h1 := congrArg (List.map Subtype.val) (Walk.support_induce (s := S) p₁ hp₁_sub)
      rw [List.map_attachWith] at h1
      have h1_rhs : List.map (fun x : {y // y ∈ p₁.support} ↦ (x : V)) p₁.support.attach =
          p₁.support := by
        simpa only [id_eq, List.map_id] using (List.attach_map_val (l := p₁.support) (f := id))
      rw [← h1_rhs, ← h1, List.mem_map]
      exact ⟨v, hall w₁, rfl⟩
    have hv₂ : (v : V) ∈ p₂.support := by
      have h2 := congrArg (List.map Subtype.val) (Walk.support_induce (s := S) p₂ hp₂_sub)
      rw [List.map_attachWith] at h2
      have h2_rhs : List.map (fun x : {y // y ∈ p₂.support} ↦ (x : V)) p₂.support.attach =
          p₂.support := by
        simpa only [id_eq, List.map_id] using (List.attach_map_val (l := p₂.support) (f := id))
      rw [← h2_rhs, ← h2, List.mem_map]
      exact ⟨v, hall w₂, rfl⟩
    rw [← hsp_eq, List.nodup_append] at hnd
    have hv₁_tail : (v : V) ∈ p₁.support.tail := by
      rw [walk_support_head_cons p₁, List.mem_cons] at hv₁
      exact hv₁.resolve_left fun h ↦ hav (Subtype.ext h.symm)
    have hv₂_tail : (v : V) ∈ d.support.tail := by
      rw [Walk.support_reverse, List.mem_reverse, walk_support_head_cons d, List.mem_cons] at hv₂
      exact hv₂.resolve_left fun h ↦ hbv (Subtype.ext h.symm)
    exact hnd.2.2 (v : V) hv₁_tail (v : V) hv₂_tail rfl
  obtain ⟨B, hB, hSB⟩ := SimpleGraph.exists_isBlock_superset hS_conn hS_nocut
  exact ⟨B, hB, fun z hz ↦ hSB hz⟩

/-- In a finite block graph `G`, `vertexCycleWeight G v` is bounded above by the maximum order
among blocks containing `v`. -/
theorem vertexCycleWeight_le_block_ncard_of_max [Fintype V] {G : SimpleGraph V}
    (hbg : IsBlockGraph G) (hV : 2 ≤ Fintype.card V) {v : V} {B : G.BlockVertex}
    (hvB : v ∈ (B : Set V))
    (hmax : ∀ B' : G.BlockVertex, v ∈ (B' : Set V) → (B' : Set V).ncard ≤ (B : Set V).ncard) :
    vertexCycleWeight G v ≤ (B : Set V).ncard := by
  classical
  have hnot_iso : ¬ G.IsIsolated v := by
    intro hiso
    obtain ⟨w, hvw⟩ := Fintype.exists_ne_of_one_lt_card hV v
    obtain ⟨p⟩ := hbg.1 v w
    cases p with
    | nil => exact hvw rfl
    | @cons _ z _ hadj _ => exact hiso z hadj
  have hB2 : 2 ≤ (B : Set V).ncard := by
    obtain ⟨x, hx, y, hy, hxy⟩ := B.2.nontrivial_of_not_isIsolated hvB hnot_iso
    calc 2 = ({x, y} : Set V).ncard := (Set.ncard_pair hxy).symm
      _ ≤ (B : Set V).ncard := Set.ncard_le_ncard (Set.pair_subset hx hy) (Set.toFinite _)
  rw [vertexCycleWeight_le_iff G v hB2]
  intro u c hc hv_c
  obtain ⟨B', hB', hsub⟩ := exists_isBlock_superset_cycle_support hc
  have hsub_fin : c.support.tail.toFinset.card ≤ (B' : Set V).ncard := by
    have h1 : (c.support.tail.toFinset : Set V) ⊆ B' := by
      intro z hz
      rw [Finset.mem_coe, List.mem_toFinset] at hz
      exact hsub z (List.mem_of_mem_tail hz)
    calc c.support.tail.toFinset.card
        = (c.support.tail.toFinset : Set V).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ B'.ncard := Set.ncard_le_ncard h1 (Set.toFinite B')
  rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support]
    at hsub_fin
  have hle_B : B'.ncard ≤ (B : Set V).ncard := hmax ⟨B', hB'⟩ (hsub v hv_c)
  omega

/-- Every vertex `v` in a clique `B` with `2 ≤ B.ncard` satisfies `B.ncard ≤ vertexCycleWeight G v`.
-/
theorem block_ncard_le_vertexCycleWeight_of_isClique [Fintype V] {G : SimpleGraph V}
    {B : Set V} (hcl : G.IsClique B) (hB2 : 2 ≤ B.ncard) {v : V} (hvB : v ∈ B) :
    B.ncard ≤ vertexCycleWeight G v := by
  by_cases hB_eq2 : B.ncard = 2
  · rw [hB_eq2]
    exact two_le_vertexCycleWeight G v
  · have hB3 : 3 ≤ B.ncard := by omega
    have hB_fin : B.Finite := Set.toFinite B
    let S : Finset V := hB_fin.toFinset
    have hS_card : S.card = B.ncard := (Set.ncard_eq_toFinset_card B hB_fin).symm
    let e : Fin B.ncard ≃ S := (finCongr hS_card.symm).trans S.equivFin.symm
    let listC : List V := (List.finRange B.ncard).map fun i ↦ (e i : V)
    have hlen : listC.length = B.ncard := by simp [listC]
    have hne : listC ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hnd : listC.Nodup :=
      (List.nodup_finRange B.ncard).map (Subtype.val_injective.comp e.injective)
    have hadj_idx : ∀ {i j : Fin B.ncard}, i ≠ j → G.Adj (e i : V) (e j : V) := by
      intro i j hij
      apply hcl (hB_fin.mem_toFinset.mp (e i).2) (hB_fin.mem_toFinset.mp (e j).2)
      intro hval
      exact hij (e.injective (Subtype.ext hval))
    have hchain : listC.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [listC, List.getElem_map, List.getElem_finRange]
      apply hadj_idx
      simp [Fin.ext_iff]
    have hclose : G.Adj (listC.getLast hne) (listC.head hne) := by
      rw [List.getLast_eq_getElem, List.head_eq_getElem]
      simp only [listC, List.getElem_map, List.getElem_finRange]
      apply hadj_idx
      intro h0
      have hval := congrArg Fin.val h0
      simp at hval
      omega
    have hv_mem : v ∈ listC := by
      simp only [listC, List.mem_map, List.mem_finRange, true_and]
      exact ⟨e.symm ⟨v, hB_fin.mem_toFinset.mpr hvB⟩, by simp⟩
    let w := walkOfChain G listC hne hchain
    let cyc : G.Walk (listC.getLast hne) (listC.getLast hne) := Walk.cons hclose w
    have hGP : IsGraphPath G listC := ⟨hne, hnd, hchain⟩
    have hcyc : cyc.IsCycle :=
      Walk.isCycle_iff_isPath_tail_and_le_length.mpr
        ⟨by simpa [cyc] using hGP.isPath_walkOfChain,
         by simp [cyc, w, length_walkOfChain]; omega⟩
    have hv_cyc : v ∈ cyc.support := by
      simp only [cyc, w, Walk.support_cons, support_walkOfChain, List.mem_cons]
      exact Or.inr hv_mem
    have hle := le_vertexCycleWeight hcyc hv_cyc
    simp only [cyc, w, Walk.length_cons, length_walkOfChain] at hle
    omega

/-- In a finite block graph `G` (`2 ≤ Fintype.card V`), if `B` is a largest-order block containing
`v`, then `vertexCycleWeight G v = B.ncard`. -/
theorem vertexCycleWeight_eq_block_ncard_of_max [Fintype V] {G : SimpleGraph V}
    (hbg : IsBlockGraph G) (hV : 2 ≤ Fintype.card V) {v : V} {B : G.BlockVertex}
    (hvB : v ∈ (B : Set V))
    (hmax : ∀ B' : G.BlockVertex, v ∈ (B' : Set V) → (B' : Set V).ncard ≤ (B : Set V).ncard) :
    vertexCycleWeight G v = (B : Set V).ncard := by
  apply le_antisymm (vertexCycleWeight_le_block_ncard_of_max hbg hV hvB hmax)
  have hnot_iso : ¬ G.IsIsolated v := by
    intro hiso
    obtain ⟨w, hvw⟩ := Fintype.exists_ne_of_one_lt_card hV v
    obtain ⟨p⟩ := hbg.1 v w
    cases p with
    | nil => exact hvw rfl
    | @cons _ z _ hadj _ => exact hiso z hadj
  have hB2 : 2 ≤ (B : Set V).ncard := by
    obtain ⟨x, hx, y, hy, hxy⟩ := B.2.nontrivial_of_not_isIsolated hvB hnot_iso
    calc 2 = ({x, y} : Set V).ncard := (Set.ncard_pair hxy).symm
      _ ≤ (B : Set V).ncard := Set.ncard_le_ncard (Set.pair_subset hx hy) (Set.toFinite _)
  exact block_ncard_le_vertexCycleWeight_of_isClique (hbg.2 B.1 B.2) hB2 hvB

end BlockGraphCycleWeights

section ParentDominatedSufficiency

variable {V : Type*}

private lemma walk_isPath_append {H : SimpleGraph V} {x y z : V}
    {p : H.Walk x y} {q : H.Walk y z} (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ w ∈ p.support, w ∈ q.support → w = y) :
    (p.append q).IsPath := by
  induction p with
  | nil => exact hq
  | @cons u v w hadj p' ih =>
    rw [Walk.cons_isPath_iff] at hp
    rw [Walk.cons_append, Walk.cons_isPath_iff]
    refine ⟨ih hp.1 hq fun a ha₁ ha₂ ↦ hdisj a (List.mem_cons_of_mem u ha₁) ha₂, ?_⟩
    rw [Walk.support_append, List.mem_append]
    rintro (h1 | h2)
    · exact hp.2 h1
    · exact hp.2
        (hdisj u (List.mem_cons_self ..) (List.mem_of_mem_tail h2) ▸ Walk.end_mem_support p')

private lemma set_ncard_eq_card_toFinset (S : Set V) [Fintype S] :
    S.ncard = S.toFinset.card := by
  rw [Set.ncard_eq_toFinset_card S (Set.toFinite S)]
  congr 1
  ext x
  simp

/-- Helper: in a tree `T`, if `p : T.Walk r x` is a path and `y` is adjacent to `x` with
`y ∉ p.support`, then `T.dist r y = T.dist r x + 1`. -/
private lemma isTree_dist_eq_add_one_of_not_mem_support {T : SimpleGraph V} (htree : T.IsTree)
    {r x y : V} {p : T.Walk r x} (hp : p.IsPath) (hadj : T.Adj x y) (hy : y ∉ p.support) :
    T.dist r y = T.dist r x + 1 := by
  classical
  have hp_concat : (p.concat hadj).IsPath := hp.concat hy hadj
  have huniq_x := htree.existsUnique_path r x
  have huniq_y := htree.existsUnique_path r y
  have hpx : p.length = T.dist r x := by
    obtain ⟨q, hq_len⟩ := htree.connected.exists_walk_length_eq_dist r x
    have hq_len' : q.bypass.length = T.dist r x :=
      le_antisymm ((Walk.length_bypass_le_length q).trans_eq hq_len) (SimpleGraph.dist_le q.bypass)
    rw [huniq_x.unique hp q.bypass_isPath, hq_len']
  have hpy : (p.concat hadj).length = T.dist r y := by
    obtain ⟨q, hq_len⟩ := htree.connected.exists_walk_length_eq_dist r y
    have hq_len' : q.bypass.length = T.dist r y :=
      le_antisymm ((Walk.length_bypass_le_length q).trans_eq hq_len) (SimpleGraph.dist_le q.bypass)
    rw [huniq_y.unique hp_concat q.bypass_isPath, hq_len']
  rw [← hpy, Walk.length_concat, hpx]

/-- Helper: in a tree `T`, if `p : T.Walk r y` is a path containing `x`, `c`, `y` with
`T.Adj x c`, `T.Adj c y`, and `x ≠ y`, then `T.dist r c = T.dist r x + 1` and
`T.dist r y = T.dist r c + 1`. -/
private lemma isTree_dist_step_of_mem_support {T : SimpleGraph V} (htree : T.IsTree)
    {r x c y : V} {p : T.Walk r y} (hp : p.IsPath) (hx : x ∈ p.support) (hc : c ∈ p.support)
    (hadj_xc : T.Adj x c) (hadj_cy : T.Adj c y) (hxy : x ≠ y) :
    T.dist r c = T.dist r x + 1 ∧ T.dist r y = T.dist r c + 1 := by
  classical
  have hy_not_take : y ∉ (p.takeUntil c hc).support := by
    intro hy_mem
    have hdrop_eq : p.dropUntil c hc = Walk.cons hadj_cy .nil :=
      congrArg Subtype.val ((htree.isAcyclic.subsingleton_path c y).elim
        ⟨p.dropUntil c hc, hp.dropUntil hc⟩
        ⟨Walk.cons hadj_cy .nil, Walk.IsPath.cons .nil (by simp [hadj_cy.ne])⟩)
    have hnd := hp.support_nodup
    have hsp_eq : p.support = (p.takeUntil c hc).support ++ [y] := by
      have h1 := congrArg (·.support) (Walk.take_spec p hc).symm
      rw [Walk.support_append, hdrop_eq] at h1
      simpa using h1
    rw [hsp_eq, List.nodup_append] at hnd
    exact hnd.2.2 y hy_mem y (by simp) rfl
  have hdist_y : T.dist r y = T.dist r c + 1 :=
    isTree_dist_eq_add_one_of_not_mem_support htree (hp.takeUntil hc) hadj_cy hy_not_take
  have hx_take : x ∈ (p.takeUntil c hc).support := by
    have hsp := congrArg (·.support) (Walk.take_spec p hc)
    have hdrop_eq : p.dropUntil c hc = Walk.cons hadj_cy .nil :=
      congrArg Subtype.val ((htree.isAcyclic.subsingleton_path c y).elim
        ⟨p.dropUntil c hc, hp.dropUntil hc⟩
        ⟨Walk.cons hadj_cy .nil, Walk.IsPath.cons .nil (by simp [hadj_cy.ne])⟩)
    have hmem : x ∈ ((p.takeUntil c hc).append (p.dropUntil c hc)).support := by rw [hsp]; exact hx
    rw [Walk.support_append, hdrop_eq] at hmem
    rcases (by simpa using hmem : x ∈ (p.takeUntil c hc).support ∨ x = y) with h1 | h2
    · exact h1
    · exact absurd h2 hxy
  have hc_not_take2 : c ∉ ((p.takeUntil c hc).takeUntil x hx_take).support := by
    have hdrop2 : (p.takeUntil c hc).dropUntil x hx_take = Walk.cons hadj_xc .nil :=
      congrArg Subtype.val ((htree.isAcyclic.subsingleton_path x c).elim
        ⟨(p.takeUntil c hc).dropUntil x hx_take, (hp.takeUntil hc).dropUntil hx_take⟩
        ⟨Walk.cons hadj_xc .nil, Walk.IsPath.cons .nil (by simp [hadj_xc.ne])⟩)
    have hnd2 := (hp.takeUntil hc).support_nodup
    have hsp2 := congrArg (·.support) (Walk.take_spec (p.takeUntil c hc) hx_take).symm
    rw [Walk.support_append, hdrop2] at hsp2
    have hsp2' : (p.takeUntil c hc).support =
        ((p.takeUntil c hc).takeUntil x hx_take).support ++ [c] := by simpa using hsp2
    rw [hsp2', List.nodup_append] at hnd2
    exact fun hc_in ↦ hnd2.2.2 c hc_in c (by simp) rfl
  have hdist_c : T.dist r c = T.dist r x + 1 :=
    isTree_dist_eq_add_one_of_not_mem_support htree
      ((hp.takeUntil hc).takeUntil hx_take) hadj_xc hc_not_take2
  exact ⟨hdist_c, hdist_y⟩

/-- Helper: in a tree `T`, if `T.dist r c = T.dist r x + 1` and `T.dist r y = T.dist r c + 1`
with `T.Adj x c` and `T.Adj c y`, then on the unique path `p` from `r` to `y`, both `x` and `c`
appear in `p.support` and `x ≠ y`. -/
private lemma isTree_mem_support_of_dist_step {T : SimpleGraph V} (htree : T.IsTree)
    {r x c y : V} {p : T.Walk r y} (hp : p.IsPath)
    (hadj_xc : T.Adj x c) (hadj_cy : T.Adj c y)
    (hdc : T.dist r c = T.dist r x + 1) (hdy : T.dist r y = T.dist r c + 1) :
    x ∈ p.support ∧ c ∈ p.support ∧ x ≠ y := by
  classical
  have hxy : x ≠ y := by
    intro h; subst h; omega
  have hc_mem : c ∈ p.support := by
    by_contra hc_not
    have hdy' := isTree_dist_eq_add_one_of_not_mem_support htree hp hadj_cy.symm hc_not
    omega
  have hx_mem : x ∈ p.support := by
    by_contra hx_not
    have hx_not_take : x ∉ (p.takeUntil c hc_mem).support :=
      fun h ↦ hx_not (Walk.support_takeUntil_subset_support p hc_mem h)
    have hdc' := isTree_dist_eq_add_one_of_not_mem_support htree
      (hp.takeUntil hc_mem) hadj_xc.symm hx_not_take
    omega
  exact ⟨hx_mem, hc_mem, hxy⟩

/-- Re-rooting a parent-dominated block graph `G` at any maximum-order block `B₁` preserves
parent-domination. -/
theorem isParentDominatedBlockGraph_reRoot_of_max_block [Finite V] {G : SimpleGraph V}
    (hpd : IsParentDominatedBlockGraph G) {B₁ : G.BlockVertex}
    (hB₁_max : ∀ B : G.BlockVertex, (B : Set V).ncard ≤ (B₁ : Set V).ncard) :
    IsBlockGraph G ∧
      (∀ B : G.BlockVertex, (B : Set V).ncard ≤ (B₁ : Set V).ncard) ∧
      ∀ (B C : G.BlockVertex) (c : G.CutVertex)
        (p : G.blockCutGraph.Walk (.inl B₁) (.inl B)),
        p.IsPath → (.inl C : G.BlockCutVertex) ∈ p.support →
        (.inr c : G.BlockCutVertex) ∈ p.support →
        G.blockCutGraph.Adj (.inl C) (.inr c) → G.blockCutGraph.Adj (.inr c) (.inl B) →
        (.inl C : G.BlockCutVertex) ≠ .inl B →
        (B : Set V).ncard ≤ (C : Set V).ncard := by
  classical
  obtain ⟨hbg, B₀, hB₀_max, hdom₀⟩ := hpd
  have htree : G.blockCutGraph.IsTree := G.blockCutGraph_isTree_iff.mpr hbg.1
  let r₀ : G.BlockCutVertex := .inl B₀
  let r₁ : G.BlockCutVertex := .inl B₁
  have hB₁_eq : (B₁ : Set V).ncard = (B₀ : Set V).ncard :=
    le_antisymm (hB₀_max B₁) (hB₁_max B₀)
  have hstep₀ : ∀ (B C : G.BlockVertex) (c : G.CutVertex),
      G.blockCutGraph.Adj (.inl C) (.inr c) → G.blockCutGraph.Adj (.inr c) (.inl B) →
      G.blockCutGraph.dist r₀ (.inr c) = G.blockCutGraph.dist r₀ (.inl C) + 1 →
      G.blockCutGraph.dist r₀ (.inl B) = G.blockCutGraph.dist r₀ (.inr c) + 1 →
      (B : Set V).ncard ≤ (C : Set V).ncard := by
    intro B C c hadj_Cc hadj_cB hdc hdb
    obtain ⟨q, hq, _⟩ := htree.existsUnique_path r₀ (.inl B)
    obtain ⟨hC_q, hc_q, hCB_ne⟩ :=
      isTree_mem_support_of_dist_step htree hq hadj_Cc hadj_cB hdc hdb
    exact hdom₀ B C c q hq hC_q hc_q hadj_Cc hadj_cB hCB_ne
  have hpath_max : ∀ (A : G.BlockVertex) (q : G.blockCutGraph.Walk r₀ r₁),
      q.IsPath → (.inl A : G.BlockCutVertex) ∈ q.support →
      (A : Set V).ncard = (B₀ : Set V).ncard := by
    intro A q hq hA_q
    let s := q.dropUntil (.inl A) hA_q
    have hs : s.IsPath := hq.dropUntil hA_q
    have hdist_A : G.blockCutGraph.dist r₀ (.inl A) + s.length = G.blockCutGraph.dist r₀ r₁ := by
      have hlen_all : (q.takeUntil (.inl A) hA_q).length + s.length = q.length := by
        have h1 := congrArg Walk.length (Walk.take_spec q hA_q)
        rwa [Walk.length_append] at h1
      have hq_dist : q.length = G.blockCutGraph.dist r₀ r₁ := by
        obtain ⟨w, hw_len⟩ := htree.connected.exists_walk_length_eq_dist r₀ r₁
        have hw_len' : w.bypass.length = G.blockCutGraph.dist r₀ r₁ :=
          le_antisymm ((Walk.length_bypass_le_length w).trans_eq hw_len)
            (SimpleGraph.dist_le w.bypass)
        rw [(htree.existsUnique_path r₀ r₁).unique hq w.bypass_isPath, hw_len']
      have htake_dist :
          (q.takeUntil (.inl A) hA_q).length = G.blockCutGraph.dist r₀ (.inl A) := by
        obtain ⟨w, hw_len⟩ := htree.connected.exists_walk_length_eq_dist r₀ (.inl A)
        have hw_len' : w.bypass.length = G.blockCutGraph.dist r₀ (.inl A) :=
          le_antisymm ((Walk.length_bypass_le_length w).trans_eq hw_len)
            (SimpleGraph.dist_le w.bypass)
        rw [(htree.existsUnique_path r₀ (.inl A)).unique (hq.takeUntil hA_q) w.bypass_isPath,
          hw_len']
      omega
    suffices h_ind : ∀ (n : ℕ) (X : G.BlockVertex) (w : G.blockCutGraph.Walk (.inl X) r₁),
        w.IsPath → w.length = n →
        G.blockCutGraph.dist r₀ (.inl X) + n = G.blockCutGraph.dist r₀ r₁ →
        (X : Set V).ncard = (B₀ : Set V).ncard from h_ind s.length A s hs rfl hdist_A
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro X w hw hlen hdist_X
      dsimp only [r₁] at w
      cases w with
      | nil => exact hB₁_eq
      | @cons _ mid _ hadj_Xc w₁ =>
        cases mid with
        | inl Y => exact absurd hadj_Xc (G.not_blockCutGraph_adj_block_block X Y)
        | inr c =>
          cases w₁ with
          | @cons _ nxt _ hadj_cY w₂ =>
            cases nxt with
            | inr c' => exact absurd hadj_cY (G.not_blockCutGraph_adj_cutVertex_cutVertex c c')
            | inl Y =>
              have hlen_w₂ : w₂.length + 2 = n := by
                have h1 : w₂.length + 1 + 1 = n := by simpa using hlen
                omega
              have hdist_steps :
                  G.blockCutGraph.dist r₀ (.inr c) = G.blockCutGraph.dist r₀ (.inl X) + 1 ∧
                  G.blockCutGraph.dist r₀ (.inl Y) = G.blockCutGraph.dist r₀ (.inr c) + 1 := by
                rcases htree.isAcyclic.dist_eq_dist_add_one_of_adj_of_reachable
                  r₀ hadj_Xc (htree.connected r₀ (.inl X)) with h1 | h1 <;>
                rcases htree.isAcyclic.dist_eq_dist_add_one_of_adj_of_reachable
                  r₀ hadj_cY (htree.connected r₀ (.inr c)) with h2 | h2
                · have htri := htree.connected.dist_triangle (u := r₀) (v := .inl Y) (w := r₁)
                  have hY_r₁ : G.blockCutGraph.dist (.inl Y) r₁ ≤ w₂.length :=
                    SimpleGraph.dist_le w₂
                  omega
                · have htri := htree.connected.dist_triangle (u := r₀) (v := .inl Y) (w := r₁)
                  have hY_r₁ : G.blockCutGraph.dist (.inl Y) r₁ ≤ w₂.length :=
                    SimpleGraph.dist_le w₂
                  omega
                · have htri := htree.connected.dist_triangle (u := r₀) (v := .inl Y) (w := r₁)
                  have hY_r₁ : G.blockCutGraph.dist (.inl Y) r₁ ≤ w₂.length :=
                    SimpleGraph.dist_le w₂
                  omega
                · exact ⟨h1, h2⟩
              have hY_eq := ih w₂.length (by omega) Y w₂ hw.of_cons.of_cons rfl (by omega)
              have hY_le_X := hstep₀ Y X c hadj_Xc hadj_cY hdist_steps.1 hdist_steps.2
              exact le_antisymm (hB₀_max X) (hY_eq ▸ hY_le_X)
  have hC_on_q₀₁ : ∀ (B C : G.BlockVertex) (c : G.CutVertex)
      (p : G.blockCutGraph.Walk r₁ (.inl B)),
      p.IsPath → (.inl C : G.BlockCutVertex) ∈ p.support →
      (.inr c : G.BlockCutVertex) ∈ p.support →
      G.blockCutGraph.Adj (.inl C) (.inr c) → G.blockCutGraph.Adj (.inr c) (.inl B) →
      (.inl C : G.BlockCutVertex) ≠ .inl B →
      G.blockCutGraph.dist r₀ (.inl C) = G.blockCutGraph.dist r₀ (.inr c) + 1 →
      ∃ (q₀₁ : G.blockCutGraph.Walk r₀ r₁),
        q₀₁.IsPath ∧ (.inl C : G.BlockCutVertex) ∈ q₀₁.support := by
    intro B C c p hp hC_p _ hadj_Cc hadj_cB hCB_ne hdc₀
    obtain ⟨q₀₁, hq₀₁, _⟩ := htree.existsUnique_path r₀ r₁
    refine ⟨q₀₁, hq₀₁, ?_⟩
    obtain ⟨qC, hqC, _⟩ := htree.existsUnique_path r₀ (.inl C)
    have hc_in_qC : (.inr c : G.BlockCutVertex) ∈ qC.support := by
      by_contra hc_not
      have := isTree_dist_eq_add_one_of_not_mem_support htree hqC hadj_Cc hc_not
      omega
    have hc_not_pC : (.inr c : G.BlockCutVertex) ∉ (p.takeUntil (.inl C) hC_p).support := by
      have hdropC : p.dropUntil (.inl C) hC_p = Walk.cons hadj_Cc (Walk.cons hadj_cB .nil) :=
        congrArg Subtype.val ((htree.isAcyclic.subsingleton_path (.inl C) (.inl B)).elim
          ⟨p.dropUntil (.inl C) hC_p, hp.dropUntil hC_p⟩
          ⟨Walk.cons hadj_Cc (Walk.cons hadj_cB .nil),
            Walk.IsPath.cons (Walk.IsPath.cons .nil (by simp))
              (by
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, reduceCtorEq,
                  Sum.inl.injEq, List.not_mem_nil, or_false, false_or]
                exact fun h ↦ hCB_ne (congrArg Sum.inl h))⟩)
      have hnd := hp.support_nodup
      have hsp := congrArg (·.support) (Walk.take_spec p hC_p).symm
      rw [Walk.support_append, hdropC] at hsp
      have hsp' : p.support = (p.takeUntil (.inl C) hC_p).support ++ [.inr c, .inl B] := by
        simpa using hsp
      rw [hsp', List.nodup_append] at hnd
      exact fun h ↦ hnd.2.2 (.inr c) h (.inr c) (by simp) rfl
    have hdisj_qC_pC : ∀ z ∈ qC.support, z ∈ (p.takeUntil (.inl C) hC_p).support → z = .inl C := by
      intro z hz_qC hz_pC
      by_contra hzC
      have hc_drop_qC : (.inr c : G.BlockCutVertex) ∈ (qC.dropUntil z hz_qC).support := by
        have hsp := congrArg (·.support) (Walk.take_spec qC hz_qC)
        have hall : (.inr c : G.BlockCutVertex) ∈
            ((qC.takeUntil z hz_qC).append (qC.dropUntil z hz_qC)).support := by
          rw [hsp]; exact hc_in_qC
        rw [Walk.support_append] at hall
        rcases List.mem_append.mp hall with h1 | h2
        · exfalso
          have hqC_drop : qC.dropUntil (.inr c) hc_in_qC = Walk.cons hadj_Cc.symm .nil :=
            congrArg Subtype.val ((htree.isAcyclic.subsingleton_path (.inr c) (.inl C)).elim
              ⟨qC.dropUntil (.inr c) hc_in_qC, hqC.dropUntil hc_in_qC⟩
              ⟨Walk.cons hadj_Cc.symm .nil, Walk.IsPath.cons .nil (by simp [hadj_Cc.ne.symm])⟩)
          have hnd := hqC.support_nodup
          have hspC := congrArg (·.support) (Walk.take_spec qC hc_in_qC).symm
          rw [Walk.support_append, hqC_drop] at hspC
          have hspC' : qC.support = (qC.takeUntil (.inr c) hc_in_qC).support ++ [.inl C] := by
            simpa using hspC
          have hz_take_c : z ∈ (qC.takeUntil (.inr c) hc_in_qC).support := by
            rw [hspC', List.mem_append, List.mem_singleton] at hz_qC
            exact hz_qC.resolve_right hzC
          have hzc_ne : z ≠ .inr c := by
            rintro rfl
            exact hc_not_pC hz_pC
          have hprefix_eq :
              (qC.takeUntil (.inr c) hc_in_qC).takeUntil z hz_take_c = qC.takeUntil z hz_qC :=
            (htree.existsUnique_path r₀ z).unique
              ((hqC.takeUntil hc_in_qC).takeUntil hz_take_c) (hqC.takeUntil hz_qC)
          have hprefix_eq2 :
              (qC.takeUntil z hz_qC).takeUntil (.inr c) h1 = qC.takeUntil (.inr c) hc_in_qC :=
            (htree.existsUnique_path r₀ (.inr c)).unique
              ((hqC.takeUntil hz_qC).takeUntil h1) (hqC.takeUntil hc_in_qC)
          have hlen1 := Walk.length_takeUntil_lt_length hz_take_c hzc_ne
          rw [hprefix_eq] at hlen1
          have hlen2 := Walk.length_takeUntil_lt_length h1 hzc_ne.symm
          rw [hprefix_eq2] at hlen2
          omega
        · exact List.mem_of_mem_tail h2
      have huniq_zC := (htree.isAcyclic.subsingleton_path z (.inl C)).elim
        ⟨qC.dropUntil z hz_qC, hqC.dropUntil hz_qC⟩
        ⟨(p.takeUntil (.inl C) hC_p).dropUntil z hz_pC,
          (hp.takeUntil hC_p).dropUntil hz_pC⟩
      have huniq_eq : qC.dropUntil z hz_qC = (p.takeUntil (.inl C) hC_p).dropUntil z hz_pC :=
        congrArg Subtype.val huniq_zC
      have hc_in_pC : (.inr c : G.BlockCutVertex) ∈
          ((p.takeUntil (.inl C) hC_p).dropUntil z hz_pC).support := by
        rw [← huniq_eq]; exact hc_drop_qC
      exact hc_not_pC (Walk.support_dropUntil_subset_support _ _ hc_in_pC)
    let w₀₁ : G.blockCutGraph.Walk r₀ r₁ := qC.append (p.takeUntil (.inl C) hC_p).reverse
    have hw₀₁ : w₀₁.IsPath := by
      refine walk_isPath_append hqC (hp.takeUntil hC_p).reverse fun z hz₁ hz₂ ↦ ?_
      rw [Walk.support_reverse, List.mem_reverse] at hz₂
      exact hdisj_qC_pC z hz₁ hz₂
    have hw₀₁_eq : w₀₁ = q₀₁ :=
      congrArg Subtype.val ((htree.isAcyclic.subsingleton_path r₀ r₁).elim ⟨w₀₁, hw₀₁⟩ ⟨q₀₁, hq₀₁⟩)
    rw [← hw₀₁_eq, Walk.support_append]
    exact List.mem_append_left _ (Walk.end_mem_support qC)
  refine ⟨hbg, hB₁_max, fun B C c p hp hC_p hc_p hadj_Cc hadj_cB hCB_ne ↦ ?_⟩
  obtain ⟨hdc₁, hdb₁⟩ := isTree_dist_step_of_mem_support htree hp hC_p hc_p hadj_Cc hadj_cB hCB_ne
  rcases htree.isAcyclic.dist_eq_dist_add_one_of_adj_of_reachable
    r₀ hadj_Cc (htree.connected r₀ (.inl C)) with hdc₀ | hdc₀ <;>
  rcases htree.isAcyclic.dist_eq_dist_add_one_of_adj_of_reachable
    r₀ hadj_cB (htree.connected r₀ (.inr c)) with hdb₀ | hdb₀
  · obtain ⟨q₀₁, hq₀₁, hC_q₀₁⟩ := hC_on_q₀₁ B C c p hp hC_p hc_p hadj_Cc hadj_cB hCB_ne hdc₀
    exact (hpath_max C q₀₁ hq₀₁ hC_q₀₁) ▸ hB₀_max B
  · obtain ⟨q₀₁, hq₀₁, hC_q₀₁⟩ := hC_on_q₀₁ B C c p hp hC_p hc_p hadj_Cc hadj_cB hCB_ne hdc₀
    exact (hpath_max C q₀₁ hq₀₁ hC_q₀₁) ▸ hB₀_max B
  · exfalso
    obtain ⟨qB, hqB, _⟩ := htree.existsUnique_path r₀ (.inl B)
    obtain ⟨qC, hqC, _⟩ := htree.existsUnique_path r₀ (.inl C)
    have hc_not_qB : (.inr c : G.BlockCutVertex) ∉ qB.support := by
      intro hc_in
      have hdrop : qB.dropUntil (.inr c) hc_in = Walk.cons hadj_cB .nil :=
        congrArg Subtype.val ((htree.isAcyclic.subsingleton_path (.inr c) (.inl B)).elim
          ⟨qB.dropUntil (.inr c) hc_in, hqB.dropUntil hc_in⟩
          ⟨Walk.cons hadj_cB .nil, Walk.IsPath.cons .nil (by simp [hadj_cB.ne])⟩)
      have hnd := hqB.support_nodup
      have hsp := congrArg (·.support) (Walk.take_spec qB hc_in).symm
      rw [Walk.support_append, hdrop] at hsp
      have hsp' : qB.support = (qB.takeUntil (.inr c) hc_in).support ++ [.inl B] := by
        simpa using hsp
      rw [hsp', List.nodup_append] at hnd
      have h1 := isTree_dist_eq_add_one_of_not_mem_support htree (hqB.takeUntil hc_in)
        hadj_cB (fun h ↦ hnd.2.2 (.inl B) h (.inl B) (by simp) rfl)
      omega
    have hc_not_qC : (.inr c : G.BlockCutVertex) ∉ qC.support := by
      intro hc_in
      have hdrop : qC.dropUntil (.inr c) hc_in = Walk.cons hadj_Cc.symm .nil :=
        congrArg Subtype.val ((htree.isAcyclic.subsingleton_path (.inr c) (.inl C)).elim
          ⟨qC.dropUntil (.inr c) hc_in, hqC.dropUntil hc_in⟩
          ⟨Walk.cons hadj_Cc.symm .nil, Walk.IsPath.cons .nil (by simp [hadj_Cc.ne.symm])⟩)
      have hnd := hqC.support_nodup
      have hsp := congrArg (·.support) (Walk.take_spec qC hc_in).symm
      rw [Walk.support_append, hdrop] at hsp
      have hsp' : qC.support = (qC.takeUntil (.inr c) hc_in).support ++ [.inl C] := by
        simpa using hsp
      rw [hsp', List.nodup_append] at hnd
      have h1 := isTree_dist_eq_add_one_of_not_mem_support htree (hqC.takeUntil hc_in)
        hadj_Cc.symm (fun h ↦ hnd.2.2 (.inl C) h (.inl C) (by simp) rfl)
      omega
    have huniq_c := (htree.isAcyclic.subsingleton_path r₀ (.inr c)).elim
      ⟨qC.concat hadj_Cc, hqC.concat hc_not_qC hadj_Cc⟩
      ⟨qB.concat hadj_cB.symm, hqB.concat hc_not_qB hadj_cB.symm⟩
    have hrev_eq := congrArg (fun w : {p : G.blockCutGraph.Walk r₀ (.inr c) // p.IsPath} ↦
      w.1.reverse) huniq_c
    simp only [Walk.reverse_concat] at hrev_eq
    exact hCB_ne (Walk.cons.inj hrev_eq).1
  · exact hstep₀ B C c hadj_Cc hadj_cB hdc₀ hdb₀

/-- Every finite nonempty parent-dominated block graph attains
`2 * |E(G)| = ∑ v ∈ univ.erase u, c(v)` at any vertex `u` with `c(u) = graphCircumference G` (in
particular, at `u = circumferenceVertex G` or any vertex of a maximum-order root block). -/
theorem two_mul_card_edgeFinset_eq_sum_of_isParentDominatedBlockGraph
    [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpd : IsParentDominatedBlockGraph G) {u : V}
    (hu_circ : vertexCycleWeight G u = graphCircumference G) :
    2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v := by
  classical
  by_cases hV1 : Fintype.card V ≤ 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV1
    have herase : (Finset.univ.erase u : Finset V) = ∅ := by
      ext x; simp [Subsingleton.elim x u]
    have hE : G.edgeFinset = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ a b => simp [Subsingleton.elim a b]
    simp [herase, hE]
  · have hV2 : 2 ≤ Fintype.card V := by omega
    obtain ⟨hbg, B₀_orig, hB₀_orig_max, hdom_orig⟩ := hpd
    have htree : G.blockCutGraph.IsTree := G.blockCutGraph_isTree_iff.mpr hbg.1
    have hex_max_block : ∀ x : V, ∃ Bx : G.BlockVertex,
        x ∈ (Bx : Set V) ∧ ∀ B' : G.BlockVertex, x ∈ (B' : Set V) →
          (B' : Set V).ncard ≤ (Bx : Set V).ncard := by
      intro x
      let Sx : Finset G.BlockVertex := Finset.univ.filter fun B : G.BlockVertex ↦ x ∈ (B : Set V)
      have hSx_ne : Sx.Nonempty := by
        obtain ⟨Bx, hBx, hxB⟩ := G.exists_isBlock_mem x
        exact ⟨⟨Bx, hBx⟩, by simp [Sx, hxB]⟩
      obtain ⟨Bx, hx_mem, hx_max⟩ :=
        Finset.exists_max_image Sx (fun B : G.BlockVertex ↦ (B : Set V).ncard) hSx_ne
      exact ⟨Bx, (Finset.mem_filter.mp hx_mem).2, fun B' hxB' ↦
        hx_max B' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB'⟩)⟩
    have hcirc_eq : graphCircumference G = (B₀_orig : Set V).ncard := by
      obtain ⟨x₀, hx₀⟩ := B₀_orig.2.nonempty
      apply le_antisymm
      · rw [graphCircumference_def, Finset.max'_le_iff]
        intro y hy
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨Bz, hzB, hz_max⟩ := hex_max_block z
        exact (vertexCycleWeight_le_block_ncard_of_max hbg hV2 hzB hz_max).trans
          (hB₀_orig_max Bz)
      · rw [← vertexCycleWeight_eq_block_ncard_of_max hbg hV2 (B := B₀_orig) hx₀
          fun B' _ ↦ hB₀_orig_max B']
        exact vertexCycleWeight_le_graphCircumference G x₀
    obtain ⟨B₀, hu_Bu, hB₀_local_max⟩ := hex_max_block u
    have hB₀_card : (B₀ : Set V).ncard = (B₀_orig : Set V).ncard := by
      apply le_antisymm (hB₀_orig_max B₀)
      have hle := vertexCycleWeight_le_block_ncard_of_max hbg hV2 hu_Bu hB₀_local_max
      omega
    have hB₀_max : ∀ B : G.BlockVertex, (B : Set V).ncard ≤ (B₀ : Set V).ncard :=
      fun B ↦ (hB₀_orig_max B).trans_eq hB₀_card.symm
    obtain ⟨_, _, hdom⟩ :=
      isParentDominatedBlockGraph_reRoot_of_max_block
        ⟨hbg, B₀_orig, hB₀_orig_max, hdom_orig⟩ hB₀_max
    let r₀ : G.BlockCutVertex := .inl B₀
    have hparent : ∀ B : G.BlockVertex, B ≠ B₀ →
        ∃ (C : G.BlockVertex) (c : G.CutVertex),
          G.blockCutGraph.Adj (.inl C) (.inr c) ∧ G.blockCutGraph.Adj (.inr c) (.inl B) ∧
          G.blockCutGraph.dist r₀ (.inr c) = G.blockCutGraph.dist r₀ (.inl C) + 1 ∧
          G.blockCutGraph.dist r₀ (.inl B) = G.blockCutGraph.dist r₀ (.inr c) + 1 := by
      intro B hB
      obtain ⟨q, hq, _⟩ := htree.existsUnique_path r₀ (.inl B)
      dsimp only [r₀] at q
      generalize hqrev : q.reverse = w_rev
      cases w_rev with
      | nil =>
        have hlen := congrArg Walk.length hqrev
        simp only [Walk.length_reverse, Walk.length_nil] at hlen
        cases q with
        | nil => exact absurd rfl hB
        | cons _ _ => simp at hlen
      | @cons _ mid _ hadj_end q₁ =>
        cases mid with
        | inl B' => exact absurd hadj_end (G.not_blockCutGraph_adj_block_block B B')
        | inr c =>
          cases q₁ with
          | @cons _ top _ hadj_mid q₂ =>
            cases top with
            | inr c' => exact absurd hadj_mid (G.not_blockCutGraph_adj_cutVertex_cutVertex c c')
            | inl C =>
              have hq_rev : q.reverse.IsPath := hq.reverse
              rw [hqrev] at hq_rev
              have hC_q : (.inl C : G.BlockCutVertex) ∈ q.support := by
                rw [← List.mem_reverse, ← Walk.support_reverse, hqrev]; simp
              have hc_q : (.inr c : G.BlockCutVertex) ∈ q.support := by
                rw [← List.mem_reverse, ← Walk.support_reverse, hqrev]; simp
              have hCB_ne : (.inl C : G.BlockCutVertex) ≠ .inl B := by
                intro h
                have hm : (.inl B : G.BlockCutVertex) ∈ (Walk.cons hadj_mid q₂).support := by
                  rw [← h]; simp
                rw [Walk.cons_isPath_iff] at hq_rev
                exact hq_rev.2 hm
              obtain ⟨hdc, hdb⟩ := isTree_dist_step_of_mem_support htree hq hC_q hc_q
                hadj_mid.symm hadj_end.symm hCB_ne
              exact ⟨C, c, hadj_mid.symm, hadj_end.symm, hdc, hdb⟩
    let wB : G.BlockVertex → V := fun B ↦
      if hB : B = B₀ then u else ((hparent B hB).choose_spec.choose : V)
    have hwB_mem : ∀ B : G.BlockVertex, wB B ∈ (B : Set V) := by
      intro B
      dsimp only [wB]
      split_ifs with hB
      · subst hB; exact hu_Bu
      · exact (G.blockCutGraph_adj_cutVertex_block _ B).mp
          (hparent B hB).choose_spec.choose_spec.2.1
    have hwB_eq_of_dist : ∀ (B : G.BlockVertex) (hB : B ≠ B₀) (c : G.CutVertex),
        G.blockCutGraph.Adj (.inl B) (.inr c) →
        G.blockCutGraph.dist r₀ (.inl B) = G.blockCutGraph.dist r₀ (.inr c) + 1 →
        (c : V) = wB B := by
      intro B hB c hadj_Bc hdb
      obtain ⟨hadj_C₀c₀, hadj_c₀B, hdc₀, hdb₀⟩ := (hparent B hB).choose_spec.choose_spec
      obtain ⟨qB, hqB, _⟩ := htree.existsUnique_path r₀ (.inl B)
      have hc₀_pen : (.inr (hparent B hB).choose_spec.choose : G.BlockCutVertex) = qB.penultimate :=
        htree.isAcyclic.eq_penultimate_of_adj_end hqB hadj_c₀B.symm
          (isTree_mem_support_of_dist_step htree hqB hadj_C₀c₀ hadj_c₀B hdc₀ hdb₀).2.1
      have hc_pen : (.inr c : G.BlockCutVertex) = qB.penultimate :=
        htree.isAcyclic.eq_penultimate_of_adj_end hqB hadj_Bc (by
          by_contra hnot
          have := isTree_dist_eq_add_one_of_not_mem_support htree hqB hadj_Bc hnot
          omega)
      dsimp only [wB]
      rw [dite_eq_right hB]
      exact congrArg Subtype.val (Sum.inr.inj (hc_pen.trans hc₀_pen.symm))
    have hw_weight : ∀ (B : G.BlockVertex) {v : V}, v ∈ (B : Set V) → v ≠ wB B →
        vertexCycleWeight G v = (B : Set V).ncard := by
      intro B v hvB hvw
      apply vertexCycleWeight_eq_block_ncard_of_max hbg hV2 hvB
      intro D hvD
      by_cases hDB : D = B
      · subst hDB; exact le_rfl
      · have hcut_v : G.IsCutVertex v :=
          B.2.isCutVertex_of_ne D.2 (fun h ↦ hDB (Subtype.ext h.symm)) hvB hvD
        let cv : G.CutVertex := ⟨v, hcut_v⟩
        have hadj_Bcv : G.blockCutGraph.Adj (.inl B) (.inr cv) :=
          (G.blockCutGraph_adj_block_cutVertex B cv).mpr hvB
        have hadj_cvD : G.blockCutGraph.Adj (.inr cv) (.inl D) :=
          (G.blockCutGraph_adj_cutVertex_block cv D).mpr hvD
        have hdist_cv :
            G.blockCutGraph.dist r₀ (.inr cv) = G.blockCutGraph.dist r₀ (.inl B) + 1 := by
          rcases htree.isAcyclic.dist_eq_dist_add_one_of_adj_of_reachable
            r₀ hadj_Bcv (htree.connected r₀ (.inl B)) with h1 | h1
          · exfalso
            by_cases hB0 : B = B₀
            · subst hB0; simp [r₀] at h1
            · exact hvw (hwB_eq_of_dist B hB0 cv hadj_Bcv h1)
          · exact h1
        have hdist_D :
            G.blockCutGraph.dist r₀ (.inl D) = G.blockCutGraph.dist r₀ (.inr cv) + 1 := by
          rcases htree.isAcyclic.dist_eq_dist_add_one_of_adj_of_reachable
            r₀ hadj_cvD (htree.connected r₀ (.inr cv)) with h2 | h2
          · exfalso
            obtain ⟨qcv, hqcv, _⟩ := htree.existsUnique_path r₀ (.inr cv)
            have hB_pen : (.inl B : G.BlockCutVertex) = qcv.penultimate :=
              htree.isAcyclic.eq_penultimate_of_adj_end hqcv hadj_Bcv.symm (by
                by_contra hnot
                have := isTree_dist_eq_add_one_of_not_mem_support htree hqcv hadj_Bcv.symm hnot
                omega)
            have hD_pen : (.inl D : G.BlockCutVertex) = qcv.penultimate :=
              htree.isAcyclic.eq_penultimate_of_adj_end hqcv hadj_cvD (by
                by_contra hnot
                have := isTree_dist_eq_add_one_of_not_mem_support htree hqcv hadj_cvD hnot
                omega)
            exact hDB (Sum.inl.inj (hD_pen.trans hB_pen.symm))
          · exact h2
        obtain ⟨qD, hqD, _⟩ := htree.existsUnique_path r₀ (.inl D)
        obtain ⟨hB_qD, hcv_qD, hBD_ne⟩ :=
          isTree_mem_support_of_dist_step htree hqD hadj_Bcv hadj_cvD hdist_cv hdist_D
        exact hdom D B cv qD hqD hB_qD hcv_qD hadj_Bcv hadj_cvD hBD_ne
    let SB : G.BlockVertex → Finset V := fun B ↦ (B : Set V).toFinset.erase (wB B)
    have hSB_disj : Set.PairwiseDisjoint (Finset.univ : Finset G.BlockVertex) SB := by
      intro B₁ _ B₂ _ hne
      change Disjoint (SB B₁) (SB B₂)
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [SB, Finset.mem_erase, Set.mem_toFinset] at hv₁ hv₂
      have hcut_v : G.IsCutVertex v :=
        B₁.2.isCutVertex_of_ne B₂.2 (fun h ↦ hne (Subtype.ext h)) hv₁.2 hv₂.2
      let cv : G.CutVertex := ⟨v, hcut_v⟩
      have hadj₁ : G.blockCutGraph.Adj (.inl B₁) (.inr cv) :=
        (G.blockCutGraph_adj_block_cutVertex B₁ cv).mpr hv₁.2
      have hadj₂ : G.blockCutGraph.Adj (.inl B₂) (.inr cv) :=
        (G.blockCutGraph_adj_block_cutVertex B₂ cv).mpr hv₂.2
      rcases htree.isAcyclic.dist_eq_dist_add_one_of_adj_of_reachable
        r₀ hadj₁ (htree.connected r₀ (.inl B₁)) with h1 | h1 <;>
      rcases htree.isAcyclic.dist_eq_dist_add_one_of_adj_of_reachable
        r₀ hadj₂ (htree.connected r₀ (.inl B₂)) with h2 | h2
      · by_cases hB10 : B₁ = B₀
        · subst hB10; simp [r₀] at h1
        · exact hv₁.1 (hwB_eq_of_dist B₁ hB10 cv hadj₁ h1)
      · by_cases hB10 : B₁ = B₀
        · subst hB10; simp [r₀] at h1
        · exact hv₁.1 (hwB_eq_of_dist B₁ hB10 cv hadj₁ h1)
      · by_cases hB20 : B₂ = B₀
        · subst hB20; simp [r₀] at h2
        · exact hv₂.1 (hwB_eq_of_dist B₂ hB20 cv hadj₂ h2)
      · obtain ⟨qcv, hqcv, _⟩ := htree.existsUnique_path r₀ (.inr cv)
        have h1_pen : (.inl B₁ : G.BlockCutVertex) = qcv.penultimate :=
          htree.isAcyclic.eq_penultimate_of_adj_end hqcv hadj₁.symm (by
            by_contra hnot
            have := isTree_dist_eq_add_one_of_not_mem_support htree hqcv hadj₁.symm hnot
            omega)
        have h2_pen : (.inl B₂ : G.BlockCutVertex) = qcv.penultimate :=
          htree.isAcyclic.eq_penultimate_of_adj_end hqcv hadj₂.symm (by
            by_contra hnot
            have := isTree_dist_eq_add_one_of_not_mem_support htree hqcv hadj₂.symm hnot
            omega)
        exact hne (Sum.inl.inj (h1_pen.trans h2_pen.symm))
    have hSB_biUnion : Finset.univ.biUnion SB = Finset.univ.erase u := by
      ext v
      simp only [SB, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase,
        Set.mem_toFinset]
      constructor
      · rintro ⟨B, hvw, hvB⟩
        refine ⟨?_, trivial⟩
        intro hvu
        subst hvu
        by_cases hB0 : B = B₀
        · apply hvw; dsimp only [wB]; rw [dite_eq_left hB0]
        · have hcut_u : G.IsCutVertex v :=
            B₀.2.isCutVertex_of_ne B.2 (fun h ↦ hB0 (Subtype.ext h.symm)) hu_Bu hvB
          let cu : G.CutVertex := ⟨v, hcut_u⟩
          have hadj_B₀cu : G.blockCutGraph.Adj r₀ (.inr cu) :=
            (G.blockCutGraph_adj_block_cutVertex B₀ cu).mpr hu_Bu
          have hadj_cuB : G.blockCutGraph.Adj (.inr cu) (.inl B) :=
            (G.blockCutGraph_adj_cutVertex_block cu B).mpr hvB
          have hdist_cu : G.blockCutGraph.dist r₀ (.inr cu) = 1 := by
            have h1 := isTree_dist_eq_add_one_of_not_mem_support htree
              (Walk.IsPath.nil : (Walk.nil : G.blockCutGraph.Walk r₀ r₀).IsPath)
              hadj_B₀cu (by simp [r₀])
            simpa [r₀] using h1
          have hdist_B : G.blockCutGraph.dist r₀ (.inl B) = 2 := by
            have hpath1 : (Walk.cons hadj_B₀cu .nil).IsPath := Walk.IsPath.cons .nil (by simp [r₀])
            have h1 := isTree_dist_eq_add_one_of_not_mem_support htree hpath1 hadj_cuB
              (by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, reduceCtorEq,
                List.not_mem_nil, or_self, or_false]; exact fun h ↦ hB0 (Sum.inl.inj h))
            omega
          exact hvw (hwB_eq_of_dist B hB0 cu hadj_cuB.symm (by omega))
      · rintro ⟨hvu, _⟩
        by_cases hcut_v : G.IsCutVertex v
        · let cv : G.CutVertex := ⟨v, hcut_v⟩
          obtain ⟨qcv, hqcv, _⟩ := htree.existsUnique_path r₀ (.inr cv)
          dsimp only [r₀] at qcv hqcv
          generalize hqrev : qcv.reverse = w_rev
          cases w_rev with
          | @cons _ mid _ hadj_end q₁ =>
            cases mid with
            | inr c' => exact absurd hadj_end (G.not_blockCutGraph_adj_cutVertex_cutVertex cv c')
            | inl B =>
              have hvB : v ∈ (B : Set V) :=
                (G.blockCutGraph_adj_block_cutVertex B cv).mp hadj_end.symm
              refine ⟨B, ?_, hvB⟩
              by_cases hB0 : B = B₀
              · dsimp only [wB]; rw [dite_eq_left hB0]; exact hvu
              · have hqcv_eq : qcv = q₁.reverse.append (Walk.cons hadj_end.symm .nil) := by
                  have h1 : (Walk.cons hadj_end q₁).reverse =
                      q₁.reverse.append (Walk.cons hadj_end.symm .nil) :=
                    Walk.reverse_cons hadj_end q₁
                  rw [← h1, ← hqrev, Walk.reverse_reverse]
                have hqcv_rev_path : qcv.reverse.IsPath := hqcv.reverse
                rw [hqrev] at hqcv_rev_path
                have hq₁_path : q₁.reverse.IsPath := hqcv_rev_path.of_cons.reverse
                have hcv_not_q₁ : (.inr cv : G.BlockCutVertex) ∉ q₁.reverse.support := by
                  rw [Walk.support_reverse, List.mem_reverse]
                  rw [Walk.cons_isPath_iff] at hqcv_rev_path
                  exact hqcv_rev_path.2
                have hdist_B_eq : G.blockCutGraph.dist r₀ (.inl B) = q₁.reverse.length := by
                  obtain ⟨w, hw_len⟩ :=
                    htree.connected.exists_walk_length_eq_dist (.inl B₀) (.inl B)
                  have hw_len' : w.bypass.length = G.blockCutGraph.dist (.inl B₀) (.inl B) :=
                    le_antisymm ((Walk.length_bypass_le_length w).trans_eq hw_len)
                      (SimpleGraph.dist_le w.bypass)
                  rw [(htree.existsUnique_path (.inl B₀) (.inl B)).unique hq₁_path w.bypass_isPath]
                  exact hw_len'.symm
                have hdist_cv : G.blockCutGraph.dist r₀ (.inr cv) =
                    G.blockCutGraph.dist r₀ (.inl B) + 1 := by
                  have h1 := isTree_dist_eq_add_one_of_not_mem_support htree hq₁_path
                    hadj_end.symm hcv_not_q₁
                  dsimp only [r₀]
                  omega
                obtain ⟨hadj_Cc, hadj_cB, hdc, hdb⟩ := (hparent B hB0).choose_spec.choose_spec
                dsimp only [wB]
                rw [dite_eq_right hB0]
                intro hveq
                have hc_eq_cv : (hparent B hB0).choose_spec.choose = cv := Subtype.ext hveq.symm
                rw [hc_eq_cv] at hdb
                omega
        · obtain ⟨B_set, hB_bl, hvB⟩ := G.exists_isBlock_mem v
          let B : G.BlockVertex := ⟨B_set, hB_bl⟩
          refine ⟨B, ?_, hvB⟩
          by_cases hB0 : B = B₀
          · dsimp only [wB]; rw [dite_eq_left hB0]; exact hvu
          · dsimp only [wB]; rw [dite_eq_right hB0]
            intro hveq
            exact hcut_v (hveq ▸ ((hparent B hB0).choose_spec.choose).2)
    have hsum_w : ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v =
        ∑ B : G.BlockVertex, (B : Set V).ncard * ((B : Set V).ncard - 1) := by
      rw [← hSB_biUnion, Finset.sum_biUnion hSB_disj]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      have hconst : ∑ v ∈ SB B, vertexCycleWeight G v = ∑ _v ∈ SB B, (B : Set V).ncard :=
        Finset.sum_congr rfl fun v hv ↦ by
          simp only [SB, Finset.mem_erase, Set.mem_toFinset] at hv
          exact hw_weight B hv.2 hv.1
      rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
      congr 1
      have hmem_toFinset : wB B ∈ (B : Set V).toFinset := Set.mem_toFinset.mpr (hwB_mem B)
      rw [Finset.card_erase_of_mem hmem_toFinset]
      congr 1
      exact (set_ncard_eq_card_toFinset (B : Set V)).symm
    have hbij_e : ∀ e ∈ G.edgeFinset, ∃! B : G.BlockVertex, ∀ x ∈ e, x ∈ (B : Set V) := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeFinset] at he
        obtain ⟨B, ⟨hB_bl, hpair⟩, huniq⟩ := he.existsUnique_isBlock_superset_pair
        refine ⟨⟨B, hB_bl⟩, ?_, ?_⟩
        · simp only [Sym2.mem_iff]
          exact fun x hx ↦ hx.elim (fun h ↦ h ▸ hpair (by simp)) (fun h ↦ h ▸ hpair (by simp))
        · intro B' hB'
          simp only [Sym2.mem_iff] at hB'
          ext1
          exact huniq B'.1 ⟨B'.2, fun x hx ↦ by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            exact hx.elim (fun h ↦ hB' x (Or.inl h)) (fun h ↦ hB' x (Or.inr h))⟩
    let EB : G.BlockVertex → Finset (Sym2 V) := fun B ↦
      G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ (B : Set V)
    have hEB_disj : Set.PairwiseDisjoint (Finset.univ : Finset G.BlockVertex) EB := by
      intro B₁ _ B₂ _ hne
      change Disjoint (EB B₁) (EB B₂)
      apply Finset.disjoint_left.mpr
      intro e he₁ he₂
      simp only [EB, Finset.mem_filter] at he₁ he₂
      exact hne ((hbij_e e he₁.1).unique he₁.2 he₂.2)
    have hEB_biUnion : Finset.univ.biUnion EB = G.edgeFinset := by
      ext e
      simp only [EB, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      refine ⟨fun ⟨_, he, _⟩ ↦ he, fun he ↦ ?_⟩
      obtain ⟨B, hB, _⟩ := hbij_e e he
      exact ⟨B, he, hB⟩
    have hE_card : 2 * G.edgeFinset.card =
        ∑ B : G.BlockVertex, (B : Set V).ncard * ((B : Set V).ncard - 1) := by
      rw [← hEB_biUnion, Finset.card_biUnion hEB_disj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      have hcard_eq : (EB B).card = (G.induce (B : Set V)).edgeFinset.card := by
        refine Finset.card_bij
          (fun (e : Sym2 V) (he : e ∈ EB B) ↦
            e.pmap Subtype.mk fun x hx ↦ (Finset.mem_filter.mp he).2 x hx)
          (fun e he ↦ ?_)
          (fun e₁ he₁ e₂ he₂ heq_p ↦ ?_)
          (fun e he ↦ ?_)
        · have hedge := (Finset.mem_filter.mp he).1
          rw [mem_edgeFinset] at hedge ⊢
          induction e using Sym2.ind with
          | _ a b => exact hedge
        · have h1 := congrArg (Sym2.map Subtype.val) heq_p
          simpa using h1
        · refine ⟨e.map Subtype.val, ?_, by
            induction e using Sym2.ind with
            | _ a b => rfl⟩
          simp only [EB, Finset.mem_filter, mem_edgeFinset, Sym2.mem_map] at he ⊢
          refine ⟨?_, fun x ⟨y, _, hyx⟩ ↦ hyx ▸ y.2⟩
          induction e using Sym2.ind with
          | _ a b => exact he
      have hcard_top :
          (G.induce (B : Set V)).edgeFinset.card = (Fintype.card (B : Set V)).choose 2 := by
        rw [← SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
        refine Finset.card_bij (fun e _ ↦ e) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ h) (fun e he ↦ ?_)
        · induction e using Sym2.ind with
          | _ a b =>
            rw [mem_edgeFinset] at he
            simp only [edgeFinset_top, Set.toFinset_compl, mem_compl, Set.mem_toFinset,
              Sym2.mem_diagSet, Sym2.mk_isDiag_iff]
            exact fun h ↦ he.ne (congrArg Subtype.val h)
        · refine ⟨e, ?_, rfl⟩
          induction e using Sym2.ind with
          | _ a b =>
            simp only [mem_edgeFinset, mem_edgeSet, comap_adj,
              Function.Embedding.subtype_apply] at he ⊢
            exact hbg.2 B.1 B.2 a.2 b.2 (Subtype.coe_ne_coe.mpr he)
      rw [hcard_eq, hcard_top, Nat.choose_two_right,
        Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd,
        set_ncard_eq_card_toFinset (B : Set V), Set.toFinset_card]
    exact hE_card.trans hsum_w.symm

/-- Conversely, if a finite nonempty parent-dominated block graph attains equality
`2 * |E(G)| = ∑ v ∈ univ.erase u, c(v)` at vertex `u`, then `c(u) = graphCircumference G`
(equivalently, `u` lies in a maximum-order block). -/
theorem vertexCycleWeight_eq_graphCircumference_of_isParentDominatedBlockGraph_eq
    [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpd : IsParentDominatedBlockGraph G) {u : V}
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v) :
    vertexCycleWeight G u = graphCircumference G := by
  let u₀ := circumferenceVertex G
  have heq₀ : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u₀, vertexCycleWeight G v :=
    two_mul_card_edgeFinset_eq_sum_of_isParentDominatedBlockGraph G hpd
      (vertexCycleWeight_circumferenceVertex G)
  have hsum_u : vertexCycleWeight G u + ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v =
      ∑ v ∈ Finset.univ, vertexCycleWeight G v :=
    Finset.add_sum_erase Finset.univ (vertexCycleWeight G) (Finset.mem_univ u)
  have hsum_u₀ : vertexCycleWeight G u₀ + ∑ v ∈ Finset.univ.erase u₀, vertexCycleWeight G v =
      ∑ v ∈ Finset.univ, vertexCycleWeight G v :=
    Finset.add_sum_erase Finset.univ (vertexCycleWeight G) (Finset.mem_univ u₀)
  have hwt_eq : vertexCycleWeight G u = vertexCycleWeight G u₀ := by omega
  exact hwt_eq.trans (vertexCycleWeight_circumferenceVertex G)

end ParentDominatedSufficiency

end

end Papers.arxiv_2504_01501
