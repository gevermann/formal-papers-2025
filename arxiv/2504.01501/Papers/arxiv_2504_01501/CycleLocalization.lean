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

public import Papers.arxiv_2504_01501.CycleExtremal
public import Papers.arxiv_2504_01501.CycleNoAlt
public import Papers.arxiv_2504_01501.LeafBlockAttach
import Mathlib.Tactic.Linarith

/-!
# Vertex-Based Localization of the Erdős–Gallai Cycle Theorem (Theorem 2.2)

This module completes the proof of Theorem 2.2 (`main.tex`):

- `isParentDominatedBlockGraph_of_cycleBound_eq`: necessity ("Only if part") of Theorem 2.2
  (Lemma 2.30, `main.tex`, lines 752–767), proved by strong induction on `|V(G)|` reducing
  degree-1 vertices via Remark 2.15 (`|L| > 1`) and minimum-degree-`≥ 2` graphs via Lemma 2.23
  (`cl:clique`) and exclusion of `|S| > 1`;
- `two_mul_card_edgeFinset_eq_sum_iff_isParentDominatedBlockGraph` and
  `localized_erdos_gallai_cycle`: complete Theorem 2.2
  (`|E(G)| ≤ ∑_{v ∈ V(G)} c(v)/2 - c(u)/2` with equality iff `G` is a parent-dominated block
  graph, when `c(u)` equals the circumference of `G`).
-/

namespace Papers.arxiv_2504_01501

open SimpleGraph Finset

@[expose] public section

section CliqueAndDegreeOneHelpers

variable {V : Type*}

/-- Every nonempty complete graph is a parent-dominated block graph. -/
private theorem isParentDominatedBlockGraph_of_isClique [Nonempty V]
    {G : SimpleGraph V} (hcl : G.IsClique Set.univ) :
    IsParentDominatedBlockGraph G := by
  have hconn : G.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    by_cases hab : a = b
    · subst hab; exact Reachable.refl _
    · exact Adj.reachable (hcl (Set.mem_univ a) (Set.mem_univ b) hab)
  have huniv_block : G.IsBlock Set.univ := by
    rw [isBlock_iff]
    refine ⟨(induceUnivIso G).connected_iff.mpr hconn, fun z hz ↦ ?_,
      fun _ _ _ hsub ↦ Set.Subset.antisymm hsub (Set.subset_univ _)⟩
    obtain ⟨a, b, haz, hbz, _, hall⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hz
    by_cases hab : a = b
    · subst hab
      have hmem := hall .nil
      simp at hmem
      exact haz hmem.symm
    · have hadj : (G.induce Set.univ).Adj a b :=
        hcl (Set.mem_univ (a : V)) (Set.mem_univ (b : V)) (Subtype.coe_ne_coe.mpr hab)
      have hmem := hall (Walk.cons hadj .nil)
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with rfl | rfl
      · exact haz rfl
      · exact hbz rfl
  let B₀ : G.BlockVertex := ⟨Set.univ, huniv_block⟩
  have hB_eq : ∀ B : G.BlockVertex, B = B₀ := fun B ↦
    Subtype.ext
      (B.2.eq_of_subset huniv_block.connected huniv_block.not_isCutVertex (Set.subset_univ _))
  refine ⟨⟨hconn, fun B _ ↦ hcl.subset (Set.subset_univ B)⟩, B₀, fun B ↦ by rw [hB_eq B], ?_⟩
  intro B C _ _ _ _ _ _ _ hCB_ne
  exact absurd (congrArg Sum.inl ((hB_eq C).trans (hB_eq B).symm)) hCB_ne

/-- Transport `IsCutVertex` forward along a graph isomorphism. -/
private lemma isCutVertex_of_iso {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) {x : W₁} (hx : H₁.IsCutVertex x) : H₂.IsCutVertex (e x) := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hx ⊢
  obtain ⟨a, b, hax, hbx, ⟨p⟩, hall⟩ := hx
  refine ⟨e a, e b, e.injective.ne hax, e.injective.ne hbx, ⟨p.map e.toHom⟩, fun q ↦ ?_⟩
  let q' : H₁.Walk a b := (q.map e.symm.toHom).copy (e.symm_apply_apply a) (e.symm_apply_apply b)
  have hmem := hall q'
  rw [Walk.support_copy, Walk.support_map, List.mem_map] at hmem
  obtain ⟨y, hy, hyx⟩ := hmem
  have : y = e x := by simpa using congrArg e hyx
  exact this ▸ hy

/-- Transport `IsBlock` forward along a graph isomorphism. -/
private lemma isBlock_image_of_iso {W₁ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂)
    {B : Set W₁} (hB : H₁.IsBlock B) : H₂.IsBlock (e '' B) := by
  let eB : H₁.induce B ≃g H₂.induce (e '' B) :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y ↦ ⟨e.symm y.1, by
            rcases y.2 with ⟨x, hx, hxy⟩
            rw [← hxy, e.symm_apply_apply]
            exact hx⟩
          left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
      map_rel_iff' := by
        intro a b
        simp only [comap_adj, Function.Embedding.subtype_apply, Equiv.coe_fn_mk,
          RelIso.map_rel_iff] }
  rw [isBlock_iff]
  refine ⟨eB.connected_iff.mp hB.connected, fun z hz ↦ ?_, fun {C} hC_conn hC_nocut hsub ↦ ?_⟩
  · exact hB.not_isCutVertex (eB.symm z) (by simpa using isCutVertex_of_iso eB.symm hz)
  · let D : Set W₁ := e.symm '' C
    let eD : H₁.induce D ≃g H₂.induce C :=
      { toEquiv :=
          { toFun := fun x ↦ ⟨e x.1, by
              rcases x.2 with ⟨y, hy, hyx⟩
              rw [← hyx, e.apply_symm_apply]
              exact hy⟩
            invFun := fun y ↦ ⟨e.symm y.1, ⟨y.1, y.2, rfl⟩⟩
            left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
            right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
        map_rel_iff' := by
          intro a b
          simp only [comap_adj, Function.Embedding.subtype_apply, Equiv.coe_fn_mk,
            RelIso.map_rel_iff] }
    have hBD : B ⊆ D := fun x hx ↦ ⟨e x, hsub ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
    have hBD_eq : B = D :=
      hB.eq_of_subset (eD.connected_iff.symm.mp hC_conn)
        (fun w hw ↦ hC_nocut (eD w) (isCutVertex_of_iso eD hw)) hBD
    ext y
    refine ⟨fun hy ↦ hsub hy, fun hyC ↦ ?_⟩
    have hyD : e.symm y ∈ D := ⟨y, hyC, rfl⟩
    rw [← hBD_eq] at hyD
    exact ⟨e.symm y, hyD, e.apply_symm_apply y⟩

/-- Graph isomorphisms preserve `IsParentDominatedBlockGraph`. -/
private theorem isParentDominatedBlockGraph_of_iso {W₁ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂)
    (hpd : IsParentDominatedBlockGraph H₁) :
    IsParentDominatedBlockGraph H₂ := by
  obtain ⟨⟨hc₁, hcl₁⟩, B₀, hB₀_max, hdom₁⟩ := hpd
  let mapB : H₁.BlockVertex → H₂.BlockVertex :=
    fun D ↦ ⟨e '' (D : Set W₁), isBlock_image_of_iso e D.2⟩
  let invB : H₂.BlockVertex → H₁.BlockVertex := fun B ↦
    ⟨e.symm '' (B : Set W₂), isBlock_image_of_iso e.symm B.2⟩
  have hmap_inv : ∀ B : H₂.BlockVertex, mapB (invB B) = B := by
    intro B
    ext z
    simp only [mapB, invB, Set.mem_image, RelIso.apply_symm_apply, exists_exists_and_eq_and,
      exists_eq_right]
  have hinv_map : ∀ D : H₁.BlockVertex, invB (mapB D) = D := by
    intro D
    ext z
    simp only [mapB, invB, Set.mem_image, RelIso.symm_apply_apply, exists_exists_and_eq_and,
      exists_eq_right]
  have hmap_ncard : ∀ D : H₁.BlockVertex, (mapB D : Set W₂).ncard = (D : Set W₁).ncard :=
    fun D ↦ Set.ncard_image_of_injective _ e.injective
  let invBC : H₂.BlockCutVertex → H₁.BlockCutVertex := fun z ↦
    match z with
    | .inl B => .inl (invB B)
    | .inr c => .inr ⟨e.symm c.1, isCutVertex_of_iso e.symm c.2⟩
  have hinvBC_inj : Function.Injective invBC := by
    intro a b h
    rcases a with B₁ | c₁ <;> rcases b with B₂ | c₂
    · simp only [invBC, Sum.inl.injEq] at h
      exact congrArg Sum.inl (by rw [← hmap_inv B₁, ← hmap_inv B₂, h])
    · simp [invBC] at h
    · simp [invBC] at h
    · simp only [invBC, Sum.inr.injEq, Subtype.mk.injEq] at h
      exact congrArg Sum.inr (Subtype.ext (e.symm.injective h))
  let invHom : H₂.blockCutGraph →g H₁.blockCutGraph :=
    { toFun := invBC
      map_rel' := by
        intro a b hadj
        rcases a with B₁ | c₁ <;> rcases b with B₂ | c₂
        · exact absurd hadj (H₂.not_blockCutGraph_adj_block_block B₁ B₂)
        · rw [H₂.blockCutGraph_adj_block_cutVertex] at hadj
          rw [H₁.blockCutGraph_adj_block_cutVertex]
          exact ⟨c₂.1, hadj, rfl⟩
        · rw [H₂.blockCutGraph_adj_cutVertex_block] at hadj
          rw [H₁.blockCutGraph_adj_cutVertex_block]
          exact ⟨c₁.1, hadj, rfl⟩
        · exact absurd hadj (H₂.not_blockCutGraph_adj_cutVertex_cutVertex c₁ c₂) }
  refine ⟨⟨e.connected_iff.mp hc₁, fun B hB ↦ ?_⟩, mapB B₀, fun B ↦ ?_,
    fun B C c p hp hC_p hc_p hadj_Cc hadj_cB hCB_ne ↦ ?_⟩
  · have hB_pre : H₁.IsBlock (e.symm '' B) := isBlock_image_of_iso e.symm hB
    intro a ha b hb hab
    exact e.symm.map_rel_iff.mp
      (hcl₁ _ hB_pre ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (e.symm.injective.ne hab))
  · rw [← hmap_inv B, hmap_ncard, hmap_ncard]
    exact hB₀_max (invB B)
  · have hinv_B0 : invHom (.inl (mapB B₀)) = .inl B₀ := congrArg Sum.inl (hinv_map B₀)
    let q := (p.map invHom).copy hinv_B0 rfl
    have hq : q.IsPath := (Walk.isPath_copy _ _ _).mpr (hp.map hinvBC_inj)
    have hC_q : invHom (.inl C) ∈ q.support := by
      rw [Walk.support_copy, Walk.support_map]
      exact List.mem_map.mpr ⟨.inl C, hC_p, rfl⟩
    have hc_q : invHom (.inr c) ∈ q.support := by
      rw [Walk.support_copy, Walk.support_map]
      exact List.mem_map.mpr ⟨.inr c, hc_p, rfl⟩
    have hnc_B : (B : Set W₂).ncard = (invB B : Set W₁).ncard := by
      rw [← hmap_inv B, hmap_ncard, hinv_map]
    have hnc_C : (C : Set W₂).ncard = (invB C : Set W₁).ncard := by
      rw [← hmap_inv C, hmap_ncard, hinv_map]
    rw [hnc_B, hnc_C]
    exact hdom₁ (invB B) (invB C) ⟨e.symm c.1, isCutVertex_of_iso e.symm c.2⟩ q hq hC_q hc_q
      (invHom.map_rel hadj_Cc) (invHom.map_rel hadj_cB) (fun h ↦ hCB_ne (hinvBC_inj h))

/-- Every walk's penultimate vertex lies in its support. -/
private lemma penultimate_mem_support {G : SimpleGraph V}
    {a b : V} (w : G.Walk a b) : w.penultimate ∈ w.support := by
  induction w with
  | nil => simp [Walk.penultimate]
  | @cons u v c hadj q ih =>
    cases q with
    | nil => simp [Walk.penultimate]
    | @cons _ d _ hadj₂ q' =>
      exact List.mem_cons_of_mem u ih

/-- A vertex of degree at most `1` cannot lie on any simple cycle. -/
private lemma no_cycle_through_degree_le_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V} (hdeg : G.degree x ≤ 1) {a : V} {c : G.Walk a a} (hc : c.IsCycle) :
    x ∉ c.support := by
  classical
  intro hx
  let c' := c.rotate x hx
  have hc' : c'.IsCycle := hc.rotate hx
  generalize hc'_eq : c' = w
  cases w with
  | nil =>
    rw [hc'_eq] at hc'
    exact hc'.ne_nil rfl
  | @cons _ y _ hadj_xy p =>
    cases p with
    | nil => exact G.loopless.irrefl x hadj_xy
    | @cons _ z _ hadj_yz q =>
      have hadj_last : G.Adj (Walk.cons hadj_xy (Walk.cons hadj_yz q)).penultimate x :=
        (Walk.cons hadj_xy (Walk.cons hadj_yz q)).adj_penultimate (by simp)
      set u_last := (Walk.cons hadj_xy (Walk.cons hadj_yz q)).penultimate
      have hy_mem : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x y).mpr hadj_xy
      have hu_mem : u_last ∈ G.neighborFinset x :=
        (SimpleGraph.mem_neighborFinset G x u_last).mpr hadj_last.symm
      have hy_ne_u : y ≠ u_last := by
        intro hyu
        have hw_isCycle : (Walk.cons hadj_xy (Walk.cons hadj_yz q)).IsCycle := by
          rw [← hc'_eq]; exact hc'
        have hnd := hw_isCycle.support_nodup
        simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hnd
        apply hnd.1
        rw [hyu]
        cases q with
        | nil =>
          have hlen3 := hw_isCycle.three_le_length
          simp at hlen3
        | @cons _ w' _ hadj_zw' q' =>
          have hpen_eq : u_last = (Walk.cons hadj_zw' q').penultimate := rfl
          rw [hpen_eq]
          exact penultimate_mem_support (Walk.cons hadj_zw' q')
      have hcard2 : 2 ≤ (G.neighborFinset x).card :=
        Finset.one_lt_card.mpr ⟨y, hy_mem, u_last, hu_mem, hy_ne_u⟩
      rw [G.card_neighborFinset_eq_degree] at hcard2
      omega

/-- Every vertex of degree at most `1` has cycle weight `2`. -/
private lemma vertexCycleWeight_eq_two_of_degree_le_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} (hdeg : G.degree x ≤ 1) :
    vertexCycleWeight G x = 2 :=
  (vertexCycleWeight_eq_two_iff G x).mpr fun _ _ hc ↦ no_cycle_through_degree_le_one hdeg hc

/-- Lift a walk in `G` whose support avoids `x` into `G.induce {z : V | z ≠ x}`. -/
private def liftWalkAvoid {G : SimpleGraph V} {x : V} :
    ∀ {u w : V} (p : G.Walk u w), (∀ z ∈ p.support, z ≠ x) → (hu : u ≠ x) → (hw : w ≠ x) →
      (G.induce {z : V | z ≠ x}).Walk ⟨u, hu⟩ ⟨w, hw⟩
  | _, _, .nil, _, _, _ => .nil
  | u, _, .cons hadj q, hp, hu, hw =>
    Walk.cons (by exact hadj)
      (liftWalkAvoid q (fun z hz ↦ hp z (List.mem_cons_of_mem u hz))
        (hp _ (List.mem_cons_of_mem u (Walk.start_mem_support q))) hw)

private lemma liftWalkAvoid_length {G : SimpleGraph V} {x : V}
    {u w : V} (p : G.Walk u w) (hp : ∀ z ∈ p.support, z ≠ x) (hu : u ≠ x) (hw : w ≠ x) :
    (liftWalkAvoid p hp hu hw).length = p.length := by
  induction p with
  | nil => rfl
  | @cons a b c hadj q ih =>
    simp only [liftWalkAvoid, Walk.length_cons]
    exact congrArg (· + 1) (ih _ _ _)

private lemma liftWalkAvoid_support_map {G : SimpleGraph V} {x : V}
    {u w : V} (p : G.Walk u w) (hp : ∀ z ∈ p.support, z ≠ x) (hu : u ≠ x) (hw : w ≠ x) :
    (liftWalkAvoid p hp hu hw).support.map Subtype.val = p.support := by
  induction p with
  | nil => rfl
  | @cons a b c hadj q ih =>
    simp only [liftWalkAvoid, Walk.support_cons]
    exact congrArg (a :: ·) (ih _ _ _)

private lemma liftWalkAvoid_edges_map {G : SimpleGraph V} {x : V}
    {u w : V} (p : G.Walk u w) (hp : ∀ z ∈ p.support, z ≠ x) (hu : u ≠ x) (hw : w ≠ x) :
    (liftWalkAvoid p hp hu hw).edges.map (Sym2.map Subtype.val) = p.edges := by
  induction p with
  | nil => rfl
  | @cons a b c hadj q ih =>
    simp only [liftWalkAvoid, Walk.edges_cons]
    exact congrArg (s(a, _) :: ·) (ih _ _ _)

/-- Deleting a vertex of degree at most `1` preserves the cycle weight of every remaining vertex. -/
private lemma vertexCycleWeight_induce_erase_eq_of_degree_le_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} (hdeg : G.degree x ≤ 1)
    {v : V} (hv : v ≠ x) :
    vertexCycleWeight (G.induce {z : V | z ≠ x}) ⟨v, hv⟩ = vertexCycleWeight G v := by
  apply le_antisymm (vertexCycleWeight_induce_le G {z : V | z ≠ x} ⟨v, hv⟩)
  by_cases hv2 : vertexCycleWeight G v = 2
  · rw [hv2]; exact two_le_vertexCycleWeight (G.induce {z : V | z ≠ x}) ⟨v, hv⟩
  · have hgt : 2 < vertexCycleWeight G v := by have := two_le_vertexCycleWeight G v; omega
    obtain ⟨a, c, hc, hv_c, hlen⟩ := exists_isCycle_of_two_lt_vertexCycleWeight hgt
    have hx_not_c : x ∉ c.support := no_cycle_through_degree_le_one hdeg hc
    have haU : a ≠ x := fun hax ↦ hx_not_c (by subst hax; exact Walk.start_mem_support c)
    have h_avoid : ∀ z ∈ c.support, z ≠ x := fun z hz hzx ↦ hx_not_c (by subst hzx; exact hz)
    let cU := liftWalkAvoid c h_avoid haU haU
    have hcU : cU.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨?_, ?_, ?_⟩
      · rw [Walk.isTrail_def]
        have hmap_edges := liftWalkAvoid_edges_map c h_avoid haU haU
        exact (hmap_edges ▸ hc.isTrail.edges_nodup).of_map (Sym2.map Subtype.val)
      · intro hnil
        have h1 := congrArg Walk.length hnil
        rw [liftWalkAvoid_length] at h1
        simp only [Walk.length_nil] at h1
        have h3 := hc.three_le_length
        omega
      · have hsup := liftWalkAvoid_support_map c h_avoid haU haU
        have htail : cU.support.tail.map Subtype.val = c.support.tail := by
          rw [← hsup]
          cases cU.support <;> rfl
        exact (htail ▸ hc.support_nodup).of_map Subtype.val
    have hv_cU : (⟨v, hv⟩ : {z : V | z ≠ x}) ∈ cU.support := by
      have hmap := liftWalkAvoid_support_map c h_avoid haU haU
      rw [← List.mem_map_of_injective Subtype.val_injective, hmap]
      exact hv_c
    have hle := le_vertexCycleWeight hcU hv_cU
    rwa [liftWalkAvoid_length, hlen] at hle

/-- Deleting a degree-`1` vertex `x` reduces `|E(G)|` by `1`. -/
private lemma card_edgeFinset_eq_card_induce_erase_add_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x w : V}
    (hnb : G.neighborFinset x = {w}) :
    G.edgeFinset.card = (G.induce {z : V | z ≠ x}).edgeFinset.card + 1 := by
  classical
  have hadj_xw : G.Adj x w := by
    have : w ∈ G.neighborFinset x := by rw [hnb]; exact Finset.mem_singleton_self w
    exact (SimpleGraph.mem_neighborFinset G x w).mp this
  have hpart := card_edgeFinset_eq_card_incidentEdges_add_induce G ({x} : Finset V)
  have hinc_eq : incidentEdges G ({x} : Finset V) = {s(x, w)} := by
    ext e
    simp only [mem_incidentEdges_iff, mem_edgeFinset, Finset.mem_singleton, exists_eq_left]
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mem_iff, Sym2.eq_iff]
      constructor
      · rintro ⟨hadj, rfl | rfl⟩
        · have hb : b ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x b).mpr hadj
          rw [hnb, Finset.mem_singleton] at hb
          exact Or.inl ⟨rfl, hb⟩
        · have ha : a ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x a).mpr hadj.symm
          rw [hnb, Finset.mem_singleton] at ha
          exact Or.inr ⟨ha, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hadj_xw, Or.inl rfl⟩
        · exact ⟨hadj_xw.symm, Or.inr rfl⟩
  have hind_card : (G.induce {v : V | v ∉ ({x} : Finset V)}).edgeFinset.card =
      (G.induce {z : V | z ≠ x}).edgeFinset.card := by
    refine Finset.card_bij
      (fun e _ ↦ e.map fun u ↦ ⟨u.1, by simpa using u.2⟩)
      (fun e he ↦ ?_)
      (fun e₁ _ e₂ _ h ↦ ?_)
      (fun e he ↦ ?_)
    · induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeFinset] at he ⊢
        exact he
    · have hval := congrArg (Sym2.map Subtype.val) h
      have h1 : (e₁.map fun u ↦ (⟨u.1, by simpa using u.2⟩ : {z : V | z ≠ x})).map Subtype.val =
          e₁.map Subtype.val := by
        induction e₁ using Sym2.ind with
        | _ a₁ b₁ => rfl
      have h2 : (e₂.map fun u ↦ (⟨u.1, by simpa using u.2⟩ : {z : V | z ≠ x})).map Subtype.val =
          e₂.map Subtype.val := by
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ => rfl
      rw [h1, h2] at hval
      exact Sym2.map.injective Subtype.val_injective hval
    · refine ⟨e.map fun u ↦ ⟨u.1, by
        have hu := u.2
        simp only [Set.mem_ofPred_eq, Finset.mem_singleton] at hu ⊢
        exact hu⟩, ?_, ?_⟩
      · induction e using Sym2.ind with
        | _ a b =>
          rw [mem_edgeFinset] at he ⊢
          exact he
      · induction e using Sym2.ind with
        | _ a b => rfl
  rw [hpart, hinc_eq, Finset.card_singleton, hind_card, Nat.add_comm]

/-- In a finite connected graph on at least `2` vertices, any vertex `w` lies in at least one
block, and every block has cardinality at least `2`. -/
theorem exists_isBlock_mem_two_le_ncard {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hconn : H.Connected) (hW2 : 2 ≤ Fintype.card W) (w : W) :
    ∃ B : H.BlockVertex, w ∈ (B : Set W) ∧ 2 ≤ (B : Set W).ncard := by
  have hiso : ¬ H.IsIsolated w := by
    intro hw_iso
    obtain ⟨z, hzw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) w
    obtain ⟨p⟩ := hconn w z
    cases p with
    | nil => exact hzw rfl
    | @cons _ y _ hadj _ => exact hw_iso y hadj
  obtain ⟨B, hB, hwB⟩ := H.exists_isBlock_mem w
  have h2 : 2 ≤ B.ncard := by
    obtain ⟨b, hbB, hadj⟩ := hB.exists_adj_of_not_isIsolated_mem hiso hwB
    have hsub : ({w, b} : Set W) ⊆ B := Set.insert_subset hwB (Set.singleton_subset_iff.mpr hbB)
    exact (Set.ncard_pair hadj.ne).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite B))
  exact ⟨⟨B, hB⟩, hwB, h2⟩

/-- Inductive clique-attachment helper on an opaque subtype `U` (preventing `whnf` from unfolding
`terminalSet` inside `omega`). -/
private lemma attach_clique_of_sub_extremal {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V} {L : Finset V}
    (hL_ne : L.Nonempty) (hw_not_L : w ∉ L) (hu_not_L : u ∉ L)
    (hcl : G.IsClique (insert w (L : Set V)))
    (hno_out : ∀ x ∈ L, ∀ y : V, G.Adj x y → y ∈ insert w (L : Set V))
    (U : Set V) [Fintype U] [DecidableEq U]
    (hU_def : ∀ z : V, z ∈ U ↔ z ∉ L)
    (heq_sub : 2 * (G.induce U).edgeFinset.card =
      ∑ x ∈ Finset.univ.erase (⟨u, (hU_def u).mpr hu_not_L⟩ : U),
        vertexCycleWeight (G.induce U) x)
    (hcw_w_eq : w ≠ u →
      vertexCycleWeight (G.induce U) ⟨w, (hU_def w).mpr hw_not_L⟩ = vertexCycleWeight G w)
    (hpd_sub : 2 ≤ Fintype.card U → Nonempty U → IsParentDominatedBlockGraph (G.induce U)) :
    IsParentDominatedBlockGraph G := by
  classical
  have huU : u ∈ U := (hU_def u).mpr hu_not_L
  have hwU : w ∈ U := (hU_def w).mpr hw_not_L
  by_cases hU1 : Fintype.card U ≤ 1
  · refine isParentDominatedBlockGraph_of_isClique fun a _ b _ hab ↦ ?_
    have ha_in : a ∈ insert w (L : Set V) := by
      by_cases haL : a ∈ L
      · exact Or.inr haL
      · have ha_eq_u : (⟨a, (hU_def a).mpr haL⟩ : U) = ⟨u, huU⟩ :=
          Fintype.card_le_one_iff.mp hU1 _ _
        have hw_eq_u : (⟨w, hwU⟩ : U) = ⟨u, huU⟩ :=
          Fintype.card_le_one_iff.mp hU1 _ _
        exact Or.inl ((congrArg Subtype.val ha_eq_u).trans (congrArg Subtype.val hw_eq_u).symm)
    have hb_in : b ∈ insert w (L : Set V) := by
      by_cases hbL : b ∈ L
      · exact Or.inr hbL
      · have hb_eq_u : (⟨b, (hU_def b).mpr hbL⟩ : U) = ⟨u, huU⟩ :=
          Fintype.card_le_one_iff.mp hU1 _ _
        have hw_eq_u : (⟨w, hwU⟩ : U) = ⟨u, huU⟩ :=
          Fintype.card_le_one_iff.mp hU1 _ _
        exact Or.inl ((congrArg Subtype.val hb_eq_u).trans (congrArg Subtype.val hw_eq_u).symm)
    exact hcl ha_in hb_in hab
  · have hU2 : 2 ≤ Fintype.card U := by omega
    let G₁ := G.induce U
    let u₁ : U := ⟨u, huU⟩
    have hne_U : Nonempty U := ⟨u₁⟩
    have hpd₁ : IsParentDominatedBlockGraph G₁ := hpd_sub hU2 hne_U
    have hdom_case :
        (∃ B_w : G₁.BlockVertex,
          ⟨w, hwU⟩ ∈ (B_w : Set U) ∧
          (insert w (L : Set V)).ncard ≤ (B_w : Set U).ncard) ∨
        (∃ B_w : G₁.BlockVertex,
          ⟨w, hwU⟩ ∈ (B_w : Set U) ∧
          ∀ D : G₁.BlockVertex, (D : Set U).ncard ≤ (B_w : Set U).ncard) := by
      by_cases hwu : w = u
      · right
        have hcw_u1 : vertexCycleWeight G₁ u₁ = graphCircumference G₁ :=
          vertexCycleWeight_eq_graphCircumference_of_isParentDominatedBlockGraph_eq G₁ hpd₁ heq_sub
        have hw_eq_u1 : (⟨w, hwU⟩ : U) = u₁ := Subtype.ext hwu
        rw [hw_eq_u1]
        by_cases hcirc2 : graphCircumference G₁ = 2
        · obtain ⟨B_w, hwBw, _⟩ := exists_isBlock_mem_two_le_ncard hpd₁.1.1 hU2 u₁
          refine ⟨B_w, hwBw, fun D ↦ ?_⟩
          by_contra hgt
          push Not at hgt
          have hD2 : 2 ≤ (D : Set U).ncard := by omega
          obtain ⟨z, hzD⟩ :=
            Set.nonempty_of_ncard_ne_zero (by omega : (D : Set U).ncard ≠ 0)
          have hle_cz := block_ncard_le_vertexCycleWeight_of_isClique (hpd₁.1.2 D.1 D.2) hD2 hzD
          have hle_circ := hle_cz.trans (vertexCycleWeight_le_graphCircumference G₁ z)
          omega
        · have hcirc_gt2 : 2 < graphCircumference G₁ := by
            have := two_le_vertexCycleWeight G₁ u₁; omega
          have hcw_gt2 : 2 < vertexCycleWeight G₁ u₁ := hcw_u1.symm ▸ hcirc_gt2
          obtain ⟨a, c, hc, hu1_c, hlen⟩ := exists_isCycle_of_two_lt_vertexCycleWeight hcw_gt2
          obtain ⟨B_set, hB_bl, hsub_B⟩ := exists_isBlock_superset_cycle_support hc
          have hle_B : graphCircumference G₁ ≤ B_set.ncard := by
            rw [← hcw_u1, ← hlen]
            have hsp_card : c.support.tail.toFinset.card = c.length := by
              rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail,
                Walk.length_support]
              omega
            have hsub_fin : (c.support.tail.toFinset : Set U) ⊆ B_set := by
              intro y hy
              simp only [Finset.mem_coe, List.mem_toFinset] at hy
              exact hsub_B y (List.mem_of_mem_tail hy)
            have hnc_fin : (c.support.tail.toFinset : Set U).ncard =
                c.support.tail.toFinset.card := Set.ncard_coe_finset _
            calc c.length
                = c.support.tail.toFinset.card := hsp_card.symm
              _ = (c.support.tail.toFinset : Set U).ncard := hnc_fin.symm
              _ ≤ B_set.ncard := Set.ncard_le_ncard hsub_fin (Set.toFinite B_set)
          have h3_B : 3 ≤ ((⟨B_set, hB_bl⟩ : G₁.BlockVertex) : Set U).ncard :=
            lt_of_lt_of_le hcirc_gt2 hle_B
          refine ⟨⟨B_set, hB_bl⟩, hsub_B u₁ hu1_c, fun D ↦ ?_⟩
          by_cases hD2 : (D : Set U).ncard ≤ 2
          · exact hD2.trans (by omega)
          · have hD_ge2 : 2 ≤ (D : Set U).ncard := by omega
            obtain ⟨z, hzD⟩ :=
              Set.nonempty_of_ncard_ne_zero (by omega : (D : Set U).ncard ≠ 0)
            have hle :=
              (block_ncard_le_vertexCycleWeight_of_isClique (hpd₁.1.2 D.1 D.2) hD_ge2 hzD).trans
                (vertexCycleWeight_le_graphCircumference G₁ z)
            exact hle.trans hle_B
      · left
        by_cases hL1 : L.card ≤ 1
        · have hL_eq1 : L.card = 1 := by have := hL_ne.card_pos; omega
          obtain ⟨y, hyL⟩ := Finset.card_eq_one.mp hL_eq1
          have hnc2 : (insert w (L : Set V)).ncard = 2 := by
            simp only [hyL, Finset.coe_singleton]
            exact Set.ncard_pair (fun h ↦ hw_not_L (h ▸ (by simp [hyL])))
          obtain ⟨B_w, hwBw, h2_le_Bw⟩ := exists_isBlock_mem_two_le_ncard hpd₁.1.1 hU2 ⟨w, hwU⟩
          exact ⟨B_w, hwBw, by omega⟩
        · have hL2 : 2 ≤ L.card := by omega
          have hnc3 : 3 ≤ (insert w (L : Set V)).ncard := by
            have hcoe : (insert w (L : Set V)) = ((insert w L : Finset V) : Set V) := by
              ext z; simp
            rw [hcoe, Set.ncard_coe_finset, Finset.card_insert_of_notMem hw_not_L]
            omega
          have hBnew_le_cw : (insert w (L : Set V)).ncard ≤ vertexCycleWeight G w :=
            block_ncard_le_vertexCycleWeight_of_isClique hcl (by omega) (Or.inl rfl)
          have hcw_w : vertexCycleWeight G₁ ⟨w, hwU⟩ = vertexCycleWeight G w := hcw_w_eq hwu
          have hgt2 : 2 < vertexCycleWeight G₁ ⟨w, hwU⟩ := by omega
          obtain ⟨a, c, hc, hw1_c, hlen⟩ := exists_isCycle_of_two_lt_vertexCycleWeight hgt2
          obtain ⟨B_set, hB_bl, hsub_B⟩ := exists_isBlock_superset_cycle_support hc
          have hle_B : vertexCycleWeight G₁ ⟨w, hwU⟩ ≤ B_set.ncard := by
            rw [← hlen]
            have hsp_card : c.support.tail.toFinset.card = c.length := by
              rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail,
                Walk.length_support]
              omega
            have hsub_fin : (c.support.tail.toFinset : Set U) ⊆ B_set := by
              intro y hy
              simp only [Finset.mem_coe, List.mem_toFinset] at hy
              exact hsub_B y (List.mem_of_mem_tail hy)
            have hnc_fin : (c.support.tail.toFinset : Set U).ncard =
                c.support.tail.toFinset.card := Set.ncard_coe_finset _
            calc c.length
                = c.support.tail.toFinset.card := hsp_card.symm
              _ = (c.support.tail.toFinset : Set U).ncard := hnc_fin.symm
              _ ≤ B_set.ncard := Set.ncard_le_ncard hsub_fin (Set.toFinite B_set)
          exact ⟨⟨B_set, hB_bl⟩, hsub_B ⟨w, hwU⟩ hw1_c,
            (hBnew_le_cw.trans_eq hcw_w.symm).trans hle_B⟩
    let h_iso : G₁ ≃g G.induce {z : V | z ∉ L} :=
      { toEquiv := Equiv.subtypeEquivRight hU_def
        map_rel_iff' := Iff.rfl }
    have hpd_goal : IsParentDominatedBlockGraph (G.induce {z : V | z ∉ L}) :=
      isParentDominatedBlockGraph_of_iso h_iso hpd₁
    have hU2' : 2 ≤ Fintype.card {z : V | z ∉ L} := by
      rw [← Fintype.card_congr h_iso.toEquiv]; exact hU2
    have hdom_goal :
        (∃ B_w : (G.induce {z : V | z ∉ L}).BlockVertex,
          ⟨w, hw_not_L⟩ ∈ (B_w : Set {z : V | z ∉ L}) ∧
          (insert w (L : Set V)).ncard ≤ (B_w : Set {z : V | z ∉ L}).ncard) ∨
        (∃ B_w : (G.induce {z : V | z ∉ L}).BlockVertex,
          ⟨w, hw_not_L⟩ ∈ (B_w : Set {z : V | z ∉ L}) ∧
          ∀ D : (G.induce {z : V | z ∉ L}).BlockVertex,
            (D : Set {z : V | z ∉ L}).ncard ≤ (B_w : Set {z : V | z ∉ L}).ncard) := by
      rcases hdom_case with ⟨B_w, hwBw, hle⟩ | ⟨B_w, hwBw, hmax⟩
      · left
        let B_w' : (G.induce {z : V | z ∉ L}).BlockVertex :=
          ⟨h_iso '' (B_w : Set U), isBlock_image_of_iso h_iso B_w.2⟩
        have hw' : (⟨w, hw_not_L⟩ : {z : V | z ∉ L}) ∈ (B_w' : Set {z : V | z ∉ L}) :=
          ⟨⟨w, hwU⟩, hwBw, Subtype.ext rfl⟩
        have hnc : (B_w' : Set {z : V | z ∉ L}).ncard = (B_w : Set U).ncard :=
          Set.ncard_image_of_injective _ h_iso.injective
        exact ⟨B_w', hw', hnc ▸ hle⟩
      · right
        let B_w' : (G.induce {z : V | z ∉ L}).BlockVertex :=
          ⟨h_iso '' (B_w : Set U), isBlock_image_of_iso h_iso B_w.2⟩
        have hw' : (⟨w, hw_not_L⟩ : {z : V | z ∉ L}) ∈ (B_w' : Set {z : V | z ∉ L}) :=
          ⟨⟨w, hwU⟩, hwBw, Subtype.ext rfl⟩
        have hnc : (B_w' : Set {z : V | z ∉ L}).ncard = (B_w : Set U).ncard :=
          Set.ncard_image_of_injective _ h_iso.injective
        refine ⟨B_w', hw', fun D ↦ ?_⟩
        let D₀ : G₁.BlockVertex :=
          ⟨h_iso.symm '' (D : Set {z : V | z ∉ L}), isBlock_image_of_iso h_iso.symm D.2⟩
        have hnc_D : (D : Set {z : V | z ∉ L}).ncard = (D₀ : Set U).ncard :=
          (Set.ncard_image_of_injective _ h_iso.symm.injective).symm
        rw [hnc, hnc_D]
        exact hmax D₀
    exact isParentDominatedBlockGraph_of_attach_clique hL_ne hw_not_L hcl hno_out
      hU2' hpd_goal hdom_goal

end CliqueAndDegreeOneHelpers

universe u

section Theorem22Necessity

/-- Minimum-degree-`≥ 2` inductive step for parent-dominated block graph necessity. -/
private theorem isParentDominatedBlockGraph_step_minDegree_ge_two {V : Type u}
    [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v)
    (hdeg_all : ∀ v : V, 2 ≤ G.degree v)
    (ih : ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W],
      Fintype.card W < Fintype.card V →
      ∀ (H : SimpleGraph W) [DecidableRel H.Adj] (w₀ : W),
        2 * H.edgeFinset.card = ∑ x ∈ Finset.univ.erase w₀, vertexCycleWeight H x →
        IsParentDominatedBlockGraph H) :
    IsParentDominatedBlockGraph G := by
  classical
  have hu_pos : 0 < G.degree u := by have := hdeg_all u; omega
  obtain ⟨P, hP, hP2⟩ := exists_isLongestStartPath_two_le_of_degree_pos G hu_pos
  have hL2 : 2 ≤ (terminalSet G P).card :=
    two_le_card_terminalSet_of_minDegree_ge_two hdeg_all hP hP2
  set v₀ := P.getLast hP.1.1
  have hS_not_gt : ¬ (1 < (extNeighbors G P v₀).card) :=
    not_one_lt_card_extNeighbors_of_cycleBound_eq heq hP hP2
  have hv₀L : v₀ ∈ terminalSet G P := getLast_mem_terminalSet G hP.1.1
  have hv₀_ext : v₀ ∈ extTerminalSet G P := Finset.mem_union_left _ hv₀L
  have hP_term : isTerminalPath G P v₀ P :=
    Or.inl ⟨hv₀L, Relation.ReflTransGen.refl, List.getLast?_eq_some_getLast hP.1.1⟩
  set w := pivotVertex G P v₀ P
  have hw_mem : w ∈ extNeighbors G P v₀ :=
    pivotVertex_mem_extNeighbors heq hP hP2 hv₀_ext hP_term
  have hS1 : (extNeighbors G P v₀).card = 1 := by
    have hpos : 1 ≤ (extNeighbors G P v₀).card := Finset.card_pos.mpr ⟨w, hw_mem⟩
    omega
  obtain ⟨htw_empty, _, hcl, _⟩ :=
    clique_structure_of_card_extNeighbors_eq_one heq hP hP2 hL2 hS1
  have hext_eq_L : extTerminalSet G P = terminalSet G P := by
    simp [extTerminalSet_def, htw_empty]
  have hw_not_ext : w ∉ extTerminalSet G P := by
    have := hw_mem
    rw [← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hv₀_ext, Finset.mem_sdiff] at this
    exact this.2
  have hw_not_L : w ∉ terminalSet G P := hext_eq_L ▸ hw_not_ext
  have hL_ne : (terminalSet G P).Nonempty := Finset.card_pos.mp (by omega)
  have hno_out : ∀ x ∈ terminalSet G P, ∀ y : V, G.Adj x y →
      y ∈ insert w (terminalSet G P : Set V) := by
    intro x hxL y hadj_xy
    have hx_ext : x ∈ extTerminalSet G P := Finset.mem_union_left _ hxL
    have hdeg_x : G.degree x = (terminalSet G P).card :=
      ((eq_conditions_of_cycleBound_eq heq hP hP2).1 x hx_ext).2
    have hsub : insert w (terminalSet G P \ {x}) ⊆ G.neighborFinset x := by
      intro z hz
      rw [mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at hz
      rcases hz with rfl | ⟨hzL, hzx⟩
      · exact hcl (Or.inr hxL) (Or.inl rfl) (fun h ↦ hw_not_L (h ▸ hxL))
      · exact hcl (Or.inr hxL) (Or.inr hzL) (Ne.symm hzx)
    have hcard_lhs : (insert w (terminalSet G P \ {x})).card = (terminalSet G P).card := by
      have hw_not_sd : w ∉ terminalSet G P \ {x} :=
        fun h ↦ hw_not_L (Finset.mem_sdiff.mp h).1
      rw [Finset.card_insert_of_notMem hw_not_sd,
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hxL),
        Finset.card_singleton]
      omega
    have hnb_eq : insert w (terminalSet G P \ {x}) = G.neighborFinset x :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [G.card_neighborFinset_eq_degree, hdeg_x, hcard_lhs])
    have hy_nb : y ∈ insert w (terminalSet G P \ {x}) := by
      rw [hnb_eq, mem_neighborFinset]; exact hadj_xy
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton,
      Set.mem_insert_iff, Finset.mem_coe] at hy_nb ⊢
    rcases hy_nb with rfl | ⟨hyL, _⟩
    · exact Or.inl rfl
    · exact Or.inr hyL
  have hu_not_L : u ∉ terminalSet G P := by
    have := start_not_mem_extTerminalSet hP hP2
    rwa [hext_eq_L] at this
  have hcond2 := (eq_conditions_of_cycleBound_eq heq hP hP2).2.1
  have hcond3 := (eq_conditions_of_cycleBound_eq heq hP hP2).2.2
  have hcard_lt : Fintype.card {z : V | z ∉ extTerminalSet G P} < Fintype.card V := by
    obtain ⟨x, hxL⟩ := hL_ne
    exact Fintype.card_subtype_lt (x := x) (by simp [hext_eq_L, hxL])
  exact attach_clique_of_sub_extremal hL_ne hw_not_L hu_not_L hcl hno_out
    {z : V | z ∉ extTerminalSet G P}
    (fun z ↦ by simp [hext_eq_L])
    hcond2
    (fun hwu ↦ hcond3 w (by rwa [hext_eq_L]) hwu)
    (fun _ _ ↦ ih (Subtype (fun z : V ↦ z ∉ extTerminalSet G P)) hcard_lt _ _ hcond2)

/-- Degree-`1` leaf inductive step for parent-dominated block graph necessity. -/
private theorem isParentDominatedBlockGraph_step_degree_one {V : Type u}
    [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v)
    (x : V) (hx_deg1 : G.degree x = 1)
    (ih : ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W],
      Fintype.card W < Fintype.card V →
      ∀ (H : SimpleGraph W) [DecidableRel H.Adj] (w₀ : W),
        2 * H.edgeFinset.card = ∑ z ∈ Finset.univ.erase w₀, vertexCycleWeight H z →
        IsParentDominatedBlockGraph H) :
    IsParentDominatedBlockGraph G := by
  classical
  obtain ⟨w, hnb_x⟩ := Finset.card_eq_one.mp
    (by rw [G.card_neighborFinset_eq_degree]; exact hx_deg1)
  have hadj_xw : G.Adj x w := by
    have : w ∈ G.neighborFinset x := by rw [hnb_x]; exact Finset.mem_singleton_self w
    exact (SimpleGraph.mem_neighborFinset G x w).mp this
  have hwx : w ≠ x := hadj_xw.ne.symm
  by_cases hV2 : Fintype.card V ≤ 2
  · refine isParentDominatedBlockGraph_of_isClique fun a _ b _ hab ↦ ?_
    have ha_xw : a = x ∨ a = w := by
      by_contra h
      push Not at h
      have hsub : ({a, x, w} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
      have hc3 : ({a, x, w} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h.1, h.2]),
            Finset.card_insert_of_notMem (by simp [hwx.symm]),
            Finset.card_singleton]
      omega
    have hb_xw : b = x ∨ b = w := by
      by_contra h
      push Not at h
      have hsub : ({b, x, w} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
      have hc3 : ({b, x, w} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h.1, h.2]),
            Finset.card_insert_of_notMem (by simp [hwx.symm]),
            Finset.card_singleton]
      omega
    rcases ha_xw with rfl | rfl <;> rcases hb_xw with rfl | rfl
    · exact absurd rfl hab
    · exact hadj_xw
    · exact hadj_xw.symm
    · exact absurd rfl hab
  let G₁ := G.induce {z : V | z ≠ x}
  have hcard_lt : Fintype.card {z : V | z ≠ x} < Fintype.card V :=
    Fintype.card_subtype_lt (x := x) (by simp)
  have hL_ne : ({x} : Finset V).Nonempty := Finset.singleton_nonempty x
  have hw_not_L : w ∉ ({x} : Finset V) := by simp [hwx]
  have hcl : G.IsClique (insert w (({x} : Finset V) : Set V)) := by
    intro a ha b hb hab
    simp only [Set.mem_insert_iff, Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hadj_xw.symm
    · exact hadj_xw
    · exact absurd rfl hab
  have hno_out : ∀ z ∈ ({x} : Finset V), ∀ y : V, G.Adj z y →
      y ∈ insert w (({x} : Finset V) : Set V) := by
    intro z hz y hadj_zy
    rw [Finset.mem_singleton] at hz
    subst hz
    have hy_nb : y ∈ G.neighborFinset z := (SimpleGraph.mem_neighborFinset G z y).mpr hadj_zy
    rw [hnb_x, Finset.mem_singleton] at hy_nb
    exact Or.inl hy_nb
  have hE_eq : G.edgeFinset.card = G₁.edgeFinset.card + 1 :=
    card_edgeFinset_eq_card_induce_erase_add_one hnb_x
  by_cases hxu : x = u
  · subst hxu
    let w₁ : {z : V | z ≠ x} := ⟨w, hwx⟩
    have hne_U : Nonempty {z : V | z ≠ x} := ⟨w₁⟩
    have hbound_w1 := two_mul_card_edgeFinset_le_sum_vertexCycleWeight_sub G₁ w₁
    have hcw_w1 : 2 ≤ vertexCycleWeight G₁ w₁ := two_le_vertexCycleWeight G₁ w₁
    have hsum_eq : ∑ v ∈ Finset.univ.erase x, vertexCycleWeight G v =
        ∑ y : {z : V | z ≠ x}, vertexCycleWeight G₁ y := by
      refine Finset.sum_bij
        (fun (v : V) (hv : v ∈ Finset.univ.erase x) ↦
          (⟨v, (Finset.mem_erase.mp hv).1⟩ : {z : V | z ≠ x}))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun y _ ↦ ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩, rfl⟩)
        (fun v hv ↦ (vertexCycleWeight_induce_erase_eq_of_degree_le_one
          (by omega) (Finset.mem_erase.mp hv).1).symm)
    have hsum_split : ∑ y : {z : V | z ≠ x}, vertexCycleWeight G₁ y =
        vertexCycleWeight G₁ w₁ + ∑ y ∈ Finset.univ.erase w₁, vertexCycleWeight G₁ y :=
      (Finset.add_sum_erase Finset.univ (vertexCycleWeight G₁) (Finset.mem_univ w₁)).symm
    have heq₁ : 2 * G₁.edgeFinset.card =
        ∑ y ∈ Finset.univ.erase w₁, vertexCycleWeight G₁ y := by
      omega
    have hpd₁ : IsParentDominatedBlockGraph G₁ :=
      ih (Subtype (fun z : V ↦ z ≠ x)) hcard_lt G₁ w₁ heq₁
    have hU2 : 2 ≤ Fintype.card {z : V | z ≠ x} := by
      have hcard_eq : Fintype.card {z : V | z ≠ x} = Fintype.card V - 1 := by
        simp [Finset.filter_ne']
      omega
    obtain ⟨B_w, hwBw, h2_le_Bw⟩ := exists_isBlock_mem_two_le_ncard hpd₁.1.1 hU2 w₁
    let h_iso : G₁ ≃g G.induce {z : V | z ∉ ({x} : Finset V)} :=
      { toEquiv := Equiv.subtypeEquivRight fun z ↦ by simp
        map_rel_iff' := Iff.rfl }
    have hpd_goal : IsParentDominatedBlockGraph (G.induce {z : V | z ∉ ({x} : Finset V)}) :=
      isParentDominatedBlockGraph_of_iso h_iso hpd₁
    have hU2' : 2 ≤ Fintype.card {z : V | z ∉ ({x} : Finset V)} := by
      rw [← Fintype.card_congr h_iso.toEquiv]; exact hU2
    let B_w' : (G.induce {z : V | z ∉ ({x} : Finset V)}).BlockVertex :=
      ⟨h_iso '' (B_w : Set {z : V | z ≠ x}), isBlock_image_of_iso h_iso B_w.2⟩
    have hw_Bw' : (⟨w, hw_not_L⟩ : {z : V | z ∉ ({x} : Finset V)}) ∈ (B_w' : Set _) :=
      ⟨w₁, hwBw, Subtype.ext rfl⟩
    have hnc_Bw' : (B_w' : Set {z : V | z ∉ ({x} : Finset V)}).ncard =
        (B_w : Set {z : V | z ≠ x}).ncard :=
      Set.ncard_image_of_injective _ h_iso.injective
    have hBnew_ncard : (insert w (({x} : Finset V) : Set V)).ncard = 2 := by
      simp only [Finset.coe_singleton]; exact Set.ncard_pair hwx
    exact isParentDominatedBlockGraph_of_attach_clique hL_ne hw_not_L hcl hno_out
      hU2' hpd_goal (Or.inl ⟨B_w', hw_Bw', by omega⟩)
  · have hu_not_L : u ∉ ({x} : Finset V) := by simp [Ne.symm hxu]
    have hcw_x : vertexCycleWeight G x = 2 :=
      vertexCycleWeight_eq_two_of_degree_le_one (by omega)
    have hx_erase : x ∈ Finset.univ.erase u :=
      Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩
    have hsum_split : ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v =
        vertexCycleWeight G x +
          ∑ v ∈ (Finset.univ.erase u).erase x, vertexCycleWeight G v :=
      (Finset.add_sum_erase (Finset.univ.erase u) (vertexCycleWeight G) hx_erase).symm
    let u₁ : {z : V | z ≠ x} := ⟨u, Ne.symm hxu⟩
    have hsum_U : ∑ v ∈ (Finset.univ.erase u).erase x, vertexCycleWeight G v =
        ∑ y ∈ Finset.univ.erase u₁, vertexCycleWeight G₁ y := by
      refine Finset.sum_bij
        (fun (v : V) (hv : v ∈ (Finset.univ.erase u).erase x) ↦
          (⟨v, (Finset.mem_erase.mp hv).1⟩ : {z : V | z ≠ x}))
        (fun v hv ↦ by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv ⊢
          exact fun h ↦ hv.2 (congrArg Subtype.val h))
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun y hy ↦ by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy ⊢
          exact ⟨y.1, ⟨y.2, fun h ↦ hy (Subtype.ext h)⟩, rfl⟩)
        (fun v hv ↦ (vertexCycleWeight_induce_erase_eq_of_degree_le_one
          (by omega) (Finset.mem_erase.mp hv).1).symm)
    have heq₁ : 2 * G₁.edgeFinset.card =
        ∑ y ∈ Finset.univ.erase u₁, vertexCycleWeight G₁ y := by
      omega
    exact attach_clique_of_sub_extremal hL_ne hw_not_L hu_not_L hcl hno_out
      {z : V | z ≠ x}
      (fun z ↦ by simp)
      heq₁
      (fun _ ↦ vertexCycleWeight_induce_erase_eq_of_degree_le_one (by omega) hwx)
      (fun _ _ ↦ ih (Subtype (fun z : V ↦ z ≠ x)) hcard_lt G₁ u₁ heq₁)

/-- Any finite nonempty simple graph attaining equality `2 * |E(G)| = ∑_{v ≠ u} c(v)` is a
parent-dominated block graph. -/
theorem isParentDominatedBlockGraph_of_cycleBound_eq {V : Type u}
    [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v) :
    IsParentDominatedBlockGraph G := by
  classical
  by_cases hV1 : Fintype.card V ≤ 1
  · refine isParentDominatedBlockGraph_of_isClique fun a _ b _ hab ↦ ?_
    exact absurd (Fintype.card_le_one_iff.mp hV1 a b) hab
  · have hV2 : 2 ≤ Fintype.card V := by omega
    have hconn : G.Connected := connected_of_cycleBound_eq heq
    by_cases hV2_eq : Fintype.card V = 2
    · refine isParentDominatedBlockGraph_of_isClique fun a _ b _ hab ↦ ?_
      obtain ⟨p⟩ := hconn a b
      cases p with
      | nil => exact absurd rfl hab
      | @cons _ y _ hadj_ay q =>
        have hyb : y = b := by
          by_contra hyb
          have h3 : 3 ≤ Fintype.card V := by
            have hsub : ({a, y, b} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
            have hay : a ≠ y := hadj_ay.ne
            rw [Finset.card_insert_of_notMem (by simp [hay, hab]),
              Finset.card_insert_of_notMem (by simp [hyb]), Finset.card_singleton] at hsub
            omega
          omega
        exact hyb ▸ hadj_ay
    · by_cases hdeg_all : ∀ v : V, 2 ≤ G.degree v
      · exact isParentDominatedBlockGraph_step_minDegree_ge_two G u heq hdeg_all
          fun W _ _ _ _ H _ w₀ heqH ↦ isParentDominatedBlockGraph_of_cycleBound_eq H w₀ heqH
      · push Not at hdeg_all
        obtain ⟨x, hx_lt2⟩ := hdeg_all
        have hx_pos : 0 < G.degree x := by
          obtain ⟨z, hzx⟩ := Fintype.exists_ne_of_one_lt_card hV2 x
          obtain ⟨p⟩ := hconn x z
          cases p with
          | nil => exact absurd rfl hzx
          | @cons _ y _ hadj _ =>
            rw [← G.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset G x y).mpr hadj⟩
        have hx_deg1 : G.degree x = 1 := by omega
        exact isParentDominatedBlockGraph_step_degree_one G u heq x hx_deg1
          fun W _ _ _ _ H _ w₀ heqH ↦ isParentDominatedBlockGraph_of_cycleBound_eq H w₀ heqH
termination_by Fintype.card V

end Theorem22Necessity

section MainTheorems

variable {V : Type*}

/-- Doubled integer equality characterization for the vertex-localized cycle bound: when `c(u)`
equals the circumference of `G`, `2 * |E(G)| = ∑_{v ≠ u} c(v)` holds if and only if `G` is a
parent-dominated block graph. -/
theorem two_mul_card_edgeFinset_eq_sum_iff_isParentDominatedBlockGraph
    [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u : V} (hc_u : vertexCycleWeight G u = graphCircumference G) :
    2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v ↔
      IsParentDominatedBlockGraph G :=
  ⟨isParentDominatedBlockGraph_of_cycleBound_eq G u,
   fun hpd ↦ two_mul_card_edgeFinset_eq_sum_of_isParentDominatedBlockGraph G hpd hc_u⟩

/-- Vertex-localized Erdős–Gallai cycle theorem: for a finite nonempty simple graph `G` and a
vertex `u` with `c(u) = graphCircumference G`, `|E(G)| ≤ ∑_{v ∈ V(G)} c(v) / 2 - c(u) / 2`, with
equality if and only if `G` is a parent-dominated block graph. -/
theorem localized_erdos_gallai_cycle [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u : V} (hc_u : vertexCycleWeight G u = graphCircumference G) :
    (G.edgeFinset.card : ℝ) ≤
      (∑ v : V, (vertexCycleWeight G v : ℝ) / 2) - (vertexCycleWeight G u : ℝ) / 2 ∧
    ((G.edgeFinset.card : ℝ) =
      (∑ v : V, (vertexCycleWeight G v : ℝ) / 2) - (vertexCycleWeight G u : ℝ) / 2 ↔
      IsParentDominatedBlockGraph G) := by
  classical
  refine ⟨card_edgeFinset_le_sum_vertexCycleWeight_sub_div_two G u, ?_⟩
  have hsum : (∑ v ∈ Finset.univ, (vertexCycleWeight G v : ℝ)) =
      (∑ v ∈ Finset.univ.erase u, (vertexCycleWeight G v : ℝ)) +
        (vertexCycleWeight G u : ℝ) :=
    (Finset.sum_erase_add Finset.univ (fun v ↦ (vertexCycleWeight G v : ℝ))
      (Finset.mem_univ u)).symm
  have hdiv : ∀ s : Finset V,
      (∑ v ∈ s, (vertexCycleWeight G v : ℝ) / 2) =
        (∑ v ∈ s, (vertexCycleWeight G v : ℝ)) / 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ihs => simp [Finset.sum_insert ha, ihs, add_div]
  have hdiv_u : (∑ v : V, (vertexCycleWeight G v : ℝ) / 2) =
      (∑ v ∈ Finset.univ, (vertexCycleWeight G v : ℝ)) / 2 := hdiv Finset.univ
  rw [← two_mul_card_edgeFinset_eq_sum_iff_isParentDominatedBlockGraph G hc_u]
  constructor
  · intro heq_r
    rw [hdiv_u, hsum, add_div] at heq_r
    have h1 : (2 : ℝ) * (G.edgeFinset.card : ℝ) =
        ∑ v ∈ Finset.univ.erase u, (vertexCycleWeight G v : ℝ) := by linarith
    exact_mod_cast h1
  · intro heq_n
    have h1 : (2 : ℝ) * (G.edgeFinset.card : ℝ) =
        ∑ v ∈ Finset.univ.erase u, (vertexCycleWeight G v : ℝ) := by exact_mod_cast heq_n
    rw [hdiv_u, hsum, add_div]
    linarith

end MainTheorems

end

end Papers.arxiv_2504_01501
