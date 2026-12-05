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

public import Papers.arxiv_2504_01501.BlockGraphWeights

/-!
# Attaching a Leaf Clique Block to a Parent-Dominated Block Graph

This module proves that attaching a clique `insert w L` along a single attachment vertex `w` to a
finite parent-dominated block graph `G.induce {v | v ∉ L}` (where no vertex of `L` has neighbors
outside `insert w L`) yields a parent-dominated block graph `G` whenever either:
- `|insert w L|` is at most the order of every block of `G.induce {v | v ∉ L}` containing `w`, or
- some block `B_w` containing `w` has maximum order among all blocks of `G.induce {v | v ∉ L}`
  (even if `|insert w L| > |B_w|`, in which case `insert w L` becomes the new root block).
-/

namespace Papers.arxiv_2504_01501

open SimpleGraph Finset

@[expose] public section

section LeafCliqueBlockStructure

variable {V : Type*}

private def induceSubsetIso {G : SimpleGraph V} {U : Set V} (D : Set U) :
    (G.induce U).induce D ≃g G.induce (Subtype.val '' D) where
  toFun x := ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y :=
    ⟨⟨y.1, by obtain ⟨u, _, hux⟩ := y.2; exact hux ▸ u.2⟩, by
      obtain ⟨u, hu, hux⟩ := y.2
      have heq : (⟨y.1, by obtain ⟨u', _, hux'⟩ := y.2; exact hux' ▸ u'.2⟩ : U) = u :=
        Subtype.ext hux.symm
      rwa [heq]⟩
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl
  map_rel_iff' := Iff.rfl

private def induceRestrictIso {G : SimpleGraph V} {U B : Set V} (hBU : B ⊆ U) :
    G.induce B ≃g (G.induce U).induce {u : U | (u : V) ∈ B} where
  toFun x := ⟨⟨x.1, hBU x.2⟩, x.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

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

private lemma isCutVertex_of_boundary_vertex {G : SimpleGraph V} {B C : Set V} (w : V)
    (hconn : (G.induce C).Connected) (hwC : w ∈ C)
    (h_bdry : ∀ a ∈ B, ∀ b ∉ B, G.Adj a b → a = w)
    {x y : V} (hxB : x ∈ B) (hxC : x ∈ C) (hxw : x ≠ w)
    (hy_not_B : y ∉ B) (hyC : y ∈ C) (hyw : y ≠ w) :
    (G.induce C).IsCutVertex ⟨w, hwC⟩ := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨⟨x, hxC⟩, ⟨y, hyC⟩, Subtype.coe_ne_coe.mp hxw, Subtype.coe_ne_coe.mp hyw,
    hconn ⟨x, hxC⟩ ⟨y, hyC⟩, fun p ↦ ?_⟩
  let q : G.Walk x y := p.map (Embedding.induce C).toHom
  obtain ⟨d, hd_mem, hd_fst, hd_snd⟩ := q.exists_boundary_dart B hxB hy_not_B
  have hdw : d.fst = w := h_bdry d.fst hd_fst d.snd hd_snd d.adj
  have hd_sup : d.fst ∈ (p.map (Embedding.induce C).toHom).support :=
    Walk.dart_fst_mem_support_of_mem_darts q hd_mem
  rw [Walk.support_map, List.mem_map] at hd_sup
  obtain ⟨z, hz_p, hzw⟩ := hd_sup
  have : z = ⟨w, hwC⟩ := Subtype.ext (hzw.trans hdw)
  exact this ▸ hz_p

private lemma isClique_connected_and_no_cut {G : SimpleGraph V} {B : Set V}
    (hB : B.Nonempty) (hcl : G.IsClique B) :
    (G.induce B).Connected ∧ ∀ z : B, ¬ (G.induce B).IsCutVertex z := by
  refine ⟨@Connected.mk _ (G.induce B) (fun a b ↦ ?_) ⟨⟨_, hB.some_mem⟩⟩, fun z hz ↦ ?_⟩
  · by_cases hab : a = b
    · subst hab; exact Reachable.refl _
    · exact Adj.reachable (hcl a.2 b.2 (Subtype.coe_ne_coe.mpr hab))
  · obtain ⟨a, b, haz, hbz, _, hall⟩ :=
      isCutVertex_iff_exists_forall_walk_mem_support.mp hz
    by_cases hab : a = b
    · subst hab
      have hmem := hall .nil
      simp at hmem
      exact haz hmem.symm
    · have hadj : (G.induce B).Adj a b := hcl a.2 b.2 (Subtype.coe_ne_coe.mpr hab)
      have hmem := hall (Walk.cons hadj .nil)
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with rfl | rfl
      · exact haz rfl
      · exact hbz rfl

/-- If `insert w L` is a clique and no vertex in `L` has neighbors outside `insert w L`, then
`insert w L` is a block of `G`. -/
theorem isBlock_insert_of_no_adj_outside {G : SimpleGraph V} {L : Finset V}
    (hL_ne : L.Nonempty) {w : V} (hw_not_L : w ∉ L)
    (hcl : G.IsClique (insert w (L : Set V)))
    (hno_out : ∀ x ∈ L, ∀ y : V, G.Adj x y → y ∈ insert w (L : Set V)) :
    G.IsBlock (insert w (L : Set V)) := by
  let B_new : Set V := insert w (L : Set V)
  obtain ⟨hconn, hnocut⟩ := isClique_connected_and_no_cut ⟨w, Or.inl rfl⟩ hcl
  rw [isBlock_iff]
  refine ⟨hconn, hnocut, fun {C} hC_conn hC_nocut hBC ↦ ?_⟩
  apply Set.Subset.antisymm hBC
  intro y hyC
  by_contra hy_not_B
  obtain ⟨x, hxL⟩ := hL_ne
  have hxw : x ≠ w := fun h ↦ hw_not_L (h ▸ hxL)
  have hyw : y ≠ w := fun h ↦ hy_not_B (h ▸ Or.inl rfl)
  have hbdry : ∀ a ∈ B_new, ∀ b ∉ B_new, G.Adj a b → a = w := by
    intro a haB b hbB hadj
    rcases haB with rfl | haL
    · rfl
    · exact absurd (hno_out a haL b hadj) hbB
  exact hC_nocut ⟨w, hBC (Or.inl rfl)⟩
    (isCutVertex_of_boundary_vertex w hC_conn (hBC (Or.inl rfl)) hbdry
      (Or.inr hxL) (hBC (Or.inr hxL)) hxw hy_not_B hyC hyw)

/-- Every block `D` of `G.induce {v | v ∉ L}` pushes forward to a block `Subtype.val '' D` of `G`
when `2 ≤ Fintype.card {v | v ∉ L}` and `G.induce {v | v ∉ L}` is connected. -/
theorem isBlock_image_val_of_isBlock_induce [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {L : Finset V} {w : V} (hw_not_L : w ∉ L)
    (hno_out : ∀ x ∈ L, ∀ y : V, G.Adj x y → y ∈ insert w (L : Set V))
    (hU2 : 2 ≤ Fintype.card {v : V | v ∉ L})
    (hU_conn : (G.induce {v : V | v ∉ L}).Connected)
    {D : Set {v : V | v ∉ L}} (hD : (G.induce {v : V | v ∉ L}).IsBlock D) :
    G.IsBlock (Subtype.val '' D) := by
  let U : Set V := {v : V | v ∉ L}
  let B_new : Set V := insert w (L : Set V)
  let e := induceSubsetIso (G := G) D
  have hconn : (G.induce (Subtype.val '' D)).Connected := e.connected_iff.mp hD.connected
  have hnocut : ∀ z : Subtype.val '' D, ¬ (G.induce (Subtype.val '' D)).IsCutVertex z := by
    intro z hz
    exact hD.not_isCutVertex (e.symm z) (by simpa using isCutVertex_of_iso e.symm hz)
  rw [isBlock_iff]
  refine ⟨hconn, hnocut, fun {C} hC_conn hC_nocut hDC ↦ ?_⟩
  have hC_sub_U : C ⊆ U := by
    intro x hxC
    by_contra hxL_not
    have hxL : x ∈ L := by
      simp only [U, Set.mem_ofPred_eq, not_not] at hxL_not
      exact hxL_not
    have hw_not_iso : ¬ (G.induce U).IsIsolated ⟨w, hw_not_L⟩ := by
      intro hiso
      obtain ⟨z, hzw⟩ := Fintype.exists_ne_of_one_lt_card hU2 (⟨w, hw_not_L⟩ : U)
      obtain ⟨p⟩ := hU_conn ⟨w, hw_not_L⟩ z
      cases p with
      | nil => exact hzw rfl
      | @cons _ y _ hadj _ => exact hiso y hadj
    obtain ⟨z₀, hz₀D⟩ := hD.nonempty
    obtain ⟨z₁, hz₁D, hz₁_ne⟩ : ∃ z₁ ∈ D, z₁.1 ≠ w := by
      by_cases hz₀w : z₀.1 = w
      · have hz₀_eq : z₀ = ⟨w, hw_not_L⟩ := Subtype.ext hz₀w
        obtain ⟨z₁, hz₁D, hne⟩ := (hD.nontrivial_of_not_isIsolated (hz₀_eq ▸ hz₀D)
          hw_not_iso).exists_ne ⟨w, hw_not_L⟩
        exact ⟨z₁, hz₁D, Subtype.coe_ne_coe.mpr hne⟩
      · exact ⟨z₀, hz₀D, hz₀w⟩
    have hz₁C : z₁.1 ∈ C := hDC ⟨z₁, hz₁D, rfl⟩
    have hz₁_not_B : z₁.1 ∉ B_new := by
      intro hmem
      rcases hmem with h | h
      · exact hz₁_ne h
      · exact z₁.2 h
    obtain ⟨p⟩ := hC_conn ⟨x, hxC⟩ ⟨z₁.1, hz₁C⟩
    let q : G.Walk x z₁.1 := p.map (Embedding.induce C).toHom
    obtain ⟨d, hd_mem, hd_fst, hd_snd⟩ := q.exists_boundary_dart B_new (Or.inr hxL) hz₁_not_B
    have hdw : d.fst = w := by
      rcases hd_fst with rfl | hdL
      · rfl
      · exact absurd (hno_out d.fst hdL d.snd d.adj) hd_snd
    have hd_sup : d.fst ∈ (p.map (Embedding.induce C).toHom).support :=
      Walk.dart_fst_mem_support_of_mem_darts q hd_mem
    rw [Walk.support_map, List.mem_map] at hd_sup
    obtain ⟨z_w, _, hzw⟩ := hd_sup
    have hwC : w ∈ C := hdw ▸ hzw ▸ z_w.2
    have hxw : x ≠ w := fun h ↦ hw_not_L (h ▸ hxL)
    have hbdry : ∀ a ∈ B_new, ∀ b ∉ B_new, G.Adj a b → a = w := by
      intro a haB b hbB hadj
      rcases haB with rfl | haL
      · rfl
      · exact absurd (hno_out a haL b hadj) hbB
    exact hC_nocut ⟨w, hwC⟩
      (isCutVertex_of_boundary_vertex w hC_conn hwC hbdry
        (Or.inr hxL) hxC hxw hz₁_not_B hz₁C hz₁_ne)
  let D' : Set U := {u : U | (u : V) ∈ C}
  let e' := induceRestrictIso (G := G) hC_sub_U
  have hD'_conn : ((G.induce U).induce D').Connected := e'.connected_iff.mp hC_conn
  have hD'_nocut : ∀ z : D', ¬ ((G.induce U).induce D').IsCutVertex z := by
    intro z hz
    exact hC_nocut (e'.symm z) (by simpa using isCutVertex_of_iso e'.symm hz)
  have hsub : D ⊆ D' := fun u huD ↦ hDC ⟨u, huD, rfl⟩
  have heq_D : D = D' := hD.eq_of_subset hD'_conn hD'_nocut hsub
  ext v
  refine ⟨fun hv ↦ hDC hv, fun hvC ↦ ?_⟩
  have hu : (⟨v, hC_sub_U hvC⟩ : U) ∈ D' := hvC
  rw [← heq_D] at hu
  exact ⟨⟨v, hC_sub_U hvC⟩, hu, rfl⟩

/-- Every block `B` of `G` distinct from `insert w L` is contained in `{v | v ∉ L}` and induces a
block of `G.induce {v | v ∉ L}`. -/
theorem subset_compl_of_isBlock_ne {G : SimpleGraph V} {L : Finset V}
    (hL_ne : L.Nonempty) {w : V} (hw_not_L : w ∉ L)
    (hcl : G.IsClique (insert w (L : Set V)))
    (hno_out : ∀ x ∈ L, ∀ y : V, G.Adj x y → y ∈ insert w (L : Set V))
    {B : Set V} (hB : G.IsBlock B) (hne : B ≠ insert w (L : Set V)) :
    B ⊆ {v : V | v ∉ L} ∧
      (G.induce {v : V | v ∉ L}).IsBlock {u : {v : V | v ∉ L} | (u : V) ∈ B} := by
  let U : Set V := {v : V | v ∉ L}
  let B_new : Set V := insert w (L : Set V)
  have hB_new : G.IsBlock B_new := isBlock_insert_of_no_adj_outside hL_ne hw_not_L hcl hno_out
  have hBU : B ⊆ U := by
    intro x hxB
    by_contra hxL_not
    have hxL : x ∈ L := by
      simp only [U, Set.mem_ofPred_eq, not_not] at hxL_not
      exact hxL_not
    have hxw : x ≠ w := fun h ↦ hw_not_L (h ▸ hxL)
    have hadj_xw : G.Adj x w := hcl (Or.inr hxL) (Or.inl rfl) hxw
    have hx_not_iso : ¬ G.IsIsolated x := fun hiso ↦ hiso w hadj_xw
    obtain ⟨z, hzB, hxz⟩ := hB.exists_adj_of_not_isIsolated_mem hx_not_iso hxB
    have hzB_new : z ∈ B_new := hno_out x hxL z hxz
    exact hne (hB.eq_of_adj_mem hB_new hxz hxB hzB (Or.inr hxL) hzB_new)
  let e := induceRestrictIso (G := G) hBU
  refine ⟨hBU, isBlock_iff.mpr ⟨e.connected_iff.mp hB.connected, fun z hz ↦ ?_, ?_⟩⟩
  · exact hB.not_isCutVertex (e.symm z) (by simpa using isCutVertex_of_iso e.symm hz)
  · intro D hD_conn hD_nocut hsub
    let C : Set V := Subtype.val '' D
    let eC := induceSubsetIso (G := G) D
    have hC_conn : (G.induce C).Connected := eC.connected_iff.mp hD_conn
    have hC_nocut : ∀ z : C, ¬ (G.induce C).IsCutVertex z := by
      intro z hz
      exact hD_nocut (eC.symm z) (by simpa using isCutVertex_of_iso eC.symm hz)
    have hBC : B ⊆ C := fun v hvB ↦ ⟨⟨v, hBU hvB⟩, hsub hvB, rfl⟩
    have hB_eq_C : B = C := hB.eq_of_subset hC_conn hC_nocut hBC
    ext u
    refine ⟨fun hu ↦ hsub hu, fun huD ↦ ?_⟩
    have huC : (u : V) ∈ C := ⟨u, huD, rfl⟩
    rw [← hB_eq_C] at huC
    exact huC

/-- Attaching a clique leaf block `insert w L` along `w` preserves `IsParentDominatedBlockGraph`
whenever either `|insert w L|` is at most the order of some block of `G.induce {v | v ∉ L}`
containing `w`, or some block `B_w` containing `w` has maximum order among all blocks of
`G.induce {v | v ∉ L}`. -/
theorem isParentDominatedBlockGraph_of_attach_clique [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L : Finset V} (hL_ne : L.Nonempty) {w : V} (hw_not_L : w ∉ L)
    (hcl : G.IsClique (insert w (L : Set V)))
    (hno_out : ∀ x ∈ L, ∀ y : V, G.Adj x y → y ∈ insert w (L : Set V))
    (hU2 : 2 ≤ Fintype.card {v : V | v ∉ L})
    (hpd₁ : IsParentDominatedBlockGraph (G.induce {v : V | v ∉ L}))
    (hdom_case :
      (∃ B_w : (G.induce {v : V | v ∉ L}).BlockVertex,
        ⟨w, hw_not_L⟩ ∈ (B_w : Set {v : V | v ∉ L}) ∧
        (insert w (L : Set V)).ncard ≤ (B_w : Set {v : V | v ∉ L}).ncard) ∨
      (∃ B_w : (G.induce {v : V | v ∉ L}).BlockVertex,
        ⟨w, hw_not_L⟩ ∈ (B_w : Set {v : V | v ∉ L}) ∧
        ∀ D : (G.induce {v : V | v ∉ L}).BlockVertex,
          (D : Set {v : V | v ∉ L}).ncard ≤ (B_w : Set {v : V | v ∉ L}).ncard)) :
    IsParentDominatedBlockGraph G := by
  classical
  let U : Set V := {v : V | v ∉ L}
  let G₁ : SimpleGraph U := G.induce U
  let B_new : Set V := insert w (L : Set V)
  have hB_new : G.IsBlock B_new := isBlock_insert_of_no_adj_outside hL_ne hw_not_L hcl hno_out
  let B_new_v : G.BlockVertex := ⟨B_new, hB_new⟩
  let liftBlock : G₁.BlockVertex → G.BlockVertex := fun D ↦
    ⟨Subtype.val '' (D : Set U),
      isBlock_image_val_of_isBlock_induce hw_not_L hno_out hU2 hpd₁.1.1 D.2⟩
  have hlift_ncard : ∀ D : G₁.BlockVertex, (liftBlock D : Set V).ncard = (D : Set U).ncard :=
    fun D ↦ Set.ncard_image_of_injective _ Subtype.val_injective
  have hlift_ne : ∀ D : G₁.BlockVertex, liftBlock D ≠ B_new_v := by
    intro D heq
    obtain ⟨x, hxL⟩ := hL_ne
    have hxB : x ∈ (liftBlock D : Set V) := by
      have : x ∈ (B_new_v : Set V) := Or.inr hxL
      rwa [← heq] at this
    obtain ⟨u, _, hux⟩ := hxB
    exact u.2 (hux ▸ hxL)
  have hlift_inj : Function.Injective liftBlock := by
    intro D₁ D₂ heq
    apply Subtype.ext
    ext u
    have hmem : (u : V) ∈ (liftBlock D₁ : Set V) ↔ (u : V) ∈ (liftBlock D₂ : Set V) := by
      rw [heq]
    simpa [liftBlock, Subtype.val_injective.mem_set_image] using hmem
  have hex_lift : ∀ B : G.BlockVertex, B ≠ B_new_v → ∃ D : G₁.BlockVertex, liftBlock D = B := by
    intro B hne
    obtain ⟨hBU, hDB⟩ := subset_compl_of_isBlock_ne hL_ne hw_not_L hcl hno_out B.2
      (fun h ↦ hne (Subtype.ext h))
    refine ⟨⟨{u : U | (u : V) ∈ (B : Set V)}, hDB⟩, Subtype.ext ?_⟩
    ext v
    refine ⟨?_, fun hvB ↦ ⟨⟨v, hBU hvB⟩, hvB, rfl⟩⟩
    rintro ⟨u, huB, rfl⟩
    exact huB
  have hcut_lift : ∀ c₁ : G₁.CutVertex, G.IsCutVertex (c₁ : U).1 := by
    intro c₁
    obtain ⟨X, Y, hX, hY, hXY, hcX, hcY⟩ := c₁.2.exists_isBlock_ne
    exact (liftBlock ⟨X, hX⟩).2.isCutVertex_of_ne (liftBlock ⟨Y, hY⟩).2
      (fun h ↦ hXY (congrArg Subtype.val (hlift_inj (Subtype.ext h))))
      ⟨c₁.1, hcX, rfl⟩ ⟨c₁.1, hcY, rfl⟩
  let liftBC : G₁.BlockCutVertex → G.BlockCutVertex := fun z ↦
    match z with
    | .inl D => .inl (liftBlock D)
    | .inr c₁ => .inr ⟨(c₁ : U).1, hcut_lift c₁⟩
  have hliftBC_inj : Function.Injective liftBC := by
    intro z₁ z₂ heq
    rcases z₁ with D₁ | c₁ <;> rcases z₂ with D₂ | c₂
    · exact congrArg Sum.inl (hlift_inj (Sum.inl.inj heq))
    · simp [liftBC] at heq
    · simp [liftBC] at heq
    · simp only [liftBC, Sum.inr.injEq, Subtype.mk.injEq] at heq
      exact congrArg Sum.inr (Subtype.ext (Subtype.ext heq))
  have hbg : IsBlockGraph G := by
    refine ⟨@Connected.mk V G (fun a b ↦ ?_) ⟨w⟩, fun B hB ↦ ?_⟩
    · have hreach_w : ∀ z : V, G.Reachable z w := by
        intro z
        by_cases hzL : z ∈ L
        · by_cases hzw : z = w
          · subst hzw; exact Reachable.refl _
          · exact Adj.reachable (hcl (Or.inr hzL) (Or.inl rfl) hzw)
        · obtain ⟨p⟩ := hpd₁.1.1 ⟨z, hzL⟩ ⟨w, hw_not_L⟩
          exact ⟨p.map (Embedding.induce U).toHom⟩
      exact (hreach_w a).trans (hreach_w b).symm
    · by_cases hBeq : B = B_new
      · exact hBeq ▸ hcl
      · obtain ⟨hBU, hDB⟩ := subset_compl_of_isBlock_ne hL_ne hw_not_L hcl hno_out hB hBeq
        intro a haB b hbB hab
        have hne_u : (⟨a, hBU haB⟩ : U) ≠ ⟨b, hBU hbB⟩ := fun h ↦ hab (congrArg Subtype.val h)
        exact hpd₁.1.2 {u : U | (u : V) ∈ B} hDB haB hbB hne_u
  have hnot_cut_L : ∀ x ∈ L, ¬ G.IsCutVertex x := by
    intro x hxL
    rw [not_isCutVertex_iff_existsUnique_isBlock_mem]
    refine ⟨B_new, ⟨hB_new, Or.inr hxL⟩, fun B ⟨hB, hxB⟩ ↦ ?_⟩
    by_contra hne
    obtain ⟨hBU, _⟩ := subset_compl_of_isBlock_ne hL_ne hw_not_L hcl hno_out hB hne
    exact hBU hxB hxL
  have hcut_w : G.IsCutVertex w := by
    obtain ⟨Dw, hDw, hwDw⟩ := G₁.exists_isBlock_mem ⟨w, hw_not_L⟩
    let Dw_v : G₁.BlockVertex := ⟨Dw, hDw⟩
    exact hB_new.isCutVertex_of_ne (liftBlock Dw_v).2
      (fun h ↦ hlift_ne Dw_v (Subtype.ext h.symm))
      (Or.inl rfl) ⟨⟨w, hw_not_L⟩, hwDw, rfl⟩
  let cw : G.CutVertex := ⟨w, hcut_w⟩
  have hBnew_uniq_nbr : ∀ x : G.BlockCutVertex,
      G.blockCutGraph.Adj (.inl B_new_v) x → x = .inr cw := by
    intro x hadj
    rcases x with B | c
    · exact absurd hadj (G.not_blockCutGraph_adj_block_block B_new_v B)
    · rw [G.blockCutGraph_adj_block_cutVertex] at hadj
      rcases hadj with hcw | hcL
      · exact congrArg Sum.inr (Subtype.ext hcw)
      · exact absurd c.2 (hnot_cut_L c.1 hcL)
  have hBnew_not_internal : ∀ {a b : G.BlockCutVertex} (p : G.blockCutGraph.Walk a b),
      p.IsPath → a ≠ .inl B_new_v → b ≠ .inl B_new_v →
      (.inl B_new_v : G.BlockCutVertex) ∉ p.support := by
    intro a b p hp ha hb hmem
    obtain ⟨p₁, p₂, _, _, hsp_eq⟩ := hp.mem_support_iff_exists_append.mp hmem
    cases p₁ with
    | nil => exact ha rfl
    | @cons _ mid' _ hadj₁ q₁ =>
      cases p₂ with
      | nil => exact hb rfl
      | @cons _ nxt _ hadj₂ q₂ =>
        let w₁ := Walk.cons hadj₁ q₁
        have hnxt_eq : nxt = .inr cw := hBnew_uniq_nbr nxt hadj₂
        have hpen_eq : w₁.penultimate = .inr cw :=
          hBnew_uniq_nbr w₁.penultimate (w₁.adj_penultimate (by simp [w₁])).symm
        have hpen_mem : w₁.penultimate ∈ w₁.support := by
          rw [← Walk.snd_reverse, ← List.mem_reverse, ← Walk.support_reverse]
          generalize hrev : w₁.reverse = r
          cases r with
          | nil =>
            have h1 := congrArg Walk.length hrev
            simp [w₁] at h1
          | @cons _ pen _ _ r' =>
            simp [Walk.snd]
        have hnd := hp.support_nodup
        have hsup_app := congrArg Walk.support hsp_eq
        rw [Walk.support_append] at hsup_app
        rw [hsup_app, List.nodup_append] at hnd
        exact hnd.2.2 w₁.penultimate hpen_mem nxt (by simp) (hpen_eq.trans hnxt_eq.symm)
  have hproj_step : ∀ {C B : G.BlockVertex} {c : G.CutVertex},
      C ≠ B_new_v → B ≠ B_new_v → C ≠ B →
      G.blockCutGraph.Adj (.inl C) (.inr c) → G.blockCutGraph.Adj (.inr c) (.inl B) →
      ∃ (D_C D_B : G₁.BlockVertex) (c₁ : G₁.CutVertex),
        liftBC (.inl D_C) = .inl C ∧ liftBC (.inl D_B) = .inl B ∧ liftBC (.inr c₁) = .inr c ∧
        G₁.blockCutGraph.Adj (.inl D_C) (.inr c₁) ∧ G₁.blockCutGraph.Adj (.inr c₁) (.inl D_B) := by
    intro C B c hC_ne hB_ne hCB hadj_Cc hadj_cB
    obtain ⟨D_C, rfl⟩ := hex_lift C hC_ne
    obtain ⟨D_B, rfl⟩ := hex_lift B hB_ne
    rw [G.blockCutGraph_adj_block_cutVertex] at hadj_Cc
    rw [G.blockCutGraph_adj_cutVertex_block] at hadj_cB
    obtain ⟨u_c, hu_c_mem, hu_c_eq⟩ := hadj_Cc
    have hcU : (c : V) ∈ U := hu_c_eq ▸ u_c.2
    let cU : U := ⟨c.1, hcU⟩
    have hcU_DC : cU ∈ (D_C : Set U) := by
      have : cU = u_c := Subtype.ext hu_c_eq.symm
      rwa [this]
    have hcU_DB : cU ∈ (D_B : Set U) := by
      obtain ⟨v_c, hv_c_mem, hv_c_eq⟩ := hadj_cB
      have : cU = v_c := Subtype.ext hv_c_eq.symm
      rwa [this]
    have hDC_ne_DB : (D_C : Set U) ≠ (D_B : Set U) := fun h ↦
      hCB (congrArg liftBlock (Subtype.ext h))
    have hcut_cU : G₁.IsCutVertex cU :=
      D_C.2.isCutVertex_of_ne D_B.2 hDC_ne_DB hcU_DC hcU_DB
    simp only [G₁.blockCutGraph_adj_block_cutVertex, G₁.blockCutGraph_adj_cutVertex_block]
    exact ⟨D_C, D_B, ⟨cU, hcut_cU⟩, rfl, rfl, rfl, hcU_DC, hcU_DB⟩
  have hproj_walk : ∀ (D₁ D₂ : G₁.BlockVertex)
      (p : G.blockCutGraph.Walk (liftBC (.inl D₁)) (liftBC (.inl D₂))),
      p.IsPath →
      ∃ q : G₁.blockCutGraph.Walk (.inl D₁) (.inl D₂),
        q.IsPath ∧ q.support.map liftBC = p.support := by
    suffices h_rec : ∀ {a b : G.BlockCutVertex} (w : G.blockCutGraph.Walk a b),
        w.IsPath → (.inl B_new_v : G.BlockCutVertex) ∉ w.support →
        ∀ (x₁ x₂ : G₁.BlockVertex), a = liftBC (.inl x₁) → b = liftBC (.inl x₂) →
        ∃ q : G₁.blockCutGraph.Walk (.inl x₁) (.inl x₂),
          q.IsPath ∧ q.support.map liftBC = w.support by
      intro D₁ D₂ p hp
      have hno := hBnew_not_internal p hp
        (fun h ↦ hlift_ne D₁ (Sum.inl.inj h)) (fun h ↦ hlift_ne D₂ (Sum.inl.inj h))
      exact h_rec p hp hno D₁ D₂ rfl rfl
    intro a b w
    generalize hn : w.length = n
    induction n using Nat.strong_induction_on generalizing a b w with
    | ind n ih =>
      cases w with
      | nil =>
        intro _ _ x₁ x₂ ha hb
        have heq : x₁ = x₂ := Sum.inl.inj (hliftBC_inj (ha.symm.trans hb))
        subst heq
        exact ⟨.nil, by simp, by simp [ha]⟩
      | @cons x y z hadj_xy w₁ =>
        intro hw hnoB x₁ x₂ hx hz
        subst hx
        rcases y with B_y | c
        · exact absurd hadj_xy (G.not_blockCutGraph_adj_block_block (liftBlock x₁) B_y)
        · cases w₁ with
          | nil => exact absurd hz (by simp [liftBC])
          | @cons _ u_nxt _ hadj_cu w₂ =>
            rcases u_nxt with B_u | c'
            · have hBu_ne : B_u ≠ B_new_v := fun h ↦
                hnoB (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (h ▸ Walk.start_mem_support w₂)))
              obtain ⟨D_u, rfl⟩ := hex_lift B_u hBu_ne
              have hDx_ne_Du : liftBlock x₁ ≠ liftBlock D_u := by
                intro heq
                have heq' : (Sum.inl (liftBlock x₁) : G.BlockCutVertex) =
                    Sum.inl (liftBlock D_u) := congrArg Sum.inl heq
                rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff] at hw
                apply hw.2
                dsimp only [liftBC]
                rw [heq']
                exact List.mem_cons_of_mem _ (Walk.start_mem_support w₂)
              obtain ⟨D_x', D_u', c₁, h1, h2, hc_eq, hadj1, hadj2⟩ :=
                hproj_step (hlift_ne x₁) (hlift_ne D_u) hDx_ne_Du hadj_xy hadj_cu
              have hx1 : D_x' = x₁ := Sum.inl.inj (hliftBC_inj h1)
              have hdu : D_u' = D_u := Sum.inl.inj (hliftBC_inj h2)
              subst D_x'
              subst D_u'
              have hw₂ : w₂.IsPath := hw.of_cons.of_cons
              have hnoB₂ : (.inl B_new_v : G.BlockCutVertex) ∉ w₂.support :=
                fun h ↦ hnoB (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
              obtain ⟨q₂, hq₂, hsup₂⟩ :=
                ih w₂.length (by simp [← hn]) w₂ rfl hw₂ hnoB₂ D_u x₂ rfl hz
              let q : G₁.blockCutGraph.Walk (.inl x₁) (.inl x₂) :=
                Walk.cons hadj1 (Walk.cons hadj2 q₂)
              have hsup_q : q.support.map liftBC =
                  (Walk.cons hadj_xy (Walk.cons hadj_cu w₂)).support := by
                simp only [q, Walk.support_cons, List.map_cons, hc_eq, hsup₂]
              have hq_path : q.IsPath :=
                Walk.IsPath.mk' ((hsup_q ▸ hw.support_nodup).of_map liftBC)
              exact ⟨q, hq_path, hsup_q⟩
            · exact absurd hadj_cu (G.not_blockCutGraph_adj_cutVertex_cutVertex c c')
  have htree : G.blockCutGraph.IsTree := G.blockCutGraph_isTree_iff.mpr hbg.1
  have htree₁ : G₁.blockCutGraph.IsTree := G₁.blockCutGraph_isTree_iff.mpr hpd₁.1.1
  let liftHom : G₁.blockCutGraph →g G.blockCutGraph :=
    { toFun := liftBC
      map_rel' := by
        intro a b hadj
        rcases a with D | c₁ <;> rcases b with D' | c₂
        · exact absurd hadj (G₁.not_blockCutGraph_adj_block_block D D')
        · rw [G₁.blockCutGraph_adj_block_cutVertex] at hadj
          rw [G.blockCutGraph_adj_block_cutVertex]
          exact ⟨c₂.1, hadj, rfl⟩
        · rw [G₁.blockCutGraph_adj_cutVertex_block] at hadj
          rw [G.blockCutGraph_adj_cutVertex_block]
          exact ⟨c₁.1, hadj, rfl⟩
        · exact absurd hadj (G₁.not_blockCutGraph_adj_cutVertex_cutVertex c₁ c₂) }
  have hcase_le : (∃ B_w : G₁.BlockVertex, ⟨w, hw_not_L⟩ ∈ (B_w : Set U) ∧
        (B_new : Set V).ncard ≤ (B_w : Set U).ncard) →
      IsParentDominatedBlockGraph G := by
    rintro ⟨B_w, hwBw, hle_Bw⟩
    obtain ⟨_, B₀, hB₀_max, hdom₁⟩ := hpd₁
    refine ⟨hbg, liftBlock B₀, fun B ↦ ?_, fun B C c p hp hC_p hc_p hadj_Cc hadj_cB hCB_ne ↦ ?_⟩
    · by_cases hB : B = B_new_v
      · subst hB
        exact hle_Bw.trans ((hB₀_max B_w).trans_eq (hlift_ncard B₀).symm)
      · obtain ⟨D, rfl⟩ := hex_lift B hB
        rw [hlift_ncard, hlift_ncard]
        exact hB₀_max D
    · by_cases hB : B = B_new_v
      · subst hB
        have hc_cw : (.inr c : G.BlockCutVertex) = .inr cw :=
          hBnew_uniq_nbr (.inr c) hadj_cB.symm
        have hcw_eq : (c : V) = w := congrArg Subtype.val (Sum.inr.inj hc_cw)
        obtain ⟨D_C, rfl⟩ := hex_lift C (fun h ↦ hCB_ne (congrArg Sum.inl h))
        rw [G.blockCutGraph_adj_block_cutVertex, hcw_eq] at hadj_Cc
        obtain ⟨u_w, _, hu_w_eq⟩ := hadj_Cc
        have hw_DC : (⟨w, hw_not_L⟩ : U) ∈ (D_C : Set U) := by
          have : (⟨w, hw_not_L⟩ : U) = u_w := Subtype.ext hu_w_eq.symm
          rwa [this]
        rw [hlift_ncard]
        by_cases hDC_Bw : D_C = B_w
        · rw [hDC_Bw]; exact hle_Bw
        · have hcut_w1 : G₁.IsCutVertex ⟨w, hw_not_L⟩ :=
            D_C.2.isCutVertex_of_ne B_w.2 (fun h ↦ hDC_Bw (Subtype.ext h)) hw_DC hwBw
          let cw₁ : G₁.CutVertex := ⟨⟨w, hw_not_L⟩, hcut_w1⟩
          have hadj_DC_cw1 : G₁.blockCutGraph.Adj (.inl D_C) (.inr cw₁) :=
            (G₁.blockCutGraph_adj_block_cutVertex D_C cw₁).mpr hw_DC
          have hadj_cw1_Bw : G₁.blockCutGraph.Adj (.inr cw₁) (.inl B_w) :=
            (G₁.blockCutGraph_adj_cutVertex_block cw₁ B_w).mpr hwBw
          obtain ⟨w_DC⟩ := htree₁.1 (.inl B₀) (.inl D_C)
          let q_DC := w_DC.bypass
          have hq_DC : q_DC.IsPath := w_DC.bypass_isPath
          have hcw1_not_qDC : (.inr cw₁ : G₁.BlockCutVertex) ∉ q_DC.support := by
            intro hmem
            let r₁ := q_DC.takeUntil (.inr cw₁) hmem
            have hr₁ : r₁.IsPath := hq_DC.takeUntil hmem
            have hDC_not_r₁ : (.inl D_C : G₁.BlockCutVertex) ∉ r₁.support := by
              intro hDC_r₁
              have hsp_eq := congrArg Walk.support (q_DC.take_spec hmem)
              rw [Walk.support_append] at hsp_eq
              have hnd := hq_DC.support_nodup
              rw [← hsp_eq, List.nodup_append] at hnd
              have hDC_tail : (.inl D_C : G₁.BlockCutVertex) ∈
                  (q_DC.dropUntil (.inr cw₁) hmem).support.tail := by
                generalize hd_walk : q_DC.dropUntil (.inr cw₁) hmem = dw
                cases dw with
                | @cons _ mid _ _ tail_d =>
                  simp only [Walk.support_cons, List.tail_cons]
                  exact Walk.end_mem_support tail_d
              exact hnd.2.2 (.inl D_C) hDC_r₁ (.inl D_C) hDC_tail rfl
            have hc_eq' : liftHom (.inr cw₁) = .inr c :=
              hc_cw.symm.trans (congrArg Sum.inr (Subtype.ext rfl))
            have hadj_lift_Bnew : G.blockCutGraph.Adj (liftHom (.inr cw₁)) (.inl B_new_v) :=
              hc_eq' ▸ hadj_cB
            let r' : G.blockCutGraph.Walk (.inl (liftBlock B₀)) (.inl B_new_v) :=
              (r₁.map liftHom).append (Walk.cons hadj_lift_Bnew .nil)
            have hr' : r'.IsPath := by
              refine Walk.IsPath.mk' ?_
              rw [Walk.support_append, List.nodup_append]
              refine ⟨(hr₁.map hliftBC_inj).support_nodup, by simp, ?_⟩
              intro x hx y hy hxy
              subst hxy
              simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
                List.not_mem_nil, or_false] at hy
              rw [Walk.support_map, List.mem_map] at hx
              obtain ⟨z, hz_r₁, rfl⟩ := hx
              rcases z with D_z | c_z
              · exact hlift_ne D_z (Sum.inl.inj hy)
              · simp [liftHom, liftBC] at hy
            have hr'_eq_p : r' = p :=
              congrArg Subtype.val
                ((htree.isAcyclic.subsingleton_path (.inl (liftBlock B₀)) (.inl B_new_v)).elim
                  ⟨r', hr'⟩ ⟨p, hp⟩)
            have hC_r' : (.inl (liftBlock D_C) : G.BlockCutVertex) ∈ r'.support :=
              hr'_eq_p ▸ hC_p
            rw [Walk.support_append, List.mem_append, Walk.support_map, List.mem_map] at hC_r'
            rcases hC_r' with ⟨z, hz_r₁, hz_eq⟩ | hC_end
            · have hz_DC : z = .inl D_C := hliftBC_inj hz_eq
              exact hDC_not_r₁ (hz_DC ▸ hz_r₁)
            · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
                List.not_mem_nil, or_false] at hC_end
              exact hlift_ne D_C (Sum.inl.inj hC_end)
          let q_full : G₁.blockCutGraph.Walk (.inl B₀) (.inl B_w) :=
            q_DC.append (Walk.cons hadj_DC_cw1 (Walk.cons hadj_cw1_Bw .nil))
          have hq_full : q_full.IsPath := by
            refine Walk.IsPath.mk' ?_
            rw [Walk.support_append, List.nodup_append]
            refine ⟨hq_DC.support_nodup, by simp, ?_⟩
            intro x hx y hy hxy
            subst hxy
            simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
              List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact hcw1_not_qDC hx
            · have hdrop_eq : q_DC.dropUntil (.inl B_w) hx =
                  Walk.cons hadj_cw1_Bw.symm (Walk.cons hadj_DC_cw1.symm .nil) :=
                congrArg Subtype.val
                  ((htree₁.isAcyclic.subsingleton_path (.inl B_w) (.inl D_C)).elim
                    ⟨q_DC.dropUntil (.inl B_w) hx, hq_DC.dropUntil hx⟩
                    ⟨Walk.cons hadj_cw1_Bw.symm (Walk.cons hadj_DC_cw1.symm .nil),
                      Walk.IsPath.cons (Walk.IsPath.cons .nil (by simp))
                        (by
                          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                            reduceCtorEq, Sum.inl.injEq, List.not_mem_nil, or_false, false_or]
                          exact fun h ↦ hDC_Bw h.symm)⟩)
              have hmem_drop : (.inr cw₁ : G₁.BlockCutVertex) ∈
                  (q_DC.dropUntil (.inl B_w) hx).support := by
                rw [hdrop_eq]; simp
              exact hcw1_not_qDC (Walk.support_dropUntil_subset_support q_DC hx hmem_drop)
          exact hle_Bw.trans
            (hdom₁ B_w D_C cw₁ q_full hq_full
              (by rw [Walk.support_append, List.mem_append]; exact Or.inl (Walk.end_mem_support _))
              (by rw [Walk.support_append, List.mem_append]; exact Or.inr (by simp))
              hadj_DC_cw1 hadj_cw1_Bw (fun h ↦ hDC_Bw (Sum.inl.inj h)))
      · have hC_ne : C ≠ B_new_v := fun hC_eq ↦
          hBnew_not_internal p hp (fun h ↦ hlift_ne B₀ (Sum.inl.inj h))
            (fun h ↦ hB (Sum.inl.inj h)) (hC_eq ▸ hC_p)
        obtain ⟨D_C, rfl⟩ := hex_lift C hC_ne
        obtain ⟨D_B, rfl⟩ := hex_lift B hB
        obtain ⟨D_C', D_B', c₁, h1, h2, hc_eq, hadj1, hadj2⟩ :=
          hproj_step hC_ne hB (fun h ↦ hCB_ne (congrArg Sum.inl h)) hadj_Cc hadj_cB
        have hDC' : D_C' = D_C := Sum.inl.inj (hliftBC_inj h1)
        have hDB' : D_B' = D_B := Sum.inl.inj (hliftBC_inj h2)
        subst D_C'
        subst D_B'
        obtain ⟨q, hq, hsup_q⟩ := hproj_walk B₀ D_B p hp
        have hDC_q : (.inl D_C : G₁.BlockCutVertex) ∈ q.support := by
          rw [← List.mem_map_of_injective hliftBC_inj, hsup_q]
          exact hC_p
        have hc1_q : (.inr c₁ : G₁.BlockCutVertex) ∈ q.support := by
          rw [← List.mem_map_of_injective hliftBC_inj, hsup_q, hc_eq]
          exact hc_p
        rw [hlift_ncard, hlift_ncard]
        exact hdom₁ D_B D_C c₁ q hq hDC_q hc1_q hadj1 hadj2
          (fun h ↦ hCB_ne (congrArg liftBC h))
  rcases hdom_case with hle_all_w | ⟨B_w, hwBw, hBw_max⟩
  · exact hcase_le hle_all_w
  · obtain ⟨_, _, hdom_Bw⟩ := isParentDominatedBlockGraph_reRoot_of_max_block hpd₁ hBw_max
    by_cases hle_Bw : (B_new : Set V).ncard ≤ (B_w : Set U).ncard
    · refine ⟨hbg, liftBlock B_w, fun B ↦ ?_, fun B C c p hp hC_p hc_p hadj_Cc hadj_cB hCB_ne ↦ ?_⟩
      · by_cases hB : B = B_new_v
        · subst hB
          exact hle_Bw.trans_eq (hlift_ncard B_w).symm
        · obtain ⟨D, rfl⟩ := hex_lift B hB
          rw [hlift_ncard, hlift_ncard]
          exact hBw_max D
      · by_cases hB : B = B_new_v
        · subst hB
          have hadj_Bw_cw : G.blockCutGraph.Adj (.inl (liftBlock B_w)) (.inr cw) :=
            (G.blockCutGraph_adj_block_cutVertex (liftBlock B_w) cw).mpr ⟨⟨w, hw_not_L⟩, hwBw, rfl⟩
          have hadj_cw_Bnew : G.blockCutGraph.Adj (.inr cw) (.inl B_new_v) :=
            (G.blockCutGraph_adj_cutVertex_block cw B_new_v).mpr (Or.inl rfl)
          have hp_eq : p = Walk.cons hadj_Bw_cw (Walk.cons hadj_cw_Bnew .nil) :=
            congrArg Subtype.val
              ((htree.isAcyclic.subsingleton_path (.inl (liftBlock B_w)) (.inl B_new_v)).elim
                ⟨p, hp⟩
                ⟨Walk.cons hadj_Bw_cw (Walk.cons hadj_cw_Bnew .nil),
                  Walk.IsPath.cons (Walk.IsPath.cons .nil (by simp))
                    (by
                      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, reduceCtorEq,
                        Sum.inl.injEq, List.not_mem_nil, or_false, false_or]
                      exact fun h ↦ hlift_ne B_w h)⟩)
          rw [hp_eq] at hC_p
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, reduceCtorEq,
            Sum.inl.injEq, List.not_mem_nil, or_false] at hC_p
          rcases hC_p with rfl | h | rfl
          · exact hle_Bw.trans_eq (hlift_ncard B_w).symm
          · exact False.elim h
          · exact absurd rfl hCB_ne
        · have hC_ne : C ≠ B_new_v := fun hC_eq ↦
            hBnew_not_internal p hp (fun h ↦ hlift_ne B_w (Sum.inl.inj h))
              (fun h ↦ hB (Sum.inl.inj h)) (hC_eq ▸ hC_p)
          obtain ⟨D_C, rfl⟩ := hex_lift C hC_ne
          obtain ⟨D_B, rfl⟩ := hex_lift B hB
          obtain ⟨D_C', D_B', c₁, h1, h2, hc_eq, hadj1, hadj2⟩ :=
            hproj_step hC_ne hB (fun h ↦ hCB_ne (congrArg Sum.inl h)) hadj_Cc hadj_cB
          have hDC' : D_C' = D_C := Sum.inl.inj (hliftBC_inj h1)
          have hDB' : D_B' = D_B := Sum.inl.inj (hliftBC_inj h2)
          subst D_C'
          subst D_B'
          obtain ⟨q, hq, hsup_q⟩ := hproj_walk B_w D_B p hp
          have hDC_q : (.inl D_C : G₁.BlockCutVertex) ∈ q.support := by
            rw [← List.mem_map_of_injective hliftBC_inj, hsup_q]
            exact hC_p
          have hc1_q : (.inr c₁ : G₁.BlockCutVertex) ∈ q.support := by
            rw [← List.mem_map_of_injective hliftBC_inj, hsup_q, hc_eq]
            exact hc_p
          rw [hlift_ncard, hlift_ncard]
          exact hdom_Bw D_B D_C c₁ q hq hDC_q hc1_q hadj1 hadj2
            (fun h ↦ hCB_ne (congrArg liftBC h))
    · have hBw_lt : (B_w : Set U).ncard < (B_new : Set V).ncard := by omega
      refine ⟨hbg, B_new_v, fun B ↦ ?_, fun B C c p hp hC_p hc_p hadj_Cc hadj_cB hCB_ne ↦ ?_⟩
      · by_cases hB : B = B_new_v
        · subst hB; exact le_rfl
        · obtain ⟨D, rfl⟩ := hex_lift B hB
          rw [hlift_ncard]
          exact (hBw_max D).trans (le_of_lt hBw_lt)
      · have hB_ne : B ≠ B_new_v := by
          rintro rfl
          cases p with
          | nil =>
            simp only [Walk.support_nil, List.mem_singleton] at hC_p
            exact hCB_ne hC_p
          | @cons _ mid _ hadj₁ w₁ =>
            rw [Walk.cons_isPath_iff] at hp
            exact hp.2 (Walk.end_mem_support w₁)
        obtain ⟨D_B, rfl⟩ := hex_lift B hB_ne
        by_cases hC : C = B_new_v
        · subst hC
          rw [hlift_ncard]
          exact (hBw_max D_B).trans (le_of_lt hBw_lt)
        · obtain ⟨D_C, rfl⟩ := hex_lift C hC
          obtain ⟨D_C', D_B', c₁, h1, h2, hc_eq, hadj1, hadj2⟩ :=
            hproj_step hC hB_ne (fun h ↦ hCB_ne (congrArg Sum.inl h)) hadj_Cc hadj_cB
          have hDC' : D_C' = D_C := Sum.inl.inj (hliftBC_inj h1)
          have hDB' : D_B' = D_B := Sum.inl.inj (hliftBC_inj h2)
          subst D_C'
          subst D_B'
          have hne_bc : (Sum.inl B_new_v : G.BlockCutVertex) ≠ Sum.inl (liftBlock D_B) :=
            fun h ↦ hlift_ne D_B (Sum.inl.inj h).symm
          generalize ha_start : (.inl B_new_v : G.BlockCutVertex) = a_start at p hp hC_p hc_p
          generalize hb_end : (Sum.inl (liftBlock D_B) : G.BlockCutVertex) = b_end at p hp hC_p hc_p
          cases p with
          | nil => exact absurd (ha_start.trans hb_end.symm) hne_bc
          | @cons _ mid _ hadj_Bnew_mid p₀ =>
            subst ha_start
            have hmid_cw : mid = .inr cw := hBnew_uniq_nbr mid hadj_Bnew_mid
            subst hmid_cw
            cases p₀ with
            | nil => exact absurd hb_end (by simp)
            | @cons _ nxt _ hadj_cw_nxt p₁ =>
              rcases nxt with B₁ | c'
              · have hB1_ne : B₁ ≠ B_new_v := by
                  rintro rfl
                  rw [Walk.cons_isPath_iff] at hp
                  exact hp.2 (by simp)
                obtain ⟨D₁, rfl⟩ := hex_lift B₁ hB1_ne
                have hp₁ : (p₁.copy rfl hb_end.symm).IsPath := by
                  rw [Walk.isPath_copy]
                  exact hp.of_cons.of_cons
                obtain ⟨q₁, hq₁, hsup₁⟩ := hproj_walk D₁ D_B (p₁.copy rfl hb_end.symm) hp₁
                have hDC_q₁ : (.inl D_C : G₁.BlockCutVertex) ∈ q₁.support := by
                  rw [← List.mem_map_of_injective hliftBC_inj, hsup₁, Walk.support_copy]
                  simp only [Walk.support_cons, List.mem_cons] at hC_p
                  rcases hC_p with h | h | h
                  · exact absurd (Sum.inl.inj h) (hlift_ne D_C)
                  · exact absurd h (by simp)
                  · exact h
                have hc1_q₁ : (.inr c₁ : G₁.BlockCutVertex) ∈ q₁.support := by
                  have hdrop_eq : q₁.dropUntil (.inl D_C) hDC_q₁ =
                      Walk.cons hadj1 (Walk.cons hadj2 .nil) :=
                    congrArg Subtype.val
                      ((htree₁.isAcyclic.subsingleton_path (.inl D_C) (.inl D_B)).elim
                        ⟨q₁.dropUntil (.inl D_C) hDC_q₁, hq₁.dropUntil hDC_q₁⟩
                        ⟨Walk.cons hadj1 (Walk.cons hadj2 .nil),
                          Walk.IsPath.cons (Walk.IsPath.cons .nil (by simp))
                            (by
                              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                                reduceCtorEq, Sum.inl.injEq, List.not_mem_nil, or_false, false_or]
                              exact fun h ↦ hCB_ne (congrArg (fun D ↦ liftBC (.inl D)) h))⟩)
                  have hmem_drop : (.inr c₁ : G₁.BlockCutVertex) ∈
                      (q₁.dropUntil (.inl D_C) hDC_q₁).support := by
                    rw [hdrop_eq]; simp
                  exact Walk.support_dropUntil_subset_support q₁ hDC_q₁ hmem_drop
                rw [hlift_ncard, hlift_ncard]
                by_cases hD1_Bw : D₁ = B_w
                · subst hD1_Bw
                  exact hdom_Bw D_B D_C c₁ q₁ hq₁ hDC_q₁ hc1_q₁ hadj1 hadj2
                    (fun h ↦ hCB_ne (congrArg liftBC h))
                · rw [G.blockCutGraph_adj_cutVertex_block] at hadj_cw_nxt
                  obtain ⟨u_w, _, hu_w_eq⟩ := hadj_cw_nxt
                  have hw_D1 : (⟨w, hw_not_L⟩ : U) ∈ (D₁ : Set U) := by
                    have : (⟨w, hw_not_L⟩ : U) = u_w := Subtype.ext hu_w_eq.symm
                    rwa [this]
                  have hcut_w1 : G₁.IsCutVertex ⟨w, hw_not_L⟩ :=
                    B_w.2.isCutVertex_of_ne D₁.2 (fun h ↦ hD1_Bw (Subtype.ext h.symm)) hwBw hw_D1
                  let cw₁ : G₁.CutVertex := ⟨⟨w, hw_not_L⟩, hcut_w1⟩
                  have hcw1_not_q₁ : (.inr cw₁ : G₁.BlockCutVertex) ∉ q₁.support := by
                    intro hmem
                    have hmem_p₁ : liftBC (.inr cw₁) ∈ p₁.support := by
                      have h1 := List.mem_map_of_mem (f := liftBC) hmem
                      rw [hsup₁, Walk.support_copy] at h1
                      exact h1
                    have hlift_cw1 : liftBC (.inr cw₁) = .inr cw :=
                      congrArg Sum.inr (Subtype.ext rfl)
                    rw [hlift_cw1] at hmem_p₁
                    have hnd := hp.support_nodup
                    simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
                    exact hnd.2.1 hmem_p₁
                  have hadj_Bw_cw1 : G₁.blockCutGraph.Adj (.inl B_w) (.inr cw₁) :=
                    (G₁.blockCutGraph_adj_block_cutVertex B_w cw₁).mpr hwBw
                  have hadj_cw1_D1 : G₁.blockCutGraph.Adj (.inr cw₁) (.inl D₁) :=
                    (G₁.blockCutGraph_adj_cutVertex_block cw₁ D₁).mpr hw_D1
                  let q_full : G₁.blockCutGraph.Walk (.inl B_w) (.inl D_B) :=
                    Walk.cons hadj_Bw_cw1 (Walk.cons hadj_cw1_D1 q₁)
                  have hq_full : q_full.IsPath := by
                    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
                    refine ⟨⟨hq₁, hcw1_not_q₁⟩, fun hmem ↦ ?_⟩
                    rw [Walk.support_cons, List.mem_cons] at hmem
                    rcases hmem with h | hmem
                    · exact absurd h (by simp)
                    · have htake_eq : q₁.takeUntil (.inl B_w) hmem =
                          Walk.cons hadj_cw1_D1.symm (Walk.cons hadj_Bw_cw1.symm .nil) :=
                        congrArg Subtype.val
                          ((htree₁.isAcyclic.subsingleton_path (.inl D₁) (.inl B_w)).elim
                            ⟨q₁.takeUntil (.inl B_w) hmem, hq₁.takeUntil hmem⟩
                            ⟨Walk.cons hadj_cw1_D1.symm (Walk.cons hadj_Bw_cw1.symm .nil),
                              Walk.IsPath.cons (Walk.IsPath.cons .nil (by simp))
                                (by
                                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                                    reduceCtorEq, Sum.inl.injEq, List.not_mem_nil, or_false,
                                    false_or]
                                  exact fun h ↦ hD1_Bw h)⟩)
                      have hmem_take : (.inr cw₁ : G₁.BlockCutVertex) ∈
                          (q₁.takeUntil (.inl B_w) hmem).support := by
                        rw [htake_eq]; simp
                      exact hcw1_not_q₁ (Walk.support_takeUntil_subset_support q₁ hmem hmem_take)
                  exact hdom_Bw D_B D_C c₁ q_full hq_full
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hDC_q₁))
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc1_q₁))
                    hadj1 hadj2 (fun h ↦ hCB_ne (congrArg liftBC h))
              · exact absurd hadj_cw_nxt (G.not_blockCutGraph_adj_cutVertex_cutVertex cw c')

end LeafCliqueBlockStructure

end

end Papers.arxiv_2504_01501
