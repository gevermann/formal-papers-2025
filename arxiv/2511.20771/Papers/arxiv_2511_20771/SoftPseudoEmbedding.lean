module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bruchhold, Mathias Weller,
   "Exploiting Low Scanwidth to Resolve Soft Polytomies", arXiv:2511.20771,
   https://arxiv.org/abs/2511.20771, DOI: https://doi.org/10.1007/978-3-032-17801-5_25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20771.CladeContraction
public import Papers.arxiv_2511_20771.SoftPseudoEmbeddingForward

import Mathlib.Data.Fintype.Card

/-!
# Soft Pseudo-Embeddings (Lemma 1, `lem:sdiffspe`)

Backward direction and full equivalence of Lemma 1 (`lem:sdiffspe`): under Assumption 1
(`BinNetSetup`), the binary network `N*` softly displays the phylogenetic tree `T*` if and only if
there exists a soft pseudo-embedding of `T` into `N`.
-/

public section

namespace Papers.arxiv_2511_20771

open FinDigraph

variable {V : Type*} [DecidableEq V]

/-! ### Backward Direction of Lemma 1 (`lem:sdiffspe`) -/

/-- Backward direction of Lemma 1 (`lem:sdiffspe`): any soft pseudo-embedding of `T` into `N`
witnesses that `N*` softly displays `T*`. -/
theorem softlyDisplays_of_exists_softPseudoEmbedding (setup : BinNetSetup V)
    {φ : setup.T.arcs → DirPath setup.N}
    (hφ : IsSoftPseudoEmbedding setup.N setup.T setup.T φ) :
    SoftlyDisplays setup.NStar setup.TStar := by
  classical
  have hT_ot : setup.T.IsOutTree :=
    setup.TStar.addRoot_isOutTree setup.TStar_tree.isOutTree setup.rhoT setup.rhoT_notMem
  have hN_dag : setup.N.IsDAG :=
    setup.NStar.addRoot_isDAG setup.NStar_net.isDAG setup.rhoN setup.rhoN_notMem
      setup.NStar_net.isRooted
  have hN_root : setup.N.IsRooted :=
    setup.NStar.addRoot_isRooted setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted
  have hT_root_eq : setup.T.root hT_ot.isRooted = setup.rhoT :=
    setup.TStar.addRoot_root_eq setup.rhoT setup.rhoT_notMem setup.TStar_tree.isNetwork.isRooted
  have hT_leaves_eq : setup.T.leaves = setup.TStar.leaves :=
    setup.TStar.addRoot_leaves setup.rhoT setup.rhoT_notMem setup.TStar_tree.isNetwork.isRooted
  have hN_leaves_eq : setup.N.leaves = setup.NStar.leaves :=
    setup.NStar.addRoot_leaves setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted
  have hTL_eq_NL : setup.T.leaves = setup.N.leaves := by
    rw [hT_leaves_eq, hN_leaves_eq, setup.leaves_eq]
  have hsub_T : setup.TStar.IsSubdigraph setup.T :=
    ⟨by rw [BinNetSetup.T_eq_addRoot, addRoot_verts]; exact Finset.subset_insert _ _,
     by rw [BinNetSetup.T_eq_addRoot, addRoot_arcs]; exact Finset.subset_insert _ _⟩
  have hfirst_list : ∀ P : DirPath setup.N, P.first ∈ P.verts := fun _ => List.getElem_mem _
  have hlast_list : ∀ P : DirPath setup.N, P.last ∈ P.verts := fun _ => List.getElem_mem _
  -- Construct `N' = ⋃_{a ∈ A(T)} φ(a)`.
  let N' : FinDigraph V :=
    { verts := setup.T.arcs.attach.biUnion fun a => (φ a).verts.toFinset
      arcs := setup.T.arcs.attach.biUnion fun a => (φ a).arcSet
      fst_mem_verts := by
        intro u v huv
        obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp huv
        exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_attach _ _,
          List.mem_toFinset.mpr (List.of_mem_zip (List.mem_toFinset.mp ha)).1⟩
      snd_mem_verts := by
        intro u v huv
        obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp huv
        exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_attach _ _,
          List.mem_toFinset.mpr
            (List.mem_of_mem_tail (List.of_mem_zip (List.mem_toFinset.mp ha)).2)⟩
      loopless := by
        intro u v huv
        obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp huv
        exact setup.N.loopless ((φ a).mem_arcs_of_mem_arcSet ha) }
  have hN'_sub_N : N'.IsSubdigraph setup.N :=
    ⟨fun v hv => by
        obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hv
        exact ((φ a).reaches_of_mem_verts (List.mem_toFinset.mp ha)).1.tgt_mem,
     fun e he => by
        obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp he
        exact (φ a).mem_arcs_of_mem_arcSet ha⟩
  have hN'_dag : N'.IsDAG := by
    let a0 : setup.T.arcs := ⟨(setup.rhoT, setup.TStar.root setup.TStar_tree.isNetwork.isRooted),
      by rw [BinNetSetup.T_eq_addRoot, addRoot_arcs]; exact Finset.mem_insert_self _ _⟩
    refine ⟨⟨(φ a0).first, Finset.mem_biUnion.mpr ⟨a0, Finset.mem_attach _ _,
      List.mem_toFinset.mpr (hfirst_list (φ a0))⟩⟩, fun v hv => ?_⟩
    exact hN_dag.acyclic v (Relation.TransGen.mono (fun _ _ h => hN'_sub_N.arcs_subset h) v v hv)
  -- Key property: `N'.inDeg v ≤ 1` for every `v ∈ N'.verts`!
  have hN'_inDeg_le : ∀ v ∈ N'.verts, N'.inDeg v ≤ 1 := by
    intro v hv
    by_contra hgt
    have h2 : 2 ≤ N'.inDeg v := by omega
    obtain ⟨u1, hu1, u2, hu2, hu12⟩ :=
      Finset.one_lt_card.mp (by unfold inDeg at h2; omega : 1 < (N'.inNeighbors v).card)
    have hu1v : (u1, v) ∈ N'.arcs := mem_inNeighbors.mp hu1
    have hu2v : (u2, v) ∈ N'.arcs := mem_inNeighbors.mp hu2
    have hNin2 : 2 ≤ setup.N.inDeg v := by
      have hsub : N'.inNeighbors v ⊆ setup.N.inNeighbors v := fun z hz =>
        mem_inNeighbors.mpr (hN'_sub_N.arcs_subset (mem_inNeighbors.mp hz))
      exact h2.trans (Finset.card_le_card hsub)
    -- Hence `v` is a non-root reticulation of `N*`, so `N.outDeg v = 1` and `v ∉ L(N) = L(T)`.
    have hv_ne_rho : v ≠ setup.rhoN := by
      rintro rfl
      have h0 : setup.N.inDeg setup.rhoN = 0 := by
        have hr := setup.NStar.addRoot_root_eq setup.rhoN setup.rhoN_notMem
          setup.NStar_net.isRooted
        rw [← hr]; exact setup.N.inDeg_root hN_root
      omega
    have hv_NStar : v ∈ setup.NStar.verts := by
      have hvN := hN'_sub_N.verts_subset hv
      simp only [BinNetSetup.N_eq_addRoot, addRoot_verts, Finset.mem_insert] at hvN
      exact hvN.resolve_left hv_ne_rho
    have hv_ne_rN : v ≠ setup.NStar.root setup.NStar_net.isRooted := by
      intro hr
      have h1 : setup.N.inDeg v = 1 := by
        have := setup.NStar.addRoot_inDeg_of_mem setup.rhoN setup.rhoN_notMem
          setup.NStar_net.isRooted hv_NStar
        rw [hr, setup.NStar.inDeg_root setup.NStar_net.isRooted] at this
        simp only [↓reduceIte] at this
        rw [← hr] at this
        exact this
      omega
    have hbin_v := setup.N_nonroot_binary (hN'_sub_N.verts_subset hv) hv_ne_rho
    have hv_out_N : setup.N.outDeg v = 1 ∧ v ∉ setup.T.leaves := by
      rcases hbin_v with ⟨hin1, _ | _⟩ | ⟨_, hout1⟩
      · omega
      · omega
      · refine ⟨hout1, fun hℓ => ?_⟩
        have h0 := (mem_leaves.mp (hTL_eq_NL ▸ hℓ)).2
        omega
    obtain ⟨w, hw_set⟩ := Finset.card_eq_one.mp hv_out_N.1
    obtain ⟨a1, _, ha1⟩ := Finset.mem_biUnion.mp hu1v
    obtain ⟨a2, _, ha2⟩ := Finset.mem_biUnion.mp hu2v
    have ha12 : a1 ≠ a2 := by
      rintro rfl
      have hnd := (φ a1).nodup_of_isDAG hN_dag
      obtain ⟨k1, hk1, hg1⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha1)
      obtain ⟨k2, hk2, hg2⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha2)
      simp only [DirPath.arcList_eq_zip_tail, List.length_zip, List.length_tail,
        Nat.min_eq_right (Nat.sub_le _ _), List.getElem_zip, List.getElem_tail] at hk1 hk2 hg1 hg2
      have hv1 : (φ a1).verts[k1 + 1]'(by omega) = v := congrArg Prod.snd hg1
      have hv2 : (φ a1).verts[k2 + 1]'(by omega) = v := congrArg Prod.snd hg2
      have hk12 : k1 + 1 = k2 + 1 := (List.Nodup.getElem_inj_iff hnd).mp (hv1.trans hv2.symm)
      have hkeq : k1 = k2 := by omega
      have hu1_eq : u1 = (φ a1).verts[k1]'(by omega) := (congrArg Prod.fst hg1).symm
      have hu2_eq : u2 = (φ a1).verts[k2]'(by omega) := (congrArg Prod.fst hg2).symm
      exact hu12 (hu1_eq.trans (by simp [hkeq, hu2_eq]))
    -- For each `i ∈ {1, 2}`, extract an arc `bi ∈ T.arcs` whose path leaves `v` via `(v, w)`.
    have hleave : ∀ a : setup.T.arcs, (∃ u, (u, v) ∈ (φ a).arcSet) →
        (v ≠ (φ a).last ∧ (v, w) ∈ (φ a).arcSet) ∨
        (v = (φ a).last ∧ ∃ z, ∃ hz : (a.1.2, z) ∈ setup.T.arcs,
          (v, w) ∈ (φ ⟨(a.1.2, z), hz⟩).arcSet) := by
      intro a ⟨u, huv⟩
      have hv_mem : v ∈ (φ a).verts :=
        List.mem_of_mem_tail (List.of_mem_zip (List.mem_toFinset.mp huv)).2
      by_cases hlast : v = (φ a).last
      · right
        refine ⟨hlast, ?_⟩
        have hy_nl : a.1.2 ∉ setup.T.leaves := fun hℓ =>
          hv_out_N.2 (hlast ▸ (hφ.leaf_last a hℓ) ▸ hℓ)
        have hy_pos : 0 < setup.T.outDeg a.1.2 := Nat.pos_of_ne_zero fun h0 =>
          hy_nl (mem_leaves.mpr ⟨setup.T.snd_mem_verts a.2, h0⟩)
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hy_pos
        have haz : (a.1.2, z) ∈ setup.T.arcs := mem_outNeighbors.mp hz
        refine ⟨z, haz, ?_⟩
        have hfa := (φ ⟨(a.1.2, z), haz⟩).firstArc_mem_arcs
        have hf1 : (φ ⟨(a.1.2, z), haz⟩).firstArc.1 = v := by
          change (φ ⟨(a.1.2, z), haz⟩).first = v
          rw [← hφ.last_eq_first a ⟨(a.1.2, z), haz⟩ rfl, hlast]
        have hf2 : (φ ⟨(a.1.2, z), haz⟩).firstArc.2 = w := by
          have : (φ ⟨(a.1.2, z), haz⟩).firstArc.2 ∈ setup.N.outNeighbors v :=
            mem_outNeighbors.mpr (hf1 ▸ hfa)
          rwa [hw_set, Finset.mem_singleton] at this
        have hfeq : (φ ⟨(a.1.2, z), haz⟩).firstArc = (v, w) := Prod.ext hf1 hf2
        exact hfeq ▸ (φ ⟨(a.1.2, z), haz⟩).firstArc_mem_arcSet
      · left
        refine ⟨hlast, ?_⟩
        obtain ⟨w', hvw'⟩ := (φ a).exists_outArc_of_ne_last hv_mem hlast
        have hw'eq : w' = w := by
          have : w' ∈ setup.N.outNeighbors v :=
            mem_outNeighbors.mpr ((φ a).mem_arcs_of_mem_arcSet hvw')
          rwa [hw_set, Finset.mem_singleton] at this
        exact hw'eq ▸ hvw'
    have hnot_first_of_in : ∀ (a : setup.T.arcs) {u : V}, (u, v) ∈ (φ a).arcSet →
        v ≠ (φ a).first := by
      intro a u huv hvf
      have hnd := (φ a).nodup_of_isDAG hN_dag
      have hv_tail : v ∈ (φ a).verts.tail := (List.of_mem_zip (List.mem_toFinset.mp huv)).2
      cases hvs : (φ a).verts with
      | nil => have := (φ a).two_le_length; simp [hvs] at this
      | cons c cs =>
        simp only [DirPath.first_eq_getElem, hvs, List.getElem_cons_zero] at hvf
        simp only [hvs, List.tail_cons, hvf] at hv_tail
        exact (List.nodup_cons.mp (hvs ▸ hnd)).1 hv_tail
    rcases hleave a1 ⟨u1, ha1⟩ with ⟨h1nl, h1vw⟩ | ⟨h1l, z1, hz1, h1vw⟩ <;>
      rcases hleave a2 ⟨u2, ha2⟩ with ⟨h2nl, h2vw⟩ | ⟨h2l, z2, hz2, h2vw⟩
    · -- Both continue past `v`: tails agree by (SPE2), contradicting `not_mem_after_diff_pred`!
      have htail : a1.1.1 = a2.1.1 := by
        by_contra hne
        exact Finset.disjoint_left.mp (hφ.arcDisjoint a1 a2 hne) h1vw h2vw
      have hhd_ne : a1.1.2 ≠ a2.1.2 := fun h => ha12 (Subtype.ext (Prod.ext htail h))
      exact (hφ.eventuallyArcDisjoint a1 a2 htail hhd_ne).not_mem_after_diff_pred
        ((φ a1).nodup_of_isDAG hN_dag) ((φ a2).nodup_of_isDAG hN_dag)
        (List.mem_toFinset.mp ha1) (List.mem_toFinset.mp ha2) hu12
        (List.mem_toFinset.mp h1vw) (List.mem_toFinset.mp h2vw)
    · -- `a1` continues past `v`, `a2` ends at `v`: `a1.1 = a2.2`, so `(φ a1).first = v`.
      have htail : a1.1.1 = a2.1.2 := by
        by_contra hne
        exact Finset.disjoint_left.mp (hφ.arcDisjoint a1 ⟨(a2.1.2, z2), hz2⟩ hne) h1vw h2vw
      have hf := hφ.last_eq_first a2 a1 htail.symm
      exact hnot_first_of_in a1 ha1 (h2l.trans hf)
    · -- Symmetric
      have htail : a1.1.2 = a2.1.1 := by
        by_contra hne
        exact Finset.disjoint_left.mp (hφ.arcDisjoint ⟨(a1.1.2, z1), hz1⟩ a2 hne) h1vw h2vw
      have hf := hφ.last_eq_first a1 a2 htail
      exact hnot_first_of_in a2 ha2 (h1l.trans hf)
    · -- Both end at `v`: `a1.2 = a2.2`, so `a1 = a2` (unique parent in out-tree `T`).
      have hhd : a1.1.2 = a2.1.2 := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (hφ.arcDisjoint ⟨(a1.1.2, z1), hz1⟩ ⟨(a2.1.2, z2), hz2⟩ hne) h1vw h2vw
      have hne_r : a1.1.2 ≠ setup.T.root hT_ot.isRooted := fun hr =>
        (inDeg_eq_zero_iff.mp (setup.T.inDeg_root hT_ot.isRooted)) a1.1.1 (hr ▸ a1.2)
      have hpar1 := hT_ot.eq_parent (setup.T.snd_mem_verts a1.2) hne_r a1.2
      have ha2' : (a2.1.1, a1.1.2) ∈ setup.T.arcs := by rw [hhd]; exact a2.2
      have hpar2 := hT_ot.eq_parent (setup.T.snd_mem_verts a1.2) hne_r ha2'
      exact ha12 (Subtype.ext (Prod.ext (hpar1.trans hpar2.symm) hhd))
  -- Every vertex of `N'` is reachable in `N'` from `r' = (φ a0).first`.
  let rT := setup.TStar.root setup.TStar_tree.isNetwork.isRooted
  let a0 : setup.T.arcs := ⟨(setup.rhoT, rT),
    by rw [BinNetSetup.T_eq_addRoot, addRoot_arcs]; exact Finset.mem_insert_self _ _⟩
  let r' : V := (φ a0).first
  have hpath_in_N' : ∀ a : setup.T.arcs, ∀ u ∈ (φ a).verts, N'.Reaches (φ a).first u := by
    intro a u hu
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
    have hmem : ∀ j (hj : j < (φ a).verts.length), (φ a).verts[j] ∈ N'.verts := fun j hj =>
      Finset.mem_biUnion.mpr ⟨a, Finset.mem_attach _ _, List.mem_toFinset.mpr (List.getElem_mem hj)⟩
    refine ⟨hmem 0 (by have := (φ a).two_le_length; omega), hmem k hk, ?_⟩
    clear hu
    induction k with
    | zero => exact .refl
    | succ m ihm =>
      have hm : m < (φ a).verts.length := by omega
      have harc : ((φ a).verts[m], (φ a).verts[m + 1]) ∈ N'.arcs := by
        refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_attach _ _, List.mem_toFinset.mpr ?_⟩
        rw [DirPath.arcList_eq_zip_tail, List.mem_iff_getElem]
        exact ⟨m, by simp; omega, by simp⟩
      exact (ihm hm).tail harc
  have hr'_reach_first : ∀ a : setup.T.arcs, N'.Reaches r' (φ a).first := by
    intro a
    have hreach : setup.T.Reaches setup.rhoT a.1.1 := by
      rw [← hT_root_eq]
      exact hT_ot.isDAG.root_reaches hT_ot.isRooted (setup.T.fst_mem_verts a.2)
    have haux : ∀ x ∈ setup.T.verts, setup.T.Reaches setup.rhoT x →
        ∀ (b : setup.T.arcs), b.1.1 = x → N'.Reaches r' (φ b).first := by
      intro x hx hrx
      have hp := hrx.path
      clear hx hrx
      induction hp with
      | refl =>
        intro b hb
        have hbeq : b = a0 := by
          have hbT := b.2
          simp only [BinNetSetup.T_eq_addRoot, addRoot_arcs, Finset.mem_insert] at hbT
          rcases hbT with h1 | h2
          · exact Subtype.ext h1
          · exfalso; exact setup.rhoT_notMem (hb ▸ setup.TStar.fst_mem_verts h2)
        rw [hbeq]
        exact reaches_refl (Finset.mem_biUnion.mpr ⟨a0, Finset.mem_attach _ _,
          List.mem_toFinset.mpr (hfirst_list (φ a0))⟩)
      | @tail y z hry hyz ih =>
        intro b hb
        have h1 := ih ⟨(y, z), hyz⟩ rfl
        have h2 := hpath_in_N' ⟨(y, z), hyz⟩ (φ ⟨(y, z), hyz⟩).last (hlast_list _)
        have h3 : (φ ⟨(y, z), hyz⟩).last = (φ b).first := hφ.last_eq_first ⟨(y, z), hyz⟩ b hb.symm
        exact reaches_trans h1 (h3 ▸ h2)
    exact haux a.1.1 (setup.T.fst_mem_verts a.2) hreach a rfl
  have hr'_reach : ∀ v ∈ N'.verts, N'.Reaches r' v := by
    intro v hv
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hv
    exact reaches_trans (hr'_reach_first a) (hpath_in_N' a v (List.mem_toFinset.mp ha))
  have hN'_root : N'.IsRooted := by
    have hr'_mem : r' ∈ N'.verts :=
      Finset.mem_biUnion.mpr ⟨a0, Finset.mem_attach _ _, List.mem_toFinset.mpr (hfirst_list (φ a0))⟩
    have hr'_in0 : N'.inDeg r' = 0 := inDeg_eq_zero_iff.mpr fun u hur =>
      hN'_dag.acyclic r' (hN'_dag.strictReaches_iff_transGen.mp
        (hN'_dag.strictReaches_of_reaches_strict
          (hr'_reach u (N'.fst_mem_verts hur)) (strictReaches_of_arc hur)))
    refine ⟨r', ⟨hr'_mem, hr'_in0⟩, fun w ⟨hwv, hwin⟩ => ?_⟩
    by_contra hne
    obtain ⟨u, _, huw⟩ :=
      (strictReaches_iff_exists_reaches_arc hN'_dag).mp ⟨hr'_reach w hwv, Ne.symm hne⟩
    exact (inDeg_eq_zero_iff.mp hwin) u huw
  have hN'_ot : N'.IsOutTree := ⟨hN'_dag, hN'_root, hN'_inDeg_le⟩
  -- Leaves of `N'` equal `L(T*) = L(N*)`.
  have hN'_leaves : N'.leaves = setup.TStar.leaves := by
    ext ℓ
    rw [mem_leaves, ← hT_leaves_eq]
    constructor
    · rintro ⟨hℓv, hℓout⟩
      obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hℓv
      have hlast : ℓ = (φ a).last := by
        by_contra hne
        obtain ⟨w, hℓw⟩ := (φ a).exists_outArc_of_ne_last (List.mem_toFinset.mp ha) hne
        exact (outDeg_eq_zero_iff.mp hℓout) w
          (Finset.mem_biUnion.mpr ⟨a, Finset.mem_attach _ _, hℓw⟩)
      by_contra hnl
      have hy_nl : a.1.2 ∉ setup.T.leaves := fun h => hnl (hlast ▸ (hφ.leaf_last a h) ▸ h)
      have hy_pos : 0 < setup.T.outDeg a.1.2 := Nat.pos_of_ne_zero fun h0 =>
        hy_nl (mem_leaves.mpr ⟨setup.T.snd_mem_verts a.2, h0⟩)
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hy_pos
      have haz : (a.1.2, z) ∈ setup.T.arcs := mem_outNeighbors.mp hz
      have hf : (φ ⟨(a.1.2, z), haz⟩).first = ℓ :=
        (hφ.last_eq_first a ⟨(a.1.2, z), haz⟩ rfl).symm.trans hlast.symm
      have hfa_mem : (φ ⟨(a.1.2, z), haz⟩).firstArc ∈ N'.arcs :=
        Finset.mem_biUnion.mpr ⟨⟨(a.1.2, z), haz⟩, Finset.mem_attach _ _,
          (φ ⟨(a.1.2, z), haz⟩).firstArc_mem_arcSet⟩
      exact (outDeg_eq_zero_iff.mp hℓout) (φ ⟨(a.1.2, z), haz⟩).firstArc.2 (hf ▸ hfa_mem)
    · intro hℓ
      have hℓ_ne_r : ℓ ≠ setup.T.root hT_ot.isRooted := by
        rw [hT_root_eq]; intro heq
        exact setup.rhoT_notMem (heq ▸ (mem_leaves.mp (hT_leaves_eq ▸ hℓ)).1)
      set p := hT_ot.parent (mem_leaves.mp hℓ).1 hℓ_ne_r
      have hpℓ : (p, ℓ) ∈ setup.T.arcs := hT_ot.parent_arc (mem_leaves.mp hℓ).1 hℓ_ne_r
      have hlast : (φ ⟨(p, ℓ), hpℓ⟩).last = ℓ := hφ.leaf_last ⟨(p, ℓ), hpℓ⟩ hℓ
      have hℓ_mem_v : ℓ ∈ (φ ⟨(p, ℓ), hpℓ⟩).verts := by
        have hm := hlast_list (φ ⟨(p, ℓ), hpℓ⟩)
        rwa [hlast] at hm
      refine ⟨Finset.mem_biUnion.mpr ⟨⟨(p, ℓ), hpℓ⟩, Finset.mem_attach _ _,
        List.mem_toFinset.mpr hℓ_mem_v⟩, ?_⟩
      exact outDeg_eq_zero_iff.mpr fun w hℓw =>
        (outDeg_eq_zero_iff.mp (mem_leaves.mp (hTL_eq_NL ▸ hℓ)).2) w (hN'_sub_N.arcs_subset hℓw)
  -- Vertex image `vertImage x` for `x ∈ V(T*)` = `(φ (parent_T x, x)).last`.
  let vertImage : ∀ x ∈ setup.TStar.verts, V := fun x hx =>
    have hxT : x ∈ setup.T.verts := hsub_T.verts_subset hx
    have hne : x ≠ setup.T.root hT_ot.isRooted := by
      rw [hT_root_eq]; exact fun h => setup.rhoT_notMem (h ▸ hx)
    (φ ⟨(hT_ot.parent hxT hne, x), hT_ot.parent_arc hxT hne⟩).last
  have hvi_last : ∀ (a : setup.T.arcs) (hy : a.1.2 ∈ setup.TStar.verts),
      (φ a).last = vertImage a.1.2 hy := by
    intro a hy
    have hyT : a.1.2 ∈ setup.T.verts := hsub_T.verts_subset hy
    have hne : a.1.2 ≠ setup.T.root hT_ot.isRooted := by
      rw [hT_root_eq]; exact fun h => setup.rhoT_notMem (h ▸ hy)
    have hpar := hT_ot.eq_parent hyT hne a.2
    have haeq : a = ⟨(hT_ot.parent hyT hne, a.1.2), hT_ot.parent_arc hyT hne⟩ :=
      Subtype.ext (Prod.ext hpar rfl)
    exact congrArg (fun e => (φ e).last) haeq
  have hvi_first : ∀ (a : setup.T.arcs) (hx : a.1.1 ∈ setup.TStar.verts),
      (φ a).first = vertImage a.1.1 hx := by
    intro a hx
    have hxT : a.1.1 ∈ setup.T.verts := hsub_T.verts_subset hx
    have hne : a.1.1 ≠ setup.T.root hT_ot.isRooted := by
      rw [hT_root_eq]; exact fun h => setup.rhoT_notMem (h ▸ hx)
    exact (hφ.last_eq_first ⟨(hT_ot.parent hxT hne, a.1.1), hT_ot.parent_arc hxT hne⟩ a rfl).symm
  have hvi_mem_N' : ∀ x (hx : x ∈ setup.TStar.verts), vertImage x hx ∈ N'.verts := fun x hx => by
    have hxT : x ∈ setup.T.verts := hsub_T.verts_subset hx
    have hne : x ≠ setup.T.root hT_ot.isRooted := by
      rw [hT_root_eq]; exact fun h => setup.rhoT_notMem (h ▸ hx)
    exact Finset.mem_biUnion.mpr ⟨⟨(hT_ot.parent hxT hne, x), hT_ot.parent_arc hxT hne⟩,
      Finset.mem_attach _ _, List.mem_toFinset.mpr (hlast_list _)⟩
  -- `vertImage` is injective on `V(T*)` and no `vertImage z` is an internal vertex of any `φ(a)`.
  have hvi_inj : ∀ x hx y hy, vertImage x hx = vertImage y hy → x = y := by
    intro x hx y hy heq
    by_contra hne
    have hxT : x ∈ setup.T.verts := hsub_T.verts_subset hx
    have hyT : y ∈ setup.T.verts := hsub_T.verts_subset hy
    have hxne : x ≠ setup.T.root hT_ot.isRooted := by
      rw [hT_root_eq]; exact fun h => setup.rhoT_notMem (h ▸ hx)
    have hyne : y ≠ setup.T.root hT_ot.isRooted := by
      rw [hT_root_eq]; exact fun h => setup.rhoT_notMem (h ▸ hy)
    let ax : setup.T.arcs := ⟨(hT_ot.parent hxT hxne, x), hT_ot.parent_arc hxT hxne⟩
    let ay : setup.T.arcs := ⟨(hT_ot.parent hyT hyne, y), hT_ot.parent_arc hyT hyne⟩
    obtain ⟨u1, hu1⟩ := (φ ax).exists_lastArc
    obtain ⟨u2, hu2⟩ := (φ ay).exists_lastArc
    have hu1' : (u1, vertImage x hx) ∈ (φ ax).arcSet := hu1
    have hu2' : (u2, vertImage x hx) ∈ (φ ay).arcSet := heq ▸ hu2
    have hu12 : u1 = u2 := by
      have h1 : (u1, vertImage x hx) ∈ N'.arcs :=
        Finset.mem_biUnion.mpr ⟨ax, Finset.mem_attach _ _, hu1'⟩
      have h2 : (u2, vertImage x hx) ∈ N'.arcs :=
        Finset.mem_biUnion.mpr ⟨ay, Finset.mem_attach _ _, hu2'⟩
      have hne_r' : vertImage x hx ≠ N'.root hN'_ot.isRooted := fun hr =>
        (inDeg_eq_zero_iff.mp (N'.inDeg_root hN'_ot.isRooted)) u1 (hr ▸ h1)
      exact (hN'_ot.eq_parent (hvi_mem_N' x hx) hne_r' h1).trans
        (hN'_ot.eq_parent (hvi_mem_N' x hx) hne_r' h2).symm
    subst hu12
    have htail : ax.1.1 = ay.1.1 := by
      by_contra htn
      exact Finset.disjoint_left.mp (hφ.arcDisjoint ax ay htn) hu1' hu2'
    exact (hφ.eventuallyArcDisjoint ax ay htail hne).not_mem_last_arc
      ((φ ax).nodup_of_isDAG hN_dag) ((φ ay).nodup_of_isDAG hN_dag)
      (heq ▸ (φ ay).getLast?_eq_last) (List.mem_toFinset.mp hu1') (List.mem_toFinset.mp hu2')
  have hvi_no_internal : ∀ (a : setup.T.arcs) (z : V) (hz : z ∈ setup.TStar.verts),
      vertImage z hz ∈ (φ a).verts →
      vertImage z hz = (φ a).first ∨ vertImage z hz = (φ a).last := by
    intro a z hz hmem
    by_contra hnot
    push Not at hnot
    obtain ⟨u1, hu1⟩ := (φ a).exists_inArc_of_ne_first hmem hnot.1
    have hzT : z ∈ setup.T.verts := hsub_T.verts_subset hz
    have hzne : z ≠ setup.T.root hT_ot.isRooted := by
      rw [hT_root_eq]; exact fun h => setup.rhoT_notMem (h ▸ hz)
    let az : setup.T.arcs := ⟨(hT_ot.parent hzT hzne, z), hT_ot.parent_arc hzT hzne⟩
    obtain ⟨u2, hu2⟩ := (φ az).exists_lastArc
    have h1 : (u1, vertImage z hz) ∈ N'.arcs :=
      Finset.mem_biUnion.mpr ⟨a, Finset.mem_attach _ _, hu1⟩
    have h2 : (u2, vertImage z hz) ∈ N'.arcs :=
      Finset.mem_biUnion.mpr ⟨az, Finset.mem_attach _ _, hu2⟩
    have hne_r' : vertImage z hz ≠ N'.root hN'_ot.isRooted := fun hr =>
      (inDeg_eq_zero_iff.mp (N'.inDeg_root hN'_ot.isRooted)) u1 (hr ▸ h1)
    have hu12 : u1 = u2 :=
      (hN'_ot.eq_parent (hvi_mem_N' z hz) hne_r' h1).trans
        (hN'_ot.eq_parent (hvi_mem_N' z hz) hne_r' h2).symm
    subst hu12
    have htail : a.1.1 = az.1.1 := by
      by_contra htn
      exact Finset.disjoint_left.mp (hφ.arcDisjoint a az htn) hu1 hu2
    have hhd_ne : a.1.2 ≠ z := by
      intro heq
      have hlast : (φ a).last = vertImage z hz := heq ▸ hvi_last a (heq ▸ hz)
      exact hnot.2 hlast.symm
    exact (hφ.eventuallyArcDisjoint a az htail hhd_ne).not_mem_last_arc
      ((φ a).nodup_of_isDAG hN_dag) ((φ az).nodup_of_isDAG hN_dag)
      (φ az).getLast?_eq_last (List.mem_toFinset.mp hu1) (List.mem_toFinset.mp hu2)
  -- Subtree leaf set of `vertImage x` in `N'` equals `(TStar.subtree x).leaves`!
  have hvi_clade : ∀ x (hx : x ∈ setup.TStar.verts),
      (N'.subtree (vertImage x hx)).leaves = (setup.TStar.subtree x).leaves := by
    intro x hx
    ext ℓ
    rw [mem_subtree_leaves, mem_subtree_leaves, hN'_leaves]
    constructor
    · rintro ⟨hℓ, hreach⟩
      refine ⟨hℓ, ?_⟩
      -- Walk from `ρ_T` to `ℓ` in `T`, giving a path in `N'` from `r'` to `ℓ` via `φ`.
      have hT_reach_ℓ : setup.T.Reaches setup.rhoT ℓ := by
        rw [← hT_root_eq]
        exact hT_ot.isDAG.root_reaches hT_ot.isRooted
          (hsub_T.verts_subset (mem_leaves.mp hℓ).1)
      have hwalk' : ∀ y (hy : y ∈ setup.T.verts), setup.T.Reaches setup.rhoT y →
          ∀ (b : setup.T.arcs), b.1.2 = y →
          ∀ v, N'.Reaches v (φ b).last →
          ∃ a : setup.T.arcs, setup.T.Reaches a.1.2 y ∧ v ∈ (φ a).verts := by
        intro y hy hry
        have hp := hry.path
        clear hy hry
        induction hp with
        | refl =>
          intro b hb
          exfalso
          have hbT := b.2
          simp only [BinNetSetup.T_eq_addRoot, addRoot_arcs, Finset.mem_insert] at hbT
          rcases hbT with h1 | h2
          · exact setup.rhoT_notMem ((congrArg Prod.snd h1).symm.trans hb ▸
              setup.TStar.root_mem_verts _)
          · exact setup.rhoT_notMem (hb ▸ setup.TStar.snd_mem_verts h2)
        | @tail w z hrw hwz ih =>
          intro b hb v hvlast
          have hbeq : b = ⟨(w, z), hwz⟩ := by
            have hzne : z ≠ setup.T.root hT_ot.isRooted := fun hr =>
              (inDeg_eq_zero_iff.mp (setup.T.inDeg_root hT_ot.isRooted)) w (hr ▸ hwz)
            have hb' : (b.1.1, z) ∈ setup.T.arcs := by rw [← hb]; exact b.2
            have hpar := hT_ot.eq_parent (setup.T.snd_mem_verts hwz) hzne hb'
            have hpar2 := hT_ot.eq_parent (setup.T.snd_mem_verts hwz) hzne hwz
            exact Subtype.ext (Prod.ext (hpar.trans hpar2.symm) hb)
          subst hbeq
          let b0 : setup.T.arcs := ⟨(w, z), hwz⟩
          have hf_reach : N'.Reaches (φ b0).first (φ b0).last :=
            hpath_in_N' b0 _ (hlast_list (φ b0))
          rcases hN'_ot.ancestors_linear hf_reach hvlast with hfv | hvf
          · -- `v` lies between `(φ b0).first` and `(φ b0).last`, so `v ∈ (φ b0).verts`!
            refine ⟨b0, reaches_refl (setup.T.snd_mem_verts hwz), ?_⟩
            have hseg : ∀ k (hk : k < (φ b0).verts.length),
                N'.Reaches (φ b0).first v → N'.Reaches v ((φ b0).verts[k]'hk) →
                v ∈ (φ b0).verts := by
              intro k
              induction k with
              | zero =>
                intro hk h1 h2
                have heq : v = (φ b0).first := hN'_dag.antisymm_reaches h2 h1
                exact heq ▸ hfirst_list (φ b0)
              | succ m ihm =>
                intro hk h1 h2
                by_cases heq : v = (φ b0).verts[m + 1]
                · exact heq ▸ List.getElem_mem hk
                · have hm : m < (φ b0).verts.length := by omega
                  have harc : ((φ b0).verts[m], (φ b0).verts[m + 1]) ∈ N'.arcs := by
                    refine Finset.mem_biUnion.mpr ⟨b0, Finset.mem_attach _ _,
                      List.mem_toFinset.mpr ?_⟩
                    rw [DirPath.arcList_eq_zip_tail, List.mem_iff_getElem]
                    exact ⟨m, by simp; omega, by simp⟩
                  have hne_r : (φ b0).verts[m + 1] ≠ N'.root hN'_ot.isRooted := fun hr =>
                    (inDeg_eq_zero_iff.mp (N'.inDeg_root hN'_ot.isRooted)) _ (hr ▸ harc)
                  have hvp := (hN'_ot.strictReaches_iff_reaches_parent (N'.snd_mem_verts harc)
                    hne_r).mp ⟨h2, heq⟩
                  rw [← hN'_ot.eq_parent (N'.snd_mem_verts harc) hne_r harc] at hvp
                  exact ihm hm h1 hvp
            exact hseg ((φ b0).verts.length - 1) (by have := (φ b0).two_le_length; omega)
              hfv hvlast
          · -- `v` reaches `(φ b0).first`!
            by_cases hwr : w = setup.rhoT
            · -- `b0 = a0`, so `(φ b0).first = r'`; hence `v = r' ∈ (φ b0).verts`!
              have hb0eq : b0 = a0 := by
                have h : (w, z) ∈ setup.T.arcs := hwz
                rw [hwr] at h
                simp only [BinNetSetup.T_eq_addRoot, addRoot_arcs, Finset.mem_insert] at h
                rcases h with h1 | h2
                · have hz_eq : z = rT := congrArg Prod.snd h1
                  exact Subtype.ext (Prod.ext hwr hz_eq)
                · exact absurd (setup.TStar.fst_mem_verts h2) setup.rhoT_notMem
              have hvf' : N'.Reaches v r' := by simpa only [hb0eq] using hvf
              have hveq : v = r' := hN'_dag.antisymm_reaches hvf' (hr'_reach v hvf.src_mem)
              exact ⟨b0, reaches_refl (setup.T.snd_mem_verts hwz),
                by rw [hveq, hb0eq]; exact hfirst_list (φ a0)⟩
            · have hw_ne_r : w ≠ setup.T.root hT_ot.isRooted := hT_root_eq.symm ▸ hwr
              have hwv : w ∈ setup.T.verts := setup.T.fst_mem_verts hwz
              let bw : setup.T.arcs := ⟨(hT_ot.parent hwv hw_ne_r, w), hT_ot.parent_arc hwv hw_ne_r⟩
              have hlast_eq : (φ bw).last = (φ b0).first := hφ.last_eq_first bw b0 rfl
              obtain ⟨a, har, hav⟩ := ih bw rfl v (hlast_eq.symm ▸ hvf)
              exact ⟨a, reaches_trans har (reaches_of_arc hwz), hav⟩
      have hℓ_ne_r : ℓ ≠ setup.T.root hT_ot.isRooted := by
        rw [hT_root_eq]; exact fun h => setup.rhoT_notMem (h ▸ (mem_leaves.mp hℓ).1)
      have hℓT : ℓ ∈ setup.T.verts := hsub_T.verts_subset (mem_leaves.mp hℓ).1
      let bℓ : setup.T.arcs := ⟨(hT_ot.parent hℓT hℓ_ne_r, ℓ), hT_ot.parent_arc hℓT hℓ_ne_r⟩
      have hbℓ_last : (φ bℓ).last = ℓ := hφ.leaf_last bℓ (hT_leaves_eq.symm ▸ hℓ)
      obtain ⟨a, ha_reach, hmem_a⟩ := hwalk' ℓ hℓT hT_reach_ℓ bℓ rfl (vertImage x hx)
        (hbℓ_last.symm ▸ hreach)
      have hT_to_TStar : ∀ u ∈ setup.TStar.verts, setup.T.Reaches u ℓ →
          setup.TStar.Reaches u ℓ := by
        intro u hu hur
        have hlift : ∀ w, Relation.ReflTransGen setup.T.toDigraph.Adj u w →
            Relation.ReflTransGen setup.TStar.toDigraph.Adj u w := by
          intro w hp
          induction hp with
          | refl => exact .refl
          | @tail c d hrc hcd ih =>
            have hcdS : (c, d) ∈ setup.TStar.arcs := by
              change (c, d) ∈ setup.T.arcs at hcd
              simp only [BinNetSetup.T_eq_addRoot, addRoot_arcs, Finset.mem_insert] at hcd
              rcases hcd with h1 | h2
              · exfalso
                have hcr : c = setup.rhoT := congrArg Prod.fst h1
                have hrc' : setup.T.Reaches u setup.rhoT :=
                  ⟨hsub_T.verts_subset hu, setup.T.fst_mem_verts a0.2, hcr ▸ hrc⟩
                have hru : setup.T.Reaches setup.rhoT u := by
                  rw [← hT_root_eq]
                  exact hT_ot.isDAG.root_reaches hT_ot.isRooted (hsub_T.verts_subset hu)
                exact setup.rhoT_notMem (hT_ot.isDAG.antisymm_reaches hru hrc' ▸ hu)
              · exact h2
            exact ih.tail hcdS
        exact ⟨hu, (mem_leaves.mp hℓ).1, hlift ℓ hur.path⟩
      rcases hvi_no_internal a x hx hmem_a with hf | hl
      · -- `vertImage x = (φ a).first`
        have haS : a.1 ∈ setup.TStar.arcs := by
          have haT := a.2
          simp only [BinNetSetup.T_eq_addRoot, addRoot_arcs, Finset.mem_insert] at haT
          rcases haT with h1 | h2
          · exfalso
            have haeq : a = a0 := Subtype.ext h1
            rw [haeq] at hf
            have hxT : x ∈ setup.T.verts := hsub_T.verts_subset hx
            have hxne : x ≠ setup.T.root hT_ot.isRooted := by
              rw [hT_root_eq]; exact fun h => setup.rhoT_notMem (h ▸ hx)
            obtain ⟨u, hu⟩ :=
              (φ ⟨(hT_ot.parent hxT hxne, x), hT_ot.parent_arc hxT hxne⟩).exists_lastArc
            have hu' : (u, r') ∈
                (φ ⟨(hT_ot.parent hxT hxne, x), hT_ot.parent_arc hxT hxne⟩).arcSet := by
              change (u, (φ a0).first) ∈ _
              rw [← hf]
              exact hu
            have huN' : (u, r') ∈ N'.arcs :=
              Finset.mem_biUnion.mpr ⟨_, Finset.mem_attach _ _, hu'⟩
            have h0 : N'.inDeg r' = 0 := by
              have hreq : N'.root hN'_root = r' := by
                symm; exact N'.eq_root_of_isRoot hN'_root ⟨Finset.mem_biUnion.mpr
                  ⟨a0, Finset.mem_attach _ _, List.mem_toFinset.mpr (hfirst_list (φ a0))⟩,
                  inDeg_eq_zero_iff.mpr fun w hw => hN'_dag.acyclic r'
                    (hN'_dag.strictReaches_iff_transGen.mp
                      (hN'_dag.strictReaches_of_reaches_strict
                        (hr'_reach w (N'.fst_mem_verts hw)) (strictReaches_of_arc hw)))⟩
              rw [← hreq]; exact N'.inDeg_root hN'_root
            exact (inDeg_eq_zero_iff.mp h0) u huN'
          · exact h2
        have hxeq : x = a.1.1 :=
          hvi_inj x hx a.1.1 (setup.TStar.fst_mem_verts haS)
            (hf.trans (hvi_first a (setup.TStar.fst_mem_verts haS)))
        exact hT_to_TStar x hx (hxeq ▸ reaches_trans (reaches_of_arc a.2) ha_reach)
      · -- `vertImage x = (φ a).last`
        have ha2S : a.1.2 ∈ setup.TStar.verts := by
          have haT := a.2
          simp only [BinNetSetup.T_eq_addRoot, addRoot_arcs, Finset.mem_insert] at haT
          rcases haT with h1 | h2
          · rw [congrArg Prod.snd h1]; exact setup.TStar.root_mem_verts _
          · exact setup.TStar.snd_mem_verts h2
        have hxeq : x = a.1.2 := hvi_inj x hx a.1.2 ha2S (hl.trans (hvi_last a ha2S))
        exact hT_to_TStar x hx (hxeq ▸ ha_reach)
    · rintro ⟨hℓ, hxℓ⟩
      refine ⟨hℓ, ?_⟩
      have haux : ∀ y (hy : y ∈ setup.TStar.verts), setup.TStar.Reaches x y →
          N'.Reaches (vertImage x hx) (vertImage y hy) := by
        intro y hy hxy
        have hp := hxy.path
        clear hxy
        induction hp with
        | refl => exact reaches_refl (hvi_mem_N' x hx)
        | @tail u w hxu huw ih =>
          have hu : u ∈ setup.TStar.verts := setup.TStar.fst_mem_verts huw
          have h1 := ih hu
          let auw : setup.T.arcs := ⟨(u, w), hsub_T.arcs_subset huw⟩
          have h2 := hpath_in_N' auw (φ auw).last (hlast_list (φ auw))
          rw [hvi_first auw hu, hvi_last auw hy] at h2
          exact reaches_trans h1 h2
      have h1 := haux ℓ (mem_leaves.mp hℓ).1 hxℓ
      have hℓ_eq : vertImage ℓ (mem_leaves.mp hℓ).1 = ℓ :=
        hφ.leaf_last _ (hT_leaves_eq.symm ▸ hℓ)
      rwa [hℓ_eq] at h1
  -- Find the highest branching vertex `r''` of `N'` (`outDeg ≥ 2`), setting `N'' = N'.subtree r''`.
  let branchSet := N'.verts.filter fun v => 2 ≤ N'.outDeg v
  have hbr_ne : branchSet.Nonempty := by
    have h2L : 2 ≤ N'.leaves.card := by
      rw [hN'_leaves]; exact setup.TStar_tree.two_le_card_leaves
    obtain ⟨ℓ1, hℓ1, ℓ2, hℓ2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < N'.leaves.card)
    let common := N'.verts.filter fun v => N'.Reaches v ℓ1 ∧ N'.Reaches v ℓ2
    have hcom_ne : common.Nonempty :=
      ⟨N'.root hN'_ot.isRooted, Finset.mem_filter.mpr ⟨N'.root_mem_verts _,
        hN'_ot.isDAG.root_reaches hN'_ot.isRooted (mem_leaves.mp hℓ1).1,
        hN'_ot.isDAG.root_reaches hN'_ot.isRooted (mem_leaves.mp hℓ2).1⟩⟩
    obtain ⟨m, hm_mem, hm_max⟩ :=
      hN'_ot.isDAG.wf_strictReaches_rev.has_min (common : Set V) hcom_ne
    obtain ⟨hmv, hm1, hm2⟩ := Finset.mem_filter.mp hm_mem
    have hm_ne1 : m ≠ ℓ1 := fun h => by
      have h12' : N'.Reaches ℓ1 ℓ2 := h ▸ hm2
      obtain ⟨c, hℓc, _⟩ := (strictReaches_iff_exists_arc_reaches hN'_dag).mp ⟨h12', h12⟩
      exact (outDeg_eq_zero_iff.mp (mem_leaves.mp hℓ1).2) c hℓc
    have hm_ne2 : m ≠ ℓ2 := fun h => by
      have h21' : N'.Reaches ℓ2 ℓ1 := h ▸ hm1
      obtain ⟨c, hℓc, _⟩ := (strictReaches_iff_exists_arc_reaches hN'_dag).mp ⟨h21', Ne.symm h12⟩
      exact (outDeg_eq_zero_iff.mp (mem_leaves.mp hℓ2).2) c hℓc
    obtain ⟨c1, hmc1, hc11⟩ := (strictReaches_iff_exists_arc_reaches hN'_dag).mp ⟨hm1, hm_ne1⟩
    obtain ⟨c2, hmc2, hc22⟩ := (strictReaches_iff_exists_arc_reaches hN'_dag).mp ⟨hm2, hm_ne2⟩
    have hc12 : c1 ≠ c2 := by
      rintro rfl
      exact hm_max c1 (Finset.mem_filter.mpr ⟨N'.snd_mem_verts hmc1, hc11, hc22⟩)
        (strictReaches_of_arc hmc1)
    refine ⟨m, Finset.mem_filter.mpr ⟨hmv, ?_⟩⟩
    have hsub : ({c1, c2} : Finset V) ⊆ N'.outNeighbors m := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact mem_outNeighbors.mpr ‹_›
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hc12] at this
    exact this
  obtain ⟨r'', hr''_mem, hr''_min⟩ :=
    hN'_ot.isDAG.wf_strictReaches.has_min (branchSet : Set V) hbr_ne
  obtain ⟨hr''_v, hr''_deg⟩ := Finset.mem_filter.mp hr''_mem
  let N'' := N'.subtree r''
  -- Every strict ancestor of `r''` in `N'` has `outDeg = 1`, so `r''` reaches EVERY leaf of `N'`,
  -- and every vertex `v ∈ N'.verts` with `N'.Reaches r'' v` has `N''.outDeg v = N'.outDeg v`!
  have hr''_anc_out1 : ∀ u ∈ N'.verts, N'.StrictReaches u r'' → N'.outDeg u = 1 := by
    intro u hu hur
    have hne0 : N'.outDeg u ≠ 0 := fun h0 => by
      obtain ⟨c, huc, _⟩ := (strictReaches_iff_exists_arc_reaches hN'_dag).mp hur
      exact (outDeg_eq_zero_iff.mp h0) c huc
    have hlt2 : ¬ (2 ≤ N'.outDeg u) := fun h2 =>
      hr''_min u (Finset.mem_filter.mpr ⟨hu, h2⟩) hur
    omega
  have hr''_reach_all_leaves : ∀ ℓ ∈ N'.leaves, N'.Reaches r'' ℓ := by
    intro ℓ hℓ
    have hroot_r'' := hN'_dag.root_reaches hN'_ot.isRooted hr''_v
    have hroot_ℓ := hN'_dag.root_reaches hN'_ot.isRooted (mem_leaves.mp hℓ).1
    have hstep_head : ∀ u, Relation.ReflTransGen N'.toDigraph.Adj u r'' →
        N'.Reaches u ℓ → N'.Reaches r'' ℓ := by
      intro u hur
      induction hur using Relation.ReflTransGen.head_induction_on with
      | refl => exact id
      | @head x y hxy hyr ih =>
        intro hxℓ
        have hyr' : N'.Reaches y r'' := ⟨N'.snd_mem_verts hxy, hr''_v, hyr⟩
        have hx_strict : N'.StrictReaches x r'' :=
          hN'_dag.strictReaches_of_strict_reaches (strictReaches_of_arc hxy) hyr'
        have hx1 := hr''_anc_out1 x (N'.fst_mem_verts hxy) hx_strict
        have hxne : x ≠ ℓ := fun h => by
          have h0 := (mem_leaves.mp hℓ).2; rw [← h] at h0; omega
        obtain ⟨c, hxc, hcℓ⟩ := (strictReaches_iff_exists_arc_reaches hN'_dag).mp ⟨hxℓ, hxne⟩
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hx1
        have hyz : y = z := by
          have := mem_outNeighbors.mpr hxy; rwa [hz, Finset.mem_singleton] at this
        have hcz : c = z := by
          have := mem_outNeighbors.mpr hxc; rwa [hz, Finset.mem_singleton] at this
        exact ih (hcz.trans hyz.symm ▸ hcℓ)
    exact hstep_head (N'.root hN'_ot.isRooted) hroot_r''.path hroot_ℓ
  -- Properties of `N'' = N'.subtree r''`:
  have hN''_sub_N' : N''.IsSubdigraph N' :=
    ⟨fun _ hv => (mem_subtree_verts.mp hv).tgt_mem,
     fun _ he => (mem_subtree_arcs.mp he).1⟩
  have hr''_mem_N'' : r'' ∈ N''.verts := mem_subtree_verts.mpr (reaches_refl hr''_v)
  have hN''_lift_path : ∀ a b, N'.Reaches r'' a → Relation.ReflTransGen N'.toDigraph.Adj a b →
      Relation.ReflTransGen N''.toDigraph.Adj a b := by
    intro a b hra hab
    induction hab with
    | refl => exact .refl
    | @tail c d hrc hcd ih =>
      have hc : N'.Reaches r'' c := reaches_trans hra ⟨hra.tgt_mem, N'.fst_mem_verts hcd, hrc⟩
      have hd : N'.Reaches r'' d := reaches_trans hc (reaches_of_arc hcd)
      have hcd'' : (c, d) ∈ N''.arcs := mem_subtree_arcs.mpr ⟨hcd, hc, hd⟩
      exact ih.tail hcd''
  have hN''_reach : ∀ v ∈ N''.verts, N''.Reaches r'' v := fun v hv =>
    ⟨hr''_mem_N'', hv, hN''_lift_path r'' v (reaches_refl hr''_v) (mem_subtree_verts.mp hv).path⟩
  have hN''_ot : N''.IsOutTree := by
    have hdag : N''.IsDAG := ⟨⟨r'', hr''_mem_N''⟩,
      fun v hv => hN'_dag.acyclic v
        (Relation.TransGen.mono (fun _ _ h => hN''_sub_N'.arcs_subset h) v v hv)⟩
    have hroot : N''.IsRooted := by
      have hr''_in0 : N''.inDeg r'' = 0 := inDeg_eq_zero_iff.mpr fun u hur =>
        hdag.acyclic r'' ((hdag.strictReaches_iff_transGen).mp
          (hdag.strictReaches_of_reaches_strict (hN''_reach u (N''.fst_mem_verts hur))
            (strictReaches_of_arc hur)))
      refine ⟨r'', ⟨hr''_mem_N'', hr''_in0⟩, fun w ⟨hwv, hwin⟩ => ?_⟩
      by_contra hne
      obtain ⟨u, _, huw⟩ := (strictReaches_iff_exists_reaches_arc hdag).mp
        ⟨hN''_reach w hwv, Ne.symm hne⟩
      exact (inDeg_eq_zero_iff.mp hwin) u huw
    refine ⟨hdag, hroot, fun v hv => ?_⟩
    have hsub : N''.inNeighbors v ⊆ N'.inNeighbors v := fun u hu =>
      mem_inNeighbors.mpr (hN''_sub_N'.arcs_subset (mem_inNeighbors.mp hu))
    exact (Finset.card_le_card hsub).trans (hN'_inDeg_le v (hN''_sub_N'.verts_subset hv))
  have hN''_outDeg : ∀ v ∈ N''.verts, N''.outDeg v = N'.outDeg v := by
    intro v hv
    have heq : N''.outNeighbors v = N'.outNeighbors v := by
      ext w
      simp only [mem_outNeighbors, N'', mem_subtree_arcs]
      constructor
      · intro h; exact h.1
      · intro hvw
        have hrv : N'.Reaches r'' v := mem_subtree_verts.mp hv
        exact ⟨hvw, hrv, reaches_trans hrv (reaches_of_arc hvw)⟩
    rw [outDeg, heq]; rfl
  have hN''_leaves : N''.leaves = setup.TStar.leaves := by
    ext ℓ
    rw [mem_subtree_leaves, hN'_leaves]
    exact ⟨fun h => h.1, fun h => ⟨h, hr''_reach_all_leaves ℓ (hN'_leaves.symm ▸ h)⟩⟩
  -- `N''` is a leaf-monotone subdigraph of `N*` (since `ρ_N ∉ N''.verts`).
  have hrhoN_not_N'' : setup.rhoN ∉ N''.verts := by
    intro hmem
    have h1 : N'.Reaches r'' setup.rhoN := mem_subtree_verts.mp hmem
    have h0 : setup.N.inDeg setup.rhoN = 0 := by
      have hr := setup.NStar.addRoot_root_eq setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted
      rw [← hr]; exact setup.N.inDeg_root hN_root
    have heq : r'' = setup.rhoN := by
      by_contra hne
      obtain ⟨u, _, hu⟩ := (strictReaches_iff_exists_reaches_arc hN'_dag).mp ⟨h1, hne⟩
      exact (inDeg_eq_zero_iff.mp h0) u (hN'_sub_N.arcs_subset hu)
    have hNout1 : setup.N.outDeg setup.rhoN = 1 := by
      have himg : setup.N.outNeighbors setup.rhoN =
          {setup.NStar.root setup.NStar_net.isRooted} := by
        ext z
        simp only [mem_outNeighbors, BinNetSetup.N_eq_addRoot, addRoot_arcs, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, true_and]
        exact ⟨fun h => h.resolve_right fun hS => setup.rhoN_notMem (setup.NStar.fst_mem_verts hS),
          Or.inl⟩
      rw [outDeg, himg, Finset.card_singleton]
    have hsub : N'.outNeighbors r'' ⊆ setup.N.outNeighbors setup.rhoN := fun z hz =>
      mem_outNeighbors.mpr (heq ▸ hN'_sub_N.arcs_subset (mem_outNeighbors.mp hz))
    have := (Finset.card_le_card hsub).trans hNout1.le
    unfold outDeg at hr''_deg; omega
  have hN''_sub_NStar : N''.IsSubdigraph setup.NStar := by
    refine ⟨fun v hv => ?_, fun e he => ?_⟩
    · have hvN := hN'_sub_N.verts_subset (hN''_sub_N'.verts_subset hv)
      simp only [BinNetSetup.N_eq_addRoot, addRoot_verts, Finset.mem_insert] at hvN
      exact hvN.resolve_left fun h => hrhoN_not_N'' (h ▸ hv)
    · have heN := hN'_sub_N.arcs_subset (hN''_sub_N'.arcs_subset he)
      simp only [BinNetSetup.N_eq_addRoot, addRoot_arcs, Finset.mem_insert] at heN
      exact heN.resolve_left fun h => by
        have h1 : e.1 = setup.rhoN := congrArg Prod.fst h
        exact hrhoN_not_N'' (h1 ▸ N''.fst_mem_verts he)
  have hN''_lmsub : N''.IsLeafMonotoneSubdigraph setup.NStar :=
    ⟨hN''_sub_NStar, by rw [hN''_leaves, setup.leaves_eq]⟩
  have hN''_maxOut : N''.maxOutDeg ≤ 2 := by
    refine Finset.sup_le fun v hv => ?_
    have hsub : N''.outNeighbors v ⊆ setup.NStar.outNeighbors v := fun w hw =>
      mem_outNeighbors.mpr (hN''_sub_NStar.arcs_subset (mem_outNeighbors.mp hw))
    exact (Finset.card_le_card hsub).trans
      ((outDeg_le_maxOutDeg (hN''_sub_NStar.verts_subset hv)).trans setup.NStar_bin.maxOutDeg_le)
  -- Every clade of `T*` is a clade of `N''`!
  have hN''_clades : ∀ x ∈ setup.TStar.verts, ∃ u ∈ N''.verts,
      (N''.subtree u).leaves = (setup.TStar.subtree x).leaves := by
    intro x hx
    by_cases hxr : x = rT
    · subst hxr
      refine ⟨r'', hr''_mem_N'', ?_⟩
      ext ℓ
      rw [@mem_subtree_leaves V _ N'' r'' ℓ, hN''_leaves, mem_subtree_leaves]
      exact ⟨fun ⟨hℓ, _⟩ => ⟨hℓ, setup.TStar_tree.isNetwork.isDAG.root_reaches
          setup.TStar_tree.isNetwork.isRooted (mem_leaves.mp hℓ).1⟩,
        fun ⟨hℓ, _⟩ => ⟨hℓ, hN''_reach ℓ (mem_leaves.mp (hN''_leaves.symm ▸ hℓ)).1⟩⟩
    · -- `x ≠ rT`, so `TStar.subtree x` misses some leaf `ℓ' ∈ L(T*)`, hence `vertImage x` cannot
      -- strictly precede `r''` (since `r''` reaches all leaves), so `vertImage x ∈ N''.verts`!
      have hnot_all : ∃ ℓ' ∈ setup.TStar.leaves, ℓ' ∉ (setup.TStar.subtree x).leaves := by
        have hstrict := (strictReaches_iff_ssubset_subtree_leaves setup.TStar_tree.isOutTree
          (fun z hz hnl => setup.TStar_tree.two_le_outDeg_of_not_leaf hz hnl)
          (setup.TStar.root_mem_verts _) hx).mp
          ⟨setup.TStar_tree.isNetwork.isDAG.root_reaches
            setup.TStar_tree.isNetwork.isRooted hx, Ne.symm hxr⟩
        obtain ⟨ℓ', hℓ'r, hℓ'nx⟩ := Finset.exists_of_ssubset hstrict
        exact ⟨ℓ', (mem_subtree_leaves.mp hℓ'r).1, hℓ'nx⟩
      obtain ⟨ℓ', hℓ', hℓ'nx⟩ := hnot_all
      obtain ⟨ℓ, hℓx⟩ := setup.TStar_tree.isNetwork.isDAG.subtree_leaves_nonempty hx
      have hℓ_mem : ℓ ∈ (N'.subtree (vertImage x hx)).leaves := hvi_clade x hx ▸ hℓx
      have hr''_ℓ : N'.Reaches r'' ℓ :=
        hr''_reach_all_leaves ℓ (hN'_leaves.symm ▸ (mem_subtree_leaves.mp hℓx).1)
      have hv_ℓ : N'.Reaches (vertImage x hx) ℓ := (mem_subtree_leaves.mp hℓ_mem).2
      have hr''_vi : N'.Reaches r'' (vertImage x hx) := by
        rcases hN'_ot.ancestors_linear hr''_ℓ hv_ℓ with h1 | h2
        · exact h1
        · exfalso
          have hℓ'_reach : N'.Reaches (vertImage x hx) ℓ' :=
            reaches_trans h2 (hr''_reach_all_leaves ℓ' (hN'_leaves.symm ▸ hℓ'))
          have hℓ'_in : ℓ' ∈ (N'.subtree (vertImage x hx)).leaves :=
            mem_subtree_leaves.mpr ⟨hN'_leaves.symm ▸ hℓ', hℓ'_reach⟩
          exact hℓ'nx (hvi_clade x hx ▸ hℓ'_in)
      have hvi_N'' : vertImage x hx ∈ N''.verts := mem_subtree_verts.mpr hr''_vi
      refine ⟨vertImage x hx, hvi_N'', ?_⟩
      rw [← hvi_clade x hx]
      ext z
      rw [@mem_subtree_leaves V _ N'' (vertImage x hx) z, hN''_leaves, mem_subtree_leaves,
        hN'_leaves]
      constructor
      · rintro ⟨hz, hrz⟩
        exact ⟨hz, ⟨hvi_mem_N' x hx, hN''_sub_N'.verts_subset hrz.tgt_mem,
          Relation.ReflTransGen.mono (fun _ _ h => hN''_sub_N'.arcs_subset h) _ _ hrz.path⟩⟩
      · rintro ⟨hz, hrz⟩
        refine ⟨hz, ⟨hvi_N'', mem_subtree_verts.mpr
          (hr''_reach_all_leaves z (hN'_leaves.symm ▸ hz)), ?_⟩⟩
        exact hN''_lift_path _ _ hr''_vi hrz.path
  -- Step 1: Suppress all `(1, 1)` vertices of `N''` to obtain `B₀`.
  obtain ⟨B₀, hB₀, hsub_N''_B₀, hno11⟩ := exists_suppress_all_deg_one_one hN''_ot
  obtain ⟨_, hL_N''_B₀, hroot_N''_B₀⟩ := hsub_N''_B₀.isOutTree hB₀
  have hB₀_leaves : B₀.leaves = setup.TStar.leaves := hL_N''_B₀.symm.trans hN''_leaves
  have hB₀_maxOut : B₀.maxOutDeg ≤ 2 := by
    -- Subdivision preserves outDeg of old vertices!
    have hdeg_le : ∀ {A B : FinDigraph V}, IsSubdivisionOf B A →
        B.maxOutDeg ≤ 2 → A.maxOutDeg ≤ 2 := by
      intro A B hsub
      induction hsub with
      | refl => exact id
      | tail _ hst ih =>
        intro hB2
        obtain ⟨u, v, w, huv, hw, hv', ha'⟩ := hst
        have hdeg := (IsSubdivStep.degrees huv hw hv' ha').2.2.1
        refine ih (Finset.sup_le fun z hz => ?_)
        rw [← (hdeg z hz).2]
        exact (outDeg_le_maxOutDeg (hv' ▸ Finset.mem_insert_of_mem hz)).trans hB2
    exact hdeg_le hsub_N''_B₀ hN''_maxOut
  have hB₀_root2 : 2 ≤ B₀.outDeg (B₀.root hB₀.isRooted) := by
    have hreq : N''.root hN''_ot.isRooted = r'' := by
      symm; exact N''.eq_root_of_isRoot hN''_ot.isRooted
        ⟨hr''_mem_N'', inDeg_eq_zero_iff.mpr fun u hur =>
          hN''_ot.isDAG.acyclic r'' ((hN''_ot.isDAG.strictReaches_iff_transGen).mp
            (hN''_ot.isDAG.strictReaches_of_reaches_strict
              (hN''_reach u (N''.fst_mem_verts hur)) (strictReaches_of_arc hur)))⟩
    have h2 := (hroot_N''_B₀ hN''_ot.isRooted).2
    rw [hreq, hN''_outDeg r'' hr''_mem_N''] at h2
    omega
  have hB₀_clades : ∀ x ∈ setup.TStar.verts, ∃ u ∈ B₀.verts,
      (B₀.subtree u).leaves = (setup.TStar.subtree x).leaves := by
    have hcl_sub : ∀ {A B : FinDigraph V}, IsSubdivisionOf B A → A.IsOutTree →
        ∀ z ∈ B.verts, ∃ y ∈ A.verts, (A.subtree y).leaves = (B.subtree z).leaves := by
      intro A B hsub hA
      induction hsub with
      | refl => intro z hz; exact ⟨z, hz, rfl⟩
      | tail hprev hst ih =>
        intro z hz
        have hOT := (IsSubdivisionOf.isOutTree hprev hA).1
        obtain ⟨y1, hy1, hcl1⟩ := hst.clades_eq hOT z hz
        obtain ⟨y2, hy2, hcl2⟩ := ih y1 hy1
        exact ⟨y2, hy2, hcl2.trans hcl1⟩
    intro x hx
    obtain ⟨u, hu, hucl⟩ := hN''_clades x hx
    obtain ⟨y, hy, hycl⟩ := hcl_sub hsub_N''_B₀ hB₀ u hu
    exact ⟨y, hy, hycl.trans hucl⟩
  -- Step 2: Contract extra clades of `B₀` to obtain `T₀ ≃ T*` with `IsBinaryOutResolution B₀ T₀`.
  obtain ⟨T₀, ι₀, hT₀, hBout, hι₀, hT₀_sub_B₀⟩ :=
    exists_binaryOutResolution_of_clades setup.TStar_tree hB₀ hB₀_maxOut hno11 hB₀_root2
      hB₀_leaves hB₀_clades
  -- Step 3: Build a global bijection `κ : V → V` sending `T₀` to `T*` via `ι₀⁻¹`, transporting
  -- `T₀ →* B₀ →* N''` to `T* →* T' →* T†` with `IsLeafRespectingIso T† N'' ι`.
  obtain ⟨κ₀, hκ₀, hκ₀ι, hικ₀⟩ := hι₀.exists_symm
  have hcard_verts : setup.TStar.verts.card = T₀.verts.card := by
    have himg : T₀.verts = setup.TStar.verts.image ι₀ := by
      ext w
      rw [Finset.mem_image]
      exact ⟨fun hw => hι₀.surjOn hw, fun ⟨u, hu, heq⟩ => heq ▸ hι₀.mapsTo u hu⟩
    rw [himg, Finset.card_image_of_injOn hι₀.injOn]
  let A := setup.TStar.verts \ T₀.verts
  let B := T₀.verts \ setup.TStar.verts
  have hcard_AB : A.card = B.card := by
    have h1 := Finset.card_sdiff_add_card_inter setup.TStar.verts T₀.verts
    have h2 := Finset.card_sdiff_add_card_inter T₀.verts setup.TStar.verts
    rw [Finset.inter_comm] at h2
    change A.card + (setup.TStar.verts ∩ T₀.verts).card = setup.TStar.verts.card at h1
    change B.card + (setup.TStar.verts ∩ T₀.verts).card = T₀.verts.card at h2
    omega
  let e : {x // x ∈ A} ≃ {x // x ∈ B} := Fintype.equivOfCardEq (by simp [hcard_AB])
  let κ : V → V := fun w =>
    if hw : w ∈ T₀.verts then κ₀ w
    else if hw' : w ∈ setup.TStar.verts then (e ⟨w, Finset.mem_sdiff.mpr ⟨hw', hw⟩⟩).1
    else w
  have hκ_inj : Function.Injective κ := by
    intro x y hxy
    by_cases hx1 : x ∈ T₀.verts <;> by_cases hy1 : y ∈ T₀.verts
    · simp only [κ, hx1, hy1, ↓reduceDIte] at hxy
      exact hκ₀.injOn hx1 hy1 hxy
    · simp only [κ, hx1, hy1, ↓reduceDIte] at hxy
      have hκx : κ₀ x ∈ setup.TStar.verts := hκ₀.mapsTo x hx1
      by_cases hy2 : y ∈ setup.TStar.verts
      · simp only [hy2, ↓reduceDIte] at hxy
        exact absurd (hxy ▸ hκx) (Finset.mem_sdiff.mp (e _).2).2
      · simp only [hy2, ↓reduceDIte] at hxy
        exact absurd (hxy ▸ hκx) hy2
    · simp only [κ, hx1, hy1, ↓reduceDIte] at hxy
      have hκy : κ₀ y ∈ setup.TStar.verts := hκ₀.mapsTo y hy1
      by_cases hx2 : x ∈ setup.TStar.verts
      · simp only [hx2, ↓reduceDIte] at hxy
        exact absurd (hxy.symm ▸ hκy) (Finset.mem_sdiff.mp (e _).2).2
      · simp only [hx2, ↓reduceDIte] at hxy
        exact absurd (hxy.symm ▸ hκy) hx2
    · simp only [κ, hx1, hy1, ↓reduceDIte] at hxy
      by_cases hx2 : x ∈ setup.TStar.verts <;> by_cases hy2 : y ∈ setup.TStar.verts
      · simp only [hx2, hy2, ↓reduceDIte] at hxy
        have := e.injective (Subtype.ext hxy)
        exact congrArg Subtype.val this
      · simp only [hx2, hy2, ↓reduceDIte] at hxy
        exact absurd (hxy ▸ (Finset.mem_sdiff.mp (e _).2).1) hy1
      · simp only [hx2, hy2, ↓reduceDIte] at hxy
        exact absurd (hxy.symm ▸ (Finset.mem_sdiff.mp (e _).2).1) hx1
      · simp only [hx2, hy2, ↓reduceDIte] at hxy; exact hxy
  have hmap_T₀ : mapDigraph T₀ κ hκ_inj.injOn = setup.TStar := by
    ext v
    · simp only [mapDigraph_verts, Finset.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        simp only [κ, hu, ↓reduceDIte]
        exact hκ₀.mapsTo u hu
      · intro hv
        refine ⟨ι₀ v, hι₀.mapsTo v hv, ?_⟩
        simp only [κ, hι₀.mapsTo v hv, ↓reduceDIte]
        exact hκ₀ι v hv
    · simp only [mapDigraph_arcs, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, b⟩, hab, hEq⟩
        cases hEq
        have ha := T₀.fst_mem_verts hab
        have hb := T₀.snd_mem_verts hab
        simp only [κ, ha, hb, ↓reduceDIte]
        exact (hκ₀.map_arc_iff a ha b hb).mpr hab
      · intro hv
        have ha := setup.TStar.fst_mem_verts hv
        have hb := setup.TStar.snd_mem_verts hv
        refine ⟨(ι₀ v.1, ι₀ v.2), (hι₀.map_arc_iff _ ha _ hb).mpr hv, ?_⟩
        simp only [κ, hι₀.mapsTo _ ha, hι₀.mapsTo _ hb, ↓reduceDIte, hκ₀ι _ ha, hκ₀ι _ hb]
  let T' := mapDigraph B₀ κ hκ_inj.injOn
  let Tdag := mapDigraph N'' κ hκ_inj.injOn
  have hT'_steps : Relation.ReflTransGen IsOutSplitStep setup.TStar T' := by
    rw [← hmap_T₀]
    exact @Relation.ReflTransGen.lift _ _ _ _ (fun D => mapDigraph D κ hκ_inj.injOn)
      (fun _ _ hs => mapDigraph_outSplitStep hκ_inj hs) _ _ hBout.steps
  have hT'_maxOut : T'.maxOutDeg ≤ 2 := by
    refine Finset.sup_le fun v hv => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    have hleaf_B₀ : ∀ ℓ ∈ B₀.leaves, κ ℓ = ℓ := fun ℓ hℓ => by
      have hℓT₀ : ℓ ∈ T₀.leaves := by
        rw [hκ₀.leaves_eq, ← hB₀_leaves]; exact hℓ
      simp only [κ, (mem_leaves.mp hℓT₀).1, ↓reduceDIte]
      exact hκ₀.leaf_id ℓ hℓT₀
    have hiso := isLeafRespectingIso_mapDigraph B₀ κ hκ_inj.injOn hleaf_B₀
    rw [hiso.outDeg_eq hu]
    exact (outDeg_le_maxOutDeg hu).trans hB₀_maxOut
  have hTdag_subdiv : IsSubdivisionOf Tdag T' :=
    @Relation.ReflTransGen.lift _ _ _ _ (fun D => mapDigraph D κ hκ_inj.injOn)
      (fun _ _ hs => mapDigraph_subdivStep hκ_inj hs) _ _ hsub_N''_B₀
  have hleaf_N'' : ∀ ℓ ∈ N''.leaves, κ ℓ = ℓ := fun ℓ hℓ => by
    have hℓT₀ : ℓ ∈ T₀.leaves := by
      rw [hκ₀.leaves_eq, ← hN''_leaves]; exact hℓ
    simp only [κ, (mem_leaves.mp hℓT₀).1, ↓reduceDIte]
    exact hκ₀.leaf_id ℓ hℓT₀
  obtain ⟨ι, hι, _, _⟩ :=
    (isLeafRespectingIso_mapDigraph N'' κ hκ_inj.injOn hleaf_N'').exists_symm
  refine ⟨setup.NStar, T', (isBinaryResolution_iff_eq_of_isBinary setup.NStar_bin).mpr rfl,
    (isBinaryResolution_iff_outResolution_of_isTree setup.TStar_tree).mpr ⟨hT'_steps, hT'_maxOut⟩,
    Tdag, N'', ι, hTdag_subdiv, hN''_lmsub, hι⟩

/-- **Lemma 1 (`lem:sdiffspe`, `main.tex:674-677`)**: The binary network `N*` softly displays the
tree `T*` if and only if there is a soft pseudo-embedding of `T` into `N`. -/
theorem softlyDisplays_iff_exists_softPseudoEmbedding (setup : BinNetSetup V) :
    SoftlyDisplays setup.NStar setup.TStar ↔
      ∃ φ : setup.T.arcs → DirPath setup.N, IsSoftPseudoEmbedding setup.N setup.T setup.T φ :=
  ⟨fun h => let ⟨φ, hφ, _⟩ := exists_softPseudoEmbedding_from_rhoN_of_softlyDisplays setup h
    ⟨φ, hφ⟩,
   fun ⟨_, hφ⟩ => softlyDisplays_of_exists_softPseudoEmbedding setup hφ⟩

end Papers.arxiv_2511_20771
