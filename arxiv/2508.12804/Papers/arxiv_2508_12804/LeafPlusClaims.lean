module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Vesna Iršič Chenoweth, Sandi
   Klavžar, Gang Zhang, "Revisiting d-distance (independent) domination in trees and in
   bipartite graphs", arXiv:2508.12804, https://arxiv.org/abs/2508.12804, DOI:
   https://doi.org/10.1016/j.disc.2025.114972. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12804.LeafBoundsMin

/-!
# Leaf-Count Helpers and $n + \ell$ Support-Vertex Reductions

Leaf-count helpers under pendant-path deletion, path characterization by $\ell = 2$, and the
inductive steps for Claim `claim:path-support-vertex-n+l` and Claim `claim:P_d-support-vertex-n+l`
from Section 4 of Csilla Bujtás, Vesna Iršič Chenoweth, Sandi Klavžar, and Gang Zhang,
*"Revisiting $d$-distance (independent) domination in trees and in bipartite graphs"*
(`arXiv:2508.12804`).

## Main declarations

- `nonempty_iso_pathGraph_of_ncard_leafSet_eq_two`: a finite tree on $n \ge 2$ vertices with
  $\ell = 2$ leaves is isomorphic to $P_n$.
- `leafSet_ncard_bridgeReachSet_of_isAttachedPath`: leaf-count change under deleting an attached
  pendant path $P_k$.
- `indepDistDomNum_lt_add_leafSet_of_isDoublePathSupportVertex_of_ih`: inductive step for Claim
  `claim:path-support-vertex-n+l`.
- `isPathCoronaTree_of_isPathSupportVertex_succ_n_add_l`: inductive step for Claim
  `claim:P_d-support-vertex-n+l` (split across Case D1 and Case D2).

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2508_12804

open SimpleGraph

/-! ### 1. Leaf-Count Helpers for Path Characterizations and Attached-Path Deletions -/

section LeafHelpersPlus

private lemma mem_nbrFinset {V : Type*} {G : SimpleGraph V} {v w : V}
    [Fintype (G.neighborSet v)] : w ∈ G.neighborFinset v ↔ G.Adj v w := by
  simp

lemma nonempty_iso_pathGraph_of_ncard_leafSet_eq_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hl : T.leafSet.ncard = 2) :
    Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  classical
  have hdeg_le : ∀ v : V, T.degree v ≤ 2 := by
    intro v
    by_contra hlt
    have hv3 : 3 ≤ T.degree v := by omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hv3
    have hleaf_of_nbr : ∀ w ∈ T.neighborFinset v,
        ∃ l ∈ T.leafFinset, l ∈ T.bridgeReachSet w v := by
      intro w hw
      have hvw : T.Adj v w := mem_nbrFinset.mp hw
      let B := T.bridgeReachSet w v
      have : Fintype B := Fintype.ofFinite B
      have : Nonempty B := ⟨⟨w, T.self_mem_bridgeReachSet w v⟩⟩
      let T_B := T.induce B
      have hT_B : T_B.IsTree := hT.isTree_induce_bridgeReachSet w v
      by_cases h1 : Fintype.card B = 1
      · have hdeg_w0 : T_B.degree ⟨w, T.self_mem_bridgeReachSet w v⟩ = 0 := by
          have : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp (by omega)
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
          intro z hz
          exact (mem_nbrFinset.mp hz).ne.symm (Subsingleton.elim z _)
        have hdeg_w := degree_induce_bridgeReachSet_root_add_one hT hvw
        have hleaf_w : T.IsLeaf w := isLeaf_iff_degree_eq_one.mpr (by rw [← hdeg_w, hdeg_w0])
        exact ⟨w, mem_leafFinset.mpr hleaf_w, T.self_mem_bridgeReachSet w v⟩
      · have hpos := Fintype.card_pos (α := B)
        have h2 : 2 ≤ Fintype.card B := by omega
        have h2l := two_le_ncard_leafSet_of_isTree hT_B h2
        rw [← T_B.card_leafFinset_eq_ncard_leafSet] at h2l
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2l
        obtain ⟨x, hx, hne_x⟩ :
            ∃ x ∈ T_B.leafFinset, x ≠ ⟨w, T.self_mem_bridgeReachSet w v⟩ := by
          by_cases ha0 : a = ⟨w, T.self_mem_bridgeReachSet w v⟩
          · exact ⟨b, hb, fun h ↦ hab (ha0.trans h.symm)⟩
          · exact ⟨a, ha, ha0⟩
        have hx_deg : T_B.degree x = 1 := isLeaf_iff_degree_eq_one.mp (mem_leafFinset.mp hx)
        have hne_val : x.1 ≠ w := fun h ↦ hne_x (Subtype.ext h)
        have hx_T : T.degree x.1 = 1 := by
          rw [← degree_induce_bridgeReachSet_eq_of_ne hT hvw hne_val]; exact hx_deg
        exact ⟨x.1, mem_leafFinset.mpr (isLeaf_iff_degree_eq_one.mpr hx_T), x.2⟩
    let leafOf : V → V := fun w ↦
      if hw : w ∈ T.neighborFinset v then (hleaf_of_nbr w hw).choose else v
    have hleaf_mem : ∀ w ∈ T.neighborFinset v, leafOf w ∈ T.leafFinset := fun w hw ↦ by
      dsimp only [leafOf]; split_ifs; exact (hleaf_of_nbr w hw).choose_spec.1
    have hleaf_br : ∀ w ∈ T.neighborFinset v, leafOf w ∈ T.bridgeReachSet w v := fun w hw ↦ by
      dsimp only [leafOf]; split_ifs; exact (hleaf_of_nbr w hw).choose_spec.2
    have hinj : Set.InjOn leafOf (T.neighborFinset v) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
      by_contra hne
      have hdisj := disjoint_bridgeReachSet_of_ne hT (mem_nbrFinset.mp hw₁)
        (mem_nbrFinset.mp hw₂) hne
      exact Set.disjoint_left.mp hdisj (hleaf_br w₁ hw₁) (heq ▸ hleaf_br w₂ hw₂)
    have himg_sub : (T.neighborFinset v).image leafOf ⊆ T.leafFinset :=
      Finset.image_subset_iff.mpr hleaf_mem
    have hcard_le : (T.neighborFinset v).card ≤ T.leafFinset.card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card himg_sub
    rw [T.card_leafFinset_eq_ncard_leafSet] at hcard_le
    omega
  exact hT.nonempty_iso_pathGraph_of_degree_le_two hdeg_le

private lemma attachedPath_tip_isLeaf {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {v u : V} {k : ℕ} (hp : IsAttachedPath T v u k)
    (e : T.induce (T.bridgeReachSet u v) ≃g pathGraph k)
    (he0 : (e ⟨u, T.self_mem_bridgeReachSet u v⟩).val = 0) :
    T.IsLeaf (e.symm ⟨k - 1, by
      have := (e ⟨u, T.self_mem_bridgeReachSet u v⟩).isLt; omega⟩).1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨hk, hvu, _⟩ := (isAttachedPath_iff _ _ _ _).mp hp
  let B := T.bridgeReachSet u v
  have : Fintype B := Fintype.ofFinite B
  let tip : B := e.symm ⟨k - 1, by omega⟩
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · have hB_card : Fintype.card B = 1 := by
      have h := Fintype.card_congr e.toEquiv
      rw [Fintype.card_fin] at h
      exact h
    have hsub : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hdeg_B : (T.induce B).degree ⟨u, T.self_mem_bridgeReachSet u v⟩ = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro z hz
      exact (mem_nbrFinset.mp hz).ne.symm (Subsingleton.elim z _)
    have htu : (e.symm ⟨1 - 1, by omega⟩) = ⟨u, T.self_mem_bridgeReachSet u v⟩ :=
      Subsingleton.elim _ _
    have htu1 : (e.symm ⟨1 - 1, by omega⟩).1 = u := congrArg Subtype.val htu
    have hadd : (T.induce B).degree ⟨u, T.self_mem_bridgeReachSet u v⟩ + 1 = T.degree u := by
      convert degree_induce_bridgeReachSet_root_add_one hT hvu
    rw [isLeaf_iff_degree_eq_one, htu1, ← hadd, hdeg_B]
  · have hne_u : tip.1 ≠ u := fun heq ↦ by
      have hsub : tip = ⟨u, T.self_mem_bridgeReachSet u v⟩ := Subtype.ext heq
      have h1 := congrArg (fun z ↦ (e z).val) hsub
      dsimp only [tip] at h1
      rw [e.apply_symm_apply, he0] at h1
      change k - 1 = 0 at h1
      omega
    have hdeg_tip : (T.induce B).degree tip = T.degree tip.1 := by
      convert degree_induce_bridgeReachSet_eq_of_ne hT hvu hne_u
    rw [isLeaf_iff_degree_eq_one, ← hdeg_tip, ← e.degree_eq, e.apply_symm_apply]
    have hle : (pathGraph k).degree ⟨k - 1, by omega⟩ ≤ 1 :=
      (pathGraph_degree_le_one_iff hk2 ⟨k - 1, by omega⟩).mpr (Or.inr rfl)
    have hge : 1 ≤ (pathGraph k).degree ⟨k - 1, by omega⟩ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨⟨k - 2, by omega⟩,
        mem_nbrFinset.mpr (pathGraph_adj.mpr (Or.inr (by dsimp; omega)))⟩
    omega

lemma leafSet_ncard_bridgeReachSet_of_isAttachedPath {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {v u : V} {k : ℕ}
    (hp : IsAttachedPath T v u k) :
    (T.induce (T.bridgeReachSet v u)).leafSet.ncard ≤ T.leafSet.ncard ∧
      (3 ≤ T.degree v → (T.induce (T.bridgeReachSet v u)).leafSet.ncard + 1 ≤ T.leafSet.ncard) ∧
      ((T.induce (T.bridgeReachSet v u)).leafSet.ncard = T.leafSet.ncard → T.degree v = 2) := by
  classical
  obtain ⟨hk, hvu, ⟨e, he0⟩⟩ := (isAttachedPath_iff _ _ _ _).mp hp
  let S' := T.bridgeReachSet v u
  let T' := T.induce S'
  let v₀ : S' := ⟨v, T.self_mem_bridgeReachSet v u⟩
  let tip : T.bridgeReachSet u v := e.symm ⟨k - 1, by omega⟩
  have htip_leaf : tip.1 ∈ T.leafFinset :=
    mem_leafFinset.mpr (attachedPath_tip_isLeaf hT hp e he0)
  have htip_not_S' : tip.1 ∉ S' := (mem_bridgeReachSet_compl_iff hT hvu tip.1).mp tip.2
  let L_S' : Finset V := (T'.leafFinset.erase v₀).image Subtype.val
  have hLS'_sub : L_S' ⊆ T.leafFinset := fun z hz ↦ by
    rw [Finset.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [Finset.mem_erase, mem_leafFinset, isLeaf_iff_degree_eq_one] at hw
    rw [mem_leafFinset, isLeaf_iff_degree_eq_one,
      ← degree_induce_bridgeReachSet_eq_of_ne hT hvu.symm (fun h ↦ hw.1 (Subtype.ext h))]
    exact hw.2
  have htip_not_LS' : tip.1 ∉ L_S' := fun h ↦ by
    rw [Finset.mem_image] at h
    obtain ⟨w, _, hw⟩ := h
    exact htip_not_S' (hw ▸ w.2)
  have hsum_leaf : L_S'.card + 1 ≤ T.leafFinset.card := by
    rw [← Finset.card_insert_of_notMem htip_not_LS']
    exact Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨htip_leaf, hLS'_sub⟩)
  have hLS'_card : L_S'.card = (T'.leafFinset.erase v₀).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hdeg_v : T'.degree v₀ + 1 = T.degree v := by
    convert degree_induce_bridgeReachSet_root_add_one hT hvu.symm
  rw [← T.card_leafFinset_eq_ncard_leafSet, ← T'.card_leafFinset_eq_ncard_leafSet]
  refine ⟨?_, ?_, ?_⟩
  · by_cases hv₀ : v₀ ∈ T'.leafFinset
    · have hc := Finset.card_erase_add_one hv₀; omega
    · rw [Finset.erase_eq_of_notMem hv₀] at hLS'_card; omega
  · intro hv3
    have hv₀_not : v₀ ∉ T'.leafFinset := fun hv₀ ↦ by
      have h1 : T'.degree v₀ = 1 := isLeaf_iff_degree_eq_one.mp (mem_leafFinset.mp hv₀)
      omega
    rw [Finset.erase_eq_of_notMem hv₀_not] at hLS'_card
    omega
  · intro heq
    by_cases hv₀ : v₀ ∈ T'.leafFinset
    · have h1 : T'.degree v₀ = 1 := isLeaf_iff_degree_eq_one.mp (mem_leafFinset.mp hv₀)
      omega
    · rw [Finset.erase_eq_of_notMem hv₀] at hLS'_card
      omega

private lemma isAttachedPath_degree_le_two {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {v u : V} {k : ℕ} (hp : IsAttachedPath T v u k)
    {z : V} (hz : z ∈ T.bridgeReachSet u v) : T.degree z ≤ 2 := by
  classical
  obtain ⟨hk, hvu, ⟨e, he0⟩⟩ := (isAttachedPath_iff _ _ _ _).mp hp
  by_cases hzu : z = u
  · subst hzu
    have hadd := degree_induce_bridgeReachSet_root_add_one hT hvu
    have hle1 :
        (T.induce (T.bridgeReachSet z v)).degree ⟨z, T.self_mem_bridgeReachSet z v⟩ ≤ 1 := by
      rw [← e.degree_eq]
      rcases Nat.eq_or_lt_of_le hk with rfl | hk2
      · have h0 : (pathGraph 1).degree (e ⟨z, T.self_mem_bridgeReachSet z v⟩) = 0 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
          intro a ha
          exact (mem_nbrFinset.mp ha).ne (Subsingleton.elim _ _)
        omega
      · exact (pathGraph_degree_le_one_iff hk2 _).mpr (Or.inl he0)
    omega
  · have hdeg := degree_induce_bridgeReachSet_eq_of_ne hT hvu (z := ⟨z, hz⟩) hzu
    change (T.induce (T.bridgeReachSet u v)).degree ⟨z, hz⟩ = T.degree z at hdeg
    rw [← hdeg, ← e.degree_eq, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : (pathGraph k).neighborFinset (e ⟨z, hz⟩) ⊆
        {⟨(e ⟨z, hz⟩).val - 1, by have := (e ⟨z, hz⟩).isLt; omega⟩,
          ⟨min ((e ⟨z, hz⟩).val + 1) (k - 1), by omega⟩} := fun a ha ↦ by
      have hadj := pathGraph_adj.mp (mem_nbrFinset.mp ha)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hadj with h1 | h2
      · right; apply Fin.ext; dsimp; have := a.isLt; omega
      · left; apply Fin.ext; dsimp; omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

end LeafHelpersPlus

/-! ### 2. Claim C (`claim:path-support-vertex-n+l`) and Claim D (`claim:P_d-support-vertex-n+l`) -/

section ClaimsCandD

private lemma three_le_degree_of_isDoublePathSupportVertex {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {d i j : ℕ}
    (hid : i ≤ d - 1) (hjd : j ≤ d)
    (hn : 2 * d + 2 ≤ Fintype.card V) {v u₁ u₂ : V} (hne : u₁ ≠ u₂)
    (hp₁ : IsAttachedPath T v u₁ i) (hp₂ : IsAttachedPath T v u₂ j) :
    3 ≤ T.degree v := by
  classical
  obtain ⟨_, hvu₁, _⟩ := (isAttachedPath_iff _ _ _ _).mp hp₁
  obtain ⟨_, hvu₂, _⟩ := (isAttachedPath_iff _ _ _ _).mp hp₂
  by_contra hlt
  have hdeg2 : T.degree v ≤ 2 := by omega
  have hu12 : ({u₁, u₂} : Finset V) ⊆ T.neighborFinset v := fun w hw ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact mem_nbrFinset.mpr ‹_›
  have hsub_eq : T.neighborFinset v = {u₁, u₂} := (Finset.eq_of_subset_of_card_le hu12 (by
    rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg2)).symm
  have hbr_v : T.bridgeReachSet v u₁ = insert v (T.bridgeReachSet u₂ v) := by
    ext z
    rw [hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hvu₁, Set.mem_insert_iff,
      Set.mem_insert_iff, Set.mem_iUnion₂]
    constructor
    · rintro (rfl | ⟨c, ⟨hvc, hcne⟩, hzc⟩)
      · exact Or.inl rfl
      · have hc_mem : c ∈ ({u₁, u₂} : Finset V) := hsub_eq ▸ mem_nbrFinset.mpr hvc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
        rcases hc_mem with rfl | rfl
        · exact absurd rfl hcne
        · exact Or.inr hzc
    · rintro (rfl | hzu)
      · exact Or.inl rfl
      · exact Or.inr ⟨u₂, ⟨hvu₂, hne.symm⟩, hzu⟩
  have hc1 := card_bridgeReachSet_of_isAttachedPath hp₁
  have hc2 := card_bridgeReachSet_of_isAttachedPath hp₂
  have hsum := card_bridgeReachSet_compl_eq hT hvu₁.symm
  have hbr_v_card : Nat.card (T.bridgeReachSet v u₁) ≤ 1 + Nat.card (T.bridgeReachSet u₂ v) := by
    rw [hbr_v, Nat.card_coe_set_eq, Nat.card_coe_set_eq, add_comm]
    exact Set.ncard_insert_le v (T.bridgeReachSet u₂ v)
  rw [← Nat.card_coe_set_eq] at hsum
  omega

lemma indepDistDomNum_lt_add_leafSet_of_isDoublePathSupportVertex_of_ih {V : Type*}
    [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {d i j : ℕ} (hd : 2 ≤ d)
    (hi1 : 1 ≤ i) (hid : i ≤ d - 1) (hj1 : 1 ≤ j) (hjd : j ≤ d) (hij : i ≤ j)
    (hn : 2 * d + 2 ≤ Fintype.card V)
    (ih : ∀ {S' : Set V}, [Fintype S'] → (T.induce S').IsTree →
      d ≤ Fintype.card S' → Fintype.card S' < Fintype.card V →
      (d + 2) * (T.induce S').indepDistDomNum d ≤
        Fintype.card S' + (T.induce S').leafSet.ncard)
    {v : V} (hdbl : IsDoublePathSupportVertex T i j v) :
    (d + 2) * T.indepDistDomNum d < Fintype.card V + T.leafSet.ncard := by
  classical
  obtain ⟨u₁, u₂, hne, hp₁, hp₂⟩ := (isDoublePathSupportVertex_iff _ _ _ _).mp hdbl
  have hv3 := three_le_degree_of_isDoublePathSupportVertex hT hid hjd hn hne hp₁ hp₂
  obtain ⟨_, hvu₁, _⟩ := (isAttachedPath_iff _ _ _ _).mp hp₁
  let S' := T.bridgeReachSet v u₁
  have : Fintype S' := Fintype.ofFinite S'
  let T' := T.induce S'
  have hT' : T'.IsTree := hT.isTree_induce_bridgeReachSet v u₁
  have hdom_le : T.indepDistDomNum d ≤ T'.indepDistDomNum d := by
    convert indepDistDomNum_le_delete_attachedPath_of_le hT hd hi1 hid hj1 hjd hij hne hp₁ hp₂
  have hc1 := card_bridgeReachSet_of_isAttachedPath hp₁
  have hsum := card_bridgeReachSet_compl_eq hT hvu₁.symm
  have hcard_S' : Fintype.card S' + i = Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, ← hc1, Nat.card_coe_set_eq]
    exact hsum
  have hleaf : T'.leafSet.ncard + 1 ≤ T.leafSet.ncard := by
    convert (leafSet_ncard_bridgeReachSet_of_isAttachedPath hT hp₁).2.1 hv3
  have hih : (d + 2) * T'.indepDistDomNum d ≤ Fintype.card S' + T'.leafSet.ncard := by
    convert ih hT' (by omega) (by omega)
  have hmul := Nat.mul_le_mul_left (d + 2) hdom_le
  omega

private lemma isPathCoronaTree_of_isPathSupportVertex_succ_n_add_l_caseD2.{u} {V : Type u}
    [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (hn : 2 * d + 2 ≤ Fintype.card V)
    (ih : ∀ {W : Type u} [Fintype W] {T' : SimpleGraph W},
      T'.IsTree → d ≤ Fintype.card W → Fintype.card W < Fintype.card V →
      (d + 2) * T'.indepDistDomNum d ≤ Fintype.card W + T'.leafSet.ncard ∧
        ((d + 2) * T'.indepDistDomNum d = Fintype.card W + T'.leafSet.ncard →
          Fintype.card W = d ∨ IsPathCoronaTree T' d))
    {v u : V} (hp : IsPathSupportVertex T (d + 1) v) (hvu : T.Adj v u)
    (hpu : IsAttachedPath T v u (d + 1))
    (e : T.induce (T.bridgeReachSet u v) ≃g pathGraph (d + 1))
    (he0 : (e ⟨u, T.self_mem_bridgeReachSet u v⟩).val = 0)
    (hv2 : T.degree v = 2) :
    (d + 2) * T.indepDistDomNum d ≤ Fintype.card V + T.leafSet.ncard ∧
      ((d + 2) * T.indepDistDomNum d = Fintype.card V + T.leafSet.ncard →
        IsPathCoronaTree T d) := by
  classical
  let S' := T.bridgeReachSet v u
  have : Fintype S' := Fintype.ofFinite S'
  let T' := T.induce S'
  have hc_u := card_bridgeReachSet_of_isAttachedPath hpu
  have hT'_deg : T'.degree ⟨v, T.self_mem_bridgeReachSet v u⟩ = 1 := by
    have hadd : T'.degree ⟨v, T.self_mem_bridgeReachSet v u⟩ + 1 = T.degree v := by
      convert degree_induce_bridgeReachSet_root_add_one hT hvu.symm
    omega
  obtain ⟨v'_sub, hv'_nbr⟩ : ∃ w, w ∈ T'.neighborFinset ⟨v, T.self_mem_bridgeReachSet v u⟩ := by
    have hpos : 0 < (T'.neighborFinset ⟨v, T.self_mem_bridgeReachSet v u⟩).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hT'_deg]; omega
    exact Finset.card_pos.mp hpos
  let v' : V := v'_sub.1
  have hvv' : T.Adj v v' := (mem_nbrFinset (G := T')).mp hv'_nbr
  have hv'_ne_u : v' ≠ u := fun h ↦ by
    have hm : v' ∈ T.bridgeReachSet v u := v'_sub.2
    rw [h] at hm
    exact not_mem_bridgeReachSet_right hT hvu hm
  have hnbr_v_sub : T.neighborFinset v = {u, v'} := (Finset.eq_of_subset_of_card_le (fun w hw ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact mem_nbrFinset.mpr ‹_›)
    (by rw [Finset.card_pair hv'_ne_u.symm, SimpleGraph.card_neighborFinset_eq_degree, hv2])).symm
  have hB_vv' : T.bridgeReachSet v v' = insert v (T.bridgeReachSet u v) := by
    ext z
    rw [hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hvv', Set.mem_insert_iff,
      Set.mem_insert_iff, Set.mem_iUnion₂]
    constructor
    · rintro (rfl | ⟨c, ⟨hvc, hcne⟩, hzc⟩)
      · exact Or.inl rfl
      · have hc_mem : c ∈ ({u, v'} : Finset V) := hnbr_v_sub ▸ mem_nbrFinset.mpr hvc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
        rcases hc_mem with rfl | rfl
        · exact Or.inr hzc
        · exact absurd rfl hcne
    · rintro (rfl | hzu)
      · exact Or.inl rfl
      · exact Or.inr ⟨u, ⟨hvu, hv'_ne_u.symm⟩, hzu⟩
  have hdeg_vv' : ∀ z ∈ T.bridgeReachSet v v', T.degree z ≤ 2 := fun z hz ↦ by
    rw [hB_vv', Set.mem_insert_iff] at hz
    rcases hz with rfl | hzu
    · exact hv2.le
    · exact isAttachedPath_degree_le_two hT hpu hzu
  have hcard_B_vv' : Nat.card (T.bridgeReachSet v v') = d + 2 := by
    have hv_not : v ∉ T.bridgeReachSet u v := not_mem_bridgeReachSet_right hT hvu.symm
    rw [hB_vv', Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hv_not (Set.toFinite _),
      ← Nat.card_coe_set_eq, hc_u, add_comm]
  have hp'' : IsAttachedPath T v' v (d + 2) := by
    have h0 := isAttachedPath_of_forall_mem_bridgeReachSet_degree_le_two hT hvv'.symm hdeg_vv'
    rwa [hcard_B_vv'] at h0
  let S'' := T.bridgeReachSet v' v
  have : Fintype S'' := Fintype.ofFinite S''
  let T'' := T.induce S''
  have hT'' : T''.IsTree := hT.isTree_induce_bridgeReachSet v' v
  have hsum'' := card_bridgeReachSet_compl_eq hT hvv'
  have hcard_S'' : Fintype.card S'' + (d + 2) = Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, ← hcard_B_vv', Nat.card_coe_set_eq]
    exact hsum''
  have hleaf''_le : T''.leafSet.ncard ≤ T.leafSet.ncard := by
    convert (leafSet_ncard_bridgeReachSet_of_isAttachedPath hT hp'').1
  have hleaf''_eq : T''.leafSet.ncard = T.leafSet.ncard → T.degree v' = 2 := by
    convert (leafSet_ncard_bridgeReachSet_of_isAttachedPath hT hp'').2.2
  have hdom''_le : T.indepDistDomNum d ≤ T''.indepDistDomNum d + 1 := by
    obtain ⟨D'', hD'', hD''_card⟩ :=
      T''.exists_isIndepDistDominatingSet_card_eq_indepDistDomNum_of_pos (by omega : 0 < d)
    let x₂ : T.bridgeReachSet u v := e.symm ⟨d - 1, by omega⟩
    let D : Finset V := insert x₂.1 (D''.image Subtype.val)
    have hx₂_in_vv' : x₂.1 ∈ T.bridgeReachSet v v' :=
      hB_vv'.symm ▸ Set.mem_insert_of_mem v x₂.2
    have hx₂_not : x₂.1 ∉ S'' :=
      (mem_bridgeReachSet_compl_iff hT hvv'.symm x₂.1).mp hx₂_in_vv'
    have hcut := (hT.isBridge_of_adj hvv').isBridgeCut_bridgeReachSet hvv'
    have hdist_x2_v : T.dist x₂.1 v = d := by
      have h1 := (isAttachedPath_dist_le_and_pair hT hpu e he0).1 x₂.1 x₂.2 |>.1
      have hval : (e x₂).val = d - 1 := congrArg Fin.val (e.apply_symm_apply _)
      rw [SimpleGraph.dist_comm, h1, hval]
      omega
    have hind : T.IsIndepSet (D : Set V) := by
      rintro a ha b hb hne_ab hadj
      simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
        Finset.mem_coe, D] at ha hb
      rcases ha with rfl | ⟨a', ha', rfl⟩ <;> rcases hb with rfl | ⟨b', hb', rfl⟩
      · exact hne_ab rfl
      · obtain ⟨hx₂_v, _⟩ :=
          hcut.2.2.2 hadj hx₂_in_vv' ((mem_bridgeReachSet_compl_iff hT hvv' b'.1).mp b'.2)
        rw [hx₂_v, SimpleGraph.dist_self] at hdist_x2_v
        omega
      · obtain ⟨hx₂_v, _⟩ :=
          hcut.2.2.2 hadj.symm hx₂_in_vv' ((mem_bridgeReachSet_compl_iff hT hvv' a'.1).mp a'.2)
        rw [hx₂_v, SimpleGraph.dist_self] at hdist_x2_v
        omega
      · exact hD''.isIndepSet ha' hb' (fun h ↦ hne_ab (congrArg Subtype.val h)) hadj
    have hdom : T.IsDistDominatingSet d (D : Set V) := fun y ↦ by
      by_cases hy : y ∈ S''
      · obtain ⟨w, hwD, hdw⟩ := hD''.isDistDominatingSet ⟨y, hy⟩
        refine ⟨w.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ hwD)), ?_⟩
        rwa [← edist_induce_eq_of_isTree hT hT'' ⟨y, hy⟩ w]
      · have hy_vv' := (mem_bridgeReachSet_compl_iff hT hvv'.symm y).mpr hy
        rw [hB_vv', Set.mem_insert_iff] at hy_vv'
        refine ⟨x₂.1, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
        rw [← (hT.connected y x₂.1).coe_dist_eq_edist]
        rcases hy_vv' with rfl | hyu
        · rw [SimpleGraph.dist_comm, hdist_x2_v]
        · have hpair := (isAttachedPath_dist_le_and_pair hT hpu e he0).2 ⟨y, hyu⟩ x₂
          exact Nat.cast_le.mpr (hpair.trans (by omega))
    calc T.indepDistDomNum d ≤ D.card :=
          indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩
      _ ≤ (D''.image Subtype.val).card + 1 := Finset.card_insert_le _ _
      _ ≤ D''.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = T''.indepDistDomNum d + 1 := by rw [hD''_card]
  obtain ⟨hih_le, hih_eq⟩ := ih hT'' (by omega) (by omega)
  have hmul_dom := Nat.mul_le_mul_left (d + 2) hdom''_le
  have hupper : (d + 2) * T.indepDistDomNum d ≤ Fintype.card V + T.leafSet.ncard := by
    nlinarith [hih_le, hmul_dom, hleaf''_le]
  refine ⟨hupper, fun heq ↦ ?_⟩
  have heq'' : (d + 2) * T''.indepDistDomNum d = Fintype.card S'' + T''.leafSet.ncard := by
    nlinarith [hih_le, hmul_dom, hleaf''_le]
  have hleaf_eq : T''.leafSet.ncard = T.leafSet.ncard := by
    nlinarith [hih_le, hmul_dom, hleaf''_le]
  have hT_ind_eq : T.indepDistDomNum d = T''.indepDistDomNum d + 1 := by
    have hmul_eq : (d + 2) * T.indepDistDomNum d = (d + 2) * (T''.indepDistDomNum d + 1) := by
      nlinarith [hih_le, hmul_dom, hleaf''_le]
    exact Nat.mul_left_cancel (by omega) hmul_eq
  rcases hih_eq heq'' with hsmall | hpc''
  · have hdiam_T'' : T''.diam ≤ 2 * d := by
      have : Nonempty S'' := ⟨⟨v', T.self_mem_bridgeReachSet v' v⟩⟩
      obtain ⟨a, b, hab⟩ := T''.exists_dist_eq_diam
      obtain ⟨q, hq⟩ := hT''.connected.exists_walk_length_eq_dist a b
      have hsup := q.bypass.length_support
      have hcard_le := q.bypass_isPath.support_nodup.length_le_card
      have hlen : q.bypass.length = T''.diam := le_antisymm
        ((q.length_bypass_le_length).trans (hq.trans hab).le) (hab ▸ T''.dist_le _)
      omega
    have h1'' := indepDistDomNum_eq_one_of_diam_le_two_mul hT'' (by omega) hdiam_T''
    have hext_T : (d + 1) * T.indepDistDomNum d = Fintype.card V := by
      rw [hT_ind_eq, h1'']; omega
    exact isPathCoronaTree_of_isPathSupportVertex_succ hT hd (by omega) hext_T hp
  · exfalso
    have hv'_deg : T.degree v' = 2 := hleaf''_eq hleaf_eq
    have hv'_deg'' : T''.degree ⟨v', T.self_mem_bridgeReachSet v' v⟩ = 1 := by
      have hadd : T''.degree ⟨v', T.self_mem_bridgeReachSet v' v⟩ + 1 = T.degree v' := by
        convert degree_induce_bridgeReachSet_root_add_one hT hvv'
      omega
    rw [isPathCoronaTree_iff] at hpc''
    obtain ⟨_, m, H, hm, hHtree, ⟨e''⟩⟩ := hpc''
    have hm_ind : T''.indepDistDomNum d = m := by
      have h1 := (distDomNum_pathCorona_and_indepDistDomNum H (by omega)).2
      rw [e''.indepDistDomNum_eq d, h1, Fintype.card_fin]
    have hv'_leaf_pc : (pathCorona H d).IsLeaf (e'' ⟨v', T.self_mem_bridgeReachSet v' v⟩) :=
      (e''.isLeaf_iff _).mp (isLeaf_iff_degree_eq_one.mpr hv'_deg'')
    have hwalk_ex : ∀ a b : Fin m, a ≠ b → H.Walk a b → ∃ c, H.Adj a c := by
      intro a b hne q
      cases q with
      | nil => exact absurd rfl hne
      | cons hadj _ => exact ⟨_, hadj⟩
    have hu1'_ex : ∃ u₁' : Fin m,
        e'' ⟨v', T.self_mem_bridgeReachSet v' v⟩ = .inr (u₁', ⟨d - 1, by omega⟩) := by
      cases h_ev' : e'' ⟨v', T.self_mem_bridgeReachSet v' v⟩ with
      | inl u₁ =>
          rw [h_ev', isLeaf_iff_degree_eq_one] at hv'_leaf_pc
          let u₂ : Fin m := if u₁ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
          have hne12 : u₁ ≠ u₂ := by
            dsimp [u₂]; split_ifs with h0
            · intro h; have := congrArg Fin.val h; rw [h0] at this; simp at this
            · exact h0
          obtain ⟨q⟩ := hHtree.connected u₁ u₂
          obtain ⟨w, hw⟩ := hwalk_ex u₁ u₂ hne12 q
          have h2 : 2 ≤ ((pathCorona H d).neighborFinset (.inl u₁)).card :=
            Finset.one_lt_card.mpr ⟨.inl w, mem_nbrFinset.mpr (pathCorona_adj_inl_inl.mpr hw),
              .inr (u₁, ⟨0, by omega⟩), mem_nbrFinset.mpr (pathCorona_adj_inl_inr.mpr ⟨rfl, rfl⟩),
              by simp⟩
          rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
          omega
      | inr uk =>
          rcases uk with ⟨u₁, k⟩
          by_cases hk : k.val = d - 1
          · exact ⟨u₁, congrArg Sum.inr (Prod.ext rfl (Fin.ext hk))⟩
          · rw [h_ev', isLeaf_iff_degree_eq_one] at hv'_leaf_pc
            have hk_lt : k.val + 1 < d := by have := k.isLt; omega
            have h2 : 2 ≤ ((pathCorona H d).neighborFinset (.inr (u₁, k))).card := by
              by_cases hk0 : k.val = 0
              · exact Finset.one_lt_card.mpr ⟨.inl u₁,
                  mem_nbrFinset.mpr (pathCorona_adj_inr_inl.mpr ⟨rfl, hk0⟩),
                  .inr (u₁, ⟨1, by omega⟩), mem_nbrFinset.mpr (pathCorona_adj_inr_inr.mpr
                    ⟨rfl, pathGraph_adj.mpr (Or.inl (by dsimp; omega))⟩), by simp⟩
              · exact Finset.one_lt_card.mpr ⟨.inr (u₁, ⟨k.val - 1, by omega⟩),
                  mem_nbrFinset.mpr (pathCorona_adj_inr_inr.mpr
                    ⟨rfl, pathGraph_adj.mpr (Or.inr (by dsimp; omega))⟩),
                  .inr (u₁, ⟨k.val + 1, hk_lt⟩), mem_nbrFinset.mpr (pathCorona_adj_inr_inr.mpr
                    ⟨rfl, pathGraph_adj.mpr (Or.inl rfl)⟩),
                  fun h ↦ by
                    have h1 := congrArg (fun z : Fin d ↦ z.val) (Prod.mk.inj (Sum.inr.inj h)).2
                    dsimp at h1; omega⟩
            rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
            omega
    obtain ⟨u₁', hu₁'⟩ := hu1'_ex
    let u₂₀ : Fin m := if u₁' = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hu₁₂_ne : u₁' ≠ u₂₀ := by
      dsimp [u₂₀]; split_ifs with h0
      · intro h; have := congrArg Fin.val h; rw [h0] at this; simp at this
      · exact h0
    obtain ⟨qH⟩ := hHtree.connected u₁' u₂₀
    obtain ⟨u₂', hu₁₂_adj⟩ := hwalk_ex u₁' u₂₀ hu₁₂_ne qH
    let last_d : Fin d := ⟨d - 1, by omega⟩
    let rest : Finset (Fin m) := (Finset.univ.erase u₁').erase u₂'
    let D : Finset V := insert u (insert (e''.symm (.inl u₂')).1
      (rest.image fun z ↦ (e''.symm (.inr (z, last_d))).1))
    have hv'_eq : e''.symm (.inr (u₁', last_d)) = ⟨v', T.self_mem_bridgeReachSet v' v⟩ := by
      apply e''.injective; rw [e''.apply_symm_apply, hu₁']
    have hu_no_S'' : ∀ x : S'', ¬ T.Adj u x.1 := fun x hadj ↦ by
      have hcut_u := (hT.isBridge_of_adj hvu.symm).isBridgeCut_bridgeReachSet hvu.symm
      have hx_not_u : x.1 ∉ T.bridgeReachSet u v := fun hxu ↦
        (mem_bridgeReachSet_compl_iff hT hvv' x.1).mp x.2
          (hB_vv'.symm ▸ Set.mem_insert_of_mem v hxu)
      obtain ⟨_, hxv⟩ :=
        hcut_u.2.2.2 hadj (T.self_mem_bridgeReachSet u v) hx_not_u
      have hv_in_S'' : v ∈ S'' := hxv ▸ x.2
      exact not_mem_bridgeReachSet_right hT hvv'.symm hv_in_S''
    have hind : T.IsIndepSet (D : Set V) := by
      rintro a ha b hb hne_ab hadj
      simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
        Finset.mem_coe, D] at ha hb
      have hu₂_no_z : ∀ z ∈ rest,
          ¬ T.Adj (e''.symm (.inl u₂')).1 (e''.symm (.inr (z, last_d))).1 := fun z _ h ↦ by
        have h1 := (e''.symm.map_rel_iff).mp h
        rw [pathCorona_adj_inl_inr] at h1
        have : d - 1 = 0 := h1.2
        omega
      have hz_no_z : ∀ z₁ ∈ rest, ∀ z₂ ∈ rest, z₁ ≠ z₂ →
          ¬ T.Adj (e''.symm (.inr (z₁, last_d))).1 (e''.symm (.inr (z₂, last_d))).1 :=
        fun z₁ _ z₂ _ hnz h ↦ by
          have h1 := (e''.symm.map_rel_iff).mp h
          rw [pathCorona_adj_inr_inr] at h1
          exact hnz h1.1
      rcases ha with rfl | rfl | ⟨z₁, hz₁, rfl⟩ <;> rcases hb with rfl | rfl | ⟨z₂, hz₂, rfl⟩
      · exact hne_ab rfl
      · exact hu_no_S'' (e''.symm (.inl u₂')) hadj
      · exact hu_no_S'' (e''.symm (.inr (z₂, last_d))) hadj
      · exact hu_no_S'' (e''.symm (.inl u₂')) hadj.symm
      · exact hne_ab rfl
      · exact hu₂_no_z z₂ hz₂ hadj
      · exact hu_no_S'' (e''.symm (.inr (z₁, last_d))) hadj.symm
      · exact hu₂_no_z z₁ hz₁ hadj.symm
      · exact hz_no_z z₁ hz₁ z₂ hz₂ (fun h ↦ hne_ab (by subst h; rfl)) hadj
    have hdom : T.IsDistDominatingSet d (D : Set V) := fun y ↦ by
      by_cases hy : y ∈ S''
      · cases h_ey : e'' ⟨y, hy⟩ with
        | inl z =>
            by_cases hzu₁ : z = u₁'
            · subst hzu₁
              refine ⟨(e''.symm (.inl u₂')).1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                (Finset.mem_insert_self _ _)), ?_⟩
              have hadj_yx : T.Adj y (e''.symm (.inl u₂')).1 :=
                (e''.map_rel_iff (a := ⟨y, hy⟩) (b := e''.symm (.inl u₂'))).mp (by
                  rw [h_ey, e''.apply_symm_apply]; exact pathCorona_adj_inl_inl.mpr hu₁₂_adj)
              exact (edist_eq_one_iff_adj.mpr hadj_yx).le.trans (Nat.cast_le.mpr (by omega))
            · by_cases hzu₂ : z = u₂'
              · subst hzu₂
                refine ⟨(e''.symm (.inl z)).1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                  (Finset.mem_insert_self _ _)), ?_⟩
                have h1 : (e''.symm (.inl z)).1 = y :=
                  congrArg Subtype.val (e''.symm_apply_eq.mpr h_ey.symm)
                rw [h1]; simp
              · have hz_rest : z ∈ rest :=
                  Finset.mem_erase.mpr ⟨hzu₂, Finset.mem_erase.mpr ⟨hzu₁, Finset.mem_univ z⟩⟩
                refine ⟨(e''.symm (.inr (z, last_d))).1, Finset.mem_coe.mpr
                  (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_image_of_mem _ hz_rest))), ?_⟩
                rw [← edist_induce_eq_of_isTree hT hT'' ⟨y, hy⟩ (e''.symm (.inr (z, last_d))),
                  ← e''.edist_eq, h_ey, RelIso.apply_symm_apply]
                exact pathCorona_edist_inl_inr H (by omega) z last_d
        | inr zk =>
            rcases zk with ⟨z, k⟩
            by_cases hzu₁ : z = u₁'
            · subst hzu₁
              by_cases hklast : k = last_d
              · have hy_v' : y = v' := by
                  have hsub : (⟨y, hy⟩ : S'') = ⟨v', T.self_mem_bridgeReachSet v' v⟩ := by
                    rw [← hv'_eq]; exact (e''.symm_apply_eq.mpr (by rw [h_ey, hklast])).symm
                  exact congrArg Subtype.val hsub
                subst hy_v'
                refine ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
                let w_vu : T.Walk v' u := Walk.cons hvv'.symm (Walk.cons hvu Walk.nil)
                exact (T.edist_le w_vu).trans (Nat.cast_le.mpr (by
                  simp only [w_vu, Walk.length_cons, Walk.length_nil]; exact hd))
              · refine ⟨(e''.symm (.inl u₂')).1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                  (Finset.mem_insert_self _ _)), ?_⟩
                have hstep : (pathCorona H d).edist (.inr (z, k)) (.inl z) ≤
                    ((k.val + 1 : ℕ) : ℕ∞) := by
                  have h1 : (pathCorona H d).edist (.inr (z, k)) (.inr (z, ⟨0, by omega⟩)) ≤
                      ((k.val : ℕ) : ℕ∞) := by
                    let f : pathGraph d →g pathCorona H d :=
                      ⟨fun i ↦ .inr (z, i), fun h ↦ pathCorona_adj_inr_inr.mpr ⟨rfl, h⟩⟩
                    have hconn := (isTree_pathGraph.mpr (by omega : d ≠ 0)).connected
                    have hd_p : (pathGraph d).dist k ⟨0, by omega⟩ = k.val := by
                      rw [pathGraph_dist]; simp
                    calc (pathCorona H d).edist (.inr (z, k)) (.inr (z, ⟨0, by omega⟩))
                        ≤ (pathGraph d).edist k ⟨0, by omega⟩ := f.edist_le k ⟨0, by omega⟩
                      _ = (k.val : ℕ∞) := by
                          rw [← (hconn k ⟨0, by omega⟩).coe_dist_eq_edist, hd_p]
                  have h2 : (pathCorona H d).edist (.inr (z, ⟨0, by omega⟩)) (.inl z) ≤ 1 :=
                    (edist_eq_one_iff_adj.mpr (pathCorona_adj_inr_inl.mpr ⟨rfl, rfl⟩)).le
                  calc (pathCorona H d).edist (.inr (z, k)) (.inl z)
                      ≤ (pathCorona H d).edist (.inr (z, k)) (.inr (z, ⟨0, by omega⟩)) +
                          (pathCorona H d).edist (.inr (z, ⟨0, by omega⟩)) (.inl z) :=
                        (pathCorona H d).edist_triangle
                    _ ≤ (k.val : ℕ∞) + 1 := add_le_add h1 h2
                    _ = ((k.val + 1 : ℕ) : ℕ∞) := by norm_cast
                have hhop : (pathCorona H d).edist (.inl z) (.inl u₂') ≤ 1 :=
                  (edist_eq_one_iff_adj.mpr (pathCorona_adj_inl_inl.mpr hu₁₂_adj)).le
                have hk_le : k.val + 2 ≤ d := by
                  have := k.isLt
                  have hne : k.val ≠ d - 1 := fun h ↦ hklast (Fin.ext h)
                  omega
                rw [← edist_induce_eq_of_isTree hT hT'' ⟨y, hy⟩ (e''.symm (.inl u₂')),
                  ← e''.edist_eq, h_ey, RelIso.apply_symm_apply]
                calc (pathCorona H d).edist (.inr (z, k)) (.inl u₂')
                    ≤ (pathCorona H d).edist (.inr (z, k)) (.inl z) +
                        (pathCorona H d).edist (.inl z) (.inl u₂') :=
                      (pathCorona H d).edist_triangle
                  _ ≤ ((k.val + 1 : ℕ) : ℕ∞) + 1 := add_le_add hstep hhop
                  _ ≤ (d : ℕ∞) := by norm_cast
            · by_cases hzu₂ : z = u₂'
              · subst hzu₂
                refine ⟨(e''.symm (.inl z)).1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                  (Finset.mem_insert_self _ _)), ?_⟩
                rw [← edist_induce_eq_of_isTree hT hT'' ⟨y, hy⟩ (e''.symm (.inl z)),
                  ← e''.edist_eq, h_ey, RelIso.apply_symm_apply, SimpleGraph.edist_comm]
                exact pathCorona_edist_inl_inr H (by omega) z k
              · have hz_rest : z ∈ rest :=
                  Finset.mem_erase.mpr ⟨hzu₂, Finset.mem_erase.mpr ⟨hzu₁, Finset.mem_univ z⟩⟩
                refine ⟨(e''.symm (.inr (z, last_d))).1, Finset.mem_coe.mpr
                  (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_image_of_mem _ hz_rest))), ?_⟩
                rw [← edist_induce_eq_of_isTree hT hT'' ⟨y, hy⟩ (e''.symm (.inr (z, last_d))),
                  ← e''.edist_eq, h_ey, RelIso.apply_symm_apply]
                exact (pathCorona_edist_inr_inr H z k last_d).trans (Nat.cast_le.mpr (by omega))
      · have hy_vv' := (mem_bridgeReachSet_compl_iff hT hvv'.symm y).mpr hy
        rw [hB_vv', Set.mem_insert_iff] at hy_vv'
        refine ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
        rcases hy_vv' with rfl | hyu
        · exact (edist_eq_one_iff_adj.mpr hvu).le.trans (Nat.cast_le.mpr (by omega))
        · rw [← (hT.connected y u).coe_dist_eq_edist]
          exact Nat.cast_le.mpr ((isAttachedPath_dist_le_and_pair hT hpu e he0).2
            ⟨y, hyu⟩ ⟨u, T.self_mem_bridgeReachSet u v⟩ |>.trans (by omega))
    have hD_card : D.card ≤ m := by
      have hne_12 : u₁' ≠ u₂' := hu₁₂_adj.ne
      have hr_card : rest.card = m - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_12.symm, Finset.mem_univ u₂'⟩),
          Finset.card_erase_of_mem (Finset.mem_univ u₁'), Finset.card_univ, Fintype.card_fin]
        omega
      calc D.card ≤ (insert (e''.symm (.inl u₂')).1
            (rest.image fun z ↦ (e''.symm (.inr (z, last_d))).1)).card + 1 :=
              Finset.card_insert_le _ _
        _ ≤ ((rest.image fun z ↦ (e''.symm (.inr (z, last_d))).1).card + 1) + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ rest.card + 2 :=
              Nat.add_le_add_right (Nat.add_le_add_right Finset.card_image_le 1) 1
        _ = m := by omega
    have hle_D : T.indepDistDomNum d ≤ m :=
      (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans hD_card
    omega

lemma isPathCoronaTree_of_isPathSupportVertex_succ_n_add_l.{u} {V : Type u} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (hn : 2 * d + 2 ≤ Fintype.card V)
    (ih : ∀ {W : Type u} [Fintype W] {T' : SimpleGraph W},
      T'.IsTree → d ≤ Fintype.card W → Fintype.card W < Fintype.card V →
      (d + 2) * T'.indepDistDomNum d ≤ Fintype.card W + T'.leafSet.ncard ∧
        ((d + 2) * T'.indepDistDomNum d = Fintype.card W + T'.leafSet.ncard →
          Fintype.card W = d ∨ IsPathCoronaTree T' d))
    {v : V} (hp : IsPathSupportVertex T (d + 1) v) :
    (d + 2) * T.indepDistDomNum d ≤ Fintype.card V + T.leafSet.ncard ∧
      ((d + 2) * T.indepDistDomNum d = Fintype.card V + T.leafSet.ncard →
        IsPathCoronaTree T d) := by
  classical
  obtain ⟨u, hpu⟩ := (isPathSupportVertex_iff _ _ _).mp hp
  obtain ⟨_, hvu, ⟨e, he0⟩⟩ := (isAttachedPath_iff _ _ _ _).mp hpu
  let S' := T.bridgeReachSet v u
  have : Fintype S' := Fintype.ofFinite S'
  let T' := T.induce S'
  have hT' : T'.IsTree := hT.isTree_induce_bridgeReachSet v u
  have hc_u := card_bridgeReachSet_of_isAttachedPath hpu
  have hsum := card_bridgeReachSet_compl_eq hT hvu.symm
  have hcard_S' : Fintype.card S' + (d + 1) = Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, ← hc_u, Nat.card_coe_set_eq]
    exact hsum
  have hdeg_v_ge2 : 2 ≤ T.degree v := by
    have hadd : T'.degree ⟨v, T.self_mem_bridgeReachSet v u⟩ + 1 = T.degree v := by
      convert degree_induce_bridgeReachSet_root_add_one hT hvu.symm
    have hT'_pos : 1 ≤ T'.degree ⟨v, T.self_mem_bridgeReachSet v u⟩ := by
      have : Nontrivial S' := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨w, hw⟩ := exists_ne (⟨v, T.self_mem_bridgeReachSet v u⟩ : S')
      obtain ⟨q⟩ := hT'.connected ⟨v, T.self_mem_bridgeReachSet v u⟩ w
      cases q with
      | nil => exact absurd rfl hw.symm
      | cons hadj _ =>
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨_, mem_nbrFinset.mpr hadj⟩
    omega
  by_cases hv3 : 3 ≤ T.degree v
  · have hdom_le : T.indepDistDomNum d ≤ T'.indepDistDomNum d + 1 := by
      convert indepDistDomNum_le_delete_attachedPath_succ_add_one hT (by omega) hpu
    have hleaf : T'.leafSet.ncard + 1 ≤ T.leafSet.ncard := by
      convert (leafSet_ncard_bridgeReachSet_of_isAttachedPath hT hpu).2.1 hv3
    obtain ⟨hih_le, hih_eq⟩ := ih hT' (by omega) (by omega)
    have hupper : (d + 2) * T.indepDistDomNum d ≤ Fintype.card V + T.leafSet.ncard := by
      have hmul := Nat.mul_le_mul_left (d + 2) hdom_le
      nlinarith
    refine ⟨hupper, fun heq ↦ ?_⟩
    have heq' : (d + 2) * T'.indepDistDomNum d = Fintype.card S' + T'.leafSet.ncard := by
      have hmul := Nat.mul_le_mul_left (d + 2) hdom_le
      nlinarith
    have hT'_pc : IsPathCoronaTree T' d := (hih_eq heq').resolve_left (by omega)
    obtain ⟨hc_leaf, m, _, hm_leaf, _, hm_ind⟩ := ncard_leafSet_of_isPathCoronaTree hT'_pc
    have hext_T : (d + 1) * T.indepDistDomNum d = Fintype.card V := by
      have hmul := Nat.mul_le_mul_left (d + 2) hdom_le
      have h_mul_eq : (d + 2) * T.indepDistDomNum d = (d + 2) * (m + 1) := by nlinarith
      have hT_ind : T.indepDistDomNum d = m + 1 := Nat.mul_left_cancel (by omega) h_mul_eq
      rw [hT_ind]
      nlinarith
    exact isPathCoronaTree_of_isPathSupportVertex_succ hT hd (by omega) hext_T hp
  · have hv2 : T.degree v = 2 := by omega
    exact isPathCoronaTree_of_isPathSupportVertex_succ_n_add_l_caseD2 hT hd hn ih hp hvu hpu e he0
      hv2

end ClaimsCandD

end Papers.arxiv_2508_12804
