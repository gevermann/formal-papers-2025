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

public import Papers.arxiv_2508_12804.DiamReductions

/-!
# Case 2.2 Diameter Reduction (`case22_diam_reduction`)

Subtree reduction when `v_{d+2}` on a diametrical path of length at least `2 * d + 2` has no leaf
neighbor and hosts an attached $P_i$ (`2 ≤ i ≤ d`), shared by Section 3
(`thm:extremal-trees-gamma_d^1`) and Section 4 (`thm:trees-upper-bound+leaves-gamma_d^1`) of
Csilla Bujtás, Vesna Iršič Chenoweth, Sandi Klavžar, and Gang Zhang,
*"Revisiting $d$-distance (independent) domination in trees and in bipartite graphs"*
(`arXiv:2508.12804`).

## Main declarations

- `case22_diam_reduction`: deletes one attached $P_d$-leg of `v_{d+1}` and the attached $P_i$-leg
  (`2 ≤ i ≤ d`) of `v_{d+2}` while controlling order, $\gamma_d^1$, and leaf count.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2508_12804

open SimpleGraph

section Case22Reduction

private lemma mem_nbrFinset {V : Type*} {G : SimpleGraph V} {v w : V}
    [Fintype (G.neighborSet v)] : w ∈ G.neighborFinset v ↔ G.Adj v w := by
  simp

/-- **Case 2.2 reduction**: when `vd2` has no leaf neighbor and some `v ∈ ch` has `degree v ≤ 2`,
deleting one attached $P_d$-leg of `vd1` and the attached $P_i$-leg (`2 ≤ i ≤ d`) of `vd2` yields
a tree `T'` satisfying the order, $\gamma_d^1$, and leaf bounds for Sections 3 and 4. -/
lemma case22_diam_reduction {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    {x y : V} (p : T.Walk x y) (hp : p.length = T.dist x y) (hps : p.length = T.diam)
    (hs_ge : 2 * d + 2 ≤ T.diam)
    (hno_pd1 : ∀ w, ¬ IsPathSupportVertex T (d + 1) w)
    (hno_dbl : ∀ z a b, 1 ≤ a → a ≤ d - 1 → 1 ≤ b → b ≤ d → ¬ IsDoublePathSupportVertex T a b z)
    {v_ch : V} (hv_adj : T.Adj (p.getVert (d + 1)) v_ch)
    (hv_ne_vd3 : v_ch ≠ p.getVert (d + 2))
    (hv_deg : T.degree v_ch ≤ 2)
    (hno_leaf : ∀ w, T.Adj (p.getVert (d + 1)) w → T.degree w ≠ 1) :
    ∃ (S' : Set V) (i : ℕ), 2 ≤ i ∧ i ≤ d ∧ (T.induce S').IsTree ∧
      d + 3 ≤ Nat.card S' ∧ Nat.card S' + d + i = Fintype.card V ∧
      T.indepDistDomNum d ≤ (T.induce S').indepDistDomNum d + 1 ∧
      (T.induce S').leafSet.ncard + 2 ≤ T.leafSet.ncard := by
  classical
  let vd1 := p.getVert d
  let vd2 := p.getVert (d + 1)
  let vd3 := p.getVert (d + 2)
  have hvd12 : T.Adj vd1 vd2 := p.adj_getVert_succ (by omega)
  have hvd23 : T.Adj vd2 vd3 := p.adj_getVert_succ (by omega)
  have hch12 : hT.IsChild y vd2 vd1 := diam_path_isChild_succ hT p hp hps (k := d) (by omega)
  have hch23 : hT.IsChild y vd3 vd2 := diam_path_isChild_succ hT p hp hps (k := d + 1) (by omega)
  have hstr := structural_tree_lemma hT hd rfl (by omega) p hp hps hno_pd1 hno_dbl
  have hdeg_vd1 : 3 ≤ T.degree vd1 := hstr.2.1.1
  have hv_ne_vd1 : v_ch ≠ vd1 := fun h ↦ by have := h ▸ hv_deg; omega
  have hv_deg_ne1 : T.degree v_ch ≠ 1 := hno_leaf v_ch hv_adj
  have hbr_d1 := diam_path_bridgeReachSet_dist_le hT rfl p hp hps (k := d + 1) (by omega)
  have hv_dist_le : ∀ z ∈ T.bridgeReachSet v_ch vd2, T.dist v_ch z ≤ d := fun z hz ↦ by
    have hz_mem : z ∈ T.bridgeReachSet vd2 vd3 :=
      (Set.ext_iff.mp (hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hvd23) z).mpr
        (Or.inr (Set.mem_biUnion ⟨hv_adj, hv_ne_vd3⟩ hz))
    have hdz : T.dist vd2 z ≤ d + 1 := hbr_d1.2.2 z hz_mem
    have hbr_v := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj hv_adj)
      (T.self_mem_bridgeReachSet vd2 v_ch) hz
    rw [SimpleGraph.dist_self, zero_add] at hbr_v
    omega
  have hv_deg_br : ∀ z ∈ T.bridgeReachSet v_ch vd2, T.degree z ≤ 2 := fun z hz ↦ by
    rw [hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hv_adj.symm] at hz
    rcases Set.mem_insert_iff.mp hz with rfl | hmem
    · exact hv_deg
    · obtain ⟨c, ⟨hvc, hc_ne⟩, hzc⟩ := Set.mem_iUnion₂.mp hmem
      have hdist_c : ∀ w ∈ T.bridgeReachSet c v_ch, T.dist v_ch w ≤ d := fun w hw ↦
        hv_dist_le w ((Set.ext_iff.mp
          (hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hv_adj.symm) w).mpr
            (Or.inr (Set.mem_biUnion ⟨hvc, hc_ne⟩ hw)))
      by_contra hgt
      obtain ⟨z_star, a', b', ha1, ha', hb1, hb', hdbl⟩ :=
        exists_isDoublePathSupportVertex_of_branch_dist_le hT hvc hd hdist_c ⟨z, hzc, by omega⟩
      exact hno_dbl z_star a' b' ha1 ha' hb1 (by omega) hdbl
  have hpv := isAttachedPath_of_forall_mem_bridgeReachSet_degree_le_two hT hv_adj hv_deg_br
  let i := Nat.card (T.bridgeReachSet v_ch (p.getVert (d + 1)))
  obtain ⟨hi1, _, e_v, he_v0⟩ := (isAttachedPath_iff _ _ _ _).mp hpv
  change 1 ≤ i at hi1
  have hi2 : 2 ≤ i := by
    by_contra hlt
    have hi_eq1 : i = 1 := by omega
    let Bv := T.bridgeReachSet v_ch vd2
    have hdeg_root := degree_induce_bridgeReachSet_root_add_one hT hv_adj
    have hcard_Bv : Nat.card Bv = 1 := hi_eq1
    have hB_sub : (T.induce Bv).degree ⟨v_ch, T.self_mem_bridgeReachSet v_ch vd2⟩ = 0 := by
      have : Subsingleton Bv := Nat.card_eq_one_iff_unique.mp hcard_Bv |>.1
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro w hw
      exact (mem_nbrFinset.mp hw).ne.symm (Subsingleton.elim w _)
    rw [hB_sub] at hdeg_root
    exact hv_deg_ne1 hdeg_root.symm
  have hid : i ≤ d := by
    by_contra hgt
    obtain ⟨w, hw⟩ := exists_isPathSupportVertex_of_le_isAttachedPath hT (by omega : 1 ≤ d + 1)
      (by omega : d + 1 ≤ i) hpv
    exact hno_pd1 w hw
  have hdv := isAttachedPath_dist_le_and_pair hT hpv e_v he_v0
  obtain ⟨t₁, ht₁, ⟨e₁, he₁0⟩⟩ := structural_diam_sector_star hT hd rfl (by omega) hno_pd1
    hno_dbl p hp hps
  have hsec_eq : hT.sector y vd1 = T.bridgeReachSet vd1 vd2 :=
    sector_eq_bridgeReachSet_of_isChild hT hch12
  let tr : T.induce (T.bridgeReachSet vd1 vd2) ≃g T.induce (hT.sector y vd1) :=
    ⟨⟨fun z ↦ ⟨z.1, hsec_eq.symm ▸ z.2⟩, fun z ↦ ⟨z.1, hsec_eq ▸ z.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  let e₁' : T.induce (T.bridgeReachSet vd1 vd2) ≃g uniformSubdividedStar t₁ d := tr.trans e₁
  have he₁'0 : e₁' ⟨vd1, T.self_mem_bridgeReachSet vd1 vd2⟩ = none := he₁0
  let u₀ : T.bridgeReachSet vd1 vd2 := e₁'.symm (some ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩)
  let u₁ : T.bridgeReachSet vd1 vd2 := e₁'.symm (some ⟨⟨1, by omega⟩, ⟨0, by omega⟩⟩)
  have hvd1_u0 : T.Adj vd1 u₀.1 := by
    change (T.induce (T.bridgeReachSet vd1 vd2)).Adj ⟨vd1, T.self_mem_bridgeReachSet vd1 vd2⟩ u₀
    rw [← e₁'.map_rel_iff, he₁'0, e₁'.apply_symm_apply]
    exact (subdividedStar_adj_none_some _ _ _).mpr rfl
  have hvd1_u1 : T.Adj vd1 u₁.1 := by
    change (T.induce (T.bridgeReachSet vd1 vd2)).Adj ⟨vd1, T.self_mem_bridgeReachSet vd1 vd2⟩ u₁
    rw [← e₁'.map_rel_iff, he₁'0, e₁'.apply_symm_apply]
    exact (subdividedStar_adj_none_some _ _ _).mpr rfl
  have hu0_ne_vd2 : u₀.1 ≠ vd2 := fun h ↦ by
    have hu0 : u₀.1 ∈ T.bridgeReachSet vd1 vd2 := u₀.2
    rw [h] at hu0
    exact not_mem_bridgeReachSet_right hT hvd12 hu0
  have hu1_ne_vd2 : u₁.1 ≠ vd2 := fun h ↦ by
    have hu1 : u₁.1 ∈ T.bridgeReachSet vd1 vd2 := u₁.2
    rw [h] at hu1
    exact not_mem_bridgeReachSet_right hT hvd12 hu1
  have hu0_ne_u1 : u₀.1 ≠ u₁.1 := fun h ↦ by
    have h1 := congrArg e₁' (Subtype.ext h)
    simp only [u₀, u₁, e₁'.apply_symm_apply, Option.some.injEq] at h1
    have h2 := congrArg (fun q : (Σ _ : Fin t₁, Fin d) ↦ q.1.val) h1
    dsimp at h2; omega
  have hBu0_sub : T.bridgeReachSet u₀.1 vd1 ⊆ T.bridgeReachSet vd1 vd2 := fun z hz ↦ by
    have hdisj := disjoint_bridgeReachSet_of_ne hT hvd1_u0 hvd12 hu0_ne_vd2
    exact (mem_bridgeReachSet_compl_iff hT hvd12.symm z).mpr (Set.disjoint_left.mp hdisj hz)
  let B_leg0 : Set V := { z : V | ∃ hz : z ∈ T.bridgeReachSet vd1 vd2,
    ∃ k : Fin d, e₁' ⟨z, hz⟩ = some ⟨⟨0, by omega⟩, k⟩ }
  have hB_leg0_eq : T.bridgeReachSet u₀.1 vd1 = B_leg0 := by
    have hcut : T.IsBridgeCut B_leg0 u₀.1 vd1 := by
      refine ⟨hvd1_u0.symm, ⟨u₀.2, ⟨0, by omega⟩, by simp [u₀]⟩, ?_, ?_⟩
      · rintro ⟨_, k, hk⟩
        rw [he₁'0] at hk
        cases hk
      · rintro a b hab ⟨haB, k, hak⟩ hb_not
        have hbB : b ∈ T.bridgeReachSet vd1 vd2 := by
          by_contra hno
          have hcut12 := (hT.isBridge_of_adj hvd12).isBridgeCut_bridgeReachSet hvd12
          obtain ⟨hav, _⟩ := hcut12.2.2.2 hab haB hno
          have hvd1_eq : (⟨a, haB⟩ : T.bridgeReachSet vd1 vd2) =
              ⟨vd1, T.self_mem_bridgeReachSet vd1 vd2⟩ := Subtype.ext hav
          have h1 := congrArg e₁' hvd1_eq
          rw [hak, he₁'0] at h1
          cases h1
        have hadj_star : (uniformSubdividedStar t₁ d).Adj
            (some ⟨⟨0, by omega⟩, k⟩) (e₁' ⟨b, hbB⟩) := by
          rw [← hak]; exact e₁'.map_rel_iff.mpr hab
        cases h_eb : e₁' ⟨b, hbB⟩ with
        | none =>
            rw [h_eb] at hadj_star
            have hk0 : k.val = 0 := (subdividedStar_adj_some_none _ _ _).mp hadj_star
            have ha_eq : a = u₀.1 := congrArg Subtype.val <| e₁'.injective <| by
              have hu0_app : e₁' u₀ = some ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩ :=
                e₁'.apply_symm_apply _
              calc e₁' ⟨a, haB⟩ = some ⟨⟨0, by omega⟩, k⟩ := hak
                _ = some ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩ :=
                    congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext hk0)))
                _ = e₁' u₀ := hu0_app.symm
            have hb_eq : b = vd1 := congrArg Subtype.val <| e₁'.injective (h_eb.trans he₁'0.symm)
            exact ⟨ha_eq, hb_eq⟩
        | some pk =>
            rw [h_eb] at hadj_star
            obtain ⟨hi0, _⟩ := (subdividedStar_adj_some_some _ _ _ _).mp hadj_star
            have hleg : pk.1 = ⟨0, by omega⟩ := Fin.ext (congrArg Fin.val hi0).symm
            exact absurd ⟨hbB, pk.2, by rw [h_eb, ← hleg]⟩ hb_not
    exact hcut.bridgeReachSet_eq hT.connected
  have hmem_leg0 : ∀ z, z ∈ T.bridgeReachSet u₀.1 vd1 ↔
      ∃ hz : z ∈ T.bridgeReachSet vd1 vd2, ∃ k : Fin d, e₁' ⟨z, hz⟩ = some ⟨⟨0, by omega⟩, k⟩ :=
    fun z ↦ Set.ext_iff.mp hB_leg0_eq z
  let e_u0 : T.induce (T.bridgeReachSet u₀.1 vd1) ≃g pathGraph d :=
    { toFun := fun z ↦ ((hmem_leg0 z.1).mp z.2).2.choose
      invFun := fun k ↦ ⟨(e₁'.symm (some ⟨⟨0, by omega⟩, k⟩)).1,
        (hmem_leg0 _).mpr ⟨(e₁'.symm (some ⟨⟨0, by omega⟩, k⟩)).2, k,
          e₁'.apply_symm_apply _⟩⟩
      left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (by
        let k' := ((hmem_leg0 z).mp hz).2.choose
        have hspec := ((hmem_leg0 z).mp hz).2.choose_spec
        have h1 : e₁'.symm (some ⟨(⟨0, by omega⟩ : Fin t₁), k'⟩) =
            ⟨z, ((hmem_leg0 z).mp hz).1⟩ :=
          e₁'.injective ((e₁'.apply_symm_apply _).trans hspec.symm)
        exact congrArg (Subtype.val : T.bridgeReachSet vd1 vd2 → V) h1)
      right_inv := fun k ↦ by
        let w := e₁'.symm (some ⟨⟨0, by omega⟩, k⟩)
        have hw_mem : w.1 ∈ T.bridgeReachSet u₀.1 vd1 :=
          (hmem_leg0 w.1).mpr ⟨w.2, k, e₁'.apply_symm_apply _⟩
        have hspec := ((hmem_leg0 w.1).mp hw_mem).2.choose_spec
        have h1 : (some ⟨(⟨0, by omega⟩ : Fin t₁), ((hmem_leg0 w.1).mp hw_mem).2.choose⟩ :
            Option (Σ _ : Fin t₁, Fin d)) = e₁' w := by
          rw [← hspec]
        have h2 : e₁' w = some ⟨(⟨0, by omega⟩ : Fin t₁), k⟩ := by
          dsimp only [w]; rw [e₁'.apply_symm_apply]
        exact eq_of_heq (Sigma.ext_iff.mp (Option.some.inj (h1.trans h2))).2
      map_rel_iff' := fun {a b} ↦ by
        change (pathGraph d).Adj _ _ ↔ T.Adj a.1 b.1
        have ha := ((hmem_leg0 a.1).mp a.2).2.choose_spec
        have hb := ((hmem_leg0 b.1).mp b.2).2.choose_spec
        have hadj : T.Adj a.1 b.1 ↔ (uniformSubdividedStar t₁ d).Adj
            (e₁' ⟨a.1, ((hmem_leg0 a.1).mp a.2).1⟩)
            (e₁' ⟨b.1, ((hmem_leg0 b.1).mp b.2).1⟩) :=
          (e₁'.map_rel_iff (a := ⟨a.1, _⟩) (b := ⟨b.1, _⟩)).symm
        rw [hadj, ha, hb, subdividedStar_adj_some_some, pathGraph_adj]
        simp }
  have he_u0 : (e_u0 ⟨u₀.1, T.self_mem_bridgeReachSet u₀.1 vd1⟩).val = 0 := by
    have hspec := ((hmem_leg0 u₀.1).mp (T.self_mem_bridgeReachSet u₀.1 vd1)).2.choose_spec
    have h1 : e₁' ⟨u₀.1, ((hmem_leg0 u₀.1).mp (T.self_mem_bridgeReachSet u₀.1 vd1)).1⟩ =
        some ⟨(⟨0, by omega⟩ : Fin t₁), (⟨0, by omega⟩ : Fin d)⟩ := by
      change e₁' u₀ = _; exact e₁'.apply_symm_apply _
    have h2 : (some ⟨(⟨0, by omega⟩ : Fin t₁),
        ((hmem_leg0 u₀.1).mp (T.self_mem_bridgeReachSet u₀.1 vd1)).2.choose⟩ :
        Option (Σ _ : Fin t₁, Fin d)) =
        (some ⟨(⟨0, by omega⟩ : Fin t₁), (⟨0, by omega⟩ : Fin d)⟩ :
        Option (Σ _ : Fin t₁, Fin d)) := hspec.symm.trans h1
    exact congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp (Option.some.inj h2)).2)
  have hp_u0 : IsAttachedPath T vd1 u₀.1 d :=
    (isAttachedPath_iff _ _ _ _).mpr ⟨by omega, hvd1_u0, e_u0, he_u0⟩
  have hdu0 := isAttachedPath_dist_le_and_pair hT hp_u0 e_u0 he_u0
  have hc_Bu0 : Nat.card (T.bridgeReachSet u₀.1 vd1) = d :=
    card_bridgeReachSet_of_isAttachedPath hp_u0
  let B_d0 := T.bridgeReachSet u₀.1 vd1
  let B_v := T.bridgeReachSet v_ch vd2
  let S' := T.bridgeReachSet vd1 u₀.1 ∩ T.bridgeReachSet vd2 v_ch
  have : Fintype S' := Fintype.ofFinite S'
  let T' := T.induce S'
  have hdisj_B : Disjoint B_d0 B_v := by
    have h1 := disjoint_bridgeReachSet_of_ne hT hvd12.symm hv_adj hv_ne_vd1.symm
    exact h1.mono_left hBu0_sub
  have hS'_eq : S' = (B_d0 ∪ B_v)ᶜ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, not_or, S', B_d0, B_v]
    rw [← mem_bridgeReachSet_compl_iff hT hvd1_u0.symm,
      ← mem_bridgeReachSet_compl_iff hT hv_adj.symm]
  have hcard_S'_sum : Nat.card S' + d + i = Fintype.card V := by
    have hcompl : Nat.card S' + (B_d0 ∪ B_v).ncard = Fintype.card V := by
      rw [Nat.card_coe_set_eq, hS'_eq, Set.ncard_compl_add_ncard, Nat.card_eq_fintype_card]
    have hunion : (B_d0 ∪ B_v).ncard = B_d0.ncard + B_v.ncard :=
      Set.ncard_union_eq hdisj_B (Set.toFinite _) (Set.toFinite _)
    have hc1 : B_d0.ncard = d := (Nat.card_coe_set_eq B_d0).symm.trans hc_Bu0
    have hc2 : B_v.ncard = i := (Nat.card_coe_set_eq B_v).symm
    omega
  let T₁ := T.induce (T.bridgeReachSet vd1 u₀.1)
  have hT₁ : T₁.IsTree := hT.isTree_induce_bridgeReachSet vd1 u₀.1
  have hvd2_T1 : vd2 ∈ T.bridgeReachSet vd1 u₀.1 :=
    (mem_bridgeReachSet_compl_iff hT hvd1_u0.symm vd2).mpr
      (fun h ↦ not_mem_bridgeReachSet_right hT hvd12 (hBu0_sub h))
  have hvch_T1 : v_ch ∈ T.bridgeReachSet vd1 u₀.1 :=
    (mem_bridgeReachSet_compl_iff hT hvd1_u0.symm v_ch).mpr
      (fun h ↦ Set.disjoint_left.mp hdisj_B h (T.self_mem_bridgeReachSet v_ch vd2))
  let vd2₁ : T.bridgeReachSet vd1 u₀.1 := ⟨vd2, hvd2_T1⟩
  let v₁ : T.bridgeReachSet vd1 u₀.1 := ⟨v_ch, hvch_T1⟩
  have hS'_bridge : ∀ z, z ∈ S' ↔ ∃ hz : z ∈ T.bridgeReachSet vd1 u₀.1,
      ⟨z, hz⟩ ∈ T₁.bridgeReachSet vd2₁ v₁ := fun z ↦ by
    constructor
    · rintro ⟨hz1, hz2⟩
      refine ⟨hz1, mem_bridgeReachSet.mpr ?_⟩
      suffices ∀ {b : T.bridgeReachSet vd1 u₀.1} (q : T₁.Walk vd2₁ b),
          q.IsPath → b.1 ∈ S' → (T₁.deleteEdges {s(vd2₁, v₁)}).Reachable vd2₁ b from
        this (hT₁.uniquePath vd2₁ ⟨z, hz1⟩) (hT₁.uniquePath_isPath vd2₁ ⟨z, hz1⟩) ⟨hz1, hz2⟩
      intro b q hqp hbS
      have hne_edge : s(vd2₁, v₁) ∉ q.edges := by
        cases q with
        | nil => simp
        | @cons _ w₁ _ hadj r' =>
            have hw1_ne : w₁ ≠ v₁ := by
              intro hw1
              subst hw1
              have hv_walk : (T.deleteEdges {s(v_ch, vd2)}).Reachable v_ch b.1 := by
                suffices ∀ {a' b' : T.bridgeReachSet vd1 u₀.1} (q' : T₁.Walk a' b'),
                    vd2₁ ∉ q'.support → (T.deleteEdges {s(v_ch, vd2)}).Reachable a'.1 b'.1 by
                  apply this r'
                  have hnd := hqp.support_nodup
                  rw [Walk.support_cons] at hnd
                  exact (List.nodup_cons.mp hnd).1
                intro a' b' q' hno
                induction q' with
                | nil => exact .refl _
                | @cons x y _ hxy q'' ih =>
                    rw [Walk.support_cons, List.mem_cons, not_or] at hno
                    have hne_e : s(x.1, y.1) ∉ ({s(v_ch, vd2)} : Set (Sym2 V)) := fun heq ↦ by
                      rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
                      rcases heq with ⟨_, hy⟩ | ⟨hx, _⟩
                      · cases (Subtype.ext hy : y = vd2₁)
                        exact hno.2 q''.start_mem_support
                      · exact hno.1 (Subtype.ext hx.symm)
                    have hxy' : T.Adj x.1 y.1 := hxy
                    exact (Adj.reachable (deleteEdges_adj.mpr ⟨hxy', hne_e⟩)).trans (ih hno.2)
              have hz_bv : b.1 ∈ B_v := mem_bridgeReachSet.mpr hv_walk
              exact (mem_bridgeReachSet_compl_iff hT hv_adj.symm b.1).mp hbS.2 hz_bv
            have hno_vd2 : vd2₁ ∉ r'.support := by
              have hnd := hqp.support_nodup
              rw [Walk.support_cons] at hnd
              exact (List.nodup_cons.mp hnd).1
            rw [Walk.edges_cons, List.mem_cons, not_or]
            refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact hw1_ne h2.symm
              · exact absurd (congrArg Subtype.val h2) hv_adj.ne.symm
            · suffices ∀ {a' b' : T.bridgeReachSet vd1 u₀.1} (q' : T₁.Walk a' b'),
                  vd2₁ ∉ q'.support → s(vd2₁, v₁) ∉ q'.edges from this r' hno_vd2 heq
              intro a' b' q' hno hin
              induction q' with
              | nil => simp at hin
              | @cons x y _ hxy q'' ih =>
                  rw [Walk.support_cons, List.mem_cons, not_or] at hno
                  rw [Walk.edges_cons, List.mem_cons] at hin
                  rcases hin with heq' | hin'
                  · rw [Sym2.eq_iff] at heq'
                    rcases heq' with ⟨hx, _⟩ | ⟨hy, _⟩
                    · exact hno.1 hx
                    · cases hy
                      exact hno.2 q''.start_mem_support
                  · exact ih hno.2 hin'
      suffices ∀ {a' b' : T.bridgeReachSet vd1 u₀.1} (q' : T₁.Walk a' b'),
          s(vd2₁, v₁) ∉ q'.edges → (T₁.deleteEdges {s(vd2₁, v₁)}).Reachable a' b' from
        this q hne_edge
      intro a' b' q' hno
      induction q' with
      | nil => exact .refl _
      | @cons x y _ hxy q'' ih =>
          rw [Walk.edges_cons, List.mem_cons, not_or] at hno
          exact (Adj.reachable (deleteEdges_adj.mpr
            ⟨hxy, fun h ↦ hno.1 (Set.mem_singleton_iff.mp h).symm⟩)).trans (ih hno.2)
    · rintro ⟨hz1, hbr⟩
      refine ⟨hz1, mem_bridgeReachSet.mpr ?_⟩
      suffices ∀ {a' b' : T.bridgeReachSet vd1 u₀.1},
          (T₁.deleteEdges {s(vd2₁, v₁)}).Reachable a' b' →
          (T.deleteEdges {s(vd2, v_ch)}).Reachable a'.1 b'.1 from
        this (mem_bridgeReachSet.mp hbr)
      rintro a' b' ⟨q⟩
      induction q with
      | nil => exact .refl _
      | @cons a b _ hab _ ih =>
          obtain ⟨hab', hne'⟩ := deleteEdges_adj.mp hab
          have hne'' : s(a.1, b.1) ∉ ({s(vd2, v_ch)} : Set (Sym2 V)) := fun heq ↦ hne' <| by
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq ⊢
            rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact Or.inl ⟨Subtype.ext ha, Subtype.ext hb⟩
            · exact Or.inr ⟨Subtype.ext ha, Subtype.ext hb⟩
          have hadjT : (T.deleteEdges {s(vd2, v_ch)}).Adj a.1 b.1 :=
            deleteEdges_adj.mpr ⟨(hab' : T.Adj a.1 b.1), hne''⟩
          exact hadjT.reachable.trans ih
  let iso_T' : T' ≃g T₁.induce (T₁.bridgeReachSet vd2₁ v₁) :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨⟨z, ((hS'_bridge z).mp hz).1⟩, ((hS'_bridge z).mp hz).2⟩
      invFun := fun ⟨⟨z, hz1⟩, hbr⟩ ↦ ⟨z, (hS'_bridge z).mpr ⟨hz1, hbr⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hT' : T'.IsTree := iso_T'.symm.isTree_iff.mp (hT₁.isTree_induce_bridgeReachSet vd2₁ v₁)
  have hS'_ge : d + 3 ≤ Nat.card S' := by
    let f : Fin (d + 3) → S' := fun k ↦ ⟨p.getVert (d + k.val), by
      have hk_len : d + k.val ≤ p.length := by have := k.isLt; omega
      rcases Nat.eq_or_lt_of_le (Nat.zero_le k.val) with hk0 | hk1
      · have heq : p.getVert (d + k.val) = vd1 := by simp [vd1, ← hk0]
        rw [heq, hS'_eq, Set.mem_compl_iff, Set.mem_union, not_or]
        refine ⟨not_mem_bridgeReachSet_right hT hvd1_u0.symm, fun hmem ↦ ?_⟩
        have hdisj := disjoint_bridgeReachSet_of_ne hT hvd12.symm hv_adj hv_ne_vd1.symm
        exact Set.disjoint_left.mp hdisj (T.self_mem_bridgeReachSet vd1 vd2) hmem
      · rw [hS'_eq, Set.mem_compl_iff, Set.mem_union, not_or]
        obtain ⟨_, hdky⟩ := walk_getVert_dist_split hT.connected p hp (k := d + k.val) hk_len
        obtain ⟨_, hd2y⟩ := walk_getVert_dist_split hT.connected p hp (k := d + 1) (by omega)
        have hnot_B1 : p.getVert (d + k.val) ∉ T.bridgeReachSet vd1 vd2 := by
          intro hmem
          have hbr := diam_path_bridgeReachSet_dist_le hT rfl p hp hps (k := d) (by omega)
          have hdist_y := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj hvd12)
            hmem hbr.2.1
          change T.dist (p.getVert (d + k.val)) y = p.length - (d + k.val) at hdky
          change T.dist vd2 y = p.length - (d + 1) at hd2y
          omega
        refine ⟨fun h ↦ hnot_B1 (hBu0_sub h), ?_⟩
        rcases Nat.eq_or_lt_of_le hk1 with hk_eq1 | hk2
        · have heq : p.getVert (d + k.val) = vd2 := by simp [vd2, ← hk_eq1]
          rw [heq]
          exact not_mem_bridgeReachSet_right hT hv_adj.symm
        · intro hmem
          have hdisj := disjoint_bridgeReachSet_of_ne hT hvd23 hv_adj hv_ne_vd3.symm
          have hbr_d2 := diam_path_bridgeReachSet_dist_le hT rfl p hp hps (k := d + 1) (by omega)
          have hbr_d3 : p.getVert (d + k.val) ∈ T.bridgeReachSet vd3 vd2 := by
            by_contra hno
            have hcomp := (mem_bridgeReachSet_compl_iff hT hvd23.symm _).mpr hno
            have hbr := hT.connected.dist_eq_add_one_add_of_isBridge
              (hT.isBridge_of_adj hvd23) hcomp hbr_d2.2.1
            obtain ⟨_, hdy⟩ := walk_getVert_dist_split hT.connected p hp (k := d + k.val) hk_len
            obtain ⟨_, hd3y⟩ := walk_getVert_dist_split hT.connected p hp (k := d + 2) (by omega)
            rw [SimpleGraph.dist_comm (u := p.getVert (d + k.val)) (v := vd2)] at hbr
            change T.dist (p.getVert (d + k.val)) y = p.length - (d + k.val) at hdy
            change T.dist vd2 y = p.length - (d + 1) at hd2y
            change T.dist vd3 y = p.length - (d + 2) at hd3y
            have htri := hT.connected.dist_triangle
              (u := p.getVert (d + k.val)) (v := vd3) (w := y)
            omega
          exact Set.disjoint_left.mp hdisj hbr_d3 hmem⟩
    have hinj : Function.Injective f := fun a b hab ↦ by
      have hval := congrArg Subtype.val hab
      change p.getVert (d + a.val) = p.getVert (d + b.val) at hval
      have ha : d + a.val ≤ p.length := by have := a.isLt; omega
      have hb : d + b.val ≤ p.length := by have := b.isLt; omega
      obtain ⟨hda, _⟩ := walk_getVert_dist_split hT.connected p hp (k := d + a.val) ha
      obtain ⟨hdb, _⟩ := walk_getVert_dist_split hT.connected p hp (k := d + b.val) hb
      change T.dist x (p.getVert (d + a.val)) = d + a.val at hda
      change T.dist x (p.getVert (d + b.val)) = d + b.val at hdb
      rw [hval] at hda
      exact Fin.ext (by omega)
    rw [Nat.card_eq_fintype_card, ← Fintype.card_fin (d + 3)]
    exact Fintype.card_le_of_injective f hinj
  have hvd1_S' : vd1 ∈ S' := by
    rw [hS'_eq, Set.mem_compl_iff, Set.mem_union, not_or]
    refine ⟨not_mem_bridgeReachSet_right hT hvd1_u0.symm, fun h ↦ ?_⟩
    exact Set.disjoint_left.mp (disjoint_bridgeReachSet_of_ne hT hvd12.symm hv_adj hv_ne_vd1.symm)
      (T.self_mem_bridgeReachSet vd1 vd2) h
  have hvd2_S' : vd2 ∈ S' := by
    rw [hS'_eq, Set.mem_compl_iff, Set.mem_union, not_or]
    exact ⟨fun h ↦ not_mem_bridgeReachSet_right hT hvd12 (hBu0_sub h),
      not_mem_bridgeReachSet_right hT hv_adj.symm⟩
  have hdom_le : T.indepDistDomNum d ≤ T'.indepDistDomNum d + 1 := by
    obtain ⟨D', hD', hcard'⟩ := T'.exists_isIndepDistDominatingSet_card_eq_indepDistDomNum_of_pos
      (by omega : 0 < d)
    rw [← hcard']
    let vd1S : S' := ⟨vd1, hvd1_S'⟩
    let vd2S : S' := ⟨vd2, hvd2_S'⟩
    by_cases h1 : vd1S ∈ D'
    · let D : Finset V := insert v_ch (D'.image Subtype.val)
      have hind : T.IsIndepSet (D : Set V) := by
        rintro a ha b hb hne_ab hadj
        simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
          Finset.mem_coe, D] at ha hb
        have hcut := (hT.isBridge_of_adj hv_adj.symm).isBridgeCut_bridgeReachSet hv_adj.symm
        rcases ha with ha_eq | ⟨a', ha', ha_eq⟩ <;> rcases hb with hb_eq | ⟨b', hb', hb_eq⟩
        · exact hne_ab (ha_eq.trans hb_eq.symm)
        · rw [ha_eq, ← hb_eq] at hadj
          have hnot : b'.1 ∉ B_v := fun h ↦
            ((Set.ext_iff.mp hS'_eq b'.1).mp b'.2) (Or.inr h)
          have hbq := (hcut.2.2.2 hadj (T.self_mem_bridgeReachSet v_ch vd2) hnot).2
          have hb_eq' : b' = vd2S := Subtype.ext hbq
          rw [hb_eq'] at hb'
          exact hD'.isIndepSet h1 hb' (fun h ↦ hvd12.ne (congrArg Subtype.val h)) hvd12
        · rw [← ha_eq, hb_eq] at hadj
          have hnot : a'.1 ∉ B_v := fun h ↦
            ((Set.ext_iff.mp hS'_eq a'.1).mp a'.2) (Or.inr h)
          have haq := (hcut.2.2.2 hadj.symm (T.self_mem_bridgeReachSet v_ch vd2) hnot).2
          have ha_eq' : a' = vd2S := Subtype.ext haq
          rw [ha_eq'] at ha'
          exact hD'.isIndepSet h1 ha' (fun h ↦ hvd12.ne (congrArg Subtype.val h)) hvd12
        · rw [← ha_eq, ← hb_eq] at hadj hne_ab
          exact hD'.isIndepSet ha' hb' (fun h ↦ hne_ab (congrArg Subtype.val h)) hadj
      have hdom : T.IsDistDominatingSet d (D : Set V) := fun z ↦ by
        by_cases hz : z ∈ S'
        · obtain ⟨w, hwD, hdw⟩ := hD'.isDistDominatingSet ⟨z, hz⟩
          refine ⟨w.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ hwD)), ?_⟩
          rwa [← edist_induce_eq_of_isTree hT hT' ⟨z, hz⟩ w]
        · have hz_un : z ∈ B_d0 ∪ B_v := by
            by_contra hno
            exact hz ((Set.ext_iff.mp hS'_eq z).mpr hno)
          rcases hz_un with hz0 | hzv
          · refine ⟨vd1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ h1)), ?_⟩
            rw [← (hT.connected z vd1).coe_dist_eq_edist, SimpleGraph.dist_comm]
            exact Nat.cast_le.mpr (hdu0.1 z hz0).2.1
          · refine ⟨v_ch, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
            rw [← (hT.connected z v_ch).coe_dist_eq_edist]
            have hle := hdv.2 ⟨z, hzv⟩ ⟨v_ch, T.self_mem_bridgeReachSet v_ch vd2⟩
            change T.dist z v_ch ≤ i - 1 at hle
            exact Nat.cast_le.mpr (hle.trans (by omega))
      calc T.indepDistDomNum d ≤ D.card :=
            indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩
        _ ≤ (D'.image Subtype.val).card + 1 := Finset.card_insert_le _ _
        _ ≤ D'.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    · by_cases h2 : vd2S ∈ D'
      · let v_tip := (e_u0.symm ⟨d - 1, by omega⟩).1
        have hv_tip_mem : v_tip ∈ B_d0 := (e_u0.symm ⟨d - 1, by omega⟩).2
        have hv_tip_ne : v_tip ≠ u₀.1 := fun h ↦ by
          have hsub : e_u0.symm ⟨d - 1, by omega⟩ = ⟨u₀.1, T.self_mem_bridgeReachSet u₀.1 vd1⟩ :=
            Subtype.ext h
          have h1 := congrArg (fun q ↦ (e_u0 q).val) hsub
          rw [e_u0.apply_symm_apply, he_u0] at h1
          dsimp at h1; omega
        let D : Finset V := insert v_tip (D'.image Subtype.val)
        have hind : T.IsIndepSet (D : Set V) := by
          rintro a ha b hb hne_ab hadj
          simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
            Finset.mem_coe, D] at ha hb
          have hcut := (hT.isBridge_of_adj hvd1_u0.symm).isBridgeCut_bridgeReachSet hvd1_u0.symm
          rcases ha with rfl | ⟨a', _, rfl⟩ <;> rcases hb with rfl | ⟨b', _, rfl⟩
          · exact hne_ab rfl
          · have hnot : b'.1 ∉ B_d0 := fun h ↦
              ((Set.ext_iff.mp hS'_eq b'.1).mp b'.2) (Or.inl h)
            exact hv_tip_ne (hcut.2.2.2 hadj hv_tip_mem hnot).1
          · have hnot : a'.1 ∉ B_d0 := fun h ↦
              ((Set.ext_iff.mp hS'_eq a'.1).mp a'.2) (Or.inl h)
            exact hv_tip_ne (hcut.2.2.2 hadj.symm hv_tip_mem hnot).1
          · exact hD'.isIndepSet ‹_› ‹_› (fun h ↦ hne_ab (congrArg Subtype.val h)) hadj
        have hdom : T.IsDistDominatingSet d (D : Set V) := fun z ↦ by
          by_cases hz : z ∈ S'
          · obtain ⟨w, hwD, hdw⟩ := hD'.isDistDominatingSet ⟨z, hz⟩
            refine ⟨w.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ hwD)), ?_⟩
            rwa [← edist_induce_eq_of_isTree hT hT' ⟨z, hz⟩ w]
          · have hz_un : z ∈ B_d0 ∪ B_v := by
              by_contra hno
              exact hz ((Set.ext_iff.mp hS'_eq z).mpr hno)
            rcases hz_un with hz0 | hzv
            · refine ⟨v_tip, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
              rw [← (hT.connected z v_tip).coe_dist_eq_edist]
              exact Nat.cast_le.mpr ((hdu0.1 z hz0).2.2.trans (by omega))
            · refine ⟨vd2, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem _ h2)), ?_⟩
              rw [← (hT.connected z vd2).coe_dist_eq_edist, SimpleGraph.dist_comm]
              have hle := (hdv.1 z hzv).2.1
              change T.dist vd2 z ≤ i at hle
              exact Nat.cast_le.mpr (hle.trans hid)
        calc T.indepDistDomNum d ≤ D.card :=
              indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩
          _ ≤ (D'.image Subtype.val).card + 1 := Finset.card_insert_le _ _
          _ ≤ D'.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      · let B₁ := T.bridgeReachSet vd1 vd2
        let tip₁ := (e₁'.symm (some ⟨⟨1, by omega⟩, ⟨d - 1, by omega⟩⟩)).1
        have htip1_B1 : tip₁ ∈ B₁ := (e₁'.symm (some ⟨⟨1, by omega⟩, ⟨d - 1, by omega⟩⟩)).2
        have htip1_S' : tip₁ ∈ S' := by
          rw [hS'_eq, Set.mem_compl_iff, Set.mem_union, not_or]
          refine ⟨fun h ↦ ?_, fun h ↦ Set.disjoint_left.mp
            (disjoint_bridgeReachSet_of_ne hT hvd12.symm hv_adj hv_ne_vd1.symm) htip1_B1 h⟩
          obtain ⟨_, k, hk⟩ := (hmem_leg0 tip₁).mp h
          have h1 : (some ⟨(⟨1, by omega⟩ : Fin t₁), (⟨d - 1, by omega⟩ : Fin d)⟩ :
              Option (Σ _ : Fin t₁, Fin d)) =
              (some ⟨(⟨0, by omega⟩ : Fin t₁), k⟩ : Option (Σ _ : Fin t₁, Fin d)) :=
            (e₁'.apply_symm_apply _).symm.trans (by change e₁' ⟨tip₁, htip1_B1⟩ = _; exact hk)
          have h2 := congrArg (fun p : (Σ _ : Fin t₁, Fin d) ↦ p.1.val) (Option.some.inj h1)
          dsimp at h2; omega
        have hB1_dist : ∀ z ∈ B₁, T.dist vd1 z ≤ d := fun z hz ↦ by
          have hS1 := hT.isTree_induce_bridgeReachSet vd1 vd2
          rw [← dist_induce_eq_of_isTree hT hS1 ⟨vd1, T.self_mem_bridgeReachSet vd1 vd2⟩ ⟨z, hz⟩,
            ← e₁'.dist_eq, he₁'0]
          exact uniformSubdividedStar_dist_none_le _
        have hhit : ∃ w ∈ D', w.1 ∈ B₁ := by
          obtain ⟨w, hwD, hdw⟩ := hD'.isDistDominatingSet ⟨tip₁, htip1_S'⟩
          by_contra hno_hit
          push Not at hno_hit
          have hw_no : w.1 ∉ B₁ := hno_hit w hwD
          have hw_comp := (mem_bridgeReachSet_compl_iff hT hvd12 w.1).mpr hw_no
          have hbr_w := hT.connected.dist_eq_add_one_add_of_isBridge
            (hT.isBridge_of_adj hvd12.symm) hw_comp htip1_B1
          have hw_ne_vd2 : w.1 ≠ vd2 := fun h ↦ h2 ((Subtype.ext h : w = vd2S) ▸ hwD)
          have hdw_ge1 : 1 ≤ T.dist w.1 vd2 := by
            by_contra hlt
            exact hw_ne_vd2 (hT.connected.dist_eq_zero_iff.mp (by omega))
          have hd_tip : T.dist vd1 tip₁ = d := by
            have hS1 := hT.isTree_induce_bridgeReachSet vd1 vd2
            rw [← dist_induce_eq_of_isTree hT hS1 ⟨vd1, T.self_mem_bridgeReachSet vd1 vd2⟩
                ⟨tip₁, htip1_B1⟩,
              ← e₁'.dist_eq, he₁'0]
            change (uniformSubdividedStar t₁ d).dist none
              (e₁' (e₁'.symm (some ⟨⟨1, by omega⟩, ⟨d - 1, by omega⟩⟩))) = d
            rw [e₁'.apply_symm_apply, uniformSubdividedStar_dist_none_some]
            dsimp; omega
          have hdw_dist : T.dist w.1 tip₁ ≤ d := by
            rw [← dist_induce_eq_of_isTree hT hT' w ⟨tip₁, htip1_S'⟩]
            rw [SimpleGraph.edist_comm] at hdw
            rw [← (hT'.connected w ⟨tip₁, htip1_S'⟩).coe_dist_eq_edist] at hdw
            exact Nat.cast_le.mp hdw
          omega
        let D₀ : Finset S' := D'.filter fun z ↦ z.1 ∉ B₁
        let D : Finset V := insert vd1 (insert v_ch (D₀.image Subtype.val))
        have hcard_D : D.card ≤ D'.card + 1 := by
          obtain ⟨w₀, hw₀D, hw₀B⟩ := hhit
          have hss : D₀ ⊂ D' := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
            fun heq ↦ by have h : w₀ ∈ D₀ := by rw [heq]; exact hw₀D
                         exact (Finset.mem_filter.mp h).2 hw₀B⟩
          have hlt : D₀.card < D'.card := Finset.card_lt_card hss
          calc D.card ≤ (insert v_ch (D₀.image Subtype.val)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ((D₀.image Subtype.val).card + 1) + 1 :=
                Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ ≤ D₀.card + 2 := Nat.add_le_add_right (Nat.add_le_add_right Finset.card_image_le 1) 1
            _ ≤ D'.card + 1 := by omega
        have hind : T.IsIndepSet (D : Set V) := by
          rintro a ha b hb hne_ab hadj
          simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_filter, Set.mem_insert_iff,
            Set.mem_image, Set.mem_ofPred_eq, D, D₀] at ha hb
          have hcut1 := (hT.isBridge_of_adj hvd12).isBridgeCut_bridgeReachSet hvd12
          have hcut2 := (hT.isBridge_of_adj hv_adj.symm).isBridgeCut_bridgeReachSet hv_adj.symm
          rcases ha with ha_eq | ha_eq | ⟨a', ⟨ha', ha'_no⟩, ha_eq⟩ <;>
            rcases hb with hb_eq | hb_eq | ⟨b', ⟨hb', hb'_no⟩, hb_eq⟩
          · exact hne_ab (ha_eq.trans hb_eq.symm)
          · rw [ha_eq, hb_eq] at hadj
            exact not_triangle_of_isTree hT hvd12 hv_adj hadj
          · rw [ha_eq, ← hb_eq] at hadj
            exact h2 ((Subtype.ext (hcut1.2.2.2 hadj (T.self_mem_bridgeReachSet vd1 vd2)
              hb'_no).2 : b' = vd2S) ▸ hb')
          · rw [ha_eq, hb_eq] at hadj
            exact not_triangle_of_isTree hT hvd12 hv_adj hadj.symm
          · exact hne_ab (ha_eq.trans hb_eq.symm)
          · rw [ha_eq, ← hb_eq] at hadj
            have hnot : b'.1 ∉ B_v := fun h ↦
              ((Set.ext_iff.mp hS'_eq b'.1).mp b'.2) (Or.inr h)
            exact h2 ((Subtype.ext (hcut2.2.2.2 hadj (T.self_mem_bridgeReachSet v_ch vd2)
              hnot).2 : b' = vd2S) ▸ hb')
          · rw [← ha_eq, hb_eq] at hadj
            exact h2 ((Subtype.ext (hcut1.2.2.2 hadj.symm (T.self_mem_bridgeReachSet vd1 vd2)
              ha'_no).2 : a' = vd2S) ▸ ha')
          · rw [← ha_eq, hb_eq] at hadj
            have hnot : a'.1 ∉ B_v := fun h ↦
              ((Set.ext_iff.mp hS'_eq a'.1).mp a'.2) (Or.inr h)
            exact h2 ((Subtype.ext (hcut2.2.2.2 hadj.symm (T.self_mem_bridgeReachSet v_ch vd2)
              hnot).2 : a' = vd2S) ▸ ha')
          · rw [← ha_eq, ← hb_eq] at hadj hne_ab
            exact hD'.isIndepSet ha' hb' (fun h ↦ hne_ab (congrArg Subtype.val h)) hadj
        have hdom : T.IsDistDominatingSet d (D : Set V) := fun z ↦ by
          by_cases hzB1 : z ∈ B₁
          · refine ⟨vd1, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
            rw [← (hT.connected z vd1).coe_dist_eq_edist, SimpleGraph.dist_comm]
            exact Nat.cast_le.mpr (hB1_dist z hzB1)
          · by_cases hzv : z ∈ B_v
            · refine ⟨v_ch, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                (Finset.mem_insert_self _ _)), ?_⟩
              rw [← (hT.connected z v_ch).coe_dist_eq_edist]
              have hle := hdv.2 ⟨z, hzv⟩ ⟨v_ch, T.self_mem_bridgeReachSet v_ch vd2⟩
              change T.dist z v_ch ≤ i - 1 at hle
              exact Nat.cast_le.mpr (hle.trans (by omega))
            · have hzS : z ∈ S' := by
                rw [hS'_eq, Set.mem_compl_iff, Set.mem_union, not_or]
                exact ⟨fun h ↦ hzB1 (hBu0_sub h), hzv⟩
              obtain ⟨w, hwD, hdw⟩ := hD'.isDistDominatingSet ⟨z, hzS⟩
              by_cases hwB1 : w.1 ∈ B₁
              · refine ⟨vd1, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
                have hzw : T.dist z w.1 ≤ d := by
                  rw [← dist_induce_eq_of_isTree hT hT' ⟨z, hzS⟩ w,
                    ← (hT'.connected ⟨z, hzS⟩ w).coe_dist_eq_edist] at *
                  exact Nat.cast_le.mp hdw
                have hz_comp := (mem_bridgeReachSet_compl_iff hT hvd12 z).mpr hzB1
                have hbr_zw := hT.connected.dist_eq_add_one_add_of_isBridge
                  (hT.isBridge_of_adj hvd12.symm) hz_comp hwB1
                have htri := hT.connected.dist_triangle (u := z) (v := vd2) (w := vd1)
                rw [dist_eq_one_iff_adj.mpr hvd12.symm] at htri
                rw [← (hT.connected z vd1).coe_dist_eq_edist]
                exact Nat.cast_le.mpr (by omega)
              · refine ⟨w.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hwD, hwB1⟩)))), ?_⟩
                rwa [← edist_induce_eq_of_isTree hT hT' ⟨z, hzS⟩ w]
        exact (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans hcard_D
  have hleaf_bound : T'.leafSet.ncard + 2 ≤ T.leafSet.ncard := by
    let tip0 : V := (e_u0.symm ⟨d - 1, by omega⟩).1
    let tipv : V := (e_v.symm ⟨i - 1, by omega⟩).1
    have htip0_mem : tip0 ∈ B_d0 := (e_u0.symm ⟨d - 1, by omega⟩).2
    have htipv_mem : tipv ∈ B_v := (e_v.symm ⟨i - 1, by omega⟩).2
    have htip0_leaf : tip0 ∈ T.leafFinset :=
      mem_leafFinset.mpr (isLeaf_of_isAttachedPath_last hT (by omega) hvd1_u0 e_u0 he_u0)
    have htipv_leaf : tipv ∈ T.leafFinset :=
      mem_leafFinset.mpr (isLeaf_of_isAttachedPath_last hT hi1 hv_adj e_v he_v0)
    have htip_ne : tip0 ≠ tipv := fun h ↦
      Set.disjoint_left.mp hdisj_B htip0_mem (h ▸ htipv_mem)
    have hvd1_not_leaf : (⟨vd1, hvd1_S'⟩ : S') ∉ T'.leafFinset := by
      intro hmem
      rw [mem_leafFinset, isLeaf_iff_degree_eq_one] at hmem
      have hu1_S' : u₁.1 ∈ S' := by
        rw [hS'_eq, Set.mem_compl_iff, Set.mem_union, not_or]
        refine ⟨fun h ↦ ?_, fun h ↦ Set.disjoint_left.mp
          (disjoint_bridgeReachSet_of_ne hT hvd12.symm hv_adj hv_ne_vd1.symm) u₁.2 h⟩
        obtain ⟨_, k, hk⟩ := (hmem_leg0 u₁.1).mp h
        have h1 : (some ⟨(⟨1, by omega⟩ : Fin t₁), (⟨0, by omega⟩ : Fin d)⟩ :
            Option (Σ _ : Fin t₁, Fin d)) =
            (some ⟨(⟨0, by omega⟩ : Fin t₁), k⟩ : Option (Σ _ : Fin t₁, Fin d)) :=
          (e₁'.apply_symm_apply _).symm.trans (by change e₁' u₁ = _; exact hk)
        have h2 := congrArg (fun p : (Σ _ : Fin t₁, Fin d) ↦ p.1.val) (Option.some.inj h1)
        dsimp at h2; omega
      have h2 : 2 ≤ (T'.neighborFinset ⟨vd1, hvd1_S'⟩).card :=
        Finset.one_lt_card.mpr ⟨⟨u₁.1, hu1_S'⟩, mem_nbrFinset.mpr hvd1_u1,
          ⟨vd2, hvd2_S'⟩, mem_nbrFinset.mpr hvd12, fun h ↦ hu1_ne_vd2 (congrArg Subtype.val h)⟩
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
      omega
    have hvd2_not_leaf : (⟨vd2, hvd2_S'⟩ : S') ∉ T'.leafFinset := by
      intro hmem
      rw [mem_leafFinset, isLeaf_iff_degree_eq_one] at hmem
      have hvd3_S' : vd3 ∈ S' := by
        rw [hS'_eq, Set.mem_compl_iff, Set.mem_union, not_or]
        have hdisj1 := disjoint_bridgeReachSet_of_ne hT hvd23 hv_adj hv_ne_vd3.symm
        have hvd3_not_B1 : vd3 ∉ T.bridgeReachSet vd1 vd2 := by
          intro hmem'
          have hcut1 := (hT.isBridge_of_adj hvd12).isBridgeCut_bridgeReachSet hvd12
          have h31 : vd3 = vd1 :=
            (hcut1.2.2.2 hvd23.symm hmem' (not_mem_bridgeReachSet_right hT hvd12)).1
          obtain ⟨hd3, _⟩ := walk_getVert_dist_split hT.connected p hp (k := d + 2) (by omega)
          obtain ⟨hd1, _⟩ := walk_getVert_dist_split hT.connected p hp (k := d) (by omega)
          change T.dist x vd1 = d at hd1; change T.dist x vd3 = d + 2 at hd3
          rw [h31] at hd3
          omega
        exact ⟨fun h ↦ hvd3_not_B1 (hBu0_sub h),
          fun h ↦ Set.disjoint_left.mp hdisj1 (T.self_mem_bridgeReachSet vd3 vd2) h⟩
      have hvd13_ne : vd1 ≠ vd3 := fun h ↦ by
        obtain ⟨h1, _⟩ := walk_getVert_dist_split hT.connected p hp (k := d) (by omega)
        obtain ⟨h3, _⟩ := walk_getVert_dist_split hT.connected p hp (k := d + 2) (by omega)
        change T.dist x vd1 = d at h1; change T.dist x vd3 = d + 2 at h3
        rw [h] at h1; omega
      have h2 : 2 ≤ (T'.neighborFinset ⟨vd2, hvd2_S'⟩).card :=
        Finset.one_lt_card.mpr ⟨⟨vd1, hvd1_S'⟩, mem_nbrFinset.mpr hvd12.symm,
          ⟨vd3, hvd3_S'⟩, mem_nbrFinset.mpr hvd23, fun h ↦ hvd13_ne (congrArg Subtype.val h)⟩
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
      omega
    have hsub : T'.leafFinset.image Subtype.val ⊆ (T.leafFinset.erase tip0).erase tipv := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      have hne_0 : w.1 ≠ tip0 := fun heq ↦
        ((Set.ext_iff.mp hS'_eq w.1).mp w.2) (Or.inl (heq ▸ htip0_mem))
      have hne_v : w.1 ≠ tipv := fun heq ↦
        ((Set.ext_iff.mp hS'_eq w.1).mp w.2) (Or.inr (heq ▸ htipv_mem))
      have hne_vd1 : w.1 ≠ vd1 := fun heq ↦
        hvd1_not_leaf ((Subtype.ext heq : w = ⟨vd1, hvd1_S'⟩) ▸ hw)
      have hne_vd2 : w.1 ≠ vd2 := fun heq ↦
        hvd2_not_leaf ((Subtype.ext heq : w = ⟨vd2, hvd2_S'⟩) ▸ hw)
      have hcut1 := (hT.isBridge_of_adj hvd1_u0.symm).isBridgeCut_bridgeReachSet hvd1_u0.symm
      have hcut2 := (hT.isBridge_of_adj hv_adj.symm).isBridgeCut_bridgeReachSet hv_adj.symm
      have hdeg_eq : T.degree w.1 = T'.degree w := by
        rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
        let f : T.neighborSet w.1 ≃ T'.neighborSet w :=
          { toFun := fun a ↦ ⟨⟨a.1, (Set.ext_iff.mp hS'_eq a.1).mpr <| by
              rintro (ha0 | hav)
              · exact hne_vd1 (hcut1.2.2.2 a.2.symm ha0
                  (fun h ↦ ((Set.ext_iff.mp hS'_eq w.1).mp w.2) (Or.inl h))).2
              · exact hne_vd2 (hcut2.2.2.2 a.2.symm hav
                  (fun h ↦ ((Set.ext_iff.mp hS'_eq w.1).mp w.2) (Or.inr h))).2⟩, a.2⟩
            invFun := fun a ↦ ⟨a.1.1, a.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        exact Fintype.card_congr f
      rw [mem_leafFinset, isLeaf_iff_degree_eq_one] at hw
      rw [Finset.mem_erase, Finset.mem_erase, mem_leafFinset, isLeaf_iff_degree_eq_one, hdeg_eq]
      exact ⟨hne_v, hne_0, hw⟩
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨htip_ne.symm, htipv_leaf⟩),
      Finset.card_erase_of_mem htip0_leaf] at hcard_le
    rw [← T.card_leafFinset_eq_ncard_leafSet, ← T'.card_leafFinset_eq_ncard_leafSet]
    have h2 : 2 ≤ T.leafFinset.card := by
      have : ({tip0, tipv} : Finset V) ⊆ T.leafFinset := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      exact (Finset.card_pair htip_ne) ▸ Finset.card_le_card this
    omega
  exact ⟨S', i, hi2, hid, hT', hS'_ge, hcard_S'_sum, hdom_le, hleaf_bound⟩

end Case22Reduction

end Papers.arxiv_2508_12804
