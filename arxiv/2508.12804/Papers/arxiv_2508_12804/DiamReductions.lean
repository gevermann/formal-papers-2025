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

public import Papers.arxiv_2508_12804.ExtremalTreesPdSupport

/-!
# Subdivided-Star Metric Helpers and Case 1 / Case 2.1 Diameter Reductions

Distance helpers for `uniformSubdividedStar` together with the Case 1 (`case1_diam_reduction`)
and Case 2.1 (`case21_diam_reduction`) subtree reductions along a diametrical path of length at
least `2 * d + 2`, shared by Section 3 (`thm:extremal-trees-gamma_d^1`) and Section 4
(`thm:trees-upper-bound+leaves-gamma_d^1`) of Csilla Bujtás, Vesna Iršič Chenoweth, Sandi
Klavžar, and Gang Zhang,
*"Revisiting $d$-distance (independent) domination in trees and in bipartite graphs"*
(`arXiv:2508.12804`).

## Main declarations

- `uniformSubdividedStar_dist_none_some`, `uniformSubdividedStar_dist_none_le`: distance from
  the root in `uniformSubdividedStar t l`.
- `case1_diam_reduction`: Case 1 subtree reduction (all other children of `v_{d+2}` have degree
  `≥ 3`).
- `case21_diam_reduction`: Case 2.1 leaf-neighbor deletion at `v_{d+2}`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2508_12804

open SimpleGraph

/-! ### 1. Distance and Leaf Helpers for Subdivided Stars -/

section SubdividedStarHelpers

private lemma mem_nbrFinset {V : Type*} {G : SimpleGraph V} {v w : V}
    [Fintype (G.neighborSet v)] : w ∈ G.neighborFinset v ↔ G.Adj v w := by
  simp

private def starDepth {t l : ℕ} : Option (Σ _ : Fin t, Fin l) → ℕ
  | none => 0
  | some p => p.2.val + 1

private lemma starDepth_walk_le {t l : ℕ} :
    ∀ {a b : Option (Σ _ : Fin t, Fin l)} (w : (uniformSubdividedStar t l).Walk a b),
      starDepth b ≤ starDepth a + w.length
  | _, _, .nil => by simp
  | a, c, .cons (v := b) hadj q => by
      have ih := starDepth_walk_le q
      have hstep : starDepth b ≤ starDepth a + 1 := by
        rcases a with _ | ⟨i₁, k₁⟩ <;> rcases b with _ | ⟨i₂, k₂⟩
        · exact False.elim ((not_subdividedStar_adj_none_none _ _) hadj)
        · rw [subdividedStar_adj_none_some] at hadj
          simp only [starDepth] at *
          omega
        · simp [starDepth]
        · rw [subdividedStar_adj_some_some] at hadj
          simp only [starDepth] at *
          obtain ⟨rfl, h1 | h1⟩ := hadj <;> omega
      rw [Walk.length_cons]
      omega

private lemma exists_walk_uniformSubdividedStar_none {t l : ℕ} (i : Fin t) :
    ∀ (m : ℕ) (hm : m < l),
      ∃ w : (uniformSubdividedStar t l).Walk none (some ⟨i, ⟨m, hm⟩⟩), w.length = m + 1
  | 0, hm =>
      ⟨.cons (subdividedStar_adj_none_some _ _ ⟨i, ⟨0, hm⟩⟩ |>.mpr rfl) .nil, rfl⟩
  | m + 1, hm => by
      obtain ⟨w', hw'⟩ := exists_walk_uniformSubdividedStar_none i m (Nat.lt_of_succ_lt hm)
      have hadj : (uniformSubdividedStar t l).Adj
          (some ⟨i, ⟨m, Nat.lt_of_succ_lt hm⟩⟩) (some ⟨i, ⟨m + 1, hm⟩⟩) :=
        (subdividedStar_adj_some_some _ _ _ _).mpr ⟨rfl, .inl rfl⟩
      exact ⟨w'.concat hadj, by rw [Walk.length_concat, hw']⟩

lemma uniformSubdividedStar_dist_none_some {t l : ℕ} (i : Fin t) (k : Fin l) :
    (uniformSubdividedStar t l).dist none (some ⟨i, k⟩) = k.val + 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := exists_walk_uniformSubdividedStar_none i k.val k.isLt
    exact ((uniformSubdividedStar t l).dist_le w).trans_eq hw
  · obtain ⟨w, hw⟩ := ((isTree_subdividedStar t (fun _ ↦ l)).connected
      none (some ⟨i, k⟩)).exists_walk_length_eq_dist
    have h := starDepth_walk_le w
    rw [hw] at h
    simpa [starDepth] using h

lemma uniformSubdividedStar_dist_none_le {t l : ℕ} (z : Option (Σ _ : Fin t, Fin l)) :
    (uniformSubdividedStar t l).dist none z ≤ l := by
  rcases z with _ | ⟨i, k⟩
  · simp
  · rw [uniformSubdividedStar_dist_none_some]
    exact k.isLt

private lemma uniformSubdividedStar_tip_degree_eq_one {t d : ℕ} (hd : 2 ≤ d) (i : Fin t) :
    (uniformSubdividedStar t d).degree (some ⟨i, ⟨d - 1, by omega⟩⟩) = 1 := by
  classical
  let tip : Option (Σ _ : Fin t, Fin d) := some ⟨i, ⟨d - 1, by omega⟩⟩
  let prev : Option (Σ _ : Fin t, Fin d) := some ⟨i, ⟨d - 2, by omega⟩⟩
  have hsub : (uniformSubdividedStar t d).neighborFinset tip = {prev} := by
    ext z
    rw [mem_nbrFinset, Finset.mem_singleton]
    constructor
    · intro hz
      rcases z with _ | ⟨i', k'⟩
      · rw [subdividedStar_adj_some_none] at hz; dsimp [tip] at hz; omega
      · rw [subdividedStar_adj_some_some] at hz
        dsimp only [tip] at hz
        obtain ⟨rfl, h1 | h1⟩ := hz
        · omega
        · exact congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [prev]; omega))))
    · intro hz
      subst hz
      exact (subdividedStar_adj_some_some _ _ _ _).mpr ⟨rfl, .inr (by dsimp [tip, prev]; omega)⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hsub, Finset.card_singleton]

end SubdividedStarHelpers

/-! ### 3. Case 1 / Case 2.1 / Case 2.2 Diameter Reductions -/

section DiameterReductions

/-- **Case 1 reduction**: when every child `v` of `vd2 := p.getVert (d + 1)` has degree `≥ 3`,
deleting `T_{vd2}` leaves a tree `T' = T.induce (T.bridgeReachSet (p.getVert (d + 2)) vd2)`
satisfying the order, domination, and leaf bounds used in both Sections 3 and 4. -/
lemma case1_diam_reduction {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    {x y : V} (p : T.Walk x y) (hp : p.length = T.dist x y) (hps : p.length = T.diam)
    (hs_ge : 2 * d + 2 ≤ T.diam)
    (hno_pd1 : ∀ w, ¬ IsPathSupportVertex T (d + 1) w)
    (hno_dbl : ∀ z a b, 1 ≤ a → a ≤ d - 1 → 1 ≤ b → b ≤ d → ¬ IsDoublePathSupportVertex T a b z)
    (hcase1 : ∀ v, T.Adj (p.getVert (d + 1)) v → v ≠ p.getVert (d + 2) → 3 ≤ T.degree v) :
    let vd2 := p.getVert (d + 1)
    let vd3 := p.getVert (d + 2)
    let S' := T.bridgeReachSet vd3 vd2
    let T' := T.induce S'
    T'.IsTree ∧ d + 1 ≤ Nat.card S' ∧
      Nat.card S' + (2 * d + 1) * (T.degree vd2 - 1) + 1 ≤ Fintype.card V ∧
      T.indepDistDomNum d ≤ T'.indepDistDomNum d + (T.degree vd2 - 1) ∧
      T'.leafSet.ncard + 2 * (T.degree vd2 - 1) ≤ T.leafSet.ncard + 1 ∧
      2 ≤ T.degree vd2 := by
  classical
  let vd1 := p.getVert d
  let vd2 := p.getVert (d + 1)
  let vd3 := p.getVert (d + 2)
  let ch := (T.neighborFinset vd2).erase vd3
  let S' := T.bridgeReachSet vd3 vd2
  have : Fintype S' := Fintype.ofFinite S'
  let T' := T.induce S'
  have hT' : T'.IsTree := hT.isTree_induce_bridgeReachSet vd3 vd2
  have hvd12 : T.Adj vd1 vd2 := p.adj_getVert_succ (by omega)
  have hvd23 : T.Adj vd2 vd3 := p.adj_getVert_succ (by omega)
  have hch23 : hT.IsChild y vd3 vd2 := diam_path_isChild_succ hT p hp hps (k := d + 1) (by omega)
  have hstr := structural_tree_lemma hT hd rfl (by omega) p hp hps hno_pd1 hno_dbl
  have hy_leaf : T.degree y = 1 := degree_diam_endpoint_eq_one hT rfl (by omega) p hp hps
  have hbr_d1 := diam_path_bridgeReachSet_dist_le hT rfl p hp hps (k := d + 1) (by omega)
  have hvd1_ch : vd1 ∈ ch := Finset.mem_erase.mpr ⟨fun h ↦ by
    obtain ⟨h1, _⟩ := walk_getVert_dist_split hT.connected p hp (k := d) (by omega)
    obtain ⟨h3, _⟩ := walk_getVert_dist_split hT.connected p hp (k := d + 2) (by omega)
    change T.dist x vd1 = d at h1; change T.dist x vd3 = d + 2 at h3
    rw [h] at h1; omega, mem_nbrFinset.mpr hvd12.symm⟩
  have hvd3_nbr : vd3 ∈ T.neighborFinset vd2 := mem_nbrFinset.mpr hvd23
  have hch_card : ch.card + 1 = T.degree vd2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_add_one hvd3_nbr]
  have hch_isChild : ∀ v ∈ ch, hT.IsChild y vd2 v := fun v hv ↦ by
    rw [Finset.mem_erase, mem_nbrFinset] at hv
    rcases hT.adj_iff_isChild_or_isChild (o := y).mp hv.2 with hc | hc
    · exact hc
    · exact absurd (hc.unique_parent hch23) hv.1
  have hv_dist_le : ∀ v ∈ ch, ∀ z ∈ T.bridgeReachSet v vd2, T.dist v z ≤ d := fun v hv z hz ↦ by
    have hv_adj : T.Adj vd2 v := mem_nbrFinset.mp (Finset.mem_erase.mp hv).2
    have hvn : v ≠ vd3 := (Finset.mem_erase.mp hv).1
    have hz_mem : z ∈ T.bridgeReachSet vd2 vd3 :=
      (Set.ext_iff.mp (hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hvd23) z).mpr
        (Or.inr (Set.mem_biUnion ⟨hv_adj, hvn⟩ hz))
    have hdz := hbr_d1.2.2 z hz_mem
    have hbr_v := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj hv_adj)
      (T.self_mem_bridgeReachSet vd2 v) hz
    rw [SimpleGraph.dist_self, zero_add] at hbr_v
    change T.dist vd2 z ≤ d + 1 at hdz
    omega
  have hS'_ge : d + 1 ≤ Nat.card S' := by
    let f : Fin (d + 1) → S' := fun k ↦ ⟨p.getVert (d + 2 + k.val), by
      have hk_lt : d + 2 + k.val ≤ p.length := by have := k.isLt; omega
      obtain ⟨_, hdy⟩ := walk_getVert_dist_split hT.connected p hp (k := d + 2 + k.val) hk_lt
      obtain ⟨_, hd2y⟩ := walk_getVert_dist_split hT.connected p hp (k := d + 1) (by omega)
      obtain ⟨_, hd3y⟩ := walk_getVert_dist_split hT.connected p hp (k := d + 2) (by omega)
      by_contra hno
      have hm := (mem_bridgeReachSet_compl_iff hT hvd23.symm _).mpr hno
      have hbr := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj hvd23)
        hm hbr_d1.2.1
      rw [SimpleGraph.dist_comm (u := p.getVert (d + 2 + k.val)) (v := vd2)] at hbr
      change T.dist (p.getVert (d + 2 + k.val)) y = p.length - (d + 2 + k.val) at hdy
      change T.dist vd2 y = p.length - (d + 1) at hd2y
      change T.dist vd3 y = p.length - (d + 2) at hd3y
      have htri := hT.connected.dist_triangle (u := p.getVert (d + 2 + k.val)) (v := vd3) (w := y)
      omega⟩
    have hinj : Function.Injective f := fun a b hab ↦ by
      have hval := congrArg Subtype.val hab
      change p.getVert (d + 2 + a.val) = p.getVert (d + 2 + b.val) at hval
      have ha : d + 2 + a.val ≤ p.length := by have := a.isLt; omega
      have hb : d + 2 + b.val ≤ p.length := by have := b.isLt; omega
      obtain ⟨hda, _⟩ := walk_getVert_dist_split hT.connected p hp (k := d + 2 + a.val) ha
      obtain ⟨hdb, _⟩ := walk_getVert_dist_split hT.connected p hp (k := d + 2 + b.val) hb
      change T.dist x (p.getVert (d + 2 + a.val)) = d + 2 + a.val at hda
      change T.dist x (p.getVert (d + 2 + b.val)) = d + 2 + b.val at hdb
      rw [hval] at hda
      exact Fin.ext (by omega)
    rw [Nat.card_eq_fintype_card, ← Fintype.card_fin (d + 1)]
    exact Fintype.card_le_of_injective f hinj
  have hv_star : ∀ v ∈ ch, ∃ t ≥ 2,
      ∃ e_v : T.induce (T.bridgeReachSet v vd2) ≃g uniformSubdividedStar t d,
        e_v ⟨v, T.self_mem_bridgeReachSet v vd2⟩ = none := fun v hv ↦ by
    have hv_ch := hch_isChild v hv
    have hv_adj := mem_nbrFinset.mp (Finset.mem_erase.mp hv).2
    have huniq : ∀ u ∈ hT.sector y v, u ≠ v → T.degree u ≤ 2 := fun u hu hne_uv ↦ by
      rw [sector_eq_bridgeReachSet_of_isChild hT hv_ch] at hu
      rw [hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hv_adj.symm] at hu
      rcases Set.mem_insert_iff.mp hu with rfl | hmem
      · exact absurd rfl hne_uv
      · obtain ⟨c, ⟨hvc, hc_ne⟩, huc⟩ := Set.mem_iUnion₂.mp hmem
        have hdist_c : ∀ z ∈ T.bridgeReachSet c v, T.dist v z ≤ d := fun z hz ↦
          hv_dist_le v hv z ((Set.ext_iff.mp
            (hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hv_adj.symm) z).mpr
              (Or.inr (Set.mem_biUnion ⟨hvc, hc_ne⟩ hz)))
        by_contra hgt
        obtain ⟨z_star, a', b', ha1, ha', hb1, hb', hdbl⟩ :=
          exists_isDoublePathSupportVertex_of_branch_dist_le hT hvc hd hdist_c ⟨u, huc, by omega⟩
        exact hno_dbl z_star a' b' ha1 ha' hb1 (by omega) hdbl
    obtain ⟨t, ht, e_v, he_v0⟩ := structural_sector_uniformSubdividedStar hT hd hno_pd1
      hno_dbl hy_leaf (hcase1 v hv_adj (Finset.mem_erase.mp hv).1) huniq
    let tr : T.induce (T.bridgeReachSet v vd2) ≃g T.induce (hT.sector y v) :=
      { toFun := fun z ↦ ⟨z.1, (sector_eq_bridgeReachSet_of_isChild hT hv_ch).symm ▸ z.2⟩
        invFun := fun z ↦ ⟨z.1, (sector_eq_bridgeReachSet_of_isChild hT hv_ch) ▸ z.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact ⟨t, ht, tr.trans e_v, he_v0⟩
  have hcomp_card : (2 * d + 1) * ch.card + 1 ≤ (T.bridgeReachSet vd2 vd3).ncard := by
    have hsub_disj : Set.PairwiseDisjoint (ch : Set V)
        (fun v ↦ (T.bridgeReachSet v vd2).toFinset) := fun v₁ hv₁ v₂ hv₂ hne ↦ by
      rw [Function.onFun, ← Finset.disjoint_coe]
      simp only [Set.coe_toFinset]
      exact disjoint_bridgeReachSet_of_ne hT (mem_nbrFinset.mp (Finset.mem_erase.mp hv₁).2)
        (mem_nbrFinset.mp (Finset.mem_erase.mp hv₂).2) hne
    let B : Finset V := insert vd2 (ch.biUnion fun v ↦ (T.bridgeReachSet v vd2).toFinset)
    have hB_sub : (B : Set V) ⊆ T.bridgeReachSet vd2 vd3 := fun z hz ↦ by
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_biUnion] at hz
      rw [hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hvd23]
      rcases hz with rfl | ⟨v, hv, hzv⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_biUnion
          ⟨mem_nbrFinset.mp (Finset.mem_erase.mp hv).2, (Finset.mem_erase.mp hv).1⟩
          (Set.mem_toFinset.mp hzv))
    have hvd2_not : vd2 ∉ ch.biUnion fun v ↦ (T.bridgeReachSet v vd2).toFinset := by
      rw [Finset.mem_biUnion]
      rintro ⟨v, hv, hzv⟩
      exact not_mem_bridgeReachSet_right hT
        (mem_nbrFinset.mp (Finset.mem_erase.mp hv).2).symm (Set.mem_toFinset.mp hzv)
    have hsum_le : ∑ _v ∈ ch, (2 * d + 1) ≤
        ∑ v ∈ ch, (T.bridgeReachSet v vd2).toFinset.card := Finset.sum_le_sum fun v hv ↦ by
      obtain ⟨t, ht, e_v, _⟩ := hv_star v hv
      have hc := Fintype.card_congr e_v.toEquiv
      simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin,
        Finset.sum_const, Finset.card_univ, smul_eq_mul] at hc
      have hge : 2 * d + 1 ≤ t * d + 1 := by nlinarith
      simpa [Set.toFinset_card] using hge.trans_eq hc.symm
    have hB_card : (2 * d + 1) * ch.card + 1 ≤ B.card := by
      rw [Finset.card_insert_of_notMem hvd2_not, Finset.card_biUnion hsub_disj]
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using Nat.add_le_add_right hsum_le 1
    exact hB_card.trans (by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hB_sub (Set.toFinite _))
  have hsum_n := card_bridgeReachSet_compl_eq hT hvd23
  have hS'_upper : Nat.card S' + (2 * d + 1) * ch.card + 1 ≤ Fintype.card V := by
    rw [← Nat.card_coe_set_eq] at hcomp_card
    change Nat.card S' + Nat.card (T.bridgeReachSet vd2 vd3) = Fintype.card V at hsum_n
    omega
  have hdom_le : T.indepDistDomNum d ≤ T'.indepDistDomNum d + ch.card := by
    obtain ⟨D', hD', hcard'⟩ := T'.exists_isIndepDistDominatingSet_card_eq_indepDistDomNum_of_pos
      (by omega : 0 < d)
    let D : Finset V := D'.image Subtype.val ∪ ch
    have hdisj_D : Disjoint (D'.image Subtype.val) ch := by
      rw [Finset.disjoint_left]
      rintro z hz1 hz2
      rw [Finset.mem_image] at hz1
      obtain ⟨w, _, rfl⟩ := hz1
      have hw_not := (mem_bridgeReachSet_compl_iff hT hvd23 w.1).mp w.2
      have hv_mem := (Set.ext_iff.mp (hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff
        hvd23) w.1).mpr (Or.inr (Set.mem_biUnion
          ⟨mem_nbrFinset.mp (Finset.mem_erase.mp hz2).2, (Finset.mem_erase.mp hz2).1⟩
          (T.self_mem_bridgeReachSet w.1 vd2)))
      exact hw_not hv_mem
    have hind : T.IsIndepSet (D : Set V) := by
      rintro a ha b hb hne_ab hadj
      simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
        Finset.mem_coe, D] at ha hb
      have hcut := (hT.isBridge_of_adj hvd23).isBridgeCut_bridgeReachSet hvd23
      rcases ha with ⟨a', ha', rfl⟩ | ha <;> rcases hb with ⟨b', hb', rfl⟩ | hb
      · exact hD'.isIndepSet ha' hb' (fun h ↦ hne_ab (congrArg Subtype.val h)) hadj
      · have hb_mem : b ∈ T.bridgeReachSet vd2 vd3 :=
          (Set.ext_iff.mp (hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hvd23) b).mpr
            (Or.inr (Set.mem_biUnion ⟨mem_nbrFinset.mp (Finset.mem_erase.mp hb).2,
              (Finset.mem_erase.mp hb).1⟩ (T.self_mem_bridgeReachSet b vd2)))
        have ha_not : a'.1 ∉ T.bridgeReachSet vd2 vd3 :=
          (mem_bridgeReachSet_compl_iff hT hvd23 a'.1).mp a'.2
        have hb_eq := (hcut.2.2.2 hadj.symm hb_mem ha_not).1
        exact (mem_nbrFinset.mp (Finset.mem_erase.mp hb).2).ne hb_eq.symm
      · have ha_mem : a ∈ T.bridgeReachSet vd2 vd3 :=
          (Set.ext_iff.mp (hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hvd23) a).mpr
            (Or.inr (Set.mem_biUnion ⟨mem_nbrFinset.mp (Finset.mem_erase.mp ha).2,
              (Finset.mem_erase.mp ha).1⟩ (T.self_mem_bridgeReachSet a vd2)))
        have hb_not : b'.1 ∉ T.bridgeReachSet vd2 vd3 :=
          (mem_bridgeReachSet_compl_iff hT hvd23 b'.1).mp b'.2
        exact (mem_nbrFinset.mp (Finset.mem_erase.mp ha).2).ne
          (hcut.2.2.2 hadj ha_mem hb_not).1.symm
      · exact not_triangle_of_isTree hT (mem_nbrFinset.mp (Finset.mem_erase.mp ha).2)
          hadj (mem_nbrFinset.mp (Finset.mem_erase.mp hb).2)
    have hdom : T.IsDistDominatingSet d (D : Set V) := fun z ↦ by
      by_cases hz : z ∈ S'
      · obtain ⟨w, hwD, hdw⟩ := hD'.isDistDominatingSet ⟨z, hz⟩
        refine ⟨w.1, Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ hwD)), ?_⟩
        rwa [← edist_induce_eq_of_isTree hT hT' ⟨z, hz⟩ w]
      · have hz_mem := (mem_bridgeReachSet_compl_iff hT hvd23.symm z).mpr hz
        rw [hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hvd23] at hz_mem
        rcases Set.mem_insert_iff.mp hz_mem with rfl | hmem
        · refine ⟨vd1, Finset.mem_coe.mpr (Finset.mem_union_right _ hvd1_ch), ?_⟩
          exact (edist_eq_one_iff_adj.mpr hvd12.symm).le.trans (Nat.cast_le.mpr (by omega))
        · simp only [Set.mem_iUnion, Set.mem_sdiff, mem_neighborSet,
            Set.mem_singleton_iff] at hmem
          obtain ⟨v, ⟨hv_adj, hvn⟩, hzv⟩ := hmem
          have hv_ch : v ∈ ch := Finset.mem_erase.mpr ⟨hvn, mem_nbrFinset.mpr hv_adj⟩
          refine ⟨v, Finset.mem_coe.mpr (Finset.mem_union_right _ hv_ch), ?_⟩
          rw [← (hT.connected z v).coe_dist_eq_edist, SimpleGraph.dist_comm]
          exact Nat.cast_le.mpr (hv_dist_le v hv_ch z hzv)
    have hD_card : D.card ≤ T'.indepDistDomNum d + ch.card := by
      rw [Finset.card_union_of_disjoint hdisj_D, ← hcard']
      exact Nat.add_le_add_right Finset.card_image_le ch.card
    exact (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans hD_card
  have hleaf_bound : T'.leafSet.ncard + 2 * ch.card ≤ T.leafSet.ncard + 1 := by
    let tipFun (v : V) (hv : v ∈ ch) (b : Fin 2) : V :=
      let h := hv_star v hv
      let t := h.choose
      have ht : 2 ≤ t := h.choose_spec.1
      let e_v := h.choose_spec.2.choose
      (e_v.symm (some ⟨⟨b.val, by omega⟩, ⟨d - 1, by omega⟩⟩)).1
    have htip_mem : ∀ v (hv : v ∈ ch) b, tipFun v hv b ∈ T.bridgeReachSet v vd2 :=
      fun v hv b ↦ ((hv_star v hv).choose_spec.2.choose.symm _).2
    have htip_leaf : ∀ v (hv : v ∈ ch) b, tipFun v hv b ∈ T.leafFinset := fun v hv b ↦ by
      rw [mem_leafFinset, isLeaf_iff_degree_eq_one]
      let h := hv_star v hv
      let t := h.choose
      have ht : 2 ≤ t := h.choose_spec.1
      let e_v := h.choose_spec.2.choose
      have he_v0 := h.choose_spec.2.choose_spec
      let node : Option (Σ _ : Fin t, Fin d) := some ⟨⟨b.val, by omega⟩, ⟨d - 1, by omega⟩⟩
      have hne_v : (e_v.symm node).1 ≠ v := fun heq ↦ by
        have hsub : e_v.symm node = ⟨v, T.self_mem_bridgeReachSet v vd2⟩ := Subtype.ext heq
        have h1 := congrArg e_v hsub
        rw [e_v.apply_symm_apply, he_v0] at h1
        dsimp only [node] at h1
        cases h1
      have hv_adj := mem_nbrFinset.mp (Finset.mem_erase.mp hv).2
      rw [← degree_induce_bridgeReachSet_eq_of_ne hT hv_adj hne_v, ← e_v.degree_eq,
        e_v.apply_symm_apply]
      exact uniformSubdividedStar_tip_degree_eq_one hd _
    have htip_inj : ∀ v (hv : v ∈ ch), Function.Injective (tipFun v hv) := fun v hv b₁ b₂ heq ↦ by
      let h := hv_star v hv
      let e_v := h.choose_spec.2.choose
      have h1 := e_v.symm.injective (Subtype.ext heq)
      have h2 := Option.some.inj h1
      have h3 := congrArg (fun p : (Σ _ : Fin h.choose, Fin d) ↦ p.1.val) h2
      exact Fin.ext h3
    let L_ch : Finset V := ch.attach.biUnion fun ⟨v, hv⟩ ↦ Finset.univ.image (tipFun v hv)
    have hLch_sub : L_ch ⊆ T.leafFinset := by
      intro z hz
      rw [Finset.mem_biUnion] at hz
      obtain ⟨⟨v, hv⟩, _, hz⟩ := hz
      rw [Finset.mem_image] at hz
      obtain ⟨b, _, rfl⟩ := hz
      exact htip_leaf v hv b
    have hLch_card : L_ch.card = 2 * ch.card := by
      rw [Finset.card_biUnion]
      · simp only [Finset.card_image_of_injective _ (htip_inj _ _), Finset.card_univ,
          Fintype.card_fin, Finset.sum_const, Finset.card_attach, smul_eq_mul]
        ring
      · rintro ⟨v₁, hv₁⟩ _ ⟨v₂, hv₂⟩ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro z hz₁ hz₂
        rw [Finset.mem_image] at hz₁ hz₂
        obtain ⟨b₁, _, rfl⟩ := hz₁
        obtain ⟨b₂, _, heq⟩ := hz₂
        have hdisj := disjoint_bridgeReachSet_of_ne hT
          (mem_nbrFinset.mp (Finset.mem_erase.mp hv₁).2)
          (mem_nbrFinset.mp (Finset.mem_erase.mp hv₂).2) (fun h ↦ hne (Subtype.ext h))
        exact Set.disjoint_left.mp hdisj (htip_mem v₁ hv₁ b₁) (heq ▸ htip_mem v₂ hv₂ b₂)
    let L_S' : Finset V := (T'.leafFinset.erase ⟨vd3, T.self_mem_bridgeReachSet vd3 vd2⟩).image
      Subtype.val
    have hLS'_sub : L_S' ⊆ T.leafFinset := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rw [Finset.mem_erase, mem_leafFinset, isLeaf_iff_degree_eq_one] at hw
      rw [mem_leafFinset, isLeaf_iff_degree_eq_one,
        ← degree_induce_bridgeReachSet_eq_of_ne hT hvd23 (fun h ↦ hw.1 (Subtype.ext h))]
      exact hw.2
    have hdisj_L : Disjoint L_S' L_ch := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [Finset.mem_image] at hz1
      obtain ⟨w, _, rfl⟩ := hz1
      rw [Finset.mem_biUnion] at hz2
      obtain ⟨⟨v, hv⟩, _, hzv⟩ := hz2
      rw [Finset.mem_image] at hzv
      obtain ⟨b, _, heq⟩ := hzv
      have hvw_mem := heq ▸ htip_mem v hv b
      have hw_not : w.1 ∉ T.bridgeReachSet vd2 vd3 :=
        (mem_bridgeReachSet_compl_iff hT hvd23 w.1).mp w.2
      have hw_in : w.1 ∈ T.bridgeReachSet vd2 vd3 :=
        (Set.ext_iff.mp (hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hvd23) w.1).mpr
          (Or.inr (Set.mem_biUnion ⟨mem_nbrFinset.mp (Finset.mem_erase.mp hv).2,
            (Finset.mem_erase.mp hv).1⟩ hvw_mem))
      exact hw_not hw_in
    have hsum_leaf : L_S'.card + L_ch.card ≤ T.leafFinset.card := by
      rw [← Finset.card_union_of_disjoint hdisj_L]
      exact Finset.card_le_card (Finset.union_subset hLS'_sub hLch_sub)
    have hLS'_card : L_S'.card =
        (T'.leafFinset.erase ⟨vd3, T.self_mem_bridgeReachSet vd3 vd2⟩).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hT'_le : T'.leafFinset.card ≤ L_S'.card + 1 := by
      rw [hLS'_card]
      by_cases hm : (⟨vd3, T.self_mem_bridgeReachSet vd3 vd2⟩ : S') ∈ T'.leafFinset
      · rw [Finset.card_erase_add_one hm]
      · rw [Finset.erase_eq_of_notMem hm]; omega
    rw [← T.card_leafFinset_eq_ncard_leafSet, ← T'.card_leafFinset_eq_ncard_leafSet]
    omega
  have hch_eq : ch.card = T.degree vd2 - 1 := by omega
  have hdeg_ge2 : 2 ≤ T.degree vd2 := by
    have := Finset.card_pos.mpr ⟨vd1, hvd1_ch⟩
    omega
  rw [hch_eq] at hS'_upper hdom_le hleaf_bound
  exact ⟨hT', hS'_ge, hS'_upper, hdom_le, hleaf_bound, hdeg_ge2⟩

/-- **Case 2.1 reduction**: when `vd2 := p.getVert (d + 1)` has a leaf neighbor `x`, deleting `x`
yields a tree `T'` with `|V(T')| + 1 = n`, `γ_d^1(T) ≤ γ_d^1(T')`, and `ℓ(T') + 1 ≤ ℓ(T)`. -/
lemma case21_diam_reduction {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    {x y : V} (p : T.Walk x y) (hp : p.length = T.dist x y) (hps : p.length = T.diam)
    (hs_ge : 2 * d + 2 ≤ T.diam)
    (hno_pd1 : ∀ w, ¬ IsPathSupportVertex T (d + 1) w)
    (hno_dbl : ∀ z a b, 1 ≤ a → a ≤ d - 1 → 1 ≤ b → b ≤ d → ¬ IsDoublePathSupportVertex T a b z)
    {z_leaf : V} (hz_adj : T.Adj (p.getVert (d + 1)) z_leaf)
    (hz_deg : T.degree z_leaf = 1) :
    let vd2 := p.getVert (d + 1)
    let S' := T.bridgeReachSet vd2 z_leaf
    let T' := T.induce S'
    T'.IsTree ∧ Nat.card S' + 1 = Fintype.card V ∧ 2 * d + 2 ≤ Nat.card S' ∧
      T.indepDistDomNum d ≤ T'.indepDistDomNum d ∧
      T'.leafSet.ncard + 1 ≤ T.leafSet.ncard := by
  classical
  let vd1 := p.getVert d
  let vd2 := p.getVert (d + 1)
  let vd3 := p.getVert (d + 2)
  have hvd12 : T.Adj vd1 vd2 := p.adj_getVert_succ (by omega)
  have hvd23 : T.Adj vd2 vd3 := p.adj_getVert_succ (by omega)
  have hch12 : hT.IsChild y vd2 vd1 := diam_path_isChild_succ hT p hp hps (k := d) (by omega)
  have hstr := structural_tree_lemma hT hd rfl (by omega) p hp hps hno_pd1 hno_dbl
  have hdeg_vd1 : 3 ≤ T.degree vd1 := hstr.2.1.1
  have hz_leaf : T.IsLeaf z_leaf := isLeaf_iff_degree_eq_one.mpr hz_deg
  have hbr_x : T.bridgeReachSet z_leaf vd2 = {z_leaf} := Set.ext fun z ↦ by
    refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ T.self_mem_bridgeReachSet z_leaf vd2⟩
    obtain ⟨q, hq⟩ := reachable_deleteEdges_iff_exists_walk.mp (mem_bridgeReachSet.mp hz)
    cases q with
    | nil => rfl
    | @cons _ w _ hadj _ =>
        obtain rfl : w = vd2 := hz_leaf.eq_of_adj hadj hz_adj.symm
        exact False.elim (hq (by simp))
  let S' := T.bridgeReachSet vd2 z_leaf
  have : Fintype S' := Fintype.ofFinite S'
  let T' := T.induce S'
  have hT' : T'.IsTree := hT.isTree_induce_bridgeReachSet vd2 z_leaf
  have hsum := card_bridgeReachSet_compl_eq hT hz_adj.symm
  have hnc_x : (T.bridgeReachSet z_leaf vd2).ncard = 1 := by rw [hbr_x, Set.ncard_singleton]
  have hcard_S' : Nat.card S' + 1 = Fintype.card V := by
    rw [← Nat.card_coe_set_eq] at hnc_x
    change Nat.card S' + Nat.card (T.bridgeReachSet z_leaf vd2) = Fintype.card V at hsum
    omega
  have hS'_ge : 2 * d + 2 ≤ Nat.card S' := by
    have hdiam_le : 2 * d + 3 ≤ Fintype.card V := by
      have : Nonempty V := hT.connected.nonempty
      obtain ⟨u₀, v₀, huv₀⟩ := T.exists_dist_eq_diam
      obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist u₀ v₀
      set qp := q.bypass
      have hqp : qp.IsPath := q.bypass_isPath
      have hlen : qp.length = T.diam := by
        have h1 : qp.length ≤ q.length := q.length_bypass_le_length
        have h2 := T.dist_le qp
        exact le_antisymm (h1.trans (hq.trans huv₀).le) (huv₀ ▸ h2)
      have hsup := qp.length_support
      have hcard_le := hqp.support_nodup.length_le_card
      omega
    omega
  have hne_vd1 : z_leaf ≠ vd1 := fun h ↦ by have := h ▸ hz_deg; omega
  have hne_vd3 : z_leaf ≠ vd3 := fun h ↦ by
    have hvd3_ch : vd2 ∈ T.neighborFinset vd3 := mem_nbrFinset.mpr hvd23.symm
    have hvd4_ch : p.getVert (d + 3) ∈ T.neighborFinset vd3 :=
      mem_nbrFinset.mpr (p.adj_getVert_succ (by omega))
    obtain ⟨hd2, _⟩ := walk_getVert_dist_split hT.connected p hp (k := d + 1) (by omega)
    obtain ⟨hd4, _⟩ := walk_getVert_dist_split hT.connected p hp (k := d + 3) (by omega)
    change T.dist x vd2 = d + 1 at hd2
    change T.dist x (p.getVert (d + 3)) = d + 3 at hd4
    have hne : vd2 ≠ p.getVert (d + 3) := fun heq ↦ by rw [heq] at hd2; omega
    have h2 : 2 ≤ (T.neighborFinset vd3).card :=
      Finset.one_lt_card.mpr ⟨_, hvd3_ch, _, hvd4_ch, hne⟩
    rw [SimpleGraph.card_neighborFinset_eq_degree, ← h] at h2
    omega
  have hvd1_S' : vd1 ∈ S' := (mem_bridgeReachSet_compl_iff hT hz_adj.symm vd1).mpr
    (by rw [hbr_x]; exact hne_vd1.symm)
  have hvd3_S' : vd3 ∈ S' := (mem_bridgeReachSet_compl_iff hT hz_adj.symm vd3).mpr
    (by rw [hbr_x]; exact hne_vd3.symm)
  have hvd13_ne : vd1 ≠ vd3 := fun h ↦ by
    obtain ⟨h1, _⟩ := walk_getVert_dist_split hT.connected p hp (k := d) (by omega)
    obtain ⟨h3, _⟩ := walk_getVert_dist_split hT.connected p hp (k := d + 2) (by omega)
    change T.dist x vd1 = d at h1; change T.dist x vd3 = d + 2 at h3
    rw [h] at h1; omega
  have hdom_le : T.indepDistDomNum d ≤ T'.indepDistDomNum d := by
    obtain ⟨D', hD', hcard'⟩ := T'.exists_isIndepDistDominatingSet_card_eq_indepDistDomNum_of_pos
      (by omega : 0 < d)
    rw [← hcard']
    by_cases hvd2_in : (⟨vd2, T.self_mem_bridgeReachSet vd2 z_leaf⟩ : S') ∈ D'
    · let D : Finset V := D'.image Subtype.val
      have hind : T.IsIndepSet (D : Set V) := by
        rintro a ha b hb hne_ab hadj
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, D] at ha hb
        obtain ⟨a', ha', rfl⟩ := ha; obtain ⟨b', hb', rfl⟩ := hb
        exact hD'.isIndepSet ha' hb' (fun h ↦ hne_ab (congrArg Subtype.val h)) hadj
      have hdom : T.IsDistDominatingSet d (D : Set V) := fun z ↦ by
        by_cases hzx : z = z_leaf
        · rw [hzx]
          refine ⟨vd2, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hvd2_in), ?_⟩
          exact (edist_eq_one_iff_adj.mpr hz_adj.symm).le.trans (Nat.cast_le.mpr (by omega))
        · have hzS : z ∈ S' := (mem_bridgeReachSet_compl_iff hT hz_adj.symm z).mpr
            (by rw [hbr_x]; exact hzx)
          obtain ⟨w, hwD, hdw⟩ := hD'.isDistDominatingSet ⟨z, hzS⟩
          refine ⟨w.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hwD), ?_⟩
          rwa [← edist_induce_eq_of_isTree hT hT' ⟨z, hzS⟩ w]
      exact (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans
        Finset.card_image_le
    · obtain ⟨t₁, ht₁, ⟨e₁, he₁0⟩⟩ := structural_diam_sector_star hT hd rfl (by omega) hno_pd1
        hno_dbl p hp hps
      have hsec_eq : hT.sector y vd1 = T.bridgeReachSet vd1 vd2 :=
        sector_eq_bridgeReachSet_of_isChild hT hch12
      let tr : T.induce (T.bridgeReachSet vd1 vd2) ≃g T.induce (hT.sector y vd1) :=
        ⟨⟨fun z ↦ ⟨z.1, hsec_eq.symm ▸ z.2⟩, fun z ↦ ⟨z.1, hsec_eq ▸ z.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
      let e₁' : T.induce (T.bridgeReachSet vd1 vd2) ≃g uniformSubdividedStar t₁ d :=
        tr.trans e₁
      have he₁'0 : e₁' ⟨vd1, T.self_mem_bridgeReachSet vd1 vd2⟩ = none := he₁0
      have hsub_S' : T.bridgeReachSet vd1 vd2 ⊆ S' := fun z hz ↦ by
        have hzx : z ≠ z_leaf := fun hzeq ↦ by
          have hdisj := disjoint_bridgeReachSet_of_ne hT hvd12.symm hz_adj hne_vd1.symm
          exact Set.disjoint_left.mp hdisj (hzeq ▸ hz) (T.self_mem_bridgeReachSet z_leaf vd2)
        exact (mem_bridgeReachSet_compl_iff hT hz_adj.symm z).mpr (by rw [hbr_x]; exact hzx)
      have hB1_dist : ∀ z ∈ T.bridgeReachSet vd1 vd2, T.dist vd1 z ≤ d := fun z hz ↦ by
        have hS1 := hT.isTree_induce_bridgeReachSet vd1 vd2
        rw [← dist_induce_eq_of_isTree hT hS1 ⟨vd1, T.self_mem_bridgeReachSet vd1 vd2⟩ ⟨z, hz⟩,
          ← e₁'.dist_eq, he₁'0]
        exact uniformSubdividedStar_dist_none_le _
      have hhit : ∃ w ∈ D', w.1 ∈ T.bridgeReachSet vd1 vd2 := by
        let z_tip : T.bridgeReachSet vd1 vd2 := e₁'.symm (some ⟨⟨0, by omega⟩, ⟨d - 1, by omega⟩⟩)
        obtain ⟨w, hwD, hdw⟩ := hD'.isDistDominatingSet ⟨z_tip.1, hsub_S' z_tip.2⟩
        by_contra hno_hit
        push Not at hno_hit
        have hw_no : w.1 ∉ T.bridgeReachSet vd1 vd2 := hno_hit w hwD
        have hw_comp := (mem_bridgeReachSet_compl_iff hT hvd12 w.1).mpr hw_no
        have hbr_w := hT.connected.dist_eq_add_one_add_of_isBridge
          (hT.isBridge_of_adj hvd12.symm) hw_comp z_tip.2
        have hw_ne_vd2 : w.1 ≠ vd2 := fun h ↦
          hvd2_in ((Subtype.ext h : w = ⟨vd2, T.self_mem_bridgeReachSet vd2 z_leaf⟩) ▸ hwD)
        have hdw_ge1 : 1 ≤ T.dist w.1 vd2 := by
          by_contra hlt
          exact hw_ne_vd2 (hT.connected.dist_eq_zero_iff.mp (by omega))
        have hd_tip : T.dist vd1 z_tip.1 = d := by
          have hS1 := hT.isTree_induce_bridgeReachSet vd1 vd2
          rw [← dist_induce_eq_of_isTree hT hS1 ⟨vd1, T.self_mem_bridgeReachSet vd1 vd2⟩ z_tip,
            ← e₁'.dist_eq, he₁'0, e₁'.apply_symm_apply, uniformSubdividedStar_dist_none_some]
          dsimp; omega
        have hdw_dist : T.dist w.1 z_tip.1 ≤ d := by
          rw [← dist_induce_eq_of_isTree hT hT' w ⟨z_tip.1, hsub_S' z_tip.2⟩]
          rw [SimpleGraph.edist_comm] at hdw
          rw [← (hT'.connected w ⟨z_tip.1, hsub_S' z_tip.2⟩).coe_dist_eq_edist] at hdw
          exact Nat.cast_le.mp hdw
        omega
      let D₀ : Finset S' := D'.filter fun z ↦ z.1 ∉ T.bridgeReachSet vd1 vd2
      let D : Finset V := insert vd1 (D₀.image Subtype.val)
      have hcard_D : D.card ≤ D'.card := by
        obtain ⟨w₀, hw₀D, hw₀B⟩ := hhit
        have hss : D₀ ⊂ D' := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
          fun heq ↦ by have h : w₀ ∈ D₀ := by rw [heq]; exact hw₀D
                       exact (Finset.mem_filter.mp h).2 hw₀B⟩
        calc D.card ≤ (D₀.image Subtype.val).card + 1 := Finset.card_insert_le _ _
          _ ≤ D₀.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ D'.card := Finset.card_lt_card hss
      have hind : T.IsIndepSet (D : Set V) := by
        rintro a ha b hb hne_ab hadj
        simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_filter, Set.mem_insert_iff,
          Set.mem_image, Set.mem_ofPred_eq, D, D₀] at ha hb
        have hcut := (hT.isBridge_of_adj hvd12).isBridgeCut_bridgeReachSet hvd12
        rcases ha with ha_eq | ⟨a', ⟨ha', ha'_no⟩, ha_eq⟩ <;>
          rcases hb with hb_eq | ⟨b', ⟨hb', hb'_no⟩, hb_eq⟩
        · exact hne_ab (ha_eq.trans hb_eq.symm)
        · rw [ha_eq, ← hb_eq] at hadj
          exact hvd2_in ((Subtype.ext (hcut.2.2.2 hadj (T.self_mem_bridgeReachSet vd1 vd2)
            hb'_no).2 : b' = ⟨vd2, T.self_mem_bridgeReachSet vd2 z_leaf⟩) ▸ hb')
        · rw [← ha_eq, hb_eq] at hadj
          exact hvd2_in ((Subtype.ext (hcut.2.2.2 hadj.symm (T.self_mem_bridgeReachSet vd1 vd2)
            ha'_no).2 : a' = ⟨vd2, T.self_mem_bridgeReachSet vd2 z_leaf⟩) ▸ ha')
        · rw [← ha_eq, ← hb_eq] at hadj hne_ab
          exact hD'.isIndepSet ha' hb' (fun h ↦ hne_ab (congrArg Subtype.val h)) hadj
      have hdom : T.IsDistDominatingSet d (D : Set V) := fun z ↦ by
        by_cases hzx : z = z_leaf
        · rw [hzx]
          refine ⟨vd1, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
          have htri : T.edist z_leaf vd1 ≤ T.edist z_leaf vd2 + T.edist vd2 vd1 := T.edist_triangle
          have h1 : T.edist z_leaf vd2 ≤ 1 := (edist_eq_one_iff_adj.mpr hz_adj.symm).le
          have h2 : T.edist vd2 vd1 ≤ 1 := (edist_eq_one_iff_adj.mpr hvd12.symm).le
          exact htri.trans ((add_le_add h1 h2).trans (by norm_cast))
        · have hzS : z ∈ S' := (mem_bridgeReachSet_compl_iff hT hz_adj.symm z).mpr
            (by rw [hbr_x]; exact hzx)
          by_cases hzB : z ∈ T.bridgeReachSet vd1 vd2
          · refine ⟨vd1, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
            rw [← (hT.connected z vd1).coe_dist_eq_edist, SimpleGraph.dist_comm]
            exact Nat.cast_le.mpr (hB1_dist z hzB)
          · obtain ⟨w, hwD, hdw⟩ := hD'.isDistDominatingSet ⟨z, hzS⟩
            by_cases hwB : w.1 ∈ T.bridgeReachSet vd1 vd2
            · refine ⟨vd1, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
              have hzw : T.dist z w.1 ≤ d := by
                rw [← dist_induce_eq_of_isTree hT hT' ⟨z, hzS⟩ w,
                  ← (hT'.connected ⟨z, hzS⟩ w).coe_dist_eq_edist] at *
                exact Nat.cast_le.mp hdw
              have hz_comp := (mem_bridgeReachSet_compl_iff hT hvd12 z).mpr hzB
              have hbr_zw := hT.connected.dist_eq_add_one_add_of_isBridge
                (hT.isBridge_of_adj hvd12.symm) hz_comp hwB
              have htri := hT.connected.dist_triangle (u := z) (v := vd2) (w := vd1)
              rw [dist_eq_one_iff_adj.mpr hvd12.symm] at htri
              rw [← (hT.connected z vd1).coe_dist_eq_edist]
              exact Nat.cast_le.mpr (by omega)
            · refine ⟨w.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hwD, hwB⟩))), ?_⟩
              rwa [← edist_induce_eq_of_isTree hT hT' ⟨z, hzS⟩ w]
      exact (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans hcard_D
  have hleaf_bound : T'.leafSet.ncard + 1 ≤ T.leafSet.ncard := by
    have hvd2_not_leaf : (⟨vd2, T.self_mem_bridgeReachSet vd2 z_leaf⟩ : S') ∉ T'.leafFinset := by
      intro hmem
      rw [mem_leafFinset, isLeaf_iff_degree_eq_one] at hmem
      have h2 : 2 ≤ (T'.neighborFinset ⟨vd2, T.self_mem_bridgeReachSet vd2 z_leaf⟩).card :=
        Finset.one_lt_card.mpr ⟨⟨vd1, hvd1_S'⟩, mem_nbrFinset.mpr hvd12.symm,
          ⟨vd3, hvd3_S'⟩, mem_nbrFinset.mpr hvd23, fun h ↦ hvd13_ne (congrArg Subtype.val h)⟩
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
      omega
    have hsub : T'.leafFinset.image Subtype.val ⊆ T.leafFinset.erase z_leaf := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      have hne_z : w.1 ≠ z_leaf := fun heq ↦ by
        have hw' : w.1 ∈ T.bridgeReachSet vd2 z_leaf := w.2
        rw [heq] at hw'
        exact not_mem_bridgeReachSet_right hT hz_adj hw'
      have hne_vd2 : w.1 ≠ vd2 := fun heq ↦
        hvd2_not_leaf ((Subtype.ext heq : w = ⟨vd2, T.self_mem_bridgeReachSet vd2 z_leaf⟩) ▸ hw)
      rw [mem_leafFinset, isLeaf_iff_degree_eq_one] at hw
      rw [Finset.mem_erase, mem_leafFinset, isLeaf_iff_degree_eq_one,
        ← degree_induce_bridgeReachSet_eq_of_ne hT hz_adj.symm hne_vd2]
      exact ⟨hne_z, hw⟩
    have hcard_le : (T'.leafFinset.image Subtype.val).card ≤ (T.leafFinset.erase z_leaf).card :=
      Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_erase_of_mem (mem_leafFinset.mpr hz_leaf)] at hcard_le
    rw [← T.card_leafFinset_eq_ncard_leafSet, ← T'.card_leafFinset_eq_ncard_leafSet]
    have hpos : 1 ≤ T.leafFinset.card := Finset.card_pos.mpr ⟨z_leaf, mem_leafFinset.mpr hz_leaf⟩
    omega
  exact ⟨hT', hcard_S', hS'_ge, hdom_le, hleaf_bound⟩

end DiameterReductions

end Papers.arxiv_2508_12804
