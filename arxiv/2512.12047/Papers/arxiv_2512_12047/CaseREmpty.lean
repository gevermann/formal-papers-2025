module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Martín Matamala and Luciano
Villarroel-Sepúlveda, "Chen-Chvátal Conjecture for Graphs of Diameter 3",
arXiv:2512.12047 (v1), https://arxiv.org/abs/2512.12047v1. Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2512_12047.CaseREmptySetup

/-!
# Section 4, Part II: Claims 4.1.7--4.1.11 and Proposition 4.1 ($R = \emptyset$)

This module completes Section 4 (`main.tex:594-650`) of `arXiv:2512.12047v1`, proving
Claims 4.1.7--4.1.11 and Proposition 4.1: when $G$ has diameter 3,
$\ell(G) < |V|$, and $R = \emptyset$, $G$ is isomorphic to $M'_6$ or $M'_8$.

## Main declarations

* `claim_r_empty_pairSetA_nonempty_iff`: Claim 4.1.7.
* `claim_r_empty_pairSetA_nonempty_imp`: Claim 4.1.8.
* `claim_r_empty_pairSetA_eq_empty`: Claim 4.1.9 ($A(x, w) = \emptyset$).
* `claim_r_empty_pairSetD_eq_empty`: Claim 4.1.10 ($D(x, w) = \emptyset$).
* `claim_r_empty_pairSetB_isClique`: Claim 4.1.11 ($G[B(w, x)]$ is a clique).
* `prop_r_empty`: Proposition 4.1.
-/

namespace Papers.arxiv_2512_12047

open SimpleGraph

public section

section CaseREmpty

variable {V : Type*} {G : SimpleGraph V}

/-- Every $u \in A(x, w)$ has a neighbor $v \in N(w) \cap N(u)$ lying in $A(w, x)$. -/
lemma exists_neighbor_mem_pairSetA [Finite V] (hdiam : G.diam = 3) {x w u : V}
    (hd : G.dist x w = 3) (hu : u ∈ pairSetA G x w) :
    ∃ v ∈ pairSetA G w x, G.Adj w v ∧ G.Adj v u := by
  have hconn := connected_of_diam_eq_three hdiam
  obtain ⟨⟨hdwu, hux⟩, hnot_l2⟩ := hu
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist w u
  have hlen2 : q.length = 2 := hq.trans hdwu
  obtain ⟨v, hadj_wv, hadj_vu⟩ : ∃ v, G.Adj w v ∧ G.Adj v u := by
    cases q with
    | nil => simp at hlen2
    | @cons _ v _ hadj1 q1 =>
      cases q1 with
      | nil => simp at hlen2
      | @cons _ _ _ hadj2 q2 =>
        cases q2 with
        | nil => exact ⟨v, hadj1, hadj2⟩
        | cons _ _ =>
          simp only [Walk.length_cons] at hlen2
          omega
  have hv2 : v ∈ distSet G x 2 := by
    have hle2 := dist_le
      (Walk.cons ((G.mem_neighborSet _ _).mp hux) (Walk.cons hadj_vu.symm Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hle2
    have htri : G.dist x w ≤ G.dist x v + G.dist v w := hconn.dist_triangle
    have d1 : G.dist v w = 1 := dist_eq_one_iff_adj.mpr hadj_wv.symm
    rw [mem_distSet_iff]
    omega
  obtain ⟨-, hN2_eq, -, -, -, -⟩ := pairSet_partitions (G := G) hdiam hd
  have hm : v ∈ distSet G x 2 := hv2
  rw [hN2_eq] at hm
  rcases hm with (hvA | hvB) | hvD
  · exact ⟨v, hvA, hadj_wv, hadj_vu⟩
  · exfalso
    obtain ⟨-, -, hedge_xw⟩ := claim_r_empty_pairMapF_bijOn hdiam hd
    obtain ⟨u₀, hu₀B, rfl, _⟩ :=
      (hedge_xw v hvB u (Or.inl ⟨⟨hdwu, hux⟩, hnot_l2⟩)).mp hadj_vu
    exact hnot_l2 hu₀B.2
  · exact False.elim (hvD.2 hadj_wv)

/-- If $G$ has diameter 3 and $d(x, w) = 3$, then
$A(x, w) \neq \emptyset \iff A(w, x) \neq \emptyset$. -/
theorem claim_r_empty_pairSetA_nonempty_iff [Finite V] (hdiam : G.diam = 3) {x w : V}
    (hd : G.dist x w = 3) :
    (pairSetA G x w).Nonempty ↔ (pairSetA G w x).Nonempty := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨v, hvA, -⟩ := exists_neighbor_mem_pairSetA hdiam hd hu
    exact ⟨v, hvA⟩
  · rintro ⟨v, hv⟩
    obtain ⟨u, huA, -⟩ := exists_neighbor_mem_pairSetA hdiam (SimpleGraph.dist_comm.trans hd) hv
    exact ⟨u, huA⟩

/-- Under `G.diam = 3`, $\ell(G) < |V|$, $R = \emptyset$, and $d(x, w) = 3$, we have
$|A(x, w)| + |D(x, w)| + |D'(x, w)| \le 1$. -/
lemma pairSet_ADDPrime_ncard_le_one [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) (hR : setR G = ∅) {x w : V}
    (hd : G.dist x w = 3) :
    (pairSetA G x w).ncard + (pairSetD G x w).ncard + (pairSetDPrime G x w).ncard ≤ 1 := by
  obtain ⟨uStar, huStar⟩ := claim_r_empty_pairSetB_nonempty hdiam hlt hR hd
  obtain ⟨-, hS7_sub, -, -, hS7_card⟩ := claim_r_empty_seven_disjoint hdiam hR hd huStar
  have hle := Set.ncard_le_ncard hS7_sub
  change _ ≤ lineCount G at hle
  omega

/-- If $G$ has diameter 3, $\ell(G) < |V|$, $R = \emptyset$, $d(x, w) = 3$, and
$A(x, w) \neq \emptyset$, then $|A(x, w)| = 1$ and $C(x, w) = \emptyset$. -/
theorem claim_r_empty_pairSetA_nonempty_imp [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) (hR : setR G = ∅) {x w : V}
    (hd : G.dist x w = 3) (hA : (pairSetA G x w).Nonempty) :
    (pairSetA G x w).ncard = 1 ∧ pairSetC G x w = ∅ := by
  classical
  have hconn := connected_of_diam_eq_three hdiam
  have hA_pos : 1 ≤ (pairSetA G x w).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hA
  have hsum_le1 := pairSet_ADDPrime_ncard_le_one hdiam hlt hR hd
  have hA_eq1 : (pairSetA G x w).ncard = 1 := by omega
  have hD_zero : (pairSetD G x w).ncard = 0 := by omega
  have hDP_zero : (pairSetDPrime G x w).ncard = 0 := by omega
  have hD_emp : pairSetD G x w = ∅ := by rwa [Set.ncard_eq_zero] at hD_zero
  have hDP_emp : pairSetDPrime G x w = ∅ := by rwa [Set.ncard_eq_zero] at hDP_zero
  refine ⟨hA_eq1, ?_⟩
  by_contra hC_ne
  obtain ⟨u, huC⟩ := Set.nonempty_iff_ne_empty.mpr hC_ne
  obtain ⟨uStar, huStar⟩ := claim_r_empty_pairSetB_nonempty hdiam hlt hR hd
  let vStar := pairMapF G x w uStar
  obtain ⟨hvStar2, hvs_line⟩ := pairMapF_spec huStar
  obtain ⟨⟨hvStar_B, -⟩, hsub_vs2⟩ :=
    claim_r_empty_pairSetB_props hdiam hd huStar hvStar2 hvs_line
  obtain ⟨-, hS7_sub, _, _, hS7_card⟩ := claim_r_empty_seven_disjoint hdiam hR hd huStar
  have hS7_all :
      linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesPairA G x w ∪
        linesPairC G x w ∪ linesPairB G x w uStar = graphLines G := by
    have hlD_emp : linesPairD G x w = ∅ := by simp [linesPairD_def, hD_emp]
    have hlDP_emp : linesPairDPrime G x w = ∅ := by simp [linesPairDPrime_def, hDP_emp]
    have h7 :
        linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesPairA G x w ∪
          linesPairC G x w ∪ linesPairD G x w ∪ linesPairDPrime G x w ∪
          linesPairB G x w uStar = graphLines G := by
      refine Set.eq_of_subset_of_ncard_le hS7_sub ?_
      change lineCount G ≤ _
      omega
    simpa [hlD_emp, hlDP_emp] using h7
  obtain ⟨-, no_BC_wx, no_BC_cross, no_B_DP⟩ := claim_r_empty_no_edges_B_C_DPrime hdiam hd
  have hnot_vsu : ¬ G.Adj vStar u := no_BC_cross vStar hvStar_B u huC
  have hv_ne_u : vStar ≠ u := by
    intro h
    have d2 : G.dist x vStar = 2 := hvStar2
    have d1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr huC.2
    rw [h] at d2
    omega
  have hge2 := hconn.one_lt_dist_of_ne_of_not_adj hv_ne_u hnot_vsu
  have hle3 := dist_le_three_of_diam_eq_three hdiam vStar u
  let l := line G vStar u
  have hl_not_B : l ∉ linesPairB G x w uStar := by
    rintro ⟨u', hu'_diff, hu'_eq⟩
    dsimp only at hu'_eq
    have hd_vsu' : G.dist vStar u' = 2 := hsub_vs2 hu'_diff
    rcases (by omega : G.dist vStar u = 2 ∨ G.dist vStar u = 3) with hd2 | hd3
    · have hu_eq : u' = u := injOn_line_distSet hdiam vStar (Or.inl rfl) hd_vsu' hd2 hu'_eq
      have hd_wu' : G.dist w u' = 2 := by
        rcases hu'_diff.1 with ha | hb
        · exact ha.1.1
        · exact hb.1.1
      have d3 : G.dist w u = 3 := huC.1
      rw [hu_eq] at hd_wu'
      omega
    · exact Set.disjoint_left.mp (disjoint_linesAtDist_of_setR_eq_empty hR vStar)
        ⟨u', hd_vsu', hu'_eq⟩ ⟨u, hd3, rfl⟩
  have hl_in_all : l ∈ graphLines G := line_mem_graphLines hv_ne_u
  rw [← hS7_all] at hl_in_all
  rcases (by omega : G.dist vStar u = 3 ∨ G.dist vStar u = 2) with hd3 | hd2
  · have hl_disj_N3 : ∀ w' ∈ distSet G x 3, w' ∉ l := by
      intro w' hw'3 hw'_in
      dsimp only [l] at hw'_in
      rw [line_eq_of_dist_eq_three hdiam hd3] at hw'_in
      rcases hw'_in with (heq | heq) | hbet
      · have d2 : G.dist x vStar = 2 := hvStar2
        have d3 : G.dist x w' = 3 := hw'3
        rw [← heq] at d2
        omega
      · have d1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr huC.2
        have d3 : G.dist x w' = 3 := hw'3
        rw [← Set.mem_singleton_iff.mp heq] at d1
        omega
      · have hsum := hbet.2.2.2
        have hpos_vw : 0 < G.dist vStar w' := hconn.pos_dist_of_ne hbet.2.1
        have htri : G.dist x w' ≤ G.dist x u + G.dist u w' := hconn.dist_triangle
        have d1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr huC.2
        have d3 : G.dist x w' = 3 := hw'3
        have dc : G.dist u w' = G.dist w' u := SimpleGraph.dist_comm
        have hadj_vw' : G.Adj vStar w' := dist_eq_one_iff_adj.mp (by omega)
        have hd_w'u : G.dist w' u = 2 := by omega
        obtain ⟨-, -, hN3_eq, -, -, -⟩ := pairSet_partitions hdiam hd
        have hm : w' ∈ distSet G x 3 := hw'3
        rw [hN3_eq] at hm
        rcases hm with (rfl | hw'C) | hw'DP
        · have d3w : G.dist w' u = 3 := huC.1
          omega
        · exact no_BC_wx vStar hvStar_B w' hw'C hadj_vw'
        · exact no_B_DP vStar hvStar_B w' hw'DP hadj_vw'
    rcases hl_in_all with ((((hl2 | hl3) | hlA) | hlC) | hlB)
    · rcases hl2 with ⟨v₀, hv₀2, hv₀_eq⟩
      dsimp only at hv₀_eq
      have hv_inter : vStar ∈ line G x v₀ ∩ distSet G x 2 :=
        ⟨hv₀_eq ▸ left_mem_line vStar u, hvStar2⟩
      rw [line_inter_distSet_eq_singleton hdiam (Or.inl rfl) hv₀2] at hv_inter
      subst hv_inter
      exact hl_disj_N3 w hd (hv₀_eq.symm ▸ hvs_line ▸ left_mem_line w uStar)
    · rcases hl3 with ⟨w', hw'3, hw'_eq⟩
      dsimp only at hw'_eq
      exact hl_disj_N3 w' hw'3 (hw'_eq ▸ right_mem_line x w')
    · rcases hlA with ⟨u', _, hu'_eq⟩
      dsimp only at hu'_eq
      exact hl_disj_N3 w hd (hu'_eq ▸ left_mem_line w u')
    · rcases hlC with ⟨u', _, hu'_eq⟩
      dsimp only at hu'_eq
      exact hl_disj_N3 w hd (hu'_eq ▸ left_mem_line w u')
    · exact hl_not_B hlB
  · have hx_not_l : x ∉ l := by
      rw [mem_line_iff_dist hv_ne_u]
      have d1 : G.dist x vStar = 2 := hvStar2
      have d2 : G.dist vStar x = 2 := SimpleGraph.dist_comm.trans d1
      have d3 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr huC.2
      have d4 : G.dist u x = 1 := SimpleGraph.dist_comm.trans d3
      have d5 : G.dist u vStar = 2 := SimpleGraph.dist_comm.trans hd2
      omega
    obtain ⟨hlA_mem, -, -, -, -, -⟩ := linesPair_ACDDPrime_props hdiam hR hd
    rcases hl_in_all with ((((hl2 | hl3) | hlA) | hlC) | hlB)
    · rcases hl2 with ⟨z, -, hz_eq⟩
      dsimp only at hz_eq
      exact hx_not_l (hz_eq ▸ left_mem_line x z)
    · rcases hl3 with ⟨z, -, hz_eq⟩
      dsimp only at hz_eq
      exact hx_not_l (hz_eq ▸ left_mem_line x z)
    · exact hx_not_l (hlA_mem l hlA).2
    · rcases hlC with ⟨u₁, hu₁C, hu₁_eq⟩
      dsimp only at hu₁_eq
      have hu_inter : u ∈ line G w u₁ ∩ distSet G w 3 :=
        ⟨hu₁_eq ▸ right_mem_line vStar u, huC.1⟩
      rw [line_inter_distSet_eq_singleton hdiam (Or.inr rfl) hu₁C.1] at hu_inter
      subst hu_inter
      exact Set.disjoint_left.mp (disjoint_linesAtDist_of_setR_eq_empty hR u)
        ⟨vStar, SimpleGraph.dist_comm.trans hd2, line_comm u vStar⟩
        ⟨w, SimpleGraph.dist_comm.trans huC.1, (line_comm u w).trans hu₁_eq⟩
    · exact hl_not_B hlB

/-- If $G$ has diameter 3, $\ell(G) < |V|$, $R = \emptyset$, and $d(x, w) = 3$, then
$A(x, w) = \emptyset$. -/
theorem claim_r_empty_pairSetA_eq_empty [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) (hR : setR G = ∅) {x w : V}
    (hd : G.dist x w = 3) :
    pairSetA G x w = ∅ := by
  by_contra hA_ne
  have hA_xw : (pairSetA G x w).Nonempty := Set.nonempty_iff_ne_empty.mpr hA_ne
  have hd_wx : G.dist w x = 3 := SimpleGraph.dist_comm.trans hd
  have hA_wx : (pairSetA G w x).Nonempty :=
    (claim_r_empty_pairSetA_nonempty_iff hdiam hd).mp hA_xw
  obtain ⟨hA_xw_1, hC_xw_emp⟩ := claim_r_empty_pairSetA_nonempty_imp hdiam hlt hR hd hA_xw
  obtain ⟨hA_wx_1, hC_wx_emp⟩ := claim_r_empty_pairSetA_nonempty_imp hdiam hlt hR hd_wx hA_wx
  have hsum_le1 := pairSet_ADDPrime_ncard_le_one hdiam hlt hR hd
  have hD_zero : (pairSetD G x w).ncard = 0 := by omega
  have hDP_zero : (pairSetDPrime G x w).ncard = 0 := by omega
  have hD_emp : pairSetD G x w = ∅ := by rwa [Set.ncard_eq_zero] at hD_zero
  have hDP_emp : pairSetDPrime G x w = ∅ := by rwa [Set.ncard_eq_zero] at hDP_zero
  obtain ⟨uHat, huHat_eq⟩ := Set.ncard_eq_one.mp hA_xw_1
  have huHat : uHat ∈ pairSetA G x w := by simp [huHat_eq]
  obtain ⟨vHat, hvHat, hadj_wvh, hadj_vhu⟩ := exists_neighbor_mem_pairSetA hdiam hd huHat
  have hvHat_eq : pairSetA G w x = {vHat} := by
    obtain ⟨z, hz_eq⟩ := Set.ncard_eq_one.mp hA_wx_1
    have hm : vHat ∈ pairSetA G w x := hvHat
    rw [hz_eq, Set.mem_singleton_iff] at hm
    exact hm ▸ hz_eq
  obtain ⟨hNx_eq, hN2_eq, hN3_eq, -, -, -⟩ := pairSet_partitions hdiam hd
  have hwu_ne : w ≠ uHat := by
    intro h
    have d2 : G.dist w uHat = 2 := huHat.1.1
    rw [h, SimpleGraph.dist_self] at d2
    omega
  have hxv_ne : x ≠ vHat := by
    intro h
    have d2 : G.dist x vHat = 2 := hvHat.1.1
    rw [h, SimpleGraph.dist_self] at d2
    omega
  have hline_eq : line G w uHat = line G x vHat := by
    ext z
    have huniv_z := Set.ext_iff.mp (univ_eq_union_distSets hdiam x) z
    simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, hNx_eq, huHat_eq,
      hC_xw_emp, hN2_eq, hvHat_eq, hD_emp, hN3_eq, hC_wx_emp, hDP_emp, Set.union_empty,
      true_iff] at huniv_z
    rcases huniv_z with ((hz | (hz | hzB1)) | (hz | hzB2)) | hz
    · rw [hz]
      have hin : x ∈ line G w uHat := by
        rw [mem_line_iff_dist hwu_ne]
        right
        right
        have d2 : G.dist w uHat = 2 := huHat.1.1
        have d1 : G.dist uHat x = 1 := dist_eq_one_iff_adj.mpr huHat.1.2.symm
        have d3 : G.dist w x = 3 := hd_wx
        omega
      exact ⟨fun _ ↦ left_mem_line x vHat, fun _ ↦ hin⟩
    · rw [hz]
      have hin : uHat ∈ line G x vHat := by
        rw [mem_line_iff_dist hxv_ne]
        right
        left
        have d1 : G.dist x uHat = 1 := dist_eq_one_iff_adj.mpr huHat.1.2
        have d2 : G.dist uHat vHat = 1 := dist_eq_one_iff_adj.mpr hadj_vhu.symm
        have d3 : G.dist x vHat = 2 := hvHat.1.1
        omega
      exact ⟨fun _ ↦ hin, fun _ ↦ right_mem_line w uHat⟩
    · have hne_u : z ≠ uHat := fun h ↦ huHat.2 (h ▸ hzB1.2)
      have hnot_wu : z ∉ line G w uHat :=
        not_mem_line_of_mem_distSet hdiam (Or.inl rfl) huHat.1.1 hzB1.1.1 hne_u.symm
      have hd_vh_z : G.dist vHat z = 2 :=
        dist_eq_two_of_mem_pairSetA_of_mem_pairSetB hdiam hd_wx hvHat hzB1
      have hnot_xv : z ∉ line G x vHat := by
        rw [mem_line_iff_dist hxv_ne]
        have d1 : G.dist x z = 1 := dist_eq_one_iff_adj.mpr hzB1.1.2
        have d2 : G.dist z x = 1 := SimpleGraph.dist_comm.trans d1
        have d3 : G.dist x vHat = 2 := hvHat.1.1
        have d4 : G.dist z vHat = 2 := SimpleGraph.dist_comm.trans hd_vh_z
        omega
      exact ⟨fun h ↦ absurd h hnot_wu, fun h ↦ absurd h hnot_xv⟩
    · rw [hz]
      have hin : vHat ∈ line G w uHat := by
        rw [mem_line_iff_dist hwu_ne]
        right
        left
        have d1 : G.dist w vHat = 1 := dist_eq_one_iff_adj.mpr hadj_wvh
        have d2 : G.dist vHat uHat = 1 := dist_eq_one_iff_adj.mpr hadj_vhu
        have d3 : G.dist w uHat = 2 := huHat.1.1
        omega
      exact ⟨fun _ ↦ right_mem_line x vHat, fun _ ↦ hin⟩
    · have hne_v : z ≠ vHat := fun h ↦ hvHat.2 (h ▸ hzB2.2)
      have hnot_xv : z ∉ line G x vHat :=
        not_mem_line_of_mem_distSet hdiam (Or.inl rfl) hvHat.1.1 hzB2.1.1 hne_v.symm
      have hd_uh_z : G.dist uHat z = 2 :=
        dist_eq_two_of_mem_pairSetA_of_mem_pairSetB hdiam hd huHat hzB2
      have hnot_wu : z ∉ line G w uHat := by
        rw [mem_line_iff_dist hwu_ne]
        have d1 : G.dist w z = 1 := dist_eq_one_iff_adj.mpr hzB2.1.2
        have d2 : G.dist z w = 1 := SimpleGraph.dist_comm.trans d1
        have d3 : G.dist w uHat = 2 := huHat.1.1
        have d4 : G.dist z uHat = 2 := SimpleGraph.dist_comm.trans hd_uh_z
        omega
      exact ⟨fun h ↦ absurd h hnot_wu, fun h ↦ absurd h hnot_xv⟩
    · rw [hz]
      have hin : w ∈ line G x vHat := by
        rw [mem_line_iff_dist hxv_ne]
        right
        right
        have d2 : G.dist x vHat = 2 := hvHat.1.1
        have d1 : G.dist vHat w = 1 := dist_eq_one_iff_adj.mpr hadj_wvh.symm
        omega
      exact ⟨fun _ ↦ hin, fun _ ↦ left_mem_line w uHat⟩
  exact huHat.2 ⟨vHat, hvHat.1.1, hline_eq.symm⟩

/-- Under `G.diam = 3`, $\ell(G) < |V|$, $R = \emptyset$, and $d(x, w) = 3$, we have
$D'(x, w) = \emptyset$. -/
lemma pairSetDPrime_eq_empty [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) (hR : setR G = ∅) {x w : V}
    (hd : G.dist x w = 3) :
    pairSetDPrime G x w = ∅ := by
  by_contra hDP_ne
  obtain ⟨w', hw'DP⟩ := Set.nonempty_iff_ne_empty.mpr hDP_ne
  have hDP_pos : 1 ≤ (pairSetDPrime G x w).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨w', hw'DP⟩
  obtain ⟨v, hadj_w'v, hv2⟩ := (nonempty_inter_of_mem_distSet_three hdiam hw'DP.1).1
  have hA_wx_emp : pairSetA G w x = ∅ :=
    claim_r_empty_pairSetA_eq_empty hdiam hlt hR (SimpleGraph.dist_comm.trans hd)
  obtain ⟨-, hN2_eq, -, -, -, -⟩ := pairSet_partitions hdiam hd
  obtain ⟨-, -, -, no_B_DP⟩ := claim_r_empty_no_edges_B_C_DPrime hdiam hd
  have hm : v ∈ distSet G x 2 := hv2
  rw [hN2_eq, hA_wx_emp, Set.empty_union] at hm
  rcases hm with hvB | hvD
  · exact no_B_DP v hvB w' hw'DP hadj_w'v.symm
  · have hD_pos : 1 ≤ (pairSetD G x w).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hvD⟩
    have hsum_le1 := pairSet_ADDPrime_ncard_le_one hdiam hlt hR hd
    omega

/-- If $G$ has diameter 3, $\ell(G) < |V|$, $R = \emptyset$, and $d(x, w) = 3$, then
$D(x, w) = \emptyset$. -/
theorem claim_r_empty_pairSetD_eq_empty [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) (hR : setR G = ∅) {x w : V}
    (hd : G.dist x w = 3) :
    pairSetD G x w = ∅ := by
  classical
  by_contra hD_ne
  have hD_nonempty : (pairSetD G x w).Nonempty := Set.nonempty_iff_ne_empty.mpr hD_ne
  have hD_pos : 1 ≤ (pairSetD G x w).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr hD_nonempty
  have hA_xw_emp := claim_r_empty_pairSetA_eq_empty hdiam hlt hR hd
  have hA_wx_emp := claim_r_empty_pairSetA_eq_empty hdiam hlt hR (SimpleGraph.dist_comm.trans hd)
  have hDP_emp := pairSetDPrime_eq_empty hdiam hlt hR hd
  have hsum_le1 := pairSet_ADDPrime_ncard_le_one hdiam hlt hR hd
  have hD_eq1 : (pairSetD G x w).ncard = 1 := by omega
  obtain ⟨v, hvD_eq⟩ := Set.ncard_eq_one.mp hD_eq1
  have hvD : v ∈ pairSetD G x w := by simp [hvD_eq]
  obtain ⟨uStar, huStar⟩ := claim_r_empty_pairSetB_nonempty hdiam hlt hR hd
  let vStar := pairMapF G x w uStar
  obtain ⟨hvStar2, hvs_line⟩ := pairMapF_spec huStar
  obtain ⟨⟨hvStar_B, hadj_vsu⟩, -⟩ :=
    claim_r_empty_pairSetB_props hdiam hd huStar hvStar2 hvs_line
  obtain ⟨-, hS7_sub, hlB_props, -, hS7_card⟩ :=
    claim_r_empty_seven_disjoint hdiam hR hd huStar
  have hS5_all :
      linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesPairC G x w ∪
        linesPairD G x w ∪ linesPairB G x w uStar = graphLines G := by
    have hlA_emp : linesPairA G x w = ∅ := by simp [linesPairA_def, hA_xw_emp]
    have hlDP_emp : linesPairDPrime G x w = ∅ := by simp [linesPairDPrime_def, hDP_emp]
    have h7 :
        linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesPairA G x w ∪
          linesPairC G x w ∪ linesPairD G x w ∪ linesPairDPrime G x w ∪
          linesPairB G x w uStar = graphLines G := by
      refine Set.eq_of_subset_of_ncard_le hS7_sub ?_
      change lineCount G ≤ _
      omega
    simpa [hlA_emp, hlDP_emp, hA_xw_emp, hDP_emp] using h7
  obtain ⟨-, hlCDD_mem, -, -, -, -⟩ := linesPair_ACDDPrime_props hdiam hR hd
  have hno_v_B : ∀ u₀ ∈ pairSetB G x w, ¬ G.Adj v u₀ := by
    intro u₀ hu₀ hadj_vu0
    have hxu0_ne : x ≠ u₀ := (hu₀.1.2 : G.Adj x u₀).ne
    let l := line G x u₀
    have hv_in_l : v ∈ l := by
      rw [mem_line_iff_dist hxu0_ne]
      right
      right
      have d1 : G.dist x u₀ = 1 := dist_eq_one_iff_adj.mpr hu₀.1.2
      have d2 : G.dist u₀ v = 1 := dist_eq_one_iff_adj.mpr hadj_vu0.symm
      have d3 : G.dist x v = 2 := hvD.1
      omega
    obtain ⟨hfu2, hfu_line⟩ := pairMapF_spec hu₀
    obtain ⟨⟨hfu_B, hadj_fu_u0⟩, -⟩ :=
      claim_r_empty_pairSetB_props hdiam hd hu₀ hfu2 hfu_line
    have hfu_in_l : pairMapF G x w u₀ ∈ l := by
      rw [mem_line_iff_dist hxu0_ne]
      right
      right
      have d1 : G.dist x u₀ = 1 := dist_eq_one_iff_adj.mpr hu₀.1.2
      have d2 : G.dist u₀ (pairMapF G x w u₀) = 1 := dist_eq_one_iff_adj.mpr hadj_fu_u0
      have d3 : G.dist x (pairMapF G x w u₀) = 2 := hfu2
      omega
    have hv_ne_fu : v ≠ pairMapF G x w u₀ := fun h ↦ hvD.2 (h ▸ hfu_B.1.2)
    have hw_in_l : w ∈ l := by
      rw [mem_line_iff_dist hxu0_ne]
      right
      right
      have d1 : G.dist x u₀ = 1 := dist_eq_one_iff_adj.mpr hu₀.1.2
      have d2 : G.dist u₀ w = 2 := SimpleGraph.dist_comm.trans hu₀.1.1
      omega
    have hl_in_all : l ∈ graphLines G := line_mem_graphLines hxu0_ne
    rw [← hS5_all] at hl_in_all
    rcases hl_in_all with ((((hl2 | hl3) | hlC) | hlD) | hlB)
    · rcases hl2 with ⟨v₁, hv₁2, hv₁_eq⟩
      dsimp only at hv₁_eq
      have h1_i : v ∈ line G x v₁ ∩ distSet G x 2 := ⟨hv₁_eq ▸ hv_in_l, hvD.1⟩
      have h2_i : pairMapF G x w u₀ ∈ line G x v₁ ∩ distSet G x 2 :=
        ⟨hv₁_eq ▸ hfu_in_l, hfu2⟩
      rw [line_inter_distSet_eq_singleton hdiam (Or.inl rfl) hv₁2] at h1_i h2_i
      exact hv_ne_fu (h1_i.trans h2_i.symm)
    · rcases hl3 with ⟨w', hw'3, hw'_eq⟩
      dsimp only at hw'_eq
      have hw_i : w ∈ line G x w' ∩ distSet G x 3 := ⟨hw'_eq ▸ hw_in_l, hd⟩
      rw [line_inter_distSet_eq_singleton hdiam (Or.inr rfl) hw'3] at hw_i
      subst hw_i
      have hv_in_xw : v ∈ line G x w := hw'_eq ▸ hv_in_l
      rw [mem_line_iff_dist (fun h ↦ by
        rw [h, SimpleGraph.dist_self] at hd
        omega)] at hv_in_xw
      have hconn := connected_of_diam_eq_three hdiam
      have hge_vw : 2 ≤ G.dist v w :=
        hconn.one_lt_dist_of_ne_of_not_adj
          (fun h ↦ by
            have d2 : G.dist x v = 2 := hvD.1
            rw [h] at d2
            omega)
          (fun hadj ↦ hvD.2 hadj.symm)
      have d2 : G.dist x v = 2 := hvD.1
      have d2' : G.dist v x = 2 := SimpleGraph.dist_comm.trans d2
      have d3' : G.dist w x = 3 := SimpleGraph.dist_comm.trans hd
      have hle_vw := dist_le_three_of_diam_eq_three hdiam v w
      have dc : G.dist w v = G.dist v w := SimpleGraph.dist_comm
      omega
    · exact (hlCDD_mem l (Or.inl (Or.inl hlC))).2.2 (left_mem_line x u₀)
    · exact (hlCDD_mem l (Or.inl (Or.inr hlD))).2.2 (left_mem_line x u₀)
    · exact (hlB_props l hlB).2.1 (left_mem_line x u₀)
  obtain ⟨hNx_eq, hN2_eq, -, -, -, -⟩ := pairSet_partitions hdiam hd
  obtain ⟨u, hadj_vu, hadj_xu⟩ := exists_common_neighbor_of_mem_distSet_two hdiam hvD.1
  have huC : u ∈ pairSetC G x w := by
    have hm : u ∈ G.neighborSet x := hadj_xu
    rw [hNx_eq, hA_xw_emp, Set.empty_union] at hm
    rcases hm with huB | huC
    · exact False.elim (hno_v_B u huB hadj_vu)
    · exact huC
  obtain ⟨no_BC_same, -, no_BC_cross, -⟩ := claim_r_empty_no_edges_B_C_DPrime hdiam hd
  have hnot_uu : ¬ G.Adj u uStar := fun h ↦ no_BC_same uStar huStar u huC h.symm
  have hu_ne_us : u ≠ uStar := by
    intro h
    have d3 : G.dist w u = 3 := huC.1
    have d2 : G.dist w uStar = 2 := huStar.1.1
    rw [h] at d3
    omega
  have hconn := connected_of_diam_eq_three hdiam
  have hd_uus : G.dist u uStar = 2 := by
    have hge := hconn.one_lt_dist_of_ne_of_not_adj hu_ne_us hnot_uu
    have hle := dist_le
      (Walk.cons ((G.mem_neighborSet _ _).mp hadj_xu).symm
        (Walk.cons ((G.mem_neighborSet _ _).mp huStar.1.2) Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hle
    omega
  let l_uu := line G u uStar
  have hx_in_luu : x ∈ l_uu := by
    rw [mem_line_iff_dist hu_ne_us]
    right
    left
    have d1 : G.dist u x = 1 := dist_eq_one_iff_adj.mpr hadj_xu.symm
    have d2 : G.dist x uStar = 1 := dist_eq_one_iff_adj.mpr huStar.1.2
    omega
  have hluu_disj_N3 : ∀ w' ∈ distSet G x 3, w' ∉ l_uu := by
    intro w' hw'3
    obtain ⟨hN_u', -⟩ := neighborSet_eq_union_dist_two_three hdiam hw'3
    have hm1 : u ∈ G.neighborSet x := hadj_xu
    have hm2 : uStar ∈ G.neighborSet x := huStar.1.2
    rw [hN_u'] at hm1 hm2
    have hge1 : 2 ≤ G.dist w' u := by
      rcases hm1 with h2 | h3
      · exact Nat.le_of_eq h2.1.symm
      · have d3 : G.dist w' u = 3 := h3.1
        omega
    have hge2 : 2 ≤ G.dist w' uStar := by
      rcases hm2 with h2 | h3
      · exact Nat.le_of_eq h2.1.symm
      · have d3 : G.dist w' uStar = 3 := h3.1
        omega
    exact not_mem_line_of_dist_two_of_ge_two hdiam hd_uus hge1 hge2
  have hluu_eq_xv : l_uu = line G x v := by
    have hin_all : l_uu ∈ graphLines G := line_mem_graphLines hu_ne_us
    rw [← hS5_all] at hin_all
    rcases hin_all with ((((hl2 | hl3) | hlC) | hlD) | hlB)
    · rcases hl2 with ⟨v₀, hv₀2, hv₀_eq⟩
      dsimp only at hv₀_eq
      have hm : v₀ ∈ distSet G x 2 := hv₀2
      rw [hN2_eq, hA_wx_emp, hvD_eq, Set.empty_union] at hm
      rcases hm with hv₀B | rfl
      · exfalso
        have hw_in_xv0 : w ∈ line G x v₀ := by
          rw [mem_line_iff_dist (fun h ↦ by
            have d2 : G.dist x v₀ = 2 := hv₀2
            rw [← h, SimpleGraph.dist_self] at d2
            omega)]
          right
          right
          have d2 : G.dist x v₀ = 2 := hv₀2
          have d1 : G.dist v₀ w = 1 := dist_eq_one_iff_adj.mpr hv₀B.1.2.symm
          omega
        exact hluu_disj_N3 w hd (hv₀_eq ▸ hw_in_xv0)
      · exact hv₀_eq.symm
    · rcases hl3 with ⟨w', hw'3, hw'_eq⟩
      dsimp only at hw'_eq
      exact False.elim (hluu_disj_N3 w' hw'3 (hw'_eq ▸ right_mem_line x w'))
    · exact False.elim ((hlCDD_mem l_uu (Or.inl (Or.inl hlC))).2.2 hx_in_luu)
    · exact False.elim ((hlCDD_mem l_uu (Or.inl (Or.inr hlD))).2.2 hx_in_luu)
    · exact False.elim ((hlB_props l_uu hlB).2.1 hx_in_luu)
  have hv_in_luu : v ∈ l_uu := hluu_eq_xv.symm ▸ right_mem_line x v
  have hd_vus : G.dist v uStar = 3 := by
    have hnot_vus : ¬ G.Adj v uStar := hno_v_B uStar huStar
    have hv_ne_us : v ≠ uStar := by
      intro h
      have d2 : G.dist x v = 2 := hvD.1
      have d1 : G.dist x uStar = 1 := dist_eq_one_iff_adj.mpr huStar.1.2
      rw [h] at d2
      omega
    have hge2 := hconn.one_lt_dist_of_ne_of_not_adj hv_ne_us hnot_vus
    have hle3 := dist_le_three_of_diam_eq_three hdiam v uStar
    rw [mem_line_iff_dist hu_ne_us] at hv_in_luu
    have d1 : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hadj_vu
    have d1' : G.dist u v = 1 := SimpleGraph.dist_comm.trans d1
    have dc : G.dist uStar v = G.dist v uStar := SimpleGraph.dist_comm
    omega
  have hnot_vsv : ¬ G.Adj vStar v := by
    intro hadj
    have hle2 := dist_le
      (Walk.cons hadj.symm (Walk.cons ((G.mem_neighborSet _ _).mp hadj_vsu).symm Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hle2
    omega
  have hd_vsu_3 : G.dist vStar u = 3 := by
    have hnot_vsu : ¬ G.Adj vStar u := no_BC_cross vStar hvStar_B u huC
    have hvs_ne_u : vStar ≠ u := by
      intro h
      have d2 : G.dist x vStar = 2 := hvStar2
      have d1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hadj_xu
      rw [h] at d2
      omega
    have hge2 := hconn.one_lt_dist_of_ne_of_not_adj hvs_ne_u hnot_vsu
    have hle3 := dist_le_three_of_diam_eq_three hdiam vStar u
    by_contra hne3
    have hd2 : G.dist vStar u = 2 := by omega
    obtain ⟨z, hadj2, hadj1_m⟩ := exists_common_neighbor_of_mem_distSet_two hdiam hd2
    have hadj1 : G.Adj vStar z := hadj1_m
    have hzx_le2 := dist_le
      (Walk.cons ((G.mem_neighborSet _ _).mp hadj_xu) (Walk.cons hadj2 Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hzx_le2
    have huniv_z := Set.ext_iff.mp (univ_eq_union_distSets hdiam x) z
    simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, true_iff] at huniv_z
    rcases huniv_z with ((rfl | hz1) | hz2) | hz3
    · exact absurd ((dist_eq_one_iff_adj.mpr hadj1.symm).symm.trans hvStar2) (by decide)
    · rw [hNx_eq, hA_xw_emp, Set.empty_union] at hz1
      rcases hz1 with hzB | hzC
      · obtain ⟨-, -, hedge_xw⟩ := claim_r_empty_pairMapF_bijOn hdiam hd
        obtain ⟨u₀, hu₀, rfl, hvs_eq⟩ :=
          (hedge_xw vStar hvStar_B z (Or.inr hzB)).mp hadj1
        have hu0_eq : z = uStar :=
          (claim_r_empty_pairMapF_bijOn hdiam hd).1.injOn hu₀ huStar hvs_eq.symm
        exact hnot_uu (hu0_eq ▸ hadj2)
      · exact no_BC_cross vStar hvStar_B z hzC hadj1
    · rw [hN2_eq, hA_wx_emp, hvD_eq, Set.empty_union] at hz2
      rcases hz2 with hzB | hz_eq
      · exact no_BC_cross z hzB u huC hadj2.symm
      · rw [Set.mem_singleton_iff] at hz_eq
        exact hnot_vsv (hz_eq ▸ hadj1)
    · have d3 : G.dist x z = 3 := hz3
      omega
  have hvs_in_xv : vStar ∈ line G x v := by
    rw [← hluu_eq_xv, mem_line_iff_dist hu_ne_us]
    right
    right
    have d1 : G.dist uStar vStar = 1 := dist_eq_one_iff_adj.mpr hadj_vsu
    have d2 : G.dist u uStar = 2 := hd_uus
    have d3 : G.dist u vStar = 3 := SimpleGraph.dist_comm.trans hd_vsu_3
    omega
  have hv_ne_vs : v ≠ vStar := fun h ↦ hvD.2 (h ▸ hvStar_B.1.2)
  exact not_mem_line_of_mem_distSet hdiam (Or.inl rfl) hvD.1 hvStar2 hv_ne_vs hvs_in_xv

/-- Under `G.diam = 3`, $\ell(G) < |V|$, $R = \emptyset$, and $d(x, w) = 3$, we have
$C(x, w) = \emptyset$, $N(x) = B(x, w)$, $N^2(x) = B(w, x)$, and $N^3(x) = \{w\}$. -/
lemma pairSet_clean_spheres [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) (hR : setR G = ∅) {x w : V}
    (hd : G.dist x w = 3) :
    pairSetC G x w = ∅ ∧
    G.neighborSet x = pairSetB G x w ∧
    distSet G x 2 = pairSetB G w x ∧
    distSet G x 3 = {w} := by
  have hd_wx : G.dist w x = 3 := SimpleGraph.dist_comm.trans hd
  have hA_xw := claim_r_empty_pairSetA_eq_empty hdiam hlt hR hd
  have hA_wx := claim_r_empty_pairSetA_eq_empty hdiam hlt hR hd_wx
  have hD_xw := claim_r_empty_pairSetD_eq_empty hdiam hlt hR hd
  have hDP_xw := pairSetDPrime_eq_empty hdiam hlt hR hd
  have hC_empty : ∀ {a b : V}, G.dist a b = 3 → pairSetC G a b = ∅ := by
    intro a b hab
    have hconn := connected_of_diam_eq_three hdiam
    have hba : G.dist b a = 3 := SimpleGraph.dist_comm.trans hab
    have hA1 := claim_r_empty_pairSetA_eq_empty hdiam hlt hR hab
    have hA2 := claim_r_empty_pairSetA_eq_empty hdiam hlt hR hba
    have hD1 := claim_r_empty_pairSetD_eq_empty hdiam hlt hR hab
    obtain ⟨hN1_a, hN2_a, -, -, -, -⟩ := pairSet_partitions hdiam hab
    obtain ⟨no_BC_same, -, no_BC_cross, -⟩ := claim_r_empty_no_edges_B_C_DPrime hdiam hab
    by_contra hne
    obtain ⟨u, huC⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨z, hadj_uz, hzb2⟩ :=
      (nonempty_inter_of_mem_distSet_three hdiam huC.1).1
    have hza_le2 := dist_le
      (Walk.cons ((G.mem_neighborSet _ _).mp huC.2)
        (Walk.cons ((G.mem_neighborSet _ _).mp hadj_uz) Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hza_le2
    have htri : G.dist a b ≤ G.dist a z + G.dist z b := hconn.dist_triangle
    have d2 : G.dist z b = 2 := SimpleGraph.dist_comm.trans hzb2
    have d2_bz : G.dist b z = 2 := hzb2
    rcases (by omega : G.dist a z = 1 ∨ G.dist a z = 2) with h1 | h2
    · have hm : z ∈ G.neighborSet a := dist_eq_one_iff_adj.mp h1
      rw [hN1_a, hA1, Set.empty_union] at hm
      rcases hm with hzB | hzC
      · exact no_BC_same z hzB u huC hadj_uz.symm
      · have d3 : G.dist b z = 3 := hzC.1
        omega
    · have hm : z ∈ distSet G a 2 := h2
      rw [hN2_a, hA2, hD1, Set.empty_union, Set.union_empty] at hm
      exact no_BC_cross z hm u huC hadj_uz.symm
  have hC_xw := hC_empty hd
  have hC_wx := hC_empty hd_wx
  obtain ⟨hNx, hN2, hN3, -, -, -⟩ := pairSet_partitions hdiam hd
  rw [hA_xw, hC_xw, Set.empty_union, Set.union_empty] at hNx
  rw [hA_wx, hD_xw, Set.empty_union, Set.union_empty] at hN2
  rw [hC_wx, hDP_xw, Set.union_empty, Set.union_empty] at hN3
  exact ⟨hC_xw, hNx, hN2, hN3⟩

/-- If $G$ has diameter 3, $\ell(G) < |V|$, $R = \emptyset$, and $d(x, w) = 3$, then
$G[B(w, x)]$ is a complete graph (`IsClique`). -/
theorem claim_r_empty_pairSetB_isClique [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) (hR : setR G = ∅) {x w : V}
    (hd : G.dist x w = 3) :
    G.IsClique (pairSetB G w x) := by
  classical
  have hconn := connected_of_diam_eq_three hdiam
  obtain ⟨hC_xw, _, hN2_eq, _⟩ := pairSet_clean_spheres hdiam hlt hR hd
  have hA_xw := claim_r_empty_pairSetA_eq_empty hdiam hlt hR hd
  have hD_xw := claim_r_empty_pairSetD_eq_empty hdiam hlt hR hd
  have hDP_xw := pairSetDPrime_eq_empty hdiam hlt hR hd
  obtain ⟨hbij, _, _⟩ := claim_r_empty_pairMapF_bijOn hdiam hd
  intro vStar hvStar v hv hv_ne
  by_contra hnot_vsv
  obtain ⟨uStar, huStar, hvs_map⟩ := hbij.surjOn hvStar
  obtain ⟨u_v, huv_B, hv_map⟩ := hbij.surjOn hv
  obtain ⟨-, hS7_sub, hlB_props, -, hS7_card⟩ :=
    claim_r_empty_seven_disjoint hdiam hR hd huStar
  have hlA_emp : linesPairA G x w = ∅ := by simp [linesPairA_def, hA_xw]
  have hlC_emp : linesPairC G x w = ∅ := by simp [linesPairC_def, hC_xw]
  have hlD_emp : linesPairD G x w = ∅ := by simp [linesPairD_def, hD_xw]
  have hlDP_emp : linesPairDPrime G x w = ∅ := by simp [linesPairDPrime_def, hDP_xw]
  let S₃ := linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesPairB G x w uStar
  have hS3_sub : S₃ ⊆ graphLines G := by
    intro l hl
    apply hS7_sub
    rcases hl with (hl2 | hl3) | hlB
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hl2)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hl3)))))
    · exact Or.inr hlB
  have hS3_card : S₃.ncard + 2 = Fintype.card V := by
    simpa [S₃, hlA_emp, hlC_emp, hlD_emp, hlDP_emp, hA_xw, hD_xw, hDP_xw] using hS7_card
  have hd_vsv : G.dist vStar v = 2 := by
    have hge := hconn.one_lt_dist_of_ne_of_not_adj hv_ne hnot_vsv
    have hle := dist_le
      (Walk.cons ((G.mem_neighborSet _ _).mp hvStar.1.2).symm
        (Walk.cons ((G.mem_neighborSet _ _).mp hv.1.2) Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hle
    omega
  let l₁ := line G vStar v
  have hx_not_l1 : x ∉ l₁ :=
    not_mem_line_of_dist_eq hdiam hv_ne
      (fun h ↦ by
        have d2 : G.dist x vStar = 2 := hvStar.1.1
        rw [h, SimpleGraph.dist_self] at d2
        omega)
      (fun h ↦ by
        have d2 : G.dist x v = 2 := hv.1.1
        rw [h, SimpleGraph.dist_self] at d2
        omega)
      hvStar.1.1 hv.1.1 (Or.inl rfl)
  have hw_in_l1 : w ∈ l₁ := by
    rw [mem_line_iff_dist hv_ne]
    right
    left
    have d1 : G.dist vStar w = 1 := dist_eq_one_iff_adj.mpr hvStar.1.2.symm
    have d2 : G.dist w v = 1 := dist_eq_one_iff_adj.mpr hv.1.2
    omega
  have hl1_not_S3 : l₁ ∉ S₃ := by
    rintro ((⟨z, -, hz_eq⟩ | ⟨z, -, hz_eq⟩) | hlB)
    · dsimp only at hz_eq
      exact hx_not_l1 (hz_eq ▸ left_mem_line x z)
    · dsimp only at hz_eq
      exact hx_not_l1 (hz_eq ▸ left_mem_line x z)
    · exact (hlB_props l₁ hlB).2.2 hw_in_l1
  have hAll : insert l₁ S₃ = graphLines G := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · intro l hl
      rcases Set.mem_insert_iff.mp hl with rfl | hl'
      · exact line_mem_graphLines hv_ne
      · exact hS3_sub hl'
    · rw [Set.ncard_insert_of_notMem hl1_not_S3]
      change lineCount G ≤ _
      omega
  have hu_ne : uStar ≠ u_v := fun h ↦ hv_ne (hvs_map.symm.trans (h ▸ hv_map))
  have hd_vus : G.dist v uStar = 2 := by
    have hsub_v := (claim_r_empty_pairSetB_props hdiam hd huv_B
      (pairMapF_spec huv_B).1 (pairMapF_spec huv_B).2).2 ⟨Or.inr huStar, hu_ne⟩
    rw [hv_map] at hsub_v
    exact hsub_v
  have hv_ne_us : v ≠ uStar := by
    intro h
    rw [h, SimpleGraph.dist_self] at hd_vus
    omega
  let l₂ := line G v uStar
  have hx_not_l2 : x ∉ l₂ := by
    rw [mem_line_iff_dist hv_ne_us]
    have d1 : G.dist x v = 2 := hv.1.1
    have d2 : G.dist v x = 2 := SimpleGraph.dist_comm.trans d1
    have d3 : G.dist x uStar = 1 := dist_eq_one_iff_adj.mpr huStar.1.2
    have d4 : G.dist uStar x = 1 := SimpleGraph.dist_comm.trans d3
    have d5 : G.dist uStar v = 2 := SimpleGraph.dist_comm.trans hd_vus
    omega
  have hadj_vsu : G.Adj vStar uStar := by
    rw [← hvs_map]
    exact ((G.mem_neighborSet _ _).mp (claim_r_empty_pairSetB_props hdiam hd huStar
      (pairMapF_spec huStar).1 (pairMapF_spec huStar).2).1.2).symm
  have hvs_not_l2 : vStar ∉ l₂ := by
    rw [mem_line_iff_dist hv_ne_us]
    have d1 : G.dist vStar v = 2 := hd_vsv
    have d2 : G.dist v vStar = 2 := SimpleGraph.dist_comm.trans d1
    have d3 : G.dist vStar uStar = 1 := dist_eq_one_iff_adj.mpr hadj_vsu
    have d4 : G.dist uStar vStar = 1 := SimpleGraph.dist_comm.trans d3
    have d5 : G.dist uStar v = 2 := SimpleGraph.dist_comm.trans hd_vus
    omega
  have hl2_in_all : l₂ ∈ insert l₁ S₃ := by
    rw [hAll]
    exact line_mem_graphLines hv_ne_us
  rcases Set.mem_insert_iff.mp hl2_in_all with heq1 | ((hl2 | hl3) | hlB)
  · exact hvs_not_l2 (heq1 ▸ left_mem_line vStar v)
  · rcases hl2 with ⟨z, -, hz_eq⟩
    dsimp only at hz_eq
    exact hx_not_l2 (hz_eq ▸ left_mem_line x z)
  · rcases hl3 with ⟨z, -, hz_eq⟩
    dsimp only at hz_eq
    exact hx_not_l2 (hz_eq ▸ left_mem_line x z)
  · rcases hlB with ⟨u', _, hu'_eq⟩
    dsimp only at hu'_eq
    rw [hvs_map] at hu'_eq
    exact hvs_not_l2 (hu'_eq ▸ left_mem_line vStar u')

/-- If $G$ has diameter 3, $\ell(G) < |V|$, and $R = \emptyset$, then $G$ is isomorphic
to $M'_6$ (`graphMPrime 3`) or $M'_8$ (`graphMPrime 4`). -/
theorem prop_r_empty [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) (hR : setR G = ∅) :
    Nonempty (G ≃g graphMPrime 3) ∨ Nonempty (G ≃g graphMPrime 4) := by
  classical
  obtain ⟨x, w, hd⟩ := exists_dist_eq_three_of_diam_eq_three hdiam
  have hd_wx : G.dist w x = 3 := SimpleGraph.dist_comm.trans hd
  obtain ⟨_, hNx_eq, hN2_eq, hN3_eq⟩ := pairSet_clean_spheres hdiam hlt hR hd
  have hclique_B2 : G.IsClique (pairSetB G w x) :=
    claim_r_empty_pairSetB_isClique hdiam hlt hR hd
  have hclique_B1 : G.IsClique (pairSetB G x w) :=
    claim_r_empty_pairSetB_isClique hdiam hlt hR hd_wx
  obtain ⟨hbij, hedge_B1, -⟩ := claim_r_empty_pairMapF_bijOn hdiam hd
  let B₁ := pairSetB G x w
  let B₂ := pairSetB G w x
  have hx_not_B1 : x ∉ B₁ := fun h ↦ G.loopless.irrefl x h.1.2
  have hw_not_B2 : w ∉ B₂ := fun h ↦ by
    have d2 : G.dist x w = 2 := h.1.1
    omega
  have hdisj : Disjoint (insert x B₁) (insert w B₂) := by
    rw [Set.disjoint_left]
    rintro z (rfl | hz1) (rfl | hz2)
    · rw [SimpleGraph.dist_self] at hd
      omega
    · have d2 : G.dist z z = 2 := hz2.1.1
      rw [SimpleGraph.dist_self] at d2
      omega
    · have d1 : G.dist x z = 1 := dist_eq_one_iff_adj.mpr hz1.1.2
      omega
    · have d1 : G.dist x z = 1 := dist_eq_one_iff_adj.mpr hz1.1.2
      have d2 : G.dist x z = 2 := hz2.1.1
      omega
  have hcov : ∀ z : V, z ∈ insert x B₁ ∨ z ∈ insert w B₂ := by
    intro z
    have huniv_z := Set.ext_iff.mp (univ_eq_union_distSets hdiam x) z
    simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, hNx_eq, hN2_eq, hN3_eq,
      true_iff] at huniv_z
    rcases huniv_z with ((hz | hz1) | hz2) | hz3
    · exact Or.inl (Set.mem_insert_iff.mpr (Or.inl hz))
    · exact Or.inl (Set.mem_insert_iff.mpr (Or.inr hz1))
    · exact Or.inr (Set.mem_insert_iff.mpr (Or.inr hz2))
    · exact Or.inr (Set.mem_insert_iff.mpr (Or.inl hz3))
  have hclique1 : G.IsClique (insert x B₁) := by
    intro a ha b hb hab
    rcases Set.mem_insert_iff.mp ha with rfl | ha1
    · rcases Set.mem_insert_iff.mp hb with rfl | hb1
      · exact absurd rfl hab
      · exact hb1.1.2
    · rcases Set.mem_insert_iff.mp hb with rfl | hb1
      · exact ha1.1.2.symm
      · exact hclique_B1 ha1 hb1 hab
  have hclique2 : G.IsClique (insert w B₂) := by
    intro a ha b hb hab
    rcases Set.mem_insert_iff.mp ha with rfl | ha2
    · rcases Set.mem_insert_iff.mp hb with rfl | hb2
      · exact absurd rfl hab
      · exact hb2.1.2
    · rcases Set.mem_insert_iff.mp hb with rfl | hb2
      · exact ha2.1.2.symm
      · exact hclique_B2 ha2 hb2 hab
  have hx_no : ∀ z ∈ insert w B₂, ¬ G.Adj x z := by
    rintro z (rfl | hz2) hadj
    · exact absurd ((dist_eq_one_iff_adj.mpr hadj).symm.trans hd) (by decide)
    · exact absurd ((dist_eq_one_iff_adj.mpr hadj).symm.trans hz2.1.1) (by decide)
  have hw_no : ∀ z ∈ insert x B₁, ¬ G.Adj w z := by
    rintro z (rfl | hz1) hadj
    · exact absurd ((dist_eq_one_iff_adj.mpr hadj.symm).symm.trans hd) (by decide)
    · exact absurd ((dist_eq_one_iff_adj.mpr hadj).symm.trans hz1.1.1) (by decide)
  have hiso_p := iso_graphMPrime_of_two_cliques hx_not_B1 hw_not_B2 hdisj hcov
    hclique1 hclique2 hx_no hw_no hbij
    (fun u hu v hv ↦ hedge_B1 u hu v (Or.inr hv))
  rcases hiso_p with ⟨φ⟩
  let p := B₁.ncard + 1
  have hp_ge3 : 3 ≤ p := by
    obtain ⟨uStar, huStar⟩ := claim_r_empty_pairSetB_nonempty hdiam hlt hR hd
    have hpos : 1 ≤ B₁.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨uStar, huStar⟩
    by_contra hlt3
    have hB1_1 : B₁.ncard = 1 := by omega
    have hB2_1 : B₂.ncard = 1 := by rw [← hbij.ncard_eq, hB1_1]
    have hB1_eq : B₁ = {uStar} := by
      obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hB1_1
      have hm : uStar ∈ B₁ := huStar
      rw [hz, Set.mem_singleton_iff] at hm
      exact hm ▸ hz
    let vStar := pairMapF G x w uStar
    have hvStar : vStar ∈ B₂ := hbij.mapsTo huStar
    have hB2_eq : B₂ = {vStar} := by
      obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hB2_1
      have hm : vStar ∈ B₂ := hvStar
      rw [hz, Set.mem_singleton_iff] at hm
      exact hm ▸ hz
    have hxv_eq_xw : line G x vStar = line G x w := by
      have hxv_ne : x ≠ vStar := by
        intro h
        have d2 : G.dist x vStar = 2 := hvStar.1.1
        rw [h, SimpleGraph.dist_self] at d2
        omega
      have hxw_ne : x ≠ w := by
        intro h
        rw [h, SimpleGraph.dist_self] at hd
        omega
      have hadj_vsu : G.Adj vStar uStar :=
        ((G.mem_neighborSet _ _).mp (claim_r_empty_pairSetB_props hdiam hd huStar
          (pairMapF_spec huStar).1 (pairMapF_spec huStar).2).1.2).symm
      ext z
      rcases hcov z with hz1 | hz2
      · rw [hB1_eq] at hz1
        rcases hz1 with rfl | rfl
        · exact ⟨fun _ ↦ left_mem_line z w, fun _ ↦ left_mem_line z vStar⟩
        · have hin1 : z ∈ line G x vStar := by
            rw [mem_line_iff_dist hxv_ne]
            right
            left
            have d1 : G.dist x z = 1 := dist_eq_one_iff_adj.mpr huStar.1.2
            have d2 : G.dist z vStar = 1 := dist_eq_one_iff_adj.mpr hadj_vsu.symm
            have d3 : G.dist x vStar = 2 := hvStar.1.1
            omega
          have hin2 : z ∈ line G x w := by
            rw [mem_line_iff_dist hxw_ne]
            right
            left
            have d1 : G.dist x z = 1 := dist_eq_one_iff_adj.mpr huStar.1.2
            have d2 : G.dist z w = 2 := SimpleGraph.dist_comm.trans huStar.1.1
            omega
          exact ⟨fun _ ↦ hin2, fun _ ↦ hin1⟩
      · rw [hB2_eq] at hz2
        rcases hz2 with hz_eq | hz_eq
        · rw [hz_eq]
          have hin : w ∈ line G x vStar := by
            rw [mem_line_iff_dist hxv_ne]
            right
            right
            have d2 : G.dist x vStar = 2 := hvStar.1.1
            have d1 : G.dist vStar w = 1 := dist_eq_one_iff_adj.mpr hvStar.1.2.symm
            omega
          exact ⟨fun _ ↦ right_mem_line x w, fun _ ↦ hin⟩
        · rw [hz_eq]
          have hin : vStar ∈ line G x w := by
            rw [mem_line_iff_dist hxw_ne]
            right
            left
            have d2 : G.dist x vStar = 2 := hvStar.1.1
            have d1 : G.dist vStar w = 1 := dist_eq_one_iff_adj.mpr hvStar.1.2.symm
            omega
          exact ⟨fun _ ↦ hin, fun _ ↦ right_mem_line x vStar⟩
    exact Set.disjoint_left.mp (disjoint_linesAtDist_of_setR_eq_empty hR x)
      ⟨vStar, hvStar.1.1, rfl⟩ ⟨w, hd, hxv_eq_xw.symm⟩
  have hlt_mp : lineCount (graphMPrime p) < Fintype.card (Fin p ⊕ Fin p) := by
    have hlt' := hlt
    rw [iso_lineCount_eq φ, Fintype.card_congr φ.toEquiv] at hlt'
    exact hlt'
  rcases (graphMPrime_lineCount_lt_card_iff hp_ge3).mp hlt_mp with hp3 | hp4
  · exact Or.inl ⟨hp3 ▸ φ⟩
  · exact Or.inr ⟨hp4 ▸ φ⟩

end CaseREmpty

end

end Papers.arxiv_2512_12047
