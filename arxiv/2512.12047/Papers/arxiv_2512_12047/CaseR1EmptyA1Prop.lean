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

public import Papers.arxiv_2512_12047.CaseR1EmptyA1

/-!
# Subsection 3.2, Part I (Conclusion): Claims 3.3.5--3.3.6 and Proposition 3.3

This module completes Subsection 3.2, Part I (`main.tex:393-437`) of `arXiv:2512.12047v1`,
proving Claims 3.3.5 and 3.3.6 and Proposition 3.3:
when $G$ has diameter 3, $\ell(G) < |V|$, $R_1 = \emptyset$, $x \in R$ maximizes
$|A(\cdot)|$ over $R$, and $A_1(x) \neq \emptyset$, the graph $G$ is isomorphic to
$M_{4, 2, 2}$.

## Main declarations

* `claim_r1_empty_setA1_ncard_eq_two`: $|A_1(x)| = 2$ (`Claim 3.3.5`).
* `claim_r1_empty_distSet_two_diff_subset_line`:
  $N^2(x) \setminus \{v^*, \hat{v}\} \subseteq \overline{uu^*}$ (`Claim 3.3.6`).
* `prop_r1_empty_setA1_nonempty`: $G$ is isomorphic to $M_{4, 2, 2}$
  (`\label{PropR1emptyA1nonempty}`, `Proposition 3.3`).
-/

namespace Papers.arxiv_2512_12047

open SimpleGraph

public section

section CaseR1EmptyA1Prop

variable {V : Type*} {G : SimpleGraph V}

/-- Every vertex $v \in N^2(x)$ in a graph of diameter 3 has a common neighbor with $x$. -/
private lemma exists_common_neighbor_of_mem_distSet_two (hdiam : G.diam = 3) {x v : V}
    (hv : v ∈ distSet G x 2) :
    ∃ u : V, G.Adj v u ∧ u ∈ G.neighborSet x := by
  have hconn := connected_of_diam_eq_three hdiam
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist x v
  have hlen2 : q.length = 2 := hq.trans hv
  cases q with
  | nil => simp at hlen2
  | @cons _ u _ hadj1 q1 =>
    cases q1 with
    | nil => simp at hlen2
    | @cons _ _ _ hadj2 q2 =>
      cases q2 with
      | nil => exact ⟨u, hadj2.symm, hadj1⟩
      | cons _ _ =>
        simp only [Walk.length_cons] at hlen2
        omega

/-- Properties of $L^*(x, w^*)$ and the forced equalities $|N(x)| = 2$, $|L^*(x, w^*)| = 1$,
$|B_1(x) \cap N(u^*)| \le 2$, and $\mathcal{L}(G) = U_0 \cup L^*(x, w^*)$ whenever
$|A_1(x)| \ge 2$ and $w^* \in A_1(x)$ is paired with $u^* \in N(x)$. -/
lemma r1_empty_u1_forced [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) (hR1 : setR1 G = ∅) {x wStar uStar : V}
    (hx : x ∈ setR G) (hwStar : wStar ∈ setA1 G x) (huxs : uStar ∈ G.neighborSet x)
    (hwus : line G wStar uStar = line G x wStar) (ha1_ge2 : 2 ≤ (setA1 G x).ncard) :
    let U₀ := linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA1 G x ∪ linesLA2 G x ∪
      {line G x uStar}
    (∀ l ∈ linesLStarB1 G x wStar, l ∈ graphLines G ∧ x ∉ l) ∧
    (∀ v ∈ (setB1 G x ∩ G.neighborSet uStar) \ {mapF G x wStar}, G.dist wStar v = 2) ∧
    (G.neighborSet x).ncard = 2 ∧
    (linesLStarB1 G x wStar).ncard = 1 ∧
    (setB1 G x ∩ G.neighborSet uStar).ncard ≤ 2 ∧
    U₀ ∪ linesLStarB1 G x wStar = graphLines G := by
  classical
  intro U₀
  have hconn := connected_of_diam_eq_three hdiam
  have hwStarA : wStar ∈ setA G x := ((mem_setA1_iff_exists_neighbor hdiam).mp hwStar).1
  let vStar := mapF G x wStar
  have hvStar_B1 : vStar ∈ setB1 G x := (mapF_bijOn_setA1_setB1 hdiam x).mapsTo hwStar
  obtain ⟨hd_wus, -, -, hadj_vsu, -, -, -, -, -⟩ :=
    setA1_triple_props hdiam hwStar huxs hwus
  have hlstar_mem : ∀ l ∈ linesLStarB1 G x wStar, l ∈ graphLines G ∧ x ∉ l := by
    rintro l ⟨v, ⟨hvB1, hv_ne⟩, rfl⟩
    have hv2 : v ∈ distSet G x 2 := hvB1.1
    have hws_ne_v : wStar ≠ v := by
      intro h
      have d3 : G.dist x wStar = 3 := hwStarA.1
      have d2 : G.dist x v = 2 := hv2
      rw [h] at d3
      omega
    have hnot_wsv : ¬ G.Adj wStar v :=
      fun hadj ↦ hv_ne ((adj_iff_eq_mapF_of_mem_setA hdiam hwStarA hv2).mp hadj)
    have hge2 := hconn.one_lt_dist_of_ne_of_not_adj hws_ne_v hnot_wsv
    have hle3 := dist_le_three_of_diam_eq_three hdiam wStar v
    have hx_not : x ∉ line G wStar v := by
      rcases (by omega : G.dist wStar v = 2 ∨ G.dist wStar v = 3) with hd2 | hd3
      · have d1 : G.dist x wStar = 3 := hwStarA.1
        have d2 : G.dist x v = 2 := hv2
        exact not_mem_line_of_dist_two_of_ge_two hdiam hd2 (by omega) (by omega)
      · rw [mem_line_iff_dist hws_ne_v]
        have d1 : G.dist x wStar = 3 := hwStarA.1
        have d2 : G.dist wStar x = 3 := SimpleGraph.dist_comm.trans d1
        have d3 : G.dist x v = 2 := hv2
        have d4 : G.dist v x = 2 := SimpleGraph.dist_comm.trans d3
        have d5 : G.dist v wStar = 3 := SimpleGraph.dist_comm.trans hd3
        omega
    exact ⟨line_mem_graphLines hws_ne_v, hx_not⟩
  have hdist_two_on_inter :
      ∀ v ∈ (setB1 G x ∩ G.neighborSet uStar) \ {vStar}, G.dist wStar v = 2 := by
    rintro v ⟨⟨hvB1, hadj_usv⟩, hv_ne⟩
    have hv2 : v ∈ distSet G x 2 := hvB1.1
    have hws_ne_v : wStar ≠ v := by
      intro h
      have d3 : G.dist x wStar = 3 := hwStarA.1
      have d2 : G.dist x v = 2 := hv2
      rw [h] at d3
      omega
    have hnot_wsv : ¬ G.Adj wStar v :=
      fun hadj ↦ hv_ne ((adj_iff_eq_mapF_of_mem_setA hdiam hwStarA hv2).mp hadj)
    have hge2 := hconn.one_lt_dist_of_ne_of_not_adj hws_ne_v hnot_wsv
    have hle3 := dist_le_three_of_diam_eq_three hdiam wStar v
    by_contra hne2
    have hd3 : G.dist wStar v = 3 := by omega
    have hwu_ne : wStar ≠ uStar := by
      intro h
      rw [h, SimpleGraph.dist_self] at hd_wus
      omega
    have hv_in_wu : v ∈ line G wStar uStar := by
      rw [mem_line_iff_dist hwu_ne]
      right
      right
      have d1 : G.dist uStar v = 1 := dist_eq_one_iff_adj.mpr hadj_usv
      omega
    have hv_in_xvs : v ∈ line G x vStar :=
      (mapF_spec hwStarA).2.1.symm ▸ (hwus ▸ hv_in_wu)
    exact not_mem_line_of_mem_distSet hdiam (Or.inl rfl) (mapF_spec hwStarA).1 hv2
      (Ne.symm hv_ne) hv_in_xvs
  have hlstar_pos : 1 ≤ (linesLStarB1 G x wStar).ncard := by
    have hB1_card : (setB1 G x).ncard = (setA1 G x).ncard :=
      (mapF_bijOn_setA1_setB1 hdiam x).ncard_eq.symm
    have hd := Set.ncard_sdiff_singleton_add_one hvStar_B1
    obtain ⟨v₀, hv₀⟩ : (setB1 G x \ {vStar}).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨line G wStar v₀, v₀, hv₀, rfl⟩
  have hinter_bound :
      (setB1 G x ∩ G.neighborSet uStar).ncard ≤ (linesLStarB1 G x wStar).ncard + 1 := by
    let S_in := (setB1 G x ∩ G.neighborSet uStar) \ {vStar}
    have hinj : Set.InjOn (fun v ↦ line G wStar v) S_in := by
      intro v₁ hv₁ v₂ hv₂ heq
      exact injOn_line_distSet hdiam wStar (Or.inl rfl)
        (hdist_two_on_inter v₁ hv₁) (hdist_two_on_inter v₂ hv₂) heq
    have hsub_img : (fun v ↦ line G wStar v) '' S_in ⊆ linesLStarB1 G x wStar := by
      rintro l ⟨v, ⟨⟨hvB1, -⟩, hv_ne⟩, rfl⟩
      exact ⟨v, ⟨hvB1, hv_ne⟩, rfl⟩
    have hle_img := Set.ncard_le_ncard hsub_img
    rw [hinj.ncard_image] at hle_img
    have hvs_in : vStar ∈ setB1 G x ∩ G.neighborSet uStar := ⟨hvStar_B1, hadj_vsu.symm⟩
    have hd := Set.ncard_sdiff_singleton_add_one hvs_in
    dsimp only [S_in] at hle_img
    omega
  have huStarC : uStar ∈ setC G x := ⟨huxs, wStar, hwStar, hwus⟩
  obtain ⟨hU0_sub, hU0_card⟩ := r1_empty_u0_ncard hdiam hR1 hx huStarC
  have hd_lstar_la1 := claim_r1_empty_linesLStarB1_disjoint hdiam hwStar
  have hd_U0_lstar : Disjoint U₀ (linesLStarB1 G x wStar) := by
    rw [Set.disjoint_left]
    intro l hl hlstar
    have hx_not := (hlstar_mem l hlstar).2
    rcases hl with (((hl2 | hl3) | hla1) | hla2) | rfl
    · rcases hl2 with ⟨z, -, rfl⟩
      exact hx_not (left_mem_line x z)
    · rcases hl3 with ⟨z, -, rfl⟩
      exact hx_not (left_mem_line x z)
    · exact Set.disjoint_right.mp hd_lstar_la1 hla1 hlstar
    · exact hx_not (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hla2).2
    · exact hx_not (left_mem_line x uStar)
  have hU1_sub : U₀ ∪ linesLStarB1 G x wStar ⊆ graphLines G :=
    Set.union_subset hU0_sub (fun l hl ↦ (hlstar_mem l hl).1)
  have hU1_le : (U₀ ∪ linesLStarB1 G x wStar).ncard ≤ lineCount G := Set.ncard_le_ncard hU1_sub
  rw [Set.ncard_union_eq hd_U0_lstar] at hU1_le
  dsimp only [U₀] at hU1_le
  obtain ⟨-, -, -, hla2_ge⟩ := claim_linesLA2_disjoint_and_ncard hdiam x
  have hcard_V := card_eq_sum_ncard_distSets hdiam x
  have hdeg2 := two_le_ncard_neighborSet_of_mem_setR hdiam hR1 hx
  have hmul_id :
      ((setA1 G x).ncard - 1) * ((G.neighborSet x).ncard - 2) +
        2 * (setA1 G x).ncard + (G.neighborSet x).ncard =
      (setA1 G x).ncard * (G.neighborSet x).ncard + 2 := by
    have ha : (setA1 G x).ncard - 1 + 1 = (setA1 G x).ncard := by omega
    have hb : (G.neighborSet x).ncard - 2 + 2 = (G.neighborSet x).ncard := by omega
    calc
      ((setA1 G x).ncard - 1) * ((G.neighborSet x).ncard - 2) +
          2 * (setA1 G x).ncard + (G.neighborSet x).ncard
        = ((setA1 G x).ncard - 1) * ((G.neighborSet x).ncard - 2) +
            2 * ((setA1 G x).ncard - 1 + 1) + ((G.neighborSet x).ncard - 2 + 2) := by
          rw [ha, hb]
      _ = ((setA1 G x).ncard - 1 + 1) * ((G.neighborSet x).ncard - 2 + 2) + 2 := by ring
      _ = (setA1 G x).ncard * (G.neighborSet x).ncard + 2 := by rw [ha, hb]
  have hprod_zero : ((setA1 G x).ncard - 1) * ((G.neighborSet x).ncard - 2) = 0 := by omega
  have hdeg_eq2 : (G.neighborSet x).ncard = 2 := by
    rcases Nat.mul_eq_zero.mp hprod_zero with h1 | h2
    · omega
    · omega
  have hlstar_eq1 : (linesLStarB1 G x wStar).ncard = 1 := by omega
  have hinter_le2 : (setB1 G x ∩ G.neighborSet uStar).ncard ≤ 2 := by omega
  have hU1_all : U₀ ∪ linesLStarB1 G x wStar = graphLines G := by
    refine Set.eq_of_subset_of_ncard_le hU1_sub ?_
    rw [Set.ncard_union_eq hd_U0_lstar]
    dsimp only [U₀]
    change lineCount G ≤ _
    omega
  exact ⟨hlstar_mem, hdist_two_on_inter, hdeg_eq2, hlstar_eq1, hinter_le2, hU1_all⟩

/-- Every $v \in B_1(x)$ has a unique neighbor $u \in N(x)$, and its preimage
$w \in A_1(x)$ under `mapF G x` satisfies $\overline{wu} = \overline{xw}$. -/
lemma exists_setA1_preimage_of_mem_setB1 (hdiam : G.diam = 3) {x v : V}
    (hv : v ∈ setB1 G x) :
    ∃ w ∈ setA1 G x, mapF G x w = v ∧
      ∃ u ∈ G.neighborSet x, line G w u = line G x w ∧
        G.neighborSet v ∩ G.neighborSet x = {u} := by
  obtain ⟨w, hw, hw_map⟩ := (mapF_bijOn_setA1_setB1 hdiam x).surjOn hv
  obtain ⟨_, u, hux, hwu_eq⟩ := (mem_setA1_iff_exists_neighbor hdiam).mp hw
  have htp := setA1_triple_props hdiam hw hux hwu_eq
  rw [hw_map] at htp
  exact ⟨w, hw, hw_map, u, hux, hwu_eq, htp.2.2.2.2.1⟩

/-- If $G$ has diameter 3, $\ell(G) < |V|$, $R_1 = \emptyset$, $x \in R$ maximizes
$|A(\cdot)|$ over $R$, and $A_1(x) \neq \emptyset$, then $|A_1(x)| = 2$. -/
theorem claim_r1_empty_setA1_ncard_eq_two [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) (hR1 : setR1 G = ∅) {x : V}
    (hx : x ∈ setR G) (hmax : ∀ y ∈ setR G, (setA G y).ncard ≤ (setA G x).ncard)
    (hA1 : (setA1 G x).Nonempty) :
    (setA1 G x).ncard = 2 := by
  classical
  have hpos : 1 ≤ (setA1 G x).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hA1
  have hne1 := claim_r1_empty_setA1_ncard_ne_one hdiam hlt hR1 hx hmax
  have hge2 : 2 ≤ (setA1 G x).ncard := by omega
  by_contra hne2
  have hge3 : 3 ≤ (setA1 G x).ncard := by omega
  rcases hA1 with ⟨w₀, hw₀⟩
  obtain ⟨_, u₀, hu₀x, hw0u0⟩ := (mem_setA1_iff_exists_neighbor hdiam).mp hw₀
  obtain ⟨-, -, hdeg_eq2, -, -, -⟩ :=
    r1_empty_u1_forced hdiam hlt hR1 hx hw₀ hu₀x hw0u0 hge2
  obtain ⟨u₁, u₂, hu12_ne, hNx_pair⟩ := Set.ncard_eq_two.mp hdeg_eq2
  have hB1_cov :
      setB1 G x ⊆ (setB1 G x ∩ G.neighborSet u₁) ∪ (setB1 G x ∩ G.neighborSet u₂) := by
    intro v hv
    obtain ⟨_, _, _, u, hux, _, hNv⟩ := exists_setA1_preimage_of_mem_setB1 hdiam hv
    have hm : u ∈ G.neighborSet v ∩ G.neighborSet x := by simp [hNv]
    rw [hNx_pair] at hux
    rcases hux with rfl | rfl
    · exact Or.inl ⟨hv, hm.1.symm⟩
    · exact Or.inr ⟨hv, hm.1.symm⟩
  have hB1_card : (setB1 G x).ncard = (setA1 G x).ncard :=
    (mapF_bijOn_setA1_setB1 hdiam x).ncard_eq.symm
  have hunion_le := (Set.ncard_le_ncard hB1_cov).trans (Set.ncard_union_le _ _)
  have hex_uStar : ∃ uStar u : V, uStar ≠ u ∧ G.neighborSet x = {uStar, u} ∧
      2 ≤ (setB1 G x ∩ G.neighborSet uStar).ncard := by
    rcases (by omega : 2 ≤ (setB1 G x ∩ G.neighborSet u₁).ncard ∨
        2 ≤ (setB1 G x ∩ G.neighborSet u₂).ncard) with h1 | h2
    · exact ⟨u₁, u₂, hu12_ne, hNx_pair, h1⟩
    · refine ⟨u₂, u₁, hu12_ne.symm, ?_, h2⟩
      rw [hNx_pair]
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
  obtain ⟨uStar, u, hu_ne, hNx_eq, hinter_ge2⟩ := hex_uStar
  obtain ⟨vStar0, hvStar0_mem⟩ : (setB1 G x ∩ G.neighborSet uStar).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨wStar, hwStar, hwStar_map, u_ws, _, hwus_eq0, hNvs_inter⟩ :=
    exists_setA1_preimage_of_mem_setB1 hdiam hvStar0_mem.1
  have hu_ws_eq : uStar = u_ws := by
    have hm : uStar ∈ G.neighborSet vStar0 ∩ G.neighborSet x :=
      ⟨hvStar0_mem.2.symm, by simp [hNx_eq]⟩
    rw [hNvs_inter, Set.mem_singleton_iff] at hm
    exact hm
  have hwus_eq : line G wStar uStar = line G x wStar := hu_ws_eq ▸ hwus_eq0
  have huxs : uStar ∈ G.neighborSet x := by simp [hNx_eq]
  have hux : u ∈ G.neighborSet x := by simp [hNx_eq]
  obtain ⟨hlstar_mem, hdist_two_inter, -, hlstar_eq1, hinter_le2, hU1_all⟩ :=
    r1_empty_u1_forced hdiam hlt hR1 hx hwStar huxs hwus_eq hge2
  have hinter_eq2 : (setB1 G x ∩ G.neighborSet uStar).ncard = 2 := by omega
  let vStar := mapF G x wStar
  have hvStar_eq : vStar = vStar0 := hwStar_map
  have hvStar_in : vStar ∈ setB1 G x ∩ G.neighborSet uStar := hvStar_eq ▸ hvStar0_mem
  have hd_diff1 := Set.ncard_sdiff_singleton_add_one hvStar_in
  obtain ⟨v, ⟨hv_B1, hadj_usv⟩, hv_ne_vs⟩ :
      ((setB1 G x ∩ G.neighborSet uStar) \ {vStar}).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  have hd_wsv : G.dist wStar v = 2 :=
    hdist_two_inter v ⟨⟨hv_B1, hadj_usv⟩, hv_ne_vs⟩
  have hlstar_single : linesLStarB1 G x wStar = {line G wStar v} := by
    obtain ⟨l₀, hl₀⟩ := Set.ncard_eq_one.mp hlstar_eq1
    have hm : line G wStar v ∈ linesLStarB1 G x wStar := ⟨v, ⟨hv_B1, hv_ne_vs⟩, rfl⟩
    rw [hl₀, Set.mem_singleton_iff] at hm
    exact hm ▸ hl₀
  have hdiff_B1 : (setB1 G x \ (setB1 G x ∩ G.neighborSet uStar)).Nonempty := by
    have hsub : setB1 G x ∩ G.neighborSet uStar ⊆ setB1 G x := Set.inter_subset_left
    have hun := Set.sdiff_union_of_subset hsub
    have hd_disj :
        Disjoint (setB1 G x \ (setB1 G x ∩ G.neighborSet uStar))
          (setB1 G x ∩ G.neighborSet uStar) :=
      Set.disjoint_left.mpr (fun _ h1 h2 ↦ h1.2 h2)
    have hc := Set.ncard_union_eq hd_disj
    rw [hun] at hc
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  rcases hdiff_B1 with ⟨v', hv'_B1, hv'_not_in⟩
  have hnot_usv' : ¬ G.Adj uStar v' := fun hadj ↦ hv'_not_in ⟨hv'_B1, hadj⟩
  obtain ⟨w', hw', hw'_map, u_w', hu_w'_x, hw'u_eq0, hNv'_inter⟩ :=
    exists_setA1_preimage_of_mem_setB1 hdiam hv'_B1
  have hu_w'_eq : u_w' = u := by
    have hm : u_w' ∈ G.neighborSet v' ∩ G.neighborSet x := by simp [hNv'_inter]
    rw [hNx_eq] at hu_w'_x
    rcases hu_w'_x with rfl | rfl
    · exact absurd hm.1.symm hnot_usv'
    · rfl
  have hw'u_eq : line G w' u = line G x w' := hu_w'_eq ▸ hw'u_eq0
  obtain ⟨hd_wus, -, -, -, -, -, hNws3, -, -⟩ :=
    setA1_triple_props hdiam hwStar huxs hwus_eq
  obtain ⟨hd_w'u, -, -, -, -, -, hNw'3, -, -⟩ :=
    setA1_triple_props hdiam hw' hux hw'u_eq
  have hm_u1 : u ∈ G.neighborSet x \ {uStar} := ⟨hux, hu_ne.symm⟩
  have hm_u2 : uStar ∈ G.neighborSet x \ {u} := ⟨huxs, hu_ne⟩
  have hd_ws_u : G.dist wStar u = 3 := (hNws3.symm ▸ hm_u1).1
  have hd_w'_us : G.dist w' uStar = 3 := (hNw'3.symm ▸ hm_u2).1
  have hwStarA : wStar ∈ setA G x := ((mem_setA1_iff_exists_neighbor hdiam).mp hwStar).1
  have hw'A : w' ∈ setA G x := ((mem_setA1_iff_exists_neighbor hdiam).mp hw').1
  have hww' : wStar ≠ w' := by
    intro h
    rw [h] at hd_wus
    omega
  have hv_ne_v' : v ≠ v' := fun h ↦ hnot_usv' (h ▸ hadj_usv)
  have hconn := connected_of_diam_eq_three hdiam
  have hge2_w'v : 2 ≤ G.dist w' v := by
    have hnot_adj : ¬ G.Adj w' v := fun hadj ↦
      hv_ne_v' (((adj_iff_eq_mapF_of_mem_setA hdiam hw'A hv_B1.1).mp hadj).trans hw'_map)
    have hne_wv : w' ≠ v := by
      intro h
      have d3 : G.dist x w' = 3 := hw'A.1
      have d2 : G.dist x v = 2 := hv_B1.1
      rw [h] at d3
      omega
    exact hconn.one_lt_dist_of_ne_of_not_adj hne_wv hnot_adj
  let l := line G wStar w'
  have hx_not_l : x ∉ l := by
    have h1 : wStar ≠ x := by
      intro h
      have d3 : G.dist x wStar = 3 := hwStarA.1
      rw [h, SimpleGraph.dist_self] at d3
      omega
    have h2 : w' ≠ x := by
      intro h
      have d3 : G.dist x w' = 3 := hw'A.1
      rw [h, SimpleGraph.dist_self] at d3
      omega
    exact not_mem_line_of_dist_eq hdiam hww' h1 h2 hwStarA.1 hw'A.1 (Or.inr rfl)
  have hl_in_all : l ∈ graphLines G := line_mem_graphLines hww'
  rw [← hU1_all, hlstar_single] at hl_in_all
  have hex_hit : ∃ z ∈ l, z = uStar ∨ z = u ∨ z = v := by
    rcases hl_in_all with (((((hl2 | hl3) | hla1) | hla2) | heq_us) | heq_st)
    · rcases hl2 with ⟨z, -, hz_eq⟩
      dsimp only at hz_eq
      exact False.elim (hx_not_l (hz_eq ▸ left_mem_line x z))
    · rcases hl3 with ⟨z, -, hz_eq⟩
      dsimp only at hz_eq
      exact False.elim (hx_not_l (hz_eq ▸ left_mem_line x z))
    · rcases hla1 with ⟨w₁, _, u', ⟨_, hu'x⟩, hwu'_eq⟩
      rw [hNx_eq] at hu'x
      rcases hu'x with rfl | rfl
      · exact ⟨u', hwu'_eq ▸ right_mem_line w₁ u', Or.inl rfl⟩
      · exact ⟨u', hwu'_eq ▸ right_mem_line w₁ u', Or.inr (Or.inl rfl)⟩
    · exact False.elim (hx_not_l (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hla2).2)
    · exact False.elim (hx_not_l (heq_us ▸ left_mem_line x uStar))
    · rw [Set.mem_singleton_iff] at heq_st
      exact ⟨v, heq_st ▸ right_mem_line wStar v, Or.inr (Or.inr rfl)⟩
  have hadj_wsw' : G.Adj wStar w' := by
    rcases hex_hit with ⟨z, hz_l, hz_cases⟩
    rw [mem_line_iff_dist hww'] at hz_l
    have hpos_w : 0 < G.dist wStar w' := hconn.pos_dist_of_ne hww'
    have hle3_w : G.dist wStar w' ≤ 3 := dist_le_three_of_diam_eq_three hdiam wStar w'
    have hc_ww : G.dist w' wStar = G.dist wStar w' := SimpleGraph.dist_comm
    rcases hz_cases with rfl | rfl | rfl
    · have d1 : G.dist z wStar = 2 := SimpleGraph.dist_comm.trans hd_wus
      have d2 : G.dist w' z = 3 := hd_w'_us
      have d3 : G.dist z w' = 3 := SimpleGraph.dist_comm.trans d2
      exact dist_eq_one_iff_adj.mp (by omega)
    · have d1 : G.dist z wStar = 3 := SimpleGraph.dist_comm.trans hd_ws_u
      have d2 : G.dist w' z = 2 := hd_w'u
      have d3 : G.dist z w' = 2 := SimpleGraph.dist_comm.trans d2
      exact dist_eq_one_iff_adj.mp (by omega)
    · have d1 : G.dist z wStar = 2 := SimpleGraph.dist_comm.trans hd_wsv
      have d2 : G.dist w' z ≤ 3 := dist_le_three_of_diam_eq_three hdiam w' z
      have d3 : G.dist z w' = G.dist w' z := SimpleGraph.dist_comm
      exact dist_eq_one_iff_adj.mp (by omega)
  have hwu_ne : wStar ≠ uStar := by
    intro h
    rw [h, SimpleGraph.dist_self] at hd_wus
    omega
  have hw'_in_wu : w' ∈ line G wStar uStar := by
    rw [mem_line_iff_dist hwu_ne]
    left
    have d1 : G.dist w' wStar = 1 := dist_eq_one_iff_adj.mpr hadj_wsw'.symm
    omega
  exact not_mem_line_of_mem_distSet hdiam (Or.inr rfl) hwStarA.1 hw'A.1 hww'
    (hwus_eq ▸ hw'_in_wu)

/-- Complete structural summary when $R_1 = \emptyset$, $x \in R$, and
$A_1(x) = \{w^*, \hat{w}\}$. -/
private lemma r1_empty_a1_two_setup [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) (hR1 : setR1 G = ∅) {x wStar wHat : V}
    (hx : x ∈ setR G) (hw_ne : wStar ≠ wHat) (hA1_eq : setA1 G x = {wStar, wHat}) :
    ∃ uStar u : V,
      let vStar := mapF G x wStar
      let vHat := mapF G x wHat
      let U₀ := linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA1 G x ∪ linesLA2 G x ∪
        {line G x uStar}
      uStar ≠ u ∧
      G.neighborSet x = {uStar, u} ∧
      ¬ G.Adj u uStar ∧
      G.dist u uStar = 2 ∧
      vStar ≠ vHat ∧
      setB1 G x = {vStar, vHat} ∧
      line G wStar uStar = line G x wStar ∧
      line G wHat uStar = line G x wHat ∧
      G.Adj vStar uStar ∧
      G.Adj vHat uStar ∧
      ¬ G.Adj vStar u ∧
      ¬ G.Adj vHat u ∧
      G.dist vStar u = 2 ∧
      G.dist vHat u = 2 ∧
      G.dist wStar uStar = 2 ∧
      G.dist wHat uStar = 2 ∧
      G.dist wStar u = 3 ∧
      G.dist wHat u = 3 ∧
      G.dist wStar vHat = 2 ∧
      linesLStarB1 G x wStar = {line G wStar vHat} ∧
      linesLA1 G x = {line G wStar u, line G wHat u} ∧
      U₀ ∪ {line G wStar vHat} = graphLines G ∧
      (∀ l ∈ graphLines G, x ∈ l ∨ uStar ∉ l) := by
  classical
  have hwStar : wStar ∈ setA1 G x := by simp [hA1_eq]
  have hwHat : wHat ∈ setA1 G x := by simp [hA1_eq]
  obtain ⟨hwStarA, uStar, huxs, hwus_eq⟩ := (mem_setA1_iff_exists_neighbor hdiam).mp hwStar
  have ha1_card : (setA1 G x).ncard = 2 := by rw [hA1_eq, Set.ncard_pair hw_ne]
  obtain ⟨hlstar_mem, hdist_two_inter, hdeg_eq2, hlstar_eq1, -, hU1_all⟩ :=
    r1_empty_u1_forced hdiam hlt hR1 hx hwStar huxs hwus_eq (by omega)
  have hex_u : ∃ u : V, u ≠ uStar ∧ G.neighborSet x = {uStar, u} := by
    have hd := Set.ncard_sdiff_singleton_add_one huxs
    obtain ⟨u, hu_eq⟩ := Set.ncard_eq_one.mp (by omega : (G.neighborSet x \ {uStar}).ncard = 1)
    have hu_mem : u ∈ G.neighborSet x \ {uStar} := by simp [hu_eq]
    refine ⟨u, hu_mem.2, ?_⟩
    ext z
    refine ⟨fun hz ↦ ?_, ?_⟩
    · by_cases hzu : z = uStar
      · exact Or.inl hzu
      · have hzm : z ∈ G.neighborSet x \ {uStar} := ⟨hz, hzu⟩
        rw [hu_eq, Set.mem_singleton_iff] at hzm
        exact Or.inr hzm
    · rintro (rfl | rfl)
      · exact huxs
      · exact hu_mem.1
  obtain ⟨u, hu_ne, hNx_eq⟩ := hex_u
  have hux : u ∈ G.neighborSet x := by simp [hNx_eq]
  let vStar := mapF G x wStar
  let vHat := mapF G x wHat
  have hv_ne : vStar ≠ vHat := fun h ↦
    hw_ne ((mapF_bijOn_setA1_setB1 hdiam x).injOn hwStar hwHat h)
  have hB1_eq : setB1 G x = {vStar, vHat} := by
    rw [← (mapF_bijOn_setA1_setB1 hdiam x).image_eq, hA1_eq, Set.image_pair]
  obtain ⟨hd_wus, -, -, hadj_vsu, -, -, hNws3, hno_adj_us, hN_sub_vs2⟩ :=
    setA1_triple_props hdiam hwStar huxs hwus_eq
  have hnot_uu : ¬ G.Adj u uStar := fun h ↦ hno_adj_us u hux h.symm
  have hconn := connected_of_diam_eq_three hdiam
  have hd_uu : G.dist u uStar = 2 := by
    have hge := hconn.one_lt_dist_of_ne_of_not_adj hu_ne hnot_uu
    have hle := dist_le
      (Walk.cons ((G.mem_neighborSet _ _).mp hux).symm
        (Walk.cons ((G.mem_neighborSet _ _).mp huxs) Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hle
    omega
  have hm_u0 : u ∈ G.neighborSet x \ {uStar} := ⟨hux, hu_ne⟩
  have hd_ws_u : G.dist wStar u = 3 := (hNws3.symm ▸ hm_u0).1
  have hd_vs_u : G.dist vStar u = 2 := hN_sub_vs2 ⟨hux, hu_ne⟩
  have hnot_vsu : ¬ G.Adj vStar u := fun h ↦
    absurd ((dist_eq_one_iff_adj.mpr h).symm.trans hd_vs_u) (by decide)
  have hlstar_eq : linesLStarB1 G x wStar = {line G wStar vHat} := by
    have hdiff_eq : setB1 G x \ {vStar} = {vHat} := by
      ext z
      simp only [hB1_eq, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hz, hne⟩ ↦ hz.resolve_left hne, fun hz ↦ ⟨Or.inr hz, hz ▸ hv_ne.symm⟩⟩
    rw [linesLStarB1_def, hdiff_eq, Set.image_singleton]
  have hu_not_C : u ∉ setC G x := by
    intro huC
    have hxu_ne : x ≠ u := (hux : G.Adj x u).ne
    have hxus_ne : x ≠ uStar := (huxs : G.Adj x uStar).ne
    have hws_in_xus : wStar ∈ line G x uStar := by
      rw [mem_line_iff_dist hxus_ne]
      right
      right
      have d1 : G.dist x uStar = 1 := dist_eq_one_iff_adj.mpr huxs
      have d2 : G.dist uStar wStar = 2 := SimpleGraph.dist_comm.trans hd_wus
      have d3 : G.dist x wStar = 3 := hwStarA.1
      omega
    have hws_not_xu : wStar ∉ line G x u := by
      rw [mem_line_iff_dist hxu_ne]
      have d1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hux
      have d2 : G.dist x wStar = 3 := hwStarA.1
      have d3 : G.dist wStar x = 3 := SimpleGraph.dist_comm.trans d2
      have d4 : G.dist u wStar = 3 := SimpleGraph.dist_comm.trans hd_ws_u
      omega
    have hxu_in : line G x u ∈ graphLines G := line_mem_graphLines hxu_ne
    rw [← hU1_all] at hxu_in
    rcases hxu_in with ((hl_four | heq_xus) | hlstar)
    · exact claim_r1_empty_line_notMem_of_mem_setC hdiam hR1 hx huC hl_four
    · rw [Set.mem_singleton_iff] at heq_xus
      exact hws_not_xu (heq_xus ▸ hws_in_xus)
    · exact (hlstar_mem _ hlstar).2 (left_mem_line x u)
  obtain ⟨_, u_wh, hu_wh_x, hwh_u_eq0⟩ := (mem_setA1_iff_exists_neighbor hdiam).mp hwHat
  have hu_wh_eq : u_wh = uStar := by
    rw [hNx_eq] at hu_wh_x
    rcases hu_wh_x with rfl | rfl
    · rfl
    · exact False.elim (hu_not_C ⟨hux, wHat, hwHat, hwh_u_eq0⟩)
  have hwh_us_eq : line G wHat uStar = line G x wHat := hu_wh_eq ▸ hwh_u_eq0
  obtain ⟨hd_whus, -, -, hadj_vhu, -, -, hNwh3, -, hN_sub_vh2⟩ :=
    setA1_triple_props hdiam hwHat huxs hwh_us_eq
  have hd_wh_u : G.dist wHat u = 3 := (hNwh3.symm ▸ hm_u0).1
  have hd_vh_u : G.dist vHat u = 2 := hN_sub_vh2 ⟨hux, hu_ne⟩
  have hnot_vhu : ¬ G.Adj vHat u := fun h ↦
    absurd ((dist_eq_one_iff_adj.mpr h).symm.trans hd_vh_u) (by decide)
  have hvHat_B1 : vHat ∈ setB1 G x := by simp [hB1_eq]
  have hd_ws_vh : G.dist wStar vHat = 2 :=
    hdist_two_inter vHat ⟨⟨hvHat_B1, hadj_vhu.symm⟩, hv_ne.symm⟩
  have hNx_diff_u : G.neighborSet x \ {uStar} = {u} := by
    ext z
    simp only [hNx_eq, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hz, hne⟩ ↦ hz.resolve_left hne, fun hz ↦ ⟨Or.inr hz, hz ▸ hu_ne⟩⟩
  have hla1_eq : linesLA1 G x = {line G wStar u, line G wHat u} := by
    ext l
    simp only [linesLA1_def, hA1_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw_c, u', hu', rfl⟩
      rcases hw_c with rfl | rfl
      · rw [hNws3, hNx_diff_u, Set.mem_singleton_iff] at hu'
        exact Or.inl (congr_arg (line G w) hu')
      · rw [hNwh3, hNx_diff_u, Set.mem_singleton_iff] at hu'
        exact Or.inr (congr_arg (line G w) hu')
    · rintro (rfl | rfl)
      · exact ⟨wStar, Or.inl rfl, u, hNws3.symm ▸ hm_u0, rfl⟩
      · exact ⟨wHat, Or.inr rfl, u, hNwh3.symm ▸ hm_u0, rfl⟩
  have hU1_eq' :
      (linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA1 G x ∪ linesLA2 G x ∪
        {line G x uStar}) ∪ {line G wStar vHat} = graphLines G := by
    rw [← hlstar_eq]
    exact hU1_all
  have hus_not_lstar : uStar ∉ line G wStar vHat := by
    have hws_ne_vh : wStar ≠ vHat := by
      intro h
      rw [h, SimpleGraph.dist_self] at hd_ws_vh
      omega
    rw [mem_line_iff_dist hws_ne_vh]
    have d1 : G.dist uStar wStar = 2 := SimpleGraph.dist_comm.trans hd_wus
    have d2 : G.dist uStar vHat = 1 := dist_eq_one_iff_adj.mpr hadj_vhu.symm
    have d3 : G.dist vHat uStar = 1 := dist_eq_one_iff_adj.mpr hadj_vhu
    omega
  have hall_or : ∀ l ∈ graphLines G, x ∈ l ∨ uStar ∉ l := by
    intro l hl
    rw [← hU1_eq'] at hl
    rcases hl with (((((hl2 | hl3) | hla1) | hla2) | rfl) | rfl)
    · rcases hl2 with ⟨z, -, rfl⟩
      exact Or.inl (left_mem_line x z)
    · rcases hl3 with ⟨z, -, rfl⟩
      exact Or.inl (left_mem_line x z)
    · rw [hla1_eq] at hla1
      rcases hla1 with rfl | rfl
      · exact Or.inr (uStar_notMem_line_wStar_of_ne hdiam hwStar huxs hwus_eq hux hu_ne)
      · exact Or.inr (uStar_notMem_line_wStar_of_ne hdiam hwHat huxs hwh_us_eq hux hu_ne)
    · exact Or.inl (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hla2).2
    · exact Or.inl (left_mem_line x uStar)
    · exact Or.inr hus_not_lstar
  exact ⟨uStar, u, hu_ne.symm, hNx_eq, hnot_uu, hd_uu, hv_ne, hB1_eq, hwus_eq, hwh_us_eq,
    hadj_vsu, hadj_vhu, hnot_vsu, hnot_vhu, hd_vs_u, hd_vh_u, hd_wus, hd_whus, hd_ws_u, hd_wh_u,
    hd_ws_vh, hlstar_eq, hla1_eq, hU1_eq', hall_or⟩

/-- If $G$ has diameter 3, $\ell(G) < |V|$, $R_1 = \emptyset$, $x \in R$,
$N(x) = \{u, u^*\}$, and $A_1(x) = \{w^*, \hat{w}\}$, then
$N^2(x) \setminus \{f(w^*), f(\hat{w})\} \subseteq \overline{uu^*}$. -/
theorem claim_r1_empty_distSet_two_diff_subset_line [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) (hR1 : setR1 G = ∅) {x u uStar wStar wHat : V}
    (hx : x ∈ setR G) (hu_ne : u ≠ uStar) (hNx : G.neighborSet x = {u, uStar})
    (hw_ne : wStar ≠ wHat) (hA1_eq : setA1 G x = {wStar, wHat}) :
    distSet G x 2 \ {mapF G x wStar, mapF G x wHat} ⊆ line G u uStar := by
  obtain ⟨uStar₀, u₀, hu0_ne, hNx0, hnot_uu0, hd_uu0, _, _, _, _, _, _, _, _, _, _,
      hd_ws_us0, hd_wh_us0, hd_ws_u0, hd_wh_u0, _, _, hla1_eq, hU1_eq, -⟩ :=
    r1_empty_a1_two_setup hdiam hlt hR1 hx hw_ne hA1_eq
  have hline_uu_eq : line G u uStar = line G u₀ uStar₀ := by
    have hpair : ({u, uStar} : Set V) = {uStar₀, u₀} := hNx.symm.trans hNx0
    have hu_in : u ∈ ({uStar₀, u₀} : Set V) := hpair ▸ Set.mem_insert u _
    have hus_in : uStar ∈ ({uStar₀, u₀} : Set V) :=
      hpair ▸ Set.mem_insert_of_mem u (Set.mem_singleton uStar)
    rcases hu_in with rfl | rfl
    · rcases hus_in with rfl | rfl
      · exact absurd rfl hu_ne
      · exact line_comm u uStar
    · rcases hus_in with rfl | rfl
      · rfl
      · exact absurd rfl hu_ne
  rw [hline_uu_eq]
  rintro v₀ ⟨hv₀2, hv₀_not⟩
  by_contra hv₀_not_line
  have hconn := connected_of_diam_eq_three hdiam
  obtain ⟨u_nb, hadj_v0_nb, hu_nb_x⟩ := exists_common_neighbor_of_mem_distSet_two hdiam hv₀2
  have hv₀_ne_u0 : v₀ ≠ u₀ := by
    intro h
    have d2 : G.dist x v₀ = 2 := hv₀2
    have d1 : G.dist x u₀ = 1 :=
      dist_eq_one_iff_adj.mpr ((G.mem_neighborSet x u₀).mp (by simp [hNx0]))
    rw [h] at d2
    omega
  have hv₀_ne_us0 : v₀ ≠ uStar₀ := by
    intro h
    have d2 : G.dist x v₀ = 2 := hv₀2
    have d1 : G.dist x uStar₀ = 1 :=
      dist_eq_one_iff_adj.mpr ((G.mem_neighborSet x uStar₀).mp (by simp [hNx0]))
    rw [h] at d2
    omega
  have hex_u' : ∃ u' ∈ G.neighborSet x, G.dist v₀ u' = 2 := by
    rw [hNx0] at hu_nb_x
    rcases hu_nb_x with rfl | rfl
    · refine ⟨u₀, by simp [hNx0], ?_⟩
      have hpos := hconn.pos_dist_of_ne hv₀_ne_u0
      have hle3 := dist_le_three_of_diam_eq_three hdiam v₀ u₀
      by_contra hne2
      apply hv₀_not_line
      rw [mem_line_iff_dist hu0_ne.symm]
      have d1 : G.dist v₀ u_nb = 1 := dist_eq_one_iff_adj.mpr hadj_v0_nb
      have d2 : G.dist u_nb v₀ = 1 := SimpleGraph.dist_comm.trans d1
      have dc : G.dist u₀ v₀ = G.dist v₀ u₀ := SimpleGraph.dist_comm
      omega
    · refine ⟨uStar₀, by simp [hNx0], ?_⟩
      have hpos := hconn.pos_dist_of_ne hv₀_ne_us0
      have hle3 := dist_le_three_of_diam_eq_three hdiam v₀ uStar₀
      by_contra hne2
      apply hv₀_not_line
      rw [mem_line_iff_dist hu0_ne.symm]
      have d1 : G.dist v₀ u_nb = 1 := dist_eq_one_iff_adj.mpr hadj_v0_nb
      have d2 : G.dist u_nb v₀ = 1 := SimpleGraph.dist_comm.trans d1
      have dc : G.dist uStar₀ v₀ = G.dist v₀ uStar₀ := SimpleGraph.dist_comm
      omega
  rcases hex_u' with ⟨u', hu'x, hd_v0_u'⟩
  let l := line G v₀ u'
  have hv0_ne_u' : v₀ ≠ u' := by
    intro h
    rw [h, SimpleGraph.dist_self] at hd_v0_u'
    omega
  have hx_not_l : x ∉ l := by
    rw [mem_line_iff_dist hv0_ne_u']
    have d1 : G.dist x v₀ = 2 := hv₀2
    have d2 : G.dist v₀ x = 2 := SimpleGraph.dist_comm.trans d1
    have d3 : G.dist x u' = 1 := dist_eq_one_iff_adj.mpr hu'x
    have d4 : G.dist u' x = 1 := SimpleGraph.dist_comm.trans d3
    omega
  have hwStarA : wStar ∈ setA G x :=
    ((mem_setA1_iff_exists_neighbor hdiam).mp (by simp [hA1_eq])).1
  have hwHatA : wHat ∈ setA G x :=
    ((mem_setA1_iff_exists_neighbor hdiam).mp (by simp [hA1_eq])).1
  have hws_not_l : wStar ∉ l := by
    have hge_v0 : 2 ≤ G.dist wStar v₀ := by
      have hnot_adj : ¬ G.Adj wStar v₀ := fun hadj ↦
        hv₀_not (Or.inl ((adj_iff_eq_mapF_of_mem_setA hdiam hwStarA hv₀2).mp hadj))
      have hne_wv : wStar ≠ v₀ := by
        intro h
        have d3 : G.dist x wStar = 3 := hwStarA.1
        have d2 : G.dist x v₀ = 2 := hv₀2
        rw [h] at d3
        omega
      exact hconn.one_lt_dist_of_ne_of_not_adj hne_wv hnot_adj
    have hge_u' : 2 ≤ G.dist wStar u' := by
      rw [hNx0] at hu'x
      rcases hu'x with rfl | rfl
      · omega
      · omega
    exact not_mem_line_of_dist_two_of_ge_two hdiam hd_v0_u' hge_v0 hge_u'
  have hwh_not_l : wHat ∉ l := by
    have hge_v0 : 2 ≤ G.dist wHat v₀ := by
      have hnot_adj : ¬ G.Adj wHat v₀ := fun hadj ↦
        hv₀_not (Or.inr ((adj_iff_eq_mapF_of_mem_setA hdiam hwHatA hv₀2).mp hadj))
      have hne_wv : wHat ≠ v₀ := by
        intro h
        have d3 : G.dist x wHat = 3 := hwHatA.1
        have d2 : G.dist x v₀ = 2 := hv₀2
        rw [h] at d3
        omega
      exact hconn.one_lt_dist_of_ne_of_not_adj hne_wv hnot_adj
    have hge_u' : 2 ≤ G.dist wHat u' := by
      rw [hNx0] at hu'x
      rcases hu'x with rfl | rfl
      · omega
      · omega
    exact not_mem_line_of_dist_two_of_ge_two hdiam hd_v0_u' hge_v0 hge_u'
  have hl_in_all : l ∈ graphLines G := line_mem_graphLines hv0_ne_u'
  rw [← hU1_eq] at hl_in_all
  rcases hl_in_all with (((((hl2 | hl3) | hla1) | hla2) | heq_us) | heq_st)
  · rcases hl2 with ⟨z, -, hz_eq⟩
    dsimp only at hz_eq
    exact hx_not_l (hz_eq ▸ left_mem_line x z)
  · rcases hl3 with ⟨z, -, hz_eq⟩
    dsimp only at hz_eq
    exact hx_not_l (hz_eq ▸ left_mem_line x z)
  · rw [hla1_eq] at hla1
    rcases hla1 with heq | heq
    · exact hws_not_l (heq ▸ left_mem_line wStar u₀)
    · exact hwh_not_l (heq ▸ left_mem_line wHat u₀)
  · exact hx_not_l (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hla2).2
  · rw [Set.mem_singleton_iff] at heq_us
    exact hx_not_l (heq_us ▸ left_mem_line x uStar₀)
  · rw [Set.mem_singleton_iff] at heq_st
    exact hws_not_l (heq_st ▸ left_mem_line wStar (mapF G x wHat))

/-- If $G$ has diameter 3, $\ell(G) < |V|$, $R_1 = \emptyset$, $x \in R$ maximizes
$|A(\cdot)|$ over $R$, and $A_1(x) \neq \emptyset$, then $G$ is isomorphic to $M_{4, 2, 2}$. -/
theorem prop_r1_empty_setA1_nonempty [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) (hR1 : setR1 G = ∅) {x : V}
    (hx : x ∈ setR G) (hmax : ∀ y ∈ setR G, (setA G y).ncard ≤ (setA G x).ncard)
    (hA1 : (setA1 G x).Nonempty) :
    Nonempty (G ≃g graphM 4 [2, 2]) := by
  classical
  have ha1_2 := claim_r1_empty_setA1_ncard_eq_two hdiam hlt hR1 hx hmax hA1
  obtain ⟨wStar, wHat, hw_ne, hA1_eq⟩ := Set.ncard_eq_two.mp ha1_2
  obtain ⟨uStar, u, hus_ne_u, hNx_eq, hnot_uu, hd_uu, hv_ne, hB1_eq, hwus_eq, hwh_us_eq,
      hadj_vsu, hadj_vhu, hnot_vsu, hnot_vhu, hd_vs_u, _, hd_wus, hd_whus, hd_ws_u, hd_wh_u,
      _, _, _, hU1_eq, hall_or⟩ :=
    r1_empty_a1_two_setup hdiam hlt hR1 hx hw_ne hA1_eq
  let vStar := mapF G x wStar
  let vHat := mapF G x wHat
  have hwStar : wStar ∈ setA1 G x := by simp [hA1_eq]
  have hwHat : wHat ∈ setA1 G x := by simp [hA1_eq]
  have hwStarA : wStar ∈ setA G x := ((mem_setA1_iff_exists_neighbor hdiam).mp hwStar).1
  have hwHatA : wHat ∈ setA G x := ((mem_setA1_iff_exists_neighbor hdiam).mp hwHat).1
  have hvStar2 : vStar ∈ distSet G x 2 := (mapF_spec hwStarA).1
  have hvHat2 : vHat ∈ distSet G x 2 := (mapF_spec hwHatA).1
  have huxs : G.Adj x uStar := by
    have hm : uStar ∈ G.neighborSet x := by simp [hNx_eq]
    exact hm
  have hux : G.Adj x u := by
    have hm : u ∈ G.neighborSet x := by simp [hNx_eq]
    exact hm
  have hNx_swap : G.neighborSet x = {u, uStar} := by
    rw [hNx_eq]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hsub_uu := claim_r1_empty_distSet_two_diff_subset_line hdiam hlt hR1 hx
    hus_ne_u.symm hNx_swap hw_ne hA1_eq
  have hconn := connected_of_diam_eq_three hdiam
  obtain ⟨v, hadj_uv, hadj_vsv0⟩ := exists_common_neighbor_of_mem_distSet_two hdiam hd_vs_u
  have hadj_vsv : G.Adj vStar v := hadj_vsv0
  have hadj_vu : G.Adj v u := hadj_uv.symm
  have hv2 : v ∈ distSet G x 2 := by
    have hle2 := dist_le (Walk.cons hux (Walk.cons hadj_vu.symm Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hle2
    have hv_ne_x : v ≠ x := by
      rintro rfl
      exact absurd ((dist_eq_one_iff_adj.mpr hadj_vsv.symm).symm.trans hvStar2) (by decide)
    have hnot_xv : ¬ G.Adj x v := by
      intro hadj_xv
      have hm : v ∈ G.neighborSet x := hadj_xv
      rw [hNx_eq] at hm
      rcases hm with rfl | rfl
      · exact hnot_uu hadj_vu.symm
      · exact G.loopless.irrefl v hadj_vu
    have hge2 := hconn.one_lt_dist_of_ne_of_not_adj hv_ne_x.symm hnot_xv
    rw [mem_distSet_iff]
    omega
  have hv_ne_vs : v ≠ vStar := hadj_vsv.ne.symm
  have hv_ne_vh : v ≠ vHat := by
    intro h
    rw [h] at hadj_vu
    exact hnot_vhu hadj_vu
  have hv_in_uu : v ∈ line G u uStar := hsub_uu ⟨hv2, fun h ↦ by
    rcases h with h | h
    · exact hv_ne_vs h
    · exact hv_ne_vh h⟩
  have hadj_vus : G.Adj v uStar := by
    have hle2 := dist_le (Walk.cons hadj_vsv.symm (Walk.cons hadj_vsu Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hle2
    have hv_ne_us : v ≠ uStar := by
      intro h
      have d2 : G.dist x v = 2 := hv2
      have d1 : G.dist x uStar = 1 := dist_eq_one_iff_adj.mpr huxs
      rw [h] at d2
      omega
    have hpos := hconn.pos_dist_of_ne hv_ne_us
    rw [mem_line_iff_dist hus_ne_u.symm] at hv_in_uu
    have d1 : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hadj_vu
    have d2 : G.dist u v = 1 := SimpleGraph.dist_comm.trans d1
    have dc : G.dist uStar v = G.dist v uStar := SimpleGraph.dist_comm
    exact dist_eq_one_iff_adj.mp (by omega)
  have huu_disj_N3 : ∀ w ∈ distSet G x 3, w ∉ line G u uStar := by
    intro w hw3
    obtain ⟨hN_u, -⟩ := neighborSet_eq_union_dist_two_three hdiam hw3
    have hm1 : u ∈ G.neighborSet x := hux
    have hm2 : uStar ∈ G.neighborSet x := huxs
    rw [hN_u] at hm1 hm2
    have hge1 : 2 ≤ G.dist w u := by
      rcases hm1 with h2 | h3
      · exact Nat.le_of_eq h2.1.symm
      · have d3 : G.dist w u = 3 := h3.1
        omega
    have hge2 : 2 ≤ G.dist w uStar := by
      rcases hm2 with h2 | h3
      · exact Nat.le_of_eq h2.1.symm
      · have d3 : G.dist w uStar = 3 := h3.1
        omega
    exact not_mem_line_of_dist_two_of_ge_two hdiam hd_uu hge1 hge2
  have huu_eq_xv : line G u uStar = line G x v := by
    have hx_in_uu : x ∈ line G u uStar := by
      rw [mem_line_iff_dist hus_ne_u.symm]
      right
      left
      have d1 : G.dist u x = 1 := dist_eq_one_iff_adj.mpr hux.symm
      have d2 : G.dist x uStar = 1 := dist_eq_one_iff_adj.mpr huxs
      omega
    have hws_in_xus : wStar ∈ line G x uStar := by
      rw [mem_line_iff_dist huxs.ne]
      right
      right
      have d1 : G.dist x uStar = 1 := dist_eq_one_iff_adj.mpr huxs
      have d2 : G.dist uStar wStar = 2 := SimpleGraph.dist_comm.trans hd_wus
      have d3 : G.dist x wStar = 3 := hwStarA.1
      omega
    have huu_in_all : line G u uStar ∈ graphLines G := line_mem_graphLines hus_ne_u.symm
    rw [← hU1_eq] at huu_in_all
    rcases huu_in_all with (((((hl2 | hl3) | hla1) | hla2) | heq_us) | heq_st)
    · rcases hl2 with ⟨v₀, hv₀2, hv₀_eq⟩
      dsimp only at hv₀_eq
      have hv_inter : v ∈ line G x v₀ ∩ distSet G x 2 := ⟨hv₀_eq ▸ hv_in_uu, hv2⟩
      rw [line_inter_distSet_eq_singleton hdiam (Or.inl rfl) hv₀2] at hv_inter
      subst hv_inter
      exact hv₀_eq.symm
    · rcases hl3 with ⟨w, hw3, hw_eq⟩
      dsimp only at hw_eq
      exact False.elim (huu_disj_N3 w hw3 (hw_eq ▸ right_mem_line x w))
    · exact False.elim ((mem_graphLines_and_notMem_of_mem_linesLA1 hdiam hla1).2 hx_in_uu)
    · rcases hla2 with ⟨w, hw2, u', _, hwu'_eq⟩
      exact False.elim (huu_disj_N3 w hw2.1.1 (hwu'_eq ▸ left_mem_line w u'))
    · rw [Set.mem_singleton_iff] at heq_us
      exact False.elim (huu_disj_N3 wStar hwStarA.1 (heq_us ▸ hws_in_xus))
    · rw [Set.mem_singleton_iff] at heq_st
      have hx_not : x ∉ line G wStar vHat := by
        have htp := r1_empty_u1_forced hdiam hlt hR1 hx hwStar huxs hwus_eq (by omega)
        have hvHat_B1 : vHat ∈ setB1 G x := by simp [vHat, hB1_eq]
        exact (htp.1 (line G wStar vHat) ⟨vHat, ⟨hvHat_B1, hv_ne.symm⟩, rfl⟩).2
      exact False.elim (hx_not (heq_st ▸ hx_in_uu))
  have hN2_eq : distSet G x 2 = {v, vStar, vHat} := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hz2 ↦ ?_, ?_⟩
    · by_cases hzb : z ∈ ({vStar, vHat} : Set V)
      · rcases hzb with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · have hz_in_xv : z ∈ line G x v ∩ distSet G x 2 :=
          ⟨huu_eq_xv ▸ hsub_uu ⟨hz2, hzb⟩, hz2⟩
        rw [line_inter_distSet_eq_singleton hdiam (Or.inl rfl) hv2] at hz_in_xv
        exact Or.inl hz_in_xv
    · rintro (rfl | rfl | rfl)
      · exact hv2
      · exact hvStar2
      · exact hvHat2
  have hN3_eq : distSet G x 3 = {wStar, wHat} := by
    ext w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hw3 ↦ ?_, ?_⟩
    · obtain ⟨z, hzw, hz2⟩ := (nonempty_inter_of_mem_distSet_three hdiam hw3).1
      rw [hN2_eq] at hz2
      rcases hz2 with rfl | rfl | rfl
      · exfalso
        have hxv_ne : x ≠ z := by
          intro h
          have d2 : G.dist x z = 2 := hv2
          rw [h, SimpleGraph.dist_self] at d2
          omega
        have hw_in_xv : w ∈ line G x z := by
          rw [mem_line_iff_dist hxv_ne]
          right
          right
          have d2 : G.dist x z = 2 := hv2
          have d1 : G.dist z w = 1 := dist_eq_one_iff_adj.mpr hzw.symm
          have d3 : G.dist x w = 3 := hw3
          omega
        exact huu_disj_N3 w hw3 (huu_eq_xv.symm ▸ hw_in_xv)
      · have hm := (adj_iff_mem_setA_and_mapF_of_mem_setB hdiam
          (mapF_spec hwStarA).2.2 hw3).mp hzw.symm
        exact Or.inl ((mapF_bijOn_setA_setB hdiam x).injOn hm.1 hwStarA hm.2.symm)
      · have hm := (adj_iff_mem_setA_and_mapF_of_mem_setB hdiam
          (mapF_spec hwHatA).2.2 hw3).mp hzw.symm
        exact Or.inr ((mapF_bijOn_setA_setB hdiam x).injOn hm.1 hwHatA hm.2.symm)
    · rintro (rfl | rfl)
      · exact hwStarA.1
      · exact hwHatA.1
  have hadj_w_vs : G.Adj wStar vStar :=
    (adj_iff_eq_mapF_of_mem_setA hdiam hwStarA hvStar2).mpr rfl
  have hadj_wh_vh : G.Adj wHat vHat :=
    (adj_iff_eq_mapF_of_mem_setA hdiam hwHatA hvHat2).mpr rfl
  have hadj_ws_wh : G.Adj wStar wHat := by
    obtain ⟨-, hx_Aws, -, -, -, -, -, -, -⟩ := setA1_triple_props hdiam hwStar huxs hwus_eq
    have hws_R : wStar ∈ setR G := mem_setR_iff_setA_nonempty.mpr ⟨x, hx_Aws⟩
    have hdeg_ws := two_le_ncard_neighborSet_of_mem_setR hdiam hR1 hws_R
    have hv_mem : vStar ∈ G.neighborSet wStar := hadj_w_vs
    have hd := Set.ncard_sdiff_singleton_add_one hv_mem
    obtain ⟨z, hadj_wsz, hz_ne_vs⟩ : (G.neighborSet wStar \ {vStar}).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    rcases neighbor_mem_distSet_two_or_three hdiam hwStarA.1 hadj_wsz with hz2 | hz3
    · exact False.elim (hz_ne_vs ((adj_iff_eq_mapF_of_mem_setA hdiam hwStarA hz2).mp hadj_wsz))
    · rw [hN3_eq] at hz3
      rcases hz3 with hz_eq | hz_eq
      · rw [hz_eq] at hadj_wsz
        exact False.elim (G.loopless.irrefl wStar hadj_wsz)
      · rw [hz_eq] at hadj_wsz
        exact hadj_wsz
  have hN2_sub_us : distSet G x 2 ⊆ G.neighborSet uStar := by
    intro z hz2
    rw [hN2_eq] at hz2
    rcases hz2 with rfl | rfl | rfl
    · exact hadj_vus.symm
    · exact hadj_vsu.symm
    · exact hadj_vhu.symm
  have hN2_clique : G.IsClique (distSet G x 2) := by
    intro a ha b hb hab
    by_contra hnot_ab
    have hadj_a : G.Adj a uStar := (hN2_sub_us ha).symm
    have hadj_b : G.Adj uStar b := hN2_sub_us hb
    have hge := hconn.one_lt_dist_of_ne_of_not_adj hab hnot_ab
    have hle := dist_le (Walk.cons hadj_a (Walk.cons hadj_b Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hle
    have hd2 : G.dist a b = 2 := by omega
    have hx_not : x ∉ line G a b := by
      have hax : a ≠ x := by
        intro h
        have d2 : G.dist x a = 2 := ha
        rw [h, SimpleGraph.dist_self] at d2
        omega
      have hbx : b ≠ x := by
        intro h
        have d2 : G.dist x b = 2 := hb
        rw [h, SimpleGraph.dist_self] at d2
        omega
      exact not_mem_line_of_dist_eq hdiam hab hax hbx ha hb (Or.inl rfl)
    have hus_in : uStar ∈ line G a b := by
      rw [mem_line_iff_dist hab]
      right
      left
      have d1 : G.dist a uStar = 1 := dist_eq_one_iff_adj.mpr hadj_a
      have d2 : G.dist uStar b = 1 := dist_eq_one_iff_adj.mpr hadj_b
      omega
    rcases hall_or (line G a b) (line_mem_graphLines hab) with hx_in | hus_not
    · exact hx_not hx_in
    · exact hus_not hus_in
  let K : Set V := insert uStar (distSet G x 2)
  have hus_not_N2 : uStar ∉ distSet G x 2 := by
    intro hm
    have d2 : G.dist x uStar = 2 := hm
    have d1 : G.dist x uStar = 1 := dist_eq_one_iff_adj.mpr huxs
    omega
  have hK_card : K.ncard = 4 := by
    dsimp [K]
    rw [Set.ncard_insert_of_notMem hus_not_N2, hN2_eq,
      Set.ncard_insert_of_notMem (fun h ↦ by
        rcases h with h | h
        · exact hv_ne_vs h
        · exact hv_ne_vh h),
      Set.ncard_pair hv_ne]
  have hK_clique : G.IsClique K := by
    intro a ha b hb hab
    rcases Set.mem_insert_iff.mp ha with rfl | ha2
    · rcases Set.mem_insert_iff.mp hb with rfl | hb2
      · exact absurd rfl hab
      · exact hN2_sub_us hb2
    · rcases Set.mem_insert_iff.mp hb with rfl | hb2
      · exact (hN2_sub_us ha2).symm
      · exact hN2_clique ha2 hb2 hab
  let C : Fin 2 → Set V := ![{x, u}, {wStar, wHat}]
  let g : V → V := fun z ↦
    if z = x then uStar
    else if z = u then v
    else if z = wStar then vStar
    else vHat
  have hx_ne_u : x ≠ u := hux.ne
  have hsum22 : ([2, 2] : List ℕ).sum ≤ 4 := by decide
  refine iso_graphM_of_clique_matching 4 [2, 2] hsum22 K C hK_clique hK_card
    (fun i ↦ by
      fin_cases i
      · intro a ha b hb hab
        rcases ha with rfl | rfl
        · rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact hux
        · rcases hb with rfl | rfl
          · exact hux.symm
          · exact absurd rfl hab
      · intro a ha b hb hab
        rcases ha with rfl | rfl
        · rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact hadj_ws_wh
        · rcases hb with rfl | rfl
          · exact hadj_ws_wh.symm
          · exact absurd rfl hab)
    (fun i ↦ by
      fin_cases i
      · exact Set.ncard_pair hx_ne_u
      · exact Set.ncard_pair hw_ne)
    (fun i ↦ by
      rw [Set.disjoint_right]
      fin_cases i
      · rintro z (rfl | rfl) hzK
        · rcases Set.mem_insert_iff.mp hzK with heq | hz2
          · exact huxs.ne heq
          · have d2 : G.dist z z = 2 := hz2
            rw [SimpleGraph.dist_self] at d2
            omega
        · rcases Set.mem_insert_iff.mp hzK with heq | hz2
          · exact hus_ne_u.symm heq
          · have d2 : G.dist x z = 2 := hz2
            have d1 : G.dist x z = 1 := dist_eq_one_iff_adj.mpr hux
            omega
      · rintro z (rfl | rfl) hzK
        · rcases Set.mem_insert_iff.mp hzK with heq | hz2
          · rw [heq, SimpleGraph.dist_self] at hd_wus
            omega
          · have d2 : G.dist x z = 2 := hz2
            have d3 : G.dist x z = 3 := hwStarA.1
            omega
        · rcases Set.mem_insert_iff.mp hzK with heq | hz2
          · rw [heq, SimpleGraph.dist_self] at hd_whus
            omega
          · have d2 : G.dist x z = 2 := hz2
            have d3 : G.dist x z = 3 := hwHatA.1
            omega)
    (fun i j hij ↦ by
      have hd01 : Disjoint ({x, u} : Set V) {wStar, wHat} := by
        rw [Set.disjoint_left]
        rintro z (rfl | rfl) (rfl | rfl)
        · have d3 : G.dist z z = 3 := hwStarA.1
          rw [SimpleGraph.dist_self] at d3
          omega
        · have d3 : G.dist z z = 3 := hwHatA.1
          rw [SimpleGraph.dist_self] at d3
          omega
        · rw [SimpleGraph.dist_self] at hd_ws_u
          omega
        · rw [SimpleGraph.dist_self] at hd_wh_u
          omega
      fin_cases i
      · fin_cases j
        · exact absurd rfl hij
        · exact hd01
      · fin_cases j
        · exact hd01.symm
        · exact absurd rfl hij)
    (fun i j hij a ha b hb hadj_ab ↦ by
      have hno01 : ∀ z₁ ∈ ({x, u} : Set V), ∀ z₂ ∈ ({wStar, wHat} : Set V), ¬ G.Adj z₁ z₂ := by
        rintro z₁ (rfl | rfl) z₂ (rfl | rfl) hadj
        · exact absurd ((dist_eq_one_iff_adj.mpr hadj).symm.trans hwStarA.1) (by decide)
        · exact absurd ((dist_eq_one_iff_adj.mpr hadj).symm.trans hwHatA.1) (by decide)
        · exact absurd ((dist_eq_one_iff_adj.mpr hadj.symm).symm.trans hd_ws_u) (by decide)
        · exact absurd ((dist_eq_one_iff_adj.mpr hadj.symm).symm.trans hd_wh_u) (by decide)
      fin_cases i
      · fin_cases j
        · exact absurd rfl hij
        · exact hno01 a ha b hb hadj_ab
      · fin_cases j
        · exact hno01 b hb a ha hadj_ab.symm
        · exact absurd rfl hij)
    (fun z ↦ by
      have huniv_z := Set.ext_iff.mp (univ_eq_union_distSets hdiam x) z
      simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, hNx_eq, true_iff] at huniv_z
      rcases huniv_z with ((hz | (hz | hz)) | hz2) | hz3
      · exact Or.inr ⟨0, Or.inl hz⟩
      · exact Or.inl (Set.mem_insert_iff.mpr (Or.inl hz))
      · exact Or.inr ⟨0, Or.inr hz⟩
      · exact Or.inl (Set.mem_insert_iff.mpr (Or.inr hz2))
      · rw [hN3_eq] at hz3
        exact Or.inr ⟨1, hz3⟩)
    g
    (fun i w hw ↦ by
      have hx_ne_ws : x ≠ wStar := fun h ↦ by
        have d3 : G.dist x wStar = 3 := hwStarA.1
        rw [h, SimpleGraph.dist_self] at d3
        omega
      have hu_ne_ws : u ≠ wStar := fun h ↦ by
        rw [h, SimpleGraph.dist_self] at hd_ws_u
        omega
      have hx_ne_wh : x ≠ wHat := fun h ↦ by
        have d3 : G.dist x wHat = 3 := hwHatA.1
        rw [h, SimpleGraph.dist_self] at d3
        omega
      have hu_ne_wh : u ≠ wHat := fun h ↦ by
        rw [h, SimpleGraph.dist_self] at hd_wh_u
        omega
      fin_cases i
      · rcases hw with rfl | rfl
        · simp [g, K]
        · simp [g, hx_ne_u.symm, K, hv2]
      · rcases hw with rfl | rfl
        · simp [g, hx_ne_ws.symm, hu_ne_ws.symm, K, hvStar2]
        · simp [g, hx_ne_wh.symm, hu_ne_wh.symm, hw_ne.symm, K, hvHat2])
    (by
      have hx_ne_ws : wStar ≠ x := fun h ↦ by
        have d3 : G.dist x wStar = 3 := hwStarA.1
        rw [h, SimpleGraph.dist_self] at d3
        omega
      have hu_ne_ws : wStar ≠ u := fun h ↦ by
        rw [h, SimpleGraph.dist_self] at hd_ws_u
        omega
      have hx_ne_wh : wHat ≠ x := fun h ↦ by
        have d3 : G.dist x wHat = 3 := hwHatA.1
        rw [h, SimpleGraph.dist_self] at d3
        omega
      have hu_ne_wh : wHat ≠ u := fun h ↦ by
        rw [h, SimpleGraph.dist_self] at hd_wh_u
        omega
      have hgx : g x = uStar := by simp [g]
      have hgu : g u = v := by simp [g, hx_ne_u.symm]
      have hgws : g wStar = vStar := by simp [g, hx_ne_ws, hu_ne_ws]
      have hgwh : g wHat = vHat := by simp [g, hx_ne_wh, hu_ne_wh, hw_ne.symm]
      have hmem_C : ∀ z ∈ (⋃ i : Fin ([2, 2].length), C i),
          z = x ∨ z = u ∨ z = wStar ∨ z = wHat := by
        intro z hz
        rcases Set.mem_iUnion.mp hz with ⟨i, hzi⟩
        fin_cases i
        · rcases hzi with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · rcases hzi with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
      have hus_ne_v : uStar ≠ v := fun h ↦ hus_not_N2 (h ▸ hv2)
      have hus_ne_vs : uStar ≠ vStar := fun h ↦ hus_not_N2 (h ▸ hvStar2)
      have hus_ne_vh : uStar ≠ vHat := fun h ↦ hus_not_N2 (h ▸ hvHat2)
      intro a ha b hb heq
      rcases hmem_C a ha with rfl | rfl | rfl | rfl
      · rw [hgx] at heq
        rcases hmem_C b hb with rfl | rfl | rfl | rfl
        · rfl
        · exact False.elim (hus_ne_v (heq.trans hgu))
        · exact False.elim (hus_ne_vs (heq.trans hgws))
        · exact False.elim (hus_ne_vh (heq.trans hgwh))
      · rw [hgu] at heq
        rcases hmem_C b hb with rfl | rfl | rfl | rfl
        · exact False.elim (hus_ne_v.symm (heq.trans hgx))
        · rfl
        · exact False.elim (hv_ne_vs (heq.trans hgws))
        · exact False.elim (hv_ne_vh (heq.trans hgwh))
      · rw [hgws] at heq
        rcases hmem_C b hb with rfl | rfl | rfl | rfl
        · exact False.elim (hus_ne_vs.symm (heq.trans hgx))
        · exact False.elim (hv_ne_vs.symm (heq.trans hgu))
        · rfl
        · exact False.elim (hv_ne (heq.trans hgwh))
      · rw [hgwh] at heq
        rcases hmem_C b hb with rfl | rfl | rfl | rfl
        · exact False.elim (hus_ne_vh.symm (heq.trans hgx))
        · exact False.elim (hv_ne_vh.symm (heq.trans hgu))
        · exact False.elim (hv_ne.symm (heq.trans hgws))
        · rfl)
    (fun k hk i w hw ↦ by
      have hx_ne_ws : wStar ≠ x := fun h ↦ by
        have d3 : G.dist x wStar = 3 := hwStarA.1
        rw [h, SimpleGraph.dist_self] at d3
        omega
      have hu_ne_ws : wStar ≠ u := fun h ↦ by
        rw [h, SimpleGraph.dist_self] at hd_ws_u
        omega
      have hx_ne_wh : wHat ≠ x := fun h ↦ by
        have d3 : G.dist x wHat = 3 := hwHatA.1
        rw [h, SimpleGraph.dist_self] at d3
        omega
      have hu_ne_wh : wHat ≠ u := fun h ↦ by
        rw [h, SimpleGraph.dist_self] at hd_wh_u
        omega
      have hgx : g x = uStar := by simp [g]
      have hgu : g u = v := by simp [g, hx_ne_u.symm]
      have hgws : g wStar = vStar := by simp [g, hx_ne_ws, hu_ne_ws]
      have hgwh : g wHat = vHat := by simp [g, hx_ne_wh, hu_ne_wh, hw_ne.symm]
      have hk_cases : k = uStar ∨ k = v ∨ k = vStar ∨ k = vHat := by
        simpa [K, hN2_eq] using hk
      fin_cases i
      · rcases hw with rfl | rfl
        · rw [hgx]
          refine ⟨fun hadj ↦ ?_, fun h ↦ h ▸ huxs.symm⟩
          rcases hk_cases with rfl | rfl | rfl | rfl
          · rfl
          · exact False.elim (absurd ((dist_eq_one_iff_adj.mpr hadj.symm).symm.trans hv2)
              (by decide))
          · exact False.elim (absurd ((dist_eq_one_iff_adj.mpr hadj.symm).symm.trans hvStar2)
              (by decide))
          · exact False.elim (absurd ((dist_eq_one_iff_adj.mpr hadj.symm).symm.trans hvHat2)
              (by decide))
        · rw [hgu]
          refine ⟨fun hadj ↦ ?_, fun h ↦ h ▸ hadj_vu⟩
          rcases hk_cases with rfl | rfl | rfl | rfl
          · exact False.elim (hnot_uu hadj.symm)
          · rfl
          · exact False.elim (hnot_vsu hadj)
          · exact False.elim (hnot_vhu hadj)
      · rcases hw with rfl | rfl
        · rw [hgws]
          refine ⟨fun hadj ↦ ?_, fun h ↦ h ▸ hadj_w_vs.symm⟩
          rcases hk_cases with rfl | hk2
          · exact False.elim (absurd ((dist_eq_one_iff_adj.mpr hadj.symm).symm.trans hd_wus)
              (by decide))
          · have hm : k ∈ distSet G x 2 := by simpa [hN2_eq] using hk2
            exact (adj_iff_eq_mapF_of_mem_setA hdiam hwStarA hm).mp hadj.symm
        · rw [hgwh]
          refine ⟨fun hadj ↦ ?_, fun h ↦ h ▸ hadj_wh_vh.symm⟩
          rcases hk_cases with rfl | hk2
          · exact False.elim (absurd ((dist_eq_one_iff_adj.mpr hadj.symm).symm.trans hd_whus)
              (by decide))
          · have hm : k ∈ distSet G x 2 := by simpa [hN2_eq] using hk2
            exact (adj_iff_eq_mapF_of_mem_setA hdiam hwHatA hm).mp hadj.symm)

end CaseR1EmptyA1Prop

end

end Papers.arxiv_2512_12047
