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

public import Papers.arxiv_2512_12047.CaseR1EmptyA1Prop

/-!
# Subsection 3.2, Part II: $R_1 = \emptyset$ and $A_1(x) = \emptyset$

This module formalizes Proposition 3.4 and Claims 3.4.1--3.4.4
(`main.tex:439-493`) of `arXiv:2512.12047v1`, showing that if $G$ has diameter 3,
$\ell(G) < |V|$, $R_1 = \emptyset$, $x \in R$, and $A_1(x) = \emptyset$, then $G$ is
isomorphic to $G_a$, $G_b$, or $G_c$.

## Main declarations

* `claim_r1_empty_a1_empty_distSet_three_ncard`: $|N^3(x)| = 1$ (`Claim 3.4.1`).
* `claim_r1_empty_a1_empty_distSet_two_ncard`: $|N^2(x)| = 1$ (`Claim 3.4.2`).
* `claim_r1_empty_a1_empty_univ_eq_line`: if $V = \overline{xw^*}$, then $G$ is isomorphic
  to $G_a$ or $G_b$ (`Claim 3.4.3`).
* `claim_r1_empty_a1_empty_univ_mem_linesLA2`: if $V \in L_{A_2}(x)$, then $G$ is
  isomorphic to $G_c$ (`Claim 3.4.4`).
* `prop_r1_empty_setA1_empty`: Proposition 3.4.
-/

namespace Papers.arxiv_2512_12047

open SimpleGraph

public section

section CaseR1EmptyA2

variable {V : Type*} {G : SimpleGraph V}

/-- Auxiliary line family $L_1^*(x, w^*) = \{\overline{w^* u} : u \in N^3(w^*) \cap N(x)\}$. -/
@[expose]
def linesL1Star (G : SimpleGraph V) (x wStar : V) : Set (Set V) :=
  (fun u ↦ line G wStar u) '' (distSet G wStar 3 ∩ G.neighborSet x)

private lemma ncard_neighborSet_eq_add_dist_two_three [Finite V] (hdiam : G.diam = 3)
    {x w : V} (hw : w ∈ distSet G x 3) :
    (G.neighborSet x).ncard =
      (distSet G w 2 ∩ G.neighborSet x).ncard +
        (distSet G w 3 ∩ G.neighborSet x).ncard := by
  obtain ⟨hN_union, hN_disj⟩ := neighborSet_eq_union_dist_two_three hdiam hw
  conv_lhs => rw [hN_union]
  exact Set.ncard_union_eq hN_disj

/-- Every line in $L_1^*(x, w^*)$ belongs to `graphLines G`, contains $w^*$, misses $x$,
and $|L_1^*(x, w^*)| = |N^3(w^*) \cap N(x)|$. -/
lemma linesL1Star_props (hdiam : G.diam = 3) {x wStar : V}
    (hwStar : wStar ∈ distSet G x 3) :
    (∀ l ∈ linesL1Star G x wStar, l ∈ graphLines G ∧ wStar ∈ l ∧ x ∉ l) ∧
      (linesL1Star G x wStar).ncard = (distSet G wStar 3 ∩ G.neighborSet x).ncard := by
  refine ⟨?_, ?_⟩
  · rintro l ⟨u, ⟨hu3, hux⟩, rfl⟩
    have hwu_ne : wStar ≠ u := by
      intro h
      have h3 : G.dist wStar u = 3 := hu3
      rw [h, SimpleGraph.dist_self] at h3
      omega
    have hwx_ne : wStar ≠ x := by
      intro h
      have h3 : G.dist x wStar = 3 := hwStar
      rw [h, SimpleGraph.dist_self] at h3
      omega
    have hux_ne : u ≠ x := (hux : G.Adj x u).ne.symm
    have hx_w3 : G.dist x wStar = 3 := hwStar
    have hu_x1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hux
    have hx_not : x ∉ line G wStar u := by
      rw [mem_line_iff_dist hwu_ne]
      have hc1 : G.dist wStar x = 3 := SimpleGraph.dist_comm.trans hx_w3
      have hc2 : G.dist u x = 1 := SimpleGraph.dist_comm.trans hu_x1
      have hc3 : G.dist u wStar = 3 := SimpleGraph.dist_comm.trans hu3
      have h3 : G.dist wStar u = 3 := hu3
      omega
    exact ⟨line_mem_graphLines hwu_ne, left_mem_line wStar u, hx_not⟩
  · exact ncard_image_line_of_subset_distSet hdiam (Or.inr rfl) Set.inter_subset_left

/-- Base lower bound $|\mathcal{L}^x_2 \cup \mathcal{L}^x_3 \cup L_{A_2}(x) \cup L_1^*(x, w^*)|
\ge |V| - 2$ when $x \in R$, $A_1(x) = \emptyset$, and $w^* \in A_2(x)$. -/
lemma r1_empty_a1_empty_base_ncard [Fintype V] (hdiam : G.diam = 3) {x wStar : V}
    (hA1 : setA1 G x = ∅) (hwStar : wStar ∈ setA2 G x) :
    let S₁ := linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA2 G x ∪ linesL1Star G x wStar
    S₁ ⊆ graphLines G ∧ Fintype.card V ≤ S₁.ncard + 2 := by
  classical
  intro S₁
  obtain ⟨hd_la2_2, hd_la2_3, hncard_la2, -⟩ := claim_linesLA2_disjoint_and_ncard hdiam x
  obtain ⟨hl1_mem, hl1_card⟩ := linesL1Star_props hdiam hwStar.1.1
  have hsub : S₁ ⊆ graphLines G := by
    intro l hl
    rcases hl with ((hl2 | hl3) | hla2) | hl1
    · exact linesAtDist_subset_graphLines x (by omega) hl2
    · exact linesAtDist_subset_graphLines x (by omega) hl3
    · exact (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hla2).1
    · exact (hl1_mem l hl1).1
  have hd_la2 : Disjoint (linesAtDist G x 2 ∪ linesAtDist G x 3) (linesLA2 G x) :=
    Disjoint.union_left hd_la2_2.symm hd_la2_3.symm
  have hd_l1 :
      Disjoint (linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA2 G x)
        (linesL1Star G x wStar) := by
    rw [Set.disjoint_left]
    intro l hl hl1
    have hx_not := (hl1_mem l hl1).2.2
    rcases hl with (⟨v, -, rfl⟩ | ⟨w, -, rfl⟩) | hla2
    · exact hx_not (left_mem_line x v)
    · exact hx_not (left_mem_line x w)
    · exact hx_not (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hla2).2
  have hc_S1 :
      S₁.ncard =
        (linesAtDist G x 2 ∪ linesAtDist G x 3).ncard +
          (linesLA2 G x).ncard + (linesL1Star G x wStar).ncard := by
    dsimp [S₁]
    rw [Set.ncard_union_eq hd_l1, Set.ncard_union_eq hd_la2]
  let F_A2 := (Set.toFinite (setA2 G x)).toFinset
  have hw_in_F : wStar ∈ F_A2 := (Set.Finite.mem_toFinset _).mpr hwStar
  have hla2_bound :
      (setA2 G x).ncard + (distSet G wStar 2 ∩ G.neighborSet x).ncard ≤
        (linesLA2 G x).ncard + 1 := by
    rw [hncard_la2, ← Finset.add_sum_erase F_A2 _ hw_in_F]
    have hcard_F : (setA2 G x).ncard = F_A2.card := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have herase_card : (F_A2.erase wStar).card + 1 = F_A2.card :=
      Finset.card_erase_add_one hw_in_F
    have hsum_erase : (F_A2.erase wStar).card ≤
        ∑ w ∈ F_A2.erase wStar, (distSet G w 2 ∩ G.neighborSet x).ncard := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum (fun w hw ↦ ?_)
      have hwA2 : w ∈ setA2 G x :=
        (Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hw)
      exact (Set.ncard_pos (Set.toFinite _)).mpr
        (nonempty_inter_of_mem_distSet_three hdiam hwA2.1.1).2
    omega
  have hN_card := ncard_neighborSet_eq_add_dist_two_three hdiam hwStar.1.1
  have hA1_zero : (setA1 G x).ncard = 0 := by rw [hA1, Set.ncard_empty]
  have hA_part := ncard_setA_eq_add hdiam x
  have hunion23 := ncard_union_linesAtDist_two_three hdiam x
  have hcard_V := card_eq_sum_ncard_distSets hdiam x
  refine ⟨hsub, ?_⟩
  omega

/-- If $G$ has diameter 3, $\ell(G) < |V|$, $R_1 = \emptyset$, $x \in R$, and
$A_1(x) = \emptyset$, then $|N^3(x)| = 1$. -/
theorem claim_r1_empty_a1_empty_distSet_three_ncard [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) {x : V} (hx : x ∈ setR G)
    (hA1 : setA1 G x = ∅) :
    (distSet G x 3).ncard = 1 := by
  obtain ⟨wStar, hwStarA⟩ := mem_setR_iff_setA_nonempty.mp hx
  have hwStar : wStar ∈ setA2 G x := ⟨hwStarA, fun hm ↦ by simp [hA1] at hm⟩
  let vStar := mapF G x wStar
  have hvStar2 : vStar ∈ distSet G x 2 := (mapF_spec hwStarA).1
  have hadj_w_vs : G.Adj wStar vStar :=
    (adj_iff_eq_mapF_of_mem_setA hdiam hwStarA hvStar2).mpr rfl
  obtain ⟨uStar, huStar⟩ := (nonempty_inter_of_mem_distSet_three hdiam hwStarA.1).2
  by_contra hne1
  have hex_other : (distSet G x 3 \ {wStar}).Nonempty := by
    have hpos : 1 ≤ (distSet G x 3).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨wStar, hwStarA.1⟩
    have hge2 : 2 ≤ (distSet G x 3).ncard := by omega
    have hd := Set.ncard_sdiff_singleton_add_one hwStarA.1
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  have hex_w_v : ∃ w ∈ distSet G x 3 \ {wStar},
      G.dist vStar w = 2 ∧ wStar ∈ line G w vStar ∧
        ∃ v ∈ G.neighborSet w ∩ distSet G wStar 2 ∩ distSet G x 2, True := by
    by_cases hadj_ex : ∃ w ∈ distSet G x 3 \ {wStar}, G.Adj wStar w
    · rcases hadj_ex with ⟨w, ⟨hw3, hww⟩, hadj_ww⟩
      have hnot_vsw : ¬ G.Adj vStar w := by
        intro hadj
        have hm := (adj_iff_mem_setA_and_mapF_of_mem_setB hdiam
          (mapF_spec hwStarA).2.2 hw3).mp hadj
        exact hww ((mapF_bijOn_setA_setB hdiam x).injOn hm.1 hwStarA hm.2.symm)
      have hconn := connected_of_diam_eq_three hdiam
      have hvs_ne_w : vStar ≠ w := by
        intro h
        have h2 : G.dist x vStar = 2 := hvStar2
        have h3 : G.dist x w = 3 := hw3
        rw [h] at h2
        omega
      have hd_vsw : G.dist vStar w = 2 := by
        have hge := hconn.one_lt_dist_of_ne_of_not_adj hvs_ne_w hnot_vsw
        have hle := dist_le (Walk.cons hadj_w_vs.symm (Walk.cons hadj_ww Walk.nil))
        simp only [Walk.length_cons, Walk.length_nil] at hle
        omega
      have hws_in : wStar ∈ line G w vStar := by
        rw [mem_line_iff_dist hvs_ne_w.symm]
        right
        left
        have h1 : G.dist w wStar = 1 := dist_eq_one_iff_adj.mpr hadj_ww.symm
        have h2 : G.dist wStar vStar = 1 := dist_eq_one_iff_adj.mpr hadj_w_vs
        have hc : G.dist w vStar = 2 := SimpleGraph.dist_comm.trans hd_vsw
        omega
      obtain ⟨v, hvw, hv2⟩ := (nonempty_inter_of_mem_distSet_three hdiam hw3).1
      have hv_ne_vs : v ≠ vStar := fun h ↦ hnot_vsw (h ▸ hvw.symm)
      have hnot_wsv : ¬ G.Adj wStar v :=
        fun hadj ↦ hv_ne_vs ((adj_iff_eq_mapF_of_mem_setA hdiam hwStarA hv2).mp hadj)
      have hws_ne_v : wStar ≠ v := by
        intro h
        have h3 : G.dist x wStar = 3 := hwStarA.1
        have h2 : G.dist x v = 2 := hv2
        rw [h] at h3
        omega
      have hd_wsv : G.dist wStar v = 2 := by
        have hge := hconn.one_lt_dist_of_ne_of_not_adj hws_ne_v hnot_wsv
        have hle := dist_le
          (Walk.cons hadj_ww (Walk.cons ((G.mem_neighborSet _ _).mp hvw) Walk.nil))
        simp only [Walk.length_cons, Walk.length_nil] at hle
        omega
      exact ⟨w, ⟨hw3, hww⟩, hd_vsw, hws_in, v, ⟨⟨hvw, hd_wsv⟩, hv2⟩, trivial⟩
    · push Not at hadj_ex
      have hN_ws : G.neighborSet wStar = {vStar} := by
        ext z
        simp only [mem_neighborSet, Set.mem_singleton_iff]
        refine ⟨fun hadj ↦ ?_, fun h ↦ h ▸ hadj_w_vs⟩
        rcases neighbor_mem_distSet_two_or_three hdiam hwStarA.1 hadj with hz2 | hz3
        · exact (adj_iff_eq_mapF_of_mem_setA hdiam hwStarA hz2).mp hadj
        · by_cases hzw : z = wStar
          · exact absurd (hzw ▸ hadj) (G.loopless.irrefl wStar)
          · exact absurd hadj (hadj_ex z ⟨hz3, hzw⟩)
      obtain ⟨hdist_ws, -⟩ :=
        dist_eq_one_add_and_line_univ_of_neighborSet_singleton hdiam hN_ws
      rcases hex_other with ⟨w, hw3, hww⟩
      have hnot_vsw : ¬ G.Adj vStar w := by
        intro hadj
        have hm := (adj_iff_mem_setA_and_mapF_of_mem_setB hdiam
          (mapF_spec hwStarA).2.2 hw3).mp hadj
        exact hww ((mapF_bijOn_setA_setB hdiam x).injOn hm.1 hwStarA hm.2.symm)
      have hconn := connected_of_diam_eq_three hdiam
      have hvs_ne_w : vStar ≠ w := by
        intro h
        have h2 : G.dist x vStar = 2 := hvStar2
        have h3 : G.dist x w = 3 := hw3
        rw [h] at h2
        omega
      have hd_ws_w_eq : G.dist wStar w = 1 + G.dist vStar w := hdist_ws w hww
      have hge2 : 2 ≤ G.dist vStar w := hconn.one_lt_dist_of_ne_of_not_adj hvs_ne_w hnot_vsw
      have hle3 : G.dist wStar w ≤ 3 := dist_le_three_of_diam_eq_three hdiam wStar w
      have hd_vsw : G.dist vStar w = 2 := by omega
      have hd_wsw : G.dist wStar w = 3 := by omega
      have hws_in : wStar ∈ line G w vStar := by
        rw [mem_line_iff_dist hvs_ne_w.symm]
        right
        right
        have hc1 : G.dist vStar wStar = 1 := dist_eq_one_iff_adj.mpr hadj_w_vs.symm
        have hc3 : G.dist w wStar = 3 := SimpleGraph.dist_comm.trans hd_wsw
        have hc4 : G.dist w vStar = 2 := SimpleGraph.dist_comm.trans hd_vsw
        omega
      obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist vStar w
      have hlen2 : q.length = 2 := hq.trans hd_vsw
      obtain ⟨v, hvw, hd_wsv, hv2⟩ :
          ∃ v, G.Adj w v ∧ G.dist wStar v = 2 ∧ v ∈ distSet G x 2 := by
        cases q with
        | nil => simp at hlen2
        | @cons _ v _ hadj1 q1 =>
          cases q1 with
          | nil => simp at hlen2
          | @cons _ _ _ hadj2 q2 =>
            cases q2 with
            | nil =>
              have hv2 : v ∈ distSet G x 2 := by
                rcases neighbor_mem_distSet_two_or_three hdiam hw3 hadj2.symm with h2 | h3
                · exact h2
                · exfalso
                  have hm := (adj_iff_mem_setA_and_mapF_of_mem_setB hdiam
                    (mapF_spec hwStarA).2.2 h3).mp hadj1
                  have hv_eq : v = wStar :=
                    (mapF_bijOn_setA_setB hdiam x).injOn hm.1 hwStarA hm.2.symm
                  exact hadj_ex w ⟨hw3, hww⟩ (hv_eq ▸ hadj2)
              have hv_ne_ws : v ≠ wStar := by
                intro h
                have h2 : G.dist x v = 2 := hv2
                have h3 : G.dist x wStar = 3 := hwStarA.1
                rw [h] at h2
                omega
              have hd_v : G.dist wStar v = 2 := by
                have hd := hdist_ws v hv_ne_ws
                have h1 : G.dist vStar v = 1 := dist_eq_one_iff_adj.mpr hadj1
                omega
              exact ⟨v, hadj2.symm, hd_v, hv2⟩
            | cons _ _ =>
              simp only [Walk.length_cons] at hlen2
              omega
      exact ⟨w, ⟨hw3, hww⟩, hd_vsw, hws_in, v, ⟨⟨hvw, hd_wsv⟩, hv2⟩, trivial⟩
  rcases hex_w_v with ⟨w, ⟨hw3, _⟩, hd_vsw, hws_in_l1, v, ⟨⟨_hvw, hd_wsv0⟩, hv2⟩, -⟩
  have hd_wsv : G.dist wStar v = 2 := hd_wsv0
  let l1 := line G w vStar
  have hdw_vs : G.dist w vStar = 2 := SimpleGraph.dist_comm.trans hd_vsw
  have hx_not_l1 : x ∉ l1 := by
    have h1 : G.dist x w = 3 := hw3
    have h2 : G.dist x vStar = 2 := hvStar2
    exact not_mem_line_of_dist_two_of_ge_two hdiam hdw_vs (by omega) (by omega)
  have hl1_disj_N3 : ∀ u' ∈ distSet G wStar 3 ∩ G.neighborSet x, u' ∉ l1 := by
    rintro u' ⟨hu'3, hu'x⟩
    have hconn := connected_of_diam_eq_three hdiam
    have hge_w : 2 ≤ G.dist u' w := by
      have htri : G.dist x w ≤ G.dist x u' + G.dist u' w := hconn.dist_triangle
      have h1 : G.dist x u' = 1 := dist_eq_one_iff_adj.mpr hu'x
      have h3 : G.dist x w = 3 := hw3
      omega
    have hnot_u'vs : ¬ G.Adj u' vStar := by
      intro hadj
      have hle2 := dist_le (Walk.cons hadj_w_vs (Walk.cons hadj.symm Walk.nil))
      simp only [Walk.length_cons, Walk.length_nil] at hle2
      have h3 : G.dist wStar u' = 3 := hu'3
      omega
    have hu'_ne_vs : u' ≠ vStar := by
      intro h
      have h1 : G.dist x u' = 1 := dist_eq_one_iff_adj.mpr hu'x
      have h2 : G.dist x vStar = 2 := hvStar2
      rw [h] at h1
      omega
    have hge_vs : 2 ≤ G.dist u' vStar :=
      hconn.one_lt_dist_of_ne_of_not_adj hu'_ne_vs hnot_u'vs
    exact not_mem_line_of_dist_two_of_ge_two hdiam hdw_vs hge_w hge_vs
  obtain ⟨hS1_sub, hS1_card⟩ := r1_empty_a1_empty_base_ncard hdiam hA1 hwStar
  let S₁ := linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA2 G x ∪ linesL1Star G x wStar
  have hl1_not_S1 : l1 ∉ S₁ := by
    rintro (((hl2 | hl3) | hla2) | hl1s)
    · rcases hl2 with ⟨z, -, hz_eq⟩
      dsimp only at hz_eq
      exact hx_not_l1 (hz_eq ▸ left_mem_line x z)
    · rcases hl3 with ⟨z, -, hz_eq⟩
      dsimp only at hz_eq
      exact hx_not_l1 (hz_eq ▸ left_mem_line x z)
    · exact hx_not_l1 (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hla2).2
    · rcases hl1s with ⟨u', hu', hu'_eq⟩
      dsimp only at hu'_eq
      exact hl1_disj_N3 u' hu' (hu'_eq ▸ right_mem_line wStar u')
  have hw_ne_vs : w ≠ vStar := by
    intro h
    rw [h, SimpleGraph.dist_self] at hdw_vs
    omega
  have hAll : insert l1 S₁ = graphLines G := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · intro l hl
      rcases Set.mem_insert_iff.mp hl with rfl | hl'
      · exact line_mem_graphLines hw_ne_vs
      · exact hS1_sub hl'
    · rw [Set.ncard_insert_of_notMem hl1_not_S1]
      dsimp only [S₁]
      change lineCount G ≤ _
      omega
  have hxuStar_ne : x ≠ uStar := (huStar.2 : G.Adj x uStar).ne
  have hvs_in_xu : vStar ∈ line G x uStar := by
    rw [mem_line_iff_dist hxuStar_ne]
    right
    right
    have hadj_f_u := (adj_mapF_and_mem_line_of_mem_setA hdiam hwStarA huStar).1
    have h1 : G.dist x uStar = 1 := dist_eq_one_iff_adj.mpr huStar.2
    have h2 : G.dist uStar vStar = 1 := dist_eq_one_iff_adj.mpr hadj_f_u.symm
    have h3 : G.dist x vStar = 2 := hvStar2
    omega
  have hws_in_xu : wStar ∈ line G x uStar := by
    rw [mem_line_iff_dist hxuStar_ne]
    right
    right
    have h1 : G.dist x uStar = 1 := dist_eq_one_iff_adj.mpr huStar.2
    have h2 : G.dist uStar wStar = 2 := SimpleGraph.dist_comm.trans huStar.1
    have h3 : G.dist x wStar = 3 := hwStarA.1
    omega
  have hxu_cases : line G x uStar = line G x vStar ∨ line G x uStar = line G wStar uStar := by
    have hmem : line G x uStar ∈ insert l1 S₁ := by
      rw [hAll]
      exact line_mem_graphLines hxuStar_ne
    rcases Set.mem_insert_iff.mp hmem with heq_l1 | (((hl2 | hl3) | hla2) | hl1s)
    · exact False.elim (hx_not_l1 (heq_l1 ▸ left_mem_line x uStar))
    · rcases hl2 with ⟨v', hv'2, hv'_eq⟩
      dsimp only at hv'_eq
      have hv_inter : vStar ∈ line G x v' ∩ distSet G x 2 := ⟨hv'_eq ▸ hvs_in_xu, hvStar2⟩
      rw [line_inter_distSet_eq_singleton hdiam (Or.inl rfl) hv'2] at hv_inter
      subst hv_inter
      exact Or.inl hv'_eq.symm
    · rcases hl3 with ⟨w', hw'3, hw'_eq⟩
      dsimp only at hw'_eq
      have hw_inter : wStar ∈ line G x w' ∩ distSet G x 3 := ⟨hw'_eq ▸ hws_in_xu, hwStarA.1⟩
      rw [line_inter_distSet_eq_singleton hdiam (Or.inr rfl) hw'3] at hw_inter
      subst hw_inter
      exact Or.inl (hw'_eq.symm.trans (mapF_spec hwStarA).2.1.symm)
    · rcases hla2 with ⟨w', hw'2, u', hu', hwu'_eq⟩
      have hw'_in_xu : w' ∈ line G x uStar := hwu'_eq ▸ left_mem_line w' u'
      rw [mem_line_iff_dist hxuStar_ne] at hw'_in_xu
      have hconn := connected_of_diam_eq_three hdiam
      have htri : G.dist x w' ≤ G.dist x uStar + G.dist uStar w' := hconn.dist_triangle
      have h1 : G.dist x uStar = 1 := dist_eq_one_iff_adj.mpr huStar.2
      have h3 : G.dist x w' = 3 := hw'2.1.1
      have hle : G.dist uStar w' ≤ 3 := dist_le_three_of_diam_eq_three hdiam uStar w'
      have hc1 : G.dist w' x = 3 := SimpleGraph.dist_comm.trans h3
      have hc2 : G.dist w' uStar = G.dist uStar w' := SimpleGraph.dist_comm
      have hdu_w' : G.dist w' uStar = 2 := by
        rcases hw'_in_xu with ha | hb | hc
        · omega
        · omega
        · omega
      have huStar_inter : uStar ∈ line G w' u' ∩ distSet G w' 2 :=
        ⟨hwu'_eq ▸ right_mem_line x uStar, hdu_w'⟩
      rw [line_inter_distSet_eq_singleton hdiam (Or.inl rfl) hu'.1] at huStar_inter
      have hu'_eq : u' = uStar := huStar_inter.symm
      rw [hu'_eq] at hwu'_eq
      have hws_u2 : wStar ∈ distSet G uStar 2 := SimpleGraph.dist_comm.trans huStar.1
      have hw'_u2 : w' ∈ distSet G uStar 2 := SimpleGraph.dist_comm.trans hdu_w'
      have hws_inter : wStar ∈ line G uStar w' ∩ distSet G uStar 2 := by
        rw [line_comm uStar w', ← hwu'_eq]
        exact ⟨hws_in_xu, hws_u2⟩
      rw [line_inter_distSet_eq_singleton hdiam (Or.inl rfl) hw'_u2] at hws_inter
      have hw'_eq : w' = wStar := hws_inter.symm
      rw [hw'_eq] at hwu'_eq
      exact Or.inr hwu'_eq
    · rcases hl1s with ⟨u', hu', hu'_eq⟩
      dsimp only at hu'_eq
      have hx_not : x ∉ line G wStar u' :=
        ((linesL1Star_props hdiam hwStarA.1).1 _ ⟨u', hu', rfl⟩).2.2
      exact False.elim (hx_not (hu'_eq ▸ left_mem_line x uStar))
  have hv_ne_vs : v ≠ vStar := by
    intro h
    have h1 : G.dist wStar vStar = 1 := dist_eq_one_iff_adj.mpr hadj_w_vs
    rw [h] at hd_wsv
    omega
  have hv_not_xu : v ∉ line G x uStar := by
    rcases hxu_cases with heq1 | heq2
    · rw [heq1]
      exact not_mem_line_of_mem_distSet hdiam (Or.inl rfl) hvStar2 hv2 hv_ne_vs.symm
    · rw [heq2]
      have hv_ne_u : uStar ≠ v := by
        intro h
        have h1 : G.dist x uStar = 1 := dist_eq_one_iff_adj.mpr huStar.2
        have h2 : G.dist x v = 2 := hv2
        rw [h] at h1
        omega
      exact not_mem_line_of_mem_distSet hdiam (Or.inl rfl) huStar.1 hd_wsv hv_ne_u
  have hdv_uStar : G.dist v uStar = 2 := by
    have hconn := connected_of_diam_eq_three hdiam
    have hv_ne_u : v ≠ uStar := by
      intro h
      have h1 : G.dist x uStar = 1 := dist_eq_one_iff_adj.mpr huStar.2
      have h2 : G.dist x v = 2 := hv2
      rw [h] at h2
      omega
    have hpos : 0 < G.dist v uStar := hconn.pos_dist_of_ne hv_ne_u
    have hle3 : G.dist v uStar ≤ 3 := dist_le_three_of_diam_eq_three hdiam v uStar
    have hne1_d : G.dist v uStar ≠ 1 := by
      intro hd1
      apply hv_not_xu
      rw [mem_line_iff_dist hxuStar_ne]
      right
      right
      have h1 : G.dist x uStar = 1 := dist_eq_one_iff_adj.mpr huStar.2
      have h2 : G.dist x v = 2 := hv2
      have hc : G.dist uStar v = 1 := SimpleGraph.dist_comm.trans hd1
      omega
    have hne3_d : G.dist v uStar ≠ 3 := by
      intro hd3
      apply hv_not_xu
      rw [mem_line_iff_dist hxuStar_ne]
      left
      have h1 : G.dist x uStar = 1 := dist_eq_one_iff_adj.mpr huStar.2
      have h2 : G.dist v x = 2 := SimpleGraph.dist_comm.trans hv2
      omega
    omega
  let l2 := line G v uStar
  have hv_ne_u : v ≠ uStar := by
    intro h
    rw [h, SimpleGraph.dist_self] at hdv_uStar
    omega
  have hx_not_l2 : x ∉ l2 := by
    rw [mem_line_iff_dist hv_ne_u]
    have h1 : G.dist x uStar = 1 := dist_eq_one_iff_adj.mpr huStar.2
    have h1' : G.dist uStar x = 1 := SimpleGraph.dist_comm.trans h1
    have h2 : G.dist x v = 2 := hv2
    have hc : G.dist v x = 2 := SimpleGraph.dist_comm.trans h2
    have hdv' : G.dist uStar v = 2 := SimpleGraph.dist_comm.trans hdv_uStar
    omega
  have hws_not_l2 : wStar ∉ l2 :=
    not_mem_line_of_dist_two_of_ge_two hdiam hdv_uStar (by omega)
      (Nat.le_of_eq (huStar.1 : G.dist wStar uStar = 2).symm)
  have hl2_mem : l2 ∈ insert l1 S₁ := by
    rw [hAll]
    exact line_mem_graphLines hv_ne_u
  rcases Set.mem_insert_iff.mp hl2_mem with heq_l1 | (((hl_2 | hl_3) | hl_a2) | hl_1s)
  · exact hws_not_l2 (heq_l1 ▸ hws_in_l1)
  · rcases hl_2 with ⟨z, -, hz_eq⟩
    dsimp only at hz_eq
    exact hx_not_l2 (hz_eq ▸ left_mem_line x z)
  · rcases hl_3 with ⟨z, -, hz_eq⟩
    dsimp only at hz_eq
    exact hx_not_l2 (hz_eq ▸ left_mem_line x z)
  · exact hx_not_l2 (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hl_a2).2
  · rcases hl_1s with ⟨u', hu', hu'_eq⟩
    dsimp only at hu'_eq
    exact hws_not_l2 (hu'_eq ▸ left_mem_line wStar u')

/-- Shared consequences when $|N^3(x)| = 1$, $A_1(x) = \emptyset$, and $w^* \in A_2(x)$. -/
private lemma single_distSet_three_props (hdiam : G.diam = 3) {x wStar : V}
    (hN3_1 : (distSet G x 3).ncard = 1) (hwStar : wStar ∈ setA2 G x) :
    distSet G x 3 = {wStar} ∧
    G.neighborSet wStar = {mapF G x wStar} ∧
    linesLA2 G x = (fun u ↦ line G wStar u) '' (distSet G wStar 2 ∩ G.neighborSet x) := by
  have hN3_eq : distSet G x 3 = {wStar} := by
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hN3_1
    have hm : wStar ∈ distSet G x 3 := hwStar.1.1
    rw [hz, Set.mem_singleton_iff] at hm
    exact hm ▸ hz
  have hvStar2 : mapF G x wStar ∈ distSet G x 2 := (mapF_spec hwStar.1).1
  have hadj_w_vs : G.Adj wStar (mapF G x wStar) :=
    (adj_iff_eq_mapF_of_mem_setA hdiam hwStar.1 hvStar2).mpr rfl
  have hN_ws : G.neighborSet wStar = {mapF G x wStar} := by
    ext z
    simp only [mem_neighborSet, Set.mem_singleton_iff]
    refine ⟨fun hadj ↦ ?_, fun h ↦ h ▸ hadj_w_vs⟩
    rcases neighbor_mem_distSet_two_or_three hdiam hwStar.1.1 hadj with hz2 | hz3
    · exact (adj_iff_eq_mapF_of_mem_setA hdiam hwStar.1 hz2).mp hadj
    · rw [hN3_eq, Set.mem_singleton_iff] at hz3
      exact absurd (hz3 ▸ hadj) (G.loopless.irrefl wStar)
  have hA2_eq : setA2 G x = {wStar} :=
    Set.Subset.antisymm (fun _ hz ↦ hN3_eq ▸ hz.1.1) (Set.singleton_subset_iff.mpr hwStar)
  have hla2_eq :
      linesLA2 G x = (fun u ↦ line G wStar u) '' (distSet G wStar 2 ∩ G.neighborSet x) := by
    ext l
    simp only [linesLA2_def, hA2_eq, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨w', hw', u, hu, hl⟩ ↦ ⟨u, hw' ▸ hu, hw' ▸ hl.symm⟩,
      fun ⟨u, hu, hl⟩ ↦ ⟨wStar, rfl, u, hu, hl.symm⟩⟩
  exact ⟨hN3_eq, hN_ws, hla2_eq⟩

/-- If $G$ has diameter 3, $\ell(G) < |V|$, $R_1 = \emptyset$, $x \in R$, and
$A_1(x) = \emptyset$, then $|N^2(x)| = 1$. -/
theorem claim_r1_empty_a1_empty_distSet_two_ncard [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) (hR1 : setR1 G = ∅) {x : V}
    (hx : x ∈ setR G) (hA1 : setA1 G x = ∅) :
    (distSet G x 2).ncard = 1 := by
  have hN3_1 := claim_r1_empty_a1_empty_distSet_three_ncard hdiam hlt hx hA1
  obtain ⟨wStar, hwStarA⟩ := mem_setR_iff_setA_nonempty.mp hx
  have hwStar : wStar ∈ setA2 G x := ⟨hwStarA, fun hm ↦ by simp [hA1] at hm⟩
  obtain ⟨hN3_eq, hN_ws, hla2_eq⟩ := single_distSet_three_props hdiam hN3_1 hwStar
  let vStar := mapF G x wStar
  have hvStar2 : vStar ∈ distSet G x 2 := (mapF_spec hwStarA).1
  have hadj_w_vs : G.Adj wStar vStar :=
    (adj_iff_eq_mapF_of_mem_setA hdiam hwStarA hvStar2).mpr rfl
  obtain ⟨hdist_ws, huniv_w_vs⟩ :=
    dist_eq_one_add_and_line_univ_of_neighborSet_singleton hdiam hN_ws
  have hws_not_R : wStar ∉ setR G := by
    intro hR
    have h2 := two_le_ncard_neighborSet_of_mem_setR hdiam hR1 hR
    rw [hN_ws, Set.ncard_singleton] at h2
    omega
  have hl3_sub_l2 : linesAtDist G x 3 ⊆ linesAtDist G x 2 := by
    rintro l ⟨z, hz3, rfl⟩
    rw [hN3_eq, Set.mem_singleton_iff] at hz3
    exact ⟨vStar, hvStar2, hz3 ▸ (mapF_spec hwStarA).2.1⟩
  let L2Star := linesLStar G x wStar
  have hL2Star_props :
      (∀ l ∈ L2Star, l ∈ graphLines G ∧ x ∉ l) ∧
        Disjoint L2Star (linesL1Star G x wStar) ∧
        L2Star.ncard + 1 = (distSet G x 2).ncard := by
    have hv_d : ∀ v ∈ distSet G x 2 \ {vStar},
        wStar ≠ v ∧ x ∉ line G wStar v ∧ (G.dist wStar v = 2 ∨ G.dist wStar v = 3) := by
      rintro v ⟨hv2, hv_ne⟩
      have hwv_ne : wStar ≠ v := by
        intro h
        have h3 : G.dist x wStar = 3 := hwStarA.1
        have h2 : G.dist x v = 2 := hv2
        rw [h] at h3
        omega
      have hd_eq : G.dist wStar v = 1 + G.dist vStar v := hdist_ws v hwv_ne.symm
      have hconn := connected_of_diam_eq_three hdiam
      have hpos : 0 < G.dist vStar v := hconn.pos_dist_of_ne (Ne.symm hv_ne)
      have hle3 : G.dist wStar v ≤ 3 := dist_le_three_of_diam_eq_three hdiam wStar v
      have hx_not : x ∉ line G wStar v := by
        rw [mem_line_iff_dist hwv_ne]
        have h1 : G.dist x wStar = 3 := hwStarA.1
        have h2 : G.dist wStar x = 3 := SimpleGraph.dist_comm.trans h1
        have h3 : G.dist x v = 2 := hv2
        have h4 : G.dist v x = 2 := SimpleGraph.dist_comm.trans h3
        have h5 : G.dist v wStar = G.dist wStar v := SimpleGraph.dist_comm
        omega
      exact ⟨hwv_ne, hx_not, by omega⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro l ⟨v, hv, rfl⟩
      obtain ⟨hwv_ne, hx_not, -⟩ := hv_d v hv
      exact ⟨line_mem_graphLines hwv_ne, hx_not⟩
    · rw [Set.disjoint_left]
      rintro l ⟨v, hv, rfl⟩ ⟨u, ⟨hu3, hux⟩, hu_eq⟩
      dsimp only at hu_eq
      rcases (hv_d v hv).2.2 with hd2 | hd3
      · apply hws_not_R
        exact ⟨line G wStar v, ⟨v, hd2, rfl⟩, u, hu3, hu_eq⟩
      · have hvu_ne : u ≠ v := by
          intro h
          have h1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hux
          have h2 : G.dist x v = 2 := hv.1
          rw [h] at h1
          omega
        exact hvu_ne (injOn_line_distSet hdiam wStar (Or.inr rfl) hu3 hd3 hu_eq)
    · have hinj : Set.InjOn (fun v ↦ line G wStar v) (distSet G x 2 \ {vStar}) := by
        intro v₁ hv₁ v₂ hv₂ heq
        dsimp only at heq
        rcases (hv_d v₁ hv₁).2.2 with hd1_2 | hd1_3
        · rcases (hv_d v₂ hv₂).2.2 with hd2_2 | hd2_3
          · exact injOn_line_distSet hdiam wStar (Or.inl rfl) hd1_2 hd2_2 heq
          · exfalso
            exact hws_not_R ⟨line G wStar v₁, ⟨v₁, hd1_2, rfl⟩, v₂, hd2_3, heq.symm⟩
        · rcases (hv_d v₂ hv₂).2.2 with hd2_2 | hd2_3
          · exfalso
            exact hws_not_R ⟨line G wStar v₂, ⟨v₂, hd2_2, rfl⟩, v₁, hd1_3, heq⟩
          · exact injOn_line_distSet hdiam wStar (Or.inr rfl) hd1_3 hd2_3 heq
      dsimp only [L2Star]
      rw [linesLStar_def, hinj.ncard_image]
      exact Set.ncard_sdiff_singleton_add_one hvStar2
  obtain ⟨hl2s_mem, hl2s_disj_l1, hl2s_card⟩ := hL2Star_props
  obtain ⟨hS1_sub, -⟩ := r1_empty_a1_empty_base_ncard hdiam hA1 hwStar
  obtain ⟨hd_la2_2, hd_la2_3, -, -⟩ := claim_linesLA2_disjoint_and_ncard hdiam x
  obtain ⟨hl1_mem, hl1_card⟩ := linesL1Star_props hdiam hwStarA.1
  let S₁ := linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA2 G x ∪ linesL1Star G x wStar
  have hd_S1_L2 : Disjoint S₁ L2Star := by
    rw [Set.disjoint_left]
    intro l hl hl2s
    rcases hl with ((hl2 | hl3) | hla2) | hl1s
    · rcases hl2 with ⟨z, -, rfl⟩
      exact (hl2s_mem _ hl2s).2 (left_mem_line x z)
    · rcases hl3 with ⟨z, -, rfl⟩
      exact (hl2s_mem _ hl2s).2 (left_mem_line x z)
    · exact (hl2s_mem _ hl2s).2 (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hla2).2
    · exact Set.disjoint_right.mp hl2s_disj_l1 hl1s hl2s
  have hS1_card_exact : S₁.ncard = (distSet G x 2).ncard + (G.neighborSet x).ncard := by
    have hd_la2 : Disjoint (linesAtDist G x 2 ∪ linesAtDist G x 3) (linesLA2 G x) :=
      Disjoint.union_left hd_la2_2.symm hd_la2_3.symm
    have hd_l1 :
        Disjoint (linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA2 G x)
          (linesL1Star G x wStar) := by
      rw [Set.disjoint_left]
      intro l hl hl1
      have hx_not := (hl1_mem l hl1).2.2
      rcases hl with (⟨v, -, rfl⟩ | ⟨w, -, rfl⟩) | hla2
      · exact hx_not (left_mem_line x v)
      · exact hx_not (left_mem_line x w)
      · exact hx_not (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hla2).2
    have hunion_23 : linesAtDist G x 2 ∪ linesAtDist G x 3 = linesAtDist G x 2 :=
      Set.union_eq_self_of_subset_right hl3_sub_l2
    have hla2_card : (linesLA2 G x).ncard = (distSet G wStar 2 ∩ G.neighborSet x).ncard := by
      rw [hla2_eq]
      exact ncard_image_line_of_subset_distSet hdiam (Or.inl rfl) Set.inter_subset_left
    have hN_card := ncard_neighborSet_eq_add_dist_two_three hdiam hwStarA.1
    dsimp [S₁]
    rw [Set.ncard_union_eq hd_l1, Set.ncard_union_eq hd_la2, hunion_23,
      ncard_linesAtDist_eq hdiam x (Or.inl rfl), hla2_card, hl1_card, add_assoc, ← hN_card]
  have hS2_sub : S₁ ∪ L2Star ⊆ graphLines G :=
    Set.union_subset hS1_sub (fun l hl ↦ (hl2s_mem l hl).1)
  have hS2_le : (S₁ ∪ L2Star).ncard ≤ lineCount G := Set.ncard_le_ncard hS2_sub
  rw [Set.ncard_union_eq hd_S1_L2, hS1_card_exact] at hS2_le
  have hcard_V := card_eq_sum_ncard_distSets hdiam x
  have hN2_pos : 1 ≤ (distSet G x 2).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨vStar, hvStar2⟩
  have hN2_le2 : (distSet G x 2).ncard ≤ 2 := by omega
  by_contra hne1
  have hN2_eq2 : (distSet G x 2).ncard = 2 := by omega
  have hS2_all : S₁ ∪ L2Star = graphLines G := by
    refine Set.eq_of_subset_of_ncard_le hS2_sub ?_
    rw [Set.ncard_union_eq hd_S1_L2, hS1_card_exact]
    change lineCount G ≤ _
    omega
  have hex_v : ∃ v : V, v ≠ vStar ∧ distSet G x 2 = {vStar, v} := by
    have hdiff_card : (distSet G x 2 \ {vStar}).ncard = 1 := by
      have hd := Set.ncard_sdiff_singleton_add_one hvStar2
      omega
    obtain ⟨v, hv_eq⟩ := Set.ncard_eq_one.mp hdiff_card
    have hv_mem : v ∈ distSet G x 2 \ {vStar} := by simp [hv_eq]
    refine ⟨v, hv_mem.2, ?_⟩
    ext z
    refine ⟨fun hz ↦ ?_, ?_⟩
    · by_cases hzv : z = vStar
      · exact Or.inl hzv
      · have hz_in : z ∈ distSet G x 2 \ {vStar} := ⟨hz, hzv⟩
        rw [hv_eq, Set.mem_singleton_iff] at hz_in
        exact Or.inr hz_in
    · rintro (rfl | rfl)
      · exact hvStar2
      · exact hv_mem.1
  obtain ⟨v, hv_ne, hN2_pair⟩ := hex_v
  have hv2 : v ∈ distSet G x 2 := by simp [hN2_pair]
  have huniv_in : (Set.univ : Set V) ∈ S₁ ∪ L2Star := by
    rw [hS2_all, ← huniv_w_vs]
    exact line_mem_graphLines hadj_w_vs.ne
  have huniv_not_2 : (Set.univ : Set V) ∉ linesAtDist G x 2 := by
    rintro ⟨z, hz2, hz_eq⟩
    dsimp only at hz_eq
    rw [hN2_pair] at hz2
    rcases hz2 with rfl | rfl
    · have hnot := not_mem_line_of_mem_distSet hdiam (Or.inl rfl) hvStar2 hv2 hv_ne.symm
      rw [hz_eq] at hnot
      exact hnot trivial
    · have hnot := not_mem_line_of_mem_distSet hdiam (Or.inl rfl) hv2 hvStar2 hv_ne
      rw [hz_eq] at hnot
      exact hnot trivial
  have huniv_in_LA2 : (Set.univ : Set V) ∈ linesLA2 G x := by
    rcases huniv_in with ((((hl2 | hl3) | hla2) | hl1s) | hl2s)
    · exact absurd hl2 huniv_not_2
    · exact absurd (hl3_sub_l2 hl3) huniv_not_2
    · exact hla2
    · exact False.elim ((hl1_mem Set.univ hl1s).2.2 trivial)
    · exact False.elim ((hl2s_mem Set.univ hl2s).2 trivial)
  rw [hla2_eq] at huniv_in_LA2
  rcases huniv_in_LA2 with ⟨u₀, hu₀, hu₀_eq⟩
  dsimp only at hu₀_eq
  have hN2_ws_single : distSet G wStar 2 ∩ G.neighborSet x = {u₀} := by
    ext u'
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hu' ↦ ?_, fun h ↦ h ▸ hu₀⟩
    by_contra hne_u
    have hnot := not_mem_line_of_mem_distSet hdiam (Or.inl rfl) hu₀.1 hu'.1 (Ne.symm hne_u)
    rw [hu₀_eq] at hnot
    exact hnot trivial
  have hdeg2 := two_le_ncard_neighborSet_of_mem_setR hdiam hR1 hx
  have hex_u : (G.neighborSet x \ {u₀}).Nonempty := by
    have hd := Set.ncard_sdiff_singleton_add_one hu₀.2
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  rcases hex_u with ⟨u, hux, hu_ne_u0⟩
  have hu3 : u ∈ distSet G wStar 3 := by
    obtain ⟨hN_union, -⟩ := neighborSet_eq_union_dist_two_three hdiam hwStarA.1
    have hm : u ∈ G.neighborSet x := hux
    rw [hN_union] at hm
    rcases hm with hm2 | hm3
    · rw [hN2_ws_single, Set.mem_singleton_iff] at hm2
      exact absurd hm2 hu_ne_u0
    · exact hm3.1
  have hadj_u0_u : G.Adj u₀ u := by
    have hu_in : u ∈ line G wStar u₀ := by
      rw [hu₀_eq]
      trivial
    have hwu0_ne : wStar ≠ u₀ := by
      intro h
      have h2 : G.dist wStar u₀ = 2 := hu₀.1
      rw [h, SimpleGraph.dist_self] at h2
      omega
    rw [mem_line_iff_dist hwu0_ne] at hu_in
    have hconn := connected_of_diam_eq_three hdiam
    have hpos : 0 < G.dist u₀ u := hconn.pos_dist_of_ne (Ne.symm hu_ne_u0)
    have hle3 : G.dist u₀ u ≤ 3 := dist_le_three_of_diam_eq_three hdiam u₀ u
    have h2 : G.dist wStar u₀ = 2 := hu₀.1
    have h3 : G.dist wStar u = 3 := hu3
    have hc : G.dist u wStar = 3 := SimpleGraph.dist_comm.trans h3
    have hc2 : G.dist u u₀ = G.dist u₀ u := SimpleGraph.dist_comm
    exact dist_eq_one_iff_adj.mp (by omega)
  have hadj_u0_v : G.Adj u₀ v := by
    have hv_ne_u0 : u₀ ≠ v := by
      intro h
      have h1 : G.dist x u₀ = 1 := dist_eq_one_iff_adj.mpr hu₀.2
      have h2 : G.dist x v = 2 := hv2
      rw [h] at h1
      omega
    have hdw_v : G.dist wStar v = 3 := by
      have hwv_ne : wStar ≠ v := by
        intro h
        have h3 : G.dist x wStar = 3 := hwStarA.1
        have h2 : G.dist x v = 2 := hv2
        rw [h] at h3
        omega
      have hd_eq := hdist_ws v hwv_ne.symm
      have hconn := connected_of_diam_eq_three hdiam
      have hpos : 0 < G.dist vStar v := hconn.pos_dist_of_ne hv_ne.symm
      dsimp only [vStar] at hpos
      have hle3 := dist_le_three_of_diam_eq_three hdiam wStar v
      by_contra hne3
      have hd2 : G.dist wStar v = 2 := by omega
      have hnot := not_mem_line_of_mem_distSet hdiam (Or.inl rfl) hu₀.1 hd2 hv_ne_u0
      rw [hu₀_eq] at hnot
      exact hnot trivial
    have hv_in : v ∈ line G wStar u₀ := by
      rw [hu₀_eq]
      trivial
    have hwu0_ne : wStar ≠ u₀ := by
      intro h
      have h2 : G.dist wStar u₀ = 2 := hu₀.1
      rw [h, SimpleGraph.dist_self] at h2
      omega
    rw [mem_line_iff_dist hwu0_ne] at hv_in
    have hconn := connected_of_diam_eq_three hdiam
    have hpos : 0 < G.dist u₀ v := hconn.pos_dist_of_ne hv_ne_u0
    have hle3 : G.dist u₀ v ≤ 3 := dist_le_three_of_diam_eq_three hdiam u₀ v
    have h2 : G.dist wStar u₀ = 2 := hu₀.1
    have hc1 : G.dist v wStar = 3 := SimpleGraph.dist_comm.trans hdw_v
    have hc2 : G.dist v u₀ = G.dist u₀ v := SimpleGraph.dist_comm
    exact dist_eq_one_iff_adj.mp (by omega)
  have hxu_ne : x ≠ u := (hux : G.Adj x u).ne
  have hws_not_xu : wStar ∉ line G x u := by
    rw [mem_line_iff_dist hxu_ne]
    have h1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hux
    have h3 : G.dist x wStar = 3 := hwStarA.1
    have h3' : G.dist wStar x = 3 := SimpleGraph.dist_comm.trans h3
    have h3'' : G.dist wStar u = 3 := hu3
    have hc : G.dist u wStar = 3 := SimpleGraph.dist_comm.trans hu3
    omega
  have hxu_in_all : line G x u ∈ S₁ ∪ L2Star := by
    rw [hS2_all]
    exact line_mem_graphLines hxu_ne
  have hxu_eq_xv : line G x u = line G x v := by
    rcases hxu_in_all with ((((hl2 | hl3) | hla2) | hl1s) | hl2s)
    · rcases hl2 with ⟨z, hz2, hz_eq⟩
      dsimp only at hz_eq
      rw [hN2_pair] at hz2
      rcases hz2 with rfl | rfl
      · exfalso
        have hws_in_xvs : wStar ∈ line G x vStar := by
          rw [(mapF_spec hwStarA).2.1]
          exact right_mem_line x wStar
        exact hws_not_xu (hz_eq ▸ hws_in_xvs)
      · exact hz_eq.symm
    · rcases hl3 with ⟨z, hz3, hz_eq⟩
      dsimp only at hz_eq
      rw [hN3_eq, Set.mem_singleton_iff] at hz3
      subst hz3
      exact False.elim (hws_not_xu (hz_eq ▸ right_mem_line x z))
    · rw [hla2_eq] at hla2
      rcases hla2 with ⟨z, -, hz_eq⟩
      dsimp only at hz_eq
      exact False.elim (hws_not_xu (hz_eq ▸ left_mem_line wStar z))
    · exact False.elim (hws_not_xu (hl1_mem _ hl1s).2.1)
    · rcases hl2s with ⟨z, -, hz_eq⟩
      dsimp only at hz_eq
      exact False.elim (hws_not_xu (hz_eq ▸ left_mem_line wStar z))
  have hu0_in_xv : u₀ ∈ line G x v := by
    rw [mem_line_iff_dist (fun h ↦ by
      have h2 : G.dist x v = 2 := hv2
      rw [← h, SimpleGraph.dist_self] at h2
      omega)]
    right
    left
    have h1 : G.dist x u₀ = 1 := dist_eq_one_iff_adj.mpr hu₀.2
    have h1' : G.dist u₀ v = 1 := dist_eq_one_iff_adj.mpr hadj_u0_v
    have h2 : G.dist x v = 2 := hv2
    omega
  have hu0_not_xu : u₀ ∉ line G x u := by
    rw [mem_line_iff_dist hxu_ne]
    have h1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hux
    have h2 : G.dist x u₀ = 1 := dist_eq_one_iff_adj.mpr hu₀.2
    have h3 : G.dist u₀ x = 1 := SimpleGraph.dist_comm.trans h2
    have h4 : G.dist u₀ u = 1 := dist_eq_one_iff_adj.mpr hadj_u0_u
    have h5 : G.dist u u₀ = 1 := SimpleGraph.dist_comm.trans h4
    omega
  exact hu0_not_xu (hxu_eq_xv.symm ▸ hu0_in_xv)

/-- Auxiliary remainder line family
$L_{\mathrm{rem}}(x, w^*) = \{\overline{uu'} : u \neq u' \in N^2(w^*) \cap N(x)\} \cup
\{\overline{xu} : u \in N^3(w^*) \cap N(x)\}$. -/
@[expose]
def linesLRem (G : SimpleGraph V) (x wStar : V) : Set (Set V) :=
  {l : Set V | ∃ u ∈ distSet G wStar 2 ∩ G.neighborSet x,
    ∃ u' ∈ distSet G wStar 2 ∩ G.neighborSet x, u ≠ u' ∧ l = line G u u'} ∪
  (fun u ↦ line G x u) '' (distSet G wStar 3 ∩ G.neighborSet x)

/-- Common structural setup after Claims 3.4.1 and 3.4.2: $N^3(x) = \{w^*\}$,
$N^2(x) = \{v^*\}$, $N(w^*) = \{v^*\}$, $|L_{\mathrm{rem}}| = 1$, and
`graphLines G = {line G x w*} ∪ linesLA2 G x ∪ linesL1Star G x w* ∪ linesLRem G x w*`. -/
private lemma r1_empty_a1_empty_reduced_setup [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) (hR1 : setR1 G = ∅) {x wStar : V}
    (hx : x ∈ setR G) (hA1 : setA1 G x = ∅) (hwStarA : wStar ∈ setA G x) :
    let vStar := mapF G x wStar
    distSet G x 3 = {wStar} ∧
    distSet G x 2 = {vStar} ∧
    G.neighborSet wStar = {vStar} ∧
    (∀ u ∈ G.neighborSet x,
      (u ∈ distSet G wStar 2 ↔ G.Adj vStar u) ∧
      (u ∈ distSet G wStar 3 ↔ ¬ G.Adj vStar u)) ∧
    (∀ l ∈ linesLRem G x wStar, l ∈ graphLines G ∧ wStar ∉ l) ∧
    (linesLRem G x wStar).ncard = 1 ∧
    graphLines G =
      {line G x wStar} ∪ linesLA2 G x ∪ linesL1Star G x wStar ∪ linesLRem G x wStar ∧
    (Set.univ = line G x wStar ∨ Set.univ ∈ linesLA2 G x) := by
  intro vStar
  have hN3_1 := claim_r1_empty_a1_empty_distSet_three_ncard hdiam hlt hx hA1
  have hN2_1 := claim_r1_empty_a1_empty_distSet_two_ncard hdiam hlt hR1 hx hA1
  have hwStar : wStar ∈ setA2 G x := ⟨hwStarA, fun hm ↦ by simp [hA1] at hm⟩
  obtain ⟨hN3_eq, hN_ws, hla2_eq⟩ := single_distSet_three_props hdiam hN3_1 hwStar
  have hvStar2 : vStar ∈ distSet G x 2 := (mapF_spec hwStarA).1
  have hN2_eq : distSet G x 2 = {vStar} := by
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hN2_1
    have hm : vStar ∈ distSet G x 2 := hvStar2
    rw [hz, Set.mem_singleton_iff] at hm
    exact hm ▸ hz
  have hadj_w_vs : G.Adj wStar vStar :=
    (adj_iff_eq_mapF_of_mem_setA hdiam hwStarA hvStar2).mpr rfl
  obtain ⟨hdist_ws, huniv_w_vs⟩ :=
    dist_eq_one_add_and_line_univ_of_neighborSet_singleton hdiam hN_ws
  have hu_dist_iff : ∀ u ∈ G.neighborSet x,
      (u ∈ distSet G wStar 2 ↔ G.Adj vStar u) ∧
      (u ∈ distSet G wStar 3 ↔ ¬ G.Adj vStar u) := by
    intro u hux
    have hu_ne_ws : u ≠ wStar := by
      intro h
      have h1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hux
      have h3 : G.dist x wStar = 3 := hwStarA.1
      rw [h] at h1
      omega
    have hu_ne_vs : vStar ≠ u := by
      intro h
      have h1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hux
      have h2 : G.dist x vStar = 2 := hvStar2
      rw [h] at h2
      omega
    have hd_eq := hdist_ws u hu_ne_ws
    have hconn := connected_of_diam_eq_three hdiam
    have hpos : 0 < G.dist vStar u := hconn.pos_dist_of_ne hu_ne_vs
    have hle3 := dist_le_three_of_diam_eq_three hdiam wStar u
    rw [mem_distSet_iff, mem_distSet_iff, ← dist_eq_one_iff_adj]
    dsimp only [vStar] at hpos ⊢
    omega
  have hlrem_mem : ∀ l ∈ linesLRem G x wStar, l ∈ graphLines G ∧ wStar ∉ l := by
    rintro l (⟨u, hu, u', hu', hne, rfl⟩ | ⟨u, ⟨hu3, hux⟩, rfl⟩)
    · have hu_ne : u ≠ wStar := by
        intro h
        have h2 : G.dist wStar u = 2 := hu.1
        rw [h, SimpleGraph.dist_self] at h2
        omega
      have hu'_ne : u' ≠ wStar := by
        intro h
        have h2 : G.dist wStar u' = 2 := hu'.1
        rw [h, SimpleGraph.dist_self] at h2
        omega
      exact ⟨line_mem_graphLines hne,
        not_mem_line_of_dist_eq hdiam hne hu_ne hu'_ne hu.1 hu'.1 (Or.inl rfl)⟩
    · have hxu_ne : x ≠ u := (hux : G.Adj x u).ne
      have hx_ne : x ≠ wStar := by
        intro h
        have h3 : G.dist x wStar = 3 := hwStarA.1
        rw [h, SimpleGraph.dist_self] at h3
        omega
      have hu_ne : u ≠ wStar := by
        intro h
        have h3 : G.dist wStar u = 3 := hu3
        rw [h, SimpleGraph.dist_self] at h3
        omega
      have hw_x3 : G.dist wStar x = 3 := SimpleGraph.dist_comm.trans hwStarA.1
      exact ⟨line_mem_graphLines hxu_ne,
        not_mem_line_of_dist_eq hdiam hxu_ne hx_ne hu_ne hw_x3 hu3 (Or.inr rfl)⟩
  obtain ⟨uStar, huStar⟩ := (nonempty_inter_of_mem_distSet_three hdiam hwStarA.1).2
  have hdeg2 := two_le_ncard_neighborSet_of_mem_setR hdiam hR1 hx
  have hlrem_nonempty : (linesLRem G x wStar).Nonempty := by
    have hex_u : (G.neighborSet x \ {uStar}).Nonempty := by
      have hd := Set.ncard_sdiff_singleton_add_one huStar.2
      exact Set.nonempty_of_ncard_ne_zero (by omega)
    rcases hex_u with ⟨u, hux, hu_ne⟩
    have hu_ne' : uStar ≠ u := fun h ↦ hu_ne (Set.mem_singleton_iff.mpr h.symm)
    obtain ⟨hN_union, -⟩ := neighborSet_eq_union_dist_two_three hdiam hwStarA.1
    have hm : u ∈ G.neighborSet x := hux
    rw [hN_union] at hm
    rcases hm with hm2 | hm3
    · exact ⟨line G uStar u, Or.inl ⟨uStar, huStar, u, hm2, hu_ne', rfl⟩⟩
    · exact ⟨line G x u, Or.inr ⟨u, hm3, rfl⟩⟩
  let S₃ := ({line G x wStar} : Set (Set V)) ∪ linesLA2 G x ∪ linesL1Star G x wStar
  obtain ⟨hd_la2_2, hd_la2_3, -, -⟩ := claim_linesLA2_disjoint_and_ncard hdiam x
  obtain ⟨hl1_mem, hl1_card⟩ := linesL1Star_props hdiam hwStarA.1
  have hl3_eq : linesAtDist G x 3 = {line G x wStar} := by
    ext l
    simp only [linesAtDist_def, hN3_eq, Set.image_singleton]
  have hl2_eq : linesAtDist G x 2 = {line G x wStar} := by
    have hv_line : line G x vStar = line G x wStar := (mapF_spec hwStarA).2.1
    ext l
    simp only [linesAtDist_def, hN2_eq, Set.image_singleton, hv_line]
  have hS3_sub : S₃ ⊆ graphLines G := by
    intro l hl
    rcases hl with (hl3 | hla2) | hl1
    · rw [← hl3_eq] at hl3
      exact linesAtDist_subset_graphLines x (by omega) hl3
    · exact (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hla2).1
    · exact (hl1_mem l hl1).1
  have hS3_ws : ∀ l ∈ S₃, wStar ∈ l := by
    rintro l ((rfl | hla2) | hl1)
    · exact right_mem_line x wStar
    · rw [hla2_eq] at hla2
      rcases hla2 with ⟨u, -, rfl⟩
      exact left_mem_line wStar u
    · exact (hl1_mem l hl1).2.1
  have hd_S3_rem : Disjoint S₃ (linesLRem G x wStar) := by
    rw [Set.disjoint_left]
    intro l hl3 hlrem
    exact (hlrem_mem l hlrem).2 (hS3_ws l hl3)
  have hS3_card : S₃.ncard = 1 + (G.neighborSet x).ncard := by
    have hd1 : Disjoint ({line G x wStar} : Set (Set V)) (linesLA2 G x) := by
      rw [← hl3_eq]
      exact hd_la2_3.symm
    have hd2 :
        Disjoint (({line G x wStar} : Set (Set V)) ∪ linesLA2 G x)
          (linesL1Star G x wStar) := by
      rw [Set.disjoint_left]
      rintro l (rfl | hla2) hl1
      · exact (hl1_mem _ hl1).2.2 (left_mem_line x wStar)
      · exact (hl1_mem _ hl1).2.2 (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hla2).2
    have hla2_card : (linesLA2 G x).ncard = (distSet G wStar 2 ∩ G.neighborSet x).ncard := by
      rw [hla2_eq]
      exact ncard_image_line_of_subset_distSet hdiam (Or.inl rfl) Set.inter_subset_left
    have hN_card := ncard_neighborSet_eq_add_dist_two_three hdiam hwStarA.1
    dsimp only [S₃]
    rw [Set.ncard_union_eq hd2, Set.ncard_union_eq hd1, Set.ncard_singleton,
      hla2_card, hl1_card, add_assoc, ← hN_card]
  have hAll_sub : S₃ ∪ linesLRem G x wStar ⊆ graphLines G :=
    Set.union_subset hS3_sub (fun l hl ↦ (hlrem_mem l hl).1)
  have hAll_le : (S₃ ∪ linesLRem G x wStar).ncard ≤ lineCount G := Set.ncard_le_ncard hAll_sub
  rw [Set.ncard_union_eq hd_S3_rem, hS3_card] at hAll_le
  have hlrem_pos : 1 ≤ (linesLRem G x wStar).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr hlrem_nonempty
  have hcard_V := card_eq_sum_ncard_distSets hdiam x
  have hlrem_1 : (linesLRem G x wStar).ncard = 1 := by omega
  have hAll_eq : graphLines G = S₃ ∪ linesLRem G x wStar := by
    refine (Set.eq_of_subset_of_ncard_le hAll_sub ?_).symm
    rw [Set.ncard_union_eq hd_S3_rem, hS3_card]
    change lineCount G ≤ _
    omega
  have huniv_cases : Set.univ = line G x wStar ∨ Set.univ ∈ linesLA2 G x := by
    have huniv_in : (Set.univ : Set V) ∈ S₃ ∪ linesLRem G x wStar := by
      rw [← hAll_eq, ← huniv_w_vs]
      exact line_mem_graphLines hadj_w_vs.ne
    rcases huniv_in with (((heq1 | hla2) | hl1) | hlrem)
    · exact Or.inl (Set.mem_singleton_iff.mp heq1)
    · exact Or.inr hla2
    · exact False.elim ((hl1_mem Set.univ hl1).2.2 trivial)
    · exact False.elim ((hlrem_mem Set.univ hlrem).2 trivial)
  exact ⟨hN3_eq, hN2_eq, hN_ws, hu_dist_iff, hlrem_mem, hlrem_1, hAll_eq, huniv_cases⟩

/-- If $G$ has diameter 3, $\ell(G) < |V|$, $R_1 = \emptyset$, $x \in R$,
$A_1(x) = \emptyset$, $w^* \in A_2(x)$, and $V = \overline{xw^*}$, then $G$ is isomorphic
to $G_a$ or $G_b$. -/
theorem claim_r1_empty_a1_empty_univ_eq_line [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) (hR1 : setR1 G = ∅) {x wStar : V}
    (hx : x ∈ setR G) (hA1 : setA1 G x = ∅) (hwStar : wStar ∈ setA2 G x)
    (huniv : (Set.univ : Set V) = line G x wStar) :
    Nonempty (G ≃g graphGa) ∨ Nonempty (G ≃g graphGb) := by
  obtain ⟨hN3_eq, hN2_eq, hN_ws, hu_dist_iff, -, hlrem_1, -, -⟩ :=
    r1_empty_a1_empty_reduced_setup hdiam hlt hR1 hx hA1 hwStar.1
  let vStar := mapF G x wStar
  have hvStar2 : vStar ∈ distSet G x 2 := (mapF_spec hwStar.1).1
  have hadj_w_vs : G.Adj wStar vStar :=
    (adj_iff_eq_mapF_of_mem_setA hdiam hwStar.1 hvStar2).mpr rfl
  have hN_in_w2 : ∀ u ∈ G.neighborSet x, u ∈ distSet G wStar 2 ∧ G.Adj vStar u := by
    intro u hux
    have hu_in : u ∈ line G x wStar := by
      rw [← huniv]
      trivial
    have hwx_ne : x ≠ wStar := by
      intro h
      have h3 : G.dist x wStar = 3 := hwStar.1.1
      rw [h, SimpleGraph.dist_self] at h3
      omega
    rw [mem_line_iff_dist hwx_ne] at hu_in
    obtain ⟨hN_union, -⟩ := neighborSet_eq_union_dist_two_three hdiam hwStar.1.1
    have hm : u ∈ G.neighborSet x := hux
    rw [hN_union] at hm
    rcases hm with hm2 | hm3
    · exact ⟨hm2.1, (hu_dist_iff u hux).1.mp hm2.1⟩
    · exfalso
      have h1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hux
      have h1' : G.dist u x = 1 := SimpleGraph.dist_comm.trans h1
      have h3 : G.dist x wStar = 3 := hwStar.1.1
      have h3' : G.dist wStar u = 3 := hm3.1
      have h3'' : G.dist u wStar = 3 := SimpleGraph.dist_comm.trans h3'
      omega
  have hdeg2 := two_le_ncard_neighborSet_of_mem_setR hdiam hR1 hx
  have hdeg_eq2 : (G.neighborSet x).ncard = 2 := by
    by_contra hne2
    have hge3 : 3 ≤ (G.neighborSet x).ncard := by omega
    obtain ⟨u₁, hux1⟩ : (G.neighborSet x).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    have hd1 := Set.ncard_sdiff_singleton_add_one hux1
    obtain ⟨u₂, hux2, hu12_ne0⟩ : (G.neighborSet x \ {u₁}).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    have hu12_ne : u₁ ≠ u₂ := fun h ↦ hu12_ne0 (Set.mem_singleton_iff.mpr h.symm)
    have hsub12 : ({u₁, u₂} : Set V) ⊆ G.neighborSet x := by
      intro z hz
      rcases hz with rfl | rfl
      · exact hux1
      · exact hux2
    have hdiff2 : (G.neighborSet x \ {u₁, u₂}).Nonempty := by
      have hun := Set.sdiff_union_of_subset hsub12
      have hdisj : Disjoint (G.neighborSet x \ {u₁, u₂}) ({u₁, u₂} : Set V) :=
        Set.disjoint_left.mpr (fun _ h1 h2 ↦ h1.2 h2)
      have hc := Set.ncard_union_eq hdisj
      rw [hun, Set.ncard_pair hu12_ne] at hc
      exact Set.nonempty_of_ncard_ne_zero (by omega)
    rcases hdiff2 with ⟨u₃, hux3, hu3_not⟩
    have hu13_ne : u₁ ≠ u₃ := fun h ↦ hu3_not (Or.inl h.symm)
    have hu23_ne : u₂ ≠ u₃ := fun h ↦ hu3_not (Or.inr h.symm)
    obtain ⟨l₀, hlrem_eq⟩ := Set.ncard_eq_one.mp hlrem_1
    have hpair_eq_l0 : ∀ a ∈ G.neighborSet x, ∀ b ∈ G.neighborSet x, a ≠ b →
        line G a b = l₀ := by
      intro a ha b hb hab
      have hm : line G a b ∈ linesLRem G x wStar :=
        Or.inl ⟨a, ⟨(hN_in_w2 a ha).1, ha⟩, b, ⟨(hN_in_w2 b hb).1, hb⟩, hab, rfl⟩
      rw [hlrem_eq, Set.mem_singleton_iff] at hm
      exact hm
    have hl12 := hpair_eq_l0 u₁ hux1 u₂ hux2 hu12_ne
    have hl13 := hpair_eq_l0 u₁ hux1 u₃ hux3 hu13_ne
    have hl23 := hpair_eq_l0 u₂ hux2 u₃ hux3 hu23_ne
    let S3 : Set V := {u₁, u₂, u₃}
    have hS3_ind_or_clique : G.IsIndepSet S3 ∨ G.IsClique S3 := by
      by_cases hxl : x ∈ l₀
      · left
        intro a ha b hb hab
        have ha_x : a ∈ G.neighborSet x := by
          rcases ha with rfl | rfl | rfl
          · exact hux1
          · exact hux2
          · exact hux3
        have hb_x : b ∈ G.neighborSet x := by
          rcases hb with rfl | rfl | rfl
          · exact hux1
          · exact hux2
          · exact hux3
        intro hadj_ab
        have hx_in : x ∈ line G a b := (hpair_eq_l0 a ha_x b hb_x hab).symm ▸ hxl
        rw [mem_line_iff_dist hab] at hx_in
        have h1 : G.dist x a = 1 := dist_eq_one_iff_adj.mpr ha_x
        have h2 : G.dist x b = 1 := dist_eq_one_iff_adj.mpr hb_x
        have h3 : G.dist a x = 1 := SimpleGraph.dist_comm.trans h1
        have h4 : G.dist b x = 1 := SimpleGraph.dist_comm.trans h2
        have h5 : G.dist a b = 1 := dist_eq_one_iff_adj.mpr hadj_ab
        omega
      · right
        intro a ha b hb hab
        have ha_x : a ∈ G.neighborSet x := by
          rcases ha with rfl | rfl | rfl
          · exact hux1
          · exact hux2
          · exact hux3
        have hb_x : b ∈ G.neighborSet x := by
          rcases hb with rfl | rfl | rfl
          · exact hux1
          · exact hux2
          · exact hux3
        by_contra hnot_ab
        have hconn := connected_of_diam_eq_three hdiam
        have hge2 := hconn.one_lt_dist_of_ne_of_not_adj hab hnot_ab
        have hle2 := dist_le
          (Walk.cons ((G.mem_neighborSet _ _).mp ha_x).symm
            (Walk.cons ((G.mem_neighborSet _ _).mp hb_x) Walk.nil))
        simp only [Walk.length_cons, Walk.length_nil] at hle2
        have hd2 : G.dist a b = 2 := by omega
        have hx_in : x ∈ line G a b := by
          rw [mem_line_iff_dist hab]
          right
          left
          have h1 : G.dist a x = 1 := dist_eq_one_iff_adj.mpr (ha_x : G.Adj x a).symm
          have h2 : G.dist x b = 1 := dist_eq_one_iff_adj.mpr hb_x
          omega
        exact hxl (hpair_eq_l0 a ha_x b hb_x hab ▸ hx_in)
    have hinter := line_inter_eq_pair_of_isIndepSet_or_isClique hdiam hS3_ind_or_clique
      (Set.mem_insert u₁ _) (Set.mem_insert_of_mem u₁ (Set.mem_insert u₂ _)) hu12_ne
    have hu3_in : u₃ ∈ line G u₁ u₂ ∩ S3 := by
      rw [hl12, ← hl13]
      exact ⟨right_mem_line u₁ u₃,
        Set.mem_insert_of_mem u₁ (Set.mem_insert_of_mem u₂ (Set.mem_singleton u₃))⟩
    rw [hinter] at hu3_in
    rcases hu3_in with h_eq | h_eq
    · exact hu13_ne h_eq.symm
    · exact hu23_ne h_eq.symm
  obtain ⟨u, uStar, hu_ne, hN1_pair⟩ := Set.ncard_eq_two.mp hdeg_eq2
  have hux : G.Adj x u := by
    have hm : u ∈ G.neighborSet x := by simp [hN1_pair]
    exact hm
  have huxs : G.Adj x uStar := by
    have hm : uStar ∈ G.neighborSet x := by simp [hN1_pair]
    exact hm
  have hadj_vs_u : G.Adj vStar u := (hN_in_w2 u hux).2
  have hadj_vs_us : G.Adj vStar uStar := (hN_in_w2 uStar huxs).2
  let f5 : Fin 5 → V := ![x, u, uStar, vStar, wStar]
  have hsurj5 : Function.Surjective f5 := by
    intro z
    have huniv_z := Set.ext_iff.mp (univ_eq_union_distSets hdiam x) z
    simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, hN1_pair, hN2_eq,
      hN3_eq, true_iff] at huniv_z
    rcases huniv_z with ((hz | (hz | hz)) | hz) | hz
    · exact ⟨0, hz.symm⟩
    · exact ⟨1, hz.symm⟩
    · exact ⟨2, hz.symm⟩
    · exact ⟨3, hz.symm⟩
    · exact ⟨4, hz.symm⟩
  have hcard5 : Fintype.card V = 5 := by
    have hsum := card_eq_sum_ncard_distSets hdiam x
    have hc2 : (distSet G x 2).ncard = 1 := by rw [hN2_eq, Set.ncard_singleton]
    have hc3 : (distSet G x 3).ncard = 1 := by rw [hN3_eq, Set.ncard_singleton]
    omega
  have hbij5 : Function.Bijective f5 :=
    (Fintype.bijective_iff_surjective_and_card f5).mpr ⟨hsurj5, by rw [Fintype.card_fin, hcard5]⟩
  have hnot_xvs : ¬ G.Adj x vStar :=
    fun h ↦ absurd ((dist_eq_one_iff_adj.mpr h).symm.trans hvStar2) (by decide)
  have hnot_xw : ¬ G.Adj x wStar :=
    fun h ↦ absurd ((dist_eq_one_iff_adj.mpr h).symm.trans hwStar.1.1) (by decide)
  have hnot_uw : ¬ G.Adj u wStar :=
    fun h ↦ absurd ((dist_eq_one_iff_adj.mpr h.symm).symm.trans (hN_in_w2 u hux).1) (by decide)
  have hnot_usw : ¬ G.Adj uStar wStar :=
    fun h ↦ absurd ((dist_eq_one_iff_adj.mpr h.symm).symm.trans (hN_in_w2 uStar huxs).1)
      (by decide)
  have hux_s : G.Adj u x := hux.symm
  have huxs_s : G.Adj uStar x := huxs.symm
  have hadj_u_vs : G.Adj u vStar := hadj_vs_u.symm
  have hadj_us_vs : G.Adj uStar vStar := hadj_vs_us.symm
  have hadj_vs_w : G.Adj vStar wStar := hadj_w_vs.symm
  have hnot_vsx : ¬ G.Adj vStar x := fun h ↦ hnot_xvs h.symm
  have hnot_wx : ¬ G.Adj wStar x := fun h ↦ hnot_xw h.symm
  have hnot_wu : ¬ G.Adj wStar u := fun h ↦ hnot_uw h.symm
  have hnot_wus : ¬ G.Adj wStar uStar := fun h ↦ hnot_usw h.symm
  by_cases hadj_uu : G.Adj u uStar
  · right
    have hadj_uu_s : G.Adj uStar u := hadj_uu.symm
    refine iso_of_five_vertices f5 hbij5.1 hsurj5 ?_
    intro i j
    fin_cases i
    · fin_cases j
      all_goals simp [f5, hux, huxs, hnot_xvs, hnot_xw]
    · fin_cases j
      all_goals simp [f5, hux_s, hadj_uu, hadj_u_vs, hnot_uw]
    · fin_cases j
      all_goals simp [f5, huxs_s, hadj_uu_s, hadj_us_vs, hnot_usw]
    · fin_cases j
      all_goals simp [f5, hnot_vsx, hadj_vs_u, hadj_vs_us, hadj_vs_w]
    · fin_cases j
      all_goals simp [f5, hnot_wx, hnot_wu, hnot_wus, hadj_w_vs]
  · left
    have hnot_uu_s : ¬ G.Adj uStar u := fun h ↦ hadj_uu h.symm
    refine iso_of_five_vertices f5 hbij5.1 hsurj5 ?_
    intro i j
    fin_cases i
    · fin_cases j
      all_goals simp [f5, hux, huxs, hnot_xvs, hnot_xw]
    · fin_cases j
      all_goals simp [f5, hux_s, hadj_uu, hadj_u_vs, hnot_uw]
    · fin_cases j
      all_goals simp [f5, huxs_s, hnot_uu_s, hadj_us_vs, hnot_usw]
    · fin_cases j
      all_goals simp [f5, hnot_vsx, hadj_vs_u, hadj_vs_us, hadj_vs_w]
    · fin_cases j
      all_goals simp [f5, hnot_wx, hnot_wu, hnot_wus, hadj_w_vs]

/-- If $G$ has diameter 3, $\ell(G) < |V|$, $R_1 = \emptyset$, $x \in R$,
$A_1(x) = \emptyset$, and $V \in L_{A_2}(x)$, then $G$ is isomorphic to $G_c$. -/
theorem claim_r1_empty_a1_empty_univ_mem_linesLA2 [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) (hR1 : setR1 G = ∅) {x : V}
    (hx : x ∈ setR G) (hA1 : setA1 G x = ∅)
    (huniv : (Set.univ : Set V) ∈ linesLA2 G x) :
    Nonempty (G ≃g graphGc) := by
  rcases huniv with ⟨wStar, hwStar, uStar, huStar, huniv_eq⟩
  obtain ⟨hN3_eq, hN2_eq, hN_ws, hu_dist_iff, -, hlrem_1, hAll_eq, -⟩ :=
    r1_empty_a1_empty_reduced_setup hdiam hlt hR1 hx hA1 hwStar.1
  let vStar := mapF G x wStar
  have hvStar2 : vStar ∈ distSet G x 2 := (mapF_spec hwStar.1).1
  have hadj_w_vs : G.Adj wStar vStar :=
    (adj_iff_eq_mapF_of_mem_setA hdiam hwStar.1 hvStar2).mpr rfl
  have hN2_ws_single : distSet G wStar 2 ∩ G.neighborSet x = {uStar} := by
    ext u'
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hu' ↦ ?_, fun h ↦ h ▸ huStar⟩
    by_contra hne_u
    have hnot := not_mem_line_of_mem_distSet hdiam (Or.inl rfl) huStar.1 hu'.1 (Ne.symm hne_u)
    rw [← huniv_eq] at hnot
    exact hnot trivial
  have hN3_ws_eq : distSet G wStar 3 ∩ G.neighborSet x = G.neighborSet x \ {uStar} := by
    ext u'
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    obtain ⟨hN_union, -⟩ := neighborSet_eq_union_dist_two_three hdiam hwStar.1.1
    constructor
    · rintro ⟨hu'3, hu'x⟩
      refine ⟨hu'x, ?_⟩
      rintro rfl
      have h2 : G.dist wStar u' = 2 := huStar.1
      have h3 : G.dist wStar u' = 3 := hu'3
      omega
    · rintro ⟨hu'x, hne⟩
      have hm : u' ∈ G.neighborSet x := hu'x
      rw [hN_union] at hm
      rcases hm with hm2 | hm3
      · rw [hN2_ws_single, Set.mem_singleton_iff] at hm2
        exact absurd hm2 hne
      · exact hm3
  have hadj_us_other : ∀ u ∈ G.neighborSet x \ {uStar},
      G.Adj uStar u ∧ ¬ G.Adj vStar u ∧ uStar ∉ line G x u := by
    rintro u ⟨hux, hu_ne⟩
    have hm_u : u ∈ G.neighborSet x \ {uStar} := ⟨hux, hu_ne⟩
    have hu3 : u ∈ distSet G wStar 3 := (hN3_ws_eq.symm ▸ hm_u).1
    have hnot_vsu : ¬ G.Adj vStar u := (hu_dist_iff u hux).2.mp hu3
    have hu_in : u ∈ line G wStar uStar := huniv_eq ▸ trivial
    have hwu_ne : wStar ≠ uStar := by
      intro h
      have h2 : G.dist wStar uStar = 2 := huStar.1
      rw [h, SimpleGraph.dist_self] at h2
      omega
    rw [mem_line_iff_dist hwu_ne] at hu_in
    have hconn := connected_of_diam_eq_three hdiam
    have hpos : 0 < G.dist uStar u := hconn.pos_dist_of_ne (Ne.symm hu_ne)
    have hle3 : G.dist uStar u ≤ 3 := dist_le_three_of_diam_eq_three hdiam uStar u
    have h2 : G.dist wStar uStar = 2 := huStar.1
    have h3 : G.dist wStar u = 3 := hu3
    have hc1 : G.dist u wStar = 3 := SimpleGraph.dist_comm.trans h3
    have hc2 : G.dist u uStar = G.dist uStar u := SimpleGraph.dist_comm
    have hadj_uu : G.Adj uStar u := dist_eq_one_iff_adj.mp (by omega)
    have hus_not : uStar ∉ line G x u := by
      rw [mem_line_iff_dist (hux : G.Adj x u).ne]
      have d1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hux
      have d2 : G.dist x uStar = 1 := dist_eq_one_iff_adj.mpr huStar.2
      have d3 : G.dist uStar x = 1 := SimpleGraph.dist_comm.trans d2
      have d4 : G.dist uStar u = 1 := dist_eq_one_iff_adj.mpr hadj_uu
      have d5 : G.dist u uStar = 1 := SimpleGraph.dist_comm.trans d4
      omega
    exact ⟨hadj_uu, hnot_vsu, hus_not⟩
  have hlrem_eq : linesLRem G x wStar = (fun u ↦ line G x u) '' (G.neighborSet x \ {uStar}) := by
    ext l
    simp only [linesLRem, hN2_ws_single, hN3_ws_eq, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    constructor
    · rintro (⟨u₁, hu₁, u₂, hu₂, hne, _⟩ | hl)
      · exact absurd (hu₁.trans hu₂.symm) hne
      · exact hl
    · exact Or.inr
  have hdeg2 := two_le_ncard_neighborSet_of_mem_setR hdiam hR1 hx
  have hdeg_eq2 : (G.neighborSet x).ncard = 2 := by
    by_contra hne2
    have hge3 : 3 ≤ (G.neighborSet x).ncard := by omega
    have hd1 := Set.ncard_sdiff_singleton_add_one huStar.2
    have hdiff_ge2 : 2 ≤ (G.neighborSet x \ {uStar}).ncard := by omega
    obtain ⟨u₁, hu₁_mem⟩ : (G.neighborSet x \ {uStar}).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    have hd2 := Set.ncard_sdiff_singleton_add_one hu₁_mem
    obtain ⟨u₂, hu₂_mem, hu12_ne0⟩ : ((G.neighborSet x \ {uStar}) \ {u₁}).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    have hu12_ne : u₁ ≠ u₂ := fun h ↦ hu12_ne0 (Set.mem_singleton_iff.mpr h.symm)
    have hu1_3 : u₁ ∈ distSet G wStar 3 := (hN3_ws_eq.symm ▸ hu₁_mem).1
    have hu2_3 : u₂ ∈ distSet G wStar 3 := (hN3_ws_eq.symm ▸ hu₂_mem).1
    have hu1_ne_w : u₁ ≠ wStar := by
      intro h
      have h3 : G.dist wStar u₁ = 3 := hu1_3
      rw [h, SimpleGraph.dist_self] at h3
      omega
    have hu2_ne_w : u₂ ≠ wStar := by
      intro h
      have h3 : G.dist wStar u₂ = 3 := hu2_3
      rw [h, SimpleGraph.dist_self] at h3
      omega
    have hws_not : wStar ∉ line G u₁ u₂ :=
      not_mem_line_of_dist_eq hdiam hu12_ne hu1_ne_w hu2_ne_w hu1_3 hu2_3 (Or.inr rfl)
    have hl_in_all : line G u₁ u₂ ∈ graphLines G := line_mem_graphLines hu12_ne
    rw [hAll_eq] at hl_in_all
    have hl_in_rem : line G u₁ u₂ ∈ linesLRem G x wStar := by
      rcases hl_in_all with (((heq1 | hla2) | hl1s) | hlrem)
      · exact False.elim (hws_not (heq1 ▸ right_mem_line x wStar))
      · rcases hla2 with ⟨w', hw'2, u', _, hwu'_eq⟩
        have hw'_eq : w' = wStar := by
          have hm : w' ∈ distSet G x 3 := hw'2.1.1
          rw [hN3_eq, Set.mem_singleton_iff] at hm
          exact hm
        subst hw'_eq
        exact False.elim (hws_not (hwu'_eq ▸ left_mem_line w' u'))
      · exact False.elim (hws_not ((linesL1Star_props hdiam hwStar.1.1).1 _ hl1s).2.1)
      · exact hlrem
    rw [hlrem_eq] at hl_in_rem
    rcases hl_in_rem with ⟨u', hu'_mem, hu'_eq⟩
    dsimp only at hu'_eq
    have hx_in_l : x ∈ line G u₁ u₂ := hu'_eq ▸ left_mem_line x u'
    rw [mem_line_iff_dist hu12_ne] at hx_in_l
    have hconn := connected_of_diam_eq_three hdiam
    have hpos : 0 < G.dist u₁ u₂ := hconn.pos_dist_of_ne hu12_ne
    have d1 : G.dist x u₁ = 1 := dist_eq_one_iff_adj.mpr hu₁_mem.1
    have d2 : G.dist x u₂ = 1 := dist_eq_one_iff_adj.mpr hu₂_mem.1
    have d3 : G.dist u₁ x = 1 := SimpleGraph.dist_comm.trans d1
    have d4 : G.dist u₂ x = 1 := SimpleGraph.dist_comm.trans d2
    have hd_u12 : G.dist u₁ u₂ = 2 := by omega
    have hus_in_l : uStar ∈ line G u₁ u₂ := by
      rw [mem_line_iff_dist hu12_ne]
      right
      left
      have e1 : G.dist u₁ uStar = 1 :=
        dist_eq_one_iff_adj.mpr (hadj_us_other u₁ hu₁_mem).1.symm
      have e2 : G.dist uStar u₂ = 1 :=
        dist_eq_one_iff_adj.mpr (hadj_us_other u₂ hu₂_mem).1
      omega
    exact (hadj_us_other u' hu'_mem).2.2 (hu'_eq.symm ▸ hus_in_l)
  have hex_u : ∃ u : V, u ≠ uStar ∧ G.neighborSet x = {uStar, u} := by
    have hd := Set.ncard_sdiff_singleton_add_one huStar.2
    have hc1 : (G.neighborSet x \ {uStar}).ncard = 1 := by omega
    obtain ⟨u, hu_eq⟩ := Set.ncard_eq_one.mp hc1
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
      · exact huStar.2
      · exact hu_mem.1
  obtain ⟨u, hu_ne, hN1_pair⟩ := hex_u
  have hux : G.Adj x u := by
    have hm : u ∈ G.neighborSet x := by simp [hN1_pair]
    exact hm
  have huxs : G.Adj x uStar := huStar.2
  have hadj_vs_us : G.Adj vStar uStar := (hu_dist_iff uStar huxs).1.mp huStar.1
  obtain ⟨hadj_us_u, hnot_vs_u, -⟩ := hadj_us_other u ⟨hux, hu_ne⟩
  let f5 : Fin 5 → V := ![x, uStar, u, vStar, wStar]
  have hsurj5 : Function.Surjective f5 := by
    intro z
    have huniv_z := Set.ext_iff.mp (univ_eq_union_distSets hdiam x) z
    simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, hN1_pair, hN2_eq,
      hN3_eq, true_iff] at huniv_z
    rcases huniv_z with ((hz | (hz | hz)) | hz) | hz
    · exact ⟨0, hz.symm⟩
    · exact ⟨1, hz.symm⟩
    · exact ⟨2, hz.symm⟩
    · exact ⟨3, hz.symm⟩
    · exact ⟨4, hz.symm⟩
  have hcard5 : Fintype.card V = 5 := by
    have hsum := card_eq_sum_ncard_distSets hdiam x
    have hc2 : (distSet G x 2).ncard = 1 := by rw [hN2_eq, Set.ncard_singleton]
    have hc3 : (distSet G x 3).ncard = 1 := by rw [hN3_eq, Set.ncard_singleton]
    omega
  have hbij5 : Function.Bijective f5 :=
    (Fintype.bijective_iff_surjective_and_card f5).mpr ⟨hsurj5, by rw [Fintype.card_fin, hcard5]⟩
  have hnot_xvs : ¬ G.Adj x vStar :=
    fun h ↦ absurd ((dist_eq_one_iff_adj.mpr h).symm.trans hvStar2) (by decide)
  have hnot_xw : ¬ G.Adj x wStar :=
    fun h ↦ absurd ((dist_eq_one_iff_adj.mpr h).symm.trans hwStar.1.1) (by decide)
  have hnot_usw : ¬ G.Adj uStar wStar :=
    fun h ↦ absurd ((dist_eq_one_iff_adj.mpr h.symm).symm.trans huStar.1) (by decide)
  have hnot_uw : ¬ G.Adj u wStar := fun h ↦
    absurd ((dist_eq_one_iff_adj.mpr h.symm).symm.trans
      ((hu_dist_iff u hux).2.mpr hnot_vs_u)) (by decide)
  have huxs_s : G.Adj uStar x := huxs.symm
  have hux_s : G.Adj u x := hux.symm
  have hadj_u_us : G.Adj u uStar := hadj_us_u.symm
  have hadj_us_vs : G.Adj uStar vStar := hadj_vs_us.symm
  have hadj_vs_w : G.Adj vStar wStar := hadj_w_vs.symm
  have hnot_u_vs : ¬ G.Adj u vStar := fun h ↦ hnot_vs_u h.symm
  have hnot_vsx : ¬ G.Adj vStar x := fun h ↦ hnot_xvs h.symm
  have hnot_wx : ¬ G.Adj wStar x := fun h ↦ hnot_xw h.symm
  have hnot_wus : ¬ G.Adj wStar uStar := fun h ↦ hnot_usw h.symm
  have hnot_wu : ¬ G.Adj wStar u := fun h ↦ hnot_uw h.symm
  refine iso_of_five_vertices f5 hbij5.1 hsurj5 fun i j ↦ ?_
  fin_cases i
  · fin_cases j
    all_goals simp [f5, huxs, hux, hnot_xvs, hnot_xw]
  · fin_cases j
    all_goals simp [f5, huxs_s, hadj_us_u, hadj_us_vs, hnot_usw]
  · fin_cases j
    all_goals simp [f5, hux_s, hadj_u_us, hnot_u_vs, hnot_uw]
  · fin_cases j
    all_goals simp [f5, hnot_vsx, hadj_vs_us, hnot_vs_u, hadj_vs_w]
  · fin_cases j
    all_goals simp [f5, hnot_wx, hnot_wus, hnot_wu, hadj_w_vs]

/-- If $G$ has diameter 3, $\ell(G) < |V|$, $R_1 = \emptyset$, $x \in R$, and
$A_1(x) = \emptyset$, then $G$ is isomorphic to $G_a$, $G_b$, or $G_c$. -/
theorem prop_r1_empty_setA1_empty [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) (hR1 : setR1 G = ∅) {x : V}
    (hx : x ∈ setR G) (hA1 : setA1 G x = ∅) :
    Nonempty (G ≃g graphGa) ∨ Nonempty (G ≃g graphGb) ∨ Nonempty (G ≃g graphGc) := by
  obtain ⟨wStar, hwStarA⟩ := mem_setR_iff_setA_nonempty.mp hx
  have hwStar : wStar ∈ setA2 G x := ⟨hwStarA, fun hm ↦ by simp [hA1] at hm⟩
  rcases (r1_empty_a1_empty_reduced_setup hdiam hlt hR1 hx hA1 hwStarA).2.2.2.2.2.2.2 with
    huniv_eq | huniv_la2
  · exact (claim_r1_empty_a1_empty_univ_eq_line hdiam hlt hR1 hx hA1 hwStar huniv_eq).imp
      id Or.inl
  · exact Or.inr (Or.inr
      (claim_r1_empty_a1_empty_univ_mem_linesLA2 hdiam hlt hR1 hx hA1 huniv_la2))
end CaseR1EmptyA2
end
end Papers.arxiv_2512_12047
