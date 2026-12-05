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

public import Papers.arxiv_2512_12047.Section3Setup

/-!
# Subsection 3.1 Classification ($R_1 \neq \emptyset$)

This module completes Subsection 3.1 of `arXiv:2512.12047v1` (`Claims 3.1.2`--`3.1.4`,
`Proposition 3.1` `\label{PropR1A_1nonempty}`, and `Proposition 3.2`
`\label{PropR1nonemptyA1empty}`), classifying all finite graphs of diameter 3 with
$\ell(G) < |V|$ that possess a vertex $x \in R_1$.

## Main declarations

* `claim_r1_case_1_2`, `claim_r1_case_2_2`, `claim_r1_case_3_3`: isomorphism classifications
  for $(|A_1(x)|, |N^2(x)|) \in \{(1, 2), (2, 2), (3, 3)\}$ (`Claims 3.1.2`--`3.1.4`).
* `prop_r1_setA1_nonempty`: when $x \in R_1$ and $A_1(x) \neq \emptyset$, $G$ is isomorphic
  to one of $M_{2,1,1}$, $M_{3,1,1}$, $M_{3,1,1,1}$, $M_{3,2,1}$, $M_{4,1,1,1,1}$,
  $M_{4,2,1,1}$, or $M_{4,3,1}$.
* `prop_r1_setA1_empty`: when $x \in R_1$ and $A_1(x) = \emptyset$, $G$ is isomorphic to
  $G_d$.

-/

namespace Papers.arxiv_2512_12047

open SimpleGraph

public section

section CaseR1Classification

variable {V : Type*} {G : SimpleGraph V}

/-- Helper lemma: when $x \in R_1$, $G[N^2(x)]$ is a clique, and $N^3(x) = A(x)$ is
partitioned into pairwise disjoint cliques $C_0, \dots, C_{k-1}$ with no edges between
distinct $C_i$ and $C_j$, $G$ is isomorphic to
$M_{|N^2(x)| + 1, [|C_0|, \dots, |C_{k-1}|, 1]}$. -/
private lemma iso_graphM_of_r1_partition [Finite V] (hdiam : G.diam = 3) {x u : V}
    (hu : G.neighborSet x = {u}) (hclique_N2 : G.IsClique (distSet G x 2))
    (hN3_eq : distSet G x 3 = setA G x)
    (qs : List ℕ) (C0 : Fin qs.length → Set V)
    (hsum_qs : qs.sum ≤ (distSet G x 2).ncard)
    (hC0_sub : ∀ i, C0 i ⊆ distSet G x 3)
    (hC0_clique : ∀ i, G.IsClique (C0 i))
    (hC0_card : ∀ i : Fin qs.length, (C0 i).ncard = qs.get i)
    (hC0_disj : ∀ i j, i ≠ j → Disjoint (C0 i) (C0 j))
    (hC0_no_edge : ∀ i j, i ≠ j → ∀ w₁ ∈ C0 i, ∀ w₂ ∈ C0 j, ¬ G.Adj w₁ w₂)
    (hC0_cov : ∀ w ∈ distSet G x 3, ∃ i, w ∈ C0 i) :
    Nonempty (G ≃g graphM ((distSet G x 2).ncard + 1) (qs ++ [1])) := by
  classical
  obtain ⟨hdist_u, -⟩ := dist_eq_one_add_and_line_univ_of_neighborSet_singleton hdiam hu
  let K : Set V := insert u (distSet G x 2)
  let ps : List ℕ := qs ++ [1]
  have hu_not_N2 : u ∉ distSet G x 2 := by
    rw [mem_distSet_iff]
    have hadj_xu : G.Adj x u := by
      have hm : u ∈ G.neighborSet x := by simp [hu]
      exact hm
    have h1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hadj_xu
    omega
  have hK_card : K.ncard = (distSet G x 2).ncard + 1 := Set.ncard_insert_of_notMem hu_not_N2
  have hK_clique : G.IsClique K := by
    intro a ha b hb hab
    rcases Set.mem_insert_iff.mp ha with rfl | ha2
    · rcases Set.mem_insert_iff.mp hb with rfl | hb2
      · exact absurd rfl hab
      · have hbx : b ≠ x := by
          intro h
          have h2 : G.dist x b = 2 := hb2
          rw [h, SimpleGraph.dist_self] at h2
          omega
        have hd := hdist_u b hbx
        have h2 : G.dist x b = 2 := hb2
        exact dist_eq_one_iff_adj.mp (by omega)
    · rcases Set.mem_insert_iff.mp hb with rfl | hb2
      · have hax : a ≠ x := by
          intro h
          have h2 : G.dist x a = 2 := ha2
          rw [h, SimpleGraph.dist_self] at h2
          omega
        have hd := hdist_u a hax
        have h2 : G.dist x a = 2 := ha2
        exact (dist_eq_one_iff_adj.mp (by omega)).symm
      · exact hclique_N2 ha2 hb2 hab
  let C : Fin ps.length → Set V := fun i ↦
    if hlt : i.1 < qs.length then C0 ⟨i.1, hlt⟩ else {x}
  let g : V → V := fun z ↦ if z = x then u else mapF G x z
  have hps_len : ps.length = qs.length + 1 := by simp [ps]
  have hsum_ps : ps.sum ≤ (distSet G x 2).ncard + 1 := by
    simp only [ps, List.sum_append, List.sum_cons, List.sum_nil]
    omega
  refine iso_graphM_of_clique_matching ((distSet G x 2).ncard + 1) ps hsum_ps K C
    hK_clique hK_card ?_ ?_ ?_ ?_ ?_ ?_ g ?_ ?_ ?_
  · intro i
    dsimp [C]
    split_ifs with hlt
    · exact hC0_clique ⟨i.1, hlt⟩
    · exact Set.pairwise_singleton x G.Adj
  · intro i
    dsimp [C]
    split_ifs with hlt
    · rw [hC0_card ⟨i.1, hlt⟩]
      simp [ps, List.get_eq_getElem, List.getElem_append_left hlt]
    · rw [Set.ncard_singleton]
      have hi_eq : i.1 = qs.length := by omega
      simp [ps, hi_eq]
  · intro i
    rw [Set.disjoint_left]
    intro z hzK hzC
    dsimp [C] at hzC
    split_ifs at hzC with hlt
    · have hz3 : z ∈ distSet G x 3 := hC0_sub ⟨i.1, hlt⟩ hzC
      have h3 : G.dist x z = 3 := hz3
      rcases Set.mem_insert_iff.mp hzK with rfl | hz2
      · have hadj_xu : G.Adj x z := by
          have hm : z ∈ G.neighborSet x := by simp [hu]
          exact hm
        have h1 : G.dist x z = 1 := dist_eq_one_iff_adj.mpr hadj_xu
        omega
      · have h2 : G.dist x z = 2 := hz2
        omega
    · rw [Set.mem_singleton_iff] at hzC
      subst hzC
      rcases Set.mem_insert_iff.mp hzK with h_eq | hx2
      · have hadj_xu : G.Adj z u := by
          have hm : u ∈ G.neighborSet z := by simp [hu]
          exact hm
        exact hadj_xu.ne h_eq
      · rw [mem_distSet_iff, SimpleGraph.dist_self] at hx2
        omega
  · intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    dsimp [C] at hzi hzj
    split_ifs at hzi hzj with hi hj hj
    · have hne_idx : (⟨i.1, hi⟩ : Fin qs.length) ≠ ⟨j.1, hj⟩ :=
        fun h ↦ hij (Fin.ext (congr_arg (@Fin.val qs.length) h))
      exact Set.disjoint_left.mp (hC0_disj _ _ hne_idx) hzi hzj
    · rw [Set.mem_singleton_iff] at hzj
      subst hzj
      have hx3 : z ∈ distSet G z 3 := hC0_sub ⟨i.1, hi⟩ hzi
      rw [mem_distSet_iff, SimpleGraph.dist_self] at hx3
      omega
    · rw [Set.mem_singleton_iff] at hzi
      subst hzi
      have hx3 : z ∈ distSet G z 3 := hC0_sub ⟨j.1, hj⟩ hzj
      rw [mem_distSet_iff, SimpleGraph.dist_self] at hx3
      omega
    · exact hij (Fin.ext (by omega))
  · intro i j hij w₁ hw₁ w₂ hw₂ hadj
    dsimp [C] at hw₁ hw₂
    split_ifs at hw₁ hw₂ with hi hj hj
    · have hne_idx : (⟨i.1, hi⟩ : Fin qs.length) ≠ ⟨j.1, hj⟩ :=
        fun h ↦ hij (Fin.ext (congr_arg (@Fin.val qs.length) h))
      exact hC0_no_edge _ _ hne_idx w₁ hw₁ w₂ hw₂ hadj
    · rw [Set.mem_singleton_iff] at hw₂
      subst hw₂
      have hw1_3 : w₁ ∈ distSet G w₂ 3 := hC0_sub ⟨i.1, hi⟩ hw₁
      have h3 : G.dist w₂ w₁ = 3 := hw1_3
      have h1 : G.dist w₂ w₁ = 1 := dist_eq_one_iff_adj.mpr hadj.symm
      omega
    · rw [Set.mem_singleton_iff] at hw₁
      subst hw₁
      have hw2_3 : w₂ ∈ distSet G w₁ 3 := hC0_sub ⟨j.1, hj⟩ hw₂
      have h3 : G.dist w₁ w₂ = 3 := hw2_3
      have h1 : G.dist w₁ w₂ = 1 := dist_eq_one_iff_adj.mpr hadj
      omega
    · exact hij (Fin.ext (by omega))
  · intro z
    have huniv := Set.ext_iff.mp (univ_eq_union_distSets hdiam x) z
    simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, hu, true_iff] at huniv
    rcases huniv with ((hz_eq | hz_eq) | hz2) | hz3
    · rw [hz_eq]
      right
      refine ⟨⟨qs.length, by omega⟩, ?_⟩
      simp [C]
    · rw [hz_eq]
      exact Or.inl (Set.mem_insert u _)
    · exact Or.inl (Set.mem_insert_of_mem u hz2)
    · right
      obtain ⟨i₀, hi₀⟩ := hC0_cov z hz3
      refine ⟨⟨i₀.1, by omega⟩, ?_⟩
      simp [C, i₀.2, hi₀]
  · intro i w hw
    dsimp [C] at hw
    split_ifs at hw with hi
    · have hwA : w ∈ setA G x := hN3_eq ▸ hC0_sub ⟨i.1, hi⟩ hw
      have hw_ne_x : w ≠ x := by
        intro h
        have h3 : G.dist x w = 3 := hwA.1
        rw [h, SimpleGraph.dist_self] at h3
        omega
      simp only [g, hw_ne_x, ↓reduceIte]
      exact Set.mem_insert_of_mem u (mapF_spec hwA).1
    · rw [Set.mem_singleton_iff] at hw
      subst hw
      simp [g, K]
  · intro w₁ hw₁ w₂ hw₂ heq
    rw [Set.mem_iUnion] at hw₁ hw₂
    rcases hw₁ with ⟨i₁, hw₁⟩
    rcases hw₂ with ⟨i₂, hw₂⟩
    dsimp [C] at hw₁ hw₂
    split_ifs at hw₁ hw₂ with hi1 hi2 hi2
    · have hw1A : w₁ ∈ setA G x := hN3_eq ▸ hC0_sub ⟨i₁.1, hi1⟩ hw₁
      have hw2A : w₂ ∈ setA G x := hN3_eq ▸ hC0_sub ⟨i₂.1, hi2⟩ hw₂
      have hne1 : w₁ ≠ x := fun h ↦ by
        have h3 : G.dist x w₁ = 3 := hw1A.1
        rw [h, SimpleGraph.dist_self] at h3
        omega
      have hne2 : w₂ ≠ x := fun h ↦ by
        have h3 : G.dist x w₂ = 3 := hw2A.1
        rw [h, SimpleGraph.dist_self] at h3
        omega
      simp only [g, hne1, hne2, ↓reduceIte] at heq
      exact (mapF_bijOn_setA_setB hdiam x).injOn hw1A hw2A heq
    · rw [Set.mem_singleton_iff] at hw₂
      subst hw₂
      have hw1A : w₁ ∈ setA G w₂ := hN3_eq ▸ hC0_sub ⟨i₁.1, hi1⟩ hw₁
      have hne1 : w₁ ≠ w₂ := fun h ↦ by
        have h3 : G.dist w₂ w₁ = 3 := hw1A.1
        rw [h, SimpleGraph.dist_self] at h3
        omega
      simp only [g, hne1, ↓reduceIte] at heq
      exfalso
      exact hu_not_N2 (heq ▸ (mapF_spec hw1A).1)
    · rw [Set.mem_singleton_iff] at hw₁
      subst hw₁
      have hw2A : w₂ ∈ setA G w₁ := hN3_eq ▸ hC0_sub ⟨i₂.1, hi2⟩ hw₂
      have hne2 : w₂ ≠ w₁ := fun h ↦ by
        have h3 : G.dist w₁ w₂ = 3 := hw2A.1
        rw [h, SimpleGraph.dist_self] at h3
        omega
      simp only [g, hne2, ↓reduceIte] at heq
      exfalso
      exact hu_not_N2 (heq.symm ▸ (mapF_spec hw2A).1)
    · rw [Set.mem_singleton_iff] at hw₁ hw₂
      exact hw₁.trans hw₂.symm
  · intro v hvK i w hwC
    dsimp [C] at hwC
    split_ifs at hwC with hi
    · have hwA : w ∈ setA G x := hN3_eq ▸ hC0_sub ⟨i.1, hi⟩ hwC
      have hne_wx : w ≠ x := fun h ↦ by
        have h3 : G.dist x w = 3 := hwA.1
        rw [h, SimpleGraph.dist_self] at h3
        omega
      simp only [g, hne_wx, ↓reduceIte]
      rcases Set.mem_insert_iff.mp hvK with rfl | hv2
      · constructor
        · intro hadj_vw
          exfalso
          have hd := hdist_u w hne_wx
          have h3 : G.dist x w = 3 := hwA.1
          have h1 : G.dist v w = 1 := dist_eq_one_iff_adj.mpr hadj_vw
          omega
        · intro heq
          exfalso
          exact hu_not_N2 (heq ▸ (mapF_spec hwA).1)
      · rw [adj_comm, adj_iff_eq_mapF_of_mem_setA hdiam hwA hv2]
    · rw [Set.mem_singleton_iff] at hwC
      subst hwC
      simp only [g, ↓reduceIte]
      constructor
      · intro hadj_vw
        have hm : v ∈ G.neighborSet w := hadj_vw.symm
        rw [hu, Set.mem_singleton_iff] at hm
        exact hm
      · rintro rfl
        have hm : v ∈ G.neighborSet w := by simp [hu]
        exact hm.symm

/-- If $G$ has diameter 3, $\ell(G) < |V|$, $x \in R_1$, and $(|A_1(x)|, |N^2(x)|) = (1, 2)$,
then $G$ is isomorphic to $M_{3, 1, 1}$. -/
theorem claim_r1_case_1_2 [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) {x : V} (hx : x ∈ setR1 G)
    (hcard_A1 : (setA1 G x).ncard = 1) (hcard_N2 : (distSet G x 2).ncard = 2) :
    Nonempty (G ≃g graphM 3 [1, 1]) := by
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hx.2
  obtain ⟨wStar, hwStar_eq⟩ := Set.ncard_eq_one.mp hcard_A1
  have hwStar : wStar ∈ setA1 G x := by simp [hwStar_eq]
  have hwStarA : wStar ∈ setA G x := ((mem_setA1_iff_exists_neighbor hdiam).mp hwStar).1
  have hclique := claim_r1_distSet_two_isClique hdiam hlt hx ⟨wStar, hwStar⟩
  obtain ⟨hT_sub, hT_card⟩ := r1_clique_lines_ncard hdiam hlt hx hu ⟨wStar, hwStar⟩ (by omega)
  let T := linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA2 G x ∪ linesL2 G x ∪ {Set.univ}
  have hch2 : Nat.choose (distSet G x 2).ncard 2 = 1 := by
    rw [hcard_N2]
    decide
  have hT_all : T = graphLines G := by
    refine Set.eq_of_subset_of_ncard_le hT_sub ?_
    dsimp only [T]
    change lineCount G ≤ _
    omega
  let vStar := mapF G x wStar
  have hvStar2 : vStar ∈ distSet G x 2 := (mapF_spec hwStarA).1
  have hex_v : ∃ v : V, v ≠ vStar ∧ distSet G x 2 = {vStar, v} := by
    have hdiff_card : (distSet G x 2 \ {vStar}).ncard = 1 := by
      have hd := Set.ncard_sdiff_singleton_add_one hvStar2
      omega
    obtain ⟨v, hv_eq⟩ := Set.ncard_eq_one.mp hdiff_card
    have hv_mem : v ∈ distSet G x 2 \ {vStar} := by simp [hv_eq]
    refine ⟨v, hv_mem.2, ?_⟩
    ext z
    constructor
    · intro hz
      by_cases hzv : z = vStar
      · exact Or.inl hzv
      · have hz_in : z ∈ distSet G x 2 \ {vStar} := ⟨hz, hzv⟩
        rw [hv_eq, Set.mem_singleton_iff] at hz_in
        exact Or.inr hz_in
    · rintro (rfl | rfl)
      · exact hvStar2
      · exact hv_mem.1
  obtain ⟨v, hv_ne, hN2_pair⟩ := hex_v
  have hv2 : v ∈ distSet G x 2 := by simp [hN2_pair]
  have hadj_vvStar : G.Adj vStar v := hclique hvStar2 hv2 hv_ne.symm
  have hxv_ne : x ≠ v := by
    intro h
    have h2 : G.dist x v = 2 := hv2
    rw [← h, SimpleGraph.dist_self] at h2
    omega
  have hN3_single : distSet G x 3 = {wStar} := by
    ext w
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hw3
      by_contra hww
      have hxw_ne : x ≠ w := by
        intro h
        have h3 : G.dist x w = 3 := hw3
        rw [← h, SimpleGraph.dist_self] at h3
        omega
      have hnot_wvStar : ¬ G.Adj w vStar := by
        intro hadj
        have hm := (adj_iff_mem_setA_and_mapF_of_mem_setB hdiam
          (mapF_spec hwStarA).2.2 hw3).mp hadj.symm
        exact hww ((mapF_bijOn_setA_setB hdiam x).injOn hm.1 hwStarA hm.2.symm)
      have hadj_wv : G.Adj w v := by
        obtain ⟨z, hzw, hz2⟩ := (nonempty_inter_of_mem_distSet_three hdiam hw3).1
        rw [hN2_pair] at hz2
        rcases hz2 with rfl | rfl
        · exact absurd hzw hnot_wvStar
        · exact hzw
      by_cases hex_w' : ∃ w' ∈ distSet G x 3, w' ≠ wStar ∧ w' ≠ w
      · rcases hex_w' with ⟨w', hw'3, hw'_ne_s, hw'_ne_w⟩
        have hnot_w'vStar : ¬ G.Adj w' vStar := by
          intro hadj
          have hm := (adj_iff_mem_setA_and_mapF_of_mem_setB hdiam
            (mapF_spec hwStarA).2.2 hw'3).mp hadj.symm
          exact hw'_ne_s ((mapF_bijOn_setA_setB hdiam x).injOn hm.1 hwStarA hm.2.symm)
        have hadj_w'v : G.Adj w' v := by
          obtain ⟨z, hzw, hz2⟩ := (nonempty_inter_of_mem_distSet_three hdiam hw'3).1
          rw [hN2_pair] at hz2
          rcases hz2 with rfl | rfl
          · exact absurd hzw hnot_w'vStar
          · exact hzw
        have hconn := connected_of_diam_eq_three hdiam
        have hvs_ne_w : vStar ≠ w := by
          intro h
          have h2 : G.dist x vStar = 2 := hvStar2
          have h3 : G.dist x w = 3 := hw3
          rw [h] at h2
          omega
        have hvs_ne_w' : vStar ≠ w' := by
          intro h
          have h2 : G.dist x vStar = 2 := hvStar2
          have h3 : G.dist x w' = 3 := hw'3
          rw [h] at h2
          omega
        have hdv_w : G.dist vStar w = 2 := by
          have hge := hconn.one_lt_dist_of_ne_of_not_adj hvs_ne_w (fun h ↦ hnot_wvStar h.symm)
          have hle := dist_le (Walk.cons hadj_vvStar (Walk.cons hadj_wv.symm Walk.nil))
          simp only [Walk.length_cons, Walk.length_nil] at hle
          omega
        have hdv_w' : G.dist vStar w' = 2 := by
          have hge := hconn.one_lt_dist_of_ne_of_not_adj hvs_ne_w' (fun h ↦ hnot_w'vStar h.symm)
          have hle := dist_le (Walk.cons hadj_vvStar (Walk.cons hadj_w'v.symm Walk.nil))
          simp only [Walk.length_cons, Walk.length_nil] at hle
          omega
        have hvStar_not : vStar ∉ line G w w' :=
          not_mem_line_of_dist_eq hdiam hw'_ne_w.symm hvs_ne_w.symm hvs_ne_w'.symm
            hdv_w hdv_w' (Or.inl rfl)
        have hxw'_ne : x ≠ w' := by
          intro h
          have h3 : G.dist x w' = 3 := hw'3
          rw [← h, SimpleGraph.dist_self] at h3
          omega
        have hx_not : x ∉ line G w w' :=
          not_mem_line_of_dist_eq hdiam hw'_ne_w.symm hxw_ne.symm hxw'_ne.symm
            hw3 hw'3 (Or.inr rfl)
        have hl_in_T : line G w w' ∈ T := by
          rw [hT_all]
          exact line_mem_graphLines hw'_ne_w.symm
        rcases hl_in_T with (((hl2 | hl3) | hla2) | hll2) | heq_u
        · rcases hl2 with ⟨z, -, hz_eq⟩
          dsimp only at hz_eq
          exact hx_not (hz_eq ▸ left_mem_line x z)
        · rcases hl3 with ⟨z, -, hz_eq⟩
          dsimp only at hz_eq
          exact hx_not (hz_eq ▸ left_mem_line x z)
        · exact hx_not (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hla2).2
        · rcases hll2 with ⟨z1, hz1, z2, hz2, hne_z, hz_eq⟩
          rw [hN2_pair] at hz1 hz2
          have hvStar_in : vStar ∈ line G z1 z2 := by
            rcases hz1 with hz1_eq | hz1_eq
            · rw [hz1_eq]
              exact left_mem_line vStar z2
            · rcases hz2 with hz2_eq | hz2_eq
              · rw [hz2_eq]
                exact right_mem_line z1 vStar
              · exact absurd (hz1_eq.trans hz2_eq.symm) hne_z
          exact hvStar_not (hz_eq.symm ▸ hvStar_in)
        · exact hx_not (heq_u ▸ trivial)
      · push Not at hex_w'
        obtain ⟨hdist_u, -⟩ := dist_eq_one_add_and_line_univ_of_neighborSet_singleton hdiam hu
        have hconn := connected_of_diam_eq_three hdiam
        have hduv : G.dist u v = 1 := by
          have hd := hdist_u v hxv_ne.symm
          have h2 : G.dist x v = 2 := hv2
          omega
        have hduw : G.dist u w = 2 := by
          have hd := hdist_u w hxw_ne.symm
          have h3 : G.dist x w = 3 := hw3
          omega
        have hdwu : G.dist w u = 2 := SimpleGraph.dist_comm.trans hduw
        have hwu_ne : w ≠ u := by
          intro h
          rw [h, SimpleGraph.dist_self] at hdwu
          omega
        have hadj_xu : G.Adj x u := by
          have hm : u ∈ G.neighborSet x := by simp [hu]
          exact hm
        have hline_xv_eq_xw : line G x v = line G x w := by
          ext z
          have huniv_z := Set.ext_iff.mp (univ_eq_union_distSets hdiam x) z
          simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, hu, hN2_pair,
            true_iff] at huniv_z
          rcases huniv_z with ((hz_eq | hz_eq) | (hz_eq | hz_eq)) | hz3
          · rw [hz_eq]
            exact ⟨fun _ ↦ left_mem_line x w, fun _ ↦ left_mem_line x v⟩
          · rw [hz_eq]
            have h1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hadj_xu
            have hin_v : u ∈ line G x v := by
              rw [mem_line_iff_dist hxv_ne]
              have h2 : G.dist x v = 2 := hv2
              exact Or.inr (Or.inl (by omega))
            have hin_w : u ∈ line G x w := by
              rw [mem_line_iff_dist hxw_ne]
              have h3 : G.dist x w = 3 := hw3
              exact Or.inr (Or.inl (by omega))
            exact ⟨fun _ ↦ hin_w, fun _ ↦ hin_v⟩
          · rw [hz_eq]
            have hnot1 := not_mem_line_of_mem_distSet hdiam (Or.inl rfl) hv2 hvStar2 hv_ne
            have hnot2 : vStar ∉ line G x w := by
              rw [mem_line_iff_dist hxw_ne]
              have h2 : G.dist x vStar = 2 := hvStar2
              have h3 : G.dist x w = 3 := hw3
              have hzw_ne : vStar ≠ w := by
                intro h
                rw [h] at h2
                omega
              have hge : 2 ≤ G.dist vStar w :=
                hconn.one_lt_dist_of_ne_of_not_adj hzw_ne (fun h ↦ hnot_wvStar h.symm)
              have hle := dist_le_three_of_diam_eq_three hdiam vStar w
              have hc1 : G.dist vStar x = 2 := SimpleGraph.dist_comm.trans h2
              have hc2 : G.dist w vStar = G.dist vStar w := SimpleGraph.dist_comm
              omega
            exact ⟨fun h ↦ absurd h hnot1, fun h ↦ absurd h hnot2⟩
          · rw [hz_eq]
            have hin_w : v ∈ line G x w := by
              rw [mem_line_iff_dist hxw_ne]
              have h2 : G.dist x v = 2 := hv2
              have h3 : G.dist x w = 3 := hw3
              have h1 : G.dist v w = 1 := dist_eq_one_iff_adj.mpr hadj_wv.symm
              exact Or.inr (Or.inl (by omega))
            exact ⟨fun _ ↦ hin_w, fun _ ↦ right_mem_line x v⟩
          · by_cases hzw : z = w
            · rw [hzw]
              have hin_v : w ∈ line G x v := by
                rw [mem_line_iff_dist hxv_ne]
                have h2 : G.dist x v = 2 := hv2
                have h3 : G.dist x w = 3 := hw3
                have h1 : G.dist v w = 1 := dist_eq_one_iff_adj.mpr hadj_wv.symm
                exact Or.inr (Or.inr (by omega))
              exact ⟨fun _ ↦ right_mem_line x w, fun _ ↦ hin_v⟩
            · have hz_s : z = wStar := by
                by_contra hzs
                exact hzw (hex_w' z hz3 hzs)
              rw [hz_s]
              have hnot2 :=
                not_mem_line_of_mem_distSet hdiam (Or.inr rfl) hw3 hwStarA.1 hww
              have hnot1 : wStar ∉ line G x v := by
                rw [mem_line_iff_dist hxv_ne]
                have h2 : G.dist x v = 2 := hv2
                have h3 : G.dist x wStar = 3 := hwStarA.1
                have hd_vz : G.dist wStar v = 2 :=
                  dist_eq_two_of_mem_setA1_of_ne_mapF hdiam hu hwStar hv2 hv_ne
                have hc : G.dist v wStar = 2 := SimpleGraph.dist_comm.trans hd_vz
                have hc2 : G.dist wStar x = 3 := SimpleGraph.dist_comm.trans h3
                omega
              exact ⟨fun h ↦ absurd h hnot1, fun h ↦ absurd h hnot2⟩
        have hline_wu_eq_xw : line G w u = line G x w := by
          ext z
          have huniv_z := Set.ext_iff.mp (univ_eq_union_distSets hdiam x) z
          simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, hu, hN2_pair,
            true_iff] at huniv_z
          rcases huniv_z with ((hz_eq | hz_eq) | (hz_eq | hz_eq)) | hz3
          · rw [hz_eq]
            have hin_wu : x ∈ line G w u := by
              rw [mem_line_iff_dist hwu_ne]
              right
              right
              have hwx : G.dist w x = 3 := SimpleGraph.dist_comm.trans hw3
              have h1 : G.dist u x = 1 := dist_eq_one_iff_adj.mpr hadj_xu.symm
              omega
            exact ⟨fun _ ↦ left_mem_line x w, fun _ ↦ hin_wu⟩
          · rw [hz_eq]
            have hin_xw : u ∈ line G x w := by
              rw [← hline_xv_eq_xw, mem_line_iff_dist hxv_ne]
              have h1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hadj_xu
              have h2 : G.dist x v = 2 := hv2
              exact Or.inr (Or.inl (by omega))
            exact ⟨fun _ ↦ hin_xw, fun _ ↦ right_mem_line w u⟩
          · rw [hz_eq]
            have hnot_wu : vStar ∉ line G w u := by
              rw [mem_line_iff_dist hwu_ne]
              have hvsz_ne : vStar ≠ x := by
                intro h
                have h2 : G.dist x vStar = 2 := hvStar2
                rw [h, SimpleGraph.dist_self] at h2
                omega
              have hd_uz : G.dist u vStar = 1 := by
                have hd := hdist_u vStar hvsz_ne
                have h2 : G.dist x vStar = 2 := hvStar2
                omega
              have hwz_ne : w ≠ vStar := by
                intro h
                have h2 : G.dist x vStar = 2 := hvStar2
                have h3 : G.dist x w = 3 := hw3
                rw [h] at h3
                omega
              have hge : 2 ≤ G.dist w vStar :=
                hconn.one_lt_dist_of_ne_of_not_adj hwz_ne hnot_wvStar
              have hle := dist_le (Walk.cons hadj_wv (Walk.cons hadj_vvStar.symm Walk.nil))
              simp only [Walk.length_cons, Walk.length_nil] at hle
              have hd_wz : G.dist w vStar = 2 := by omega
              have hc1 : G.dist vStar w = 2 := SimpleGraph.dist_comm.trans hd_wz
              have hc2 : G.dist vStar u = 1 := SimpleGraph.dist_comm.trans hd_uz
              omega
            have hnot_xw : vStar ∉ line G x w := by
              rw [← hline_xv_eq_xw]
              exact not_mem_line_of_mem_distSet hdiam (Or.inl rfl) hv2 hvStar2 hv_ne
            exact ⟨fun h ↦ absurd h hnot_wu, fun h ↦ absurd h hnot_xw⟩
          · rw [hz_eq]
            have hin_wu : v ∈ line G w u := by
              rw [mem_line_iff_dist hwu_ne]
              right
              left
              have h1 : G.dist w v = 1 := dist_eq_one_iff_adj.mpr hadj_wv
              have hc : G.dist v u = 1 := SimpleGraph.dist_comm.trans hduv
              omega
            exact ⟨fun _ ↦ hline_xv_eq_xw ▸ right_mem_line x v, fun _ ↦ hin_wu⟩
          · by_cases hzw : z = w
            · rw [hzw]
              exact ⟨fun _ ↦ right_mem_line x w, fun _ ↦ left_mem_line w u⟩
            · have hz_s : z = wStar := by
                by_contra hzs
                exact hzw (hex_w' z hz3 hzs)
              rw [hz_s]
              have hnot_xw :=
                not_mem_line_of_mem_distSet hdiam (Or.inr rfl) hw3 hwStarA.1 hww
              have hnot_wu : wStar ∉ line G w u := by
                rw [mem_line_iff_dist hwu_ne]
                have hzx_ne : wStar ≠ x := by
                  intro h
                  have h3 : G.dist x wStar = 3 := hwStarA.1
                  rw [h, SimpleGraph.dist_self] at h3
                  omega
                have hd_zu : G.dist wStar u = 2 := by
                  have hd := hdist_u wStar hzx_ne
                  have h3 : G.dist x wStar = 3 := hwStarA.1
                  have hc : G.dist wStar u = G.dist u wStar := SimpleGraph.dist_comm
                  omega
                have hc_uz : G.dist u wStar = 2 := SimpleGraph.dist_comm.trans hd_zu
                have hc_ww : G.dist wStar w = G.dist w wStar := SimpleGraph.dist_comm
                have hle3 := dist_le_three_of_diam_eq_three hdiam w wStar
                have hpos : 0 < G.dist w wStar := hconn.pos_dist_of_ne hww
                have hnot2 : G.dist w wStar ≠ 2 := by
                  intro hd2
                  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist w wStar
                  have hlen2 : q.length = 2 := hq.trans hd2
                  cases q with
                  | nil => simp at hlen2
                  | @cons _ mid _ hadj1 q1 =>
                    cases q1 with
                    | nil => simp at hlen2
                    | @cons _ _ _ hadj2 q2 =>
                      cases q2 with
                      | nil =>
                        rcases neighbor_mem_distSet_two_or_three hdiam hw3 hadj1 with hm2 | hm3
                        · rw [hN2_pair] at hm2
                          rcases hm2 with hm_eq | hm_eq
                          · rw [hm_eq] at hadj1
                            exact hnot_wvStar hadj1
                          · rw [hm_eq] at hadj2
                            have hm_eq2 := (adj_iff_eq_mapF_of_mem_setA hdiam hwStarA hv2).mp
                              hadj2.symm
                            exact hv_ne hm_eq2
                        · by_cases hmw : mid = w
                          · rw [hmw] at hadj1
                            exact G.loopless.irrefl _ hadj1
                          · have hm_s : mid = wStar := by
                              by_contra hms
                              exact hmw (hex_w' mid hm3 hms)
                            rw [hm_s] at hadj2
                            exact G.loopless.irrefl _ hadj2
                      | cons _ _ =>
                        simp only [Walk.length_cons] at hlen2
                        omega
                omega
              exact ⟨fun h ↦ absurd h hnot_wu, fun h ↦ absurd h hnot_xw⟩
        have hw_in_A1 : w ∈ setA1 G x :=
          (mem_setA1_iff_exists_neighbor hdiam).mpr
            ⟨⟨hw3, v, hv2, hline_xv_eq_xw⟩, u, by simp [hu], hline_wu_eq_xw⟩
        rw [hwStar_eq, Set.mem_singleton_iff] at hw_in_A1
        exact hww hw_in_A1
    · rintro rfl
      exact hwStarA.1
  have hN3_eq_A : distSet G x 3 = setA G x := by
    rw [hN3_single]
    refine Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hwStarA) ?_
    have hsub : setA G x ⊆ distSet G x 3 := fun _ hw ↦ hw.1
    have hle := Set.ncard_le_ncard hsub
    rw [hN3_single] at hle
    exact hle
  have hsum1 : ([1] : List ℕ).sum ≤ (distSet G x 2).ncard := by
    simp only [List.sum_cons, List.sum_nil]
    omega
  have hiso := iso_graphM_of_r1_partition hdiam hu hclique hN3_eq_A [1]
    (fun _ ↦ {wStar}) hsum1
    (fun _ ↦ by rw [hN3_single])
    (fun _ ↦ Set.pairwise_singleton wStar G.Adj)
    (fun i ↦ by
      fin_cases i
      simp)
    (fun i j hij ↦ by
      fin_cases i
      fin_cases j
      exact absurd rfl hij)
    (fun i j hij ↦ by
      fin_cases i
      fin_cases j
      exact absurd rfl hij)
    (fun w hw ↦ ⟨⟨0, by decide⟩, by
      rw [hN3_single] at hw
      exact hw⟩)
  rw [hcard_N2] at hiso
  exact hiso

/-- When $x \in R_1$ and $|A_1(x)| = |N^2(x)|$, we have $N^3(x) = A(x) = A_1(x)$ and
$N^2(x) = B(x) = B_1(x)$. -/
lemma distSet_three_eq_setA1_of_ncard_eq [Finite V] (hdiam : G.diam = 3) {x : V}
    (hcard_eq : (setA1 G x).ncard = (distSet G x 2).ncard) :
    distSet G x 3 = setA1 G x ∧ distSet G x 3 = setA G x := by
  have hB1_eq : setB1 G x = distSet G x 2 := by
    refine Set.eq_of_subset_of_ncard_le (fun _ hv ↦ hv.1) ?_
    rw [← (mapF_bijOn_setA1_setB1 hdiam x).ncard_eq, hcard_eq]
  have hA_le : (setA G x).ncard ≤ (distSet G x 2).ncard := by
    rw [(mapF_bijOn_setA_setB hdiam x).ncard_eq]
    exact Set.ncard_le_ncard (fun _ hv ↦ hv.1)
  have hA1_eq_A : setA1 G x = setA G x := by
    refine Set.eq_of_subset_of_ncard_le
      (fun _ hw ↦ ((mem_setA1_iff_exists_neighbor hdiam).mp hw).1) ?_
    omega
  have hN3 : distSet G x 3 = setA G x := by
    ext w
    refine ⟨fun hw3 ↦ ?_, fun hw ↦ hw.1⟩
    obtain ⟨v, hvw, hv2⟩ := (nonempty_inter_of_mem_distSet_three hdiam hw3).1
    have hvB : v ∈ setB G x := by
      have hvB1 : v ∈ setB1 G x := hB1_eq ▸ hv2
      rcases hvB1 with ⟨hv2', w', hw'1, hl⟩
      exact ⟨hv2', w', (((mem_setA1_iff_exists_neighbor hdiam).mp hw'1).1).1, hl.symm⟩
    exact ((adj_iff_mem_setA_and_mapF_of_mem_setB hdiam hvB hw3).mp hvw.symm).1
  exact ⟨hN3.trans hA1_eq_A.symm, hN3⟩

/-- If $G$ has diameter 3, $\ell(G) < |V|$, $x \in R_1$, and $(|A_1(x)|, |N^2(x)|) = (2, 2)$,
then $G$ is isomorphic to $M_{3, 1, 1, 1}$ or $M_{3, 2, 1}$. -/
theorem claim_r1_case_2_2 [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) {x : V} (hx : x ∈ setR1 G)
    (hcard_A1 : (setA1 G x).ncard = 2) (hcard_N2 : (distSet G x 2).ncard = 2) :
    Nonempty (G ≃g graphM 3 [1, 1, 1]) ∨ Nonempty (G ≃g graphM 3 [2, 1]) := by
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hx.2
  have hA1_nonempty : (setA1 G x).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hclique := claim_r1_distSet_two_isClique hdiam hlt hx hA1_nonempty
  obtain ⟨hN3_A1, hN3_A⟩ := distSet_three_eq_setA1_of_ncard_eq hdiam (hcard_A1.trans hcard_N2.symm)
  have hcard_N3 : (distSet G x 3).ncard = 2 := by rw [hN3_A1, hcard_A1]
  obtain ⟨w₁, w₂, hw_ne, hN3_pair⟩ := Set.ncard_eq_two.mp hcard_N3
  by_cases hadj : G.Adj w₁ w₂
  · right
    have hsum2 : ([2] : List ℕ).sum ≤ (distSet G x 2).ncard := by
      simp only [List.sum_cons, List.sum_nil]
      omega
    have hiso := iso_graphM_of_r1_partition hdiam hu hclique hN3_A [2]
      (fun _ ↦ distSet G x 3) hsum2
      (fun _ ↦ Set.Subset.rfl)
      (fun _ ↦ by
        rw [hN3_pair]
        intro a ha b hb hab
        rcases ha with rfl | rfl
        · rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact hadj
        · rcases hb with rfl | rfl
          · exact hadj.symm
          · exact absurd rfl hab)
      (fun i ↦ by
        fin_cases i
        simpa using hcard_N3)
      (fun i j hij ↦ by
        fin_cases i
        fin_cases j
        exact absurd rfl hij)
      (fun i j hij ↦ by
        fin_cases i
        fin_cases j
        exact absurd rfl hij)
      (fun w hw ↦ ⟨⟨0, by decide⟩, hw⟩)
    rw [hcard_N2] at hiso
    exact hiso
  · left
    let C0 : Fin 2 → Set V := ![{w₁}, {w₂}]
    have hsum11 : ([1, 1] : List ℕ).sum ≤ (distSet G x 2).ncard := by
      simp only [List.sum_cons, List.sum_nil]
      omega
    have hiso := iso_graphM_of_r1_partition hdiam hu hclique hN3_A [1, 1] C0 hsum11
      (fun i ↦ by
        fin_cases i
        · simp [C0, hN3_pair]
        · simp [C0, hN3_pair])
      (fun i ↦ by
        fin_cases i
        · exact Set.pairwise_singleton w₁ G.Adj
        · exact Set.pairwise_singleton w₂ G.Adj)
      (fun i ↦ by
        fin_cases i
        · simp [C0]
        · simp [C0])
      (fun i j hij ↦ by
        fin_cases i
        · fin_cases j
          · exact absurd rfl hij
          · simp [C0, hw_ne]
        · fin_cases j
          · simp [C0, hw_ne.symm]
          · exact absurd rfl hij)
      (fun i j hij a ha b hb h_ab ↦ by
        fin_cases i
        · fin_cases j
          · exact absurd rfl hij
          · simp only [C0, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
              Matrix.cons_val_one, Set.mem_singleton_iff] at ha hb
            exact hadj (ha ▸ hb ▸ h_ab)
        · fin_cases j
          · simp only [C0, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
              Matrix.cons_val_one, Set.mem_singleton_iff] at ha hb
            exact hadj (hb ▸ ha ▸ h_ab.symm)
          · exact absurd rfl hij)
      (fun w hw ↦ by
        rw [hN3_pair] at hw
        rcases hw with rfl | rfl
        · exact ⟨0, by simp [C0]⟩
        · exact ⟨1, by simp [C0]⟩)
    rw [hcard_N2] at hiso
    exact hiso

/-- If $G$ has diameter 3, $\ell(G) < |V|$, $x \in R_1$, and $(|A_1(x)|, |N^2(x)|) = (3, 3)$,
then $G$ is isomorphic to $M_{4, 1, 1, 1, 1}$, $M_{4, 2, 1, 1}$, or $M_{4, 3, 1}$. -/
theorem claim_r1_case_3_3 [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) {x : V} (hx : x ∈ setR1 G)
    (hcard_A1 : (setA1 G x).ncard = 3) (hcard_N2 : (distSet G x 2).ncard = 3) :
    Nonempty (G ≃g graphM 4 [1, 1, 1, 1]) ∨
      Nonempty (G ≃g graphM 4 [2, 1, 1]) ∨
      Nonempty (G ≃g graphM 4 [3, 1]) := by
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hx.2
  have hA1_nonempty : (setA1 G x).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hclique := claim_r1_distSet_two_isClique hdiam hlt hx hA1_nonempty
  obtain ⟨hN3_A1, hN3_A⟩ := distSet_three_eq_setA1_of_ncard_eq hdiam (hcard_A1.trans hcard_N2.symm)
  obtain ⟨hT_sub, hT_card⟩ := r1_clique_lines_ncard hdiam hlt hx hu hA1_nonempty (by omega)
  let T := linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA2 G x ∪ linesL2 G x ∪ {Set.univ}
  have hch3 : Nat.choose (distSet G x 2).ncard 2 = 3 := by
    rw [hcard_N2]
    decide
  have hT_all : T = graphLines G := by
    refine Set.eq_of_subset_of_ncard_le hT_sub ?_
    dsimp only [T]
    change lineCount G ≤ _
    omega
  have hno_induced_P3 : ∀ a ∈ distSet G x 3, ∀ b : V, ∀ c ∈ distSet G x 3,
      a ≠ c → G.Adj a b → G.Adj b c → G.Adj a c := by
    intro a ha3 b c hc3 hac hadj_ab hadj_bc
    by_contra hnot_ac
    have hconn := connected_of_diam_eq_three hdiam
    have hdac : G.dist a c = 2 := by
      have hge := hconn.one_lt_dist_of_ne_of_not_adj hac hnot_ac
      have hle := dist_le (Walk.cons hadj_ab (Walk.cons hadj_bc Walk.nil))
      simp only [Walk.length_cons, Walk.length_nil] at hle
      omega
    have hx_not : x ∉ line G a c :=
      not_mem_line_of_dist_eq hdiam hac
        (fun h ↦ by
          have h3 : G.dist x a = 3 := ha3
          rw [h, SimpleGraph.dist_self] at h3
          omega)
        (fun h ↦ by
          have h3 : G.dist x c = 3 := hc3
          rw [h, SimpleGraph.dist_self] at h3
          omega)
        ha3 hc3 (Or.inr rfl)
    have hN2_disj : ∀ v ∈ distSet G x 2, v ∉ line G a c := by
      intro v hv2
      rw [mem_line_iff_dist hac]
      have ha1 : a ∈ setA1 G x := hN3_A1 ▸ ha3
      have hc1 : c ∈ setA1 G x := hN3_A1 ▸ hc3
      have haA : a ∈ setA G x := hN3_A ▸ ha3
      have hcA : c ∈ setA G x := hN3_A ▸ hc3
      by_cases hva : v = mapF G x a
      · have hvc : v ≠ mapF G x c := fun h ↦
          hac ((mapF_bijOn_setA_setB hdiam x).injOn haA hcA (hva.symm.trans h))
        have hd1 : G.dist a v = 1 :=
          dist_eq_one_iff_adj.mpr ((adj_iff_eq_mapF_of_mem_setA hdiam haA hv2).mpr hva)
        have hd2 : G.dist c v = 2 := dist_eq_two_of_mem_setA1_of_ne_mapF hdiam hu hc1 hv2 hvc
        have hc1' : G.dist v a = 1 := SimpleGraph.dist_comm.trans hd1
        have hc2' : G.dist v c = 2 := SimpleGraph.dist_comm.trans hd2
        omega
      · by_cases hvc : v = mapF G x c
        · have hd1 : G.dist a v = 2 := dist_eq_two_of_mem_setA1_of_ne_mapF hdiam hu ha1 hv2 hva
          have hd2 : G.dist c v = 1 :=
            dist_eq_one_iff_adj.mpr ((adj_iff_eq_mapF_of_mem_setA hdiam hcA hv2).mpr hvc)
          have hc1' : G.dist v a = 2 := SimpleGraph.dist_comm.trans hd1
          have hc2' : G.dist v c = 1 := SimpleGraph.dist_comm.trans hd2
          omega
        · have hd1 : G.dist a v = 2 := dist_eq_two_of_mem_setA1_of_ne_mapF hdiam hu ha1 hv2 hva
          have hd2 : G.dist c v = 2 := dist_eq_two_of_mem_setA1_of_ne_mapF hdiam hu hc1 hv2 hvc
          have hc1' : G.dist v a = 2 := SimpleGraph.dist_comm.trans hd1
          have hc2' : G.dist v c = 2 := SimpleGraph.dist_comm.trans hd2
          omega
    have hl_in_T : line G a c ∈ T := by
      rw [hT_all]
      exact line_mem_graphLines hac
    rcases hl_in_T with (((hl2 | hl3) | hla2) | hll2) | heq_u
    · rcases hl2 with ⟨z, -, hz_eq⟩
      dsimp only at hz_eq
      exact hx_not (hz_eq ▸ left_mem_line x z)
    · rcases hl3 with ⟨z, -, hz_eq⟩
      dsimp only at hz_eq
      exact hx_not (hz_eq ▸ left_mem_line x z)
    · exact hx_not (mem_graphLines_and_mem_of_mem_linesLA2 hdiam hla2).2
    · rcases hll2 with ⟨v₁, hv₁, v₂, _, _, hv_eq⟩
      exact hN2_disj v₁ hv₁ (hv_eq.symm ▸ left_mem_line v₁ v₂)
    · exact hx_not (heq_u ▸ trivial)
  have hcard_N3 : (distSet G x 3).ncard = 3 := by rw [hN3_A1, hcard_A1]
  obtain ⟨w₁, S₂, hw1_not, hN3_ins, hS2_card⟩ :
      ∃ w₁ S₂, w₁ ∉ S₂ ∧ distSet G x 3 = insert w₁ S₂ ∧ S₂.ncard = 2 := by
    rcases hA1_nonempty with ⟨w₁, hw1_A1⟩
    have hw1_3 : w₁ ∈ distSet G x 3 := hN3_A1.symm ▸ hw1_A1
    refine ⟨w₁, distSet G x 3 \ {w₁}, fun h ↦ h.2 rfl, (Set.insert_sdiff_singleton.trans
      (Set.insert_eq_of_mem hw1_3)).symm, ?_⟩
    have hd := Set.ncard_sdiff_singleton_add_one hw1_3
    omega
  obtain ⟨w₂, w₃, hw23_ne, rfl⟩ := Set.ncard_eq_two.mp hS2_card
  have hw12_ne : w₁ ≠ w₂ := fun h ↦ hw1_not (Set.mem_insert_iff.mpr (Or.inl h))
  have hw13_ne : w₁ ≠ w₃ := fun h ↦ hw1_not (Set.mem_insert_iff.mpr (Or.inr h))
  have hw1_mem : w₁ ∈ insert w₁ ({w₂, w₃} : Set V) := Set.mem_insert w₁ _
  have hw2_mem : w₂ ∈ insert w₁ ({w₂, w₃} : Set V) :=
    Set.mem_insert_of_mem w₁ (Set.mem_insert w₂ _)
  have hw3_mem : w₃ ∈ insert w₁ ({w₂, w₃} : Set V) :=
    Set.mem_insert_of_mem w₁ (Set.mem_insert_of_mem w₂ (Set.mem_singleton w₃))
  have hp3_helper (a b : V) (hab : a ≠ b) (c : V) (hac : a ≠ c) (hbc : b ≠ c)
      (ha_m : a ∈ insert w₁ ({w₂, w₃} : Set V))
      (hb_m : b ∈ insert w₁ ({w₂, w₃} : Set V))
      (hc_m : c ∈ insert w₁ ({w₂, w₃} : Set V))
      (hcov3 : insert w₁ ({w₂, w₃} : Set V) = {a, b, c})
      (hadj_ab : G.Adj a b) (hnot_ac : ¬ G.Adj a c) (hnot_bc : ¬ G.Adj b c) :
      Nonempty (G ≃g graphM 4 [2, 1, 1]) := by
    let C0 : Fin 2 → Set V := ![{a, b}, {c}]
    have hsum21 : ([2, 1] : List ℕ).sum ≤ (distSet G x 2).ncard := by
      simp only [List.sum_cons, List.sum_nil]
      omega
    have hiso := iso_graphM_of_r1_partition hdiam hu hclique hN3_A [2, 1] C0 hsum21
      (fun i ↦ by
        rw [hN3_ins]
        fin_cases i
        · intro z hz
          rcases hz with rfl | rfl
          · exact ha_m
          · exact hb_m
        · intro z hz
          rw [Set.mem_singleton_iff.mp hz]
          exact hc_m)
      (fun i ↦ by
        fin_cases i
        · intro x₁ hx₁ x₂ hx₂ hx12
          rcases hx₁ with rfl | rfl
          · rcases hx₂ with rfl | rfl
            · exact absurd rfl hx12
            · exact hadj_ab
          · rcases hx₂ with rfl | rfl
            · exact hadj_ab.symm
            · exact absurd rfl hx12
        · exact Set.pairwise_singleton c G.Adj)
      (fun i ↦ by
        fin_cases i
        · exact Set.ncard_pair hab
        · exact Set.ncard_singleton c)
      (fun i j hij ↦ by
        fin_cases i
        · fin_cases j
          · exact absurd rfl hij
          · change Disjoint ({a, b} : Set V) {c}
            rw [Set.disjoint_singleton_right]
            rintro (rfl | rfl)
            · exact hac rfl
            · exact hbc rfl
        · fin_cases j
          · change Disjoint ({c} : Set V) {a, b}
            rw [Set.disjoint_singleton_left]
            rintro (rfl | rfl)
            · exact hac rfl
            · exact hbc rfl
          · exact absurd rfl hij)
      (fun i j hij x₁ hx₁ x₂ hx₂ hadj_x ↦ by
        fin_cases i
        · fin_cases j
          · exact absurd rfl hij
          · change x₁ ∈ ({a, b} : Set V) at hx₁
            change x₂ ∈ ({c} : Set V) at hx₂
            rw [Set.mem_singleton_iff] at hx₂
            subst hx₂
            rcases hx₁ with rfl | rfl
            · exact hnot_ac hadj_x
            · exact hnot_bc hadj_x
        · fin_cases j
          · change x₁ ∈ ({c} : Set V) at hx₁
            change x₂ ∈ ({a, b} : Set V) at hx₂
            rw [Set.mem_singleton_iff] at hx₁
            subst hx₁
            rcases hx₂ with rfl | rfl
            · exact hnot_ac hadj_x.symm
            · exact hnot_bc hadj_x.symm
          · exact absurd rfl hij)
      (fun w hw ↦ by
        rw [hN3_ins, hcov3] at hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨0, Or.inl rfl⟩
        · exact ⟨0, Or.inr rfl⟩
        · exact ⟨1, rfl⟩)
    rw [hcard_N2] at hiso
    exact hiso
  by_cases h12 : G.Adj w₁ w₂
  · by_cases h23 : G.Adj w₂ w₃
    · have h13 : G.Adj w₁ w₃ :=
        hno_induced_P3 w₁ (hN3_ins.symm ▸ hw1_mem) w₂ w₃ (hN3_ins.symm ▸ hw3_mem) hw13_ne h12 h23
      right
      right
      have hsum3 : ([3] : List ℕ).sum ≤ (distSet G x 2).ncard := by
        simp only [List.sum_cons, List.sum_nil]
        omega
      have hiso := iso_graphM_of_r1_partition hdiam hu hclique hN3_A [3]
        (fun _ ↦ distSet G x 3) hsum3
        (fun _ ↦ Set.Subset.rfl)
        (fun _ x₁ hx₁ x₂ hx₂ hne ↦ by
          rw [hN3_ins] at hx₁ hx₂
          rcases hx₁ with rfl | rfl | rfl
          · rcases hx₂ with rfl | rfl | rfl
            · exact absurd rfl hne
            · exact h12
            · exact h13
          · rcases hx₂ with rfl | rfl | rfl
            · exact h12.symm
            · exact absurd rfl hne
            · exact h23
          · rcases hx₂ with rfl | rfl | rfl
            · exact h13.symm
            · exact h23.symm
            · exact absurd rfl hne)
        (fun i ↦ by
          fin_cases i
          simpa using hcard_N3)
        (fun i j hij ↦ by
          fin_cases i
          fin_cases j
          exact absurd rfl hij)
        (fun i j hij ↦ by
          fin_cases i
          fin_cases j
          exact absurd rfl hij)
        (fun w hw ↦ ⟨⟨0, by decide⟩, hw⟩)
      rw [hcard_N2] at hiso
      exact hiso
    · have hnot13 : ¬ G.Adj w₁ w₃ := fun h13 ↦
        h23 (hno_induced_P3 w₂ (hN3_ins.symm ▸ hw2_mem) w₁ w₃ (hN3_ins.symm ▸ hw3_mem)
          hw23_ne h12.symm h13)
      right
      left
      exact hp3_helper w₁ w₂ hw12_ne w₃ hw13_ne hw23_ne hw1_mem hw2_mem hw3_mem rfl
        h12 hnot13 h23
  · by_cases h13 : G.Adj w₁ w₃
    · have hnot23 : ¬ G.Adj w₂ w₃ := fun h23 ↦
        h12 (hno_induced_P3 w₁ (hN3_ins.symm ▸ hw1_mem) w₃ w₂ (hN3_ins.symm ▸ hw2_mem)
          hw12_ne h13 h23.symm)
      right
      left
      refine hp3_helper w₁ w₃ hw13_ne w₂ hw12_ne hw23_ne.symm hw1_mem hw3_mem hw2_mem ?_
        h13 h12 (fun h ↦ hnot23 h.symm)
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · by_cases h23 : G.Adj w₂ w₃
      · right
        left
        refine hp3_helper w₂ w₃ hw23_ne w₁ hw12_ne.symm hw13_ne.symm hw2_mem hw3_mem hw1_mem ?_
          h23 (fun h ↦ h12 h.symm) (fun h ↦ h13 h.symm)
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      · left
        let C0 : Fin 3 → Set V := ![{w₁}, {w₂}, {w₃}]
        have hsum111 : ([1, 1, 1] : List ℕ).sum ≤ (distSet G x 2).ncard := by
          simp only [List.sum_cons, List.sum_nil]
          omega
        have hiso := iso_graphM_of_r1_partition hdiam hu hclique hN3_A [1, 1, 1] C0 hsum111
          (fun i ↦ by
            rw [hN3_ins]
            fin_cases i
            · exact Set.singleton_subset_iff.mpr hw1_mem
            · exact Set.singleton_subset_iff.mpr hw2_mem
            · exact Set.singleton_subset_iff.mpr hw3_mem)
          (fun i ↦ by
            fin_cases i
            · exact Set.pairwise_singleton w₁ G.Adj
            · exact Set.pairwise_singleton w₂ G.Adj
            · exact Set.pairwise_singleton w₃ G.Adj)
          (fun i ↦ by
            fin_cases i
            · exact Set.ncard_singleton w₁
            · exact Set.ncard_singleton w₂
            · exact Set.ncard_singleton w₃)
          (fun i j hij ↦ by
            fin_cases i
            · fin_cases j
              all_goals simp [C0, hw12_ne, hw13_ne] at hij ⊢
            · fin_cases j
              all_goals simp [C0, hw12_ne.symm, hw23_ne] at hij ⊢
            · fin_cases j
              all_goals simp [C0, hw13_ne.symm, hw23_ne.symm] at hij ⊢)
          (fun i j hij a ha b hb hadj_ab ↦ by
            fin_cases i
            · fin_cases j
              · exact absurd rfl hij
              · exact h12 (Set.mem_singleton_iff.mp ha ▸ Set.mem_singleton_iff.mp hb ▸ hadj_ab)
              · exact h13 (Set.mem_singleton_iff.mp ha ▸ Set.mem_singleton_iff.mp hb ▸ hadj_ab)
            · fin_cases j
              · exact h12 (Set.mem_singleton_iff.mp hb ▸ Set.mem_singleton_iff.mp ha ▸
                  hadj_ab.symm)
              · exact absurd rfl hij
              · exact h23 (Set.mem_singleton_iff.mp ha ▸ Set.mem_singleton_iff.mp hb ▸ hadj_ab)
            · fin_cases j
              · exact h13 (Set.mem_singleton_iff.mp hb ▸ Set.mem_singleton_iff.mp ha ▸
                  hadj_ab.symm)
              · exact h23 (Set.mem_singleton_iff.mp hb ▸ Set.mem_singleton_iff.mp ha ▸
                  hadj_ab.symm)
              · exact absurd rfl hij)
          (fun w hw ↦ by
            rw [hN3_ins] at hw
            rcases hw with rfl | rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩)
        rw [hcard_N2] at hiso
        exact hiso

/-- If $G$ has diameter 3, $\ell(G) < |V|$, $x \in R_1$, and $A_1(x) \neq \emptyset$,
then $G$ is isomorphic to one of $M_{2,1,1}$, $M_{3,1,1}$, $M_{3,1,1,1}$, $M_{3,2,1}$,
$M_{4,1,1,1,1}$, $M_{4,2,1,1}$, or $M_{4,3,1}$. -/
theorem prop_r1_setA1_nonempty [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) {x : V} (hx : x ∈ setR1 G)
    (hA1 : (setA1 G x).Nonempty) :
    Nonempty (G ≃g graphM 2 [1, 1]) ∨
      Nonempty (G ≃g graphM 3 [1, 1]) ∨
      Nonempty (G ≃g graphM 3 [1, 1, 1]) ∨
      Nonempty (G ≃g graphM 3 [2, 1]) ∨
      Nonempty (G ≃g graphM 4 [1, 1, 1, 1]) ∨
      Nonempty (G ≃g graphM 4 [2, 1, 1]) ∨
      Nonempty (G ≃g graphM 4 [3, 1]) := by
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hx.2
  have hA1_pos : 1 ≤ (setA1 G x).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hA1
  have hA1_le_N2 : (setA1 G x).ncard ≤ (distSet G x 2).ncard := by
    rw [(mapF_bijOn_setA1_setB1 hdiam x).ncard_eq]
    exact Set.ncard_le_ncard (fun _ hv ↦ hv.1)
  by_cases hN2_1 : (distSet G x 2).ncard = 1
  · left
    have hcard_A1 : (setA1 G x).ncard = 1 := by omega
    obtain ⟨hN3_A1, hN3_A⟩ := distSet_three_eq_setA1_of_ncard_eq hdiam (hcard_A1.trans hN2_1.symm)
    have hcard_N3 : (distSet G x 3).ncard = 1 := by rw [hN3_A1, hcard_A1]
    obtain ⟨wStar, hwStar_eq⟩ := Set.ncard_eq_one.mp hcard_N3
    have hclique := claim_r1_distSet_two_isClique hdiam hlt hx hA1
    have hsum1 : ([1] : List ℕ).sum ≤ (distSet G x 2).ncard := by
      simp only [List.sum_cons, List.sum_nil]
      omega
    have hiso := iso_graphM_of_r1_partition hdiam hu hclique hN3_A [1]
      (fun _ ↦ {wStar}) hsum1
      (fun _ ↦ by rw [hwStar_eq])
      (fun _ ↦ Set.pairwise_singleton wStar G.Adj)
      (fun i ↦ by
        fin_cases i
        simp)
      (fun i j hij ↦ by
        fin_cases i
        fin_cases j
        exact absurd rfl hij)
      (fun i j hij ↦ by
        fin_cases i
        fin_cases j
        exact absurd rfl hij)
      (fun w hw ↦ ⟨⟨0, by decide⟩, by
        rw [hwStar_eq] at hw
        exact hw⟩)
    rw [hN2_1] at hiso
    exact hiso
  · have hN2_ge2 : 2 ≤ (distSet G x 2).ncard := by omega
    obtain ⟨hT_sub, hT_card⟩ := r1_clique_lines_ncard hdiam hlt hx hu hA1 hN2_ge2
    have hT_le :
        (linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA2 G x ∪ linesL2 G x ∪ {Set.univ}).ncard ≤
          lineCount G := Set.ncard_le_ncard hT_sub
    have hch_le : Nat.choose (distSet G x 2).ncard 2 ≤ (setA1 G x).ncard := by omega
    have hN2_le3 : (distSet G x 2).ncard ≤ 3 := by
      by_contra hgt
      have hge4 : 4 ≤ (distSet G x 2).ncard := by omega
      have hch_gt : (distSet G x 2).ncard < Nat.choose (distSet G x 2).ncard 2 := by
        rw [Nat.choose_two_right]
        have hm3 : 3 ≤ (distSet G x 2).ncard - 1 := by omega
        have hmul := Nat.mul_le_mul_left (distSet G x 2).ncard hm3
        omega
      omega
    rcases (by omega : (distSet G x 2).ncard = 2 ∨ (distSet G x 2).ncard = 3) with h2 | h3
    · rcases (by omega : (setA1 G x).ncard = 1 ∨ (setA1 G x).ncard = 2) with ha1 | ha2
      · exact Or.inr (Or.inl (claim_r1_case_1_2 hdiam hlt hx ha1 h2))
      · rcases claim_r1_case_2_2 hdiam hlt hx ha2 h2 with h_iso1 | h_iso2
        · exact Or.inr (Or.inr (Or.inl h_iso1))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h_iso2)))
    · have hch3 : Nat.choose 3 2 = 3 := by decide
      rw [h3] at hch_le
      have ha3 : (setA1 G x).ncard = 3 := by omega
      rcases claim_r1_case_3_3 hdiam hlt hx ha3 h3 with h_iso1 | h_iso2 | h_iso3
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_iso1))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h_iso2)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h_iso3)))))

/-- If $G$ has diameter 3, $\ell(G) < |V|$, $x \in R_1$, and $A_1(x) = \emptyset$,
then $G$ is isomorphic to $G_d$. -/
theorem prop_r1_setA1_empty [Fintype V] (hdiam : G.diam = 3)
    (hlt : lineCount G < Fintype.card V) {x : V} (hx : x ∈ setR1 G)
    (hA1 : setA1 G x = ∅) :
    Nonempty (G ≃g graphGd) := by
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hx.2
  obtain ⟨hdist_u, huniv_xu⟩ := dist_eq_one_add_and_line_univ_of_neighborSet_singleton hdiam hu
  obtain ⟨wStar, hwStarA⟩ := mem_setR_iff_setA_nonempty.mp hx.1
  have hwStarA2 : wStar ∈ setA2 G x := ⟨hwStarA, fun hm ↦ by simp [hA1] at hm⟩
  have hcard_A1 : (setA1 G x).ncard = 0 := by rw [hA1, Set.ncard_empty]
  let vStar := mapF G x wStar
  have hvStar2 : vStar ∈ distSet G x 2 := (mapF_spec hwStarA).1
  have hN2_ge2 : 2 ≤ (distSet G x 2).ncard := by
    by_contra hlt2
    have hN2_1 : (distSet G x 2).ncard = 1 := by
      have hpos : 1 ≤ (distSet G x 2).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨vStar, hvStar2⟩
      omega
    have hN2_eq : distSet G x 2 = {vStar} := by
      obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hN2_1
      have hzv : vStar = z := by
        have hm : vStar ∈ distSet G x 2 := hvStar2
        rw [hz] at hm
        exact hm
      exact hzv ▸ hz
    have hN3_eq : distSet G x 3 = {wStar} := by
      ext w
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hw3 ↦ ?_, fun h ↦ h ▸ hwStarA.1⟩
      obtain ⟨z, hzw, hz2⟩ := (nonempty_inter_of_mem_distSet_three hdiam hw3).1
      rw [hN2_eq, Set.mem_singleton_iff] at hz2
      have hzw' : G.Adj z w := hzw.symm
      rw [hz2] at hzw'
      have hm := (adj_iff_mem_setA_and_mapF_of_mem_setB hdiam
        (mapF_spec hwStarA).2.2 hw3).mp hzw'
      exact (mapF_bijOn_setA_setB hdiam x).injOn hm.1 hwStarA hm.2.symm
    have hdwu : G.dist wStar u = 2 := by
      have hd := hdist_u wStar (fun h ↦ by
        have h3 : G.dist x wStar = 3 := hwStarA.1
        rw [h, SimpleGraph.dist_self] at h3
        omega)
      have h3 : G.dist x wStar = 3 := hwStarA.1
      have hc : G.dist wStar u = G.dist u wStar := SimpleGraph.dist_comm
      omega
    have hline_wu : line G wStar u = Set.univ := by
      ext z
      simp only [Set.mem_univ, iff_true]
      have huniv_z := Set.ext_iff.mp (univ_eq_union_distSets hdiam x) z
      simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, hu, hN2_eq, hN3_eq,
        true_iff] at huniv_z
      rcases huniv_z with ((hz | hz) | hz) | hz
      · rw [hz]
        exact (adj_mapF_and_mem_line_of_mem_setA hdiam hwStarA ⟨hdwu, by simp [hu]⟩).2.2
      · rw [hz]
        exact right_mem_line wStar u
      · rw [hz]
        exact (adj_mapF_and_mem_line_of_mem_setA hdiam hwStarA ⟨hdwu, by simp [hu]⟩).2.1
      · rw [hz]
        exact left_mem_line wStar u
    have hline_xw : line G x wStar = Set.univ := by
      ext z
      simp only [Set.mem_univ, iff_true]
      have huniv_z := Set.ext_iff.mp (univ_eq_union_distSets hdiam x) z
      simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, hu, hN2_eq, hN3_eq,
        true_iff] at huniv_z
      rcases huniv_z with ((hz | hz) | hz) | hz
      · rw [hz]
        exact left_mem_line x wStar
      · rw [hz, mem_line_iff_dist (fun h ↦ by
          have h3 : G.dist x wStar = 3 := hwStarA.1
          rw [← h, SimpleGraph.dist_self] at h3
          omega)]
        right
        left
        have hadj_xu : G.Adj x u := by
          have hm : u ∈ G.neighborSet x := by simp [hu]
          exact hm
        have h1 : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hadj_xu
        have hc : G.dist u wStar = 2 := SimpleGraph.dist_comm.trans hdwu
        have h3 : G.dist x wStar = 3 := hwStarA.1
        omega
      · rw [hz, ← (mapF_spec hwStarA).2.1]
        exact right_mem_line x vStar
      · rw [hz]
        exact right_mem_line x wStar
    exact hwStarA2.2 ((mem_setA1_iff_exists_neighbor hdiam).mpr
      ⟨hwStarA, u, by simp [hu], hline_wu.trans hline_xw.symm⟩)
  obtain ⟨hS_sub, hS_card⟩ := r1_base_lines_ncard hdiam hu hwStarA
  let S := linesAtDist G x 2 ∪ linesAtDist G x 3 ∪ linesLA2 G x ∪ linesLStar G x wStar
  have hS_le : S.ncard ≤ lineCount G := Set.ncard_le_ncard hS_sub
  have hN2_eq2 : (distSet G x 2).ncard = 2 := by
    dsimp only [S] at hS_le
    omega
  have hS_all : S = graphLines G := by
    refine Set.eq_of_subset_of_ncard_le hS_sub ?_
    change lineCount G ≤ S.ncard
    dsimp only [S]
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
  have huniv_in_S : (Set.univ : Set V) ∈ S := by
    rw [hS_all, ← huniv_xu]
    have hadj_xu : G.Adj x u := by
      have hm : u ∈ G.neighborSet x := by simp [hu]
      exact hm
    exact line_mem_graphLines hadj_xu.ne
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
    rcases huniv_in_S with (((hl2 | hl3) | hla2) | hlstar)
    · exact absurd hl2 huniv_not_2
    · exfalso
      rcases hl3 with ⟨w', hw'3, hw'_eq⟩
      dsimp only at hw'_eq
      by_cases hww : w' = wStar
      · subst hww
        apply huniv_not_2
        rw [← hw'_eq, ← (mapF_spec hwStarA).2.1]
        exact ⟨vStar, hvStar2, rfl⟩
      · have hnot := not_mem_line_of_mem_distSet hdiam (Or.inr rfl) hw'3 hwStarA.1 hww
        rw [hw'_eq] at hnot
        exact hnot trivial
    · exact hla2
    · exfalso
      exact ((linesLStar_props hdiam hu hwStarA).1 Set.univ hlstar).2 trivial
  rcases huniv_in_LA2 with ⟨w', hw'2, u', hu', hwu'_eq⟩
  have hu'_eq : u' = u := by
    have hm : u' ∈ G.neighborSet x := hu'.2
    rw [hu, Set.mem_singleton_iff] at hm
    exact hm
  have hdw'u : G.dist w' u = 2 := hu'_eq ▸ hu'.1
  rw [hu'_eq] at hwu'_eq
  have hN3_single : distSet G x 3 = {wStar} := by
    have hN3_w' : distSet G x 3 = {w'} := by
      ext w''
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hw''3 ↦ ?_, fun h ↦ h ▸ hw'2.1.1⟩
      by_contra hne_w
      have hw'_u2 : w' ∈ distSet G u 2 := SimpleGraph.dist_comm.trans hdw'u
      have hw''_u2 : w'' ∈ distSet G u 2 := by
        rw [mem_distSet_iff]
        have hd := hdist_u w'' (fun h ↦ by
          have h3 : G.dist x w'' = 3 := hw''3
          rw [h, SimpleGraph.dist_self] at h3
          omega)
        have h3 : G.dist x w'' = 3 := hw''3
        omega
      have hnot := not_mem_line_of_mem_distSet hdiam (Or.inl rfl) hw'_u2 hw''_u2 (Ne.symm hne_w)
      rw [line_comm u w', ← hwu'_eq] at hnot
      exact hnot trivial
    have hws_eq : wStar = w' := by
      have hm : wStar ∈ distSet G x 3 := hwStarA.1
      rw [hN3_w', Set.mem_singleton_iff] at hm
      exact hm
    exact hws_eq ▸ hN3_w'
  have hw'_eq_ws : w' = wStar := by
    have hm : w' ∈ distSet G x 3 := hw'2.1.1
    rw [hN3_single, Set.mem_singleton_iff] at hm
    exact hm
  have hdwStar_u : G.dist wStar u = 2 := hw'_eq_ws ▸ hdw'u
  rw [hw'_eq_ws] at hwu'_eq
  have hdwv : G.dist wStar v = 3 := by
    have hv_in : v ∈ line G wStar u := hwu'_eq ▸ trivial
    have hwu_ne : wStar ≠ u := by
      intro h
      rw [h, SimpleGraph.dist_self] at hdwStar_u
      omega
    rw [mem_line_iff_dist hwu_ne] at hv_in
    have hnot_wv : ¬ G.Adj wStar v :=
      fun hadj ↦ hv_ne ((adj_iff_eq_mapF_of_mem_setA hdiam hwStarA hv2).mp hadj)
    have hconn := connected_of_diam_eq_three hdiam
    have hge2 : 2 ≤ G.dist wStar v := hconn.one_lt_dist_of_ne_of_not_adj
      (fun h ↦ by
        have h3 : G.dist x wStar = 3 := hwStarA.1
        have h2 : G.dist x v = 2 := hv2
        rw [h] at h3
        omega) hnot_wv
    have hle3 := dist_le_three_of_diam_eq_three hdiam wStar v
    have hduv : G.dist u v = 1 := by
      have hd := hdist_u v (fun h ↦ by
        have h2 : G.dist x v = 2 := hv2
        rw [h, SimpleGraph.dist_self] at h2
        omega)
      have h2 : G.dist x v = 2 := hv2
      omega
    have hc1 : G.dist v wStar = G.dist wStar v := SimpleGraph.dist_comm
    have hc2 : G.dist v u = 1 := SimpleGraph.dist_comm.trans hduv
    rcases hv_in with ha | hb | hc
    · omega
    · omega
    · omega
  have hadj_w_vs : G.Adj wStar vStar :=
    (adj_iff_eq_mapF_of_mem_setA hdiam hwStarA hvStar2).mpr rfl
  have hnot_v_vs : ¬ G.Adj vStar v := by
    intro hadj
    have hle2 := dist_le (Walk.cons hadj_w_vs (Walk.cons hadj Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at hle2
    omega
  have hadj_xu : G.Adj x u := by
    have hm : u ∈ G.neighborSet x := by simp [hu]
    exact hm
  have hadj_uvs : G.Adj u vStar := by
    have hd := hdist_u vStar (fun h ↦ by
      have h2 : G.dist x vStar = 2 := hvStar2
      rw [h, SimpleGraph.dist_self] at h2
      omega)
    have h2 : G.dist x vStar = 2 := hvStar2
    exact dist_eq_one_iff_adj.mp (by omega)
  have hadj_uv : G.Adj u v := by
    have hd := hdist_u v (fun h ↦ by
      have h2 : G.dist x v = 2 := hv2
      rw [h, SimpleGraph.dist_self] at h2
      omega)
    have h2 : G.dist x v = 2 := hv2
    exact dist_eq_one_iff_adj.mp (by omega)
  have hnot_wv : ¬ G.Adj wStar v :=
    fun hadj ↦ hv_ne ((adj_iff_eq_mapF_of_mem_setA hdiam hwStarA hv2).mp hadj)
  let f5 : Fin 5 → V := ![x, u, vStar, v, wStar]
  have hsurj5 : Function.Surjective f5 := by
    intro z
    have huniv_z := Set.ext_iff.mp (univ_eq_union_distSets hdiam x) z
    simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, hu, hN2_pair,
      hN3_single, true_iff] at huniv_z
    rcases huniv_z with ((hz | hz) | (hz | hz)) | hz
    · exact ⟨0, hz.symm⟩
    · exact ⟨1, hz.symm⟩
    · exact ⟨2, hz.symm⟩
    · exact ⟨3, hz.symm⟩
    · exact ⟨4, hz.symm⟩
  have hcard5 : Fintype.card V = 5 := by
    have hsum := card_eq_sum_ncard_distSets hdiam x
    have hc1 : (G.neighborSet x).ncard = 1 := hx.2
    have hc3 : (distSet G x 3).ncard = 1 := by rw [hN3_single, Set.ncard_singleton]
    omega
  have hbij5 : Function.Bijective f5 :=
    (Fintype.bijective_iff_surjective_and_card f5).mpr ⟨hsurj5, by rw [Fintype.card_fin, hcard5]⟩
  have hnot_xvs : ¬ G.Adj x vStar :=
    fun h ↦ absurd ((dist_eq_one_iff_adj.mpr h).symm.trans hvStar2) (by decide)
  have hnot_xv : ¬ G.Adj x v :=
    fun h ↦ absurd ((dist_eq_one_iff_adj.mpr h).symm.trans hv2) (by decide)
  have hnot_xw : ¬ G.Adj x wStar :=
    fun h ↦ absurd ((dist_eq_one_iff_adj.mpr h).symm.trans hwStarA.1) (by decide)
  have hnot_uw : ¬ G.Adj u wStar :=
    fun h ↦ absurd ((dist_eq_one_iff_adj.mpr h.symm).symm.trans hdwStar_u) (by decide)
  have hadj_ux : G.Adj u x := hadj_xu.symm
  have hadj_vsu : G.Adj vStar u := hadj_uvs.symm
  have hadj_vu : G.Adj v u := hadj_uv.symm
  have hadj_vsw : G.Adj vStar wStar := hadj_w_vs.symm
  have hnot_vsx : ¬ G.Adj vStar x := fun h ↦ hnot_xvs h.symm
  have hnot_vx : ¬ G.Adj v x := fun h ↦ hnot_xv h.symm
  have hnot_wx : ¬ G.Adj wStar x := fun h ↦ hnot_xw h.symm
  have hnot_wu : ¬ G.Adj wStar u := fun h ↦ hnot_uw h.symm
  have hnot_vvs : ¬ G.Adj v vStar := fun h ↦ hnot_v_vs h.symm
  have hnot_vw : ¬ G.Adj v wStar := fun h ↦ hnot_wv h.symm
  refine iso_of_five_vertices f5 hbij5.1 hsurj5 ?_
  intro i j
  fin_cases i
  · fin_cases j
    all_goals simp [f5, hadj_xu, hnot_xvs, hnot_xv, hnot_xw]
  · fin_cases j
    all_goals simp [f5, hadj_ux, hadj_uvs, hadj_uv, hnot_uw]
  · fin_cases j
    all_goals simp [f5, hnot_vsx, hadj_vsu, hnot_v_vs, hadj_vsw]
  · fin_cases j
    all_goals simp [f5, hnot_vx, hadj_vu, hnot_vvs, hnot_vw]
  · fin_cases j
    all_goals simp [f5, hnot_wx, hnot_wu, hadj_w_vs, hnot_wv]

end CaseR1Classification

end

end Papers.arxiv_2512_12047
