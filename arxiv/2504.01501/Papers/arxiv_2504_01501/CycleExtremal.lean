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

public import Papers.arxiv_2504_01501.CycleTightness

/-!
# Extremal Structural Dichotomy: Clique vs. Alternating Structure (Section 2.2.4)

This module formalizes the structural lemmas of Section 2.2.4 of Adak and Chandran
(`arXiv:2504.01501`) for extremal graphs attaining equality in Theorem 2.2:

- `no_hole_on_backStar` (Lemma 2.18, `nohole`): every path `P_v ∈ 𝒯_v` is hole-free on
  `Back*(P_v)`;
- `adj_pivotVertex_of_no_hole` (Remark 2.19, `wv nbr`): `v` is adjacent to its pivot `w_v`;
- `vertexCycleWeight_const_on_extTerminalSet` (Lemma 2.20, `same c(v)`): `c(v)` is constant on
  `L*(G, P, u)`, and all paths in `⋃_{v ∈ L*} 𝒯_v` share the same pivot `w` (Remark 2.21);
- `extNeighbors_const_on_extTerminalSet` (Lemma 2.22, `S_v1 = S_v2`): `S_{v₁} = S_{v₂}` for all
  `v₁, v₂ ∈ L*(G, P, u)`;
- `clique_structure_of_card_extNeighbors_eq_one` (Lemma 2.23, `cl:clique`): when `|S| = 1`,
  `{w} ∪ L(G, P, u)` induces a clique of order `c(v)` and `L⁰(G, P, u) = ∅`;
- `alternating_structure_of_one_lt_card_extNeighbors`, `alternating_structure_of_mem_terminalSet`,
  and `neighborFinset_eq_extNeighbors_of_one_lt_card` (Lemmas 2.24 `cl:alt` and 2.27 `S=N(x)`):
  when `|S| > 1`, `S` and `L*(G, P, u)` alternate along `Back*(P_v)` for every `v ∈ L*(G, P, u)`
  and `P_v ∈ 𝒯_v`, `|S| = |L(G, P, u)|`, and `N(x) = S` for all `x ∈ L*(G, P, u)`.
-/

namespace Papers.arxiv_2504_01501

open SimpleGraph Finset

@[expose] public section

section ExtremalStructure

variable {V : Type*}

/-- Under the local tightness conditions `c(v) = |L(G, P, u)| + |S_v|` and `d(v) = |L(G, P, u)|`,
there are no holes on `Back*(Q)` for any `v ∈ L*(G, P, u)` and `Q ∈ 𝒯_v`: every vertex `Q[k]`
(`pivotIndex ≤ k < Q.length`) is either adjacent to `v` or preceded on `Q` by a neighbor of `v`. -/
theorem no_hole_on_backStar [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : V} {P : List V} (hP : IsLongestStartPath G u P)
    (hP2 : 2 ≤ P.length) {v : V} (hv : v ∈ extTerminalSet G P) {Q : List V}
    (hQ : isTerminalPath G P v Q)
    (hc : vertexCycleWeight G v = (terminalSet G P).card + (extNeighbors G P v).card)
    (hd : G.degree v = (terminalSet G P).card)
    {k : ℕ} (hk1 : pivotIndex G P v ≤ k) (hk2 : k < Q.length) :
    G.Adj v (Q[k]'hk2) ∨
      (pivotIndex G P v < k ∧ ∀ (hk' : k - 1 < Q.length), G.Adj v (Q[k - 1]'hk')) := by
  classical
  obtain ⟨_, hlen_Q, _⟩ := isLongestStartPath_of_isTerminalPath hP hP2 hQ
  obtain ⟨hcv2, hcv_le⟩ := vertexCycleWeight_bounds_of_mem_extTerminalSet hP hP2 hv
  have hL_le : (terminalSet G P).card ≤ vertexCycleWeight G v := by
    calc (terminalSet G P).card
        = (extTerminalSet G P ∩ (backList G P v Q).toFinset).card :=
          (card_extTerminalSet_inter_backList hP hP2 hv hQ).symm
      _ ≤ (backList G P v Q).toFinset.card := Finset.card_le_card Finset.inter_subset_right
      _ ≤ (backList G P v Q).length := List.toFinset_card_le _
      _ = vertexCycleWeight G v - 1 := length_backList hP hP2 hv hQ
      _ ≤ vertexCycleWeight G v := Nat.sub_le _ _
  have hS_eq : (extNeighbors G P v).card = vertexCycleWeight G v - (terminalSet G P).card := by
    omega
  have hk_bs : Q[k]'hk2 ∈ backStarList G P v Q := by
    rw [backStarList_def, List.mem_iff_getElem]
    refine ⟨k - pivotIndex G P v, by simp only [List.length_drop]; omega, ?_⟩
    rw [List.getElem_drop]
    congr 1
    omega
  rcases ((card_extNeighbors_le hP hP2 hv hQ).2.mp hS_eq) (Q[k]'hk2) hk_bs with hadj | hx_ext
  · exact Or.inl hadj
  · right
    have hk_ne_piv : k ≠ pivotIndex G P v := by
      intro h_eq
      have hpiv_mem : Q[k]'hk2 ∈ frontStarList G P v Q := by
        rw [frontStarList_def, List.mem_iff_getElem]
        refine ⟨k, ?_, ?_⟩
        · rw [List.length_take, Nat.min_eq_left (by simp only [pivotIndex_def, hlen_Q]; omega)]
          omega
        · rw [List.getElem_take]
      exact Finset.disjoint_left.mp (disjoint_extTerminalSet_frontStar hP hP2 hv hQ) hx_ext
        (List.mem_toFinset.mpr hpiv_mem)
    have hk_gt : pivotIndex G P v < k := by omega
    refine ⟨hk_gt, fun hk' ↦ ?_⟩
    let m := k - 1
    have hm1_lt : m + 1 < Q.length := by omega
    have hQm1_eq : Q[m + 1]'hm1_lt = Q[k]'hk2 := by
      congr 1
      omega
    have hQm1_back : Q[m + 1]'hm1_lt ∈ backList G P v Q := by
      rw [backList_def, List.mem_iff_getElem]
      refine ⟨m - pivotIndex G P v, by simp only [List.length_drop]; omega, ?_⟩
      rw [List.getElem_drop]
      congr 1
      omega
    have hadj_m := ((degree_le_card_terminalSet hP hP2 hv hQ).2.mp hd) m hm1_lt
      (Finset.mem_inter.mpr ⟨hQm1_eq.symm ▸ hx_ext, List.mem_toFinset.mpr hQm1_back⟩)
    convert hadj_m using 2

/-- Under the local tightness conditions `c(v) = |L(G, P, u)| + |S_v|` and `d(v) = |L(G, P, u)|`,
every `v ∈ L*(G, P, u)` is adjacent to the pivot `pivotVertex G P v Q` of any `Q ∈ 𝒯_v`. -/
theorem adj_pivotVertex_of_no_hole [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : V} {P : List V} (hP : IsLongestStartPath G u P)
    (hP2 : 2 ≤ P.length) {v : V} (hv : v ∈ extTerminalSet G P) {Q : List V}
    (hQ : isTerminalPath G P v Q)
    (hc : vertexCycleWeight G v = (terminalSet G P).card + (extNeighbors G P v).card)
    (hd : G.degree v = (terminalSet G P).card) :
    G.Adj v (pivotVertex G P v Q) := by
  obtain ⟨_, hlen_Q, _⟩ := isLongestStartPath_of_isTerminalPath hP hP2 hQ
  obtain ⟨hcv2, hcv_le⟩ := vertexCycleWeight_bounds_of_mem_extTerminalSet hP hP2 hv
  have hpiv_lt : pivotIndex G P v < Q.length := by
    simp only [pivotIndex_def, hlen_Q]; omega
  rcases no_hole_on_backStar hP hP2 hv hQ hc hd le_rfl hpiv_lt with hadj | ⟨hlt, _⟩
  · simpa only [pivotVertex_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpiv_lt,
      Option.getD_some] using hadj
  · omega

/-- In a graph attaining equality `2 * |E(G)| = ∑ v ∈ univ.erase u, c(v)`, `vertexCycleWeight G v`
is constant on `extTerminalSet G P` (equal to `minExtTerminalWeight G P hP.1.1`). -/
theorem vertexCycleWeight_const_on_extTerminalSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v)
    {P : List V} (hP : IsLongestStartPath G u P) (hP2 : 2 ≤ P.length)
    {v : V} (hv : v ∈ extTerminalSet G P) :
    vertexCycleWeight G v = minExtTerminalWeight G P hP.1.1 := by
  have hcond := (eq_conditions_of_cycleBound_eq heq hP hP2).1 v hv
  apply le_antisymm _ (minExtTerminalWeight_le G hP.1.1 hv)
  by_contra hlt
  push Not at hlt
  obtain ⟨Q, hQ⟩ := exists_isTerminalPath hv
  obtain ⟨_, hlen_Q, _⟩ := isLongestStartPath_of_isTerminalPath hP hP2 hQ
  obtain ⟨hcv2, hcv_le⟩ := vertexCycleWeight_bounds_of_mem_extTerminalSet hP hP2 hv
  have hm : pivotIndex G P v + minExtTerminalWeight G P hP.1.1 < P.length := by
    simp only [pivotIndex_def]; omega
  have hpiv_lt : pivotIndex G P v < Q.length := by
    simp only [pivotIndex_def, hlen_Q]; omega
  have hno := no_early_neighbor hP hP2 hQ hm
  have hadj := adj_pivotVertex_of_no_hole hP hP2 hv hQ hcond.1 hcond.2
  simp only [pivotVertex_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpiv_lt,
    Option.getD_some] at hadj
  exact hno hadj

/-- In a graph attaining equality `2 * |E(G)| = ∑ v ∈ univ.erase u, c(v)`, `pivotIndex G P v`,
`pivotVertex G P v Q`, and `frontList G P v Q` coincide for all `v ∈ extTerminalSet G P` and
`Q ∈ 𝒯_v`. -/
theorem pivot_and_backStar_const_on_extTerminalSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v)
    {P : List V} (hP : IsLongestStartPath G u P) (hP2 : 2 ≤ P.length)
    {v₁ v₂ : V} (hv₁ : v₁ ∈ extTerminalSet G P) (hv₂ : v₂ ∈ extTerminalSet G P)
    {Q₁ Q₂ : List V} (hQ₁ : isTerminalPath G P v₁ Q₁) (hQ₂ : isTerminalPath G P v₂ Q₂) :
    pivotIndex G P v₁ = pivotIndex G P v₂ ∧
      pivotVertex G P v₁ Q₁ = pivotVertex G P v₂ Q₂ ∧
      frontList G P v₁ Q₁ = frontList G P v₂ Q₂ := by
  have hc₁ := vertexCycleWeight_const_on_extTerminalSet heq hP hP2 hv₁
  have hc₂ := vertexCycleWeight_const_on_extTerminalSet heq hP hP2 hv₂
  have hp_eq : pivotIndex G P v₁ = pivotIndex G P v₂ := by
    simp only [pivotIndex_def, hc₁, hc₂]
  obtain ⟨_, hlen₁, _⟩ := isLongestStartPath_of_isTerminalPath hP hP2 hQ₁
  obtain ⟨_, hlen₂, _⟩ := isLongestStartPath_of_isTerminalPath hP hP2 hQ₂
  obtain ⟨hmin2, hmin_le⟩ := minExtTerminalWeight_bounds hP hP2
  have htake := terminalPath_take_invariant hP hP2 hQ₁ hQ₂
  have hp_lt1 : pivotIndex G P v₁ < Q₁.length := by
    simp only [pivotIndex_def, hc₁, hlen₁]; omega
  have hp_lt2 : pivotIndex G P v₂ < Q₂.length := by
    simp only [pivotIndex_def, hc₂, hlen₂]; omega
  have hp_lt_k : pivotIndex G P v₁ < P.length - minExtTerminalWeight G P hP.1.1 + 1 := by
    simp only [pivotIndex_def, hc₁]; omega
  have hpiv_eq : pivotVertex G P v₁ Q₁ = pivotVertex G P v₂ Q₂ := by
    simp only [pivotVertex_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_lt1,
      List.getElem?_eq_getElem hp_lt2, Option.getD_some]
    have h1 : (Q₁.take (P.length - minExtTerminalWeight G P hP.1.1 + 1))[pivotIndex G P v₁]'(by
        rw [List.length_take, Nat.min_eq_left (by omega)]; exact hp_lt_k) =
        (Q₂.take (P.length - minExtTerminalWeight G P hP.1.1 + 1))[pivotIndex G P v₁]'(by
        rw [List.length_take, Nat.min_eq_left (by omega)]; exact hp_lt_k) := by
      simp only [htake]
    rw [List.getElem_take, List.getElem_take] at h1
    refine h1.trans ?_
    congr 1
  have hfront_eq : frontList G P v₁ Q₁ = frontList G P v₂ Q₂ := by
    simp only [frontList_def, ← hp_eq]
    have hmin_eq : min (pivotIndex G P v₁) (P.length - minExtTerminalWeight G P hP.1.1 + 1) =
        pivotIndex G P v₁ := by
      simp only [pivotIndex_def, hc₁]; omega
    rw [← hmin_eq, ← List.take_take, htake, List.take_take, hmin_eq]
  exact ⟨hp_eq, hpiv_eq, hfront_eq⟩

/-- In a graph attaining equality `2 * |E(G)| = ∑ v ∈ univ.erase u, c(v)`, `extNeighbors G P v` is
the same set `S` for all `v ∈ extTerminalSet G P`. -/
theorem extNeighbors_const_on_extTerminalSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v)
    {P : List V} (hP : IsLongestStartPath G u P) (hP2 : 2 ≤ P.length)
    {v₁ v₂ : V} (hv₁ : v₁ ∈ extTerminalSet G P) (hv₂ : v₂ ∈ extTerminalSet G P) :
    extNeighbors G P v₁ = extNeighbors G P v₂ := by
  classical
  have hL_eq : ∀ {x₁ x₂ : V}, x₁ ∈ terminalSet G P → x₂ ∈ terminalSet G P →
      extNeighbors G P x₁ = extNeighbors G P x₂ := by
    intro x₁ x₂ hx₁L hx₂L
    have hx₁_ext : x₁ ∈ extTerminalSet G P := Finset.mem_union_left _ hx₁L
    have hx₂_ext : x₂ ∈ extTerminalSet G P := Finset.mem_union_left _ hx₂L
    obtain ⟨Q₁, hQ₁⟩ := exists_isTerminalPath hx₁_ext
    obtain ⟨Q₂, hQ₂⟩ := exists_isTerminalPath hx₂_ext
    have htr₁ : TransformRel G P Q₁ := by
      rcases hQ₁ with ⟨_, htr, _⟩ | ⟨hx0, _, _, _, _⟩
      · exact htr
      · exact absurd hx₁L (Finset.disjoint_left.mp (disjoint_terminalSet_twinTerminalSet G P) · hx0)
    have htr₂ : TransformRel G P Q₂ := by
      rcases hQ₂ with ⟨_, htr, _⟩ | ⟨hx0, _, _, _, _⟩
      · exact htr
      · exact absurd hx₂L (Finset.disjoint_left.mp (disjoint_terminalSet_twinTerminalSet G P) · hx0)
    obtain ⟨_, _, hfront_eq⟩ :=
      pivot_and_backStar_const_on_extTerminalSet heq hP hP2 hx₁_ext hx₂_ext hQ₁ hQ₂
    have hQ₁_long := htr₁.isLongestStartPath hP
    have hQ₂_long := htr₂.isLongestStartPath hP
    have hbs_eq : (backStarList G P x₁ Q₁).toFinset = (backStarList G P x₂ Q₂).toFinset := by
      have hsplit₁ := frontList_append_backStarList G P x₁ Q₁
      have hsplit₂ := frontList_append_backStarList G P x₂ Q₂
      have hnd₁ := hQ₁_long.1.2.1
      have hnd₂ := hQ₂_long.1.2.1
      rw [← hsplit₁, List.nodup_append] at hnd₁
      rw [← hsplit₂, List.nodup_append] at hnd₂
      have hset_eq : Q₁.toFinset = Q₂.toFinset := by
        ext z
        simp only [List.mem_toFinset, htr₁.mem_iff, htr₂.mem_iff]
      rw [← hsplit₁, List.toFinset_append] at hset_eq
      rw [← hsplit₂, List.toFinset_append, ← hfront_eq] at hset_eq
      ext z
      constructor
      · intro hz
        have hz_all : z ∈ (frontList G P x₁ Q₁).toFinset ∪ (backStarList G P x₂ Q₂).toFinset := by
          rw [← hset_eq]; exact Finset.mem_union_right _ hz
        rcases Finset.mem_union.mp hz_all with hz_f | hz_b
        · exfalso
          exact hnd₁.2.2 z (List.mem_toFinset.mp hz_f) z (List.mem_toFinset.mp hz) rfl
        · exact hz_b
      · intro hz
        have hz_all : z ∈ (frontList G P x₁ Q₁).toFinset ∪ (backStarList G P x₁ Q₁).toFinset := by
          rw [hset_eq]; exact Finset.mem_union_right _ hz
        rcases Finset.mem_union.mp hz_all with hz_f | hz_b
        · exfalso
          exact hnd₂.2.2 z (List.mem_toFinset.mp (hfront_eq ▸ hz_f)) z (List.mem_toFinset.mp hz) rfl
        · exact hz_b
    have hcond₁ := (eq_conditions_of_cycleBound_eq heq hP hP2).1 x₁ hx₁_ext
    have hcond₂ := (eq_conditions_of_cycleBound_eq heq hP hP2).1 x₂ hx₂_ext
    have hS₁ : extNeighbors G P x₁ = (backStarList G P x₁ Q₁).toFinset \ extTerminalSet G P := by
      have hsub : extNeighbors G P x₁ ⊆ (backStarList G P x₁ Q₁).toFinset \ extTerminalSet G P := by
        rw [← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hx₁_ext]
        intro z hz
        simp only [Finset.mem_sdiff, mem_neighborFinset, List.mem_toFinset] at hz ⊢
        exact ⟨mem_backStarList_of_adj hP hP2 hx₁_ext hQ₁ hz.1, hz.2⟩
      have hcard_eq : (extNeighbors G P x₁).card =
          ((backStarList G P x₁ Q₁).toFinset \ extTerminalSet G P).card := by
        have hpart := Finset.card_sdiff_add_card_inter
          (backStarList G P x₁ Q₁).toFinset (extTerminalSet G P)
        have hinter_eq : extTerminalSet G P ∩ (backStarList G P x₁ Q₁).toFinset =
            extTerminalSet G P ∩ (backList G P x₁ Q₁).toFinset := by
          rw [backStarList_eq_cons hP hP2 hx₁_ext hQ₁, List.toFinset_cons]
          have hpiv_not : pivotVertex G P x₁ Q₁ ∉ extTerminalSet G P := by
            intro hmem
            apply Finset.disjoint_left.mp
              (disjoint_extTerminalSet_frontStar hP hP2 hx₁_ext hQ₁) hmem
            rw [frontStarList_eq_append hP hP2 hx₁_ext hQ₁, List.toFinset_append, Finset.mem_union]
            exact Or.inr (List.mem_toFinset.mpr (by simp))
          ext z
          simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hz_e, hz⟩ ↦ ⟨hz_e, hz.resolve_left fun h ↦ hpiv_not (h ▸ hz_e)⟩,
            fun ⟨hz_e, hz⟩ ↦ ⟨hz_e, Or.inr hz⟩⟩
        have hbs_card : (backStarList G P x₁ Q₁).toFinset.card = vertexCycleWeight G x₁ := by
          rw [backStarList_def,
            List.toFinset_card_of_nodup (hQ₁_long.1.2.1.sublist (List.drop_sublist _ Q₁))]
          exact length_backStarList hP hP2 hx₁_ext hQ₁
        rw [Finset.inter_comm, hinter_eq, card_extTerminalSet_inter_backList hP hP2 hx₁_ext hQ₁,
          hbs_card] at hpart
        omega
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    have hS₂ : extNeighbors G P x₂ = (backStarList G P x₂ Q₂).toFinset \ extTerminalSet G P := by
      have hsub : extNeighbors G P x₂ ⊆ (backStarList G P x₂ Q₂).toFinset \ extTerminalSet G P := by
        rw [← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hx₂_ext]
        intro z hz
        simp only [Finset.mem_sdiff, mem_neighborFinset, List.mem_toFinset] at hz ⊢
        exact ⟨mem_backStarList_of_adj hP hP2 hx₂_ext hQ₂ hz.1, hz.2⟩
      have hcard_eq : (extNeighbors G P x₂).card =
          ((backStarList G P x₂ Q₂).toFinset \ extTerminalSet G P).card := by
        have hpart := Finset.card_sdiff_add_card_inter
          (backStarList G P x₂ Q₂).toFinset (extTerminalSet G P)
        have hinter_eq : extTerminalSet G P ∩ (backStarList G P x₂ Q₂).toFinset =
            extTerminalSet G P ∩ (backList G P x₂ Q₂).toFinset := by
          rw [backStarList_eq_cons hP hP2 hx₂_ext hQ₂, List.toFinset_cons]
          have hpiv_not : pivotVertex G P x₂ Q₂ ∉ extTerminalSet G P := by
            intro hmem
            apply Finset.disjoint_left.mp
              (disjoint_extTerminalSet_frontStar hP hP2 hx₂_ext hQ₂) hmem
            rw [frontStarList_eq_append hP hP2 hx₂_ext hQ₂, List.toFinset_append, Finset.mem_union]
            exact Or.inr (List.mem_toFinset.mpr (by simp))
          ext z
          simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hz_e, hz⟩ ↦ ⟨hz_e, hz.resolve_left fun h ↦ hpiv_not (h ▸ hz_e)⟩,
            fun ⟨hz_e, hz⟩ ↦ ⟨hz_e, Or.inr hz⟩⟩
        have hbs_card : (backStarList G P x₂ Q₂).toFinset.card = vertexCycleWeight G x₂ := by
          rw [backStarList_def,
            List.toFinset_card_of_nodup (hQ₂_long.1.2.1.sublist (List.drop_sublist _ Q₂))]
          exact length_backStarList hP hP2 hx₂_ext hQ₂
        rw [Finset.inter_comm, hinter_eq, card_extTerminalSet_inter_backList hP hP2 hx₂_ext hQ₂,
          hbs_card] at hpart
        omega
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [hS₁, hS₂, hbs_eq]
  have htw_eq : ∀ {x : V}, x ∈ twinTerminalSet G P →
      extNeighbors G P x = extNeighbors G P (twinVertex G P x) := by
    intro x hx0
    have hx_ext : x ∈ extTerminalSet G P := Finset.mem_union_right _ hx0
    obtain ⟨htwL, hnb⟩ := twinVertex_spec hx0
    have htw_ext : twinVertex G P x ∈ extTerminalSet G P := Finset.mem_union_left _ htwL
    rw [← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hx_ext,
      ← sdiff_extTerminalSet_eq_extNeighbors hP hP2 htw_ext]
    ext z
    simp only [Finset.mem_sdiff, mem_neighborFinset]
    have hmem : z ∈ G.neighborSet x ↔ z ∈ G.neighborSet (twinVertex G P x) := by
      rw [hnb]
    exact ⟨fun ⟨hz1, hz2⟩ ↦ ⟨hmem.mp hz1, hz2⟩, fun ⟨hz1, hz2⟩ ↦ ⟨hmem.mpr hz1, hz2⟩⟩
  rw [extTerminalSet_def, Finset.mem_union] at hv₁ hv₂
  rcases hv₁ with hv₁L | hv₁0 <;> rcases hv₂ with hv₂L | hv₂0
  · exact hL_eq hv₁L hv₂L
  · rw [htw_eq hv₂0]; exact hL_eq hv₁L (twinVertex_spec hv₂0).1
  · rw [htw_eq hv₁0]; exact hL_eq (twinVertex_spec hv₁0).1 hv₂L
  · rw [htw_eq hv₁0, htw_eq hv₂0]; exact hL_eq (twinVertex_spec hv₁0).1 (twinVertex_spec hv₂0).1

/-- The pivot vertex `pivotVertex G P v Q` belongs to `extNeighbors G P v`, so `1 ≤ |S_v|`. -/
theorem pivotVertex_mem_extNeighbors [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : V}
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v)
    {P : List V} (hP : IsLongestStartPath G u P) (hP2 : 2 ≤ P.length)
    {v : V} (hv : v ∈ extTerminalSet G P) {Q : List V} (hQ : isTerminalPath G P v Q) :
    pivotVertex G P v Q ∈ extNeighbors G P v := by
  have hcond := (eq_conditions_of_cycleBound_eq heq hP hP2).1 v hv
  have hadj := adj_pivotVertex_of_no_hole hP hP2 hv hQ hcond.1 hcond.2
  have hpiv_not_ext : pivotVertex G P v Q ∉ extTerminalSet G P := by
    intro hmem
    apply Finset.disjoint_left.mp (disjoint_extTerminalSet_frontStar hP hP2 hv hQ) hmem
    rw [frontStarList_eq_append hP hP2 hv hQ, List.toFinset_append, Finset.mem_union]
    exact Or.inr (List.mem_toFinset.mpr (by simp))
  rw [← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hv, Finset.mem_sdiff, mem_neighborFinset]
  exact ⟨hadj, hpiv_not_ext⟩

/-- If `|S| = 1` and `|L(G, P, u)| ≥ 2` in a graph attaining equality
`2 * |E(G)| = ∑ v ∈ univ.erase u, c(v)`, then `{w} ∪ L(G, P, u)` induces a clique of order `c(v)`
and `L⁰(G, P, u) = ∅`. -/
theorem clique_structure_of_card_extNeighbors_eq_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v)
    {P : List V} (hP : IsLongestStartPath G u P) (hP2 : 2 ≤ P.length)
    (hL2 : 2 ≤ (terminalSet G P).card)
    (hS1 : (extNeighbors G P (P.getLast hP.1.1)).card = 1) :
    twinTerminalSet G P = ∅ ∧
      extNeighbors G P (P.getLast hP.1.1) = {pivotVertex G P (P.getLast hP.1.1) P} ∧
      G.IsClique (insert (pivotVertex G P (P.getLast hP.1.1) P) (terminalSet G P : Set V)) ∧
      (insert (pivotVertex G P (P.getLast hP.1.1) P) (terminalSet G P)).card =
        vertexCycleWeight G (P.getLast hP.1.1) := by
  classical
  set v₀ := P.getLast hP.1.1
  have hv₀L : v₀ ∈ terminalSet G P := getLast_mem_terminalSet G hP.1.1
  have hv₀_ext : v₀ ∈ extTerminalSet G P := Finset.mem_union_left _ hv₀L
  have hP_term : isTerminalPath G P v₀ P :=
    Or.inl ⟨hv₀L, Relation.ReflTransGen.refl, List.getLast?_eq_some_getLast hP.1.1⟩
  set w := pivotVertex G P v₀ P
  have hw_mem : w ∈ extNeighbors G P v₀ := pivotVertex_mem_extNeighbors heq hP hP2 hv₀_ext hP_term
  have hS_v₀ : extNeighbors G P v₀ = {w} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hw_mem, fun x hx ↦
      Finset.card_le_one.mp (by omega) x hx w hw_mem⟩
  have hcond_v₀ := (eq_conditions_of_cycleBound_eq heq hP hP2).1 v₀ hv₀_ext
  have hc_v₀ : vertexCycleWeight G v₀ = (terminalSet G P).card + 1 := by
    rw [hcond_v₀.1, hS1]
  have hw_not_ext : w ∉ extTerminalSet G P := by
    have := hw_mem
    rw [← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hv₀_ext, Finset.mem_sdiff] at this
    exact this.2
  have hw_not_L : w ∉ terminalSet G P := fun h ↦ hw_not_ext (Finset.mem_union_left _ h)
  have hadj_all : ∀ x ∈ terminalSet G P,
      G.Adj x w ∧ ∀ y ∈ terminalSet G P, x ≠ y → G.Adj x y := by
    intro x hxL
    have hx_ext : x ∈ extTerminalSet G P := Finset.mem_union_left _ hxL
    obtain ⟨Q, hQ⟩ := exists_isTerminalPath hx_ext
    obtain ⟨hQ_long, _, _⟩ := isLongestStartPath_of_isTerminalPath hP hP2 hQ
    obtain ⟨_, hpiv_eq, _⟩ :=
      pivot_and_backStar_const_on_extTerminalSet heq hP hP2 hx_ext hv₀_ext hQ hP_term
    have hcond_x := (eq_conditions_of_cycleBound_eq heq hP hP2).1 x hx_ext
    have hc_x : vertexCycleWeight G x = (terminalSet G P).card + 1 := by
      rw [vertexCycleWeight_const_on_extTerminalSet heq hP hP2 hx_ext,
        ← vertexCycleWeight_const_on_extTerminalSet heq hP hP2 hv₀_ext, hc_v₀]
    have hback_eq : (backList G P x Q).toFinset = terminalSet G P := by
      have hinter := extTerminalSet_inter_backList_of_mem_terminalSet hP hP2 hxL hQ
      have hsub : terminalSet G P ⊆ (backList G P x Q).toFinset := by
        rw [← hinter]; exact Finset.inter_subset_right
      have hcard_le : (backList G P x Q).toFinset.card ≤ (terminalSet G P).card := by
        calc (backList G P x Q).toFinset.card
            ≤ (backList G P x Q).length := List.toFinset_card_le _
          _ = vertexCycleWeight G x - 1 := length_backList hP hP2 hx_ext hQ
          _ = (terminalSet G P).card := by omega
      exact (Finset.eq_of_subset_of_card_le hsub hcard_le).symm
    have hnb_sub : G.neighborFinset x ⊆ insert w (terminalSet G P \ {x}) := by
      intro z hz
      rw [mem_neighborFinset] at hz
      have hz_bs := mem_backStarList_of_adj hP hP2 hx_ext hQ hz
      rw [backStarList_eq_cons hP hP2 hx_ext hQ, List.mem_cons, hpiv_eq] at hz_bs
      simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
      rcases hz_bs with rfl | hz_b
      · exact Or.inl rfl
      · right
        refine ⟨hback_eq ▸ List.mem_toFinset.mpr hz_b, ?_⟩
        intro hzx
        exact G.loopless.irrefl x (hzx ▸ hz)
    have htarget_card : (insert w (terminalSet G P \ {x})).card = (terminalSet G P).card := by
      have hw_not_sdiff : w ∉ terminalSet G P \ {x} := fun h ↦ hw_not_L (Finset.mem_sdiff.mp h).1
      rw [Finset.card_insert_of_notMem hw_not_sdiff,
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hxL), Finset.card_singleton]
      omega
    have hnb_eq : G.neighborFinset x = insert w (terminalSet G P \ {x}) := by
      refine Finset.eq_of_subset_of_card_le hnb_sub ?_
      rw [G.card_neighborFinset_eq_degree, hcond_x.2, htarget_card]
    refine ⟨?_, fun y hyL hxy ↦ ?_⟩
    · rw [← mem_neighborFinset, hnb_eq]
      exact Finset.mem_insert_self _ _
    · rw [← mem_neighborFinset, hnb_eq]
      simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
      exact Or.inr ⟨hyL, hxy.symm⟩
  have hclique : G.IsClique (insert w (terminalSet G P : Set V)) := by
    intro a ha b hb hab
    simp only [Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with rfl | haL <;> rcases hb with rfl | hbL
    · exact absurd rfl hab
    · exact (hadj_all b hbL).1.symm
    · exact (hadj_all a haL).1
    · exact (hadj_all a haL).2 b hbL hab
  have htw_empty : twinTerminalSet G P = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v' hv'0
    obtain ⟨htwL, hnb⟩ := twinVertex_spec hv'0
    obtain ⟨y, hyL, hy_ne⟩ := Finset.exists_mem_ne hL2 (twinVertex G P v')
    have hadj_tw_y : G.Adj (twinVertex G P v') y := (hadj_all _ htwL).2 y hyL hy_ne.symm
    have hadj_v'_y : G.Adj v' y := by
      have hmem : y ∈ G.neighborSet (twinVertex G P v') := hadj_tw_y
      rw [← hnb] at hmem
      exact hmem
    have hy_ext : y ∈ extTerminalSet G P := Finset.mem_union_left _ hyL
    obtain ⟨Qy, hQy⟩ := exists_isTerminalPath hy_ext
    obtain ⟨hQy_long, _, hQy_last⟩ := isLongestStartPath_of_isTerminalPath hP hP2 hQy
    have htr_y : TransformRel G P Qy := by
      rcases hQy with ⟨_, htr, _⟩ | ⟨hy0, _, _, _, _⟩
      · exact htr
      · exact absurd hyL (Finset.disjoint_left.mp (disjoint_terminalSet_twinTerminalSet G P) · hy0)
    have hy_getLast : Qy.getLast hQy_long.1.1 = y := by
      have := List.getLast?_eq_some_getLast hQy_long.1.1
      rw [hQy_last, Option.some.injEq] at this
      exact this.symm
    have hv'_Qy : v' ∈ Qy := hQy_long.mem_of_adj_getLast (hy_getLast.symm ▸ hadj_v'_y.symm)
    exact not_mem_of_mem_twinTerminalSet hv'0 ((htr_y.mem_iff v').mp hv'_Qy)
  refine ⟨htw_empty, hS_v₀, hclique, ?_⟩
  rw [Finset.card_insert_of_notMem hw_not_L, hc_v₀]

/-- Alternating structure for `v ∈ terminalSet G P`: if `|S| > 1` in a graph attaining equality
`2 * |E(G)| = ∑ v ∈ univ.erase u, c(v)`, then for any transform-reachable path `Q` ending at
`v ∈ L(G, P, u)`, the suffix `Back*(Q)` strictly alternates between `S` (at even offsets from the
pivot) and `L(G, P, u)` (at odd offsets from the pivot), with `Even (c(v))`, `4 ≤ c(v)`, and
`|S| = |L(G, P, u)|`. -/
theorem alternating_structure_of_mem_terminalSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v)
    {P : List V} (hP : IsLongestStartPath G u P) (hP2 : 2 ≤ P.length)
    {v : V} (hvL : v ∈ terminalSet G P) {Q : List V}
    (htr : TransformRel G P Q) (hlast : Q.getLast? = some v)
    (hS_gt : 1 < (extNeighbors G P v).card) :
    Even (vertexCycleWeight G v) ∧
      4 ≤ vertexCycleWeight G v ∧
      (∀ (d : ℕ) (hd : d < vertexCycleWeight G v), Even d →
        Q[pivotIndex G P v + d]'(by
          have := htr.length_eq
          have :=
            (vertexCycleWeight_bounds_of_mem_extTerminalSet
              hP hP2 (Finset.mem_union_left _ hvL)).2
          rw [pivotIndex_def]; omega) ∈ extNeighbors G P v) ∧
      (∀ (d : ℕ) (hd : d < vertexCycleWeight G v), Odd d →
        Q[pivotIndex G P v + d]'(by
          have := htr.length_eq
          have :=
            (vertexCycleWeight_bounds_of_mem_extTerminalSet
              hP hP2 (Finset.mem_union_left _ hvL)).2
          rw [pivotIndex_def]; omega) ∈ terminalSet G P) ∧
      (extNeighbors G P v).card = (terminalSet G P).card := by
  classical
  have hv_ext : v ∈ extTerminalSet G P := Finset.mem_union_left _ hvL
  have hQ : isTerminalPath G P v Q := Or.inl ⟨hvL, htr, hlast⟩
  have hQ_long := htr.isLongestStartPath hP
  have hlen_Q : Q.length = P.length := htr.length_eq
  obtain ⟨hc2, hcle⟩ := vertexCycleWeight_bounds_of_mem_extTerminalSet hP hP2 hv_ext
  set p := pivotIndex G P v
  set c := vertexCycleWeight G v
  set S := extNeighbors G P v
  have hpc : p + c = Q.length := by simp only [p, pivotIndex_def, hlen_Q]; omega
  have hcond_all := (eq_conditions_of_cycleBound_eq heq hP hP2).1
  have hv_last : Q[Q.length - 1]'(by omega) = v := by
    rw [← List.getLast_eq_getElem hQ_long.1.1]
    have := List.getLast?_eq_some_getLast hQ_long.1.1
    rw [hlast, Option.some.injEq] at this
    exact this.symm
  -- Every vertex `Q[p + d]` (`d < c`) lies in `S` or `extTerminalSet G P`, and never both
  have hmem_bs : ∀ (d : ℕ) (hd : d < c),
      Q[p + d]'(by omega) ∈ S ∨ Q[p + d]'(by omega) ∈ extTerminalSet G P := by
    intro d hd
    have hsub_eq : S = (backStarList G P v Q).toFinset \ extTerminalSet G P := by
      have hsub : S ⊆ (backStarList G P v Q).toFinset \ extTerminalSet G P := by
        dsimp only [S]
        rw [← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hv_ext]
        intro x hx
        simp only [Finset.mem_sdiff, mem_neighborFinset, List.mem_toFinset] at hx ⊢
        exact ⟨mem_backStarList_of_adj hP hP2 hv_ext hQ hx.1, hx.2⟩
      have hcard_eq : S.card = ((backStarList G P v Q).toFinset \ extTerminalSet G P).card := by
        have hpart := Finset.card_sdiff_add_card_inter
          (backStarList G P v Q).toFinset (extTerminalSet G P)
        have hinter_eq : extTerminalSet G P ∩ (backStarList G P v Q).toFinset =
            extTerminalSet G P ∩ (backList G P v Q).toFinset := by
          rw [backStarList_eq_cons hP hP2 hv_ext hQ, List.toFinset_cons]
          have hpiv_not : pivotVertex G P v Q ∉ extTerminalSet G P := by
            intro hmem
            apply Finset.disjoint_left.mp (disjoint_extTerminalSet_frontStar hP hP2 hv_ext hQ) hmem
            rw [frontStarList_eq_append hP hP2 hv_ext hQ, List.toFinset_append, Finset.mem_union]
            exact Or.inr (List.mem_toFinset.mpr (by simp))
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hx_e, hx⟩ ↦ ⟨hx_e, hx.resolve_left fun h ↦ hpiv_not (h ▸ hx_e)⟩,
            fun ⟨hx_e, hx⟩ ↦ ⟨hx_e, Or.inr hx⟩⟩
        have hbs_card : (backStarList G P v Q).toFinset.card = c := by
          rw [backStarList_def,
            List.toFinset_card_of_nodup (hQ_long.1.2.1.sublist (List.drop_sublist _ Q))]
          exact length_backStarList hP hP2 hv_ext hQ
        rw [Finset.inter_comm, hinter_eq, card_extTerminalSet_inter_backList hP hP2 hv_ext hQ,
          hbs_card] at hpart
        have := (hcond_all v hv_ext).1
        dsimp only [c, S] at hpart this ⊢
        omega
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    have h_in_bs : Q[p + d]'(by omega) ∈ (backStarList G P v Q).toFinset := by
      rw [List.mem_toFinset, backStarList_def, List.mem_iff_getElem]
      exact ⟨d, by simp only [List.length_drop]; omega, by rw [List.getElem_drop]⟩
    by_cases h_ext : Q[p + d]'(by omega) ∈ extTerminalSet G P
    · exact Or.inr h_ext
    · left
      rw [hsub_eq, Finset.mem_sdiff]
      exact ⟨h_in_bs, h_ext⟩
  have hS_disj : ∀ x ∈ S, x ∉ extTerminalSet G P := by
    intro x hx
    dsimp only [S] at hx
    rw [← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hv_ext, Finset.mem_sdiff] at hx
    exact hx.2
  have hS_adj : ∀ x ∈ S, G.Adj v x := by
    intro x hx
    dsimp only [S] at hx
    rw [← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hv_ext, Finset.mem_sdiff,
      mem_neighborFinset] at hx
    exact hx.1
  -- Base points: `d = 0` (`w ∈ S`) and `d = c - 1` (`v ∈ extTerminalSet`)
  have h0_S : Q[p + 0]'(by omega) ∈ S := by
    have hpiv := pivotVertex_mem_extNeighbors heq hP hP2 hv_ext hQ
    dsimp only [p, S]
    simpa only [pivotVertex_def, Nat.add_zero, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : pivotIndex G P v < Q.length),
      Option.getD_some] using hpiv
  have hlast_ext : Q[p + (c - 1)]'(by omega) ∈ extTerminalSet G P := by
    have heq_v : Q[p + (c - 1)]'(by omega) = v :=
      (by congr 1; omega : Q[p + (c - 1)]'(by omega) = Q[Q.length - 1]'(by omega)).trans hv_last
    rw [heq_v]; exact hv_ext
  -- Step properties between `d` and `d + 1` (`d + 1 < c`)
  have hsucc_of_S : ∀ (d : ℕ) (hd : d + 1 < c),
      Q[p + d]'(by omega) ∈ S → Q[p + (d + 1)]'(by omega) ∈ terminalSet G P := by
    intro d hd hd_S
    have hadj_d : G.Adj (Q[Q.length - 1]'(by omega)) (Q[p + d]'(by omega)) := by
      rw [hv_last]; exact hS_adj _ hd_S
    have hsucc := getElem_succ_mem_terminalSet_of_adj hP htr (m := p + d) (by omega) hadj_d
    convert hsucc using 2
  have hpred_of_ext : ∀ (d : ℕ) (hd : d + 1 < c),
      Q[p + (d + 1)]'(by omega) ∈ extTerminalSet G P → G.Adj v (Q[p + d]'(by omega)) := by
    intro d hd hd1_ext
    have hback : Q[p + d + 1]'(by omega) ∈ backList G P v Q := by
      rw [backList_def, List.mem_iff_getElem]
      refine ⟨d, by simp only [List.length_drop]; omega, ?_⟩
      rw [List.getElem_drop]
      congr 1
      dsimp only [p]; omega
    have heq_idx : Q[p + d + 1]'(by omega) = Q[p + (d + 1)]'(by omega) := by congr 1
    exact ((degree_le_card_terminalSet hP hP2 hv_ext hQ).2.mp (hcond_all v hv_ext).2)
      (p + d) (by omega)
      (Finset.mem_inter.mpr ⟨heq_idx.symm ▸ hd1_ext, List.mem_toFinset.mpr hback⟩)
  -- Since `|S| > 1`, there is a smallest `r ≥ 1` with `Q[p + r] ∈ S`
  have hex_r : ∃ (r : ℕ) (hr : r < c), 1 ≤ r ∧ Q[p + r]'(by omega) ∈ S ∧
      ∀ (j : ℕ) (hj : j < r), 1 ≤ j → Q[p + j]'(by omega) ∉ S := by
    have hex_y : ∃ y ∈ S, y ≠ Q[p + 0]'(by omega) := Finset.exists_mem_ne hS_gt _
    obtain ⟨y, hy_S, hy_ne0⟩ := hex_y
    have hy_bs := mem_backStarList_of_adj hP hP2 hv_ext hQ (hS_adj y hy_S)
    rw [backStarList_def, List.mem_iff_getElem] at hy_bs
    obtain ⟨r₀, hr₀_lt, hr₀_eq⟩ := hy_bs
    simp only [List.length_drop] at hr₀_lt
    rw [List.getElem_drop] at hr₀_eq
    have hr₀_pos : 1 ≤ r₀ := by
      by_contra h0
      have : r₀ = 0 := by omega
      subst this
      exact hy_ne0 hr₀_eq.symm
    let P_pred : ℕ → Prop := fun r ↦ ∃ (hr : r < c), 1 ≤ r ∧ Q[p + r]'(by omega) ∈ S
    have hex_P : ∃ r, P_pred r := ⟨r₀, by omega, hr₀_pos, hr₀_eq ▸ hy_S⟩
    let r := Nat.find hex_P
    obtain ⟨hr_lt, hr1, hr_S⟩ := Nat.find_spec hex_P
    refine ⟨r, hr_lt, hr1, hr_S, fun j hj hj1 hj_S ↦ ?_⟩
    exact Nat.find_min hex_P hj ⟨by omega, hj1, hj_S⟩
  obtain ⟨r, hr_lt, hr1, hr_S, hr_min⟩ := hex_r
  -- `r ≠ 1` because `Q[p + 0] ∈ S` implies `Q[p + 1] ∈ terminalSet G P`
  have hr2 : 2 ≤ r := by
    by_contra hlt2
    have hr_eq1 : r = 1 := by omega
    subst hr_eq1
    have h1_L := hsucc_of_S 0 (by omega) h0_S
    exact hS_disj _ hr_S (Finset.mem_union_left _ h1_L)
  -- `r < c - 1` because `Q[p + (c - 1)] = v ∉ S`
  have hr_lt_last : r < c - 1 := by
    by_contra hge
    have heq_last : r = c - 1 := by omega
    subst heq_last
    exact hS_disj _ hr_S hlast_ext
  have hc4 : 4 ≤ c := by omega
  -- Claim `v_1 in S`: `v₁ = Q[p + c - 2]` lies in `S`
  have hv₁_S : Q[p + (c - 2)]'(by omega) ∈ S := by
    rcases hmem_bs (c - 2) (by omega) with hS | hv₁_ext
    · exact hS
    · exfalso
      -- `z₁ = Q[p + r - 1] ∈ terminalSet G P`, and `z₂ = Q[p + r - 2]` is adjacent to `v`
      have hz₁_not_S : Q[p + (r - 1)]'(by omega) ∉ S := hr_min (r - 1) (by omega) (by omega)
      have hz₁_ext : Q[p + (r - 1)]'(by omega) ∈ extTerminalSet G P :=
        (hmem_bs (r - 1) (by omega)).resolve_left hz₁_not_S
      have hz₁_L : Q[p + (r - 1)]'(by omega) ∈ terminalSet G P := by
        rcases Finset.mem_union.mp hz₁_ext with hL | h0
        · exact hL
        · exfalso
          exact not_mem_of_mem_twinTerminalSet h0
            ((htr.mem_iff _).mp (List.getElem_mem _))
      have hadj_z₂ : G.Adj (Q[Q.length - 1]'(by omega)) (Q[p + (r - 2)]'(by omega)) := by
        rw [hv_last]
        have h1 := hpred_of_ext (r - 2) (by omega) (by convert hz₁_ext using 2; omega)
        convert h1 using 2
      let m := p + (r - 2)
      have hm_lt : m + 2 < Q.length := by omega
      let Pz₁ := simpleTransformList Q m
      have hstep : IsSimpleTransform G Q Pz₁ := ⟨hQ_long.1, m, hm_lt, hadj_z₂, rfl⟩
      have htr_z₁ : TransformRel G P Pz₁ := htr.trans (Relation.ReflTransGen.single hstep)
      have hPz₁_long := htr_z₁.isLongestStartPath hP
      have hPz₁_len : Pz₁.length = P.length := htr_z₁.length_eq
      have hPz₁_right : ∀ (j : ℕ) (hj : m + 1 + j < Pz₁.length),
          Pz₁[m + 1 + j]'hj = Q[Q.length - 1 - j]'(by omega) := by
        intro j hj
        simp only [Pz₁, simpleTransformList_def]
        rw [List.getElem_append_right (by
          simp only [List.length_take, Nat.min_eq_left (by omega : m + 1 ≤ Q.length)]; omega)]
        simp only [List.length_take, Nat.min_eq_left (by omega : m + 1 ≤ Q.length),
          List.getElem_reverse, List.length_drop, List.getElem_drop]
        congr 1; omega
      have hPz₁_last : Pz₁.getLast? = some (Q[p + (r - 1)]'(by omega)) := by
        rw [List.getLast?_eq_some_getLast hPz₁_long.1.1, Option.some.injEq,
          List.getLast_eq_getElem hPz₁_long.1.1]
        have heq_idx : Pz₁.length - 1 = m + 1 + (c - r) := by omega
        have h1 : Pz₁[Pz₁.length - 1]'(by omega) =
            Pz₁[m + 1 + (c - r)]'(by omega) := by congr 1
        rw [h1, hPz₁_right (c - r) (by omega)]
        congr 1; omega
      have hPz₁_term : isTerminalPath G P (Q[p + (r - 1)]'(by omega)) Pz₁ :=
        Or.inl ⟨hz₁_L, htr_z₁, hPz₁_last⟩
      have hPz₁_m1 : Pz₁[m + 1]'(by omega) = v := by
        have h1 := hPz₁_right 0 (by omega)
        simp only [Nat.add_zero, Nat.sub_zero] at h1
        exact h1.trans hv_last
      have hPz₁_m2 : Pz₁[m + 2]'(by omega) = Q[p + (c - 2)]'(by omega) := by
        have h1 := hPz₁_right 1 (by omega)
        rw [h1]
        congr 1; omega
      have hpiv_z₁ : pivotIndex G P (Q[p + (r - 1)]'(by omega)) = p := by
        rw [(pivot_and_backStar_const_on_extTerminalSet heq hP hP2 hz₁_ext hv_ext hPz₁_term hQ).1]
      have hv₁_back : Pz₁[m + 2]'(by omega) ∈ backList G P (Q[p + (r - 1)]'(by omega)) Pz₁ := by
        rw [backList_def, List.mem_iff_getElem]
        refine ⟨r - 1, by simp only [List.length_drop, hpiv_z₁]; omega, ?_⟩
        rw [List.getElem_drop]
        congr 1; omega
      have hadj_z₁_v := ((degree_le_card_terminalSet hP hP2 hz₁_ext hPz₁_term).2.mp
        (hcond_all _ hz₁_ext).2) (m + 1) (by omega)
        (Finset.mem_inter.mpr ⟨hPz₁_m2.symm ▸ hv₁_ext, List.mem_toFinset.mpr hv₁_back⟩)
      rw [hPz₁_m1] at hadj_z₁_v
      have hr_L := getElem_succ_mem_terminalSet_of_adj hP htr (m := p + (r - 1)) (by omega)
        (by rw [hv_last]; exact hadj_z₁_v.symm)
      have heq_r : Q[p + (r - 1) + 1]'(by omega) = Q[p + r]'(by omega) := by congr 1; omega
      exact hS_disj _ hr_S (Finset.mem_union_left _ (heq_r ▸ hr_L))
  -- General step: for any `k` with `Q[p + k] ∈ S` and `k + 2 < c`, `Q[p + k + 2] ∈ S`
  have hstep_two : ∀ (k : ℕ) (hk : k + 2 < c),
      Q[p + k]'(by omega) ∈ S → Q[p + (k + 2)]'(by omega) ∈ S := by
    intro k hk hk_S
    have hk1_L : Q[p + (k + 1)]'(by omega) ∈ terminalSet G P := hsucc_of_S k (by omega) hk_S
    have hk1_ext : Q[p + (k + 1)]'(by omega) ∈ extTerminalSet G P := Finset.mem_union_left _ hk1_L
    have hk1_not_adj_v : ¬ G.Adj v (Q[p + (k + 1)]'(by omega)) := by
      intro hadj_vk1
      have hadj_z : G.Adj (Q[Q.length - 1]'(by omega)) (Q[p + k]'(by omega)) := by
        rw [hv_last]; exact hS_adj _ hk_S
      let m := p + k
      have hm_lt : m + 2 < Q.length := by omega
      let Py := simpleTransformList Q m
      have hstep : IsSimpleTransform G Q Py := ⟨hQ_long.1, m, hm_lt, hadj_z, rfl⟩
      have htr_y : TransformRel G P Py := htr.trans (Relation.ReflTransGen.single hstep)
      have hPy_long := htr_y.isLongestStartPath hP
      have hPy_len : Py.length = P.length := htr_y.length_eq
      have hPy_right : ∀ (j : ℕ) (hj : m + 1 + j < Py.length),
          Py[m + 1 + j]'hj = Q[Q.length - 1 - j]'(by omega) := by
        intro j hj
        simp only [Py, simpleTransformList_def]
        rw [List.getElem_append_right (by
          simp only [List.length_take, Nat.min_eq_left (by omega : m + 1 ≤ Q.length)]; omega)]
        simp only [List.length_take, Nat.min_eq_left (by omega : m + 1 ≤ Q.length),
          List.getElem_reverse, List.length_drop, List.getElem_drop]
        congr 1; omega
      have hPy_last : Py.getLast? = some (Q[p + (k + 1)]'(by omega)) := by
        rw [List.getLast?_eq_some_getLast hPy_long.1.1, Option.some.injEq,
          List.getLast_eq_getElem hPy_long.1.1]
        have heq_idx : Py.length - 1 = m + 1 + (c - k - 2) := by omega
        have h1 : Py[Py.length - 1]'(by omega) =
            Py[m + 1 + (c - k - 2)]'(by omega) := by congr 1
        rw [h1, hPy_right (c - k - 2) (by omega)]
        congr 1; omega
      have hPy_m1 : Py[m + 1]'(by omega) = v := by
        have h1 := hPy_right 0 (by omega)
        simp only [Nat.add_zero, Nat.sub_zero] at h1
        exact h1.trans hv_last
      have hPy_m2 : Py[m + 2]'(by omega) = Q[p + (c - 2)]'(by omega) := by
        have h1 := hPy_right 1 (by omega)
        rw [h1]
        congr 1; omega
      have hadj_Py : G.Adj (Py[Py.length - 1]'(by omega)) (Py[m + 1]'(by omega)) := by
        have h1 : Py[Py.length - 1]'(by omega) = Q[p + (k + 1)]'(by omega) := by
          rw [← List.getLast_eq_getElem hPy_long.1.1]
          have := List.getLast?_eq_some_getLast hPy_long.1.1
          rw [hPy_last, Option.some.injEq] at this
          exact this.symm
        rw [h1, hPy_m1]
        exact hadj_vk1.symm
      have hv₁_L := getElem_succ_mem_terminalSet_of_adj hP htr_y (m := m + 1) (by omega) hadj_Py
      rw [hPy_m2] at hv₁_L
      exact hS_disj _ hv₁_S (Finset.mem_union_left _ hv₁_L)
    rcases hmem_bs (k + 2) (by omega) with hS | hk2_ext
    · exact hS
    · exfalso
      have hadj := hpred_of_ext (k + 1) (by omega) (by convert hk2_ext using 2)
      exact hk1_not_adj_v (by convert hadj using 2)
  -- By induction, every even `d < c` has `Q[p + d] ∈ S`, and every odd `d < c` has `Q[p + d] ∈ L`
  have heven_S : ∀ (d : ℕ) (hd : d < c), Even d → Q[p + d]'(by omega) ∈ S := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd ⟨t, ht⟩
      rcases t with _ | t
      · simp only [Nat.add_zero] at ht; subst ht; exact h0_S
      · have hd2 : d = 2 * t + 2 := by omega
        have hprev := ih (2 * t) (by omega) (by omega) ⟨t, by omega⟩
        have hstep := hstep_two (2 * t) (by omega) hprev
        convert hstep using 2; omega
  have hodd_L : ∀ (d : ℕ) (hd : d < c), Odd d → Q[p + d]'(by omega) ∈ terminalSet G P := by
    intro d hd ⟨t, ht⟩
    have hprev := heven_S (2 * t) (by omega) ⟨t, by omega⟩
    have hstep := hsucc_of_S (2 * t) (by omega) hprev
    convert hstep using 2; omega
  have hc_even : Even c := by
    by_contra hodd_c
    rw [Nat.not_even_iff_odd] at hodd_c
    have hlast_even : Even (c - 1) := by
      obtain ⟨t, ht⟩ := hodd_c
      exact ⟨t, by omega⟩
    exact hS_disj _ (heven_S (c - 1) (by omega) hlast_even) hlast_ext
  -- Count `S` vs `L`: `c = 2 * m` with `m ≥ 2`, so `|L| = m` and `|S| = c - |L| = m`
  have hS_card : S.card = (terminalSet G P).card := by
    obtain ⟨m, hm⟩ := hc_even
    have hm2 : 2 ≤ m := by omega
    let f : Fin m → V := fun i ↦ Q[p + (2 * i.1 + 1)]'(by omega)
    have hf_mem : Set.MapsTo f (Finset.univ : Finset (Fin m)) (terminalSet G P) := by
      intro i _
      exact hodd_L (2 * i.1 + 1) (by omega) ⟨i.1, rfl⟩
    have hf_inj : Set.InjOn f (Finset.univ : Finset (Fin m)) := by
      intro i _ j _ hij
      have hidx := (List.nodup_iff_injective_getElem.mp hQ_long.1.2.1)
        (a₁ := ⟨p + (2 * i.1 + 1), by omega⟩) (a₂ := ⟨p + (2 * j.1 + 1), by omega⟩)
        (by simpa [f] using hij)
      have hfin := Fin.mk.inj hidx
      ext; omega
    have hm_le_L : m ≤ (terminalSet G P).card := by
      simpa using Finset.card_le_card_of_injOn f hf_mem hf_inj
    let g : Fin m → V := fun i ↦ Q[p + 2 * i.1]'(by omega)
    have hg_mem : Set.MapsTo g (Finset.univ : Finset (Fin m)) S := by
      intro i _
      exact heven_S (2 * i.1) (by omega) ⟨i.1, by omega⟩
    have hg_inj : Set.InjOn g (Finset.univ : Finset (Fin m)) := by
      intro i _ j _ hij
      have hidx := (List.nodup_iff_injective_getElem.mp hQ_long.1.2.1)
        (a₁ := ⟨p + 2 * i.1, by omega⟩) (a₂ := ⟨p + 2 * j.1, by omega⟩)
        (by simpa [g] using hij)
      have hfin := Fin.mk.inj hidx
      ext; omega
    have hm_le_S : m ≤ S.card := by
      simpa using Finset.card_le_card_of_injOn g hg_mem hg_inj
    have hcond := (hcond_all v hv_ext).1
    dsimp only [c, S] at hcond hm hm_le_S ⊢
    omega
  exact ⟨hc_even, hc4, heven_S, hodd_L, hS_card⟩

/-- Alternating structure for all `v ∈ extTerminalSet G P` and `Q ∈ 𝒯_v`: if `|S| > 1` in a graph
attaining equality `2 * |E(G)| = ∑ v ∈ univ.erase u, c(v)`, then the suffix `Back*(Q)` strictly
alternates between `S` (at even distances from the pivot `w`) and `L*(G, P, u)` (at odd distances
from `w`), with `Even (c(v))`, `4 ≤ c(v)`, and `|S| = |L(G, P, u)|`. -/
theorem alternating_structure_of_one_lt_card_extNeighbors [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v)
    {P : List V} (hP : IsLongestStartPath G u P) (hP2 : 2 ≤ P.length)
    {v : V} (hv : v ∈ extTerminalSet G P) {Q : List V}
    (hQ : isTerminalPath G P v Q)
    (hS_gt : 1 < (extNeighbors G P v).card) :
    Even (vertexCycleWeight G v) ∧
      4 ≤ vertexCycleWeight G v ∧
      (∀ (d : ℕ) (hd : d < vertexCycleWeight G v), Even d →
        Q[pivotIndex G P v + d]'(by
          have := (isLongestStartPath_of_isTerminalPath hP hP2 hQ).2.1
          have := (vertexCycleWeight_bounds_of_mem_extTerminalSet hP hP2 hv).2
          rw [pivotIndex_def]; omega) ∈ extNeighbors G P v) ∧
      (∀ (d : ℕ) (hd : d < vertexCycleWeight G v), Odd d →
        Q[pivotIndex G P v + d]'(by
          have := (isLongestStartPath_of_isTerminalPath hP hP2 hQ).2.1
          have := (vertexCycleWeight_bounds_of_mem_extTerminalSet hP hP2 hv).2
          rw [pivotIndex_def]; omega) ∈ extTerminalSet G P) ∧
      (extNeighbors G P v).card = (terminalSet G P).card := by
  rcases hQ with ⟨hvL, htr, hlast⟩ | ⟨hv0, Q₀, htr, hlast₀, rfl⟩
  · obtain ⟨hce, hc4, heven, hodd, hcard⟩ :=
      alternating_structure_of_mem_terminalSet heq hP hP2 hvL htr hlast hS_gt
    exact ⟨hce, hc4, heven, fun d hd hodd_d ↦ Finset.mem_union_left _ (hodd d hd hodd_d), hcard⟩
  · set v' := twinVertex G P v
    have hv'L : v' ∈ terminalSet G P := (twinVertex_spec hv0).1
    have hv'_ext : v' ∈ extTerminalSet G P := Finset.mem_union_left _ hv'L
    have hc_eq : vertexCycleWeight G v = vertexCycleWeight G v' := vertexCycleWeight_twinVertex hv0
    have hp_eq : pivotIndex G P v = pivotIndex G P v' := by simp only [pivotIndex_def, hc_eq]
    have hS_eq : extNeighbors G P v = extNeighbors G P v' :=
      extNeighbors_const_on_extTerminalSet heq hP hP2 hv hv'_ext
    have hS'_gt : 1 < (extNeighbors G P v').card := hS_eq ▸ hS_gt
    obtain ⟨hce', hc4', heven', hodd', hcard'⟩ :=
      alternating_structure_of_mem_terminalSet heq hP hP2 hv'L htr hlast₀ hS'_gt
    have hlen₀ : Q₀.length = P.length := htr.length_eq
    have hcle := (vertexCycleWeight_bounds_of_mem_extTerminalSet hP hP2 hv).2
    refine ⟨hc_eq ▸ hce', hc_eq ▸ hc4', ?_, ?_, hS_eq.symm ▸ hcard'⟩
    · intro d hd hd_even
      obtain ⟨a, ha⟩ := hce'
      obtain ⟨b, hb⟩ := hd_even
      have hd_lt : d + 1 < vertexCycleWeight G v := by omega
      have hidx_drop : pivotIndex G P v + d < Q₀.dropLast.length := by
        rw [List.length_dropLast, hlen₀, pivotIndex_def]; omega
      rw [List.getElem_append_left hidx_drop, List.getElem_dropLast, hS_eq]
      have hmem := heven' d (hc_eq ▸ hd) ⟨b, hb⟩
      convert hmem using 2
      rw [hp_eq]
    · intro d hd hd_odd
      by_cases hlast_d : d + 1 = vertexCycleWeight G v
      · have hidx_eq : pivotIndex G P v + d = Q₀.dropLast.length := by
          rw [List.length_dropLast, hlen₀, pivotIndex_def]; omega
        rw [List.getElem_append_right (by omega)]
        simpa [hidx_eq] using hv
      · have hidx_drop : pivotIndex G P v + d < Q₀.dropLast.length := by
          rw [List.length_dropLast, hlen₀, pivotIndex_def]; omega
        rw [List.getElem_append_left hidx_drop, List.getElem_dropLast]
        have hmem := hodd' d (hc_eq ▸ hd) hd_odd
        exact Finset.mem_union_left _ (by convert hmem using 2; rw [hp_eq])

/-- If `|S| > 1` in a graph attaining equality `2 * |E(G)| = ∑ v ∈ univ.erase u, c(v)`, then for
every `x ∈ L*(G, P, u)`, `G.neighborFinset x = S`. -/
theorem neighborFinset_eq_extNeighbors_of_one_lt_card [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (heq : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v)
    {P : List V} (hP : IsLongestStartPath G u P) (hP2 : 2 ≤ P.length)
    (hS_gt : 1 < (extNeighbors G P (P.getLast hP.1.1)).card)
    {x : V} (hx : x ∈ extTerminalSet G P) :
    G.neighborFinset x = extNeighbors G P (P.getLast hP.1.1) := by
  classical
  set v₀ := P.getLast hP.1.1
  have hv₀L : v₀ ∈ terminalSet G P := getLast_mem_terminalSet G hP.1.1
  have hv₀_ext : v₀ ∈ extTerminalSet G P := Finset.mem_union_left _ hv₀L
  have hP_term : isTerminalPath G P v₀ P :=
    Or.inl ⟨hv₀L, Relation.ReflTransGen.refl, List.getLast?_eq_some_getLast hP.1.1⟩
  have hS_eq :=
    (alternating_structure_of_one_lt_card_extNeighbors heq hP hP2 hv₀_ext hP_term hS_gt).2.2.2.2
  have hSx_eq : extNeighbors G P x = extNeighbors G P v₀ :=
    extNeighbors_const_on_extTerminalSet heq hP hP2 hx hv₀_ext
  have hsub : extNeighbors G P v₀ ⊆ G.neighborFinset x := by
    rw [← hSx_eq, ← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hx]
    exact Finset.sdiff_subset
  have hdeg_x := ((eq_conditions_of_cycleBound_eq heq hP hP2).1 x hx).2
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [G.card_neighborFinset_eq_degree, hdeg_x, hS_eq]

end ExtremalStructure

end

end Papers.arxiv_2504_01501
