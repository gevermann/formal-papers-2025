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

public import Papers.arxiv_2504_01501.Transforms

/-!
# Pivots, Prefix/Suffix Decompositions, and Terminal Set Localization (Section 2.2.2)

This module formalizes Section 2.2.1 unnumbered Notation (items 7–9) and the structural lemmas of
Section 2.2.2 of Adak and Chandran (`arXiv:2504.01501`):

- `pivotIndex`, `pivotVertex` (`w(P_v)`), `frontList` (`Front(P_v)`), `backList` (`Back(P_v)`),
  `frontStarList` (`Front*(P_v)`), and `backStarList` (`Back*(P_v)`);
- `no_neighbor_before_pivot`: `v` has no neighbor in `Front(P_v)`;
- `terminalPath_take_invariant` (Remark 2.9, `till i`): all paths in `⋃_{v ∈ L*} 𝒯_v` share a
  common prefix of length `|V(P)| - min_{v ∈ L*} c(v) + 1`;
- `no_early_neighbor` (Lemma 2.8, `No_early_nbr`): `v` has no neighbor before `Pred_v(c(x))`;
- `disjoint_extTerminalSet_frontStar` (Corollary 2.10, `L in back`):
  `L*(G, P, v₀) ∩ V(Front*(P_v)) = ∅`;
- `card_extTerminalSet_inter_backList` (Lemma 2.12, `|L| = |L_v|`):
  `|L*(G, P, v₀) ∩ V(Back(P_v))| = |L(G, P, v₀)|`.
-/

namespace Papers.arxiv_2504_01501

open SimpleGraph Finset

@[expose] public section

section PivotsAndPrefix

variable {V : Type*}

/-- Every element of `twinTerminalSet G P` lies outside `P`. -/
theorem not_mem_of_mem_twinTerminalSet [Fintype V] {G : SimpleGraph V} {P : List V} {v : V}
    (hv : v ∈ twinTerminalSet G P) : v ∉ P := by
  classical
  exact (Finset.mem_filter.mp hv).2.1

/-- Every vertex in `extTerminalSet G P` is reachable from `v₀` along any `Q` with
`isTerminalPath G P v Q`. -/
theorem reachable_of_isTerminalPath [Fintype V] {G : SimpleGraph V} {v₀ : V} {P : List V}
    (hP : IsLongestStartPath G v₀ P) (hP2 : 2 ≤ P.length) {v : V} {Q : List V}
    (hQ : isTerminalPath G P v Q) : G.Reachable v₀ v := by
  obtain ⟨hQ_long, _, hQ_last⟩ := isLongestStartPath_of_isTerminalPath hP hP2 hQ
  have hhead : Q.head hQ_long.1.1 = v₀ :=
    Option.some.inj ((List.head?_eq_some_head hQ_long.1.1).symm.trans hQ_long.2.1)
  have hlast : Q.getLast hQ_long.1.1 = v := by
    have := List.getLast?_eq_some_getLast hQ_long.1.1
    rw [hQ_last, Option.some.injEq] at this
    exact this.symm
  exact ⟨hhead ▸ hlast ▸ walkOfChain G Q hQ_long.1.1 hQ_long.1.2.2⟩

/-- For any `v ∈ extTerminalSet G P`, `2 ≤ vertexCycleWeight G v ≤ P.length`. -/
theorem vertexCycleWeight_bounds_of_mem_extTerminalSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v₀ : V} {P : List V} (hP : IsLongestStartPath G v₀ P)
    (hP2 : 2 ≤ P.length) {v : V} (hv : v ∈ extTerminalSet G P) :
    2 ≤ vertexCycleWeight G v ∧ vertexCycleWeight G v ≤ P.length := by
  obtain ⟨Q, hQ⟩ := exists_isTerminalPath hv
  exact ⟨two_le_vertexCycleWeight G v,
    hP.vertexCycleWeight_le_length hP2 (reachable_of_isTerminalPath hP hP2 hQ)⟩

/-- The 0-based index `|V(P)| - c(v)` of the pivot vertex `w(P_v)` on any path `P_v ∈ 𝒯_v` of
length `|V(P)|`. -/
noncomputable def pivotIndex [Fintype V] (G : SimpleGraph V) (P : List V) (v : V) : ℕ :=
  P.length - vertexCycleWeight G v

/-- Definitional unfolding of `pivotIndex`. -/
theorem pivotIndex_def [Fintype V] (G : SimpleGraph V) (P : List V) (v : V) :
    pivotIndex G P v = P.length - vertexCycleWeight G v := rfl

/-- The pivot vertex `w(P_v) = Pred_v(c(v) - 1)` at index `pivotIndex G P v` on `Q ∈ 𝒯_v`. -/
noncomputable def pivotVertex [Fintype V] (G : SimpleGraph V) (P : List V) (v : V)
    (Q : List V) : V :=
  Q.getD (pivotIndex G P v) v

/-- Definitional unfolding of `pivotVertex`. -/
theorem pivotVertex_def [Fintype V] (G : SimpleGraph V) (P : List V) (v : V) (Q : List V) :
    pivotVertex G P v Q = Q.getD (pivotIndex G P v) v := rfl

/-- The prefix `Front(P_v)` of `Q` strictly before the pivot `w(P_v)`. -/
noncomputable def frontList [Fintype V] (G : SimpleGraph V) (P : List V) (v : V)
    (Q : List V) : List V :=
  Q.take (pivotIndex G P v)

/-- Definitional unfolding of `frontList`. -/
theorem frontList_def [Fintype V] (G : SimpleGraph V) (P : List V) (v : V) (Q : List V) :
    frontList G P v Q = Q.take (pivotIndex G P v) := rfl

/-- The suffix `Back(P_v)` of `Q` strictly after the pivot `w(P_v)`. -/
noncomputable def backList [Fintype V] (G : SimpleGraph V) (P : List V) (v : V)
    (Q : List V) : List V :=
  Q.drop (pivotIndex G P v + 1)

/-- Definitional unfolding of `backList`. -/
theorem backList_def [Fintype V] (G : SimpleGraph V) (P : List V) (v : V) (Q : List V) :
    backList G P v Q = Q.drop (pivotIndex G P v + 1) := rfl

/-- The prefix `Front*(P_v)` of `Q` up to and including the pivot `w(P_v)`. -/
noncomputable def frontStarList [Fintype V] (G : SimpleGraph V) (P : List V) (v : V)
    (Q : List V) : List V :=
  Q.take (pivotIndex G P v + 1)

/-- Definitional unfolding of `frontStarList`. -/
theorem frontStarList_def [Fintype V] (G : SimpleGraph V) (P : List V) (v : V) (Q : List V) :
    frontStarList G P v Q = Q.take (pivotIndex G P v + 1) := rfl

/-- The suffix `Back*(P_v)` of `Q` starting from the pivot `w(P_v)` through `v`. -/
noncomputable def backStarList [Fintype V] (G : SimpleGraph V) (P : List V) (v : V)
    (Q : List V) : List V :=
  Q.drop (pivotIndex G P v)

/-- Definitional unfolding of `backStarList`. -/
theorem backStarList_def [Fintype V] (G : SimpleGraph V) (P : List V) (v : V) (Q : List V) :
    backStarList G P v Q = Q.drop (pivotIndex G P v) := rfl

/-- `Q = frontList G P v Q ++ backStarList G P v Q`. -/
theorem frontList_append_backStarList [Fintype V] (G : SimpleGraph V) (P : List V) (v : V)
    (Q : List V) :
    frontList G P v Q ++ backStarList G P v Q = Q :=
  List.take_append_drop _ _

/-- `Q = frontStarList G P v Q ++ backList G P v Q`. -/
theorem frontStarList_append_backList [Fintype V] (G : SimpleGraph V) (P : List V) (v : V)
    (Q : List V) :
    frontStarList G P v Q ++ backList G P v Q = Q :=
  List.take_append_drop _ _

/-- `backStarList G P v Q` has length `vertexCycleWeight G v` when `v ∈ extTerminalSet G P` and
`Q ∈ 𝒯_v`. -/
theorem length_backStarList [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v₀ : V} {P : List V}
    (hP : IsLongestStartPath G v₀ P) (hP2 : 2 ≤ P.length) {v : V}
    (hv : v ∈ extTerminalSet G P) {Q : List V} (hQ : isTerminalPath G P v Q) :
    (backStarList G P v Q).length = vertexCycleWeight G v := by
  obtain ⟨_, hlen, _⟩ := isLongestStartPath_of_isTerminalPath hP hP2 hQ
  obtain ⟨hc2, hcle⟩ := vertexCycleWeight_bounds_of_mem_extTerminalSet hP hP2 hv
  simp only [backStarList, pivotIndex, List.length_drop, hlen]
  omega

/-- `backList G P v Q` has length `vertexCycleWeight G v - 1` when `v ∈ extTerminalSet G P` and
`Q ∈ 𝒯_v`. -/
theorem length_backList [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v₀ : V} {P : List V}
    (hP : IsLongestStartPath G v₀ P) (hP2 : 2 ≤ P.length) {v : V}
    (hv : v ∈ extTerminalSet G P) {Q : List V} (hQ : isTerminalPath G P v Q) :
    (backList G P v Q).length = vertexCycleWeight G v - 1 := by
  obtain ⟨_, hlen, _⟩ := isLongestStartPath_of_isTerminalPath hP hP2 hQ
  obtain ⟨hc2, hcle⟩ := vertexCycleWeight_bounds_of_mem_extTerminalSet hP hP2 hv
  simp only [backList, pivotIndex, List.length_drop, hlen]
  omega

/-- `backStarList G P v Q = pivotVertex G P v Q :: backList G P v Q`. -/
theorem backStarList_eq_cons [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v₀ : V} {P : List V}
    (hP : IsLongestStartPath G v₀ P) (hP2 : 2 ≤ P.length) {v : V}
    (hv : v ∈ extTerminalSet G P) {Q : List V} (hQ : isTerminalPath G P v Q) :
    backStarList G P v Q = pivotVertex G P v Q :: backList G P v Q := by
  obtain ⟨_, hlen, _⟩ := isLongestStartPath_of_isTerminalPath hP hP2 hQ
  obtain ⟨hc2, hcle⟩ := vertexCycleWeight_bounds_of_mem_extTerminalSet hP hP2 hv
  have hlt : pivotIndex G P v < Q.length := by
    simp only [pivotIndex, hlen]; omega
  simp only [backStarList, backList, pivotVertex, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlt, Option.getD_some]
  exact List.drop_eq_getElem_cons hlt

/-- `frontStarList G P v Q = frontList G P v Q ++ [pivotVertex G P v Q]`. -/
theorem frontStarList_eq_append [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    {P : List V} (hP : IsLongestStartPath G v₀ P) (hP2 : 2 ≤ P.length) {v : V}
    (hv : v ∈ extTerminalSet G P) {Q : List V} (hQ : isTerminalPath G P v Q) :
    frontStarList G P v Q = frontList G P v Q ++ [pivotVertex G P v Q] := by
  obtain ⟨_, hlen, _⟩ := isLongestStartPath_of_isTerminalPath hP hP2 hQ
  obtain ⟨hc2, hcle⟩ := vertexCycleWeight_bounds_of_mem_extTerminalSet hP hP2 hv
  have hlt : pivotIndex G P v < Q.length := by
    simp only [pivotIndex, hlen]; omega
  simp only [frontStarList, frontList, pivotVertex, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlt, Option.getD_some]
  exact (List.take_concat_get' Q (pivotIndex G P v) hlt).symm

/-- Every `v ∈ extTerminalSet G P` has no neighbor strictly before `pivotIndex G P v` on `Q`,
because any such neighbor would yield a cycle containing `v` of length exceeding `c(v)`. -/
theorem no_neighbor_before_pivot [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    {P : List V} (hP : IsLongestStartPath G v₀ P) (hP2 : 2 ≤ P.length) {v : V}
    (hv : v ∈ extTerminalSet G P) {Q : List V} (hQ : isTerminalPath G P v Q)
    {m : ℕ} (hm : m < pivotIndex G P v) :
    ¬ G.Adj v (Q[m]'(by
      obtain ⟨_, hlen, _⟩ := isLongestStartPath_of_isTerminalPath hP hP2 hQ
      obtain ⟨hc2, hcle⟩ := vertexCycleWeight_bounds_of_mem_extTerminalSet hP hP2 hv
      simp only [pivotIndex] at hm; omega)) := by
  intro hadj
  obtain ⟨hQ_long, hlen, hlast⟩ := isLongestStartPath_of_isTerminalPath hP hP2 hQ
  obtain ⟨hc2, hcle⟩ := vertexCycleWeight_bounds_of_mem_extTerminalSet hP hP2 hv
  have hm_lt : m < Q.length := by simp only [pivotIndex] at hm; omega
  have hdrop_gp : IsGraphPath G (Q.drop m) := by
    refine ⟨?_, hQ_long.1.2.1.sublist (List.drop_sublist m Q), hQ_long.1.2.2.drop m⟩
    intro hnil
    have := congrArg List.length hnil
    simp only [List.length_drop, List.length_nil] at this
    omega
  have hdrop_len : 3 ≤ (Q.drop m).length := by
    simp only [List.length_drop, pivotIndex] at hm ⊢
    omega
  have hlast_drop : (Q.drop m).getLast hdrop_gp.1 = v := by
    rw [List.getLast_drop]
    have := List.getLast?_eq_some_getLast hQ_long.1.1
    rw [hlast, Option.some.injEq] at this
    exact this.symm
  have hhead_drop : (Q.drop m).head hdrop_gp.1 = Q[m]'hm_lt := by
    simp only [List.head_eq_getElem, List.getElem_drop, Nat.add_zero]
  have hv_mem_drop : v ∈ Q.drop m := by
    have hmem := List.getLast_mem hdrop_gp.1
    rwa [hlast_drop] at hmem
  have hle := hdrop_gp.length_le_vertexCycleWeight_of_adj hdrop_len
    (by rw [hlast_drop, hhead_drop]; exact hadj) hv_mem_drop
  simp only [List.length_drop, pivotIndex] at hle hm
  omega

/-- Every neighbor of `v ∈ extTerminalSet G P` belongs to `backStarList G P v Q`. -/
theorem mem_backStarList_of_adj [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    {P : List V} (hP : IsLongestStartPath G v₀ P) (hP2 : 2 ≤ P.length) {v : V}
    (hv : v ∈ extTerminalSet G P) {Q : List V} (hQ : isTerminalPath G P v Q)
    {y : V} (hadj : G.Adj v y) :
    y ∈ backStarList G P v Q := by
  obtain ⟨hQ_long, hlen, hlast⟩ := isLongestStartPath_of_isTerminalPath hP hP2 hQ
  have hv_last : Q.getLast hQ_long.1.1 = v := by
    have := List.getLast?_eq_some_getLast hQ_long.1.1
    rw [hlast, Option.some.injEq] at this
    exact this.symm
  have hy_Q : y ∈ Q := hQ_long.mem_of_adj_getLast (hv_last.symm ▸ hadj)
  obtain ⟨m, hm_lt, rfl⟩ := List.getElem_of_mem hy_Q
  by_cases hm : m < pivotIndex G P v
  · exact absurd hadj (no_neighbor_before_pivot hP hP2 hv hQ hm)
  · rw [backStarList, List.mem_iff_getElem]
    refine ⟨m - pivotIndex G P v, by simp only [List.length_drop]; omega, ?_⟩
    rw [List.getElem_drop]
    congr 1
    omega

/-- Minimum cycle weight `min { c(v) | v ∈ L*(G, P, v₀) }`. -/
noncomputable def minExtTerminalWeight [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : List V) (hP : P ≠ []) : ℕ :=
  (extTerminalSet G P).inf' (extTerminalSet_nonempty G hP) (vertexCycleWeight G)

/-- Existence of a vertex `x ∈ terminalSet G P` achieving `minExtTerminalWeight G P hP`. -/
theorem exists_mem_terminalSet_eq_minExtTerminalWeight [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {P : List V} (hP : P ≠ []) :
    ∃ x ∈ terminalSet G P, vertexCycleWeight G x = minExtTerminalWeight G P hP := by
  obtain ⟨y, hy_ext, hy_min⟩ :=
    Finset.exists_mem_eq_inf' (extTerminalSet_nonempty G hP) (vertexCycleWeight G)
  rw [extTerminalSet_def, Finset.mem_union] at hy_ext
  rcases hy_ext with hyL | hy0
  · exact ⟨y, hyL, hy_min.symm⟩
  · obtain ⟨htwL, _⟩ := twinVertex_spec hy0
    exact ⟨twinVertex G P y, htwL, (vertexCycleWeight_twinVertex hy0).symm.trans hy_min.symm⟩

/-- `minExtTerminalWeight G P hP` is at most `vertexCycleWeight G v` for any
`v ∈ extTerminalSet G P`. -/
theorem minExtTerminalWeight_le [Fintype V] [DecidableEq V] (G : SimpleGraph V) {P : List V}
    (hP : P ≠ []) {v : V} (hv : v ∈ extTerminalSet G P) :
    minExtTerminalWeight G P hP ≤ vertexCycleWeight G v :=
  Finset.inf'_le (vertexCycleWeight G) hv

/-- `2 ≤ minExtTerminalWeight G P hP ≤ P.length`. -/
theorem minExtTerminalWeight_bounds [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    {P : List V} (hP : IsLongestStartPath G v₀ P) (hP2 : 2 ≤ P.length) :
    2 ≤ minExtTerminalWeight G P hP.1.1 ∧ minExtTerminalWeight G P hP.1.1 ≤ P.length := by
  obtain ⟨x, hxL, hx_eq⟩ := exists_mem_terminalSet_eq_minExtTerminalWeight G hP.1.1
  have hx_ext : x ∈ extTerminalSet G P := Finset.mem_union_left _ hxL
  rw [← hx_eq]
  exact vertexCycleWeight_bounds_of_mem_extTerminalSet hP hP2 hx_ext

/-- All transform-reachable paths from `P` share the exact same prefix of length
`P.length - min_{v ∈ L*} c(v) + 1`. -/
theorem transformRel_take_invariant [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    {P : List V} (hP : IsLongestStartPath G v₀ P) (hP2 : 2 ≤ P.length)
    {Q₁ Q₂ : List V} (h1 : TransformRel G P Q₁) (h2 : TransformRel G P Q₂) :
    Q₁.take (P.length - minExtTerminalWeight G P hP.1.1 + 1) =
      Q₂.take (P.length - minExtTerminalWeight G P hP.1.1 + 1) := by
  classical
  obtain ⟨x, hxL, hx_min⟩ := exists_mem_terminalSet_eq_minExtTerminalWeight G hP.1.1
  have hx_ext : x ∈ extTerminalSet G P := Finset.mem_union_left _ hxL
  obtain ⟨Px, hPx⟩ := exists_isTerminalPath hx_ext
  obtain ⟨hPx_long, hlen_Px, hlast_Px⟩ := isLongestStartPath_of_isTerminalPath hP hP2 hPx
  have htr_Px : TransformRel G P Px := by
    rcases hPx with ⟨_, htr, _⟩ | ⟨hv0, _, _, _, _⟩
    · exact htr
    · exact absurd hxL (Finset.disjoint_left.mp (disjoint_terminalSet_twinTerminalSet G P) · hv0)
  obtain ⟨hmin2, hmin_le_P⟩ := minExtTerminalWeight_bounds hP hP2
  let k := P.length - minExtTerminalWeight G P hP.1.1 + 1
  have hx_not_take : x ∉ Px.take k := by
    intro hx_in
    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hx_in
    rw [List.length_take, Nat.min_eq_left (by omega)] at hj_lt
    rw [List.getElem_take] at hj_eq
    have hx_last : Px[Px.length - 1]'(by omega) = x := by
      rw [← List.getLast_eq_getElem hPx_long.1.1]
      have := List.getLast?_eq_some_getLast hPx_long.1.1
      rw [hlast_Px, Option.some.injEq] at this
      exact this.symm
    have hidx_eq := (List.nodup_iff_injective_getElem.mp hPx_long.1.2.1)
      (a₁ := ⟨j, by omega⟩) (a₂ := ⟨Px.length - 1, by omega⟩)
      (by simpa using hj_eq.trans hx_last.symm)
    have hfin := Fin.mk.inj hidx_eq
    omega
  have no_early_of_take : ∀ {R : List V} (hPxR : TransformRel G Px R), R.take k = Px.take k →
      ∀ {m : ℕ} (hm : m < P.length - minExtTerminalWeight G P hP.1.1),
        ¬ G.Adj (R.getLast (TransformRel.isLongestStartPath hP (htr_Px.trans hPxR)).1.1)
          (R[m]'(by rw [TransformRel.length_eq (htr_Px.trans hPxR)]; omega)) := by
    intro R hPxR htakeR m hm hadj
    have hPR : TransformRel G P R := htr_Px.trans hPxR
    have hR_long := hPR.isLongestStartPath hP
    have hlen_R : R.length = P.length := hPR.length_eq
    have hx_in_R : x ∈ R := (hPR.mem_iff x).mpr (mem_of_mem_terminalSet hxL)
    obtain ⟨jx, hjx_lt, hjx_eq⟩ := List.getElem_of_mem hx_in_R
    have hjx_ge : k ≤ jx := by
      by_contra hlt
      push Not at hlt
      apply hx_not_take
      rw [← htakeR, List.mem_iff_getElem]
      refine ⟨jx, by rw [List.length_take, Nat.min_eq_left (by omega)]; omega, ?_⟩
      rw [List.getElem_take, hjx_eq]
    have hdrop_gp : IsGraphPath G (R.drop m) := by
      refine ⟨?_, hR_long.1.2.1.sublist (List.drop_sublist m R), hR_long.1.2.2.drop m⟩
      intro hnil
      have := congrArg List.length hnil
      simp only [List.length_drop, List.length_nil, hlen_R] at this
      omega
    have hdrop_len : 3 ≤ (R.drop m).length := by
      simp only [List.length_drop, hlen_R]; omega
    have hlast_drop : (R.drop m).getLast hdrop_gp.1 = R.getLast hR_long.1.1 :=
      List.getLast_drop hdrop_gp.1
    have hhead_drop : (R.drop m).head hdrop_gp.1 = R[m]'(by omega) := by
      simp only [List.head_eq_getElem, List.getElem_drop, Nat.add_zero]
    have hx_in_drop : x ∈ R.drop m := by
      rw [List.mem_iff_getElem]
      refine ⟨jx - m, by simp only [List.length_drop]; omega, ?_⟩
      rw [List.getElem_drop]
      have hidx_sum : m + (jx - m) = jx := by omega
      simp only [hidx_sum, hjx_eq]
    have hle := hdrop_gp.length_le_vertexCycleWeight_of_adj hdrop_len
      (by rw [hlast_drop, hhead_drop]; exact hadj) hx_in_drop
    simp only [List.length_drop, hlen_R, hx_min] at hle
    omega
  have from_Px : ∀ {R : List V}, TransformRel G Px R → R.take k = Px.take k := by
    intro R hPxR
    induction hPxR with
    | refl => rfl
    | @tail A B hPxA hAB ih =>
      obtain ⟨hA_gp, j, hj, hadj, rfl⟩ := hAB
      have hPA : TransformRel G P A := htr_Px.trans hPxA
      have hA_len : A.length = P.length := hPA.length_eq
      have hj_ge : P.length - minExtTerminalWeight G P hP.1.1 ≤ j := by
        by_contra hlt
        push Not at hlt
        have hlast_eq : A[A.length - 1] = A.getLast hA_gp.1 :=
          (List.getLast_eq_getElem hA_gp.1).symm
        have hadj' : G.Adj (A.getLast (hPA.isLongestStartPath hP).1.1) (A[j]'(by omega)) := by
          rw [← hlast_eq]; exact hadj
        exact no_early_of_take hPxA ih hlt hadj'
      rw [take_simpleTransformList_of_le A (by omega) (by dsimp only [k]; omega), ih]
  rw [from_Px (htr_Px.symm.trans h1), from_Px (htr_Px.symm.trans h2)]

/-- Any two terminal paths `Q₁ ∈ 𝒯_{v₁}` and `Q₂ ∈ 𝒯_{v₂}` share the same prefix of length
`P.length - min_{v ∈ L*} c(v) + 1`. -/
theorem terminalPath_take_invariant [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    {P : List V} (hP : IsLongestStartPath G v₀ P) (hP2 : 2 ≤ P.length)
    {v₁ v₂ : V} {Q₁ Q₂ : List V} (hQ₁ : isTerminalPath G P v₁ Q₁)
    (hQ₂ : isTerminalPath G P v₂ Q₂) :
    Q₁.take (P.length - minExtTerminalWeight G P hP.1.1 + 1) =
      Q₂.take (P.length - minExtTerminalWeight G P hP.1.1 + 1) := by
  have take_eq_P : ∀ {v : V} {Q : List V}, isTerminalPath G P v Q →
      Q.take (P.length - minExtTerminalWeight G P hP.1.1 + 1) =
        P.take (P.length - minExtTerminalWeight G P hP.1.1 + 1) := by
    intro v Q hQ
    rcases hQ with ⟨_, htr, _⟩ | ⟨_, Q₀, htr, _, rfl⟩
    · exact transformRel_take_invariant hP hP2 htr Relation.ReflTransGen.refl
    · obtain ⟨hmin2, _⟩ := minExtTerminalWeight_bounds hP hP2
      have hlen₀ : Q₀.length = P.length := htr.length_eq
      rw [List.take_append_of_le_length (by simp [hlen₀]; omega), List.dropLast_eq_take,
        List.take_take]
      have hmin_eq : min (P.length - minExtTerminalWeight G P hP.1.1 + 1) (Q₀.length - 1) =
          P.length - minExtTerminalWeight G P hP.1.1 + 1 := by omega
      rw [hmin_eq]
      exact transformRel_take_invariant hP hP2 htr Relation.ReflTransGen.refl
  rw [take_eq_P hQ₁, take_eq_P hQ₂]

/-- No-early-neighbor helper for `v ∈ terminalSet G P`. -/
private theorem no_early_neighbor_of_mem_terminalSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v₀ : V} {P : List V} (hP : IsLongestStartPath G v₀ P)
    (hP2 : 2 ≤ P.length) {v : V} (hvL : v ∈ terminalSet G P) {Q : List V}
    (htr : TransformRel G P Q) (hlast_Q : Q.getLast? = some v)
    {m : ℕ} (hm : m + minExtTerminalWeight G P hP.1.1 < P.length) :
    ¬ G.Adj v (Q[m]'(by rw [htr.length_eq]; omega)) := by
  intro hadj
  obtain ⟨x, hxL, hx_min⟩ := exists_mem_terminalSet_eq_minExtTerminalWeight G hP.1.1
  have hx_ext : x ∈ extTerminalSet G P := Finset.mem_union_left _ hxL
  obtain ⟨Px, hPx⟩ := exists_isTerminalPath hx_ext
  obtain ⟨hPx_long, hlen_Px, hlast_Px⟩ := isLongestStartPath_of_isTerminalPath hP hP2 hPx
  have hQ_long : IsLongestStartPath G v₀ Q := htr.isLongestStartPath hP
  have hlen_Q : Q.length = P.length := htr.length_eq
  obtain ⟨hmin2, hmin_le⟩ := minExtTerminalWeight_bounds hP hP2
  let k := P.length - minExtTerminalWeight G P hP.1.1 + 1
  have hv_term : isTerminalPath G P v Q := Or.inl ⟨hvL, htr, hlast_Q⟩
  have htake_eq : Q.take k = Px.take k :=
    terminalPath_take_invariant hP hP2 hv_term hPx
  have hx_not_take : x ∉ Px.take k := by
    intro hx_in
    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hx_in
    rw [List.length_take, Nat.min_eq_left (by omega)] at hj_lt
    rw [List.getElem_take] at hj_eq
    have hx_last : Px[Px.length - 1]'(by omega) = x := by
      rw [← List.getLast_eq_getElem hPx_long.1.1]
      have := List.getLast?_eq_some_getLast hPx_long.1.1
      rw [hlast_Px, Option.some.injEq] at this
      exact this.symm
    have hidx_eq := (List.nodup_iff_injective_getElem.mp hPx_long.1.2.1)
      (a₁ := ⟨j, by omega⟩) (a₂ := ⟨Px.length - 1, by omega⟩)
      (by simpa using hj_eq.trans hx_last.symm)
    have hfin := Fin.mk.inj hidx_eq
    omega
  have hx_in_Q : x ∈ Q := (htr.mem_iff x).mpr (mem_of_mem_terminalSet hxL)
  obtain ⟨jx, hjx_lt, hjx_eq⟩ := List.getElem_of_mem hx_in_Q
  have hjx_ge : k ≤ jx := by
    by_contra hlt
    push Not at hlt
    apply hx_not_take
    rw [← htake_eq, List.mem_iff_getElem]
    refine ⟨jx, by rw [List.length_take, Nat.min_eq_left (by omega)]; omega, ?_⟩
    rw [List.getElem_take, hjx_eq]
  have hdrop_gp : IsGraphPath G (Q.drop m) := by
    refine ⟨?_, hQ_long.1.2.1.sublist (List.drop_sublist m Q), hQ_long.1.2.2.drop m⟩
    intro hnil
    have := congrArg List.length hnil
    simp only [List.length_drop, List.length_nil, hlen_Q] at this
    omega
  have hdrop_len : 3 ≤ (Q.drop m).length := by
    simp only [List.length_drop, hlen_Q]; omega
  have hlast_drop : (Q.drop m).getLast hdrop_gp.1 = v := by
    rw [List.getLast_drop]
    have := List.getLast?_eq_some_getLast hQ_long.1.1
    rw [hlast_Q, Option.some.injEq] at this
    exact this.symm
  have hhead_drop : (Q.drop m).head hdrop_gp.1 = Q[m]'(by omega) := by
    simp only [List.head_eq_getElem, List.getElem_drop, Nat.add_zero]
  have hx_in_drop : x ∈ Q.drop m := by
    rw [List.mem_iff_getElem]
    refine ⟨jx - m, by simp only [List.length_drop]; omega, ?_⟩
    rw [List.getElem_drop]
    have hidx_sum : m + (jx - m) = jx := by omega
    simp only [hidx_sum, hjx_eq]
  have hle := hdrop_gp.length_le_vertexCycleWeight_of_adj hdrop_len
    (by rw [hlast_drop, hhead_drop]; exact hadj) hx_in_drop
  simp only [List.length_drop, hlen_Q, hx_min] at hle
  omega

/-- For every `v ∈ L*(G, P, v₀)` and `P_v ∈ 𝒯_v`, `v` is not adjacent to any vertex `P_v[m]` with
`m + min_{u ∈ L*} c(u) < P.length` (i.e., strictly before `Pred_v(c(x) - 1)`). -/
theorem no_early_neighbor [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    {P : List V} (hP : IsLongestStartPath G v₀ P) (hP2 : 2 ≤ P.length)
    {v : V} {Q : List V} (hQ : isTerminalPath G P v Q)
    {m : ℕ} (hm : m + minExtTerminalWeight G P hP.1.1 < P.length) :
    ¬ G.Adj v (Q[m]'(by
      obtain ⟨_, hlen, _⟩ := isLongestStartPath_of_isTerminalPath hP hP2 hQ
      omega)) := by
  obtain ⟨hmin2, _⟩ := minExtTerminalWeight_bounds hP hP2
  rcases hQ with ⟨hvL, htr, hlast⟩ | ⟨hv0, Q₀, htr, hlast₀, rfl⟩
  · exact no_early_neighbor_of_mem_terminalSet hP hP2 hvL htr hlast hm
  · obtain ⟨htwL, hnb⟩ := twinVertex_spec hv0
    have hlen₀ : Q₀.length = P.length := htr.length_eq
    have hm_drop : m < Q₀.dropLast.length := by
      simp only [List.length_dropLast, hlen₀]; omega
    have helem_eq : (Q₀.dropLast ++ [v])[m]'(by
        simp only [List.length_append, List.length_dropLast, List.length_singleton, hlen₀]
        omega) = Q₀[m]'(by omega) := by
      rw [List.getElem_append_left hm_drop, List.getElem_dropLast]
    rw [helem_eq]
    intro hadj
    have hmem : Q₀[m]'(by omega) ∈ G.neighborSet v := hadj
    rw [hnb] at hmem
    exact no_early_neighbor_of_mem_terminalSet hP hP2 htwL htr hlast₀ hm hmem

/-- For all `v ∈ L*(G, P, v₀)` and `P_v ∈ 𝒯_v`, `L*(G, P, v₀)` and `V(Front*(P_v))` are disjoint.
-/
theorem disjoint_extTerminalSet_frontStar [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {v₀ : V} {P : List V} (hP : IsLongestStartPath G v₀ P) (hP2 : 2 ≤ P.length)
    {v : V} (hv : v ∈ extTerminalSet G P) {Q : List V} (hQ : isTerminalPath G P v Q) :
    Disjoint (extTerminalSet G P) (frontStarList G P v Q).toFinset := by
  classical
  rw [Finset.disjoint_left]
  intro t ht_ext ht_front
  rw [List.mem_toFinset, frontStarList] at ht_front
  obtain ⟨m, hm_lt, hm_eq⟩ := List.getElem_of_mem ht_front
  obtain ⟨hQ_long, hlen_Q, hlast_Q⟩ := isLongestStartPath_of_isTerminalPath hP hP2 hQ
  obtain ⟨hcv2, hcv_le⟩ := vertexCycleWeight_bounds_of_mem_extTerminalSet hP hP2 hv
  obtain ⟨hmin2, hmin_le⟩ := minExtTerminalWeight_bounds hP hP2
  have hcmin_le_cv : minExtTerminalWeight G P hP.1.1 ≤ vertexCycleWeight G v :=
    minExtTerminalWeight_le G hP.1.1 hv
  rw [List.length_take, Nat.min_eq_left (by simp only [pivotIndex, hlen_Q]; omega)] at hm_lt
  rw [List.getElem_take] at hm_eq
  have hm_bound : m ≤ P.length - minExtTerminalWeight G P hP.1.1 := by
    simp only [pivotIndex] at hm_lt; omega
  have ht_ne_v : t ≠ v := by
    intro htv
    have hv_last : Q[Q.length - 1]'(by omega) = v := by
      rw [← List.getLast_eq_getElem hQ_long.1.1]
      have := List.getLast?_eq_some_getLast hQ_long.1.1
      rw [hlast_Q, Option.some.injEq] at this
      exact this.symm
    have hidx := (List.nodup_iff_injective_getElem.mp hQ_long.1.2.1)
      (a₁ := ⟨m, by omega⟩) (a₂ := ⟨Q.length - 1, by omega⟩)
      (by simpa using hm_eq.trans (htv.trans hv_last.symm))
    have hfin := Fin.mk.inj hidx
    omega
  -- `t` cannot be in `twinTerminalSet G P`, since `t ∈ Q` and `t ≠ v` implies `t ∈ P`
  have htL : t ∈ terminalSet G P := by
    rw [extTerminalSet_def, Finset.mem_union] at ht_ext
    rcases ht_ext with htL | ht0
    · exact htL
    · exfalso
      have ht_in_Q : t ∈ Q := by
        rw [← hm_eq]; exact List.getElem_mem _
      have ht_in_P : t ∈ P := by
        rcases hQ with ⟨_, htr, _⟩ | ⟨_, Q₀, htr, _, rfl⟩
        · exact (htr.mem_iff t).mp ht_in_Q
        · rw [List.mem_append, List.mem_singleton] at ht_in_Q
          rcases ht_in_Q with ht_drop | rfl
          · exact (htr.mem_iff t).mp (List.dropLast_subset Q₀ ht_drop)
          · exact absurd rfl ht_ne_v
      exact not_mem_of_mem_twinTerminalSet ht0 ht_in_P
  -- Extract a transform `R` of `P` with `R[m] = t`
  have hexR : ∃ R : List V, TransformRel G P R ∧ ∃ (hmR : m < R.length), R[m]'hmR = t := by
    rcases hQ with ⟨_, htr, _⟩ | ⟨_, Q₀, htr, _, rfl⟩
    · exact ⟨Q, htr, by rw [htr.length_eq]; omega, hm_eq⟩
    · refine ⟨Q₀, htr, by rw [htr.length_eq]; omega, ?_⟩
      have hm_drop : m < Q₀.dropLast.length := by
        simp only [List.length_dropLast, htr.length_eq]; omega
      have h1 : (Q₀.dropLast ++ [v])[m]'(by
          simp only [List.length_append, List.length_dropLast, List.length_singleton, htr.length_eq]
          omega) = Q₀[m]'(by rw [htr.length_eq]; omega) := by
        rw [List.getElem_append_left hm_drop, List.getElem_dropLast]
      exact h1.symm.trans hm_eq
  obtain ⟨R, htr_R, hmR, hRm_eq⟩ := hexR
  have hlen_R : R.length = P.length := htr_R.length_eq
  obtain ⟨Pt, htr_Pt, hlast_Pt⟩ := (mem_terminalSet_iff G P t).mp htL
  have htr_R_Pt : TransformRel G R Pt := htr_R.symm.trans htr_Pt
  have hR_ne_Pt : R ≠ Pt := by
    intro h_eq
    subst h_eq
    have hR_long := htr_R.isLongestStartPath hP
    have ht_last : R[R.length - 1]'(by omega) = t := by
      rw [← List.getLast_eq_getElem hR_long.1.1]
      have := List.getLast?_eq_some_getLast hR_long.1.1
      rw [hlast_Pt, Option.some.injEq] at this
      exact this.symm
    have hidx := (List.nodup_iff_injective_getElem.mp hR_long.1.2.1)
      (a₁ := ⟨m, hmR⟩) (a₂ := ⟨R.length - 1, by omega⟩) (by simpa using hRm_eq.trans ht_last.symm)
    have hfin := Fin.mk.inj hidx
    omega
  rcases Relation.ReflTransGen.cases_tail htr_R_Pt with rfl | ⟨R', htr_R_R', hR'_Pt⟩
  · exact hR_ne_Pt rfl
  · have htr_R' : TransformRel G P R' := htr_R.trans htr_R_R'
    have hR'_long := htr_R'.isLongestStartPath hP
    have hlen_R' : R'.length = P.length := htr_R'.length_eq
    obtain ⟨_, j, hj, hadj_R', hPt_eq⟩ := hR'_Pt
    let k := P.length - minExtTerminalWeight G P hP.1.1 + 1
    have htake_R'_R : R'.take k = R.take k :=
      transformRel_take_invariant hP hP2 htr_R' htr_R
    have hR'm_eq : R'[m]'(by omega) = t := by
      have h1 : (R'.take k)[m]'(by rw [List.length_take, Nat.min_eq_left (by omega)]; omega) =
          (R.take k)[m]'(by rw [List.length_take, Nat.min_eq_left (by omega)]; omega) := by
        simp only [htake_R'_R]
      rw [List.getElem_take, List.getElem_take] at h1
      exact h1.trans hRm_eq
    have hj_lt_m : j < m := by
      by_contra hge
      push Not at hge
      -- Since `m ≤ j`, `Pt` still contains `R'[m] = t` at index `m < P.length - 1`, contradicting
      -- `Pt[P.length - 1] = t`
      have hPt_long := htr_Pt.isLongestStartPath hP
      have hlen_Pt : Pt.length = P.length := htr_Pt.length_eq
      have hPt_m : Pt[m]'(by omega) = t := by
        subst hPt_eq
        simp only [simpleTransformList_def]
        rw [List.getElem_append_left (by
          rw [List.length_take, Nat.min_eq_left (by omega)]; omega), List.getElem_take]
        exact hR'm_eq
      have hPt_last : Pt[Pt.length - 1]'(by omega) = t := by
        rw [← List.getLast_eq_getElem hPt_long.1.1]
        have := List.getLast?_eq_some_getLast hPt_long.1.1
        rw [hlast_Pt, Option.some.injEq] at this
        exact this.symm
      have hidx := (List.nodup_iff_injective_getElem.mp hPt_long.1.2.1)
        (a₁ := ⟨m, by omega⟩) (a₂ := ⟨Pt.length - 1, by omega⟩)
        (by simpa using hPt_m.trans hPt_last.symm)
      have hfin := Fin.mk.inj hidx
      omega
    set y := R'.getLast hR'_long.1.1
    have hyL : y ∈ terminalSet G P :=
      (mem_terminalSet_iff G P y).mpr
        ⟨R', htr_R', List.getLast?_eq_some_getLast hR'_long.1.1⟩
    have hy_eq : R'[R'.length - 1] = y := (List.getLast_eq_getElem hR'_long.1.1).symm
    have hadj_y : G.Adj y (R'[j]'(by omega)) := hy_eq ▸ hadj_R'
    exact no_early_neighbor_of_mem_terminalSet hP hP2 hyL htr_R'
      (List.getLast?_eq_some_getLast hR'_long.1.1) (by omega) hadj_y

/-- Every vertex of `L*(G, P, v₀)` occurring on `Q ∈ 𝒯_v` lies strictly after the pivot `w(Q)`,
i.e. in `backList G P v Q`. -/
theorem mem_backList_of_mem_extTerminalSet [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {v₀ : V} {P : List V} (hP : IsLongestStartPath G v₀ P) (hP2 : 2 ≤ P.length)
    {v : V} (hv : v ∈ extTerminalSet G P) {Q : List V} (hQ : isTerminalPath G P v Q)
    {t : V} (ht_ext : t ∈ extTerminalSet G P) (ht_Q : t ∈ Q) :
    t ∈ backList G P v Q := by
  have hdisj := disjoint_extTerminalSet_frontStar hP hP2 hv hQ
  have ht_not_front : t ∉ frontStarList G P v Q := by
    intro hmem
    exact Finset.disjoint_left.mp hdisj ht_ext (List.mem_toFinset.mpr hmem)
  have hsplit : frontStarList G P v Q ++ backList G P v Q = Q :=
    frontStarList_append_backList G P v Q
  rw [← hsplit, List.mem_append] at ht_Q
  exact ht_Q.resolve_left ht_not_front

/-- For `v ∈ L(G, P, v₀)` and `P_v ∈ 𝒯_v`, `L*(G, P, v₀) ∩ V(Back(P_v)) = L(G, P, v₀)`. -/
theorem extTerminalSet_inter_backList_of_mem_terminalSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v₀ : V} {P : List V} (hP : IsLongestStartPath G v₀ P)
    (hP2 : 2 ≤ P.length) {v : V} (hvL : v ∈ terminalSet G P) {Q : List V}
    (hQ : isTerminalPath G P v Q) :
    extTerminalSet G P ∩ (backList G P v Q).toFinset = terminalSet G P := by
  have hv_ext : v ∈ extTerminalSet G P := Finset.mem_union_left _ hvL
  have htr : TransformRel G P Q := by
    rcases hQ with ⟨_, htr, _⟩ | ⟨hv0, _, _, _, _⟩
    · exact htr
    · exact absurd hvL (Finset.disjoint_left.mp (disjoint_terminalSet_twinTerminalSet G P) · hv0)
  ext t
  simp only [Finset.mem_inter, List.mem_toFinset]
  refine ⟨fun ⟨ht_ext, ht_back⟩ ↦ ?_, fun htL ↦ ?_⟩
  · rw [extTerminalSet_def, Finset.mem_union] at ht_ext
    rcases ht_ext with htL | ht0
    · exact htL
    · exfalso
      have ht_Q : t ∈ Q := List.drop_subset (pivotIndex G P v + 1) Q ht_back
      exact not_mem_of_mem_twinTerminalSet ht0 ((htr.mem_iff t).mp ht_Q)
  · refine ⟨Finset.mem_union_left _ htL, ?_⟩
    have ht_Q : t ∈ Q := (htr.mem_iff t).mpr (mem_of_mem_terminalSet htL)
    exact mem_backList_of_mem_extTerminalSet hP hP2 hv_ext hQ (Finset.mem_union_left _ htL) ht_Q

/-- For `v ∈ L⁰(G, P, v₀)` and `P_v ∈ 𝒯_v`,
`L*(G, P, v₀) ∩ V(Back(P_v)) = (L(G, P, v₀) \ {tw(v)}) ∪ {v}`. -/
theorem extTerminalSet_inter_backList_of_mem_twinTerminalSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v₀ : V} {P : List V} (hP : IsLongestStartPath G v₀ P)
    (hP2 : 2 ≤ P.length) {v : V} (hv0 : v ∈ twinTerminalSet G P) {Q : List V}
    (hQ : isTerminalPath G P v Q) :
    extTerminalSet G P ∩ (backList G P v Q).toFinset =
      (terminalSet G P \ {twinVertex G P v}) ∪ {v} := by
  have hv_ext : v ∈ extTerminalSet G P := Finset.mem_union_right _ hv0
  obtain ⟨_, Q₀, htr, hlast₀, rfl⟩ := hQ.resolve_left fun h ↦
    Finset.disjoint_left.mp (disjoint_terminalSet_twinTerminalSet G P) h.1 hv0
  have hQ₀_long := htr.isLongestStartPath hP
  have htw_last : Q₀.getLast hQ₀_long.1.1 = twinVertex G P v := by
    have := List.getLast?_eq_some_getLast hQ₀_long.1.1
    rw [hlast₀, Option.some.injEq] at this
    exact this.symm
  have hQ₀_split : Q₀ = Q₀.dropLast ++ [twinVertex G P v] := by
    rw [← htw_last]
    exact (List.dropLast_append_getLast hQ₀_long.1.1).symm
  ext t
  simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_singleton]
  refine ⟨fun ⟨ht_ext, ht_back⟩ ↦ ?_, fun ht_rhs ↦ ?_⟩
  · have ht_Q : t ∈ Q₀.dropLast ++ [v] :=
      List.drop_subset (pivotIndex G P v + 1) (Q₀.dropLast ++ [v]) ht_back
    rw [List.mem_append, List.mem_singleton] at ht_Q
    rcases ht_Q with ht_drop | rfl
    · refine Or.inl ⟨?_, ?_⟩
      · rw [extTerminalSet_def, Finset.mem_union] at ht_ext
        rcases ht_ext with htL | ht0
        · exact htL
        · exact absurd ((htr.mem_iff t).mp (List.dropLast_subset Q₀ ht_drop))
            (not_mem_of_mem_twinTerminalSet ht0)
      · intro h_tw
        subst h_tw
        have hnd := hQ₀_long.1.2.1
        rw [hQ₀_split, List.nodup_append] at hnd
        exact hnd.2.2 _ ht_drop _ (by simp) rfl
    · exact Or.inr rfl
  · have ht_ext : t ∈ extTerminalSet G P := by
      rcases ht_rhs with ⟨htL, _⟩ | rfl
      · exact Finset.mem_union_left _ htL
      · exact hv_ext
    refine ⟨ht_ext, mem_backList_of_mem_extTerminalSet hP hP2 hv_ext
      (Or.inr ⟨hv0, Q₀, htr, hlast₀, rfl⟩) ht_ext ?_⟩
    rw [List.mem_append, List.mem_singleton]
    rcases ht_rhs with ⟨htL, ht_ne_tw⟩ | rfl
    · left
      have ht_Q₀ : t ∈ Q₀ := (htr.mem_iff t).mpr (mem_of_mem_terminalSet htL)
      rw [hQ₀_split, List.mem_append, List.mem_singleton] at ht_Q₀
      exact ht_Q₀.resolve_right ht_ne_tw
    · exact Or.inr rfl

/-- For all `v ∈ L*(G, P, v₀)` and `P_v ∈ 𝒯_v`, the number of `L*(G, P, v₀)` vertices in
`Back(P_v)` equals `|L(G, P, v₀)|`. -/
theorem card_extTerminalSet_inter_backList [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {v₀ : V} {P : List V} (hP : IsLongestStartPath G v₀ P) (hP2 : 2 ≤ P.length)
    {v : V} (hv : v ∈ extTerminalSet G P) {Q : List V} (hQ : isTerminalPath G P v Q) :
    (extTerminalSet G P ∩ (backList G P v Q).toFinset).card = (terminalSet G P).card := by
  rw [extTerminalSet_def, Finset.mem_union] at hv
  rcases hv with hvL | hv0
  · rw [extTerminalSet_inter_backList_of_mem_terminalSet hP hP2 hvL hQ]
  · rw [extTerminalSet_inter_backList_of_mem_twinTerminalSet hP hP2 hv0 hQ]
    obtain ⟨htwL, _⟩ := twinVertex_spec hv0
    have hv_not_L : v ∉ terminalSet G P :=
      fun h ↦ Finset.disjoint_left.mp (disjoint_terminalSet_twinTerminalSet G P) h hv0
    have hv_not_sdiff : v ∉ terminalSet G P \ {twinVertex G P v} :=
      fun h ↦ hv_not_L (Finset.mem_sdiff.mp h).1
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hv_not_sdiff),
      Finset.card_singleton, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr htwL),
      Finset.card_singleton]
    have hpos : 1 ≤ (terminalSet G P).card := Finset.card_pos.mpr ⟨_, htwL⟩
    omega

end PivotsAndPrefix

end

end Papers.arxiv_2504_01501
