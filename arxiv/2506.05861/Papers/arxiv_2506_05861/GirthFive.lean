module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystal Guo, Gordon F. Royle, "Cubic graphs
   with no eigenvalues in the interval (-2,0)", arXiv:2506.05861 (v1),
   https://arxiv.org/abs/2506.05861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05861.GirthFiveSubmatrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Girth-Five Classification Theorem (`arXiv:2506.05861v1`)

This module completes the girth-`5` classification of Krystal Guo and Gordon F. Royle, *"Cubic
graphs with no eigenvalues in the interval (-2,0)"* (`arXiv:2506.05861v1`, `girth5X.tex:1-492`):

1. **Lemma `notx9x11`** (`girth5X.tex:365-388`): eliminates configurations `X₉` and `X₁₁`
   (`not_girth5Config_x9_x11`), reducing every `5`-cycle thickening to `{X₁, X₅, X₆, X₇}`.
2. **Lemma `notx5x6`** (`girth5X.tex:238-262`): eliminates configurations `X₅` and `X₆`
   (`not_girth5Config_x5_x6`), establishing the `{X₁, X₇}` thickening dichotomy
   (`thickeningSubgraph_corona_iso_x1_or_x7`).
3. **Theorem `thm:girth5`** (`girth5X.tex:5-7, 392-408`): every finite connected cubic graph of
   girth `5` with no eigenvalues in `(-2, 0)` is isomorphic either to `SimpleGraph.petersenGraph`
   or to `SimpleGraph.dodecahedronGraph`
   (`nonempty_iso_petersenGraph_or_dodecahedronGraph_of_girth_five`).

## Main declarations

- `Papers.«arxiv-2506.05861».not_girth5Config_x9_x11`: Lemma `notx9x11`.
- `Papers.«arxiv-2506.05861».not_girth5Config_x5_x6`,
  `Papers.«arxiv-2506.05861».thickeningSubgraph_corona_iso_x1_or_x7`: Lemma `notx5x6` and `{X₁, X₇}`
  dichotomy.
- `Papers.«arxiv-2506.05861».nonempty_iso_petersenGraph_or_dodecahedronGraph_of_girth_five`:
  Theorem `thm:girth5`.

## Source correspondence

- `girth5X.tex` (`238-262`, `\label{notx5x6}`): `not_girth5Config_x5_x6`,
  `thickeningSubgraph_corona_iso_x1_or_x7`.
- `girth5X.tex` (`365-388`, `\label{notx9x11}`): `not_girth5Config_x9_x11`.
- `girth5X.tex` (`5-7`, `392-408`, `\label{thm:girth5}`):
  `nonempty_iso_petersenGraph_or_dodecahedronGraph_of_girth_five`.

-/

@[expose] public section

open scoped BigOperators Finset Matrix

namespace Papers.arxiv_2506_05861

/-! ### 1. Lemma `notx9x11`: Ruling Out `X₉` and `X₁₁` -/

section NotX9X11

private lemma coronaIndex_u {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {hreg : G.IsRegularOfDegree 3}
    {u : ZMod 5 → V} {hu_inj : Function.Injective u}
    {hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))}
    (a : Fin 10) (k : ZMod 5) (ha : a.val < 5) (hk : (a.val : ZMod 5) = k) :
    girth5CoronaIndex G hreg u hu_inj hu_adj a = u k :=
  (u_eq_girth5CoronaIndex G hreg u hu_inj hu_adj a k ha hk).symm

private lemma coronaIndex_v {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {hreg : G.IsRegularOfDegree 3}
    {u : ZMod 5 → V} {hu_inj : Function.Injective u}
    {hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))}
    (a : Fin 10) (k : ZMod 5) (ha : ¬ a.val < 5) (hk : ((a.val - 5 : ℕ) : ZMod 5) = k) :
    girth5CoronaIndex G hreg u hu_inj hu_adj a = girth5Pendant G hreg u hu_inj hu_adj k :=
  (girth5Pendant_eq_girth5CoronaIndex G hreg u hu_inj hu_adj a k ha hk).symm

private lemma x9Alt_corona_int (a b : Fin 7) (ha : a ≠ 6) (hb : b ≠ 6) :
    girth5CoronaModelMatrixInt (girth5ConfigConsec 9) (girth5ConfigStar 9)
      (![0, 4, 6, 7, 8, 9, 0] a) (![0, 4, 6, 7, 8, 9, 0] b) =
    ![![(3 : ℤ), 2, 1, 0, 0, 1, 1], ![2, 3, 0, 0, 1, 2, 1], ![1, 0, 3, 0, 0, 0, 0],
      ![0, 0, 0, 3, 1, 0, 0], ![0, 1, 0, 1, 3, 1, 2], ![1, 2, 0, 0, 1, 3, 2],
      ![1, 1, 0, 0, 2, 2, 3]] a b := by
  revert a b ha hb; decide

private lemma x9Alt_corona_eq (a b : Fin 7) (ha : a ≠ 6) (hb : b ≠ 6) :
    (girth5CoronaModelMatrixInt (girth5ConfigConsec 9) (girth5ConfigStar 9)
      (![0, 4, 6, 7, 8, 9, 0] a) (![0, 4, 6, 7, 8, 9, 0] b) : ℝ) =
    girth5X9AltSubmatrix a b := by
  rw [x9Alt_corona_int a b ha hb, girth5X9AltSubmatrix_apply]
  fin_cases a <;> fin_cases b <;> simp at ha hb <;> norm_num

private lemma x11_corona_int (a b : Fin 5) (ha : a ≠ 2) (hb : b ≠ 2) :
    girth5CoronaModelMatrixInt (girth5ConfigConsec 11) (girth5ConfigStar 11)
      (![4, 9, 0, 2, 7] a) (![4, 9, 0, 2, 7] b) =
    ![![(3 : ℤ), 2, 0, 1, 0], ![2, 3, 0, 0, 1], ![0, 0, 0, 0, 0],
      ![1, 0, 0, 3, 2], ![0, 1, 0, 2, 3]] a b := by
  revert a b ha hb; decide

private lemma x11_corona_eq (a b : Fin 5) (ha : a ≠ 2) (hb : b ≠ 2) :
    (girth5CoronaModelMatrixInt (girth5ConfigConsec 11) (girth5ConfigStar 11)
      (![4, 9, 0, 2, 7] a) (![4, 9, 0, 2, 7] b) : ℝ) =
    girth5X9X11Submatrix a b := by
  rw [x11_corona_int a b ha hb, girth5X9X11Submatrix_apply]
  fin_cases a <;> fin_cases b <;> simp at ha hb <;> norm_num

private lemma not_profile_x9 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) (hno : NoEigenvaluesInOpenNegTwoZero G)
    {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1)))
    (hc : girth5ConsecProfile G hreg u hu_inj hu_adj = girth5ConfigConsec 9)
    (hs : girth5StarProfile G hreg u hu_inj hu_adj = girth5ConfigStar 9) : False := by
  have hg4 : (4 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg5
  let v := girth5Pendant G hreg u hu_inj hu_adj
  let S := girth5CoronaVerts G hreg u hu_inj hu_adj
  have hv_inj : Function.Injective v :=
    thirdNeighbor_injective_of_five_le_egirth (g := 5) hreg (by decide) hg5 hu_inj hu_adj
  have huS : ∀ k, u k ∈ S := fun k ↦ (mem_girth5CoronaVerts G hreg u hu_inj hu_adj _).mpr
    (Or.inl ⟨k, rfl⟩)
  have hvS : ∀ k, v k ∈ S := fun k ↦ (mem_girth5CoronaVerts G hreg u hu_inj hu_adj _).mpr
    (Or.inr ⟨k, rfl⟩)
  obtain ⟨w23, hw23S, hw23_2, hw23_3⟩ := exists_common_neighbor_notMem_corona_of_consec_one
    hreg hg5 hu_inj hu_adj (i := 2) (by rw [hc]; rfl) (by rw [hs]; decide)
  obtain ⟨w34, hw34S, hw34_3, hw34_4⟩ := exists_common_neighbor_notMem_corona_of_consec_one
    hreg hg5 hu_inj hu_adj (i := 3) (by rw [hc]; rfl) (by rw [hs]; decide)
  obtain ⟨w30, hw30S, hw30_3, hw30_0⟩ := exists_star_common_neighbor_notMem_corona
    hreg hg5 hu_inj hu_adj (i := 3) (by rw [hs]; rfl)
  have hw34_ne_23 : w34 ≠ w23 := fun h ↦
    (girth5StarProfile_eq_zero_imp hreg hg5 hu_inj hu_adj (i := 2) (by rw [hs]; rfl)).2 w34
      ⟨h ▸ hw23_2, hw34_4⟩
  have hw30_ne_23 : w30 ≠ w23 := fun h ↦
    (girth5StarProfile_eq_zero_imp hreg hg5 hu_inj hu_adj (i := 0) (by rw [hs]; rfl)).2 w30
      ⟨hw30_0, h ▸ hw23_2⟩
  have hw_eq : w34 = w30 :=
    (existsUnique_thirdNeighbor_of_two_adj hreg
      (thirdNeighbor_adj hreg (by decide) hu_inj hu_adj 3).symm hw23_3
      (fun h ↦ hw23S (h.symm ▸ huS 3))).unique
      ⟨hw34_3, fun h ↦ hw34S (h ▸ huS 3), hw34_ne_23⟩
      ⟨hw30_3, fun h ↦ hw30S (h ▸ huS 3), hw30_ne_23⟩
  have hw0 : G.Adj (v 0) w34 := hw_eq.symm ▸ hw30_0
  have hnb_w : G.neighborFinset w34 = {v 0, v 3, v 4} :=
    neighborFinset_eq_of_three_adj hreg hw0.symm hw34_3.symm hw34_4.symm
      (hv_inj.ne (by decide : (0 : ZMod 5) ≠ 3))
      (hv_inj.ne (by decide : (0 : ZMod 5) ≠ 4))
      (hv_inj.ne (by decide : (3 : ZMod 5) ≠ 4))
  have hv_nadj : ∀ a b : ZMod 5, ¬ G.Adj (v a) (v b) := fun a b hadj ↦ by
    rcases adj_thirdNeighbor_five_imp hreg hg5 hu_inj hu_adj hadj with rfl | rfl
    · have hs2 : girth5ConfigStar 9 a = 2 :=
        hs ▸ (girth5StarProfile_eq_two_iff hreg hu_inj hu_adj a).mpr hadj
      exact ((by decide : ∀ x : ZMod 5, girth5ConfigStar 9 x ≠ 2) a) hs2
    · have hs2 : girth5ConfigStar 9 b = 2 :=
        hs ▸ (girth5StarProfile_eq_two_iff hreg hu_inj hu_adj b).mpr hadj.symm
      exact ((by decide : ∀ x : ZMod 5, girth5ConfigStar 9 x ≠ 2) b) hs2
  let ι := girth5CoronaIndex G hreg u hu_inj hu_adj
  have hι_u : ∀ a k, a.val < 5 → (a.val : ZMod 5) = k → ι a = u k := coronaIndex_u
  have hι_v : ∀ a k, ¬ a.val < 5 → ((a.val - 5 : ℕ) : ZMod 5) = k → ι a = v k := coronaIndex_v
  let T : Fin 7 → V := ![ι 0, ι 4, ι 6, ι 7, ι 8, ι 9, w34]
  have hw34_4' : G.Adj (v 4) w34 := by
    simpa [show (3 : ZMod 5) + 1 = 4 by decide] using hw34_4
  have hnot_1w : ¬ G.Adj (v 1) w34 := fun h ↦
    not_adj_of_neighborFinset_eq_triple hnb_w
      (hv_inj.ne (by decide : (1 : ZMod 5) ≠ 0))
      (hv_inj.ne (by decide : (1 : ZMod 5) ≠ 3))
      (hv_inj.ne (by decide : (1 : ZMod 5) ≠ 4)) h.symm
  have hnot_2w : ¬ G.Adj (v 2) w34 := fun h ↦
    not_adj_of_neighborFinset_eq_triple hnb_w
      (hv_inj.ne (by decide : (2 : ZMod 5) ≠ 0))
      (hv_inj.ne (by decide : (2 : ZMod 5) ≠ 3))
      (hv_inj.ne (by decide : (2 : ZMod 5) ≠ 4)) h.symm
  have hT_cor : ∀ k : Fin 7, k ≠ 6 → T k = ι (![0, 4, 6, 7, 8, 9, 0] k) := fun k hk ↦ by
    fin_cases k <;> simp at hk <;> rfl
  have hsub : (mMatrix G).submatrix T T = girth5X9AltSubmatrix := by
    refine submatrix_mMatrix_eq_of_lt hreg T girth5X9AltSubmatrix
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
      (fun i ↦ by fin_cases i <;> rfl) fun i j hij ↦ ?_
    by_cases hj6 : j = 6
    · subst hj6
      change mMatrix G (T i) w34 = girth5X9AltSubmatrix i 6
      rw [girth5X9AltSubmatrix_apply]
      fin_cases i <;> simp at hij
      · change mMatrix G (ι 0) w34 = 1
        rw [hι_u 0 0 (by decide) rfl,
          mMatrix_cycle_notMem_girth5Corona hreg hu_inj hu_adj 0 hw34S]
        dsimp only [v] at hw0; simp [hw0]
      · change mMatrix G (ι 4) w34 = 1
        rw [hι_u 4 4 (by decide) rfl,
          mMatrix_cycle_notMem_girth5Corona hreg hu_inj hu_adj 4 hw34S]
        dsimp only [v] at hw34_4'; simp [hw34_4']
      · change mMatrix G (ι 6) w34 = 0
        have hne1 : v 1 ≠ w34 := fun h ↦ hw34S (h ▸ hvS 1)
        rw [hι_v 6 1 (by decide) rfl, mMatrix_symm G,
          mMatrix_of_neighborFinset_eq_triple hne1.symm (fun h ↦ hnot_1w h.symm) hnb_w
            (hv_inj.ne (by decide : (0 : ZMod 5) ≠ 3))
            (hv_inj.ne (by decide : (0 : ZMod 5) ≠ 4))
            (hv_inj.ne (by decide : (3 : ZMod 5) ≠ 4))]
        simp [hv_nadj]
      · change mMatrix G (ι 7) w34 = 0
        have hne2 : v 2 ≠ w34 := fun h ↦ hw34S (h ▸ hvS 2)
        rw [hι_v 7 2 (by decide) rfl, mMatrix_symm G,
          mMatrix_of_neighborFinset_eq_triple hne2.symm (fun h ↦ hnot_2w h.symm) hnb_w
            (hv_inj.ne (by decide : (0 : ZMod 5) ≠ 3))
            (hv_inj.ne (by decide : (0 : ZMod 5) ≠ 4))
            (hv_inj.ne (by decide : (3 : ZMod 5) ≠ 4))]
        simp [hv_nadj]
      · change mMatrix G (ι 8) w34 = 2
        rw [hι_v 8 3 (by decide) rfl]
        exact mMatrix_adj_of_egirth G hg4 hw34_3
      · change mMatrix G (ι 9) w34 = 2
        rw [hι_v 9 4 (by decide) rfl]
        exact mMatrix_adj_of_egirth G hg4 hw34_4'
    · have hi6 : i ≠ 6 := fun h ↦ by
        subst h; exact absurd hij (Fin.not_lt.mpr (Fin.le_last j))
      rw [hT_cor i hi6, hT_cor j hj6,
        mMatrix_girth5Corona_entry hreg hg5 hu_inj hu_adj, hc, hs, x9Alt_corona_eq i j hi6 hj6]
  exact not_noEigenvaluesInOpenNegTwoZero_of_det_submatrix_neg G T
    (by rw [hsub, det_girth5X9AltSubmatrix]; norm_num) hno

private lemma not_profile_x11 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) (hno : NoEigenvaluesInOpenNegTwoZero G)
    {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1)))
    (hc : girth5ConsecProfile G hreg u hu_inj hu_adj = girth5ConfigConsec 11)
    (hs : girth5StarProfile G hreg u hu_inj hu_adj = girth5ConfigStar 11) : False := by
  have hg4 : (4 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg5
  let v := girth5Pendant G hreg u hu_inj hu_adj
  let S := girth5CoronaVerts G hreg u hu_inj hu_adj
  have huS : ∀ k, u k ∈ S := fun k ↦ (mem_girth5CoronaVerts G hreg u hu_inj hu_adj _).mpr
    (Or.inl ⟨k, rfl⟩)
  have hvS : ∀ k, v k ∈ S := fun k ↦ (mem_girth5CoronaVerts G hreg u hu_inj hu_adj _).mpr
    (Or.inr ⟨k, rfl⟩)
  obtain ⟨w01, hw01S, hw01_0, hw01_1⟩ := exists_common_neighbor_notMem_corona_of_consec_one
    hreg hg5 hu_inj hu_adj (i := 0) (by rw [hc]; rfl) (by rw [hs]; decide)
  obtain ⟨w04, hw04S, hw04_4, hw04_0⟩ := exists_common_neighbor_notMem_corona_of_consec_one
    hreg hg5 hu_inj hu_adj (i := 4) (by rw [hc]; rfl) (by rw [hs]; decide)
  obtain ⟨w12, hw12S, hw12_1, hw12_2⟩ := exists_common_neighbor_notMem_corona_of_consec_one
    hreg hg5 hu_inj hu_adj (i := 1) (by rw [hc]; rfl) (by rw [hs]; decide)
  obtain ⟨w24, hw24S, hw24_2, hw24_4⟩ := exists_star_common_neighbor_notMem_corona
    hreg hg5 hu_inj hu_adj (i := 2) (by rw [hs]; rfl)
  have hs0 := (girth5StarProfile_eq_zero_imp hreg hg5 hu_inj hu_adj (i := 0) (by rw [hs]; rfl)).2
  have hs4 := (girth5StarProfile_eq_zero_imp hreg hg5 hu_inj hu_adj (i := 4) (by rw [hs]; rfl)).2
  have hw04_ne_01 : w04 ≠ w01 := fun h ↦ hs4 w04 ⟨hw04_4, h ▸ hw01_1⟩
  have hw12_ne_01 : w12 ≠ w01 := fun h ↦ hs0 w12 ⟨h ▸ hw01_0, hw12_2⟩
  have hw24_ne_12 : w24 ≠ w12 := fun h ↦ hs4 w24 ⟨hw24_4, h ▸ hw12_1⟩
  have hnb_v2 : G.neighborFinset (v 2) = {u 2, w12, w24} :=
    neighborFinset_eq_of_three_adj hreg
      (thirdNeighbor_adj hreg (by decide) hu_inj hu_adj 2).symm hw12_2 hw24_2
      (fun h ↦ hw12S (h.symm ▸ huS 2)) (fun h ↦ hw24S (h.symm ▸ huS 2)) hw24_ne_12.symm
  have hu'_inj := outerFiveCycle_injective hreg hg5 hu_inj hu_adj 0 hw01S
  have hu'_adj := outerFiveCycle_adj hreg hu_inj hu_adj 0 hw01_0 hw01_1
  have hv'0 : girth5Pendant G hreg _ hu'_inj hu'_adj 0 = u 4 :=
    outerFiveCycle_pendant_zero hreg hg5 hu_inj hu_adj 0 hu'_inj hu'_adj
  have hv'2 : girth5Pendant G hreg _ hu'_inj hu'_adj 2 = w12 :=
    outerFiveCycle_pendant_two hreg hu_inj hu_adj 0 hu'_inj hu'_adj hw12_1
      (fun h ↦ hw12S (h ▸ huS 1)) hw12_ne_01
  have hv'4 : girth5Pendant G hreg _ hu'_inj hu'_adj 4 = w04 :=
    outerFiveCycle_pendant_four hreg hu_inj hu_adj 0 hu'_inj hu'_adj hw04_0
      hw04_ne_01 (fun h ↦ hw04S (h ▸ huS 0))
  have hnot_u4_w12 : ¬ G.Adj (u 4) w12 := fun hadj ↦ by
    have hm := (cycle5_neighborFinset_eq hreg hu_inj hu_adj 4) ▸ (G.mem_neighborFinset _ _).mpr hadj
    rcases Finset.mem_insert.mp hm with h | h
    · exact hw12S (h ▸ huS _)
    · rcases Finset.mem_insert.mp h with h | h
      exacts [hw12S (h ▸ huS _), hw12S (Finset.mem_singleton.mp h ▸ hvS _)]
  have hnot_w12_w04 : ¬ G.Adj w12 w04 := by
    rcases girth5StarProfile_eq_two_or_forall_not_adj hreg hg5 hno hu'_inj hu'_adj with hs2 | hfor
    · have hadj02 := (girth5StarProfile_eq_two_iff hreg hu'_inj hu'_adj 0).mp (congrFun hs2 0)
      rw [show (0 : ZMod 5) + 2 = 2 by decide, hv'0, hv'2] at hadj02
      exact (hnot_u4_w12 hadj02).elim
    · have h24 := hfor 2
      rwa [show (2 : ZMod 5) + 2 = 4 by decide, hv'2, hv'4] at h24
  have hnot_v2_w04 : ¬ G.Adj (v 2) w04 := fun h ↦ hs0 w04 ⟨hw04_0, h⟩
  have hnot_w04_w24 : ¬ G.Adj w04 w24 := fun h ↦
    not_adj_of_common_neighbor_of_four_le_egirth hg4 hw04_4.symm hw24_4 h.symm
  have hnot_u2_w04 : ¬ G.Adj (u 2) w04 := fun hadj ↦ by
    have hm := (cycle5_neighborFinset_eq hreg hu_inj hu_adj 2) ▸ (G.mem_neighborFinset _ _).mpr hadj
    rcases Finset.mem_insert.mp hm with h | h
    · exact hw04S (h ▸ huS _)
    · rcases Finset.mem_insert.mp h with h | h
      exacts [hw04S (h ▸ huS _), hw04S (Finset.mem_singleton.mp h ▸ hvS _)]
  let ι := girth5CoronaIndex G hreg u hu_inj hu_adj
  have hι_u : ∀ a k, a.val < 5 → (a.val : ZMod 5) = k → ι a = u k := coronaIndex_u
  have hι_v : ∀ a k, ¬ a.val < 5 → ((a.val - 5 : ℕ) : ZMod 5) = k → ι a = v k := coronaIndex_v
  let T : Fin 5 → V := ![ι 4, ι 9, w04, ι 2, ι 7]
  have hT_cor : ∀ k : Fin 5, k ≠ 2 → T k = ι (![4, 9, 0, 2, 7] k) := fun k hk ↦ by
    fin_cases k <;> simp at hk <;> rfl
  have hsub : (mMatrix G).submatrix T T = girth5X9X11Submatrix := by
    refine submatrix_mMatrix_eq_of_lt hreg T girth5X9X11Submatrix
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
      (fun i ↦ by fin_cases i <;> rfl) fun i j hij ↦ ?_
    by_cases h2 : i ≠ 2 ∧ j ≠ 2
    · rw [hT_cor i h2.1, hT_cor j h2.2,
        mMatrix_girth5Corona_entry hreg hg5 hu_inj hu_adj, hc, hs,
        x11_corona_eq i j h2.1 h2.2]
    · fin_cases i <;> fin_cases j <;> simp at hij h2
      · change mMatrix G (ι 4) w04 = 1
        rw [hι_u 4 4 (by decide) rfl,
          mMatrix_cycle_notMem_girth5Corona hreg hu_inj hu_adj 4 hw04S]
        simp [hw04_4]
      · change mMatrix G (ι 9) w04 = 2
        rw [hι_v 9 4 (by decide) rfl]
        exact mMatrix_adj_of_egirth G hg4 hw04_4
      · change mMatrix G w04 (ι 2) = 0
        rw [hι_u 2 2 (by decide) rfl, mMatrix_symm G,
          mMatrix_cycle_notMem_girth5Corona hreg hu_inj hu_adj 2 hw04S]
        dsimp only [v] at hnot_v2_w04; simp [hnot_v2_w04]
      · change mMatrix G w04 (ι 7) = 0
        have hne2 : v 2 ≠ w04 := fun h ↦ hw04S (h ▸ hvS 2)
        rw [hι_v 7 2 (by decide) rfl, mMatrix_symm G,
          mMatrix_of_neighborFinset_eq_triple hne2 hnot_v2_w04 hnb_v2
            (fun h ↦ hw12S (h.symm ▸ huS 2)) (fun h ↦ hw24S (h.symm ▸ huS 2)) hw24_ne_12.symm]
        have hn1 : ¬ G.Adj w04 (u 2) := fun h ↦ hnot_u2_w04 h.symm
        have hn2 : ¬ G.Adj w04 w12 := fun h ↦ hnot_w12_w04 h.symm
        simp [hn1, hn2, hnot_w04_w24]
  exact not_noEigenvaluesInOpenNegTwoZero_of_det_submatrix_neg G T
    (by rw [hsub, det_girth5X9X11Submatrix]; norm_num) hno

/-- Lemma `notx9x11` (`girth5X.tex:365-388`): configurations `X₉` and `X₁₁` cannot occur, reducing
every `5`-cycle thickening to `{X₁, X₅, X₆, X₇}`. -/
theorem not_girth5Config_x9_x11 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) (hno : NoEigenvaluesInOpenNegTwoZero G)
    {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) :
    ∃ (k : Fin 13) (a b : ZMod 5) (_ : a = 1 ∨ a = -1),
      k ∈ ({1, 5, 6, 7} : Finset (Fin 13)) ∧
      d5Consec (girth5ConsecProfile G hreg u hu_inj hu_adj) a b = girth5ConfigConsec k ∧
      d5Star (girth5StarProfile G hreg u hu_inj hu_adj) a b = girth5ConfigStar k := by
  obtain ⟨k, a, b, ha, hk6, hc, hs⟩ :=
    not_girth5Config_x0_x2_x3_x4_x8_x10_x12 hreg hg5 hno hu_inj hu_adj
  obtain ⟨hu'_inj, hu'_adj, _, _, hc', hs'⟩ := girth5_d5_reparam hreg u hu_inj hu_adj ha b
  have hk9 : k ≠ 9 := by
    intro hk; subst hk
    exact not_profile_x9 hreg hg5 hno hu'_inj hu'_adj (hc'.trans hc) (hs'.trans hs)
  have hk11 : k ≠ 11 := by
    intro hk; subst hk
    exact not_profile_x11 hreg hg5 hno hu'_inj hu'_adj (hc'.trans hc) (hs'.trans hs)
  have hk4 : k ∈ ({1, 5, 6, 7} : Finset (Fin 13)) :=
    (by decide : ∀ x : Fin 13, x ∈ ({1, 5, 6, 7, 9, 11} : Finset (Fin 13)) →
      x ≠ 9 → x ≠ 11 → x ∈ ({1, 5, 6, 7} : Finset (Fin 13))) k hk6 hk9 hk11
  exact ⟨k, a, b, ha, hk4, hc, hs⟩

private lemma starProfile_eq_zero_of_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) (hno : NoEigenvaluesInOpenNegTwoZero G)
    {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) {t : ZMod 5}
    (hnadj : ¬ G.Adj (girth5Pendant G hreg u hu_inj hu_adj t)
      (girth5Pendant G hreg u hu_inj hu_adj (t + 2))) :
    girth5StarProfile G hreg u hu_inj hu_adj = fun _ ↦ 0 := by
  obtain ⟨k, a, b, ha, hk4, _, hs⟩ := not_girth5Config_x9_x11 hreg hg5 hno hu_inj hu_adj
  have hk1 : k ≠ 1 := by
    rintro rfl
    have hst : girth5StarProfile G hreg u hu_inj hu_adj t = 2 := by
      rcases ha with rfl | rfl
      · have h := congrFun hs (t - b)
        rw [d5Star_def] at h
        simp only [↓reduceIte, sub_add_cancel, girth5ConfigStar_one] at h
        exact h
      · have hidx : -(b - 2 - t) - 2 + b = t := by ring
        have h := congrFun hs (b - 2 - t)
        rw [d5Star_def] at h
        simp only [show (-1 : ZMod 5) ≠ 1 by decide, ↓reduceIte, hidx, girth5ConfigStar_one] at h
        exact h
    exact hnadj ((girth5StarProfile_eq_two_iff hreg hu_inj hu_adj t).mp hst)
  have hs0 : girth5ConfigStar k = fun _ ↦ 0 :=
    (by decide : ∀ x : Fin 13, x ∈ ({1, 5, 6, 7} : Finset (Fin 13)) → x ≠ 1 →
      girth5ConfigStar x = fun _ ↦ 0) k hk4 hk1
  rw [hs0] at hs
  funext i
  rcases ha with rfl | rfl
  · have h := congrFun hs (i - b)
    rw [d5Star_def] at h
    simp only [↓reduceIte, sub_add_cancel] at h
    exact h
  · have hidx : -(b - 2 - i) - 2 + b = i := by ring
    have h := congrFun hs (b - 2 - i)
    rw [d5Star_def] at h
    simp only [show (-1 : ZMod 5) ≠ 1 by decide, ↓reduceIte, hidx] at h
    exact h

end NotX9X11

/-! ### 2. Lemma `notx5x6` and Main Theorem `thm:girth5` -/

section NotX5X6AndMain

private def x5x6RefC : ZMod 5 → Fin 2 := ![1, 0, 1, 0, 1]

private lemma x5x6_corona_eq_aux (c : ZMod 5 → Fin 2)
    (hc0 : c 0 = 1) (hc2 : c 2 = 1) (hc3 : c 3 = 0) (hc4 : c 4 = 1)
    {a b : Fin 10} (hab : ¬ (a = 6 ∧ b = 7)) (hba : ¬ (a = 7 ∧ b = 6)) :
    girth5CoronaModelMatrixInt c (fun _ ↦ 0) a b =
      girth5CoronaModelMatrixInt x5x6RefC (fun _ ↦ 0) a b := by
  rw [girth5CoronaModelMatrixInt_apply, girth5CoronaModelMatrixInt_apply]
  by_cases ha : a.val < 5 <;> by_cases hb : b.val < 5 <;> simp only [ha, hb, ↓reduceIte]
  generalize hi : ((a.val - 5 : ℕ) : ZMod 5) = i
  generalize hj : ((b.val - 5 : ℕ) : ZMod 5) = j
  split_ifs with hij hj1 hi1
  · rfl
  · have hi_ne : i ≠ 1 := fun hit ↦ by
      subst hit; subst hj1
      have ha6 : a = 6 := by
        fin_cases a <;> first | exact absurd ha (by decide) | rfl | exact absurd hi (by decide)
      have hb7 : b = 7 := by
        fin_cases b <;> first | exact absurd hb (by decide) | rfl | exact absurd hj (by decide)
      exact hab ⟨ha6, hb7⟩
    rcases (by decide : ∀ x : ZMod 5, x ≠ 1 → x = 0 ∨ x = 2 ∨ x = 3 ∨ x = 4) i hi_ne with
      rfl | rfl | rfl | rfl <;> simp [hc0, hc2, hc3, hc4, x5x6RefC]
  · have hj_ne : j ≠ 1 := fun hjt ↦ by
      subst hjt; subst hi1
      have hb6 : b = 6 := by
        fin_cases b <;> first | exact absurd hb (by decide) | rfl | exact absurd hj (by decide)
      have ha7 : a = 7 := by
        fin_cases a <;> first | exact absurd ha (by decide) | rfl | exact absurd hi (by decide)
      exact hba ⟨ha7, hb6⟩
    rcases (by decide : ∀ x : ZMod 5, x ≠ 1 → x = 0 ∨ x = 2 ∨ x = 3 ∨ x = 4) j hj_ne with
      rfl | rfl | rfl | rfl <;> simp [hc0, hc2, hc3, hc4, x5x6RefC]
  · rfl
  · rfl

private lemma x5x6Alt_corona_int (a b : Fin 6) (ha4 : a ≠ 4) (ha5 : a ≠ 5)
    (hb4 : b ≠ 4) (hb5 : b ≠ 5) :
    girth5CoronaModelMatrixInt x5x6RefC (fun _ ↦ 0)
      (![0, 4, 8, 9, 0, 0] a) (![0, 4, 8, 9, 0, 0] b) =
    ![![(3 : ℤ), 2, 0, 1, 1, 0], ![2, 3, 1, 2, 0, 0], ![0, 1, 3, 0, 1, 2],
      ![1, 2, 0, 3, 0, 0], ![1, 0, 1, 0, 3, 0], ![0, 0, 2, 0, 0, 3]] a b := by
  revert a b ha4 ha5 hb4 hb5; decide

private lemma x5x6Alt_corona_eq {c : ZMod 5 → Fin 2}
    (hc0 : c 0 = 1) (hc2 : c 2 = 1) (hc3 : c 3 = 0) (hc4 : c 4 = 1)
    (a b : Fin 6) (ha4 : a ≠ 4) (ha5 : a ≠ 5) (hb4 : b ≠ 4) (hb5 : b ≠ 5) :
    (girth5CoronaModelMatrixInt c (fun _ ↦ 0)
      (![0, 4, 8, 9, 0, 0] a) (![0, 4, 8, 9, 0, 0] b) : ℝ) =
      girth5X5X6AltSubmatrix a b := by
  have h1 : ![0, 4, 8, 9, 0, 0] a ≠ (6 : Fin 10) := by fin_cases a <;> decide
  have h2 : ![0, 4, 8, 9, 0, 0] b ≠ (6 : Fin 10) := by fin_cases b <;> decide
  rw [x5x6_corona_eq_aux c hc0 hc2 hc3 hc4 (fun h ↦ h1 h.1) (fun h ↦ h2 h.2),
    x5x6Alt_corona_int a b ha4 ha5 hb4 hb5, girth5X5X6AltSubmatrix_apply]
  fin_cases a <;> fin_cases b <;> simp at ha4 ha5 hb4 hb5 <;> norm_num

private lemma x5x6_corona_int (a b : Fin 5) :
    girth5CoronaModelMatrixInt x5x6RefC (fun _ ↦ 0)
      (![2, 3, 6, 8, 9] a) (![2, 3, 6, 8, 9] b) =
    ![![(3 : ℤ), 2, 1, 1, 0], ![2, 3, 0, 2, 1], ![1, 0, 3, 0, 0],
      ![1, 2, 0, 3, 0], ![0, 1, 0, 0, 3]] a b := by
  revert a b; decide

private lemma x5x6_corona_eq {c : ZMod 5 → Fin 2}
    (hc0 : c 0 = 1) (hc2 : c 2 = 1) (hc3 : c 3 = 0) (hc4 : c 4 = 1) (a b : Fin 5) :
    (girth5CoronaModelMatrixInt c (fun _ ↦ 0) (![2, 3, 6, 8, 9] a) (![2, 3, 6, 8, 9] b) : ℝ) =
      girth5X5X6Submatrix (![0, 1, 2, 3, 5] a) (![0, 1, 2, 3, 5] b) := by
  have h1 : ![2, 3, 6, 8, 9] b ≠ (7 : Fin 10) := by fin_cases b <;> decide
  have h2 : ![2, 3, 6, 8, 9] a ≠ (7 : Fin 10) := by fin_cases a <;> decide
  rw [x5x6_corona_eq_aux c hc0 hc2 hc3 hc4 (fun h ↦ h1 h.2) (fun h ↦ h2 h.1),
    x5x6_corona_int a b, girth5X5X6Submatrix_apply]
  fin_cases a <;> fin_cases b <;> norm_num

private lemma not_profile_x5_x6 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) (hno : NoEigenvaluesInOpenNegTwoZero G)
    {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1)))
    (hc0 : girth5ConsecProfile G hreg u hu_inj hu_adj 0 = 1)
    (hc2 : girth5ConsecProfile G hreg u hu_inj hu_adj 2 = 1)
    (hc3 : girth5ConsecProfile G hreg u hu_inj hu_adj 3 = 0)
    (hc4 : girth5ConsecProfile G hreg u hu_inj hu_adj 4 = 1)
    (hs : girth5StarProfile G hreg u hu_inj hu_adj = fun _ ↦ 0) : False := by
  have hg4 : (4 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg5
  let v := girth5Pendant G hreg u hu_inj hu_adj
  let S := girth5CoronaVerts G hreg u hu_inj hu_adj
  have hv_inj : Function.Injective v :=
    thirdNeighbor_injective_of_five_le_egirth (g := 5) hreg (by decide) hg5 hu_inj hu_adj
  have huS : ∀ k, u k ∈ S := fun k ↦ (mem_girth5CoronaVerts G hreg u hu_inj hu_adj _).mpr
    (Or.inl ⟨k, rfl⟩)
  have hvS : ∀ k, v k ∈ S := fun k ↦ (mem_girth5CoronaVerts G hreg u hu_inj hu_adj _).mpr
    (Or.inr ⟨k, rfl⟩)
  have hnot_u_ext : ∀ (k : ZMod 5) {w : V}, w ∉ S → ¬ G.Adj (u k) w := fun k w hw hadj ↦ by
    have hm := (cycle5_neighborFinset_eq hreg hu_inj hu_adj k) ▸ (G.mem_neighborFinset _ _).mpr hadj
    rcases Finset.mem_insert.mp hm with h | h
    · exact hw (h ▸ huS _)
    · rcases Finset.mem_insert.mp h with h | h
      exacts [hw (h ▸ huS _), hw (Finset.mem_singleton.mp h ▸ hvS _)]
  have hs_ncom : ∀ i z, ¬ (G.Adj (v i) z ∧ G.Adj (v (i + 2)) z) := fun i ↦
    (girth5StarProfile_eq_zero_imp hreg hg5 hu_inj hu_adj (congrFun hs i)).2
  have hv_nadj : ∀ a b : ZMod 5, ¬ G.Adj (v a) (v b) := fun a b hadj ↦ by
    rcases adj_thirdNeighbor_five_imp hreg hg5 hu_inj hu_adj hadj with rfl | rfl
    · exact (girth5StarProfile_eq_zero_imp hreg hg5 hu_inj hu_adj (congrFun hs a)).1 hadj
    · exact (girth5StarProfile_eq_zero_imp hreg hg5 hu_inj hu_adj (congrFun hs b)).1 hadj.symm
  obtain ⟨w01, hw01S, hw01_0, hw01_1⟩ := exists_common_neighbor_notMem_corona_of_consec_one
    hreg hg5 hu_inj hu_adj hc0 (by simp [hs])
  obtain ⟨w04, hw04S, hw04_4, hw04_0⟩ := exists_common_neighbor_notMem_corona_of_consec_one
    hreg hg5 hu_inj hu_adj hc4 (by simp [hs])
  obtain ⟨w23, hw23S, hw23_2, hw23_3⟩ := exists_common_neighbor_notMem_corona_of_consec_one
    hreg hg5 hu_inj hu_adj hc2 (by simp [hs])
  have hw01_1' : G.Adj (v 1) w01 := by
    simpa [show (0 : ZMod 5) + 1 = 1 by decide] using hw01_1
  have hw04_0' : G.Adj (v 0) w04 := by
    simpa [show (4 : ZMod 5) + 1 = 0 by decide] using hw04_0
  have hw23_3' : G.Adj (v 3) w23 := by
    simpa [show (2 : ZMod 5) + 1 = 3 by decide] using hw23_3
  have hn_v2_01 : ¬ G.Adj (v 2) w01 := fun h ↦ hs_ncom 0 w01 ⟨hw01_0, h⟩
  have hn_v3_01 : ¬ G.Adj (v 3) w01 := fun h ↦ hs_ncom 1 w01 ⟨hw01_1', h⟩
  have hn_v4_01 : ¬ G.Adj (v 4) w01 := fun h ↦ hs_ncom 4 w01 ⟨h, hw01_1'⟩
  have hn_v1_04 : ¬ G.Adj (v 1) w04 := fun h ↦ hs_ncom 4 w04 ⟨hw04_4, h⟩
  have hn_v2_04 : ¬ G.Adj (v 2) w04 := fun h ↦ hs_ncom 0 w04 ⟨hw04_0', h⟩
  have hn_v3_04 : ¬ G.Adj (v 3) w04 := fun h ↦ hs_ncom 3 w04 ⟨h, hw04_0'⟩
  have hn_v0_23 : ¬ G.Adj (v 0) w23 := fun h ↦ hs_ncom 0 w23 ⟨h, hw23_2⟩
  have hn_v1_23 : ¬ G.Adj (v 1) w23 := fun h ↦ hs_ncom 1 w23 ⟨h, hw23_3'⟩
  have hn_v4_23 : ¬ G.Adj (v 4) w23 := fun h ↦ hs_ncom 2 w23 ⟨hw23_2, h⟩
  have hw04_ne_01 : w04 ≠ w01 := fun h ↦ hn_v1_04 (h ▸ hw01_1')
  have hw23_ne_01 : w23 ≠ w01 := fun h ↦ hn_v2_01 (h ▸ hw23_2)
  obtain ⟨q1, hq1_adj, hq1_u1, hq1_01⟩ := (existsUnique_thirdNeighbor_of_two_adj hreg
    (thirdNeighbor_adj hreg (by decide) hu_inj hu_adj 1).symm hw01_1'
    (fun h ↦ hw01S (h.symm ▸ huS 1))).exists
  obtain ⟨q4, hq4_adj, hq4_u4, hq4_04⟩ := (existsUnique_thirdNeighbor_of_two_adj hreg
    (thirdNeighbor_adj hreg (by decide) hu_inj hu_adj 4).symm hw04_4
    (fun h ↦ hw04S (h.symm ▸ huS 4))).exists
  obtain ⟨y01, hy01_adj, hy01_v0, hy01_v1⟩ := (existsUnique_thirdNeighbor_of_two_adj hreg
    hw01_0.symm hw01_1'.symm (hv_inj.ne (by decide : (0 : ZMod 5) ≠ 1))).exists
  obtain ⟨y04, hy04_adj, hy04_v4, hy04_v0⟩ := (existsUnique_thirdNeighbor_of_two_adj hreg
    hw04_4.symm hw04_0'.symm (hv_inj.ne (by decide : (4 : ZMod 5) ≠ 0))).exists
  obtain ⟨y23, hy23_adj, hy23_v2, hy23_v3⟩ := (existsUnique_thirdNeighbor_of_two_adj hreg
    hw23_2.symm hw23_3'.symm (hv_inj.ne (by decide : (2 : ZMod 5) ≠ 3))).exists
  have hnb_v1 : G.neighborFinset (v 1) = {u 1, w01, q1} :=
    neighborFinset_eq_of_three_adj hreg
      (thirdNeighbor_adj hreg (by decide) hu_inj hu_adj 1).symm hw01_1' hq1_adj
      (fun h ↦ hw01S (h.symm ▸ huS 1)) hq1_u1.symm hq1_01.symm
  have hnb_v4 : G.neighborFinset (v 4) = {u 4, w04, q4} :=
    neighborFinset_eq_of_three_adj hreg
      (thirdNeighbor_adj hreg (by decide) hu_inj hu_adj 4).symm hw04_4 hq4_adj
      (fun h ↦ hw04S (h.symm ▸ huS 4)) hq4_u4.symm hq4_04.symm
  have hnb_w01 : G.neighborFinset w01 = {v 0, v 1, y01} :=
    neighborFinset_eq_of_three_adj hreg hw01_0.symm hw01_1'.symm hy01_adj
      (hv_inj.ne (by decide : (0 : ZMod 5) ≠ 1)) hy01_v0.symm hy01_v1.symm
  have hnb_w04 : G.neighborFinset w04 = {v 4, v 0, y04} :=
    neighborFinset_eq_of_three_adj hreg hw04_4.symm hw04_0'.symm hy04_adj
      (hv_inj.ne (by decide : (4 : ZMod 5) ≠ 0)) hy04_v4.symm hy04_v0.symm
  have hnb_w23 : G.neighborFinset w23 = {v 2, v 3, y23} :=
    neighborFinset_eq_of_three_adj hreg hw23_2.symm hw23_3'.symm hy23_adj
      (hv_inj.ne (by decide : (2 : ZMod 5) ≠ 3)) hy23_v2.symm hy23_v3.symm
  have hu1_inj := outerFiveCycle_injective hreg hg5 hu_inj hu_adj 0 hw01S
  have hu1_adj := outerFiveCycle_adj hreg hu_inj hu_adj 0 hw01_0 hw01_1'
  have hv1_1 := outerFiveCycle_pendant_one hreg hg5 hu_inj hu_adj 0 hu1_inj hu1_adj
  have hv1_2 := outerFiveCycle_pendant_two hreg hu_inj hu_adj 0 hu1_inj hu1_adj hq1_adj hq1_u1
    hq1_01
  have hv1_4 := outerFiveCycle_pendant_four hreg hu_inj hu_adj 0 hu1_inj hu1_adj hw04_0'
    hw04_ne_01 (fun h ↦ hw04S (h ▸ huS 0))
  have hs_C1 : girth5StarProfile G hreg _ hu1_inj hu1_adj = fun _ ↦ 0 :=
    starProfile_eq_zero_of_not_adj hreg hg5 hno hu1_inj hu1_adj (t := 4)
      (by rw [show (4 : ZMod 5) + 2 = 1 by decide, hv1_4, hv1_1]
          exact fun h ↦ hnot_u_ext 2 hw04S h.symm)
  have hnot_q1_w04 : ¬ G.Adj q1 w04 := by
    have h := (girth5StarProfile_eq_zero_imp hreg hg5 hu1_inj hu1_adj (congrFun hs_C1 2)).1
    rwa [show (2 : ZMod 5) + 2 = 4 by decide, hv1_2, hv1_4] at h
  have hu2_inj := outerFiveCycle_injective hreg hg5 hu_inj hu_adj 4 hw04S
  have hu2_adj := outerFiveCycle_adj hreg hu_inj hu_adj 4 hw04_4 hw04_0'
  have hv2_0 := outerFiveCycle_pendant_zero hreg hg5 hu_inj hu_adj 4 hu2_inj hu2_adj
  have hv2_2 := outerFiveCycle_pendant_two hreg hu_inj hu_adj 4 hu2_inj hu2_adj hw01_0
    (fun h ↦ hw01S (h ▸ huS _)) hw04_ne_01.symm
  have hv2_3 := outerFiveCycle_pendant_three hreg hu_inj hu_adj 4 hu2_inj hu2_adj hy04_adj
    hy04_v0 hy04_v4
  have hv2_4 := outerFiveCycle_pendant_four hreg hu_inj hu_adj 4 hu2_inj hu2_adj hq4_adj hq4_04
    hq4_u4
  have hs_C2 : girth5StarProfile G hreg _ hu2_inj hu2_adj = fun _ ↦ 0 :=
    starProfile_eq_zero_of_not_adj hreg hg5 hno hu2_inj hu2_adj (t := 0)
      (by rw [show (0 : ZMod 5) + 2 = 2 by decide, hv2_0, hv2_2]
          exact hnot_u_ext _ hw01S)
  have hnot_w01_q4 : ¬ G.Adj w01 q4 := by
    have h := (girth5StarProfile_eq_zero_imp hreg hg5 hu2_inj hu2_adj (congrFun hs_C2 2)).1
    rwa [show (2 : ZMod 5) + 2 = 4 by decide, hv2_2, hv2_4] at h
  have hnot_v3_y04 : ¬ G.Adj (v 3) y04 := fun hadj ↦ by
    have h := (girth5StarProfile_eq_zero_imp hreg hg5 hu2_inj hu2_adj (congrFun hs_C2 3)).2 (v 3)
    rw [show (3 : ZMod 5) + 2 = 0 by decide, hv2_3, hv2_0,
      show (4 : ZMod 5) - 1 = 3 by decide] at h
    exact h ⟨hadj.symm, thirdNeighbor_adj hreg (by decide) hu_inj hu_adj 3⟩
  have hnot_w01_w04 : ¬ G.Adj w01 w04 := fun h ↦
    not_adj_of_common_neighbor_of_four_le_egirth hg4 hw01_0.symm hw04_0' h.symm
  let ι := girth5CoronaIndex G hreg u hu_inj hu_adj
  have hι_u : ∀ a k, a.val < 5 → (a.val : ZMod 5) = k → ι a = u k := coronaIndex_u
  have hι_v : ∀ a k, ¬ a.val < 5 → ((a.val - 5 : ℕ) : ZMod 5) = k → ι a = v k := coronaIndex_v
  by_cases h3_y01 : G.Adj (v 3) y01
  · obtain ⟨q3, hq3_adj, hq3_u3, hq3_23⟩ := (existsUnique_thirdNeighbor_of_two_adj hreg
      (thirdNeighbor_adj hreg (by decide) hu_inj hu_adj 3).symm hw23_3'
      (fun h ↦ hw23S (h.symm ▸ huS 3))).exists
    have hu3_inj := outerFiveCycle_injective hreg hg5 hu_inj hu_adj 2 hw23S
    have hu3_adj := outerFiveCycle_adj hreg hu_inj hu_adj 2 hw23_2 hw23_3'
    have hv3_0 := outerFiveCycle_pendant_zero hreg hg5 hu_inj hu_adj 2 hu3_inj hu3_adj
    have hv3_1 := outerFiveCycle_pendant_one hreg hg5 hu_inj hu_adj 2 hu3_inj hu3_adj
    have hv3_2 := outerFiveCycle_pendant_two hreg hu_inj hu_adj 2 hu3_inj hu3_adj hq3_adj hq3_u3
      hq3_23
    have hv3_3 := outerFiveCycle_pendant_three hreg hu_inj hu_adj 2 hu3_inj hu3_adj hy23_adj
      hy23_v3 hy23_v2
    have hnot_u1_q3 : ¬ G.Adj (u 1) q3 := fun hadj ↦ by
      have hm := (cycle5_neighborFinset_eq hreg hu_inj hu_adj 1) ▸ (G.mem_neighborFinset _ _).mpr
        hadj
      rcases Finset.mem_insert.mp hm with rfl | h
      · exact absurd ((cycle_adj_thirdNeighbor_iff_of_five_le_egirth (g := 5) hreg (by decide) hg5
          hu_inj hu_adj 3 (1 - 1)).mp hq3_adj.symm) (by decide)
      · rcases Finset.mem_insert.mp h with rfl | h
        · exact absurd ((cycle_adj_thirdNeighbor_iff_of_five_le_egirth (g := 5) hreg (by decide)
            hg5 hu_inj hu_adj 3 (1 + 1)).mp hq3_adj.symm) (by decide)
        · have hq3 := Finset.mem_singleton.mp h
          rw [hq3] at hq3_adj
          exact hv_nadj 3 1 hq3_adj
    have hs_C3 : girth5StarProfile G hreg _ hu3_inj hu3_adj = fun _ ↦ 0 :=
      starProfile_eq_zero_of_not_adj hreg hg5 hno hu3_inj hu3_adj (t := 0)
        (by rw [show (0 : ZMod 5) + 2 = 2 by decide, hv3_0, hv3_2,
              show (2 : ZMod 5) - 1 = 1 by decide]
            exact hnot_u1_q3)
    have hnot_w01_w23 : ¬ G.Adj w01 w23 := fun hadj ↦ by
      have heq : w01 = y23 := (existsUnique_thirdNeighbor_of_two_adj hreg hw23_2.symm hw23_3'.symm
        (hv_inj.ne (by decide : (2 : ZMod 5) ≠ 3))).unique
        ⟨hadj.symm, fun h ↦ hw01S (h ▸ hvS 2), fun h ↦ hw01S (h ▸ hvS 3)⟩
        ⟨hy23_adj, hy23_v2, hy23_v3⟩
      have h := (girth5StarProfile_eq_zero_imp hreg hg5 hu3_inj hu3_adj (congrFun hs_C3 3)).2 (v 1)
      rw [show (3 : ZMod 5) + 2 = 0 by decide, hv3_3, hv3_0,
        show (2 : ZMod 5) - 1 = 1 by decide, ← heq] at h
      exact h ⟨hw01_1'.symm, thirdNeighbor_adj hreg (by decide) hu_inj hu_adj 1⟩
    have hnot_v4_y23 : ¬ G.Adj (v 4) y23 := fun hadj ↦ by
      have h := (girth5StarProfile_eq_zero_imp hreg hg5 hu3_inj hu3_adj (congrFun hs_C3 1)).2 (v 4)
      rw [show (1 : ZMod 5) + 2 = 3 by decide, hv3_1, hv3_3,
        show (2 : ZMod 5) + 2 = 4 by decide] at h
      exact h ⟨thirdNeighbor_adj hreg (by decide) hu_inj hu_adj 4, hadj.symm⟩
    have hnot_y01_w23 : ¬ G.Adj y01 w23 := fun hadj ↦
      not_adj_of_common_neighbor_of_four_le_egirth hg4 h3_y01 hadj hw23_3'.symm
    let T6 : Fin 6 → V := ![ι 0, ι 4, ι 8, ι 9, w01, w23]
    have hT6_cor : ∀ k : Fin 6, k ≠ 4 → k ≠ 5 → T6 k = ι (![0, 4, 8, 9, 0, 0] k) := by
      intro k hk4 hk5; fin_cases k <;> simp at hk4 hk5 <;> rfl
    have hsub6 : (mMatrix G).submatrix T6 T6 = girth5X5X6AltSubmatrix := by
      refine submatrix_mMatrix_eq_of_lt hreg T6 girth5X5X6AltSubmatrix
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
        (fun i ↦ by fin_cases i <;> rfl) fun i j hij ↦ ?_
      by_cases hj4 : j.val < 4
      · have hij_val : i.val < j.val := hij
        have hi4 : i ≠ 4 := fun h ↦ by have : i.val = 4 := congrArg Fin.val h; omega
        have hi5 : i ≠ 5 := fun h ↦ by have : i.val = 5 := congrArg Fin.val h; omega
        have hj4' : j ≠ 4 := fun h ↦ by have : j.val = 4 := congrArg Fin.val h; omega
        have hj5' : j ≠ 5 := fun h ↦ by have : j.val = 5 := congrArg Fin.val h; omega
        rw [hT6_cor i hi4 hi5, hT6_cor j hj4' hj5',
          mMatrix_girth5Corona_entry hreg hg5 hu_inj hu_adj, hs,
          x5x6Alt_corona_eq hc0 hc2 hc3 hc4 i j hi4 hi5 hj4' hj5']
      · rw [girth5X5X6AltSubmatrix_apply]
        rcases (by omega : j = 4 ∨ j = 5) with rfl | rfl
        · fin_cases i <;> simp at hij
          · change mMatrix G (ι 0) w01 = 1
            rw [hι_u 0 0 (by decide) rfl,
              mMatrix_cycle_notMem_girth5Corona hreg hu_inj hu_adj 0 hw01S]
            simp [hw01_0]
          · change mMatrix G (ι 4) w01 = 0
            rw [hι_u 4 4 (by decide) rfl,
              mMatrix_cycle_notMem_girth5Corona hreg hu_inj hu_adj 4 hw01S]
            dsimp only [v] at hn_v4_01; simp [hn_v4_01]
          · change mMatrix G (ι 8) w01 = 1
            have hne3 : v 3 ≠ w01 := fun h ↦ hw01S (h ▸ hvS 3)
            rw [hι_v 8 3 (by decide) rfl]
            exact mMatrix_eq_one_of_common_neighbor hg5 hne3 hn_v3_01 h3_y01 hy01_adj
          · change mMatrix G (ι 9) w01 = 0
            have hne4 : v 4 ≠ w01 := fun h ↦ hw01S (h ▸ hvS 4)
            rw [hι_v 9 4 (by decide) rfl,
              mMatrix_of_neighborFinset_eq_triple hne4 hn_v4_01 hnb_v4
                (fun h ↦ hw04S (h.symm ▸ huS 4)) hq4_u4.symm hq4_04.symm]
            have hn1 : ¬ G.Adj w01 (u 4) := fun h ↦ hnot_u_ext 4 hw01S h.symm
            simp [hn1, hnot_w01_w04, hnot_w01_q4]
        · fin_cases i <;> simp at hij
          · change mMatrix G (ι 0) w23 = 0
            rw [hι_u 0 0 (by decide) rfl,
              mMatrix_cycle_notMem_girth5Corona hreg hu_inj hu_adj 0 hw23S]
            dsimp only [v] at hn_v0_23; simp [hn_v0_23]
          · change mMatrix G (ι 4) w23 = 0
            rw [hι_u 4 4 (by decide) rfl,
              mMatrix_cycle_notMem_girth5Corona hreg hu_inj hu_adj 4 hw23S]
            dsimp only [v] at hn_v4_23; simp [hn_v4_23]
          · change mMatrix G (ι 8) w23 = 2
            rw [hι_v 8 3 (by decide) rfl]
            exact mMatrix_adj_of_egirth G hg4 hw23_3'
          · change mMatrix G (ι 9) w23 = 0
            have hne4 : v 4 ≠ w23 := fun h ↦ hw23S (h ▸ hvS 4)
            rw [hι_v 9 4 (by decide) rfl,
              mMatrix_symm G, mMatrix_of_neighborFinset_eq_triple hne4.symm
                (fun h ↦ hn_v4_23 h.symm) hnb_w23
                (hv_inj.ne (by decide : (2 : ZMod 5) ≠ 3)) hy23_v2.symm hy23_v3.symm]
            simp [hv_nadj, hnot_v4_y23]
          · change mMatrix G w01 w23 = 0
            rw [mMatrix_of_neighborFinset_eq_triple hw23_ne_01.symm hnot_w01_w23 hnb_w01
              (hv_inj.ne (by decide : (0 : ZMod 5) ≠ 1)) hy01_v0.symm hy01_v1.symm]
            have hn0 : ¬ G.Adj w23 (v 0) := fun h ↦ hn_v0_23 h.symm
            have hn1 : ¬ G.Adj w23 (v 1) := fun h ↦ hn_v1_23 h.symm
            have hny : ¬ G.Adj w23 y01 := fun h ↦ hnot_y01_w23 h.symm
            simp [hn0, hn1, hny]
    exact not_noEigenvaluesInOpenNegTwoZero_of_det_submatrix_neg G T6
      (by rw [hsub6, det_girth5X5X6AltSubmatrix]; norm_num) hno
  · let T7 : Fin 7 → V := ![ι 2, ι 3, ι 6, ι 8, w01, ι 9, w04]
    let to5 : Fin 7 → Fin 5 := ![0, 1, 2, 3, 0, 4, 0]
    have hT7_cor : ∀ k : Fin 7, k ≠ 4 → k ≠ 6 →
        T7 k = ι (![2, 3, 6, 8, 9] (to5 k)) := fun k hk4 hk6 ↦ by
      fin_cases k <;> simp at hk4 hk6 <;> rfl
    have hmap7 : ∀ k : Fin 7, k ≠ 4 → k ≠ 6 → ![0, 1, 2, 3, 5] (to5 k) = k := fun k hk4 hk6 ↦ by
      fin_cases k <;> simp at hk4 hk6 <;> rfl
    have hsub7 : (mMatrix G).submatrix T7 T7 = girth5X5X6Submatrix := by
      refine submatrix_mMatrix_eq_of_lt hreg T7 girth5X5X6Submatrix
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
        (fun i ↦ by fin_cases i <;> rfl) fun i j hij ↦ ?_
      by_cases h46 : i ≠ 4 ∧ i ≠ 6 ∧ j ≠ 4 ∧ j ≠ 6
      · rw [hT7_cor i h46.1 h46.2.1, hT7_cor j h46.2.2.1 h46.2.2.2,
          mMatrix_girth5Corona_entry hreg hg5 hu_inj hu_adj, hs,
          x5x6_corona_eq hc0 hc2 hc3 hc4 (to5 i) (to5 j),
          hmap7 i h46.1 h46.2.1, hmap7 j h46.2.2.1 h46.2.2.2]
      · rw [girth5X5X6Submatrix_apply]
        fin_cases i <;> fin_cases j <;> simp at hij h46
        · change mMatrix G (ι 2) w01 = 0
          rw [hι_u 2 2 (by decide) rfl,
            mMatrix_cycle_notMem_girth5Corona hreg hu_inj hu_adj 2 hw01S]
          dsimp only [v] at hn_v2_01; simp [hn_v2_01]
        · change mMatrix G (ι 2) w04 = 0
          rw [hι_u 2 2 (by decide) rfl,
            mMatrix_cycle_notMem_girth5Corona hreg hu_inj hu_adj 2 hw04S]
          dsimp only [v] at hn_v2_04; simp [hn_v2_04]
        · change mMatrix G (ι 3) w01 = 0
          rw [hι_u 3 3 (by decide) rfl,
            mMatrix_cycle_notMem_girth5Corona hreg hu_inj hu_adj 3 hw01S]
          dsimp only [v] at hn_v3_01; simp [hn_v3_01]
        · change mMatrix G (ι 3) w04 = 0
          rw [hι_u 3 3 (by decide) rfl,
            mMatrix_cycle_notMem_girth5Corona hreg hu_inj hu_adj 3 hw04S]
          dsimp only [v] at hn_v3_04; simp [hn_v3_04]
        · change mMatrix G (ι 6) w01 = 2
          rw [hι_v 6 1 (by decide) rfl]
          exact mMatrix_adj_of_egirth G hg4 hw01_1'
        · change mMatrix G (ι 6) w04 = 0
          have hne1 : v 1 ≠ w04 := fun h ↦ hw04S (h ▸ hvS 1)
          rw [hι_v 6 1 (by decide) rfl,
            mMatrix_of_neighborFinset_eq_triple hne1 hn_v1_04 hnb_v1
              (fun h ↦ hw01S (h.symm ▸ huS 1)) hq1_u1.symm hq1_01.symm]
          have hn1 : ¬ G.Adj w04 (u 1) := fun h ↦ hnot_u_ext 1 hw04S h.symm
          have hn2 : ¬ G.Adj w04 w01 := fun h ↦ hnot_w01_w04 h.symm
          have hn3 : ¬ G.Adj w04 q1 := fun h ↦ hnot_q1_w04 h.symm
          simp [hn1, hn2, hn3]
        · change mMatrix G (ι 8) w01 = 0
          have hne3 : v 3 ≠ w01 := fun h ↦ hw01S (h ▸ hvS 3)
          rw [hι_v 8 3 (by decide) rfl, mMatrix_symm G,
            mMatrix_of_neighborFinset_eq_triple hne3.symm (fun h ↦ hn_v3_01 h.symm) hnb_w01
              (hv_inj.ne (by decide : (0 : ZMod 5) ≠ 1)) hy01_v0.symm hy01_v1.symm]
          simp [hv_nadj, h3_y01]
        · change mMatrix G (ι 8) w04 = 0
          have hne3 : v 3 ≠ w04 := fun h ↦ hw04S (h ▸ hvS 3)
          rw [hι_v 8 3 (by decide) rfl, mMatrix_symm G,
            mMatrix_of_neighborFinset_eq_triple hne3.symm (fun h ↦ hn_v3_04 h.symm) hnb_w04
              (hv_inj.ne (by decide : (4 : ZMod 5) ≠ 0)) hy04_v4.symm hy04_v0.symm]
          simp [hv_nadj, hnot_v3_y04]
        · change mMatrix G w01 (ι 9) = 0
          have hne4 : v 4 ≠ w01 := fun h ↦ hw01S (h ▸ hvS 4)
          rw [hι_v 9 4 (by decide) rfl, mMatrix_symm G,
            mMatrix_of_neighborFinset_eq_triple hne4 hn_v4_01 hnb_v4
              (fun h ↦ hw04S (h.symm ▸ huS 4)) hq4_u4.symm hq4_04.symm]
          have hn1 : ¬ G.Adj w01 (u 4) := fun h ↦ hnot_u_ext 4 hw01S h.symm
          simp [hn1, hnot_w01_w04, hnot_w01_q4]
        · change mMatrix G w01 w04 = 1
          exact mMatrix_eq_one_of_common_neighbor hg5 hw04_ne_01.symm hnot_w01_w04
            hw01_0.symm hw04_0'.symm
        · change mMatrix G (ι 9) w04 = 2
          rw [hι_v 9 4 (by decide) rfl]
          exact mMatrix_adj_of_egirth G hg4 hw04_4
    exact not_noEigenvaluesInOpenNegTwoZero_of_det_submatrix_neg G T7
      (by rw [hsub7, det_girth5X5X6Submatrix]; norm_num) hno

/-- Lemma `notx5x6` (`girth5X.tex:238-262`): configurations `X₅` and `X₆` cannot occur, so every
`5`-cycle in `G` has profile `X₁` (`c = 1, s = 2`) or `X₇` (`c = 1, s = 0`). -/
theorem not_girth5Config_x5_x6 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) (hno : NoEigenvaluesInOpenNegTwoZero G)
    {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) :
    (girth5ConsecProfile G hreg u hu_inj hu_adj = (fun _ ↦ 1) ∧
      girth5StarProfile G hreg u hu_inj hu_adj = (fun _ ↦ 2)) ∨
    (girth5ConsecProfile G hreg u hu_inj hu_adj = (fun _ ↦ 1) ∧
      girth5StarProfile G hreg u hu_inj hu_adj = (fun _ ↦ 0)) := by
  obtain ⟨k, a, b, ha, hk4, hc, hs⟩ := not_girth5Config_x9_x11 hreg hg5 hno hu_inj hu_adj
  obtain ⟨hu'_inj, hu'_adj, _, _, hc', hs'⟩ := girth5_d5_reparam hreg u hu_inj hu_adj ha b
  have hk5 : k ≠ 5 := by
    intro hk; subst hk
    exact not_profile_x5_x6 hreg hg5 hno hu'_inj hu'_adj
      (by rw [hc'.trans hc]; decide) (by rw [hc'.trans hc]; decide)
      (by rw [hc'.trans hc]; decide) (by rw [hc'.trans hc]; decide) (hs'.trans hs)
  have hk6 : k ≠ 6 := by
    intro hk; subst hk
    exact not_profile_x5_x6 hreg hg5 hno hu'_inj hu'_adj
      (by rw [hc'.trans hc]; decide) (by rw [hc'.trans hc]; decide)
      (by rw [hc'.trans hc]; decide) (by rw [hc'.trans hc]; decide) (hs'.trans hs)
  have hk17 : k = 1 ∨ k = 7 :=
    (by decide : ∀ x : Fin 13, x ∈ ({1, 5, 6, 7} : Finset (Fin 13)) →
      x ≠ 5 → x ≠ 6 → x = 1 ∨ x = 7) k hk4 hk5 hk6
  have hbij_c : ∀ f : ZMod 5 → Fin 2, d5Consec f a b = (fun _ ↦ 1) → f = (fun _ ↦ 1) := by
    intro f hf; funext i
    rcases ha with rfl | rfl
    · have h := congrFun hf (i - b)
      rw [d5Consec_def] at h
      simp only [↓reduceIte, sub_add_cancel] at h
      exact h
    · have hidx : -(b - 1 - i) - 1 + b = i := by ring
      have h := congrFun hf (b - 1 - i)
      rw [d5Consec_def] at h
      simp only [show (-1 : ZMod 5) ≠ 1 by decide, ↓reduceIte, hidx] at h
      exact h
  have hbij_s : ∀ (f : ZMod 5 → Fin 3) (v0 : Fin 3),
      d5Star f a b = (fun _ ↦ v0) → f = (fun _ ↦ v0) := by
    intro f v0 hf; funext i
    rcases ha with rfl | rfl
    · have h := congrFun hf (i - b)
      rw [d5Star_def] at h
      simp only [↓reduceIte, sub_add_cancel] at h
      exact h
    · have hidx : -(b - 2 - i) - 2 + b = i := by ring
      have h := congrFun hf (b - 2 - i)
      rw [d5Star_def] at h
      simp only [show (-1 : ZMod 5) ≠ 1 by decide, ↓reduceIte, hidx] at h
      exact h
  rcases hk17 with rfl | rfl
  · exact Or.inl ⟨hbij_c _ hc, hbij_s _ 2 hs⟩
  · exact Or.inr ⟨hbij_c _ hc, hbij_s _ 0 hs⟩

/-- Thickening dichotomy (`girth5X.tex:396-397`): for any `5`-cycle `u` in a cubic graph `G` with
`(5 : ℕ∞) ≤ G.egirth` and `NoEigenvaluesInOpenNegTwoZero G`, `(thickeningSubgraph G S).coe` is
isomorphic to `girth5ConfigGraph 1` (`X₁`) or `girth5ConfigGraph 7` (`X₇`). -/
theorem thickeningSubgraph_corona_iso_x1_or_x7 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) (hno : NoEigenvaluesInOpenNegTwoZero G)
    {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) :
    Nonempty ((thickeningSubgraph G (girth5CoronaVerts G hreg u hu_inj hu_adj)).coe ≃g
        girth5ConfigGraph 1) ∨
      Nonempty ((thickeningSubgraph G (girth5CoronaVerts G hreg u hu_inj hu_adj)).coe ≃g
        girth5ConfigGraph 7) := by
  rcases not_girth5Config_x5_x6 hreg hg5 hno hu_inj hu_adj with ⟨hc, hs⟩ | ⟨hc, hs⟩
  · exact Or.inl (nonempty_iso_thickeningSubgraph_girth5ConfigGraph hreg hg5 hu_inj hu_adj 1 hc hs)
  · exact Or.inr (nonempty_iso_thickeningSubgraph_girth5ConfigGraph hreg hg5 hu_inj hu_adj 7 hc hs)

/-- Main Girth-`5` Classification Theorem (`thm:girth5`, `girth5X.tex:5-7, 392-408`): if `G` is a
finite connected cubic graph of girth `5` with no eigenvalues in `(-2, 0)`, then `G` is isomorphic
either to `SimpleGraph.petersenGraph` or to `SimpleGraph.dodecahedronGraph`. -/
theorem nonempty_iso_petersenGraph_or_dodecahedronGraph_of_girth_five
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected)
    (hgirth : G.girth = 5) (hno : NoEigenvaluesInOpenNegTwoZero G) :
    Nonempty (G ≃g SimpleGraph.petersenGraph) ∨
      Nonempty (G ≃g SimpleGraph.dodecahedronGraph) := by
  obtain ⟨_, heq, _, c, hc, hlen⟩ :=
    @three_le_girth_of_isRegularOfDegree_three V _ hconn.nonempty G _ hreg
  have hg5 : (5 : ℕ∞) ≤ G.egirth := by simp [← heq, hgirth]
  have hlen5 : c.length = 5 := hlen.trans hgirth
  obtain ⟨_, u', hu'_inj, hu'_adj⟩ := exists_cycleMap_of_isCycle hc
  have transport : ∀ {m : ℕ} (hm : m = 5) (w : ZMod m → V),
      Function.Injective w → (∀ t : ZMod m, G.Adj (w t) (w (t + 1))) →
      ∃ u : ZMod 5 → V, Function.Injective u ∧ ∀ t : ZMod 5, G.Adj (u t) (u (t + 1)) := by
    rintro _ rfl w hi ha; exact ⟨w, hi, ha⟩
  obtain ⟨u, hu_inj, hu_adj⟩ := transport hlen5 u' hu'_inj hu'_adj
  by_cases hex1 : ∃ (w : ZMod 5 → V) (hw_inj : Function.Injective w)
      (hw_adj : ∀ t : ZMod 5, G.Adj (w t) (w (t + 1))),
      girth5StarProfile G hreg w hw_inj hw_adj = fun _ ↦ 2
  · obtain ⟨w, hw_inj, hw_adj, hs2⟩ := hex1
    exact Or.inl (nonempty_iso_petersenGraph_of_starProfile_eq_two hreg hconn hg5 hw_inj hw_adj hs2)
  · right
    refine nonempty_iso_dodecahedronGraph_of_forall_x7 hreg hconn hg5 (fun w hw_inj hw_adj ↦ ?_)
      hu_inj hu_adj
    rcases not_girth5Config_x5_x6 hreg hg5 hno hw_inj hw_adj with ⟨_, hs2⟩ | h7
    · exact (hex1 ⟨w, hw_inj, hw_adj, hs2⟩).elim
    · exact h7

end NotX5X6AndMain

end Papers.arxiv_2506_05861
