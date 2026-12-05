module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Csaba, "On the Ramsey–Turán Problem
   for 4-Cliques", arXiv:2503.00644, https://arxiv.org/abs/2503.00644, DOI:
   https://doi.org/10.1137/23m1619794. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.RamseyTuran
public import Papers.arxiv_2503_00644.MinDegree
public import Papers.arxiv_2503_00644.QuasiRandomPair

/-!
# Bipartite Partition, Degree Bounds, and Odd-Cycle Freeness

This module formalizes Steps 1–4 of the main proof in Csaba's quantitative `K₄` Ramsey–Turán
theorem (`main.tex`, Section 3), working in the reduced
minimum-degree subgraph regime (`δ(G) ≥ n / 4`, `n ≥ √csabaN`, `α(G) / n ≤ √(2 * csabaGamma)`,
and `G.CliqueFree 4`):

1. **Step 1 (`csabaB0`, `csabaA0`, `csabaB1`, `csabaA1`)**: extracts a `csabaNu⁺`-regular pair
   `((csabaB1 G), (csabaA1 G))` with `#(csabaB1 G) > G.indepNum` and
   `#(csabaA1 G) ≥ n / 2 - 6 * csabaNu * n - G.indepNum` (`card_csabaA1_ge`).
2. **Step 2 (`csabaA2`)**: filters `(csabaA1 G)` by degree at least `csabaNu * #(csabaB1 G)` into
   `(csabaB1 G)`, proving `#(csabaA2 G) ≥ n / 2 - 7 * csabaNu * n - G.indepNum` (`card_csabaA2_ge`)
   and `G.degreeIn (csabaA2 G) v ≤ csabaNu * #(csabaA1 G)` (`degreeIn_csabaA2_le`).
3. **Step 3 (`csabaA2'`, `csabaB2`, `csabaB3`)**: extracts a second `csabaNu⁺`-regular pair
   `((csabaA2' G), (csabaB2 G))` inside `((csabaA2 G), V \ (csabaA2 G))` and filters
   `(csabaB2 G)` to `(csabaB3 G)`, proving `G.degreeIn (csabaB3 G) v ≤ csabaNu * #(csabaB2 G)`
   (`degreeIn_csabaB3_le`).
4. **Step 4 (`csabaA'`, `csabaB'`, `csabaPartA`, `csabaPartB`)**: extends
   `((csabaA2 G), (csabaB3 G))` to a balanced bipartition `((csabaPartA G), (csabaPartB G))` with
   inner degree at most `G.indepNum`, transition-set degree at least `n / 9`, part sizes within
   `3 * G.indepNum` of `n / 2`, and no cycles of length `3`, `5`, or `7` in either induced part.

## Main declarations

- `Papers.arxiv_2503_00644.csabaB0`, `Papers.arxiv_2503_00644.csabaA0`,
  `Papers.arxiv_2503_00644.csabaB1`, `Papers.arxiv_2503_00644.csabaA1`,
  `Papers.arxiv_2503_00644.csabaB1_csabaA1_spec`, `Papers.arxiv_2503_00644.card_csabaA1_ge`.
- `Papers.arxiv_2503_00644.csabaA2`, `Papers.arxiv_2503_00644.card_csabaA2_ge`,
  `Papers.arxiv_2503_00644.degreeIn_csabaA2_le`.
- `Papers.arxiv_2503_00644.csabaA2'`, `Papers.arxiv_2503_00644.csabaB2`,
  `Papers.arxiv_2503_00644.csabaB3`,
  `Papers.arxiv_2503_00644.csabaA2'_csabaB2_spec`, `Papers.arxiv_2503_00644.card_csabaB3_ge`,
  `Papers.arxiv_2503_00644.degreeIn_csabaB3_le`.
- `Papers.arxiv_2503_00644.csabaA'`, `Papers.arxiv_2503_00644.csabaB'`,
  `Papers.arxiv_2503_00644.csabaPartA`, `Papers.arxiv_2503_00644.csabaPartB`,
  `Papers.arxiv_2503_00644.isBipartition_csabaPartA_csabaPartB`,
  `Papers.arxiv_2503_00644.csabaPartA_sdiff_csabaA'`,
  `Papers.arxiv_2503_00644.csabaPartB_sdiff_csabaB'`,
  `Papers.arxiv_2503_00644.degreeIn_csabaA2_le_indepNum_and_csabaB3`,
  `Papers.arxiv_2503_00644.degreeIn_csabaPartA_sdiff_le_indepNum`,
  `Papers.arxiv_2503_00644.degreeIn_csabaPartA_le_card_add_and_lt`,
  `Papers.arxiv_2503_00644.degreeIn_csabaPartA_le_indepNum_and_csabaPartB`,
  `Papers.arxiv_2503_00644.degreeIn_csabaB3_ge_div_nine_and_csabaA2`,
  `Papers.arxiv_2503_00644.card_csabaPartA_and_csabaPartB_bounds`,
  `Papers.arxiv_2503_00644.exists_nat_le_three_mul_indepNum_card_csabaPart`,
  `Papers.arxiv_2503_00644.free_odd_cycles_induce_csabaPartA_and_csabaPartB`,
  `Papers.arxiv_2503_00644.isC3C5Free_induce_csabaPartA_and_csabaPartB`,
  `Papers.arxiv_2503_00644.cliqueFree_three_induce_csabaPartA_and_csabaPartB`,
  `Papers.arxiv_2503_00644.nine_le_eoddGirth_induce_csabaPartA_and_csabaPartB`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`arXiv:2503.00644`):
- `\label{A1nagy}`: `Papers.arxiv_2503_00644.card_csabaA1_ge`.
- `\label{A2fok}`: `Papers.arxiv_2503_00644.degreeIn_csabaA2_le`.
- `\label{B3fok}`: `Papers.arxiv_2503_00644.degreeIn_csabaB3_le`.
- `\label{atmenofok}`: `Papers.arxiv_2503_00644.degreeIn_csabaB3_ge_div_nine_and_csabaA2`.
- `\label{bentifok}`: `Papers.arxiv_2503_00644.degreeIn_csabaA2_le_indepNum_and_csabaB3`,
  `Papers.arxiv_2503_00644.degreeIn_csabaPartA_sdiff_le_indepNum`.
- `\label{kor}`: `Papers.arxiv_2503_00644.degreeIn_csabaPartA_le_card_add_and_lt`.
- `\label{bentifok2}`: `Papers.arxiv_2503_00644.degreeIn_csabaPartA_le_indepNum_and_csabaPartB`.
- `\label{meret}`: `Papers.arxiv_2503_00644.card_csabaPartA_and_csabaPartB_bounds`,
  `Papers.arxiv_2503_00644.exists_nat_le_three_mul_indepNum_card_csabaPart`.
- `\label{korok}`: `Papers.arxiv_2503_00644.free_odd_cycles_induce_csabaPartA_and_csabaPartB`,
  `Papers.arxiv_2503_00644.isC3C5Free_induce_csabaPartA_and_csabaPartB`,
  `Papers.arxiv_2503_00644.cliqueFree_three_induce_csabaPartA_and_csabaPartB`,
  `Papers.arxiv_2503_00644.nine_le_eoddGirth_induce_csabaPartA_and_csabaPartB`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_00644

open Finset SimpleGraph

/-! ### 0. Shared Numerical, Clique-Free, and Regularity Helpers -/

private lemma ten_thousand_lt_card {V : Type*} [Fintype V]
    (hN : Real.sqrt csabaN ≤ Fintype.card V) : (10000 : ℝ) < Fintype.card V :=
  ten_thousand_lt_sqrt_csabaN.trans_le hN

private lemma indepNum_lt_csabaNu_cube_mul_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    (G.indepNum : ℝ) < csabaNu ^ 3 * Fintype.card V := by
  have hn_pos : (0 : ℝ) < Fintype.card V := by linarith [ten_thousand_lt_card hN]
  exact (div_lt_iff₀ hn_pos).mp (alpha_lt_csabaNu_cube_of_le_sqrt_two_mul_csabaGamma hα)

private lemma one_fourth_sub_csabaNu_pos : (0 : ℝ) < 1 / 4 - csabaNu := by
  rw [csabaNu_def]; norm_num

private lemma csabaNu_le_one : csabaNu ≤ 1 := by
  rw [csabaNu_def]; norm_num

private lemma csabaNu_le_sub_div_six : csabaNu ≤ (1 / 4 - csabaNu) / 6 := by
  rw [csabaNu_def]; norm_num

private lemma card_inter_neighborFinsetIn_le_indepNum {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 4) (S : Finset V)
    {u v : V} (huv : G.Adj u v) :
    #(G.neighborFinsetIn S u ∩ G.neighborFinsetIn S v) ≤ G.indepNum := by
  by_contra! hgt
  obtain ⟨z₁, hz₁, z₂, hz₂, hz₁₂⟩ := exists_adj_in_finset_of_indepNum_lt_card hgt
  rw [Finset.mem_inter, mem_neighborFinsetIn, mem_neighborFinsetIn] at hz₁ hz₂
  let K : Finset V := {u, v, z₁, z₂}
  have hKcard : #K = 4 := by
    simp [K, huv.ne, hz₁.1.2.ne, hz₂.1.2.ne, hz₁.2.2.ne, hz₂.2.2.ne, hz₁₂.ne]
  refine hcf K ⟨?_, hKcard⟩
  intro a ha b hb hab
  simp only [K, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
  · exact (hab rfl).elim
  · exact huv
  · exact hz₁.1.2
  · exact hz₂.1.2
  · exact huv.symm
  · exact (hab rfl).elim
  · exact hz₁.2.2
  · exact hz₂.2.2
  · exact hz₁.1.2.symm
  · exact hz₁.2.2.symm
  · exact (hab rfl).elim
  · exact hz₁₂
  · exact hz₂.1.2.symm
  · exact hz₂.2.2.symm
  · exact hz₁₂.symm
  · exact (hab rfl).elim

private lemma card_ge_of_adj_in_finset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 4) {X Y : Finset V} (hX : G.indepNum < #X)
    (hdeg : ∀ v ∈ X, (1 / 4 - 3 * csabaNu) * Fintype.card V ≤ G.degreeIn Y v) :
    (Fintype.card V : ℝ) / 2 - 6 * csabaNu * Fintype.card V - G.indepNum ≤ #Y := by
  obtain ⟨u, hu, v, hv, huv⟩ := exists_adj_in_finset_of_indepNum_lt_card hX
  have hsum : (G.degreeIn Y u : ℝ) + G.degreeIn Y v ≤ #Y + G.indepNum := by
    exact_mod_cast degreeIn_add_degreeIn_le_card_add_indepNum hcf Y huv
  have hdu := hdeg u hu
  have hdv := hdeg v hv
  linarith

private lemma exists_regular_pair_from_complement {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) (hB_le : #B ≤ Fintype.card V)
    (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hdeg : ∀ v ∈ A, (1 / 4 - csabaNu) * Fintype.card V ≤ G.degreeIn B v) :
    ∃ X ⊆ A, ∃ Y ⊆ B,
      G.IsLowerRegularPair csabaNu X Y ∧
      Real.exp (-2 * Real.log (2 / csabaNu) * Real.log (2 / (1 / 4 - csabaNu)) / csabaNu) *
        #A ≤ #X ∧
      (1 / 4 - 3 * csabaNu) * Fintype.card V ≤ #Y ∧
      ∀ v ∈ X, (1 / 4 - 3 * csabaNu) * Fintype.card V ≤ G.degreeIn Y v := by
  have hn_pos : (0 : ℝ) < Fintype.card V := by linarith [ten_thousand_lt_card hN]
  have hB_pos : (0 : ℝ) < #B := Nat.cast_pos.mpr hB.card_pos
  have hB_le_r : (#B : ℝ) ≤ Fintype.card V := by exact_mod_cast hB_le
  set δ : ℝ := (1 / 4 - csabaNu) * Fintype.card V / #B
  have hsub_le_δ : 1 / 4 - csabaNu ≤ δ := by
    rw [le_div_iff₀ hB_pos]
    exact mul_le_mul_of_nonneg_left hB_le_r one_fourth_sub_csabaNu_pos.le
  have hδ_pos : 0 < δ := one_fourth_sub_csabaNu_pos.trans_le hsub_le_δ
  have hdeg' : ∀ v ∈ A, δ * #B ≤ G.degreeIn B v := by
    intro v hv
    have hmul : δ * #B = (1 / 4 - csabaNu) * Fintype.card V := div_mul_cancel₀ _ hB_pos.ne'
    simpa only [hmul] using hdeg v hv
  obtain ⟨X, hXA, Y, hYB, hreg, hX, hY, hdegY⟩ :=
    exists_isLowerRegularPair_of_degreeIn_ge G hA hB hδ_pos hdeg' csabaNu_pos
      (csabaNu_le_sub_div_six.trans (by linarith))
  have hexp_le :
      Real.exp (-2 * Real.log (2 / csabaNu) * Real.log (2 / (1 / 4 - csabaNu)) / csabaNu) ≤
        Real.exp (-2 * Real.log (2 / csabaNu) * Real.log (2 / δ) / csabaNu) := by
    refine Real.exp_le_exp.mpr ?_
    have hlog_le : Real.log (2 / δ) ≤ Real.log (2 / (1 / 4 - csabaNu)) :=
      Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_left (by norm_num) one_fourth_sub_csabaNu_pos hsub_le_δ)
    have hlog2nu_pos : 0 < Real.log (2 / csabaNu) :=
      Real.log_pos (by rw [csabaNu_def]; norm_num)
    have hnu_pos := csabaNu_pos
    have hmul := mul_le_mul_of_nonneg_left hlog_le
      (show 0 ≤ 2 * Real.log (2 / csabaNu) / csabaNu by positivity)
    have hrew : ∀ x : ℝ, -2 * Real.log (2 / csabaNu) * x / csabaNu =
        -(2 * Real.log (2 / csabaNu) / csabaNu * x) := fun x ↦ by ring
    rw [hrew, hrew]; linarith
  have hX' : Real.exp
      (-2 * Real.log (2 / csabaNu) * Real.log (2 / (1 / 4 - csabaNu)) / csabaNu) * #A ≤ #X :=
    (mul_le_mul_of_nonneg_right hexp_le (Nat.cast_nonneg _)).trans hX
  have hlow : (1 / 4 - 3 * csabaNu) * Fintype.card V ≤ (δ - 2 * csabaNu) * #B := by
    have hδ_mul : (δ - 2 * csabaNu) * #B =
        (1 / 4 - csabaNu) * Fintype.card V - 2 * csabaNu * #B := by
      dsimp only [δ]; rw [sub_mul, div_mul_cancel₀ _ hB_pos.ne']
    have h2nu : 2 * csabaNu * (#B : ℝ) ≤ 2 * csabaNu * Fintype.card V :=
      mul_le_mul_of_nonneg_left hB_le_r (by linarith [csabaNu_pos])
    linarith
  exact ⟨X, hXA, Y, hYB, hreg, hX', hlow.trans hY, fun v hv ↦ hlow.trans (hdegY v hv)⟩

private lemma degreeIn_subset_le_of_isLowerRegularPair {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 4)
    {X Y S : Finset V} (hreg : G.IsLowerRegularPair csabaNu X Y) (hSX : S ⊆ X)
    (hY : Y.Nonempty) (hS_card : (Fintype.card V : ℝ) / 3 < #S)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma))
    (hN : Real.sqrt csabaN ≤ Fintype.card V)
    {v : V} (hvY : csabaNu * #Y ≤ G.degreeIn Y v) :
    (G.degreeIn S v : ℝ) ≤ csabaNu * #X := by
  classical
  by_contra! hgt
  let X' : Finset V := G.neighborFinsetIn S v
  let Y' : Finset V := G.neighborFinsetIn Y v
  have hdens : csabaNu ≤ (G.edgeDensity X' Y' : ℝ) :=
    hreg ((G.neighborFinsetIn_subset S v).trans hSX) (G.neighborFinsetIn_subset Y v)
      hgt.le hvY
  have hY'_pos : (0 : ℝ) < #Y' := by
    have hY_pos : (0 : ℝ) < #Y := Nat.cast_pos.mpr hY.card_pos
    have := mul_pos csabaNu_pos hY_pos
    change csabaNu * #Y ≤ #Y' at hvY
    linarith
  have hX'_pos : (0 : ℝ) < #X' := by
    have hn_pos : (0 : ℝ) < Fintype.card V := by linarith [ten_thousand_lt_card hN]
    have hS_pos : (0 : ℝ) < #S := by linarith
    have hSX_card : (#S : ℝ) ≤ #X := by exact_mod_cast Finset.card_le_card hSX
    have := mul_pos csabaNu_pos (by linarith : (0 : ℝ) < #X)
    change csabaNu * #X < #X' at hgt
    linarith
  have hinter_eq : (#(G.interedges X' Y') : ℝ) = ∑ w ∈ Y', (G.degreeIn X' w : ℝ) := by
    have h1 : #(G.interedges X' Y') = ∑ w ∈ Y', G.degreeIn X' w := by
      rw [← G.cutEdgeCount_def, G.cutEdgeCount_eq_sum_degreeIn_right]
    exact_mod_cast h1
  have hmul_eq : (#X' : ℝ) * (#Y' : ℝ) * (G.edgeDensity X' Y' : ℝ) = #(G.interedges X' Y') := by
    have hdens_eq : (G.edgeDensity X' Y' : ℝ) = #(G.interedges X' Y') / ((#X' : ℝ) * #Y') := by
      rw [G.edgeDensity_def X' Y']; push_cast; rfl
    rw [hdens_eq, mul_div_cancel₀ _ (mul_pos hX'_pos hY'_pos).ne']
  have hsum_ge : (#Y' : ℝ) * (csabaNu * #X') ≤ ∑ w ∈ Y', (G.degreeIn X' w : ℝ) := by
    have hprod : (#X' : ℝ) * (#Y' : ℝ) * csabaNu ≤
        (#X' : ℝ) * (#Y' : ℝ) * (G.edgeDensity X' Y' : ℝ) :=
      mul_le_mul_of_nonneg_left hdens (by positivity)
    linarith
  have hex_w : ∃ w ∈ Y', csabaNu * #X' ≤ G.degreeIn X' w := by
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty
      (Finset.card_pos.mp (Nat.cast_pos.mp hY'_pos)) hlt
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
    linarith
  obtain ⟨w, hwY', hwdeg⟩ := hex_w
  have hSX_card : (#S : ℝ) ≤ #X := by exact_mod_cast Finset.card_le_card hSX
  have hX'_gt : csabaNu * (Fintype.card V / 3 : ℝ) < #X' := by
    have h1 := mul_lt_mul_of_pos_left hS_card csabaNu_pos
    have h2 := mul_le_mul_of_nonneg_left hSX_card csabaNu_pos.le
    change csabaNu * #X < #X' at hgt
    linarith
  have hw_gt : csabaNu ^ 2 * (Fintype.card V / 3 : ℝ) < G.degreeIn X' w := by
    have := mul_lt_mul_of_pos_left hX'_gt csabaNu_pos
    nlinarith
  have hnu_cube : csabaNu ^ 3 * Fintype.card V ≤ csabaNu ^ 2 * (Fintype.card V / 3 : ℝ) := by
    have hn_nonneg : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    rw [csabaNu_def]; linarith
  have halp : G.indepNum < #(G.neighborFinsetIn X' w) := by
    rw [← G.degreeIn_def]
    exact_mod_cast (indepNum_lt_csabaNu_cube_mul_card hN hα).trans (hnu_cube.trans_lt hw_gt)
  have hsub_inter : G.neighborFinsetIn X' w ⊆ G.neighborFinsetIn S v ∩ G.neighborFinsetIn S w := by
    intro z hz
    rw [mem_neighborFinsetIn] at hz
    exact Finset.mem_inter.mpr ⟨hz.1, mem_neighborFinsetIn.mpr
      ⟨G.neighborFinsetIn_subset S v hz.1, hz.2⟩⟩
  have hle_indep := (Finset.card_le_card hsub_inter).trans
    (card_inter_neighborFinsetIn_le_indepNum hcf S (mem_neighborFinsetIn.mp hwY').2)
  omega

private lemma card_filter_ge_of_isLowerRegularPair {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y S : Finset V}
    (hreg : G.IsLowerRegularPair csabaNu X Y) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma))
    (hY_ge : (Fintype.card V : ℝ) / 2 - 6 * csabaNu * Fintype.card V - G.indepNum ≤ #Y)
    (hS_iff : ∀ v : V, v ∈ S ↔ v ∈ Y ∧ csabaNu * (#X : ℝ) ≤ G.degreeIn X v) :
    (Fintype.card V : ℝ) / 2 - 7 * csabaNu * Fintype.card V - G.indepNum ≤ #S := by
  classical
  have hn_pos : (0 : ℝ) < Fintype.card V := by linarith [ten_thousand_lt_card hN]
  have hY_gt : (Fintype.card V : ℝ) / 3 < #Y := by
    have h2 := indepNum_lt_csabaNu_cube_mul_card hN hα
    have hcoeff : csabaNu ^ 3 < 1 / 6 - 6 * csabaNu := by rw [csabaNu_def]; norm_num
    nlinarith
  have hY_ne : Y.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (by linarith : (0 : ℝ) < #Y))
  have hfilt_lt := hreg.symm.card_filter_degreeIn_lt hY_ne csabaNu_pos csabaNu_le_one
  let low : Finset V := Y.filter fun v ↦ (G.degreeIn X v : ℝ) < csabaNu * #X
  have hpart : #S + #low = #Y := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := Y)
      (p := fun v ↦ csabaNu * (#X : ℝ) ≤ G.degreeIn X v)
    have hS_eq : S = Y.filter fun v ↦ csabaNu * (#X : ℝ) ≤ G.degreeIn X v := by
      ext v; simp [hS_iff, Finset.mem_filter]
    have hlow_eq : low = Y.filter fun v ↦ ¬ (csabaNu * (#X : ℝ) ≤ G.degreeIn X v) := by
      ext v; simp [low, Finset.mem_filter]
    rw [← hS_eq, ← hlow_eq] at hsplit; exact hsplit
  have hY_le_n : (#Y : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ Y
  have hlow_lt : (#low : ℝ) < csabaNu * Fintype.card V :=
    hfilt_lt.trans_le (mul_le_mul_of_nonneg_left hY_le_n csabaNu_pos.le)
  have hpart_r : (#S : ℝ) + #low = #Y := by exact_mod_cast hpart
  linarith

/-! ### 1. Step 1: First Lower-Regular Pair and Size of `A₁` -/

/-- Existence of an initial subset `B₀ ⊆ V` of size `⌊csabaNu * Fintype.card V⌋₊`. -/
theorem exists_csabaB0 {V : Type*} [Fintype V] :
    ∃ B₀ : Finset V, #B₀ = ⌊csabaNu * Fintype.card V⌋₊ := by
  have hle_nat : ⌊csabaNu * Fintype.card V⌋₊ ≤ #(Finset.univ : Finset V) := by
    rw [Finset.card_univ]
    have := mul_le_mul_of_nonneg_right csabaNu_le_one (Nat.cast_nonneg (Fintype.card V))
    exact Nat.floor_le_of_le (by linarith)
  obtain ⟨B₀, -, hB₀⟩ := Finset.exists_subset_card_eq hle_nat
  exact ⟨B₀, hB₀⟩

/-- Initial vertex subset `B₀ ⊆ V` of size `⌊csabaNu * Fintype.card V⌋₊` in Step 1. -/
noncomputable def csabaB0 {V : Type*} [Fintype V] (_G : SimpleGraph V) : Finset V :=
  (exists_csabaB0 (V := V)).choose

/-- Cardinality of `Papers.arxiv_2503_00644.csabaB0`. -/
theorem card_csabaB0 {V : Type*} [Fintype V] (G : SimpleGraph V) :
    #(csabaB0 G) = ⌊csabaNu * Fintype.card V⌋₊ :=
  (exists_csabaB0 (V := V)).choose_spec

/-- Complement `A₀ = V \ B₀` in Step 1. -/
noncomputable def csabaA0 {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset V :=
  let _ : DecidableEq V := Classical.decEq V
  Finset.univ \ (csabaB0 G)

/-- Definitional characterization of `Papers.arxiv_2503_00644.csabaA0`. -/
theorem csabaA0_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (csabaA0 G) = Finset.univ \ (csabaB0 G) := by
  ext v; let _ : DecidableEq V := Classical.decEq V; simp [csabaA0]

@[simp, grind =]
theorem mem_csabaA0 {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} :
    v ∈ (csabaA0 G) ↔ v ∉ (csabaB0 G) := by
  let _ : DecidableEq V := Classical.decEq V; simp [csabaA0]

private lemma disjoint_csabaB0_csabaA0 {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Disjoint (csabaB0 G) (csabaA0 G) :=
  Finset.disjoint_left.mpr fun _ hvB hvA ↦ (mem_csabaA0.mp hvA) hvB

private lemma csabaB0_nonempty_and_csabaA0_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hN : Real.sqrt csabaN ≤ Fintype.card V) :
    (csabaNu / 2) * Fintype.card V ≤ #(csabaB0 G) ∧ (csabaB0 G).Nonempty ∧
      (csabaA0 G).Nonempty ∧ (#(csabaB0 G) : ℝ) ≤ csabaNu * Fintype.card V := by
  let _ : DecidableEq V := Classical.decEq V
  have hn_gt := ten_thousand_lt_card hN
  have hcard : (#(csabaB0 G) : ℝ) = (⌊csabaNu * Fintype.card V⌋₊ : ℝ) := by
    exact_mod_cast (card_csabaB0 G)
  have hlt_floor : csabaNu * Fintype.card V - 1 < #(csabaB0 G) := by
    rw [hcard]; linarith [Nat.lt_floor_add_one (csabaNu * Fintype.card V)]
  have hhalf_le : (csabaNu / 2) * Fintype.card V ≤ csabaNu * Fintype.card V - 1 := by
    rw [csabaNu_def]; linarith
  have hB0_ge : (csabaNu / 2) * Fintype.card V ≤ #(csabaB0 G) := hhalf_le.trans hlt_floor.le
  have hB0_pos : (0 : ℝ) < #(csabaB0 G) := by have := csabaNu_pos; nlinarith
  have hB0_le : (#(csabaB0 G) : ℝ) ≤ csabaNu * Fintype.card V := by
    rw [hcard]; exact Nat.floor_le (mul_nonneg csabaNu_pos.le (Nat.cast_nonneg _))
  have hsum : (#(csabaB0 G) : ℝ) + #(csabaA0 G) = Fintype.card V := by
    have hnat : #(csabaB0 G) + #(csabaA0 G) = Fintype.card V := by
      rw [csabaA0_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have := Finset.card_le_univ (csabaB0 G); omega
    exact_mod_cast hnat
  have hA0_pos : (0 : ℝ) < #(csabaA0 G) := by rw [csabaNu_def] at hB0_le; linarith
  exact ⟨hB0_ge, Finset.card_pos.mp (Nat.cast_pos.mp hB0_pos),
    Finset.card_pos.mp (Nat.cast_pos.mp hA0_pos), hB0_le⟩

/-- Existence of the Step 1 `csabaNu⁺`-regular pair `(B₁, A₁)` inside `(csabaB0, csabaA0)`. -/
theorem exists_csabaB1_csabaA1 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ P : Finset V × Finset V,
      Real.sqrt csabaN ≤ Fintype.card V →
      (Fintype.card V : ℝ) / 4 ≤ G.minDegree →
      (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma) →
      P.1 ⊆ (csabaB0 G) ∧ P.2 ⊆ (csabaA0 G) ∧ Disjoint P.1 P.2 ∧
      G.IsLowerRegularPair csabaNu P.1 P.2 ∧ G.indepNum < #P.1 ∧
      ∀ v ∈ P.1, (1 / 4 - 3 * csabaNu) * Fintype.card V ≤ G.degreeIn P.2 v := by
  classical
  by_cases hcond : Real.sqrt csabaN ≤ Fintype.card V ∧
      (Fintype.card V : ℝ) / 4 ≤ G.minDegree ∧
      (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)
  · rcases hcond with ⟨hN, hδ, hα⟩
    obtain ⟨hB0_ge, hB0_ne, hA0_ne, hB0_le⟩ := csabaB0_nonempty_and_csabaA0_nonempty G hN
    have hdeg : ∀ v ∈ (csabaB0 G),
        (1 / 4 - csabaNu) * Fintype.card V ≤ G.degreeIn (csabaA0 G) v := by
      intro v _
      have hbip : IsBipartition (csabaB0 G) (csabaA0 G) := ⟨(disjoint_csabaB0_csabaA0 G), by
        ext w; simp [csabaA0_def]⟩
      have hsplit : (G.degreeIn (csabaB0 G) v : ℝ) + G.degreeIn (csabaA0 G) v = G.degree v := by
        exact_mod_cast hbip.degreeIn_add_degreeIn v
      have hdeg_ge : (Fintype.card V : ℝ) / 4 ≤ G.degree v :=
        hδ.trans (Nat.cast_le.mpr (G.minDegree_le_degree v))
      have hdegB0 : (G.degreeIn (csabaB0 G) v : ℝ) ≤ #(csabaB0 G) :=
        Nat.cast_le.mpr (G.degreeIn_le_card (csabaB0 G) v)
      linarith
    obtain ⟨B₁, hB₁B₀, A₁, hA₁A₀, hreg, hB₁_exp, _, hdegA₁⟩ :=
      exists_regular_pair_from_complement G hB0_ne hA0_ne (Finset.card_le_univ _) hN hdeg
    have hn_pos : (0 : ℝ) < Fintype.card V := by linarith [ten_thousand_lt_card hN]
    have hexp_pos : 0 < Real.exp
        (-2 * Real.log (2 / csabaNu) * Real.log (2 / (1 / 4 - csabaNu)) / csabaNu) :=
      Real.exp_pos _
    have hB₁_ge_card : Real.exp
        (-2 * Real.log (2 / csabaNu) * Real.log (2 / (1 / 4 - csabaNu)) / csabaNu) *
          (csabaNu / 2) * Fintype.card V ≤ #B₁ := by
      have hmul := mul_le_mul_of_nonneg_left hB0_ge hexp_pos.le; linarith
    have hind_lt_B₁ : G.indepNum < #B₁ := by
      have halp_lt := mul_lt_mul_of_pos_right
        (hα.trans_lt sqrt_two_mul_csabaGamma_lt_step1) hn_pos
      rw [div_mul_cancel₀ _ hn_pos.ne'] at halp_lt
      exact_mod_cast halp_lt.trans_le hB₁_ge_card
    exact ⟨(B₁, A₁), fun _ _ _ ↦ ⟨hB₁B₀, hA₁A₀, ((disjoint_csabaB0_csabaA0 G)).mono hB₁B₀ hA₁A₀,
      hreg, hind_lt_B₁, hdegA₁⟩⟩
  · exact ⟨(∅, ∅), fun hN hδ hα ↦ (hcond ⟨hN, hδ, hα⟩).elim⟩

/-- First regular-pair left part `B₁ ⊆ B₀` extracted in Step 1. -/
noncomputable def csabaB1 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  (exists_csabaB1_csabaA1 G).choose.1

/-- First regular-pair right part `A₁ ⊆ A₀` extracted in Step 1. -/
noncomputable def csabaA1 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  (exists_csabaB1_csabaA1 G).choose.2

/-- Specification of the Step 1 `csabaNu⁺`-regular pair `((csabaB1 G), (csabaA1 G))`. -/
theorem csabaB1_csabaA1_spec {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    (csabaB1 G) ⊆ (csabaB0 G) ∧ (csabaA1 G) ⊆ (csabaA0 G) ∧ Disjoint (csabaB1 G) (csabaA1 G) ∧
      G.IsLowerRegularPair csabaNu (csabaB1 G) (csabaA1 G) ∧ G.indepNum < #(csabaB1 G) ∧
      ∀ v ∈ (csabaB1 G), (1 / 4 - 3 * csabaNu) * Fintype.card V ≤ G.degreeIn (csabaA1 G) v :=
  (exists_csabaB1_csabaA1 G).choose_spec hN hδ hα

/-- Lower bound on `#(csabaA1 G)` via `K₄`-freeness and an edge inside `(csabaB1 G)`. -/
theorem card_csabaA1_ge {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    (Fintype.card V : ℝ) / 2 - 6 * csabaNu * Fintype.card V - G.indepNum ≤ #(csabaA1 G) := by
  obtain ⟨_, _, _, _, hB₁_ind, hdeg⟩ := csabaB1_csabaA1_spec (G := G) hN hδ hα
  exact card_ge_of_adj_in_finset hcf hB₁_ind hdeg

/-! ### 2. Step 2: Filtering `A₁` to `A₂` and Bounding Internal Degree -/

/-- Filtered vertex subset `A₂ ⊆ A₁` of vertices with at least `csabaNu * #B₁` neighbors in
`B₁`. -/
noncomputable def csabaA2 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  @Finset.filter V (fun v ↦ csabaNu * (#(csabaB1 G) : ℝ) ≤ G.degreeIn (csabaB1 G) v)
    (Classical.decPred _) (csabaA1 G)

/-- Definitional characterization of `Papers.arxiv_2503_00644.csabaA2`. -/
theorem csabaA2_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (csabaA2 G) =
      @Finset.filter V (fun v ↦ csabaNu * (#(csabaB1 G) : ℝ) ≤ G.degreeIn (csabaB1 G) v)
        (Classical.decPred _) (csabaA1 G) := rfl

@[simp, grind =]
theorem mem_csabaA2 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} :
    v ∈ (csabaA2 G) ↔
      v ∈ (csabaA1 G) ∧ csabaNu * (#(csabaB1 G) : ℝ) ≤ G.degreeIn (csabaB1 G) v := by
  rw [csabaA2_def]
  exact @Finset.mem_filter V _ (Classical.decPred _) (csabaA1 G) v

private lemma csabaA2_subset_csabaA1 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (csabaA2 G) ⊆ (csabaA1 G) := fun _ hv ↦ (mem_csabaA2.mp hv).1

/-- Lower bound on `#(csabaA2 G)` obtained by discarding low-degree vertices of `(csabaA1 G)`. -/
theorem card_csabaA2_ge {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    (Fintype.card V : ℝ) / 2 - 7 * csabaNu * Fintype.card V - G.indepNum ≤ #(csabaA2 G) := by
  obtain ⟨_, _, _, hreg, _, _⟩ := csabaB1_csabaA1_spec (G := G) hN hδ hα
  exact card_filter_ge_of_isLowerRegularPair hreg hN hα
    (card_csabaA1_ge (G := G) hcf hN hδ hα) fun _ ↦ mem_csabaA2

/-- Every vertex in `(csabaA2 G)` has at most `csabaNu * #(csabaA1 G)` neighbors inside
`(csabaA2 G)`. -/
theorem degreeIn_csabaA2_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    ∀ v ∈ (csabaA2 G), (G.degreeIn (csabaA2 G) v : ℝ) ≤ csabaNu * #(csabaA1 G) := by
  intro v hv
  obtain ⟨_, _, _, hreg, hB₁_ind, _⟩ := csabaB1_csabaA1_spec (G := G) hN hδ hα
  have hB₁_ne : (csabaB1 G).Nonempty := Finset.card_pos.mp (by omega)
  have hA₂_gt : (Fintype.card V : ℝ) / 3 < #(csabaA2 G) := by
    have h1 := card_csabaA2_ge (G := G) hcf hN hδ hα
    have h2 := indepNum_lt_csabaNu_cube_mul_card hN hα
    have hn_pos : (0 : ℝ) < Fintype.card V := by linarith [ten_thousand_lt_card hN]
    have hcoeff : csabaNu ^ 3 < 1 / 6 - 7 * csabaNu := by rw [csabaNu_def]; norm_num
    nlinarith
  exact degreeIn_subset_le_of_isLowerRegularPair hcf hreg.symm ((csabaA2_subset_csabaA1 G))
    hB₁_ne hA₂_gt hα hN (mem_csabaA2.mp hv).2

/-! ### 3. Step 3: Second Lower-Regular Pair and Internal Degree of `B₃` -/

/-- Existence of the Step 3 `csabaNu⁺`-regular pair `(A₂', B₂)` inside
`((csabaA2 G), Finset.univ \ (csabaA2 G))`. -/
theorem exists_csabaA2'_csabaB2 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ P : Finset V × Finset V,
      G.CliqueFree 4 → Real.sqrt csabaN ≤ Fintype.card V →
      (Fintype.card V : ℝ) / 4 ≤ G.minDegree →
      (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma) →
      P.1 ⊆ (csabaA2 G) ∧ Disjoint (csabaA2 G) P.2 ∧ Disjoint P.1 P.2 ∧
      G.IsLowerRegularPair csabaNu P.1 P.2 ∧ G.indepNum < #P.1 ∧
      (∀ v ∈ P.1, (1 / 4 - 3 * csabaNu) * Fintype.card V ≤ G.degreeIn P.2 v) ∧
      (Fintype.card V : ℝ) / 2 - 6 * csabaNu * Fintype.card V - G.indepNum ≤ #P.2 := by
  classical
  by_cases hcond : G.CliqueFree 4 ∧ Real.sqrt csabaN ≤ Fintype.card V ∧
      (Fintype.card V : ℝ) / 4 ≤ G.minDegree ∧
      (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)
  · rcases hcond with ⟨hcf, hN, hδ, hα⟩
    have hn_pos : (0 : ℝ) < Fintype.card V := by linarith [ten_thousand_lt_card hN]
    have hA₂_ge_rough := card_csabaA2_ge (G := G) hcf hN hδ hα
    have hA₂_gt : (Fintype.card V : ℝ) / 3 < #(csabaA2 G) := by
      have h2 := indepNum_lt_csabaNu_cube_mul_card hN hα
      have hcoeff : csabaNu ^ 3 < 1 / 6 - 7 * csabaNu := by rw [csabaNu_def]; norm_num
      nlinarith
    have hA₂_ne : (csabaA2 G).Nonempty :=
      Finset.card_pos.mp (Nat.cast_pos.mp (by linarith : (0 : ℝ) < #(csabaA2 G)))
    let R₂ : Finset V := Finset.univ \ (csabaA2 G)
    have hdeg : ∀ v ∈ (csabaA2 G), (1 / 4 - csabaNu) * Fintype.card V ≤ G.degreeIn R₂ v := by
      intro v hv
      have hsplit : (G.degreeIn (csabaA2 G) v : ℝ) + G.degreeIn R₂ v = G.degree v := by
        exact_mod_cast (isBipartition_compl (csabaA2 G)).degreeIn_add_degreeIn v
      have hdeg_ge : (Fintype.card V : ℝ) / 4 ≤ G.degree v :=
        hδ.trans (Nat.cast_le.mpr (G.minDegree_le_degree v))
      have hA₁_le : (#(csabaA1 G) : ℝ) ≤ Fintype.card V := by
        exact_mod_cast Finset.card_le_univ (csabaA1 G)
      have hdegA₂_le := (degreeIn_csabaA2_le (G := G) hcf hN hδ hα v hv).trans
        (mul_le_mul_of_nonneg_left hA₁_le csabaNu_pos.le)
      linarith
    have hR₂_ne : R₂.Nonempty := by
      obtain ⟨v₀, hv₀⟩ := hA₂_ne
      have hdeg_pos : (0 : ℝ) < G.degreeIn R₂ v₀ := by
        have h1 := hdeg v₀ hv₀; have h2 := one_fourth_sub_csabaNu_pos; nlinarith
      exact (Finset.card_pos.mp (Nat.cast_pos.mp hdeg_pos)).mono (G.neighborFinsetIn_subset R₂ v₀)
    obtain ⟨A₂', hA₂'sub, B₂, hB₂sub, hreg, hA₂'_exp, _, hdegB₂⟩ :=
      exists_regular_pair_from_complement G hA₂_ne hR₂_ne (Finset.card_le_univ _) hN hdeg
    have hexp_pos : 0 < Real.exp
        (-2 * Real.log (2 / csabaNu) * Real.log (2 / (1 / 4 - csabaNu)) / csabaNu) :=
      Real.exp_pos _
    have hA₂'_ge : Real.exp
        (-2 * Real.log (2 / csabaNu) * Real.log (2 / (1 / 4 - csabaNu)) / csabaNu) *
          (1 / 3) * Fintype.card V < #A₂' := by
      have hmul := mul_lt_mul_of_pos_left hA₂_gt hexp_pos; linarith
    have hind_lt_A₂' : G.indepNum < #A₂' := by
      have halp_lt := mul_lt_mul_of_pos_right
        (hα.trans_lt sqrt_two_mul_csabaGamma_lt_step3) hn_pos
      rw [div_mul_cancel₀ _ hn_pos.ne'] at halp_lt
      exact_mod_cast halp_lt.trans hA₂'_ge
    have hB₂_ge := card_ge_of_adj_in_finset hcf hind_lt_A₂' hdegB₂
    have hdisj_A₂B₂ : Disjoint (csabaA2 G) B₂ :=
      (disjoint_sdiff_self_right :
        Disjoint (csabaA2 G) (Finset.univ \ (csabaA2 G))).mono_right hB₂sub
    exact ⟨(A₂', B₂), fun _ _ _ _ ↦ ⟨hA₂'sub, hdisj_A₂B₂, hdisj_A₂B₂.mono_left hA₂'sub,
      hreg, hind_lt_A₂', hdegB₂, hB₂_ge⟩⟩
  · exact ⟨(∅, ∅), fun hcf hN hδ hα ↦ (hcond ⟨hcf, hN, hδ, hα⟩).elim⟩

/-- Second regular-pair left part `A₂' ⊆ A₂` extracted in Step 3. -/
noncomputable def csabaA2' {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  (exists_csabaA2'_csabaB2 G).choose.1

/-- Second regular-pair right part `B₂ ⊆ V \ A₂` extracted in Step 3. -/
noncomputable def csabaB2 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  (exists_csabaA2'_csabaB2 G).choose.2

/-- Specification of the Step 3 `csabaNu⁺`-regular pair `((csabaA2' G), (csabaB2 G))`. -/
theorem csabaA2'_csabaB2_spec {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    (csabaA2' G) ⊆ (csabaA2 G) ∧ Disjoint (csabaA2 G) (csabaB2 G) ∧
      Disjoint (csabaA2' G) (csabaB2 G) ∧
      G.IsLowerRegularPair csabaNu (csabaA2' G) (csabaB2 G) ∧ G.indepNum < #(csabaA2' G) ∧
      (∀ v ∈ (csabaA2' G), (1 / 4 - 3 * csabaNu) * Fintype.card V ≤ G.degreeIn (csabaB2 G) v) ∧
      (Fintype.card V : ℝ) / 2 - 6 * csabaNu * Fintype.card V - G.indepNum ≤ #(csabaB2 G) :=
  (exists_csabaA2'_csabaB2 G).choose_spec hcf hN hδ hα

/-- Filtered vertex subset `B₃ ⊆ B₂` of vertices with at least `csabaNu * #A₂'` neighbors in
`A₂'`. -/
noncomputable def csabaB3 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  @Finset.filter V (fun v ↦ csabaNu * (#(csabaA2' G) : ℝ) ≤ G.degreeIn (csabaA2' G) v)
    (Classical.decPred _) (csabaB2 G)

/-- Definitional characterization of `Papers.arxiv_2503_00644.csabaB3`. -/
theorem csabaB3_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (csabaB3 G) =
      @Finset.filter V (fun v ↦ csabaNu * (#(csabaA2' G) : ℝ) ≤ G.degreeIn (csabaA2' G) v)
        (Classical.decPred _) (csabaB2 G) := rfl

@[simp, grind =]
theorem mem_csabaB3 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} :
    v ∈ (csabaB3 G) ↔
      v ∈ (csabaB2 G) ∧ csabaNu * (#(csabaA2' G) : ℝ) ≤ G.degreeIn (csabaA2' G) v := by
  rw [csabaB3_def]
  exact @Finset.mem_filter V _ (Classical.decPred _) (csabaB2 G) v

private lemma csabaB3_subset_csabaB2 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (csabaB3 G) ⊆ (csabaB2 G) := fun _ hv ↦ (mem_csabaB3.mp hv).1

/-- Disjointness of `(csabaA2 G)` and `(csabaB3 G)`. -/
theorem disjoint_csabaA2_csabaB3 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    Disjoint (csabaA2 G) (csabaB3 G) :=
  (csabaA2'_csabaB2_spec (G := G) hcf hN hδ hα).2.1.mono_right ((csabaB3_subset_csabaB2 G))

/-- Lower bound on `#(csabaB3 G)` obtained by discarding low-degree vertices of `(csabaB2 G)`. -/
theorem card_csabaB3_ge {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    (Fintype.card V : ℝ) / 2 - 7 * csabaNu * Fintype.card V - G.indepNum ≤ #(csabaB3 G) := by
  obtain ⟨_, _, _, hreg, _, _, hB₂_ge⟩ := csabaA2'_csabaB2_spec (G := G) hcf hN hδ hα
  exact card_filter_ge_of_isLowerRegularPair hreg hN hα hB₂_ge fun _ ↦ mem_csabaB3

/-- Every vertex in `(csabaB3 G)` has at most `csabaNu * #(csabaB2 G)` neighbors inside
`(csabaB3 G)`. -/
theorem degreeIn_csabaB3_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    ∀ v ∈ (csabaB3 G), (G.degreeIn (csabaB3 G) v : ℝ) ≤ csabaNu * #(csabaB2 G) := by
  intro v hv
  obtain ⟨_, _, _, hreg, hA₂'_ind, _, _⟩ := csabaA2'_csabaB2_spec (G := G) hcf hN hδ hα
  have hA₂'_ne : (csabaA2' G).Nonempty := Finset.card_pos.mp (by omega)
  have hB₃_gt : (Fintype.card V : ℝ) / 3 < #(csabaB3 G) := by
    have h1 := card_csabaB3_ge (G := G) hcf hN hδ hα
    have h2 := indepNum_lt_csabaNu_cube_mul_card hN hα
    have hn_pos : (0 : ℝ) < Fintype.card V := by linarith [ten_thousand_lt_card hN]
    have hcoeff : csabaNu ^ 3 < 1 / 6 - 7 * csabaNu := by rw [csabaNu_def]; norm_num
    nlinarith
  exact degreeIn_subset_le_of_isLowerRegularPair hcf hreg.symm ((csabaB3_subset_csabaB2 G))
    hA₂'_ne hB₃_gt hα hN (mem_csabaB3.mp hv).2

/-! ### 4. Step 4: Balanced Bipartition, Degree Bounds, and Odd-Cycle Freeness -/

/-- Remaining vertices `v ∉ A₂ ∪ B₃` assigned to `A` because `deg(v, B₃) ≥ deg(v, A₂)`. -/
noncomputable def csabaA' {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  let _ : DecidableEq V := Classical.decEq V
  (Finset.univ \ ((csabaA2 G) ∪ (csabaB3 G))).filter fun v ↦
    G.degreeIn (csabaA2 G) v ≤ G.degreeIn (csabaB3 G) v

/-- Definitional characterization of `Papers.arxiv_2503_00644.csabaA'`. -/
theorem csabaA'_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (csabaA' G) = (Finset.univ \ ((csabaA2 G) ∪ (csabaB3 G))).filter fun v ↦
      G.degreeIn (csabaA2 G) v ≤ G.degreeIn (csabaB3 G) v := by
  ext v; let _ : DecidableEq V := Classical.decEq V; simp [csabaA']

@[simp, grind =]
theorem mem_csabaA' {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} :
    v ∈ (csabaA' G) ↔
      v ∉ (csabaA2 G) ∧ v ∉ (csabaB3 G) ∧ G.degreeIn (csabaA2 G) v ≤ G.degreeIn (csabaB3 G) v := by
  let _ : DecidableEq V := Classical.decEq V
  simp [csabaA', and_assoc]

/-- Remaining vertices `v ∉ A₂ ∪ B₃` assigned to `B` because `deg(v, B₃) < deg(v, A₂)`. -/
noncomputable def csabaB' {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  let _ : DecidableEq V := Classical.decEq V
  (Finset.univ \ ((csabaA2 G) ∪ (csabaB3 G))).filter fun v ↦
    G.degreeIn (csabaB3 G) v < G.degreeIn (csabaA2 G) v

/-- Definitional characterization of `Papers.arxiv_2503_00644.csabaB'`. -/
theorem csabaB'_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (csabaB' G) = (Finset.univ \ ((csabaA2 G) ∪ (csabaB3 G))).filter fun v ↦
      G.degreeIn (csabaB3 G) v < G.degreeIn (csabaA2 G) v := by
  ext v; let _ : DecidableEq V := Classical.decEq V; simp [csabaB']

@[simp, grind =]
theorem mem_csabaB' {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} :
    v ∈ (csabaB' G) ↔
      v ∉ (csabaA2 G) ∧ v ∉ (csabaB3 G) ∧ G.degreeIn (csabaB3 G) v < G.degreeIn (csabaA2 G) v := by
  let _ : DecidableEq V := Classical.decEq V
  simp [csabaB', and_assoc]

/-- Left part `A = A₂ ∪ A'` of the Step 4 bipartition. -/
noncomputable def csabaPartA {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  let _ : DecidableEq V := Classical.decEq V
  (csabaA2 G) ∪ (csabaA' G)

/-- Definitional characterization of `Papers.arxiv_2503_00644.csabaPartA`. -/
theorem csabaPartA_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (csabaPartA G) = (csabaA2 G) ∪ (csabaA' G) := by
  ext v; let _ : DecidableEq V := Classical.decEq V; simp [csabaPartA]

@[simp, grind =]
theorem mem_csabaPartA {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} :
    v ∈ (csabaPartA G) ↔ v ∈ (csabaA2 G) ∨ v ∈ (csabaA' G) := by
  let _ : DecidableEq V := Classical.decEq V; simp [csabaPartA]

/-- Right part `B = B₃ ∪ B'` of the Step 4 bipartition. -/
noncomputable def csabaPartB {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V :=
  let _ : DecidableEq V := Classical.decEq V
  (csabaB3 G) ∪ (csabaB' G)

/-- Definitional characterization of `Papers.arxiv_2503_00644.csabaPartB`. -/
theorem csabaPartB_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (csabaPartB G) = (csabaB3 G) ∪ (csabaB' G) := by
  ext v; let _ : DecidableEq V := Classical.decEq V; simp [csabaPartB]

@[simp, grind =]
theorem mem_csabaPartB {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} :
    v ∈ (csabaPartB G) ↔ v ∈ (csabaB3 G) ∨ v ∈ (csabaB' G) := by
  let _ : DecidableEq V := Classical.decEq V; simp [csabaPartB]

/-- `((csabaPartA G), (csabaPartB G))` is a bipartition of `V`. -/
theorem isBipartition_csabaPartA_csabaPartB {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    IsBipartition (csabaPartA G) (csabaPartB G) := by
  have hdisj := disjoint_csabaA2_csabaB3 (G := G) hcf hN hδ hα
  refine ⟨Finset.disjoint_left.mpr fun v hvA hvB ↦ ?_, ?_⟩
  · rcases mem_csabaPartA.mp hvA with hvA2 | hvA' <;>
      rcases mem_csabaPartB.mp hvB with hvB3 | hvB'
    · exact Finset.disjoint_left.mp hdisj hvA2 hvB3
    · exact (mem_csabaB'.mp hvB').1 hvA2
    · exact (mem_csabaA'.mp hvA').2.1 hvB3
    · have h1 := (mem_csabaA'.mp hvA').2.2
      have h2 := (mem_csabaB'.mp hvB').2.2
      omega
  · ext v
    simp only [Finset.mem_union, mem_csabaPartA, mem_csabaPartB, mem_csabaA', mem_csabaB',
      Finset.mem_univ, iff_true]
    by_cases hvA2 : v ∈ (csabaA2 G)
    · exact Or.inl (Or.inl hvA2)
    · by_cases hvB3 : v ∈ (csabaB3 G)
      · exact Or.inr (Or.inl hvB3)
      · rcases le_or_gt (G.degreeIn (csabaA2 G) v) (G.degreeIn (csabaB3 G) v) with h | h
        · exact Or.inl (Or.inr ⟨hvA2, hvB3, h⟩)
        · exact Or.inr (Or.inr ⟨hvA2, hvB3, h⟩)

/-- Removing `(csabaA' G)` from `(csabaPartA G)` recovers `(csabaA2 G)`. -/
theorem csabaPartA_sdiff_csabaA' {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (csabaPartA G) \ (csabaA' G) = (csabaA2 G) := by
  ext v
  simp only [Finset.mem_sdiff, mem_csabaPartA, mem_csabaA']
  tauto

/-- Removing `(csabaB' G)` from `(csabaPartB G)` recovers `(csabaB3 G)`. -/
theorem csabaPartB_sdiff_csabaB' {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (csabaPartB G) \ (csabaB' G) = (csabaB3 G) := by
  ext v
  simp only [Finset.mem_sdiff, mem_csabaPartB, mem_csabaB']
  tauto

private lemma csabaPartA_card_split {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    #(csabaPartA G) = #(csabaA2 G) + #(csabaA' G) ∧
      #(csabaPartB G) = #(csabaB3 G) + #(csabaB' G) := by
  let _ : DecidableEq V := Classical.decEq V
  have hA : Disjoint (csabaA2 G) (csabaA' G) :=
    Finset.disjoint_left.mpr fun _ hvA2 hvA' ↦ (mem_csabaA'.mp hvA').1 hvA2
  have hB : Disjoint (csabaB3 G) (csabaB' G) :=
    Finset.disjoint_left.mpr fun _ hvB3 hvB' ↦ (mem_csabaB'.mp hvB').2.1 hvB3
  rw [csabaPartA_def, csabaPartB_def, Finset.card_union_of_disjoint hA,
    Finset.card_union_of_disjoint hB]
  exact ⟨rfl, rfl⟩

/-- Combined cardinality upper bound `#A' + #B' ≤ 14 ν n + 2 α(G) < 15 ν n`. -/
theorem card_csabaA'_add_card_csabaB'_le_and_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    (#(csabaA' G) : ℝ) + #(csabaB' G) ≤ 14 * csabaNu * Fintype.card V + 2 * G.indepNum ∧
      (#(csabaA' G) : ℝ) + #(csabaB' G) < 15 * csabaNu * Fintype.card V := by
  let _ : DecidableEq V := Classical.decEq V
  have hbip := isBipartition_csabaPartA_csabaPartB (G := G) hcf hN hδ hα
  have hsum : (#(csabaPartA G) : ℝ) + #(csabaPartB G) = Fintype.card V := by
    exact_mod_cast hbip.card_add_card
  obtain ⟨hsplitA, hsplitB⟩ := csabaPartA_card_split (G := G)
  have hsplitAr : (#(csabaPartA G) : ℝ) = #(csabaA2 G) + #(csabaA' G) := by exact_mod_cast hsplitA
  have hsplitBr : (#(csabaPartB G) : ℝ) = #(csabaB3 G) + #(csabaB' G) := by exact_mod_cast hsplitB
  have hA2 := card_csabaA2_ge (G := G) hcf hN hδ hα
  have hB3 := card_csabaB3_ge (G := G) hcf hN hδ hα
  have hle : (#(csabaA' G) : ℝ) + #(csabaB' G) ≤
      14 * csabaNu * Fintype.card V + 2 * G.indepNum := by
    linarith
  have hn_pos : (0 : ℝ) < Fintype.card V := by linarith [ten_thousand_lt_card hN]
  have halp := indepNum_lt_csabaNu_cube_mul_card hN hα
  have hcube : 2 * csabaNu ^ 3 * Fintype.card V ≤ csabaNu * Fintype.card V := by
    rw [csabaNu_def]; linarith
  exact ⟨hle, by linarith⟩

/-- Rough size bounds `(1 / 2 - 7 ν) n - α(G) ≤ #A, #B ≤ (1 / 2 + 7 ν) n + α(G)`. -/
theorem card_csabaPartA_and_csabaPartB_rough_bounds {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    (1 / 2 - 7 * csabaNu) * Fintype.card V - G.indepNum ≤ #(csabaPartA G) ∧
      (#(csabaPartA G) : ℝ) ≤ (1 / 2 + 7 * csabaNu) * Fintype.card V + G.indepNum ∧
      (1 / 2 - 7 * csabaNu) * Fintype.card V - G.indepNum ≤ #(csabaPartB G) ∧
      (#(csabaPartB G) : ℝ) ≤ (1 / 2 + 7 * csabaNu) * Fintype.card V + G.indepNum := by
  let _ : DecidableEq V := Classical.decEq V
  have hbip := isBipartition_csabaPartA_csabaPartB (G := G) hcf hN hδ hα
  have hsum : (#(csabaPartA G) : ℝ) + #(csabaPartB G) = Fintype.card V := by
    exact_mod_cast hbip.card_add_card
  obtain ⟨hsplitA, hsplitB⟩ := csabaPartA_card_split (G := G)
  have hA_ge : (#(csabaA2 G) : ℝ) ≤ #(csabaPartA G) := by
    exact_mod_cast (by omega : #(csabaA2 G) ≤ #(csabaPartA G))
  have hB_ge : (#(csabaB3 G) : ℝ) ≤ #(csabaPartB G) := by
    exact_mod_cast (by omega : #(csabaB3 G) ≤ #(csabaPartB G))
  have hA2 := card_csabaA2_ge (G := G) hcf hN hδ hα
  have hB3 := card_csabaB3_ge (G := G) hcf hN hδ hα
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma degreeIn_other_ge_eleven_div_hundred {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    (∀ v ∈ (csabaPartA G), (11 / 100 : ℝ) * Fintype.card V ≤ G.degreeIn (csabaPartB G) v) ∧
      (∀ u ∈ (csabaPartB G), (11 / 100 : ℝ) * Fintype.card V ≤ G.degreeIn (csabaPartA G) u) := by
  let _ : DecidableEq V := Classical.decEq V
  have hlt15 := (card_csabaA'_add_card_csabaB'_le_and_lt (G := G) hcf hN hδ hα).2
  have hdisjA : Disjoint (csabaA2 G) (csabaA' G) :=
    Finset.disjoint_left.mpr fun _ hvA2 hvA' ↦ (mem_csabaA'.mp hvA').1 hvA2
  have hdisjB : Disjoint (csabaB3 G) (csabaB' G) :=
    Finset.disjoint_left.mpr fun _ hvB3 hvB' ↦ (mem_csabaB'.mp hvB').2.1 hvB3
  have hbip := isBipartition_csabaPartA_csabaPartB (G := G) hcf hN hδ hα
  have hn_pos : (0 : ℝ) < Fintype.card V := by linarith [ten_thousand_lt_card hN]
  have hsplit_deg : ∀ v : V,
      (G.degreeIn (csabaA2 G) v : ℝ) + G.degreeIn (csabaA' G) v +
        G.degreeIn (csabaB3 G) v + G.degreeIn (csabaB' G) v = G.degree v := by
    intro v
    have h1 := hbip.degreeIn_add_degreeIn (G := G) v
    rw [csabaPartA_def, csabaPartB_def, G.degreeIn_union hdisjA, G.degreeIn_union hdisjB,
      ← Nat.add_assoc] at h1
    exact_mod_cast h1
  have hA'_le : ∀ v : V, (G.degreeIn (csabaA' G) v : ℝ) ≤ #(csabaA' G) :=
    fun v ↦ Nat.cast_le.mpr (G.degreeIn_le_card (csabaA' G) v)
  have hB'_le : ∀ v : V, (G.degreeIn (csabaB' G) v : ℝ) ≤ #(csabaB' G) :=
    fun v ↦ Nat.cast_le.mpr (G.degreeIn_le_card (csabaB' G) v)
  have hB3_le_B : ∀ v : V, (G.degreeIn (csabaB3 G) v : ℝ) ≤ G.degreeIn (csabaPartB G) v := fun v ↦
    Nat.cast_le.mpr
      (G.degreeIn_mono_set (by rw [csabaPartB_def]; exact Finset.subset_union_left) v)
  have hA2_le_A : ∀ v : V, (G.degreeIn (csabaA2 G) v : ℝ) ≤ G.degreeIn (csabaPartA G) v := fun v ↦
    Nat.cast_le.mpr
      (G.degreeIn_mono_set (by rw [csabaPartA_def]; exact Finset.subset_union_left) v)
  have hdeg_ge : ∀ v : V, (Fintype.card V : ℝ) / 4 ≤ G.degree v :=
    fun v ↦ hδ.trans (Nat.cast_le.mpr (G.minDegree_le_degree v))
  constructor
  · intro v hvA
    rcases mem_csabaPartA.mp hvA with hvA2 | hvA'
    · have hA2_le : (G.degreeIn (csabaA2 G) v : ℝ) ≤ csabaNu * Fintype.card V := by
        have h1 := degreeIn_csabaA2_le (G := G) hcf hN hδ hα v hvA2
        have h2 : (#(csabaA1 G) : ℝ) ≤ Fintype.card V := by
          exact_mod_cast Finset.card_le_univ (csabaA1 G)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 csabaNu_pos.le)
      have := hsplit_deg v; have := hdeg_ge v; have := hA'_le v; have := hB'_le v
      have := hB3_le_B v; rw [csabaNu_def] at hA2_le hlt15; linarith
    · have hcmp : (G.degreeIn (csabaA2 G) v : ℝ) ≤ G.degreeIn (csabaB3 G) v :=
        Nat.cast_le.mpr (mem_csabaA'.mp hvA').2.2
      have := hsplit_deg v; have := hdeg_ge v; have := hA'_le v; have := hB'_le v
      have := hB3_le_B v; rw [csabaNu_def] at hlt15; linarith
  · intro u huB
    rcases mem_csabaPartB.mp huB with huB3 | huB'
    · have hB3_le : (G.degreeIn (csabaB3 G) u : ℝ) ≤ csabaNu * Fintype.card V := by
        have h1 := degreeIn_csabaB3_le (G := G) hcf hN hδ hα u huB3
        have h2 : (#(csabaB2 G) : ℝ) ≤ Fintype.card V := by
          exact_mod_cast Finset.card_le_univ (csabaB2 G)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 csabaNu_pos.le)
      have := hsplit_deg u; have := hdeg_ge u; have := hA'_le u; have := hB'_le u
      have := hA2_le_A u; rw [csabaNu_def] at hB3_le hlt15; linarith
    · have hcmp : (G.degreeIn (csabaB3 G) u : ℝ) ≤ G.degreeIn (csabaA2 G) u :=
        Nat.cast_le.mpr (mem_csabaB'.mp huB').2.2.le
      have := hsplit_deg u; have := hdeg_ge u; have := hA'_le u; have := hB'_le u
      have := hA2_le_A u; rw [csabaNu_def] at hlt15; linarith

private lemma degreeIn_subset_le_indepNum_of_bipartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma))
    {X Y S : Finset V} (hbip : IsBipartition X Y) (_hS : S ⊆ X)
    (hdegS : ∀ u ∈ S, (G.degreeIn X u : ℝ) < 16 * csabaNu * Fintype.card V)
    (hY_le : (#Y : ℝ) ≤ (1 / 2 + 7 * csabaNu) * Fintype.card V + G.indepNum)
    {v : V} (hvY : (11 / 100 : ℝ) * Fintype.card V ≤ G.degreeIn Y v) :
    G.degreeIn S v ≤ G.indepNum := by
  by_contra! hgt
  rw [G.degreeIn_def] at hgt
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := exists_adj_in_finset_of_indepNum_lt_card hgt
  rw [mem_neighborFinsetIn] at hu₁ hu₂
  have hY_deg : ∀ u ∈ S, (1 / 4 - 16 * csabaNu) * Fintype.card V < G.degreeIn Y u := by
    intro u hu
    have hsplit : (G.degreeIn X u : ℝ) + G.degreeIn Y u = G.degree u := by
      exact_mod_cast hbip.degreeIn_add_degreeIn u
    have hdeg_ge : (Fintype.card V : ℝ) / 4 ≤ G.degree u :=
      hδ.trans (Nat.cast_le.mpr (G.minDegree_le_degree u))
    linarith [hdegS u hu]
  let N₁ : Finset V := G.neighborFinsetIn Y u₁
  let N₂ : Finset V := G.neighborFinsetIn Y u₂
  let Nv : Finset V := G.neighborFinsetIn Y v
  have h12 : #(N₁ ∩ N₂) ≤ G.indepNum := card_inter_neighborFinsetIn_le_indepNum hcf Y hu₁₂
  have hv1 : #(Nv ∩ N₁) ≤ G.indepNum := card_inter_neighborFinsetIn_le_indepNum hcf Y hu₁.2
  have hv2 : #(Nv ∩ N₂) ≤ G.indepNum := card_inter_neighborFinsetIn_le_indepNum hcf Y hu₂.2
  have hU_sub : N₁ ∪ N₂ ⊆ Y :=
    Finset.union_subset (G.neighborFinsetIn_subset Y u₁) (G.neighborFinsetIn_subset Y u₂)
  have hU_card : #(N₁ ∪ N₂) + #(N₁ ∩ N₂) = #N₁ + #N₂ := Finset.card_union_add_card_inter N₁ N₂
  have hsdiff_card : #(Y \ (N₁ ∪ N₂)) + #(N₁ ∪ N₂) = #Y :=
    Finset.card_sdiff_add_card_eq_card hU_sub
  have hsdiff_r : (#(Y \ (N₁ ∪ N₂)) : ℝ) <
      39 * csabaNu * Fintype.card V + 2 * G.indepNum := by
    have h1 := hY_deg u₁ hu₁.1
    have h2 := hY_deg u₂ hu₂.1
    rw [G.degreeIn_def] at h1 h2
    have h12r : (#(N₁ ∩ N₂) : ℝ) ≤ G.indepNum := by exact_mod_cast h12
    have hUr : (#(N₁ ∪ N₂) : ℝ) + #(N₁ ∩ N₂) = #N₁ + #N₂ := by exact_mod_cast hU_card
    have hdr : (#(Y \ (N₁ ∪ N₂)) : ℝ) + #(N₁ ∪ N₂) = #Y := by exact_mod_cast hsdiff_card
    linarith
  have hcov : Nv ⊆ (Y \ (N₁ ∪ N₂)) ∪ ((Nv ∩ N₁) ∪ (Nv ∩ N₂)) := by
    intro y hy
    have hyY : y ∈ Y := G.neighborFinsetIn_subset Y v hy
    by_cases hy1 : y ∈ N₁
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hy1⟩))
    · by_cases hy2 : y ∈ N₂
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, hy2⟩))
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hyY, fun hun ↦
          (Finset.mem_union.mp hun).elim hy1 hy2⟩)
  have hNv_le : #Nv ≤ #(Y \ (N₁ ∪ N₂)) + #(Nv ∩ N₁) + #(Nv ∩ N₂) := by
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le (Nv ∩ N₁) (Nv ∩ N₂)
    omega
  have hNv_r : (#Nv : ℝ) < 39 * csabaNu * Fintype.card V + 4 * G.indepNum := by
    have hNat : (#Nv : ℝ) ≤ #(Y \ (N₁ ∪ N₂)) + #(Nv ∩ N₁) + #(Nv ∩ N₂) := by exact_mod_cast hNv_le
    have hv1r : (#(Nv ∩ N₁) : ℝ) ≤ G.indepNum := by exact_mod_cast hv1
    have hv2r : (#(Nv ∩ N₂) : ℝ) ≤ G.indepNum := by exact_mod_cast hv2
    linarith
  have halp := indepNum_lt_csabaNu_cube_mul_card hN hα
  have hn_pos : (0 : ℝ) < Fintype.card V := by linarith [ten_thousand_lt_card hN]
  have hnum : 39 * csabaNu * Fintype.card V + 4 * (csabaNu ^ 3 * Fintype.card V) ≤
      (11 / 100 : ℝ) * Fintype.card V := by
    rw [csabaNu_def]; linarith
  change (11 / 100 : ℝ) * Fintype.card V ≤ #Nv at hvY
  linarith

/-- Every vertex of `A` has at most `α(G)` neighbors in `A₂ = A \ A'`, and every vertex of `B`
has at most `α(G)` neighbors in `B₃ = B \ B'`. -/
theorem degreeIn_csabaA2_le_indepNum_and_csabaB3 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    (∀ v ∈ (csabaPartA G), G.degreeIn (csabaA2 G) v ≤ G.indepNum) ∧
      (∀ u ∈ (csabaPartB G), G.degreeIn (csabaB3 G) u ≤ G.indepNum) := by
  let _ : DecidableEq V := Classical.decEq V
  have hbip := isBipartition_csabaPartA_csabaPartB (G := G) hcf hN hδ hα
  obtain ⟨_, hA_ub, _, hB_ub⟩ := card_csabaPartA_and_csabaPartB_rough_bounds (G := G) hcf hN hδ hα
  have hlt15 := (card_csabaA'_add_card_csabaB'_le_and_lt (G := G) hcf hN hδ hα).2
  obtain ⟨hdegB, hdegA⟩ := degreeIn_other_ge_eleven_div_hundred (G := G) hcf hN hδ hα
  have hdisjA : Disjoint (csabaA2 G) (csabaA' G) :=
    Finset.disjoint_left.mpr fun _ hvA2 hvA' ↦ (mem_csabaA'.mp hvA').1 hvA2
  have hdisjB : Disjoint (csabaB3 G) (csabaB' G) :=
    Finset.disjoint_left.mpr fun _ hvB3 hvB' ↦ (mem_csabaB'.mp hvB').2.1 hvB3
  constructor
  · intro v hv
    refine degreeIn_subset_le_indepNum_of_bipartition hcf hN hδ hα hbip
      (by rw [csabaPartA_def]; exact Finset.subset_union_left) (fun u hu ↦ ?_) hB_ub (hdegB v hv)
    have hsplit : (G.degreeIn (csabaPartA G) u : ℝ) =
        G.degreeIn (csabaA2 G) u + G.degreeIn (csabaA' G) u := by
      rw [csabaPartA_def, G.degreeIn_union hdisjA]; push_cast; rfl
    have hA1_le : (#(csabaA1 G) : ℝ) ≤ Fintype.card V := by
      exact_mod_cast Finset.card_le_univ (csabaA1 G)
    have hA2_le : (G.degreeIn (csabaA2 G) u : ℝ) ≤ csabaNu * Fintype.card V :=
      (degreeIn_csabaA2_le (G := G) hcf hN hδ hα u hu).trans
        (mul_le_mul_of_nonneg_left hA1_le csabaNu_pos.le)
    have hA'_le : (G.degreeIn (csabaA' G) u : ℝ) ≤ #(csabaA' G) :=
      Nat.cast_le.mpr (G.degreeIn_le_card _ u)
    have hB'_nonneg : (0 : ℝ) ≤ #(csabaB' G) := Nat.cast_nonneg _
    linarith
  · intro u hu
    refine degreeIn_subset_le_indepNum_of_bipartition hcf hN hδ hα hbip.symm
      (by rw [csabaPartB_def]; exact Finset.subset_union_left) (fun w hw ↦ ?_) hA_ub (hdegA u hu)
    have hsplit : (G.degreeIn (csabaPartB G) w : ℝ) =
        G.degreeIn (csabaB3 G) w + G.degreeIn (csabaB' G) w := by
      rw [csabaPartB_def, G.degreeIn_union hdisjB]; push_cast; rfl
    have hB2_le : (#(csabaB2 G) : ℝ) ≤ Fintype.card V := by
      exact_mod_cast Finset.card_le_univ (csabaB2 G)
    have hB3_le : (G.degreeIn (csabaB3 G) w : ℝ) ≤ csabaNu * Fintype.card V :=
      (degreeIn_csabaB3_le (G := G) hcf hN hδ hα w hw).trans
        (mul_le_mul_of_nonneg_left hB2_le csabaNu_pos.le)
    have hB'_le : (G.degreeIn (csabaB' G) w : ℝ) ≤ #(csabaB' G) :=
      Nat.cast_le.mpr (G.degreeIn_le_card _ w)
    have hA'_nonneg : (0 : ℝ) ≤ #(csabaA' G) := Nat.cast_nonneg _
    linarith

/-- Set-difference form of `degreeIn_csabaA2_le_indepNum_and_csabaB3`: every vertex of `A` has at
most `α(G)` neighbors in `A \ A'`, and every vertex of `B` has at most `α(G)` neighbors in
`B \ B'`. -/
theorem degreeIn_csabaPartA_sdiff_le_indepNum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    (∀ v ∈ (csabaPartA G), G.degreeIn ((csabaPartA G) \ (csabaA' G)) v ≤ G.indepNum) ∧
      (∀ u ∈ (csabaPartB G), G.degreeIn ((csabaPartB G) \ (csabaB' G)) u ≤ G.indepNum) := by
  rw [csabaPartA_sdiff_csabaA', csabaPartB_sdiff_csabaB']
  exact degreeIn_csabaA2_le_indepNum_and_csabaB3 (G := G) hcf hN hδ hα

/-- Every vertex of `A` has at most `#A' + α(G) < 16 ν n` neighbors in `A`, and every vertex of
`B` has at most `#B' + α(G) < 16 ν n` neighbors in `B`. -/
theorem degreeIn_csabaPartA_le_card_add_and_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    (∀ v ∈ (csabaPartA G), G.degreeIn (csabaPartA G) v ≤ #(csabaA' G) + G.indepNum) ∧
      ((#(csabaA' G) + G.indepNum : ℕ) : ℝ) < 16 * csabaNu * Fintype.card V ∧
      (∀ u ∈ (csabaPartB G), G.degreeIn (csabaPartB G) u ≤ #(csabaB' G) + G.indepNum) ∧
      ((#(csabaB' G) + G.indepNum : ℕ) : ℝ) < 16 * csabaNu * Fintype.card V := by
  let _ : DecidableEq V := Classical.decEq V
  obtain ⟨hdegA2, hdegB3⟩ := degreeIn_csabaA2_le_indepNum_and_csabaB3 (G := G) hcf hN hδ hα
  have hlt15 := (card_csabaA'_add_card_csabaB'_le_and_lt (G := G) hcf hN hδ hα).2
  have halp := indepNum_lt_csabaNu_cube_mul_card hN hα
  have hn_pos : (0 : ℝ) < Fintype.card V := by linarith [ten_thousand_lt_card hN]
  have hcube : csabaNu ^ 3 * Fintype.card V ≤ csabaNu * Fintype.card V := by
    rw [csabaNu_def]; linarith
  have hdisjA : Disjoint (csabaA2 G) (csabaA' G) :=
    Finset.disjoint_left.mpr fun _ hvA2 hvA' ↦ (mem_csabaA'.mp hvA').1 hvA2
  have hdisjB : Disjoint (csabaB3 G) (csabaB' G) :=
    Finset.disjoint_left.mpr fun _ hvB3 hvB' ↦ (mem_csabaB'.mp hvB').2.1 hvB3
  refine ⟨fun v hv ↦ ?_, ?_, fun u hu ↦ ?_, ?_⟩
  · rw [csabaPartA_def, G.degreeIn_union hdisjA]
    have h1 := G.degreeIn_le_card (csabaA' G) v
    have h2 := hdegA2 v hv
    omega
  · push_cast; linarith [show (0 : ℝ) ≤ #(csabaB' G) from Nat.cast_nonneg _]
  · rw [csabaPartB_def, G.degreeIn_union hdisjB]
    have h1 := G.degreeIn_le_card (csabaB' G) u
    have h2 := hdegB3 u hu
    omega
  · push_cast; linarith [show (0 : ℝ) ≤ #(csabaA' G) from Nat.cast_nonneg _]

/-- Every vertex of `A` has at most `α(G)` neighbors in `A`, and every vertex of `B` has at most
`α(G)` neighbors in `B`. -/
theorem degreeIn_csabaPartA_le_indepNum_and_csabaPartB {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    (∀ v ∈ (csabaPartA G), G.degreeIn (csabaPartA G) v ≤ G.indepNum) ∧
      (∀ u ∈ (csabaPartB G), G.degreeIn (csabaPartB G) u ≤ G.indepNum) := by
  let _ : DecidableEq V := Classical.decEq V
  have hbip := isBipartition_csabaPartA_csabaPartB (G := G) hcf hN hδ hα
  obtain ⟨_, hA_ub, _, hB_ub⟩ := card_csabaPartA_and_csabaPartB_rough_bounds (G := G) hcf hN hδ hα
  obtain ⟨hdegA, hltA, hdegB, hltB⟩ := degreeIn_csabaPartA_le_card_add_and_lt (G := G) hcf hN hδ hα
  obtain ⟨hotherB, hotherA⟩ := degreeIn_other_ge_eleven_div_hundred (G := G) hcf hN hδ hα
  refine ⟨fun v hv ↦ ?_, fun u hu ↦ ?_⟩
  · refine degreeIn_subset_le_indepNum_of_bipartition hcf hN hδ hα hbip Subset.rfl
      (fun w hw ↦ ?_) hB_ub (hotherB v hv)
    have hw_le : (G.degreeIn (csabaPartA G) w : ℝ) ≤ (#(csabaA' G) + G.indepNum : ℕ) :=
      Nat.cast_le.mpr (hdegA w hw)
    exact hw_le.trans_lt hltA
  · refine degreeIn_subset_le_indepNum_of_bipartition hcf hN hδ hα hbip.symm Subset.rfl
      (fun w hw ↦ ?_) hA_ub (hotherA u hu)
    have hw_le : (G.degreeIn (csabaPartB G) w : ℝ) ≤ (#(csabaB' G) + G.indepNum : ℕ) :=
      Nat.cast_le.mpr (hdegB w hw)
    exact hw_le.trans_lt hltB

/-- Every `v ∈ A'` has at least `n / 9` neighbors in `B₃`, and every `u ∈ B'` has at least `n / 9`
neighbors in `A₂`. -/
theorem degreeIn_csabaB3_ge_div_nine_and_csabaA2 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    (∀ v ∈ (csabaA' G), (Fintype.card V : ℝ) / 9 ≤ G.degreeIn (csabaB3 G) v) ∧
      (∀ u ∈ (csabaB' G), (Fintype.card V : ℝ) / 9 ≤ G.degreeIn (csabaA2 G) u) := by
  let _ : DecidableEq V := Classical.decEq V
  have hbip := isBipartition_csabaPartA_csabaPartB (G := G) hcf hN hδ hα
  obtain ⟨hdegA, hdegB⟩ := degreeIn_csabaPartA_le_indepNum_and_csabaPartB (G := G) hcf hN hδ hα
  have hlt15 := (card_csabaA'_add_card_csabaB'_le_and_lt (G := G) hcf hN hδ hα).2
  have halp := indepNum_lt_csabaNu_cube_mul_card hN hα
  have hn_pos : (0 : ℝ) < Fintype.card V := by linarith [ten_thousand_lt_card hN]
  have hdisjA : Disjoint (csabaA2 G) (csabaA' G) :=
    Finset.disjoint_left.mpr fun _ hvA2 hvA' ↦ (mem_csabaA'.mp hvA').1 hvA2
  have hdisjB : Disjoint (csabaB3 G) (csabaB' G) :=
    Finset.disjoint_left.mpr fun _ hvB3 hvB' ↦ (mem_csabaB'.mp hvB').2.1 hvB3
  have hnum : (Fintype.card V : ℝ) / 9 ≤
      (1 / 4 - 15 * csabaNu - csabaNu ^ 3) * Fintype.card V := by
    rw [csabaNu_def]; linarith
  constructor
  · intro v hvA'
    have hvA : v ∈ (csabaPartA G) := mem_csabaPartA.mpr (Or.inr hvA')
    have h1 : (G.degreeIn (csabaPartA G) v : ℝ) + G.degreeIn (csabaB3 G) v +
        G.degreeIn (csabaB' G) v = G.degree v := by
      have h := hbip.degreeIn_add_degreeIn (G := G) v
      rw [csabaPartB_def, G.degreeIn_union hdisjB, ← Nat.add_assoc] at h
      exact_mod_cast h
    have hdeg_ge : (Fintype.card V : ℝ) / 4 ≤ G.degree v :=
      hδ.trans (Nat.cast_le.mpr (G.minDegree_le_degree v))
    have hA_le : (G.degreeIn (csabaPartA G) v : ℝ) ≤ G.indepNum := Nat.cast_le.mpr (hdegA v hvA)
    have hB'_le : (G.degreeIn (csabaB' G) v : ℝ) ≤ #(csabaB' G) :=
      Nat.cast_le.mpr (G.degreeIn_le_card (csabaB' G) v)
    have hA'_nonneg : (0 : ℝ) ≤ #(csabaA' G) := Nat.cast_nonneg _
    linarith
  · intro u huB'
    have huB : u ∈ (csabaPartB G) := mem_csabaPartB.mpr (Or.inr huB')
    have h1 : (G.degreeIn (csabaA2 G) u : ℝ) + G.degreeIn (csabaA' G) u +
        G.degreeIn (csabaPartB G) u = G.degree u := by
      have h := hbip.degreeIn_add_degreeIn (G := G) u
      rw [csabaPartA_def, G.degreeIn_union hdisjA] at h
      exact_mod_cast h
    have hdeg_ge : (Fintype.card V : ℝ) / 4 ≤ G.degree u :=
      hδ.trans (Nat.cast_le.mpr (G.minDegree_le_degree u))
    have hB_le : (G.degreeIn (csabaPartB G) u : ℝ) ≤ G.indepNum := Nat.cast_le.mpr (hdegB u huB)
    have hA'_le : (G.degreeIn (csabaA' G) u : ℝ) ≤ #(csabaA' G) :=
      Nat.cast_le.mpr (G.degreeIn_le_card (csabaA' G) u)
    have hB'_nonneg : (0 : ℝ) ≤ #(csabaB' G) := Nat.cast_nonneg _
    linarith

/-- Part-size bounds `n / 2 - 3 α(G) ≤ #A, #B ≤ n / 2 + 3 α(G)`. -/
theorem card_csabaPartA_and_csabaPartB_bounds {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    (Fintype.card V : ℝ) / 2 - 3 * G.indepNum ≤ #(csabaPartA G) ∧
      (#(csabaPartA G) : ℝ) ≤ (Fintype.card V : ℝ) / 2 + 3 * G.indepNum ∧
      (Fintype.card V : ℝ) / 2 - 3 * G.indepNum ≤ #(csabaPartB G) ∧
      (#(csabaPartB G) : ℝ) ≤ (Fintype.card V : ℝ) / 2 + 3 * G.indepNum := by
  let _ : DecidableEq V := Classical.decEq V
  have hbip := isBipartition_csabaPartA_csabaPartB (G := G) hcf hN hδ hα
  have hsum : (#(csabaPartA G) : ℝ) + #(csabaPartB G) = Fintype.card V := by
    exact_mod_cast hbip.card_add_card
  obtain ⟨hdegA, hdegB⟩ := degreeIn_csabaPartA_le_indepNum_and_csabaPartB (G := G) hcf hN hδ hα
  obtain ⟨hA_ge, _, hB_ge, _⟩ := card_csabaPartA_and_csabaPartB_rough_bounds (G := G) hcf hN hδ hα
  have halp := indepNum_lt_csabaNu_cube_mul_card hN hα
  have hn_pos : (0 : ℝ) < Fintype.card V := by linarith [ten_thousand_lt_card hN]
  have hgt_ind : ∀ {X : Finset V},
      (1 / 2 - 7 * csabaNu) * Fintype.card V - G.indepNum ≤ #X → G.indepNum < #X := by
    intro X hX
    have hcoeff : 2 * csabaNu ^ 3 < 1 / 2 - 7 * csabaNu := by rw [csabaNu_def]; norm_num
    have hlt : (G.indepNum : ℝ) < #X := by nlinarith
    exact_mod_cast hlt
  have hpart_ge : ∀ {X Y : Finset V}, IsBipartition X Y → G.indepNum < #X →
      (∀ v ∈ X, G.degreeIn X v ≤ G.indepNum) →
      (Fintype.card V : ℝ) / 2 - 3 * G.indepNum ≤ #Y := by
    intro X Y hXY hX_ind hdegX
    obtain ⟨u, hu, v, hv, huv⟩ := exists_adj_in_finset_of_indepNum_lt_card hX_ind
    have hsum_Y := degreeIn_add_degreeIn_le_card_add_indepNum hcf Y huv
    have hsplit_u : (G.degreeIn X u : ℝ) + G.degreeIn Y u = G.degree u := by
      exact_mod_cast hXY.degreeIn_add_degreeIn u
    have hsplit_v : (G.degreeIn X v : ℝ) + G.degreeIn Y v = G.degree v := by
      exact_mod_cast hXY.degreeIn_add_degreeIn v
    have hdu_le : (G.degreeIn X u : ℝ) ≤ G.indepNum := Nat.cast_le.mpr (hdegX u hu)
    have hdv_le : (G.degreeIn X v : ℝ) ≤ G.indepNum := Nat.cast_le.mpr (hdegX v hv)
    have hdu : (Fintype.card V : ℝ) / 4 ≤ G.degree u :=
      hδ.trans (Nat.cast_le.mpr (G.minDegree_le_degree u))
    have hdv : (Fintype.card V : ℝ) / 4 ≤ G.degree v :=
      hδ.trans (Nat.cast_le.mpr (G.minDegree_le_degree v))
    have hsum_Yr : (G.degreeIn Y u : ℝ) + G.degreeIn Y v ≤ #Y + G.indepNum := by
      exact_mod_cast hsum_Y
    linarith
  have hB_low := hpart_ge hbip (hgt_ind hA_ge) hdegA
  have hA_low := hpart_ge hbip.symm (hgt_ind hB_ge) hdegB
  exact ⟨hA_low, by linarith, hB_low, by linarith⟩

/-- Existence of a nonnegative integer `k ≤ 3 α(G)` such that `n / 2 - k ≤ #A, #B ≤ n / 2 + k`.
-/
theorem exists_nat_le_three_mul_indepNum_card_csabaPart {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    ∃ k : ℕ, k ≤ 3 * G.indepNum ∧
      (Fintype.card V : ℝ) / 2 - k ≤ #(csabaPartA G) ∧
      (#(csabaPartA G) : ℝ) ≤ (Fintype.card V : ℝ) / 2 + k ∧
      (Fintype.card V : ℝ) / 2 - k ≤ #(csabaPartB G) ∧
      (#(csabaPartB G) : ℝ) ≤ (Fintype.card V : ℝ) / 2 + k := by
  let _ : DecidableEq V := Classical.decEq V
  have hsum : (#(csabaPartA G) : ℝ) + #(csabaPartB G) = Fintype.card V := by
    exact_mod_cast (isBipartition_csabaPartA_csabaPartB (G := G) hcf hN hδ hα).card_add_card
  obtain ⟨hAl, hAu, _, _⟩ := card_csabaPartA_and_csabaPartB_bounds (G := G) hcf hN hδ hα
  let k : ℕ := ⌈|(#(csabaPartA G) : ℝ) - Fintype.card V / 2|⌉₊
  have hk_le : k ≤ 3 * G.indepNum := by
    refine Nat.ceil_le.mpr ?_
    rw [Nat.cast_mul, Nat.cast_ofNat, abs_sub_le_iff]
    constructor <;> linarith
  have hk_ge : |(#(csabaPartA G) : ℝ) - Fintype.card V / 2| ≤ k := Nat.le_ceil _
  rw [abs_sub_le_iff] at hk_ge
  exact ⟨k, hk_le, by linarith, by linarith, by linarith, by linarith⟩

private lemma card_sdiff_neighborFinsetIn_le_seven_mul_indepNum {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    {X Y : Finset V} (hbip : IsBipartition X Y)
    (hdegX : ∀ v ∈ X, G.degreeIn X v ≤ G.indepNum)
    (hY_ub : (#Y : ℝ) ≤ Fintype.card V / 2 + 3 * G.indepNum)
    {u₀ u₁ u₂ : V} (hu₀ : u₀ ∈ X) (hu₁ : u₁ ∈ X) (_hu₂ : u₂ ∈ X)
    (h01 : G.Adj u₀ u₁) (h12 : G.Adj u₁ u₂) :
    (#(G.neighborFinsetIn Y u₂ \ G.neighborFinsetIn Y u₀) : ℝ) ≤ 7 * G.indepNum := by
  let H₀ := G.neighborFinsetIn Y u₀
  let H₁ := G.neighborFinsetIn Y u₁
  let H₂ := G.neighborFinsetIn Y u₂
  have hH_ge : ∀ u ∈ X, (Fintype.card V : ℝ) / 4 - G.indepNum ≤ #(G.neighborFinsetIn Y u) := by
    intro u hu
    have hsplit : (G.degreeIn X u : ℝ) + G.degreeIn Y u = G.degree u := by
      exact_mod_cast hbip.degreeIn_add_degreeIn u
    have hdu : (Fintype.card V : ℝ) / 4 ≤ G.degree u :=
      hδ.trans (Nat.cast_le.mpr (G.minDegree_le_degree u))
    have hX_le : (G.degreeIn X u : ℝ) ≤ G.indepNum := Nat.cast_le.mpr (hdegX u hu)
    rw [← G.degreeIn_def]
    linarith
  have h01_inter : (#(H₀ ∩ H₁) : ℝ) ≤ G.indepNum := by
    exact_mod_cast card_inter_neighborFinsetIn_le_indepNum hcf Y h01
  have h12_inter : (#(H₁ ∩ H₂) : ℝ) ≤ G.indepNum := by
    exact_mod_cast card_inter_neighborFinsetIn_le_indepNum hcf Y h12
  have hU_sub : H₀ ∪ H₁ ⊆ Y :=
    Finset.union_subset (G.neighborFinsetIn_subset Y u₀) (G.neighborFinsetIn_subset Y u₁)
  have hU_card : (#(H₀ ∪ H₁) : ℝ) + #(H₀ ∩ H₁) = #H₀ + #H₁ := by
    exact_mod_cast Finset.card_union_add_card_inter H₀ H₁
  have hsdiff_Y : (#(Y \ (H₀ ∪ H₁)) : ℝ) + #(H₀ ∪ H₁) = #Y := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hU_sub
  have hsdiff_Y_le : (#(Y \ (H₀ ∪ H₁)) : ℝ) ≤ 6 * G.indepNum := by
    linarith [hH_ge u₀ hu₀, hH_ge u₁ hu₁]
  have hcov : H₂ \ H₀ ⊆ (Y \ (H₀ ∪ H₁)) ∪ (H₁ ∩ H₂) := by
    intro y hy
    rw [Finset.mem_sdiff] at hy
    have hyY : y ∈ Y := G.neighborFinsetIn_subset Y u₂ hy.1
    by_cases hy1 : y ∈ H₁
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy1, hy.1⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hyY, fun hun ↦
        (Finset.mem_union.mp hun).elim hy.2 hy1⟩)
  have hcard_le : (#(H₂ \ H₀) : ℝ) ≤ #(Y \ (H₀ ∪ H₁)) + #(H₁ ∩ H₂) := by
    exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  linarith

private lemma free_odd_cycles_of_part {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma))
    {X Y : Finset V} (hbip : IsBipartition X Y)
    (hdegX : ∀ v ∈ X, G.degreeIn X v ≤ G.indepNum)
    (hY_ub : (#Y : ℝ) ≤ Fintype.card V / 2 + 3 * G.indepNum) :
    ∀ k ∈ ({3, 5, 7} : Finset ℕ), (cycleGraph k).Free (G.induce (X : Set V)) := by
  have hstep : ∀ {u₀ u₁ u₂ : V}, u₀ ∈ X → u₁ ∈ X → u₂ ∈ X → G.Adj u₀ u₁ → G.Adj u₁ u₂ →
      (#(G.neighborFinsetIn Y u₂ \ G.neighborFinsetIn Y u₀) : ℝ) ≤ 7 * G.indepNum :=
    fun hu₀ hu₁ hu₂ h01 h12 ↦
      card_sdiff_neighborFinsetIn_le_seven_mul_indepNum hcf hδ hbip hdegX hY_ub hu₀ hu₁ hu₂ h01 h12
  have hH_ge : ∀ u ∈ X, (Fintype.card V : ℝ) / 4 - G.indepNum ≤ #(G.neighborFinsetIn Y u) := by
    intro u hu
    have hsplit : (G.degreeIn X u : ℝ) + G.degreeIn Y u = G.degree u := by
      exact_mod_cast hbip.degreeIn_add_degreeIn u
    have hdu : (Fintype.card V : ℝ) / 4 ≤ G.degree u :=
      hδ.trans (Nat.cast_le.mpr (G.minDegree_le_degree u))
    have hX_le : (G.degreeIn X u : ℝ) ≤ G.indepNum := Nat.cast_le.mpr (hdegX u hu)
    rw [← G.degreeIn_def]
    linarith
  have h22_contra : ∀ {a b : V}, a ∈ X → b ∈ X → G.Adj b a →
      (#(G.neighborFinsetIn Y b \ G.neighborFinsetIn Y a) : ℝ) ≤ 21 * G.indepNum → False := by
    intro a b ha hb hba hdiff
    let Ha := G.neighborFinsetIn Y a
    let Hb := G.neighborFinsetIn Y b
    have h_inter : (#(Hb ∩ Ha) : ℝ) ≤ G.indepNum := by
      exact_mod_cast card_inter_neighborFinsetIn_le_indepNum hcf Y hba
    have hsplit : (#(Hb \ Ha) : ℝ) + #(Hb ∩ Ha) = #Hb := by
      exact_mod_cast Finset.card_sdiff_add_card_inter Hb Ha
    have hHb_ge := hH_ge b hb
    have halp := indepNum_lt_csabaNu_cube_mul_card hN hα
    have hn_pos : (0 : ℝ) < Fintype.card V := by linarith [ten_thousand_lt_card hN]
    have hnum : 23 * (csabaNu ^ 3 * Fintype.card V) < (Fintype.card V : ℝ) / 4 := by
      rw [csabaNu_def]; linarith
    linarith
  have hsdiff_tri : ∀ A B C : Finset V, (#(A \ C) : ℝ) ≤ #(A \ B) + #(B \ C) := by
    intro A B C
    have hsub : A \ C ⊆ (A \ B) ∪ (B \ C) := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      by_cases hxB : x ∈ B
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxB, hx.2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx.1, hxB⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  intro k hk ⟨f⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · have h01 : G.Adj (f 0).1 (f 1).1 := f.toHom.map_adj (by decide)
    have h12 : G.Adj (f 1).1 (f 2).1 := f.toHom.map_adj (by decide)
    have h20 : G.Adj (f 2).1 (f 0).1 := f.toHom.map_adj (by decide)
    have hd := hstep (f 0).2 (f 1).2 (f 2).2 h01 h12
    have hnonneg : (0 : ℝ) ≤ G.indepNum := Nat.cast_nonneg G.indepNum
    exact h22_contra (f 0).2 (f 2).2 h20 (by linarith)
  · have h01 : G.Adj (f 0).1 (f 1).1 := f.toHom.map_adj (by decide)
    have h12 : G.Adj (f 1).1 (f 2).1 := f.toHom.map_adj (by decide)
    have h23 : G.Adj (f 2).1 (f 3).1 := f.toHom.map_adj (by decide)
    have h34 : G.Adj (f 3).1 (f 4).1 := f.toHom.map_adj (by decide)
    have h40 : G.Adj (f 4).1 (f 0).1 := f.toHom.map_adj (by decide)
    have hle := hsdiff_tri (G.neighborFinsetIn Y (f 4).1) (G.neighborFinsetIn Y (f 2).1)
      (G.neighborFinsetIn Y (f 0).1)
    have hd1 := hstep (f 0).2 (f 1).2 (f 2).2 h01 h12
    have hd2 := hstep (f 2).2 (f 3).2 (f 4).2 h23 h34
    have hnonneg : (0 : ℝ) ≤ G.indepNum := Nat.cast_nonneg G.indepNum
    exact h22_contra (f 0).2 (f 4).2 h40 (by linarith)
  · have h01 : G.Adj (f 0).1 (f 1).1 := f.toHom.map_adj (by decide)
    have h12 : G.Adj (f 1).1 (f 2).1 := f.toHom.map_adj (by decide)
    have h23 : G.Adj (f 2).1 (f 3).1 := f.toHom.map_adj (by decide)
    have h34 : G.Adj (f 3).1 (f 4).1 := f.toHom.map_adj (by decide)
    have h45 : G.Adj (f 4).1 (f 5).1 := f.toHom.map_adj (by decide)
    have h56 : G.Adj (f 5).1 (f 6).1 := f.toHom.map_adj (by decide)
    have h60 : G.Adj (f 6).1 (f 0).1 := f.toHom.map_adj (by decide)
    have hle1 := hsdiff_tri (G.neighborFinsetIn Y (f 6).1) (G.neighborFinsetIn Y (f 4).1)
      (G.neighborFinsetIn Y (f 0).1)
    have hle2 := hsdiff_tri (G.neighborFinsetIn Y (f 4).1) (G.neighborFinsetIn Y (f 2).1)
      (G.neighborFinsetIn Y (f 0).1)
    have hd1 := hstep (f 0).2 (f 1).2 (f 2).2 h01 h12
    have hd2 := hstep (f 2).2 (f 3).2 (f 4).2 h23 h34
    have hd3 := hstep (f 4).2 (f 5).2 (f 6).2 h45 h56
    exact h22_contra (f 0).2 (f 6).2 h60 (by linarith)

/-- Neither `G[A]` nor `G[B]` contains a cycle of length `3`, `5`, or `7`. -/
theorem free_odd_cycles_induce_csabaPartA_and_csabaPartB {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    (∀ k ∈ ({3, 5, 7} : Finset ℕ), (cycleGraph k).Free (G.induce ((csabaPartA G) : Set V))) ∧
      (∀ k ∈ ({3, 5, 7} : Finset ℕ), (cycleGraph k).Free (G.induce ((csabaPartB G) : Set V))) := by
  let _ : DecidableEq V := Classical.decEq V
  have hbip := isBipartition_csabaPartA_csabaPartB (G := G) hcf hN hδ hα
  obtain ⟨hdegA, hdegB⟩ := degreeIn_csabaPartA_le_indepNum_and_csabaPartB (G := G) hcf hN hδ hα
  obtain ⟨_, hAu, _, hBu⟩ := card_csabaPartA_and_csabaPartB_bounds (G := G) hcf hN hδ hα
  exact ⟨free_odd_cycles_of_part hcf hN hδ hα hbip hdegA hBu,
    free_odd_cycles_of_part hcf hN hδ hα hbip.symm hdegB hAu⟩

/-- Both `G[A]` and `G[B]` are `{C₃, C₅}`-free. -/
theorem isC3C5Free_induce_csabaPartA_and_csabaPartB {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    (G.induce ((csabaPartA G) : Set V)).IsC3C5Free ∧
      (G.induce ((csabaPartB G) : Set V)).IsC3C5Free := by
  obtain ⟨hA, hB⟩ := free_odd_cycles_induce_csabaPartA_and_csabaPartB (G := G) hcf hN hδ hα
  exact ⟨isC3C5Free_of_free_c3_c5 (hA 3 (by decide)) (hA 5 (by decide)),
    isC3C5Free_of_free_c3_c5 (hB 3 (by decide)) (hB 5 (by decide))⟩

/-- Both `G[A]` and `G[B]` are triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_three_induce_csabaPartA_and_csabaPartB {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    (G.induce ((csabaPartA G) : Set V)).CliqueFree 3 ∧
      (G.induce ((csabaPartB G) : Set V)).CliqueFree 3 := by
  obtain ⟨hA, hB⟩ := isC3C5Free_induce_csabaPartA_and_csabaPartB (G := G) hcf hN hδ hα
  rw [cliqueFree_three_iff_not_hasInducedCycle_three,
    cliqueFree_three_iff_not_hasInducedCycle_three]
  exact ⟨hA.1, hB.1⟩

/-- Both `G[A]` and `G[B]` have extended odd girth at least `9`. -/
theorem nine_le_eoddGirth_induce_csabaPartA_and_csabaPartB {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 4) (hN : Real.sqrt csabaN ≤ Fintype.card V)
    (hδ : (Fintype.card V : ℝ) / 4 ≤ G.minDegree)
    (hα : (G.indepNum : ℝ) / Fintype.card V ≤ Real.sqrt (2 * csabaGamma)) :
    9 ≤ (G.induce ((csabaPartA G) : Set V)).eoddGirth ∧
      9 ≤ (G.induce ((csabaPartB G) : Set V)).eoddGirth := by
  obtain ⟨hA, hB⟩ := free_odd_cycles_induce_csabaPartA_and_csabaPartB (G := G) hcf hN hδ hα
  have haux : ∀ (S : Finset V),
      (∀ k ∈ ({3, 5, 7} : Finset ℕ), (cycleGraph k).Free (G.induce (S : Set V))) →
        9 ≤ (G.induce (S : Set V)).eoddGirth := by
    intro S hfree
    rw [le_eoddGirth]
    intro a w hw hodd
    have h3 := hw.three_le_length
    by_contra! hlt
    have hlt9 : w.length < 9 := ENat.natCast_lt_natCast.mp hlt
    obtain ⟨m, hm⟩ := hodd
    have hmem : w.length ∈ ({3, 5, 7} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hcont : cycleGraph w.length ⊑ G.induce (S : Set V) :=
      (cycleGraph_isContained_iff (by omega : 2 < w.length)).mpr ⟨a, w, hw, rfl⟩
    exact hfree w.length hmem hcont
  exact ⟨haux (csabaPartA G) hA, haux (csabaPartB G) hB⟩

end Papers.arxiv_2503_00644
