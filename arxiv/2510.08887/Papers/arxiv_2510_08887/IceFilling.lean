/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Mingyao Cui, "Observation
   Matrix Design for Densifying MIMO Channel Estimation via 2D Ice Filling", arXiv:2510.08887
   (v1), https://arxiv.org/abs/2510.08887v1, DOI: https://doi.org/10.1109/TSP.2026.3657342. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_08887/README.md.
-/

public import PaperLib.Optimization.Waterfilling
public import Papers.arxiv_2510_08887.Defs
public import Papers.arxiv_2510_08887.SpectralRecursion

import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.Analysis.Matrix.UnitarySVD
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# 2D Ice Filling, Linear-Search Optimality, and Ideal Water-Filling Upper Bound

Formalization of Algorithm 2's global optimality, Algorithm 1's inductive posterior covariance
and cumulative mutual-information trajectory, the additive ice-level update identity, the ideal
water-filling relaxation upper bound and unconditional top-`K` attainability, the worked `3 × 5`
greedy trajectory and ideal water level, and the specialization to 1D receive ice filling from
Zhang and Cui (*Observation Matrix Design for Densifying MIMO Channel Estimation via 2D Ice
Filling*, `arXiv:2510.08887v1`, DOI `10.1109/TSP.2026.3657342`), verified under standard Lean
axioms. All declarations live inside `namespace Papers.arxiv_2510_08887`.

## Main declarations

- **Linear-search eigenvalue selection**: `eigSelRowOrderList_perm`, `eigSelRowOrderList_nodup`,
  `eigSelRowOrderList_pairwise`, `card_topKIndicesFin`, `sum_le_sum_topKIndicesFin`,
  `topKIndicesFin_eq_of_lt`, `eigSelObjective_le_eigSelReceiveChoice`,
  `eigSelObjective_le_eigSelBestTx`, `eigSelChoice_isOptimal`.
- **Greedy 2DIF invariants & cumulative MI**: `iceLevel_iceStep`, `greedy2DIFState_pos`,
  `greedy2DIFState_antitone`, `iceLevel_greedy2DIFState_succ`, `selectionCount`,
  `iceLevel_greedy2DIFState_eq_add_selectionCount`, `sum_selectionCount`,
  `eigSelReceiveEmbedding`, `greedy2DIFPrecoder_normSq`,
  `greedy2DIFCombiner_conjTranspose_mul_self`, `posteriorKernel_greedy2DIF`,
  `whiteNoiseMIBits_greedy2DIF`.
- **Ideal water-filling relaxation**: `trace_obsMatrix_mul_conjTranspose`,
  `trace_obsBlockMatrix_mul_conjTranspose`, `posDef_re_det_le_prod_re_diag`,
  `whiteNoiseMIBits_le_waterfilling`, `existsUnique_idealWaterfilling_upper_bound`,
  `topKWaterfillingObs`, `whiteNoiseMIBits_le_topK_waterfilling`,
  `topKWaterfillingObs_spec`, `existsUnique_topK_waterfilling_mimo`.
- **Worked `3 × 5` trajectory & water level**: `ex2InitIce`, `ex2Lam0`, `ex2_greedy_steps`,
  `ex2_final_ice_table`, `ex2_waterLevelTotal`, `ex2_waterLevel_approx`.
- **1D IF specialization & multi-RF comparison**: `eigSelBestTx_eq_zero_of_one`,
  `greedy2DIF_one_tx_rf_step`, `exists_if1D_duplicate_vs_2dif_orthogonal`.

## Source correspondence

- Linear search for eigenvalue selection (`alg:TS_eig`, `eq:problem_t+1_reorg`,
  `eq:optimal_v_W_t+1`): Section III.B (`L1099-1168`).
- Greedy 2DIF algorithm, posterior trajectory, and additive ice-level increment (`alg:2DIF`,
  `eq:Sigma_t_definition`, `eq:lambda_update`, `eq:lambda_update_new`): Section III.A--C.2
  (`L679-715`, `L1053-1071`, `L1252-1322`).
- Ideal water-filling relaxation (`eq:problem_t+1_relax`, `eq:opt_solution_wf`, Footnote 2):
  Section III.C.1 (`L1192-1250`).
- Worked `3 × 5` execution example and ideal water level `β ≈ 4.31` (exact `603 / 140`): Example 2
  and Figure 2(b) (`L1171-1186`, `L1343-1365`, with `Fin 5` indexing the five rows of Figure 2(b)
  bottom-to-top).
- Specialization to 1D IF (`N_T = 1, N_RF = 1, P = 1`) and duplicate-combiner phenomenon vs
  orthogonal multi-RF 2DIF: Section III.C.3 (`L1428-1476`).

## Formalization Notes

None. (In Example 2, the reported water level `β = 4.31` is the two-decimal rounding of the exact
rational water level `603 / 140 = 4.3071428...`.)
-/

public section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2510_08887

/-! ### 1. Linear-Search Eigenvalue Selection Optimality -/

section EigenSelectionOptimality

/-- `eigSelRowOrderList row` is a permutation of `List.finRange N_R`. -/
theorem eigSelRowOrderList_perm {N_R : ℕ} (row : Fin N_R → ℝ) :
    (eigSelRowOrderList row).Perm (List.finRange N_R) := by
  rw [eigSelRowOrderList_def]; exact List.mergeSort_perm _ _

/-- `eigSelRowOrderList row` contains no duplicate indices. -/
theorem eigSelRowOrderList_nodup {N_R : ℕ} (row : Fin N_R → ℝ) :
    (eigSelRowOrderList row).Nodup :=
  (eigSelRowOrderList_perm row).nodup_iff.mpr (List.nodup_finRange N_R)

/-- Every index `i : Fin N_R` appears in `eigSelRowOrderList row`. -/
theorem mem_eigSelRowOrderList {N_R : ℕ} (row : Fin N_R → ℝ) (i : Fin N_R) :
    i ∈ eigSelRowOrderList row :=
  (eigSelRowOrderList_perm row).mem_iff.mpr (List.mem_finRange i)

/-- The length of `eigSelRowOrderList row` equals `N_R`. -/
@[simp]
theorem eigSelRowOrderList_length {N_R : ℕ} (row : Fin N_R → ℝ) :
    (eigSelRowOrderList row).length = N_R := by
  rw [(eigSelRowOrderList_perm row).length_eq, List.length_finRange]

/-- Tie-broken descending pairwise order of `eigSelRowOrderList row`. -/
theorem eigSelRowOrderList_pairwise_tiebreak {N_R : ℕ} (row : Fin N_R → ℝ) :
    (eigSelRowOrderList row).Pairwise
      (fun i j ↦ row j < row i ∨ row i = row j ∧ i.1 ≤ j.1) := by
  have : Std.Total (fun i j : Fin N_R ↦ row j < row i ∨ row i = row j ∧ i.1 ≤ j.1) :=
    ⟨fun i j ↦ by
      rcases lt_trichotomy (row j) (row i) with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · rcases le_total i.1 j.1 with hij | hji
        · exact Or.inl (Or.inr ⟨heq.symm, hij⟩)
        · exact Or.inr (Or.inr ⟨heq, hji⟩)
      · exact Or.inr (Or.inl hgt)⟩
  have : IsTrans (Fin N_R) (fun i j ↦ row j < row i ∨ row i = row j ∧ i.1 ≤ j.1) :=
    ⟨fun a b c hab hbc ↦ by
      rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hbc with h2 | ⟨e2, l2⟩
      · exact Or.inl (lt_trans h2 h1)
      · exact Or.inl (e2 ▸ h1)
      · exact Or.inl (e1.symm ▸ h2)
      · exact Or.inr ⟨e1.trans e2, le_trans l1 l2⟩⟩
  have hdec : (fun i j : Fin N_R ↦
      @decide (row j < row i ∨ row i = row j ∧ i.1 ≤ j.1) (Classical.propDecidable _)) =
      (fun i j : Fin N_R ↦ @decide (row j < row i ∨ row i = row j ∧ i.1 ≤ j.1) instDecidableOr) :=
    by funext i j; congr 1
  rw [eigSelRowOrderList_def, hdec]
  exact List.pairwise_mergeSort'
    (fun i j : Fin N_R ↦ row j < row i ∨ row i = row j ∧ i.1 ≤ j.1) (List.finRange N_R)

/-- `eigSelRowOrderList row` is sorted in nonincreasing order of `row`. -/
theorem eigSelRowOrderList_pairwise {N_R : ℕ} (row : Fin N_R → ℝ) :
    (eigSelRowOrderList row).Pairwise (fun i j ↦ row j ≤ row i) :=
  (eigSelRowOrderList_pairwise_tiebreak row).imp fun h ↦
    h.elim (fun hlt ↦ hlt.le) (fun ⟨heq, _⟩ ↦ heq.symm.le)

/-- `eigSelReceiveList lam N_RF nT` has no duplicate receive indices. -/
theorem eigSelReceiveList_nodup {N_T N_R : ℕ} (lam : Fin N_T → Fin N_R → ℝ)
    (N_RF : ℕ) (nT : Fin N_T) : (eigSelReceiveList lam N_RF nT).Nodup := by
  rw [eigSelReceiveList_def]; exact (eigSelRowOrderList_nodup (lam nT)).take

/-- `eigSelReceiveList lam N_RF nT` has length `min N_RF N_R`. -/
@[simp]
theorem eigSelReceiveList_length {N_T N_R : ℕ} (lam : Fin N_T → Fin N_R → ℝ)
    (N_RF : ℕ) (nT : Fin N_T) : (eigSelReceiveList lam N_RF nT).length = min N_RF N_R := by
  rw [eigSelReceiveList_def, List.length_take, eigSelRowOrderList_length]

/-- `topKIndicesFin row K` has cardinality `min K N_R`. -/
@[simp]
theorem card_topKIndicesFin {N_R : ℕ} (row : Fin N_R → ℝ) (K : ℕ) :
    (topKIndicesFin row K).card = min K N_R := by
  rw [topKIndicesFin_def, List.toFinset_card_of_nodup ((eigSelRowOrderList_nodup row).take),
    List.length_take, eigSelRowOrderList_length]

/-- `eigSelReceiveChoice lam N_RF nT` has cardinality `min N_RF N_R`. -/
@[simp]
theorem card_eigSelReceiveChoice {N_T N_R : ℕ} (lam : Fin N_T → Fin N_R → ℝ)
    (N_RF : ℕ) (nT : Fin N_T) : (eigSelReceiveChoice lam N_RF nT).card = min N_RF N_R := by
  rw [eigSelReceiveChoice_def, card_topKIndicesFin]

/-- Any chosen index `x ∈ topKIndicesFin row K` dominates any unchosen index
`y ∉ topKIndicesFin row K` under `row`. -/
theorem row_le_of_mem_topKIndicesFin {N_R K : ℕ} {row : Fin N_R → ℝ} {x y : Fin N_R}
    (hx : x ∈ topKIndicesFin row K) (hy : y ∉ topKIndicesFin row K) : row y ≤ row x := by
  rw [topKIndicesFin_def, List.mem_toFinset] at hx hy
  have hsplit : eigSelRowOrderList row =
      (eigSelRowOrderList row).take K ++ (eigSelRowOrderList row).drop K :=
    (List.take_append_drop K (eigSelRowOrderList row)).symm
  have hmem : y ∈ (eigSelRowOrderList row).drop K := by
    have hall := mem_eigSelRowOrderList row y
    rw [hsplit, List.mem_append] at hall; exact hall.resolve_left hy
  have hpw := eigSelRowOrderList_pairwise row
  rw [hsplit, List.pairwise_append] at hpw; exact hpw.2.2 x hx y hmem

/-- **Top-`K` subset optimality**: for any nonnegative score `g ∘ row` monotone with respect to
`row`, `topKIndicesFin row K` maximizes `∑ i ∈ s, g (row i)` over all `s : Finset (Fin N_R)` with
`s.card ≤ K`. -/
theorem sum_le_sum_topKIndicesFin {N_R K : ℕ} (row : Fin N_R → ℝ) (g : ℝ → ℝ)
    (hmono : ∀ i j, row i ≤ row j → g (row i) ≤ g (row j))
    (hnonneg : ∀ i, 0 ≤ g (row i)) {s : Finset (Fin N_R)} (hs : s.card ≤ K) :
    ∑ i ∈ s, g (row i) ≤ ∑ i ∈ topKIndicesFin row K, g (row i) := by
  let t := topKIndicesFin row K
  change ∑ i ∈ s, g (row i) ≤ ∑ i ∈ t, g (row i)
  rcases le_or_gt N_R K with hNR | hKN
  · have ht_univ : t = Finset.univ := by
      ext i; simp only [t, topKIndicesFin_def, List.mem_toFinset, Finset.mem_univ, iff_true]
      rw [List.take_of_length_le (by rw [eigSelRowOrderList_length]; exact hNR)]
      exact mem_eigSelRowOrderList row i
    rw [ht_univ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ ↦ hnonneg i
  · by_cases hdiff : (s \ t).Nonempty
    · have ht_card : t.card = K := by simp [t, Nat.min_eq_left hKN.le]
      have hcard_le : (s \ t).card ≤ (t \ s).card := by
        have h1 := Finset.card_inter_add_card_sdiff s t
        have h2 := Finset.card_inter_add_card_sdiff t s
        rw [Finset.inter_comm] at h2; omega
      have hts_ne : (t \ s).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty] at hdiff ⊢
        have hpos : 0 < (s \ t).card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hdiff)
        intro hempty; rw [hempty, Finset.card_empty] at hcard_le; omega
      obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := Finset.exists_min_image (t \ s) (fun x ↦ g (row x)) hts_ne
      have hx₀_t : x₀ ∈ t := (Finset.mem_sdiff.mp hx₀_mem).1
      have h_st_le : ∑ y ∈ s \ t, g (row y) ≤ (s \ t).card * g (row x₀) :=
        (Finset.sum_le_sum fun y hy ↦ hmono y x₀
          (row_le_of_mem_topKIndicesFin hx₀_t (Finset.mem_sdiff.mp hy).2)).trans_eq
          (by simp only [Finset.sum_const, nsmul_eq_mul]; rfl)
      have h_card_mul : ((s \ t).card : ℝ) * g (row x₀) ≤ ((t \ s).card : ℝ) * g (row x₀) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (hnonneg x₀)
      have h_ts_ge : ((t \ s).card : ℝ) * g (row x₀) ≤ ∑ x ∈ t \ s, g (row x) :=
        (by simp : ((t \ s).card : ℝ) * g (row x₀) = ∑ _ ∈ t \ s, g (row x₀)).trans_le
          (Finset.sum_le_sum fun x hx ↦ hx₀_min x hx)
      have hpart : ∀ u v : Finset (Fin N_R),
          ∑ x ∈ u, g (row x) = ∑ x ∈ u ∩ v, g (row x) + ∑ x ∈ u \ v, g (row x) := fun u v ↦ by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 ↦
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
        congr 1; ext x; simp
      have hs_split := hpart s t
      have ht_split := hpart t s
      rw [Finset.inter_comm] at ht_split; linarith
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hdiff
      exact Finset.sum_le_sum_of_subset_of_nonneg hdiff fun i _ _ ↦ hnonneg i

/-- When a size-`K` subset `s` strictly dominates its complement under `row`,
`topKIndicesFin row K` equals `s` uniquely. -/
theorem topKIndicesFin_eq_of_lt {N_R K : ℕ} {row : Fin N_R → ℝ} {s : Finset (Fin N_R)}
    (hK : K ≤ N_R) (hcard : s.card = K) (hsep : ∀ i ∈ s, ∀ j ∉ s, row j < row i) :
    topKIndicesFin row K = s := by
  let t := topKIndicesFin row K
  have ht_card : t.card = K := by simp [t, Nat.min_eq_left hK]
  have hsub : t ⊆ s := fun j hj ↦ by
    by_contra hjs
    have hlt_card : (t ∩ s).card < s.card :=
      (Finset.card_lt_card ⟨Finset.inter_subset_left,
        fun h ↦ hjs (Finset.mem_inter.mp (h hj)).2⟩).trans_eq (ht_card.trans hcard.symm)
    obtain ⟨i, his, hit⟩ : ∃ i ∈ s, i ∉ t := by
      by_contra hall; push Not at hall
      exact not_le_of_gt hlt_card
        (Finset.card_le_card fun i hi ↦ Finset.mem_inter.mpr ⟨hall i hi, hi⟩)
    exact not_lt_of_ge (row_le_of_mem_topKIndicesFin hj hit) (hsep i his j hjs)
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard, ht_card])

/-- For any fixed transmit mode `nT`, `eigSelReceiveChoice lam N_RF nT` globally maximizes
`eigSelObjective P σsq lam nT s` over all receive subsets `s` of size at most `N_RF`. -/
theorem eigSelObjective_le_eigSelReceiveChoice {N_T N_R : ℕ} {P σsq : ℝ}
    {lam : Fin N_T → Fin N_R → ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq) {nT : Fin N_T}
    (hlam : ∀ j : Fin N_R, 0 ≤ lam nT j) (N_RF : ℕ)
    {s : Finset (Fin N_R)} (hs : s.card ≤ N_RF) :
    eigSelObjective P σsq lam nT s ≤
      eigSelObjective P σsq lam nT (eigSelReceiveChoice lam N_RF nT) := by
  rw [eigSelObjective_def, eigSelObjective_def, eigSelReceiveChoice_def]
  refine sum_le_sum_topKIndicesFin (lam nT) (fun x ↦ Real.logb 2 (1 + (P * x) / σsq)) ?_ ?_ hs
  · intro i j hij
    exact Real.logb_le_logb_of_le one_lt_two
      (by linarith [div_nonneg (mul_nonneg hP (hlam i)) hσ.le])
      (by linarith [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hij hP) hσ.le])
  · intro i
    exact Real.logb_nonneg one_lt_two (by linarith [div_nonneg (mul_nonneg hP (hlam i)) hσ.le])

/-- `eigSelBestTx P σsq lam N_RF` maximizes the optimal per-transmit-mode objective across all
`nT : Fin N_T`. -/
theorem eigSelObjective_le_eigSelBestTx {N_T N_R : ℕ} [NeZero N_T] (P σsq : ℝ)
    (lam : Fin N_T → Fin N_R → ℝ) (N_RF : ℕ) (nT : Fin N_T) :
    eigSelObjective P σsq lam nT (eigSelReceiveChoice lam N_RF nT) ≤
      eigSelObjective P σsq lam (eigSelBestTx P σsq lam N_RF)
        (eigSelReceiveChoice lam N_RF (eigSelBestTx P σsq lam N_RF)) := by
  let val : Fin N_T → ℝ := fun m ↦ eigSelObjective P σsq lam m (eigSelReceiveChoice lam N_RF m)
  let step : Fin N_T → Fin N_T → Fin N_T := fun best m ↦ if val best < val m then m else best
  have hstep_left : ∀ b m, val b ≤ val (step b m) := fun b m ↦ by
    dsimp only [step]; split_ifs with h; exacts [h.le, le_rfl]
  have hstep_right : ∀ b m, val m ≤ val (step b m) := fun b m ↦ by
    dsimp only [step]; split_ifs with h; exacts [le_rfl, not_lt.mp h]
  have hfold : ∀ (k : ℕ) (hk : k ≤ N_T) (m : Fin N_T), m.1 < k →
      val m ≤ val (Fin.foldl k (fun best i ↦ step best ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) 0) := by
    intro k hk; induction k with
    | zero => intro m hm; exact absurd hm (Nat.not_lt_zero _)
    | succ k ih =>
      intro m hm; rw [Fin.foldl_succ_last]
      let prev := Fin.foldl k
        (fun best i ↦ step best ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hk)⟩) 0
      change val m ≤ val (step prev ⟨k, hk⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      · exact (ih (Nat.le_of_succ_le hk) m hlt).trans (hstep_left prev ⟨k, hk⟩)
      · rw [(Fin.ext heq : m = ⟨k, hk⟩)]; exact hstep_right prev ⟨k, hk⟩
  simpa [eigSelBestTx_def, val, step] using hfold N_T le_rfl nT nT.2

/-- If a transmit mode `nT_opt` strictly dominates every other transmit mode's best receive score,
`eigSelBestTx` returns `nT_opt`. -/
theorem eigSelBestTx_eq_of_strict_max {N_T N_R : ℕ} [NeZero N_T] {P σsq : ℝ}
    {lam : Fin N_T → Fin N_R → ℝ} {N_RF : ℕ} {nT_opt : Fin N_T}
    (hmax : ∀ nT : Fin N_T, nT ≠ nT_opt →
      eigSelObjective P σsq lam nT (eigSelReceiveChoice lam N_RF nT) <
        eigSelObjective P σsq lam nT_opt (eigSelReceiveChoice lam N_RF nT_opt)) :
    eigSelBestTx P σsq lam N_RF = nT_opt := by
  by_contra hne
  exact not_lt_of_ge (eigSelObjective_le_eigSelBestTx P σsq lam N_RF nT_opt) (hmax _ hne)

/-- **Global optimality of linear-search eigenvalue selection**: `eigSelChoice P σsq lam N_RF`
selects `min N_RF N_R` receive modes and globally maximizes `eigSelObjective P σsq lam nT s`
over all `(nT, s)` with `s.card ≤ N_RF`. -/
theorem eigSelChoice_isOptimal {N_T N_R : ℕ} [NeZero N_T] {P σsq : ℝ}
    {lam : Fin N_T → Fin N_R → ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq)
    (hlam : ∀ i j, 0 ≤ lam i j) (N_RF : ℕ) :
    let ch := eigSelChoice P σsq lam N_RF
    ch.2.card = min N_RF N_R ∧
      ∀ (nT : Fin N_T) (s : Finset (Fin N_R)), s.card ≤ N_RF →
        eigSelObjective P σsq lam nT s ≤ eigSelObjective P σsq lam ch.1 ch.2 := by
  rw [eigSelChoice_def]
  exact ⟨card_eigSelReceiveChoice lam N_RF _, fun nT s hs ↦
    (eigSelObjective_le_eigSelReceiveChoice hP hσ (hlam nT) N_RF hs).trans
      (eigSelObjective_le_eigSelBestTx P σsq lam N_RF nT)⟩

end EigenSelectionOptimality

/-! ### 2. Greedy 2D Ice-Filling Invariants, Ice-Level Update & Cumulative Mutual Information -/

section Greedy2DIFTrajectory

/-- `iceStep P σsq lam` is nonnegative whenever `0 ≤ P`, `0 < σsq`, and `0 ≤ lam`. -/
theorem iceStep_nonneg {P σsq lam : ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq) (hlam : 0 ≤ lam) :
    0 ≤ iceStep P σsq lam := by
  rw [iceStep_def]; exact div_nonneg (mul_nonneg hlam hσ.le) (by linarith [mul_nonneg hP hlam])

/-- `iceStep P σsq lam` is strictly positive whenever `0 ≤ P`, `0 < σsq`, and `0 < lam`. -/
theorem iceStep_pos {P σsq lam : ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq) (hlam : 0 < lam) :
    0 < iceStep P σsq lam := by
  rw [iceStep_def]; exact div_pos (mul_pos hlam hσ) (by linarith [mul_nonneg hP hlam.le])

/-- `iceStep P σsq lam ≤ lam` whenever `0 ≤ P`, `0 < σsq`, and `0 ≤ lam`. -/
theorem iceStep_le {P σsq lam : ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq) (hlam : 0 ≤ lam) :
    iceStep P σsq lam ≤ lam := by
  rw [iceStep_def, div_le_iff₀ (by linarith [mul_nonneg hP hlam])]
  nlinarith [mul_nonneg hP (sq_nonneg lam)]

/-- **Additive ice-level update identity**: applying `iceStep P σsq` increases `iceLevel σsq`
by exactly one ice block of height `P`. -/
theorem iceLevel_iceStep {P σsq lam : ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq) (hlam : 0 < lam) :
    iceLevel σsq (iceStep P σsq lam) = iceLevel σsq lam + P := by
  have hden : P * lam + σsq ≠ 0 := by linarith [mul_nonneg hP hlam.le]
  rw [iceLevel_def, iceLevel_def, iceStep_def]; field_simp [hσ.ne', hlam.ne', hden]; ring

/-- Nonnegativity invariant of `greedy2DIFState` across all pilot slots `t : ℕ`. -/
theorem greedy2DIFState_nonneg {N_T N_R : ℕ} [NeZero N_T] {P σsq : ℝ} (hP : 0 ≤ P)
    (hσ : 0 < σsq) (N_RF : ℕ) {lam₀ : Fin N_T → Fin N_R → ℝ} (hlam₀ : ∀ i j, 0 ≤ lam₀ i j)
    (t : ℕ) (nT : Fin N_T) (nR : Fin N_R) :
    0 ≤ greedy2DIFState P σsq N_RF lam₀ t nT nR := by
  induction t with
  | zero => exact hlam₀ nT nR
  | succ t ih =>
    simp only [greedy2DIFState_succ, updateEigenTable_apply]
    split_ifs; exacts [iceStep_nonneg hP hσ ih, ih]

/-- Strict positivity invariant of `greedy2DIFState` across all pilot slots `t : ℕ`. -/
theorem greedy2DIFState_pos {N_T N_R : ℕ} [NeZero N_T] {P σsq : ℝ} (hP : 0 ≤ P)
    (hσ : 0 < σsq) (N_RF : ℕ) {lam₀ : Fin N_T → Fin N_R → ℝ} (hlam₀ : ∀ i j, 0 < lam₀ i j)
    (t : ℕ) (nT : Fin N_T) (nR : Fin N_R) :
    0 < greedy2DIFState P σsq N_RF lam₀ t nT nR := by
  induction t with
  | zero => exact hlam₀ nT nR
  | succ t ih =>
    simp only [greedy2DIFState_succ, updateEigenTable_apply]
    split_ifs; exacts [iceStep_pos hP hσ ih, ih]

/-- Every eigenmode of `greedy2DIFState` is nonincreasing from slot `t` to slot `t + 1`. -/
theorem greedy2DIFState_succ_le {N_T N_R : ℕ} [NeZero N_T] {P σsq : ℝ} (hP : 0 ≤ P)
    (hσ : 0 < σsq) (N_RF : ℕ) {lam₀ : Fin N_T → Fin N_R → ℝ} (hlam₀ : ∀ i j, 0 ≤ lam₀ i j)
    (t : ℕ) (nT : Fin N_T) (nR : Fin N_R) :
    greedy2DIFState P σsq N_RF lam₀ (t + 1) nT nR ≤
      greedy2DIFState P σsq N_RF lam₀ t nT nR := by
  simp only [greedy2DIFState_succ, updateEigenTable_apply]
  split_ifs; exacts [iceStep_le hP hσ (greedy2DIFState_nonneg hP hσ N_RF hlam₀ t nT nR), le_rfl]

/-- `t ↦ greedy2DIFState P σsq N_RF lam₀ t nT nR` is antitone in `t`. -/
theorem greedy2DIFState_antitone {N_T N_R : ℕ} [NeZero N_T] {P σsq : ℝ} (hP : 0 ≤ P)
    (hσ : 0 < σsq) (N_RF : ℕ) {lam₀ : Fin N_T → Fin N_R → ℝ} (hlam₀ : ∀ i j, 0 ≤ lam₀ i j)
    (nT : Fin N_T) (nR : Fin N_R) :
    Antitone (fun t ↦ greedy2DIFState P σsq N_RF lam₀ t nT nR) :=
  antitone_nat_of_succ_le fun t ↦ greedy2DIFState_succ_le hP hσ N_RF hlam₀ t nT nR

/-- Single-timeslot ice-level increment along `greedy2DIFState`: selected eigenmodes increase
their ice level by `P`, while unselected eigenmodes keep the same ice level. -/
theorem iceLevel_greedy2DIFState_succ {N_T N_R : ℕ} [NeZero N_T] {P σsq : ℝ} (hP : 0 ≤ P)
    (hσ : 0 < σsq) (N_RF : ℕ) {lam₀ : Fin N_T → Fin N_R → ℝ} (hlam₀ : ∀ i j, 0 < lam₀ i j)
    (t : ℕ) (nT : Fin N_T) (nR : Fin N_R) :
    let ch := eigSelChoice P σsq (greedy2DIFState P σsq N_RF lam₀ t) N_RF
    iceLevel σsq (greedy2DIFState P σsq N_RF lam₀ (t + 1) nT nR) =
      iceLevel σsq (greedy2DIFState P σsq N_RF lam₀ t nT nR) +
        if nT = ch.1 ∧ nR ∈ ch.2 then P else 0 := by
  intro ch; simp only [greedy2DIFState_succ, updateEigenTable_apply]
  change iceLevel σsq
      (if nT = ch.1 ∧ nR ∈ ch.2 then iceStep P σsq (greedy2DIFState P σsq N_RF lam₀ t nT nR)
      else greedy2DIFState P σsq N_RF lam₀ t nT nR) = _
  split_ifs
  · exact iceLevel_iceStep hP hσ (greedy2DIFState_pos hP hσ N_RF hlam₀ t nT nR)
  · simp

/-- Cumulative number of pilot slots in `{0, …, t - 1}` during which eigenmode `(nT, nR)` is
selected by the greedy 2D ice-filling trajectory. -/
noncomputable def selectionCount {N_T N_R : ℕ} [NeZero N_T] (P σsq : ℝ) (N_RF : ℕ)
    (lam₀ : Fin N_T → Fin N_R → ℝ) : ℕ → Fin N_T → Fin N_R → ℕ
  | 0, _, _ => 0
  | t + 1, nT, nR =>
    let ch := eigSelChoice P σsq (greedy2DIFState P σsq N_RF lam₀ t) N_RF
    selectionCount P σsq N_RF lam₀ t nT nR + if nT = ch.1 ∧ nR ∈ ch.2 then 1 else 0

@[simp, grind =]
theorem selectionCount_zero {N_T N_R : ℕ} [NeZero N_T] (P σsq : ℝ) (N_RF : ℕ)
    (lam₀ : Fin N_T → Fin N_R → ℝ) (nT : Fin N_T) (nR : Fin N_R) :
    selectionCount P σsq N_RF lam₀ 0 nT nR = 0 := by rfl

@[simp, grind =]
theorem selectionCount_succ {N_T N_R : ℕ} [NeZero N_T] (P σsq : ℝ) (N_RF : ℕ)
    (lam₀ : Fin N_T → Fin N_R → ℝ) (t : ℕ) (nT : Fin N_T) (nR : Fin N_R) :
    selectionCount P σsq N_RF lam₀ (t + 1) nT nR =
      let ch := eigSelChoice P σsq (greedy2DIFState P σsq N_RF lam₀ t) N_RF
      selectionCount P σsq N_RF lam₀ t nT nR + if nT = ch.1 ∧ nR ∈ ch.2 then 1 else 0 := by rfl

/-- **Closed-form ice-level selection-count identity**: at slot `t`, every eigenmode's ice level
equals its initial ice level plus `selectionCount ... t nT nR * P`. -/
theorem iceLevel_greedy2DIFState_eq_add_selectionCount {N_T N_R : ℕ} [NeZero N_T]
    {P σsq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq) (N_RF : ℕ)
    {lam₀ : Fin N_T → Fin N_R → ℝ} (hlam₀ : ∀ i j, 0 < lam₀ i j)
    (t : ℕ) (nT : Fin N_T) (nR : Fin N_R) :
    iceLevel σsq (greedy2DIFState P σsq N_RF lam₀ t nT nR) =
      iceLevel σsq (lam₀ nT nR) + (selectionCount P σsq N_RF lam₀ t nT nR : ℝ) * P := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [iceLevel_greedy2DIFState_succ hP hσ N_RF hlam₀ t nT nR, ih, selectionCount_succ]
    dsimp only; split_ifs <;> push_cast <;> ring

/-- Total number of allocated ice blocks across all `(nT, nR)` after `t` pilot slots equals
`t * min N_RF N_R`. -/
theorem sum_selectionCount {N_T N_R : ℕ} [NeZero N_T] (P σsq : ℝ) (N_RF : ℕ)
    (lam₀ : Fin N_T → Fin N_R → ℝ) (t : ℕ) :
    ∑ nT : Fin N_T, ∑ nR : Fin N_R, selectionCount P σsq N_RF lam₀ t nT nR =
      t * min N_RF N_R := by
  induction t with
  | zero => simp
  | succ t ih =>
    let ch := eigSelChoice P σsq (greedy2DIFState P σsq N_RF lam₀ t) N_RF
    have hstep :
        (∑ nT : Fin N_T, ∑ nR : Fin N_R,
          if nT = ch.1 ∧ nR ∈ ch.2 then (1 : ℕ) else 0) = min N_RF N_R := by
      have hinner : ∀ nT : Fin N_T,
          (∑ nR : Fin N_R, if nT = ch.1 ∧ nR ∈ ch.2 then (1 : ℕ) else 0) =
            if nT = ch.1 then ch.2.card else 0 := fun nT ↦ by
        split_ifs with hn; · subst hn; simp
        · simp [hn]
      simp_rw [hinner]; simp [ch, eigSelChoice_def]
    simp only [selectionCount_succ]
    simp_rw [Finset.sum_add_distrib]; rw [ih, hstep]; ring

lemma eigSelReceiveList_index_lt {N_T N_R N_RF : ℕ}
    (lam : Fin N_T → Fin N_R → ℝ) (nT : Fin N_T) (hRF : N_RF ≤ N_R) (k : Fin N_RF) :
    k.1 < (eigSelReceiveList lam N_RF nT).length := by
  rw [eigSelReceiveList_length, Nat.min_eq_left hRF]; exact k.2

/-- Injective embedding of the `N_RF` selected receive indices into `Fin N_R`
when `N_RF ≤ N_R`. -/
noncomputable def eigSelReceiveEmbedding {N_T N_R N_RF : ℕ}
    (lam : Fin N_T → Fin N_R → ℝ) (nT : Fin N_T) (hRF : N_RF ≤ N_R) :
    Fin N_RF ↪ Fin N_R where
  toFun k := (eigSelReceiveList lam N_RF nT)[k.1]'(eigSelReceiveList_index_lt lam nT hRF k)
  inj' k₁ k₂ h := by
    have hinj := List.nodup_iff_injective_get.mp (eigSelReceiveList_nodup lam N_RF nT)
    have hget : (eigSelReceiveList lam N_RF nT).get
        ⟨k₁.1, eigSelReceiveList_index_lt lam nT hRF k₁⟩ =
        (eigSelReceiveList lam N_RF nT).get
        ⟨k₂.1, eigSelReceiveList_index_lt lam nT hRF k₂⟩ := h
    exact Fin.ext (Fin.mk.inj (hinj hget))

@[simp, grind =]
theorem eigSelReceiveEmbedding_apply {N_T N_R N_RF : ℕ}
    (lam : Fin N_T → Fin N_R → ℝ) (nT : Fin N_T) (hRF : N_RF ≤ N_R) (k : Fin N_RF) :
    eigSelReceiveEmbedding lam nT hRF k =
      (eigSelReceiveList lam N_RF nT)[k.1]'(eigSelReceiveList_index_lt lam nT hRF k) := by rfl

/-- Mapping `Finset.univ` along `eigSelReceiveEmbedding` recovers `eigSelReceiveChoice`. -/
@[simp]
theorem map_univ_eigSelReceiveEmbedding {N_T N_R N_RF : ℕ}
    (lam : Fin N_T → Fin N_R → ℝ) (nT : Fin N_T) (hRF : N_RF ≤ N_R) :
    Finset.univ.map (eigSelReceiveEmbedding lam nT hRF) = eigSelReceiveChoice lam N_RF nT := by
  ext j
  simp only [Finset.mem_map, Finset.mem_univ, true_and, eigSelReceiveEmbedding_apply,
    eigSelReceiveChoice_def, topKIndicesFin_def, List.mem_toFinset, ← eigSelReceiveList_def]
  have hlen : (eigSelReceiveList lam N_RF nT).length = N_RF := by
    rw [eigSelReceiveList_length, Nat.min_eq_left hRF]
  rw [List.mem_iff_getElem]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.1, Nat.lt_of_lt_of_eq k.2 hlen.symm, hk⟩,
    fun ⟨i, hi, h⟩ ↦ ⟨⟨i, Nat.lt_of_lt_of_eq hi hlen⟩, h⟩⟩

/-- Explicit column formula for `greedy2DIFCombiner` via `eigSelReceiveEmbedding`. -/
theorem greedy2DIFCombiner_eq_of_embedding {N_T N_R N_RF : ℕ} [NeZero N_T]
    (P σsq : ℝ) (b : Fin N_R → Fin N_R → ℂ) (lam₀ : Fin N_T → Fin N_R → ℝ)
    (t : ℕ) (hRF : N_RF ≤ N_R) :
    let nT := eigSelBestTx P σsq (greedy2DIFState P σsq N_RF lam₀ t) N_RF
    let s := eigSelReceiveEmbedding (greedy2DIFState P σsq N_RF lam₀ t) nT hRF
    greedy2DIFCombiner P σsq b lam₀ t hRF = Matrix.of fun r k ↦ b (s k) r := by
  intro nT s; rw [greedy2DIFCombiner_def]; ext r k
  have hk := eigSelReceiveList_index_lt (greedy2DIFState P σsq N_RF lam₀ t) nT hRF k
  change (if h : k.1 < (eigSelReceiveList (greedy2DIFState P σsq N_RF lam₀ t) N_RF nT).length
    then b (eigSelReceiveList (greedy2DIFState P σsq N_RF lam₀ t) N_RF nT)[k.1] r
    else b (Fin.castLE hRF k) r) = b (s k) r
  split_ifs; simp [s]

/-- `greedy2DIFPrecoder` satisfies the transmit power constraint `∑ n, ‖v_t(n)‖² = P`. -/
theorem greedy2DIFPrecoder_normSq {N_T N_R : ℕ} [NeZero N_T] {P : ℝ} (hP : 0 ≤ P) (σsq : ℝ)
    (N_RF : ℕ) {a : Fin N_T → Fin N_T → ℂ}
    (ha : ∀ i₁ i₂, star (a i₁) ⬝ᵥ a i₂ = if i₁ = i₂ then 1 else 0)
    (lam₀ : Fin N_T → Fin N_R → ℝ) (t : ℕ) :
    ∑ n : Fin N_T, Complex.normSq (greedy2DIFPrecoder P σsq N_RF a lam₀ t n) = P := by
  let nT := (eigSelChoice P σsq (greedy2DIFState P σsq N_RF lam₀ t) N_RF).1
  have hsumA : ∑ n : Fin N_T, Complex.normSq (a nT n) = 1 := by
    apply Complex.ofReal_injective; push_cast
    have hterm : ∀ n : Fin N_T, (Complex.normSq (a nT n) : ℂ) = star (a nT n) * a nT n :=
      fun n ↦ by rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
    simp_rw [hterm]; simpa [dotProduct] using ha nT nT
  simp only [greedy2DIFPrecoder_def, Complex.normSq_mul, Complex.normSq_ofReal,
    ← Finset.mul_sum, Real.mul_self_sqrt hP]
  simp_rw [Complex.star_def, Complex.normSq_conj]; rw [hsumA, mul_one]

/-- `greedy2DIFCombiner` selects pairwise distinct receive eigenvectors and satisfies the
orthonormality constraint `W_tᴴ W_t = I`. -/
theorem greedy2DIFCombiner_conjTranspose_mul_self {N_T N_R N_RF : ℕ} [NeZero N_T]
    (P σsq : ℝ) {b : Fin N_R → Fin N_R → ℂ}
    (hb : ∀ j₁ j₂, star (b j₁) ⬝ᵥ b j₂ = if j₁ = j₂ then 1 else 0)
    (lam₀ : Fin N_T → Fin N_R → ℝ) (t : ℕ) (hRF : N_RF ≤ N_R) :
    (greedy2DIFCombiner P σsq b lam₀ t hRF)ᴴ * greedy2DIFCombiner P σsq b lam₀ t hRF = 1 := by
  let nT := eigSelBestTx P σsq (greedy2DIFState P σsq N_RF lam₀ t) N_RF
  let s := eigSelReceiveEmbedding (greedy2DIFState P σsq N_RF lam₀ t) nT hRF
  rw [greedy2DIFCombiner_eq_of_embedding P σsq b lam₀ t hRF]; ext k₁ k₂
  change (∑ r : Fin N_R, star (b (s k₁) r) * b (s k₂) r) =
    (1 : Matrix (Fin N_RF) (Fin N_RF) ℂ) k₁ k₂
  simpa [dotProduct, Matrix.one_apply, s.injective.eq_iff] using hb (s k₁) (s k₂)

/-- **Inductive posterior covariance trajectory of 2DIF**: after `Q` greedy timeslots,
`posteriorKernel` on the concatenated observation block matrix equals
`posteriorEigenKernel a b (greedy2DIFState P σsq N_RF lam₀ Q)`. -/
theorem posteriorKernel_greedy2DIF {N_T N_R N_RF : ℕ} [NeZero N_T]
    {a : Fin N_T → Fin N_T → ℂ} {b : Fin N_R → Fin N_R → ℂ}
    (ha : ∀ i₁ i₂, star (a i₁) ⬝ᵥ a i₂ = if i₁ = i₂ then 1 else 0)
    (hb : ∀ j₁ j₂, star (b j₁) ⬝ᵥ b j₂ = if j₁ = j₂ then 1 else 0)
    {lam₀ : Fin N_T → Fin N_R → ℝ} (hlam₀ : ∀ i j, 0 ≤ lam₀ i j)
    {σsq P : ℝ} (hσ : 0 < σsq) (hP : 0 ≤ P) (hRF : N_RF ≤ N_R) (Q : ℕ) :
    posteriorKernel (posteriorEigenKernel a b lam₀) σsq
        (obsBlockMatrix
          (fun q : Fin Q ↦ greedy2DIFPrecoder P σsq N_RF a lam₀ q.1)
          (fun q : Fin Q ↦ greedy2DIFCombiner P σsq b lam₀ q.1 hRF)) =
      posteriorEigenKernel a b (greedy2DIFState P σsq N_RF lam₀ Q) := by
  induction Q with
  | zero => rw [posteriorKernel_of_isEmpty, greedy2DIFState_zero]
  | succ t ih =>
    rw [posteriorKernel_obsBlockMatrix_succ (posteriorEigenKernel_posSemidef a b hlam₀) hσ]
    simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
    let nT := eigSelBestTx P σsq (greedy2DIFState P σsq N_RF lam₀ t) N_RF
    let s := eigSelReceiveEmbedding (greedy2DIFState P σsq N_RF lam₀ t) nT hRF
    have hv : greedy2DIFPrecoder P σsq N_RF a lam₀ t =
        fun i ↦ (Real.sqrt P : ℂ) * star (a nT i) := by
      simp [greedy2DIFPrecoder_def, eigSelChoice_def, nT]
    rw [hv, greedy2DIFCombiner_eq_of_embedding P σsq b lam₀ t hRF,
      posteriorKernel_posteriorEigenKernel ha hb (greedy2DIFState_nonneg hP hσ N_RF hlam₀ t)
        hσ hP nT s]
    simp [s, nT, greedy2DIFState_succ, eigSelChoice_def]

/-- **Cumulative mutual information of 2DIF**: over `Q` pilot slots, `whiteNoiseMIBits` of the
greedy observation block matrix equals the sum of the single-slot optimal eigenvalue-selection
objectives along `greedy2DIFState`. -/
theorem whiteNoiseMIBits_greedy2DIF {N_T N_R N_RF : ℕ} [NeZero N_T]
    {a : Fin N_T → Fin N_T → ℂ} {b : Fin N_R → Fin N_R → ℂ}
    (ha : ∀ i₁ i₂, star (a i₁) ⬝ᵥ a i₂ = if i₁ = i₂ then 1 else 0)
    (hb : ∀ j₁ j₂, star (b j₁) ⬝ᵥ b j₂ = if j₁ = j₂ then 1 else 0)
    {lam₀ : Fin N_T → Fin N_R → ℝ} (hlam₀ : ∀ i j, 0 ≤ lam₀ i j)
    {σsq P : ℝ} (hσ : 0 < σsq) (hP : 0 ≤ P) (hRF : N_RF ≤ N_R) (Q : ℕ) :
    whiteNoiseMIBits (posteriorEigenKernel a b lam₀) σsq
        (obsBlockMatrix
          (fun q : Fin Q ↦ greedy2DIFPrecoder P σsq N_RF a lam₀ q.1)
          (fun q : Fin Q ↦ greedy2DIFCombiner P σsq b lam₀ q.1 hRF)) =
      ∑ t ∈ Finset.range Q,
        eigSelObjective P σsq (greedy2DIFState P σsq N_RF lam₀ t)
          (eigSelChoice P σsq (greedy2DIFState P σsq N_RF lam₀ t) N_RF).1
          (eigSelChoice P σsq (greedy2DIFState P σsq N_RF lam₀ t) N_RF).2 := by
  induction Q with
  | zero => simp [whiteNoiseMIBits_def]
  | succ t ih =>
    have hsub := whiteNoiseMIBits_obsBlockMatrix_succ_sub
      (posteriorEigenKernel_posSemidef a b hlam₀) hσ
      (fun q : Fin (t + 1) ↦ greedy2DIFPrecoder P σsq N_RF a lam₀ q.1)
      (fun q : Fin (t + 1) ↦ greedy2DIFCombiner P σsq b lam₀ q.1 hRF)
    simp only [Fin.val_castSucc, Fin.val_last] at hsub
    rw [posteriorKernel_greedy2DIF ha hb hlam₀ hσ hP hRF t] at hsub
    let nT := eigSelBestTx P σsq (greedy2DIFState P σsq N_RF lam₀ t) N_RF
    let s := eigSelReceiveEmbedding (greedy2DIFState P σsq N_RF lam₀ t) nT hRF
    have hv : greedy2DIFPrecoder P σsq N_RF a lam₀ t =
        fun i ↦ (Real.sqrt P : ℂ) * star (a nT i) := by
      simp [greedy2DIFPrecoder_def, eigSelChoice_def, nT]
    have hstep :
        whiteNoiseMIBits (posteriorEigenKernel a b (greedy2DIFState P σsq N_RF lam₀ t)) σsq
          (obsMatrix (greedy2DIFPrecoder P σsq N_RF a lam₀ t)
            (greedy2DIFCombiner P σsq b lam₀ t hRF)) =
          eigSelObjective P σsq (greedy2DIFState P σsq N_RF lam₀ t)
            (eigSelChoice P σsq (greedy2DIFState P σsq N_RF lam₀ t) N_RF).1
            (eigSelChoice P σsq (greedy2DIFState P σsq N_RF lam₀ t) N_RF).2 := by
      rw [hv, greedy2DIFCombiner_eq_of_embedding P σsq b lam₀ t hRF,
        whiteNoiseMIBits_posteriorEigenKernel_selected_eq_eigSelObjective ha hb
          (greedy2DIFState_nonneg hP hσ N_RF hlam₀ t) hσ hP nT s]
      simp [s, nT, eigSelChoice_def]
    rw [Finset.sum_range_succ, ← ih, ← hstep]; linarith

end Greedy2DIFTrajectory

/-! ### 3. Ideal Water-Filling Relaxation Upper Bound & Attainability -/

section IdealWaterfilling

/-- Single-slot power trace identity: `Re(Tr((v^* ⊗ W)(v^* ⊗ W)ᴴ)) = P * N_RF` when `‖v‖² = P`
and `Wᴴ W = I`. -/
theorem trace_obsMatrix_mul_conjTranspose {N_T N_R N_RF : ℕ} {P : ℝ}
    {v : Fin N_T → ℂ} (hv : ∑ n : Fin N_T, Complex.normSq (v n) = P)
    {W : Matrix (Fin N_R) (Fin N_RF) ℂ} (hW : Wᴴ * W = 1) :
    ((obsMatrix v W * (obsMatrix v W)ᴴ).trace).re = P * (N_RF : ℝ) := by
  rw [Matrix.trace_mul_comm]
  have hgram : (obsMatrix v W)ᴴ * obsMatrix v W =
      (P : ℂ) • (1 : Matrix (Fin N_RF) (Fin N_RF) ℂ) := by
    have hv_c : (∑ a : Fin N_T, v a * star (v a)) = (P : ℂ) := by
      rw [← hv]; push_cast
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def, mul_comm]
    ext k₁ k₂
    have hw_entry := congr_fun (congr_fun hW k₁) k₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hw_entry
    calc ((obsMatrix v W)ᴴ * obsMatrix v W) k₁ k₂
        = ∑ a : Fin N_T, ∑ b : Fin N_R, (v a * star (v a)) * (star (W b k₁) * W b k₂) := by
          simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
            obsMatrix_apply, star_mul', star_star]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      _ = (∑ a : Fin N_T, v a * star (v a)) * (∑ b : Fin N_R, star (W b k₁) * W b k₂) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.mul_sum]
      _ = ((P : ℂ) • (1 : Matrix (Fin N_RF) (Fin N_RF) ℂ)) k₁ k₂ := by
          rw [hv_c, hw_entry]; simp [Matrix.one_apply]
  rw [hgram, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]; simp

/-- Multi-slot observation block trace identity: `Re(Tr(X̄_Q X̄_Qᴴ)) = P * N_RF * Q` whenever
`‖v_q‖² = P` and `W_qᴴ W_q = I` for each pilot slot `q`. -/
theorem trace_obsBlockMatrix_mul_conjTranspose {N_T N_R N_RF Q : ℕ} {P : ℝ}
    {v : Fin Q → Fin N_T → ℂ} (hv : ∀ q, ∑ n : Fin N_T, Complex.normSq (v q n) = P)
    {W : Fin Q → Matrix (Fin N_R) (Fin N_RF) ℂ} (hW : ∀ q, (W q)ᴴ * W q = 1) :
    ((obsBlockMatrix v W * (obsBlockMatrix v W)ᴴ).trace).re = P * (N_RF : ℝ) * (Q : ℝ) := by
  rw [Matrix.trace_mul_comm]
  have hdiag : ∀ q : Fin Q, ∀ k : Fin N_RF,
      ((obsBlockMatrix v W)ᴴ * obsBlockMatrix v W) (q, k) (q, k) =
        ((obsMatrix (v q) (W q))ᴴ * obsMatrix (v q) (W q)) k k := fun q k ↦ by
    simp [Matrix.mul_apply]
  have htr : ((obsBlockMatrix v W)ᴴ * obsBlockMatrix v W).trace.re =
      ∑ q : Fin Q, ((obsMatrix (v q) (W q) * (obsMatrix (v q) (W q))ᴴ).trace).re := by
    simp_rw [show ∀ q : Fin Q, (obsMatrix (v q) (W q) * (obsMatrix (v q) (W q))ᴴ).trace =
        ((obsMatrix (v q) (W q))ᴴ * obsMatrix (v q) (W q)).trace from
      fun _ ↦ Matrix.trace_mul_comm _ _]
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Fintype.sum_prod_type, Complex.re_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by simp_rw [hdiag q]
  rw [htr]; simp_rw [trace_obsMatrix_mul_conjTranspose (hv _) (hW _)]; simp; ring

/-- **Hadamard determinant inequality** for Hermitian positive-definite complex matrices:
`Re(det M) ≤ ∏ i, Re(M i i)` with `0 < Re(det M)`. -/
theorem posDef_re_det_le_prod_re_diag {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.PosDef) :
    0 < M.det.re ∧ M.det.re ≤ ∏ i : α, (M i i).re := by
  have hdet_pos : (0 : ℂ) < M.det := hM.det_pos
  rw [Complex.pos_iff] at hdet_pos
  exact ⟨hdet_pos.1, hM.posSemidef.re_det_le_prod_re_diag⟩

private lemma whiteNoiseMIBits_le_sum_unitary_diag {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {SigmaH U₀ : Matrix α α ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup α ℂ)
    {γ : α → ℝ} (hγ : ∀ p, 0 ≤ γ p)
    (hSigma : SigmaH = U₀ * Matrix.diagonal (fun p ↦ (γ p : ℂ)) * U₀ᴴ)
    {σsq : ℝ} (hσ : 0 < σsq) (X : Matrix α β ℂ) :
    let Z : Matrix α β ℂ := U₀ᴴ * X
    (∀ p : α, 0 ≤ ((Z * Zᴴ) p p).re) ∧
      (∑ p : α, ((Z * Zᴴ) p p).re = ((X * Xᴴ).trace).re) ∧
      whiteNoiseMIBits SigmaH σsq X ≤
        ∑ p : α, Real.logb 2 (1 + (γ p / σsq) * ((Z * Zᴴ) p p).re) := by
  intro Z
  let D : Matrix α α ℂ := Matrix.diagonal fun p ↦ (Real.sqrt (γ p) : ℂ)
  have hD_herm : Dᴴ = D := by
    ext p₁ p₂; simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : p₁ = p₂
    · subst h; simp
    · simp [h, Ne.symm h]
  have hD_sq : D * D = Matrix.diagonal fun p ↦ (γ p : ℂ) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext p; norm_cast; exact Real.mul_self_sqrt (hγ p)
  have hstar_sc : star (((Real.sqrt σsq)⁻¹ : ℝ) : ℂ) = (((Real.sqrt σsq)⁻¹ : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hsc : (((Real.sqrt σsq)⁻¹ : ℝ) : ℂ) * (((Real.sqrt σsq)⁻¹ : ℝ) : ℂ) =
      ((σsq⁻¹ : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hσ.le]
  let Y : Matrix α β ℂ := (((Real.sqrt σsq)⁻¹ : ℝ) : ℂ) • (D * U₀ᴴ * X)
  have hYhY : Yᴴ * Y = (σsq : ℂ)⁻¹ • (Xᴴ * SigmaH * X) := by
    simp only [Y, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hD_herm, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hstar_sc, hsc]
    rw [Complex.ofReal_inv]; congr 1; rw [hSigma, ← hD_sq]; simp only [Matrix.mul_assoc]
  let M : Matrix α α ℂ := 1 + Y * Yᴴ
  obtain ⟨hM_det_pos, hM_had⟩ := posDef_re_det_le_prod_re_diag
    ((Matrix.PosDef.one (n := α) (R := ℂ)).add_posSemidef
      (Matrix.posSemidef_self_mul_conjTranspose Y))
  have hdet_eq : (1 + (σsq : ℂ)⁻¹ • (Xᴴ * SigmaH * X)).det = M.det := by
    rw [← hYhY, Matrix.det_one_add_mul_comm]
  let alloc : α → ℝ := fun p ↦ ((Z * Zᴴ) p p).re
  have halloc_nonneg : ∀ p : α, 0 ≤ alloc p := fun p ↦ by
    have hsum : alloc p = ∑ b : β, Complex.normSq (Z p b) := by
      simp only [alloc, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    rw [hsum]; exact Finset.sum_nonneg fun b _ ↦ Complex.normSq_nonneg (Z p b)
  have halloc_sum : ∑ p : α, alloc p = ((X * Xᴴ).trace).re := by
    have hU_mul : U₀ * U₀ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU₀
    have h1 : (Z * Zᴴ).trace = (X * Xᴴ).trace := by
      simp only [Z, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [Matrix.mul_assoc U₀ᴴ X (Xᴴ * U₀), Matrix.trace_mul_comm U₀ᴴ (X * (Xᴴ * U₀)),
        ← Matrix.mul_assoc X Xᴴ U₀, Matrix.mul_assoc (X * Xᴴ) U₀ U₀ᴴ, hU_mul, Matrix.mul_one]
    have hsum_eq : ∑ p : α, alloc p = ((Z * Zᴴ).trace).re := by
      simp [alloc, Matrix.trace, Complex.re_sum]
    rw [hsum_eq, h1]
  have hM_diag : ∀ p : α, (M p p).re = 1 + (γ p / σsq) * alloc p := fun p ↦ by
    have hYY : Y * Yᴴ = ((σsq⁻¹ : ℝ) : ℂ) • (D * (Z * Zᴴ) * D) := by
      simp only [Y, Z, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hD_herm, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hstar_sc, hsc]
      congr 1; simp only [Matrix.mul_assoc]
    have hDZD : (D * (Z * Zᴴ) * D) p p = ((γ p : ℝ) : ℂ) * (Z * Zᴴ) p p := by
      simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal]
      calc (Real.sqrt (γ p) : ℂ) * (Z * Zᴴ) p p * (Real.sqrt (γ p) : ℂ)
          = ((Real.sqrt (γ p) : ℂ) * (Real.sqrt (γ p) : ℂ)) * (Z * Zᴴ) p p := by ring
        _ = ((γ p : ℝ) : ℂ) * (Z * Zᴴ) p p := by
          congr 1; norm_cast; exact Real.mul_self_sqrt (hγ p)
    simp only [M, hYY, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, hDZD,
      smul_eq_mul, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul]
    ring
  refine ⟨halloc_nonneg, halloc_sum, ?_⟩
  rw [whiteNoiseMIBits_def, hdet_eq]
  have hprod_eq : (∏ p : α, (M p p).re) = ∏ p : α, (1 + (γ p / σsq) * alloc p) :=
    Finset.prod_congr rfl fun p _ ↦ hM_diag p
  rw [hprod_eq] at hM_had
  exact (Real.logb_le_logb_of_le one_lt_two hM_det_pos hM_had).trans_eq
    (Real.logb_prod _ _ fun p _ ↦ by
      linarith [mul_nonneg (div_nonneg (hγ p) hσ.le) (halloc_nonneg p)])

/-- **Water-filling upper bound on white-noise mutual information**: for any prior covariance
`SigmaH = U₀ diag(γ) U₀ᴴ` (`U₀` unitary, `0 < γ p`), positive noise variance `0 < σsq`, positive
power budget `0 < P_tot`, water-level multiplier `0 < lam` satisfying
`Optimization.waterLevelTotal (fun _ ↦ 1) (fun p ↦ γ p / σsq) Finset.univ lam = P_tot`, and ANY
observation matrix `X : Matrix α β ℂ` with `Re(Tr(X Xᴴ)) ≤ P_tot`, `whiteNoiseMIBits SigmaH σsq X`
is bounded above by the water-filling capacity sum. -/
theorem whiteNoiseMIBits_le_waterfilling {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {SigmaH U₀ : Matrix α α ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup α ℂ)
    {γ : α → ℝ} (hγ : ∀ p, 0 < γ p)
    (hSigma : SigmaH = U₀ * Matrix.diagonal (fun p ↦ (γ p : ℂ)) * U₀ᴴ)
    {σsq P_tot lam : ℝ} (hσ : 0 < σsq) (hlam : 0 < lam)
    (htot : Optimization.waterLevelTotal (fun _ ↦ 1) (fun p ↦ γ p / σsq) Finset.univ lam = P_tot)
    {X : Matrix α β ℂ} (hX : ((X * Xᴴ).trace).re ≤ P_tot) :
    whiteNoiseMIBits SigmaH σsq X ≤
      ∑ p : α, Real.logb 2
        (1 + (γ p / σsq) *
          Optimization.waterfillingAlloc (fun _ ↦ 1) (fun q ↦ γ q / σsq) lam p) := by
  obtain ⟨halloc_nonneg, halloc_sum, hstep1⟩ :=
    whiteNoiseMIBits_le_sum_unitary_diag hU₀ (fun p ↦ (hγ p).le) hSigma hσ X
  have hwf := Optimization.isMaxOn_waterfillingAlloc_logb (w := fun _ : α ↦ (1 : ℝ))
    (g := fun p : α ↦ γ p / σsq) (s := Finset.univ) (fun _ _ ↦ zero_lt_one)
    (fun p _ ↦ div_pos (hγ p) hσ) hlam htot
    ⟨fun p _ ↦ halloc_nonneg p, halloc_sum.trans_le hX⟩
  change (∑ p : α, 1 * Real.logb 2 (1 + (γ p / σsq) * (((U₀ᴴ * X) * (U₀ᴴ * X)ᴴ) p p).re)) ≤
    ∑ p : α, 1 * Real.logb 2
      (1 + (γ p / σsq) *
        Optimization.waterfillingAlloc (fun _ ↦ 1) (fun q ↦ γ q / σsq) lam p) at hwf
  simp only [one_mul] at hwf
  exact hstep1.trans hwf

/-- Existence and uniqueness of the positive water-level multiplier `lam = 1 / β` on
`Fin N_T × Fin N_R` together with the universal water-filling upper bound over all observation
matrices `X : Matrix (Fin N_T × Fin N_R) β ℂ` satisfying `Re(Tr(X Xᴴ)) ≤ P_tot`. -/
theorem existsUnique_idealWaterfilling_upper_bound {N_T N_R : ℕ} [NeZero N_T] [NeZero N_R]
    {SigmaH U₀ : Matrix (Fin N_T × Fin N_R) (Fin N_T × Fin N_R) ℂ}
    (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N_T × Fin N_R) ℂ)
    {γ : Fin N_T × Fin N_R → ℝ} (hγ : ∀ p, 0 < γ p)
    (hSigma : SigmaH = U₀ * Matrix.diagonal (fun p ↦ (γ p : ℂ)) * U₀ᴴ)
    {σsq P_tot : ℝ} (hσ : 0 < σsq) (hP : 0 < P_tot) :
    ∃! lam : ℝ, 0 < lam ∧
      Optimization.waterLevelTotal (fun _ ↦ 1) (fun p ↦ γ p / σsq) Finset.univ lam = P_tot ∧
      ∀ {β : Type} [Fintype β] [DecidableEq β] (X : Matrix (Fin N_T × Fin N_R) β ℂ),
        ((X * Xᴴ).trace).re ≤ P_tot →
        whiteNoiseMIBits SigmaH σsq X ≤
          ∑ p : Fin N_T × Fin N_R, Real.logb 2
            (1 + (γ p / σsq) *
              Optimization.waterfillingAlloc (fun _ ↦ 1) (fun q ↦ γ q / σsq) lam p) := by
  have huniv_ne : (Finset.univ : Finset (Fin N_T × Fin N_R)).Nonempty :=
    ⟨(0, 0), Finset.mem_univ _⟩
  obtain ⟨lam, ⟨hlam_pos, htot⟩, huniq⟩ := Optimization.existsUnique_waterLevel
    (w := fun _ ↦ (1 : ℝ)) (g := fun p ↦ γ p / σsq) huniv_ne (fun _ _ ↦ zero_lt_one)
    (fun p _ ↦ div_pos (hγ p) hσ) hP
  refine ⟨lam, ⟨hlam_pos, htot, fun X hX ↦
    whiteNoiseMIBits_le_waterfilling hU₀ hγ hSigma hσ hlam_pos htot hX⟩, ?_⟩
  rintro lam' ⟨hlam'_pos, htot', -⟩
  exact huniq lam' ⟨hlam'_pos, htot'⟩

/-- Top-`K` ideal water-filling observation matrix
`X^ideal = U₀(:, [0, …, K - 1]) diag(√p_0, …, √p_{K - 1})` aligning the `K` observation columns
with the top `K` eigenvectors of `U₀` scaled by square-root power allocations `√(p k)`. -/
noncomputable def topKWaterfillingObs {N K : ℕ}
    (U₀ : Matrix (Fin N) (Fin N) ℂ) (hK : K ≤ N) (p : Fin K → ℝ) :
    Matrix (Fin N) (Fin K) ℂ :=
  U₀.submatrix id (Fin.castLE hK) * Matrix.diagonal (fun k ↦ (Real.sqrt (p k) : ℂ))

lemma topKWaterfillingObs_def {N K : ℕ}
    (U₀ : Matrix (Fin N) (Fin N) ℂ) (hK : K ≤ N) (p : Fin K → ℝ) :
    topKWaterfillingObs U₀ hK p =
      U₀.submatrix id (Fin.castLE hK) * Matrix.diagonal (fun k ↦ (Real.sqrt (p k) : ℂ)) := by
  rfl

@[simp, grind =]
theorem topKWaterfillingObs_apply {N K : ℕ}
    (U₀ : Matrix (Fin N) (Fin N) ℂ) (hK : K ≤ N) (p : Fin K → ℝ) (i : Fin N) (k : Fin K) :
    topKWaterfillingObs U₀ hK p i k = U₀ i (Fin.castLE hK k) * (Real.sqrt (p k) : ℂ) := by
  rw [topKWaterfillingObs_def, Matrix.mul_diagonal, Matrix.submatrix_apply, id_eq]

private lemma exists_tall_isometry_mul {N K : ℕ} (hK : K ≤ N) (X : Matrix (Fin N) (Fin K) ℂ) :
    ∃ (Q : Matrix (Fin N) (Fin K) ℂ) (B : Matrix (Fin K) (Fin K) ℂ),
      Qᴴ * Q = 1 ∧ X = Q * B ∧ (B * Bᴴ).trace = (X * Xᴴ).trace := by
  let e : Fin K ⊕ Fin (N - K) ≃ Fin N :=
    finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hK)).toEquiv
  let A : Matrix (Fin K ⊕ Fin (N - K)) (Fin K) ℂ := X.submatrix e id
  obtain ⟨U_full, V, σ, _, hA⟩ := Matrix.exists_unitary_tall_svd A
  let Q : Matrix (Fin N) (Fin K) ℂ := U_full.1.submatrix e.symm Sum.inl
  let D : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal fun i ↦ (σ i : ℂ)
  let B : Matrix (Fin K) (Fin K) ℂ := D * (V : Matrix (Fin K) (Fin K) ℂ)ᴴ
  have hU_left : U_full.1ᴴ * U_full.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U_full.2
  have hQ : Qᴴ * Q = 1 := by
    ext i j
    have hmul := congr_fun (congr_fun hU_left (Sum.inl i)) (Sum.inl j)
    simp only [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.one_apply, Sum.inl.injEq] at hmul ⊢
    rw [← hmul]
    exact e.symm.sum_comp fun r ↦ star (U_full.1 r (Sum.inl i)) * U_full.1 r (Sum.inl j)
  have hX_fac : X = Q * B := by
    have hQB : Q * B = (Q * D) * (V : Matrix (Fin K) (Fin K) ℂ)ᴴ := (Matrix.mul_assoc _ _ _).symm
    rw [hQB]; ext r c
    have hsub := congrArg (fun M : Matrix _ _ ℂ ↦ M (e.symm r) c) hA
    have hA_eq : A (e.symm r) c = X r c := by simp [A]
    have hUD : ∀ j,
        (∑ k, U_full.1 (e.symm r) k *
          D.fromRows (0 : Matrix (Fin (N - K)) (Fin K) ℂ) k j) =
          (∑ k, Q r k * D k j) := fun j ↦ by simp [Q, D]
    rw [hA_eq] at hsub; rw [hsub]
    simp only [Matrix.mul_apply]
    congr 1; funext j; congr 1; exact hUD j
  have hXhX : Xᴴ * X = Bᴴ * B := by
    rw [hX_fac, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ Q B,
      hQ, Matrix.one_mul]
  exact ⟨Q, B, hQ, hX_fac, by rw [Matrix.trace_mul_comm B Bᴴ, ← hXhX, Matrix.trace_mul_comm Xᴴ X]⟩

private lemma whiteNoiseMIBits_submatrix_row_col {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [DecidableEq β₁] [Fintype β₂] [DecidableEq β₂]
    (SigmaH : Matrix α₂ α₂ ℂ) (σsq : ℝ) (X : Matrix α₂ β₂ ℂ) (eR : α₁ ≃ α₂) (eC : β₁ ≃ β₂) :
    whiteNoiseMIBits (SigmaH.submatrix eR eR) σsq (X.submatrix eR eC) =
      whiteNoiseMIBits SigmaH σsq X := by
  have hgram : (X.submatrix eR eC)ᴴ * SigmaH.submatrix eR eR * X.submatrix eR eC =
      (Xᴴ * SigmaH * X).submatrix eC eC := by
    ext b₁ b₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Finset.sum_mul]
    exact (eR.sum_comp fun r₂ ↦
      ∑ r₁ : α₁, star (X (eR r₁) (eC b₁)) * SigmaH (eR r₁) r₂ * X r₂ (eC b₂)).trans
      (Finset.sum_congr rfl fun r₂ _ ↦
        eR.sum_comp fun r₁ ↦ star (X r₁ (eC b₁)) * SigmaH r₁ r₂ * X r₂ (eC b₂))
  have hmat : (1 : Matrix β₁ β₁ ℂ) + (σsq : ℂ)⁻¹ • (Xᴴ * SigmaH * X).submatrix eC eC =
      (1 + (σsq : ℂ)⁻¹ • (Xᴴ * SigmaH * X)).submatrix eC eC := by
    ext b₁ b₂; simp [Matrix.one_apply, eC.injective.eq_iff]
  rw [whiteNoiseMIBits_def, whiteNoiseMIBits_def, hgram, hmat, Matrix.det_submatrix_equiv_self eC]

private lemma spectral_unitary_eigenvalues₀ {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    let N := Fintype.card α
    let σ : Fin N ≃ α := Fintype.equivOfCardEq (Fintype.card_fin N)
    ∃ U : Matrix (Fin N) (Fin N) ℂ, U ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
      A.submatrix σ σ = U * Matrix.diagonal (fun i ↦ (hA.eigenvalues₀ i : ℂ)) * Uᴴ := by
  intro N σ
  let U : Matrix (Fin N) (Fin N) ℂ := (hA.eigenvectorUnitary : Matrix α α ℂ).submatrix σ σ
  have hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    have hu := congr_fun (congr_fun
      (Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop) (σ i)) (σ j)
    have hone : (1 : Matrix α α ℂ) (σ i) (σ j) = (1 : Matrix (Fin N) (Fin N) ℂ) i j := by
      simp [Matrix.one_apply, σ.injective.eq_iff]
    rw [← hone, ← hu]
    simp only [U, Matrix.mul_apply, Matrix.submatrix_apply]
    exact σ.sum_comp fun k ↦ (hA.eigenvectorUnitary : Matrix α α ℂ) (σ i) k *
      star ((hA.eigenvectorUnitary : Matrix α α ℂ) (σ j) k)
  refine ⟨U, hU, ?_⟩
  have hsp := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hsp
  ext i j
  have hij := congr_fun (congr_fun hsp (σ i)) (σ j)
  simp only [Matrix.submatrix_apply]; rw [hij]
  simp only [U, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
  refine (σ.sum_comp (fun k ↦
    (hA.eigenvectorUnitary : Matrix α α ℂ) (σ i) k * (hA.eigenvalues k : ℂ) *
      star ((hA.eigenvectorUnitary : Matrix α α ℂ) (σ j) k))).symm.trans
    (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [show hA.eigenvalues (σ k) = hA.eigenvalues₀ k from hA.eigenvalues_apply_equivOfCardEq k]

/-- **Top-`K` water-filling upper bound on white-noise mutual information**: for any
positive-semidefinite prior covariance `SigmaH : Matrix (Fin N) (Fin N) ℂ` whose `K` (`K ≤ N`)
largest eigenvalues are strictly positive, positive noise variance `0 < σsq`, water-level
multiplier `0 < lam` meeting total power `P_tot` on the top `K` eigenmodes, and ANY tall
observation matrix `X : Matrix (Fin N) (Fin K) ℂ` satisfying `Re(Tr(X Xᴴ)) ≤ P_tot`,
`whiteNoiseMIBits SigmaH σsq X` is bounded above by the `K`-mode water-filling sum. -/
theorem whiteNoiseMIBits_le_topK_waterfilling {N K : ℕ}
    {SigmaH : Matrix (Fin N) (Fin N) ℂ} (hSigma : SigmaH.PosSemidef) (hK : K ≤ N)
    (hγ_pos : ∀ k : Fin K,
      0 < hSigma.isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_fin N).symm (Fin.castLE hK k)))
    {σsq P_tot lam : ℝ} (hσ : 0 < σsq) (hlam : 0 < lam)
    (htot : Optimization.waterLevelTotal (fun _ ↦ 1)
      (fun k : Fin K ↦
        hSigma.isHermitian.eigenvalues₀
          (Fin.cast (Fintype.card_fin N).symm (Fin.castLE hK k)) / σsq)
      Finset.univ lam = P_tot)
    {X : Matrix (Fin N) (Fin K) ℂ} (hX : ((X * Xᴴ).trace).re ≤ P_tot) :
    whiteNoiseMIBits SigmaH σsq X ≤
      ∑ k : Fin K, Real.logb 2
        (1 + (hSigma.isHermitian.eigenvalues₀
            (Fin.cast (Fintype.card_fin N).symm (Fin.castLE hK k)) / σsq) *
          Optimization.waterfillingAlloc (fun _ ↦ 1)
            (fun j : Fin K ↦
              hSigma.isHermitian.eigenvalues₀
                (Fin.cast (Fintype.card_fin N).symm (Fin.castLE hK j)) / σsq) lam k) := by
  let γK : Fin K → ℝ := fun k ↦
    hSigma.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm (Fin.castLE hK k))
  obtain ⟨Q, B, hQ, hX_fac, htrB⟩ := exists_tall_isometry_mul hK X
  let S : Matrix (Fin K) (Fin K) ℂ := Qᴴ * SigmaH * Q
  have hS : S.PosSemidef := hSigma.conjTranspose_mul_mul_same Q
  let σS : Fin (Fintype.card (Fin K)) ≃ Fin K :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin K)))
  obtain ⟨U₀_S, hU₀_S, hS_sub⟩ := spectral_unitary_eigenvalues₀ hS.isHermitian
  let B' := B.submatrix σS σS
  have hMI_eq : whiteNoiseMIBits SigmaH σsq X = whiteNoiseMIBits (S.submatrix σS σS) σsq B' := by
    dsimp only [B']; rw [whiteNoiseMIBits_submatrix_row_col S σsq B σS σS]
    simp only [whiteNoiseMIBits_def, S, hX_fac, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have htrB' : ((B' * B'ᴴ).trace).re = ((X * Xᴴ).trace).re := by
    have hc : (B' * B'ᴴ).trace = (B * Bᴴ).trace := by
      simp only [B', Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.submatrix_apply]
      exact (σS.sum_comp fun i ↦ ∑ k, B i (σS k) * star (B i (σS k))).trans
        (Finset.sum_congr rfl fun i _ ↦ σS.sum_comp fun k ↦ B i k * star (B i k))
    rw [hc, htrB]
  obtain ⟨halloc_nn, halloc_sum, hstep1⟩ := whiteNoiseMIBits_le_sum_unitary_diag hU₀_S
    (fun k ↦ hS.eigenvalues₀_nonneg k) hS_sub hσ B'
  let eK : Fin K ≃ Fin (Fintype.card (Fin K)) := finCongr (Fintype.card_fin K).symm
  let alloc : Fin K → ℝ := fun k ↦ (((U₀_Sᴴ * B') * (U₀_Sᴴ * B')ᴴ) (eK k) (eK k)).re
  have hstep1' : whiteNoiseMIBits (S.submatrix σS σS) σsq B' ≤
      ∑ k : Fin K, Real.logb 2 (1 + (γK k / σsq) * alloc k) := by
    refine hstep1.trans ?_; rw [← eK.sum_comp]
    refine Finset.sum_le_sum fun k _ ↦ Real.logb_le_logb_of_le one_lt_two ?_ ?_
    · linarith [mul_nonneg (div_nonneg (hS.eigenvalues₀_nonneg (eK k)) hσ.le) (halloc_nn (eK k))]
    · have hle := eigenvalues₀_conjTranspose_mul_mul_le hSigma.isHermitian hQ hK (eK k)
      have hcast : Fin.cast (Fintype.card_fin K) (eK k) = k := by ext; simp [eK]
      rw [hcast] at hle
      linarith [mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle hσ.le)
        (halloc_nn (eK k))]
  have halloc_le : ∑ k : Fin K, alloc k ≤ P_tot := by
    rw [eK.sum_comp fun j ↦ (((U₀_Sᴴ * B') * (U₀_Sᴴ * B')ᴴ) j j).re, halloc_sum, htrB']
    exact hX
  have hwf := Optimization.isMaxOn_waterfillingAlloc_logb (w := fun _ : Fin K ↦ (1 : ℝ))
    (g := fun k : Fin K ↦ γK k / σsq) (s := Finset.univ) (fun _ _ ↦ zero_lt_one)
    (fun k _ ↦ div_pos (hγ_pos k) hσ) hlam htot ⟨fun k _ ↦ halloc_nn (eK k), halloc_le⟩
  change (∑ k : Fin K, 1 * Real.logb 2 (1 + (γK k / σsq) * alloc k)) ≤
    ∑ k : Fin K, 1 * Real.logb 2
      (1 + (γK k / σsq) *
        Optimization.waterfillingAlloc (fun _ ↦ 1) (fun j ↦ γK j / σsq) lam k) at hwf
  simp only [one_mul] at hwf; rw [hMI_eq]; exact hstep1'.trans hwf

/-- **Unconditional attainability and global optimality of the top-`K` water-filling observation
matrix**: for `U₀ ∈ unitaryGroup (Fin N) ℂ`, `SigmaH = U₀ diag(γ) U₀ᴴ` with descending
nonnegative eigenvalues `γ` (`Antitone γ`, `0 ≤ γ`) whose top `K` (`0 < K ≤ N`) entries are
strictly positive, `0 < σsq`, and `0 < P_tot`, there exists a unique positive water-level
multiplier `lam > 0` meeting total power `P_tot`, and `topKWaterfillingObs U₀ hK alloc` has trace
`P_tot`, evaluates to the exact `K`-mode water-filling capacity sum, and globally maximizes
`whiteNoiseMIBits SigmaH σsq X` over all `X : Matrix (Fin N) (Fin K) ℂ` with
`Re(Tr(X Xᴴ)) ≤ P_tot`. -/
theorem topKWaterfillingObs_spec {N K : ℕ}
    {SigmaH U₀ : Matrix (Fin N) (Fin N) ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {γ : Fin N → ℝ} (hAnt : Antitone γ) (hγ_nn : ∀ i, 0 ≤ γ i)
    (hSigma : SigmaH = U₀ * Matrix.diagonal (fun i ↦ (γ i : ℂ)) * U₀ᴴ)
    (hK : K ≤ N) (hK_pos : 0 < K)
    (hγ_pos : ∀ k : Fin K, 0 < γ (Fin.castLE hK k))
    {σsq P_tot : ℝ} (hσ : 0 < σsq) (hP : 0 < P_tot) :
    ∃! lam : ℝ, 0 < lam ∧
      Optimization.waterLevelTotal (fun _ ↦ 1) (fun k : Fin K ↦ γ (Fin.castLE hK k) / σsq)
        Finset.univ lam = P_tot ∧
      let alloc := Optimization.waterfillingAlloc (fun _ ↦ 1)
        (fun k : Fin K ↦ γ (Fin.castLE hK k) / σsq) lam
      let X_ideal := topKWaterfillingObs U₀ hK alloc
      ((X_ideal * X_idealᴴ).trace).re = P_tot ∧
        whiteNoiseMIBits SigmaH σsq X_ideal =
          ∑ k : Fin K, Real.logb 2 (1 + (γ (Fin.castLE hK k) / σsq) * alloc k) ∧
        ∀ X : Matrix (Fin N) (Fin K) ℂ, ((X * Xᴴ).trace).re ≤ P_tot →
          whiteNoiseMIBits SigmaH σsq X ≤ whiteNoiseMIBits SigmaH σsq X_ideal := by
  have huniv_ne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK_pos⟩, Finset.mem_univ _⟩
  obtain ⟨lam, ⟨hlam_pos, htot⟩, huniq⟩ := Optimization.existsUnique_waterLevel
    (w := fun _ : Fin K ↦ (1 : ℝ)) (g := fun k : Fin K ↦ γ (Fin.castLE hK k) / σsq)
    huniv_ne (fun _ _ ↦ zero_lt_one) (fun k _ ↦ div_pos (hγ_pos k) hσ) hP
  refine ⟨lam, ⟨hlam_pos, htot, ?_⟩, fun lam' ⟨hlam'_pos, htot', _⟩ ↦ huniq lam' ⟨hlam'_pos, htot'⟩⟩
  let alloc := Optimization.waterfillingAlloc (fun _ ↦ 1)
    (fun k : Fin K ↦ γ (Fin.castLE hK k) / σsq) lam
  let X_ideal := topKWaterfillingObs U₀ hK alloc
  change ((X_ideal * X_idealᴴ).trace).re = P_tot ∧
    whiteNoiseMIBits SigmaH σsq X_ideal =
      ∑ k : Fin K, Real.logb 2 (1 + (γ (Fin.castLE hK k) / σsq) * alloc k) ∧
    ∀ X : Matrix (Fin N) (Fin K) ℂ, ((X * Xᴴ).trace).re ≤ P_tot →
      whiteNoiseMIBits SigmaH σsq X ≤ whiteNoiseMIBits SigmaH σsq X_ideal
  have halloc_nn : ∀ k : Fin K, 0 ≤ alloc k :=
    fun k ↦ Optimization.waterfillingAlloc_nonneg _ _ _ k
  have hU_col : U₀ᴴ * U₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hU₀
  have hUhX : U₀ᴴ * X_ideal = Matrix.of fun (i : Fin N) (k : Fin K) ↦
      if i = Fin.castLE hK k then (Real.sqrt (alloc k) : ℂ) else 0 := by
    ext i k
    have hu := congr_fun (congr_fun hU_col i) (Fin.castLE hK k)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hu
    simp only [X_ideal, Matrix.mul_apply, Matrix.conjTranspose_apply, topKWaterfillingObs_apply,
      ← mul_assoc, ← Finset.sum_mul, hu, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  have hgram_w : ∀ w : Fin N → ℝ,
      (U₀ᴴ * X_ideal)ᴴ * Matrix.diagonal (fun i ↦ (w i : ℂ)) * (U₀ᴴ * X_ideal) =
        Matrix.diagonal fun k : Fin K ↦ (w (Fin.castLE hK k) * alloc k : ℂ) := fun w ↦ by
    rw [hUhX]; ext k₁ k₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Complex.star_def, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases h : k₁ = k₂
    · subst h; simp only [↓reduceIte, Complex.conj_ofReal]
      calc (Real.sqrt (alloc k₁) : ℂ) * (w (Fin.castLE hK k₁) : ℂ) * (Real.sqrt (alloc k₁) : ℂ)
          = (w (Fin.castLE hK k₁) : ℂ) *
              ((Real.sqrt (alloc k₁) : ℂ) * (Real.sqrt (alloc k₁) : ℂ)) := by ring
        _ = (w (Fin.castLE hK k₁) * alloc k₁ : ℂ) := by
          rw [show (Real.sqrt (alloc k₁) : ℂ) * (Real.sqrt (alloc k₁) : ℂ) = (alloc k₁ : ℂ) by
            norm_cast; exact Real.mul_self_sqrt (halloc_nn k₁)]
    · simp [h, Ne.symm h]
  have hXhX : X_idealᴴ * X_ideal = Matrix.diagonal fun k ↦ (alloc k : ℂ) := by
    have h := hgram_w (fun _ ↦ 1)
    simp only [Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one, one_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
    have hU_row : U₀ * U₀ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU₀
    calc X_idealᴴ * X_ideal = X_idealᴴ * (U₀ * U₀ᴴ) * X_ideal := by rw [hU_row, Matrix.mul_one]
      _ = Matrix.diagonal fun k ↦ (alloc k : ℂ) := by simpa only [Matrix.mul_assoc] using h
  have htr : ((X_ideal * X_idealᴴ).trace).re = P_tot := by
    rw [Matrix.trace_mul_comm, hXhX, Matrix.trace_diagonal, Complex.re_sum]
    simp only [Complex.ofReal_re]; rw [Optimization.sum_waterfillingAlloc _ _ Finset.univ lam, htot]
  have hX_gram : X_idealᴴ * SigmaH * X_ideal =
      Matrix.diagonal fun k : Fin K ↦ (γ (Fin.castLE hK k) * alloc k : ℂ) := by
    have h := hgram_w γ; rw [hSigma]
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      using h
  have hMI_val : whiteNoiseMIBits SigmaH σsq X_ideal =
      ∑ k : Fin K, Real.logb 2 (1 + (γ (Fin.castLE hK k) / σsq) * alloc k) := by
    rw [whiteNoiseMIBits_def, hX_gram]
    have hmat : (1 + (σsq : ℂ)⁻¹ •
        Matrix.diagonal fun k : Fin K ↦ (γ (Fin.castLE hK k) * alloc k : ℂ)) =
        Matrix.diagonal fun k : Fin K ↦
          ((1 + (γ (Fin.castLE hK k) / σsq) * alloc k : ℝ) : ℂ) := by
      ext k₁ k₂; simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, smul_eq_mul]
      split_ifs with h
      · subst h; push_cast; ring
      · simp
    rw [hmat, Matrix.det_diagonal]
    have hc : (∏ k : Fin K, ((1 + (γ (Fin.castLE hK k) / σsq) * alloc k : ℝ) : ℂ)) =
        ((∏ k : Fin K, (1 + (γ (Fin.castLE hK k) / σsq) * alloc k) : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.ofReal_re]
    exact Real.logb_prod _ _ fun k _ ↦ by
      linarith [mul_nonneg (div_nonneg (hγ_pos k).le hσ.le) (halloc_nn k)]
  have hPSD : SigmaH.PosSemidef := by
    rw [hSigma]
    exact (Matrix.posSemidef_unitary_mul_diagonal_mul_conjTranspose_iff ⟨U₀, hU₀⟩ γ).mpr hγ_nn
  have hev : ∀ k : Fin K, hPSD.isHermitian.eigenvalues₀
      (Fin.cast (Fintype.card_fin N).symm (Fin.castLE hK k)) = γ (Fin.castLE hK k) := fun k ↦ by
    simpa using eigenvalues₀_eq_of_unitary_diagonal_antitone hU₀ hAnt hSigma hPSD.isHermitian
      (Fin.cast (Fintype.card_fin N).symm (Fin.castLE hK k))
  refine ⟨htr, hMI_val, fun X hX ↦ ?_⟩
  rw [hMI_val]; simpa only [hev] using whiteNoiseMIBits_le_topK_waterfilling hPSD hK
    (fun k ↦ by rw [hev k]; exact hγ_pos k) hσ hlam_pos (by simpa only [hev] using htot) hX

/-- **MIMO observation-block top-`K` water-filling optimality and attainability**: for any
positive-semidefinite channel covariance `SigmaH : Matrix (Fin N_T × Fin N_R) (Fin N_T × Fin N_R) ℂ`
with `Fintype.card (Fin Q × Fin N_RF) ≤ Fintype.card (Fin N_T × Fin N_R)` whose top `Q * N_RF`
eigenvalues are strictly positive, `0 < σsq`, and `0 < P_tot`, there exists a unique water-level
multiplier `lam > 0` meeting total power `P_tot`, bounding `whiteNoiseMIBits SigmaH σsq X` over all
`X : Matrix (Fin N_T × Fin N_R) (Fin Q × Fin N_RF) ℂ` with `Re(Tr(X Xᴴ)) ≤ P_tot`, and attained
with equality by an explicit ideal observation matrix `X_ideal` satisfying
`Re(Tr(X_ideal X_idealᴴ)) = P_tot`. -/
theorem existsUnique_topK_waterfilling_mimo {N_T N_R Q N_RF : ℕ} [NeZero Q] [NeZero N_RF]
    {SigmaH : Matrix (Fin N_T × Fin N_R) (Fin N_T × Fin N_R) ℂ} (hSigma : SigmaH.PosSemidef)
    (hK : Fintype.card (Fin Q × Fin N_RF) ≤ Fintype.card (Fin N_T × Fin N_R))
    (hγ_pos : ∀ k : Fin (Fintype.card (Fin Q × Fin N_RF)),
      0 < hSigma.isHermitian.eigenvalues₀ (Fin.castLE hK k))
    {σsq P_tot : ℝ} (hσ : 0 < σsq) (hP : 0 < P_tot) :
    ∃! lam : ℝ, 0 < lam ∧
      Optimization.waterLevelTotal (fun _ ↦ 1)
        (fun k : Fin (Fintype.card (Fin Q × Fin N_RF)) ↦
          hSigma.isHermitian.eigenvalues₀ (Fin.castLE hK k) / σsq)
        Finset.univ lam = P_tot ∧
      let cap := ∑ k : Fin (Fintype.card (Fin Q × Fin N_RF)), Real.logb 2
        (1 + (hSigma.isHermitian.eigenvalues₀ (Fin.castLE hK k) / σsq) *
          Optimization.waterfillingAlloc (fun _ ↦ 1)
            (fun j : Fin (Fintype.card (Fin Q × Fin N_RF)) ↦
              hSigma.isHermitian.eigenvalues₀ (Fin.castLE hK j) / σsq) lam k)
      (∀ X : Matrix (Fin N_T × Fin N_R) (Fin Q × Fin N_RF) ℂ, ((X * Xᴴ).trace).re ≤ P_tot →
        whiteNoiseMIBits SigmaH σsq X ≤ cap) ∧
      ∃ X_ideal : Matrix (Fin N_T × Fin N_R) (Fin Q × Fin N_RF) ℂ,
        ((X_ideal * X_idealᴴ).trace).re = P_tot ∧ whiteNoiseMIBits SigmaH σsq X_ideal = cap := by
  let N := Fintype.card (Fin N_T × Fin N_R)
  let K := Fintype.card (Fin Q × Fin N_RF)
  let eR : Fin N ≃ Fin N_T × Fin N_R := Fintype.equivOfCardEq (Fintype.card_fin N)
  let eC : Fin K ≃ Fin Q × Fin N_RF := (Fintype.equivFin (Fin Q × Fin N_RF)).symm
  obtain ⟨U₀, hU₀, hSub⟩ := spectral_unitary_eigenvalues₀ hSigma.isHermitian
  obtain ⟨lam, ⟨hlam_pos, htot, htr, hMI_eq, hmax⟩, _⟩ := topKWaterfillingObs_spec hU₀
    hSigma.isHermitian.eigenvalues₀_antitone (fun i ↦ hSigma.eigenvalues₀_nonneg i)
    hSub hK Fintype.card_pos hγ_pos hσ hP
  have htr_sub : ∀ Y : Matrix (Fin N) (Fin K) ℂ,
      ((Y.submatrix eR.symm eC.symm * (Y.submatrix eR.symm eC.symm)ᴴ).trace).re =
        ((Y * Yᴴ).trace).re := fun Y ↦ by
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply]
    exact (eR.symm.sum_comp fun i ↦ ∑ k, Y i (eC.symm k) *
      star (Y i (eC.symm k))).trans
      (Finset.sum_congr rfl fun i _ ↦ eC.symm.sum_comp fun k ↦ Y i k * star (Y i k))
  have hMI_sub : ∀ Y : Matrix (Fin N) (Fin K) ℂ,
      whiteNoiseMIBits SigmaH σsq (Y.submatrix eR.symm eC.symm) =
        whiteNoiseMIBits (SigmaH.submatrix eR eR) σsq Y := fun Y ↦ by
    simpa [Matrix.submatrix_submatrix] using
      (whiteNoiseMIBits_submatrix_row_col SigmaH σsq (Y.submatrix eR.symm eC.symm) eR eC).symm
  refine ⟨lam, ⟨hlam_pos, htot, fun X hX ↦ ?_,
    ⟨(topKWaterfillingObs U₀ hK _).submatrix eR.symm eC.symm,
      by rw [htr_sub]; exact htr, by rw [hMI_sub]; exact hMI_eq⟩⟩,
    fun lam' ⟨hlam'_pos, htot', _⟩ ↦
      (Optimization.existsUnique_waterLevel (w := fun _ : Fin K ↦ (1 : ℝ))
        (g := fun k : Fin K ↦ hSigma.isHermitian.eigenvalues₀ (Fin.castLE hK k) / σsq)
        ⟨⟨0, Fintype.card_pos⟩, Finset.mem_univ _⟩
        (fun _ _ ↦ zero_lt_one) (fun k _ ↦ div_pos (hγ_pos k) hσ) hP).unique
        ⟨hlam'_pos, htot'⟩ ⟨hlam_pos, htot⟩⟩
  let Y : Matrix (Fin N) (Fin K) ℂ := X.submatrix eR eC
  have hXY : Y.submatrix eR.symm eC.symm = X := by simp [Y, Matrix.submatrix_submatrix]
  rw [← hXY, hMI_sub Y, ← hMI_eq]
  exact hmax Y (by rwa [← htr_sub Y, hXY])

end IdealWaterfilling

/-! ### 4. Worked `3 × 5` 2D Ice-Filling Trajectory & Exact Ideal Water Level -/

section WorkedExample

/-- Initial `3 × 5` ice-level table `σ² / λ⁰_{n_T, n_R}` with `N_T = 3`, `N_R = 5`, `N_RF = 3`,
`P = 2`, `Q = 4`, and `σ² = 1`, where `Fin 5` indexes each five-entry receive column in ascending
bottom-to-top order (`0` = bottom row, `4` = top row). -/
def ex2InitIce : Fin 3 → Fin 5 → ℝ
  | 0 => ![1.1, 1.2, 1.8, 1.9, 2.1]
  | 1 => ![2.1, 2.5, 3.0, 3.4, 4.1]
  | 2 => ![2.5, 3.2, 3.3, 4.1, 4.4]

lemma ex2InitIce_def : ex2InitIce = fun
    | (0 : Fin 3) => ![1.1, 1.2, 1.8, 1.9, 2.1]
    | 1 => ![2.1, 2.5, 3.0, 3.4, 4.1]
    | 2 => ![2.5, 3.2, 3.3, 4.1, 4.4] := by rfl

/-- Initial `3 × 5` eigenvalue table `λ⁰_{n_T, n_R} = 1 / ex2InitIce n_T n_R` (`σ² = 1`). -/
noncomputable def ex2Lam0 : Fin 3 → Fin 5 → ℝ :=
  fun nT nR ↦ 1 / ex2InitIce nT nR

lemma ex2Lam0_def : ex2Lam0 = fun nT nR ↦ 1 / ex2InitIce nT nR := by rfl

@[simp, grind =]
theorem ex2Lam0_apply (nT : Fin 3) (nR : Fin 5) :
    ex2Lam0 nT nR = 1 / ex2InitIce nT nR := by rfl

private lemma ex2InitIce_pos (nT : Fin 3) (nR : Fin 5) : 0 < ex2InitIce nT nR := by
  fin_cases nT <;> fin_cases nR <;> simp [ex2InitIce_def] <;> norm_num

private lemma ex2Lam0_pos (nT : Fin 3) (nR : Fin 5) : 0 < ex2Lam0 nT nR :=
  one_div_pos.mpr (ex2InitIce_pos nT nR)

private lemma eigSelObjective_lt_of_ice_prod_lt {N_T N_R : ℕ} {P σsq : ℝ}
    {lam : Fin N_T → Fin N_R → ℝ} (hP : 0 ≤ P) (hσ : 0 < σsq)
    (nT₁ nT₂ : Fin N_T) (s₁ s₂ : Finset (Fin N_R))
    (hlam₁ : ∀ j ∈ s₁, 0 < lam nT₁ j) (hlam₂ : ∀ j ∈ s₂, 0 < lam nT₂ j)
    (hprod : ∏ j ∈ s₁, (1 + P / iceLevel σsq (lam nT₁ j)) <
      ∏ j ∈ s₂, (1 + P / iceLevel σsq (lam nT₂ j))) :
    eigSelObjective P σsq lam nT₁ s₁ < eigSelObjective P σsq lam nT₂ s₂ := by
  have hrew : ∀ (nT : Fin N_T) (s : Finset (Fin N_R)), (∀ j ∈ s, 0 < lam nT j) →
      eigSelObjective P σsq lam nT s =
        Real.logb 2 (∏ j ∈ s, (1 + P / iceLevel σsq (lam nT j))) ∧
      0 < ∏ j ∈ s, (1 + P / iceLevel σsq (lam nT j)) := fun nT s hl ↦ by
    have hterm : ∀ j ∈ s, 1 + (P * lam nT j) / σsq = 1 + P / iceLevel σsq (lam nT j) :=
      fun j hj ↦ by rw [iceLevel_def]; have h1 := (hl j hj).ne'; field_simp [hσ.ne', h1]
    have hpos : ∀ j ∈ s, 0 < 1 + P / iceLevel σsq (lam nT j) := fun j hj ↦ by
      rw [← hterm j hj]; linarith [div_nonneg (mul_nonneg hP (hl j hj).le) hσ.le]
    refine ⟨?_, Finset.prod_pos hpos⟩
    rw [eigSelObjective_def, Finset.sum_congr rfl fun j hj ↦ congrArg (Real.logb 2) (hterm j hj),
      ← Real.logb_prod _ _ fun j hj ↦ (hpos j hj).ne']
  obtain ⟨heq₁, hpos₁⟩ := hrew nT₁ s₁ hlam₁
  obtain ⟨heq₂, _⟩ := hrew nT₂ s₂ hlam₂
  rw [heq₁, heq₂]; exact Real.logb_lt_logb one_lt_two hpos₁ hprod

private lemma ex2_step_transition {t : ℕ} {ice nextIce : Fin 3 → Fin 5 → ℝ}
    {s : Fin 3 → Finset (Fin 5)} {c : Fin 3 → ℝ} {nT_opt : Fin 3}
    (hice : ∀ nT nR, iceLevel 1 (greedy2DIFState 2 1 3 ex2Lam0 t nT nR) = ice nT nR)
    (hcard : ∀ nT, (s nT).card = 3) (hpos_ice : ∀ nT i, 0 < ice nT i)
    (hle_in : ∀ nT, ∀ i ∈ s nT, ice nT i ≤ c nT)
    (hlt_out : ∀ nT, ∀ j ∉ s nT, c nT < ice nT j)
    (hbest : ∀ nT : Fin 3, nT ≠ nT_opt →
      ∏ j ∈ s nT, (1 + 2 / ice nT j) < ∏ j ∈ s nT_opt, (1 + 2 / ice nT_opt j))
    (hnext : ∀ nT nR,
      ice nT nR + (if nT = nT_opt ∧ nR ∈ s nT_opt then 2 else 0) = nextIce nT nR) :
    eigSelChoice 2 1 (greedy2DIFState 2 1 3 ex2Lam0 t) 3 = (nT_opt, s nT_opt) ∧
      ∀ nT nR, iceLevel 1 (greedy2DIFState 2 1 3 ex2Lam0 (t + 1) nT nR) = nextIce nT nR := by
  have hP : (0 : ℝ) ≤ 2 := by norm_num
  have hσ : (0 : ℝ) < 1 := by norm_num
  have hpos : ∀ nT nR, 0 < greedy2DIFState 2 1 3 ex2Lam0 t nT nR :=
    greedy2DIFState_pos hP hσ 3 ex2Lam0_pos t
  have hlam_eq : ∀ nT nR, greedy2DIFState 2 1 3 ex2Lam0 t nT nR = 1 / ice nT nR := fun nT nR ↦ by
    rw [← hice nT nR, iceLevel_def]; have hp := (hpos nT nR).ne'; field_simp [hp]
  have hrx : ∀ nT : Fin 3, eigSelReceiveChoice (greedy2DIFState 2 1 3 ex2Lam0 t) 3 nT = s nT :=
    fun nT ↦ by
      rw [eigSelReceiveChoice_def]
      refine topKIndicesFin_eq_of_lt (by decide) (hcard nT) fun i hi j hj ↦ ?_
      rw [hlam_eq nT j, hlam_eq nT i]
      exact one_div_lt_one_div_of_lt (hpos_ice nT i) ((hle_in nT i hi).trans_lt (hlt_out nT j hj))
  have htx : eigSelBestTx 2 1 (greedy2DIFState 2 1 3 ex2Lam0 t) 3 = nT_opt := by
    refine eigSelBestTx_eq_of_strict_max fun nT hnT ↦ ?_
    rw [hrx nT, hrx nT_opt]
    refine eigSelObjective_lt_of_ice_prod_lt hP hσ nT nT_opt (s nT) (s nT_opt)
      (fun j _ ↦ hpos nT j) (fun j _ ↦ hpos nT_opt j) ?_
    simp_rw [hice]; exact hbest nT hnT
  have hch : eigSelChoice 2 1 (greedy2DIFState 2 1 3 ex2Lam0 t) 3 = (nT_opt, s nT_opt) := by
    rw [eigSelChoice_def, htx, hrx nT_opt]
  refine ⟨hch, fun nT nR ↦ ?_⟩
  have hstep := iceLevel_greedy2DIFState_succ hP hσ 3 ex2Lam0_pos t nT nR
  dsimp only at hstep; rw [hch, hice nT nR] at hstep; exact hstep.trans (hnext nT nR)

private def ex2Ice1 : Fin 3 → Fin 5 → ℝ
  | 0 => ![3.1, 3.2, 3.8, 1.9, 2.1] | 1 => ![2.1, 2.5, 3.0, 3.4, 4.1]
  | 2 => ![2.5, 3.2, 3.3, 4.1, 4.4]

private def ex2Ice2 : Fin 3 → Fin 5 → ℝ
  | 0 => ![5.1, 3.2, 3.8, 3.9, 4.1] | 1 => ![2.1, 2.5, 3.0, 3.4, 4.1]
  | 2 => ![2.5, 3.2, 3.3, 4.1, 4.4]

private def ex2Ice3 : Fin 3 → Fin 5 → ℝ
  | 0 => ![5.1, 3.2, 3.8, 3.9, 4.1] | 1 => ![4.1, 4.5, 5.0, 3.4, 4.1]
  | 2 => ![2.5, 3.2, 3.3, 4.1, 4.4]

private def ex2Ice4 : Fin 3 → Fin 5 → ℝ
  | 0 => ![5.1, 3.2, 3.8, 3.9, 4.1] | 1 => ![4.1, 4.5, 5.0, 3.4, 4.1]
  | 2 => ![4.5, 5.2, 5.3, 4.1, 4.4]

private lemma ex2_step0 :
    eigSelChoice 2 1 (greedy2DIFState 2 1 3 ex2Lam0 0) 3 = (0, {0, 1, 2}) ∧
      ∀ nT nR, iceLevel 1 (greedy2DIFState 2 1 3 ex2Lam0 1 nT nR) = ex2Ice1 nT nR :=
  ex2_step_transition (ice := ex2InitIce) (nextIce := ex2Ice1)
    (s := fun | 0 => {0, 1, 2} | 1 => {0, 1, 2} | 2 => {0, 1, 2}) (c := ![1.8, 3.0, 3.3])
    (nT_opt := 0) (fun nT nR ↦ by simp [iceLevel_def]) (fun nT ↦ by fin_cases nT <;> decide)
    ex2InitIce_pos
    (fun nT i hi ↦ by fin_cases nT <;> fin_cases i <;> simp_all [ex2InitIce_def] <;> norm_num)
    (fun nT j hj ↦ by fin_cases nT <;> fin_cases j <;> simp_all [ex2InitIce_def] <;> norm_num)
    (fun nT hnT ↦ by fin_cases nT <;> simp_all [ex2InitIce_def] <;> norm_num)
    (fun nT nR ↦ by fin_cases nT <;> fin_cases nR <;> simp [ex2InitIce_def, ex2Ice1] <;> norm_num)

private lemma ex2_step1 :
    eigSelChoice 2 1 (greedy2DIFState 2 1 3 ex2Lam0 1) 3 = (0, {0, 3, 4}) ∧
      ∀ nT nR, iceLevel 1 (greedy2DIFState 2 1 3 ex2Lam0 2 nT nR) = ex2Ice2 nT nR :=
  ex2_step_transition (ice := ex2Ice1) (nextIce := ex2Ice2)
    (s := fun | 0 => {0, 3, 4} | 1 => {0, 1, 2} | 2 => {0, 1, 2}) (c := ![3.1, 3.0, 3.3])
    (nT_opt := 0) ex2_step0.2 (fun nT ↦ by fin_cases nT <;> decide)
    (fun nT i ↦ by fin_cases nT <;> fin_cases i <;> simp [ex2Ice1] <;> norm_num)
    (fun nT i hi ↦ by fin_cases nT <;> fin_cases i <;> simp_all [ex2Ice1] <;> norm_num)
    (fun nT j hj ↦ by fin_cases nT <;> fin_cases j <;> simp_all [ex2Ice1] <;> norm_num)
    (fun nT hnT ↦ by fin_cases nT <;> simp_all [ex2Ice1] <;> norm_num)
    (fun nT nR ↦ by fin_cases nT <;> fin_cases nR <;> simp [ex2Ice1, ex2Ice2] <;> norm_num)

private lemma ex2_step2 :
    eigSelChoice 2 1 (greedy2DIFState 2 1 3 ex2Lam0 2) 3 = (1, {0, 1, 2}) ∧
      ∀ nT nR, iceLevel 1 (greedy2DIFState 2 1 3 ex2Lam0 3 nT nR) = ex2Ice3 nT nR :=
  ex2_step_transition (ice := ex2Ice2) (nextIce := ex2Ice3)
    (s := fun | 0 => {1, 2, 3} | 1 => {0, 1, 2} | 2 => {0, 1, 2}) (c := ![3.9, 3.0, 3.3])
    (nT_opt := 1) ex2_step1.2 (fun nT ↦ by fin_cases nT <;> decide)
    (fun nT i ↦ by fin_cases nT <;> fin_cases i <;> simp [ex2Ice2] <;> norm_num)
    (fun nT i hi ↦ by fin_cases nT <;> fin_cases i <;> simp_all [ex2Ice2] <;> norm_num)
    (fun nT j hj ↦ by fin_cases nT <;> fin_cases j <;> simp_all [ex2Ice2] <;> norm_num)
    (fun nT hnT ↦ by fin_cases nT <;> simp_all [ex2Ice2] <;> norm_num)
    (fun nT nR ↦ by fin_cases nT <;> fin_cases nR <;> simp [ex2Ice2, ex2Ice3] <;> norm_num)

private lemma ex2_step3 :
    eigSelChoice 2 1 (greedy2DIFState 2 1 3 ex2Lam0 3) 3 = (2, {0, 1, 2}) ∧
      ∀ nT nR, iceLevel 1 (greedy2DIFState 2 1 3 ex2Lam0 4 nT nR) = ex2Ice4 nT nR :=
  ex2_step_transition (ice := ex2Ice3) (nextIce := ex2Ice4)
    (s := fun | 0 => {1, 2, 3} | 1 => {0, 3, 4} | 2 => {0, 1, 2}) (c := ![3.9, 4.1, 3.3])
    (nT_opt := 2) ex2_step2.2 (fun nT ↦ by fin_cases nT <;> decide)
    (fun nT i ↦ by fin_cases nT <;> fin_cases i <;> simp [ex2Ice3] <;> norm_num)
    (fun nT i hi ↦ by fin_cases nT <;> fin_cases i <;> simp_all [ex2Ice3] <;> norm_num)
    (fun nT j hj ↦ by fin_cases nT <;> fin_cases j <;> simp_all [ex2Ice3] <;> norm_num)
    (fun nT hnT ↦ by fin_cases nT <;> simp_all [ex2Ice3] <;> norm_num)
    (fun nT nR ↦ by fin_cases nT <;> fin_cases nR <;> simp [ex2Ice3, ex2Ice4] <;> norm_num)

/-- All four greedy selection steps of `greedy2DIFState 2 1 3 ex2Lam0` (with `Fin 5` indexing each
column bottom-to-top):
slot `0` selects `(0, {0, 1, 2})` (`{1.1, 1.2, 1.8}`),
slot `1` selects `(0, {0, 3, 4})` (`{3.1, 1.9, 2.1}`),
slot `2` selects `(1, {0, 1, 2})` (`{2.1, 2.5, 3.0}`), and
slot `3` selects `(2, {0, 1, 2})` (`{2.5, 3.2, 3.3}`). -/
theorem ex2_greedy_steps :
    eigSelChoice 2 1 (greedy2DIFState 2 1 3 ex2Lam0 0) 3 = (0, {0, 1, 2}) ∧
      eigSelChoice 2 1 (greedy2DIFState 2 1 3 ex2Lam0 1) 3 = (0, {0, 3, 4}) ∧
      eigSelChoice 2 1 (greedy2DIFState 2 1 3 ex2Lam0 2) 3 = (1, {0, 1, 2}) ∧
      eigSelChoice 2 1 (greedy2DIFState 2 1 3 ex2Lam0 3) 3 = (2, {0, 1, 2}) :=
  ⟨ex2_step0.1, ex2_step1.1, ex2_step2.1, ex2_step3.1⟩

/-- Final `3 × 5` ice-level table after `Q = 4` greedy pilot slots. -/
theorem ex2_final_ice_table :
    let finalIce : Fin 3 → Fin 5 → ℝ
      | 0 => ![5.1, 3.2, 3.8, 3.9, 4.1]
      | 1 => ![4.1, 4.5, 5.0, 3.4, 4.1]
      | 2 => ![4.5, 5.2, 5.3, 4.1, 4.4]
    ∀ nT nR, iceLevel 1 (greedy2DIFState 2 1 3 ex2Lam0 4 nT nR) = finalIce nT nR := by
  intro finalIce nT nR; rw [ex2_step3.2 nT nR]; fin_cases nT <;> fin_cases nR <;> rfl

/-- Exact ideal water-filling level `β = 603 / 140` (`lam = 140 / 603`) allocating total power
`P * N_RF * Q = 24` across the `3 × 5` eigenmodes of `ex2Lam0`. -/
theorem ex2_waterLevelTotal :
    Optimization.waterLevelTotal (fun _ : Fin 3 × Fin 5 ↦ 1)
      (fun p : Fin 3 × Fin 5 ↦ ex2Lam0 p.1 p.2) Finset.univ (140 / 603) = 24 := by
  rw [Optimization.waterLevelTotal_def, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fin.sum_univ_five, ex2Lam0_apply, ex2InitIce_def]; norm_num

/-- Two-decimal agreement `|603 / 140 - 4.31| < 3 / 1000` for the exact water level
`603 / 140`. -/
theorem ex2_waterLevel_approx : |(603 / 140 : ℝ) - 4.31| < 3 / 1000 := by norm_num

end WorkedExample

/-! ### 5. Specialization to 1D Ice Filling & Multi-RF Comparison -/

section OneDimIFComparison

/-- When `N_T = 1`, `eigSelBestTx` is constantly `0`. -/
@[simp]
theorem eigSelBestTx_eq_zero_of_one {N_R : ℕ} (P σsq : ℝ)
    (lam : Fin 1 → Fin N_R → ℝ) (N_RF : ℕ) :
    eigSelBestTx P σsq lam N_RF = 0 := Subsingleton.elim _ 0

/-- Under `N_T = 1`, `N_RF = 1`, and `P = 1`, `greedy2DIFState` reduces to 1D receive ice filling:
at each slot `t`, a single receive eigenmode `nR_opt` maximizing `β^t` (minimizing `iceLevel σsq`)
is selected and its ice level increases by `1`. -/
theorem greedy2DIF_one_tx_rf_step {N_R : ℕ} (hNR : 1 ≤ N_R) {σsq : ℝ} (hσ : 0 < σsq)
    {β₀ : Fin N_R → ℝ} (hβ₀ : ∀ nR, 0 < β₀ nR) (t : ℕ) :
    let lam₀ : Fin 1 → Fin N_R → ℝ := fun _ nR ↦ β₀ nR
    let state := greedy2DIFState 1 σsq 1 lam₀
    ∃ nR_opt : Fin N_R,
      eigSelChoice 1 σsq (state t) 1 = (0, {nR_opt}) ∧
      (∀ nR : Fin N_R, state t 0 nR ≤ state t 0 nR_opt) ∧
      (∀ nR : Fin N_R,
        iceLevel σsq (state t 0 nR_opt) ≤ iceLevel σsq (state t 0 nR)) ∧
      ∀ nR : Fin N_R,
        iceLevel σsq (state (t + 1) 0 nR) =
          iceLevel σsq (state t 0 nR) + if nR = nR_opt then 1 else 0 := by
  intro lam₀ state
  have hP : (0 : ℝ) ≤ 1 := zero_le_one
  have hlam₀_pos : ∀ i j, 0 < lam₀ i j := fun _ j ↦ hβ₀ j
  have hcard : (eigSelReceiveChoice (state t) 1 0).card = 1 := by
    rw [card_eigSelReceiveChoice, Nat.min_eq_left hNR]
  obtain ⟨nR_opt, hnR_eq⟩ := Finset.card_eq_one.mp hcard
  have hle : ∀ nR : Fin N_R, state t 0 nR ≤ state t 0 nR_opt := fun nR ↦ by
    by_cases hmem : nR = nR_opt
    · rw [hmem]
    · have hin : nR_opt ∈ topKIndicesFin (state t 0) 1 := by
        rw [← eigSelReceiveChoice_def, hnR_eq]; exact Finset.mem_singleton_self nR_opt
      have hout : nR ∉ topKIndicesFin (state t 0) 1 := by
        rw [← eigSelReceiveChoice_def, hnR_eq]; simpa using hmem
      exact row_le_of_mem_topKIndicesFin hin hout
  refine ⟨nR_opt, by rw [eigSelChoice_def, eigSelBestTx_eq_zero_of_one, hnR_eq], hle,
    fun nR ↦ ?_, fun nR ↦ ?_⟩
  · rw [iceLevel_def, iceLevel_def]
    exact div_le_div_of_nonneg_left hσ.le (greedy2DIFState_pos hP hσ 1 hlam₀_pos t 0 nR) (hle nR)
  · have hstep := iceLevel_greedy2DIFState_succ hP hσ 1 hlam₀_pos t 0 nR
    dsimp only at hstep; rw [eigSelChoice_def, eigSelBestTx_eq_zero_of_one, hnR_eq] at hstep
    simpa [state] using hstep

/-- **1D IF adjacent-slot duplicate combiner vs multi-RF 2DIF orthogonal combiner**: there exist
an orthonormal receive basis `b` and positive spectrum `lam₀` on `Fin 2` for which 1D IF
(`N_RF = 1`) selects the exact same combiner vector at adjacent slots `t = 0` and `t = 1`
(producing identical scalar observations `(w₀ᴴ r) = (w₁ᴴ r)` for every received signal `r`),
whereas 2DIF with `N_RF = 2` simultaneously produces distinct orthonormal combiner columns
(`Wᴴ W = 1`). -/
theorem exists_if1D_duplicate_vs_2dif_orthogonal :
    ∃ (b : Fin 2 → Fin 2 → ℂ) (lam₀ : Fin 1 → Fin 2 → ℝ),
      (∀ j₁ j₂, star (b j₁) ⬝ᵥ b j₂ = if j₁ = j₂ then 1 else 0) ∧
      (∀ i j, 0 < lam₀ i j) ∧
      greedy2DIFCombiner 1 1 b lam₀ 0 (by decide : 1 ≤ 2) =
        greedy2DIFCombiner 1 1 b lam₀ 1 (by decide : 1 ≤ 2) ∧
      (∀ r : Fin 2 → ℂ,
        ((greedy2DIFCombiner 1 1 b lam₀ 0 (by decide : 1 ≤ 2))ᴴ *ᵥ r) 0 =
          ((greedy2DIFCombiner 1 1 b lam₀ 1 (by decide : 1 ≤ 2))ᴴ *ᵥ r) 0) ∧
      (greedy2DIFCombiner 1 1 b lam₀ 0 (le_rfl : 2 ≤ 2))ᴴ *
        greedy2DIFCombiner 1 1 b lam₀ 0 (le_rfl : 2 ≤ 2) = 1 ∧
      (fun r ↦ greedy2DIFCombiner 1 1 b lam₀ 0 (le_rfl : 2 ≤ 2) r 0) ≠
        (fun r ↦ greedy2DIFCombiner 1 1 b lam₀ 0 (le_rfl : 2 ≤ 2) r 1) := by
  let b : Fin 2 → Fin 2 → ℂ := fun | 0 => ![1, 0] | 1 => ![0, 1]
  let lam₀ : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![2, 1 / 2]
  have hb : ∀ j₁ j₂, star (b j₁) ⬝ᵥ b j₂ = if j₁ = j₂ then 1 else 0 := fun j₁ j₂ ↦ by
    fin_cases j₁ <;> fin_cases j₂ <;> simp [b, dotProduct, Fin.sum_univ_two]
  have hlam₀ : ∀ i j, 0 < lam₀ i j := fun i j ↦ by fin_cases i; fin_cases j <;> simp [lam₀]
  have hrx0 : eigSelReceiveChoice (greedy2DIFState 1 1 1 lam₀ 0) 1 0 = {0} := by
    rw [eigSelReceiveChoice_def]
    refine topKIndicesFin_eq_of_lt (by decide) (by decide) fun i hi j hj ↦ ?_
    fin_cases i <;> fin_cases j <;> simp_all [lam₀]; norm_num
  have hrx1 : eigSelReceiveChoice (greedy2DIFState 1 1 1 lam₀ 1) 1 0 = {0} := by
    rw [eigSelReceiveChoice_def]
    refine topKIndicesFin_eq_of_lt (by decide) (by decide) fun i hi j hj ↦ ?_
    have hch0 : eigSelChoice 1 1 (greedy2DIFState 1 1 1 lam₀ 0) 1 = (0, {0}) := by
      rw [eigSelChoice_def, eigSelBestTx_eq_zero_of_one, hrx0]
    rw [greedy2DIFState_succ]; dsimp only; rw [hch0]
    fin_cases i <;> fin_cases j <;> simp_all [iceStep_def, lam₀]; norm_num
  have hlst_of_singleton : ∀ (row : Fin 2 → ℝ), topKIndicesFin row 1 = {0} →
      (eigSelRowOrderList row).take 1 = [0] := fun row htop ↦ by
    have hlen : ((eigSelRowOrderList row).take 1).length = 1 := by
      rw [List.length_take, eigSelRowOrderList_length]; rfl
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
    have hx0 : x = 0 := by rw [topKIndicesFin_def, hx] at htop; simpa using htop
    rw [hx, hx0]
  have hw_eq : greedy2DIFCombiner 1 1 b lam₀ 0 (by decide : 1 ≤ 2) =
      greedy2DIFCombiner 1 1 b lam₀ 1 (by decide : 1 ≤ 2) := by
    have hl0 : eigSelReceiveList (greedy2DIFState 1 1 1 lam₀ 0) 1 0 = [0] := by
      rw [eigSelReceiveList_def]; exact hlst_of_singleton _ (by rwa [← eigSelReceiveChoice_def])
    have hl1 : eigSelReceiveList (greedy2DIFState 1 1 1 lam₀ 1) 1 0 = [0] := by
      rw [eigSelReceiveList_def]; exact hlst_of_singleton _ (by rwa [← eigSelReceiveChoice_def])
    rw [greedy2DIFCombiner_def, greedy2DIFCombiner_def]
    simp only [eigSelBestTx_eq_zero_of_one, hl0, hl1]
  have horth := greedy2DIFCombiner_conjTranspose_mul_self 1 1 hb lam₀ 0 (le_rfl : 2 ≤ 2)
  have hdistinct : (fun r ↦ greedy2DIFCombiner 1 1 b lam₀ 0 (le_rfl : 2 ≤ 2) r 0) ≠
      (fun r ↦ greedy2DIFCombiner 1 1 b lam₀ 0 (le_rfl : 2 ≤ 2) r 1) := fun hcol_eq ↦ by
    have h01 := congr_fun (congr_fun horth 0) 1
    have h00 := congr_fun (congr_fun horth 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte] at h01 h00
    have heq_sum : (∑ x : Fin 2,
        star (greedy2DIFCombiner 1 1 b lam₀ 0 (le_rfl : 2 ≤ 2) x 0) *
          greedy2DIFCombiner 1 1 b lam₀ 0 (le_rfl : 2 ≤ 2) x 1) =
        ∑ x : Fin 2, star (greedy2DIFCombiner 1 1 b lam₀ 0 (le_rfl : 2 ≤ 2) x 0) *
          greedy2DIFCombiner 1 1 b lam₀ 0 (le_rfl : 2 ≤ 2) x 0 :=
      Finset.sum_congr rfl fun x _ ↦ by rw [← congr_fun hcol_eq x]
    exact zero_ne_one (h01.symm.trans (heq_sum.trans h00))
  exact ⟨b, lam₀, hb, hlam₀, hw_eq, fun r ↦ by rw [hw_eq], horth, hdistinct⟩

end OneDimIFComparison

end Papers.arxiv_2510_08887
