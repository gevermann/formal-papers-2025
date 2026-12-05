module

/- Source paper attribution (adapted work):
   Adapted from: A. M. Kabaeva, A. V. Logachov, A. A. Yambartsev,
   "Bounds for the Success Probability in the Odds Theorem",
   arXiv:2511.21370 (2025-11-26, stat1_v4.tex), https://arxiv.org/abs/2511.21370.
   Copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Probability.OptimalStopping.OddsTheorem

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2511_21370.LowerBounds

/-!
# Lower Bounds on the Success Probability in Bruss's Odds Theorem (Case 3 and Corollary)

This module formalizes Case 3 (`s < n`, `1 + 1 / (n - s) < R_s`) and the threshold-only Corollary
(`2 ≤ s`) for the optimal success probability in Bruss's odds theorem from Kabaeva, Logachov, and
Yambartsev (`stat1_v4.tex`), building on Cases 1 and 2 in
`Papers.arxiv_2511_21370.LowerBounds`.

## Main declarations

* `Papers.arxiv_2511_21370.brussValue_gt_case3`,
  `Papers.arxiv_2511_21370.measureReal_brussWinEvent_gt_case3`: strict lower bound
  `(1 + 1 / (n - s)) ^ (-(n - s))` when `s < n` and `1 + 1 / (n - s) < R_s`.
* `Papers.arxiv_2511_21370.case3WitnessProb`,
  `Papers.arxiv_2511_21370.brussThreshold_case3WitnessProb`,
  `Papers.arxiv_2511_21370.brussValue_case3WitnessProb`,
  `Papers.arxiv_2511_21370.tendsto_brussValue_case3WitnessProb`,
  `Papers.arxiv_2511_21370.exists_bruss_case3_near_infimum`: witness sequence `p(α)`
  (`α ∈ (0, 1)`) and `α ↑ 1` limit showing that `(1 + 1 / (n - s)) ^ (-(n - s))` is the exact
  infimum in Case 3.
* `Papers.arxiv_2511_21370.one_add_inv_pow_neg_lt_succ`,
  `Papers.arxiv_2511_21370.brussValue_ge_of_two_le_brussThreshold`,
  `Papers.arxiv_2511_21370.measureReal_brussWinEvent_ge_of_two_le_brussThreshold`: one-step
  monotonicity and threshold-only lower bound `(1 + 1 / (n - s + 1)) ^ (-(n - s + 1))` whenever
  `2 ≤ s`.

## Source correspondence

All references below are to `stat1_v4.tex`:

* Section 1, Theorem 4, Item 3 (lines 362–368) & Section 2.2 (lines 550–585):
  `Papers.arxiv_2511_21370.brussValue_gt_case3`,
  `Papers.arxiv_2511_21370.measureReal_brussWinEvent_gt_case3`,
  `Papers.arxiv_2511_21370.case3WitnessProb`,
  `Papers.arxiv_2511_21370.brussThreshold_case3WitnessProb`,
  `Papers.arxiv_2511_21370.brussValue_case3WitnessProb`,
  `Papers.arxiv_2511_21370.tendsto_brussValue_case3WitnessProb`,
  `Papers.arxiv_2511_21370.exists_bruss_case3_near_infimum`.
* Section 1, Corollary (`\label{cor}`, lines 375–385) & Section 2.3 (lines 590–605):
  `Papers.arxiv_2511_21370.one_add_inv_pow_neg_lt_succ`,
  `Papers.arxiv_2511_21370.brussValue_ge_of_two_le_brussThreshold`,
  `Papers.arxiv_2511_21370.measureReal_brussWinEvent_ge_of_two_le_brussThreshold`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_21370

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory

/-! ### Private tail-filter and Bernoulli-realization helpers -/

private lemma tailFilter_eq_image {n l : ℕ} (hl1 : 1 ≤ l) :
    Finset.univ.filter (fun j : Fin n ↦ l ≤ j.1 + 1) =
      Finset.image (fun k : Fin (n - (l - 1)) ↦ ⟨l - 1 + k.1, by omega⟩) Finset.univ := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hj
    refine ⟨⟨j.1 - (l - 1), by omega⟩, Fin.ext ?_⟩
    dsimp
    omega
  · rintro ⟨k, rfl⟩
    dsimp
    omega

private lemma card_tailFilter {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ l ≤ j.1 + 1)).card = n - l + 1 := by
  rw [tailFilter_eq_image hl1, Finset.card_image_of_injective]
  · simp only [Finset.card_univ, Fintype.card_fin]
    omega
  · intro a b hab
    ext
    simp only [Fin.mk.injEq] at hab
    omega

private lemma nonempty_tailFilter {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ l ≤ j.1 + 1)).Nonempty :=
  ⟨⟨l - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩

private lemma oddsTailSum_eq_sum_filter {n : ℕ} (r : Fin n → ℝ) (l : ℕ) :
    oddsTailSum r l =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ l ≤ j.1 + 1), r j := by
  rw [oddsTailSum_def, ← Finset.sum_filter (p := fun j : Fin n ↦ l ≤ j.1 + 1)]

private lemma prod_one_add_tail_eq_prod_filter {n : ℕ} (r : Fin n → ℝ) (l : ℕ) :
    (∏ j : Fin n, if l ≤ j.1 + 1 then 1 + r j else 1) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ l ≤ j.1 + 1), (1 + r j) := by
  rw [← Finset.prod_filter (p := fun j : Fin n ↦ l ≤ j.1 + 1)]

private lemma integral_brussIndicator_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {I : Fin n → Ω → ℝ} (hI_meas : ∀ j, Measurable (I j))
    (hI_ind : IsBrussIndicator I) (j : Fin n) :
    0 ≤ ∫ ω, I j ω ∂P := by
  rw [integral_brussIndicator_eq_measureReal hI_meas hI_ind j]
  exact measureReal_nonneg

private lemma brussBernoulli_win_eq_value {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (hp_lt : ∀ j, p j < 1) {l : ℕ} (hl : l ≤ n) :
    (brussBernoulliMeasure p hp).real
        (brussWinEvent brussBernoulliInd (brussStoppingTime brussBernoulliInd l)) =
      brussValue p l := by
  have hI_lt : ∀ j, ∫ ω, brussBernoulliInd j ω ∂brussBernoulliMeasure p hp < 1 := fun j ↦ by
    rw [integral_brussBernoulliInd_eq p hp j]
    exact hp_lt j
  rw [measureReal_brussWinEvent_brussStoppingTime measurable_brussBernoulliInd
    isBrussIndicator_brussBernoulliInd (iIndepFun_brussBernoulliInd p hp) hI_lt hl]
  congr 1
  funext j
  exact integral_brussBernoulliInd_eq p hp j

/-! ### Case 3: `s < n` and `1 + 1 / (n - s) < R_s` -/

section Case3

private lemma strict_amgm_case3 {m : ℕ} (hm : 0 < m) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    (2 * (m : ℝ) + 1 - (m : ℝ) * y) * ((m : ℝ) + y) ^ m < ((m : ℝ) + 1) ^ (m + 1) := by
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_real : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  let A : ℝ := 2 * (m : ℝ) + 1 - (m : ℝ) * y
  let B : ℝ := (m : ℝ) + y
  have hA_pos : 0 < A := by
    have hmy : (m : ℝ) * y ≤ (m : ℝ) := mul_le_of_le_one_right hm_real.le hy1.le
    dsimp [A]
    linarith
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hAB_ne : A ≠ B := by
    intro heq
    have hdiff : A - B = ((m : ℝ) + 1) * (1 - y) := by dsimp [A, B]; ring
    rw [heq, sub_self] at hdiff
    have hpos : 0 < ((m : ℝ) + 1) * (1 - y) := mul_pos hm1_real (sub_pos.mpr hy1)
    linarith
  let w : Fin 2 → ℝ := ![1 / ((m : ℝ) + 1), (m : ℝ) / ((m : ℝ) + 1)]
  let z : Fin 2 → ℝ := ![A, B]
  have hw_pos : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < w i := fun i _ ↦ by
    fin_cases i <;> dsimp [w] <;> positivity
  have hw_sum : ∑ i : Fin 2, w i = 1 := by
    rw [Fin.sum_univ_two]
    dsimp [w]
    field_simp [hm1_real.ne']
    ring
  have hz_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ z i := fun i _ ↦ by
    fin_cases i <;> [exact hA_pos.le; exact hB_pos.le]
  have hstrict : ∏ i : Fin 2, z i ^ w i < ∑ i : Fin 2, w i * z i :=
    (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos Finset.univ w z hw_pos hw_sum hz_nonneg).mpr
      ⟨0, Finset.mem_univ 0, 1, Finset.mem_univ 1, hAB_ne⟩
  have hrhs : ∑ i : Fin 2, w i * z i = (m : ℝ) + 1 := by
    rw [Fin.sum_univ_two]
    dsimp [w, z, A, B]
    field_simp [hm1_real.ne']
    ring
  rw [Fin.prod_univ_two] at hstrict
  rw [hrhs] at hstrict
  have hlhs_nonneg : 0 ≤ z 0 ^ w 0 * z 1 ^ w 1 :=
    mul_nonneg (Real.rpow_nonneg hA_pos.le _) (Real.rpow_nonneg hB_pos.le _)
  have hpow := pow_lt_pow_left₀ hstrict hlhs_nonneg (Nat.succ_ne_zero m)
  have hpow_lhs : (z 0 ^ w 0 * z 1 ^ w 1) ^ (m + 1) = A * B ^ m := by
    rw [mul_pow, ← Real.rpow_natCast (z 0 ^ w 0) (m + 1),
      ← Real.rpow_natCast (z 1 ^ w 1) (m + 1),
      ← Real.rpow_mul (hz_nonneg 0 (Finset.mem_univ 0)),
      ← Real.rpow_mul (hz_nonneg 1 (Finset.mem_univ 1))]
    have hw0_mul : w 0 * ((m + 1 : ℕ) : ℝ) = 1 := by
      dsimp [w]
      push_cast
      exact one_div_mul_cancel hm1_real.ne'
    have hw1_mul : w 1 * ((m + 1 : ℕ) : ℝ) = (m : ℝ) := by
      dsimp [w]
      push_cast
      exact div_mul_cancel₀ _ hm1_real.ne'
    rw [hw0_mul, hw1_mul, Real.rpow_one, Real.rpow_natCast]
    rfl
  rwa [hpow_lhs] at hpow

/-- Strict lower bound for `ProbabilityTheory.brussValue` when `s < n` and
`1 + 1 / (n - s) < R_s`. -/
theorem brussValue_gt_case3 {n : ℕ} {p : Fin n → ℝ}
    (hn : 0 < n) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j < 1)
    (hsn_lt : brussThreshold (brussOdds p) < n)
    (hRs_gt : 1 + 1 / ((n - brussThreshold (brussOdds p) : ℕ) : ℝ) <
      oddsTailSum (brussOdds p) (brussThreshold (brussOdds p))) :
    (1 + 1 / ((n - brussThreshold (brussOdds p) : ℕ) : ℝ)) ^
        (-((n - brussThreshold (brussOdds p) : ℕ) : ℝ)) <
      brussValue p (brussThreshold (brussOdds p)) := by
  let r := brussOdds p
  let s := brussThreshold r
  let m : ℕ := n - s
  let Rs := oddsTailSum r s
  let y := oddsTailSum r (s + 1)
  have hs1 : 1 ≤ s := one_le_brussThreshold r
  have hsn : s ≤ n := brussThreshold_le r hn
  have hsn_lt' : s < n := hsn_lt
  have hm_pos : 0 < m := by omega
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hr_nonneg : ∀ j, 0 ≤ r j := fun j ↦ brussOdds_nonneg (hp0 j) (hp1 j).le
  have hy0 : 0 ≤ y := oddsTailSum_nonneg hr_nonneg (s + 1)
  have hy1 : y < 1 := oddsTailSum_succ_brussThreshold_lt_one r
  have hRs_split : Rs = r ⟨s - 1, by omega⟩ + y := oddsTailSum_eq_add_succ r hs1 hsn
  have h1Rs_y_pos : 0 < 1 + Rs - y := by
    have : 1 < Rs := lt_trans (by linarith [show (0 : ℝ) < 1 / (m : ℝ) by positivity]) hRs_gt
    linarith
  have hRs_pos : 0 < Rs := by
    have : 0 < 1 + 1 / (m : ℝ) := by positivity
    linarith
  let S' := Finset.univ.filter (fun j : Fin n ↦ s + 1 ≤ j.1 + 1)
  have hS'_ne : S'.Nonempty := nonempty_tailFilter (Nat.succ_pos s) hsn_lt'
  have hS'_card : S'.card = m := by
    rw [card_tailFilter (Nat.succ_pos s) hsn_lt']
    dsimp [m]
    omega
  have hprod_S'_pos : 0 < ∏ j ∈ S', (1 + r j) :=
    Finset.prod_pos fun j _ ↦ by linarith [hr_nonneg j]
  have hprod_S'_le : ∏ j ∈ S', (1 + r j) ≤ (1 + y / (m : ℝ)) ^ m := by
    have ham := prod_one_add_le_pow_mean S' hS'_ne r (fun j _ ↦ hr_nonneg j)
    rwa [hS'_card, ← oddsTailSum_eq_sum_filter] at ham
  have htail_eq : tailComplProd (fun j ↦ 1 - p j) (s + 1) = (∏ j ∈ S', (1 + r j))⁻¹ := by
    have hmul := tailComplProd_one_sub_mul_prod_one_add (fun j ↦ (hp1 j).ne) (s + 1)
    rw [prod_one_add_tail_eq_prod_filter] at hmul
    exact eq_inv_of_mul_eq_one_left hmul
  have hfirst_eq : 1 - p ⟨s - 1, by omega⟩ = (1 + Rs - y)⁻¹ := by
    rw [← inv_one_add_brussOdds (hp1 ⟨s - 1, by omega⟩).ne]
    congr 1
    change 1 + r ⟨s - 1, by omega⟩ = 1 + Rs - y
    linarith
  have hval_ge : (Rs / (1 + Rs - y)) * (1 + y / (m : ℝ)) ^ (-(m : ℝ)) ≤ brussValue p s := by
    rw [brussValue_def, tailComplProd_eq_mul_succ _ hs1 hsn, hfirst_eq, htail_eq]
    have hbase_y_pos : 0 < 1 + y / (m : ℝ) := by positivity
    have hinv_le : (1 + y / (m : ℝ)) ^ (-(m : ℝ)) ≤ (∏ j ∈ S', (1 + r j))⁻¹ := by
      rw [Real.rpow_neg hbase_y_pos.le, Real.rpow_natCast]
      exact inv_anti₀ hprod_S'_pos hprod_S'_le
    calc
      (Rs / (1 + Rs - y)) * (1 + y / (m : ℝ)) ^ (-(m : ℝ))
        ≤ (Rs / (1 + Rs - y)) * (∏ j ∈ S', (1 + r j))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_le (div_nonneg hRs_pos.le h1Rs_y_pos.le)
      _ = (1 + Rs - y)⁻¹ * (∏ j ∈ S', (1 + r j))⁻¹ * Rs := by ring
  have hmono_Rs : ((m : ℝ) + 1) / (2 * (m : ℝ) + 1 - (m : ℝ) * y) < Rs / (1 + Rs - y) := by
    have hden1_pos : 0 < 2 * (m : ℝ) + 1 - (m : ℝ) * y := by
      have : (m : ℝ) * y ≤ (m : ℝ) := mul_le_of_le_one_right hm_real.le hy1.le
      linarith
    rw [div_lt_div_iff₀ hden1_pos h1Rs_y_pos]
    have hgt' : ((m : ℝ) + 1) < (m : ℝ) * Rs := by
      have : (m : ℝ) * (1 + 1 / (m : ℝ)) < (m : ℝ) * Rs :=
        mul_lt_mul_of_pos_left hRs_gt hm_real
      rwa [mul_add, mul_one, mul_one_div_cancel hm_real.ne'] at this
    have hpos_diff : 0 < ((m : ℝ) * Rs - ((m : ℝ) + 1)) * (1 - y) :=
      mul_pos (by linarith) (sub_pos.mpr hy1)
    linarith
  have hpow_y : (1 + y / (m : ℝ)) ^ (-(m : ℝ)) = ((m : ℝ) / ((m : ℝ) + y)) ^ m := by
    have hbase_y : 0 ≤ 1 + y / (m : ℝ) := by positivity
    have hmy : 1 + y / (m : ℝ) = ((m : ℝ) + y) / (m : ℝ) := by
      field_simp [hm_real.ne']
    rw [Real.rpow_neg hbase_y, Real.rpow_natCast, hmy, ← inv_pow, inv_div, div_pow]
  have hpow_target : (1 + 1 / (m : ℝ)) ^ (-(m : ℝ)) = ((m : ℝ) / ((m : ℝ) + 1)) ^ m := by
    have hbase_m : 0 ≤ 1 + 1 / (m : ℝ) := by positivity
    have hm1 : 1 + 1 / (m : ℝ) = ((m : ℝ) + 1) / (m : ℝ) := by
      field_simp [hm_real.ne']
    rw [Real.rpow_neg hbase_m, Real.rpow_natCast, hm1, ← inv_pow, inv_div, div_pow]
  have hstrict_mid : (1 + 1 / (m : ℝ)) ^ (-(m : ℝ)) <
      (((m : ℝ) + 1) / (2 * (m : ℝ) + 1 - (m : ℝ) * y)) * (1 + y / (m : ℝ)) ^ (-(m : ℝ)) := by
    rw [hpow_y, hpow_target]
    have hA_pos : 0 < 2 * (m : ℝ) + 1 - (m : ℝ) * y := by
      have : (m : ℝ) * y ≤ (m : ℝ) := mul_le_of_le_one_right hm_real.le hy1.le
      linarith
    have hB_pos : 0 < (m : ℝ) + y := by linarith
    have hm1_pos : 0 < (m : ℝ) + 1 := by linarith
    have hcore := strict_amgm_case3 hm_pos hy0 hy1
    rw [div_pow, div_pow, div_mul_div_comm, div_lt_div_iff₀ (pow_pos hm1_pos m)
      (mul_pos hA_pos (pow_pos hB_pos m))]
    have hm_pow_pos : 0 < (m : ℝ) ^ m := pow_pos hm_real m
    calc
      (m : ℝ) ^ m * ((2 * (m : ℝ) + 1 - (m : ℝ) * y) * ((m : ℝ) + y) ^ m)
        < (m : ℝ) ^ m * ((m : ℝ) + 1) ^ (m + 1) := mul_lt_mul_of_pos_left hcore hm_pow_pos
      _ = ((m : ℝ) + 1) * (m : ℝ) ^ m * ((m : ℝ) + 1) ^ m := by rw [pow_succ]; ring
  have hmy_pos : 0 < (1 + y / (m : ℝ)) ^ (-(m : ℝ)) := by positivity
  exact lt_of_lt_of_le (hstrict_mid.trans (mul_lt_mul_of_pos_right hmono_Rs hmy_pos)) hval_ge

/-- Probability-space strict lower bound on the optimal winning probability when `s < n` and
`1 + 1 / (n - s) < R_s`. -/
theorem measureReal_brussWinEvent_gt_case3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {I : Fin n → Ω → ℝ}
    (hn : 0 < n) (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I)
    (hI_indep : iIndepFun I P) (hp_lt : ∀ j, ∫ ω, I j ω ∂P < 1)
    (hsn_lt : brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)) < n)
    (hRs_gt : 1 + 1 / ((n - brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)) : ℕ) : ℝ) <
      oddsTailSum (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))
        (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)))) :
    (1 + 1 / ((n - brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)) : ℕ) : ℝ)) ^
        (-((n - brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)) : ℕ) : ℝ)) <
      P.real (brussWinEvent I
        (brussStoppingTime I (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))))) := by
  rw [measureReal_brussWinEvent_brussStoppingTime_brussThreshold hn hI_meas hI_ind hI_indep hp_lt]
  exact brussValue_gt_case3 hn (integral_brussIndicator_nonneg hI_meas hI_ind) hp_lt hsn_lt hRs_gt

/-- Near-infimum witness probability sequence in the `1 + 1 / (n - s) < R_s` regime (`s < n`),
parameterized by `α ∈ (0, 1)`. -/
@[expose] noncomputable def case3WitnessProb (n s : ℕ) (α : ℝ) (j : Fin n) : ℝ :=
  if j.1 + 1 < s then 0
  else if j.1 + 1 = s then
    (1 + (2 - 2 * α) * ((n - s : ℕ) : ℝ)) / (1 + (3 - 2 * α) * ((n - s : ℕ) : ℝ))
  else α / (((n - s : ℕ) : ℝ) + α)

/-- Definitional unfolding of `Papers.arxiv_2511_21370.case3WitnessProb`. -/
theorem case3WitnessProb_def (n s : ℕ) (α : ℝ) :
    case3WitnessProb n s α = fun j ↦
      if j.1 + 1 < s then 0
      else if j.1 + 1 = s then
        (1 + (2 - 2 * α) * ((n - s : ℕ) : ℝ)) / (1 + (3 - 2 * α) * ((n - s : ℕ) : ℝ))
      else α / (((n - s : ℕ) : ℝ) + α) := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2511_21370.case3WitnessProb`. -/
@[simp, grind =]
theorem case3WitnessProb_apply (n s : ℕ) (α : ℝ) (j : Fin n) :
    case3WitnessProb n s α j =
      if j.1 + 1 < s then 0
      else if j.1 + 1 = s then
        (1 + (2 - 2 * α) * ((n - s : ℕ) : ℝ)) / (1 + (3 - 2 * α) * ((n - s : ℕ) : ℝ))
      else α / (((n - s : ℕ) : ℝ) + α) := rfl

/-- For `s < n` and `α ∈ (0, 1)`, every coordinate of
`Papers.arxiv_2511_21370.case3WitnessProb n s α` lies in `[0, 1)`. -/
theorem case3WitnessProb_mem_Ico {n s : ℕ} (hsn : s < n) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (j : Fin n) :
    0 ≤ case3WitnessProb n s α j ∧ case3WitnessProb n s α j < 1 := by
  have hm_real : (0 : ℝ) < ((n - s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [case3WitnessProb_apply]
  split_ifs
  · exact ⟨le_rfl, zero_lt_one⟩
  · have hnum : 0 < 1 + (2 - 2 * α) * ((n - s : ℕ) : ℝ) := by
      have : 0 < 2 - 2 * α := by linarith [hα.2]
      positivity
    have hden : 0 < 1 + (3 - 2 * α) * ((n - s : ℕ) : ℝ) := by
      have : 0 < 3 - 2 * α := by linarith [hα.2]
      positivity
    refine ⟨div_nonneg hnum.le hden.le, (div_lt_one hden).mpr ?_⟩
    linarith
  · have hden : 0 < ((n - s : ℕ) : ℝ) + α := by linarith [hα.1]
    refine ⟨div_nonneg hα.1.le hden.le, (div_lt_one hden).mpr ?_⟩
    linarith

private lemma brussOdds_case3WitnessProb_eq {n s : ℕ} (hsn : s < n) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {j : Fin n} (hj : j.1 + 1 = s) :
    brussOdds (case3WitnessProb n s α) j = 2 - 2 * α + 1 / ((n - s : ℕ) : ℝ) := by
  have hm_real : (0 : ℝ) < ((n - s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden : 0 < 1 + (3 - 2 * α) * ((n - s : ℕ) : ℝ) := by
    have : 0 < 3 - 2 * α := by linarith [hα.2]
    positivity
  rw [brussOdds_apply, case3WitnessProb_apply]
  simp only [hj, Nat.lt_irrefl, ↓reduceIte]
  have hsub : 1 - (1 + (2 - 2 * α) * ((n - s : ℕ) : ℝ)) /
      (1 + (3 - 2 * α) * ((n - s : ℕ) : ℝ)) =
      ((n - s : ℕ) : ℝ) / (1 + (3 - 2 * α) * ((n - s : ℕ) : ℝ)) := by
    rw [one_sub_div hden.ne']
    congr 1
    ring
  rw [hsub, div_div_div_cancel_right₀ hden.ne']
  field_simp [hm_real.ne']
  ring

private lemma brussOdds_case3WitnessProb_gt {n s : ℕ} (hsn : s < n) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {j : Fin n} (hj : s < j.1 + 1) :
    brussOdds (case3WitnessProb n s α) j = α / ((n - s : ℕ) : ℝ) := by
  have hden : 0 < ((n - s : ℕ) : ℝ) + α := by
    have hm_real : (0 : ℝ) < ((n - s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith [hα.1]
  rw [brussOdds_apply, case3WitnessProb_apply]
  simp only [show ¬ j.1 + 1 < s by omega, show j.1 + 1 ≠ s by omega, ↓reduceIte]
  have hsub : 1 - α / (((n - s : ℕ) : ℝ) + α) =
      ((n - s : ℕ) : ℝ) / (((n - s : ℕ) : ℝ) + α) := by
    rw [one_sub_div hden.ne']
    congr 1
    ring
  rw [hsub, div_div_div_cancel_right₀ hden.ne']

/-- For `1 ≤ s < n` and `α ∈ (0, 1)`, `Papers.arxiv_2511_21370.case3WitnessProb n s α` has
optimal threshold `s` and tail odds sum `2 - α + 1 / (n - s) > 1 + 1 / (n - s)`. -/
theorem brussThreshold_case3WitnessProb {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    brussThreshold (brussOdds (case3WitnessProb n s α)) = s ∧
      oddsTailSum (brussOdds (case3WitnessProb n s α)) s =
        2 - α + 1 / ((n - s : ℕ) : ℝ) ∧
      1 + 1 / ((n - s : ℕ) : ℝ) < oddsTailSum (brussOdds (case3WitnessProb n s α)) s := by
  let p := case3WitnessProb n s α
  let r := brussOdds p
  have hp01 : ∀ j, 0 ≤ p j ∧ p j < 1 := fun j ↦ case3WitnessProb_mem_Ico hsn hα j
  have hr_nonneg : ∀ j, 0 ≤ r j := fun j ↦ brussOdds_nonneg (hp01 j).1 (hp01 j).2.le
  have hm_real : (0 : ℝ) < ((n - s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let S' := Finset.univ.filter (fun j : Fin n ↦ s + 1 ≤ j.1 + 1)
  have hS'_card : S'.card = n - s := by
    rw [card_tailFilter (Nat.succ_pos s) hsn]
    omega
  have hRs1 : oddsTailSum r (s + 1) = α := by
    rw [oddsTailSum_eq_sum_filter]
    calc
      ∑ j ∈ S', r j = ∑ _j ∈ S', (α / ((n - s : ℕ) : ℝ)) :=
        Finset.sum_congr rfl fun j hj ↦
          brussOdds_case3WitnessProb_gt hsn hα (Finset.mem_filter.mp hj).2
      _ = (S'.card : ℝ) * (α / ((n - s : ℕ) : ℝ)) := by simp
      _ = α := by rw [hS'_card]; exact mul_div_cancel₀ α hm_real.ne'
  have hRs : oddsTailSum r s = 2 - α + 1 / ((n - s : ℕ) : ℝ) := by
    have hfirst : r ⟨s - 1, by omega⟩ = 2 - 2 * α + 1 / ((n - s : ℕ) : ℝ) :=
      brussOdds_case3WitnessProb_eq hsn hα (by dsimp; omega)
    rw [oddsTailSum_eq_add_succ r hs1 hsn.le, hRs1, hfirst]
    ring
  have hRs_gt : 1 + 1 / ((n - s : ℕ) : ℝ) < oddsTailSum r s := by
    rw [hRs]
    linarith [hα.2]
  have hRs_ge : 1 ≤ oddsTailSum r s := by
    have hpos : (0 : ℝ) < 1 / ((n - s : ℕ) : ℝ) := by positivity
    linarith
  have hthr : brussThreshold r = s :=
    (brussThreshold_eq_iff hr_nonneg hs1 hsn.le).mpr (Or.inr ⟨hRs_ge, hRs1 ▸ hα.2⟩)
  exact ⟨hthr, hRs, hRs_gt⟩

/-- Closed-form expression for
`ProbabilityTheory.brussValue (Papers.arxiv_2511_21370.case3WitnessProb n s α) s` when `1 ≤ s < n`
and `α ∈ (0, 1)`. -/
theorem brussValue_case3WitnessProb {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    brussValue (case3WitnessProb n s α) s =
      (2 - α + 1 / ((n - s : ℕ) : ℝ)) /
        ((3 - 2 * α + 1 / ((n - s : ℕ) : ℝ)) *
          (1 + α / ((n - s : ℕ) : ℝ)) ^ (n - s)) := by
  let p := case3WitnessProb n s α
  let r := brussOdds p
  have hp_lt : ∀ j, p j < 1 := fun j ↦ (case3WitnessProb_mem_Ico hsn hα j).2
  obtain ⟨_, hRs, _⟩ := brussThreshold_case3WitnessProb hs1 hsn hα
  rw [brussValue_eq_div_prod_one_add (fun j ↦ (hp_lt j).ne) s, prod_one_add_tail_eq_prod_filter]
  let S := Finset.univ.filter (fun j : Fin n ↦ s ≤ j.1 + 1)
  let S' := Finset.univ.filter (fun j : Fin n ↦ s + 1 ≤ j.1 + 1)
  let i : Fin n := ⟨s - 1, by omega⟩
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i]; omega⟩
  have hSerase : S.erase i = S' := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S, S', i]
    constructor
    · rintro ⟨hne, hj⟩
      have hne1 : j.1 ≠ s - 1 := fun h ↦ hne (Fin.ext h)
      omega
    · intro hj
      refine ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, by omega⟩
  have hS'_card : S'.card = n - s := by
    rw [card_tailFilter (Nat.succ_pos s) hsn]
    omega
  have hprod : ∏ j ∈ S, (1 + r j) =
      (3 - 2 * α + 1 / ((n - s : ℕ) : ℝ)) * (1 + α / ((n - s : ℕ) : ℝ)) ^ (n - s) := by
    rw [← Finset.mul_prod_erase S _ hiS, hSerase]
    have hi_val : 1 + r i = 3 - 2 * α + 1 / ((n - s : ℕ) : ℝ) := by
      rw [show r i = 2 - 2 * α + 1 / ((n - s : ℕ) : ℝ) from
        brussOdds_case3WitnessProb_eq hsn hα (by dsimp [i]; omega)]
      ring
    have hS'_prod : ∏ j ∈ S', (1 + r j) = (1 + α / ((n - s : ℕ) : ℝ)) ^ (n - s) := by
      calc
        ∏ j ∈ S', (1 + r j) = ∏ _j ∈ S', (1 + α / ((n - s : ℕ) : ℝ)) :=
          Finset.prod_congr rfl fun j hj ↦ by
            rw [show r j = α / ((n - s : ℕ) : ℝ) from
              brussOdds_case3WitnessProb_gt hsn hα (Finset.mem_filter.mp hj).2]
        _ = (1 + α / ((n - s : ℕ) : ℝ)) ^ S'.card := Finset.prod_const _
        _ = (1 + α / ((n - s : ℕ) : ℝ)) ^ (n - s) := by rw [hS'_card]
    rw [hi_val, hS'_prod]
  rw [hRs, hprod]

/-- Left-hand limit of
`ProbabilityTheory.brussValue (Papers.arxiv_2511_21370.case3WitnessProb n s α) s` as `α ↑ 1`,
showing that the strict lower bound `(1 + 1 / (n - s)) ^ (-(n - s))` is the exact infimum in the
`s < n`, `1 + 1 / (n - s) < R_s` regime. -/
theorem tendsto_brussValue_case3WitnessProb {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n) :
    Filter.Tendsto (fun α ↦ brussValue (case3WitnessProb n s α) s)
      (nhdsWithin 1 (Set.Iio 1))
      (nhds ((1 + 1 / ((n - s : ℕ) : ℝ)) ^ (-((n - s : ℕ) : ℝ)))) := by
  let m : ℕ := n - s
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let F : ℝ → ℝ := fun α ↦
    (2 - α + 1 / (m : ℝ)) / ((3 - 2 * α + 1 / (m : ℝ)) * (1 + α / (m : ℝ)) ^ m)
  have hev : (fun α ↦ brussValue (case3WitnessProb n s α) s) =ᶠ[nhdsWithin 1 (Set.Iio 1)] F :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1))
      fun α hα ↦ brussValue_case3WitnessProb hs1 hsn hα
  have hF_lim : F 1 = (1 + 1 / (m : ℝ)) ^ (-(m : ℝ)) := by
    have hbase_pos : 0 < 1 + 1 / (m : ℝ) := by positivity
    dsimp [F]
    rw [show (2 - (1 : ℝ) + 1 / (m : ℝ)) = 1 + 1 / (m : ℝ) by ring,
      show (3 - 2 * (1 : ℝ) + 1 / (m : ℝ)) = 1 + 1 / (m : ℝ) by ring,
      show (1 : ℝ) / (m : ℝ) = 1 / (m : ℝ) from rfl,
      div_mul_cancel_left₀ hbase_pos.ne', Real.rpow_neg hbase_pos.le, Real.rpow_natCast, one_div]
  have hden1_ne : (3 - 2 * (1 : ℝ) + 1 / (m : ℝ)) * (1 + (1 : ℝ) / (m : ℝ)) ^ m ≠ 0 := by
    positivity
  have hF_cont : ContinuousAt F 1 := by
    refine ContinuousAt.div ?_ ?_ hden1_ne
    · exact ((continuousAt_const.sub continuousAt_id).add continuousAt_const)
    · exact ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).add
        continuousAt_const).mul
        ((continuousAt_const.add (continuousAt_id.div_const _)).pow m)
  rw [Filter.tendsto_congr' hev, ← hF_lim]
  exact hF_cont.continuousWithinAt

/-- Near-attainment realization on `ProbabilityTheory.brussBernoulliMeasure` (`Fin n → Bool`) for
any `1 ≤ s < n` and `ε > 0` in the `1 + 1 / (n - s) < R_s` regime. -/
theorem exists_bruss_case3_near_infimum {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1),
      let P := brussBernoulliMeasure p hp
      (∀ j, p j < 1) ∧
      (∀ j, ∫ ω, brussBernoulliInd j ω ∂P = p j) ∧
      brussThreshold (brussOdds p) = s ∧
      1 + 1 / ((n - s : ℕ) : ℝ) < oddsTailSum (brussOdds p) s ∧
      (1 + 1 / ((n - s : ℕ) : ℝ)) ^ (-((n - s : ℕ) : ℝ)) <
        P.real (brussWinEvent brussBernoulliInd
          (brussStoppingTime brussBernoulliInd (brussThreshold (brussOdds p)))) ∧
      P.real (brussWinEvent brussBernoulliInd
          (brussStoppingTime brussBernoulliInd (brussThreshold (brussOdds p)))) <
        (1 + 1 / ((n - s : ℕ) : ℝ)) ^ (-((n - s : ℕ) : ℝ)) + ε := by
  let L : ℝ := (1 + 1 / ((n - s : ℕ) : ℝ)) ^ (-((n - s : ℕ) : ℝ))
  have htend := tendsto_brussValue_case3WitnessProb hs1 hsn
  have hev_lt : ∀ᶠ α in nhdsWithin 1 (Set.Iio 1),
      brussValue (case3WitnessProb n s α) s < L + ε :=
    htend.eventually (gt_mem_nhds (by linarith))
  have hev_Ioo : ∀ᶠ α in nhdsWithin 1 (Set.Iio 1), α ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)
  have : (nhdsWithin (1 : ℝ) (Set.Iio 1)).NeBot :=
    nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  obtain ⟨α, hα_Ioo, hα_lt⟩ := (hev_Ioo.and hev_lt).exists
  let p := case3WitnessProb n s α
  have hp01 : ∀ j, 0 ≤ p j ∧ p j < 1 := fun j ↦ case3WitnessProb_mem_Ico hsn hα_Ioo j
  have hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1 := fun j ↦ ⟨(hp01 j).1, (hp01 j).2.le⟩
  obtain ⟨hthr, _, hRs_gt⟩ := brussThreshold_case3WitnessProb hs1 hsn hα_Ioo
  have hwin : (brussBernoulliMeasure p hp).real
      (brussWinEvent brussBernoulliInd
        (brussStoppingTime brussBernoulliInd (brussThreshold (brussOdds p)))) =
      brussValue p s := by
    rw [hthr]
    exact brussBernoulli_win_eq_value p hp (fun j ↦ (hp01 j).2) hsn.le
  have hgt0 : (1 + 1 / ((n - brussThreshold (brussOdds p) : ℕ) : ℝ)) ^
      (-((n - brussThreshold (brussOdds p) : ℕ) : ℝ)) <
      brussValue p (brussThreshold (brussOdds p)) :=
    brussValue_gt_case3 (by omega) (fun j ↦ (hp01 j).1) (fun j ↦ (hp01 j).2)
      (hthr ▸ hsn) (hthr ▸ hRs_gt)
  rw [hthr, ← hwin] at hgt0
  exact ⟨p, hp, fun j ↦ (hp01 j).2, integral_brussBernoulliInd_eq p hp,
    hthr, hRs_gt, hgt0, hwin ▸ hα_lt⟩

end Case3

/-! ### Monotonicity in horizon and threshold-only lower bound (`2 ≤ s`) -/

section ThresholdOnlyBound

/-- Strict one-step monotonicity: `(1 + 1 / (k + 1)) ^ (-(k + 1)) < (1 + 1 / k) ^ (-k)` for
every `k ≥ 1`. -/
theorem one_add_inv_pow_neg_lt_succ {k : ℕ} (hk : 1 ≤ k) :
    (1 + 1 / ((k + 1 : ℕ) : ℝ)) ^ (-((k + 1 : ℕ) : ℝ)) <
      (1 + 1 / (k : ℝ)) ^ (-(k : ℝ)) := by
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1_real : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  let w : Fin 2 → ℝ := ![1 / ((k : ℝ) + 1), (k : ℝ) / ((k : ℝ) + 1)]
  let z : Fin 2 → ℝ := ![1, 1 + 1 / (k : ℝ)]
  have hw_pos : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < w i := fun i _ ↦ by
    fin_cases i <;> dsimp [w] <;> positivity
  have hw_sum : ∑ i : Fin 2, w i = 1 := by
    rw [Fin.sum_univ_two]
    dsimp [w]
    field_simp [hk1_real.ne']
    ring
  have hz_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ z i := fun i _ ↦ by
    fin_cases i <;> dsimp [z] <;> positivity
  have hz_ne : z 0 ≠ z 1 := by
    dsimp [z]
    have hpos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
    linarith
  have hstrict : ∏ i : Fin 2, z i ^ w i < ∑ i : Fin 2, w i * z i :=
    (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos Finset.univ w z hw_pos hw_sum hz_nonneg).mpr
      ⟨0, Finset.mem_univ 0, 1, Finset.mem_univ 1, hz_ne⟩
  have hrhs : ∑ i : Fin 2, w i * z i = 1 + 1 / ((k + 1 : ℕ) : ℝ) := by
    rw [Fin.sum_univ_two]
    dsimp [w, z]
    push_cast
    field_simp [hk_real.ne', hk1_real.ne']
    ring
  rw [Fin.prod_univ_two, hrhs] at hstrict
  have hlhs_nonneg : 0 ≤ z 0 ^ w 0 * z 1 ^ w 1 :=
    mul_nonneg (Real.rpow_nonneg (hz_nonneg 0 (Finset.mem_univ 0)) _)
      (Real.rpow_nonneg (hz_nonneg 1 (Finset.mem_univ 1)) _)
  have hpow := pow_lt_pow_left₀ hstrict hlhs_nonneg (Nat.succ_ne_zero k)
  have hpow_lhs : (z 0 ^ w 0 * z 1 ^ w 1) ^ (k + 1) = (1 + 1 / (k : ℝ)) ^ k := by
    dsimp [z]
    rw [Real.one_rpow, one_mul, ← Real.rpow_natCast _ (k + 1),
      ← Real.rpow_mul (by positivity)]
    have hw1_mul : w 1 * ((k + 1 : ℕ) : ℝ) = (k : ℝ) := by
      dsimp [w]
      push_cast
      exact div_mul_cancel₀ _ hk1_real.ne'
    rw [hw1_mul, Real.rpow_natCast]
  rw [hpow_lhs] at hpow
  have hpos_left : 0 < (1 + 1 / (k : ℝ)) ^ k := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
    Real.rpow_natCast, Real.rpow_natCast]
  exact inv_strictAnti₀ hpos_left hpow

/-- Threshold-only lower bound: whenever
`2 ≤ ProbabilityTheory.brussThreshold (ProbabilityTheory.brussOdds p)` (without extra
assumptions on `ProbabilityTheory.oddsTailSum`),
`ProbabilityTheory.brussValue p s ≥ (1 + 1 / (n - s + 1)) ^ (-(n - s + 1))`. -/
theorem brussValue_ge_of_two_le_brussThreshold {n : ℕ} {p : Fin n → ℝ}
    (hn : 0 < n) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j < 1)
    (hs2 : 2 ≤ brussThreshold (brussOdds p)) :
    (1 + 1 / ((n - brussThreshold (brussOdds p) + 1 : ℕ) : ℝ)) ^
        (-((n - brussThreshold (brussOdds p) + 1 : ℕ) : ℝ)) ≤
      brussValue p (brussThreshold (brussOdds p)) := by
  have hR1 : 1 ≤ oddsTailSum (brussOdds p) (brussThreshold (brussOdds p)) :=
    one_le_oddsTailSum_of_two_le_brussThreshold hs2
  by_cases hcond : brussThreshold (brussOdds p) < n →
      oddsTailSum (brussOdds p) (brussThreshold (brussOdds p)) ≤
        1 + 1 / ((n - brussThreshold (brussOdds p) : ℕ) : ℝ)
  · exact brussValue_ge_case2 hn hp0 hp1 hR1 hcond
  · push Not at hcond
    have hstep := one_add_inv_pow_neg_lt_succ (show 1 ≤ n - brussThreshold (brussOdds p) by omega)
    have hge3 := brussValue_gt_case3 hn hp0 hp1 hcond.1 hcond.2
    exact (hstep.trans hge3).le

/-- Probability-space threshold-only lower bound on the optimal winning probability when
`2 ≤ ProbabilityTheory.brussThreshold (ProbabilityTheory.brussOdds p)`. -/
theorem measureReal_brussWinEvent_ge_of_two_le_brussThreshold {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {I : Fin n → Ω → ℝ}
    (hn : 0 < n) (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I)
    (hI_indep : iIndepFun I P) (hp_lt : ∀ j, ∫ ω, I j ω ∂P < 1)
    (hs2 : 2 ≤ brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))) :
    (1 + 1 / ((n - brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)) + 1 : ℕ) : ℝ)) ^
        (-((n - brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)) + 1 : ℕ) : ℝ)) ≤
      P.real (brussWinEvent I
        (brussStoppingTime I (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))))) := by
  rw [measureReal_brussWinEvent_brussStoppingTime_brussThreshold hn hI_meas hI_ind hI_indep hp_lt]
  exact brussValue_ge_of_two_le_brussThreshold hn (integral_brussIndicator_nonneg hI_meas hI_ind)
    hp_lt hs2

end ThresholdOnlyBound

end Papers.arxiv_2511_21370
