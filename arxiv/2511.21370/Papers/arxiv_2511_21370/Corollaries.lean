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

import Papers.arxiv_2511_21370.LowerBounds
import Papers.arxiv_2511_21370.LowerBoundsCase3
import Papers.arxiv_2511_21370.UpperBound

/-!
# Remarks, Literature Bounds, and Secretary-Problem Correspondence

This module formalizes Remarks 1–3, the comparison with the literature lower bounds of Bruss (2003)
and Allaart–Islas (2016), and the secretary-problem / Lindley correspondence (including Martin
Gardner's 10-candidate marriage problem witness) from Kabaeva, Logachov, and Yambartsev
(`stat1_v4.tex`).

## Main declarations

* **Remark 1 (`R_s = 1` inequality chain)**:
  `Papers.arxiv_2511_21370.exp_neg_one_lt_one_add_inv_pow_neg`,
  `Papers.arxiv_2511_21370.one_add_inv_pow_neg_lt_of_lt`,
  `Papers.arxiv_2511_21370.one_add_inv_pow_neg_le_of_le`,
  `Papers.arxiv_2511_21370.brussValue_remark1_chain`,
  `Papers.arxiv_2511_21370.measureReal_brussWinEvent_remark1_chain`.
* **Remark 2 and literature bounds (Allaart–Islas 2016 and Bruss 2003)**:
  `Papers.arxiv_2511_21370.case2_lowerBound_strictMono_threshold`,
  `Papers.arxiv_2511_21370.case3_lowerBound_strictMono_threshold`,
  `Papers.arxiv_2511_21370.one_add_inv_pow_neg_eq_one_sub_inv_pow`,
  `Papers.arxiv_2511_21370.brussValue_ge_allaartIslas_of_one_le_oddsTailSum`,
  `Papers.arxiv_2511_21370.measureReal_brussWinEvent_ge_allaartIslas_of_one_le_oddsTailSum`,
  `Papers.arxiv_2511_21370.exists_bruss_allaartIslas_equality_realization`,
  `Papers.arxiv_2511_21370.brussValue_gt_exp_neg_one_of_one_le_oddsTailSum`,
  `Papers.arxiv_2511_21370.measureReal_brussWinEvent_gt_exp_neg_one_of_one_le_oddsTailSum`.
* **Remark 3 (Case 3 non-constancy and two-variable domain)**:
  `Papers.arxiv_2511_21370.one_lt_oddsTailSum_succ_of_const_odds_in_case3`,
  `Papers.arxiv_2511_21370.not_const_odds_in_case3`,
  `Papers.arxiv_2511_21370.case3_oddsTailSum_domain`.
* **Secretary problem, Lindley correspondence, and Gardner 10-candidate witness**:
  `Papers.arxiv_2511_21370.secretarySuccessProb`,
  `Papers.arxiv_2511_21370.secretarySuccessProb_def`,
  `Papers.arxiv_2511_21370.secretarySuccessProb_apply`,
  `Papers.arxiv_2511_21370.secretarySuccessProb_mem_Ico`,
  `Papers.arxiv_2511_21370.lindleyTailSum`, `Papers.arxiv_2511_21370.lindleyTailSum_def`,
  `Papers.arxiv_2511_21370.lindleyTailSum_nonneg`,
  `Papers.arxiv_2511_21370.lindleyTailSum_anti`,
  `Papers.arxiv_2511_21370.oddsTailSum_secretarySuccessProb_eq_lindleyTailSum`,
  `Papers.arxiv_2511_21370.brussThreshold_secretarySuccessProb_ge_two`,
  `Papers.arxiv_2511_21370.brussThreshold_secretarySuccessProb_eq_iff`,
  `Papers.arxiv_2511_21370.lindleyTailSum_brussThreshold_secretarySuccessProb`,
  `Papers.arxiv_2511_21370.exists_gardner_ten_candidate_secretary_realization`.

## Source correspondence

All references below refer to `stat1_v4.tex` (`arXiv:2511.21370`):

* Section 1, Remark 1 (lines 384–390):
  `Papers.arxiv_2511_21370.exp_neg_one_lt_one_add_inv_pow_neg`,
  `Papers.arxiv_2511_21370.one_add_inv_pow_neg_lt_of_lt`,
  `Papers.arxiv_2511_21370.one_add_inv_pow_neg_le_of_le`,
  `Papers.arxiv_2511_21370.brussValue_remark1_chain`,
  `Papers.arxiv_2511_21370.measureReal_brussWinEvent_remark1_chain`.
* Section 1, literature lower bounds and Remark 2 (lines 289–296, 392–394):
  `Papers.arxiv_2511_21370.case2_lowerBound_strictMono_threshold`,
  `Papers.arxiv_2511_21370.case3_lowerBound_strictMono_threshold`,
  `Papers.arxiv_2511_21370.one_add_inv_pow_neg_eq_one_sub_inv_pow`,
  `Papers.arxiv_2511_21370.brussValue_ge_allaartIslas_of_one_le_oddsTailSum`,
  `Papers.arxiv_2511_21370.measureReal_brussWinEvent_ge_allaartIslas_of_one_le_oddsTailSum`,
  `Papers.arxiv_2511_21370.exists_bruss_allaartIslas_equality_realization`,
  `Papers.arxiv_2511_21370.brussValue_gt_exp_neg_one_of_one_le_oddsTailSum`,
  `Papers.arxiv_2511_21370.measureReal_brussWinEvent_gt_exp_neg_one_of_one_le_oddsTailSum`.
* Section 1, Remark 3 (lines 396–415):
  `Papers.arxiv_2511_21370.one_lt_oddsTailSum_succ_of_const_odds_in_case3`,
  `Papers.arxiv_2511_21370.not_const_odds_in_case3`,
  `Papers.arxiv_2511_21370.case3_oddsTailSum_domain`.
* Section 1, Gardner's 10-candidate problem and Lindley's characterization (lines 236, 244–253):
  `Papers.arxiv_2511_21370.secretarySuccessProb`,
  `Papers.arxiv_2511_21370.secretarySuccessProb_mem_Ico`,
  `Papers.arxiv_2511_21370.lindleyTailSum`,
  `Papers.arxiv_2511_21370.lindleyTailSum_anti`,
  `Papers.arxiv_2511_21370.oddsTailSum_secretarySuccessProb_eq_lindleyTailSum`,
  `Papers.arxiv_2511_21370.brussThreshold_secretarySuccessProb_ge_two`,
  `Papers.arxiv_2511_21370.brussThreshold_secretarySuccessProb_eq_iff`,
  `Papers.arxiv_2511_21370.lindleyTailSum_brussThreshold_secretarySuccessProb`,
  `Papers.arxiv_2511_21370.exists_gardner_ten_candidate_secretary_realization`.
-/

public section

namespace Papers.arxiv_2511_21370

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory

private lemma integral_brussIndicator_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {I : Fin n → Ω → ℝ} (hI_meas : ∀ j, Measurable (I j))
    (hI_ind : IsBrussIndicator I) (j : Fin n) : 0 ≤ ∫ ω, I j ω ∂P := by
  rw [integral_brussIndicator_eq_measureReal hI_meas hI_ind j]
  exact measureReal_nonneg

private lemma oddsTailSum_eq_sum_filter {n : ℕ} (r : Fin n → ℝ) (l : ℕ) :
    oddsTailSum r l =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ l ≤ j.1 + 1), r j := by
  rw [oddsTailSum_def, ← Finset.sum_filter (p := fun j : Fin n ↦ l ≤ j.1 + 1)]

private lemma card_tailFilter {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ l ≤ j.1 + 1)).card = n - l + 1 := by
  have himg : Finset.univ.filter (fun j : Fin n ↦ l ≤ j.1 + 1) =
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
  rw [himg, Finset.card_image_of_injective]
  · simp only [Finset.card_univ, Fintype.card_fin]
    omega
  · intro a b hab
    ext
    simp only [Fin.mk.injEq] at hab
    omega

/-! ### Remark 1: the `R_s = 1` inequality chain -/

section Remark1

/-- For every `n ≥ 1`, `Real.exp (-1) < (1 + 1 / (n : ℝ)) ^ (-(n : ℝ))`. -/
theorem exp_neg_one_lt_one_add_inv_pow_neg {n : ℕ} (hn : 0 < n) :
    Real.exp (-1) < (1 + 1 / (n : ℝ)) ^ (-(n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hinv_ne : (1 / (n : ℝ)) ≠ 0 := by positivity
  have hexp := Real.add_one_lt_exp hinv_ne
  have hbase_pos : 0 < 1 + 1 / (n : ℝ) := by positivity
  have hpow : (1 + 1 / (n : ℝ)) ^ n < (Real.exp (1 / (n : ℝ))) ^ n :=
    pow_lt_pow_left₀ (by linarith) hbase_pos.le hn.ne'
  rw [← Real.exp_nat_mul, mul_one_div_cancel hn_pos.ne'] at hpow
  have hinv := inv_strictAnti₀ (pow_pos hbase_pos n) hpow
  rwa [← Real.exp_neg, ← Real.rpow_natCast (1 + 1 / (n : ℝ)) n,
    ← Real.rpow_neg hbase_pos.le] at hinv

/-- Strict monotonicity in the horizon parameter: for `1 ≤ k < m`,
`(1 + 1 / (m : ℝ)) ^ (-(m : ℝ)) < (1 + 1 / (k : ℝ)) ^ (-(k : ℝ))`. -/
theorem one_add_inv_pow_neg_lt_of_lt {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m) :
    (1 + 1 / (m : ℝ)) ^ (-(m : ℝ)) < (1 + 1 / (k : ℝ)) ^ (-(k : ℝ)) := by
  induction m, hkm using Nat.le_induction with
  | base => exact one_add_inv_pow_neg_lt_succ hk
  | succ _ _ ih =>
    exact (one_add_inv_pow_neg_lt_succ (by omega)).trans ih

/-- Weak monotonicity in the horizon parameter: for `1 ≤ k ≤ m`,
`(1 + 1 / (m : ℝ)) ^ (-(m : ℝ)) ≤ (1 + 1 / (k : ℝ)) ^ (-(k : ℝ))`. -/
theorem one_add_inv_pow_neg_le_of_le {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (1 + 1 / (m : ℝ)) ^ (-(m : ℝ)) ≤ (1 + 1 / (k : ℝ)) ^ (-(k : ℝ)) := by
  rcases eq_or_lt_of_le hkm with rfl | hlt
  · exact le_rfl
  · exact (one_add_inv_pow_neg_lt_of_lt hk hlt).le

/-- When `0 < n`, `0 ≤ p j < 1`, and
`oddsTailSum (brussOdds p) (brussThreshold (brussOdds p)) = 1`, the optimal value satisfies
`Real.exp (-1) < (1 + 1 / n) ^ (-n) ≤ (1 + 1 / (n - s + 1)) ^ (-(n - s + 1)) ≤ brussValue p s ≤
1 / 2`. -/
theorem brussValue_remark1_chain {n : ℕ} {p : Fin n → ℝ}
    (hn : 0 < n) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j < 1)
    (hRs : oddsTailSum (brussOdds p) (brussThreshold (brussOdds p)) = 1) :
    Real.exp (-1) < (1 + 1 / (n : ℝ)) ^ (-(n : ℝ)) ∧
      (1 + 1 / (n : ℝ)) ^ (-(n : ℝ)) ≤
        (1 + 1 / ((n - brussThreshold (brussOdds p) + 1 : ℕ) : ℝ)) ^
          (-((n - brussThreshold (brussOdds p) + 1 : ℕ) : ℝ)) ∧
      (1 + 1 / ((n - brussThreshold (brussOdds p) + 1 : ℕ) : ℝ)) ^
          (-((n - brussThreshold (brussOdds p) + 1 : ℕ) : ℝ)) ≤
        brussValue p (brussThreshold (brussOdds p)) ∧
      brussValue p (brussThreshold (brussOdds p)) ≤ 1 / 2 := by
  have hs1 : 1 ≤ brussThreshold (brussOdds p) := one_le_brussThreshold _
  have hsn : brussThreshold (brussOdds p) ≤ n := brussThreshold_le _ hn
  have h1 : Real.exp (-1) < (1 + 1 / (n : ℝ)) ^ (-(n : ℝ)) :=
    exp_neg_one_lt_one_add_inv_pow_neg hn
  have h2 : (1 + 1 / (n : ℝ)) ^ (-(n : ℝ)) ≤
      (1 + 1 / ((n - brussThreshold (brussOdds p) + 1 : ℕ) : ℝ)) ^
        (-((n - brussThreshold (brussOdds p) + 1 : ℕ) : ℝ)) :=
    one_add_inv_pow_neg_le_of_le (by omega) (by omega)
  have h3 : (1 + 1 / ((n - brussThreshold (brussOdds p) + 1 : ℕ) : ℝ)) ^
        (-((n - brussThreshold (brussOdds p) + 1 : ℕ) : ℝ)) ≤
      brussValue p (brussThreshold (brussOdds p)) :=
    brussValue_ge_case2 hn hp0 hp1 hRs.ge fun _ ↦ by
      rw [hRs]
      exact le_add_of_nonneg_right (by positivity)
  have h4 : brussValue p (brussThreshold (brussOdds p)) ≤ 1 / 2 := by
    have hub := brussValue_le_div_one_add hn hp0 hp1
    rw [hRs] at hub
    linarith
  exact ⟨h1, h2, h3, h4⟩

/-- For independent `{0, 1}`-valued indicators with `0 < n`, `∫ ω, I j ω ∂P < 1`, and
`R_s = 1`, the optimal winning probability satisfies
`Real.exp (-1) < (1 + 1 / n) ^ (-n) ≤ (1 + 1 / (n - s + 1)) ^ (-(n - s + 1)) ≤ P.real W ≤
1 / 2`. -/
theorem measureReal_brussWinEvent_remark1_chain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {I : Fin n → Ω → ℝ}
    (hn : 0 < n) (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I)
    (hI_indep : iIndepFun I P) (hp_lt : ∀ j, ∫ ω, I j ω ∂P < 1)
    (hRs : oddsTailSum (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))
      (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))) = 1) :
    Real.exp (-1) < (1 + 1 / (n : ℝ)) ^ (-(n : ℝ)) ∧
      (1 + 1 / (n : ℝ)) ^ (-(n : ℝ)) ≤
        (1 + 1 / ((n - brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)) + 1 : ℕ) : ℝ)) ^
          (-((n - brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)) + 1 : ℕ) : ℝ)) ∧
      (1 + 1 / ((n - brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)) + 1 : ℕ) : ℝ)) ^
          (-((n - brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)) + 1 : ℕ) : ℝ)) ≤
        P.real (brussWinEvent I
          (brussStoppingTime I (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))))) ∧
      P.real (brussWinEvent I
          (brussStoppingTime I (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))))) ≤ 1 / 2 := by
  rw [measureReal_brussWinEvent_brussStoppingTime_brussThreshold hn hI_meas hI_ind hI_indep hp_lt]
  exact brussValue_remark1_chain hn (integral_brussIndicator_nonneg hI_meas hI_ind) hp_lt hRs

end Remark1

/-! ### Remark 2 and Literature Lower Bounds (Allaart–Islas 2016, Bruss 2003) -/

section Remark2AndLiterature

/-- For `s₁ < s₂ ≤ n` (in particular for thresholds `1 ≤ s₁ < s₂ ≤ n`), the intermediate-regime
lower bound `(1 + 1 / (n - s + 1)) ^ (-(n - s + 1))` strictly increases with `s`. -/
theorem case2_lowerBound_strictMono_threshold {n s₁ s₂ : ℕ}
    (hs₁₂ : s₁ < s₂) (hs₂ : s₂ ≤ n) :
    (1 + 1 / ((n - s₁ + 1 : ℕ) : ℝ)) ^ (-((n - s₁ + 1 : ℕ) : ℝ)) <
      (1 + 1 / ((n - s₂ + 1 : ℕ) : ℝ)) ^ (-((n - s₂ + 1 : ℕ) : ℝ)) :=
  one_add_inv_pow_neg_lt_of_lt (by omega) (by omega)

/-- For `s₁ < s₂ < n` (in particular for thresholds `1 ≤ s₁ < s₂ < n`), the high-odds strict
lower bound `(1 + 1 / (n - s)) ^ (-(n - s))` strictly increases with `s`. -/
theorem case3_lowerBound_strictMono_threshold {n s₁ s₂ : ℕ}
    (hs₁₂ : s₁ < s₂) (hs₂ : s₂ < n) :
    (1 + 1 / ((n - s₁ : ℕ) : ℝ)) ^ (-((n - s₁ : ℕ) : ℝ)) <
      (1 + 1 / ((n - s₂ : ℕ) : ℝ)) ^ (-((n - s₂ : ℕ) : ℝ)) :=
  one_add_inv_pow_neg_lt_of_lt (by omega) (by omega)

/-- Algebraic identity equating `(1 + 1 / n) ^ (-n)` and the Allaart–Islas expression
`(1 - 1 / (n + 1)) ^ n` for `0 < n`. -/
theorem one_add_inv_pow_neg_eq_one_sub_inv_pow {n : ℕ} (hn : 0 < n) :
    (1 + 1 / (n : ℝ)) ^ (-(n : ℝ)) = (1 - 1 / ((n + 1 : ℕ) : ℝ)) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbase_pos : 0 ≤ 1 + 1 / (n : ℝ) := by positivity
  have hid : (1 + 1 / (n : ℝ))⁻¹ = 1 - 1 / ((n + 1 : ℕ) : ℝ) := by
    push_cast
    field_simp [hn_pos.ne', (show (n : ℝ) + 1 ≠ 0 by linarith)]
    ring
  rw [Real.rpow_neg hbase_pos, Real.rpow_natCast, ← inv_pow, hid]

/-- **Allaart–Islas (2016) lower bound (deterministic form)**: if `0 < n`, `0 ≤ p j < 1`, and
`1 ≤ oddsTailSum (brussOdds p) 1`, then
`(1 - 1 / (n + 1)) ^ n ≤ brussValue p (brussThreshold (brussOdds p))`. -/
theorem brussValue_ge_allaartIslas_of_one_le_oddsTailSum {n : ℕ} {p : Fin n → ℝ}
    (hn : 0 < n) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j < 1)
    (hR1 : 1 ≤ oddsTailSum (brussOdds p) 1) :
    (1 - 1 / ((n + 1 : ℕ) : ℝ)) ^ n ≤ brussValue p (brussThreshold (brussOdds p)) := by
  rw [← one_add_inv_pow_neg_eq_one_sub_inv_pow hn]
  have hs1 : 1 ≤ brussThreshold (brussOdds p) := one_le_brussThreshold _
  have hsn : brussThreshold (brussOdds p) ≤ n := brussThreshold_le _ hn
  have hRs1 : 1 ≤ oddsTailSum (brussOdds p) (brussThreshold (brussOdds p)) :=
    one_le_oddsTailSum_brussThreshold hR1
  by_cases hcond : brussThreshold (brussOdds p) < n →
      oddsTailSum (brussOdds p) (brussThreshold (brussOdds p)) ≤
        1 + 1 / ((n - brussThreshold (brussOdds p) : ℕ) : ℝ)
  · have hle : (1 + 1 / (n : ℝ)) ^ (-(n : ℝ)) ≤
        (1 + 1 / ((n - brussThreshold (brussOdds p) + 1 : ℕ) : ℝ)) ^
          (-((n - brussThreshold (brussOdds p) + 1 : ℕ) : ℝ)) :=
      one_add_inv_pow_neg_le_of_le (by omega) (by omega)
    exact hle.trans (brussValue_ge_case2 hn hp0 hp1 hRs1 hcond)
  · push Not at hcond
    have hle : (1 + 1 / (n : ℝ)) ^ (-(n : ℝ)) ≤
        (1 + 1 / ((n - brussThreshold (brussOdds p) : ℕ) : ℝ)) ^
          (-((n - brussThreshold (brussOdds p) : ℕ) : ℝ)) :=
      one_add_inv_pow_neg_le_of_le (by omega) (by omega)
    exact hle.trans (brussValue_gt_case3 hn hp0 hp1 hcond.1 hcond.2).le

/-- **Allaart–Islas (2016) lower bound (probability-space form)**: for independent
`{0, 1}`-valued indicators with `0 < n`, `∫ ω, I j ω ∂P < 1`, and
`1 ≤ oddsTailSum (brussOdds p) 1`, the optimal winning probability is at least
`(1 - 1 / (n + 1)) ^ n`. -/
theorem measureReal_brussWinEvent_ge_allaartIslas_of_one_le_oddsTailSum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {I : Fin n → Ω → ℝ}
    (hn : 0 < n) (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I)
    (hI_indep : iIndepFun I P) (hp_lt : ∀ j, ∫ ω, I j ω ∂P < 1)
    (hR1 : 1 ≤ oddsTailSum (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)) 1) :
    (1 - 1 / ((n + 1 : ℕ) : ℝ)) ^ n ≤
      P.real (brussWinEvent I
        (brussStoppingTime I (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))))) := by
  rw [measureReal_brussWinEvent_brussStoppingTime_brussThreshold hn hI_meas hI_ind hI_indep hp_lt]
  exact brussValue_ge_allaartIslas_of_one_le_oddsTailSum hn
    (integral_brussIndicator_nonneg hI_meas hI_ind) hp_lt hR1

/-- **Sharpness of the Allaart–Islas (2016) lower bound**: for any `n ≥ 1`, on
`brussBernoulliMeasure` with constant success probabilities `p j = 1 / (n + 1)`, the optimal
threshold is `s = 1`, `R_1 = 1`, and the winning probability equals `(1 - 1 / (n + 1)) ^ n`. -/
theorem exists_bruss_allaartIslas_equality_realization {n : ℕ} (hn : 1 ≤ n) :
    let p : Fin n → ℝ := fun _ ↦ 1 / ((n + 1 : ℕ) : ℝ)
    ∃ hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1,
      (∀ j, ∫ ω, brussBernoulliInd j ω ∂brussBernoulliMeasure p hp = p j) ∧
      brussThreshold (brussOdds p) = 1 ∧
      oddsTailSum (brussOdds p) 1 = 1 ∧
      (brussBernoulliMeasure p hp).real
          (brussWinEvent brussBernoulliInd
            (brussStoppingTime brussBernoulliInd (brussThreshold (brussOdds p)))) =
        (1 - 1 / ((n + 1 : ℕ) : ℝ)) ^ n := by
  intro p
  have h2_le : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1)
  have hp_lt : ∀ j, p j < 1 := fun _ ↦ by
    dsimp [p]
    rw [div_lt_one (by linarith)]
    linarith
  have hp01 : ∀ j, 0 ≤ p j ∧ p j < 1 := fun j ↦ ⟨by dsimp [p]; positivity, hp_lt j⟩
  have hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1 := fun j ↦ ⟨(hp01 j).1, (hp01 j).2.le⟩
  obtain ⟨hthr, hR1, hval⟩ := brussValue_eq_case2_of_tail_eq (n := n) (s := 1) le_rfl hn hp01
    (fun _ _ ↦ by dsimp [p]; congr 2; omega)
  refine ⟨hp, integral_brussBernoulliInd_eq p hp, hthr, hR1, ?_⟩
  have hI_lt : ∀ j, ∫ ω, brussBernoulliInd j ω ∂brussBernoulliMeasure p hp < 1 := fun j ↦ by
    rw [integral_brussBernoulliInd_eq p hp j]
    exact hp_lt j
  rw [hthr, measureReal_brussWinEvent_brussStoppingTime measurable_brussBernoulliInd
      isBrussIndicator_brussBernoulliInd (iIndepFun_brussBernoulliInd p hp) hI_lt hn,
    show (fun j ↦ ∫ ω, brussBernoulliInd j ω ∂brussBernoulliMeasure p hp) = p from
      funext (integral_brussBernoulliInd_eq p hp),
    hval, Nat.sub_add_cancel hn, one_add_inv_pow_neg_eq_one_sub_inv_pow hn]

/-- **Bruss (2003) `1 / e` lower bound (deterministic form)**: if `0 < n`, `0 ≤ p j < 1`, and
`1 ≤ oddsTailSum (brussOdds p) 1`, then
`Real.exp (-1) < brussValue p (brussThreshold (brussOdds p))`. -/
theorem brussValue_gt_exp_neg_one_of_one_le_oddsTailSum {n : ℕ} {p : Fin n → ℝ}
    (hn : 0 < n) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j < 1)
    (hR1 : 1 ≤ oddsTailSum (brussOdds p) 1) :
    Real.exp (-1) < brussValue p (brussThreshold (brussOdds p)) := by
  have h1 := exp_neg_one_lt_one_add_inv_pow_neg hn
  rw [one_add_inv_pow_neg_eq_one_sub_inv_pow hn] at h1
  exact h1.trans_le (brussValue_ge_allaartIslas_of_one_le_oddsTailSum hn hp0 hp1 hR1)

/-- **Bruss (2003) `1 / e` lower bound (probability-space form)**: for independent `{0, 1}`-valued
indicators with `0 < n`, `∫ ω, I j ω ∂P < 1`, and `1 ≤ oddsTailSum (brussOdds p) 1`, the optimal
winning probability strictly exceeds `Real.exp (-1)`. -/
theorem measureReal_brussWinEvent_gt_exp_neg_one_of_one_le_oddsTailSum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {I : Fin n → Ω → ℝ}
    (hn : 0 < n) (hI_meas : ∀ j, Measurable (I j)) (hI_ind : IsBrussIndicator I)
    (hI_indep : iIndepFun I P) (hp_lt : ∀ j, ∫ ω, I j ω ∂P < 1)
    (hR1 : 1 ≤ oddsTailSum (brussOdds (fun j ↦ ∫ ω, I j ω ∂P)) 1) :
    Real.exp (-1) <
      P.real (brussWinEvent I
        (brussStoppingTime I (brussThreshold (brussOdds (fun j ↦ ∫ ω, I j ω ∂P))))) := by
  rw [measureReal_brussWinEvent_brussStoppingTime_brussThreshold hn hI_meas hI_ind hI_indep hp_lt]
  exact brussValue_gt_exp_neg_one_of_one_le_oddsTailSum hn
    (integral_brussIndicator_nonneg hI_meas hI_ind) hp_lt hR1

end Remark2AndLiterature

/-! ### Remark 3: Case 3 non-constancy and two-variable optimization domain -/

section Remark3

/-- If `s < n`, `1 + 1 / (n - s) < oddsTailSum r s`, and
`r j = oddsTailSum r s / (n - s + 1)` for all `j` with `s ≤ j.1 + 1`, then
`1 < oddsTailSum r (s + 1)`. -/
theorem one_lt_oddsTailSum_succ_of_const_odds_in_case3 {n s : ℕ} {r : Fin n → ℝ}
    (hsn : s < n) (hRs : 1 + 1 / ((n - s : ℕ) : ℝ) < oddsTailSum r s)
    (hconst : ∀ j : Fin n, s ≤ j.1 + 1 →
      r j = oddsTailSum r s / ((n - s + 1 : ℕ) : ℝ)) :
    1 < oddsTailSum r (s + 1) := by
  let S' := Finset.univ.filter (fun j : Fin n ↦ s + 1 ≤ j.1 + 1)
  have hS'_card : S'.card = n - s := by
    rw [card_tailFilter (Nat.succ_pos s) hsn]
    omega
  have hsum : oddsTailSum r (s + 1) =
      ((n - s : ℕ) : ℝ) * (oddsTailSum r s / ((n - s + 1 : ℕ) : ℝ)) := by
    rw [oddsTailSum_eq_sum_filter]
    calc
      ∑ j ∈ S', r j = ∑ _j ∈ S', (oddsTailSum r s / ((n - s + 1 : ℕ) : ℝ)) :=
        Finset.sum_congr rfl fun j hj ↦ hconst j (by
          have := (Finset.mem_filter.mp hj).2
          omega)
      _ = (S'.card : ℝ) * (oddsTailSum r s / ((n - s + 1 : ℕ) : ℝ)) := by simp
      _ = ((n - s : ℕ) : ℝ) * (oddsTailSum r s / ((n - s + 1 : ℕ) : ℝ)) := by rw [hS'_card]
  have hm_pos : (0 : ℝ) < ((n - s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((n - s + 1 : ℕ) : ℝ) := by positivity
  have hm_mul : ((n - s + 1 : ℕ) : ℝ) < ((n - s : ℕ) : ℝ) * oddsTailSum r s := by
    have hlt := mul_lt_mul_of_pos_left hRs hm_pos
    rw [mul_add, mul_one, mul_one_div_cancel hm_pos.ne'] at hlt
    simpa [Nat.cast_add, Nat.cast_one] using hlt
  rw [hsum, mul_div_assoc', one_lt_div hm1_pos]
  exact hm_mul

/-- Impossibility of constant tail odds above the threshold in the high-odds regime: when `0 < n`,
`0 ≤ p j < 1`, `s := brussThreshold (brussOdds p) < n`, and
`1 + 1 / (n - s) < oddsTailSum (brussOdds p) s`, the odds on `j` with `s ≤ j.1 + 1` cannot all
equal `R_s / (n - s + 1)`. -/
theorem not_const_odds_in_case3 {n : ℕ} {p : Fin n → ℝ}
    (hn : 0 < n) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j < 1)
    (hsn : brussThreshold (brussOdds p) < n)
    (hRs : 1 + 1 / ((n - brussThreshold (brussOdds p) : ℕ) : ℝ) <
      oddsTailSum (brussOdds p) (brussThreshold (brussOdds p))) :
    ¬ ∀ j : Fin n, brussThreshold (brussOdds p) ≤ j.1 + 1 →
      brussOdds p j =
        oddsTailSum (brussOdds p) (brussThreshold (brussOdds p)) /
          ((n - brussThreshold (brussOdds p) + 1 : ℕ) : ℝ) := by
  intro hconst
  have hr : ∀ j, 0 ≤ brussOdds p j := fun j ↦ brussOdds_nonneg (hp0 j) (hp1 j).le
  have hs1 : 1 ≤ brussThreshold (brussOdds p) := one_le_brussThreshold _
  have hsn_le : brussThreshold (brussOdds p) ≤ n := brussThreshold_le _ hn
  have hthr := (brussThreshold_eq_iff hr hs1 hsn_le).mp rfl
  have hR_lt1 : oddsTailSum (brussOdds p) (brussThreshold (brussOdds p) + 1) < 1 := by
    rcases hthr with ⟨hle1, hlt1⟩ | ⟨_, hlt1⟩
    · have h1 : 1 ≤ oddsTailSum (brussOdds p) (brussThreshold (brussOdds p)) := by
        have hpos : (0 : ℝ) < 1 / ((n - brussThreshold (brussOdds p) : ℕ) : ℝ) := by
          have hsub_pos : 0 < n - brussThreshold (brussOdds p) := Nat.sub_pos_of_lt hsn
          positivity
        linarith
      rw [hle1] at h1
      linarith
    · exact hlt1
  have hgt := one_lt_oddsTailSum_succ_of_const_odds_in_case3 hsn hRs hconst
  exact absurd hgt (not_lt_of_gt hR_lt1)

/-- Two-variable optimization domain in the high-odds regime: for nonnegative odds
`r : Fin n → ℝ` with `s := brussThreshold r < n` and `1 + 1 / (n - s) < oddsTailSum r s`, the
pair `(R_s, R_{s+1})` satisfies `1 + 1 / (n - s) < R_s` and `0 ≤ R_{s+1} < 1`. -/
theorem case3_oddsTailSum_domain {n : ℕ} {r : Fin n → ℝ} (hr : ∀ j, 0 ≤ r j)
    (hsn : brussThreshold r < n)
    (hRs : 1 + 1 / ((n - brussThreshold r : ℕ) : ℝ) < oddsTailSum r (brussThreshold r)) :
    (1 + 1 / ((n - brussThreshold r : ℕ) : ℝ) < oddsTailSum r (brussThreshold r)) ∧
      (0 ≤ oddsTailSum r (brussThreshold r + 1) ∧
        oddsTailSum r (brussThreshold r + 1) < 1) := by
  have hthr := (brussThreshold_eq_iff hr (one_le_brussThreshold r) hsn.le).mp rfl
  have hlt1 : oddsTailSum r (brussThreshold r + 1) < 1 := by
    rcases hthr with ⟨hle1, hlt⟩ | ⟨_, hlt⟩
    · have h1 : 1 ≤ oddsTailSum r (brussThreshold r) := by
        have hpos : (0 : ℝ) < 1 / ((n - brussThreshold r : ℕ) : ℝ) := by
          have hsub_pos : 0 < n - brussThreshold r := Nat.sub_pos_of_lt hsn
          positivity
        linarith
      rw [hle1] at h1
      linarith
    · exact hlt
  exact ⟨hRs, oddsTailSum_nonneg hr (brussThreshold r + 1), hlt1⟩

end Remark3

/-! ### Secretary Problem, Lindley Correspondence, and Gardner 10-Candidate Witness -/

section SecretaryProblem

/-- Success probabilities for the `n`-item secretary problem with regularized initial success
probability `p0` at index `0` and `1 / (j + 1)` at `1`-based position `j + 1 ≥ 2`. -/
@[expose] noncomputable def secretarySuccessProb (n : ℕ) (p0 : ℝ) (j : Fin n) : ℝ :=
  if j.1 = 0 then p0 else 1 / ((j.1 + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2511_21370.secretarySuccessProb`. -/
theorem secretarySuccessProb_def (n : ℕ) (p0 : ℝ) :
    secretarySuccessProb n p0 = fun j ↦
      if j.1 = 0 then p0 else 1 / ((j.1 + 1 : ℕ) : ℝ) := rfl

@[simp, grind =]
theorem secretarySuccessProb_apply (n : ℕ) (p0 : ℝ) (j : Fin n) :
    secretarySuccessProb n p0 j = if j.1 = 0 then p0 else 1 / ((j.1 + 1 : ℕ) : ℝ) := rfl

/-- When `p0 ∈ Set.Ico 0 1`, every coordinate of `secretarySuccessProb n p0` lies in `[0, 1)`. -/
theorem secretarySuccessProb_mem_Ico {n : ℕ} {p0 : ℝ} (hp0 : p0 ∈ Set.Ico (0 : ℝ) 1)
    (j : Fin n) :
    secretarySuccessProb n p0 j ∈ Set.Ico (0 : ℝ) 1 := by
  rw [secretarySuccessProb_apply]
  split_ifs with hj
  · exact hp0
  · have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero hj
    have hj_real : (1 : ℝ) < ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < j.1 + 1)
    exact ⟨by positivity, div_lt_one (by linarith) |>.mpr hj_real⟩

/-- Lindley's tail harmonic sum `∑ j ∈ Finset.Ico k n, (1 : ℝ) / (j : ℝ)` characterizing the
optimal stopping threshold in the `n`-item secretary problem. -/
@[expose] noncomputable def lindleyTailSum (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico k n, (1 : ℝ) / (j : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2511_21370.lindleyTailSum`. -/
theorem lindleyTailSum_def (n k : ℕ) :
    lindleyTailSum n k = ∑ j ∈ Finset.Ico k n, (1 : ℝ) / (j : ℝ) := rfl

/-- `lindleyTailSum n k` is nonnegative for every `k ≥ 1`. -/
theorem lindleyTailSum_nonneg (n : ℕ) {k : ℕ} (hk : 1 ≤ k) : 0 ≤ lindleyTailSum n k := by
  rw [lindleyTailSum_def]
  refine Finset.sum_nonneg fun j hj ↦ div_nonneg zero_le_one ?_
  have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
    (le_trans hk (Finset.mem_Ico.mp hj).1))
  exact hj_pos.le

/-- `lindleyTailSum n` is antitone on `{k : ℕ | 1 ≤ k}` in the starting index `k`. -/
theorem lindleyTailSum_anti (n : ℕ) : AntitoneOn (lindleyTailSum n) (Set.Ici 1) := by
  intro a ha b _ hab
  rw [lindleyTailSum_def, lindleyTailSum_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hab) fun j hj _ ↦ ?_
  have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
    (le_trans ha (Finset.mem_Ico.mp hj).1))
  exact div_nonneg zero_le_one hj_pos.le

/-- For every `k ≥ 2`, the tail odds sum `oddsTailSum (brussOdds (secretarySuccessProb n p0)) k`
coincides with Lindley's tail sum `lindleyTailSum n (k - 1)`. -/
theorem oddsTailSum_secretarySuccessProb_eq_lindleyTailSum {n k : ℕ} (p0 : ℝ) (hk : 2 ≤ k) :
    oddsTailSum (brussOdds (secretarySuccessProb n p0)) k = lindleyTailSum n (k - 1) := by
  have hterm : ∀ j : Fin n, k ≤ j.1 + 1 →
      brussOdds (secretarySuccessProb n p0) j = (1 : ℝ) / (j.1 : ℝ) := fun j hj ↦ by
    have hj_pos : 0 < j.1 := by omega
    have hj1_real : (0 : ℝ) < ((j.1 + 1 : ℕ) : ℝ) := by positivity
    rw [brussOdds_apply, secretarySuccessProb_apply]
    simp only [hj_pos.ne', ↓reduceIte]
    have hsub : 1 - 1 / ((j.1 + 1 : ℕ) : ℝ) = (j.1 : ℝ) / ((j.1 + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [hj1_real.ne']
      ring
    rw [hsub, div_div_div_cancel_right₀ hj1_real.ne']
  rw [oddsTailSum_def, lindleyTailSum_def]
  calc
    ∑ j : Fin n, (if k ≤ j.1 + 1 then brussOdds (secretarySuccessProb n p0) j else 0)
      = ∑ j : Fin n, (if k - 1 ≤ j.1 then (1 : ℝ) / (j.1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : k ≤ j.1 + 1
        · simp only [hj, show k - 1 ≤ j.1 by omega, ↓reduceIte, hterm j hj]
        · simp only [hj, show ¬ k - 1 ≤ j.1 by omega, ↓reduceIte]
    _ = ∑ m ∈ Finset.range n, (if k - 1 ≤ m then (1 : ℝ) / (m : ℝ) else 0) :=
        Fin.sum_univ_eq_sum_range (fun m ↦ if k - 1 ≤ m then (1 : ℝ) / (m : ℝ) else 0) n
    _ = ∑ m ∈ (Finset.range n).filter (fun m ↦ k - 1 ≤ m), (1 : ℝ) / (m : ℝ) := by
        rw [Finset.sum_filter]
    _ = ∑ m ∈ Finset.Ico (k - 1) n, (1 : ℝ) / (m : ℝ) := by
        congr 1
        ext m
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        tauto

private lemma one_le_lindleyTailSum_one {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ lindleyTailSum n 1 := by
  rw [lindleyTailSum_def]
  have hmem : 1 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨le_rfl, hn⟩
  have hle := Finset.single_le_sum (f := fun j : ℕ ↦ (1 : ℝ) / (j : ℝ))
    (fun j _ ↦ by positivity) hmem
  simpa using hle

/-- For `2 ≤ n` and `p0 ∈ [0, 1)`, the Bruss optimal threshold of `secretarySuccessProb n p0`
is at least `2`, and the total tail odds sum satisfies `1 ≤ oddsTailSum r 1`. -/
theorem brussThreshold_secretarySuccessProb_ge_two {n : ℕ} {p0 : ℝ} (hn : 2 ≤ n)
    (hp0 : 0 ≤ p0) (hp1 : p0 < 1) :
    2 ≤ brussThreshold (brussOdds (secretarySuccessProb n p0)) ∧
      1 ≤ oddsTailSum (brussOdds (secretarySuccessProb n p0)) 1 := by
  classical
  have hr : ∀ j, 0 ≤ brussOdds (secretarySuccessProb n p0) j := fun j ↦ by
    have hmem := secretarySuccessProb_mem_Ico ⟨hp0, hp1⟩ j
    exact brussOdds_nonneg hmem.1 hmem.2.le
  have h2_mem : 2 ∈ (Finset.Icc 1 n).filter
      (fun l ↦ 1 ≤ oddsTailSum (brussOdds (secretarySuccessProb n p0)) l) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hn⟩, ?_⟩
    rw [oddsTailSum_secretarySuccessProb_eq_lindleyTailSum p0 (by omega)]
    exact one_le_lindleyTailSum_one hn
  have hge2 : 2 ≤ brussThreshold (brussOdds (secretarySuccessProb n p0)) := by
    rw [brussThreshold_def]
    exact (Finset.le_sup (f := id) h2_mem).trans (le_max_right _ _)
  have h1_le : 1 ≤ oddsTailSum (brussOdds (secretarySuccessProb n p0)) 1 := by
    have hsum2 : 1 ≤ oddsTailSum (brussOdds (secretarySuccessProb n p0)) 2 := by
      rw [oddsTailSum_secretarySuccessProb_eq_lindleyTailSum p0 (by omega)]
      exact one_le_lindleyTailSum_one hn
    exact hsum2.trans (oddsTailSum_anti hr (by omega : 1 ≤ 2))
  exact ⟨hge2, h1_le⟩

/-- **Lindley's characterization of the secretary-problem threshold**: for `2 ≤ n`,
`p0 ∈ [0, 1)`, and `k ≥ 2`, `brussThreshold (brussOdds (secretarySuccessProb n p0)) = k` if and
only if `1 ≤ lindleyTailSum n (k - 1)` and `lindleyTailSum n k < 1`. -/
theorem brussThreshold_secretarySuccessProb_eq_iff {n : ℕ} {p0 : ℝ}
    (hn : 2 ≤ n) (hp0 : 0 ≤ p0) (hp1 : p0 < 1) {k : ℕ} (hk : 2 ≤ k) :
    brussThreshold (brussOdds (secretarySuccessProb n p0)) = k ↔
      1 ≤ lindleyTailSum n (k - 1) ∧ lindleyTailSum n k < 1 := by
  let p := secretarySuccessProb n p0
  let r := brussOdds p
  have hr : ∀ j, 0 ≤ r j := fun j ↦ by
    have hmem := secretarySuccessProb_mem_Ico ⟨hp0, hp1⟩ j
    exact brussOdds_nonneg hmem.1 hmem.2.le
  have hle_n : brussThreshold r ≤ n := brussThreshold_le r (by omega : 0 < n)
  rcases le_or_gt k n with hkn | hnk
  · rw [brussThreshold_eq_iff hr (by omega : 1 ≤ k) hkn,
      oddsTailSum_secretarySuccessProb_eq_lindleyTailSum p0 hk,
      oddsTailSum_secretarySuccessProb_eq_lindleyTailSum p0 (by omega : 2 ≤ k + 1)]
    simp only [show k ≠ 1 by omega, false_and, false_or, Nat.add_sub_cancel]
  · have hne : brussThreshold r ≠ k := by omega
    have hnot : ¬ (1 ≤ lindleyTailSum n (k - 1) ∧ lindleyTailSum n k < 1) := by
      rintro ⟨h1_le, _⟩
      have hzero : lindleyTailSum n (k - 1) = 0 := by
        rw [lindleyTailSum_def, Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
      linarith
    exact ⟨fun h ↦ absurd h hne, fun h ↦ absurd h hnot⟩

/-- At the optimal Bruss threshold `s := brussThreshold (brussOdds (secretarySuccessProb n p0))`
(`2 ≤ n`, `p0 ∈ [0, 1)`), Lindley's bracketing condition
`1 ≤ lindleyTailSum n (s - 1) ∧ lindleyTailSum n s < 1` holds. -/
theorem lindleyTailSum_brussThreshold_secretarySuccessProb {n : ℕ} {p0 : ℝ}
    (hn : 2 ≤ n) (hp0 : 0 ≤ p0) (hp1 : p0 < 1) :
    1 ≤ lindleyTailSum n (brussThreshold (brussOdds (secretarySuccessProb n p0)) - 1) ∧
      lindleyTailSum n (brussThreshold (brussOdds (secretarySuccessProb n p0))) < 1 :=
  (brussThreshold_secretarySuccessProb_eq_iff hn hp0 hp1
    (brussThreshold_secretarySuccessProb_ge_two hn hp0 hp1).1).mp rfl

/-- **Gardner's 10-candidate secretary/marriage problem realization**: on `Fin 10 → Bool` with
`brussBernoulliMeasure` and `p := secretarySuccessProb 10 (1 / 2)` (`p_0 = 1 / 2` and
`p_j = 1 / (j + 1)` for `j ≥ 1`), Lindley's sum identifies `s = 4`
(`1 ≤ lindleyTailSum 10 3` and `lindleyTailSum 10 4 < 1`), the winning probability equals
`3349 / 8400`, and it satisfies the threshold-only lower bound `(1 + 1 / 7) ^ (-7) ≤ P.real W`,
the strict high-odds lower bound `(1 + 1 / 6) ^ (-6) < P.real W`, and the odds upper bound
`P.real W ≤ R_4 / (1 + R_4)`. -/
theorem exists_gardner_ten_candidate_secretary_realization :
    let p : Fin 10 → ℝ := secretarySuccessProb 10 (1 / 2)
    ∃ hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1,
      let P := brussBernoulliMeasure p hp
      (∀ j, 0 ≤ p j ∧ p j < 1) ∧
      (∀ j, ∫ ω, brussBernoulliInd j ω ∂P = p j) ∧
      1 ≤ lindleyTailSum 10 3 ∧
      lindleyTailSum 10 4 < 1 ∧
      brussThreshold (brussOdds p) = 4 ∧
      (1 + 1 / (7 : ℝ)) ^ (-7 : ℝ) ≤
        P.real (brussWinEvent brussBernoulliInd
          (brussStoppingTime brussBernoulliInd (brussThreshold (brussOdds p)))) ∧
      (1 + 1 / (6 : ℝ)) ^ (-6 : ℝ) <
        P.real (brussWinEvent brussBernoulliInd
          (brussStoppingTime brussBernoulliInd (brussThreshold (brussOdds p)))) ∧
      P.real (brussWinEvent brussBernoulliInd
          (brussStoppingTime brussBernoulliInd (brussThreshold (brussOdds p)))) =
        3349 / 8400 ∧
      P.real (brussWinEvent brussBernoulliInd
          (brussStoppingTime brussBernoulliInd (brussThreshold (brussOdds p)))) ≤
        oddsTailSum (brussOdds p) 4 / (1 + oddsTailSum (brussOdds p) 4) := by
  intro p
  have hp01 : ∀ j, 0 ≤ p j ∧ p j < 1 := fun j ↦
    secretarySuccessProb_mem_Ico ⟨by norm_num, by norm_num⟩ j
  have hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1 := fun j ↦ ⟨(hp01 j).1, (hp01 j).2.le⟩
  let P := brussBernoulliMeasure p hp
  have hIco4 : Finset.Ico 4 10 = {4, 5, 6, 7, 8, 9} := by decide
  have hIco3 : Finset.Ico 3 10 = {3, 4, 5, 6, 7, 8, 9} := by decide
  have hlind4_eq : lindleyTailSum 10 4 = 2509 / 2520 := by
    rw [lindleyTailSum_def, hIco4]
    norm_num
  have hlind3_eq : lindleyTailSum 10 3 = 3349 / 2520 := by
    rw [lindleyTailSum_def, hIco3]
    norm_num
  have hlind3_ge : 1 ≤ lindleyTailSum 10 3 := by linarith
  have hlind4_lt : lindleyTailSum 10 4 < 1 := by linarith
  have hthr : brussThreshold (brussOdds p) = 4 :=
    (brussThreshold_secretarySuccessProb_eq_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : 2 ≤ 4)).mpr ⟨hlind3_ge, hlind4_lt⟩
  have hR4 : oddsTailSum (brussOdds p) 4 = 3349 / 2520 := by
    rw [oddsTailSum_secretarySuccessProb_eq_lindleyTailSum (1 / 2) (by norm_num)]
    exact hlind3_eq
  have hI_lt : ∀ j, ∫ ω, brussBernoulliInd j ω ∂P < 1 := fun j ↦ by
    rw [integral_brussBernoulliInd_eq p hp j]
    exact (hp01 j).2
  have hint_eq : (fun j ↦ ∫ ω, brussBernoulliInd j ω ∂P) = p :=
    funext (integral_brussBernoulliInd_eq p hp)
  have hcor : (1 + 1 / (7 : ℝ)) ^ (-7 : ℝ) ≤
      P.real (brussWinEvent brussBernoulliInd
        (brussStoppingTime brussBernoulliInd (brussThreshold (brussOdds p)))) := by
    have hlb := measureReal_brussWinEvent_ge_of_two_le_brussThreshold (n := 10) (by norm_num)
      measurable_brussBernoulliInd isBrussIndicator_brussBernoulliInd
      (iIndepFun_brussBernoulliInd p hp) hI_lt (by rw [hint_eq, hthr]; norm_num)
    rw [hint_eq, hthr] at hlb
    rw [hthr]
    change (1 + 1 / ((10 - 4 + 1 : ℕ) : ℝ)) ^ (-((10 - 4 + 1 : ℕ) : ℝ)) ≤
      (brussBernoulliMeasure p hp).real _ at hlb
    simpa only [show ((10 - 4 + 1 : ℕ) : ℝ) = 7 by norm_num] using hlb
  have hcase3 : (1 + 1 / (6 : ℝ)) ^ (-6 : ℝ) <
      P.real (brussWinEvent brussBernoulliInd
        (brussStoppingTime brussBernoulliInd (brussThreshold (brussOdds p)))) := by
    have hgt := measureReal_brussWinEvent_gt_case3 (n := 10) (by norm_num)
      measurable_brussBernoulliInd isBrussIndicator_brussBernoulliInd
      (iIndepFun_brussBernoulliInd p hp) hI_lt (by rw [hint_eq, hthr]; norm_num)
      (by rw [hint_eq, hthr, hR4]; norm_num)
    rw [hint_eq, hthr] at hgt
    rw [hthr]
    change (1 + 1 / ((10 - 4 : ℕ) : ℝ)) ^ (-((10 - 4 : ℕ) : ℝ)) <
      (brussBernoulliMeasure p hp).real _ at hgt
    simpa only [show ((10 - 4 : ℕ) : ℝ) = 6 by norm_num] using hgt
  have hub : P.real (brussWinEvent brussBernoulliInd
        (brussStoppingTime brussBernoulliInd (brussThreshold (brussOdds p)))) ≤
      oddsTailSum (brussOdds p) 4 / (1 + oddsTailSum (brussOdds p) 4) := by
    have hdiv := (measureReal_brussWinEvent_le_div_one_add (n := 10) (by norm_num)
      measurable_brussBernoulliInd isBrussIndicator_brussBernoulliInd
      (iIndepFun_brussBernoulliInd p hp) hI_lt).1
    rw [hint_eq, hthr] at hdiv
    rw [hthr]
    exact hdiv
  have hexact : P.real (brussWinEvent brussBernoulliInd
        (brussStoppingTime brussBernoulliInd (brussThreshold (brussOdds p)))) = 3349 / 8400 := by
    rw [measureReal_brussWinEvent_brussStoppingTime measurable_brussBernoulliInd
      isBrussIndicator_brussBernoulliInd (iIndepFun_brussBernoulliInd p hp) hI_lt
      (brussThreshold_le _ (by norm_num)), hint_eq, hthr, brussValue_def, tailComplProd_def,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_one]
    simp only [Fin.val_zero, Fin.val_succ, zero_add, Nat.reduceAdd,
      show ¬ 4 ≤ 1 by omega, show ¬ 4 ≤ 2 by omega, show ¬ 4 ≤ 3 by omega,
      show 4 ≤ 4 by omega, show 4 ≤ 5 by omega, show 4 ≤ 6 by omega,
      show 4 ≤ 7 by omega, show 4 ≤ 8 by omega, show 4 ≤ 9 by omega,
      show 4 ≤ 10 by omega, ↓reduceIte, one_mul, hR4, p, secretarySuccessProb_apply]
    norm_num
  exact ⟨hp, hp01, integral_brussBernoulliInd_eq p hp, hlind3_ge, hlind4_lt, hthr, hcor, hcase3,
    hexact, hub⟩

end SecretaryProblem

end Papers.arxiv_2511_21370
