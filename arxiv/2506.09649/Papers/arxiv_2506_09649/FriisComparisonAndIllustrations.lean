module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankitha E Bangera, "Mathematical proof of
   errors in Capasso's excess noise factor formula for an n-step staircase multiplier",
   arXiv:2506.09649 (v1), https://arxiv.org/abs/2506.09649v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2506_09649.EquivalenceAndCascade
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Comparison with Friis' Cascade Noise Factor Formula and Appendix Illustrations

Evaluates Friis' cascade noise factor formula (Equation 6 / Appendix Equation 1) when stage-wise
power gains equal squared stage-wise mean gains `G_j = M_j^2 = (1 + p)^2`, proves that Capasso's
excess noise factor formula strictly overestimates Friis' cascade formula for every step count
`n ≥ 2` and every interior ionization probability `0 < p < 1`, and verifies the exact rational
values and 6-decimal approximations in Appendix A (Illustrations 1, 2a, 2b, 3a, and 3b).

## Main declarations

* `Papers.arxiv_2506_09649.friisCascadeNoiseFactor_uniform_eq`: closed-form geometric-series
  evaluation of Friis' cascade formula with stage-wise power gains `G_j = (1 + p)^2`.
* `Papers.arxiv_2506_09649.friis_lt_capasso_of_two_le`,
  `Papers.arxiv_2506_09649.capasso_ne_friis_of_two_le`,
  `Papers.arxiv_2506_09649.capasso_ne_friis_probMeasure`: strict inequality and non-equivalence
  between Capasso's formula and Friis' formula for `n ≥ 2` and `0 < p < 1`.
* `Papers.arxiv_2506_09649.illustration_1_exact`,
  `Papers.arxiv_2506_09649.illustration_1_approx`: Appendix A Illustration 1 (`p = 0.3, n = 1`).
* `Papers.arxiv_2506_09649.illustration_2a_exact`,
  `Papers.arxiv_2506_09649.illustration_2a_approx`,
  `Papers.arxiv_2506_09649.illustration_2a_ne`,
  `Papers.arxiv_2506_09649.illustration_2b_exact`: Appendix A Illustrations 2a and 2b
  (`p = 0.3, n = 2`).
* `Papers.arxiv_2506_09649.illustration_3a_exact`,
  `Papers.arxiv_2506_09649.illustration_3a_approx`,
  `Papers.arxiv_2506_09649.illustration_3a_ne`,
  `Papers.arxiv_2506_09649.illustration_3b_exact`: Appendix A Illustrations 3a and 3b
  (`p = 0.3, n = 3`).

## Source correspondence

Formalizes the main refutation result in Subsection 2.1 (`\label{subsec2_1}`, lines 148–222) and
Appendix A (`\label{secA1}`, Equations `\label{Appendix_A_eqn_1}` through
`\label{Appendix_A_eqn_3}`, Illustrations 1–3b) of `arXiv:2506.09649v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_09649

private lemma friis_uniform_Icc_eq_geom_sum {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp1 : 1 + p ≠ 0) :
    p * (1 - p) / (1 + p) ^ 2 +
      ∑ i ∈ Finset.Icc 2 n,
        (stepExcessNoiseFactor p - 1) / ∏ _ ∈ Finset.Icc 1 (i - 1), (1 + p) ^ 2 =
      (p * (1 - p) / (1 + p) ^ 2) * ∑ k ∈ Finset.range n, (((1 + p) ^ 2)⁻¹) ^ k := by
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hIcc :
      p * (1 - p) / (1 + p) ^ 2 +
        ∑ i ∈ Finset.Icc 2 n,
          (stepExcessNoiseFactor p - 1) / ∏ _ ∈ Finset.Icc 1 (i - 1), (1 + p) ^ 2 =
        ∑ i ∈ Finset.Icc 1 n, p * (1 - p) / (1 + p) ^ (2 * i) := by
    rw [hsplit, Finset.sum_insert (by simp)]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    have hcard : (Finset.Icc 1 (i - 1)).card = i - 1 := by
      rw [Nat.card_Icc]
      omega
    rw [stepExcessNoiseFactor_def, add_sub_cancel_left, Finset.prod_const, hcard, ← pow_mul,
      div_div, ← pow_add]
    have hexp : 2 + 2 * (i - 1) = 2 * i := by omega
    rw [hexp]
  have hIccRange : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, hIccRange, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
  simp only [Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp : 2 * (1 + k) = 2 + 2 * k := by omega
  rw [hexp, pow_add, inv_pow, ← pow_mul]
  field_simp [hp1]

/-- Closed-form evaluation of Friis' cascade noise factor formula (Equation 6) for an `n`-step
staircase multiplier (`1 ≤ n`) with equal ionization probability `p > 0`, single-step excess noise
factors `F_x = stepExcessNoiseFactor p`, and stage-wise power gains `G_j = M_j^2 = (1 + p)^2`. -/
theorem friisCascadeNoiseFactor_uniform_eq {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) :
    friisCascadeNoiseFactor n (fun _ ↦ stepExcessNoiseFactor p) (fun _ ↦ (1 + p) ^ 2) =
      1 + ((1 - p) / (2 + p)) * (1 - (1 + p) ^ (-(2 * (n : ℤ)))) := by
  have hp1 : 1 + p ≠ 0 := by linarith
  have hp2 : 2 + p ≠ 0 := by linarith
  have hp0 : p ≠ 0 := hp.ne'
  have hgt1 : 1 < (1 + p) ^ 2 := by nlinarith
  have hr : ((1 + p) ^ 2)⁻¹ ≠ 1 := by
    intro h
    have hmul : (1 + p) ^ 2 * ((1 + p) ^ 2)⁻¹ = (1 + p) ^ 2 * 1 :=
      congrArg ((1 + p) ^ 2 * ·) h
    rw [mul_inv_cancel₀ (pow_ne_zero 2 hp1), mul_one] at hmul
    linarith
  rw [friisCascadeNoiseFactor_def, stepExcessNoiseFactor_def, add_assoc]
  have hsum := friis_uniform_Icc_eq_geom_sum hn hp1
  rw [stepExcessNoiseFactor_def] at hsum
  rw [hsum, geom_sum_eq hr]
  have hrsub : ((1 + p) ^ 2)⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hr
  have hquot :
      ((((1 + p) ^ 2)⁻¹) ^ n - 1) / (((1 + p) ^ 2)⁻¹ - 1) =
        (1 - (1 + p) ^ (-(2 * (n : ℤ)))) * (1 + p) ^ 2 / (p * (2 + p)) := by
    rw [div_eq_div_iff hrsub (mul_ne_zero hp0 hp2), inv_pow, ← pow_mul]
    have hexp : (1 + p) ^ (-(2 * (n : ℤ))) = ((1 + p) ^ (2 * n))⁻¹ := by
      have hmul : -(2 * (n : ℤ)) = -((2 * n : ℕ) : ℤ) := by push_cast; ring
      rw [hmul, zpow_neg, zpow_natCast]
    rw [hexp]
    field_simp [hp1]
    ring
  rw [hquot]
  field_simp [hp0, hp1, hp2]

/-- Main refutation inequality (Subsection 2.1): for every staircase multiplier with `n ≥ 2` steps
and interior ionization probability `0 < p < 1`, Friis' cascade noise factor formula with power
gains `G_j = (1 + p)^2` is strictly smaller than Capasso's excess noise factor formula. -/
theorem friis_lt_capasso_of_two_le {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    friisCascadeNoiseFactor n (fun _ ↦ stepExcessNoiseFactor p) (fun _ ↦ (1 + p) ^ 2) <
      capassoNoiseFactorProb n p := by
  have hn1 : 1 ≤ n := by omega
  rw [friisCascadeNoiseFactor_uniform_eq hn1 hp0, capassoNoiseFactorProb_def]
  have hp_pos1 : 0 < 1 + p := by linarith
  have hp_pos2 : 0 < 2 + p := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  set r : ℝ := (1 + p)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hp_pos1
  have hr_lt1 : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hrn : (1 + p) ^ (-(n : ℤ)) = r ^ n := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  have hr2n : (1 + p) ^ (-(2 * (n : ℤ))) = (r ^ n) ^ 2 := by
    have hmul : -(2 * (n : ℤ)) = -((n : ℤ) * 2) := by ring
    rw [hmul, zpow_neg, zpow_mul, zpow_natCast, zpow_ofNat, inv_pow, inv_pow]
  rw [hrn, hr2n]
  have hrn_lt_r : r ^ n < r := by
    have h := pow_lt_pow_right_of_lt_one₀ hr_pos hr_lt1 (by omega : 1 < n)
    simpa only [pow_one] using h
  have hrn_lt1 : r ^ n < 1 := lt_trans hrn_lt_r hr_lt1
  have hfactor : 1 + r ^ n < (2 + p) / (1 + p) := by
    have hdiv : (2 + p) / (1 + p) = 1 + r := by
      dsimp [r]
      field_simp [hp_pos1.ne']
      ring
    linarith
  have hpos_coeff : 0 < ((1 - p) / (2 + p)) * (1 - r ^ n) :=
    mul_pos (div_pos h1p_pos hp_pos2) (sub_pos.mpr hrn_lt1)
  have hmul_lt :
      ((1 - p) / (2 + p)) * (1 - r ^ n) * (1 + r ^ n) <
        ((1 - p) / (2 + p)) * (1 - r ^ n) * ((2 + p) / (1 + p)) :=
    mul_lt_mul_of_pos_left hfactor hpos_coeff
  have hlhs : ((1 - p) / (2 + p)) * (1 - (r ^ n) ^ 2) =
      ((1 - p) / (2 + p)) * (1 - r ^ n) * (1 + r ^ n) := by ring
  have hrhs : ((1 - p) / (2 + p)) * (1 - r ^ n) * ((2 + p) / (1 + p)) =
      ((1 - p) / (1 + p)) * (1 - r ^ n) := by
    field_simp [hp_pos1.ne', hp_pos2.ne']
  linarith

/-- Non-equivalence theorem (Subsection 2.1): for every `n ≥ 2` and `0 < p < 1`, Capasso's excess
noise factor formula is not equal to Friis' cascade noise factor formula with stage-wise power
gains `G_j = (1 + p)^2`. -/
theorem capasso_ne_friis_of_two_le {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    capassoNoiseFactorProb n p ≠
      friisCascadeNoiseFactor n (fun _ ↦ stepExcessNoiseFactor p) (fun _ ↦ (1 + p) ^ 2) :=
  (friis_lt_capasso_of_two_le hn hp0 hp1).ne'

/-- Probabilistic formulation of the main refutation theorem: for a staircase multiplier with
`n ≥ 2` steps and canonical Bernoulli step-gain distribution `stepGainMeasure p` (`0 < p < 1`),
Capasso's excess noise factor differs strictly from Friis' cascade formula evaluated at the
squared step mean gains `G_j = (stepMeanGain p)^2`. -/
theorem capasso_ne_friis_probMeasure {n : ℕ} (hn : 2 ≤ n) (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    capassoNoiseFactorProb n (p : ℝ) ≠
      friisCascadeNoiseFactor n (fun _ ↦ stepExcessNoiseFactor (p : ℝ))
        (fun _ ↦ (stepMeanGain p) ^ 2) := by
  simp only [stepMeanGain_eq]
  exact capasso_ne_friis_of_two_le hn hp0 hp1

/-- Appendix A, Illustration 1 (`p = 0.3`, `n = 1`): exact rational values of Capasso's excess
noise factor, the single-step excess noise factor, and Friis' 1-stage noise factor all equal
`190 / 169`. -/
theorem illustration_1_exact :
    capassoNoiseFactorProb 1 (3 / 10) = 190 / 169 ∧
      stepExcessNoiseFactor (3 / 10) = 190 / 169 ∧
      friisCascadeNoiseFactor 1 (fun _ ↦ stepExcessNoiseFactor (3 / 10))
        (fun _ ↦ (1 + (3 / 10 : ℝ)) ^ 2) = 190 / 169 := by
  have hp1 : 1 + (3 / 10 : ℝ) ≠ 0 := by norm_num
  rw [capassoNoiseFactorProb_one_eq_stepExcessNoiseFactor hp1,
    friisCascadeNoiseFactor_uniform_eq (le_refl 1) (by norm_num), stepExcessNoiseFactor_def]
  norm_num

/-- Appendix A, Illustration 1 (`p = 0.3`, `n = 1`): 6-decimal approximation `1.12426`. -/
theorem illustration_1_approx :
    |capassoNoiseFactorProb 1 (3 / 10) - 1.12426| < 1e-6 := by
  rw [illustration_1_exact.1]
  norm_num

/-- Appendix A, Illustration 2a (`p = 0.3`, `n = 2`): exact rational values `2680 / 2197` for
Capasso's formula versus `34210 / 28561` for Friis' formula with `G_1 = (1 + p)^2`. -/
theorem illustration_2a_exact :
    capassoNoiseFactorProb 2 (3 / 10) = 2680 / 2197 ∧
      friisCascadeNoiseFactor 2 (fun _ ↦ stepExcessNoiseFactor (3 / 10))
        (fun _ ↦ (1 + (3 / 10 : ℝ)) ^ 2) = 34210 / 28561 := by
  rw [capassoNoiseFactorProb_def,
    friisCascadeNoiseFactor_uniform_eq (by decide : (1 : ℕ) ≤ 2) (by norm_num)]
  norm_num

/-- Appendix A, Illustration 2a (`p = 0.3`, `n = 2`): 6-decimal approximations `1.219845` and
`1.197787`. -/
theorem illustration_2a_approx :
    |capassoNoiseFactorProb 2 (3 / 10) - 1.219845| < 1e-6 ∧
      |friisCascadeNoiseFactor 2 (fun _ ↦ stepExcessNoiseFactor (3 / 10))
        (fun _ ↦ (1 + (3 / 10 : ℝ)) ^ 2) - 1.197787| < 1e-6 := by
  rw [illustration_2a_exact.1, illustration_2a_exact.2]
  norm_num

/-- Appendix A, Illustration 2a (`p = 0.3`, `n = 2`): mismatch between Friis' formula and
Capasso's formula. -/
theorem illustration_2a_ne :
    friisCascadeNoiseFactor 2 (fun _ ↦ stepExcessNoiseFactor (3 / 10))
      (fun _ ↦ (1 + (3 / 10 : ℝ)) ^ 2) ≠ capassoNoiseFactorProb 2 (3 / 10) :=
  (capasso_ne_friis_of_two_le (by decide : (2 : ℕ) ≤ 2) (by norm_num) (by norm_num)).symm

/-- Appendix A, Illustration 2b (`p = 0.3`, `n = 2`): substituting stage-wise gain `M_1 = 1 + p`
in place of power gain `G_1 = (1 + p)^2` reproduces Capasso's value `2680 / 2197`. -/
theorem illustration_2b_exact :
    cascadeGainNoiseFactor 2 (fun _ ↦ stepExcessNoiseFactor (3 / 10))
      (fun _ ↦ 1 + (3 / 10 : ℝ)) = 2680 / 2197 := by
  rw [cascadeGainNoiseFactor_two_eq_capassoNoiseFactorProb (by norm_num), illustration_2a_exact.1]

/-- Appendix A, Illustration 3a (`p = 0.3`, `n = 3`): exact rational values `36940 / 28561` for
Capasso's formula versus `5991490 / 4826809` for Friis' formula with `G_j = (1 + p)^2`. -/
theorem illustration_3a_exact :
    capassoNoiseFactorProb 3 (3 / 10) = 36940 / 28561 ∧
      friisCascadeNoiseFactor 3 (fun _ ↦ stepExcessNoiseFactor (3 / 10))
        (fun _ ↦ (1 + (3 / 10 : ℝ)) ^ 2) = 5991490 / 4826809 := by
  rw [capassoNoiseFactorProb_def,
    friisCascadeNoiseFactor_uniform_eq (by decide : (1 : ℕ) ≤ 3) (by norm_num)]
  norm_cast
  norm_num [zpow_neg]

/-- Appendix A, Illustration 3a (`p = 0.3`, `n = 3`): 6-decimal approximations `1.293372` and
`1.241294`. -/
theorem illustration_3a_approx :
    |capassoNoiseFactorProb 3 (3 / 10) - 1.293372| < 1e-6 ∧
      |friisCascadeNoiseFactor 3 (fun _ ↦ stepExcessNoiseFactor (3 / 10))
        (fun _ ↦ (1 + (3 / 10 : ℝ)) ^ 2) - 1.241294| < 1e-6 := by
  rw [illustration_3a_exact.1, illustration_3a_exact.2]
  norm_num

/-- Appendix A, Illustration 3a (`p = 0.3`, `n = 3`): mismatch between Friis' formula and
Capasso's formula. -/
theorem illustration_3a_ne :
    friisCascadeNoiseFactor 3 (fun _ ↦ stepExcessNoiseFactor (3 / 10))
      (fun _ ↦ (1 + (3 / 10 : ℝ)) ^ 2) ≠ capassoNoiseFactorProb 3 (3 / 10) :=
  (capasso_ne_friis_of_two_le (by decide : (2 : ℕ) ≤ 3) (by norm_num) (by norm_num)).symm

/-- Appendix A, Illustration 3b (`p = 0.3`, `n = 3`): substituting stage-wise gains `M_j = 1 + p`
in place of power gains `G_j = (1 + p)^2` reproduces Capasso's value `36940 / 28561`. -/
theorem illustration_3b_exact :
    cascadeGainNoiseFactor 3 (fun _ ↦ stepExcessNoiseFactor (3 / 10))
      (fun _ ↦ 1 + (3 / 10 : ℝ)) = 36940 / 28561 := by
  rw [cascadeGainNoiseFactor_three_eq_capassoNoiseFactorProb (by norm_num),
    illustration_3a_exact.1]

end Papers.arxiv_2506_09649
