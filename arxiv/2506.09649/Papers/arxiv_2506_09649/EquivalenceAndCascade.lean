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

public import «Papers».arxiv_2506_09649.Defs
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Equivalence of Capasso's Excess Noise Formulas and Cascade Derivations

Formalizes the algebraic equivalences among Capasso's excess noise factor formulas (Equations 1–4)
and proves that substituting the single-step excess noise factor (Equations 7–8) and stage-wise
mean gain `1 + p` into the gain-based cascade formula (Equation 5) reproduces Capasso's formula
for `n = 1`, `n = 2`, `n = 3`, and every `n ≥ 1` (Equations 9–13).

## Main declarations

* `Papers.arxiv_2506_09649.capassoNoiseFactorDeltaSum_eq_capassoNoiseFactorDelta`: geometric-sum
  evaluation of Equation (1).
* `Papers.arxiv_2506_09649.capassoNoiseFactorDelta_eq_capassoNoiseFactorProb`: equivalence of
  Equations (1) and (2) under `δ = 1 - p`.
* `Papers.arxiv_2506_09649.capassoNoiseFactorInhom_eq_inhomProb`,
  `Papers.arxiv_2506_09649.capassoNoiseFactorInhom_eq_probMeasure`,
  `Papers.arxiv_2506_09649.capassoNoiseFactorInhomProb_eq_inhomDelta`: equivalences among the
  three forms of Equation (3).
* `Papers.arxiv_2506_09649.capassoNoiseFactorInhomProb_const_eq_prob`,
  `Papers.arxiv_2506_09649.capassoNoiseFactorMoment_eq_prob`,
  `Papers.arxiv_2506_09649.capassoNoiseFactorMoment_probMeasure`: homogeneous reduction of
  Equations (3) and (4) to Equation (2).
* `Papers.arxiv_2506_09649.capassoNoiseFactorProb_one_eq_stepExcessNoiseFactor`,
  `Papers.arxiv_2506_09649.cascadeGainNoiseFactor_one_eq_friis`,
  `Papers.arxiv_2506_09649.cascadeGainNoiseFactor_two_eq_capassoNoiseFactorProb`,
  `Papers.arxiv_2506_09649.cascadeGainNoiseFactor_three_eq_capassoNoiseFactorProb`,
  `Papers.arxiv_2506_09649.cascadeGainNoiseFactor_eq_capassoNoiseFactorProb`: derivations of
  Equations (7)–(13).

## Source correspondence

Formalizes Section 2 (`\label{sec2}`, Equations `\label{eqn_1}` through `\label{eqn_5}`) and
Subsection 2.1 (`\label{subsec2_1}`, Equations `\label{eqn_7}` through `\label{eqn_13}`) of
`arXiv:2506.09649v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_09649

/-- Geometric-series evaluation of Equation (1): for `δ ≠ 1` and `2 - δ ≠ 0`, the finite sum
`1 + ∑_{i=1}^n (1 / (2 - δ)^i) * (δ * (1 - δ) / (2 - δ))` equals
`1 + (δ / (2 - δ)) * (1 - (2 - δ)^(-n))`. -/
theorem capassoNoiseFactorDeltaSum_eq_capassoNoiseFactorDelta (n : ℕ) {δ : ℝ}
    (hδ1 : δ ≠ 1) (hδ2 : 2 - δ ≠ 0) :
    capassoNoiseFactorDeltaSum n δ = capassoNoiseFactorDelta n δ := by
  rw [capassoNoiseFactorDeltaSum_def, capassoNoiseFactorDelta_def]
  congr 1
  have hr : (2 - δ)⁻¹ ≠ 1 := by
    intro h
    have hmul : (2 - δ) * (2 - δ)⁻¹ = (2 - δ) * 1 := congrArg ((2 - δ) * ·) h
    rw [mul_inv_cancel₀ hδ2, mul_one] at hmul
    apply hδ1
    linarith
  have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hsum :
      ∑ i ∈ Finset.Icc 1 n, (1 / (2 - δ) ^ i) * (δ * (1 - δ) / (2 - δ)) =
        (δ * (1 - δ) / (2 - δ) ^ 2) * ∑ k ∈ Finset.range n, ((2 - δ)⁻¹) ^ k := by
    rw [hIcc, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm 1 k, pow_succ]
    field_simp [hδ2]
    rw [one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hδ2), mul_one]
  rw [hsum, geom_sum_eq hr, inv_pow, zpow_neg, zpow_natCast]
  have hrsub : (2 - δ)⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hr
  have h1d : 1 - δ ≠ 0 := by
    intro h
    apply hδ1
    linarith
  field_simp [hδ2, hrsub]
  have h1m : 1 - (2 - δ) = -(1 - δ) := by ring
  rw [h1m]
  field_simp [h1d]
  ring

/-- Equivalence of Equations (1) and (2): substituting `δ = 1 - p` into Capasso's non-ionization
fraction formula yields Capasso's ionization probability formula. -/
theorem capassoNoiseFactorDelta_eq_capassoNoiseFactorProb (n : ℕ) (p : ℝ) :
    capassoNoiseFactorDelta n (1 - p) = capassoNoiseFactorProb n p := by
  rw [capassoNoiseFactorDelta_def, capassoNoiseFactorProb_def]
  have hsub : 2 - (1 - p) = 1 + p := by ring
  rw [hsub]

/-- First equality of Equation (3): substituting `meanM i = 1 + p i` and `varM i = p i * (1 - p i)`
into the moment-based inhomogeneous formula yields the ionization-probability form. -/
theorem capassoNoiseFactorInhom_eq_inhomProb (n : ℕ) {meanM varM p : ℕ → ℝ}
    (hmean : ∀ i, meanM i = 1 + p i) (hvar : ∀ i, varM i = p i * (1 - p i)) :
    capassoNoiseFactorInhom n meanM varM = capassoNoiseFactorInhomProb n p := by
  rw [capassoNoiseFactorInhom_def, capassoNoiseFactorInhomProb_def]
  simp only [hmean, hvar]

/-- Probabilistic realization of Equation (3): evaluating the inhomogeneous formula at the
mean and variance of `stepGainMeasure (p i)` gives `capassoNoiseFactorInhomProb`. -/
theorem capassoNoiseFactorInhom_eq_probMeasure (n : ℕ) (p : ℕ → unitInterval) :
    capassoNoiseFactorInhom n (fun i ↦ stepMeanGain (p i)) (fun i ↦ stepGainVariance (p i)) =
      capassoNoiseFactorInhomProb n (fun i ↦ (p i : ℝ)) :=
  capassoNoiseFactorInhom_eq_inhomProb n (fun i ↦ stepMeanGain_eq (p i))
    (fun i ↦ stepGainVariance_eq (p i))

/-- Second equality of Equation (3): substituting `p i = 1 - δ i` converts the inhomogeneous
ionization-probability form into the inhomogeneous non-ionization form. -/
theorem capassoNoiseFactorInhomProb_eq_inhomDelta (n : ℕ) {p δ : ℕ → ℝ}
    (hp : ∀ i, p i = 1 - δ i) :
    capassoNoiseFactorInhomProb n p = capassoNoiseFactorInhomDelta n δ := by
  rw [capassoNoiseFactorInhomProb_def, capassoNoiseFactorInhomDelta_def]
  have h1 : 1 + p 1 = 2 - δ 1 := by rw [hp 1]; ring
  have h2 : 1 - p 1 = δ 1 := by rw [hp 1]; ring
  rw [h1, h2, hp 1]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi1 : 1 + p i = 2 - δ i := by rw [hp i]; ring
  have hi2 : 1 - p i = δ i := by rw [hp i]; ring
  have hprod : ∏ j ∈ Finset.Icc 1 (i - 1), (1 + p j) =
      ∏ j ∈ Finset.Icc 1 (i - 1), (2 - δ j) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hp j]
    ring
  rw [hi1, hi2, hp i, hprod]

private lemma sum_Icc_two_const_geom {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp1 : 1 + p ≠ 0) :
    p * (1 - p) / (1 + p) ^ 2 +
      ∑ i ∈ Finset.Icc 2 n,
        p * (1 - p) / ((1 + p) ^ 2 * ∏ _ ∈ Finset.Icc 1 (i - 1), (1 + p)) =
      ∑ i ∈ Finset.Icc 1 n,
        (1 / (2 - (1 - p)) ^ i) * ((1 - p) * (1 - (1 - p)) / (2 - (1 - p))) := by
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hsub : 2 - (1 - p) = 1 + p := by ring
  congr 1
  · rw [hsub, sub_sub_cancel, pow_one]
    field_simp [hp1]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    have hcard : (Finset.Icc 1 (i - 1)).card = i - 1 := by
      rw [Nat.card_Icc]
      omega
    rw [Finset.prod_const, hcard, hsub, sub_sub_cancel]
    have hexp : i = (i - 1) + 1 := by omega
    conv_rhs => rw [hexp, pow_succ]
    field_simp [hp1]

/-- Homogeneous reduction of Equation (3) to Equation (2): for `1 ≤ n`, `p ≠ 0`, and `1 + p ≠ 0`,
evaluating `capassoNoiseFactorInhomProb` at constant `p` equals `capassoNoiseFactorProb n p`. -/
theorem capassoNoiseFactorInhomProb_const_eq_prob {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : p ≠ 0) (hp1 : 1 + p ≠ 0) :
    capassoNoiseFactorInhomProb n (fun _ ↦ p) = capassoNoiseFactorProb n p := by
  rw [capassoNoiseFactorInhomProb_def, add_assoc, sum_Icc_two_const_geom hn hp1,
    ← capassoNoiseFactorDeltaSum_def]
  have hδ1 : 1 - p ≠ 1 := by
    intro h
    apply hp0
    linarith
  have hδ2 : 2 - (1 - p) ≠ 0 := by
    have hsub : 2 - (1 - p) = 1 + p := by ring
    rwa [hsub]
  rw [capassoNoiseFactorDeltaSum_eq_capassoNoiseFactorDelta n hδ1 hδ2,
    capassoNoiseFactorDelta_eq_capassoNoiseFactorProb]

/-- Equivalence of Equation (4) and Equation (2): substituting `meanM = 1 + p` and
`varM = p * (1 - p)` with `p ≠ 0` and `1 + p ≠ 0` recovers `capassoNoiseFactorProb n p`. -/
theorem capassoNoiseFactorMoment_eq_prob (n : ℕ) {p : ℝ} (hp0 : p ≠ 0) (hp1 : 1 + p ≠ 0) :
    capassoNoiseFactorMoment n (1 + p) (p * (1 - p)) = capassoNoiseFactorProb n p := by
  rw [capassoNoiseFactorMoment_def, capassoNoiseFactorProb_def, zpow_neg, zpow_natCast, one_div]
  have hm1 : 1 + p - 1 = p := by ring
  rw [hm1]
  have hpow : (1 + p) ^ n ≠ 0 := pow_ne_zero n hp1
  field_simp [hp0, hp1, hpow]

/-- Probabilistic realization of Equation (4): evaluating `capassoNoiseFactorMoment` at the
mean and variance of `stepGainMeasure p` recovers `capassoNoiseFactorProb n p`. -/
theorem capassoNoiseFactorMoment_probMeasure (n : ℕ) (p : unitInterval) (hp0 : (p : ℝ) ≠ 0) :
    capassoNoiseFactorMoment n (stepMeanGain p) (stepGainVariance p) =
      capassoNoiseFactorProb n (p : ℝ) := by
  rw [stepMeanGain_eq, stepGainVariance_eq]
  have hp1 : 1 + (p : ℝ) ≠ 0 := by linarith [p.2.1]
  exact capassoNoiseFactorMoment_eq_prob n hp0 hp1

/-- Equations (7) and (8): for a 1-step staircase multiplier (`n = 1`) and `1 + p ≠ 0`, Capasso's
excess noise factor equals the single-step excess noise factor `1 + p * (1 - p) / (1 + p) ^ 2`. -/
theorem capassoNoiseFactorProb_one_eq_stepExcessNoiseFactor {p : ℝ} (hp1 : 1 + p ≠ 0) :
    capassoNoiseFactorProb 1 p = stepExcessNoiseFactor p := by
  rw [capassoNoiseFactorProb_def, stepExcessNoiseFactor_def]
  simp only [Nat.cast_one, zpow_neg, zpow_one]
  field_simp [hp1]
  ring

/-- Single-stage agreement between the gain-based cascade formula (Equation 5) and Friis'
power-gain cascade formula (Equation 6 / Appendix Equation 2) at `n = 1`. -/
theorem cascadeGainNoiseFactor_one_eq_friis (F M G : ℕ → ℝ) :
    cascadeGainNoiseFactor 1 F M = friisCascadeNoiseFactor 1 F G := by
  rw [cascadeGainNoiseFactor_def, friisCascadeNoiseFactor_def]
  simp

/-- Equations (9) and (10): substituting the single-step excess noise factor (Equation 8) and
stage-wise mean gain `1 + p` into Equation (5) for `n = 2` reproduces Capasso's 2-step formula. -/
theorem cascadeGainNoiseFactor_two_eq_capassoNoiseFactorProb {p : ℝ} (hp1 : 1 + p ≠ 0) :
    cascadeGainNoiseFactor 2 (fun _ ↦ stepExcessNoiseFactor p) (fun _ ↦ 1 + p) =
      capassoNoiseFactorProb 2 p := by
  rw [cascadeGainNoiseFactor_def, capassoNoiseFactorProb_def, stepExcessNoiseFactor_def]
  have hIcc2 : Finset.Icc 2 2 = {2} := Finset.Icc_self 2
  have hIcc1 : Finset.Icc 1 1 = {1} := Finset.Icc_self 1
  rw [hIcc2, Finset.sum_singleton]
  simp only [hIcc1, Finset.prod_singleton, Nat.cast_ofNat, zpow_neg]
  norm_cast
  field_simp [hp1]
  ring

/-- Equations (11) and (12): substituting the single-step excess noise factor (Equation 8) and
stage-wise mean gain `1 + p` into Equation (5) for `n = 3` reproduces Capasso's 3-step formula. -/
theorem cascadeGainNoiseFactor_three_eq_capassoNoiseFactorProb {p : ℝ} (hp1 : 1 + p ≠ 0) :
    cascadeGainNoiseFactor 3 (fun _ ↦ stepExcessNoiseFactor p) (fun _ ↦ 1 + p) =
      capassoNoiseFactorProb 3 p := by
  rw [cascadeGainNoiseFactor_def, capassoNoiseFactorProb_def, stepExcessNoiseFactor_def]
  have hIcc23 : Finset.Icc 2 3 = {2, 3} := by decide
  have hIcc11 : Finset.Icc 1 1 = {1} := Finset.Icc_self 1
  have hIcc12 : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc23, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  simp only [show 2 - 1 = 1 by decide, show 3 - 1 = 2 by decide, hIcc11, hIcc12,
    Finset.prod_singleton, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), Nat.cast_ofNat, zpow_neg]
  norm_cast
  field_simp [hp1]
  ring

/-- Equation (13): for every `n ≥ 1` and `1 + p ≠ 0`, substituting the single-step excess noise
factor (Equation 8) and stage-wise mean gain `M_j = 1 + p` into Equation (5) yields Capasso's
`n`-step excess noise factor formula (Equation 2). -/
theorem cascadeGainNoiseFactor_eq_capassoNoiseFactorProb {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp1 : 1 + p ≠ 0) :
    cascadeGainNoiseFactor n (fun _ ↦ stepExcessNoiseFactor p) (fun _ ↦ 1 + p) =
      capassoNoiseFactorProb n p := by
  by_cases hp0 : p = 0
  · subst hp0
    rw [cascadeGainNoiseFactor_def, capassoNoiseFactorProb_def, stepExcessNoiseFactor_def]
    simp
  · have hEq :
        cascadeGainNoiseFactor n (fun _ ↦ stepExcessNoiseFactor p) (fun _ ↦ 1 + p) =
          capassoNoiseFactorInhomProb n (fun _ ↦ p) := by
      rw [cascadeGainNoiseFactor_def, capassoNoiseFactorInhomProb_def, stepExcessNoiseFactor_def]
      simp only [add_sub_cancel_left]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_div]
    rw [hEq, capassoNoiseFactorInhomProb_const_eq_prob hn hp0 hp1]

end Papers.arxiv_2506_09649
