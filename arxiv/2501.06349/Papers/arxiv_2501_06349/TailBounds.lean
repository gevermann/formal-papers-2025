module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Gagnon,
   "Simple proof of robustness for Bayesian heavy-tailed linear regression models",
   arXiv:2501.06349, https://arxiv.org/abs/2501.06349.
   Original paper copyright (c) 2025 Philippe Gagnon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Probability.Moments.OrliczPsiNorm
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.GaussianTail.MillsRatio
import TauCeti.Probability.Moments.SubExponential

/-!
# Gaussian and Sub-Exponential Tail Bounds

This module formalizes the probability tail bounds used in the robustness analysis of heavy-tailed
regression and generalized linear models:

1. Upper and two-sided tail bounds for centered real Gaussian distributions with positive standard
   deviation `σ₀ > 0`, stated both directly for `gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩` and via
   `HasLaw`.
2. The weighted Bernstein inequality for linear combinations of independent centered `ψ₁`
   (sub-exponential) random variables.
3. The asymptotic exponential tail bound for linear combinations of independent, not necessarily
   centered `ψ₁` random variables (`maxCenteredPsiOneNorm` and its finite-union decay corollary).

## Main declarations

- `ProbabilityTheory.gaussianReal_zero_one_measureReal_Ioi_le`,
  `ProbabilityTheory.gaussianReal_zero_one_measureReal_Ici_le`,
  `ProbabilityTheory.gaussianReal_zero_measureReal_Ioi_le`,
  `ProbabilityTheory.gaussianReal_zero_measureReal_Ici_le`,
  `ProbabilityTheory.gaussianReal_zero_measureReal_abs_gt_le`,
  `ProbabilityTheory.gaussianReal_zero_measureReal_abs_ge_le`:
  one-sided and two-sided Gaussian upper tail bounds.
- `ProbabilityTheory.HasLaw.measureReal_gt_le_of_gaussianReal`,
  `ProbabilityTheory.HasLaw.measureReal_ge_le_of_gaussianReal`,
  `ProbabilityTheory.HasLaw.measureReal_abs_gt_le_of_gaussianReal`,
  `ProbabilityTheory.HasLaw.measureReal_abs_ge_le_of_gaussianReal`:
  random-variable forms via `HasLaw`.
- `ProbabilityTheory.weighted_bernstein_tail_of_memOrliczPsi_one`,
  `ProbabilityTheory.exists_weighted_bernstein_tail_of_memOrliczPsi_one`:
  weighted Bernstein inequality for independent centered `ψ₁` random variables.
- `ProbabilityTheory.maxCenteredPsiOneNorm`,
  `ProbabilityTheory.maxCenteredPsiOneNorm_def`,
  `ProbabilityTheory.maxCenteredPsiOneNorm_nonneg`,
  `ProbabilityTheory.psiOrliczNorm_sub_integral_le_maxCenteredPsiOneNorm`,
  `ProbabilityTheory.maxCenteredPsiOneNorm_le`,
  `ProbabilityTheory.maxCenteredPsiOneNorm_le_iff`:
  maximum centered `ψ₁` Orlicz norm of a finite family of random variables.
- `ProbabilityTheory.measureReal_abs_sum_mul_gt_half_eventually_le`,
  `ProbabilityTheory.exists_measureReal_abs_sum_mul_gt_half_eventually_le`,
  `ProbabilityTheory.exists_measureReal_iUnion_abs_sum_mul_gt_half_eventually_le`:
  asymptotic exponential tail bounds for linear combinations and finite unions of linear
  combinations of independent `ψ₁` random variables.

## Source correspondence

`Simple_proof_robustness_linear_regression.tex`
(`arXiv:2501.06349`):
- `\label{lemma:3}`: `ProbabilityTheory.gaussianReal_zero_one_measureReal_Ici_le`,
  `ProbabilityTheory.gaussianReal_zero_one_measureReal_Ioi_le`,
  `ProbabilityTheory.gaussianReal_zero_measureReal_Ici_le`,
  `ProbabilityTheory.gaussianReal_zero_measureReal_Ioi_le`,
  `ProbabilityTheory.gaussianReal_zero_measureReal_abs_gt_le`,
  `ProbabilityTheory.HasLaw.measureReal_ge_le_of_gaussianReal`,
  `ProbabilityTheory.HasLaw.measureReal_abs_gt_le_of_gaussianReal`.
- Weighted Bernstein inequality (Vershynin Theorem 2.8.2, cited in `\label{lemma:2GLM}`):
  `ProbabilityTheory.weighted_bernstein_tail_of_memOrliczPsi_one`,
  `ProbabilityTheory.exists_weighted_bernstein_tail_of_memOrliczPsi_one`.
- `\label{lemma:2GLM}`: `ProbabilityTheory.maxCenteredPsiOneNorm`,
  `ProbabilityTheory.measureReal_abs_sum_mul_gt_half_eventually_le`,
  `ProbabilityTheory.exists_measureReal_abs_sum_mul_gt_half_eventually_le`,
  `ProbabilityTheory.exists_measureReal_iUnion_abs_sum_mul_gt_half_eventually_le`.

-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory Real
open scoped NNReal ENNReal

namespace Papers.arxiv_2501_06349

/-! ### Centered Gaussian tail bounds -/

section GaussianTailBounds

/-- Standard Gaussian upper tail bound on `(z, ∞)` for `z > 0`. -/
theorem gaussianReal_zero_one_measureReal_Ioi_le {z : ℝ} (hz : 0 < z) :
    (gaussianReal 0 1).real (Set.Ioi z) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * z⁻¹ * Real.exp (-z ^ 2 / 2) := by
  have hq : z * gaussianQ z < gaussianPDFReal 0 1 z := mul_gaussianQ_lt_gaussianPDFReal z
  have hpdf : gaussianPDFReal 0 1 z =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, neg_div]
  rw [← gaussianQ_eq_measureReal_Ioi]
  have hdiv : gaussianQ z < z⁻¹ * gaussianPDFReal 0 1 z := by
    rw [inv_mul_eq_div, lt_div_iff₀ hz, mul_comm]
    exact hq
  refine hdiv.le.trans_eq ?_
  rw [hpdf]
  ring

/-- Standard Gaussian upper tail bound on `[z, ∞)` for `z > 0`. -/
theorem gaussianReal_zero_one_measureReal_Ici_le {z : ℝ} (hz : 0 < z) :
    (gaussianReal 0 1).real (Set.Ici z) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * z⁻¹ * Real.exp (-z ^ 2 / 2) := by
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  rw [← measureReal_congr (Ioi_ae_eq_Ici (μ := gaussianReal 0 1) (a := z))]
  exact gaussianReal_zero_one_measureReal_Ioi_le hz

private lemma gaussianReal_zero_map_const_mul {σ₀ : ℝ} :
    (gaussianReal 0 1).map (σ₀ * ·) = gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩ := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  rfl

private lemma preimage_const_mul_Ioi {σ₀ t : ℝ} (hσ : 0 < σ₀) :
    (σ₀ * ·) ⁻¹' Set.Ioi t = Set.Ioi (t / σ₀) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Ioi]
  exact div_lt_iff₀' hσ |>.symm

private lemma preimage_const_mul_Ici {σ₀ t : ℝ} (hσ : 0 < σ₀) :
    (σ₀ * ·) ⁻¹' Set.Ici t = Set.Ici (t / σ₀) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Ici]
  exact div_le_iff₀' hσ |>.symm

private lemma scaled_gaussian_tail_rhs {σ₀ t : ℝ} (hσ : 0 < σ₀) :
    (Real.sqrt (2 * Real.pi))⁻¹ * (t / σ₀)⁻¹ * Real.exp (-(t / σ₀) ^ 2 / 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * (σ₀ / t) * Real.exp (-t ^ 2 / (2 * σ₀ ^ 2)) := by
  rw [inv_div, div_pow, show -(t ^ 2 / σ₀ ^ 2) / 2 = -t ^ 2 / (2 * σ₀ ^ 2) by
    field_simp [hσ.ne']]

/-- Centered Gaussian upper tail bound on `(t, ∞)` for standard deviation `σ₀ > 0` and
`t > 0`. -/
theorem gaussianReal_zero_measureReal_Ioi_le {σ₀ t : ℝ} (hσ : 0 < σ₀) (ht : 0 < t) :
    (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩).real (Set.Ioi t) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (σ₀ / t) * Real.exp (-t ^ 2 / (2 * σ₀ ^ 2)) := by
  rw [← gaussianReal_zero_map_const_mul,
    map_measureReal_apply (measurable_const_mul σ₀) measurableSet_Ioi,
    preimage_const_mul_Ioi hσ, ← scaled_gaussian_tail_rhs hσ]
  exact gaussianReal_zero_one_measureReal_Ioi_le (div_pos ht hσ)

/-- Centered Gaussian upper tail bound on `[t, ∞)` for standard deviation `σ₀ > 0` and
`t > 0`. -/
theorem gaussianReal_zero_measureReal_Ici_le {σ₀ t : ℝ} (hσ : 0 < σ₀) (ht : 0 < t) :
    (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩).real (Set.Ici t) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (σ₀ / t) * Real.exp (-t ^ 2 / (2 * σ₀ ^ 2)) := by
  rw [← gaussianReal_zero_map_const_mul,
    map_measureReal_apply (measurable_const_mul σ₀) measurableSet_Ici,
    preimage_const_mul_Ici hσ, ← scaled_gaussian_tail_rhs hσ]
  exact gaussianReal_zero_one_measureReal_Ici_le (div_pos ht hσ)

/-- Two-sided centered Gaussian tail bound on `{x | t < |x|}` for standard deviation `σ₀ > 0`
and `t > 0`. -/
theorem gaussianReal_zero_measureReal_abs_gt_le {σ₀ t : ℝ} (hσ : 0 < σ₀) (ht : 0 < t) :
    (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩).real {x | t < |x|} ≤
      2 * (Real.sqrt (2 * Real.pi))⁻¹ * (σ₀ / t) * Real.exp (-t ^ 2 / (2 * σ₀ ^ 2)) := by
  have hsub : {x : ℝ | t < |x|} ⊆ Set.Ioi t ∪ (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi t := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, Set.mem_Ioi] at hx ⊢
    rcases lt_abs.mp hx with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hneg :
      (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩).real ((fun x : ℝ ↦ -x) ⁻¹' Set.Ioi t) =
        (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩).real (Set.Ioi t) := by
    rw [← map_measureReal_apply measurable_neg measurableSet_Ioi]
    simpa [neg_zero] using congrArg (fun ν : Measure ℝ ↦ ν.real (Set.Ioi t))
      (gaussianReal_map_neg (μ := 0) (v := ⟨σ₀ ^ 2, sq_nonneg σ₀⟩))
  have h1 := gaussianReal_zero_measureReal_Ioi_le hσ ht
  have := instIsProbabilityMeasureGaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
  calc
    (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩).real {x | t < |x|}
        ≤ (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩).real
            (Set.Ioi t ∪ (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi t) :=
          measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩).real (Set.Ioi t) +
          (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩).real ((fun x : ℝ ↦ -x) ⁻¹' Set.Ioi t) :=
        measureReal_union_le _ _
    _ = 2 * (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩).real (Set.Ioi t) := by
        rw [hneg, two_mul]
    _ ≤ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * (σ₀ / t) * Real.exp (-t ^ 2 / (2 * σ₀ ^ 2))) := by
        gcongr
    _ = 2 * (Real.sqrt (2 * Real.pi))⁻¹ * (σ₀ / t) * Real.exp (-t ^ 2 / (2 * σ₀ ^ 2)) := by
        ring

/-- Two-sided centered Gaussian tail bound on `{x | t ≤ |x|}` for standard deviation `σ₀ > 0`
and `t > 0`. -/
theorem gaussianReal_zero_measureReal_abs_ge_le {σ₀ t : ℝ} (hσ : 0 < σ₀) (ht : 0 < t) :
    (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩).real {x | t ≤ |x|} ≤
      2 * (Real.sqrt (2 * Real.pi))⁻¹ * (σ₀ / t) * Real.exp (-t ^ 2 / (2 * σ₀ ^ 2)) := by
  have hsub : {x : ℝ | t ≤ |x|} ⊆ Set.Ici t ∪ (fun x : ℝ ↦ -x) ⁻¹' Set.Ici t := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, Set.mem_Ici] at hx ⊢
    rcases le_abs'.mp hx with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl h
  have hneg :
      (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩).real ((fun x : ℝ ↦ -x) ⁻¹' Set.Ici t) =
        (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩).real (Set.Ici t) := by
    rw [← map_measureReal_apply measurable_neg measurableSet_Ici]
    simpa [neg_zero] using congrArg (fun ν : Measure ℝ ↦ ν.real (Set.Ici t))
      (gaussianReal_map_neg (μ := 0) (v := ⟨σ₀ ^ 2, sq_nonneg σ₀⟩))
  have h1 := gaussianReal_zero_measureReal_Ici_le hσ ht
  have := instIsProbabilityMeasureGaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
  calc
    (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩).real {x | t ≤ |x|}
        ≤ (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩).real
            (Set.Ici t ∪ (fun x : ℝ ↦ -x) ⁻¹' Set.Ici t) :=
          measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩).real (Set.Ici t) +
          (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩).real ((fun x : ℝ ↦ -x) ⁻¹' Set.Ici t) :=
        measureReal_union_le _ _
    _ = 2 * (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩).real (Set.Ici t) := by
        rw [hneg, two_mul]
    _ ≤ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * (σ₀ / t) * Real.exp (-t ^ 2 / (2 * σ₀ ^ 2))) := by
        gcongr
    _ = 2 * (Real.sqrt (2 * Real.pi))⁻¹ * (σ₀ / t) * Real.exp (-t ^ 2 / (2 * σ₀ ^ 2)) := by
        ring

/-- Upper tail bound `P {ω | t < Z ω}` for a centered Gaussian random variable `Z` with
standard deviation `σ₀ > 0` and threshold `t > 0`. -/
theorem HasLaw.measureReal_gt_le_of_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {σ₀ t : ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩) P) (hσ : 0 < σ₀) (ht : 0 < t) :
    P.real {ω | t < Z ω} ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (σ₀ / t) * Real.exp (-t ^ 2 / (2 * σ₀ ^ 2)) := by
  rw [hZ.measureReal_eq (p := fun x : ℝ ↦ t < x) measurableSet_Ioi]
  exact gaussianReal_zero_measureReal_Ioi_le hσ ht

/-- Upper tail bound `P {ω | t ≤ Z ω}` for a centered Gaussian random variable `Z` with
standard deviation `σ₀ > 0` and threshold `t > 0`. -/
theorem HasLaw.measureReal_ge_le_of_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {σ₀ t : ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩) P) (hσ : 0 < σ₀) (ht : 0 < t) :
    P.real {ω | t ≤ Z ω} ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (σ₀ / t) * Real.exp (-t ^ 2 / (2 * σ₀ ^ 2)) := by
  rw [hZ.measureReal_eq (p := fun x : ℝ ↦ t ≤ x) measurableSet_Ici]
  exact gaussianReal_zero_measureReal_Ici_le hσ ht

/-- Two-sided tail bound `P {ω | t < |Z ω|}` for a centered Gaussian random variable `Z` with
standard deviation `σ₀ > 0` and threshold `t > 0`. -/
theorem HasLaw.measureReal_abs_gt_le_of_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {σ₀ t : ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩) P) (hσ : 0 < σ₀) (ht : 0 < t) :
    P.real {ω | t < |Z ω|} ≤
      2 * (Real.sqrt (2 * Real.pi))⁻¹ * (σ₀ / t) * Real.exp (-t ^ 2 / (2 * σ₀ ^ 2)) := by
  rw [hZ.measureReal_eq (p := fun x : ℝ ↦ t < |x|)
    (measurableSet_lt measurable_const continuous_abs.measurable)]
  exact gaussianReal_zero_measureReal_abs_gt_le hσ ht

/-- Two-sided tail bound `P {ω | t ≤ |Z ω|}` for a centered Gaussian random variable `Z` with
standard deviation `σ₀ > 0` and threshold `t > 0`. -/
theorem HasLaw.measureReal_abs_ge_le_of_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {σ₀ t : ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩) P) (hσ : 0 < σ₀) (ht : 0 < t) :
    P.real {ω | t ≤ |Z ω|} ≤
      2 * (Real.sqrt (2 * Real.pi))⁻¹ * (σ₀ / t) * Real.exp (-t ^ 2 / (2 * σ₀ ^ 2)) := by
  rw [hZ.measureReal_eq (p := fun x : ℝ ↦ t ≤ |x|)
    (measurableSet_le measurable_const continuous_abs.measurable)]
  exact gaussianReal_zero_measureReal_abs_ge_le hσ ht

end GaussianTailBounds

/-! ### Weighted Bernstein inequality for independent centered `ψ₁` random variables -/

section WeightedBernstein

private lemma exp_sub_one_sub_le_sq_exp_abs (u : ℝ) :
    Real.exp u - 1 - u ≤ u ^ 2 * Real.exp |u| := by
  by_cases h1 : |u| ≤ 1
  · have h := abs_le.mp (Real.exp_bound (x := u) h1 (n := 2) (by norm_num))
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at h
    rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial_succ], sq_abs] at h
    nlinarith [Real.one_le_exp (abs_nonneg u), sq_nonneg u]
  · push Not at h1
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu] at h1 ⊢
      linarith [le_mul_of_one_le_left (Real.exp_nonneg u) (by nlinarith : 1 ≤ u ^ 2)]
    · rw [abs_of_nonpos hu] at h1 ⊢
      nlinarith [Real.exp_le_one_iff.mpr hu, Real.one_le_exp (neg_nonneg.mpr hu)]

private lemma hasSubexponentialMGF_of_memOrliczPsi_one_le {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEStronglyMeasurable X P) (hmem : MemOrliczPsi 1 X P) (hmean : P[X] = 0)
    {K : ℝ} (hK : 0 < K) (hle : psiOrliczNorm 1 X P ≤ K) :
    TauCeti.Probability.HasSubexponentialMGF X (4 * K) P := by
  have hintX : Integrable X P := hmem.integrable zero_lt_one hX
  set kNN : ℝ≥0 := ⟨K, hK.le⟩
  have hkNN : 0 < kNN := NNReal.coe_pos.mp hK
  have heOrl : eOrliczPsiNorm 1 X P ≤ (kNN : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal (memOrliczPsi_iff.mp hmem), ← psiOrliczNorm_def,
      ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hle
  have hmod : ∫⁻ ω, ENNReal.ofReal (psiOrlicz 1 (|X ω| / K)) ∂P ≤ 1 :=
    (eOrliczPsiNorm_le_coe_iff zero_lt_one hX hkNN).mp heOrl
  have hexp_le2 : ∫⁻ ω, ENNReal.ofReal (Real.exp (|X ω| / K)) ∂P ≤ 2 := by
    simp_rw [show ∀ ω, ENNReal.ofReal (Real.exp (|X ω| / K)) =
        ENNReal.ofReal (psiOrlicz 1 (|X ω| / K)) + 1 from fun ω ↦ by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (psiOrlicz_nonneg 1 (by positivity))
        zero_le_one, psiOrlicz_def, Real.rpow_one, sub_add_cancel]]
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    exact (add_le_add_left hmod 1).trans_eq one_add_one_eq_two
  have hint_exp_abs : Integrable (fun ω ↦ Real.exp (|X ω| / K)) P :=
    ⟨Real.continuous_exp.comp_aestronglyMeasurable
        ((continuous_id.div_const K).comp_aestronglyMeasurable hX.norm),
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mpr
        (hexp_le2.trans_lt ENNReal.ofNat_lt_top)⟩
  have hint_bound : ∫ ω, Real.exp (|X ω| / K) ∂P ≤ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      hint_exp_abs.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_two (by simpa using hexp_le2)
  have hint_exp_t : ∀ r : ℝ, |r| ≤ (4 * K)⁻¹ → Integrable (fun ω ↦ Real.exp (r * X ω)) P :=
    fun r hr ↦ hint_exp_abs.mono' (Real.continuous_exp.comp_aestronglyMeasurable (hX.const_mul r))
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans <| by
          rw [abs_mul, ← inv_mul_eq_div]
          exact mul_le_mul_of_nonneg_right (hr.trans (inv_anti₀ hK (by linarith))) (abs_nonneg _)))
  refine ⟨by positivity, hintX, fun r hr ↦ by simpa [hmean] using hint_exp_t r hr, fun r hr ↦ ?_⟩
  simp only [hmean, sub_zero]
  rw [mgf]
  have hquarter : |r| * K ≤ 1 / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hr hK.le
    rwa [show (4 * K)⁻¹ * K = 1 / 4 by field_simp [hK.ne']] at hmul
  have hpt_bound : ∀ ω, Real.exp (r * X ω) ≤
      1 + r * X ω + (4 * K) ^ 2 * r ^ 2 / 2 * Real.exp (|X ω| / K) := fun ω ↦ by
    set y : ℝ := |X ω| / K
    have hsq_exp : y ^ 2 ≤ 8 * Real.exp (y / 2) := by
      have h3 := Real.pow_div_factorial_le_exp (y / 2) (by positivity) 2
      rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial_succ]] at h3
      linarith
    have habs : |r * X ω| ≤ y / 2 := by
      rw [abs_mul, show |r| * |X ω| = (|r| * K) * y by dsimp [y]; field_simp [hK.ne']]
      nlinarith [div_nonneg (abs_nonneg (X ω)) hK.le]
    have h2 : (r * X ω) ^ 2 * Real.exp |r * X ω| ≤ (4 * K) ^ 2 * r ^ 2 / 2 * Real.exp y := by
      rw [show (r * X ω) ^ 2 = r ^ 2 * K ^ 2 * y ^ 2 by
        dsimp [y]; rw [div_pow, sq_abs]; field_simp [hK.ne']]
      calc
        r ^ 2 * K ^ 2 * y ^ 2 * Real.exp |r * X ω|
            ≤ r ^ 2 * K ^ 2 * (8 * Real.exp (y / 2)) * Real.exp |r * X ω| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsq_exp (by positivity)) (Real.exp_nonneg _)
        _ = (4 * K) ^ 2 * r ^ 2 / 2 * Real.exp (y / 2 + |r * X ω|) := by
            rw [Real.exp_add]; ring
        _ ≤ (4 * K) ^ 2 * r ^ 2 / 2 * Real.exp y :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    linarith [exp_sub_one_sub_le_sq_exp_abs (r * X ω)]
  have hint_1r : Integrable (fun ω ↦ 1 + r * X ω) P :=
    (integrable_const (1 : ℝ)).add (hintX.const_mul r)
  have hrhs_eval : ∫ ω, ((1 + r * X ω) + (4 * K) ^ 2 * r ^ 2 / 2 * Real.exp (|X ω| / K)) ∂P ≤
      1 + (4 * K) ^ 2 * r ^ 2 := by
    rw [integral_add hint_1r (hint_exp_abs.const_mul _),
      integral_add (integrable_const (1 : ℝ)) (hintX.const_mul r), integral_const, probReal_univ,
      one_smul, integral_const_mul, hmean, mul_zero, add_zero, integral_const_mul]
    linarith [mul_le_mul_of_nonneg_left hint_bound (by positivity : 0 ≤ (4 * K) ^ 2 * r ^ 2 / 2)]
  exact ((integral_mono (hint_exp_t r hr) (hint_1r.add (hint_exp_abs.const_mul _)) hpt_bound).trans
    hrhs_eval).trans (by linarith [Real.add_one_le_exp ((4 * K) ^ 2 * r ^ 2)])

private lemma weighted_bernstein_upper_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} {X : Fin p → Ω → ℝ} {K : ℝ}
    (hK : 0 < K) (hindep : iIndepFun X P) (hXm : ∀ j, AEStronglyMeasurable (X j) P)
    (hX_sub : ∀ j, TauCeti.Probability.HasSubexponentialMGF (X j) (4 * K) P)
    (hmean : ∀ j, P[X j] = 0) {a : Fin p → ℝ} (ha : a ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ∑ j, a j * X j ω} ≤
      Real.exp (-(1 / 64 : ℝ) * min (t ^ 2 / (K ^ 2 * ∑ j, a j ^ 2)) (t / (K * ‖a‖))) := by
  set V : ℝ := ∑ j : Fin p, a j ^ 2
  have hV_pos : 0 < V := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp ha
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) (Finset.mem_univ j₀))
  have hnorm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set r : ℝ := min (t / (32 * K ^ 2 * V)) (1 / (4 * K * ‖a‖))
  have hr_nonneg : 0 ≤ r := le_min (by positivity) (by positivity)
  have hr_abs : |r| ≤ (4 * K * ‖a‖)⁻¹ := by
    rw [abs_of_nonneg hr_nonneg]
    exact (min_le_right _ _).trans_eq (one_div _)
  have hr_coord : ∀ j : Fin p, |r * a j| ≤ (4 * K)⁻¹ := fun j ↦ by
    have haj : |a j| ≤ ‖a‖ := Real.norm_eq_abs _ ▸ norm_le_pi_norm a j
    calc
      |r * a j| = |r| * |a j| := abs_mul r (a j)
      _ ≤ (4 * K * ‖a‖)⁻¹ * ‖a‖ := mul_le_mul hr_abs haj (abs_nonneg _) (by positivity)
      _ = (4 * K)⁻¹ := by field_simp [hK.ne', hnorm_pos.ne']
  set Y : Fin p → Ω → ℝ := fun j ω ↦ a j * X j ω
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun j y ↦ a j * y) (fun j ↦ measurable_const_mul (a j))
  have hY_aem : ∀ j, AEMeasurable (Y j) P := fun j ↦ (hXm j).aemeasurable.const_mul (a j)
  have hY_int : ∀ j, Integrable (fun ω ↦ Real.exp (r * Y j ω)) P := fun j ↦ by
    simpa [Y, mul_assoc, hmean j] using
      (hX_sub j).integrable_exp_mul_centered (r * a j) (hr_coord j)
  have hsum_int : Integrable (fun ω ↦ Real.exp (r * ∑ j : Fin p, Y j ω)) P :=
    hY_indep.integrable_exp_mul_sum_of_aemeasurable (fun j _ ↦ hY_aem j) (fun j _ ↦ hY_int j)
  have hY_mgf : ∀ j : Fin p, mgf (Y j) P r ≤ Real.exp (16 * K ^ 2 * a j ^ 2 * r ^ 2) :=
    fun j ↦ by
      have h1 : mgf (Y j) P r = mgf (X j) P (r * a j) := by
        simp only [mgf, Y, mul_assoc]
      have h2 := (hX_sub j).centered_mgf_le (r * a j) (hr_coord j)
      simp only [hmean j, sub_zero] at h2
      rw [h1]
      refine h2.trans_eq ?_
      congr 1
      ring
  have hsum_mgf : mgf (fun ω ↦ ∑ j : Fin p, Y j ω) P r ≤
      Real.exp (16 * K ^ 2 * V * r ^ 2) := by
    rw [hY_indep.mgf_sum_of_aemeasurable (fun j _ ↦ hY_aem j)]
    calc
      ∏ j : Fin p, mgf (Y j) P r
          ≤ ∏ j : Fin p, Real.exp (16 * K ^ 2 * a j ^ 2 * r ^ 2) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) (fun j _ ↦ hY_mgf j)
      _ = Real.exp (∑ j : Fin p, 16 * K ^ 2 * a j ^ 2 * r ^ 2) := (Real.exp_sum _ _).symm
      _ = Real.exp (16 * K ^ 2 * V * r ^ 2) := by
          congr 1
          dsimp only [V]
          rw [Finset.mul_sum, Finset.sum_mul]
  have hquad : 16 * K ^ 2 * V * r ^ 2 ≤ r * t / 2 := by
    have hr1 : r ≤ t / (32 * K ^ 2 * V) := min_le_left _ _
    have hmul : 16 * K ^ 2 * V * r ≤ t / 2 := by
      have h := mul_le_mul_of_nonneg_left hr1 (by positivity : 0 ≤ 16 * K ^ 2 * V)
      refine h.trans_eq ?_
      field_simp [hK.ne', hV_pos.ne']
      ring
    nlinarith [mul_le_mul_of_nonneg_right hmul hr_nonneg]
  have hr_half : (1 / 64 : ℝ) * min (t ^ 2 / (K ^ 2 * V)) (t / (K * ‖a‖)) ≤ r * t / 2 := by
    have hr_le_min : (1 / 32 : ℝ) * min (t / (K ^ 2 * V)) (1 / (K * ‖a‖)) ≤ r := by
      refine le_min ?_ ?_
      · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans_eq (by ring)
      · have := mul_le_mul_of_nonneg_left (min_le_right (t / (K ^ 2 * V)) (1 / (K * ‖a‖)))
          (by norm_num : (0 : ℝ) ≤ 1 / 32)
        refine this.trans ?_
        rw [show (1 / 32 : ℝ) * (1 / (K * ‖a‖)) = 1 / (32 * K * ‖a‖) by ring]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by nlinarith [mul_pos hK hnorm_pos])
    have hmin_mul : min (t ^ 2 / (K ^ 2 * V)) (t / (K * ‖a‖)) =
        t * min (t / (K ^ 2 * V)) (1 / (K * ‖a‖)) := by
      rw [mul_min_of_nonneg _ _ ht, show t * (t / (K ^ 2 * V)) = t ^ 2 / (K ^ 2 * V) by ring,
        show t * (1 / (K * ‖a‖)) = t / (K * ‖a‖) by ring]
    rw [hmin_mul]
    nlinarith [mul_le_mul_of_nonneg_right hr_le_min ht]
  calc
    P.real {ω | t ≤ ∑ j, a j * X j ω}
        ≤ Real.exp (-r * t) * mgf (fun ω ↦ ∑ j, Y j ω) P r :=
          measure_ge_le_exp_mul_mgf t hr_nonneg hsum_int
    _ ≤ Real.exp (-r * t) * Real.exp (16 * K ^ 2 * V * r ^ 2) := by gcongr
    _ = Real.exp (-r * t + 16 * K ^ 2 * V * r ^ 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(1 / 64 : ℝ) * min (t ^ 2 / (K ^ 2 * V)) (t / (K * ‖a‖))) := by
        apply Real.exp_le_exp.mpr
        linarith

/-- **Weighted Bernstein inequality for independent centered `ψ₁` random variables** (with
explicit constant `1 / 64`): for any probability space `(Ω, P)`, `p : ℕ`, independent centered
`X : Fin p → Ω → ℝ` in `L^{ψ₁}(P)` with `‖X j‖_{ψ₁} ≤ K` (`K > 0`), any nonzero weight vector
`a : Fin p → ℝ`, and any `t ≥ 0`,
`P.real {ω | t ≤ |∑ j, a j * X j ω|} ≤
  2 * Real.exp (-(1 / 64 : ℝ) * min (t ^ 2 / (K ^ 2 * ∑ j, a j ^ 2)) (t / (K * ‖a‖)))`. -/
theorem weighted_bernstein_tail_of_memOrliczPsi_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} {X : Fin p → Ω → ℝ} {K : ℝ}
    (hK : 0 < K) (hindep : iIndepFun X P) (hXm : ∀ j, AEStronglyMeasurable (X j) P)
    (hmem : ∀ j, MemOrliczPsi 1 (X j) P) (hmean : ∀ j, P[X j] = 0)
    (hle : ∀ j, psiOrliczNorm 1 (X j) P ≤ K) {a : Fin p → ℝ} (ha : a ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ j, a j * X j ω|} ≤
      2 * Real.exp (-(1 / 64 : ℝ) * min (t ^ 2 / (K ^ 2 * ∑ j, a j ^ 2)) (t / (K * ‖a‖))) := by
  have hX_sub : ∀ j, TauCeti.Probability.HasSubexponentialMGF (X j) (4 * K) P :=
    fun j ↦ hasSubexponentialMGF_of_memOrliczPsi_one_le (hXm j) (hmem j) (hmean j) hK (hle j)
  have hup := weighted_bernstein_upper_tail hK hindep hXm hX_sub hmean ha ht
  have hneg_a : -a ≠ 0 := neg_ne_zero.mpr ha
  have hlow_raw := weighted_bernstein_upper_tail hK hindep hXm hX_sub hmean hneg_a ht
  have hneg_sum (ω : Ω) : ∑ j : Fin p, (-a) j * X j ω = -∑ j : Fin p, a j * X j ω := by
    simp [Finset.sum_neg_distrib]
  have hneg_sq : ∑ j : Fin p, (-a) j ^ 2 = ∑ j : Fin p, a j ^ 2 := by
    simp
  have hneg_norm : ‖-a‖ = ‖a‖ := norm_neg a
  have hlow : P.real {ω | t ≤ -∑ j, a j * X j ω} ≤
      Real.exp (-(1 / 64 : ℝ) * min (t ^ 2 / (K ^ 2 * ∑ j, a j ^ 2)) (t / (K * ‖a‖))) := by
    simpa [hneg_sum, hneg_sq, hneg_norm] using hlow_raw
  have hsub : {ω | t ≤ |∑ j, a j * X j ω|} ⊆
      {ω | t ≤ ∑ j, a j * X j ω} ∪ {ω | t ≤ -∑ j, a j * X j ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs'.mp hω with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl h
  calc
    P.real {ω | t ≤ |∑ j, a j * X j ω|}
        ≤ P.real ({ω | t ≤ ∑ j, a j * X j ω} ∪ {ω | t ≤ -∑ j, a j * X j ω}) :=
          measureReal_mono hsub
    _ ≤ P.real {ω | t ≤ ∑ j, a j * X j ω} + P.real {ω | t ≤ -∑ j, a j * X j ω} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(1 / 64 : ℝ) * min (t ^ 2 / (K ^ 2 * ∑ j, a j ^ 2)) (t / (K * ‖a‖))) := by
        linarith

/-- **Weighted Bernstein inequality for independent centered `ψ₁` random variables**:
there exists an absolute constant `c₁ > 0` such that for any probability space `(Ω, P)`, `p : ℕ`,
independent centered `X : Fin p → Ω → ℝ` in `L^{ψ₁}(P)` with `‖X j‖_{ψ₁} ≤ K` (`K > 0`), any
nonzero vector `a : Fin p → ℝ`, and any `t ≥ 0`,
`P.real {ω | t ≤ |∑ j, a j * X j ω|} ≤
  2 * Real.exp (-c₁ * min (t ^ 2 / (K ^ 2 * ∑ j, a j ^ 2)) (t / (K * ‖a‖)))`. -/
theorem exists_weighted_bernstein_tail_of_memOrliczPsi_one :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {p : ℕ} {X : Fin p → Ω → ℝ} {K : ℝ}, 0 < K → iIndepFun X P →
        (∀ j, AEStronglyMeasurable (X j) P) → (∀ j, MemOrliczPsi 1 (X j) P) →
        (∀ j, P[X j] = 0) → (∀ j, psiOrliczNorm 1 (X j) P ≤ K) →
        ∀ (a : Fin p → ℝ), a ≠ 0 → ∀ (t : ℝ), 0 ≤ t →
          P.real {ω | t ≤ |∑ j, a j * X j ω|} ≤
            2 * Real.exp (-c₁ * min (t ^ 2 / (K ^ 2 * ∑ j, a j ^ 2)) (t / (K * ‖a‖))) :=
  ⟨1 / 64, by norm_num, fun hK hindep hXm hmem hmean hle _ ha _ ht ↦
    weighted_bernstein_tail_of_memOrliczPsi_one hK hindep hXm hmem hmean hle ha ht⟩

end WeightedBernstein

/-! ### Asymptotic exponential tail bounds for uncentered `ψ₁` linear combinations -/

section UncenteredPsiOneTail

/-- Maximum centered `ψ₁` Orlicz norm `max_j ‖β j - P[β j]‖_{ψ₁}` of a finite family of real
random variables `β : Fin p → Ω → ℝ` under measure `P`. -/
def maxCenteredPsiOneNorm {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (β : Fin p → Ω → ℝ) (P : Measure Ω) : ℝ :=
  (Finset.univ.sup fun j : Fin p ↦
    (⟨psiOrliczNorm 1 (fun ω ↦ β j ω - P[β j]) P, psiOrliczNorm_nonneg _ _ _⟩ : ℝ≥0) : ℝ≥0)

/-- Definitional expansion of `ProbabilityTheory.maxCenteredPsiOneNorm`. -/
theorem maxCenteredPsiOneNorm_def {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (β : Fin p → Ω → ℝ) (P : Measure Ω) :
    maxCenteredPsiOneNorm β P =
      (Finset.univ.sup fun j : Fin p ↦
        (⟨psiOrliczNorm 1 (fun ω ↦ β j ω - P[β j]) P, psiOrliczNorm_nonneg _ _ _⟩ : ℝ≥0) : ℝ≥0) :=
  by rfl

/-- Nonnegativity of `ProbabilityTheory.maxCenteredPsiOneNorm`. -/
theorem maxCenteredPsiOneNorm_nonneg {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (β : Fin p → Ω → ℝ) (P : Measure Ω) :
    0 ≤ maxCenteredPsiOneNorm β P :=
  NNReal.coe_nonneg _

/-- Each coordinate's centered `ψ₁` norm is bounded above by `maxCenteredPsiOneNorm`. -/
theorem psiOrliczNorm_sub_integral_le_maxCenteredPsiOneNorm {Ω : Type*} [MeasurableSpace Ω]
    {p : ℕ} (β : Fin p → Ω → ℝ) (P : Measure Ω) (j : Fin p) :
    psiOrliczNorm 1 (fun ω ↦ β j ω - P[β j]) P ≤ maxCenteredPsiOneNorm β P := by
  let f : Fin p → ℝ≥0 := fun k ↦
    ⟨psiOrliczNorm 1 (fun ω ↦ β k ω - P[β k]) P, psiOrliczNorm_nonneg _ _ _⟩
  rw [maxCenteredPsiOneNorm_def]
  change (f j : ℝ) ≤ (Finset.univ.sup f : ℝ≥0)
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ j))

/-- Upper bound criterion for `ProbabilityTheory.maxCenteredPsiOneNorm`. -/
theorem maxCenteredPsiOneNorm_le {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {β : Fin p → Ω → ℝ} {P : Measure Ω} {K : ℝ} (hK : 0 ≤ K)
    (hle : ∀ j, psiOrliczNorm 1 (fun ω ↦ β j ω - P[β j]) P ≤ K) :
    maxCenteredPsiOneNorm β P ≤ K := by
  rw [maxCenteredPsiOneNorm_def, ← NNReal.coe_mk K hK, NNReal.coe_le_coe]
  exact Finset.sup_le fun j _ ↦ hle j

/-- Characterization of `maxCenteredPsiOneNorm β P ≤ K` for `K ≥ 0`. -/
@[simp, grind =]
theorem maxCenteredPsiOneNorm_le_iff {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {β : Fin p → Ω → ℝ} {P : Measure Ω} {K : ℝ} (hK : 0 ≤ K) :
    maxCenteredPsiOneNorm β P ≤ K ↔
      ∀ j, psiOrliczNorm 1 (fun ω ↦ β j ω - P[β j]) P ≤ K :=
  ⟨fun h j ↦ (psiOrliczNorm_sub_integral_le_maxCenteredPsiOneNorm β P j).trans h,
    maxCenteredPsiOneNorm_le hK⟩

private lemma measureReal_abs_sum_mul_gt_half_eventually_le_of_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} {β : Fin p → Ω → ℝ}
    (hindep : iIndepFun β P) (hβm : ∀ j, AEStronglyMeasurable (β j) P)
    (hmem : ∀ j, MemOrliczPsi 1 (β j) P) {K : ℝ} (hK : 0 < K)
    (hle : maxCenteredPsiOneNorm β P ≤ K) {x : Fin p → ℝ} (hx : x ≠ 0) :
    ∀ᶠ ω in Filter.atTop,
      P.real {u | ω / 2 < |∑ j, x j * β j u|} ≤
        2 * Real.exp (-(1 / 64 : ℝ) * (ω / 2 - |∑ j, x j * P[β j]|) / (K * ‖x‖)) := by
  let c : Fin p → ℝ := fun j ↦ P[β j]
  set X : Fin p → Ω → ℝ := fun j u ↦ β j u - c j
  have hX_indep : iIndepFun X P :=
    hindep.comp (fun j y ↦ y - c j) (fun j ↦ measurable_id.sub measurable_const)
  have hXm : ∀ j, AEStronglyMeasurable (X j) P :=
    fun j ↦ (hβm j).sub aestronglyMeasurable_const
  have hβ_int : ∀ j, Integrable (β j) P :=
    fun j ↦ (hmem j).integrable zero_lt_one (hβm j)
  have hX_mem : ∀ j, MemOrliczPsi 1 (X j) P := fun j ↦ by
    have hconst : MemOrliczPsi 1 (fun _ : Ω ↦ -c j) P := by
      rw [memOrliczPsi_iff, eOrliczPsiNorm_const zero_lt_one]
      exact ENNReal.ofReal_ne_top
    have hadd := eOrliczPsiNorm_add_le zero_lt_one le_rfl (hβm j)
      (aestronglyMeasurable_const (b := -c j))
    rw [show (β j + fun _ : Ω ↦ -c j) = X j from funext fun u ↦ (sub_eq_add_neg _ _).symm]
      at hadd
    refine memOrliczPsi_iff_lt_top.mpr (lt_of_le_of_lt hadd ?_)
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨memOrliczPsi_iff_lt_top.mp (hmem j),
        memOrliczPsi_iff_lt_top.mp hconst⟩)
  have hX_mean : ∀ j, P[X j] = 0 := fun j ↦ by
    rw [integral_sub (hβ_int j) (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self (c j)
  have hX_norm : ∀ j, psiOrliczNorm 1 (X j) P ≤ K :=
    fun j ↦ (psiOrliczNorm_sub_integral_le_maxCenteredPsiOneNorm β P j).trans hle
  set μ : ℝ := ∑ j : Fin p, x j * c j
  set V : ℝ := ∑ j : Fin p, x j ^ 2
  have hV_pos : 0 < V := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ j₀))
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine eventually_atTop.mpr ⟨2 * (|μ| + K * V / ‖x‖), fun ω hω ↦ ?_⟩
  set t : ℝ := ω / 2 - |μ|
  have ht_lb : K * V / ‖x‖ ≤ t := by
    dsimp only [t]
    linarith
  have ht_nonneg : 0 ≤ t := (by positivity : 0 ≤ K * V / ‖x‖).trans ht_lb
  have hsub : {u | ω / 2 < |∑ j, x j * β j u|} ⊆ {u | t ≤ |∑ j, x j * X j u|} := fun u hu ↦ by
    simp only [Set.mem_ofPred_eq] at hu ⊢
    have hsplit : ∑ j : Fin p, x j * β j u = (∑ j : Fin p, x j * X j u) + μ := by
      have hXeq : ∑ j : Fin p, x j * X j u = (∑ j : Fin p, x j * β j u) - μ := by
        simp_rw [X, mul_sub, Finset.sum_sub_distrib]
        rfl
      linarith
    have htri : |∑ j : Fin p, x j * β j u| ≤ |∑ j : Fin p, x j * X j u| + |μ| := by
      rw [hsplit]
      exact abs_add_le _ _
    dsimp only [t]
    linarith
  have hbern := weighted_bernstein_tail_of_memOrliczPsi_one
    hK hX_indep hXm hX_mem hX_mean hX_norm hx ht_nonneg
  have hmin : min (t ^ 2 / (K ^ 2 * V)) (t / (K * ‖x‖)) = t / (K * ‖x‖) := by
    refine min_eq_right ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
    have hKV : K * V ≤ t * ‖x‖ := (div_le_iff₀ hnorm_pos).mp ht_lb
    have hmul := mul_le_mul_of_nonneg_left hKV (mul_nonneg ht_nonneg hK.le)
    calc
      t * (K ^ 2 * V) = (t * K) * (K * V) := by ring
      _ ≤ (t * K) * (t * ‖x‖) := hmul
      _ = t ^ 2 * (K * ‖x‖) := by ring
  calc
    P.real {u | ω / 2 < |∑ j, x j * β j u|}
        ≤ P.real {u | t ≤ |∑ j, x j * X j u|} := measureReal_mono hsub
    _ ≤ 2 * Real.exp (-(1 / 64 : ℝ) * min (t ^ 2 / (K ^ 2 * V)) (t / (K * ‖x‖))) := hbern
    _ = 2 * Real.exp (-(1 / 64 : ℝ) * (ω / 2 - |μ|) / (K * ‖x‖)) := by
        rw [hmin]
        congr 2
        dsimp only [t]
        ring

/-- Asymptotic exponential tail bound (with explicit constant `1 / 64`) for a linear combination
`∑ j, x j * β j` (`x ≠ 0`) of independent `ψ₁` random variables. -/
theorem measureReal_abs_sum_mul_gt_half_eventually_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} {β : Fin p → Ω → ℝ}
    (hindep : iIndepFun β P) (hβm : ∀ j, AEStronglyMeasurable (β j) P)
    (hmem : ∀ j, MemOrliczPsi 1 (β j) P) (hK : 0 < maxCenteredPsiOneNorm β P)
    {x : Fin p → ℝ} (hx : x ≠ 0) :
    ∀ᶠ ω in Filter.atTop,
      P.real {u | ω / 2 < |∑ j, x j * β j u|} ≤
        2 * Real.exp (-(1 / 64 : ℝ) * (ω / 2 - |∑ j, x j * P[β j]|) /
          (maxCenteredPsiOneNorm β P * ‖x‖)) :=
  measureReal_abs_sum_mul_gt_half_eventually_le_of_le hindep hβm hmem hK le_rfl hx

/-- Asymptotic exponential tail bound for a linear combination `∑ j, x j * β j` (`x ≠ 0`) of
independent `ψ₁` random variables, with an absolute constant `c₁ > 0`. -/
theorem exists_measureReal_abs_sum_mul_gt_half_eventually_le :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {p : ℕ} {β : Fin p → Ω → ℝ}, iIndepFun β P →
        (∀ j, AEStronglyMeasurable (β j) P) → (∀ j, MemOrliczPsi 1 (β j) P) →
        0 < maxCenteredPsiOneNorm β P → ∀ (x : Fin p → ℝ), x ≠ 0 →
          ∀ᶠ ω in Filter.atTop,
            P.real {u | ω / 2 < |∑ j, x j * β j u|} ≤
              2 * Real.exp (-c₁ * (ω / 2 - |∑ j, x j * P[β j]|) /
                (maxCenteredPsiOneNorm β P * ‖x‖)) :=
  ⟨1 / 64, by norm_num, fun hindep hβm hmem hK _ hx ↦
    measureReal_abs_sum_mul_gt_half_eventually_le hindep hβm hmem hK hx⟩

/-- Exponential-decay tail corollary for finite unions of linear combinations of independent `ψ₁`
random variables, handling zero vectors `x i = 0` and degenerate `maxCenteredPsiOneNorm β P = 0`
uniformly. -/
theorem exists_measureReal_iUnion_abs_sum_mul_gt_half_eventually_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n p : ℕ} {β : Fin p → Ω → ℝ} (hindep : iIndepFun β P)
    (hβm : ∀ j, AEStronglyMeasurable (β j) P) (hmem : ∀ j, MemOrliczPsi 1 (β j) P)
    (x : Fin n → Fin p → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ ω in Filter.atTop,
        P.real (⋃ i : Fin n, {u | ω / 2 < |∑ j, x i j * β j u|}) ≤
          C * Real.exp (-c * ω) := by
  classical
  set S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)
  by_cases hS : S.Nonempty
  · set K : ℝ := max (maxCenteredPsiOneNorm β P) 1
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hK_le : maxCenteredPsiOneNorm β P ≤ K := le_max_left _ _
    let cOf : Fin n → ℝ := fun i ↦ (1 / 128 : ℝ) / (K * ‖x i‖)
    let COf : Fin n → ℝ :=
      fun i ↦ 2 * Real.exp ((1 / 64 : ℝ) * |∑ j, x i j * P[β j]| / (K * ‖x i‖))
    have hcOf_pos : ∀ i ∈ S, 0 < cOf i := fun i hi ↦ by
      have hxi : x i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hnx : 0 < ‖x i‖ := norm_pos_iff.mpr hxi
      dsimp only [cOf]
      positivity
    have hCOf_pos : ∀ i : Fin n, 0 < COf i := fun i ↦ by
      dsimp only [COf]
      positivity
    set c : ℝ := S.inf' hS cOf
    set C : ℝ := ∑ i ∈ S, COf i
    have hc_pos : 0 < c := (Finset.lt_inf'_iff hS).mpr hcOf_pos
    have hC_pos : 0 < C := Finset.sum_pos (fun i _ ↦ hCOf_pos i) hS
    have hev_all : ∀ᶠ ω in Filter.atTop,
        ∀ i ∈ S, P.real {u | ω / 2 < |∑ j, x i j * β j u|} ≤
          COf i * Real.exp (-cOf i * ω) := by
      refine (Filter.eventually_all_finset S).mpr fun i hi ↦ ?_
      have hxi : x i ≠ 0 := (Finset.mem_filter.mp hi).2
      refine (measureReal_abs_sum_mul_gt_half_eventually_le_of_le
        hindep hβm hmem hK_pos hK_le hxi).mono fun ω hω ↦ ?_
      refine hω.trans_eq ?_
      dsimp only [COf, cOf]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    refine ⟨C, hC_pos, c, hc_pos, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_all] with ω hω_pos hω_S
    have hzero : ∀ i : Fin n, i ∉ S →
        P.real {u | ω / 2 < |∑ j, x i j * β j u|} = 0 := fun i hi ↦ by
      have hxi : x i = 0 := by
        simpa [S] using hi
      have hempty : {u | ω / 2 < |∑ j, x i j * β j u|} = ∅ := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        simp only [hxi, Pi.zero_apply, zero_mul, Finset.sum_const_zero, abs_zero]
        linarith
      rw [hempty, measureReal_empty]
    have hsum_eq : ∑ i : Fin n, P.real {u | ω / 2 < |∑ j, x i j * β j u|} =
        ∑ i ∈ S, P.real {u | ω / 2 < |∑ j, x i j * β j u|} := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ x i ≠ 0)]
      have hnot : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬x i ≠ 0),
          P.real {u | ω / 2 < |∑ j, x i j * β j u|} = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hzero i (by simpa [S] using (Finset.mem_filter.mp hi).2)
      rw [hnot, add_zero]
    calc
      P.real (⋃ i : Fin n, {u | ω / 2 < |∑ j, x i j * β j u|})
          ≤ ∑ i : Fin n, P.real {u | ω / 2 < |∑ j, x i j * β j u|} :=
            measureReal_iUnion_fintype_le _
      _ = ∑ i ∈ S, P.real {u | ω / 2 < |∑ j, x i j * β j u|} := hsum_eq
      _ ≤ ∑ i ∈ S, COf i * Real.exp (-cOf i * ω) := Finset.sum_le_sum hω_S
      _ ≤ ∑ i ∈ S, COf i * Real.exp (-c * ω) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hci : c ≤ cOf i := Finset.inf'_le cOf hi
          have hexp : Real.exp (-cOf i * ω) ≤ Real.exp (-c * ω) :=
            Real.exp_le_exp.mpr (by nlinarith)
          exact mul_le_mul_of_nonneg_left hexp (hCOf_pos i).le
      _ = C * Real.exp (-c * ω) := by rw [← Finset.sum_mul]
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω_pos
    have hnull : ∀ i : Fin n, {u | ω / 2 < |∑ j, x i j * β j u|} = ∅ := fun i ↦ by
      have hxi : x i = 0 := by
        by_contra hne
        exact hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      simp only [hxi, Pi.zero_apply, zero_mul, Finset.sum_const_zero, abs_zero]
      linarith
    have hempty : (⋃ i : Fin n, {u | ω / 2 < |∑ j, x i j * β j u|}) = ∅ := by
      simp [hnull]
    rw [hempty, measureReal_empty]
    positivity

end UncenteredPsiOneTail

end Papers.arxiv_2501_06349

end
