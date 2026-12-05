module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeparnab Chakrabarty, Xi Chen,
   Simeon Ristic, C. Seshadhri, and Erik Waingarten, "Monotonicity Testing of High-Dimensional
   Distributions with Subcube Conditioning", arXiv:2502.16355 (v1),
   https://arxiv.org/abs/2502.16355v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16355.QueryTree
public import Papers.arxiv_2502_16355.GaussianIndistinguishability

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Gaussian Sign Pushforward and Gaussian-to-Subcube Reduction

Coordinatewise Gaussian sign pushforward, Gaussian anti-concentration bias bounds, and the
Gaussian-to-subcube sample indistinguishability bridge for Chakrabarty, Chen, Ristic, Seshadhri,
and Waingarten (*Monotonicity Testing of High-Dimensional Distributions with Subcube
Conditioning*, `arXiv:2502.16355v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_16355.gaussianSign1`, `Papers.arxiv_2502_16355.gaussianSign`,
  `Papers.arxiv_2502_16355.signBias`, `Papers.arxiv_2502_16355.gaussAntiConcConst`,
  `Papers.arxiv_2502_16355.gaussAntiConcConst_mul_le_signBias`,
  `Papers.arxiv_2502_16355.signBias_le_self`, `Papers.arxiv_2502_16355.toMeasure_prodPMF`,
  `Papers.arxiv_2502_16355.map_gaussianSign1_gaussianReal`,
  `Papers.arxiv_2502_16355.map_gaussianSign_stdGaussian`,
  `Papers.arxiv_2502_16355.map_gaussianSign_shiftedGaussian`,
  `Papers.arxiv_2502_16355.expected_vertex_rademacherProdPMF`,
  `Papers.arxiv_2502_16355.isMonotonePMF_and_mean_bounds_signPushforward`: Gaussian sign
  pushforward and anti-concentration bounds.
- `Papers.arxiv_2502_16355.signShiftedCoordPMF`,
  `Papers.arxiv_2502_16355.signShiftedProdPMF`,
  `Papers.arxiv_2502_16355.isMonotonePMF_signShiftedProdPMF`,
  `Papers.arxiv_2502_16355.gaussianSignSample`,
  `Papers.arxiv_2502_16355.map_gaussianSignSample_stdGaussianSampleMeasure`,
  `Papers.arxiv_2502_16355.map_gaussianSignSample_shiftedGaussianSampleMeasure`,
  `Papers.arxiv_2502_16355.map_gaussianSignSample_sparseGaussianMixMeasure`,
  `Papers.arxiv_2502_16355.tvDistPMF_sampleMix_signShifted_le_gaussianErrorBound`,
  `Papers.arxiv_2502_16355.dtreeAcceptProb_uniform_sub_sum_signShifted_le`: Gaussian-to-subcube
  reduction and acceptance-gap bound.

## Source correspondence

- `uniformity-of-mon.tex` (`\label{sec:dno-def}`, sign reduction Claim): `gaussianSign`,
  `signBias`, `gaussAntiConcConst`,
  `gaussAntiConcConst_mul_le_signBias`, `signBias_le_self`, `map_gaussianSign_stdGaussian`,
  `map_gaussianSign_shiftedGaussian`, `signShiftedProdPMF`, `gaussianSignSample`,
  `map_gaussianSignSample_sparseGaussianMixMeasure`,
  `tvDistPMF_sampleMix_signShifted_le_gaussianErrorBound`,
  `dtreeAcceptProb_uniform_sub_sum_signShifted_le`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Finset NNReal Topology

namespace Papers.arxiv_2502_16355

/-! ### 1. Coordinatewise Gaussian Sign Pushforward and Anti-Concentration -/

/-- One-dimensional sign map sending `t ≥ 0` to `true` (`+1`) and `t < 0` to `false` (`-1`). -/
noncomputable def gaussianSign1 (t : ℝ) : Bool := decide (0 ≤ t)

/-- Definitional expansion of `gaussianSign1`. -/
lemma gaussianSign1_def (t : ℝ) : gaussianSign1 t = decide (0 ≤ t) := by rfl

/-- Measurability of `gaussianSign1`. -/
lemma measurable_gaussianSign1 : Measurable gaussianSign1 := by
  intro s _
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · rw [show s = Set.univ by ext b; cases b <;> simp [ht, hf]]; exact MeasurableSet.univ
  · rw [show s = {true} by ext b; cases b <;> simp [ht, hf],
      show gaussianSign1 ⁻¹' {true} = Set.Ici (0 : ℝ) by ext t; simp [gaussianSign1]]
    exact measurableSet_Ici
  · rw [show s = {false} by ext b; cases b <;> simp [ht, hf],
      show gaussianSign1 ⁻¹' {false} = Set.Iio (0 : ℝ) by ext t; simp [gaussianSign1]]
    exact measurableSet_Iio
  · rw [show s = ∅ by ext b; cases b <;> simp [ht, hf]]; exact MeasurableSet.empty

/-- Coordinatewise sign map `(Fin n → ℝ) → (Fin n → Bool)`. -/
noncomputable def gaussianSign {n : ℕ} (x : Fin n → ℝ) : Fin n → Bool :=
  fun j ↦ gaussianSign1 (x j)

/-- Definitional expansion of `gaussianSign`. -/
lemma gaussianSign_def {n : ℕ} (x : Fin n → ℝ) :
    gaussianSign x = fun j ↦ gaussianSign1 (x j) := by rfl

/-- Coordinatewise evaluation of `gaussianSign`. -/
@[simp, grind =] lemma gaussianSign_apply {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    gaussianSign x j = gaussianSign1 (x j) := by rfl

/-- Measurability of `gaussianSign`. -/
lemma measurable_gaussianSign (n : ℕ) : Measurable (gaussianSign (n := n)) :=
  measurable_pi_iff.mpr fun j ↦ measurable_gaussianSign1.comp (measurable_pi_apply j)

/-- Rademacher mean `2 * P_{X ~ N(μ, 1)}[0 ≤ X] - 1` induced by `gaussianSign1`. -/
noncomputable def signBias (μ : ℝ) : ℝ :=
  2 * (ProbabilityTheory.gaussianReal μ 1).real (Set.Ici 0) - 1

/-- Definitional expansion of `signBias`. -/
lemma signBias_def (μ : ℝ) :
    signBias μ = 2 * (ProbabilityTheory.gaussianReal μ 1).real (Set.Ici 0) - 1 := by rfl

/-- `signBias μ` always lies in `[-1, 1]`. -/
theorem signBias_mem_Icc (μ : ℝ) : signBias μ ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [signBias_def]
  have h0 : 0 ≤ (ProbabilityTheory.gaussianReal μ 1).real (Set.Ici 0) := measureReal_nonneg
  have h1 : (ProbabilityTheory.gaussianReal μ 1).real (Set.Ici 0) ≤ 1 := measureReal_le_one
  exact ⟨by linarith, by linarith⟩

private lemma gaussianReal_zero_real_Iic_zero :
    (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic 0) = 1 / 2 := by
  have hneg := congrArg (fun m : Measure ℝ ↦ m.real (Set.Ici 0))
    (gaussianReal_map_neg (μ := 0) (v := 1))
  rw [neg_zero, measureReal_def, Measure.map_apply measurable_neg measurableSet_Ici,
    ← measureReal_def, show (fun x : ℝ ↦ -x) ⁻¹' Set.Ici 0 = Set.Iic 0 by ext x; simp] at hneg
  have hu := measureReal_union_add_inter (μ := ProbabilityTheory.gaussianReal 0 1)
    (s := Set.Iic (0 : ℝ)) (t := Set.Ici (0 : ℝ)) measurableSet_Ici
  rw [Set.Iic_union_Ici, Set.Iic_inter_Ici.trans (Set.Icc_self (0 : ℝ)), probReal_univ] at hu
  have hnull : (ProbabilityTheory.gaussianReal 0 1).real {0} = 0 := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero {0}, integral_singleton,
      measureReal_def, Real.volume_singleton, ENNReal.toReal_zero, zero_smul, ENNReal.ofReal_zero,
      ENNReal.toReal_zero]
  linarith

/-- At zero shift `μ = 0`, `signBias 0 = 0`. -/
@[simp, grind =] theorem signBias_zero : signBias 0 = 0 := by
  have hneg := congrArg (fun m : Measure ℝ ↦ m.real (Set.Ici 0))
    (gaussianReal_map_neg (μ := 0) (v := 1))
  rw [neg_zero, measureReal_def, Measure.map_apply measurable_neg measurableSet_Ici,
    ← measureReal_def, show (fun x : ℝ ↦ -x) ⁻¹' Set.Ici 0 = Set.Iic 0 by ext x; simp,
    gaussianReal_zero_real_Iic_zero] at hneg
  rw [signBias_def, ← hneg]; norm_num

/-- For `0 ≤ μ`, `signBias μ = 2 * (gaussianReal 0 1).real (Set.Ioc 0 μ)`. -/
theorem signBias_eq_two_mul_Ioc {μ : ℝ} (hμ : 0 ≤ μ) :
    signBias μ = 2 * (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc 0 μ) := by
  have hadd := congrArg (fun m : Measure ℝ ↦ m.real (Set.Ici 0))
    (gaussianReal_map_add_const (μ := 0) (v := 1) μ)
  rw [zero_add, measureReal_def, Measure.map_apply (measurable_add_const μ) measurableSet_Ici,
    ← measureReal_def, show (· + μ) ⁻¹' Set.Ici (0 : ℝ) = Set.Ici (-μ) by
      ext x; simp [neg_le_iff_add_nonneg']] at hadd
  have hneg := congrArg (fun m : Measure ℝ ↦ m.real (Set.Ici (-μ)))
    (gaussianReal_map_neg (μ := 0) (v := 1))
  rw [neg_zero, measureReal_def, Measure.map_apply measurable_neg measurableSet_Ici,
    ← measureReal_def, show (fun x : ℝ ↦ -x) ⁻¹' Set.Ici (-μ) = Set.Iic μ by ext x; simp] at hneg
  rw [← hneg, (Set.Iic_union_Ioc_eq_Iic hμ).symm,
    measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
    gaussianReal_zero_real_Iic_zero] at hadd
  rw [signBias_def, ← hadd]; ring

private lemma signBias_eq_two_mul_integral_Ioc {μ : ℝ} (hμ : 0 ≤ μ) :
    signBias μ = 2 * ∫ x in Set.Ioc 0 μ, ProbabilityTheory.gaussianPDFReal 0 1 x := by
  rw [signBias_eq_two_mul_Ioc hμ, measureReal_def,
    gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioc 0 μ),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun x _ ↦
      gaussianPDFReal_nonneg 0 1 x)]

/-- For `0 ≤ μ`, `signBias μ` is nonnegative. -/
theorem signBias_nonneg {μ : ℝ} (hμ : 0 ≤ μ) : 0 ≤ signBias μ := by
  rw [signBias_eq_two_mul_Ioc hμ]; exact mul_nonneg (by norm_num) measureReal_nonneg

/-- For every `0 ≤ μ`, `signBias μ ≤ μ`. -/
theorem signBias_le_self {μ : ℝ} (hμ : 0 ≤ μ) : signBias μ ≤ μ := by
  rw [signBias_eq_two_mul_integral_Ioc hμ]
  have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
    Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi])
  have hpdf_le : ∀ x ∈ Set.Ioc 0 μ, ProbabilityTheory.gaussianPDFReal 0 1 x ≤ 1 / 2 := by
    intro x _
    rw [gaussianPDFReal_def]; dsimp only
    rw [NNReal.coe_one, mul_one, mul_one, sub_zero]
    have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hsqrt2
    exact (mul_le_mul hinv (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
      (Real.exp_pos _).le (by norm_num)).trans_eq (mul_one _)
  have hint := setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpdf_le
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hμ, sub_zero, smul_eq_mul] at hint
  linarith

/-- Explicit positive Gaussian anti-concentration constant `2 * exp(-1 / 8) / √(2π)`. -/
noncomputable def gaussAntiConcConst : ℝ :=
  2 * Real.exp (-1 / 8) / Real.sqrt (2 * Real.pi)

/-- Definitional expansion of `gaussAntiConcConst`. -/
lemma gaussAntiConcConst_def :
    gaussAntiConcConst = 2 * Real.exp (-1 / 8) / Real.sqrt (2 * Real.pi) := by rfl

/-- `gaussAntiConcConst` is strictly positive. -/
theorem gaussAntiConcConst_pos : 0 < gaussAntiConcConst := by
  rw [gaussAntiConcConst_def]; positivity

/-- Gaussian anti-concentration lower bound: for all `μ ∈ [0, 1 / 2]`,
`gaussAntiConcConst * μ ≤ signBias μ`. -/
theorem gaussAntiConcConst_mul_le_signBias {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2) :
    gaussAntiConcConst * μ ≤ signBias μ := by
  rw [signBias_eq_two_mul_integral_Ioc hμ0, gaussAntiConcConst_def]
  have hpdf_ge : ∀ x ∈ Set.Ioc 0 μ,
      Real.exp (-1 / 8) / Real.sqrt (2 * Real.pi) ≤ ProbabilityTheory.gaussianPDFReal 0 1 x := by
    intro x hx
    rw [gaussianPDFReal_def]; dsimp only
    rw [NNReal.coe_one, mul_one, mul_one, sub_zero, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hx_half : x ≤ 1 / 2 := hx.2.trans hμ1
    nlinarith [hx.1, hx_half]
  have hint := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc hpdf_ge
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hμ0, sub_zero, smul_eq_mul] at hint
  have hmul := mul_le_mul_of_nonneg_left hint (by norm_num : (0 : ℝ) ≤ 2)
  exact (by ring : 2 * Real.exp (-1 / 8) / Real.sqrt (2 * Real.pi) * μ =
    2 * (μ * (Real.exp (-1 / 8) / Real.sqrt (2 * Real.pi)))).trans_le hmul

/-- The measure associated with `prodPMF P` on finite types equals
`Measure.pi (fun i ↦ (P i).toMeasure)`. -/
theorem toMeasure_prodPMF {I : Type*} [Fintype I] {Θ : I → Type*} [∀ i, Fintype (Θ i)]
    [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSingletonClass (Θ i)]
    (P : ∀ i, PMF (Θ i)) :
    (prodPMF P).toMeasure = MeasureTheory.Measure.pi (fun i ↦ (P i).toMeasure) := by
  classical
  refine (Measure.pi_eq fun s _ ↦ ?_).symm
  rw [PMF.toMeasure_apply_fintype]
  have hind : ∀ θ : ∀ i, Θ i,
      (Set.univ.pi s).indicator (⇑(prodPMF P)) θ = ∏ i : I, (s i).indicator (⇑(P i)) (θ i) := by
    intro θ; by_cases hθ : θ ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hθ, prodPMF_apply]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hθ i trivial) _).symm
    · rw [Set.indicator_of_notMem hθ]; rw [Set.mem_univ_pi, not_forall] at hθ
      obtain ⟨i₀, hi₀⟩ := hθ
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  simp_rw [hind, ← Fintype.prod_sum, ← PMF.toMeasure_apply_fintype]

/-- Pushing `gaussianReal μ 1` forward along `gaussianSign1` yields
`(rademacherBitPMF (signBias μ) (signBias_mem_Icc μ)).toMeasure`. -/
theorem map_gaussianSign1_gaussianReal (μ : ℝ) :
    (ProbabilityTheory.gaussianReal μ 1).map gaussianSign1 =
      (rademacherBitPMF (signBias μ) (signBias_mem_Icc μ)).toMeasure := by
  have _ : IsProbabilityMeasure ((ProbabilityTheory.gaussianReal μ 1).map gaussianSign1) :=
    (Measure.isProbabilityMeasure_map_iff measurable_gaussianSign1.aemeasurable).mpr inferInstance
  refine Measure.ext_of_measureReal_singleton fun b ↦ ?_
  rw [measureReal_def, measureReal_def,
    PMF.toMeasure_apply_singleton _ b (measurableSet_singleton b), ← PMF.toProbDist_apply,
    Measure.map_apply measurable_gaussianSign1 (measurableSet_singleton b), ← measureReal_def]
  cases b
  · rw [show gaussianSign1 ⁻¹' {false} = (Set.Ici (0 : ℝ))ᶜ by ext t; simp [gaussianSign1],
      probReal_compl_eq_one_sub measurableSet_Ici, toProbDist_rademacherBitPMF_false,
      signBias_def]; ring
  · rw [show gaussianSign1 ⁻¹' {true} = Set.Ici (0 : ℝ) by ext t; simp [gaussianSign1],
      toProbDist_rademacherBitPMF_true, signBias_def]; ring

/-- Pushing the standard `n`-dimensional Gaussian `N(0, I_n)` forward along `gaussianSign` yields
`(uniformCubePMF n).toMeasure`. -/
theorem map_gaussianSign_stdGaussian (n : ℕ) :
    (MeasureTheory.Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1).map
      gaussianSign = (uniformCubePMF n).toMeasure := by
  have _ : ∀ _ : Fin n, IsProbabilityMeasure
      ((ProbabilityTheory.gaussianReal 0 1).map gaussianSign1) :=
    fun _ ↦ (Measure.isProbabilityMeasure_map_iff measurable_gaussianSign1.aemeasurable).mpr
      inferInstance
  have hmap := Measure.pi_map_pi
    (μ := fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1)
    (f := fun (_ : Fin n) ↦ gaussianSign1) fun _ ↦ measurable_gaussianSign1.aemeasurable
  change (MeasureTheory.Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1).map
    (fun x j ↦ gaussianSign1 (x j)) = _
  rw [hmap]
  simp_rw [map_gaussianSign1_gaussianReal, ← toMeasure_prodPMF, ← rademacherProdPMF_def]
  have hr : rademacherProdPMF (fun _ : Fin n ↦ signBias 0) (fun _ ↦ signBias_mem_Icc 0) =
      rademacherProdPMF (fun _ : Fin n ↦ (0 : ℝ)) (fun _ ↦ ⟨by norm_num, by norm_num⟩) := by
    congr 1; exact funext fun _ ↦ signBias_zero
  rw [hr, rademacherProdPMF_zero]

/-- Pushing the shifted `n`-dimensional Gaussian `N(μ, I_n)` forward along `gaussianSign` yields
`(rademacherProdPMF (fun j ↦ signBias (μ j)) _).toMeasure`. -/
theorem map_gaussianSign_shiftedGaussian {n : ℕ} (μ : Fin n → ℝ) :
    (MeasureTheory.Measure.pi fun j : Fin n ↦ ProbabilityTheory.gaussianReal (μ j) 1).map
      gaussianSign =
      (rademacherProdPMF (fun j ↦ signBias (μ j))
        (fun j ↦ signBias_mem_Icc (μ j))).toMeasure := by
  have _ : ∀ j : Fin n, IsProbabilityMeasure
      ((ProbabilityTheory.gaussianReal (μ j) 1).map gaussianSign1) :=
    fun _ ↦ (Measure.isProbabilityMeasure_map_iff measurable_gaussianSign1.aemeasurable).mpr
      inferInstance
  have hmap := Measure.pi_map_pi
    (μ := fun j : Fin n ↦ ProbabilityTheory.gaussianReal (μ j) 1)
    (f := fun (_ : Fin n) ↦ gaussianSign1) fun _ ↦ measurable_gaussianSign1.aemeasurable
  change (MeasureTheory.Measure.pi fun j : Fin n ↦ ProbabilityTheory.gaussianReal (μ j) 1).map
    (fun x j ↦ gaussianSign1 (x j)) = _
  rw [hmap]
  simp_rw [map_gaussianSign1_gaussianReal, ← toMeasure_prodPMF, ← rademacherProdPMF_def]

/-- Expected `j`-th sign coordinate under `rademacherProdPMF μ hμ` equals `μ j`. -/
theorem expected_vertex_rademacherProdPMF {n : ℕ} (μ : Fin n → ℝ)
    (hμ : ∀ i, μ i ∈ Set.Icc (-1 : ℝ) 1) (j : Fin n) :
    (∑ x : Fin n → Bool, (rademacherProdPMF μ hμ).toProbDist x * SignCube.vertex x j) = μ j := by
  let P : Fin n → PMF Bool := fun i ↦ rademacherBitPMF (μ i) (hμ i)
  have hsum : (∑ x : Fin n → Bool, (prodPMF P).toProbDist x * SignCube.vertex x j) =
      ∑ b : Bool, ((prodPMF P).map (fun x ↦ x j)).toProbDist b * (if b then (1 : ℝ) else -1) := by
    simp_rw [toProbDist_map_eq_sum_filter, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun x : Fin n → Bool ↦ x j) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
    rw [SignCube.vertex_apply, (Finset.mem_filter.mp hx).2]
  rw [rademacherProdPMF_def, hsum, map_eval_prodPMF, Fintype.sum_bool]
  dsimp [P]; simp_rw [← PMF.toProbDist_apply]
  rw [toProbDist_rademacherBitPMF_true, toProbDist_rademacherBitPMF_false]
  simp; ring

/-- For `μ ∈ [0, 1/2]^n`, the sign-pushforward product distribution is monotone and its `j`-th
coordinate mean `signBias (μ j)` satisfies `gaussAntiConcConst * μ j ≤ signBias (μ j) ≤ μ j`. -/
theorem isMonotonePMF_and_mean_bounds_signPushforward {n : ℕ} {μ : Fin n → ℝ}
    (hμ : ∀ j, μ j ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    IsMonotonePMF (rademacherProdPMF (fun j ↦ signBias (μ j))
      (fun j ↦ signBias_mem_Icc (μ j))) ∧
      ∀ j, gaussAntiConcConst * μ j ≤ signBias (μ j) ∧ signBias (μ j) ≤ μ j :=
  ⟨isMonotonePMF_rademacherProdPMF _ fun j ↦ signBias_nonneg (hμ j).1,
    fun j ↦ ⟨gaussAntiConcConst_mul_le_signBias (hμ j).1 (hμ j).2, signBias_le_self (hμ j).1⟩⟩

/-! ### 2. Gaussian-to-Subcube Sample Bridge -/

/-- Coordinatewise Rademacher `PMF Bool` with mean `signBias (sparseMeanVec ε ξ j)`. -/
noncomputable def signShiftedCoordPMF {n : ℕ} (ε : ℝ) (ξ : Fin n → Bool) (j : Fin n) : PMF Bool :=
  rademacherBitPMF (signBias (sparseMeanVec ε ξ j)) (signBias_mem_Icc _)

/-- Definitional expansion of `signShiftedCoordPMF`. -/
lemma signShiftedCoordPMF_def {n : ℕ} (ε : ℝ) (ξ : Fin n → Bool) :
    signShiftedCoordPMF ε ξ =
      fun j ↦ rademacherBitPMF (signBias (sparseMeanVec ε ξ j)) (signBias_mem_Icc _) := by rfl

/-- Coordinatewise evaluation of `signShiftedCoordPMF`. -/
@[simp, grind =] lemma signShiftedCoordPMF_apply {n : ℕ} (ε : ℝ) (ξ : Fin n → Bool) (j : Fin n) :
    signShiftedCoordPMF ε ξ j =
      rademacherBitPMF (signBias (sparseMeanVec ε ξ j)) (signBias_mem_Icc _) := by rfl

/-- Product distribution on `Fin n → Bool` induced by applying `gaussianSign` to
$\mathcal{N}(\text{sparseMeanVec}\,\varepsilon\,\xi, I_n)$. -/
noncomputable def signShiftedProdPMF {n : ℕ} (ε : ℝ) (ξ : Fin n → Bool) : PMF (Fin n → Bool) :=
  prodPMF (signShiftedCoordPMF ε ξ)

/-- Definitional expansion of `signShiftedProdPMF`. -/
lemma signShiftedProdPMF_def {n : ℕ} (ε : ℝ) (ξ : Fin n → Bool) :
    signShiftedProdPMF ε ξ = prodPMF (signShiftedCoordPMF ε ξ) := by rfl

/-- Pointwise evaluation of `signShiftedProdPMF`. -/
@[simp, grind =] lemma signShiftedProdPMF_apply {n : ℕ} (ε : ℝ) (ξ : Fin n → Bool)
    (x : Fin n → Bool) :
    signShiftedProdPMF ε ξ x = ∏ j : Fin n, signShiftedCoordPMF ε ξ j (x j) := prodPMF_apply _ x

/-- Identification of `signShiftedProdPMF` with `rademacherProdPMF`. -/
theorem signShiftedProdPMF_eq_rademacherProdPMF {n : ℕ} (ε : ℝ) (ξ : Fin n → Bool) :
    signShiftedProdPMF ε ξ =
      rademacherProdPMF (fun j ↦ signBias (sparseMeanVec ε ξ j))
        (fun _ ↦ signBias_mem_Icc _) := by
  rw [signShiftedProdPMF_def, rademacherProdPMF_def]; rfl

/-- For `0 ≤ ε`, every `signShiftedProdPMF ε ξ` is a monotone hypercube distribution. -/
theorem isMonotonePMF_signShiftedProdPMF {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (ξ : Fin n → Bool) :
    IsMonotonePMF (signShiftedProdPMF ε ξ) := by
  rw [signShiftedProdPMF_eq_rademacherProdPMF]
  refine isMonotonePMF_rademacherProdPMF _ fun j ↦ signBias_nonneg ?_
  rw [sparseMeanVec_apply]; split_ifs; exacts [div_nonneg hε (Real.sqrt_nonneg _), le_rfl]

/-- Coordinatewise sign map on `q`-tuples of `n`-dimensional real sample vectors. -/
noncomputable def gaussianSignSample {n q : ℕ} (S : Fin q → Fin n → ℝ) :
    Fin q → Fin n → Bool := fun i ↦ gaussianSign (S i)

/-- Definitional expansion of `gaussianSignSample`. -/
lemma gaussianSignSample_def {n q : ℕ} (S : Fin q → Fin n → ℝ) :
    gaussianSignSample S = fun i ↦ gaussianSign (S i) := by rfl

/-- Evaluation of `gaussianSignSample` on sample `i`. -/
@[simp, grind =] lemma gaussianSignSample_apply {n q : ℕ} (S : Fin q → Fin n → ℝ) (i : Fin q) :
    gaussianSignSample S i = gaussianSign (S i) := by rfl

/-- Measurability of `gaussianSignSample`. -/
lemma measurable_gaussianSignSample (n q : ℕ) :
    Measurable (gaussianSignSample (n := n) (q := q)) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_gaussianSign n).comp (measurable_pi_apply i)

/-- Pushing `stdGaussianSampleMeasure n q` forward along `gaussianSignSample` yields the `q`-fold
product measure of `uniformCubePMF n`. -/
theorem map_gaussianSignSample_stdGaussianSampleMeasure (n q : ℕ) :
    (stdGaussianSampleMeasure n q).map gaussianSignSample =
      (prodPMF (fun _ : Fin q ↦ uniformCubePMF n)).toMeasure := by
  have _ : ∀ _ : Fin q, IsProbabilityMeasure
      ((MeasureTheory.Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1).map
        gaussianSign) :=
    fun _ ↦ (Measure.isProbabilityMeasure_map_iff (measurable_gaussianSign n).aemeasurable).mpr
      inferInstance
  rw [stdGaussianSampleMeasure_def]
  have hmap := Measure.pi_map_pi
    (μ := fun _ : Fin q ↦ MeasureTheory.Measure.pi fun _ : Fin n ↦
      ProbabilityTheory.gaussianReal 0 1)
    (f := fun (_ : Fin q) ↦ gaussianSign (n := n))
    fun _ ↦ (measurable_gaussianSign n).aemeasurable
  change (MeasureTheory.Measure.pi fun _ : Fin q ↦
    MeasureTheory.Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1).map
    (fun S i ↦ gaussianSign (S i)) = _
  rw [hmap]; simp_rw [map_gaussianSign_stdGaussian, ← toMeasure_prodPMF]

/-- Pushing `shiftedGaussianSampleMeasure q μ` forward along `gaussianSignSample` yields the
`q`-fold product measure of the sign-shifted Rademacher product distribution. -/
theorem map_gaussianSignSample_shiftedGaussianSampleMeasure {n : ℕ} (q : ℕ) (μ : Fin n → ℝ) :
    (shiftedGaussianSampleMeasure q μ).map gaussianSignSample =
      (prodPMF (fun _ : Fin q ↦ rademacherProdPMF (fun j ↦ signBias (μ j))
        (fun j ↦ signBias_mem_Icc (μ j)))).toMeasure := by
  have _ : ∀ _ : Fin q, IsProbabilityMeasure
      ((MeasureTheory.Measure.pi fun j : Fin n ↦ ProbabilityTheory.gaussianReal (μ j) 1).map
        gaussianSign) :=
    fun _ ↦ (Measure.isProbabilityMeasure_map_iff (measurable_gaussianSign n).aemeasurable).mpr
      inferInstance
  rw [shiftedGaussianSampleMeasure_def]
  have hmap := Measure.pi_map_pi
    (μ := fun _ : Fin q ↦ MeasureTheory.Measure.pi fun j : Fin n ↦
      ProbabilityTheory.gaussianReal (μ j) 1)
    (f := fun (_ : Fin q) ↦ gaussianSign (n := n))
    fun _ ↦ (measurable_gaussianSign n).aemeasurable
  change (MeasureTheory.Measure.pi fun _ : Fin q ↦
    MeasureTheory.Measure.pi fun j : Fin n ↦ ProbabilityTheory.gaussianReal (μ j) 1).map
    (fun S i ↦ gaussianSign (S i)) = _
  rw [hmap]; simp_rw [map_gaussianSign_shiftedGaussian, ← toMeasure_prodPMF]

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [ha, ih]

private lemma toMeasure_sampleMix {ι : Type*} [Fintype ι] {n : ℕ}
    (P : ι → Fin n → PMF Bool) (q : ℕ) (D : PMF ι) :
    (sampleMix P q D).toMeasure =
      ∑ ξ : ι, ENNReal.ofReal (D.toProbDist ξ) •
        (prodPMF (fun _ : Fin q ↦ prodPMF (P ξ))).toMeasure := by
  refine Measure.ext_of_singleton fun S ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ S (measurableSet_singleton S), sampleMix_def,
    PMF.bind_apply, tsum_fintype, measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [smul_apply, smul_eq_mul, PMF.toMeasure_apply_singleton _ S (measurableSet_singleton S),
    PMF.toProbDist_apply, ENNReal.ofReal_toReal (D.apply_ne_top ξ)]

/-- Pushing `sparseGaussianMixMeasure n hn q ε` forward along `gaussianSignSample` yields
`(sampleMix (signShiftedCoordPMF ε) q (sparseCoordPriorPMF n hn)).toMeasure`. -/
theorem map_gaussianSignSample_sparseGaussianMixMeasure (n : ℕ) (hn : 1 ≤ n) (q : ℕ) (ε : ℝ) :
    (sparseGaussianMixMeasure n hn q ε).map gaussianSignSample =
      (sampleMix (signShiftedCoordPMF ε) q (sparseCoordPriorPMF n hn)).toMeasure := by
  rw [toMeasure_sampleMix]; refine Measure.ext_of_singleton fun S ↦ ?_
  rw [Measure.map_apply (measurable_gaussianSignSample n q) (measurableSet_singleton S),
    sparseGaussianMixMeasure_def, measure_finset_sum_apply, measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]; congr 1
  have hsh := congrArg (fun m : Measure (Fin q → Fin n → Bool) ↦ m {S})
    (map_gaussianSignSample_shiftedGaussianSampleMeasure q (sparseMeanVec ε ξ))
  rw [Measure.map_apply (measurable_gaussianSignSample n q) (measurableSet_singleton S)] at hsh
  have hrad : (fun _ : Fin q ↦ rademacherProdPMF (fun j ↦ signBias (sparseMeanVec ε ξ j))
      (fun j ↦ signBias_mem_Icc _)) =
      fun _ : Fin q ↦ prodPMF (signShiftedCoordPMF ε ξ) := by
    funext _; rw [← signShiftedProdPMF_def, signShiftedProdPMF_eq_rademacherProdPMF]
  rwa [hrad] at hsh

/-- Total variation distance between `q` i.i.d. uniform hypercube samples and `sampleMix` of
`signShiftedCoordPMF ε` under `sparseCoordPriorPMF n hn1` is at most `gaussianErrorBound n`. -/
theorem tvDistPMF_sampleMix_signShifted_le_gaussianErrorBound {n q : ℕ} (hn1 : 1 ≤ n)
    (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hq : (q : ℝ) ≤ Real.sqrt n / (256 * ε ^ 2 * (Real.log n) ^ 4)) :
    tvDistPMF (prodPMF (fun _ : Fin q ↦ uniformCubePMF n))
      (sampleMix (signShiftedCoordPMF ε) q (sparseCoordPriorPMF n hn1)) ≤
      gaussianErrorBound n := by
  classical
  let P_u := prodPMF (fun _ : Fin q ↦ uniformCubePMF n)
  let P_m := sampleMix (signShiftedCoordPMF ε) q (sparseCoordPriorPMF n hn1)
  let A_pos : Finset (Fin q → Fin n → Bool) :=
    Finset.univ.filter (fun S ↦ P_m.toProbDist S ≤ P_u.toProbDist S)
  have hsum_compl : ∑ S ∈ A_posᶜ, (P_m.toProbDist S - P_u.toProbDist S) =
      ∑ S ∈ A_pos, (P_u.toProbDist S - P_m.toProbDist S) := by
    have hu := Finset.sum_add_sum_compl A_pos P_u.toProbDist
    have hm := Finset.sum_add_sum_compl A_pos P_m.toProbDist
    rw [P_u.isProbDist_toProbDist.sum_eq_one] at hu
    rw [P_m.isProbDist_toProbDist.sum_eq_one] at hm
    simp_rw [Finset.sum_sub_distrib]; linarith
  have htv_eq : tvDistPMF P_u P_m = ∑ S ∈ A_pos, (P_u.toProbDist S - P_m.toProbDist S) := by
    rw [tvDistPMF_def, ← Finset.sum_add_sum_compl A_pos]
    have h1 : ∑ S ∈ A_pos, |P_u.toProbDist S - P_m.toProbDist S| =
        ∑ S ∈ A_pos, (P_u.toProbDist S - P_m.toProbDist S) :=
      Finset.sum_congr rfl fun S hS ↦ abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hS).2)
    have h2 : ∑ S ∈ A_posᶜ, |P_u.toProbDist S - P_m.toProbDist S| =
        ∑ S ∈ A_posᶜ, (P_m.toProbDist S - P_u.toProbDist S) :=
      Finset.sum_congr rfl fun S hS ↦ by
        simp only [A_pos, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          not_le] at hS
        rw [abs_of_neg (by linarith)]; ring
    rw [h1, h2, hsum_compl]; ring
  let Y : Set (Fin q → Fin n → ℝ) :=
    gaussianSignSample ⁻¹' (A_pos : Set (Fin q → Fin n → Bool))
  have hstd_Y : (stdGaussianSampleMeasure n q).real Y = ∑ S ∈ A_pos, P_u.toProbDist S := by
    rw [measureReal_def,
      ← Measure.map_apply (measurable_gaussianSignSample n q) (Finset.measurableSet A_pos),
      map_gaussianSignSample_stdGaussianSampleMeasure, PMF.toMeasure_apply_finset,
      ENNReal.toReal_sum fun S _ ↦ P_u.apply_ne_top S]; rfl
  have hmix_Y : (sparseGaussianMixMeasure n hn1 q ε).real Y = ∑ S ∈ A_pos, P_m.toProbDist S := by
    rw [measureReal_def,
      ← Measure.map_apply (measurable_gaussianSignSample n q) (Finset.measurableSet A_pos),
      map_gaussianSignSample_sparseGaussianMixMeasure, PMF.toMeasure_apply_finset,
      ENNReal.toReal_sum fun S _ ↦ P_m.apply_ne_top S]; rfl
  rw [htv_eq, Finset.sum_sub_distrib, ← hstd_Y, ← hmix_Y]
  exact stdGaussianSampleMeasure_sub_sparseGaussianMixMeasure_le hn1 hn hε hq
    ((Finset.measurableSet A_pos).preimage (measurable_gaussianSignSample n q))

/-- Decision-tree acceptance probability gap between `uniformCubePMF n` and the
`signShiftedProdPMF` mixture is bounded above by `gaussianErrorBound n`. -/
theorem dtreeAcceptProb_uniform_sub_sum_signShifted_le {n q : ℕ} (hn1 : 1 ≤ n) (hn : 3 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hq : (q : ℝ) ≤ Real.sqrt n / (256 * ε ^ 2 * (Real.log n) ^ 4))
    (T : SubcubeDTree n q) :
    dtreeAcceptProb T (uniformCubePMF n) -
      ∑ ξ : Fin n → Bool, (sparseCoordPriorPMF n hn1).toProbDist ξ *
        dtreeAcceptProb T (signShiftedProdPMF ε ξ) ≤ gaussianErrorBound n := by
  have h0_mem : ∀ _ : Fin n, (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have h0_eq : uniformCubePMF n = prodPMF (fun i : Fin n ↦ rademacherBitPMF 0 (h0_mem i)) := by
    rw [← rademacherProdPMF_def (fun _ : Fin n ↦ (0 : ℝ)) h0_mem, rademacherProdPMF_zero]
  have hu : dtreeAcceptProb T (uniformCubePMF n) =
      ((prodPMF (fun _ : Fin q ↦ uniformCubePMF n)).map
        (simulateOnSamples T)).toProbDist true := by
    rw [h0_eq, dtree_to_iid_samples, ← h0_eq]
  have hm : (∑ ξ : Fin n → Bool, (sparseCoordPriorPMF n hn1).toProbDist ξ *
      dtreeAcceptProb T (signShiftedProdPMF ε ξ)) =
      ((sampleMix (signShiftedCoordPMF ε) q (sparseCoordPriorPMF n hn1)).map
        (simulateOnSamples T)).toProbDist true := by
    simp_rw [signShiftedProdPMF_def, dtree_to_iid_samples, ← toProbDist_bind_fintype,
      ← PMF.map_bind, ← sampleMix_def]
  rw [hu, hm]
  have h1 := abs_sum_sub_sum_le_tvDistPMF
    ((prodPMF (fun _ : Fin q ↦ uniformCubePMF n)).map (simulateOnSamples T))
    ((sampleMix (signShiftedCoordPMF ε) q (sparseCoordPriorPMF n hn1)).map (simulateOnSamples T))
    {true}
  simp only [Finset.sum_singleton] at h1
  exact ((le_abs_self _).trans h1).trans
    ((tvDistPMF_map_le _ _ _).trans
      (tvDistPMF_sampleMix_signShifted_le_gaussianErrorBound hn1 hn hε hq))

end Papers.arxiv_2502_16355
