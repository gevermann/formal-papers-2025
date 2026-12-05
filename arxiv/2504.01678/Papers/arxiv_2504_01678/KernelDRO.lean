module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takumi Fujiyama, Yoshihiro Kanno,
   "Second-order cone programming for distributionally robust compliance optimization of trusses
   considering input distribution uncertainty", arXiv:2504.01678,
   https://arxiv.org/abs/2504.01678, DOI: https://doi.org/10.1007/s11081-025-10049-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.KernelDensity
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.Decision.RiskMeasure
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Probability.Density

/-!
# Weighted KDE Distributionally Robust Optimization, CVaR Smoothing, and Convexity Lemmas

This module formalizes the weighted kernel density estimation (KDE) ambiguity model,
expectation, Value-at-Risk (`\eqref{VaR}`), and Conditional Value-at-Risk (`\eqref{CVaR}`)
smoothings, and convex-analytic foundations from Sections 2.1, 2.2, 3.2, and Appendix A.1 of
Fujiyama and Kanno (`arXiv:2504.01678`), building directly on `PaperLib` (`IsDensityKernel`,
`IsSecondOrderKernel`, `scaledKernel`, `IsProbDist`, `valueAtRisk`, `expectedShortfall`,
`rockafellarUryasevObj`, `l1ExpectedShortfall`, `IsCoherentRiskMeasure`) and `TauCeti`
(`fenchelConjugate`, `convex_epigraph_fenchelConjugate`, `cdf`, `Measure.quantile`) under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2504_01678.IsAssumption1Kernel`,
  `Papers.arxiv_2504_01678.IsAssumption2Kernel`,
  `Papers.arxiv_2504_01678.IsPaperKernel`,
  `Papers.arxiv_2504_01678.isPaperKernel_iff_assumption1_and_assumption2`: Assumptions 1 and 2
  on the smoothing kernel and their equivalence with `IsPaperKernel`, together with kernel
  witnesses including `laplaceKernel` (`isPaperKernel_laplaceKernel`).
- `Papers.arxiv_2504_01678.weightedKDE`, `Papers.arxiv_2504_01678.weightedKDEMeasure`:
  weighted KDE density and induced Borel probability measure, with
  `integral_id_weightedKDEMeasure`, `sSup_expectation_weightedKDEMeasure_eq`,
  `weightedKDEMeasure_singleton_eq_zero`, and `cdf_weightedKDEMeasure_eq`.
- `Papers.arxiv_2504_01678.kernelCdf`, `Papers.arxiv_2504_01678.kernelFirstMoment`,
  `Papers.arxiv_2504_01678.kernelPsi`, `Papers.arxiv_2504_01678.upsilonKernel`:
  tail kernel integrals and smoothed excess-loss kernel `Upsilon_k`, together with `\eqref{VaR}`–
  `\eqref{CVaR}` (`isLeast_valueAtRisk_weightedKDEMeasure`,
  `isLeast_valueAtRisk_weightedKDEMeasure_kernelCdf`, `valueAtRisk_weightedKDEMeasure_le_iff`,
  `cdf_valueAtRisk_weightedKDEMeasure`, `valueAtRisk_weightedKDEMeasure_nonpos`,
  `expectedShortfall_weightedKDEMeasure_eq_valueAtRisk_add`,
  `expectedShortfall_weightedKDEMeasure_eq_valueAtRisk_add_upsilonKernel`),
  `valueAtRisk_weightedKDEMeasure_le_expectedShortfall`,
  `isCoherentRiskMeasure_l1ExpectedShortfall_weightedKDEMeasure`, the Rockafellar–Uryasev KDE CVaR
  identities (`rockafellarUryasevObj_weightedKDEMeasure`,
  `rockafellarUryasevObj_weightedKDEMeasure_eq_kernelPsi`,
  `isLeast_rockafellarUryasevObj_weightedKDEMeasure_zero`,
  `not_isLeast_rockafellarUryasevObj_laplaceKernel_zero`), `hasDerivAt_upsilonKernel`,
  `monotone_upsilonKernel`, and `convexOn_upsilonKernel`.
- `Papers.arxiv_2504_01678.ereal_convex_comp`, `Papers.arxiv_2504_01678.convexOn_comp_real`,
  `Papers.arxiv_2504_01678.convex_epigraph_fenchelConjugate_ereal`: extended-real convex
  composition and Fenchel conjugate convexity lemmas, plus Section 2.2 epigraph monotonicity.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_01678

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology

/-! ### Section 2.1: Kernel assumptions (Assumptions 1 and 2) -/

/-- Assumption 1: a smoothing kernel `k : ℝ → ℝ` is Lebesgue integrable,
pointwise nonnegative, bounded above, and integrates to `1`. -/
def IsAssumption1Kernel (k : ℝ → ℝ) : Prop :=
  Integrable k volume ∧ (∀ y, 0 ≤ k y) ∧ (∃ M, ∀ y, k y ≤ M) ∧ ∫ y, k y = 1

/-- Unfolding formula for `IsAssumption1Kernel`. -/
lemma isAssumption1Kernel_def (k : ℝ → ℝ) :
    IsAssumption1Kernel k =
      (Integrable k volume ∧ (∀ y, 0 ≤ k y) ∧ (∃ M, ∀ y, k y ≤ M) ∧ ∫ y, k y = 1) := by
  rfl

/-- Characterization of `IsAssumption1Kernel`. -/
@[simp, grind =]
lemma isAssumption1Kernel_iff {k : ℝ → ℝ} :
    IsAssumption1Kernel k ↔
      Integrable k volume ∧ (∀ y, 0 ≤ k y) ∧ (∃ M, ∀ y, k y ≤ M) ∧ ∫ y, k y = 1 := by
  exact Iff.rfl

/-- Every kernel satisfying `IsAssumption1Kernel` is Lebesgue integrable on `ℝ`. -/
lemma IsAssumption1Kernel.integrable {k : ℝ → ℝ} (hk : IsAssumption1Kernel k) :
    Integrable k volume := by
  exact hk.1

/-- Every kernel satisfying `IsAssumption1Kernel` is pointwise nonnegative on `ℝ`. -/
lemma IsAssumption1Kernel.nonneg {k : ℝ → ℝ} (hk : IsAssumption1Kernel k) (y : ℝ) :
    0 ≤ k y := by
  exact hk.2.1 y

/-- Every kernel satisfying `IsAssumption1Kernel` admits a uniform upper bound on `ℝ`. -/
lemma IsAssumption1Kernel.exists_le {k : ℝ → ℝ} (hk : IsAssumption1Kernel k) :
    ∃ M, ∀ y, k y ≤ M := by
  exact hk.2.2.1

/-- The range of a kernel satisfying `IsAssumption1Kernel` is bounded above. -/
lemma IsAssumption1Kernel.bddAbove {k : ℝ → ℝ} (hk : IsAssumption1Kernel k) :
    BddAbove (Set.range k) := by
  obtain ⟨M, hM⟩ := hk.exists_le
  exact ⟨M, Set.forall_mem_range.mpr hM⟩

/-- Every kernel satisfying `IsAssumption1Kernel` has unit total Lebesgue integral. -/
lemma IsAssumption1Kernel.integral_eq_one {k : ℝ → ℝ} (hk : IsAssumption1Kernel k) :
    ∫ y, k y = 1 := by
  exact hk.2.2.2

/-- Every kernel satisfying `IsAssumption1Kernel` is a `ProbabilityTheory.IsDensityKernel`. -/
theorem IsAssumption1Kernel.isDensityKernel {k : ℝ → ℝ} (hk : IsAssumption1Kernel k) :
    IsDensityKernel k :=
  ⟨hk.integrable, hk.nonneg, hk.integral_eq_one⟩

/-- Assumption 2: a smoothing kernel `k : ℝ → ℝ` is even (`k y = k (-y)`)
and has Lebesgue integrable second moment `y ↦ y ^ 2 * k y`. -/
def IsAssumption2Kernel (k : ℝ → ℝ) : Prop :=
  (∀ y, k y = k (-y)) ∧ Integrable (fun y ↦ y ^ 2 * k y) volume

/-- Unfolding formula for `IsAssumption2Kernel`. -/
lemma isAssumption2Kernel_def (k : ℝ → ℝ) :
    IsAssumption2Kernel k =
      ((∀ y, k y = k (-y)) ∧ Integrable (fun y ↦ y ^ 2 * k y) volume) := by
  rfl

/-- Characterization of `IsAssumption2Kernel`. -/
@[simp, grind =]
lemma isAssumption2Kernel_iff {k : ℝ → ℝ} :
    IsAssumption2Kernel k ↔
      (∀ y, k y = k (-y)) ∧ Integrable (fun y ↦ y ^ 2 * k y) volume := by
  exact Iff.rfl

/-- Every kernel satisfying `IsAssumption2Kernel` is even: `k y = k (-y)`. -/
lemma IsAssumption2Kernel.even {k : ℝ → ℝ} (hk : IsAssumption2Kernel k) (y : ℝ) :
    k y = k (-y) := by
  exact hk.1 y

/-- Every kernel satisfying `IsAssumption2Kernel` has Lebesgue integrable second moment
`y ↦ y ^ 2 * k y`. -/
lemma IsAssumption2Kernel.integrable_sq_mul {k : ℝ → ℝ} (hk : IsAssumption2Kernel k) :
    Integrable (fun y ↦ y ^ 2 * k y) volume := by
  exact hk.2

/-- A smoothing kernel `k : ℝ → ℝ` satisfies the paper's standing kernel assumptions
(Assumptions 1 and 2) if it is Lebesgue integrable, pointwise nonnegative, bounded above,
integrates to `1`, is even (`k y = k (-y)`), and has Lebesgue integrable second moment
`y ↦ y ^ 2 * k y`. -/
def IsPaperKernel (k : ℝ → ℝ) : Prop :=
  Integrable k volume ∧ (∀ y, 0 ≤ k y) ∧ (∃ M, ∀ y, k y ≤ M) ∧
    (∫ y, k y = 1) ∧ (∀ y, k y = k (-y)) ∧ Integrable (fun y ↦ y ^ 2 * k y) volume

/-- Unfolding formula for `IsPaperKernel`. -/
lemma isPaperKernel_def (k : ℝ → ℝ) :
    IsPaperKernel k = (Integrable k volume ∧ (∀ y, 0 ≤ k y) ∧ (∃ M, ∀ y, k y ≤ M) ∧
      (∫ y, k y = 1) ∧ (∀ y, k y = k (-y)) ∧ Integrable (fun y ↦ y ^ 2 * k y) volume) := by
  rfl

/-- Characterization of `IsPaperKernel`. -/
@[simp, grind =]
lemma isPaperKernel_iff {k : ℝ → ℝ} :
    IsPaperKernel k ↔ Integrable k volume ∧ (∀ y, 0 ≤ k y) ∧ (∃ M, ∀ y, k y ≤ M) ∧
      (∫ y, k y = 1) ∧ (∀ y, k y = k (-y)) ∧ Integrable (fun y ↦ y ^ 2 * k y) volume := by
  exact Iff.rfl

/-- Every kernel satisfying `IsPaperKernel` is Lebesgue integrable on `ℝ`. -/
lemma IsPaperKernel.integrable {k : ℝ → ℝ} (hk : IsPaperKernel k) : Integrable k volume := by
  exact hk.1

/-- Every kernel satisfying `IsPaperKernel` is pointwise nonnegative on `ℝ`. -/
lemma IsPaperKernel.nonneg {k : ℝ → ℝ} (hk : IsPaperKernel k) (y : ℝ) : 0 ≤ k y := by
  exact hk.2.1 y

/-- Every kernel satisfying `IsPaperKernel` admits a uniform upper bound on `ℝ`. -/
lemma IsPaperKernel.exists_le {k : ℝ → ℝ} (hk : IsPaperKernel k) : ∃ M, ∀ y, k y ≤ M := by
  exact hk.2.2.1

/-- The range of a kernel satisfying `IsPaperKernel` is bounded above. -/
lemma IsPaperKernel.bddAbove {k : ℝ → ℝ} (hk : IsPaperKernel k) : BddAbove (Set.range k) := by
  obtain ⟨M, hM⟩ := hk.exists_le
  exact ⟨M, Set.forall_mem_range.mpr hM⟩

/-- Every kernel satisfying `IsPaperKernel` has unit total Lebesgue integral. -/
lemma IsPaperKernel.integral_eq_one {k : ℝ → ℝ} (hk : IsPaperKernel k) : ∫ y, k y = 1 := by
  exact hk.2.2.2.1

/-- Every kernel satisfying `IsPaperKernel` is even: `k y = k (-y)`. -/
lemma IsPaperKernel.even {k : ℝ → ℝ} (hk : IsPaperKernel k) (y : ℝ) : k y = k (-y) := by
  exact hk.2.2.2.2.1 y

/-- Every kernel satisfying `IsPaperKernel` has Lebesgue integrable second moment
`y ↦ y ^ 2 * k y`. -/
lemma IsPaperKernel.integrable_sq_mul {k : ℝ → ℝ} (hk : IsPaperKernel k) :
    Integrable (fun y ↦ y ^ 2 * k y) volume := by
  exact hk.2.2.2.2.2

/-- Every kernel satisfying `IsPaperKernel` satisfies Assumption 1 (`IsAssumption1Kernel`). -/
lemma IsPaperKernel.isAssumption1Kernel {k : ℝ → ℝ} (hk : IsPaperKernel k) :
    IsAssumption1Kernel k :=
  ⟨hk.integrable, hk.nonneg, hk.exists_le, hk.integral_eq_one⟩

/-- Every kernel satisfying `IsPaperKernel` satisfies Assumption 2 (`IsAssumption2Kernel`). -/
lemma IsPaperKernel.isAssumption2Kernel {k : ℝ → ℝ} (hk : IsPaperKernel k) :
    IsAssumption2Kernel k :=
  ⟨hk.even, hk.integrable_sq_mul⟩

/-- Combining Assumption 1 (`IsAssumption1Kernel`) and Assumption 2 (`IsAssumption2Kernel`)
yields `IsPaperKernel`. -/
theorem isPaperKernel_of_assumption1_and_assumption2 {k : ℝ → ℝ}
    (hk1 : IsAssumption1Kernel k) (hk2 : IsAssumption2Kernel k) :
    IsPaperKernel k :=
  ⟨hk1.integrable, hk1.nonneg, hk1.exists_le, hk1.integral_eq_one, hk2.even,
    hk2.integrable_sq_mul⟩

/-- `IsPaperKernel k` holds if and only if `k` satisfies both Assumption 1
(`IsAssumption1Kernel k`) and Assumption 2 (`IsAssumption2Kernel k`). -/
theorem isPaperKernel_iff_assumption1_and_assumption2 {k : ℝ → ℝ} :
    IsPaperKernel k ↔ IsAssumption1Kernel k ∧ IsAssumption2Kernel k := by
  constructor
  · intro hk
    exact ⟨hk.isAssumption1Kernel, hk.isAssumption2Kernel⟩
  · rintro ⟨hk1, hk2⟩
    exact isPaperKernel_of_assumption1_and_assumption2 hk1 hk2

/-- Every kernel satisfying `IsPaperKernel` (Assumptions 1 and 2) is a
`ProbabilityTheory.IsDensityKernel`. -/
theorem IsPaperKernel.isDensityKernel {k : ℝ → ℝ} (hk : IsPaperKernel k) :
    IsDensityKernel k :=
  hk.isAssumption1Kernel.isDensityKernel

/-- Every kernel satisfying `IsPaperKernel` (Assumptions 1 and 2) has Lebesgue integrable first
moment `y ↦ y * k y`. -/
theorem IsPaperKernel.integrable_id_mul {k : ℝ → ℝ} (hk : IsPaperKernel k) :
    Integrable (fun y ↦ y * k y) volume := by
  refine (hk.integrable.add hk.integrable_sq_mul).mono'
    (continuous_id.aestronglyMeasurable.mul hk.integrable.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  have h1 : |y| ≤ 1 + y ^ 2 := by
    have hsq : 0 ≤ (|y| - 1) ^ 2 := sq_nonneg (|y| - 1)
    nlinarith [sq_abs y, abs_nonneg y]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk.nonneg y)]
  calc |y| * k y ≤ (1 + y ^ 2) * k y := mul_le_mul_of_nonneg_right h1 (hk.nonneg y)
    _ = k y + y ^ 2 * k y := by ring

/-- Every kernel satisfying `IsPaperKernel` (Assumptions 1 and 2) is a
`ProbabilityTheory.IsSecondOrderKernel`. -/
theorem IsPaperKernel.isSecondOrderKernel {k : ℝ → ℝ} (hk : IsPaperKernel k) :
    IsSecondOrderKernel k :=
  isSecondOrderKernel_of_even (fun y ↦ (hk.even y).symm) hk.integrable hk.integral_eq_one
    hk.integrable_id_mul hk.integrable_sq_mul

/-- Every kernel satisfying `IsPaperKernel` (Assumptions 1 and 2) has vanishing first moment
`∫ y, y * k y = 0`. -/
theorem IsPaperKernel.integral_id_mul_eq_zero {k : ℝ → ℝ} (hk : IsPaperKernel k) :
    ∫ y, y * k y = 0 :=
  hk.isSecondOrderKernel.integral_id_mul_eq_zero

/-- Positive witness: the rectangular kernel `ProbabilityTheory.rectKernel` satisfies
`IsPaperKernel` (hence Assumptions 1 and 2). -/
theorem isPaperKernel_rectKernel : IsPaperKernel rectKernel := by
  refine ⟨isDensityKernel_rectKernel.integrable, isDensityKernel_rectKernel.nonneg,
    ⟨1 / 2, fun y ↦ ?_⟩, isDensityKernel_rectKernel.integral_eq_one, fun y ↦ ?_,
    isSecondOrderKernel_rectKernel.integrable_sq_mul⟩
  · rw [rectKernel_apply]
    by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hy]
  · simp only [rectKernel_apply]
    by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
    · have hneg : -y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      simp [hy, hneg]
    · have hneg : -y ∉ Set.Icc (-1 : ℝ) 1 := fun h ↦ hy ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [hy, hneg]

/-- Positive witness: `ProbabilityTheory.rectKernel` satisfies Assumption 1
(`IsAssumption1Kernel`). -/
theorem isAssumption1Kernel_rectKernel : IsAssumption1Kernel rectKernel :=
  isPaperKernel_rectKernel.isAssumption1Kernel

/-- Positive witness: `ProbabilityTheory.rectKernel` satisfies Assumption 2
(`IsAssumption2Kernel`). -/
theorem isAssumption2Kernel_rectKernel : IsAssumption2Kernel rectKernel :=
  isPaperKernel_rectKernel.isAssumption2Kernel

/-- Negative witness: `ProbabilityTheory.legendreOrderFourKernel` does not satisfy Assumption 1
(`IsAssumption1Kernel`). -/
theorem not_isAssumption1Kernel_legendreOrderFourKernel :
    ¬ IsAssumption1Kernel legendreOrderFourKernel :=
  fun hk ↦ not_isDensityKernel_legendreOrderFourKernel hk.isDensityKernel

/-- Negative witness: the asymmetric one-sided boxcar kernel `ProbabilityTheory.unitBoxcarKernel`
does not satisfy Assumption 2 (`IsAssumption2Kernel`). -/
theorem not_isAssumption2Kernel_unitBoxcarKernel : ¬ IsAssumption2Kernel unitBoxcarKernel := by
  intro hk
  have hev := hk.even 1
  have h1 : unitBoxcarKernel 1 = 1 := by simp [unitBoxcarKernel_apply]
  have hn1 : unitBoxcarKernel (-1) = 0 := by simp [unitBoxcarKernel_apply]
  linarith

/-- Negative witness: the asymmetric one-sided boxcar kernel `ProbabilityTheory.unitBoxcarKernel`
does not satisfy `IsPaperKernel`. -/
theorem not_isPaperKernel_unitBoxcarKernel : ¬ IsPaperKernel unitBoxcarKernel :=
  fun hk ↦ not_isSecondOrderKernel_unitBoxcarKernel hk.isSecondOrderKernel

/-- The standard Laplace (double-exponential) smoothing kernel `y ↦ (1 / 2) * Real.exp (-|y|)`.
It satisfies `IsPaperKernel` (Assumptions 1 and 2) while having globally positive, unbounded
support on `ℝ`. -/
def laplaceKernel (y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-|y|)

/-- Unfolding formula for `laplaceKernel`. -/
lemma laplaceKernel_def : laplaceKernel = fun y ↦ (1 / 2 : ℝ) * Real.exp (-|y|) := by
  rfl

/-- Pointwise evaluation of `laplaceKernel`. -/
@[simp, grind =]
lemma laplaceKernel_apply (y : ℝ) : laplaceKernel y = (1 / 2 : ℝ) * Real.exp (-|y|) := by
  rfl

private lemma integrable_and_integral_laplaceKernel :
    Integrable laplaceKernel volume ∧ ∫ y, laplaceKernel y = 1 := by
  have hIic : IntegrableOn laplaceKernel (Set.Iic 0) volume :=
    IntegrableOn.congr_fun ((integrableOn_exp_Iic 0).const_mul (1 / 2 : ℝ))
      (fun y hy ↦ by rw [laplaceKernel_apply, abs_of_nonpos hy, neg_neg]) measurableSet_Iic
  have hIoi : IntegrableOn laplaceKernel (Set.Ioi 0) volume :=
    IntegrableOn.congr_fun ((integrableOn_exp_neg_Ioi 0).const_mul (1 / 2 : ℝ))
      (fun y hy ↦ by rw [laplaceKernel_apply, abs_of_pos hy]) measurableSet_Ioi
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_univ, ← Set.Iic_union_Ioi]; exact hIic.union hIoi
  · rw [← setIntegral_univ, ← Set.Iic_union_Ioi,
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic hIoi]
    rw [setIntegral_congr_fun measurableSet_Iic fun y hy ↦ by
          rw [laplaceKernel_apply, abs_of_nonpos hy, neg_neg],
      integral_const_mul, integral_exp_Iic_zero,
      setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
          rw [laplaceKernel_apply, abs_of_pos hy],
      integral_const_mul, integral_exp_neg_Ioi_zero]; norm_num

private lemma integrable_sq_mul_laplaceKernel :
    Integrable (fun y ↦ y ^ 2 * laplaceKernel y) volume := by
  have hdom : Integrable (fun y ↦ 8 * Real.exp (-(1 / 2 : ℝ) * |y|)) volume := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi]
    refine (IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) 0).const_mul 8)
      (fun y hy ↦ by rw [abs_of_nonpos hy]; ring_nf) measurableSet_Iic).union
      (IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul 8)
      (fun y hy ↦ by rw [abs_of_pos hy]) measurableSet_Ioi)
  have hmeas : AEStronglyMeasurable (fun y ↦ y ^ 2 * laplaceKernel y) volume := by
    unfold laplaceKernel; fun_prop
  refine hdom.mono' hmeas (ae_of_all _ fun y ↦ ?_)
  have hsq : (|y| / 4) ^ 2 ≤ Real.exp (|y| / 2) := by
    have h1 := pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp (|y| / 4)] : |y| / 4 ≤ Real.exp (|y| / 4)) 2
    rw [sq (Real.exp _), ← Real.exp_add, show |y| / 4 + |y| / 4 = |y| / 2 by ring] at h1
    exact h1
  have hy_sq : y ^ 2 ≤ 16 * Real.exp (|y| / 2) := by nlinarith [sq_abs y, sq_nonneg (|y| / 4)]
  have hnn : 0 ≤ y ^ 2 * laplaceKernel y :=
    mul_nonneg (sq_nonneg y) (mul_nonneg (by positivity) (Real.exp_nonneg _))
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, laplaceKernel_apply]
  calc y ^ 2 * ((1 / 2 : ℝ) * Real.exp (-|y|))
      ≤ (16 * Real.exp (|y| / 2)) * ((1 / 2 : ℝ) * Real.exp (-|y|)) :=
        mul_le_mul_of_nonneg_right hy_sq (by positivity)
    _ = 8 * Real.exp (-(1 / 2 : ℝ) * |y|) := by
        rw [show (16 * Real.exp (|y| / 2)) * ((1 / 2 : ℝ) * Real.exp (-|y|)) =
          8 * (Real.exp (|y| / 2) * Real.exp (-|y|)) by ring, ← Real.exp_add]; congr 2; ring

/-- Positive witness: `laplaceKernel` satisfies `IsPaperKernel` (Assumptions 1 and 2). -/
theorem isPaperKernel_laplaceKernel : IsPaperKernel laplaceKernel :=
  ⟨integrable_and_integral_laplaceKernel.1,
    fun _ ↦ mul_nonneg (by positivity) (Real.exp_nonneg _),
    ⟨1 / 2, fun y ↦ by
      rw [laplaceKernel_apply]
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg y))]⟩,
    integrable_and_integral_laplaceKernel.2,
    fun y ↦ by simp [laplaceKernel_apply, abs_neg],
    integrable_sq_mul_laplaceKernel⟩

/-! ### Section 2.1: Weighted KDE density and induced probability measure -/

/-- The weighted kernel density estimator
`\hat{p}_w(y) = h⁻¹ ∑ i, w i * k ((y - c i) / h)` for finite weights `w` and sample values `c`. -/
def weightedKDE {κ : Type*} [Fintype κ] (k : ℝ → ℝ) (h : ℝ) (w c : κ → ℝ) (y : ℝ) : ℝ :=
  ∑ i, w i * scaledKernel k h (y - c i)

/-- Unfolding formula for `weightedKDE`. -/
lemma weightedKDE_def {κ : Type*} [Fintype κ] (k : ℝ → ℝ) (h : ℝ) (w c : κ → ℝ) :
    weightedKDE k h w c = fun y ↦ ∑ i, w i * scaledKernel k h (y - c i) := by
  rfl

/-- Pointwise evaluation of `weightedKDE`. -/
@[simp, grind =]
lemma weightedKDE_apply {κ : Type*} [Fintype κ] (k : ℝ → ℝ) (h : ℝ) (w c : κ → ℝ) (y : ℝ) :
    weightedKDE k h w c y = ∑ i, w i * scaledKernel k h (y - c i) := by
  rfl

/-- Under uniform weights `i ↦ (Fintype.card κ : ℝ)⁻¹`, `weightedKDE` coincides with
`ProbabilityTheory.parzenRosenblattKDE`. -/
theorem weightedKDE_const_eq_parzenRosenblattKDE {κ : Type*} [Fintype κ]
    (k : ℝ → ℝ) (h : ℝ) (c : κ → ℝ) (y : ℝ) :
    weightedKDE k h (fun _ ↦ ((Fintype.card κ : ℕ) : ℝ)⁻¹) c y =
      parzenRosenblattKDE k h c y := by
  simp [weightedKDE_apply, parzenRosenblattKDE_apply, Finset.mul_sum]

/-- Pointwise nonnegativity of `weightedKDE` for nonnegative kernel `k` (Assumptions 1 and 2),
`0 < h`, and nonnegative weights `w`. -/
lemma weightedKDE_nonneg {κ : Type*} [Fintype κ] {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ}
    (hh : 0 < h) {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (c : κ → ℝ) (y : ℝ) :
    0 ≤ weightedKDE k h w c y :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (scaledKernel_nonneg hk.nonneg hh.le (y - c i))

/-- Integrability of `weightedKDE k h w c` with respect to Lebesgue measure for any kernel `k`
satisfying `IsPaperKernel` (Assumptions 1 and 2) and bandwidth `0 < h`. -/
theorem integrable_weightedKDE {κ : Type*} [Fintype κ] {k : ℝ → ℝ} (hk : IsPaperKernel k)
    {h : ℝ} (hh : 0 < h) (w c : κ → ℝ) :
    Integrable (weightedKDE k h w c) volume :=
  integrable_finsetSum Finset.univ fun i _ ↦
    ((integrable_scaledKernel hk.integrable hh).comp_sub_right (c i)).const_mul (w i)

/-- Under `IsPaperKernel k` (Assumptions 1 and 2), `0 < h`, and `IsProbDist w`,
`weightedKDE k h w c` integrates to `1` with respect to Lebesgue measure. -/
theorem integral_weightedKDE_eq_one {κ : Type*} [Fintype κ] {k : ℝ → ℝ} (hk : IsPaperKernel k)
    {h : ℝ} (hh : 0 < h) {w : κ → ℝ} (hw : IsProbDist w) (c : κ → ℝ) :
    ∫ y, weightedKDE k h w c y = 1 := by
  simp only [weightedKDE_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    ((integrable_scaledKernel hk.integrable hh).comp_sub_right (c i)).const_mul (w i)]
  have hterm : ∀ i, ∫ y, w i * scaledKernel k h (y - c i) = w i := fun i ↦ by
    rw [integral_const_mul, integral_sub_right_eq_self (scaledKernel k h) (c i),
      integral_scaledKernel k hh, hk.integral_eq_one, mul_one]
  simp only [hterm, hw.sum_eq_one]

/-- Under `IsPaperKernel k` (Assumptions 1 and 2), `0 < h`, and `IsProbDist w`,
`weightedKDE k h w c` is a probability density kernel (`ProbabilityTheory.IsDensityKernel`). -/
theorem isDensityKernel_weightedKDE {κ : Type*} [Fintype κ] {k : ℝ → ℝ} (hk : IsPaperKernel k)
    {h : ℝ} (hh : 0 < h) {w : κ → ℝ} (hw : IsProbDist w) (c : κ → ℝ) :
    IsDensityKernel (weightedKDE k h w c) :=
  ⟨integrable_weightedKDE hk hh w c, weightedKDE_nonneg hk hh hw.nonneg c,
    integral_weightedKDE_eq_one hk hh hw c⟩

/-- The Borel measure on `ℝ` induced by the weighted KDE density `weightedKDE k h w c`. -/
def weightedKDEMeasure {κ : Type*} [Fintype κ] (k : ℝ → ℝ) (h : ℝ) (w c : κ → ℝ) : Measure ℝ :=
  volume.withDensity fun y ↦ ENNReal.ofReal (weightedKDE k h w c y)

/-- Unfolding formula for `weightedKDEMeasure`. -/
lemma weightedKDEMeasure_def {κ : Type*} [Fintype κ] (k : ℝ → ℝ) (h : ℝ) (w c : κ → ℝ) :
    weightedKDEMeasure k h w c =
      volume.withDensity fun y ↦ ENNReal.ofReal (weightedKDE k h w c y) := by
  rfl

/-- Under `IsPaperKernel k` (Assumptions 1 and 2), `0 < h`, and `IsProbDist w`,
`weightedKDEMeasure k h w c` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_weightedKDEMeasure {κ : Type*} [Fintype κ] {k : ℝ → ℝ}
    (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) {w : κ → ℝ} (hw : IsProbDist w) (c : κ → ℝ) :
    IsProbabilityMeasure (weightedKDEMeasure k h w c) :=
  (isDensityKernel_weightedKDE hk hh hw c).isProbabilityMeasure_withDensity

/-! ### Section 2.1: KDE expectation equivalence -/

private lemma integrable_id_mul_scaledKernel_sub {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ}
    (hh : 0 < h) (c₀ : ℝ) :
    Integrable (fun y ↦ y * scaledKernel k h (y - c₀)) volume := by
  have h1 : Integrable (fun y ↦ ((y - c₀) / h) * k ((y - c₀) / h)) volume :=
    (hk.integrable_id_mul.comp_div hh.ne').comp_sub_right c₀
  have h2 : Integrable (fun y ↦ c₀ * scaledKernel k h (y - c₀)) volume :=
    ((integrable_scaledKernel hk.integrable hh).comp_sub_right c₀).const_mul c₀
  have heq : (fun y ↦ ((y - c₀) / h) * k ((y - c₀) / h) + c₀ * scaledKernel k h (y - c₀)) =
      fun y ↦ y * scaledKernel k h (y - c₀) := by
    ext y
    simp only [scaledKernel_apply, div_eq_mul_inv]
    ring
  exact heq ▸ h1.add h2

private lemma integral_id_mul_scaledKernel_sub {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ}
    (hh : 0 < h) (c₀ : ℝ) :
    ∫ y, y * scaledKernel k h (y - c₀) = c₀ := by
  have h1 : Integrable (fun y ↦ ((y - c₀) / h) * k ((y - c₀) / h)) volume :=
    (hk.integrable_id_mul.comp_div hh.ne').comp_sub_right c₀
  have h2 : Integrable (fun y ↦ c₀ * scaledKernel k h (y - c₀)) volume :=
    ((integrable_scaledKernel hk.integrable hh).comp_sub_right c₀).const_mul c₀
  have heq : (fun y ↦ y * scaledKernel k h (y - c₀)) =
      fun y ↦ ((y - c₀) / h) * k ((y - c₀) / h) + c₀ * scaledKernel k h (y - c₀) := by
    ext y
    simp only [scaledKernel_apply, div_eq_mul_inv]
    ring
  rw [heq, integral_add h1 h2]
  have hi1 : ∫ y, ((y - c₀) / h) * k ((y - c₀) / h) = 0 := by
    rw [integral_sub_right_eq_self (fun v ↦ (v / h) * k (v / h)) c₀,
      Measure.integral_comp_div (fun u ↦ u * k u) h, hk.integral_id_mul_eq_zero, smul_zero]
  have hi2 : ∫ y, c₀ * scaledKernel k h (y - c₀) = c₀ := by
    rw [integral_const_mul, integral_sub_right_eq_self (scaledKernel k h) c₀,
      integral_scaledKernel k hh, hk.integral_eq_one, mul_one]
  rw [hi1, hi2, zero_add]

/-- The identity map `id : ℝ → ℝ` is integrable with respect to `weightedKDEMeasure k h w c`
whenever `IsPaperKernel k` (Assumptions 1 and 2), `0 < h`, and `∀ i, 0 ≤ w i`. -/
theorem integrable_id_weightedKDEMeasure_of_nonneg {κ : Type*} [Fintype κ] {k : ℝ → ℝ}
    (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (c : κ → ℝ) :
    Integrable id (weightedKDEMeasure k h w c) := by
  rw [weightedKDEMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (integrable_weightedKDE hk hh w c).aestronglyMeasurable.aemeasurable
    (ae_of_all _ (weightedKDE_nonneg hk hh hw c))]
  have heq : (fun y ↦ weightedKDE k h w c y • (id y : ℝ)) =
      fun y ↦ ∑ i, w i * (y * scaledKernel k h (y - c i)) := by
    ext y
    simp only [id_eq, smul_eq_mul, weightedKDE_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_id_mul_scaledKernel_sub hk hh (c i)).const_mul (w i)

/-- The identity map `id : ℝ → ℝ` is integrable with respect to `weightedKDEMeasure k h w c`
under `IsPaperKernel k` (Assumptions 1 and 2), `0 < h`, and `IsProbDist w`. -/
theorem integrable_id_weightedKDEMeasure {κ : Type*} [Fintype κ] {k : ℝ → ℝ}
    (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) {w : κ → ℝ} (hw : IsProbDist w) (c : κ → ℝ) :
    Integrable id (weightedKDEMeasure k h w c) :=
  integrable_id_weightedKDEMeasure_of_nonneg hk hh hw.nonneg c

/-- Expectation equivalence for nonnegative weights under Assumptions 1 and 2 (`IsPaperKernel k`):
`∫ y, y ∂(weightedKDEMeasure k h w c) = ∑ i, w i * c i`. -/
theorem integral_id_weightedKDEMeasure_of_nonneg {κ : Type*} [Fintype κ] {k : ℝ → ℝ}
    (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (c : κ → ℝ) :
    ∫ y, y ∂(weightedKDEMeasure k h w c) = ∑ i, w i * c i := by
  rw [weightedKDEMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal
      (integrable_weightedKDE hk hh w c).aestronglyMeasurable.aemeasurable
      (ae_of_all _ (weightedKDE_nonneg hk hh hw c))]
  have heq : (fun y ↦ weightedKDE k h w c y • y) =
      fun y ↦ ∑ i, w i * (y * scaledKernel k h (y - c i)) := by
    ext y
    simp only [smul_eq_mul, weightedKDE_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦
    (integrable_id_mul_scaledKernel_sub hk hh (c i)).const_mul (w i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_id_mul_scaledKernel_sub hk hh (c i)]

/-- Expectation equivalence for probability distributions (`IsProbDist w`) under Assumptions 1
and 2 (`IsPaperKernel k`): `∫ y, y ∂(weightedKDEMeasure k h w c) = ∑ i, w i * c i`. -/
theorem integral_id_weightedKDEMeasure {κ : Type*} [Fintype κ] {k : ℝ → ℝ}
    (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) {w : κ → ℝ} (hw : IsProbDist w) (c : κ → ℝ) :
    ∫ y, y ∂(weightedKDEMeasure k h w c) = ∑ i, w i * c i :=
  integral_id_weightedKDEMeasure_of_nonneg hk hh hw.nonneg c

/-- Equivalence of worst-case expectations over any ambiguity set `S` of probability weight
vectors under Assumptions 1 and 2 (`IsPaperKernel k`): maximizing
`∫ y, y ∂(weightedKDEMeasure k h w c)` over `S` agrees with maximizing `∑ i, w i * c i` over `S`.
-/
theorem sSup_expectation_weightedKDEMeasure_eq {κ : Type*} [Fintype κ] {k : ℝ → ℝ}
    (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) {S : Set (κ → ℝ)}
    (hS : ∀ w ∈ S, IsProbDist w) (c : κ → ℝ) :
    sSup ((fun w ↦ ∫ y, y ∂(weightedKDEMeasure k h w c)) '' S) =
      sSup ((fun w ↦ ∑ i, w i * c i) '' S) :=
  congrArg sSup (Set.image_congr fun w hw ↦ integral_id_weightedKDEMeasure hk hh (hS w hw) c)

/-! ### Section 3.2: Tail kernel integrals and smoothed CVaR kernel -/

/-- Tail kernel integral `G_k(c) = ∫ y in Set.Iic c, k y`. -/
def kernelCdf (k : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ y in Set.Iic c, k y

/-- Unfolding formula for `kernelCdf`. -/
lemma kernelCdf_def (k : ℝ → ℝ) : kernelCdf k = fun c ↦ ∫ y in Set.Iic c, k y := by
  rfl

/-- Pointwise evaluation of `kernelCdf`. -/
@[simp, grind =]
lemma kernelCdf_apply (k : ℝ → ℝ) (c : ℝ) : kernelCdf k c = ∫ y in Set.Iic c, k y := by
  rfl

/-- Tail kernel first moment `\tilde{G}_k(c) = ∫ y in Set.Iic c, y * k y`. -/
def kernelFirstMoment (k : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ y in Set.Iic c, y * k y

/-- Unfolding formula for `kernelFirstMoment`. -/
lemma kernelFirstMoment_def (k : ℝ → ℝ) :
    kernelFirstMoment k = fun c ↦ ∫ y in Set.Iic c, y * k y := by
  rfl

/-- Pointwise evaluation of `kernelFirstMoment`. -/
@[simp, grind =]
lemma kernelFirstMoment_apply (k : ℝ → ℝ) (c : ℝ) :
    kernelFirstMoment k c = ∫ y in Set.Iic c, y * k y := by
  rfl

/-- Normalized smoothed excess-loss kernel `\psi_k(c) = c * G_k(c) - \tilde{G}_k(c)`. -/
def kernelPsi (k : ℝ → ℝ) (c : ℝ) : ℝ :=
  c * kernelCdf k c - kernelFirstMoment k c

/-- Unfolding formula for `kernelPsi`. -/
lemma kernelPsi_def (k : ℝ → ℝ) :
    kernelPsi k = fun c ↦ c * kernelCdf k c - kernelFirstMoment k c := by
  rfl

/-- Pointwise evaluation of `kernelPsi`. -/
@[simp, grind =]
lemma kernelPsi_apply (k : ℝ → ℝ) (c : ℝ) :
    kernelPsi k c = c * kernelCdf k c - kernelFirstMoment k c := by
  rfl

/-- Bandwidth-scaled smoothed excess-loss kernel `\Upsilon_k(c) = h * \psi_k(c / h)`. -/
def upsilonKernel (k : ℝ → ℝ) (h c : ℝ) : ℝ :=
  h * kernelPsi k (c / h)

/-- Unfolding formula for `upsilonKernel`. -/
lemma upsilonKernel_def (k : ℝ → ℝ) (h : ℝ) :
    upsilonKernel k h = fun c ↦ h * kernelPsi k (c / h) := by
  rfl

/-- Pointwise evaluation of `upsilonKernel`. -/
@[simp, grind =]
lemma upsilonKernel_apply (k : ℝ → ℝ) (h c : ℝ) :
    upsilonKernel k h c = h * kernelPsi k (c / h) := by
  rfl

/-- Tail decomposition of `upsilonKernel` for `h ≠ 0`:
`upsilonKernel k h c = c * kernelCdf k (c / h) - h * kernelFirstMoment k (c / h)`. -/
theorem upsilonKernel_eq_decomp (k : ℝ → ℝ) {h : ℝ} (hh : h ≠ 0) (c : ℝ) :
    upsilonKernel k h c = c * kernelCdf k (c / h) - h * kernelFirstMoment k (c / h) := by
  rw [upsilonKernel_apply, kernelPsi_apply, mul_sub, ← mul_assoc, mul_div_cancel₀ c hh]

/-- Set-integral representation of `upsilonKernel` under `IsPaperKernel k` (Assumptions 1 and 2)
and `h ≠ 0`: `upsilonKernel k h c = ∫ y in Set.Iic (c / h), (c - h * y) * k y`. -/
theorem upsilonKernel_eq_setIntegral {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ} (hh : h ≠ 0)
    (c : ℝ) :
    upsilonKernel k h c = ∫ y in Set.Iic (c / h), (c - h * y) * k y := by
  rw [upsilonKernel_eq_decomp k hh c, kernelCdf_apply, kernelFirstMoment_apply,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hk.integrable.integrableOn.const_mul c)
      (hk.integrable_id_mul.integrableOn.const_mul h)]
  refine setIntegral_congr_fun measurableSet_Iic fun y _ ↦ ?_
  ring

/-- Global excess-loss integral representation of `upsilonKernel` under `IsPaperKernel k`
(Assumptions 1 and 2) for `0 < h`: `upsilonKernel k h c = ∫ y, max (c - h * y) 0 * k y`. -/
theorem upsilonKernel_eq_integral_max {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h)
    (c : ℝ) :
    upsilonKernel k h c = ∫ y, max (c - h * y) 0 * k y := by
  rw [upsilonKernel_eq_setIntegral hk hh.ne' c, ← integral_indicator measurableSet_Iic]
  refine congrArg (integral volume) (funext fun y ↦ ?_)
  by_cases hy : y ∈ Set.Iic (c / h)
  · have hle : 0 ≤ c - h * y := sub_nonneg.mpr (by rw [mul_comm]; exact (le_div_iff₀ hh).mp hy)
    rw [Set.indicator_of_mem hy, max_eq_left hle]
  · have hlt : c - h * y < 0 :=
      sub_neg.mpr (by rw [mul_comm]; exact (div_lt_iff₀ hh).mp (lt_of_not_ge hy))
    rw [Set.indicator_of_notMem hy, max_eq_right hlt.le, zero_mul]

/-! ### Section 3.2: KDE Rockafellar–Uryasev CVaR identity -/

private lemma posPart_sub_mul_scaledKernel_eq {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ}
    (hh : 0 < h) (c₀ α y : ℝ) :
    scaledKernel k h (y - c₀) * max (y - α) 0 =
      h⁻¹ * (Set.Iic ((c₀ - α) / h)).indicator
        (fun u ↦ ((c₀ - α) - h * u) * k u) ((c₀ - y) / h) := by
  have hmem : (c₀ - y) / h ∈ Set.Iic ((c₀ - α) / h) ↔ α ≤ y := by
    rw [Set.mem_Iic, div_le_div_iff_of_pos_right hh]
    constructor <;> intro hle <;> linarith
  by_cases hy : α ≤ y
  · rw [Set.indicator_of_mem (hmem.mpr hy), max_eq_left (sub_nonneg.mpr hy), scaledKernel_apply]
    have heven : k ((y - c₀) / h) = k ((c₀ - y) / h) := by
      rw [hk.even ((y - c₀) / h)]
      congr 1
      ring
    rw [heven]
    have hmul : h * ((c₀ - y) / h) = c₀ - y := mul_div_cancel₀ _ hh.ne'
    rw [hmul]
    ring
  · rw [Set.indicator_of_notMem (mt hmem.mp hy), max_eq_right (sub_nonpos.mpr (le_of_not_ge hy)),
      mul_zero, mul_zero]

private lemma integrable_scaledKernel_sub_mul_posPart {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ}
    (hh : 0 < h) (c₀ α : ℝ) :
    Integrable (fun y ↦ scaledKernel k h (y - c₀) * max (y - α) 0) volume := by
  let g : ℝ → ℝ := (Set.Iic ((c₀ - α) / h)).indicator (fun u ↦ ((c₀ - α) - h * u) * k u)
  have hg_base : Integrable (fun u ↦ ((c₀ - α) - h * u) * k u) volume := by
    have heq : (fun u ↦ ((c₀ - α) - h * u) * k u) =
        fun u ↦ (c₀ - α) * k u - h * (u * k u) := by
      ext u; ring
    rw [heq]
    exact (hk.integrable.const_mul (c₀ - α)).sub (hk.integrable_id_mul.const_mul h)
  have hg : Integrable g volume := hg_base.indicator measurableSet_Iic
  have hcomp : Integrable (fun y ↦ h⁻¹ * g ((c₀ - y) / h)) volume :=
    ((hg.comp_div hh.ne').comp_sub_left c₀).const_mul h⁻¹
  refine hcomp.congr (ae_of_all _ fun y ↦ ?_)
  exact (posPart_sub_mul_scaledKernel_eq hk hh c₀ α y).symm

private lemma integral_scaledKernel_sub_mul_posPart {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ}
    (hh : 0 < h) (c₀ α : ℝ) :
    ∫ y, scaledKernel k h (y - c₀) * max (y - α) 0 = upsilonKernel k h (c₀ - α) := by
  let g : ℝ → ℝ := (Set.Iic ((c₀ - α) / h)).indicator (fun u ↦ ((c₀ - α) - h * u) * k u)
  have heq : (fun y ↦ scaledKernel k h (y - c₀) * max (y - α) 0) =
      fun y ↦ h⁻¹ * g ((c₀ - y) / h) :=
    funext fun y ↦ posPart_sub_mul_scaledKernel_eq hk hh c₀ α y
  rw [heq, integral_const_mul, integral_sub_left_eq_self (fun v ↦ g (v / h)) volume c₀,
    Measure.integral_comp_div g h, abs_of_pos hh, smul_eq_mul, inv_mul_cancel_left₀ hh.ne',
    integral_indicator measurableSet_Iic, upsilonKernel_eq_setIntegral hk hh.ne' (c₀ - α)]

/-- KDE excess-loss integral identity: under `IsPaperKernel k` (Assumptions 1 and 2), `0 < h`,
and `IsProbDist w`,
`∫ y, max (y - α) 0 ∂(weightedKDEMeasure k h w c) = ∑ i, w i * upsilonKernel k h (c i - α)`. -/
theorem integral_posPart_sub_weightedKDEMeasure {κ : Type*} [Fintype κ] {k : ℝ → ℝ}
    (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) {w : κ → ℝ} (hw : IsProbDist w) (c : κ → ℝ)
    (α : ℝ) :
    ∫ y, max (y - α) 0 ∂(weightedKDEMeasure k h w c) =
      ∑ i, w i * upsilonKernel k h (c i - α) := by
  rw [weightedKDEMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal
      (integrable_weightedKDE hk hh w c).aestronglyMeasurable.aemeasurable
      (ae_of_all _ (weightedKDE_nonneg hk hh hw.nonneg c))]
  have heq : (fun y ↦ weightedKDE k h w c y • max (y - α) 0) =
      fun y ↦ ∑ i, w i * (scaledKernel k h (y - c i) * max (y - α) 0) := by
    ext y
    simp only [smul_eq_mul, weightedKDE_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦
    (integrable_scaledKernel_sub_mul_posPart hk hh (c i) α).const_mul (w i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_scaledKernel_sub_mul_posPart hk hh (c i) α]

/-- KDE Rockafellar–Uryasev objective formula: for any confidence level `γ : ℝ`,
`rockafellarUryasevObj (weightedKDEMeasure k h w c) γ α =
  α + (1 - γ)⁻¹ * ∑ i, w i * upsilonKernel k h (c i - α)`. -/
theorem rockafellarUryasevObj_weightedKDEMeasure {κ : Type*} [Fintype κ] {k : ℝ → ℝ}
    (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) {w : κ → ℝ} (hw : IsProbDist w) (c : κ → ℝ)
    (γ α : ℝ) :
    rockafellarUryasevObj (weightedKDEMeasure k h w c) γ α =
      α + (1 - γ)⁻¹ * ∑ i, w i * upsilonKernel k h (c i - α) := by
  rw [rockafellarUryasevObj_apply, integral_posPart_sub_weightedKDEMeasure hk hh hw c α]

/-- Rockafellar–Uryasev variational characterization of Expected Shortfall (`CVaR`) for
`weightedKDEMeasure k h w c` at confidence level `γ ∈ Set.Ioo 0 1`. -/
theorem isLeast_rockafellarUryasevObj_weightedKDEMeasure {κ : Type*} [Fintype κ] {k : ℝ → ℝ}
    (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) {w : κ → ℝ} (hw : IsProbDist w) (c : κ → ℝ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    IsLeast (Set.range (rockafellarUryasevObj (weightedKDEMeasure k h w c) γ))
      (expectedShortfall (weightedKDEMeasure k h w c) γ) := by
  let _ := isProbabilityMeasure_weightedKDEMeasure hk hh hw c
  exact isLeast_range_rockafellarUryasevObj (integrable_id_weightedKDEMeasure hk hh hw c) hγ

/-- Explicit `sInf` formula for Expected Shortfall (`CVaR`) of `weightedKDEMeasure k h w c` in
terms of `upsilonKernel` for `γ ∈ Set.Ioo 0 1`. -/
theorem expectedShortfall_weightedKDEMeasure_eq_sInf {κ : Type*} [Fintype κ] {k : ℝ → ℝ}
    (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) {w : κ → ℝ} (hw : IsProbDist w) (c : κ → ℝ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    expectedShortfall (weightedKDEMeasure k h w c) γ =
      sInf (Set.range fun α ↦ α + (1 - γ)⁻¹ * ∑ i, w i * upsilonKernel k h (c i - α)) := by
  have hleast := isLeast_rockafellarUryasevObj_weightedKDEMeasure hk hh hw c hγ
  have hrange : Set.range (rockafellarUryasevObj (weightedKDEMeasure k h w c) γ) =
      Set.range fun α ↦ α + (1 - γ)⁻¹ * ∑ i, w i * upsilonKernel k h (c i - α) := by
    ext z
    simp only [Set.mem_range]
    constructor <;> rintro ⟨α, rfl⟩ <;> exact ⟨α, by
      simp only [rockafellarUryasevObj_weightedKDEMeasure hk hh hw c γ α]⟩
  rw [← hleast.csInf_eq, hrange]

/-- At confidence level `γ = 0`, Expected Shortfall of `weightedKDEMeasure k h w c` reduces to the
weighted sample expectation `∑ i, w i * c i`. -/
theorem expectedShortfall_weightedKDEMeasure_zero {κ : Type*} [Fintype κ] {k : ℝ → ℝ}
    (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) {w : κ → ℝ} (hw : IsProbDist w) (c : κ → ℝ) :
    expectedShortfall (weightedKDEMeasure k h w c) 0 = ∑ i, w i * c i := by
  let _ := isProbabilityMeasure_weightedKDEMeasure hk hh hw c
  rw [expectedShortfall_zero, integral_id_weightedKDEMeasure hk hh hw c]

/-- KDE Rockafellar–Uryasev objective formula `\eqref{F_P^gamma_approx}` expressed directly in
terms of `kernelPsi`:
`rockafellarUryasevObj (weightedKDEMeasure k h w c) γ α =
  α + (1 - γ)⁻¹ * ∑ i, w i * (h * kernelPsi k ((c i - α) / h))`. -/
theorem rockafellarUryasevObj_weightedKDEMeasure_eq_kernelPsi {κ : Type*} [Fintype κ] {k : ℝ → ℝ}
    (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) {w : κ → ℝ} (hw : IsProbDist w) (c : κ → ℝ)
    (γ α : ℝ) :
    rockafellarUryasevObj (weightedKDEMeasure k h w c) γ α =
      α + (1 - γ)⁻¹ * ∑ i, w i * (h * kernelPsi k ((c i - α) / h)) := by
  rw [rockafellarUryasevObj_weightedKDEMeasure hk hh hw c γ α]
  simp only [upsilonKernel_apply]

/-! ### Section 3.2: `\eqref{VaR}`, `\eqref{CVaR}`, and Coherence for Weighted KDE Measures -/

/-- Every singleton has zero `weightedKDEMeasure` mass, as `weightedKDEMeasure` has a density
with respect to Lebesgue measure. -/
theorem weightedKDEMeasure_singleton_eq_zero {κ : Type*} [Fintype κ] (k : ℝ → ℝ) (h : ℝ)
    (w c : κ → ℝ) (α : ℝ) :
    weightedKDEMeasure k h w c {α} = 0 := by
  rw [weightedKDEMeasure_def]
  exact withDensity_absolutelyContinuous _ _ Real.volume_singleton

/-- Explicit cumulative distribution function of `weightedKDEMeasure k h w c` under Assumptions 1
and 2 (`IsPaperKernel k`), `0 < h`, and `IsProbDist w`. -/
theorem cdf_weightedKDEMeasure_eq {κ : Type*} [Fintype κ] {k : ℝ → ℝ} (hk : IsPaperKernel k)
    {h : ℝ} (hh : 0 < h) {w : κ → ℝ} (hw : IsProbDist w) (c : κ → ℝ) (α : ℝ) :
    cdf (weightedKDEMeasure k h w c) α = ∑ i, w i * kernelCdf k ((α - c i) / h) := by
  let _ := isProbabilityMeasure_weightedKDEMeasure hk hh hw c
  rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic, weightedKDEMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal
      (integrable_weightedKDE hk hh w c).aestronglyMeasurable.aemeasurable
      (ae_of_all _ (weightedKDE_nonneg hk hh hw.nonneg c))]
  have heq : (fun y ↦ weightedKDE k h w c y • (Set.Iic α).indicator (1 : ℝ → ℝ) y) =
      fun y ↦ ∑ i, w i * (Set.Iic α).indicator (fun y ↦ scaledKernel k h (y - c i)) y := by
    ext y
    simp only [smul_eq_mul, weightedKDE_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hy : y ∈ Set.Iic α <;> simp [hy]
  have hint : ∀ i, Integrable (fun y ↦ (Set.Iic α).indicator
      (fun y ↦ scaledKernel k h (y - c i)) y) volume := fun i ↦
    ((integrable_scaledKernel hk.integrable hh).comp_sub_right (c i)).indicator
      measurableSet_Iic
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦ (hint i).const_mul (w i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  have hcomp : (Set.Iic α).indicator (fun y ↦ scaledKernel k h (y - c i)) =
      fun y ↦ h⁻¹ * (Set.Iic ((α - c i) / h)).indicator k ((y - c i) / h) := by
    ext y
    have hmem : (y - c i) / h ∈ Set.Iic ((α - c i) / h) ↔ y ∈ Set.Iic α := by
      rw [Set.mem_Iic, Set.mem_Iic, div_le_div_iff_of_pos_right hh]
      constructor <;> intro hle <;> linarith
    by_cases hy : y ∈ Set.Iic α
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hmem.mpr hy), scaledKernel_apply]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hmem.mp hy), mul_zero]
  rw [hcomp, integral_const_mul,
    integral_sub_right_eq_self (fun v ↦ (Set.Iic ((α - c i) / h)).indicator k (v / h)) (c i),
    Measure.integral_comp_div ((Set.Iic ((α - c i) / h)).indicator k) h, abs_of_pos hh,
    smul_eq_mul, inv_mul_cancel_left₀ hh.ne', integral_indicator measurableSet_Iic,
    ← kernelCdf_apply]

/-- Variational definition `\eqref{VaR}` (`3.tex:71`) of `valueAtRisk` for
`weightedKDEMeasure k h w c` at confidence level `γ ∈ Set.Ioo 0 1`. -/
theorem isLeast_valueAtRisk_weightedKDEMeasure {κ : Type*} [Fintype κ] (k : ℝ → ℝ) (h : ℝ)
    (w c : κ → ℝ) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    IsLeast {α : ℝ | γ ≤ cdf (weightedKDEMeasure k h w c) α}
      (valueAtRisk (weightedKDEMeasure k h w c) γ) := by
  rw [valueAtRisk_apply, Measure.setOf_le_cdf_eq_Ici (weightedKDEMeasure k h w c) hγ.1 hγ.2]
  exact isLeast_Ici

/-- Explicit `\eqref{VaR}` (`3.tex:71`) characterization of `valueAtRisk` for
`weightedKDEMeasure k h w c` in terms of `kernelCdf`, for `γ ∈ Set.Ioo 0 1`. -/
theorem isLeast_valueAtRisk_weightedKDEMeasure_kernelCdf {κ : Type*} [Fintype κ] {k : ℝ → ℝ}
    (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) {w : κ → ℝ} (hw : IsProbDist w) (c : κ → ℝ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    IsLeast {α : ℝ | γ ≤ ∑ i, w i * kernelCdf k ((α - c i) / h)}
      (valueAtRisk (weightedKDEMeasure k h w c) γ) := by
  have hset : {α : ℝ | γ ≤ ∑ i, w i * kernelCdf k ((α - c i) / h)} =
      {α : ℝ | γ ≤ cdf (weightedKDEMeasure k h w c) α} := by
    ext α
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, cdf_weightedKDEMeasure_eq hk hh hw c α]
  rw [hset]
  exact isLeast_valueAtRisk_weightedKDEMeasure k h w c hγ

/-- Galois characterization of `valueAtRisk` for `weightedKDEMeasure k h w c` at
`γ ∈ Set.Ioo 0 1`. -/
theorem valueAtRisk_weightedKDEMeasure_le_iff {κ : Type*} [Fintype κ] (k : ℝ → ℝ) (h : ℝ)
    (w c : κ → ℝ) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (α : ℝ) :
    valueAtRisk (weightedKDEMeasure k h w c) γ ≤ α ↔
      γ ≤ cdf (weightedKDEMeasure k h w c) α := by
  rw [valueAtRisk_apply]
  exact Measure.quantile_le_iff (weightedKDEMeasure k h w c) hγ.1 hγ.2

/-- Attainment of the confidence level `γ ∈ Set.Ioo 0 1` by the CDF at `valueAtRisk` for
`weightedKDEMeasure k h w c`. -/
theorem cdf_valueAtRisk_weightedKDEMeasure {κ : Type*} [Fintype κ] {k : ℝ → ℝ}
    (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) {w : κ → ℝ} (hw : IsProbDist w) (c : κ → ℝ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    cdf (weightedKDEMeasure k h w c) (valueAtRisk (weightedKDEMeasure k h w c) γ) = γ := by
  let _ := isProbabilityMeasure_weightedKDEMeasure hk hh hw c
  rw [valueAtRisk_apply]
  exact Measure.cdf_quantile' (weightedKDEMeasure k h w c) hγ.1 hγ.2
    (weightedKDEMeasure_singleton_eq_zero k h w c _)

/-- Totalized value of `valueAtRisk` for `weightedKDEMeasure k h w c` at nonpositive confidence
levels `γ ≤ 0`. In particular, for `γ = 0`, `{α : ℝ | 0 ≤ cdf P α} = Set.univ` has no real
minimum for globally positive kernels, and `valueAtRisk P 0 = 0` by totalization
(`MeasureTheory.Measure.quantile_of_nonpos`). -/
theorem valueAtRisk_weightedKDEMeasure_nonpos {κ : Type*} [Fintype κ] (k : ℝ → ℝ) (h : ℝ)
    (w c : κ → ℝ) {γ : ℝ} (hγ : γ ≤ 0) :
    valueAtRisk (weightedKDEMeasure k h w c) γ = 0 := by
  rw [valueAtRisk_apply]
  exact Measure.quantile_of_nonpos (weightedKDEMeasure k h w c) hγ

/-- Conditional Value-at-Risk formula `\eqref{CVaR}` (`3.tex:77`) for `weightedKDEMeasure k h w c`
at `γ ∈ Set.Ioo 0 1`, in terms of tail excess loss above `valueAtRisk`. -/
theorem expectedShortfall_weightedKDEMeasure_eq_valueAtRisk_add {κ : Type*} [Fintype κ]
    {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) {w : κ → ℝ} (hw : IsProbDist w)
    (c : κ → ℝ) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    expectedShortfall (weightedKDEMeasure k h w c) γ =
      valueAtRisk (weightedKDEMeasure k h w c) γ + (1 - γ)⁻¹ *
        ∫ y, max (y - valueAtRisk (weightedKDEMeasure k h w c) γ) 0
          ∂(weightedKDEMeasure k h w c) := by
  let _ := isProbabilityMeasure_weightedKDEMeasure hk hh hw c
  rw [← rockafellarUryasevObj_valueAtRisk (integrable_id_weightedKDEMeasure hk hh hw c) hγ,
    rockafellarUryasevObj_apply]

/-- Closed-form `\eqref{CVaR}` (`3.tex:77`) for `weightedKDEMeasure k h w c` at `γ ∈ Set.Ioo 0 1`,
expressed using `upsilonKernel`. -/
theorem expectedShortfall_weightedKDEMeasure_eq_valueAtRisk_add_upsilonKernel {κ : Type*}
    [Fintype κ] {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) {w : κ → ℝ}
    (hw : IsProbDist w) (c : κ → ℝ) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    expectedShortfall (weightedKDEMeasure k h w c) γ =
      valueAtRisk (weightedKDEMeasure k h w c) γ + (1 - γ)⁻¹ *
        ∑ i, w i * upsilonKernel k h (c i - valueAtRisk (weightedKDEMeasure k h w c) γ) := by
  rw [expectedShortfall_weightedKDEMeasure_eq_valueAtRisk_add hk hh hw c hγ,
    integral_posPart_sub_weightedKDEMeasure hk hh hw c]

/-- For `γ ∈ Set.Ioo 0 1`, `expectedShortfall` dominates `valueAtRisk` for
`weightedKDEMeasure k h w c` (`3.tex:79-80`). -/
theorem valueAtRisk_weightedKDEMeasure_le_expectedShortfall {κ : Type*} [Fintype κ] {k : ℝ → ℝ}
    (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) {w : κ → ℝ} (hw : IsProbDist w) (c : κ → ℝ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    valueAtRisk (weightedKDEMeasure k h w c) γ ≤
      expectedShortfall (weightedKDEMeasure k h w c) γ := by
  let _ := isProbabilityMeasure_weightedKDEMeasure hk hh hw c
  exact valueAtRisk_le_expectedShortfall (integrable_id_weightedKDEMeasure hk hh hw c) hγ

/-- Coherence of `l1ExpectedShortfall` on `Lp ℝ 1 (weightedKDEMeasure k h w c)` for
`γ ∈ Set.Ioo 0 1` (`3.tex:79-80`). -/
theorem isCoherentRiskMeasure_l1ExpectedShortfall_weightedKDEMeasure {κ : Type*} [Fintype κ]
    {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) {w : κ → ℝ} (hw : IsProbDist w)
    (c : κ → ℝ) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) :
    let _ := isProbabilityMeasure_weightedKDEMeasure hk hh hw c
    IsCoherentRiskMeasure (Lp.const 1 (weightedKDEMeasure k h w c) (1 : ℝ))
      (l1ExpectedShortfall (weightedKDEMeasure k h w c) γ) := by
  let _ := isProbabilityMeasure_weightedKDEMeasure hk hh hw c
  exact isCoherentRiskMeasure_l1ExpectedShortfall hγ

/-! ### Section 3.2: Properties of `kernelCdf` and `upsilonKernel` (Proposition `Upsilon_Prop`) -/

/-- `kernelCdf k c` is nonnegative for every `IsPaperKernel k` and `c : ℝ`. -/
theorem kernelCdf_nonneg {k : ℝ → ℝ} (hk : IsPaperKernel k) (c : ℝ) : 0 ≤ kernelCdf k c :=
  setIntegral_nonneg measurableSet_Iic fun y _ ↦ hk.nonneg y

/-- `kernelCdf k c ≤ 1` for every `IsPaperKernel k` and `c : ℝ`. -/
theorem kernelCdf_le_one {k : ℝ → ℝ} (hk : IsPaperKernel k) (c : ℝ) : kernelCdf k c ≤ 1 := by
  rw [kernelCdf_apply, ← hk.integral_eq_one]
  exact setIntegral_le_integral hk.integrable (ae_of_all _ hk.nonneg)

/-- `kernelCdf k` is monotone nondecreasing on `ℝ` for every `IsPaperKernel k`. -/
theorem monotone_kernelCdf {k : ℝ → ℝ} (hk : IsPaperKernel k) : Monotone (kernelCdf k) := by
  intro a b hab
  exact setIntegral_mono_set hk.integrable.integrableOn (ae_of_all _ hk.nonneg)
    (ae_of_all _ (Set.Iic_subset_Iic.mpr hab))

private lemma integrable_max_sub_mul {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ}
    (hh : 0 < h) (c : ℝ) :
    Integrable (fun y ↦ max (c - h * y) 0 * k y) volume := by
  have heq : (fun y ↦ max (c - h * y) 0 * k y) =
      (Set.Iic (c / h)).indicator (fun y ↦ (c - h * y) * k y) := by
    ext y
    by_cases hy : y ∈ Set.Iic (c / h)
    · have hle : 0 ≤ c - h * y := sub_nonneg.mpr (by rw [mul_comm]; exact (le_div_iff₀ hh).mp hy)
      rw [Set.indicator_of_mem hy, max_eq_left hle]
    · have hlt : c - h * y < 0 :=
        sub_neg.mpr (by rw [mul_comm]; exact (div_lt_iff₀ hh).mp (lt_of_not_ge hy))
      rw [Set.indicator_of_notMem hy, max_eq_right hlt.le, zero_mul]
  have hbase : Integrable (fun y ↦ (c - h * y) * k y) volume := by
    have : (fun y ↦ (c - h * y) * k y) = fun y ↦ c * k y - h * (y * k y) :=
      funext fun y ↦ by ring
    rw [this]
    exact (hk.integrable.const_mul c).sub (hk.integrable_id_mul.const_mul h)
  exact heq ▸ hbase.indicator measurableSet_Iic

private lemma setIntegral_Iic_split {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Set.Iic b) volume) :
    ∫ y in Set.Iic b, f y = (∫ y in Set.Iic a, f y) + ∫ y in Set.Ioc a b, f y := by
  have hunion : Set.Iic a ∪ Set.Ioc a b = Set.Iic b := by
    ext y
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc]
    constructor
    · rintro (hy | ⟨_, hy⟩)
      · exact hy.trans hab
      · exact hy
    · intro hy
      rcases le_or_gt y a with hya | hya
      · exact Or.inl hya
      · exact Or.inr ⟨hya, hy⟩
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) :=
    Set.disjoint_left.mpr fun y hy1 hy2 ↦ not_lt_of_ge hy1 hy2.1
  rw [← hunion, setIntegral_union hdisj measurableSet_Ioc
    (hf.mono_set (Set.Iic_subset_Iic.mpr hab)) (hf.mono_set Set.Ioc_subset_Iic_self)]

private lemma abs_upsilonKernel_sub_taylor_le {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ}
    (hh : 0 < h) {M : ℝ} (hM : 0 ≤ M) (hkM : ∀ y, k y ≤ M) (c c' : ℝ) :
    |upsilonKernel k h c' - upsilonKernel k h c - (c' - c) * kernelCdf k (c / h)| ≤
      (M / h) * (c' - c) ^ 2 := by
  rcases lt_trichotomy c c' with hlt | rfl | hgt
  · have hsub : Set.Iic (c / h) ⊆ Set.Iic (c' / h) :=
      Set.Iic_subset_Iic.mpr (div_le_div_of_nonneg_right hlt.le hh.le)
    have hsplit : upsilonKernel k h c' - upsilonKernel k h c =
        (c' - c) * kernelCdf k (c / h) + ∫ y in Set.Ioc (c / h) (c' / h), (c' - h * y) * k y := by
      rw [upsilonKernel_eq_setIntegral hk hh.ne' c', upsilonKernel_eq_setIntegral hk hh.ne' c]
      have hint_c' : IntegrableOn (fun y ↦ (c' - h * y) * k y) (Set.Iic (c' / h)) volume := by
        have : (fun y ↦ (c' - h * y) * k y) = fun y ↦ c' * k y - h * (y * k y) :=
          funext fun y ↦ by ring
        rw [this]
        exact (hk.integrable.integrableOn.const_mul c').sub
          (hk.integrable_id_mul.integrableOn.const_mul h)
      have hint_c : IntegrableOn (fun y ↦ (c - h * y) * k y) (Set.Iic (c / h)) volume := by
        have : (fun y ↦ (c - h * y) * k y) = fun y ↦ c * k y - h * (y * k y) :=
          funext fun y ↦ by ring
        rw [this]
        exact (hk.integrable.integrableOn.const_mul c).sub
          (hk.integrable_id_mul.integrableOn.const_mul h)
      rw [setIntegral_Iic_split (div_le_div_of_nonneg_right hlt.le hh.le) hint_c']
      have hsub_int :
          (∫ y in Set.Iic (c / h), (c' - h * y) * k y) -
            ∫ y in Set.Iic (c / h), (c - h * y) * k y = (c' - c) * kernelCdf k (c / h) := by
        rw [← integral_sub (hint_c'.mono_set hsub) hint_c, kernelCdf_apply, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Iic fun y _ ↦ ?_
        ring
      linarith
    rw [hsplit, add_sub_cancel_left]
    have hnn : 0 ≤ ∫ y in Set.Ioc (c / h) (c' / h), (c' - h * y) * k y := by
      refine setIntegral_nonneg measurableSet_Ioc fun y hy ↦ ?_
      have hhy : h * y ≤ c' := by rw [mul_comm]; exact (le_div_iff₀ hh).mp hy.2
      exact mul_nonneg (sub_nonneg.mpr hhy) (hk.nonneg y)
    have hle : ∫ y in Set.Ioc (c / h) (c' / h), (c' - h * y) * k y ≤
        ∫ _ in Set.Ioc (c / h) (c' / h), (c' - c) * M := by
      refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioc fun y hy ↦ ?_
      · have : (fun y ↦ (c' - h * y) * k y) = fun y ↦ c' * k y - h * (y * k y) :=
          funext fun y ↦ by ring
        rw [this]
        exact (hk.integrable.integrableOn.const_mul c').sub
          (hk.integrable_id_mul.integrableOn.const_mul h)
      · have hy1 : c ≤ h * y := by rw [mul_comm]; exact (div_le_iff₀ hh).mp hy.1.le
        have hcy : 0 ≤ c' - h * y :=
          sub_nonneg.mpr (by rw [mul_comm]; exact (le_div_iff₀ hh).mp hy.2)
        calc (c' - h * y) * k y ≤ (c' - h * y) * M := mul_le_mul_of_nonneg_left (hkM y) hcy
          _ ≤ (c' - c) * M := mul_le_mul_of_nonneg_right (by linarith) hM
    rw [abs_of_nonneg hnn]
    refine hle.trans_eq ?_
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (div_le_div_of_nonneg_right hlt.le hh.le)),
      smul_eq_mul]
    field_simp [hh.ne']
  · simp
  · have hsub : Set.Iic (c' / h) ⊆ Set.Iic (c / h) :=
      Set.Iic_subset_Iic.mpr (div_le_div_of_nonneg_right hgt.le hh.le)
    have hsplit : upsilonKernel k h c' - upsilonKernel k h c - (c' - c) * kernelCdf k (c / h) =
        ∫ y in Set.Ioc (c' / h) (c / h), (h * y - c') * k y := by
      rw [upsilonKernel_eq_setIntegral hk hh.ne' c', upsilonKernel_eq_setIntegral hk hh.ne' c]
      have hint_c : IntegrableOn (fun y ↦ (c - h * y) * k y) (Set.Iic (c / h)) volume := by
        have : (fun y ↦ (c - h * y) * k y) = fun y ↦ c * k y - h * (y * k y) :=
          funext fun y ↦ by ring
        rw [this]
        exact (hk.integrable.integrableOn.const_mul c).sub
          (hk.integrable_id_mul.integrableOn.const_mul h)
      have hint_c' : IntegrableOn (fun y ↦ (c' - h * y) * k y) (Set.Iic (c' / h)) volume := by
        have : (fun y ↦ (c' - h * y) * k y) = fun y ↦ c' * k y - h * (y * k y) :=
          funext fun y ↦ by ring
        rw [this]
        exact (hk.integrable.integrableOn.const_mul c').sub
          (hk.integrable_id_mul.integrableOn.const_mul h)
      have hkc : kernelCdf k (c / h) =
          kernelCdf k (c' / h) + ∫ y in Set.Ioc (c' / h) (c / h), k y := by
        rw [kernelCdf_apply, kernelCdf_apply,
          setIntegral_Iic_split (div_le_div_of_nonneg_right hgt.le hh.le)
            hk.integrable.integrableOn]
      have hc_split : ∫ y in Set.Iic (c / h), (c - h * y) * k y =
          (∫ y in Set.Ioc (c' / h) (c / h), (c - h * y) * k y) +
            ∫ y in Set.Iic (c' / h), (c - h * y) * k y := by
        rw [setIntegral_Iic_split (div_le_div_of_nonneg_right hgt.le hh.le) hint_c, add_comm]
      have hi1 : (∫ y in Set.Iic (c' / h), (c' - h * y) * k y) -
          ∫ y in Set.Iic (c' / h), (c - h * y) * k y = (c' - c) * kernelCdf k (c' / h) := by
        rw [← integral_sub hint_c' (hint_c.mono_set hsub), kernelCdf_apply, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Iic fun y _ ↦ ?_
        ring
      have hi2 : ∫ y in Set.Ioc (c' / h) (c / h), (h * y - c') * k y =
          -(∫ y in Set.Ioc (c' / h) (c / h), (c - h * y) * k y) -
            (c' - c) * ∫ y in Set.Ioc (c' / h) (c / h), k y := by
        have hint1 : IntegrableOn (fun y ↦ -((c - h * y) * k y))
            (Set.Ioc (c' / h) (c / h)) volume :=
          (hint_c.mono_set Set.Ioc_subset_Iic_self).neg
        have hint2 : IntegrableOn (fun y ↦ (c' - c) * k y) (Set.Ioc (c' / h) (c / h)) volume :=
          hk.integrable.integrableOn.const_mul (c' - c)
        rw [← integral_const_mul, ← integral_neg, ← integral_sub hint1 hint2]
        refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
        ring
      rw [hc_split, hkc]
      linarith
    rw [hsplit]
    have hnn : 0 ≤ ∫ y in Set.Ioc (c' / h) (c / h), (h * y - c') * k y := by
      refine setIntegral_nonneg measurableSet_Ioc fun y hy ↦ ?_
      have hhy : c' ≤ h * y := by rw [mul_comm]; exact (div_le_iff₀ hh).mp hy.1.le
      exact mul_nonneg (sub_nonneg.mpr hhy) (hk.nonneg y)
    have hle : ∫ y in Set.Ioc (c' / h) (c / h), (h * y - c') * k y ≤
        ∫ _ in Set.Ioc (c' / h) (c / h), (c - c') * M := by
      refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioc fun y hy ↦ ?_
      · have : (fun y ↦ (h * y - c') * k y) = fun y ↦ h * (y * k y) - c' * k y :=
          funext fun y ↦ by ring
        rw [this]
        exact (hk.integrable_id_mul.integrableOn.const_mul h).sub
          (hk.integrable.integrableOn.const_mul c')
      · have hy1 : c' ≤ h * y := by rw [mul_comm]; exact (div_le_iff₀ hh).mp hy.1.le
        have hy2 : h * y ≤ c := by rw [mul_comm]; exact (le_div_iff₀ hh).mp hy.2
        calc (h * y - c') * k y ≤ (h * y - c') * M :=
              mul_le_mul_of_nonneg_left (hkM y) (sub_nonneg.mpr hy1)
          _ ≤ (c - c') * M := mul_le_mul_of_nonneg_right (by linarith) hM
    rw [abs_of_nonneg hnn]
    refine hle.trans_eq ?_
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (div_le_div_of_nonneg_right hgt.le hh.le)),
      smul_eq_mul]
    field_simp [hh.ne']
    ring

/-- Differentiability of `upsilonKernel k h`: for every `IsPaperKernel k` (Assumptions 1 and 2),
`0 < h`, and `c : ℝ`, `HasDerivAt (upsilonKernel k h) (kernelCdf k (c / h)) c`. -/
theorem hasDerivAt_upsilonKernel {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h)
    (c : ℝ) :
    HasDerivAt (upsilonKernel k h) (kernelCdf k (c / h)) c := by
  obtain ⟨M₀, hkM₀⟩ := hk.exists_le
  set M := max M₀ 0
  have hM : 0 ≤ M := le_max_right M₀ 0
  have hkM : ∀ y, k y ≤ M := fun y ↦ (hkM₀ y).trans (le_max_left M₀ 0)
  rw [hasDerivAt_iff_tendsto]
  refine squeeze_zero (g := fun c' ↦ (M / h) * |c' - c|)
    (fun c' ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
    (fun c' ↦ ?_) ?_
  · have hbound := abs_upsilonKernel_sub_taylor_le hk hh hM hkM c c'
    rw [Real.norm_eq_abs, smul_eq_mul, Real.norm_eq_abs]
    by_cases hcc' : c' - c = 0
    · simp [hcc']
    · have hpos : 0 < |c' - c| := abs_pos.mpr hcc'
      calc |c' - c|⁻¹ *
            |upsilonKernel k h c' - upsilonKernel k h c - (c' - c) * kernelCdf k (c / h)|
          ≤ |c' - c|⁻¹ * ((M / h) * (c' - c) ^ 2) :=
            mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hpos.le)
        _ = (M / h) * |c' - c| := by
            calc |c' - c|⁻¹ * ((M / h) * (c' - c) ^ 2)
                = (M / h) * (|c' - c|⁻¹ * (|c' - c| * |c' - c|)) := by
                  rw [← sq_abs (c' - c), sq]; ring
              _ = (M / h) * |c' - c| := by rw [inv_mul_cancel_left₀ hpos.ne']
  · have hcont : Continuous fun c' : ℝ ↦ (M / h) * |c' - c| := by fun_prop
    simpa using hcont.tendsto c

/-- Explicit formula for `deriv (upsilonKernel k h) c`. -/
theorem deriv_upsilonKernel_eq_kernelCdf {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h)
    (c : ℝ) :
    deriv (upsilonKernel k h) c = kernelCdf k (c / h) :=
  (hasDerivAt_upsilonKernel hk hh c).deriv

/-- Nonnegativity of the derivative of `upsilonKernel k h` under `IsPaperKernel k`
(Assumptions 1 and 2) and `0 < h` (Proposition `\label{Upsilon_Prop}` part (a)). -/
theorem deriv_upsilonKernel_nonneg {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h)
    (c : ℝ) :
    0 ≤ deriv (upsilonKernel k h) c := by
  rw [deriv_upsilonKernel_eq_kernelCdf hk hh c]
  exact kernelCdf_nonneg hk (c / h)

/-- Monotonicity of `upsilonKernel k h` under `IsPaperKernel k` (Assumptions 1 and 2) and `0 < h`.
-/
theorem monotone_upsilonKernel {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) :
    Monotone (upsilonKernel k h) :=
  monotone_of_deriv_nonneg (fun c ↦ (hasDerivAt_upsilonKernel hk hh c).differentiableAt)
    (deriv_upsilonKernel_nonneg hk hh)

/-- Convexity of `upsilonKernel k h` on `Set.univ` under `IsPaperKernel k`
(Assumptions 1 and 2) and `0 < h` (Proposition `\label{Upsilon_Prop}` part (b)). -/
theorem convexOn_upsilonKernel {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h) :
    ConvexOn ℝ Set.univ (upsilonKernel k h) := by
  have hint := integrable_max_sub_mul hk hh
  refine ⟨convex_univ, fun c₁ _ c₂ _ a b ha hb hab ↦ ?_⟩
  rw [upsilonKernel_eq_integral_max hk hh (a • c₁ + b • c₂),
    upsilonKernel_eq_integral_max hk hh c₁, upsilonKernel_eq_integral_max hk hh c₂]
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hint c₁).const_mul a) ((hint c₂).const_mul b)]
  refine integral_mono (hint (a * c₁ + b * c₂))
    (((hint c₁).const_mul a).add ((hint c₂).const_mul b)) fun y ↦ ?_
  have hmax_le : max ((a * c₁ + b * c₂) - h * y) 0 ≤
      a * max (c₁ - h * y) 0 + b * max (c₂ - h * y) 0 := by
    refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
      (mul_nonneg hb (le_max_right _ _)))
    calc a * c₁ + b * c₂ - h * y
        = a * (c₁ - h * y) + b * (c₂ - h * y) := by
          calc a * c₁ + b * c₂ - h * y
              = a * c₁ + b * c₂ - (a + b) * (h * y) := by rw [hab, one_mul]
            _ = a * (c₁ - h * y) + b * (c₂ - h * y) := by ring
      _ ≤ a * max (c₁ - h * y) 0 + b * max (c₂ - h * y) 0 :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  calc max (a * c₁ + b * c₂ - h * y) 0 * k y
      ≤ (a * max (c₁ - h * y) 0 + b * max (c₂ - h * y) 0) * k y :=
        mul_le_mul_of_nonneg_right hmax_le (hk.nonneg y)
    _ = a * (max (c₁ - h * y) 0 * k y) + b * (max (c₂ - h * y) 0 * k y) := by ring

private lemma upsilonKernel_ge_max {k : ℝ → ℝ} (hk : IsPaperKernel k) {h : ℝ} (hh : 0 < h)
    (c : ℝ) :
    max c 0 ≤ upsilonKernel k h c := by
  rw [upsilonKernel_eq_integral_max hk hh c]
  refine max_le ?_ (integral_nonneg fun y ↦ mul_nonneg (le_max_right _ _) (hk.nonneg y))
  have heq : (fun y ↦ (c - h * y) * k y) = fun y ↦ c * k y - h * (y * k y) :=
    funext fun y ↦ by ring
  have hint : Integrable (fun y ↦ (c - h * y) * k y) volume :=
    heq ▸ (hk.integrable.const_mul c).sub (hk.integrable_id_mul.const_mul h)
  have hc : ∫ y, (c - h * y) * k y = c := by
    rw [heq, integral_sub (hk.integrable.const_mul c) (hk.integrable_id_mul.const_mul h),
      integral_const_mul, integral_const_mul, hk.integral_eq_one, hk.integral_id_mul_eq_zero]
    ring
  calc c = ∫ y, (c - h * y) * k y := hc.symm
    _ ≤ ∫ y, max (c - h * y) 0 * k y :=
        integral_mono hint (integrable_max_sub_mul hk hh c) fun y ↦
          mul_le_mul_of_nonneg_right (le_max_left _ _) (hk.nonneg y)

/-- At confidence level `γ = 0`, if the smoothing kernel `k` has lower-bounded support
(`∀ y < -M, k y = 0`), then the Rockafellar–Uryasev objective for `weightedKDEMeasure k h w c`
attains its global minimum `expectedShortfall (weightedKDEMeasure k h w c) 0` at
`α = Finset.univ.inf' _ c - h * max M 0`. -/
theorem isLeast_rockafellarUryasevObj_weightedKDEMeasure_zero {κ : Type*} [Fintype κ]
    {k : ℝ → ℝ} (hk : IsPaperKernel k) {M : ℝ} (hkM : ∀ y < -M, k y = 0) {h : ℝ} (hh : 0 < h)
    {w : κ → ℝ} (hw : IsProbDist w) (c : κ → ℝ) :
    IsLeast (Set.range (rockafellarUryasevObj (weightedKDEMeasure k h w c) 0))
      (expectedShortfall (weightedKDEMeasure k h w c) 0) := by
  have hsum_α : ∀ α : ℝ, ∑ i, w i * α = α := fun α ↦ by
    rw [← Finset.sum_mul, hw.sum_eq_one, one_mul]
  refine ⟨?_, ?_⟩
  · let B : ℝ := max M 0
    have hB_nonneg : 0 ≤ B := le_max_right M 0
    have hM_le_B : M ≤ B := le_max_left M 0
    have hk_gt_B : ∀ y > B, k y = 0 := fun y hy ↦ by
      rw [hk.even y]; exact hkM (-y) (by linarith)
    let cmin : ℝ := Finset.univ.inf' (@Finset.univ_nonempty κ _ hw.nonempty) c
    let α : ℝ := cmin - h * B
    refine ⟨α, ?_⟩
    rw [rockafellarUryasevObj_weightedKDEMeasure hk hh hw c 0 α,
      expectedShortfall_weightedKDEMeasure_zero hk hh hw c]
    have hu : ∀ i : κ, upsilonKernel k h (c i - α) = c i - α := fun i ↦ by
      have hcmin : cmin ≤ c i := Finset.inf'_le c (Finset.mem_univ i)
      have hB_le : B ≤ (c i - α) / h := by
        rw [le_div_iff₀ hh]
        have hα : c i - α = (c i - cmin) + h * B := by dsimp [α]; ring
        nlinarith
      have hcompl : ∀ g : ℝ → ℝ, (∀ y > B, g y = 0) →
          ∫ y in (Set.Iic ((c i - α) / h))ᶜ, g y = 0 := fun g hg ↦
        setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
          rw [Set.mem_compl_iff, Set.mem_Iic, not_le] at hy; exact hg y (lt_of_le_of_lt hB_le hy)
      have hcdf : kernelCdf k ((c i - α) / h) = 1 := by
        have := integral_add_compl (s := Set.Iic ((c i - α) / h)) measurableSet_Iic hk.integrable
        rw [hcompl k hk_gt_B, add_zero, hk.integral_eq_one] at this; exact this
      have hmom : kernelFirstMoment k ((c i - α) / h) = 0 := by
        have := integral_add_compl (s := Set.Iic ((c i - α) / h)) measurableSet_Iic
          hk.integrable_id_mul
        rw [hcompl (fun y ↦ y * k y) (fun y hy ↦ by rw [hk_gt_B y hy, mul_zero]), add_zero,
          hk.integral_id_mul_eq_zero] at this; exact this
      rw [upsilonKernel_eq_decomp k hh.ne' (c i - α), hcdf, hmom, mul_one, mul_zero, sub_zero]
    simp only [sub_zero, inv_one, one_mul, hu]
    have hsplit_sum : (∑ i, w i * α) + ∑ i, w i * (c i - α) = ∑ i, w i * c i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith [hsum_α α]
  · rintro z ⟨α, rfl⟩
    rw [expectedShortfall_weightedKDEMeasure_zero hk hh hw c,
      rockafellarUryasevObj_weightedKDEMeasure hk hh hw c 0 α]
    simp only [sub_zero, inv_one, one_mul]
    have hle : ∑ i, w i * (c i - α) ≤ ∑ i, w i * upsilonKernel k h (c i - α) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        ((le_max_left _ _).trans (upsilonKernel_ge_max hk hh (c i - α))) (hw.nonneg i)
    have hsplit_sum : ∑ i, w i * c i = (∑ i, w i * α) + ∑ i, w i * (c i - α) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith [hsum_α α]

private lemma integrable_max_sub_one_mul {k : ℝ → ℝ} (hk : IsPaperKernel k) (α : ℝ) :
    Integrable (fun y ↦ max (α - y) 0 * k y) volume := by
  have heq : (fun y ↦ max (α - y) 0 * k y) = fun y ↦ max (α - 1 * y) 0 * k y :=
    funext fun y ↦ by ring_nf
  rw [heq]; exact integrable_max_sub_mul hk zero_lt_one α

private lemma add_upsilonKernel_one_neg_eq {k : ℝ → ℝ} (hk : IsPaperKernel k) (α : ℝ) :
    α + upsilonKernel k 1 (-α) = ∫ y, max (α - y) 0 * k y := by
  rw [upsilonKernel_eq_integral_max hk zero_lt_one (-α)]
  have hneg : (∫ y, max (-α - 1 * y) 0 * k y) = ∫ y, max (y - α) 0 * k y := by
    rw [← integral_neg_eq_self (fun y ↦ max (-α - 1 * y) 0 * k y) volume]
    exact congrArg (integral volume) (funext fun y ↦ by rw [← hk.even y]; congr 2; ring)
  have hdiff_eq : (fun y ↦ max (y - α) 0 * k y) =
      fun y ↦ max (α - y) 0 * k y + (y * k y - α * k y) := by
    ext y
    rcases le_or_gt α y with hle | hlt
    · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]; ring
    · rw [max_eq_right (sub_nonpos.mpr hlt.le), max_eq_left (sub_nonneg.mpr hlt.le)]; ring
  have hsub_int : ∫ y, (y * k y - α * k y) = (∫ y, y * k y) - α * ∫ y, k y := by
    rw [integral_sub hk.integrable_id_mul (hk.integrable.const_mul α), integral_const_mul]
  have hsub_int_fun : Integrable (fun y ↦ y * k y - α * k y) volume :=
    hk.integrable_id_mul.sub (hk.integrable.const_mul α)
  rw [hneg, hdiff_eq, integral_add (integrable_max_sub_one_mul hk α) hsub_int_fun,
    hsub_int, hk.integral_id_mul_eq_zero, hk.integral_eq_one]
  ring

/-- For `laplaceKernel` at bandwidth `h = 1`, `α + upsilonKernel laplaceKernel 1 (-α) > 0` for
every real threshold `α : ℝ`. -/
theorem pos_add_upsilonKernel_laplaceKernel (α : ℝ) :
    0 < α + upsilonKernel laplaceKernel 1 (-α) := by
  rw [add_upsilonKernel_one_neg_eq isPaperKernel_laplaceKernel α]
  set s : Set ℝ := Set.Icc (α - 2) (α - 1)
  set c₀ : ℝ := (1 / 2 : ℝ) * Real.exp (-(|α| + 2))
  have hc₀ : 0 < c₀ := by positivity
  have hint_full := integrable_max_sub_one_mul isPaperKernel_laplaceKernel α
  have hset_le : ∫ y in s, max (α - y) 0 * laplaceKernel y ≤
      ∫ y, max (α - y) 0 * laplaceKernel y :=
    setIntegral_le_integral hint_full
      (ae_of_all _ fun y ↦ mul_nonneg (le_max_right _ _) (isPaperKernel_laplaceKernel.nonneg y))
  have hconst_le : ∫ _ in s, c₀ ≤ ∫ y in s, max (α - y) 0 * laplaceKernel y := by
    refine setIntegral_mono_on (integrableOn_const (by simp [s])) hint_full.integrableOn
      measurableSet_Icc fun y hy ↦ ?_
    have h1 : (1 : ℝ) ≤ max (α - y) 0 :=
      (by linarith [hy.2] : (1 : ℝ) ≤ α - y).trans (le_max_left _ _)
    have habs_y : |y| ≤ |α| + 2 := by
      have hdiff : |y - α| ≤ 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have habs_tri : |y| ≤ |α| + |y - α| := by simpa [add_sub_cancel] using abs_add_le α (y - α)
      linarith
    have hk_ge : c₀ ≤ laplaceKernel y := by
      dsimp [c₀]; rw [laplaceKernel_apply]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    simpa only [one_mul] using mul_le_mul h1 hk_ge hc₀.le (le_max_right _ _)
  have hconst_eval : ∫ _ in s, c₀ = c₀ := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
  linarith

/-- Negative witness at `γ = 0`: for the unbounded-support `laplaceKernel`, the Rockafellar–Uryasev
objective at `γ = 0` strictly exceeds `expectedShortfall ... 0` for every real threshold `α : ℝ`,
so the infimum `expectedShortfall ... 0` is not attained over `ℝ`. -/
theorem not_isLeast_rockafellarUryasevObj_laplaceKernel_zero :
    ¬ ∃ α : ℝ,
      rockafellarUryasevObj
          (weightedKDEMeasure laplaceKernel 1 (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 0)) 0 α ≤
        expectedShortfall
          (weightedKDEMeasure laplaceKernel 1 (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 0)) 0 := by
  rintro ⟨α, hle⟩
  have hw : IsProbDist (fun _ : Fin 1 ↦ (1 : ℝ)) := isProbDist_const_one
  rw [rockafellarUryasevObj_weightedKDEMeasure isPaperKernel_laplaceKernel zero_lt_one hw
      (fun _ ↦ 0) 0 α,
    expectedShortfall_weightedKDEMeasure_zero isPaperKernel_laplaceKernel zero_lt_one hw
      (fun _ ↦ 0)] at hle
  simp only [sub_zero, inv_one, one_mul, Finset.univ_unique, Finset.sum_singleton, mul_zero,
    zero_sub] at hle
  linarith [pos_add_upsilonKernel_laplaceKernel α]

/-! ### Section 2.2 & Appendix A.1: Epigraph step, convex composition, and conjugate convexity -/

/-- For a divergence generator `φ : ℝ → EReal` taking `⊤` on negative inputs, its 1D Fenchel
conjugate `TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) φ s` coincides with the supremum over
nonnegative `t ≥ 0`. -/
theorem fenchelConjugate_mul_eq_iSup_nonneg {φ : ℝ → EReal} (hneg : ∀ t < 0, φ t = ⊤) (s : ℝ) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) φ s =
      ⨆ t : {t : ℝ // 0 ≤ t}, ((t.1 * s : ℝ) : EReal) - φ t.1 := by
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm (iSup_le fun t ↦ ?_) (iSup_le fun t ↦ ?_)
  · rcases lt_or_ge t 0 with ht | ht
    · rw [hneg t ht, EReal.sub_top]
      exact bot_le
    · exact le_iSup (fun u : {t : ℝ // 0 ≤ t} ↦ ((u.1 * s : ℝ) : EReal) - φ u.1) ⟨t, ht⟩
  · simpa only [LinearMap.mul_apply'] using
      le_iSup (fun u : ℝ ↦ ((LinearMap.mul ℝ ℝ u s : ℝ) : EReal) - φ u) t.1

/-- If `φ : ℝ → EReal` satisfies `φ t = ⊤` for all `t < 0`, then its 1D Fenchel conjugate
`TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) φ` is monotone nondecreasing on `ℝ`. -/
theorem monotone_fenchelConjugate_of_eq_top_of_neg {φ : ℝ → EReal} (hneg : ∀ t < 0, φ t = ⊤) :
    Monotone (TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) φ) := by
  intro s₁ s₂ hs
  rw [fenchelConjugate_mul_eq_iSup_nonneg hneg s₁, fenchelConjugate_mul_eq_iSup_nonneg hneg s₂]
  refine iSup_mono fun t ↦ ?_
  have hmul : t.1 * s₁ ≤ t.1 * s₂ := mul_le_mul_of_nonneg_left hs t.2
  exact EReal.sub_le_sub (EReal.coe_le_coe_iff.mpr hmul) le_rfl

/-- Epigraph slack-variable reformulation from Section 2.2: if `g : ℝ → EReal` is monotone and
`0 ≤ α i` for all `i`, then minimizing `g (f i)` subject to no slack equals minimizing `g (ι i)`
subject to `f i ≤ ι i`. -/
theorem monotone_iInf_epigraph_slack {κ : Type*} [Fintype κ] {g : ℝ → EReal}
    (hg : Monotone g) {α : κ → EReal} (hα : ∀ i, 0 ≤ α i) (f : κ → ℝ) :
    ∑ i, α i * g (f i) =
      ⨅ ι : {ι : κ → ℝ // ∀ i, f i ≤ ι i}, ∑ i, α i * g (ι.1 i) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ι ↦ Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hg (ι.2 i)) (hα i)
  · exact iInf_le (fun ι : {ι : κ → ℝ // ∀ i, f i ≤ ι i} ↦ ∑ i, α i * g (ι.1 i))
      ⟨f, fun _ ↦ le_rfl⟩

/-- **Convex Composite Lemma** (`Rockafellar [1970, Theorem 5.1]`): if `F : E → EReal` has a
convex real epigraph and never takes the value `⊥`, and `ψ : ℝ → EReal` is monotone and has a
convex real epigraph, then the extended-real composite sending `⊤ ↦ ⊤` has a convex real
epigraph. -/
theorem ereal_convex_comp {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {F : E → EReal} (hF : Convex ℝ {p : E × ℝ | F p.1 ≤ (p.2 : EReal)})
    (hF_bot : ∀ x, F x ≠ ⊥) {ψ : ℝ → EReal} (hψ_mono : Monotone ψ)
    (hψ : Convex ℝ {p : ℝ × ℝ | ψ p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : E × ℝ |
      (match F p.1 with | ⊤ => ⊤ | ⊥ => ⊥ | (r : ℝ) => ψ r) ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rcases p₁ with ⟨x₁, y₁⟩
  rcases p₂ with ⟨x₂, y₂⟩
  simp only [Set.mem_ofPred_eq] at hp₁ hp₂ ⊢
  have hF₁_ne_top : F x₁ ≠ ⊤ := by
    intro htop
    rw [htop] at hp₁
    exact (lt_of_le_of_lt hp₁ (EReal.coe_lt_top y₁)).ne rfl
  have hF₂_ne_top : F x₂ ≠ ⊤ := by
    intro htop
    rw [htop] at hp₂
    exact (lt_of_le_of_lt hp₂ (EReal.coe_lt_top y₂)).ne rfl
  set r₁ : ℝ := (F x₁).toReal
  set r₂ : ℝ := (F x₂).toReal
  have hr₁ : F x₁ = (r₁ : EReal) := (EReal.coe_toReal hF₁_ne_top (hF_bot x₁)).symm
  have hr₂ : F x₂ = (r₂ : EReal) := (EReal.coe_toReal hF₂_ne_top (hF_bot x₂)).symm
  have hF_mem₁ : (x₁, r₁) ∈ {p : E × ℝ | F p.1 ≤ (p.2 : EReal)} := by
    simp only [Set.mem_ofPred_eq, hr₁, le_rfl]
  have hF_mem₂ : (x₂, r₂) ∈ {p : E × ℝ | F p.1 ≤ (p.2 : EReal)} := by
    simp only [Set.mem_ofPred_eq, hr₂, le_rfl]
  have hF_comb := hF hF_mem₁ hF_mem₂ ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hF_comb
  have hF_comb_ne_top : F (a • x₁ + b • x₂) ≠ ⊤ := by
    intro htop
    rw [htop] at hF_comb
    exact (lt_of_le_of_lt hF_comb (EReal.coe_lt_top (a * r₁ + b * r₂))).ne rfl
  set r : ℝ := (F (a • x₁ + b • x₂)).toReal
  have hr : F (a • x₁ + b • x₂) = (r : EReal) :=
    (EReal.coe_toReal hF_comb_ne_top (hF_bot _)).symm
  have hr_le : r ≤ a * r₁ + b * r₂ := by
    rwa [hr, EReal.coe_le_coe_iff] at hF_comb
  have hψ_mem₁ : (r₁, y₁) ∈ {p : ℝ × ℝ | ψ p.1 ≤ (p.2 : EReal)} := by
    simp only [Set.mem_ofPred_eq]
    rw [hr₁] at hp₁
    change ψ r₁ ≤ (y₁ : EReal) at hp₁
    exact hp₁
  have hψ_mem₂ : (r₂, y₂) ∈ {p : ℝ × ℝ | ψ p.1 ≤ (p.2 : EReal)} := by
    simp only [Set.mem_ofPred_eq]
    rw [hr₂] at hp₂
    change ψ r₂ ≤ (y₂ : EReal) at hp₂
    exact hp₂
  have hψ_comb := hψ hψ_mem₁ hψ_mem₂ ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hψ_comb
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  rw [hr]
  change ψ r ≤ ((a * y₁ + b * y₂ : ℝ) : EReal)
  exact (hψ_mono hr_le).trans hψ_comb

/-- Real-valued convex composition lemma: if `F : E → ℝ` is convex on `s` and `ψ : ℝ → ℝ` is
convex and monotone on `Set.univ`, then `x ↦ ψ (F x)` is convex on `s`. -/
theorem convexOn_comp_real {E : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E}
    {F : E → ℝ} {ψ : ℝ → ℝ} (hF : ConvexOn ℝ s F) (hψ : ConvexOn ℝ Set.univ ψ)
    (hψ_mono : Monotone ψ) :
    ConvexOn ℝ s (fun x ↦ ψ (F x)) := by
  refine ⟨hF.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  calc ψ (F (a • x + b • y))
      ≤ ψ (a • F x + b • F y) := hψ_mono (hF.2 hx hy ha hb hab)
    _ ≤ a • ψ (F x) + b • ψ (F y) := hψ.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- **Convex Conjugate Lemma** (`Boyd–Vandenberghe [2004, Section 3.3.1]`): for any bilinear
pairing `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ` and any extended-real function `f : E → EReal`, the real
epigraph of the Fenchel conjugate `TauCeti.fenchelConjugate B f` is convex. -/
theorem convex_epigraph_fenchelConjugate_ereal {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) :
    Convex ℝ {p : F × ℝ | TauCeti.fenchelConjugate B f p.1 ≤ (p.2 : EReal)} :=
  TauCeti.convex_epigraph_fenchelConjugate B f

/-- Specialization of `convex_epigraph_fenchelConjugate_ereal` to the inner product pairing
`innerₗ G` on a real inner product space `G`. -/
theorem convex_epigraph_fenchelConjugate_innerₗ {G : Type*} [SeminormedAddCommGroup G]
    [InnerProductSpace ℝ G] (f : G → EReal) :
    Convex ℝ {p : G × ℝ | TauCeti.fenchelConjugate (innerₗ G) f p.1 ≤ (p.2 : EReal)} :=
  TauCeti.convex_epigraph_fenchelConjugate (innerₗ G) f

/-- Specialization of `convex_epigraph_fenchelConjugate_ereal` to the 1D multiplication pairing
`LinearMap.mul ℝ ℝ` on `ℝ`. -/
theorem convex_epigraph_fenchelConjugate_real (f : ℝ → EReal) :
    Convex ℝ {p : ℝ × ℝ |
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) f p.1 ≤ (p.2 : EReal)} :=
  TauCeti.convex_epigraph_fenchelConjugate (LinearMap.mul ℝ ℝ) f

/-- Real-valued input specialization of `convex_epigraph_fenchelConjugate_innerₗ` for
`f : G → ℝ` embedded into `EReal`. -/
theorem convex_epigraph_fenchelConjugate_coe_innerₗ {G : Type*} [SeminormedAddCommGroup G]
    [InnerProductSpace ℝ G] (f : G → ℝ) :
    Convex ℝ {p : G × ℝ |
      TauCeti.fenchelConjugate (innerₗ G) (fun x ↦ (f x : EReal)) p.1 ≤ (p.2 : EReal)} :=
  TauCeti.convex_epigraph_fenchelConjugate (innerₗ G) (fun x ↦ (f x : EReal))

end Papers.arxiv_2504_01678

end

end
