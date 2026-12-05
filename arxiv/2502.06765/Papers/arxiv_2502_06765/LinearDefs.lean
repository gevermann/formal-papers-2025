module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Yuetian Luo, and
   Rina Foygel Barber, "Are all models wrong? Fundamental limits in distribution-free empirical
   model falsification", arXiv:2502.06765 (2025-06-05), https://arxiv.org/abs/2502.06765.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Papers.arxiv_2502_06765.Defs
public import Papers.arxiv_2502_06765.Regression
public import Papers.arxiv_2502_06765.TighterBounds
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Topology.Instances.Matrix

/-!
# Linear Models, Total Variation Distance, and Truncated ERM Lower Bound

Foundational probability total variation API and linear-model formalization for Section 4.2
(`sec:linear`), Section 3.1 (`sec:extremes`), and Appendix C.3 of
`main.tex` and `supp.tex`:

- **Probability total variation distance**: `tvProb μ ν := MeasureTheory.tvDist μ ν / 2`,
  satisfying `[0, 1]` normalization, eventwise bounds, data-processing inequalities for
  measurable maps and Markov kernels, subadditivity on products and finite `Measure.pi`, and
  density representations.
- **Linear model class and mixtures (`main.tex:411-428`, `supp.tex:304`)**: `linearClass`,
  `NoiselessLinear`, `noiselessLinearProd`, `noiselessLinearMixtures`, `lambdaLin`, and linear
  invariance `lambdaLin_map_linearEquiv`.
- **Linear interpolation capacity (`main.tex:278, 415`)**: `ae_linearIndependent_volume_pi`,
  `ae_linearIndependent_of_absCont`, `ae_not_interpolates_linearClass_of_gt`,
  `interpolationCapacity_linearClass_eq`, and `posInterpolationCapacity_linearClass_eq`.
- **Linear model hardness (`thm:linear_example`, `main.tex:432-435`, `supp.tex:292-300`)**:
  `prob_pos_le_alpha_add_lambdaLin` and `rand_prob_pos_le_alpha_add_lambdaLin`.
- **Low-dimensional truncated ERM lower bound (`thm:linear_example_extension_trunc_loss`,
  `supp.tex:568-630`)**: `colSpanOrthProj`, `measurable_truncEmpiricalClassRisk_linearClass`,
  `ermTruncLowerBound_linearClass_ge`, and `exists_const_ermTruncLowerBound_linearClass_ge`.

## Main declarations

- `Papers.arxiv_2502_06765.tvProb`, `Papers.arxiv_2502_06765.integral_sub_le_tvProb`,
  `Papers.arxiv_2502_06765.tvProb_comp_le`, `Papers.arxiv_2502_06765.tvProb_pi_le_sum`,
  `Papers.arxiv_2502_06765.tvProb_withDensity_self`
- `Papers.arxiv_2502_06765.linearClass`, `Papers.arxiv_2502_06765.NoiselessLinear`,
  `Papers.arxiv_2502_06765.noiselessLinearProd`,
  `Papers.arxiv_2502_06765.noiselessLinearMixtures`,
  `Papers.arxiv_2502_06765.lambdaLin`, `Papers.arxiv_2502_06765.lambdaLin_map_linearEquiv`
- `Papers.arxiv_2502_06765.interpolationCapacity_linearClass_eq`,
  `Papers.arxiv_2502_06765.posInterpolationCapacity_linearClass_eq`
- `Papers.arxiv_2502_06765.prob_pos_le_alpha_add_lambdaLin`,
  `Papers.arxiv_2502_06765.rand_prob_pos_le_alpha_add_lambdaLin`
- `Papers.arxiv_2502_06765.colSpanOrthProj`,
  `Papers.arxiv_2502_06765.ermTruncLowerBound_linearClass_ge`,
  `Papers.arxiv_2502_06765.exists_const_ermTruncLowerBound_linearClass_ge`

## Source correspondence

Formalizes `main.tex` (lines 277–278, 410–438) and
`supp.tex` (lines 292–305, 565–630).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Matrix ProbabilityTheory

namespace Papers.arxiv_2502_06765

/-! ### 1. Probability Total Variation Distance -/

section TVProb

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private lemma prob_real_le_one {μ : Measure α} [IsProbabilityMeasure μ] (s : Set α) :
    μ.real s ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ) (s := s))

private lemma toReal_lintegral_eq_integral_of_le_one {μ : Measure α} [IsProbabilityMeasure μ]
    {g : α → ℝ≥0∞} (hg_meas : Measurable g) (hg_le : ∀ x, g x ≤ 1) :
    (∫⁻ x, g x ∂μ).toReal = ∫ x, (g x).toReal ∂μ := by
  have hint : Integrable (fun x ↦ (g x).toReal) μ :=
    Integrable.of_bound hg_meas.ennreal_toReal.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hg_le x))
  have hof : ENNReal.ofReal (∫ x, (g x).toReal ∂μ) = ∫⁻ x, g x ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr fun x ↦
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hg_le x))
  rw [← hof, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]

/-- Probability total variation distance `d_TV(μ, ν) = (1 / 2) ‖μ - ν‖_TV`, taking values in
`[0, 1]` for probability measures. -/
def tvProb (μ ν : Measure α) : ℝ :=
  MeasureTheory.tvDist μ ν / 2

/-- Definitional unfolding of `tvProb`. -/
theorem tvProb_def (μ ν : Measure α) :
    tvProb μ ν = MeasureTheory.tvDist μ ν / 2 := by rfl

theorem tvProb_nonneg (μ ν : Measure α) : 0 ≤ tvProb μ ν :=
  div_nonneg MeasureTheory.tvDist_nonneg zero_le_two

theorem tvProb_comm (μ ν : Measure α) : tvProb μ ν = tvProb ν μ := by
  rw [tvProb_def, tvProb_def, MeasureTheory.tvDist_comm]

@[simp]
theorem tvProb_self (μ : Measure α) : tvProb μ μ = 0 := by
  rw [tvProb_def, MeasureTheory.tvDist_self, zero_div]

theorem tvProb_le_one (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvProb μ ν ≤ 1 := by
  rw [tvProb_def]
  have h := MeasureTheory.tvDist_le_add (μ := μ) (ν := ν)
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at h
  linarith

theorem tvProb_triangle (μ ν ξ : Measure α) [IsFiniteMeasure ν] :
    tvProb μ ξ ≤ tvProb μ ν + tvProb ν ξ := by
  rw [tvProb_def, tvProb_def, tvProb_def, ← add_div]
  exact div_le_div_of_nonneg_right (MeasureTheory.tvDist_triangle μ ν ξ) zero_le_two

theorem measure_le_add_tvProb {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) :
    μ s ≤ ν s + ENNReal.ofReal (tvProb μ ν) := by
  have huniv : μ Set.univ = ν Set.univ := by simp
  have hle : MeasureTheory.etvDist μ ν ≤ 2 * ENNReal.ofReal (tvProb μ ν) := by
    rw [tvProb_def, ← MeasureTheory.ofReal_tvDist μ ν,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  exact (MeasureTheory.etvDist_le_two_mul_iff huniv).mp hle s hs

theorem measureReal_sub_le_tvProb {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s) :
    μ.real s - ν.real s ≤ tvProb μ ν := by
  have htr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν s, ENNReal.ofReal_ne_top⟩)
    (measure_le_add_tvProb (μ := μ) (ν := ν) hs)
  rw [ENNReal.toReal_add (measure_ne_top ν s) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (tvProb_nonneg μ ν)] at htr
  rw [measureReal_def, measureReal_def]
  linarith

theorem abs_measureReal_sub_le_tvProb {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ tvProb μ ν :=
  abs_sub_le_iff.mpr ⟨measureReal_sub_le_tvProb hs, by
    rw [tvProb_comm]; exact measureReal_sub_le_tvProb hs⟩

theorem tvProb_le_of_forall_sub {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ s : Set α, MeasurableSet s → μ.real s - ν.real s ≤ c) :
    tvProb μ ν ≤ c := by
  have hetv : MeasureTheory.etvDist μ ν ≤ 2 * ENNReal.ofReal c := by
    refine (MeasureTheory.etvDist_le_two_mul_iff (by simp)).mpr fun s hs ↦ ?_
    have h1 := ENNReal.ofReal_le_ofReal (show μ.real s ≤ ν.real s + c by linarith [h s hs])
    rwa [ENNReal.ofReal_add measureReal_nonneg hc, ofReal_measureReal, ofReal_measureReal] at h1
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hc] at htr
  rw [tvProb_def, MeasureTheory.tvDist]
  linarith

theorem tvProb_map_le {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → β} (hf : Measurable f) :
    tvProb (μ.map f) (ν.map f) ≤ tvProb μ ν := by
  refine tvProb_le_of_forall_sub (tvProb_nonneg μ ν) fun s hs ↦ ?_
  rw [map_measureReal_apply hf hs, map_measureReal_apply hf hs]
  exact measureReal_sub_le_tvProb (hf hs)

theorem tvProb_map_measurableEquiv {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (e : α ≃ᵐ β) :
    tvProb (μ.map e) (ν.map e) = tvProb μ ν := by
  refine le_antisymm (tvProb_map_le e.measurable) ?_
  have h := tvProb_map_le (μ := μ.map e) (ν := ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable,
    MeasurableEquiv.symm_comp_self, Measure.map_id, Measure.map_id] at h

private lemma integral_eq_integral_Ioc_measureReal {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x, f x ∂μ = ∫ t in Set.Ioc (0 : ℝ) 1, μ.real {x | t ≤ f x} := by
  let ρ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsProbabilityMeasure ρ := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]; norm_num⟩
  let S : Set (α × ℝ) := {p | p.2 ≤ f p.1}
  have hS : MeasurableSet S := measurableSet_le measurable_snd (hf.comp measurable_fst)
  let g : α → ℝ → ℝ := fun x t ↦ S.indicator 1 (x, t)
  have hg_int : Integrable (Function.uncurry g) (μ.prod ρ) := by
    refine Integrable.of_bound (measurable_const.indicator hS).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ S <;> simp [Function.uncurry, g, hp]
  have hswap := integral_integral_swap hg_int
  have hlhs : ∀ x : α, ∫ t, g x t ∂ρ = f x := fun x ↦ by
    have hfun : (fun t : ℝ ↦ g x t) = (Set.Iic (f x)).indicator 1 := by
      ext t; by_cases ht : t ≤ f x <;> simp [g, S, ht]
    rw [show (∫ t, g x t ∂ρ) = ∫ t, (Set.Iic (f x)).indicator 1 t ∂ρ by rw [hfun],
      integral_indicator_one measurableSet_Iic, measureReal_def,
      Measure.restrict_apply measurableSet_Iic]
    have hinter : Set.Iic (f x) ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 (f x) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨htf, ht0, _⟩ ↦ ⟨ht0, htf⟩, fun ⟨ht0, htf⟩ ↦ ⟨htf, ht0, htf.trans (hf01 x).2⟩⟩
    rw [hinter, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (hf01 x).1]
  have hrhs : ∀ t : ℝ, ∫ x, g x t ∂μ = μ.real {x | t ≤ f x} := fun t ↦ by
    have hfun : (fun x : α ↦ g x t) = {x | t ≤ f x}.indicator 1 := by
      ext x; by_cases hx : t ≤ f x <;> simp [g, S, hx]
    rw [show (∫ x, g x t ∂μ) = ∫ x, {x | t ≤ f x}.indicator 1 x ∂μ by rw [hfun],
      integral_indicator_one (measurableSet_le measurable_const hf)]
  simp_rw [hlhs, hrhs] at hswap
  exact hswap

/-- Difference of expectations of a `[0, 1]`-valued measurable function is bounded above by the
total variation distance `tvProb μ ν`. -/
theorem integral_sub_le_tvProb {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤ tvProb μ ν := by
  let ρ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsProbabilityMeasure ρ := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]; norm_num⟩
  rw [integral_eq_integral_Ioc_measureReal hf hf01, integral_eq_integral_Ioc_measureReal hf hf01]
  have hS : MeasurableSet {p : α × ℝ | p.2 ≤ f p.1} :=
    measurableSet_le measurable_snd (hf.comp measurable_fst)
  have hint : ∀ (m : Measure α) [IsProbabilityMeasure m],
      Integrable (fun t : ℝ ↦ m.real {x | t ≤ f x}) ρ := fun m _ ↦
    Integrable.of_bound
      (ENNReal.measurable_toReal.comp (measurable_measure_prodMk_right hS)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact prob_real_le_one _)
  rw [← integral_sub (hint μ) (hint ν)]
  exact (integral_mono ((hint μ).sub (hint ν)) (integrable_const _) fun t ↦
    measureReal_sub_le_tvProb (measurableSet_le measurable_const hf)).trans_eq (by simp)

/-- Data-processing inequality for total variation distance under composition with a Markov
kernel. -/
theorem tvProb_comp_le {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : ProbabilityTheory.Kernel α β) [IsMarkovKernel κ] :
    tvProb (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ tvProb μ ν := by
  refine tvProb_le_of_forall_sub (tvProb_nonneg μ ν) fun s hs ↦ ?_
  have hreal : ∀ (m : Measure α) [IsProbabilityMeasure m],
      (κ ∘ₘ m).real s = ∫ a, (κ a).real s ∂m := fun m _ ↦ by
    rw [measureReal_def, Measure.bind_apply hs κ.aemeasurable]
    exact toReal_lintegral_eq_integral_of_le_one (κ.measurable_coe hs) fun _ ↦ prob_le_one
  rw [hreal μ, hreal ν]
  exact integral_sub_le_tvProb (ENNReal.measurable_toReal.comp (κ.measurable_coe hs))
    fun _ ↦ ⟨measureReal_nonneg, prob_real_le_one _⟩

theorem tvProb_prod_le {μ₁ ν₁ : Measure α} {μ₂ ν₂ : Measure β}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    tvProb (μ₁.prod μ₂) (ν₁.prod ν₂) ≤ tvProb μ₁ ν₁ + tvProb μ₂ ν₂ := by
  refine (tvProb_triangle (μ₁.prod μ₂) (ν₁.prod μ₂) (ν₁.prod ν₂)).trans (add_le_add ?_ ?_)
  · refine tvProb_le_of_forall_sub (tvProb_nonneg μ₁ ν₁) fun s hs ↦ ?_
    have hreal : ∀ (m : Measure α) [IsProbabilityMeasure m],
        (m.prod μ₂).real s = ∫ a, μ₂.real (Prod.mk a ⁻¹' s) ∂m := fun m _ ↦ by
      rw [measureReal_def, Measure.prod_apply hs]
      exact toReal_lintegral_eq_integral_of_le_one
        (measurable_measure_prodMk_left hs) fun _ ↦ prob_le_one
    rw [hreal μ₁, hreal ν₁]
    exact integral_sub_le_tvProb
      (ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hs))
      fun _ ↦ ⟨measureReal_nonneg, prob_real_le_one _⟩
  · refine tvProb_le_of_forall_sub (tvProb_nonneg μ₂ ν₂) fun s hs ↦ ?_
    have hreal : ∀ (m : Measure β) [IsProbabilityMeasure m],
        (ν₁.prod m).real s = ∫ b, ν₁.real ((fun a ↦ (a, b)) ⁻¹' s) ∂m := fun m _ ↦ by
      rw [measureReal_def, Measure.prod_apply_symm hs]
      exact toReal_lintegral_eq_integral_of_le_one
        (measurable_measure_prodMk_right hs) fun _ ↦ prob_le_one
    rw [hreal μ₂, hreal ν₂]
    exact integral_sub_le_tvProb
      (ENNReal.measurable_toReal.comp (measurable_measure_prodMk_right hs))
      fun _ ↦ ⟨measureReal_nonneg, prob_real_le_one _⟩

/-- Subadditivity of total variation distance for finite product probability measures. -/
theorem tvProb_pi_le_sum {n : ℕ} (μ ν : Fin n → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    tvProb (Measure.pi μ) (Measure.pi ν) ≤ ∑ i : Fin n, tvProb (μ i) (ν i) := by
  induction n with
  | zero =>
      have heq : Measure.pi μ = Measure.pi ν := Measure.ext fun s _ ↦ by
        rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
        · simp
        · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ by
            simpa only [Subsingleton.elim y x] using hx
          simp [hs]
      simp [heq]
  | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
      rw [← tvProb_map_measurableEquiv e, (measurePreserving_piFinSuccAbove μ 0).map_eq,
        (measurePreserving_piFinSuccAbove ν 0).map_eq, Fin.sum_univ_succ]
      simp_rw [Fin.succAbove_zero]
      exact tvProb_prod_le.trans (add_le_add le_rfl (ih (fun i ↦ μ i.succ) (fun i ↦ ν i.succ)))

/-- Total variation distance between `μ.withDensity f` and `μ` equals
`(1 / 2) * ∫ x, |(f x).toReal - 1| ∂μ` for integrable `f : α → ℝ≥0∞` on a finite measure `μ`. -/
theorem tvProb_withDensity_self {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ≥0∞} (hf : Integrable f μ) :
    tvProb (μ.withDensity f) μ = (1 / 2 : ℝ) * ∫ x, |(f x).toReal - 1| ∂μ := by
  rw [tvProb_def, MeasureTheory.tvDist_withDensity_self_eq_integral hf, one_div, inv_mul_eq_div]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ abs_sub_comm 1 (f x).toReal)

theorem tvProb_withDensity_self_eq_integral_max {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ≥0∞} (hf : Integrable f μ) [IsProbabilityMeasure (μ.withDensity f)] :
    tvProb (μ.withDensity f) μ = ∫ x, max (1 - (f x).toReal) 0 ∂μ := by
  have hf_lt : ∫⁻ x, f x ∂μ ≠ ⊤ := hf.hasFiniteIntegral.ne
  have hf_toReal := integrable_toReal_of_lintegral_ne_top hf.aemeasurable hf_lt
  have hint_f : ∫ x, (f x).toReal ∂μ = 1 := by
    have hof : ENNReal.ofReal (∫ x, (f x).toReal ∂μ) = (μ.withDensity f) Set.univ := by
      rw [ofReal_integral_eq_lintegral_ofReal hf_toReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg),
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact lintegral_congr_ae
        ((ae_lt_top' hf.aemeasurable hf_lt).mono fun _ hx ↦ ENNReal.ofReal_toReal hx.ne)
    rw [measure_univ] at hof
    have htr := congrArg ENNReal.toReal hof
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg),
      ENNReal.toReal_one] at htr
  have hint_sub : ∫ x, (1 - (f x).toReal) ∂μ = 0 := by
    rw [integral_sub (integrable_const 1) hf_toReal, hint_f]; simp
  have hpt : ∀ x, max (1 - (f x).toReal) 0 =
      (1 / 2 : ℝ) * (|(f x).toReal - 1| + (1 - (f x).toReal)) := fun x ↦ by
    rcases le_total 0 (1 - (f x).toReal) with h | h
    · rw [max_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_right h, abs_of_nonneg (by linarith)]; ring
  simp_rw [hpt]
  have habs : Integrable (fun x ↦ |(f x).toReal - 1|) μ := (hf_toReal.sub (integrable_const 1)).abs
  have h1 : Integrable (fun x ↦ 1 - (f x).toReal) μ := (integrable_const 1).sub hf_toReal
  rw [integral_const_mul, integral_add habs h1, hint_sub, add_zero, tvProb_withDensity_self hf]

end TVProb

/-! ### 2. Linear Model Class, Column-Span Projection, Noiseless Mixtures, and `lambdaLin` -/

section LinearModels

/-- Product Markov kernel `θ ↦ (K θ)^⊗n` packaged with its `IsMarkovKernel` proof. -/
private def piKernelAux {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    (K : ProbabilityTheory.Kernel Θ Z) [IsMarkovKernel K] :
    (n : ℕ) → {κ : ProbabilityTheory.Kernel Θ (Fin n → Z) // IsMarkovKernel κ}
  | 0 => ⟨ProbabilityTheory.Kernel.const Θ (Measure.dirac Fin.elim0), inferInstance⟩
  | n + 1 =>
      let prev := piKernelAux K n
      have : IsMarkovKernel prev.1 := prev.2
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Z) 0).symm
      ⟨(K ×ₖ prev.1).map e, ProbabilityTheory.Kernel.IsMarkovKernel.map (K ×ₖ prev.1) e.measurable⟩

private lemma piKernelAux_apply {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    (n : ℕ) (K : ProbabilityTheory.Kernel Θ Z) [IsMarkovKernel K] (θ : Θ) :
    (piKernelAux K n).1 θ = Measure.pi fun _ : Fin n ↦ K θ := by
  induction n with
  | zero =>
      dsimp [piKernelAux]
      refine Measure.ext fun s _ ↦ ?_
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ by
          simpa only [Subsingleton.elim y x] using hx
        simp [hs]
  | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Z) 0
      have : IsMarkovKernel (piKernelAux K n).1 := (piKernelAux K n).2
      dsimp [piKernelAux]
      rw [ProbabilityTheory.Kernel.map_apply _ e.symm.measurable,
        ProbabilityTheory.Kernel.prod_apply, ih]
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ K θ) 0).symm.map_eq

private lemma measurable_measure_pi_kernel {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    (n : ℕ) (K : ProbabilityTheory.Kernel Θ Z) [IsMarkovKernel K]
    {A : Set (Fin n → Z)} (hA : MeasurableSet A) :
    Measurable fun θ : Θ ↦ (Measure.pi fun _ : Fin n ↦ K θ) A := by
  have heq : (fun θ : Θ ↦ (Measure.pi fun _ : Fin n ↦ K θ) A) =
      fun θ ↦ (piKernelAux K n).1 θ A := by ext θ; rw [piKernelAux_apply]
  rw [heq]
  exact (piKernelAux K n).1.measurable_coe hA

/-- Orthogonal projection `\mathcal{P}_{\mathbf{X}}^\perp` onto the orthogonal complement of the
column span of `rowMatrix X` in `EuclideanSpace ℝ (Fin n)`. -/
def colSpanOrthProj {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Submodule.starProjection (LinearMap.range (Matrix.toEuclideanLin (rowMatrix X)))ᗮ

/-- Definitional unfolding of `colSpanOrthProj`. -/
theorem colSpanOrthProj_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    colSpanOrthProj X =
      Submodule.starProjection (LinearMap.range (Matrix.toEuclideanLin (rowMatrix X)))ᗮ := by
  rfl

theorem norm_colSpanOrthProj_le {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) : ‖colSpanOrthProj X y‖ ≤ ‖y‖ :=
  Submodule.norm_starProjection_apply_le _ y

theorem colSpanOrthProj_apply_toEuclideanLin {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d)) :
    colSpanOrthProj X (Matrix.toEuclideanLin (rowMatrix X) β) = 0 :=
  Submodule.starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self _ β)

theorem norm_colSpanOrthProj_le_norm_sub {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin d)) :
    ‖colSpanOrthProj X y‖ ≤ ‖y - Matrix.toEuclideanLin (rowMatrix X) β‖ := by
  have hsub : colSpanOrthProj X (y - Matrix.toEuclideanLin (rowMatrix X) β) =
      colSpanOrthProj X y := by rw [map_sub, colSpanOrthProj_apply_toEuclideanLin, sub_zero]
  rw [← hsub]
  exact norm_colSpanOrthProj_le X _

theorem norm_colSpanOrthProj_sq_le_sum_sq {n d : ℕ}
    (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (β : EuclideanSpace ℝ (Fin d)) :
    ‖colSpanOrthProj (fun i ↦ (D i).1) (WithLp.toLp 2 fun i ↦ (D i).2)‖ ^ 2 ≤
      ∑ i : Fin n, ((D i).2 - ⟪(D i).1, β⟫) ^ 2 := by
  let X : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ (D i).1
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (D i).2
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (norm_colSpanOrthProj_le_norm_sub X y β) 2).trans_eq ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : (y - Matrix.toEuclideanLin (rowMatrix X) β) i = (D i).2 - ⟪(D i).1, β⟫ := by
    change (D i).2 - (rowMatrix X *ᵥ β.ofLp) i = (D i).2 - ⟪X i, β⟫
    rw [rowMatrix_mulVec]
  rw [hcoord, Real.norm_eq_abs, sq_abs]

theorem colSpanOrthProj_eq_zero_iff {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) :
    colSpanOrthProj X y = 0 ↔ ∃ β : EuclideanSpace ℝ (Fin d), ∀ i : Fin n, ⟪X i, β⟫ = y i := by
  rw [colSpanOrthProj_def, Submodule.starProjection_apply_eq_zero_iff,
    Submodule.orthogonal_orthogonal, LinearMap.mem_range]
  exact ⟨fun ⟨β, hβ⟩ ↦ ⟨β, fun i ↦ by
    simpa [Matrix.toEuclideanLin, rowMatrix_mulVec] using
      congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hβ⟩,
    fun ⟨β, hβ⟩ ↦ ⟨β, by ext i; simpa [Matrix.toEuclideanLin, rowMatrix_mulVec] using hβ i⟩⟩

/-- Class of linear regression predictors `x ↦ ⟪x, β⟫` on `EuclideanSpace ℝ (Fin d)`. -/
def linearClass (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ∃ β : EuclideanSpace ℝ (Fin d), f = fun x ↦ ⟪x, β⟫}

/-- Definitional unfolding of `linearClass`. -/
theorem linearClass_def (d : ℕ) :
    linearClass d = {f | ∃ β : EuclideanSpace ℝ (Fin d), f = fun x ↦ ⟪x, β⟫} := by rfl

@[simp]
theorem mem_linearClass_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ linearClass d ↔ ∃ β : EuclideanSpace ℝ (Fin d), f = fun x ↦ ⟪x, β⟫ := Iff.rfl

theorem linearClass_nonempty (d : ℕ) : (linearClass d).Nonempty :=
  ⟨fun x ↦ ⟪x, (0 : EuclideanSpace ℝ (Fin d))⟫, 0, rfl⟩

/-- Class of noiseless linear probability distributions on `EuclideanSpace ℝ (Fin d) × ℝ`, where
`z.2 = ⟪z.1, β⟫` almost surely for some `β : EuclideanSpace ℝ (Fin d)`. -/
def NoiselessLinear (d : ℕ) : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ)) :=
  {P | ∃ β : EuclideanSpace ℝ (Fin d), ∀ᵐ z ∂P.toMeasure, z.2 = ⟪z.1, β⟫}

/-- Definitional unfolding of `NoiselessLinear`. -/
theorem noiselessLinear_def (d : ℕ) :
    NoiselessLinear d =
      {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ) |
        ∃ β : EuclideanSpace ℝ (Fin d), ∀ᵐ z ∂P.toMeasure, z.2 = ⟪z.1, β⟫} := by rfl

@[simp]
theorem mem_noiselessLinear_iff {d : ℕ}
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ)} :
    P ∈ NoiselessLinear d ↔
      ∃ β : EuclideanSpace ℝ (Fin d), ∀ᵐ z ∂P.toMeasure, z.2 = ⟪z.1, β⟫ := Iff.rfl

theorem modelClassRisk_linearClass_eq_zero_of_mem_noiselessLinear {d : ℕ}
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ)} (hP : P ∈ NoiselessLinear d) :
    modelClassRisk (linearClass d) P sqLoss = 0 := by
  obtain ⟨β, hβ⟩ := hP
  refine le_antisymm ?_ bot_le
  refine (modelClassRisk_le (f := fun x ↦ ⟪x, β⟫) (mem_linearClass_iff.mpr ⟨β, rfl⟩)).trans ?_
  rw [modelRisk_def]
  have hae : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ENNReal.ofReal (sqLoss (fun x ↦ ⟪x, β⟫) z)) =ᵐ[P.toMeasure] fun _ ↦ 0 :=
    hβ.mono fun z hz ↦ by simp [sqLoss_def, hz]
  rw [lintegral_congr_ae hae, lintegral_zero]

/-- Class of `n`-fold i.i.d. noiseless linear product distributions on
`EuclideanSpace ℝ (Fin d) × ℝ`. -/
def noiselessLinearProd (n d : ℕ) :
    Set (ProbabilityMeasure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) :=
  {Q | ∃ P ∈ NoiselessLinear d, Q.toMeasure = Measure.pi fun _ : Fin n ↦ P.toMeasure}

/-- Definitional unfolding of `noiselessLinearProd`. -/
theorem noiselessLinearProd_def (n d : ℕ) :
    noiselessLinearProd n d =
      {Q : ProbabilityMeasure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) |
        ∃ P ∈ NoiselessLinear d, Q.toMeasure = Measure.pi fun _ : Fin n ↦ P.toMeasure} := by rfl

@[simp]
theorem mem_noiselessLinearProd_iff {n d : ℕ}
    {Q : ProbabilityMeasure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)} :
    Q ∈ noiselessLinearProd n d ↔
      ∃ P ∈ NoiselessLinear d, Q.toMeasure = Measure.pi fun _ : Fin n ↦ P.toMeasure := Iff.rfl

/-- Family of Markov-kernel mixtures of `n`-fold i.i.d. noiseless linear distributions on
`EuclideanSpace ℝ (Fin d) × ℝ`. -/
def noiselessLinearMixtures (n d : ℕ) :
    Set (ProbabilityMeasure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) :=
  {Q | ∃ (Θ : Type) (_mΘ : MeasurableSpace Θ) (ν : ProbabilityMeasure Θ)
      (K : ProbabilityTheory.Kernel Θ (EuclideanSpace ℝ (Fin d) × ℝ)),
      ProbabilityTheory.IsMarkovKernel K ∧
      (∀ᵐ θ ∂ν.toMeasure, ∃ β : EuclideanSpace ℝ (Fin d), ∀ᵐ z ∂(K θ), z.2 = ⟪z.1, β⟫) ∧
      ∀ A : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ), MeasurableSet A →
        Q.toMeasure A = ∫⁻ θ, (Measure.pi fun _ : Fin n ↦ K θ) A ∂ν.toMeasure}

/-- Definitional unfolding of `noiselessLinearMixtures`. -/
theorem noiselessLinearMixtures_def (n d : ℕ) :
    noiselessLinearMixtures n d =
      {Q : ProbabilityMeasure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) |
        ∃ (Θ : Type) (_mΘ : MeasurableSpace Θ) (ν : ProbabilityMeasure Θ)
          (K : ProbabilityTheory.Kernel Θ (EuclideanSpace ℝ (Fin d) × ℝ)),
          ProbabilityTheory.IsMarkovKernel K ∧
          (∀ᵐ θ ∂ν.toMeasure, ∃ β : EuclideanSpace ℝ (Fin d), ∀ᵐ z ∂(K θ), z.2 = ⟪z.1, β⟫) ∧
          ∀ A : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ), MeasurableSet A →
            Q.toMeasure A = ∫⁻ θ, (Measure.pi fun _ : Fin n ↦ K θ) A ∂ν.toMeasure} := by rfl

theorem noiselessLinearProd_subset_mixtures (n d : ℕ) :
    noiselessLinearProd n d ⊆ noiselessLinearMixtures n d := by
  rintro Q ⟨P, hP, hQ⟩
  refine ⟨PUnit, inferInstance, ⟨Measure.dirac PUnit.unit, inferInstance⟩,
    ProbabilityTheory.Kernel.const PUnit P.toMeasure, inferInstance,
    Filter.Eventually.of_forall fun _ ↦ mem_noiselessLinear_iff.mp hP,
    fun A _ ↦ by rw [hQ]; simp⟩

theorem noiselessLinearMixtures_nonempty (n d : ℕ) :
    (noiselessLinearMixtures n d).Nonempty := by
  let P₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ) :=
    ⟨Measure.dirac (0, 0), inferInstance⟩
  have hP₀ : P₀ ∈ NoiselessLinear d := ⟨0, by rw [ae_iff]; simp [P₀]⟩
  let Q₀ : ProbabilityMeasure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
    ⟨Measure.pi fun _ : Fin n ↦ P₀.toMeasure, inferInstance⟩
  exact ⟨Q₀, noiselessLinearProd_subset_mixtures n d ⟨P₀, hP₀, rfl⟩⟩

theorem noiselessLinearMixtures_convex {n d : ℕ}
    {Q₁ Q₂ : ProbabilityMeasure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)}
    (hQ₁ : Q₁ ∈ noiselessLinearMixtures n d) (hQ₂ : Q₂ ∈ noiselessLinearMixtures n d)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {Q : ProbabilityMeasure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)}
    (hQ : Q.toMeasure = ENNReal.ofReal t • Q₁.toMeasure + ENNReal.ofReal (1 - t) • Q₂.toMeasure) :
    Q ∈ noiselessLinearMixtures n d := by
  obtain ⟨Θ₁, m₁, ν₁, K₁, hK₁, hae₁, hmix₁⟩ := hQ₁
  obtain ⟨Θ₂, m₂, ν₂, K₂, hK₂, hae₂, hmix₂⟩ := hQ₂
  let w₁ : ℝ≥0∞ := ENNReal.ofReal t
  let w₂ : ℝ≥0∞ := ENNReal.ofReal (1 - t)
  let ν_meas : Measure (Θ₁ ⊕ Θ₂) :=
    w₁ • ν₁.toMeasure.map Sum.inl + w₂ • ν₂.toMeasure.map Sum.inr
  have hν_prob : IsProbabilityMeasure ν_meas := ⟨by
    simp only [ν_meas, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      w₁, w₂, ← ENNReal.ofReal_add ht0 (sub_nonneg.mpr ht1), add_sub_cancel, ENNReal.ofReal_one]⟩
  let ν : ProbabilityMeasure (Θ₁ ⊕ Θ₂) := ⟨ν_meas, hν_prob⟩
  let K : ProbabilityTheory.Kernel (Θ₁ ⊕ Θ₂) (EuclideanSpace ℝ (Fin d) × ℝ) :=
    { toFun := Sum.elim K₁ K₂
      measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦
        (K₁.measurable_coe hs).sumElim (K₂.measurable_coe hs) }
  have hK : IsMarkovKernel K := ⟨fun θ ↦ by
    cases θ
    · exact hK₁.isProbabilityMeasure _
    · exact hK₂.isProbabilityMeasure _⟩
  refine ⟨Θ₁ ⊕ Θ₂, inferInstance, ν, K, hK, ?_, fun A hA ↦ ?_⟩
  · have hsum_ae : ∀ {Θ' : Type} [MeasurableSpace Θ'] (μ : Measure Θ')
        (f : Θ' → Θ₁ ⊕ Θ₂) (hf : Measurable f)
        (hf_img : ∀ {s : Set Θ'}, MeasurableSet s → MeasurableSet (f '' s))
        (hfr_meas : MeasurableSet (Set.range f)) (hf_inj : Function.Injective f)
        {P : Θ₁ ⊕ Θ₂ → Prop}, (∀ᵐ x ∂μ, P (f x)) → ∀ᵐ y ∂(μ.map f), P y := by
      intro Θ' _ μ f hf hf_img hfr_meas hf_inj P hP
      let B : Set Θ' := toMeasurable μ {x | ¬ P (f x)}
      let T : Set (Θ₁ ⊕ Θ₂) := f '' B ∪ (Set.range f)ᶜ
      have hT_meas : MeasurableSet T :=
        (hf_img (measurableSet_toMeasurable μ _)).union hfr_meas.compl
      have hsub : {y | ¬ P y} ⊆ T := fun y hy ↦ by
        by_cases hr : y ∈ Set.range f
        · obtain ⟨x, rfl⟩ := hr; exact Or.inl ⟨x, subset_toMeasurable μ _ hy, rfl⟩
        · exact Or.inr hr
      rw [ae_iff]
      refine measure_mono_null hsub ?_
      rw [Measure.map_apply hf hT_meas]
      have hpre : f ⁻¹' T = B := by
        ext x; simp only [T, Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_compl_iff,
          Set.mem_range, exists_apply_eq_apply, not_true_eq_false, or_false]
        exact ⟨fun ⟨x', hx', heq⟩ ↦ hf_inj heq ▸ hx', fun hx ↦ ⟨x, hx, rfl⟩⟩
      rw [hpre, measure_toMeasurable]; exact ae_iff.mp hP
    have hsmul_ae : ∀ (w : ℝ≥0∞) (μ : Measure (Θ₁ ⊕ Θ₂)) {P : Θ₁ ⊕ Θ₂ → Prop},
        (∀ᵐ θ ∂μ, P θ) → ∀ᵐ θ ∂(w • μ), P θ := fun w μ P hμ ↦ by
      rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero]; exact Or.inr (ae_iff.mp hμ)
    change ∀ᵐ θ ∂ν_meas, _
    exact ae_add_measure_iff.mpr
      ⟨hsmul_ae w₁ _ (hsum_ae ν₁.toMeasure Sum.inl measurable_inl
          (fun hs ↦ hs.inl_image) measurableSet_range_inl Sum.inl_injective hae₁),
       hsmul_ae w₂ _ (hsum_ae ν₂.toMeasure Sum.inr measurable_inr
          (fun hs ↦ hs.inr_image) measurableSet_range_inr Sum.inr_injective hae₂)⟩
  · have hm_pi := measurable_measure_pi_kernel n K hA
    change Q.toMeasure A = ∫⁻ θ, (Measure.pi fun _ : Fin n ↦ K θ) A ∂ν_meas
    rw [hQ, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hmix₁ A hA, hmix₂ A hA, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_map hm_pi measurable_inl,
      lintegral_map hm_pi measurable_inr]
    rfl

/-- Minimum total variation distance `λ_{n,d}(P)` from `P^n` to `noiselessLinearMixtures n d`. -/
def lambdaLin (n d : ℕ) (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ)) : ℝ :=
  sInf ((fun Q : ProbabilityMeasure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
    tvProb (Measure.pi fun _ : Fin n ↦ P.toMeasure) Q.toMeasure) ''
      noiselessLinearMixtures n d)

/-- Definitional unfolding of `lambdaLin`. -/
theorem lambdaLin_def (n d : ℕ) (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    lambdaLin n d P =
      sInf ((fun Q : ProbabilityMeasure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
        tvProb (Measure.pi fun _ : Fin n ↦ P.toMeasure) Q.toMeasure) ''
          noiselessLinearMixtures n d) := by rfl

theorem lambdaLin_nonneg (n d : ℕ) (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    0 ≤ lambdaLin n d P := by
  rw [lambdaLin_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ tvProb_nonneg _ _

theorem lambdaLin_le {n d : ℕ} (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ))
    {Q : ProbabilityMeasure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)}
    (hQ : Q ∈ noiselessLinearMixtures n d) :
    lambdaLin n d P ≤ tvProb (Measure.pi fun _ : Fin n ↦ P.toMeasure) Q.toMeasure := by
  rw [lambdaLin_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ tvProb_nonneg _ _⟩ ⟨Q, hQ, rfl⟩

theorem exists_mem_noiselessLinearMixtures_tvProb_lt {n d : ℕ}
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q ∈ noiselessLinearMixtures n d,
      tvProb (Measure.pi fun _ : Fin n ↦ P.toMeasure) Q.toMeasure < lambdaLin n d P + δ := by
  obtain ⟨_, ⟨Q, hQ, rfl⟩, hr⟩ :=
    Real.lt_sInf_add_pos ((noiselessLinearMixtures_nonempty n d).image _) hδ
  exact ⟨Q, hQ, hr⟩

theorem lambdaLin_le_add_tvProb {n d : ℕ}
    (P Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    lambdaLin n d Q ≤
      lambdaLin n d P +
        tvProb (Measure.pi fun _ : Fin n ↦ Q.toMeasure)
          (Measure.pi fun _ : Fin n ↦ P.toMeasure) := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨R, hR, hRlt⟩ := exists_mem_noiselessLinearMixtures_tvProb_lt (n := n) P hδ
  have h1 := lambdaLin_le Q hR
  have h2 := tvProb_triangle (Measure.pi fun _ : Fin n ↦ Q.toMeasure)
    (Measure.pi fun _ : Fin n ↦ P.toMeasure) R.toMeasure
  linarith

private lemma lambdaLin_map_linearEquiv_le {n d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    lambdaLin n d (P.map fun z ↦ (A z.1, z.2)) ≤ lambdaLin n d P := by
  let eA : (EuclideanSpace ℝ (Fin d) × ℝ) ≃ᵐ (EuclideanSpace ℝ (Fin d) × ℝ) :=
    (A.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv).prodCongr (MeasurableEquiv.refl ℝ)
  let eAn : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ≃ᵐ (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
    MeasurableEquiv.piCongrRight fun _ ↦ eA
  have heA_coe : (eA : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ) =
      fun z ↦ (A z.1, z.2) := by ext ⟨x, y⟩ <;> rfl
  have heAn_coe : (eAn : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → _) =
      fun x i ↦ (A (x i).1, (x i).2) := by ext x i <;> rfl
  have hP_pi : (Measure.pi fun _ : Fin n ↦ (P.map fun z ↦ (A z.1, z.2)).toMeasure) =
      (Measure.pi fun _ : Fin n ↦ P.toMeasure).map eAn := by
    have hmap := Measure.pi_map_pi (μ := fun _ : Fin n ↦ P.toMeasure)
      (f := fun _ : Fin n ↦ (eA : EuclideanSpace ℝ (Fin d) × ℝ → _))
      (fun _ ↦ eA.measurable.aemeasurable)
    rw [heAn_coe]
    simpa only [ProbabilityMeasure.toMeasure_map, heA_coe] using hmap.symm
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨Q, hQ, hQlt⟩ := exists_mem_noiselessLinearMixtures_tvProb_lt (n := n) P hδ
  obtain ⟨Θ, mΘ, ν, K, hK, hae, hmix⟩ := hQ
  let Q' : ProbabilityMeasure (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) := Q.map eAn
  have hQ'_mem : Q' ∈ noiselessLinearMixtures n d := by
    let K' : ProbabilityTheory.Kernel Θ (EuclideanSpace ℝ (Fin d) × ℝ) := K.map eA
    refine ⟨Θ, mΘ, ν, K', ProbabilityTheory.Kernel.IsMarkovKernel.map K eA.measurable, ?_,
      fun s hs ↦ ?_⟩
    · filter_upwards [hae] with θ ⟨β, hβ⟩
      let β' : EuclideanSpace ℝ (Fin d) := LinearMap.adjoint (A.symm : _ →ₗ[ℝ] _) β
      refine ⟨β', ?_⟩
      rw [ProbabilityTheory.Kernel.map_apply _ eA.measurable]
      have hset : MeasurableSet {z : EuclideanSpace ℝ (Fin d) × ℝ | z.2 = ⟪z.1, β'⟫} :=
        measurableSet_eq_fun measurable_snd
          ((continuous_id.inner continuous_const).measurable.comp measurable_fst)
      rw [ae_map_iff eA.measurable.aemeasurable hset]
      filter_upwards [hβ] with z hz
      change z.2 = ⟪A z.1, β'⟫
      rw [LinearMap.adjoint_inner_right, LinearEquiv.coe_coe, A.symm_apply_apply]
      exact hz
    · change (Q.toMeasure.map eAn) s =
        ∫⁻ θ, (Measure.pi fun _ : Fin n ↦ K' θ) s ∂ν.toMeasure
      rw [Measure.map_apply eAn.measurable hs, hmix (eAn ⁻¹' s) (eAn.measurable hs)]
      refine lintegral_congr fun θ ↦ ?_
      have hKpi : (Measure.pi fun _ : Fin n ↦ K' θ) =
          (Measure.pi fun _ : Fin n ↦ K θ).map eAn := by
        have hmap := Measure.pi_map_pi (μ := fun _ : Fin n ↦ K θ)
          (f := fun _ : Fin n ↦ (eA : EuclideanSpace ℝ (Fin d) × ℝ → _))
          (fun _ ↦ eA.measurable.aemeasurable)
        have hKθ : K' θ = (K θ).map eA := ProbabilityTheory.Kernel.map_apply K eA.measurable θ
        simp_rw [hKθ, heAn_coe, heA_coe]
        exact hmap.symm
      rw [hKpi, Measure.map_apply eAn.measurable hs]
  have hle := lambdaLin_le (P.map fun z ↦ (A z.1, z.2)) hQ'_mem
  have htv : tvProb (Measure.pi fun _ : Fin n ↦ (P.map fun z ↦ (A z.1, z.2)).toMeasure)
      Q'.toMeasure = tvProb (Measure.pi fun _ : Fin n ↦ P.toMeasure) Q.toMeasure := by
    rw [hP_pi]
    exact tvProb_map_measurableEquiv eAn
  linarith

/-- Linear invariance of `lambdaLin n d P` under invertible linear transformations of covariates. -/
theorem lambdaLin_map_linearEquiv {n d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    lambdaLin n d (P.map fun z ↦ (A z.1, z.2)) = lambdaLin n d P := by
  refine le_antisymm (lambdaLin_map_linearEquiv_le A P) ?_
  have hback := lambdaLin_map_linearEquiv_le (n := n) A.symm (P.map fun z ↦ (A z.1, z.2))
  have hcomp : (P.map fun z ↦ (A z.1, z.2)).map (fun z ↦ (A.symm z.1, z.2)) = P := by
    apply Subtype.ext
    change (P.toMeasure.map fun z ↦ (A z.1, z.2)).map (fun z ↦ (A.symm z.1, z.2)) = P.toMeasure
    have hm1 : Measurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ (A z.1, z.2)) :=
      ((A.toContinuousLinearEquiv.continuous.comp continuous_fst).prodMk continuous_snd).measurable
    have hm2 : Measurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ (A.symm z.1, z.2)) :=
      ((A.symm.toContinuousLinearEquiv.continuous.comp continuous_fst).prodMk
        continuous_snd).measurable
    rw [Measure.map_map hm2 hm1]
    have hid : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ (A.symm z.1, z.2)) ∘
        (fun z ↦ (A z.1, z.2)) = id := by ext ⟨x, y⟩ <;> simp
    rw [hid, Measure.map_id]
  rwa [hcomp] at hback

end LinearModels

/-! ### 3. Almost-Sure Linear Independence and Interpolation Capacity (`main.tex:278, 415`) -/

section LinearCapacity

theorem linearIndependent_iff_gramMat_det_pos {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} :
    LinearIndependent ℝ X ↔ 0 < (gramMat X).det := by
  refine ⟨gramMat_det_pos_of_linearIndependent, fun hpos ↦ ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro v hv
  have hmul : gramMat X *ᵥ v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, gramMat_apply, Pi.zero_apply]
    have hinner : ⟪X i, ∑ j : Fin n, v j • X j⟫ = 0 := by rw [hv, inner_zero_right]
    rw [inner_sum] at hinner
    simpa only [real_inner_smul_right, mul_comm] using hinner
  have hv0 : v = 0 := by
    have h := congrArg (fun w ↦ (gramMat X)⁻¹ *ᵥ w) hmul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpos.ne'),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h
  exact fun i ↦ congrFun hv0 i

private lemma measurableSet_linearIndependent (n d : ℕ) :
    MeasurableSet {X : Fin n → EuclideanSpace ℝ (Fin d) | LinearIndependent ℝ X} := by
  have heq : {X : Fin n → EuclideanSpace ℝ (Fin d) | LinearIndependent ℝ X} =
      (fun X ↦ (gramMatΩ 1 X).det) ⁻¹' Set.Ioi 0 := by
    ext X
    rw [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq, ← gramMat_def]
    exact linearIndependent_iff_gramMat_det_pos
  rw [heq]
  exact ((continuous_gramMatΩ 1).matrix_det).measurable measurableSet_Ioi

theorem ae_linearIndependent_volume_pi {n d : ℕ} (hnd : n ≤ d) :
    ∀ᵐ X : Fin n → EuclideanSpace ℝ (Fin d) ∂volume, LinearIndependent ℝ X := by
  induction n with
  | zero => exact Filter.Eventually.of_forall fun _ ↦ linearIndependent_empty_type
  | succ n ih =>
      have hlt : n < d := hnd
      let E := EuclideanSpace ℝ (Fin d)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ E) 0
      have hmp : MeasurePreserving e (volume : Measure (Fin (n + 1) → E))
          ((volume : Measure E).prod (volume : Measure (Fin n → E))) := by
        simpa only [MeasureTheory.volume_pi] using
          measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure E)) 0
      let bad : Set (Fin (n + 1) → E) := {X | ¬ LinearIndependent ℝ X}
      have hbad_meas : MeasurableSet bad := (measurableSet_linearIndependent (n + 1) d).compl
      let bad' : Set (E × (Fin n → E)) := e.symm ⁻¹' bad
      have hbad'_meas : MeasurableSet bad' := e.symm.measurable hbad_meas
      have hnull' : ((volume : Measure E).prod (volume : Measure (Fin n → E))) bad' = 0 := by
        rw [Measure.prod_apply_symm hbad'_meas]
        refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hbad'_meas)).mpr ?_
        filter_upwards [ih (Nat.le_of_succ_le hnd)] with X' hX'
        let S : Submodule ℝ E := Submodule.span ℝ (Set.range X')
        have hS_ne_top : S ≠ ⊤ := fun htop ↦ by
          have hrange : S = LinearMap.range (Fintype.linearCombination ℝ X') :=
            (Fintype.range_linearCombination ℝ X').symm
          have hcard : Module.finrank ℝ S ≤ n := by
            rw [hrange]
            exact (LinearMap.finrank_range_le _).trans_eq (by simp)
          rw [htop, finrank_top, finrank_euclideanSpace_fin] at hcard
          omega
        have hsub : (fun x : E ↦ (x, X')) ⁻¹' bad' ⊆ (S : Set E) := fun x hx ↦ by
          by_contra hxS
          apply hx
          have hcons : e.symm (x, X') = Fin.cons x X' := by
            ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e]
          rw [hcons, Fintype.linearIndependent_iff]
          intro v hv
          rw [Fin.sum_univ_succ] at hv
          simp only [Fin.cons_zero, Fin.cons_succ] at hv
          have hv0 : v 0 = 0 := by
            by_contra h0
            have hx_eq : x = -((v 0)⁻¹ • ∑ j : Fin n, v j.succ • X' j) := by
              have h2 := congrArg ((v 0)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hv)
              simpa [smul_smul, inv_mul_cancel₀ h0, smul_neg] using h2
            exact hxS (hx_eq ▸ S.neg_mem (S.smul_mem _ (S.sum_mem fun j _ ↦
              S.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩))))
          rw [hv0, zero_smul, zero_add] at hv
          exact Fin.cases hv0 (Fintype.linearIndependent_iff.mp hX' (fun j ↦ v j.succ) hv)
        exact measure_mono_null hsub (Measure.addHaar_submodule volume S hS_ne_top)
      rw [ae_iff]
      change volume bad = 0
      rw [← hmp.symm.map_eq, Measure.map_apply e.symm.measurable hbad_meas]
      exact hnull'

private lemma absCont_pi {α : Type*} [MeasurableSpace α] {n : ℕ}
    {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν] (h : μ ≪ ν) :
    (Measure.pi fun _ : Fin n ↦ μ) ≪ (Measure.pi fun _ : Fin n ↦ ν) := by
  induction n with
  | zero =>
      refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have hsu : s = Set.univ := Set.eq_univ_of_forall fun y ↦ by
          simpa only [Subsingleton.elim y x] using hx
        rw [hsu] at hs ⊢; simp at hs ⊢
  | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
      have hμ := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).map_eq
      have hν := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0).map_eq
      refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
      have hs0' : (ν.prod (Measure.pi fun _ : Fin n ↦ ν)) (e.symm ⁻¹' s) = 0 := by
        rw [← hν, Measure.map_apply e.measurable (e.symm.measurable hs)]
        simpa [Set.preimage_preimage] using hs0
      have hμ' := (h.prod ih) hs0'
      rw [← hμ, Measure.map_apply e.measurable (e.symm.measurable hs)] at hμ'
      simpa [Set.preimage_preimage] using hμ'

theorem ae_linearIndependent_of_absCont {n d : ℕ} (hnd : n ≤ d)
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hP : P.toMeasure ≪ volume) :
    ∀ᵐ D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ
      ∂(Measure.pi fun _ : Fin n ↦ P.toMeasure),
      LinearIndependent ℝ (fun i ↦ (D i).1) := by
  let E := EuclideanSpace ℝ (Fin d)
  let PX : Measure E := P.toMeasure.map Prod.fst
  have hPX_ac : PX ≪ (volume : Measure E) := Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ by
    rw [Measure.map_apply measurable_fst hs]
    refine hP ?_
    have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set ℝ) := by ext ⟨x, y⟩; simp
    rw [hpre, Measure.volume_eq_prod, Measure.prod_prod, hs0, zero_mul]
  have hpi_ac : (Measure.pi fun _ : Fin n ↦ PX) ≪ (volume : Measure (Fin n → E)) := by
    rw [MeasureTheory.volume_pi]; exact absCont_pi hPX_ac
  have hmap : (Measure.pi fun _ : Fin n ↦ P.toMeasure).map
      (fun D : Fin n → E × ℝ ↦ fun i ↦ (D i).1) = Measure.pi fun _ : Fin n ↦ PX :=
    Measure.pi_map_pi (μ := fun _ : Fin n ↦ P.toMeasure)
      (f := fun _ : Fin n ↦ (Prod.fst : E × ℝ → E)) (fun _ ↦ measurable_fst.aemeasurable)
  have hnull : (Measure.pi fun _ : Fin n ↦ PX)
      {X : Fin n → E | LinearIndependent ℝ X}ᶜ = 0 :=
    hpi_ac (ae_iff.mp (ae_linearIndependent_volume_pi hnd))
  rw [ae_iff]
  have hmeas : Measurable (fun D : Fin n → E × ℝ ↦ fun i ↦ (D i).1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  rw [← hmap, Measure.map_apply hmeas (measurableSet_linearIndependent n d).compl] at hnull
  exact hnull

theorem empiricalClassRisk_linearClass_eq_zero_of_linearIndependent {n d : ℕ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ}
    (hX : LinearIndependent ℝ (fun i ↦ (D i).1)) :
    empiricalClassRisk (linearClass d) sqLoss D = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let X : Fin n → E := fun i ↦ (D i).1
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range X)
  let b : Module.Basis (Fin n) ℝ S := Module.Basis.span hX
  let φ : S →ₗ[ℝ] ℝ := b.constr ℝ fun i ↦ (D i).2
  let ψ : E →ₗ[ℝ] ℝ := φ.comp S.orthogonalProjectionOnto.toLinearMap
  let β : E := WithLp.toLp 2 fun j : Fin d ↦ ψ (EuclideanSpace.single j 1)
  have hψ : ∀ x : E, ψ x = ⟪x, β⟫ := fun x ↦ by
    have hx : x = ∑ j : Fin d, x j • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    simp_rw [map_smul, smul_eq_mul]
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      change x j * ψ (EuclideanSpace.single j 1) = β j * x j; ring
  have hinterp : ∀ i : Fin n, ⟪(D i).1, β⟫ = (D i).2 := fun i ↦ by
    rw [← hψ (X i)]
    have hmem : X i ∈ S := Submodule.subset_span ⟨i, rfl⟩
    have hproj : S.orthogonalProjectionOnto (X i) = ⟨X i, hmem⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨X i, hmem⟩
    have hbi : b i = ⟨X i, hmem⟩ := Module.Basis.span_apply hX i
    change φ (S.orthogonalProjectionOnto (X i)) = (D i).2
    rw [hproj, ← hbi]
    exact Module.Basis.constr_basis b ℝ (fun k ↦ (D k).2) i
  refine le_antisymm ?_ bot_le
  refine (empiricalClassRisk_le (f := fun x ↦ ⟪x, β⟫) (mem_linearClass_iff.mpr ⟨β, rfl⟩)).trans ?_
  rw [empiricalRisk_def]
  simp [sqLoss_def, hinterp]

private lemma ae_not_interpolates_linearClass_succ (d : ℕ)
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hP : P.toMeasure ≪ volume) :
    ∀ᵐ D : Fin (d + 1) → EuclideanSpace ℝ (Fin d) × ℝ
      ∂(Measure.pi fun _ : Fin (d + 1) ↦ P.toMeasure),
      0 < empiricalClassRisk (linearClass d) sqLoss D := by
  let E := EuclideanSpace ℝ (Fin d)
  let Z := E × ℝ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ Z) (Fin.last d)
  let Pd : Measure (Fin d → Z) := Measure.pi fun _ : Fin d ↦ P.toMeasure
  have hmp : MeasurePreserving e
      (Measure.pi fun _ : Fin (d + 1) ↦ P.toMeasure) (P.toMeasure.prod Pd) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ P.toMeasure) (Fin.last d)
  let β0 : (Fin d → Z) → E := fun D' ↦
    WithLp.toLp 2 ((rowMatrix fun i ↦ (D' i).1)⁻¹ *ᵥ fun i ↦ (D' i).2)
  have hβ0_meas : Measurable β0 := by
    have hX_cont : Continuous (fun D' : Fin d → Z ↦ rowMatrix fun i ↦ (D' i).1) :=
      continuous_rowMatrix.comp (continuous_pi fun i ↦ continuous_fst.comp (continuous_apply i))
    have hinv_entry : ∀ i j : Fin d,
        Measurable (fun D' : Fin d → Z ↦ (rowMatrix fun k ↦ (D' k).1)⁻¹ i j) := fun i j ↦ by
      have heq : (fun D' : Fin d → Z ↦ (rowMatrix fun k ↦ (D' k).1)⁻¹ i j) =
          fun D' ↦ ((rowMatrix fun k ↦ (D' k).1).det)⁻¹ *
            (rowMatrix fun k ↦ (D' k).1).adjugate i j := by
        ext D'; simp [Matrix.inv_def, Ring.inverse_eq_inv']
      rw [heq]
      have hadj : Continuous (fun D' : Fin d → Z ↦ (rowMatrix fun k ↦ (D' k).1).adjugate i j) := by
        simp_rw [Matrix.adjugate_apply]
        exact (hX_cont.matrix_updateRow j continuous_const).matrix_det
      exact (hX_cont.matrix_det.measurable.inv).mul hadj.measurable
    have hmul : Measurable (fun D' : Fin d → Z ↦
        (rowMatrix fun k ↦ (D' k).1)⁻¹ *ᵥ fun k ↦ (D' k).2) :=
      measurable_pi_iff.mpr fun i ↦
        Finset.measurable_sum Finset.univ fun j _ ↦
          (hinv_entry i j).mul (measurable_snd.comp (measurable_pi_apply j))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp hmul
  let badHyp : Set (Z × (Fin d → Z)) := {p | p.1.2 = ⟪p.1.1, β0 p.2⟫}
  have hbadHyp_meas : MeasurableSet badHyp :=
    measurableSet_eq_fun (measurable_snd.comp measurable_fst)
      (continuous_inner.measurable.comp
        ((measurable_fst.comp measurable_fst).prodMk (hβ0_meas.comp measurable_snd)))
  have hbadHyp_null : (P.toMeasure.prod Pd) badHyp = 0 := by
    rw [Measure.prod_apply_symm hbadHyp_meas]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hbadHyp_meas)).mpr
      (Filter.Eventually.of_forall fun D' ↦ hP ?_)
    have hslice_meas : MeasurableSet ((fun z : Z ↦ (z, D')) ⁻¹' badHyp) :=
      (measurable_id.prodMk measurable_const) hbadHyp_meas
    rw [Measure.volume_eq_prod, Measure.prod_apply hslice_meas]
    have hzero : ∀ x : E, (volume : Measure ℝ) (Prod.mk x ⁻¹' ((fun z : Z ↦ (z, D')) ⁻¹' badHyp)) =
        0 := fun x ↦ by
      have heq : Prod.mk x ⁻¹' ((fun z : Z ↦ (z, D')) ⁻¹' badHyp) = {⟪x, β0 D'⟫} := by
        ext y; simp [badHyp]
      rw [heq, Real.volume_singleton]
    simp_rw [hzero, lintegral_zero]
  have hae_hyp : ∀ᵐ p ∂(P.toMeasure.prod Pd), p.1.2 ≠ ⟪p.1.1, β0 p.2⟫ :=
    ae_iff.mpr (by simpa [badHyp] using hbadHyp_null)
  have hae_li : ∀ᵐ p : Z × (Fin d → Z) ∂(P.toMeasure.prod Pd),
      LinearIndependent ℝ (fun i ↦ (p.2 i).1) :=
    (MeasureTheory.measurePreserving_snd (μ := P.toMeasure) (ν := Pd)).quasiMeasurePreserving.ae
      (ae_linearIndependent_of_absCont (le_refl d) hP)
  have hae_prod : ∀ᵐ p : Z × (Fin d → Z) ∂(P.toMeasure.prod Pd),
      0 < empiricalClassRisk (linearClass d) sqLoss (e.symm p) := by
    filter_upwards [hae_hyp, hae_li] with ⟨z, D'⟩ hneq hli
    let D : Fin (d + 1) → Z := e.symm (z, D')
    have hD_cast : ∀ i : Fin d, D i.castSucc = D' i := fun i ↦ by
      have hcast : i.castSucc = (Fin.last d).succAbove i :=
        Fin.ext (by simp [Fin.succAbove_last])
      rw [hcast]; simp [D, e]
    have hD_last : D (Fin.last d) = z := by simp [D, e]
    let X : Fin (d + 1) → E := fun i ↦ (D i).1
    let y : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 fun i ↦ (D i).2
    have hno_beta : ¬ ∃ β : E, ∀ i : Fin (d + 1), ⟪X i, β⟫ = y i := by
      rintro ⟨β, hβ⟩
      let M : Matrix (Fin d) (Fin d) ℝ := rowMatrix fun i ↦ (D' i).1
      have hdet_pos : 0 < (M * Mᵀ).det := by
        simpa [M, gramMat_eq_mul_transpose] using gramMat_det_pos_of_linearIndependent hli
      have hdet_ne : M.det ≠ 0 := fun h0 ↦ by
        rw [Matrix.det_mul, h0, zero_mul] at hdet_pos; exact lt_irrefl 0 hdet_pos
      have hMβ : M *ᵥ β.ofLp = fun i : Fin d ↦ (D' i).2 := by
        ext i; rw [rowMatrix_mulVec]
        simpa [X, y, hD_cast i] using hβ i.castSucc
      have hβ_eq : β = β0 D' := by
        ext j
        have h := congrArg (fun w ↦ (M⁻¹ *ᵥ w) j) hMβ
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne),
          Matrix.one_mulVec] at h
      have hlast := hβ (Fin.last d)
      rw [hβ_eq] at hlast
      exact hneq (by simpa [X, y, hD_last] using hlast.symm)
    have hproj_pos : 0 < ‖colSpanOrthProj X y‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hno_beta ((colSpanOrthProj_eq_zero_iff X y).mp h0))
    have hlb : ((d + 1 : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (‖colSpanOrthProj X y‖ ^ 2) ≤
        empiricalClassRisk (linearClass d) sqLoss D := by
      refine le_empiricalClassRisk_iff.mpr ?_
      rintro _ ⟨β, rfl⟩
      rw [empiricalRisk_def]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      have hsum_real : ‖colSpanOrthProj X y‖ ^ 2 ≤
          ∑ i : Fin (d + 1), sqLoss (fun x ↦ ⟪x, β⟫) (D i) :=
        (norm_colSpanOrthProj_sq_le_sum_sq D β).trans_eq
          (Finset.sum_congr rfl fun i _ ↦ by rw [sqLoss_def]; ring)
      calc
        ENNReal.ofReal (‖colSpanOrthProj X y‖ ^ 2)
            ≤ ENNReal.ofReal (∑ i : Fin (d + 1), sqLoss (fun x ↦ ⟪x, β⟫) (D i)) :=
              ENNReal.ofReal_le_ofReal hsum_real
        _ = ∑ i : Fin (d + 1), ENNReal.ofReal (sqLoss (fun x ↦ ⟪x, β⟫) (D i)) :=
              ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sqLoss_nonneg _ _
    exact (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by simp))
      (ENNReal.ofReal_pos.mpr hproj_pos).ne').trans_le hlb
  filter_upwards [hmp.quasiMeasurePreserving.ae hae_prod] with D hD
  have hD' : 0 < empiricalClassRisk (linearClass d) sqLoss (e.symm (e D)) := hD
  rwa [MeasurableEquiv.symm_apply_apply] at hD'

theorem ae_not_interpolates_linearClass_of_gt {n d : ℕ} (hdn : d < n)
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hP : P.toMeasure ≪ volume) :
    ∀ᵐ D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ
      ∂(Measure.pi fun _ : Fin n ↦ P.toMeasure),
      0 < empiricalClassRisk (linearClass d) sqLoss D := by
  have hle : d + 1 ≤ n := Nat.succ_le_of_lt hdn
  let Z := EuclideanSpace ℝ (Fin d) × ℝ
  let proj : (Fin n → Z) → (Fin (d + 1) → Z) := fun D i ↦ D (Fin.castLE hle i)
  have hproj_meas : Measurable proj :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castLE hle i)
  have hproj_mp : MeasurePreserving proj
      (Measure.pi fun _ : Fin n ↦ P.toMeasure)
      (Measure.pi fun _ : Fin (d + 1) ↦ P.toMeasure) := by
    refine ⟨hproj_meas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply hproj_meas (MeasurableSet.univ_pi hs)]
    let t : Fin n → Set Z := fun j ↦ if hj : j.1 < d + 1 then s ⟨j.1, hj⟩ else Set.univ
    have hpre : proj ⁻¹' Set.univ.pi s = Set.univ.pi t := by
      ext D; simp only [Set.mem_preimage, Set.mem_univ_pi, proj, t]
      exact ⟨fun h j ↦ by
        split_ifs with hj
        · exact h ⟨j.1, hj⟩
        · trivial,
        fun h i ↦ by simpa [i.isLt] using h (Fin.castLE hle i)⟩
    rw [hpre, Measure.pi_pi]
    refine (Finset.prod_subset (s₁ := Finset.univ.image (Fin.castLE hle))
      (Finset.subset_univ _) ?_).symm.trans ?_
    · intro j _ hj
      have hnot : ¬ j.1 < d + 1 := fun hlt ↦
        hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      dsimp only [t]
      rw [dite_eq_right hnot]
      exact measure_univ
    · rw [Finset.prod_image (fun a _ b _ hab ↦ Fin.castLE_injective hle hab)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [t]
      rw [dite_eq_left (show (Fin.castLE hle i : ℕ) < d + 1 from i.isLt)]
      rfl
  filter_upwards [hproj_mp.quasiMeasurePreserving.ae (ae_not_interpolates_linearClass_succ d hP)]
    with D hD
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  exact hD.ne' (empiricalClassRisk_sub_eq_zero hle sqLoss h0)

private lemma posInterpolationCapacity_linearClass_le {d : ℕ}
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hP : P.toMeasure ≪ volume) :
    posInterpolationCapacity (linearClass d) P sqLoss ≤ (d : ℕ∞) := by
  rw [posInterpolationCapacity_def]
  refine iSup₂_le fun n hn ↦ ?_
  by_contra hgt
  rw [not_le] at hgt
  have hdn : d < n := by exact_mod_cast hgt
  have hzero : (Measure.pi fun _ : Fin n ↦ P.toMeasure)
      {D | empiricalClassRisk (linearClass d) sqLoss D = 0} = 0 := by
    have hae := ae_not_interpolates_linearClass_of_gt hdn hP
    rw [ae_iff] at hae
    simpa only [not_lt, nonpos_iff_eq_zero] using hae
  rw [hzero] at hn
  exact lt_irrefl 0 hn

/-- Almost-sure interpolation capacity of `linearClass d` under squared loss equals `d` whenever
`P ≪ volume`. -/
theorem interpolationCapacity_linearClass_eq {d : ℕ}
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hP : P.toMeasure ≪ volume) :
    interpolationCapacity (linearClass d) P sqLoss = (d : ℕ∞) := by
  have hge : (d : ℕ∞) ≤ interpolationCapacity (linearClass d) P sqLoss := by
    have hae : ∀ᵐ D : Fin d → EuclideanSpace ℝ (Fin d) × ℝ
        ∂(Measure.pi fun _ : Fin d ↦ P.toMeasure),
        empiricalClassRisk (linearClass d) sqLoss D = 0 :=
      (ae_linearIndependent_of_absCont (le_refl d) hP).mono fun _ ↦
        empiricalClassRisk_linearClass_eq_zero_of_linearIndependent
    rw [interpolationCapacity_def]
    exact le_trans (le_iSup (fun _ : ∀ᵐ D ∂(Measure.pi fun _ : Fin d ↦ P.toMeasure),
        empiricalClassRisk (linearClass d) sqLoss D = 0 ↦ (d : ℕ∞)) hae)
      (le_iSup (fun n : ℕ ↦ ⨆ (_ : ∀ᵐ D ∂(Measure.pi fun _ : Fin n ↦ P.toMeasure),
        empiricalClassRisk (linearClass d) sqLoss D = 0), (n : ℕ∞)) d)
  exact le_antisymm ((interpolationCapacity_le_posInterpolationCapacity _ _ _).trans
    (posInterpolationCapacity_linearClass_le hP)) hge

/-- Positive-probability interpolation capacity of `linearClass d` under squared loss equals `d`
whenever `P ≪ volume`. -/
theorem posInterpolationCapacity_linearClass_eq {d : ℕ}
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hP : P.toMeasure ≪ volume) :
    posInterpolationCapacity (linearClass d) P sqLoss = (d : ℕ∞) :=
  le_antisymm (posInterpolationCapacity_linearClass_le hP)
    ((interpolationCapacity_linearClass_eq hP).symm.trans_le
      (interpolationCapacity_le_posInterpolationCapacity _ _ _))

end LinearCapacity

/-! ### 4. Linear Model Hardness (`thm:linear_example`, `main.tex:432-435`, `supp.tex:292-300`) -/

section LinearHardness

/-- **Linear model hardness**: for any `n, d : ℕ`, `α ∈ [0, 1]`, and valid deterministic
distribution-free `1 - α` lower bound `L` for `linearClass d`,
`P^n { D | 0 < L D } ≤ α + lambdaLin n d P`. -/
theorem prob_pos_le_alpha_add_lambdaLin {n d : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {L : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ≥0∞}
    (hL : DFLowerBound (linearClass d) sqLoss α n L)
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    (Measure.pi fun _ : Fin n ↦ P.toMeasure).real {D | 0 < L D} ≤ α + lambdaLin n d P := by
  let Z := EuclideanSpace ℝ (Fin d) × ℝ
  let A : Set (Fin n → Z) := {D | 0 < L D}
  have hA : MeasurableSet A := hL.measurable measurableSet_Ioi
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨Q, hQ, hQlt⟩ := exists_mem_noiselessLinearMixtures_tvProb_lt (n := n) P hδ
  obtain ⟨Θ, mΘ, ν, K, hK, hae, hmix⟩ := hQ
  have hQ_le : Q.toMeasure A ≤ ENNReal.ofReal α := by
    rw [hmix A hA]
    have hae_le : ∀ᵐ θ ∂ν.toMeasure, (Measure.pi fun _ : Fin n ↦ K θ) A ≤ ENNReal.ofReal α := by
      filter_upwards [hae] with θ hθ
      let Pθ : ProbabilityMeasure Z := ⟨K θ, hK.isProbabilityMeasure θ⟩
      have hrisk := modelClassRisk_linearClass_eq_zero_of_mem_noiselessLinear
        (mem_noiselessLinear_iff.mpr hθ : Pθ ∈ NoiselessLinear d)
      have hcov := hL.measure_gt_le hα0 hα1 Pθ
      change (Measure.pi fun _ : Fin n ↦ K θ) {D | modelClassRisk (linearClass d) Pθ sqLoss < L D} ≤
        ENNReal.ofReal α at hcov
      simpa only [A, hrisk] using hcov
    exact (lintegral_mono_ae hae_le).trans_eq (by simp)
  have hQ_real : Q.toMeasure.real A ≤ α := ENNReal.toReal_le_of_le_ofReal hα0 hQ_le
  have htv := measureReal_sub_le_tvProb
    (μ := Measure.pi fun _ : Fin n ↦ P.toMeasure) (ν := Q.toMeasure) hA
  linarith

/-- **Randomized linear model hardness**: for any `n, d : ℕ`, `α ∈ [0, 1]`, and valid randomized
distribution-free `1 - α` lower bound `L` for `linearClass d`,
`(P^n ⊗ Unif[0, 1]) { p | 0 < L p.1 p.2 } ≤ α + lambdaLin n d P`. -/
theorem rand_prob_pos_le_alpha_add_lambdaLin {n d : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {L : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ → ℝ≥0∞}
    (hL : RandDFLowerBound (linearClass d) sqLoss α n L)
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    ((Measure.pi fun _ : Fin n ↦ P.toMeasure).prod unifUnitInterval).real
        {p | 0 < L p.1 p.2} ≤ α + lambdaLin n d P := by
  let Z := EuclideanSpace ℝ (Fin d) × ℝ
  let A : Set ((Fin n → Z) × ℝ) := {p | 0 < L p.1 p.2}
  have hA : MeasurableSet A := hL.measurable measurableSet_Ioi
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨Q, hQ, hQlt⟩ := exists_mem_noiselessLinearMixtures_tvProb_lt (n := n) P hδ
  obtain ⟨Θ, mΘ, ν, K, hK, hae, hmix⟩ := hQ
  have : IsMarkovKernel (piKernelAux K n).1 := (piKernelAux K n).2
  let κ : ProbabilityTheory.Kernel Θ ((Fin n → Z) × ℝ) :=
    (piKernelAux K n).1 ×ₖ (ProbabilityTheory.Kernel.const Θ unifUnitInterval)
  have hprod_eq : Q.toMeasure.prod unifUnitInterval = κ ∘ₘ ν.toMeasure := by
    refine (Measure.ext_prod fun {s t} hs ht ↦ ?_).symm
    rw [Measure.bind_apply (hs.prod ht) κ.aemeasurable, Measure.prod_prod, hmix s hs,
      ← lintegral_mul_const _ (measurable_measure_pi_kernel n K hs)]
    refine lintegral_congr fun θ ↦ ?_
    simp [κ, ProbabilityTheory.Kernel.prod_apply, piKernelAux_apply, Measure.prod_prod]
  have hQ_le : (Q.toMeasure.prod unifUnitInterval) A ≤ ENNReal.ofReal α := by
    rw [hprod_eq, Measure.bind_apply hA κ.aemeasurable]
    have hae_le : ∀ᵐ θ ∂ν.toMeasure, κ θ A ≤ ENNReal.ofReal α := by
      filter_upwards [hae] with θ hθ
      let Pθ : ProbabilityMeasure Z := ⟨K θ, hK.isProbabilityMeasure θ⟩
      have hrisk := modelClassRisk_linearClass_eq_zero_of_mem_noiselessLinear
        (mem_noiselessLinear_iff.mpr hθ : Pθ ∈ NoiselessLinear d)
      have hκθ : κ θ = (Measure.pi fun _ : Fin n ↦ Pθ.toMeasure).prod unifUnitInterval := by
        simp [κ, ProbabilityTheory.Kernel.prod_apply, piKernelAux_apply, Pθ]
      simpa only [hκθ, A, hrisk] using hL.measure_gt_le hα0 hα1 Pθ
    exact (lintegral_mono_ae hae_le).trans_eq (by simp)
  have hQ_real : (Q.toMeasure.prod unifUnitInterval).real A ≤ α :=
    ENNReal.toReal_le_of_le_ofReal hα0 hQ_le
  have htv1 := measureReal_sub_le_tvProb
    (μ := (Measure.pi fun _ : Fin n ↦ P.toMeasure).prod unifUnitInterval)
    (ν := Q.toMeasure.prod unifUnitInterval) hA
  have htv2 : tvProb ((Measure.pi fun _ : Fin n ↦ P.toMeasure).prod unifUnitInterval)
      (Q.toMeasure.prod unifUnitInterval) ≤
      tvProb (Measure.pi fun _ : Fin n ↦ P.toMeasure) Q.toMeasure := by
    simpa [tvProb_self] using tvProb_prod_le
      (μ₁ := Measure.pi fun _ : Fin n ↦ P.toMeasure) (ν₁ := Q.toMeasure)
      (μ₂ := unifUnitInterval) (ν₂ := unifUnitInterval)
  linarith

end LinearHardness

/-! ### 5. Truncated ERM Lower Bound for Linear Models
(`thm:linear_example_extension_trunc_loss`, `supp.tex:568-630`) -/

section LinearTruncERM

theorem measurable_truncEmpiricalClassRisk_linearClass {n d : ℕ} (B : ℝ) :
    Measurable (fun D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      truncEmpiricalClassRisk (linearClass d) sqLoss D B) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq E
  have heq : (fun D : Fin n → E × ℝ ↦ truncEmpiricalClassRisk (linearClass d) sqLoss D B) =
      fun D ↦ ⨅ k : ℕ, truncEmpiricalRisk sqLoss D B (fun x ↦ ⟪x, u k⟫) := by
    ext D
    rw [truncEmpiricalClassRisk_def]
    refine le_antisymm
      (le_iInf fun k ↦ biInf_le (fun g ↦ truncEmpiricalRisk sqLoss D B g) ⟨u k, rfl⟩)
      (le_iInf₂ fun f hf ↦ ?_)
    obtain ⟨β, rfl⟩ := hf
    let φ : E → ℝ≥0∞ := fun b ↦ truncEmpiricalRisk sqLoss D B (fun x ↦ ⟪x, b⟫)
    have hφ_cont : Continuous φ := by
      have hterm : ∀ i : Fin n, Continuous (fun b : E ↦
          ENNReal.ofReal (min ((⟪(D i).1, b⟫ - (D i).2) ^ 2) B)) := fun i ↦
        ENNReal.continuous_ofReal.comp
          ((((continuous_const.inner continuous_id).sub continuous_const).pow 2).min
            continuous_const)
      have hsum : Continuous (fun b : E ↦
          ∑ i : Fin n, ENNReal.ofReal (min ((⟪(D i).1, b⟫ - (D i).2) ^ 2) B)) :=
        Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp [continuous_const])
          fun a s ha ih ↦ by simp_rw [Finset.sum_insert ha]; exact (hterm a).add ih
      have hmul : Continuous (fun b : E ↦ (n : ℝ≥0∞)⁻¹ *
          ∑ i : Fin n, ENNReal.ofReal (min ((⟪(D i).1, b⟫ - (D i).2) ^ 2) B)) := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]; exact continuous_const
        · exact (ENNReal.continuous_const_mul
            (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hn.ne'))).comp hsum
      simpa only [φ, truncEmpiricalRisk_def, sqLoss_def] using hmul
    let r : ℝ≥0∞ := ⨅ k : ℕ, φ (u k)
    have hsub : Set.range u ⊆ φ ⁻¹' Set.Ici r := by
      rintro _ ⟨k, rfl⟩; exact iInf_le (fun m ↦ φ (u m)) k
    have huniv : Set.univ ⊆ φ ⁻¹' Set.Ici r := by
      rw [← hu.closure_eq]; exact (isClosed_Ici.preimage hφ_cont).closure_subset_iff.mpr hsub
    exact huniv (Set.mem_univ β)
  rw [heq]
  exact Measurable.iInf fun k ↦ measurable_truncEmpiricalRisk
    (measurable_sqLoss (continuous_id.inner continuous_const).measurable) B

private lemma sub_sq_div_le_min (t B : ℝ) (hB : 0 < B) : t - t ^ 2 / B ≤ min t B := by
  refine le_min ?_ ?_
  · have : 0 ≤ t ^ 2 / B := by positivity
    linarith
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    exact (le_div_iff₀ hB).mpr (by nlinarith [sq_nonneg (t - B / 2)])

private lemma trunc_linear_pointwise_lower_bound {n d : ℕ} (hn : 1 ≤ n)
    {B γ lam₀ lam₁ : ℝ} (hB : 0 < B) (hγ : 0 < γ) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ)
    (hY4 : (1 / (n : ℝ)) * ∑ i : Fin n, (D i).2 ^ 4 ≤ γ)
    (hX2 : ∀ b : EuclideanSpace ℝ (Fin d),
      lam₀ * ‖b‖ ^ 2 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ⟪(D i).1, b⟫ ^ 2)
    (hX4 : ∀ b : EuclideanSpace ℝ (Fin d),
      (1 / (n : ℝ)) * ∑ i : Fin n, ⟪(D i).1, b⟫ ^ 4 ≤ lam₁ * ‖b‖ ^ 4)
    (β : EuclideanSpace ℝ (Fin d)) :
    (1 / (n : ℝ)) * ‖colSpanOrthProj (fun i ↦ (D i).1) (WithLp.toLp 2 fun i ↦ (D i).2)‖ ^ 2 -
        (8 * γ + 128 * γ * lam₁ / lam₀ ^ 2) / B ≤
      (1 / (n : ℝ)) * ∑ i : Fin n, min ((⟪(D i).1, β⟫ - (D i).2) ^ 2) B := by
  let X : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ (D i).1
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (D i).2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hbig : 4 * Real.sqrt γ / lam₀ < ‖β‖ ^ 2
  · have hβ_pos : 0 < ‖β‖ := by
      have hsq : 0 < ‖β‖ ^ 2 := lt_trans (by positivity) hbig
      rcases (norm_nonneg β).eq_or_lt with h0 | hpos
      · rw [← h0] at hsq; norm_num at hsq
      · exact hpos
    let u : EuclideanSpace ℝ (Fin d) := (‖β‖)⁻¹ • β
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hβ_pos.le),
        inv_mul_cancel₀ hβ_pos.ne']
    have hpt : ∀ i : Fin n,
        -(D i).2 ^ 2 + (2 * Real.sqrt γ / lam₀) * ⟪X i, u⟫ ^ 2 -
            (4 * γ / (B * lam₀ ^ 2)) * ⟪X i, u⟫ ^ 4 ≤
          min ((⟪X i, β⟫ - (D i).2) ^ 2) B := fun i ↦ by
      have hinner : ⟪X i, β⟫ ^ 2 = ‖β‖ ^ 2 * ⟪X i, u⟫ ^ 2 := by
        have h : ⟪X i, u⟫ = (‖β‖)⁻¹ * ⟪X i, β⟫ := by simp [u, real_inner_smul_right]
        rw [h, mul_pow, inv_pow]; field_simp [hβ_pos.ne']
      have h1 : (1 / 2 : ℝ) * ⟪X i, β⟫ ^ 2 - (D i).2 ^ 2 ≤ (⟪X i, β⟫ - (D i).2) ^ 2 := by
        nlinarith [sq_nonneg (⟪X i, β⟫ - 2 * (D i).2)]
      have h2 : min ((1 / 2 : ℝ) * ⟪X i, β⟫ ^ 2) B - (D i).2 ^ 2 ≤
          min ((1 / 2 : ℝ) * ⟪X i, β⟫ ^ 2 - (D i).2 ^ 2) B :=
        le_min (by linarith [min_le_left ((1 / 2 : ℝ) * ⟪X i, β⟫ ^ 2) B])
          (by linarith [min_le_right ((1 / 2 : ℝ) * ⟪X i, β⟫ ^ 2) B, sq_nonneg (D i).2])
      have h3 : (2 * Real.sqrt γ / lam₀) * ⟪X i, u⟫ ^ 2 ≤ (1 / 2 : ℝ) * ⟪X i, β⟫ ^ 2 := by
        rw [hinner]
        have := mul_le_mul_of_nonneg_right hbig.le (sq_nonneg ⟪X i, u⟫)
        linarith [show (1 / 2 : ℝ) * (4 * Real.sqrt γ / lam₀) * ⟪X i, u⟫ ^ 2 =
          (2 * Real.sqrt γ / lam₀) * ⟪X i, u⟫ ^ 2 by ring]
      have h4 := sub_sq_div_le_min ((2 * Real.sqrt γ / lam₀) * ⟪X i, u⟫ ^ 2) B hB
      have h4_eq : ((2 * Real.sqrt γ / lam₀) * ⟪X i, u⟫ ^ 2) ^ 2 / B =
          (4 * γ / (B * lam₀ ^ 2)) * ⟪X i, u⟫ ^ 4 := by
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hγ.le]; ring
      rw [h4_eq] at h4
      linarith [min_le_min_right B h3, min_le_min_right B h1]
    have hsum := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpt i)
      (show 0 ≤ 1 / (n : ℝ) by positivity)
    have hexpand : (1 / (n : ℝ)) * ∑ i : Fin n,
        (-(D i).2 ^ 2 + (2 * Real.sqrt γ / lam₀) * ⟪X i, u⟫ ^ 2 -
          (4 * γ / (B * lam₀ ^ 2)) * ⟪X i, u⟫ ^ 4) =
        -((1 / (n : ℝ)) * ∑ i : Fin n, (D i).2 ^ 2) +
          (2 * Real.sqrt γ / lam₀) * ((1 / (n : ℝ)) * ∑ i : Fin n, ⟪X i, u⟫ ^ 2) -
          (4 * γ / (B * lam₀ ^ 2)) * ((1 / (n : ℝ)) * ∑ i : Fin n, ⟪X i, u⟫ ^ 4) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum]; ring
    have hterm2 : 2 * Real.sqrt γ ≤
        (2 * Real.sqrt γ / lam₀) * ((1 / (n : ℝ)) * ∑ i : Fin n, ⟪X i, u⟫ ^ 2) := by
      have h := mul_le_mul_of_nonneg_left (hX2 u) (show 0 ≤ 2 * Real.sqrt γ / lam₀ by positivity)
      rw [hu_norm, one_pow, mul_one] at h
      have : 2 * Real.sqrt γ / lam₀ * lam₀ = 2 * Real.sqrt γ := by field_simp [hlam₀.ne']
      linarith
    have hterm3 : (4 * γ / (B * lam₀ ^ 2)) * ((1 / (n : ℝ)) * ∑ i : Fin n, ⟪X i, u⟫ ^ 4) ≤
        4 * γ * lam₁ / (B * lam₀ ^ 2) := by
      have h := mul_le_mul_of_nonneg_left (hX4 u) (show 0 ≤ 4 * γ / (B * lam₀ ^ 2) by positivity)
      rw [hu_norm, one_pow, mul_one] at h
      exact h.trans_eq (by ring)
    have hY2_le : (1 / (n : ℝ)) * ∑ i : Fin n, (D i).2 ^ 2 ≤ Real.sqrt γ := by
      have hcs : (∑ i : Fin n, (D i).2 ^ 2) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (D i).2 ^ 4 := by
        have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n ↦ (D i).2 ^ 2)
        have h4 : ∑ i : Fin n, ((D i).2 ^ 2) ^ 2 = ∑ i : Fin n, (D i).2 ^ 4 :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        simpa [Finset.card_univ, Fintype.card_fin, h4] using h
      have hsq_le : ((1 / (n : ℝ)) * ∑ i : Fin n, (D i).2 ^ 2) ^ 2 ≤ γ := by
        have hdiv : ((1 / (n : ℝ)) * ∑ i : Fin n, (D i).2 ^ 2) ^ 2 ≤
            (1 / (n : ℝ)) * ∑ i : Fin n, (D i).2 ^ 4 := by
          rw [mul_pow, one_div, inv_pow, inv_mul_le_iff₀ (pow_pos hn_pos 2)]
          have : (n : ℝ) ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (D i).2 ^ 4) =
              (n : ℝ) * ∑ i : Fin n, (D i).2 ^ 4 := by field_simp [hn_pos.ne']
          linarith
        exact hdiv.trans hY4
      rw [← Real.sqrt_sq (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      exact Real.sqrt_le_sqrt hsq_le
    have hproj_le : (1 / (n : ℝ)) * ‖colSpanOrthProj X y‖ ^ 2 ≤
        (1 / (n : ℝ)) * ∑ i : Fin n, (D i).2 ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_colSpanOrthProj_le X y) 2).trans_eq ?_
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [y, Real.norm_eq_abs, sq_abs]
    have hc_le : 4 * γ * lam₁ / (B * lam₀ ^ 2) ≤ (8 * γ + 128 * γ * lam₁ / lam₀ ^ 2) / B := by
      rw [show 4 * γ * lam₁ / (B * lam₀ ^ 2) = (4 * γ * lam₁ / lam₀ ^ 2) / B by ring]
      refine div_le_div_of_nonneg_right ?_ hB.le
      have : 0 ≤ 8 * γ + 124 * γ * lam₁ / lam₀ ^ 2 := by positivity
      linarith [show 8 * γ + 128 * γ * lam₁ / lam₀ ^ 2 =
        4 * γ * lam₁ / lam₀ ^ 2 + (8 * γ + 124 * γ * lam₁ / lam₀ ^ 2) by ring]
    linarith
  · push Not at hbig
    have hpt : ∀ i : Fin n,
        ((D i).2 - ⟪X i, β⟫) ^ 2 - (8 * (D i).2 ^ 4 + 8 * ⟪X i, β⟫ ^ 4) / B ≤
          min ((⟪X i, β⟫ - (D i).2) ^ 2) B := fun i ↦ by
      have h1 := sub_sq_div_le_min ((⟪X i, β⟫ - (D i).2) ^ 2) B hB
      have h4 : ((⟪X i, β⟫ - (D i).2) ^ 2) ^ 2 ≤ 8 * (D i).2 ^ 4 + 8 * ⟪X i, β⟫ ^ 4 := by
        have ha : (⟪X i, β⟫ - (D i).2) ^ 2 ≤ 2 * ⟪X i, β⟫ ^ 2 + 2 * (D i).2 ^ 2 := by
          nlinarith [sq_nonneg (⟪X i, β⟫ + (D i).2)]
        have hb := pow_le_pow_left₀ (sq_nonneg _) ha 2
        nlinarith [sq_nonneg (⟪X i, β⟫ ^ 2 - (D i).2 ^ 2)]
      have hdiv := div_le_div_of_nonneg_right h4 hB.le
      have hsq : (⟪X i, β⟫ - (D i).2) ^ 2 = ((D i).2 - ⟪X i, β⟫) ^ 2 := by ring
      linarith
    have hsum := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpt i)
      (show 0 ≤ 1 / (n : ℝ) by positivity)
    have hexpand : (1 / (n : ℝ)) * ∑ i : Fin n,
        (((D i).2 - ⟪X i, β⟫) ^ 2 - (8 * (D i).2 ^ 4 + 8 * ⟪X i, β⟫ ^ 4) / B) =
        (1 / (n : ℝ)) * ∑ i : Fin n, ((D i).2 - ⟪X i, β⟫) ^ 2 -
          (8 * ((1 / (n : ℝ)) * ∑ i : Fin n, (D i).2 ^ 4) +
            8 * ((1 / (n : ℝ)) * ∑ i : Fin n, ⟪X i, β⟫ ^ 4)) / B := by
      simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
        ← Finset.mul_sum]; ring
    have hproj := mul_le_mul_of_nonneg_left (norm_colSpanOrthProj_sq_le_sum_sq D β)
      (show 0 ≤ 1 / (n : ℝ) by positivity)
    have hβ4 : ‖β‖ ^ 4 ≤ 16 * γ / lam₀ ^ 2 := by
      have hsq := pow_le_pow_left₀ (sq_nonneg ‖β‖) hbig 2
      have hl : (‖β‖ ^ 2) ^ 2 = ‖β‖ ^ 4 := by ring
      have hr : (4 * Real.sqrt γ / lam₀) ^ 2 = 16 * γ / lam₀ ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hγ.le]; ring
      linarith
    have hX4_bound := (hX4 β).trans (mul_le_mul_of_nonneg_left hβ4 hlam₁.le)
    have hnum : 8 * ((1 / (n : ℝ)) * ∑ i : Fin n, (D i).2 ^ 4) +
        8 * ((1 / (n : ℝ)) * ∑ i : Fin n, ⟪X i, β⟫ ^ 4) ≤ 8 * γ + 128 * γ * lam₁ / lam₀ ^ 2 := by
      linarith [show 8 * (lam₁ * (16 * γ / lam₀ ^ 2)) = 128 * γ * lam₁ / lam₀ ^ 2 by ring]
    have hdiv := div_le_div_of_nonneg_right hnum hB.le
    linarith

/-- **Truncated ERM lower bound for low-dimensional linear models**: for `α ∈ (0, 1)`,
`1 ≤ d ≤ n`, `B > 0`, and empirical fourth-moment and second-moment bounds with constants
`γ, lam₀, lam₁ > 0`, `ermTruncLowerBound` tracks `n⁻¹ ‖colSpanOrthProj X Y‖²` up to
`√(2 * B² * log(1 / α) / n) + c / B` with explicit constant `c = 8γ + 128γλ₁/λ₀²`. -/
theorem ermTruncLowerBound_linearClass_ge {n d : ℕ} {α B γ lam₀ lam₁ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hB : 0 < B) (hγ : 0 < γ) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ)
    (hY4 : (1 / (n : ℝ)) * ∑ i : Fin n, (D i).2 ^ 4 ≤ γ)
    (hX2 : ∀ b : EuclideanSpace ℝ (Fin d),
      lam₀ * ‖b‖ ^ 2 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ⟪(D i).1, b⟫ ^ 2)
    (hX4 : ∀ b : EuclideanSpace ℝ (Fin d),
      (1 / (n : ℝ)) * ∑ i : Fin n, ⟪(D i).1, b⟫ ^ 4 ≤ lam₁ * ‖b‖ ^ 4) :
    (1 / (n : ℝ)) * ‖colSpanOrthProj (fun i ↦ (D i).1) (WithLp.toLp 2 fun i ↦ (D i).2)‖ ^ 2 -
        Real.sqrt (2 * B ^ 2 * Real.log (1 / α) / n) - (8 * γ + 128 * γ * lam₁ / lam₀ ^ 2) / B ≤
      (ermTruncLowerBound (linearClass d) sqLoss α B D).toReal := by
  have hn : 1 ≤ n := hd.trans hdn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hbase := truncEmpiricalClassRisk_sub_sqrt_le_ermTruncLowerBound
    (linearClass_nonempty d) hn sqLoss hα hB D
  let L : ℝ :=
    (1 / (n : ℝ)) * ‖colSpanOrthProj (fun i ↦ (D i).1) (WithLp.toLp 2 fun i ↦ (D i).2)‖ ^ 2 -
      (8 * γ + 128 * γ * lam₁ / lam₀ ^ 2) / B
  have hL_le : L ≤ (truncEmpiricalClassRisk (linearClass d) sqLoss D B).toReal := by
    by_cases hL0 : L ≤ 0
    · exact hL0.trans ENNReal.toReal_nonneg
    · push Not at hL0
      have henn : ENNReal.ofReal L ≤ truncEmpiricalClassRisk (linearClass d) sqLoss D B := by
        refine le_truncEmpiricalClassRisk_iff.mpr ?_
        rintro _ ⟨β, rfl⟩
        have hpt := trunc_linear_pointwise_lower_bound hn hB hγ hlam₀ hlam₁ D hY4 hX2 hX4 β
        rw [truncEmpiricalRisk_def]
        have hrhs : ENNReal.ofReal ((1 / (n : ℝ)) *
            ∑ i : Fin n, min ((⟪(D i).1, β⟫ - (D i).2) ^ 2) B) =
            (n : ℝ≥0∞)⁻¹ *
              ∑ i : Fin n, ENNReal.ofReal (min (sqLoss (fun x ↦ ⟪x, β⟫) (D i)) B) := by
          simp_rw [sqLoss_def]
          rw [ENNReal.ofReal_mul (by positivity), one_div, ENNReal.ofReal_inv_of_pos hn_pos,
            ENNReal.ofReal_natCast,
            ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ le_min (sq_nonneg _) hB.le)]
        rw [← hrhs]
        exact ENNReal.ofReal_le_ofReal hpt
      have htr := ENNReal.toReal_mono
        (truncEmpiricalClassRisk_ne_top (linearClass_nonempty d) hn sqLoss D B) henn
      rwa [ENNReal.toReal_ofReal hL0.le] at htr
  linarith

/-- Existential-constant formulation of the truncated ERM lower bound for low-dimensional linear
models, emphasizing that `c > 0` depends only on `γ`, `lam₀`, and `lam₁`. -/
theorem exists_const_ermTruncLowerBound_linearClass_ge
    {γ lam₀ lam₁ : ℝ} (hγ : 0 < γ) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n d : ℕ} {α B : ℝ},
        α ∈ Set.Ioo (0 : ℝ) 1 → 1 ≤ d → d ≤ n → 0 < B →
        ∀ D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
          (1 / (n : ℝ)) * ∑ i : Fin n, (D i).2 ^ 4 ≤ γ →
          (∀ b : EuclideanSpace ℝ (Fin d),
            lam₀ * ‖b‖ ^ 2 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ⟪(D i).1, b⟫ ^ 2) →
          (∀ b : EuclideanSpace ℝ (Fin d),
            (1 / (n : ℝ)) * ∑ i : Fin n, ⟪(D i).1, b⟫ ^ 4 ≤ lam₁ * ‖b‖ ^ 4) →
          (1 / (n : ℝ)) *
              ‖colSpanOrthProj (fun i ↦ (D i).1) (WithLp.toLp 2 fun i ↦ (D i).2)‖ ^ 2 -
              Real.sqrt (2 * B ^ 2 * Real.log (1 / α) / n) - c / B ≤
            (ermTruncLowerBound (linearClass d) sqLoss α B D).toReal :=
  ⟨8 * γ + 128 * γ * lam₁ / lam₀ ^ 2, by positivity,
    fun hα hd hdn hB D hY4 hX2 hX4 ↦
      ermTruncLowerBound_linearClass_ge hα hd hdn hB hγ hlam₀ hlam₁ D hY4 hX2 hX4⟩

end LinearTruncERM

end Papers.arxiv_2502_06765
