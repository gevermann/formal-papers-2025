module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HermiteBounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.CompMap
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.WithDensity
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.MeasureTheory.Measure.TotalVariation.Map
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian

/-!
# Core Definitions for Gaussian-Source Reductions (`arXiv:2510.07250`)

Core carriers, total variation distance helpers (`probTvDist`), Hermite polynomial bridges,
Gaussian source and location/nonlinear target models, signed kernels (`optimalSignedKernel`,
`truncSignedKernel`), Jordan normalization (`jordanPosMass`, `jordanNegMass`,
`truncMarkovKernel`), finite-horizon rejection sampling (`rejKernel`), TV deficiencies, and
Assumptions 1–3 from Lou, Bresler, and Pananjady (2025).
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2510_07250

/-! ### Probability total variation distance (`probTvDist`) -/

/-- Probability-normalized total variation distance `(1 / 2) * tvDist μ ν ∈ [0, 1]`. -/
@[expose]
def probTvDist {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν

theorem probTvDist_def {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    probTvDist μ ν = (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν := by
  unfold probTvDist; rfl

theorem probTvDist_nonneg {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    0 ≤ probTvDist μ ν := by
  rw [probTvDist_def, MeasureTheory.tvDist]
  positivity

@[simp]
theorem probTvDist_self {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    probTvDist μ μ = 0 := by
  simp [probTvDist_def]

theorem probTvDist_comm {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    probTvDist μ ν = probTvDist ν μ := by
  rw [probTvDist_def, probTvDist_def, MeasureTheory.tvDist_comm]

theorem probTvDist_le_one {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : probTvDist μ ν ≤ 1 := by
  rw [probTvDist_def]
  have h := MeasureTheory.tvDist_le_add (μ := μ) (ν := ν)
  simp only [Measure.real_def, measure_univ, ENNReal.toReal_one] at h
  linarith

theorem probTvDist_triangle {α : Type*} [MeasurableSpace α] (μ ν ρ : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    probTvDist μ ρ ≤ probTvDist μ ν + probTvDist ν ρ := by
  rw [probTvDist_def, probTvDist_def, probTvDist_def, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have htri : MeasureTheory.etvDist μ ρ ≤ MeasureTheory.etvDist μ ν + MeasureTheory.etvDist ν ρ :=
    MeasureTheory.etvDist_triangle μ ν ρ
  have hr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨MeasureTheory.etvDist_ne_top μ ν, MeasureTheory.etvDist_ne_top ν ρ⟩)
    htri
  rw [ENNReal.toReal_add (MeasureTheory.etvDist_ne_top μ ν)
    (MeasureTheory.etvDist_ne_top ν ρ)] at hr
  exact hr

theorem probTvDist_le_iff {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ} (hc : 0 ≤ c) :
    probTvDist μ ν ≤ c ↔ ∀ s : Set α, MeasurableSet s → |μ.real s - ν.real s| ≤ c := by
  have huniv : μ Set.univ = ν Set.univ := by simp
  have hiff := MeasureTheory.etvDist_le_two_mul_iff huniv (c := ENNReal.ofReal c)
  have htv_eq : probTvDist μ ν ≤ c ↔ MeasureTheory.etvDist μ ν ≤ 2 * ENNReal.ofReal c := by
    rw [probTvDist_def, MeasureTheory.tvDist]
    constructor
    · intro h
      have h2 : (MeasureTheory.etvDist μ ν).toReal ≤ 2 * c := by linarith
      have := ENNReal.ofReal_le_ofReal h2
      rwa [ENNReal.ofReal_toReal (MeasureTheory.etvDist_ne_top μ ν),
        ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 2 = 2 by norm_num] at this
    · intro h
      have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) h
      rw [ENNReal.toReal_mul, show (2 : ℝ≥0∞).toReal = 2 by simp,
        ENNReal.toReal_ofReal hc] at hr
      linarith
  rw [htv_eq, hiff]
  constructor
  · intro h s hs
    have h1 : μ s ≤ ν s + ENNReal.ofReal c := h s hs
    have h2 : μ sᶜ ≤ ν sᶜ + ENNReal.ofReal c := h sᶜ hs.compl
    have h1r := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν s, ENNReal.ofReal_ne_top⟩) h1
    rw [ENNReal.toReal_add (measure_ne_top ν s) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hc] at h1r
    have h2r := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν sᶜ, ENNReal.ofReal_ne_top⟩) h2
    rw [ENNReal.toReal_add (measure_ne_top ν sᶜ) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hc] at h2r
    have hμc : μ.real sᶜ = 1 - μ.real s := by
      rw [probReal_compl_eq_one_sub hs]
    have hνc : ν.real sᶜ = 1 - ν.real s := by
      rw [probReal_compl_eq_one_sub hs]
    change μ.real s ≤ ν.real s + c at h1r
    change μ.real sᶜ ≤ ν.real sᶜ + c at h2r
    rw [hμc, hνc] at h2r
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h s hs
    have h1 : μ.real s ≤ ν.real s + c := by linarith [(abs_le.mp (h s hs)).2]
    have h1e := ENNReal.ofReal_le_ofReal h1
    rw [Measure.real_def, Measure.real_def,
      ENNReal.ofReal_add ENNReal.toReal_nonneg hc,
      ENNReal.ofReal_toReal (measure_ne_top μ s),
      ENNReal.ofReal_toReal (measure_ne_top ν s)] at h1e
    exact h1e

theorem abs_measureReal_sub_le_probTvDist {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ probTvDist μ ν :=
  (probTvDist_le_iff μ ν (probTvDist_nonneg μ ν)).mp le_rfl s hs

theorem probTvDist_eq_iSup_abs_measureReal_sub {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist μ ν = ⨆ (s : Set α), ⨆ (_ : MeasurableSet s), |μ.real s - ν.real s| := by
  have habs_le_one : ∀ s : Set α, |μ.real s - ν.real s| ≤ 1 := fun s ↦
    abs_le.mpr ⟨by linarith [measureReal_le_one (μ := ν) (s := s),
        measureReal_nonneg (μ := μ) (s := s)],
      by linarith [measureReal_le_one (μ := μ) (s := s),
        measureReal_nonneg (μ := ν) (s := s)]⟩
  have hbdd_inner : ∀ s : Set α, BddAbove (Set.range fun _ : MeasurableSet s ↦ |μ.real s -
    ν.real s|) :=
    fun s ↦ ⟨1, by rintro _ ⟨_, rfl⟩; exact habs_le_one s⟩
  have hbdd_outer : BddAbove (Set.range fun s : Set α ↦ ⨆ (_ : MeasurableSet s), |μ.real s -
    ν.real s|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, rfl⟩
    by_cases hs : MeasurableSet s
    · dsimp only; rw [ciSup_pos hs]; exact habs_le_one s
    · simp [hs]
  refine le_antisymm ?_ ?_
  · have hnn : 0 ≤ ⨆ (s : Set α), ⨆ (_ : MeasurableSet s), |μ.real s - ν.real s| := by
      have h0 : (0 : ℝ) ≤ ⨆ (_ : MeasurableSet (∅ : Set α)), |μ.real ∅ - ν.real ∅| := by
        simp [MeasurableSet.empty]
      exact h0.trans (le_ciSup hbdd_outer ∅)
    refine (probTvDist_le_iff μ ν hnn).mpr fun s hs ↦ ?_
    calc |μ.real s - ν.real s|
        = ⨆ (_ : MeasurableSet s), |μ.real s - ν.real s| :=
            (ciSup_pos (f := fun _ : MeasurableSet s ↦ |μ.real s - ν.real s|) hs).symm
      _ ≤ ⨆ (t : Set α), ⨆ (_ : MeasurableSet t), |μ.real t - ν.real t| := le_ciSup hbdd_outer s
  · refine ciSup_le fun s ↦ ?_
    by_cases hs : MeasurableSet s
    · rw [ciSup_pos hs]
      exact abs_measureReal_sub_le_probTvDist μ ν hs
    · simp [hs, probTvDist_nonneg]

theorem probTvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (μ ν : Measure α) :
    probTvDist (μ.map f) (ν.map f) ≤ probTvDist μ ν :=
  mul_le_mul_of_nonneg_left (MeasureTheory.tvDist_map_le μ ν hf) (by norm_num)

theorem probTvDist_map_eq_of_measurableEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (e : α ≃ᵐ β) (μ ν : Measure α) :
    probTvDist (μ.map e) (ν.map e) = probTvDist μ ν := by
  rw [probTvDist_def, probTvDist_def, e.tvDist_map]

/-- Data processing inequality for `probTvDist` under any Markov kernel `κ`. -/
theorem probTvDist_bind_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : ProbabilityTheory.Kernel α β) [IsMarkovKernel κ] :
    probTvDist (μ.bind κ) (ν.bind κ) ≤ probTvDist μ ν := by
  have hprob₁ : IsProbabilityMeasure (μ.bind κ) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ κ.measurable.aemeasurable]; simp⟩
  have hprob₂ : IsProbabilityMeasure (ν.bind κ) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ κ.measurable.aemeasurable]; simp⟩
  have hone_sided : ∀ (μ₁ μ₂ : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
      (s : Set β), MeasurableSet s →
      (μ₁.bind κ) s ≤ (μ₂.bind κ) s + ENNReal.ofReal (probTvDist μ₁ μ₂) := by
    intro μ₁ μ₂ _ _ s hs
    let g : α → ℝ := fun x ↦ (κ x s).toReal
    have hg_meas : Measurable g := (κ.measurable_coe hs).ennreal_toReal
    have hg_nn : ∀ x, 0 ≤ g x := fun _ ↦ ENNReal.toReal_nonneg
    have hg_le : ∀ x, g x ≤ 1 := fun x ↦ by
      have h1 : κ x s ≤ 1 := (measure_mono (Set.subset_univ s)).trans_eq (measure_univ)
      exact (ENNReal.toReal_mono ENNReal.one_ne_top h1).trans_eq ENNReal.toReal_one
    have hg_ofReal : ∀ x, ENNReal.ofReal (g x) = κ x s := fun x ↦
      ENNReal.ofReal_toReal (measure_ne_top _ _)
    let S : Set (α × ℝ) := {p | p.2 ≤ g p.1}
    have hS : MeasurableSet S := measurableSet_le measurable_snd (hg_meas.comp measurable_fst)
    have hlayer : ∀ ρ : Measure α, [IsProbabilityMeasure ρ] →
        (ρ.bind κ) s = ∫⁻ t in Set.Ioc (0 : ℝ) 1, ρ {x | t ≤ g x} := fun ρ _ ↦ by
      rw [Measure.bind_apply hs κ.measurable.aemeasurable]
      have h1 : ∫⁻ x, κ x s ∂ρ = ∫⁻ x, (∫⁻ t in Set.Ioc (0 : ℝ) 1, S.indicator 1 (x, t)) ∂ρ := by
        refine lintegral_congr fun x ↦ ?_
        rw [← hg_ofReal x]
        have hslice : (fun t : ℝ ↦ S.indicator (1 : α × ℝ → ℝ≥0∞) (x, t)) =
            (Set.Iic (g x)).indicator 1 := by
          funext t; by_cases h : t ≤ g x <;> simp [S, h]
        rw [hslice, lintegral_indicator measurableSet_Iic,
          Measure.restrict_restrict measurableSet_Iic]
        simp only [Pi.one_apply, setLIntegral_one]
        have hIoc : Set.Iic (g x) ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 (g x) := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
          exact ⟨fun ⟨htg, ht0, _⟩ ↦ ⟨ht0, htg⟩, fun ⟨ht0, htg⟩ ↦ ⟨htg, ht0, htg.trans (hg_le x)⟩⟩
        rw [hIoc, Real.volume_Ioc, sub_zero]
      have hS_aem : AEMeasurable (Function.uncurry fun x t ↦ S.indicator (1 : α × ℝ → ℝ≥0∞) (x, t))
          (ρ.prod (volume.restrict (Set.Ioc 0 1))) := by
        rw [show (Function.uncurry fun x t ↦ S.indicator (1 : α × ℝ → ℝ≥0∞) (x, t)) =
            S.indicator (fun _ ↦ 1) by funext ⟨x, t⟩; rfl]
        exact (measurable_const.indicator hS).aemeasurable
      rw [h1, lintegral_lintegral_swap hS_aem]
      refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      have hslice : (fun x : α ↦ S.indicator (1 : α × ℝ → ℝ≥0∞) (x, t)) =
          {x : α | t ≤ g x}.indicator 1 := by
        funext x; by_cases h : t ≤ g x <;> simp [S, h]
      rw [hslice, lintegral_indicator_one (measurableSet_le measurable_const hg_meas)]
    rw [hlayer μ₁, hlayer μ₂]
    have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        μ₁ {x | t ≤ g x} ≤ μ₂ {x | t ≤ g x} + ENNReal.ofReal (probTvDist μ₁ μ₂) := fun t _ ↦ by
      have hAt : MeasurableSet {x : α | t ≤ g x} := measurableSet_le measurable_const hg_meas
      have habs := abs_measureReal_sub_le_probTvDist μ₁ μ₂ hAt
      have hle_r : μ₁.real {x | t ≤ g x} ≤ μ₂.real {x | t ≤ g x} + probTvDist μ₁ μ₂ := by
        linarith [(abs_le.mp habs).2]
      have hof := ENNReal.ofReal_le_ofReal hle_r
      rw [ENNReal.ofReal_add measureReal_nonneg (probTvDist_nonneg μ₁ μ₂),
        Measure.real_def, Measure.real_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.ofReal_toReal (measure_ne_top _ _)] at hof
      exact hof
    calc ∫⁻ t in Set.Ioc (0 : ℝ) 1, μ₁ {x | t ≤ g x}
        ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1,
            (μ₂ {x | t ≤ g x} + ENNReal.ofReal (probTvDist μ₁ μ₂)) :=
          setLIntegral_mono' measurableSet_Ioc hpt
      _ = (∫⁻ t in Set.Ioc (0 : ℝ) 1, μ₂ {x | t ≤ g x}) +
            ∫⁻ _ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (probTvDist μ₁ μ₂) :=
          lintegral_add_right _ measurable_const
      _ = (∫⁻ t in Set.Ioc (0 : ℝ) 1, μ₂ {x | t ≤ g x}) + ENNReal.ofReal (probTvDist μ₁ μ₂) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
  refine (probTvDist_le_iff _ _ (probTvDist_nonneg μ ν)).mpr fun s hs ↦ ?_
  have h1 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) (hone_sided μ ν s hs)
  have h2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) (hone_sided ν μ s hs)
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (probTvDist_nonneg μ ν)] at h1
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (probTvDist_nonneg ν μ), probTvDist_comm ν μ] at h2
  simp only [← Measure.real_def] at h1 h2
  rw [abs_le]
  exact ⟨by linarith [h2], by linarith [h1]⟩

theorem probTvDist_withDensity_eq_half_integral_abs_sub {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f g : α → ℝ} (hf_meas : Measurable f)
    (hg_meas : Measurable g) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ) (hf_one : ∫ x, f x ∂μ = 1)
    (hg_one : ∫ x, g x ∂μ = 1) :
    probTvDist (μ.withDensity fun x ↦ ENNReal.ofReal (f x))
      (μ.withDensity fun x ↦ ENNReal.ofReal (g x)) = (1 / 2 : ℝ) * ∫ x, |f x - g x| ∂μ := by
  set ν₁ := μ.withDensity fun x ↦ ENNReal.ofReal (f x)
  set ν₂ := μ.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hprob₁ : IsProbabilityMeasure ν₁ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn), hf_one, ENNReal.ofReal_one]
  have hprob₂ : IsProbabilityMeasure ν₂ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn), hg_one, ENNReal.ofReal_one]
  have hreal₁ : ∀ s : Set α, MeasurableSet s → ν₁.real s = ∫ x in s, f x ∂μ := fun s hs ↦ by
    rw [Measure.real_def, withDensity_apply _ hs,
      ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_of_all _ hf_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg hs fun x _ ↦ hf_nn x)]
  have hreal₂ : ∀ s : Set α, MeasurableSet s → ν₂.real s = ∫ x in s, g x ∂μ := fun s hs ↦ by
    rw [Measure.real_def, withDensity_apply _ hs,
      ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ hg_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg hs fun x _ ↦ hg_nn x)]
  let A : Set α := {x | g x ≤ f x}
  have hA : MeasurableSet A := measurableSet_le hg_meas hf_meas
  have hsub_zero : ∫ x, (f x - g x) ∂μ = 0 := by
    rw [integral_sub hf_int hg_int, hf_one, hg_one, sub_self]
  have hsplit_sub := integral_add_compl hA (hf_int.sub hg_int)
  have hsplit_abs := integral_add_compl hA (hf_int.sub hg_int).abs
  simp only [Pi.sub_apply] at hsplit_sub hsplit_abs
  have hpos_eq : ∫ x in A, |f x - g x| ∂μ = ∫ x in A, (f x - g x) ∂μ :=
    setIntegral_congr_fun hA fun x hx ↦ abs_of_nonneg (sub_nonneg.mpr hx)
  have hneg_eq : ∫ x in Aᶜ, |f x - g x| ∂μ = -(∫ x in Aᶜ, (f x - g x) ∂μ) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hA.compl fun x hx ↦ ?_
    have hlt : f x < g x := not_le.mp hx
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
  have hA_eq : ∫ x in A, (f x - g x) ∂μ = (1 / 2 : ℝ) * ∫ x, |f x - g x| ∂μ := by
    linarith [hsub_zero, hsplit_sub, hsplit_abs, hpos_eq, hneg_eq]
  have hAc_eq : ∫ x in Aᶜ, (g x - f x) ∂μ = (1 / 2 : ℝ) * ∫ x, |f x - g x| ∂μ := by
    have : ∫ x in Aᶜ, (g x - f x) ∂μ = -(∫ x in Aᶜ, (f x - g x) ∂μ) := by
      rw [← integral_neg]; refine setIntegral_congr_fun hA.compl fun _ _ ↦ by ring
    linarith [hsub_zero, hsplit_sub, hA_eq, this]
  refine le_antisymm ?_ ?_
  · refine (probTvDist_le_iff ν₁ ν₂ (by positivity)).mpr fun s hs ↦ ?_
    rw [hreal₁ s hs, hreal₂ s hs, ← integral_sub hf_int.integrableOn hg_int.integrableOn]
    rw [abs_le]
    constructor
    · have hle : ∫ x in s, (g x - f x) ∂μ ≤ ∫ x in Aᶜ, (g x - f x) ∂μ := by
        have h2 : ∫ x in s, (g x - f x) ∂μ =
            (∫ x in s ∩ A, (g x - f x) ∂μ) + ∫ x in s ∩ Aᶜ, (g x - f x) ∂μ := by
          have hdisj : Disjoint (s ∩ A) (s ∩ Aᶜ) :=
            disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right
          have hu := setIntegral_union (f := fun x ↦ g x - f x) hdisj (hs.inter hA.compl)
            (hg_int.integrableOn.sub hf_int.integrableOn)
            (hg_int.integrableOn.sub hf_int.integrableOn)
          rwa [Set.inter_union_compl] at hu
        have h3 : ∫ x in s ∩ A, (g x - f x) ∂μ ≤ 0 :=
          setIntegral_nonpos (hs.inter hA) fun x hx ↦ sub_nonpos.mpr hx.2
        have h4 : ∫ x in s ∩ Aᶜ, (g x - f x) ∂μ ≤ ∫ x in Aᶜ, (g x - f x) ∂μ :=
          setIntegral_mono_set (hg_int.sub hf_int).integrableOn
            (ae_restrict_of_forall_mem hA.compl fun x hx ↦ sub_nonneg.mpr (not_le.mp hx).le)
            (Filter.Eventually.of_forall fun _ hx ↦ hx.2)
        linarith
      have hneg' : ∫ x in s, (f x - g x) ∂μ = -(∫ x in s, (g x - f x) ∂μ) := by
        rw [← integral_neg]; refine setIntegral_congr_fun hs fun _ _ ↦ by ring
      linarith [hAc_eq]
    · have hle : ∫ x in s, (f x - g x) ∂μ ≤ ∫ x in A, (f x - g x) ∂μ := by
        have h2 : ∫ x in s, (f x - g x) ∂μ =
            (∫ x in s ∩ A, (f x - g x) ∂μ) + ∫ x in s ∩ Aᶜ, (f x - g x) ∂μ := by
          have hdisj : Disjoint (s ∩ A) (s ∩ Aᶜ) :=
            disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right
          have hu := setIntegral_union (f := fun x ↦ f x - g x) hdisj (hs.inter hA.compl)
            (hf_int.integrableOn.sub hg_int.integrableOn)
            (hf_int.integrableOn.sub hg_int.integrableOn)
          rwa [Set.inter_union_compl] at hu
        have h3 : ∫ x in s ∩ Aᶜ, (f x - g x) ∂μ ≤ 0 :=
          setIntegral_nonpos (hs.inter hA.compl) fun x hx ↦ sub_nonpos.mpr (not_le.mp hx.2).le
        have h4 : ∫ x in s ∩ A, (f x - g x) ∂μ ≤ ∫ x in A, (f x - g x) ∂μ :=
          setIntegral_mono_set (hf_int.sub hg_int).integrableOn
            (ae_restrict_of_forall_mem hA fun x hx ↦ sub_nonneg.mpr hx)
            (Filter.Eventually.of_forall fun _ hx ↦ hx.2)
        linarith
      linarith [hA_eq]
  · have h := abs_measureReal_sub_le_probTvDist ν₁ ν₂ hA
    rw [hreal₁ A hA, hreal₂ A hA, ← integral_sub hf_int.integrableOn hg_int.integrableOn, hA_eq,
      abs_of_nonneg (by positivity)] at h
    exact h

private lemma probTvDist_prod_left_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ μ₂ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν] :
    probTvDist (μ₁.prod ν) (μ₂.prod ν) ≤ probTvDist μ₁ μ₂ := by
  refine (probTvDist_le_iff _ _ (probTvDist_nonneg μ₁ μ₂)).mpr fun s hs ↦ ?_
  have hreal : ∀ μ : Measure α, [IsProbabilityMeasure μ] →
      (μ.prod ν).real s = ∫ y, μ.real ((Prod.mk · y) ⁻¹' s) ∂ν := fun μ _ ↦ by
    rw [Measure.real_def, Measure.prod_apply_symm hs]
    have hm : Measurable fun y : β ↦ μ ((Prod.mk · y) ⁻¹' s) :=
      measurable_measure_prodMk_right hs
    have hint : Integrable (fun y ↦ μ.real ((Prod.mk · y) ⁻¹' s)) ν :=
      Integrable.of_bound hm.ennreal_toReal.aestronglyMeasurable 1
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hcongr : (fun y : β ↦ μ ((Prod.mk · y) ⁻¹' s)) =
        fun y ↦ ENNReal.ofReal (μ.real ((Prod.mk · y) ⁻¹' s)) := funext fun y ↦ by
      rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ measureReal_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  have hint₁ : Integrable (fun y ↦ μ₁.real ((Prod.mk · y) ⁻¹' s)) ν :=
    Integrable.of_bound (measurable_measure_prodMk_right hs).ennreal_toReal.aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hint₂ : Integrable (fun y ↦ μ₂.real ((Prod.mk · y) ⁻¹' s)) ν :=
    Integrable.of_bound (measurable_measure_prodMk_right hs).ennreal_toReal.aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [hreal μ₁, hreal μ₂, ← integral_sub hint₁ hint₂]
  calc |∫ y, (μ₁.real ((Prod.mk · y) ⁻¹' s) - μ₂.real ((Prod.mk · y) ⁻¹' s)) ∂ν|
      = ‖∫ y, (μ₁.real ((Prod.mk · y) ⁻¹' s) - μ₂.real ((Prod.mk · y) ⁻¹' s)) ∂ν‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖μ₁.real ((Prod.mk · y) ⁻¹' s) - μ₂.real ((Prod.mk · y) ⁻¹' s)‖ ∂ν :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ _y, probTvDist μ₁ μ₂ ∂ν :=
          integral_mono (hint₁.sub hint₂).norm (integrable_const _) fun y ↦ by
            simpa only [Real.norm_eq_abs] using
              abs_measureReal_sub_le_probTvDist μ₁ μ₂ (measurable_prodMk_right hs)
    _ = probTvDist μ₁ μ₂ := by simp

private lemma probTvDist_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ μ₂ : Measure α) (ν₁ ν₂ : Measure β) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    probTvDist (μ₁.prod ν₁) (μ₂.prod ν₂) ≤ probTvDist μ₁ μ₂ + probTvDist ν₁ ν₂ := by
  have htri := probTvDist_triangle (μ₁.prod ν₁) (μ₂.prod ν₁) (μ₂.prod ν₂)
  have hleft := probTvDist_prod_left_le μ₁ μ₂ ν₁
  have hright : probTvDist (μ₂.prod ν₁) (μ₂.prod ν₂) ≤ probTvDist ν₁ ν₂ := by
    rw [← probTvDist_map_eq_of_measurableEquiv (MeasurableEquiv.prodComm (α := α) (β := β))]
    have hsw : (⇑(MeasurableEquiv.prodComm (α := α) (β := β))) = Prod.swap := rfl
    rw [hsw, Measure.prod_swap, Measure.prod_swap]
    exact probTvDist_prod_left_le ν₁ ν₂ μ₂
  linarith

theorem tvDist_pi_div_two_le.{u, v} {ι : Type u} [Fintype ι] {α : ι → Type v}
    [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasureTheory.tvDist (Measure.pi μ) (Measure.pi ν) / 2 ≤
      ∑ i : ι, MeasureTheory.tvDist (μ i) (ν i) / 2 := by
  have hfin : ∀ (n : ℕ) {β : Fin n → Type v} [∀ i, MeasurableSpace (β i)]
      (p q : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (p i)]
      [∀ i, IsProbabilityMeasure (q i)],
      probTvDist (Measure.pi p) (Measure.pi q) ≤ ∑ i : Fin n, probTvDist (p i) (q i) := by
    intro n
    induction n with
    | zero =>
      intro β _ p q _ _
      have heq : Measure.pi p = Measure.pi q := by
        refine Measure.ext fun s _ ↦ ?_
        let x₀ : (i : Fin 0) → β i := fun i ↦ Fin.elim0 i
        by_cases hmem : x₀ ∈ s
        · have hs1 : s = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
            rwa [Subsingleton.elim x x₀]
          simp [hs1]
        · have hs0 : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
            hmem (by rwa [Subsingleton.elim x x₀] at hx)
          simp [hs0]
      simp [heq]
    | succ n ih =>
      intro β _ p q _ _
      let e := MeasurableEquiv.piFinSuccAbove β 0
      rw [← probTvDist_map_eq_of_measurableEquiv e,
        (MeasureTheory.measurePreserving_piFinSuccAbove p 0).map_eq,
        (MeasureTheory.measurePreserving_piFinSuccAbove q 0).map_eq,
        Fin.sum_univ_succ]
      refine (probTvDist_prod_le _ _ _ _).trans ?_
      gcongr
      exact ih _ _
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eM := MeasurableEquiv.piCongrLeft α e.symm
  have h1 : probTvDist (Measure.pi μ) (Measure.pi ν) =
      probTvDist (Measure.pi (fun j ↦ μ (e.symm j))) (Measure.pi (fun j ↦ ν (e.symm j))) := by
    have mpμ := MeasureTheory.measurePreserving_piCongrLeft μ e.symm
    have mpν := MeasureTheory.measurePreserving_piCongrLeft ν e.symm
    have hmap := probTvDist_map_eq_of_measurableEquiv eM
      (Measure.pi (fun j ↦ μ (e.symm j))) (Measure.pi (fun j ↦ ν (e.symm j)))
    rw [mpμ.map_eq, mpν.map_eq] at hmap
    exact hmap
  have h2 := hfin (Fintype.card ι) (fun j ↦ μ (e.symm j)) (fun j ↦ ν (e.symm j))
  rw [← h1, Equiv.sum_comp e.symm (fun i ↦ probTvDist (μ i) (ν i))] at h2
  simpa only [probTvDist_def, one_div, inv_mul_eq_div] using h2

/-! ### Physicist's and normalized Hermite polynomials -/

/-- Physicist's Hermite polynomial $H_n(x) = (\sqrt{2})^n \mathrm{He}_n(x\sqrt{2})$. -/
@[expose]
def physHermite (n : ℕ) (x : ℝ) : ℝ :=
  (Real.sqrt 2) ^ n * Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite n)

/-- Normalized physicist's Hermite polynomial
$\overline{H}_n(x) = H_n(x) / (\sqrt{\pi} 2^n n!)^{1/2}$. -/
@[expose]
def normHermite (n : ℕ) (x : ℝ) : ℝ :=
  physHermite n x / Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ n * (n ! : ℝ))

private lemma iteratedDeriv_comp_const_mul {c : ℝ} (g : ℝ → ℝ) (hg : ContDiff ℝ ⊤ g) :
    ∀ (n : ℕ) (x : ℝ), iteratedDeriv n (fun t ↦ g (c * t)) x = c ^ n * iteratedDeriv n g (c * x)
  | 0, x => by simp
  | n + 1, x => by
    have hstep : iteratedDeriv n (fun u ↦ g (c * u)) =
        fun t ↦ c ^ n * iteratedDeriv n g (c * t) := funext (iteratedDeriv_comp_const_mul g hg n)
    have hd : DifferentiableAt ℝ (iteratedDeriv n g) (c * x) :=
      (hg.differentiable_iteratedDeriv n (by simp)) (c * x)
    have hmul : HasDerivAt (fun t ↦ c * t) c x := by simpa using (hasDerivAt_id x).const_mul c
    have hc : HasDerivAt (fun t ↦ iteratedDeriv n g (c * t))
        (deriv (iteratedDeriv n g) (c * x) * c) x := hd.hasDerivAt.comp x hmul
    rw [iteratedDeriv_succ, hstep, deriv_const_mul_field, hc.deriv, pow_succ', mul_assoc,
      iteratedDeriv_succ]
    ring

/-- Rodrigues' formula: $H_n(x) = (-1)^n e^{x^2} \frac{d^n}{dx^n}(e^{-x^2})$. -/
theorem physHermite_eq_rodrigues (n : ℕ) (x : ℝ) :
    physHermite n x =
      (-1 : ℝ) ^ n * Real.exp (x ^ 2) * iteratedDeriv n (fun y ↦ Real.exp (-y ^ 2)) x := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-(u ^ 2 / 2))
  have hg : ContDiff ℝ ⊤ g :=
    Real.contDiff_exp.comp ((contDiff_id.pow 2).div_const 2).neg
  have hfun : (fun y : ℝ ↦ Real.exp (-y ^ 2)) = fun y ↦ g (Real.sqrt 2 * y) := by
    ext y
    simp only [g]
    congr 1
    rw [mul_pow, Real.sq_sqrt zero_lt_two.le]
    ring
  have hiter : iteratedDeriv n (fun y ↦ Real.exp (-y ^ 2)) x =
      (Real.sqrt 2) ^ n * iteratedDeriv n g (Real.sqrt 2 * x) := by
    rw [hfun]
    exact iteratedDeriv_comp_const_mul g hg n x
  have hmath : iteratedDeriv n g (Real.sqrt 2 * x) =
      (-1 : ℝ) ^ n * Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite n) *
        Real.exp (-((Real.sqrt 2 * x) ^ 2 / 2)) := by
    rw [iteratedDeriv_eq_iterate]
    simpa [g, mul_comm x (Real.sqrt 2)] using
      Polynomial.deriv_gaussian_eq_hermite_mul_gaussian n (Real.sqrt 2 * x)
  have hexp : Real.exp (x ^ 2) * Real.exp (-((Real.sqrt 2 * x) ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, mul_pow, Real.sq_sqrt zero_lt_two.le]
    have hzero : x ^ 2 + -(2 * x ^ 2 / 2) = 0 := by ring
    rw [hzero, Real.exp_zero]
  rw [hiter, hmath, physHermite]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (Real.sqrt 2) ^ n * Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite n)
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (Real.exp (x ^ 2) *
          Real.exp (-((Real.sqrt 2 * x) ^ 2 / 2))) *
          ((Real.sqrt 2) ^ n *
            Polynomial.aeval (x * Real.sqrt 2) (Polynomial.hermite n)) := by
          rw [hsign, hexp, one_mul, one_mul]
    _ = _ := by ring

/-- Bridge between `normHermite` and `TauCeti.hermiteFunction`:
$\overline{H}_n(x) e^{-x^2/2} = \psi_n(x)$. -/
theorem normHermite_mul_exp_eq_hermiteFunction (n : ℕ) (x : ℝ) :
    normHermite n x * Real.exp (-(x ^ 2 / 2)) = TauCeti.hermiteFunction n x := by
  rw [normHermite, physHermite, TauCeti.hermiteFunction_def]
  have h2pow : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg 2) n), ← pow_mul, mul_comm n 2, pow_mul,
      Real.sq_sqrt zero_lt_two.le]
  have hden : Real.sqrt (Real.sqrt Real.pi * (2 : ℝ) ^ n * (n ! : ℝ)) =
      (Real.sqrt 2) ^ n * Real.sqrt ((n ! : ℝ) * Real.sqrt Real.pi) := by
    rw [show Real.sqrt Real.pi * (2 : ℝ) ^ n * (n ! : ℝ) =
        (2 : ℝ) ^ n * ((n ! : ℝ) * Real.sqrt Real.pi) by ring]
    rw [Real.sqrt_mul (by positivity), h2pow]
  rw [hden]
  have hpos1 : (Real.sqrt 2) ^ n ≠ 0 := by positivity
  have hpos2 : Real.sqrt ((n ! : ℝ) * Real.sqrt Real.pi) ≠ 0 :=
    TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero n
  field_simp [hpos1, hpos2]

/-- Parity of odd normalized Hermite polynomials at the origin: $\overline{H}_{2k+1}(0) = 0$. -/
@[simp]
theorem normHermite_odd_zero (k : ℕ) : normHermite (2 * k + 1) 0 = 0 := by
  have h := normHermite_mul_exp_eq_hermiteFunction (2 * k + 1) 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, mul_one, Real.hermiteFunction_odd_zero] at h
  exact h

/-- Closed form of even normalized Hermite polynomials at the origin. -/
theorem normHermite_even_zero (k : ℕ) :
    normHermite (2 * k) 0 =
      (-1 : ℝ) ^ k * ((2 * k)! : ℝ) /
        ((k ! : ℝ) * (2 : ℝ) ^ k * Real.sqrt (((2 * k)! : ℝ) * Real.sqrt Real.pi)) := by
  have h := normHermite_mul_exp_eq_hermiteFunction (2 * k) 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, mul_one] at h
  exact h.trans (Real.hermiteFunction_even_zero k)

/-- Cramér's uniform bound: $|\overline{H}_n(x) e^{-x^2/2}| \le 1$. -/
theorem abs_normHermite_mul_exp_le_one (n : ℕ) (x : ℝ) :
    |normHermite n x * Real.exp (-(x ^ 2 / 2))| ≤ 1 := by
  rw [normHermite_mul_exp_eq_hermiteFunction]
  exact Real.abs_hermiteFunction_le_one n x

/-- Strict Cramér bound: $|\overline{H}_n(x) e^{-x^2/2}| < 1$. -/
theorem abs_normHermite_mul_exp_lt_one (n : ℕ) (x : ℝ) :
    |normHermite n x * Real.exp (-(x ^ 2 / 2))| < 1 := by
  rw [normHermite_mul_exp_eq_hermiteFunction]
  exact Real.abs_hermiteFunction_lt_one n x

/-! ### Gaussian source and target models -/

/-- Density $u(x; \theta)$ of $\mathcal{N}(\theta, \sigma^2)$ via Mathlib's `gaussianPDFReal`. -/
@[expose]
def gaussianSourceDensity (σ θ x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal θ (Real.toNNReal (σ ^ 2)) x

/-- Gaussian source measure $\mathcal{N}(\theta, \sigma^2)$ via Mathlib's `gaussianReal`. -/
@[expose]
def gaussianSourceMeasure (σ θ : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal θ (Real.toNNReal (σ ^ 2))

/-- Explicit closed form of `gaussianSourceDensity` for $\sigma > 0$. -/
theorem gaussianSourceDensity_eq {σ : ℝ} (hσ : 0 < σ) (θ x : ℝ) :
    gaussianSourceDensity σ θ x =
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-((x - θ) ^ 2 / (2 * σ ^ 2))) := by
  rw [gaussianSourceDensity, ProbabilityTheory.gaussianPDFReal_def,
    Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ), Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  dsimp only
  rw [neg_div]

/-- Positivity of `gaussianSourceDensity` for $\sigma > 0$. -/
theorem gaussianSourceDensity_pos {σ : ℝ} (hσ : 0 < σ) (θ x : ℝ) :
    0 < gaussianSourceDensity σ θ x := by
  rw [gaussianSourceDensity_eq hσ]
  positivity

/-- Nonnegativity of `gaussianSourceDensity` for all $\sigma$. -/
theorem gaussianSourceDensity_nonneg (σ θ x : ℝ) : 0 ≤ gaussianSourceDensity σ θ x :=
  ProbabilityTheory.gaussianPDFReal_nonneg θ (Real.toNNReal (σ ^ 2)) x

/-- `gaussianSourceMeasure` is always a probability measure. -/
instance instIsProbabilityMeasureGaussianSourceMeasure (σ θ : ℝ) :
    IsProbabilityMeasure (gaussianSourceMeasure σ θ) :=
  ProbabilityTheory.instIsProbabilityMeasureGaussianReal θ (Real.toNNReal (σ ^ 2))

/-- Density presentation of `gaussianSourceMeasure` for $\sigma > 0$. -/
theorem gaussianSourceMeasure_eq_withDensity {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    gaussianSourceMeasure σ θ =
      volume.withDensity fun x ↦ ENNReal.ofReal (gaussianSourceDensity σ θ x) := by
  have hne : Real.toNNReal (σ ^ 2) ≠ 0 :=
    (Real.toNNReal_pos.mpr (pow_pos hσ 2)).ne'
  rw [gaussianSourceMeasure, ProbabilityTheory.gaussianReal_of_var_ne_zero θ hne,
    ProbabilityTheory.gaussianPDF_def]
  rfl

/-- Location target density $v(y; \theta) = \frac{1}{\tau} \exp(-\psi((y - \theta)/\tau))$. -/
@[expose]
def locationTargetDensity (ψ : ℝ → ℝ) (τ y θ : ℝ) : ℝ :=
  τ⁻¹ * Real.exp (-ψ ((y - θ) / τ))

/-- Location target probability measure with density `locationTargetDensity ψ τ · θ`. -/
@[expose]
def locationTargetMeasure (ψ : ℝ → ℝ) (τ θ : ℝ) : Measure ℝ :=
  volume.withDensity fun y ↦ ENNReal.ofReal (locationTargetDensity ψ τ y θ)

/-- Nonlinear-mean Gaussian target density $v(y; \theta)$ of $\mathcal{N}(f(\theta/\tau), 1)$. -/
@[expose]
def nonlinearTargetDensity (f : ℝ → ℝ) (τ y θ : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal (f (θ / τ)) 1 y

/-- Nonlinear-mean Gaussian target measure $\mathcal{N}(f(\theta/\tau), 1)$. -/
@[expose]
def nonlinearTargetMeasure (f : ℝ → ℝ) (τ θ : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal (f (θ / τ)) 1

/-- `nonlinearTargetMeasure` is always a probability measure. -/
instance instIsProbabilityMeasureNonlinearTargetMeasure (f : ℝ → ℝ) (τ θ : ℝ) :
    IsProbabilityMeasure (nonlinearTargetMeasure f τ θ) :=
  ProbabilityTheory.instIsProbabilityMeasureGaussianReal (f (θ / τ)) 1

/-! ### Signed kernels, truncated kernels, Jordan normalization, and rejection kernels -/

/-- Optimal infinite-order signed kernel
$\mathcal{S}^\star(y \mid x) = \sum_{k=0}^{\infty} \frac{(-1)^k \sigma^{2k}}{(2k)!!}
\nabla_\theta^{(2k)} v(y; \theta)|_{\theta=x}$. -/
@[expose]
def optimalSignedKernel (σ : ℝ) (v : ℝ → ℝ → ℝ) (y x : ℝ) : ℝ :=
  ∑' k : ℕ, ((-1 : ℝ) ^ k * σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
    iteratedDeriv (2 * k) (fun t ↦ v y t) x

/-- Truncated signed kernel of order $N$:
$\mathcal{S}_N^\star(y \mid x) = \sum_{k=0}^{N} \frac{(-1)^k \sigma^{2k}}{(2k)!!}
\nabla_\theta^{(2k)} v(y; \theta)|_{\theta=x}$. -/
@[expose]
def truncSignedKernel (N : ℕ) (σ : ℝ) (v : ℝ → ℝ → ℝ) (y x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), ((-1 : ℝ) ^ k * σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
    iteratedDeriv (2 * k) (fun t ↦ v y t) x

theorem truncSignedKernel_eq (N : ℕ) (σ : ℝ) (v : ℝ → ℝ → ℝ) (y x : ℝ) :
    truncSignedKernel N σ v y x =
      ∑ k ∈ Finset.range (N + 1), ((-1 : ℝ) ^ k * σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
        iteratedDeriv (2 * k) (fun t ↦ v y t) x := by
  unfold truncSignedKernel; rfl

/-- Positive Jordan mass $p(x) = \int_{\mathbb{R}} (\mathcal{S}(y \mid x) \vee 0)\,dy$. -/
@[expose]
def jordanPosMass (S : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, max (S y x) 0

/-- Negative Jordan mass $q(x) = \int_{\mathbb{R}} (-\mathcal{S}(y \mid x) \vee 0)\,dy$
(equal to $-\int_{\mathbb{R}} (\mathcal{S}(y \mid x) \wedge 0)\,dy$ when integrable). -/
@[expose]
def jordanNegMass (S : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, max (-S y x) 0

/-- Safe pointwise normalized density associated to a signed kernel `S`: equals
$(S(y \mid x) \vee 0) / p(x)$ when $0 < p(x)$, falling back to standard Gaussian density. -/
@[expose]
def truncMarkovDensity (S : ℝ → ℝ → ℝ) (y x : ℝ) : ℝ :=
  if 0 < jordanPosMass S x then max (S y x) 0 / jordanPosMass S x
  else ProbabilityTheory.gaussianPDFReal 0 1 y

/-- Joint measurability of $(y, x) \mapsto \nabla_x^{(k)} v(y; x)$ when `v` is jointly measurable
and smooth in `x`. -/
theorem measurable_iteratedDeriv_of_uncurry {v : ℝ → ℝ → ℝ}
    (hv : Measurable (Function.uncurry v)) (hsmooth : ∀ y : ℝ, ContDiff ℝ ⊤ (fun x ↦ v y x)) :
    ∀ k : ℕ, Measurable (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun x ↦ v p.1 x) p.2)
  | 0 => by
    simp only [iteratedDeriv_zero]
    exact hv
  | k + 1 => by
    have ih := measurable_iteratedDeriv_of_uncurry hv hsmooth k
    let f : ℕ → ℝ × ℝ → ℝ := fun n p ↦
      ((n : ℝ) + 1) *
        (iteratedDeriv k (fun x ↦ v p.1 x) (p.2 + ((n : ℝ) + 1)⁻¹) -
          iteratedDeriv k (fun x ↦ v p.1 x) p.2)
    have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦ by
      have hshift : Measurable fun p : ℝ × ℝ ↦ (p.1, p.2 + ((n : ℝ) + 1)⁻¹) :=
        measurable_fst.prodMk (measurable_snd.add measurable_const)
      exact measurable_const.mul ((ih.comp hshift).sub ih)
    have hf_lim : Tendsto f atTop
        (𝓝 fun p : ℝ × ℝ ↦ iteratedDeriv (k + 1) (fun x ↦ v p.1 x) p.2) := by
      rw [tendsto_pi_nhds]
      rintro ⟨y, x⟩
      have hd : HasDerivAt (iteratedDeriv k (fun t ↦ v y t))
          (iteratedDeriv (k + 1) (fun t ↦ v y t) x) x := by
        rw [iteratedDeriv_succ]
        exact ((hsmooth y).differentiable_iteratedDeriv k (by simp) x).hasDerivAt
      have hslope := hd.tendsto_slope_zero_right
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          (Eventually.of_forall fun n ↦ inv_pos.mpr (by positivity))
      refine (hslope.comp hinv).congr' (Eventually.of_forall fun n ↦ ?_)
      dsimp only [Function.comp_apply, f]
      rw [smul_eq_mul, inv_inv]
    exact measurable_of_tendsto_metrizable hf_meas hf_lim

/-- Joint measurability of $(y, x) \mapsto \mathcal{S}_N^\star(y \mid x)$ under joint measurability
and `x`-smoothness of `v`. -/
theorem measurable_uncurry_truncSignedKernel (N : ℕ) (σ : ℝ) {v : ℝ → ℝ → ℝ}
    (hv : Measurable (Function.uncurry v))
    (hsmooth : ∀ y : ℝ, ContDiff ℝ ⊤ (fun x ↦ v y x)) :
    Measurable (Function.uncurry (truncSignedKernel N σ v)) := by
  change Measurable fun p : ℝ × ℝ ↦
    ∑ k ∈ Finset.range (N + 1), ((-1 : ℝ) ^ k * σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
      iteratedDeriv (2 * k) (fun t ↦ v p.1 t) p.2
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  exact measurable_const.mul (measurable_iteratedDeriv_of_uncurry hv hsmooth (2 * k))

/-- Normalized positive-part Markov kernel associated to a measurable signed kernel `S`, using
a standard Gaussian fallback where the positive integral mass is zero or infinite. -/
@[expose]
def normalizedPosKernel (S : ℝ → ℝ → ℝ) (hS : Measurable (Function.uncurry S)) :
    ProbabilityTheory.Kernel ℝ ℝ :=
  let Z : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ y : ℝ, ENNReal.ofReal (S y x)
  have hZ : Measurable Z :=
    ((hS.comp measurable_swap).ennreal_ofReal).lintegral_kernel_prod_right
      (κ := ProbabilityTheory.Kernel.const ℝ volume)
  have hbad : MeasurableSet ({0, ⊤} : Set ℝ≥0∞) :=
    (measurableSet_singleton (⊤ : ℝ≥0∞)).insert 0
  have hA : MeasurableSet {x : ℝ | Z x = 0 ∨ Z x = ⊤} := by
    have hpre : Z ⁻¹' ({0, ⊤} : Set ℝ≥0∞) = {x : ℝ | Z x = 0 ∨ Z x = ⊤} := by
      ext x
      simp
    rw [← hpre]
    exact hZ hbad
  have hdens : Measurable (Function.uncurry fun x y ↦ (Z x)⁻¹ * ENNReal.ofReal (S y x)) :=
    (hZ.comp measurable_fst).inv.mul ((hS.comp measurable_swap).ennreal_ofReal)
  let κdens : ProbabilityTheory.Kernel ℝ ℝ :=
    ProbabilityTheory.Kernel.withDensity (ProbabilityTheory.Kernel.const ℝ volume)
      (fun x y ↦ (Z x)⁻¹ * ENNReal.ofReal (S y x))
  { toFun := fun x ↦
      @ite _ (Z x = 0 ∨ Z x = ⊤) (Classical.propDecidable _)
        (ProbabilityTheory.gaussianReal 0 1)
        (κdens x)
    measurable' := by
      have hite :
          (fun x ↦ @ite _ (Z x = 0 ∨ Z x = ⊤) (Classical.propDecidable _)
            (ProbabilityTheory.gaussianReal 0 1) (κdens x)) =
          fun x ↦ @ite _ (x ∈ {x' | Z x' = 0 ∨ Z x' = ⊤}) (Classical.decPred _ x)
            (ProbabilityTheory.Kernel.const ℝ (ProbabilityTheory.gaussianReal 0 1) x)
            (κdens x) := by
        ext x s _
        by_cases hx : Z x = 0 ∨ Z x = ⊤
        · have hxm : x ∈ {x' | Z x' = 0 ∨ Z x' = ⊤} := hx
          simp [hx, hxm]
        · have hxm : x ∉ {x' | Z x' = 0 ∨ Z x' = ⊤} := hx
          simp [hx, hxm]
      rw [hite]
      exact (ProbabilityTheory.Kernel.const ℝ
        (ProbabilityTheory.gaussianReal 0 1)).measurable.piecewise hA κdens.measurable }

/-- `normalizedPosKernel` is always a Markov kernel. -/
theorem isMarkovKernel_normalizedPosKernel (S : ℝ → ℝ → ℝ)
    (hS : Measurable (Function.uncurry S)) :
    IsMarkovKernel (normalizedPosKernel S hS) := by
  let Z : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ y : ℝ, ENNReal.ofReal (S y x)
  have hdens : Measurable (Function.uncurry fun x y ↦ (Z x)⁻¹ * ENNReal.ofReal (S y x)) := by
    have hZ : Measurable Z :=
      ((hS.comp measurable_swap).ennreal_ofReal).lintegral_kernel_prod_right
        (κ := ProbabilityTheory.Kernel.const ℝ volume)
    exact (hZ.comp measurable_fst).inv.mul ((hS.comp measurable_swap).ennreal_ofReal)
  refine ⟨fun x ↦ ⟨?_⟩⟩
  change (@ite (Measure ℝ) (Z x = 0 ∨ Z x = ⊤) (Classical.propDecidable _)
    (ProbabilityTheory.gaussianReal 0 1)
    ((ProbabilityTheory.Kernel.withDensity (ProbabilityTheory.Kernel.const ℝ volume)
      (fun x y ↦ (Z x)⁻¹ * ENNReal.ofReal (S y x))) x)) univ = 1
  by_cases hx : Z x = 0 ∨ Z x = ⊤
  · rw [ite_eq_left hx]
    exact measure_univ
  · rw [ite_eq_right hx]
    have hx' : Z x ≠ 0 ∧ Z x ≠ ⊤ := not_or.mp hx
    have hmeas_b : Measurable fun b : ℝ ↦ ENNReal.ofReal (S b x) :=
      (hS.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
    rw [ProbabilityTheory.Kernel.withDensity_apply' _ hdens x Set.univ,
      ProbabilityTheory.Kernel.const_apply, Measure.restrict_univ, lintegral_const_mul _ hmeas_b]
    exact ENNReal.inv_mul_cancel hx'.1 hx'.2

/-- Total-variation safe normalized Markov kernel `safeNormalizedPosKernel S` requiring no
measurability proof obligations in theorem signatures. -/
@[expose]
def safeNormalizedPosKernel (S : ℝ → ℝ → ℝ) : ProbabilityTheory.Kernel ℝ ℝ :=
  @dite _ (Measurable (Function.uncurry S)) (Classical.propDecidable _)
    (fun hS ↦ normalizedPosKernel S hS)
    (fun _ ↦ ProbabilityTheory.Kernel.const ℝ (ProbabilityTheory.gaussianReal 0 1))

instance instIsMarkovKernelSafeNormalizedPosKernel (S : ℝ → ℝ → ℝ) :
    IsMarkovKernel (safeNormalizedPosKernel S) := by
  by_cases hS : Measurable (Function.uncurry S)
  · rw [safeNormalizedPosKernel, dite_eq_left hS]
    exact isMarkovKernel_normalizedPosKernel S hS
  · rw [safeNormalizedPosKernel, dite_eq_right hS]
    infer_instance

/-- Normalized positive-part Markov kernel $\mathcal{T}_N^\star(\cdot \mid x)$ built from
`truncSignedKernel N σ v`. -/
@[expose]
def truncMarkovKernel (N : ℕ) (σ : ℝ) (v : ℝ → ℝ → ℝ) : ProbabilityTheory.Kernel ℝ ℝ :=
  safeNormalizedPosKernel (truncSignedKernel N σ v)

instance instIsMarkovKernelTruncMarkovKernel (N : ℕ) (σ : ℝ) (v : ℝ → ℝ → ℝ) :
    IsMarkovKernel (truncMarkovKernel N σ v) := by
  dsimp only [truncMarkovKernel]
  infer_instance

/-- When `0 < p(x)` and `y ↦ max (S y x) 0` is integrable, `safeNormalizedPosKernel S x` agrees
with `volume.withDensity (fun y ↦ ENNReal.ofReal (truncMarkovDensity S y x))`. -/
theorem safeNormalizedPosKernel_apply_of_pos {S : ℝ → ℝ → ℝ}
    (hS : Measurable (Function.uncurry S)) {x : ℝ}
    (hpos : 0 < jordanPosMass S x) (hint : Integrable (fun y ↦ max (S y x) 0) volume) :
    safeNormalizedPosKernel S x =
      volume.withDensity fun y ↦ ENNReal.ofReal (truncMarkovDensity S y x) := by
  have hof : (fun y ↦ ENNReal.ofReal (S y x)) = fun y ↦ ENNReal.ofReal (max (S y x) 0) := by
    ext y
    rcases le_total (S y x) 0 with hy | hy
    · simp [hy]
    · simp [hy]
  let Z : ℝ → ℝ≥0∞ := fun x' ↦ ∫⁻ y : ℝ, ENNReal.ofReal (S y x')
  have hZeq : Z x = ENNReal.ofReal (jordanPosMass S x) := by
    dsimp only [Z, jordanPosMass]
    rw [hof, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun y ↦ le_max_right _ _)]
  have hZ0 : Z x ≠ 0 := by rw [hZeq]; exact (ENNReal.ofReal_pos.mpr hpos).ne'
  have hZtop : Z x ≠ ⊤ := by rw [hZeq]; exact ENNReal.ofReal_ne_top
  rw [safeNormalizedPosKernel, dite_eq_left hS]
  have hnot : ¬ (Z x = 0 ∨ Z x = ⊤) := not_or.mpr ⟨hZ0, hZtop⟩
  have hite : normalizedPosKernel S hS x =
      (ProbabilityTheory.Kernel.withDensity (ProbabilityTheory.Kernel.const ℝ volume)
        (fun x' y ↦ (Z x')⁻¹ * ENNReal.ofReal (S y x'))) x := by
    change (@ite (Measure ℝ) (Z x = 0 ∨ Z x = ⊤) (Classical.propDecidable _) _ _) = _
    rw [ite_eq_right hnot]
  rw [hite]
  have hdens : Measurable (Function.uncurry fun x' y ↦ (Z x')⁻¹ * ENNReal.ofReal (S y x')) := by
    have hZfun : Measurable Z :=
      ((hS.comp measurable_swap).ennreal_ofReal).lintegral_kernel_prod_right
        (κ := ProbabilityTheory.Kernel.const ℝ volume)
    exact (hZfun.comp measurable_fst).inv.mul ((hS.comp measurable_swap).ennreal_ofReal)
  rw [ProbabilityTheory.Kernel.withDensity_apply _ hdens, ProbabilityTheory.Kernel.const_apply]
  congr 1
  ext y
  rw [truncMarkovDensity, ite_eq_left hpos, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), hZeq, ENNReal.ofReal_inv_of_pos hpos,
    congrFun hof y]

/-! ### Deficiency metrics -/

/-- Pointwise signed-kernel $L^1$-half deficiency at parameter $\theta$:
$\frac{1}{2} \|\int S(\cdot \mid x) u(x; \theta)\,dx - v(\cdot; \theta)\|_1$. -/
@[expose]
def signedDeficiencyAt (σ : ℝ) (S v : ℝ → ℝ → ℝ) (θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ y : ℝ, |(∫ x : ℝ, S y x * gaussianSourceDensity σ θ x) - v y θ|

/-- Uniform signed-kernel deficiency $\overline{\delta}(\mathcal{U}, \mathcal{V}; \mathcal{S})$
over $\theta \in \Theta$. -/
@[expose]
def signedDeficiency (Θ : Set ℝ) (σ : ℝ) (S v : ℝ → ℝ → ℝ) : ℝ :=
  sSup ((fun θ ↦ signedDeficiencyAt σ S v θ) '' Θ)

/-- Extended-real signed deficiency at $\theta$, avoiding totalized real `integral = 0`. -/
@[expose]
def signedDeficiencyENN (σ : ℝ) (S v : ℝ → ℝ → ℝ) (θ : ℝ) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) *
    ∫⁻ y : ℝ, ENNReal.ofReal |(∫ x : ℝ, S y x * gaussianSourceDensity σ θ x) - v y θ|

/-- Pointwise Markov-kernel TV deficiency $d_{\mathrm{TV}}(T \circ \mathcal{N}(\theta, \sigma^2),
Q_\theta)$. -/
@[expose]
def markovDeficiencyAt (σ : ℝ) (T : ProbabilityTheory.Kernel ℝ ℝ) (Q : ℝ → Measure ℝ)
    (θ : ℝ) : ℝ :=
  probTvDist ((gaussianSourceMeasure σ θ).bind T) (Q θ)

/-- Uniform Markov-kernel TV deficiency $\delta(\mathcal{U}, \mathcal{V}; \mathcal{T})$
over $\theta \in \Theta$. -/
@[expose]
def markovDeficiency (Θ : Set ℝ) (σ : ℝ) (T : ProbabilityTheory.Kernel ℝ ℝ)
    (Q : ℝ → Measure ℝ) : ℝ :=
  sSup ((fun θ ↦ markovDeficiencyAt σ T Q θ) '' Θ)

/-- Nonnegativity of `markovDeficiency`. -/
theorem markovDeficiency_nonneg (Θ : Set ℝ) (σ : ℝ) (T : ProbabilityTheory.Kernel ℝ ℝ)
    (Q : ℝ → Measure ℝ) : 0 ≤ markovDeficiency Θ σ T Q :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ probTvDist_nonneg _ _

/-- Upper bound `markovDeficiency ≤ 1` when `T` is Markov and each `Q θ` is a
probability measure. -/
theorem markovDeficiency_le_one {Θ : Set ℝ} (_ : Θ.Nonempty) (σ : ℝ)
    (T : ProbabilityTheory.Kernel ℝ ℝ) [IsMarkovKernel T] (Q : ℝ → Measure ℝ)
    (hQ : ∀ θ ∈ Θ, IsProbabilityMeasure (Q θ)) :
    markovDeficiency Θ σ T Q ≤ 1 := by
  refine Real.sSup_le (fun _ ⟨θ, hθ, hr⟩ ↦ ?_) zero_le_one
  rw [← hr]
  have : IsProbabilityMeasure (Q θ) := hQ θ hθ
  exact probTvDist_le_one _ _

/-! ### Explicit finite-horizon rejection sampling kernel -/

/-- `T`-fold i.i.d. product kernel $\kappa^{\otimes T} : \alpha \to \mathcal{P}(\beta^T)$. -/
@[expose]
def iidKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : ProbabilityTheory.Kernel α β) [IsMarkovKernel κ] :
    (T : ℕ) → ProbabilityTheory.Kernel α (Fin T → β)
  | 0 => ProbabilityTheory.Kernel.const α (Measure.dirac Fin.elim0)
  | T + 1 =>
    (κ ×ₖ iidKernel κ T).map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) ↦ β) 0).symm

instance instIsMarkovKernelIidKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : ProbabilityTheory.Kernel α β) [IsMarkovKernel κ] (T : ℕ) :
    IsMarkovKernel (iidKernel κ T) := by
  induction T with
  | zero => dsimp only [iidKernel]; infer_instance
  | succ T ih =>
    dsimp only [iidKernel]
    exact ProbabilityTheory.Kernel.IsMarkovKernel.map _
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) ↦ β) 0).symm.measurable

/-- `iidKernel κ T a` equals the product measure `Measure.pi (fun _ : Fin T ↦ κ a)`. -/
theorem iidKernel_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : ProbabilityTheory.Kernel α β) [IsMarkovKernel κ] (a : α) :
    ∀ T : ℕ, iidKernel κ T a = Measure.pi fun _ : Fin T ↦ κ a
  | 0 => by
    rw [iidKernel, ProbabilityTheory.Kernel.const_apply, Measure.pi_of_empty]
    congr 1
  | T + 1 => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) ↦ β) 0
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) ↦ κ a) 0
    rw [iidKernel, ProbabilityTheory.Kernel.map_apply _ e.symm.measurable,
      ProbabilityTheory.Kernel.prod_apply, iidKernel_apply κ a T]
    exact hmp.symm.map_eq

/-- Deterministic rejection-sampling stream extractor returning `(ω t).1` for the first accepted
index `t < T` in `(x, ω) ∈ E`, or fallback `y₀` if all `T` trials fail. -/
@[expose]
def rejOutcome (E : Set (ℝ × (ℝ × ℝ))) (y₀ : ℝ) :
    (T : ℕ) → ℝ × (Fin T → ℝ × ℝ) → ℝ
  | 0, _ => y₀
  | T + 1, (x, ω) =>
    @ite _ ((x, ω 0) ∈ E) (Classical.propDecidable _) (ω 0).1
      (rejOutcome E y₀ T (x, fun t ↦ ω t.succ))

/-- Measurability of `rejOutcome` whenever the acceptance event `E` is measurable. -/
theorem measurable_rejOutcome {E : Set (ℝ × (ℝ × ℝ))} (hE : MeasurableSet E) (y₀ : ℝ) :
    ∀ T : ℕ, Measurable (rejOutcome E y₀ T)
  | 0 => by simp only [rejOutcome]; exact measurable_const
  | T + 1 => by
    have hcond : MeasurableSet {p : ℝ × (Fin (T + 1) → ℝ × ℝ) | (p.1, p.2 0) ∈ E} :=
      hE.preimage (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
    have hacc : Measurable fun p : ℝ × (Fin (T + 1) → ℝ × ℝ) ↦ (p.2 0).1 :=
      measurable_fst.comp ((measurable_pi_apply 0).comp measurable_snd)
    have htail_arg : Measurable fun p : ℝ × (Fin (T + 1) → ℝ × ℝ) ↦
        (p.1, fun t : Fin T ↦ p.2 t.succ) :=
      measurable_fst.prodMk
        (measurable_pi_iff.mpr fun t ↦ (measurable_pi_apply t.succ).comp measurable_snd)
    have htail : Measurable fun p : ℝ × (Fin (T + 1) → ℝ × ℝ) ↦
        rejOutcome E y₀ T (p.1, fun t ↦ p.2 t.succ) :=
      (measurable_rejOutcome hE y₀ T).comp htail_arg
    simpa only [rejOutcome] using Measurable.ite hcond hacc htail

/-- Explicit acceptance event $\{(x, (y, u)) \mid 0 \le u \le 1,\; d(y \mid x) > 0,\;
M d(y \mid x) u \le S(y \mid x) \vee 0\}$ for normalized unit-interval rejection sampling. -/
@[expose]
def rejAcceptSet (d S : ℝ → ℝ → ℝ) (M : ℝ) : Set (ℝ × (ℝ × ℝ)) :=
  {p | 0 ≤ p.2.2 ∧ p.2.2 ≤ 1 ∧ 0 < d p.2.1 p.1 ∧ M * d p.2.1 p.1 * p.2.2 ≤ max (S p.2.1 p.1) 0}

@[simp] theorem rejOutcome_zero (E : Set (ℝ × (ℝ × ℝ))) (y₀ : ℝ) (p : ℝ × (Fin 0 → ℝ × ℝ)) :
    rejOutcome E y₀ 0 p = y₀ := by
  unfold rejOutcome; rfl

theorem mem_rejAcceptSet_iff (d S : ℝ → ℝ → ℝ) (M : ℝ) (p : ℝ × (ℝ × ℝ)) :
    p ∈ rejAcceptSet d S M ↔
      0 ≤ p.2.2 ∧ p.2.2 ≤ 1 ∧ 0 < d p.2.1 p.1 ∧ M * d p.2.1 p.1 * p.2.2 ≤ max (S p.2.1 p.1) 0 := by
  unfold rejAcceptSet; rfl

/-- Measurability of `rejAcceptSet d S M` when `d` and `S` are jointly measurable. -/
theorem measurableSet_rejAcceptSet {d S : ℝ → ℝ → ℝ}
    (hd : Measurable (Function.uncurry d)) (hS : Measurable (Function.uncurry S)) (M : ℝ) :
    MeasurableSet (rejAcceptSet d S M) := by
  have hd_swap : Measurable fun p : ℝ × (ℝ × ℝ) ↦ d p.2.1 p.1 :=
    hd.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
  have hS_swap : Measurable fun p : ℝ × (ℝ × ℝ) ↦ max (S p.2.1 p.1) 0 :=
    (hS.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).max measurable_const
  exact (measurableSet_le measurable_const (measurable_snd.comp measurable_snd)).inter
    ((measurableSet_le (measurable_snd.comp measurable_snd) measurable_const).inter
      ((measurableSet_lt measurable_const hd_swap).inter
        (measurableSet_le ((measurable_const.mul hd_swap).mul (measurable_snd.comp measurable_snd))
          hS_swap)))

/-- Explicit finite-horizon rejection sampling Markov kernel $\textsc{RK}(\cdot, T_{\mathrm{iter}},
M, y_0)$ using proposal kernel `D` with density `d`, target signed kernel `S`, envelope `M`, and
fallback state `y₀`. Falls back deterministically to `dirac y₀` if `d` or `S` fails joint
measurability. -/
@[expose]
def rejKernel (D : ProbabilityTheory.Kernel ℝ ℝ) [IsMarkovKernel D]
    (d S : ℝ → ℝ → ℝ) (M y₀ : ℝ) (T : ℕ) : ProbabilityTheory.Kernel ℝ ℝ :=
  @dite _ (Measurable (Function.uncurry d) ∧ Measurable (Function.uncurry S))
    (Classical.propDecidable _)
    (fun _ ↦
      let trial : ProbabilityTheory.Kernel ℝ (ℝ × ℝ) :=
        D ×ₖ ProbabilityTheory.Kernel.const ℝ (TauCeti.Probability.uniformMeasure 0 1)
      let _ : IsMarkovKernel trial := inferInstance
      (ProbabilityTheory.Kernel.id ×ₖ iidKernel trial T).map
        (rejOutcome (rejAcceptSet d S M) y₀ T))
    (fun _ ↦ ProbabilityTheory.Kernel.const ℝ (Measure.dirac y₀))

theorem rejKernel_apply_of_measurable (D : ProbabilityTheory.Kernel ℝ ℝ) [IsMarkovKernel D]
    {d S : ℝ → ℝ → ℝ} (hd : Measurable (Function.uncurry d))
    (hS : Measurable (Function.uncurry S)) (M y₀ : ℝ) (T : ℕ) (x : ℝ) :
    rejKernel D d S M y₀ T x =
      (let trial : ProbabilityTheory.Kernel ℝ (ℝ × ℝ) :=
        D ×ₖ ProbabilityTheory.Kernel.const ℝ (TauCeti.Probability.uniformMeasure 0 1)
       let _ : IsMarkovKernel trial := inferInstance
       (ProbabilityTheory.Kernel.id ×ₖ iidKernel trial T).map
        (rejOutcome (rejAcceptSet d S M) y₀ T)) x := by
  rw [rejKernel, dite_eq_left ⟨hd, hS⟩]

/-- `rejKernel` is always a Markov kernel. -/
instance instIsMarkovKernelRejKernel (D : ProbabilityTheory.Kernel ℝ ℝ) [IsMarkovKernel D]
    (d S : ℝ → ℝ → ℝ) (M y₀ : ℝ) (T : ℕ) : IsMarkovKernel (rejKernel D d S M y₀ T) := by
  by_cases h : Measurable (Function.uncurry d) ∧ Measurable (Function.uncurry S)
  · rw [rejKernel, dite_eq_left h]
    let trial : ProbabilityTheory.Kernel ℝ (ℝ × ℝ) :=
      D ×ₖ ProbabilityTheory.Kernel.const ℝ (TauCeti.Probability.uniformMeasure 0 1)
    have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
    have : IsMarkovKernel trial := inferInstance
    exact ProbabilityTheory.Kernel.IsMarkovKernel.map _
      (measurable_rejOutcome (measurableSet_rejAcceptSet h.1 h.2 M) y₀ T)
  · rw [rejKernel, dite_eq_right h]
    infer_instance

/-! ### Assumptions 1, 2, 3 and globally analytic class -/

/-- Assumption 1 (`assump_1:target`): smoothness in `x`, Gaussian-weighted derivative vanishing
at `±∞`, and Hermite-$L^2$ integrability for $v(y; \cdot)$ over $\theta \in \Theta$. -/
structure TargetRegularityAssumptions (Θ : Set ℝ) (σ : ℝ) (v : ℝ → ℝ → ℝ) : Prop where
  smooth : ∀ y : ℝ, ContDiff ℝ ⊤ (fun x ↦ v y x)
  vanish : ∀ (k : ℕ) (y : ℝ) (θ : ℝ), θ ∈ Θ →
    Filter.Tendsto
        (fun x : ℝ ↦ iteratedDeriv k (fun t ↦ v y t) x *
          Real.exp (-((x - θ) ^ 2 / (2 * σ ^ 2))))
        Filter.atTop (𝓝 0) ∧
      Filter.Tendsto
        (fun x : ℝ ↦ iteratedDeriv k (fun t ↦ v y t) x *
          Real.exp (-((x - θ) ^ 2 / (2 * σ ^ 2))))
        Filter.atBot (𝓝 0)
  hermiteL2 : ∀ (y : ℝ) (θ : ℝ), θ ∈ Θ →
    Integrable (fun x : ℝ ↦ (v y (Real.sqrt 2 * σ * x + θ)) ^ 2 * Real.exp (-x ^ 2)) volume

/-- Assumption 2 (`assump:log-density`): probability normalization, square-integrability,
infinite differentiability, and moment-factorial bounds on negative log-density $\psi$. -/
structure LogDensityAssumptions (ψ : ℝ → ℝ) (cPsi : ℕ) (cTildePsi : ℝ) : Prop where
  cTildePos : 0 < cTildePsi
  integrableExp : Integrable (fun t : ℝ ↦ Real.exp (-ψ t)) volume
  integralExpEqOne : (∫ t : ℝ, Real.exp (-ψ t)) = 1
  integrableExpTwo : Integrable (fun t : ℝ ↦ Real.exp (-2 * ψ t)) volume
  smooth : ContDiff ℝ ⊤ ψ
  derivIntegrable : ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k → k ≤ n →
    Integrable (fun t : ℝ ↦ Real.exp (-ψ t) *
      (∑ j ∈ Finset.Icc 1 n,
        |iteratedDeriv j ψ t| / (cTildePsi ^ j * (j ! : ℝ))) ^ k) volume
  derivBound : ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k → k ≤ n →
    (∫ t : ℝ, Real.exp (-ψ t) *
      (∑ j ∈ Finset.Icc 1 n,
        |iteratedDeriv j ψ t| / (cTildePsi ^ j * (j ! : ℝ))) ^ k) ≤ ((cPsi * n)! : ℝ)

/-- Globally analytic function class $\mathcal{F}(R)$ (`def:analytical-functions`). -/
@[expose]
def globallyAnalyticClass (R : ℝ) : Set (ℝ → ℝ) :=
  {ψ : ℝ → ℝ | ContDiff ℝ ⊤ ψ ∧
    ∀ x : ℝ, (Summable fun j : ℕ ↦ |iteratedDeriv (j + 1) ψ x| / (R ^ (j + 1) * ((j + 1)! : ℝ))) ∧
      (∑' j : ℕ, |iteratedDeriv (j + 1) ψ x| / (R ^ (j + 1) * ((j + 1)! : ℝ))) ≤ 1}

/-- Assumption 3 (`assump:link`): infinite differentiability and Gaussian-weighted moment-factorial
derivative bounds for a nonlinear mean link function $f$. -/
structure LinkAssumptions (f : ℝ → ℝ) (cLink : ℕ) (cTildeLink : ℝ) : Prop where
  cTildePos : 0 < cTildeLink
  smooth : ContDiff ℝ ⊤ f
  derivIntegrable : ∀ (n : ℕ) (θ τ : ℝ), 1 ≤ n →
    2 * Real.sqrt 2 * max 1 |θ| ≤ τ →
    Integrable (fun x : ℝ ↦
      (∑ j ∈ Finset.Icc 1 n,
        |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / (cTildeLink ^ j * (j ! : ℝ))) ^ n *
        (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi))) volume
  derivBound : ∀ (n : ℕ) (θ τ : ℝ), 1 ≤ n →
    2 * Real.sqrt 2 * max 1 |θ| ≤ τ →
    (∫ x : ℝ,
      (∑ j ∈ Finset.Icc 1 n,
        |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / (cTildeLink ^ j * (j ! : ℝ))) ^ n *
        (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi))) ≤ ((cLink * n)! : ℝ)

end Papers.arxiv_2510_07250
