/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhang Xu, Wei Zhao, "Privacy-Constrained
   Signals", arXiv:2511.21196 (v1), https://arxiv.org/abs/2511.21196. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.21196/README.md.
-/

public import Papers.arxiv_2511_21196.PosteriorMeanPrivacy

import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Unconditional Necessity of Two-Point Statistic Beliefs in Proposition 3

This module proves item `(1)` of Proposition 3 (`\label{prp:expectation}`, `pcs.tex`,
lines 521–524 & Appendix A.2, lines 783–793) of Zhang Xu and Wei Zhao, *Privacy-Constrained
Signals* (`arXiv:2511.21196v1`), under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) and **without** any external lifting oracle:

- `null_of_measurable_mean_preserving_split`: if a measurable set `G ⊆ Δ(Θ)` admits measurable
  mean-preserving two-point splits `ν = w(ν) ν₁(ν) + (1 - w(ν)) ν₂(ν)` (`0 < w(ν) < 1`,
  `ν₁(ν) ≠ ν₂(ν)`), then every `γ ∈ frontier (posteriorMeanPermissibleSet f hf hbdd κ_bar)`
  assigns `γ G = 0`.
- `null_of_partition_equal_mean` & `null_of_partition_strict_btwn`: three-piece measurable
  partition splitting lemmas for equal conditional `f`-means and strict conditional `f`-mean
  betweenness.
- `ae_isTwoPointStatisticBelief_of_mem_frontier_posteriorMeanPermissibleSet`: countable rational
  rectangulation over `θ ↦ (f θ, embeddingReal Θ θ)` proving that for any standard Borel state
  space `Θ` and any `γ ∈ frontier (posteriorMeanPermissibleSet f hf hbdd κ_bar)`, `γ`-almost every
  posterior belief `ν` satisfies `IsTwoPointStatisticBelief f ν`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2511_21196

section TwoPointNecessity

/-! ### Giry-measurable set evaluations and conditional probability measures -/

private lemma measurable_proba_apply {Θ : Type*} [MeasurableSpace Θ]
    {A : Set Θ} (hA : MeasurableSet A) :
    Measurable fun ν : ProbabilityMeasure Θ ↦ (ν : Measure Θ) A := by
  have h_eq : (fun ν : ProbabilityMeasure Θ ↦ (ν : Measure Θ) A) =
      fun ν ↦ TauCeti.Probability.samplingKernel Θ ν A := by
    ext ν
    rw [TauCeti.Probability.samplingKernel_apply]
  rw [h_eq]
  exact ProbabilityTheory.Kernel.measurable_coe (TauCeti.Probability.samplingKernel Θ) hA

private lemma measurable_proba_apply_toReal {Θ : Type*} [MeasurableSpace Θ]
    {A : Set Θ} (hA : MeasurableSet A) :
    Measurable fun ν : ProbabilityMeasure Θ ↦ ((ν : Measure Θ) A).toReal :=
  (measurable_proba_apply hA).ennreal_toReal

private def condProba {Θ : Type*} [MeasurableSpace Θ] {A : Set Θ} (_hA : MeasurableSet A)
    (ν : ProbabilityMeasure Θ) : ProbabilityMeasure Θ := by
  classical
  exact if hpos : 0 < (ν : Measure Θ) A then
    Subtype.mk (((ν : Measure Θ) A)⁻¹ • (ν : Measure Θ).restrict A)
      ⟨by
        rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
          ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _)]⟩
  else ν

private lemma condProba_apply_of_pos {Θ : Type*} [MeasurableSpace Θ]
    {A : Set Θ} (hA : MeasurableSet A) {ν : ProbabilityMeasure Θ}
    (hpos : 0 < (ν : Measure Θ) A) {B : Set Θ} (hB : MeasurableSet B) :
    (condProba hA ν : Measure Θ) B = ((ν : Measure Θ) A)⁻¹ * (ν : Measure Θ) (B ∩ A) := by
  simp [condProba, hpos, smul_apply, Measure.restrict_apply hB, smul_eq_mul]

private lemma measurable_condProba {Θ : Type*} [MeasurableSpace Θ]
    {A : Set Θ} (hA : MeasurableSet A) :
    Measurable (condProba hA) := by
  refine Measurable.subtype_mk
    (Measure.measurable_of_measurable_coe
      (fun ν : ProbabilityMeasure Θ ↦ (condProba hA ν : Measure Θ))
      fun B hB ↦ ?_)
  have h_loc : MeasurableSet {ν : ProbabilityMeasure Θ | 0 < (ν : Measure Θ) A} :=
    (measurableSet_Ioi (a := (0 : ℝ≥0∞))).preimage (measurable_proba_apply hA)
  have h_eq : (fun ν : ProbabilityMeasure Θ ↦ (condProba hA ν : Measure Θ) B) =
      fun ν : ProbabilityMeasure Θ ↦ if 0 < (ν : Measure Θ) A then
        ((ν : Measure Θ) A)⁻¹ * (ν : Measure Θ) (B ∩ A)
      else (ν : Measure Θ) B := by
    ext ν
    by_cases hpos : 0 < (ν : Measure Θ) A
    · simp [condProba, hpos, smul_apply, Measure.restrict_apply hB, smul_eq_mul]
    · simp [condProba, hpos]
  rw [h_eq]
  exact Measurable.ite h_loc
    ((measurable_proba_apply hA).inv.mul (measurable_proba_apply (hB.inter hA)))
    (measurable_proba_apply hB)

private lemma posteriorMean_condProba_le_of_forall_le {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ} (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C)
    {A : Set Θ} (hA : MeasurableSet A) {ν : ProbabilityMeasure Θ}
    (hpos : 0 < (ν : Measure Θ) A) {q : ℝ} (hq : ∀ θ ∈ A, f θ ≤ q) :
    posteriorMean f (condProba hA ν) ≤ q := by
  obtain ⟨C, hC⟩ := hbdd
  have h_int_f : Integrable f (condProba hA ν : Measure Θ) :=
    Integrable.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hC θ)
  have h0 : (condProba hA ν : Measure Θ) Aᶜ = 0 := by
    rw [condProba_apply_of_pos hA hpos hA.compl, Set.compl_inter_self, measure_empty, mul_zero]
  have h_ae : ∀ᵐ θ ∂(condProba hA ν : Measure Θ), f θ ≤ q := by
    filter_upwards [ae_iff.mpr h0] with θ hθ
    exact hq θ hθ
  calc posteriorMean f (condProba hA ν)
      = ∫ θ, f θ ∂(condProba hA ν : Measure Θ) := rfl
    _ ≤ ∫ _, q ∂(condProba hA ν : Measure Θ) :=
        integral_mono_ae h_int_f (integrable_const q) h_ae
    _ = q := by simp [Measure.real]

private lemma lt_posteriorMean_condProba_of_forall_lt {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ} (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C)
    {A : Set Θ} (hA : MeasurableSet A) {ν : ProbabilityMeasure Θ}
    (hpos : 0 < (ν : Measure Θ) A) {q : ℝ} (hq : ∀ θ ∈ A, q < f θ) :
    q < posteriorMean f (condProba hA ν) := by
  by_contra h_le
  push Not at h_le
  obtain ⟨C, hC⟩ := hbdd
  have h_int_sub : Integrable (fun θ ↦ f θ - q) (condProba hA ν : Measure Θ) :=
    (Integrable.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hC θ)).sub (integrable_const q)
  have h0 : (condProba hA ν : Measure Θ) Aᶜ = 0 := by
    rw [condProba_apply_of_pos hA hpos hA.compl, Set.compl_inter_self, measure_empty, mul_zero]
  have h_nonneg : 0 ≤ᵐ[(condProba hA ν : Measure Θ)] fun θ ↦ f θ - q := by
    filter_upwards [ae_iff.mpr h0] with θ hθ
    exact sub_nonneg.mpr (hq θ hθ).le
  have h_int_le : ∫ θ, (f θ - q) ∂(condProba hA ν : Measure Θ) ≤ 0 := by
    rw [integral_sub
      (Integrable.of_bound hf.aestronglyMeasurable C
        (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hC θ))
      (integrable_const q), integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have h_pm : ∫ θ, f θ ∂(condProba hA ν : Measure Θ) = posteriorMean f (condProba hA ν) := rfl
    linarith
  have h_ae_zero := (integral_eq_zero_iff_of_nonneg_ae h_nonneg h_int_sub).mp
    (le_antisymm h_int_le (integral_nonneg_of_ae h_nonneg))
  have h_both : ∀ᵐ θ ∂(condProba hA ν : Measure Θ), θ ∈ A ∧ f θ - q = 0 := by
    filter_upwards [ae_iff.mpr h0, h_ae_zero] with θ hθA hθ0
    exact ⟨hθA, hθ0⟩
  obtain ⟨θ, hθA, hθ0⟩ := h_both.exists
  linarith [hq θ hθA, hθ0]

private lemma posteriorMean_condProba_eq_of_ae_eq {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ} (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C)
    {A : Set Θ} (hA : MeasurableSet A) {ν : ProbabilityMeasure Θ}
    (hpos : 0 < (ν : Measure Θ) A) {y₀ : ℝ}
    (hae : ∀ᵐ θ ∂(ν : Measure Θ), f θ = y₀) :
    posteriorMean f (condProba hA ν) = y₀ := by
  obtain ⟨C, hC⟩ := hbdd
  have h_int_f : Integrable f (condProba hA ν : Measure Θ) :=
    Integrable.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hC θ)
  have h_ae : ∀ᵐ θ ∂(condProba hA ν : Measure Θ), f θ = y₀ := by
    rw [ae_iff] at hae ⊢
    have h_set_eq : {θ | ¬f θ = y₀} = {θ | f θ = y₀}ᶜ := rfl
    rw [h_set_eq, condProba_apply_of_pos hA hpos (measurableSet_eq_fun hf measurable_const).compl,
      measure_mono_null Set.inter_subset_left (by simpa [h_set_eq] using hae), mul_zero]
  calc posteriorMean f (condProba hA ν)
      = ∫ θ, f θ ∂(condProba hA ν : Measure Θ) := rfl
    _ = ∫ _, y₀ ∂(condProba hA ν : Measure Θ) := integral_congr_ae h_ae
    _ = y₀ := by simp [Measure.real]

private lemma partition_condProba_decomp {Θ : Type*} [MeasurableSpace Θ]
    {A₁ A₂ A₃ : Set Θ} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hA₃ : MeasurableSet A₃)
    (hd12 : Disjoint A₁ A₂) (hd123 : Disjoint (A₁ ∪ A₂) A₃) (huniv : A₁ ∪ A₂ ∪ A₃ = Set.univ)
    (ν : ProbabilityMeasure Θ) :
    (ν : Measure Θ) =
      ENNReal.ofReal ((ν : Measure Θ) A₁).toReal • (condProba hA₁ ν : Measure Θ) +
      ENNReal.ofReal ((ν : Measure Θ) A₂).toReal • (condProba hA₂ ν : Measure Θ) +
      ENNReal.ofReal ((ν : Measure Θ) A₃).toReal • (condProba hA₃ ν : Measure Θ) := by
  have h_term : ∀ {A : Set Θ} (hA : MeasurableSet A) {B : Set Θ} (hB : MeasurableSet B),
      (ENNReal.ofReal ((ν : Measure Θ) A).toReal • (condProba hA ν : Measure Θ)) B =
        (ν : Measure Θ) (B ∩ A) := by
    intro A hA B hB
    rw [smul_apply, smul_eq_mul, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    by_cases hpos : 0 < (ν : Measure Θ) A
    · rw [condProba_apply_of_pos hA hpos hB, ← mul_assoc,
        ENNReal.mul_inv_cancel hpos.ne' (measure_ne_top _ _), one_mul]
    · have hA0 : (ν : Measure Θ) A = 0 := le_antisymm (not_lt.mp hpos) bot_le
      rw [hA0, zero_mul, measure_mono_null Set.inter_subset_right hA0]
  ext B hB
  rw [add_apply, add_apply, h_term hA₁ hB, h_term hA₂ hB, h_term hA₃ hB]
  have hB_eq : B = (B ∩ A₁ ∪ B ∩ A₂) ∪ B ∩ A₃ := by
    rw [← Set.inter_union_distrib_left, ← Set.inter_union_distrib_left, huniv, Set.inter_univ]
  have hd_B12 : Disjoint (B ∩ A₁) (B ∩ A₂) :=
    hd12.mono Set.inter_subset_right Set.inter_subset_right
  have hd_B123 : Disjoint (B ∩ A₁ ∪ B ∩ A₂) (B ∩ A₃) := by
    rw [← Set.inter_union_distrib_left]
    exact hd123.mono Set.inter_subset_right Set.inter_subset_right
  conv_lhs => rw [hB_eq]
  rw [measure_union hd_B123 (hB.inter hA₃), measure_union hd_B12 (hB.inter hA₂)]

private lemma partition_prob_sum {Θ : Type*} [MeasurableSpace Θ]
    {A₁ A₂ A₃ : Set Θ} (_hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hA₃ : MeasurableSet A₃)
    (hd12 : Disjoint A₁ A₂) (hd123 : Disjoint (A₁ ∪ A₂) A₃) (huniv : A₁ ∪ A₂ ∪ A₃ = Set.univ)
    (ν : ProbabilityMeasure Θ) :
    ((ν : Measure Θ) A₁).toReal + ((ν : Measure Θ) A₂).toReal +
      ((ν : Measure Θ) A₃).toReal = 1 := by
  have h1 : (ν : Measure Θ) Set.univ =
      (ν : Measure Θ) A₁ + (ν : Measure Θ) A₂ + (ν : Measure Θ) A₃ := by
    rw [← huniv, measure_union hd123 hA₃, measure_union hd12 hA₂]
  rw [measure_univ] at h1
  have h2 := congrArg ENNReal.toReal h1.symm
  rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_one] at h2

private lemma partition_posteriorMean_sum {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ} (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C)
    {A₁ A₂ A₃ : Set Θ} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hA₃ : MeasurableSet A₃)
    (hd12 : Disjoint A₁ A₂) (hd123 : Disjoint (A₁ ∪ A₂) A₃) (huniv : A₁ ∪ A₂ ∪ A₃ = Set.univ)
    (ν : ProbabilityMeasure Θ) :
    ((ν : Measure Θ) A₁).toReal * posteriorMean f (condProba hA₁ ν) +
      ((ν : Measure Θ) A₂).toReal * posteriorMean f (condProba hA₂ ν) +
      ((ν : Measure Θ) A₃).toReal * posteriorMean f (condProba hA₃ ν) =
      posteriorMean f ν := by
  obtain ⟨C, hC⟩ := hbdd
  have h_int : ∀ μ : ProbabilityMeasure Θ, Integrable f (μ : Measure Θ) := fun μ ↦
    Integrable.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hC θ)
  have h_decomp := partition_condProba_decomp hA₁ hA₂ hA₃ hd12 hd123 huniv ν
  conv_rhs =>
    rw [show posteriorMean f ν = ∫ θ, f θ ∂(ν : Measure Θ) from rfl, h_decomp]
  rw [integral_add_measure
      ((h_int _).smul_measure ENNReal.ofReal_ne_top |>.add_measure
        ((h_int _).smul_measure ENNReal.ofReal_ne_top))
      ((h_int _).smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure ((h_int _).smul_measure ENNReal.ofReal_ne_top)
      ((h_int _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  rfl

/-! ### Master nullity lemma for measurable mean-preserving two-way splits -/

private def twoWayProba {Θ : Type*} [MeasurableSpace Θ] (w : ℝ)
    (ν₁ ν₂ : ProbabilityMeasure Θ) : ProbabilityMeasure Θ := by
  classical
  exact if hw : 0 ≤ w ∧ w ≤ 1 then
    Subtype.mk
      (ENNReal.ofReal w • (ν₁ : Measure Θ) + ENNReal.ofReal (1 - w) • (ν₂ : Measure Θ))
      ⟨by
        rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
          smul_eq_mul, smul_eq_mul, mul_one, mul_one,
          ← ENNReal.ofReal_add hw.1 (sub_nonneg.mpr hw.2), add_sub_cancel, ENNReal.ofReal_one]⟩
  else ν₁

private lemma twoWayProba_of_mem_Icc {Θ : Type*} [MeasurableSpace Θ] {w : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ν₁ ν₂ : ProbabilityMeasure Θ) :
    (twoWayProba w ν₁ ν₂ : Measure Θ) =
      ENNReal.ofReal w • (ν₁ : Measure Θ) + ENNReal.ofReal (1 - w) • (ν₂ : Measure Θ) := by
  simp [twoWayProba, hw0, hw1]

private lemma measurable_twoWayProba {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {w : X → ℝ} (hw : Measurable w)
    {ν₁ ν₂ : X → ProbabilityMeasure Θ} (hν₁ : Measurable ν₁) (hν₂ : Measurable ν₂) :
    Measurable fun x ↦ twoWayProba (w x) (ν₁ x) (ν₂ x) := by
  refine Measurable.subtype_mk
    (Measure.measurable_of_measurable_coe
      (fun x : X ↦ (twoWayProba (w x) (ν₁ x) (ν₂ x) : Measure Θ)) fun B hB ↦ ?_)
  have h_loc : MeasurableSet {x : X | 0 ≤ w x ∧ w x ≤ 1} :=
    (measurableSet_Ici.preimage hw).inter (measurableSet_Iic.preimage hw)
  have h_eval₁ : Measurable fun x ↦ (ν₁ x : Measure Θ) B :=
    (measurable_proba_apply hB).comp hν₁
  have h_eval₂ : Measurable fun x ↦ (ν₂ x : Measure Θ) B :=
    (measurable_proba_apply hB).comp hν₂
  have h_eq : (fun x : X ↦ (twoWayProba (w x) (ν₁ x) (ν₂ x) : Measure Θ) B) =
      fun x : X ↦ if 0 ≤ w x ∧ w x ≤ 1 then
        ENNReal.ofReal (w x) * (ν₁ x : Measure Θ) B +
          ENNReal.ofReal (1 - w x) * (ν₂ x : Measure Θ) B
      else (ν₁ x : Measure Θ) B := by
    ext x
    by_cases hx : 0 ≤ w x ∧ w x ≤ 1
    · simp [twoWayProba, hx, add_apply, smul_apply, smul_eq_mul]
    · simp [twoWayProba, hx]
  rw [h_eq]
  exact Measurable.ite h_loc
    (((ENNReal.measurable_ofReal.comp hw).mul h_eval₁).add
      (((ENNReal.measurable_ofReal.comp (measurable_const.sub hw))).mul h_eval₂))
    h_eval₁

private lemma exists_rat_Iio_ne_of_ne {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    {ν₁ ν₂ : ProbabilityMeasure Θ} (hne : ν₁ ≠ ν₂) :
    ∃ q : ℚ, (ν₁ : Measure Θ) (embeddingReal Θ ⁻¹' Set.Iio (q : ℝ)) ≠
      (ν₂ : Measure Θ) (embeddingReal Θ ⁻¹' Set.Iio (q : ℝ)) := by
  by_contra h_all
  push Not at h_all
  apply hne
  apply ProbabilityMeasure.toMeasure_injective
  have hemb := measurableEmbedding_embeddingReal Θ
  have h_map_eq : (ν₁ : Measure Θ).map (embeddingReal Θ) =
      (ν₂ : Measure Θ).map (embeddingReal Θ) := by
    refine Measure.ext_of_generateFrom_of_iUnion
      (C := ⋃ a : ℚ, {Set.Iio (a : ℝ)})
      (B := fun n : ℕ ↦ Set.Iio ((n : ℚ) : ℝ))
      Real.borel_eq_generateFrom_Iio_rat Real.isPiSystem_Iio_rat
      (by
        ext x
        simp only [Set.mem_iUnion, Set.mem_Iio, Rat.cast_natCast, Set.mem_univ, iff_true]
        exact exists_nat_gt x)
      (fun n ↦ Set.mem_iUnion.mpr ⟨(n : ℚ), Set.mem_singleton _⟩)
      (fun n ↦ measure_ne_top _ _)
      (fun S hS ↦ ?_)
    obtain ⟨q, rfl⟩ := Set.mem_iUnion.mp hS
    rw [Measure.map_apply hemb.measurable measurableSet_Iio,
      Measure.map_apply hemb.measurable measurableSet_Iio]
    exact h_all q
  ext B hB
  have h_eval := congrArg (fun m : Measure ℝ ↦ m (embeddingReal Θ '' B)) h_map_eq
  simpa only [Measure.map_apply hemb.measurable (hemb.measurableSet_image.mpr hB),
    hemb.injective.preimage_image] using h_eval

private lemma null_of_measurable_mean_preserving_split {Θ : Type*} [MeasurableSpace Θ]
    [StandardBorelSpace Θ]
    {f : Θ → ℝ} (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C)
    {κ_bar : ProbabilityMeasure ℝ}
    {γ : ProbabilityMeasure (ProbabilityMeasure Θ)}
    (hγ_front : γ ∈ frontier (posteriorMeanPermissibleSet f hf hbdd κ_bar))
    {G : Set (ProbabilityMeasure Θ)} (hG : MeasurableSet G)
    {w : ProbabilityMeasure Θ → ℝ} (hw : Measurable w)
    {ν₁ ν₂ : ProbabilityMeasure Θ → ProbabilityMeasure Θ}
    (hν₁ : Measurable ν₁) (hν₂ : Measurable ν₂)
    (h_split : ∀ ν ∈ G,
      0 < w ν ∧ w ν < 1 ∧
      ENNReal.ofReal (w ν) • (ν₁ ν : Measure Θ) +
        ENNReal.ofReal (1 - w ν) • (ν₂ ν : Measure Θ) = (ν : Measure Θ) ∧
      posteriorMean f (ν₁ ν) = posteriorMean f ν ∧
      posteriorMean f (ν₂ ν) = posteriorMean f ν ∧
      ν₁ ν ≠ ν₂ ν) :
    (γ : Measure (ProbabilityMeasure Θ)) G = 0 := by
  classical
  let S_rat : ℚ → Set Θ := fun q ↦ embeddingReal Θ ⁻¹' Set.Iio (q : ℝ)
  have hS_meas : ∀ q : ℚ, MeasurableSet (S_rat q) := fun q ↦
    measurableSet_Iio.preimage (measurableEmbedding_embeddingReal Θ).measurable
  let evalRat : ℚ → ProbabilityMeasure Θ → ℝ := fun q μ ↦ ((μ : Measure Θ) (S_rat q)).toReal
  have heval_meas : ∀ q : ℚ, Measurable (evalRat q) := fun q ↦
    measurable_proba_apply_toReal (hS_meas q)
  let Z_lt : ℚ → ℚ → Set (ProbabilityMeasure Θ) :=
    fun q r ↦ {μ | evalRat q μ < (r : ℝ)}
  let Z_gt : ℚ → ℚ → Set (ProbabilityMeasure Θ) :=
    fun q r ↦ {μ | (r : ℝ) < evalRat q μ}
  have hZ_lt_meas : ∀ q r : ℚ, MeasurableSet (Z_lt q r) := fun q r ↦
    measurableSet_Iio.preimage (heval_meas q)
  have hZ_gt_meas : ∀ q r : ℚ, MeasurableSet (Z_gt q r) := fun q r ↦
    measurableSet_Ioi.preimage (heval_meas q)
  let G_lt : ℚ → ℚ → Set (ProbabilityMeasure Θ) := fun q r ↦
    G ∩ {ν | (r : ℝ) ≤ evalRat q ν ∧ (ν₁ ν ∈ Z_lt q r ∨ ν₂ ν ∈ Z_lt q r)}
  let G_gt : ℚ → ℚ → Set (ProbabilityMeasure Θ) := fun q r ↦
    G ∩ {ν | evalRat q ν ≤ (r : ℝ) ∧ (ν₁ ν ∈ Z_gt q r ∨ ν₂ ν ∈ Z_gt q r)}
  have hG_lt_meas : ∀ q r : ℚ, MeasurableSet (G_lt q r) := fun q r ↦
    hG.inter ((measurableSet_Ici.preimage (heval_meas q)).inter
      (((hZ_lt_meas q r).preimage hν₁).union ((hZ_lt_meas q r).preimage hν₂)))
  have hG_gt_meas : ∀ q r : ℚ, MeasurableSet (G_gt q r) := fun q r ↦
    hG.inter ((measurableSet_Iic.preimage (heval_meas q)).inter
      (((hZ_gt_meas q r).preimage hν₁).union ((hZ_gt_meas q r).preimage hν₂)))
  have h_sub : G ⊆ ⋃ p : ℚ × ℚ, (G_lt p.1 p.2 ∪ G_gt p.1 p.2) := by
    intro ν hνG
    obtain ⟨hw0, hw1, hdecomp, _, _, hne12⟩ := h_split ν hνG
    obtain ⟨q, hq_ne⟩ := exists_rat_Iio_ne_of_ne hne12
    have hq_real_ne : evalRat q (ν₁ ν) ≠ evalRat q (ν₂ ν) := fun h_eq ↦
      hq_ne ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h_eq)
    have h_convex : evalRat q ν =
        w ν * evalRat q (ν₁ ν) + (1 - w ν) * evalRat q (ν₂ ν) := by
      have h1 := congrArg (fun m : Measure Θ ↦ (m (S_rat q)).toReal) hdecomp.symm
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hw0.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hw1.le)] at h1
      exact h1
    rcases lt_or_gt_of_ne hq_real_ne with hlt | hgt
    · have h_btwn : evalRat q (ν₁ ν) < evalRat q ν := by nlinarith
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn h_btwn
      exact Set.mem_iUnion.mpr ⟨(q, r), Or.inl ⟨hνG, hr2.le, Or.inl hr1⟩⟩
    · have h_btwn : evalRat q (ν₂ ν) < evalRat q ν := by nlinarith
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn h_btwn
      exact Set.mem_iUnion.mpr ⟨(q, r), Or.inl ⟨hνG, hr2.le, Or.inr hr1⟩⟩
  refine measure_mono_null h_sub (measure_iUnion_null fun p ↦ ?_)
  suffices h_witness : ∀ {G' Z : Set (ProbabilityMeasure Θ)},
      MeasurableSet G' → MeasurableSet Z → G' ⊆ G →
      (∀ ν ∈ G', ν ∉ Z ∧ (ν₁ ν ∈ Z ∨ ν₂ ν ∈ Z)) →
      (γ : Measure (ProbabilityMeasure Θ)) G' = 0 from
    measure_union_null
      (h_witness (hG_lt_meas p.1 p.2) (hZ_lt_meas p.1 p.2) Set.inter_subset_left
        fun _ h ↦ ⟨not_lt.mpr h.2.1, h.2.2⟩)
      (h_witness (hG_gt_meas p.1 p.2) (hZ_gt_meas p.1 p.2) Set.inter_subset_left
        fun _ h ↦ ⟨not_lt.mpr h.2.1, h.2.2⟩)
  intro G' Z hG' hZ hG'_sub hsep
  by_contra hG'_pos
  let K_fun : ProbabilityMeasure Θ → Measure (ProbabilityMeasure Θ) := fun ν ↦
    if ν ∈ G' then
      ENNReal.ofReal (w ν) • Measure.dirac (ν₁ ν) +
        ENNReal.ofReal (1 - w ν) • Measure.dirac (ν₂ ν)
    else Measure.dirac ν
  have hK_meas : Measurable K_fun := by
    refine Measurable.ite hG' ?_ Measure.measurable_dirac
    refine Measure.measurable_of_measurable_coe
      (fun ν : ProbabilityMeasure Θ ↦
        ENNReal.ofReal (w ν) • Measure.dirac (ν₁ ν) +
          ENNReal.ofReal (1 - w ν) • Measure.dirac (ν₂ ν))
      fun B hB ↦ ?_
    have h_dirac_eval : ∀ {g : ProbabilityMeasure Θ → ProbabilityMeasure Θ},
        Measurable g → Measurable fun ν ↦ Measure.dirac (g ν) B := by
      intro g hg
      have h1 : (fun ν ↦ Measure.dirac (g ν) B) =
          (B.indicator (1 : ProbabilityMeasure Θ → ℝ≥0∞)) ∘ g := by
        ext ν; simp [Measure.dirac_apply' _ hB]
      rw [h1]
      exact (measurable_one.indicator hB).comp hg
    have h_eq_eval : (fun ν : ProbabilityMeasure Θ ↦
        (ENNReal.ofReal (w ν) • Measure.dirac (ν₁ ν) +
          ENNReal.ofReal (1 - w ν) • Measure.dirac (ν₂ ν)) B) =
        fun ν ↦ ENNReal.ofReal (w ν) * (Measure.dirac (ν₁ ν) B) +
          ENNReal.ofReal (1 - w ν) * (Measure.dirac (ν₂ ν) B) := by
      ext ν
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    rw [h_eq_eval]
    exact ((ENNReal.measurable_ofReal.comp hw).mul (h_dirac_eval hν₁)).add
      ((ENNReal.measurable_ofReal.comp (measurable_const.sub hw)).mul (h_dirac_eval hν₂))
  let K : Kernel (ProbabilityMeasure Θ) (ProbabilityMeasure Θ) := ⟨K_fun, hK_meas⟩
  have hK_markov : IsMarkovKernel K := ⟨fun ν ↦ by
    dsimp only [K, Kernel.coe_mk, K_fun]
    split_ifs with hν
    · obtain ⟨hw0, hw1, _, _, _, _⟩ := h_split ν (hG'_sub hν)
      exact ⟨by
        rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
          smul_eq_mul, smul_eq_mul, mul_one, mul_one,
          ← ENNReal.ofReal_add hw0.le (sub_nonneg.mpr hw1.le), add_sub_cancel, ENNReal.ofReal_one]⟩
    · infer_instance⟩
  let γ' : ProbabilityMeasure (ProbabilityMeasure Θ) :=
    ⟨K ∘ₘ (γ : Measure (ProbabilityMeasure Θ)), inferInstance⟩
  have hK_bary : ∀ᵐ ν ∂(γ : Measure (ProbabilityMeasure Θ)),
      TauCeti.Probability.samplingKernel Θ ∘ₘ K ν = (ν : Measure Θ) := by
    refine ae_of_all _ fun ν ↦ ?_
    ext B hB
    rw [Measure.bind_apply hB (TauCeti.Probability.samplingKernel Θ).aemeasurable]
    dsimp only [K, Kernel.coe_mk, K_fun]
    split_ifs with hν
    · obtain ⟨_, _, hdecomp, _, _, _⟩ := h_split ν (hG'_sub hν)
      have h_mc := (TauCeti.Probability.samplingKernel Θ).measurable_coe hB
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac' _ h_mc, lintegral_dirac' _ h_mc]
      simp only [TauCeti.Probability.samplingKernel_apply, smul_eq_mul]
      have hB_eval := congrArg (fun m : Measure Θ ↦ m B) hdecomp
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
        at hB_eval
      exact hB_eval
    · rw [lintegral_dirac' _ ((TauCeti.Probability.samplingKernel Θ).measurable_coe hB),
        TauCeti.Probability.samplingKernel_apply]
  have hK_mean : ∀ᵐ ν ∂(γ : Measure (ProbabilityMeasure Θ)),
      ∀ᵐ ν' ∂(K ν), posteriorMean f ν' = posteriorMean f ν := by
    refine ae_of_all _ fun ν ↦ ?_
    have h_ne_meas : MeasurableSet {a : ProbabilityMeasure Θ |
        ¬posteriorMean f a = posteriorMean f ν} :=
      (measurableSet_eq_fun (measurable_posteriorMean f hf hbdd) measurable_const).compl
    dsimp only [K, Kernel.coe_mk, K_fun]
    split_ifs with hν
    · obtain ⟨_, _, _, hm1, hm2, _⟩ := h_split ν (hG'_sub hν)
      rw [ae_iff, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ h_ne_meas, Measure.dirac_apply' _ h_ne_meas]
      simp [hm1, hm2]
    · rw [ae_iff, Measure.dirac_apply' _ h_ne_meas]
      simp
  have hγ'_ne : γ' ≠ γ := by
    intro h_eq
    have hZ_eq := congrArg (fun μ : ProbabilityMeasure (ProbabilityMeasure Θ) ↦
      (μ : Measure (ProbabilityMeasure Θ)) Z) h_eq
    change (K ∘ₘ (γ : Measure (ProbabilityMeasure Θ))) Z =
      (γ : Measure (ProbabilityMeasure Θ)) Z at hZ_eq
    rw [Measure.bind_apply hZ K.aemeasurable] at hZ_eq
    have h_split_int : ∫⁻ ν, K ν Z ∂(γ : Measure (ProbabilityMeasure Θ)) =
        (∫⁻ ν in G', K ν Z ∂(γ : Measure (ProbabilityMeasure Θ))) +
          ∫⁻ ν in G'ᶜ, K ν Z ∂(γ : Measure (ProbabilityMeasure Θ)) :=
      (lintegral_add_compl _ hG').symm
    have h_compl_eq : ∫⁻ ν in G'ᶜ, K ν Z ∂(γ : Measure (ProbabilityMeasure Θ)) =
        (γ : Measure (ProbabilityMeasure Θ)) Z := by
      have h_congr : (fun ν ↦ K ν Z) =ᵐ[(γ : Measure (ProbabilityMeasure Θ)).restrict G'ᶜ]
          Z.indicator 1 := by
        refine (ae_restrict_mem hG'.compl).mono fun ν hν ↦ ?_
        dsimp only [K, Kernel.coe_mk, K_fun]
        split_ifs with hν_in
        · exact False.elim (hν hν_in)
        · rw [Measure.dirac_apply' _ hZ]
      rw [lintegral_congr_ae h_congr, lintegral_indicator hZ, Measure.restrict_restrict hZ]
      simp only [Pi.one_apply, lintegral_const, Measure.restrict_apply_univ, one_mul]
      have h_disj : Z ∩ G'ᶜ = Z :=
        Set.inter_eq_left.mpr fun ν hνZ hνG' ↦ (hsep ν hνG').1 hνZ
      rw [h_disj]
    rw [h_split_int, h_compl_eq] at hZ_eq
    have h_G'_zero : ∫⁻ ν in G', K ν Z ∂(γ : Measure (ProbabilityMeasure Θ)) = 0 :=
      (ENNReal.add_left_inj (measure_ne_top _ _)).mp (hZ_eq.trans (zero_add _).symm)
    have h_pos_on : ∀ ν ∈ G', 0 < K ν Z := by
      intro ν hν
      obtain ⟨hw0, hw1, _, _, _, _⟩ := h_split ν (hG'_sub hν)
      dsimp only [K, Kernel.coe_mk, K_fun]
      split_ifs
      rw [add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ hZ, Measure.dirac_apply' _ hZ, smul_eq_mul, smul_eq_mul]
      rcases (hsep ν hν).2 with h1Z | h2Z
      · rw [Set.indicator_of_mem h1Z, Pi.one_apply, mul_one]
        exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hw0) le_self_add
      · rw [Set.indicator_of_mem h2Z, Pi.one_apply, mul_one]
        exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (sub_pos.mpr hw1)) le_add_self
    have h_ae_zero := (lintegral_eq_zero_iff (K.measurable_coe hZ)).mp h_G'_zero
    have h_sub_null : G' ⊆ {ν | K ν Z ≠ 0} := fun ν hν ↦ (h_pos_on ν hν).ne'
    have h_rest_zero : ((γ : Measure (ProbabilityMeasure Θ)).restrict G') G' = 0 :=
      measure_mono_null h_sub_null h_ae_zero
    rw [Measure.restrict_apply_self] at h_rest_zero
    exact hG'_pos h_rest_zero
  exact not_mem_frontier_of_mean_preserving_dilation hf hbdd hγ'_ne hγ_front.1 K rfl
    hK_bary hK_mean hγ_front

/-! ### Three-piece measurable partition splitting lemmas -/

private lemma null_of_partition_equal_mean {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    {f : Θ → ℝ} (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C)
    {κ_bar : ProbabilityMeasure ℝ}
    {γ : ProbabilityMeasure (ProbabilityMeasure Θ)}
    (hγ_front : γ ∈ frontier (posteriorMeanPermissibleSet f hf hbdd κ_bar))
    {A₁ A₂ A₃ : Set Θ} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hA₃ : MeasurableSet A₃)
    (hd12 : Disjoint A₁ A₂) (hd123 : Disjoint (A₁ ∪ A₂) A₃) (huniv : A₁ ∪ A₂ ∪ A₃ = Set.univ) :
    (γ : Measure (ProbabilityMeasure Θ))
      {ν | 0 < (ν : Measure Θ) A₁ ∧ 0 < (ν : Measure Θ) A₂ ∧
        posteriorMean f (condProba hA₁ ν) = posteriorMean f (condProba hA₂ ν)} = 0 := by
  let p₁ : ProbabilityMeasure Θ → ℝ := fun ν ↦ ((ν : Measure Θ) A₁).toReal
  let p₂ : ProbabilityMeasure Θ → ℝ := fun ν ↦ ((ν : Measure Θ) A₂).toReal
  let p₃ : ProbabilityMeasure Θ → ℝ := fun ν ↦ ((ν : Measure Θ) A₃).toReal
  let m₁ : ProbabilityMeasure Θ → ℝ := fun ν ↦ posteriorMean f (condProba hA₁ ν)
  let m₂ : ProbabilityMeasure Θ → ℝ := fun ν ↦ posteriorMean f (condProba hA₂ ν)
  have hm₁_meas : Measurable m₁ :=
    (measurable_posteriorMean f hf hbdd).comp (measurable_condProba hA₁)
  have hm₂_meas : Measurable m₂ :=
    (measurable_posteriorMean f hf hbdd).comp (measurable_condProba hA₂)
  let G : Set (ProbabilityMeasure Θ) :=
    {ν | 0 < (ν : Measure Θ) A₁ ∧ 0 < (ν : Measure Θ) A₂ ∧ m₁ ν = m₂ ν}
  have hG : MeasurableSet G := by
    simp only [G, Set.ofPred_and]
    exact ((measurableSet_Ioi (a := (0 : ℝ≥0∞))).preimage (measurable_proba_apply hA₁)).inter
      (((measurableSet_Ioi (a := (0 : ℝ≥0∞))).preimage (measurable_proba_apply hA₂)).inter
        (measurableSet_eq_fun hm₁_meas hm₂_meas))
  let w : ProbabilityMeasure Θ → ℝ := fun ν ↦ p₁ ν / (p₁ ν + p₂ ν)
  let ν₁ : ProbabilityMeasure Θ → ProbabilityMeasure Θ :=
    fun ν ↦ twoWayProba (p₁ ν + p₂ ν) (condProba hA₁ ν) (condProba hA₃ ν)
  let ν₂ : ProbabilityMeasure Θ → ProbabilityMeasure Θ :=
    fun ν ↦ twoWayProba (p₁ ν + p₂ ν) (condProba hA₂ ν) (condProba hA₃ ν)
  refine null_of_measurable_mean_preserving_split (w := w) hf hbdd hγ_front hG
    ((measurable_proba_apply_toReal hA₁).div
      ((measurable_proba_apply_toReal hA₁).add (measurable_proba_apply_toReal hA₂)))
    (measurable_twoWayProba
      ((measurable_proba_apply_toReal hA₁).add (measurable_proba_apply_toReal hA₂))
      (measurable_condProba hA₁) (measurable_condProba hA₃))
    (measurable_twoWayProba
      ((measurable_proba_apply_toReal hA₁).add (measurable_proba_apply_toReal hA₂))
      (measurable_condProba hA₂) (measurable_condProba hA₃))
    fun ν hνG ↦ ?_
  obtain ⟨hpos1, hpos2, hm12⟩ := hνG
  have hp1 : 0 < p₁ ν := ENNReal.toReal_pos hpos1.ne' (measure_ne_top _ _)
  have hp2 : 0 < p₂ ν := ENNReal.toReal_pos hpos2.ne' (measure_ne_top _ _)
  have hp3 : 0 ≤ p₃ ν := ENNReal.toReal_nonneg
  have hsum := partition_prob_sum hA₁ hA₂ hA₃ hd12 hd123 huniv ν
  have hp12_pos : 0 < p₁ ν + p₂ ν := by linarith
  have hp12_le1 : p₁ ν + p₂ ν ≤ 1 := by linarith
  have hw0 : 0 < w ν := div_pos hp1 hp12_pos
  have hw1 : w ν < 1 := (div_lt_one hp12_pos).mpr (by linarith)
  have h1w : 1 - w ν = p₂ ν / (p₁ ν + p₂ ν) := by
    dsimp only [w]
    rw [one_sub_div hp12_pos.ne']
    ring
  have h_one_sub : 1 - (p₁ ν + p₂ ν) = p₃ ν := by linarith
  have h_ν₁_coe : (ν₁ ν : Measure Θ) =
      ENNReal.ofReal (p₁ ν + p₂ ν) • (condProba hA₁ ν : Measure Θ) +
        ENNReal.ofReal (p₃ ν) • (condProba hA₃ ν : Measure Θ) := by
    dsimp only [ν₁]
    rw [twoWayProba_of_mem_Icc hp12_pos.le hp12_le1, h_one_sub]
  have h_ν₂_coe : (ν₂ ν : Measure Θ) =
      ENNReal.ofReal (p₁ ν + p₂ ν) • (condProba hA₂ ν : Measure Θ) +
        ENNReal.ofReal (p₃ ν) • (condProba hA₃ ν : Measure Θ) := by
    dsimp only [ν₂]
    rw [twoWayProba_of_mem_Icc hp12_pos.le hp12_le1, h_one_sub]
  have hdecomp : ENNReal.ofReal (w ν) • (ν₁ ν : Measure Θ) +
      ENNReal.ofReal (1 - w ν) • (ν₂ ν : Measure Θ) = (ν : Measure Θ) := by
    rw [h_ν₁_coe, h_ν₂_coe, h1w, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      ← ENNReal.ofReal_mul hw0.le, ← ENNReal.ofReal_mul hw0.le,
      ← ENNReal.ofReal_mul (div_nonneg hp2.le hp12_pos.le),
      ← ENNReal.ofReal_mul (div_nonneg hp2.le hp12_pos.le)]
    have c1 : w ν * (p₁ ν + p₂ ν) = p₁ ν := div_mul_cancel₀ _ hp12_pos.ne'
    have c2 : p₂ ν / (p₁ ν + p₂ ν) * (p₁ ν + p₂ ν) = p₂ ν := div_mul_cancel₀ _ hp12_pos.ne'
    rw [c1, c2, add_add_add_comm, ← add_smul, ← ENNReal.ofReal_add
      (mul_nonneg hw0.le hp3) (mul_nonneg (div_nonneg hp2.le hp12_pos.le) hp3)]
    have c3 : w ν * p₃ ν + p₂ ν / (p₁ ν + p₂ ν) * p₃ ν = p₃ ν := by
      dsimp only [w]
      rw [← add_mul, ← add_div, div_self hp12_pos.ne', one_mul]
    rw [c3, partition_condProba_decomp hA₁ hA₂ hA₃ hd12 hd123 huniv ν]
  obtain ⟨C, hC⟩ := hbdd
  have h_int_f : ∀ μ : ProbabilityMeasure Θ, Integrable f (μ : Measure Θ) := fun μ ↦
    Integrable.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hC θ)
  have hm_eq_sum := partition_posteriorMean_sum hf ⟨C, hC⟩ hA₁ hA₂ hA₃ hd12 hd123 huniv ν
  have hm_ν₁ : posteriorMean f (ν₁ ν) = posteriorMean f ν := by
    change ∫ θ, f θ ∂(ν₁ ν : Measure Θ) = posteriorMean f ν
    rw [h_ν₁_coe, integral_add_measure ((h_int_f _).smul_measure ENNReal.ofReal_ne_top)
        ((h_int_f _).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hp12_pos.le, ENNReal.toReal_ofReal hp3]
    change (p₁ ν + p₂ ν) * m₁ ν + p₃ ν * posteriorMean f (condProba hA₃ ν) = posteriorMean f ν
    dsimp only [m₁, m₂, p₁, p₂, p₃] at hm12 ⊢
    rw [← hm_eq_sum, hm12]
    ring
  have hm_ν₂ : posteriorMean f (ν₂ ν) = posteriorMean f ν := by
    change ∫ θ, f θ ∂(ν₂ ν : Measure Θ) = posteriorMean f ν
    rw [h_ν₂_coe, integral_add_measure ((h_int_f _).smul_measure ENNReal.ofReal_ne_top)
        ((h_int_f _).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hp12_pos.le, ENNReal.toReal_ofReal hp3]
    change (p₁ ν + p₂ ν) * m₂ ν + p₃ ν * posteriorMean f (condProba hA₃ ν) = posteriorMean f ν
    dsimp only [m₂, p₁, p₂, p₃]
    rw [← hm_eq_sum, hm12]
    ring
  have hne12 : ν₁ ν ≠ ν₂ ν := by
    intro heq
    have h_eval := congrArg (fun μ : ProbabilityMeasure Θ ↦ ((μ : Measure Θ) A₁).toReal) heq
    rw [h_ν₁_coe, h_ν₂_coe] at h_eval
    simp only [add_apply, smul_apply, smul_eq_mul] at h_eval
    rw [condProba_apply_of_pos hA₁ hpos1 hA₁, condProba_apply_of_pos hA₂ hpos2 hA₁,
      Set.inter_self, ENNReal.inv_mul_cancel hpos1.ne' (measure_ne_top _ _),
      hd12.inter_eq, measure_empty, mul_zero, mul_one, mul_zero, zero_add,
      ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_ofReal hp12_pos.le] at h_eval
    linarith
  exact ⟨hw0, hw1, hdecomp, hm_ν₁, hm_ν₂, hne12⟩

private lemma null_of_partition_strict_btwn {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    {f : Θ → ℝ} (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C)
    {κ_bar : ProbabilityMeasure ℝ}
    {γ : ProbabilityMeasure (ProbabilityMeasure Θ)}
    (hγ_front : γ ∈ frontier (posteriorMeanPermissibleSet f hf hbdd κ_bar))
    {A₁ A₂ A₃ : Set Θ} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hA₃ : MeasurableSet A₃)
    (hd12 : Disjoint A₁ A₂) (hd123 : Disjoint (A₁ ∪ A₂) A₃) (huniv : A₁ ∪ A₂ ∪ A₃ = Set.univ) :
    (γ : Measure (ProbabilityMeasure Θ))
      {ν | 0 < (ν : Measure Θ) A₁ ∧ 0 < (ν : Measure Θ) A₂ ∧ 0 < (ν : Measure Θ) A₃ ∧
        posteriorMean f (condProba hA₁ ν) < posteriorMean f (condProba hA₃ ν) ∧
        posteriorMean f (condProba hA₃ ν) < posteriorMean f (condProba hA₂ ν)} = 0 := by
  let p₁ : ProbabilityMeasure Θ → ℝ := fun ν ↦ ((ν : Measure Θ) A₁).toReal
  let p₂ : ProbabilityMeasure Θ → ℝ := fun ν ↦ ((ν : Measure Θ) A₂).toReal
  let p₃ : ProbabilityMeasure Θ → ℝ := fun ν ↦ ((ν : Measure Θ) A₃).toReal
  let m₁ : ProbabilityMeasure Θ → ℝ := fun ν ↦ posteriorMean f (condProba hA₁ ν)
  let m₂ : ProbabilityMeasure Θ → ℝ := fun ν ↦ posteriorMean f (condProba hA₂ ν)
  let m₃ : ProbabilityMeasure Θ → ℝ := fun ν ↦ posteriorMean f (condProba hA₃ ν)
  have hm₁_meas : Measurable m₁ :=
    (measurable_posteriorMean f hf hbdd).comp (measurable_condProba hA₁)
  have hm₂_meas : Measurable m₂ :=
    (measurable_posteriorMean f hf hbdd).comp (measurable_condProba hA₂)
  have hm₃_meas : Measurable m₃ :=
    (measurable_posteriorMean f hf hbdd).comp (measurable_condProba hA₃)
  let G : Set (ProbabilityMeasure Θ) :=
    {ν | 0 < (ν : Measure Θ) A₁ ∧ 0 < (ν : Measure Θ) A₂ ∧ 0 < (ν : Measure Θ) A₃ ∧
      m₁ ν < m₃ ν ∧ m₃ ν < m₂ ν}
  have hG : MeasurableSet G := by
    simp only [G, Set.ofPred_and]
    exact ((measurableSet_Ioi (a := (0 : ℝ≥0∞))).preimage (measurable_proba_apply hA₁)).inter
      (((measurableSet_Ioi (a := (0 : ℝ≥0∞))).preimage (measurable_proba_apply hA₂)).inter
        (((measurableSet_Ioi (a := (0 : ℝ≥0∞))).preimage (measurable_proba_apply hA₃)).inter
          ((measurableSet_lt hm₁_meas hm₃_meas).inter (measurableSet_lt hm₃_meas hm₂_meas))))
  let lam : ProbabilityMeasure Θ → ℝ := fun ν ↦ (m₂ ν - m₃ ν) / (m₂ ν - m₁ ν)
  let eps : ProbabilityMeasure Θ → ℝ := fun ν ↦
    min (p₃ ν / 2) (min (p₁ ν / (2 * lam ν)) (p₂ ν / (2 * (1 - lam ν))))
  have hlam_meas : Measurable lam := (hm₂_meas.sub hm₃_meas).div (hm₂_meas.sub hm₁_meas)
  have heps_meas : Measurable eps :=
    ((measurable_proba_apply_toReal hA₃).div_const 2).min
      (((measurable_proba_apply_toReal hA₁).div (measurable_const.mul hlam_meas)).min
        ((measurable_proba_apply_toReal hA₂).div
          (measurable_const.mul (measurable_const.sub hlam_meas))))
  let ν₁ : ProbabilityMeasure Θ → ProbabilityMeasure Θ := fun ν ↦
    twoWayProba (1 - (p₃ ν + eps ν))
      (twoWayProba ((p₁ ν - eps ν * lam ν) / (1 - (p₃ ν + eps ν)))
        (condProba hA₁ ν) (condProba hA₂ ν))
      (condProba hA₃ ν)
  let ν₂ : ProbabilityMeasure Θ → ProbabilityMeasure Θ := fun ν ↦
    twoWayProba (1 - (p₃ ν - eps ν))
      (twoWayProba ((p₁ ν + eps ν * lam ν) / (1 - (p₃ ν - eps ν)))
        (condProba hA₁ ν) (condProba hA₂ ν))
      (condProba hA₃ ν)
  have hν₁_meas : Measurable ν₁ :=
    measurable_twoWayProba
      (measurable_const.sub ((measurable_proba_apply_toReal hA₃).add heps_meas))
      (measurable_twoWayProba
        (((measurable_proba_apply_toReal hA₁).sub (heps_meas.mul hlam_meas)).div
          (measurable_const.sub ((measurable_proba_apply_toReal hA₃).add heps_meas)))
        (measurable_condProba hA₁) (measurable_condProba hA₂))
      (measurable_condProba hA₃)
  have hν₂_meas : Measurable ν₂ :=
    measurable_twoWayProba
      (measurable_const.sub ((measurable_proba_apply_toReal hA₃).sub heps_meas))
      (measurable_twoWayProba
        (((measurable_proba_apply_toReal hA₁).add (heps_meas.mul hlam_meas)).div
          (measurable_const.sub ((measurable_proba_apply_toReal hA₃).sub heps_meas)))
        (measurable_condProba hA₁) (measurable_condProba hA₂))
      (measurable_condProba hA₃)
  refine null_of_measurable_mean_preserving_split (w := fun _ ↦ 1 / 2) hf hbdd hγ_front hG
    measurable_const hν₁_meas hν₂_meas fun ν hνG ↦ ?_
  obtain ⟨hpos1, hpos2, hpos3, hm13, hm32⟩ := hνG
  have hp1 : 0 < p₁ ν := ENNReal.toReal_pos hpos1.ne' (measure_ne_top _ _)
  have hp2 : 0 < p₂ ν := ENNReal.toReal_pos hpos2.ne' (measure_ne_top _ _)
  have hp3 : 0 < p₃ ν := ENNReal.toReal_pos hpos3.ne' (measure_ne_top _ _)
  have hsum := partition_prob_sum hA₁ hA₂ hA₃ hd12 hd123 huniv ν
  have hm21_pos : 0 < m₂ ν - m₁ ν := by linarith
  have hlam0 : 0 < lam ν := div_pos (by linarith) hm21_pos
  have hlam1 : lam ν < 1 := (div_lt_one hm21_pos).mpr (by linarith)
  have heps_pos : 0 < eps ν := by
    dsimp only [eps]
    refine lt_min (by positivity) (lt_min ?_ ?_)
    · exact div_pos hp1 (by positivity)
    · exact div_pos hp2 (mul_pos zero_lt_two (sub_pos.mpr hlam1))
  have heps_le_p3 : eps ν ≤ p₃ ν / 2 := min_le_left _ _
  have heps_le_1 : eps ν ≤ p₁ ν / (2 * lam ν) := (min_le_right _ _).trans (min_le_left _ _)
  have heps_le_2 : eps ν ≤ p₂ ν / (2 * (1 - lam ν)) := (min_le_right _ _).trans (min_le_right _ _)
  have h_elam : eps ν * lam ν ≤ p₁ ν / 2 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * lam ν)).mp heps_le_1
    linarith
  have h_e1lam : eps ν * (1 - lam ν) ≤ p₂ ν / 2 := by
    have h2 := (le_div_iff₀ (mul_pos zero_lt_two (sub_pos.mpr hlam1))).mp heps_le_2
    linarith
  have heps_le_p12 : eps ν ≤ (p₁ ν + p₂ ν) / 2 := by
    have h_sum_e : eps ν = eps ν * lam ν + eps ν * (1 - lam ν) := by ring
    linarith
  have h1e_pos : 0 < 1 - (p₃ ν + eps ν) := by linarith
  have h1e_le1 : 1 - (p₃ ν + eps ν) ≤ 1 := by linarith
  have hq1_0 : 0 ≤ (p₁ ν - eps ν * lam ν) / (1 - (p₃ ν + eps ν)) :=
    div_nonneg (by linarith) h1e_pos.le
  have hq1_1 : (p₁ ν - eps ν * lam ν) / (1 - (p₃ ν + eps ν)) ≤ 1 := by
    rw [div_le_one h1e_pos]
    linarith
  have h_rem1 : 1 - (p₁ ν - eps ν * lam ν) / (1 - (p₃ ν + eps ν)) =
      (p₂ ν - eps ν * (1 - lam ν)) / (1 - (p₃ ν + eps ν)) := by
    rw [one_sub_div h1e_pos.ne']
    congr 1
    linarith
  have h_ν₁_coe : (ν₁ ν : Measure Θ) =
      ENNReal.ofReal (p₁ ν - eps ν * lam ν) • (condProba hA₁ ν : Measure Θ) +
      ENNReal.ofReal (p₂ ν - eps ν * (1 - lam ν)) • (condProba hA₂ ν : Measure Θ) +
      ENNReal.ofReal (p₃ ν + eps ν) • (condProba hA₃ ν : Measure Θ) := by
    dsimp only [ν₁]
    rw [twoWayProba_of_mem_Icc h1e_pos.le h1e_le1, twoWayProba_of_mem_Icc hq1_0 hq1_1, h_rem1,
      sub_sub_cancel, smul_add, smul_smul, smul_smul,
      ← ENNReal.ofReal_mul h1e_pos.le, ← ENNReal.ofReal_mul h1e_pos.le,
      mul_div_cancel₀ _ h1e_pos.ne', mul_div_cancel₀ _ h1e_pos.ne']
  have h1p3_pos : 0 < 1 - (p₃ ν - eps ν) := by linarith
  have h1p3_le1 : 1 - (p₃ ν - eps ν) ≤ 1 := by linarith
  have hq2_0 : 0 ≤ (p₁ ν + eps ν * lam ν) / (1 - (p₃ ν - eps ν)) :=
    div_nonneg (by nlinarith) h1p3_pos.le
  have hq2_1 : (p₁ ν + eps ν * lam ν) / (1 - (p₃ ν - eps ν)) ≤ 1 := by
    rw [div_le_one h1p3_pos]
    nlinarith
  have h_rem2 : 1 - (p₁ ν + eps ν * lam ν) / (1 - (p₃ ν - eps ν)) =
      (p₂ ν + eps ν * (1 - lam ν)) / (1 - (p₃ ν - eps ν)) := by
    rw [one_sub_div h1p3_pos.ne']
    congr 1
    linarith
  have h_ν₂_coe : (ν₂ ν : Measure Θ) =
      ENNReal.ofReal (p₁ ν + eps ν * lam ν) • (condProba hA₁ ν : Measure Θ) +
      ENNReal.ofReal (p₂ ν + eps ν * (1 - lam ν)) • (condProba hA₂ ν : Measure Θ) +
      ENNReal.ofReal (p₃ ν - eps ν) • (condProba hA₃ ν : Measure Θ) := by
    dsimp only [ν₂]
    rw [twoWayProba_of_mem_Icc h1p3_pos.le h1p3_le1, twoWayProba_of_mem_Icc hq2_0 hq2_1, h_rem2,
      sub_sub_cancel, smul_add, smul_smul, smul_smul,
      ← ENNReal.ofReal_mul h1p3_pos.le, ← ENNReal.ofReal_mul h1p3_pos.le,
      mul_div_cancel₀ _ h1p3_pos.ne', mul_div_cancel₀ _ h1p3_pos.ne']
  have hdecomp : ENNReal.ofReal (1 / 2 : ℝ) • (ν₁ ν : Measure Θ) +
      ENNReal.ofReal (1 - (1 / 2 : ℝ)) • (ν₂ ν : Measure Θ) = (ν : Measure Θ) := by
    have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [hhalf, h_ν₁_coe, h_ν₂_coe]
    ext B hB
    rw [partition_condProba_decomp hA₁ hA₂ hA₃ hd12 hd123 huniv ν]
    simp only [add_apply, smul_apply, smul_eq_mul, mul_add]
    have h_grp : ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (p₁ ν - eps ν * lam ν) *
          (condProba hA₁ ν : Measure Θ) B) +
        ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (p₂ ν - eps ν * (1 - lam ν)) *
          (condProba hA₂ ν : Measure Θ) B) +
        ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (p₃ ν + eps ν) *
          (condProba hA₃ ν : Measure Θ) B) +
        (ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (p₁ ν + eps ν * lam ν) *
          (condProba hA₁ ν : Measure Θ) B) +
        ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (p₂ ν + eps ν * (1 - lam ν)) *
          (condProba hA₂ ν : Measure Θ) B) +
        ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (p₃ ν - eps ν) *
          (condProba hA₃ ν : Measure Θ) B)) =
        ENNReal.ofReal (1 / 2) * ((ENNReal.ofReal (p₁ ν - eps ν * lam ν) +
          ENNReal.ofReal (p₁ ν + eps ν * lam ν)) * (condProba hA₁ ν : Measure Θ) B) +
        ENNReal.ofReal (1 / 2) * ((ENNReal.ofReal (p₂ ν - eps ν * (1 - lam ν)) +
          ENNReal.ofReal (p₂ ν + eps ν * (1 - lam ν))) * (condProba hA₂ ν : Measure Θ) B) +
        ENNReal.ofReal (1 / 2) * ((ENNReal.ofReal (p₃ ν + eps ν) +
          ENNReal.ofReal (p₃ ν - eps ν)) * (condProba hA₃ ν : Measure Θ) B) := by ring
    rw [h_grp]
    rw [← ENNReal.ofReal_add (by linarith) (by nlinarith),
      ← ENNReal.ofReal_add (by linarith) (by nlinarith),
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    have s1 : (p₁ ν - eps ν * lam ν) + (p₁ ν + eps ν * lam ν) = 2 * p₁ ν := by ring
    have s2 : (p₂ ν - eps ν * (1 - lam ν)) + (p₂ ν + eps ν * (1 - lam ν)) = 2 * p₂ ν := by ring
    have s3 : (p₃ ν + eps ν) + (p₃ ν - eps ν) = 2 * p₃ ν := by ring
    rw [s1, s2, s3, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    have c1 : (1 / 2 : ℝ) * (2 * p₁ ν) = p₁ ν := by ring
    have c2 : (1 / 2 : ℝ) * (2 * p₂ ν) = p₂ ν := by ring
    have c3 : (1 / 2 : ℝ) * (2 * p₃ ν) = p₃ ν := by ring
    rw [c1, c2, c3]
  obtain ⟨C, hC⟩ := hbdd
  have h_int_f : ∀ μ : ProbabilityMeasure Θ, Integrable f (μ : Measure Θ) := fun μ ↦
    Integrable.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hC θ)
  have hm_eq_sum := partition_posteriorMean_sum hf ⟨C, hC⟩ hA₁ hA₂ hA₃ hd12 hd123 huniv ν
  have hlam_id : lam ν * m₁ ν + (1 - lam ν) * m₂ ν = m₃ ν := by
    dsimp only [lam]
    rw [one_sub_div hm21_pos.ne', div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_eq_iff hm21_pos.ne']
    ring
  have hm_ν₁ : posteriorMean f (ν₁ ν) = posteriorMean f ν := by
    change ∫ θ, f θ ∂(ν₁ ν : Measure Θ) = posteriorMean f ν
    rw [h_ν₁_coe,
      integral_add_measure
        (((h_int_f _).smul_measure ENNReal.ofReal_ne_top).add_measure
          ((h_int_f _).smul_measure ENNReal.ofReal_ne_top))
        ((h_int_f _).smul_measure ENNReal.ofReal_ne_top),
      integral_add_measure
        ((h_int_f _).smul_measure ENNReal.ofReal_ne_top)
        ((h_int_f _).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by linarith)]
    change (p₁ ν - eps ν * lam ν) * m₁ ν + (p₂ ν - eps ν * (1 - lam ν)) * m₂ ν +
      (p₃ ν + eps ν) * m₃ ν = posteriorMean f ν
    rw [← hm_eq_sum]
    calc (p₁ ν - eps ν * lam ν) * m₁ ν + (p₂ ν - eps ν * (1 - lam ν)) * m₂ ν +
          (p₃ ν + eps ν) * m₃ ν
        = p₁ ν * m₁ ν + p₂ ν * m₂ ν + p₃ ν * m₃ ν +
            eps ν * (m₃ ν - (lam ν * m₁ ν + (1 - lam ν) * m₂ ν)) := by ring
      _ = p₁ ν * m₁ ν + p₂ ν * m₂ ν + p₃ ν * m₃ ν := by rw [hlam_id, sub_self, mul_zero, add_zero]
  have hm_ν₂ : posteriorMean f (ν₂ ν) = posteriorMean f ν := by
    change ∫ θ, f θ ∂(ν₂ ν : Measure Θ) = posteriorMean f ν
    rw [h_ν₂_coe,
      integral_add_measure
        (((h_int_f _).smul_measure ENNReal.ofReal_ne_top).add_measure
          ((h_int_f _).smul_measure ENNReal.ofReal_ne_top))
        ((h_int_f _).smul_measure ENNReal.ofReal_ne_top),
      integral_add_measure
        ((h_int_f _).smul_measure ENNReal.ofReal_ne_top)
        ((h_int_f _).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (by nlinarith), ENNReal.toReal_ofReal (by nlinarith),
      ENNReal.toReal_ofReal (by linarith)]
    change (p₁ ν + eps ν * lam ν) * m₁ ν + (p₂ ν + eps ν * (1 - lam ν)) * m₂ ν +
      (p₃ ν - eps ν) * m₃ ν = posteriorMean f ν
    rw [← hm_eq_sum]
    calc (p₁ ν + eps ν * lam ν) * m₁ ν + (p₂ ν + eps ν * (1 - lam ν)) * m₂ ν +
          (p₃ ν - eps ν) * m₃ ν
        = p₁ ν * m₁ ν + p₂ ν * m₂ ν + p₃ ν * m₃ ν -
            eps ν * (m₃ ν - (lam ν * m₁ ν + (1 - lam ν) * m₂ ν)) := by ring
      _ = p₁ ν * m₁ ν + p₂ ν * m₂ ν + p₃ ν * m₃ ν := by rw [hlam_id, sub_self, mul_zero, sub_zero]
  have hne12 : ν₁ ν ≠ ν₂ ν := by
    intro heq
    have h_eval := congrArg (fun μ : ProbabilityMeasure Θ ↦ ((μ : Measure Θ) A₃).toReal) heq
    rw [h_ν₁_coe, h_ν₂_coe] at h_eval
    simp only [add_apply, smul_apply, smul_eq_mul] at h_eval
    rw [condProba_apply_of_pos hA₁ hpos1 hA₃, condProba_apply_of_pos hA₂ hpos2 hA₃,
      condProba_apply_of_pos hA₃ hpos3 hA₃,
      (hd123.mono_left Set.subset_union_left).symm.inter_eq,
      (hd123.mono_left Set.subset_union_right).symm.inter_eq,
      Set.inter_self, ENNReal.inv_mul_cancel hpos3.ne' (measure_ne_top _ _),
      measure_empty] at h_eval
    simp only [mul_zero, mul_one, zero_add,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ p₃ ν + eps ν),
      ENNReal.toReal_ofReal (by linarith : 0 ≤ p₃ ν - eps ν)] at h_eval
    linarith
  exact ⟨by norm_num, by norm_num, hdecomp, hm_ν₁, hm_ν₂, hne12⟩

/-! ### Rational threshold dichotomy for non-Dirac probability measures -/

private lemma exists_rat_split_of_not_dirac {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    {μ : ProbabilityMeasure Θ} (h_not_dirac : ∀ θ₀ : Θ, (μ : Measure Θ) ≠ Measure.dirac θ₀) :
    ∃ r : ℚ, 0 < (μ : Measure Θ) (embeddingReal Θ ⁻¹' Set.Iic (r : ℝ)) ∧
      0 < (μ : Measure Θ) (embeddingReal Θ ⁻¹' Set.Ioi (r : ℝ)) := by
  by_contra h_none
  push Not at h_none
  let emb := embeddingReal Θ
  have hemb := measurableEmbedding_embeddingReal Θ
  have hdich : ∀ r : ℚ,
      (μ : Measure Θ) (emb ⁻¹' Set.Iic (r : ℝ)) = 0 ∨
        (μ : Measure Θ) (emb ⁻¹' Set.Ioi (r : ℝ)) = 0 := by
    intro r
    by_cases h1 : 0 < (μ : Measure Θ) (emb ⁻¹' Set.Iic (r : ℝ))
    · exact Or.inr (le_antisymm (h_none r h1) bot_le)
    · exact Or.inl (le_antisymm (not_lt.mp h1) bot_le)
  let L : Set ℚ := {r : ℚ | (μ : Measure Θ) (emb ⁻¹' Set.Iic (r : ℝ)) = 0}
  let S : Set ℝ := (↑) '' L
  have hS_ne : S.Nonempty := by
    have h_iInter_empty : (⋂ n : ℕ, emb ⁻¹' Set.Iic (-((n : ℚ) : ℝ))) = ∅ := by
      ext θ
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iic, Rat.cast_natCast,
        Set.mem_empty_iff_false, iff_false, not_forall, not_le]
      obtain ⟨n, hn⟩ := exists_nat_gt (-emb θ)
      exact ⟨n, by linarith⟩
    have h_tend : Tendsto (fun n : ℕ ↦ (μ : Measure Θ) (emb ⁻¹' Set.Iic (-((n : ℚ) : ℝ))))
        atTop (𝓝 0) := by
      have h0 : (μ : Measure Θ) (⋂ n : ℕ, emb ⁻¹' Set.Iic (-((n : ℚ) : ℝ))) = 0 := by
        rw [h_iInter_empty, measure_empty]
      rw [← h0]
      refine tendsto_measure_iInter_atTop
        (fun n ↦ (measurableSet_Iic.preimage hemb.measurable).nullMeasurableSet)
        (fun i j hij θ hθ ↦ ?_) ⟨0, measure_ne_top _ _⟩
      simp only [Set.mem_preimage, Set.mem_Iic, Rat.cast_natCast] at hθ ⊢
      have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
      linarith
    obtain ⟨n, hn⟩ := ((tendsto_order.mp h_tend).2 1 zero_lt_one).exists
    rcases hdich (-(n : ℚ)) with h0 | h0
    · exact ⟨-((n : ℚ) : ℝ), -(n : ℚ), h0, Rat.cast_neg _⟩
    · exfalso
      rw [Rat.cast_neg] at h0
      have h_univ : (μ : Measure Θ) (emb ⁻¹' Set.Iic (-((n : ℚ) : ℝ))) +
          (μ : Measure Θ) (emb ⁻¹' Set.Ioi (-((n : ℚ) : ℝ))) = 1 := by
        have h_compl : (emb ⁻¹' Set.Iic (-((n : ℚ) : ℝ)))ᶜ =
            emb ⁻¹' Set.Ioi (-((n : ℚ) : ℝ)) := by
          ext θ; simp
        rw [← h_compl, measure_add_measure_compl (measurableSet_Iic.preimage hemb.measurable),
          measure_univ]
      rw [h0, add_zero] at h_univ
      exact hn.ne h_univ
  have hS_bdd : BddAbove S := by
    have h_iUnion_univ : (⋃ n : ℕ, emb ⁻¹' Set.Iic ((n : ℚ) : ℝ)) = Set.univ := by
      ext θ
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_Iic, Rat.cast_natCast, Set.mem_univ,
        iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (emb θ)
      exact ⟨n, hn.le⟩
    have h_tend : Tendsto (fun n : ℕ ↦ (μ : Measure Θ) (emb ⁻¹' Set.Iic ((n : ℚ) : ℝ)))
        atTop (𝓝 1) := by
      have h1 : (μ : Measure Θ) (⋃ n : ℕ, emb ⁻¹' Set.Iic ((n : ℚ) : ℝ)) = 1 := by
        rw [h_iUnion_univ, measure_univ]
      rw [← h1]
      refine tendsto_measure_iUnion_atTop fun i j hij θ hθ ↦ ?_
      simp only [Set.mem_preimage, Set.mem_Iic, Rat.cast_natCast] at hθ ⊢
      have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
      linarith
    obtain ⟨N, hN⟩ := ((tendsto_order.mp h_tend).1 0 zero_lt_one).exists
    refine ⟨(N : ℝ), ?_⟩
    rintro _ ⟨r, hrL, rfl⟩
    by_contra h_gt
    push Not at h_gt
    have h_sub : emb ⁻¹' Set.Iic ((N : ℚ) : ℝ) ⊆ emb ⁻¹' Set.Iic (r : ℝ) := by
      intro θ hθ
      simp only [Set.mem_preimage, Set.mem_Iic, Rat.cast_natCast] at hθ ⊢
      linarith
    exact hN.ne' (measure_mono_null h_sub hrL)
  let x₀ : ℝ := sSup S
  have h_compl_zero : (μ : Measure Θ) (emb ⁻¹' {x₀}ᶜ) = 0 := by
    have h_cov : emb ⁻¹' {x₀}ᶜ ⊆
        (⋃ r : {r : ℚ // (r : ℝ) < x₀}, emb ⁻¹' Set.Iic (r.val : ℝ)) ∪
        (⋃ r : {r : ℚ // x₀ < (r : ℝ)}, emb ⁻¹' Set.Ioi (r.val : ℝ)) := by
      intro θ hθ
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff] at hθ
      rcases lt_or_gt_of_ne hθ with hlt | hgt
      · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
        exact Or.inl (Set.mem_iUnion.mpr ⟨⟨r, hr2⟩, hr1.le⟩)
      · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hgt
        exact Or.inr (Set.mem_iUnion.mpr ⟨⟨r, hr1⟩, hr2⟩)
    refine measure_mono_null h_cov (measure_union_null (measure_iUnion_null fun r ↦ ?_)
      (measure_iUnion_null fun r ↦ ?_))
    · obtain ⟨_, ⟨r', hr'L, rfl⟩, hrr'⟩ := exists_lt_of_lt_csSup hS_ne r.2
      have h_sub : emb ⁻¹' Set.Iic (r.val : ℝ) ⊆ emb ⁻¹' Set.Iic (r' : ℝ) :=
        fun θ hθ ↦ le_trans hθ hrr'.le
      exact measure_mono_null h_sub hr'L
    · have h_not_L : r.val ∉ L := fun hrL ↦
        not_lt.mpr (le_csSup hS_bdd ⟨r.val, hrL, rfl⟩) r.2
      rcases hdich r.val with h0 | h0
      · exact False.elim (h_not_L h0)
      · exact h0
  have h_sing_one : (μ : Measure Θ) (emb ⁻¹' {x₀}) = 1 := by
    have h_compl : (emb ⁻¹' {x₀})ᶜ = emb ⁻¹' {x₀}ᶜ := rfl
    have h1 := prob_compl_eq_one_sub (μ := (μ : Measure Θ))
      ((measurableSet_singleton x₀).preimage hemb.measurable)
    rw [h_compl, h_compl_zero] at h1
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp h1.symm)
  have h_ne_empty : (emb ⁻¹' {x₀}).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty, measure_empty] at h_sing_one
    exact zero_ne_one h_sing_one
  obtain ⟨θ₀, hθ₀⟩ := h_ne_empty
  have h_pre_eq : emb ⁻¹' {x₀} = {θ₀} := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hθ₀ ⊢
    exact ⟨fun h ↦ hemb.injective (h.trans hθ₀.symm), fun h ↦ h ▸ hθ₀⟩
  apply h_not_dirac θ₀
  ext B hB
  rw [Measure.dirac_apply' _ hB]
  have hθ₀_compl : (μ : Measure Θ) {θ₀}ᶜ = 0 := by
    have h1 := prob_compl_eq_one_sub (μ := (μ : Measure Θ)) (measurableSet_singleton θ₀)
    rw [show (μ : Measure Θ) {θ₀} = 1 by rwa [← h_pre_eq], tsub_self] at h1
    exact h1
  by_cases hθB : θ₀ ∈ B
  · rw [Set.indicator_of_mem hθB, Pi.one_apply]
    have hBc0 : (μ : Measure Θ) Bᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hθB)) hθ₀_compl
    have h1 := prob_compl_eq_one_sub (μ := (μ : Measure Θ)) hB
    rw [hBc0] at h1
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp h1.symm)
  · rw [Set.indicator_of_notMem hθB]
    exact measure_mono_null (Set.subset_compl_singleton_iff.mpr hθB) hθ₀_compl

/-! ### Countable rational cover and Proposition 3 item `(1)` -/

private structure MeasPartition (Θ : Type*) [MeasurableSpace Θ] where
  A₁ : Set Θ
  A₂ : Set Θ
  A₃ : Set Θ
  hA₁ : MeasurableSet A₁
  hA₂ : MeasurableSet A₂
  hA₃ : MeasurableSet A₃
  hd12 : Disjoint A₁ A₂
  hd123 : Disjoint (A₁ ∪ A₂) A₃
  huniv : A₁ ∪ A₂ ∪ A₃ = Set.univ

private def swap12Partition {Θ : Type*} [MeasurableSpace Θ] (P : MeasPartition Θ) :
    MeasPartition Θ where
  A₁ := P.A₂
  A₂ := P.A₁
  A₃ := P.A₃
  hA₁ := P.hA₂
  hA₂ := P.hA₁
  hA₃ := P.hA₃
  hd12 := P.hd12.symm
  hd123 := by simpa only [Set.union_comm] using P.hd123
  huniv := by rw [Set.union_comm P.A₂ P.A₁]; exact P.huniv

private def cycle23Partition {Θ : Type*} [MeasurableSpace Θ] (P : MeasPartition Θ) :
    MeasPartition Θ where
  A₁ := P.A₁
  A₂ := P.A₃
  A₃ := P.A₂
  hA₁ := P.hA₁
  hA₂ := P.hA₃
  hA₃ := P.hA₂
  hd12 := P.hd123.mono_left Set.subset_union_left
  hd123 := by
    rw [Set.disjoint_left]
    intro x hx hx2
    rcases hx with hx1 | hx3
    · exact Set.disjoint_left.mp P.hd12 hx1 hx2
    · exact Set.disjoint_right.mp P.hd123 hx3 (Or.inr hx2)
  huniv := by
    ext x
    have hx := Set.ext_iff.mp P.huniv x
    simp only [Set.mem_union, Set.mem_univ, iff_true] at hx ⊢
    tauto

private def twoSetPartition {Θ : Type*} [MeasurableSpace Θ] {A : Set Θ} (hA : MeasurableSet A) :
    MeasPartition Θ where
  A₁ := A
  A₂ := Aᶜ
  A₃ := ∅
  hA₁ := hA
  hA₂ := hA.compl
  hA₃ := MeasurableSet.empty
  hd12 := disjoint_compl_right
  hd123 := disjoint_empty _
  huniv := by simp

private def threeSetPartition {Θ : Type*} [MeasurableSpace Θ] {B₁ B₂ : Set Θ}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) (hd : Disjoint B₁ B₂) :
    MeasPartition Θ where
  A₁ := B₁
  A₂ := B₂
  A₃ := (B₁ ∪ B₂)ᶜ
  hA₁ := hB₁
  hA₂ := hB₂
  hA₃ := (hB₁.union hB₂).compl
  hd12 := hd
  hd123 := disjoint_compl_right
  huniv := Set.union_compl_self (B₁ ∪ B₂)

private def partitionBadSet {Θ : Type*} [MeasurableSpace Θ]
    (f : Θ → ℝ) (P : MeasPartition Θ) : Set (ProbabilityMeasure Θ) :=
  {ν | 0 < (ν : Measure Θ) P.A₁ ∧ 0 < (ν : Measure Θ) P.A₂ ∧
    posteriorMean f (condProba P.hA₁ ν) = posteriorMean f (condProba P.hA₂ ν)} ∪
  {ν | 0 < (ν : Measure Θ) P.A₁ ∧ 0 < (ν : Measure Θ) P.A₂ ∧ 0 < (ν : Measure Θ) P.A₃ ∧
    posteriorMean f (condProba P.hA₁ ν) < posteriorMean f (condProba P.hA₃ ν) ∧
    posteriorMean f (condProba P.hA₃ ν) < posteriorMean f (condProba P.hA₂ ν)}

private lemma null_partitionBadSet {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    {f : Θ → ℝ} (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C)
    {κ_bar : ProbabilityMeasure ℝ}
    {γ : ProbabilityMeasure (ProbabilityMeasure Θ)}
    (hγ_front : γ ∈ frontier (posteriorMeanPermissibleSet f hf hbdd κ_bar))
    (P : MeasPartition Θ) :
    (γ : Measure (ProbabilityMeasure Θ)) (partitionBadSet f P) = 0 :=
  measure_union_null
    (null_of_partition_equal_mean hf hbdd hγ_front P.hA₁ P.hA₂ P.hA₃ P.hd12 P.hd123 P.huniv)
    (null_of_partition_strict_btwn hf hbdd hγ_front P.hA₁ P.hA₂ P.hA₃ P.hd12 P.hd123 P.huniv)

/-- **Proposition 3 (`\label{prp:expectation}`, Item `(1)`, Unconditional Necessity)**:
for any standard Borel parameter space `Θ`, any bounded measurable statistic `f : Θ → ℝ`, and any
belief distribution `γ ∈ frontier (posteriorMeanPermissibleSet f hf hbdd κ_bar)`, `γ`-almost every
posterior belief `ν` is supported on at most two `f`-levels (`IsTwoPointStatisticBelief f ν`),
matching `pcs.tex`, lines 521–524 & Appendix A.2, lines 783–793 without external lift oracles. -/
theorem ae_isTwoPointStatisticBelief_of_mem_frontier_posteriorMeanPermissibleSet
    {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    {f : Θ → ℝ} (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C)
    {κ_bar : ProbabilityMeasure ℝ}
    {γ : ProbabilityMeasure (ProbabilityMeasure Θ)}
    (hγ_front : γ ∈ frontier (posteriorMeanPermissibleSet f hf hbdd κ_bar)) :
    ∀ᵐ ν ∂(γ : Measure (ProbabilityMeasure Θ)), IsTwoPointStatisticBelief f ν := by
  rw [ae_iff]
  let emb := embeddingReal Θ
  have hemb := measurableEmbedding_embeddingReal Θ
  let P_single : ℚ → MeasPartition Θ := fun r ↦
    twoSetPartition ((measurableSet_Iic : MeasurableSet (Set.Iic (r : ℝ))).preimage hemb.measurable)
  let P_three : ℚ × ℚ → MeasPartition Θ := fun p ↦
    if hp : p.1 < p.2 then
      threeSetPartition ((measurableSet_Iic : MeasurableSet (Set.Iic (p.1 : ℝ))).preimage hf)
        ((measurableSet_Ioi : MeasurableSet (Set.Ioi (p.2 : ℝ))).preimage hf)
        (Set.disjoint_left.mpr fun θ h1 h2 ↦
          not_lt.mpr (le_trans h1 (by exact_mod_cast hp.le)) h2)
    else twoSetPartition MeasurableSet.empty
  let P_splitL : ℚ × ℚ × ℚ → MeasPartition Θ := fun t ↦
    let ⟨q₁, _, r⟩ := t
    threeSetPartition
      (((measurableSet_Iic : MeasurableSet (Set.Iic (q₁ : ℝ))).preimage hf).inter
        ((measurableSet_Iic : MeasurableSet (Set.Iic (r : ℝ))).preimage hemb.measurable))
      (((measurableSet_Iic : MeasurableSet (Set.Iic (q₁ : ℝ))).preimage hf).inter
        ((measurableSet_Ioi : MeasurableSet (Set.Ioi (r : ℝ))).preimage hemb.measurable))
      (Set.disjoint_left.mpr fun θ h1 h2 ↦ not_lt.mpr h1.2 h2.2)
  let P_splitR : ℚ × ℚ × ℚ → MeasPartition Θ := fun t ↦
    let ⟨_, q₂, r⟩ := t
    threeSetPartition
      (((measurableSet_Ioi : MeasurableSet (Set.Ioi (q₂ : ℝ))).preimage hf).inter
        ((measurableSet_Iic : MeasurableSet (Set.Iic (r : ℝ))).preimage hemb.measurable))
      (((measurableSet_Ioi : MeasurableSet (Set.Ioi (q₂ : ℝ))).preimage hf).inter
        ((measurableSet_Ioi : MeasurableSet (Set.Ioi (r : ℝ))).preimage hemb.measurable))
      (Set.disjoint_left.mpr fun θ h1 h2 ↦ not_lt.mpr h1.2 h2.2)
  let fam : ℚ ⊕ (ℚ × ℚ) ⊕ (ℚ × ℚ × ℚ) ⊕ (ℚ × ℚ × ℚ) → Set (ProbabilityMeasure Θ)
    | Sum.inl r => partitionBadSet f (P_single r)
    | Sum.inr (Sum.inl p) => partitionBadSet f (P_three p)
    | Sum.inr (Sum.inr (Sum.inl t)) =>
        partitionBadSet f (P_splitL t) ∪
          partitionBadSet f (cycle23Partition (P_splitL t)) ∪
          partitionBadSet f (cycle23Partition (swap12Partition (P_splitL t)))
    | Sum.inr (Sum.inr (Sum.inr t)) =>
        partitionBadSet f (P_splitR t) ∪
          partitionBadSet f (swap12Partition (cycle23Partition (P_splitR t))) ∪
          partitionBadSet f (swap12Partition (cycle23Partition (swap12Partition (P_splitR t))))
  have h_fam_null : ∀ idx, (γ : Measure (ProbabilityMeasure Θ)) (fam idx) = 0 := by
    rintro (r | p | t | t)
    · exact null_partitionBadSet hf hbdd hγ_front _
    · exact null_partitionBadSet hf hbdd hγ_front _
    · exact measure_union_null
        (measure_union_null (null_partitionBadSet hf hbdd hγ_front _)
          (null_partitionBadSet hf hbdd hγ_front _))
        (null_partitionBadSet hf hbdd hγ_front _)
    · exact measure_union_null
        (measure_union_null (null_partitionBadSet hf hbdd hγ_front _)
          (null_partitionBadSet hf hbdd hγ_front _))
        (null_partitionBadSet hf hbdd hγ_front _)
  refine measure_mono_null (fun ν hν_not ↦ ?_) (measure_iUnion_null h_fam_null)
  have h_not_dirac : ∀ θ₀ : Θ, (ν : Measure Θ) ≠ Measure.dirac θ₀ :=
    fun θ₀ h_eq ↦ hν_not (Or.inl ⟨θ₀, h_eq⟩)
  let y₀ : ℝ := posteriorMean f ν
  by_cases h_const_f : (ν : Measure Θ) {θ | f θ ≠ y₀} = 0
  · obtain ⟨r, hr1, hr2⟩ := exists_rat_split_of_not_dirac h_not_dirac
    have h_compl : (P_single r).A₂ = emb ⁻¹' Set.Ioi (r : ℝ) := by
      ext θ; simp [P_single, twoSetPartition, emb]
    refine Set.mem_iUnion.mpr ⟨Sum.inl r, Or.inl ⟨hr1, h_compl ▸ hr2, ?_⟩⟩
    have hae : ∀ᵐ θ ∂(ν : Measure Θ), f θ = y₀ := ae_iff.mpr h_const_f
    rw [posteriorMean_condProba_eq_of_ae_eq hf hbdd (P_single r).hA₁ hr1 hae,
      posteriorMean_condProba_eq_of_ae_eq hf hbdd (P_single r).hA₂ (h_compl ▸ hr2) hae]
  · obtain ⟨C, hC⟩ := hbdd
    have h_int_sub : Integrable (fun θ ↦ f θ - y₀) (ν : Measure Θ) :=
      (Integrable.of_bound hf.aestronglyMeasurable C
        (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hC θ)).sub (integrable_const y₀)
    have h_int_zero : ∫ θ, (f θ - y₀) ∂(ν : Measure Θ) = 0 := by
      rw [integral_sub
        (Integrable.of_bound hf.aestronglyMeasurable C
          (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hC θ))
        (integrable_const y₀), integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      exact sub_self y₀
    have h_pos_lt : 0 < (ν : Measure Θ) {θ | f θ < y₀} := by
      by_contra h_le
      have h0 : (ν : Measure Θ) {θ | f θ < y₀} = 0 := le_antisymm (not_lt.mp h_le) bot_le
      have h_ae_ge : ∀ᵐ θ ∂(ν : Measure Θ), ¬(f θ < y₀) :=
        ae_iff.mpr (by simpa only [not_not] using h0)
      have h_nonneg : 0 ≤ᵐ[(ν : Measure Θ)] fun θ ↦ f θ - y₀ := by
        filter_upwards [h_ae_ge] with θ hθ
        exact sub_nonneg.mpr (not_lt.mp hθ)
      have h_ae0 := (integral_eq_zero_iff_of_nonneg_ae h_nonneg h_int_sub).mp h_int_zero
      apply h_const_f
      refine measure_mono_null (s := {θ | f θ ≠ y₀}) (t := {θ | f θ - y₀ ≠ 0})
        (fun θ hθ h_eq ↦ hθ (sub_eq_zero.mp h_eq)) (ae_iff.mp h_ae0)
    have h_pos_gt : 0 < (ν : Measure Θ) {θ | y₀ < f θ} := by
      by_contra h_le
      have h0 : (ν : Measure Θ) {θ | y₀ < f θ} = 0 := le_antisymm (not_lt.mp h_le) bot_le
      have h_ae_le : ∀ᵐ θ ∂(ν : Measure Θ), ¬(y₀ < f θ) :=
        ae_iff.mpr (by simpa only [not_not] using h0)
      have h_nonpos : 0 ≤ᵐ[(ν : Measure Θ)] fun θ ↦ y₀ - f θ := by
        filter_upwards [h_ae_le] with θ hθ
        exact sub_nonneg.mpr (not_lt.mp hθ)
      have h_int_sub' : Integrable (fun θ ↦ y₀ - f θ) (ν : Measure Θ) :=
        (integrable_const y₀).sub
          (Integrable.of_bound hf.aestronglyMeasurable C
            (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hC θ))
      have h_int_zero' : ∫ θ, (y₀ - f θ) ∂(ν : Measure Θ) = 0 := by
        rw [show (fun θ ↦ y₀ - f θ) = fun θ ↦ -(f θ - y₀) by ext θ; ring,
          integral_neg, h_int_zero, neg_zero]
      have h_ae0 := (integral_eq_zero_iff_of_nonneg_ae h_nonpos h_int_sub').mp h_int_zero'
      apply h_const_f
      refine measure_mono_null (s := {θ | f θ ≠ y₀}) (t := {θ | y₀ - f θ ≠ 0})
        (fun θ hθ h_eq ↦ hθ (sub_eq_zero.mp h_eq).symm) (ae_iff.mp h_ae0)
    have h_ex_q₁ : ∃ q₁ : ℚ, (q₁ : ℝ) < y₀ ∧ 0 < (ν : Measure Θ) (f ⁻¹' Set.Iic (q₁ : ℝ)) := by
      by_contra h_none1
      push Not at h_none1
      have h_sub1 : {θ | f θ < y₀} ⊆
          ⋃ q₁ : {q₁ : ℚ // (q₁ : ℝ) < y₀}, f ⁻¹' Set.Iic (q₁.val : ℝ) := by
        intro θ (hθ : f θ < y₀)
        obtain ⟨q₁, hq1, hq2⟩ := exists_rat_btwn hθ
        exact Set.mem_iUnion.mpr ⟨⟨q₁, hq2⟩, hq1.le⟩
      exact h_pos_lt.ne' (measure_mono_null h_sub1 (measure_iUnion_null fun q₁ ↦
        le_antisymm (h_none1 q₁.val q₁.2) bot_le))
    have h_ex_q₂ : ∃ q₂ : ℚ, y₀ < (q₂ : ℝ) ∧ 0 < (ν : Measure Θ) (f ⁻¹' Set.Ioi (q₂ : ℝ)) := by
      by_contra h_none2
      push Not at h_none2
      have h_sub2 : {θ | y₀ < f θ} ⊆
          ⋃ q₂ : {q₂ : ℚ // y₀ < (q₂ : ℝ)}, f ⁻¹' Set.Ioi (q₂.val : ℝ) := by
        intro θ (hθ : y₀ < f θ)
        obtain ⟨q₂, hq1, hq2⟩ := exists_rat_btwn hθ
        exact Set.mem_iUnion.mpr ⟨⟨q₂, hq1⟩, hq2⟩
      exact h_pos_gt.ne' (measure_mono_null h_sub2 (measure_iUnion_null fun q₂ ↦
        le_antisymm (h_none2 q₂.val q₂.2) bot_le))
    obtain ⟨q₁, hq₁_lt, hpos_B₁⟩ := h_ex_q₁
    obtain ⟨q₂, hq₂_gt, hpos_B₂⟩ := h_ex_q₂
    have hq12 : q₁ < q₂ := by exact_mod_cast hq₁_lt.trans hq₂_gt
    let P3 := P_three (q₁, q₂)
    have hP3_eq : P3 = threeSetPartition
        ((measurableSet_Iic : MeasurableSet (Set.Iic (q₁ : ℝ))).preimage hf)
        ((measurableSet_Ioi : MeasurableSet (Set.Ioi (q₂ : ℝ))).preimage hf)
        (Set.disjoint_left.mpr fun θ h1 h2 ↦
          not_lt.mpr (le_trans h1 (by exact_mod_cast hq12.le)) h2) := by
      dsimp only [P3, P_three]
      split_ifs
      rfl
    have hpos_P3_1 : 0 < (ν : Measure Θ) P3.A₁ := by rwa [hP3_eq]
    have hpos_P3_2 : 0 < (ν : Measure Θ) P3.A₂ := by rwa [hP3_eq]
    have hm_P3_1 : posteriorMean f (condProba P3.hA₁ ν) ≤ (q₁ : ℝ) := by
      refine posteriorMean_condProba_le_of_forall_le hf ⟨C, hC⟩ P3.hA₁ hpos_P3_1 fun θ hθ ↦ ?_
      rw [hP3_eq] at hθ
      exact hθ
    have hm_P3_2 : (q₂ : ℝ) < posteriorMean f (condProba P3.hA₂ ν) := by
      refine lt_posteriorMean_condProba_of_forall_lt hf ⟨C, hC⟩ P3.hA₂ hpos_P3_2 fun θ hθ ↦ ?_
      rw [hP3_eq] at hθ
      exact hθ
    by_cases hpos_P3_3 : 0 < (ν : Measure Θ) P3.A₃
    · refine Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inl (q₁, q₂)),
        Or.inr ⟨hpos_P3_1, hpos_P3_2, hpos_P3_3, ?_, ?_⟩⟩
      · refine lt_of_le_of_lt hm_P3_1
          (lt_posteriorMean_condProba_of_forall_lt hf ⟨C, hC⟩ P3.hA₃ hpos_P3_3 fun θ hθ ↦ ?_)
        rw [hP3_eq] at hθ
        simp only [threeSetPartition, Set.mem_compl_iff, Set.mem_union, Set.mem_preimage,
          Set.mem_Iic, Set.mem_Ioi, not_or, not_le] at hθ
        exact hθ.1
      · refine lt_of_le_of_lt
          (posteriorMean_condProba_le_of_forall_le hf ⟨C, hC⟩ P3.hA₃ hpos_P3_3 fun θ hθ ↦ ?_)
          hm_P3_2
        rw [hP3_eq] at hθ
        simp only [threeSetPartition, Set.mem_compl_iff, Set.mem_union, Set.mem_preimage,
          Set.mem_Iic, Set.mem_Ioi, not_or, not_lt] at hθ
        exact hθ.2
    · have h_P3_3_zero : (ν : Measure Θ) P3.A₃ = 0 :=
        le_antisymm (not_lt.mp hpos_P3_3) bot_le
      by_cases h_dirac1 : ∃ θ₁ : Θ, (condProba P3.hA₁ ν : Measure Θ) = Measure.dirac θ₁
      · by_cases h_dirac2 : ∃ θ₂ : Θ, (condProba P3.hA₂ ν : Measure Θ) = Measure.dirac θ₂
        · exfalso
          apply hν_not
          obtain ⟨θ₁, hθ₁⟩ := h_dirac1
          obtain ⟨θ₂, hθ₂⟩ := h_dirac2
          have hθ₁_mem : θ₁ ∈ P3.A₁ := by
            by_contra hnot
            have h0 : (condProba P3.hA₁ ν : Measure Θ) P3.A₁ᶜ = 0 := by
              rw [condProba_apply_of_pos P3.hA₁ hpos_P3_1 P3.hA₁.compl, Set.compl_inter_self,
                measure_empty, mul_zero]
            rw [hθ₁, Measure.dirac_apply' _ P3.hA₁.compl, Set.indicator_of_mem hnot] at h0
            exact one_ne_zero h0
          have hθ₂_mem : θ₂ ∈ P3.A₂ := by
            by_contra hnot
            have h0 : (condProba P3.hA₂ ν : Measure Θ) P3.A₂ᶜ = 0 := by
              rw [condProba_apply_of_pos P3.hA₂ hpos_P3_2 P3.hA₂.compl, Set.compl_inter_self,
                measure_empty, mul_zero]
            rw [hθ₂, Measure.dirac_apply' _ P3.hA₂.compl, Set.indicator_of_mem hnot] at h0
            exact one_ne_zero h0
          have hf12 : f θ₁ ≠ f θ₂ := by
            rw [hP3_eq] at hθ₁_mem hθ₂_mem
            have h1 : f θ₁ ≤ (q₁ : ℝ) := hθ₁_mem
            have h2 : (q₂ : ℝ) < f θ₂ := hθ₂_mem
            have h12 : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq12
            linarith
          let α : ℝ := ((ν : Measure Θ) P3.A₁).toReal
          have hα0 : 0 < α := ENNReal.toReal_pos hpos_P3_1.ne' (measure_ne_top _ _)
          have hsum3 := partition_prob_sum P3.hA₁ P3.hA₂ P3.hA₃ P3.hd12 P3.hd123 P3.huniv ν
          have hp3_0 : ((ν : Measure Θ) P3.A₃).toReal = 0 := by
            rw [h_P3_3_zero, ENNReal.toReal_zero]
          have hα1 : α < 1 := by
            have hp2 : 0 < ((ν : Measure Θ) P3.A₂).toReal :=
              ENNReal.toReal_pos hpos_P3_2.ne' (measure_ne_top _ _)
            linarith
          refine Or.inr ⟨θ₁, θ₂, hf12, α, hα0, hα1, ?_⟩
          rw [partition_condProba_decomp P3.hA₁ P3.hA₂ P3.hA₃ P3.hd12 P3.hd123 P3.huniv ν,
            h_P3_3_zero, ENNReal.toReal_zero, ENNReal.ofReal_zero, zero_smul, add_zero,
            hθ₁, hθ₂, show ((ν : Measure Θ) P3.A₂).toReal = 1 - α by linarith]
        · push Not at h_dirac2
          obtain ⟨r, hrL, hrR⟩ := exists_rat_split_of_not_dirac h_dirac2
          let PR := P_splitR (q₁, q₂, r)
          have hPR1 : PR.A₁ = P3.A₂ ∩ (emb ⁻¹' Set.Iic (r : ℝ)) := by
            dsimp only [PR, P_splitR, threeSetPartition]; rw [hP3_eq]; rfl
          have hPR2 : PR.A₂ = P3.A₂ ∩ (emb ⁻¹' Set.Ioi (r : ℝ)) := by
            dsimp only [PR, P_splitR, threeSetPartition]; rw [hP3_eq]; rfl
          have hpos_PR1 : 0 < (ν : Measure Θ) PR.A₁ := by
            rw [condProba_apply_of_pos P3.hA₂ hpos_P3_2
              (measurableSet_Iic.preimage hemb.measurable), Set.inter_comm] at hrL
            rw [hPR1]
            exact (ENNReal.mul_pos_iff.mp hrL).2
          have hpos_PR2 : 0 < (ν : Measure Θ) PR.A₂ := by
            rw [condProba_apply_of_pos P3.hA₂ hpos_P3_2
              (measurableSet_Ioi.preimage hemb.measurable), Set.inter_comm] at hrR
            rw [hPR2]
            exact (ENNReal.mul_pos_iff.mp hrR).2
          have h_P3_1_sub_PR3 : P3.A₁ ⊆ PR.A₃ := by
            intro θ hθ
            rw [hP3_eq] at hθ
            dsimp only [PR, P_splitR, threeSetPartition]
            simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
              Set.mem_Iic, Set.mem_Ioi, not_or, not_and, not_lt]
            have h12 : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq12
            exact ⟨fun hgt ↦ absurd hgt (not_lt.mpr (le_trans hθ h12.le)),
              fun hgt ↦ absurd hgt (not_lt.mpr (le_trans hθ h12.le))⟩
          have hpos_PR3 : 0 < (ν : Measure Θ) PR.A₃ :=
            lt_of_lt_of_le hpos_P3_1 (measure_mono h_P3_1_sub_PR3)
          have hm_PR3 : posteriorMean f (condProba PR.hA₃ ν) ≤ (q₂ : ℝ) := by
            refine posteriorMean_condProba_le_of_forall_le hf ⟨C, hC⟩ PR.hA₃ hpos_PR3 fun θ hθ ↦ ?_
            dsimp only [PR, P_splitR, threeSetPartition] at hθ
            simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
              Set.mem_Iic, Set.mem_Ioi, not_or, not_and, not_le, not_lt] at hθ
            by_contra hgt
            push Not at hgt
            by_cases hr_le : emb θ ≤ (r : ℝ)
            · exact not_le.mpr (hθ.1 hgt) hr_le
            · exact hr_le (hθ.2 hgt)
          have hm_PR1 : (q₂ : ℝ) < posteriorMean f (condProba PR.hA₁ ν) :=
            lt_posteriorMean_condProba_of_forall_lt hf ⟨C, hC⟩ PR.hA₁ hpos_PR1 fun θ hθ ↦ by
              rw [hPR1, hP3_eq] at hθ; exact hθ.1
          have hm_PR2 : (q₂ : ℝ) < posteriorMean f (condProba PR.hA₂ ν) :=
            lt_posteriorMean_condProba_of_forall_lt hf ⟨C, hC⟩ PR.hA₂ hpos_PR2 fun θ hθ ↦ by
              rw [hPR2, hP3_eq] at hθ; exact hθ.1
          dsimp only [PR, P_splitR] at hpos_PR1 hpos_PR2 hpos_PR3 hm_PR3 hm_PR1 hm_PR2
          rcases lt_trichotomy
              (posteriorMean f (condProba (P_splitR (q₁, q₂, r)).hA₁ ν))
              (posteriorMean f (condProba (P_splitR (q₁, q₂, r)).hA₂ ν)) with hlt | heq | hgt
          · refine Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inr (Sum.inr (q₁, q₂, r))), ?_⟩
            dsimp only [fam]
            simp only [Set.mem_union]
            dsimp only [swap12Partition, cycle23Partition, P_splitR] at hlt ⊢
            refine Or.inr (Or.inr ⟨hpos_PR3, hpos_PR2, hpos_PR1, ?_, ?_⟩)
            · exact lt_of_le_of_lt hm_PR3 hm_PR1
            · exact hlt
          · refine Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inr (Sum.inr (q₁, q₂, r))), ?_⟩
            dsimp only [fam]
            simp only [Set.mem_union]
            dsimp only [swap12Partition, cycle23Partition, P_splitR]
            exact Or.inl (Or.inl (Or.inl ⟨hpos_PR1, hpos_PR2, heq⟩))
          · refine Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inr (Sum.inr (q₁, q₂, r))), ?_⟩
            dsimp only [fam]
            simp only [Set.mem_union]
            dsimp only [swap12Partition, cycle23Partition, P_splitR] at hgt ⊢
            refine Or.inl (Or.inr (Or.inr ⟨hpos_PR3, hpos_PR1, hpos_PR2, ?_, ?_⟩))
            · exact lt_of_le_of_lt hm_PR3 hm_PR2
            · exact hgt
      · push Not at h_dirac1
        obtain ⟨r, hrL, hrR⟩ := exists_rat_split_of_not_dirac h_dirac1
        let PL := P_splitL (q₁, q₂, r)
        have hPL1 : PL.A₁ = P3.A₁ ∩ (emb ⁻¹' Set.Iic (r : ℝ)) := by
          dsimp only [PL, P_splitL, threeSetPartition]; rw [hP3_eq]; rfl
        have hPL2 : PL.A₂ = P3.A₁ ∩ (emb ⁻¹' Set.Ioi (r : ℝ)) := by
          dsimp only [PL, P_splitL, threeSetPartition]; rw [hP3_eq]; rfl
        have hpos_PL1 : 0 < (ν : Measure Θ) PL.A₁ := by
          rw [condProba_apply_of_pos P3.hA₁ hpos_P3_1 (measurableSet_Iic.preimage hemb.measurable),
            Set.inter_comm] at hrL
          rw [hPL1]
          exact (ENNReal.mul_pos_iff.mp hrL).2
        have hpos_PL2 : 0 < (ν : Measure Θ) PL.A₂ := by
          rw [condProba_apply_of_pos P3.hA₁ hpos_P3_1 (measurableSet_Ioi.preimage hemb.measurable),
            Set.inter_comm] at hrR
          rw [hPL2]
          exact (ENNReal.mul_pos_iff.mp hrR).2
        have h_P3_2_sub_PL3 : P3.A₂ ⊆ PL.A₃ := by
          intro θ hθ
          rw [hP3_eq] at hθ
          dsimp only [PL, P_splitL, threeSetPartition]
          simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
            Set.mem_Iic, Set.mem_Ioi, not_or, not_and, not_le]
          have h12 : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq12
          exact ⟨fun hle ↦ absurd hθ (not_lt.mpr (le_trans hle h12.le)),
            fun hle ↦ absurd hθ (not_lt.mpr (le_trans hle h12.le))⟩
        have hpos_PL3 : 0 < (ν : Measure Θ) PL.A₃ :=
          lt_of_lt_of_le hpos_P3_2 (measure_mono h_P3_2_sub_PL3)
        have hm_PL3 : (q₁ : ℝ) < posteriorMean f (condProba PL.hA₃ ν) := by
          refine lt_posteriorMean_condProba_of_forall_lt hf ⟨C, hC⟩ PL.hA₃ hpos_PL3 fun θ hθ ↦ ?_
          dsimp only [PL, P_splitL, threeSetPartition] at hθ
          simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
            Set.mem_Iic, Set.mem_Ioi, not_or, not_and, not_le, not_lt] at hθ
          by_contra hle
          push Not at hle
          by_cases hr_le : emb θ ≤ (r : ℝ)
          · exact not_le.mpr (hθ.1 hle) hr_le
          · exact hr_le (hθ.2 hle)
        have hm_PL1 : posteriorMean f (condProba PL.hA₁ ν) ≤ (q₁ : ℝ) :=
          posteriorMean_condProba_le_of_forall_le hf ⟨C, hC⟩ PL.hA₁ hpos_PL1 fun θ hθ ↦ by
            rw [hPL1, hP3_eq] at hθ; exact hθ.1
        have hm_PL2 : posteriorMean f (condProba PL.hA₂ ν) ≤ (q₁ : ℝ) :=
          posteriorMean_condProba_le_of_forall_le hf ⟨C, hC⟩ PL.hA₂ hpos_PL2 fun θ hθ ↦ by
            rw [hPL2, hP3_eq] at hθ; exact hθ.1
        rcases lt_trichotomy (posteriorMean f (condProba PL.hA₁ ν))
            (posteriorMean f (condProba PL.hA₂ ν)) with hlt | heq | hgt
        · refine Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inr (Sum.inl (q₁, q₂, r))),
            Or.inl (Or.inr (Or.inr ⟨hpos_PL1, hpos_PL3, hpos_PL2, hlt, ?_⟩))⟩
          exact lt_of_le_of_lt hm_PL2 hm_PL3
        · refine Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inr (Sum.inl (q₁, q₂, r))),
            Or.inl (Or.inl (Or.inl ⟨hpos_PL1, hpos_PL2, heq⟩))⟩
        · refine Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inr (Sum.inl (q₁, q₂, r))),
            Or.inr (Or.inr ⟨hpos_PL2, hpos_PL3, hpos_PL1, hgt, ?_⟩)⟩
          exact lt_of_le_of_lt hm_PL1 hm_PL3

end TwoPointNecessity

end Papers.arxiv_2511_21196
