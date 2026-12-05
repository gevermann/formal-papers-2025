/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2511_21196.MinInformativeExt
public import Mathlib.Analysis.Convex.KreinMilman

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Ex-Post Privacy and Extreme-Point Frontier Characterization

This module formalizes the general ex-post privacy framework of Section 4.1 (`pcs.tex`, lines
441–471) and Appendix Section A.2 (`pcs.tex`, lines 634–643) of Zhang Xu and Wei Zhao,
*Privacy-Constrained Signals* (`arXiv:2511.21196v1`):

1. **Ex-Post Privacy-Permissible Sets (`\label{def:ex-post}`)**: `exPostPermissibleSet M`
   (`𝒫_ℳ = {γ ∈ Γ : γ(ℳ) = 1}`) and `IsExPostPrivacyConstrained`.
2. **Assumptions 1 and 2 for `𝒫_ℳ` (`pcs.tex`, line 452)**:
   - `isSeqClosedBeliefSet_exPostPermissibleSet`: weak sequential closedness when `ℳ` is compact.
   - `isBlackwellLowerSet_exPostPermissibleSet`: downward closure under Blackwell dominance when
     `ℳ` is compact and measure-convex.
3. **Proposition 1 (`\label{prp:extreme_points}`)**: characterization of the Blackwell frontier
   `frontier (exPostPermissibleSet M)` via extreme points `exPostExtremePoints M`:
   - `measurableSet_exPostExtremePoints`: Borel (`Gδ`) measurability of `ext ℳ` for compact `ℳ`
     on a Polish Borel space `Θ`.
   - `mem_frontier_exPostPermissibleSet_of_ae_extremePoints`: general sufficiency (`γ(ext ℳ) = 1 →
     γ ∈ \overline{𝒫}_ℳ`) on any Polish Borel space `Θ` and compact measure-convex `ℳ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal unitInterval BigOperators

namespace Papers.arxiv_2511_21196

/-! ### Ex-post privacy-permissible sets and extreme points (`\label{def:ex-post}`) -/

section ExPostDefinitions

/-- Given a subset `M ⊆ Δ(Θ)` of permissible posterior privacy beliefs, the induced ex-post
privacy-permissible set `𝒫_ℳ := {γ ∈ Γ : γ(ℳ) = 1}` (`pcs.tex`, line 452). -/
def exPostPermissibleSet {Θ : Type*} [MeasurableSpace Θ]
    (M : Set (ProbabilityMeasure Θ)) :
    Set (ProbabilityMeasure (ProbabilityMeasure Θ)) :=
  {γ | (γ : Measure (ProbabilityMeasure Θ)) Mᶜ = 0}

/-- A signal `π` is `M`-ex-post-privacy-constrained if `⟨π⟩^θ ∈ exPostPermissibleSet M`
(`pcs.tex`, Definition 2, lines 447–449). -/
def IsExPostPrivacyConstrained {Ω Θ Ξ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Θ] [MeasurableSpace Ξ]
    (μ₀ : ProbabilityMeasure Ω) (θ : Ω → Θ)
    (M : Set (ProbabilityMeasure Θ)) (π : Signal Ω Ξ) : Prop :=
  IsPrivacyConstrained μ₀ θ (exPostPermissibleSet M) π

/-- Convexity of `M ⊆ Δ(Θ)` under convex combinations of probability measures
(`pcs.tex`, line 445). -/
def IsMeasureConvex {Θ : Type*} [MeasurableSpace Θ]
    (M : Set (ProbabilityMeasure Θ)) : Prop :=
  ∀ ν₁ ∈ M, ∀ ν₂ ∈ M, ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
    ∀ ν : ProbabilityMeasure Θ,
      (ν : Measure Θ) =
        ENNReal.ofReal α • (ν₁ : Measure Θ) + ENNReal.ofReal (1 - α) • (ν₂ : Measure Θ) →
      ν ∈ M

/-- Extreme points `ext ℳ` of a subset `M ⊆ Δ(Θ)` (`pcs.tex`, line 454): points `ν ∈ M` that
cannot be written as a non-trivial convex combination `α ν₁ + (1 - α) ν₂` (`α ∈ (0, 1)`) of
distinct elements `ν₁, ν₂ ∈ M`. -/
def exPostExtremePoints {Θ : Type*} [MeasurableSpace Θ]
    (M : Set (ProbabilityMeasure Θ)) : Set (ProbabilityMeasure Θ) :=
  {ν ∈ M | ∀ ν₁ ∈ M, ∀ ν₂ ∈ M, ∀ α : ℝ, 0 < α → α < 1 →
    (ν : Measure Θ) =
      ENNReal.ofReal α • (ν₁ : Measure Θ) + ENNReal.ofReal (1 - α) • (ν₂ : Measure Θ) →
    ν₁ = ν ∧ ν₂ = ν}

lemma exPostExtremePoints_subset {Θ : Type*} [MeasurableSpace Θ]
    (M : Set (ProbabilityMeasure Θ)) :
    exPostExtremePoints M ⊆ M := fun _ h ↦ h.1

lemma exPostPermissibleSet_mono {Θ : Type*} [MeasurableSpace Θ]
    {M₁ M₂ : Set (ProbabilityMeasure Θ)} (h : M₁ ⊆ M₂) :
    exPostPermissibleSet M₁ ⊆ exPostPermissibleSet M₂ :=
  fun _ hγ ↦ measure_mono_null (Set.compl_subset_compl.mpr h) hγ

end ExPostDefinitions

/-! ### Proposition 1 (`\label{prp:extreme_points}`): Extreme-point frontier characterization -/

section Proposition1

private def bcfEval {Θ : Type*} [MeasurableSpace Θ] [TopologicalSpace Θ]
    (ν : ProbabilityMeasure Θ) (f : BoundedContinuousFunction Θ ℝ) : ℝ :=
  ∫ x, f x ∂(ν : Measure Θ)

private lemma continuous_bcfEval {Θ : Type*} [MeasurableSpace Θ] [TopologicalSpace Θ]
    [OpensMeasurableSpace Θ] :
    Continuous (bcfEval (Θ := Θ)) :=
  continuous_pi_iff.mpr fun f ↦ ProbabilityMeasure.continuous_integral_boundedContinuousFunction f

private lemma bcfEval_injective {Θ : Type*} [MeasurableSpace Θ] [TopologicalSpace Θ]
    [PolishSpace Θ] [BorelSpace Θ] :
    Function.Injective (bcfEval (Θ := Θ)) := by
  intro ν₁ ν₂ h
  have htend : Tendsto (fun _ : ℕ ↦ ν₁) atTop (nhds ν₂) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦
      tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun _ ↦ (congrFun h f).symm)
  exact tendsto_nhds_unique tendsto_const_nhds htend

private lemma bcfEval_affine {Θ : Type*} [MeasurableSpace Θ] [TopologicalSpace Θ]
    [OpensMeasurableSpace Θ]
    (ν₁ ν₂ ν : ProbabilityMeasure Θ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hν : (ν : Measure Θ) =
      ENNReal.ofReal α • (ν₁ : Measure Θ) + ENNReal.ofReal (1 - α) • (ν₂ : Measure Θ)) :
    bcfEval ν = α • bcfEval ν₁ + (1 - α) • bcfEval ν₂ := by
  have hfin1 : IsFiniteMeasure (ENNReal.ofReal α • (ν₁ : Measure Θ)) := ⟨by simp⟩
  have hfin2 : IsFiniteMeasure (ENNReal.ofReal (1 - α) • (ν₂ : Measure Θ)) := ⟨by simp⟩
  ext f
  simp only [bcfEval, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hν]
  rw [integral_add_measure (f.integrable _) (f.integrable _),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hα0, ENNReal.toReal_ofReal (sub_nonneg.mpr hα1)]
  rfl

private lemma finset_convex_comb_mem_of_isMeasureConvex {Θ : Type*} [MeasurableSpace Θ]
    {M : Set (ProbabilityMeasure Θ)} (hM_conv : IsMeasureConvex M)
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (ν : ι → ProbabilityMeasure Θ)
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hν_mem : ∀ i ∈ s, ν i ∈ M)
    (μ : ProbabilityMeasure Θ)
    (hμ : (μ : Measure Θ) = ∑ i ∈ s, ENNReal.ofReal (w i) • (ν i : Measure Θ)) :
    μ ∈ M := by
  classical
  induction s using Finset.induction_on generalizing w μ with
  | empty =>
    simp at hw_sum
  | insert a T ha ih =>
    rw [Finset.sum_insert ha] at hw_sum hμ
    have ha0 : 0 ≤ w a := hw_nonneg a (Finset.mem_insert_self a T)
    have ha1 : w a ≤ 1 := by
      have hT_nonneg : 0 ≤ ∑ i ∈ T, w i :=
        Finset.sum_nonneg fun i hi ↦ hw_nonneg i (Finset.mem_insert_of_mem hi)
      linarith
    by_cases hwa1 : w a = 1
    · have hT0 : ∀ i ∈ T, w i = 0 := by
        have hsum0 : ∑ i ∈ T, w i = 0 := by linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg
          (fun i hi ↦ hw_nonneg i (Finset.mem_insert_of_mem hi))).mp hsum0
      have hμ_eq : μ = ν a := by
        apply ProbabilityMeasure.toMeasure_injective
        rw [hμ, hwa1, ENNReal.ofReal_one, one_smul]
        have h_zero_sum : ∑ i ∈ T, ENNReal.ofReal (w i) • (ν i : Measure Θ) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [hT0 i hi]
        rw [h_zero_sum, add_zero]
      rw [hμ_eq]
      exact hν_mem a (Finset.mem_insert_self a T)
    · have ha_lt1 : w a < 1 := lt_of_le_of_ne ha1 hwa1
      set rem : ℝ := 1 - w a
      have hrem_pos : 0 < rem := sub_pos.mpr ha_lt1
      have hrem_eq : ∑ i ∈ T, w i = rem := by linarith
      let w' : ι → ℝ := fun i ↦ w i / rem
      let μ_rem : ProbabilityMeasure Θ :=
        ⟨∑ i ∈ T, ENNReal.ofReal (w' i) • (ν i : Measure Θ), by
          refine ⟨?_⟩
          have h_eval : ∀ (U : Finset ι) (f : ι → Measure Θ) (E : Set Θ),
              (∑ i ∈ U, f i) E = ∑ i ∈ U, f i E := by
            intro U f E
            induction U using Finset.induction_on with
            | empty => simp
            | insert b V hb ihV => simp [Finset.sum_insert hb, ihV]
          rw [h_eval]
          simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi ↦
            div_nonneg (hw_nonneg i (Finset.mem_insert_of_mem hi)) hrem_pos.le)]
          have hw'_sum : ∑ i ∈ T, w' i = 1 := by
            simp only [w', ← Finset.sum_div, hrem_eq, div_self hrem_pos.ne']
          rw [hw'_sum, ENNReal.ofReal_one]⟩
      have hμ_rem_mem : μ_rem ∈ M :=
        ih w' (fun i hi ↦ div_nonneg (hw_nonneg i (Finset.mem_insert_of_mem hi)) hrem_pos.le)
          (by simp only [w', ← Finset.sum_div, hrem_eq, div_self hrem_pos.ne'])
          (fun i hi ↦ hν_mem i (Finset.mem_insert_of_mem hi)) μ_rem rfl
      refine hM_conv (ν a) (hν_mem a (Finset.mem_insert_self a T)) μ_rem hμ_rem_mem
        (w a) ha0 ha1 μ ?_
      rw [hμ]
      congr 1
      change ∑ i ∈ T, ENNReal.ofReal (w i) • (ν i : Measure Θ) =
        ENNReal.ofReal rem • ∑ i ∈ T, ENNReal.ofReal (w' i) • (ν i : Measure Θ)
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, ← ENNReal.ofReal_mul hrem_pos.le]
      congr 2
      dsimp only [w']
      exact (mul_div_cancel₀ _ hrem_pos.ne').symm

private lemma bcfEval_barycenter_eq_integral {Θ : Type*}
    [MeasurableSpace Θ] [TopologicalSpace Θ] [PolishSpace Θ] [BorelSpace Θ]
    (P : ProbabilityMeasure (ProbabilityMeasure Θ))
    (bary : ProbabilityMeasure Θ)
    (h_bary_coe : (bary : Measure Θ) =
      TauCeti.Probability.samplingKernel Θ ∘ₘ (P : Measure (ProbabilityMeasure Θ)))
    (f : BoundedContinuousFunction Θ ℝ) :
    bcfEval bary f = ∫ ν', bcfEval ν' f ∂(P : Measure (ProbabilityMeasure Θ)) := by
  have : BorelSpace (ProbabilityMeasure Θ) :=
    TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  have h_int_f : Integrable (fun ν' : ProbabilityMeasure Θ ↦ bcfEval ν' f)
      (P : Measure (ProbabilityMeasure Θ)) :=
    Integrable.of_bound
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).aestronglyMeasurable
      ‖f‖ (Filter.Eventually.of_forall fun ν' ↦ by
        have hle := norm_integral_le_of_norm_le_const (μ := (ν' : Measure Θ))
          (Filter.Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)
        simpa [bcfEval] using hle)
  let g : Θ → ℝ := fun x ↦ f x + ‖f‖
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ by
    have hle := neg_abs_le (f x)
    have hnorm : |f x| ≤ ‖f‖ := f.norm_coe_le_norm x
    dsimp only [g]
    linarith
  have hg_cont : Continuous g := f.continuous.add continuous_const
  have h_lint : ∫⁻ x, ENNReal.ofReal (g x) ∂(bary : Measure Θ) =
      ∫⁻ ν', ∫⁻ x, ENNReal.ofReal (g x) ∂(ν' : Measure Θ)
        ∂(P : Measure (ProbabilityMeasure Θ)) := by
    have h_meas_g : AEMeasurable (fun x ↦ ENNReal.ofReal (g x))
        (TauCeti.Probability.samplingKernel Θ ∘ₘ (P : Measure (ProbabilityMeasure Θ))) :=
      (ENNReal.measurable_ofReal.comp hg_cont.measurable).aemeasurable
    rw [h_bary_coe, Measure.lintegral_bind (TauCeti.Probability.samplingKernel Θ).aemeasurable
      h_meas_g]
    simp only [TauCeti.Probability.samplingKernel_apply]
  have h_real_bary : ∫ x, g x ∂(bary : Measure Θ) =
      (∫⁻ x, ENNReal.ofReal (g x) ∂(bary : Measure Θ)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nonneg) hg_cont.aestronglyMeasurable
  have h_real_each : ∀ ν' : ProbabilityMeasure Θ,
      (∫⁻ x, ENNReal.ofReal (g x) ∂(ν' : Measure Θ)).toReal =
        bcfEval ν' f + ‖f‖ := by
    intro ν'
    have h1 := (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nonneg)
      hg_cont.aestronglyMeasurable (μ := (ν' : Measure Θ))).symm
    rw [h1]
    dsimp only [g, bcfEval]
    rw [integral_add (f.integrable _) (integrable_const _), integral_const]
    simp [Measure.real]
  have h_lint_fin : ∀ᵐ ν' ∂P.toMeasure,
      (∫⁻ x, ENNReal.ofReal (g x) ∂ν'.toMeasure) ≠ ⊤ := by
    refine ae_of_all P.toMeasure fun ν' ↦ ?_
    have hle : ∫⁻ x, ENNReal.ofReal (g x) ∂(ν' : Measure Θ) ≤
        ∫⁻ _, ENNReal.ofReal (2 * ‖f‖) ∂(ν' : Measure Θ) := by
      refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
      have hnorm : f x ≤ ‖f‖ := (le_abs_self _).trans (f.norm_coe_le_norm x)
      dsimp only [g]
      linarith
    exact (hle.trans_lt ((lintegral_const _).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)))).ne
  have h_int_g_each : Integrable (fun ν' : ProbabilityMeasure Θ ↦ bcfEval ν' f + ‖f‖)
      (P : Measure (ProbabilityMeasure Θ)) :=
    h_int_f.add (integrable_const _)
  have h_big : ∫ ν', (bcfEval ν' f + ‖f‖) ∂(P : Measure (ProbabilityMeasure Θ)) =
      (∫⁻ ν', ∫⁻ x, ENNReal.ofReal (g x) ∂(ν' : Measure Θ)
        ∂(P : Measure (ProbabilityMeasure Θ))).toReal := by
    have h2 := integral_eq_lintegral_of_nonneg_ae
      (ae_of_all (P : Measure (ProbabilityMeasure Θ)) fun ν' ↦ by
        rw [← h_real_each ν']
        exact ENNReal.toReal_nonneg)
      h_int_g_each.aestronglyMeasurable
    rw [h2]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [h_lint_fin] with ν' hfin
    rw [← h_real_each ν', ENNReal.ofReal_toReal hfin]
  have h_lhs : ∫ x, g x ∂(bary : Measure Θ) = bcfEval bary f + ‖f‖ := by
    dsimp only [g, bcfEval]
    rw [integral_add (f.integrable _) (integrable_const _), integral_const]
    simp [Measure.real]
  have h_rhs : ∫ ν', (bcfEval ν' f + ‖f‖) ∂(P : Measure (ProbabilityMeasure Θ)) =
      (∫ ν', bcfEval ν' f ∂(P : Measure (ProbabilityMeasure Θ))) + ‖f‖ := by
    rw [integral_add h_int_f (integrable_const _), integral_const]
    simp [Measure.real]
  linarith [h_lhs, h_rhs, h_real_bary, h_big, congrArg ENNReal.toReal h_lint]

private lemma bcfEval_finset_convex_comb {Θ : Type*}
    [MeasurableSpace Θ] [TopologicalSpace Θ] [OpensMeasurableSpace Θ]
    {ι : Type*} (K : Finset ι) (w : ι → ℝ) (ν : ι → ProbabilityMeasure Θ)
    (hw_nonneg : ∀ k ∈ K, 0 ≤ w k)
    (μ : ProbabilityMeasure Θ)
    (hμ : (μ : Measure Θ) = ∑ k ∈ K, ENNReal.ofReal (w k) • (ν k : Measure Θ))
    (f : BoundedContinuousFunction Θ ℝ) :
    bcfEval μ f = ∑ k ∈ K, w k * bcfEval (ν k) f := by
  classical
  rw [bcfEval, hμ]
  have h_sub : ∀ V : Finset ι, V ⊆ K →
      ∫ x, f x ∂(∑ k ∈ V, ENNReal.ofReal (w k) • (ν k : Measure Θ)) =
        ∑ k ∈ V, w k * bcfEval (ν k) f := by
    intro V hV
    induction V using Finset.induction_on with
    | empty => simp
    | insert a W ha ihW =>
      have hfin_a : IsFiniteMeasure (ENNReal.ofReal (w a) • (ν a : Measure Θ)) := ⟨by simp⟩
      have hfin_W : IsFiniteMeasure
          (∑ k ∈ W, ENNReal.ofReal (w k) • (ν k : Measure Θ)) := by
        refine ⟨?_⟩
        have h_eval : ∀ (U : Finset ι) (g : ι → Measure Θ) (E : Set Θ),
            (∑ k ∈ U, g k) E = ∑ k ∈ U, g k E := by
          intro U g E
          induction U using Finset.induction_on with
          | empty => simp
          | insert b Z hb ihZ => simp [Finset.sum_insert hb, ihZ]
        rw [h_eval]
        exact ENNReal.sum_lt_top.mpr fun k _ ↦
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        integral_add_measure (f.integrable _) (f.integrable _),
        integral_smul_measure,
        ENNReal.toReal_ofReal (hw_nonneg a (hV (Finset.mem_insert_self a W))),
        ihW (Finset.Subset.trans (Finset.subset_insert a W) hV)]
      rfl
  exact h_sub K (Finset.Subset.refl K)

private lemma barycenter_mem_of_isCompact_isMeasureConvex {Θ : Type*}
    [MeasurableSpace Θ] [TopologicalSpace Θ] [PolishSpace Θ] [BorelSpace Θ]
    {M : Set (ProbabilityMeasure Θ)} (hM_comp : IsCompact M) (hM_conv : IsMeasureConvex M)
    (P : ProbabilityMeasure (ProbabilityMeasure Θ))
    (hP_supp : (P : Measure (ProbabilityMeasure Θ)) Mᶜ = 0) :
    (⟨TauCeti.Probability.samplingKernel Θ ∘ₘ (P : Measure (ProbabilityMeasure Θ)),
      inferInstance⟩ : ProbabilityMeasure Θ) ∈ M := by
  classical
  have : BorelSpace (ProbabilityMeasure Θ) :=
    TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  let bary : ProbabilityMeasure Θ :=
    ⟨TauCeti.Probability.samplingKernel Θ ∘ₘ (P : Measure (ProbabilityMeasure Θ)), inferInstance⟩
  by_contra hbary_not
  change bary ∉ M at hbary_not
  have h_img_comp : IsCompact (bcfEval '' M) := hM_comp.image continuous_bcfEval
  have h_img_conv : Convex ℝ (bcfEval '' M) := by
    rintro _ ⟨ν₁, hν₁, rfl⟩ _ ⟨ν₂, hν₂, rfl⟩ a b ha hb hab
    have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
    subst hb_eq
    have ha1 : a ≤ 1 := by linarith
    let ν : ProbabilityMeasure Θ :=
      ⟨ENNReal.ofReal a • (ν₁ : Measure Θ) + ENNReal.ofReal (1 - a) • (ν₂ : Measure Θ), by
        refine ⟨?_⟩
        simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_add ha (sub_nonneg.mpr ha1), add_sub_cancel, ENNReal.ofReal_one]⟩
    refine ⟨ν, hM_conv ν₁ hν₁ ν₂ hν₂ a ha ha1 ν rfl, ?_⟩
    exact bcfEval_affine ν₁ ν₂ ν ha ha1 rfl
  have h_not_img : bcfEval bary ∉ bcfEval '' M := by
    rintro ⟨ν, hν, h_eq⟩
    exact hbary_not (bcfEval_injective h_eq ▸ hν)
  obtain ⟨l, u, hl_lt, hu_lt⟩ :=
    geometric_hahn_banach_closed_point h_img_conv h_img_comp.isClosed h_not_img
  have h_open : IsOpen (l ⁻¹' Set.Ioi u) := isOpen_Ioi.preimage l.continuous
  have h_mem_nhds : l ⁻¹' Set.Ioi u ∈ nhds (bcfEval bary) :=
    h_open.mem_nhds hu_lt
  rw [nhds_pi, Filter.mem_pi] at h_mem_nhds
  rcases h_mem_nhds with ⟨I_f, hI_fin, t_f, ht_nhds, ht_sub⟩
  let S : Finset (BoundedContinuousFunction Θ ℝ) := hI_fin.toFinset
  have h_ball : ∀ f ∈ S, ∃ δ > 0, Metric.ball (bcfEval bary f) δ ⊆ t_f f :=
    fun f _ ↦ Metric.mem_nhds_iff.mp (ht_nhds f)
  choose δ hδ_pos hδ_sub using h_ball
  have hM_ne : M.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at hP_supp
  let δ_min : ℝ :=
    if hS : S.Nonempty then S.attach.inf' (Finset.attach_nonempty_iff.mpr hS) (fun f ↦ δ f.1 f.2)
    else 1
  have hδ_min_pos : 0 < δ_min := by
    dsimp only [δ_min]
    split_ifs with hS
    · rw [Finset.lt_inf'_iff]
      intro f _
      exact hδ_pos f.1 f.2
    · exact zero_lt_one
  let U_pt : ProbabilityMeasure Θ → Set (ProbabilityMeasure Θ) := fun ν₀ ↦
    ⋂ f ∈ S, {ν' | |bcfEval ν' f - bcfEval ν₀ f| < δ_min / 3}
  have hU_open : ∀ ν₀, IsOpen (U_pt ν₀) := by
    intro ν₀
    refine isOpen_biInter_finset fun f _ ↦ ?_
    exact isOpen_lt
      (continuous_abs.comp ((continuous_apply f).comp continuous_bcfEval |>.sub continuous_const))
      continuous_const
  have hU_mem : ∀ ν₀, ν₀ ∈ U_pt ν₀ := by
    intro ν₀
    simp only [U_pt, Set.mem_iInter, Set.mem_ofPred_eq, sub_self, abs_zero]
    exact fun _ _ ↦ by positivity
  obtain ⟨F_cov, hF_sub⟩ :=
    hM_comp.elim_finite_subcover U_pt hU_open (fun ν₀ _ ↦ Set.mem_iUnion.mpr ⟨ν₀, hU_mem ν₀⟩)
  let N_cov : ℕ := F_cov.card
  let e_cov : Fin N_cov ≃ F_cov := F_cov.equivFin.symm
  let B_part : Fin N_cov → Set (ProbabilityMeasure Θ) := fun k ↦
    (U_pt (e_cov k).1 ∩ M) \ ⋃ j : Fin k, U_pt (e_cov ⟨j.1, lt_trans j.2 k.2⟩).1
  have hB_meas : ∀ k : Fin N_cov, MeasurableSet (B_part k) := by
    intro k
    refine ((hU_open _).measurableSet.inter hM_comp.isClosed.measurableSet).diff ?_
    exact MeasurableSet.iUnion fun j ↦ (hU_open _).measurableSet
  have hB_disj : Pairwise (fun i j ↦ Disjoint (B_part i) (B_part j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro ν hνi hνj
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact hνj.2 (Set.mem_iUnion.mpr ⟨⟨i.1, hlt⟩, hνi.1.1⟩)
    · exact hij (Fin.ext heq)
    · exact hνi.2 (Set.mem_iUnion.mpr ⟨⟨j.1, hgt⟩, hνj.1.1⟩)
  have hB_union : (⋃ k : Fin N_cov, B_part k) = M := by
    ext ν
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      exact hk.1.2
    · intro hνM
      have h_ex : ∃ n : ℕ, ∃ h : n < N_cov, ν ∈ U_pt (e_cov ⟨n, h⟩).1 := by
        obtain ⟨ν₀, hν₀F, hνU⟩ := Set.mem_iUnion₂.mp (hF_sub hνM)
        let k := e_cov.symm ⟨ν₀, hν₀F⟩
        exact ⟨k.1, k.2, by simpa [k] using hνU⟩
      classical
      let n₀ := Nat.find h_ex
      obtain ⟨hn₀, hν₀⟩ := Nat.find_spec h_ex
      refine ⟨⟨n₀, hn₀⟩, ⟨hν₀, hνM⟩, ?_⟩
      simp only [Set.mem_iUnion]
      rintro ⟨j, hj⟩
      exact Nat.find_min h_ex j.2 ⟨lt_trans j.2 hn₀, hj⟩
  let K_pos : Finset (Fin N_cov) :=
    Finset.univ.filter (fun k : Fin N_cov ↦ 0 < (P : Measure (ProbabilityMeasure Θ)) (B_part k))
  let w : Fin N_cov → ℝ := fun k ↦ ((P : Measure (ProbabilityMeasure Θ)) (B_part k)).toReal
  have hw_nonneg : ∀ k ∈ K_pos, 0 ≤ w k := fun _ _ ↦ ENNReal.toReal_nonneg
  have hw_sum : ∑ k ∈ K_pos, w k = 1 := by
    have h_univ_eq : (P : Measure (ProbabilityMeasure Θ)) (⋃ k : Fin N_cov, B_part k) = 1 := by
      rw [hB_union]
      have h_compl := measure_add_measure_compl (μ := (P : Measure (ProbabilityMeasure Θ)))
        hM_comp.isClosed.measurableSet
      rw [hP_supp, add_zero, measure_univ] at h_compl
      exact h_compl
    rw [measure_iUnion hB_disj hB_meas] at h_univ_eq
    have h_tsum : ∑ k : Fin N_cov, w k = 1 := by
      have h_real := congrArg ENNReal.toReal h_univ_eq
      rw [tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), ENNReal.toReal_one]
        at h_real
      exact h_real
    rw [← h_tsum]
    refine Finset.sum_subset (Finset.subset_univ K_pos) fun k _ hk ↦ ?_
    simp only [K_pos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
      nonpos_iff_eq_zero] at hk
    dsimp only [w]
    rw [hk, ENNReal.toReal_zero]
  have hB_ne : ∀ k ∈ K_pos, (B_part k).Nonempty := by
    intro k hk
    simp only [K_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hk
  choose ν_rep hν_rep using hB_ne
  let ν_pick : Fin N_cov → ProbabilityMeasure Θ := fun k ↦
    if hk : k ∈ K_pos then ν_rep k hk else hM_ne.some
  have hν_pick_mem : ∀ k ∈ K_pos, ν_pick k ∈ M := by
    intro k hk
    simp only [ν_pick, hk, ↓reduceDIte]
    exact (hν_rep k hk).1.2
  let ν_approx : ProbabilityMeasure Θ :=
    ⟨∑ k ∈ K_pos, ENNReal.ofReal (w k) • (ν_pick k : Measure Θ), by
      refine ⟨?_⟩
      have h_eval : ∀ (U : Finset (Fin N_cov)) (f : Fin N_cov → Measure Θ) (E : Set Θ),
          (∑ k ∈ U, f k) E = ∑ k ∈ U, f k E := by
        intro U f E
        induction U using Finset.induction_on with
        | empty => simp
        | insert b V hb ihV => simp [Finset.sum_insert hb, ihV]
      rw [h_eval]
      simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg hw_nonneg, hw_sum, ENNReal.ofReal_one]⟩
  have hν_approx_mem : ν_approx ∈ M :=
    finset_convex_comb_mem_of_isMeasureConvex hM_conv K_pos w ν_pick hw_nonneg hw_sum
      hν_pick_mem ν_approx rfl
  have h_in_cyl : bcfEval ν_approx ∈ l ⁻¹' Set.Ioi u := by
    refine ht_sub ?_
    intro f hf
    have hfS : f ∈ S := hI_fin.mem_toFinset.mpr hf
    refine hδ_sub f hfS ?_
    rw [Metric.mem_ball, Real.dist_eq]
    have h_int_f : Integrable (fun ν' : ProbabilityMeasure Θ ↦ bcfEval ν' f)
        (P : Measure (ProbabilityMeasure Θ)) :=
      Integrable.of_bound
        (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).aestronglyMeasurable
        ‖f‖ (Filter.Eventually.of_forall fun ν' ↦ by
          have hle := norm_integral_le_of_norm_le_const (μ := (ν' : Measure Θ))
            (Filter.Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)
          simpa [bcfEval] using hle)
    have h_bary_f : bcfEval bary f =
        ∑ k ∈ K_pos, ∫ ν' in B_part k, bcfEval ν' f ∂(P : Measure (ProbabilityMeasure Θ)) := by
      rw [bcfEval_barycenter_eq_integral P bary rfl f]
      have h_restrict_M : ∫ ν', bcfEval ν' f ∂(P : Measure (ProbabilityMeasure Θ)) =
          ∫ ν' in M, bcfEval ν' f ∂(P : Measure (ProbabilityMeasure Θ)) := by
        refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
        filter_upwards [ae_iff.mpr hP_supp] with ν' hν' hnot
        exact False.elim (hnot hν')
      rw [h_restrict_M, ← hB_union, integral_iUnion hB_meas hB_disj h_int_f.integrableOn,
        tsum_fintype]
      refine (Finset.sum_subset (Finset.subset_univ K_pos) fun k _ hk ↦ ?_).symm
      simp only [K_pos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
        nonpos_iff_eq_zero] at hk
      rw [setIntegral_measure_zero _ hk]
    have h_approx_f : bcfEval ν_approx f = ∑ k ∈ K_pos, w k * bcfEval (ν_pick k) f :=
      bcfEval_finset_convex_comb K_pos w ν_pick hw_nonneg ν_approx rfl f
    rw [h_approx_f, h_bary_f, ← Finset.sum_sub_distrib]
    have h_term_le : ∀ k ∈ K_pos,
        ‖w k * bcfEval (ν_pick k) f -
          ∫ ν' in B_part k, bcfEval ν' f ∂(P : Measure (ProbabilityMeasure Θ))‖ ≤
          w k * (2 * (δ_min / 3)) := by
      intro k hk
      have h_const : w k * bcfEval (ν_pick k) f =
          ∫ _ in B_part k, bcfEval (ν_pick k) f ∂(P : Measure (ProbabilityMeasure Θ)) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real]
      rw [h_const, ← integral_sub
        (integrableOn_const (hs := measure_ne_top _ _)) h_int_f.integrableOn]
      have h_bound_k : ∀ ν' ∈ B_part k,
          ‖bcfEval (ν_pick k) f - bcfEval ν' f‖ ≤ 2 * (δ_min / 3) := by
        intro ν' hν'
        have hrep_in : ν_pick k ∈ U_pt (e_cov k).1 := by
          simp only [ν_pick, hk, ↓reduceDIte]
          exact (hν_rep k hk).1.1
        have h1 := Set.mem_iInter₂.mp hrep_in f hfS
        have h2 := Set.mem_iInter₂.mp hν'.1.1 f hfS
        simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at h1 h2 ⊢
        have h_eq : bcfEval (ν_pick k) f - bcfEval ν' f =
            (bcfEval (ν_pick k) f - bcfEval (e_cov k).1 f) -
              (bcfEval ν' f - bcfEval (e_cov k).1 f) := by ring
        have htri : |bcfEval (ν_pick k) f - bcfEval ν' f| ≤
            |bcfEval (ν_pick k) f - bcfEval (e_cov k).1 f| +
              |bcfEval ν' f - bcfEval (e_cov k).1 f| := by
          rw [h_eq]
          exact abs_sub _ _
        linarith
      have h_norm_le := norm_setIntegral_le_of_norm_le_const
        (μ := (P : Measure (ProbabilityMeasure Θ))) (measure_lt_top _ _) h_bound_k
      have h_rhs_eq : (2 * (δ_min / 3)) * ((P : Measure (ProbabilityMeasure Θ)).real (B_part k)) =
          w k * (2 * (δ_min / 3)) := by
        dsimp only [w]
        rw [Measure.real, mul_comm]
      exact h_norm_le.trans_eq h_rhs_eq
    have h_δ_min_le : δ_min ≤ δ f hfS := by
      have hS_ne : S.Nonempty := ⟨f, hfS⟩
      simp only [δ_min, hS_ne, ↓reduceDIte]
      exact Finset.inf'_le _ (Finset.mem_attach S ⟨f, hfS⟩)
    calc ‖∑ k ∈ K_pos, (w k * bcfEval (ν_pick k) f -
            ∫ ν' in B_part k, bcfEval ν' f ∂(P : Measure (ProbabilityMeasure Θ)))‖
        ≤ ∑ k ∈ K_pos, ‖w k * bcfEval (ν_pick k) f -
            ∫ ν' in B_part k, bcfEval ν' f ∂(P : Measure (ProbabilityMeasure Θ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ K_pos, w k * (2 * (δ_min / 3)) := Finset.sum_le_sum h_term_le
      _ = (∑ k ∈ K_pos, w k) * (2 * (δ_min / 3)) := (Finset.sum_mul _ _ _).symm
      _ = 2 * (δ_min / 3) := by rw [hw_sum, one_mul]
      _ < δ_min := by linarith
      _ ≤ δ f hfS := h_δ_min_le
  have h_gt : u < l (bcfEval ν_approx) := h_in_cyl
  have h_lt : l (bcfEval ν_approx) < u := hl_lt (bcfEval ν_approx) ⟨ν_approx, hν_approx_mem, rfl⟩
  linarith

private lemma dilation_eq_dirac_of_extremePoint {Θ : Type*}
    [MeasurableSpace Θ] [TopologicalSpace Θ] [PolishSpace Θ] [BorelSpace Θ]
    {M : Set (ProbabilityMeasure Θ)} (hM_comp : IsCompact M) (hM_conv : IsMeasureConvex M)
    {ν : ProbabilityMeasure Θ} (hν_ext : ν ∈ exPostExtremePoints M)
    (P : ProbabilityMeasure (ProbabilityMeasure Θ))
    (hP_supp : (P : Measure (ProbabilityMeasure Θ)) Mᶜ = 0)
    (hP_bary : TauCeti.Probability.samplingKernel Θ ∘ₘ
      (P : Measure (ProbabilityMeasure Θ)) = (ν : Measure Θ)) :
    (P : Measure (ProbabilityMeasure Θ)) = Measure.dirac ν := by
  have : BorelSpace (ProbabilityMeasure Θ) :=
    TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  have h_set_eq : ∀ (U : Set (ProbabilityMeasure Θ)), MeasurableSet U →
      ∀ (B : Set Θ), MeasurableSet B →
        ∫⁻ ν' in U, (ν' : Measure Θ) B ∂(P : Measure (ProbabilityMeasure Θ)) =
          (P : Measure (ProbabilityMeasure Θ)) U * (ν : Measure Θ) B := by
    intro U hU B hB
    by_cases hU0 : (P : Measure (ProbabilityMeasure Θ)) U = 0
    · rw [Measure.restrict_eq_zero.mpr hU0, lintegral_zero_measure, hU0, zero_mul]
    by_cases hUc0 : (P : Measure (ProbabilityMeasure Θ)) Uᶜ = 0
    · have hU1 : (P : Measure (ProbabilityMeasure Θ)) U = 1 := by
        have h1 := measure_add_measure_compl (μ := (P : Measure (ProbabilityMeasure Θ))) hU
        rw [hUc0, add_zero, measure_univ] at h1
        exact h1
      have h_full : ∫⁻ ν' in U, (ν' : Measure Θ) B ∂(P : Measure (ProbabilityMeasure Θ)) =
          ∫⁻ ν', (ν' : Measure Θ) B ∂(P : Measure (ProbabilityMeasure Θ)) := by
        have h_add := lintegral_add_compl (fun ν' : ProbabilityMeasure Θ ↦ (ν' : Measure Θ) B) hU
          (μ := (P : Measure (ProbabilityMeasure Θ)))
        rw [Measure.restrict_eq_zero.mpr hUc0, lintegral_zero_measure, add_zero] at h_add
        exact h_add
      rw [hU1, one_mul, h_full]
      have h_bary_B := congrArg (fun m : Measure Θ ↦ m B) hP_bary
      rw [Measure.bind_apply hB (TauCeti.Probability.samplingKernel Θ).aemeasurable] at h_bary_B
      simpa [TauCeti.Probability.samplingKernel_apply] using h_bary_B
    have h_sum_1 : (P : Measure (ProbabilityMeasure Θ)) U +
        (P : Measure (ProbabilityMeasure Θ)) Uᶜ = 1 :=
      (measure_add_measure_compl hU).trans measure_univ
    let α : ℝ := ((P : Measure (ProbabilityMeasure Θ)) U).toReal
    have h_sum_real : α + ((P : Measure (ProbabilityMeasure Θ)) Uᶜ).toReal = 1 := by
      have hr := congrArg ENNReal.toReal h_sum_1
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hr
      exact hr
    have hα0 : 0 < α := ENNReal.toReal_pos hU0 (measure_ne_top _ _)
    have h1α0 : 0 < 1 - α := by
      have : 0 < ((P : Measure (ProbabilityMeasure Θ)) Uᶜ).toReal :=
        ENNReal.toReal_pos hUc0 (measure_ne_top _ _)
      linarith
    have hα1 : α < 1 := by linarith
    have h1α_eq : ENNReal.ofReal (1 - α) = (P : Measure (ProbabilityMeasure Θ)) Uᶜ := by
      have h_sub : 1 - α = ((P : Measure (ProbabilityMeasure Θ)) Uᶜ).toReal := by linarith
      rw [h_sub, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hα_eq : ENNReal.ofReal α = (P : Measure (ProbabilityMeasure Θ)) U :=
      ENNReal.ofReal_toReal (measure_ne_top _ _)
    let P₁ : ProbabilityMeasure (ProbabilityMeasure Θ) :=
      ⟨(ENNReal.ofReal α)⁻¹ • (P : Measure (ProbabilityMeasure Θ)).restrict U, by
        refine ⟨?_⟩
        rw [smul_apply, Measure.restrict_apply_univ, hα_eq, smul_eq_mul,
          ENNReal.inv_mul_cancel hU0 (measure_ne_top _ _)]⟩
    let P₂ : ProbabilityMeasure (ProbabilityMeasure Θ) :=
      ⟨(ENNReal.ofReal (1 - α))⁻¹ • (P : Measure (ProbabilityMeasure Θ)).restrict Uᶜ, by
        refine ⟨?_⟩
        rw [smul_apply, Measure.restrict_apply_univ, h1α_eq, smul_eq_mul,
          ENNReal.inv_mul_cancel hUc0 (measure_ne_top _ _)]⟩
    have hP₁_supp : (P₁ : Measure (ProbabilityMeasure Θ)) Mᶜ = 0 := by
      change ((ENNReal.ofReal α)⁻¹ • (P : Measure (ProbabilityMeasure Θ)).restrict U) Mᶜ = 0
      rw [smul_apply, Measure.restrict_apply hM_comp.isClosed.measurableSet.compl]
      have h0 : (P : Measure (ProbabilityMeasure Θ)) (Mᶜ ∩ U) = 0 :=
        measure_mono_null Set.inter_subset_left hP_supp
      simp [h0]
    have hP₂_supp : (P₂ : Measure (ProbabilityMeasure Θ)) Mᶜ = 0 := by
      change ((ENNReal.ofReal (1 - α))⁻¹ • (P : Measure (ProbabilityMeasure Θ)).restrict Uᶜ) Mᶜ = 0
      rw [smul_apply, Measure.restrict_apply hM_comp.isClosed.measurableSet.compl]
      have h0 : (P : Measure (ProbabilityMeasure Θ)) (Mᶜ ∩ Uᶜ) = 0 :=
        measure_mono_null Set.inter_subset_left hP_supp
      simp [h0]
    let ν₁ : ProbabilityMeasure Θ :=
      ⟨TauCeti.Probability.samplingKernel Θ ∘ₘ (P₁ : Measure (ProbabilityMeasure Θ)), inferInstance⟩
    let ν₂ : ProbabilityMeasure Θ :=
      ⟨TauCeti.Probability.samplingKernel Θ ∘ₘ (P₂ : Measure (ProbabilityMeasure Θ)), inferInstance⟩
    have hν₁_mem : ν₁ ∈ M :=
      barycenter_mem_of_isCompact_isMeasureConvex hM_comp hM_conv P₁ hP₁_supp
    have hν₂_mem : ν₂ ∈ M :=
      barycenter_mem_of_isCompact_isMeasureConvex hM_comp hM_conv P₂ hP₂_supp
    have h_conv_comb : (ν : Measure Θ) =
        ENNReal.ofReal α • (ν₁ : Measure Θ) + ENNReal.ofReal (1 - α) • (ν₂ : Measure Θ) := by
      ext E hE
      have h_bary_E := congrArg (fun m : Measure Θ ↦ m E) hP_bary
      rw [Measure.bind_apply hE (TauCeti.Probability.samplingKernel Θ).aemeasurable] at h_bary_E
      have hν₁_E : (ENNReal.ofReal α • (ν₁ : Measure Θ)) E =
          ∫⁻ ν' in U, (ν' : Measure Θ) E ∂(P : Measure (ProbabilityMeasure Θ)) := by
        have hcoe1 : (ν₁ : Measure Θ) =
            TauCeti.Probability.samplingKernel Θ ∘ₘ (P₁ : Measure (ProbabilityMeasure Θ)) := rfl
        rw [smul_apply, hcoe1,
          Measure.bind_apply hE (TauCeti.Probability.samplingKernel Θ).aemeasurable]
        change ENNReal.ofReal α •
          ∫⁻ ν', (TauCeti.Probability.samplingKernel Θ ν') E
            ∂((ENNReal.ofReal α)⁻¹ • (P : Measure (ProbabilityMeasure Θ)).restrict U) = _
        rw [lintegral_smul_measure, smul_eq_mul, smul_eq_mul]
        simp only [TauCeti.Probability.samplingKernel_apply]
        rw [← mul_assoc,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hα0).ne' ENNReal.ofReal_ne_top, one_mul]
      have hν₂_E : (ENNReal.ofReal (1 - α) • (ν₂ : Measure Θ)) E =
          ∫⁻ ν' in Uᶜ, (ν' : Measure Θ) E ∂(P : Measure (ProbabilityMeasure Θ)) := by
        have hcoe2 : (ν₂ : Measure Θ) =
            TauCeti.Probability.samplingKernel Θ ∘ₘ (P₂ : Measure (ProbabilityMeasure Θ)) := rfl
        rw [smul_apply, hcoe2,
          Measure.bind_apply hE (TauCeti.Probability.samplingKernel Θ).aemeasurable]
        change ENNReal.ofReal (1 - α) •
          ∫⁻ ν', (TauCeti.Probability.samplingKernel Θ ν') E
            ∂((ENNReal.ofReal (1 - α))⁻¹ • (P : Measure (ProbabilityMeasure Θ)).restrict Uᶜ) = _
        rw [lintegral_smul_measure, smul_eq_mul, smul_eq_mul]
        simp only [TauCeti.Probability.samplingKernel_apply]
        rw [← mul_assoc,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h1α0).ne' ENNReal.ofReal_ne_top, one_mul]
      simp only [TauCeti.Probability.samplingKernel_apply] at h_bary_E
      rw [add_apply, hν₁_E, hν₂_E,
        lintegral_add_compl (fun ν' : ProbabilityMeasure Θ ↦ (ν' : Measure Θ) E) hU, h_bary_E]
    have hν₁_eq : ν₁ = ν := (hν_ext.2 ν₁ hν₁_mem ν₂ hν₂_mem α hα0 hα1 h_conv_comb).1
    have hν₁_B : (ν₁ : Measure Θ) B = (ν : Measure Θ) B :=
      congrArg (fun m : Measure Θ ↦ m B) (congrArg Subtype.val hν₁_eq)
    have hcoe1 : (ν₁ : Measure Θ) =
        TauCeti.Probability.samplingKernel Θ ∘ₘ (P₁ : Measure (ProbabilityMeasure Θ)) := rfl
    rw [hcoe1, Measure.bind_apply hB (TauCeti.Probability.samplingKernel Θ).aemeasurable] at hν₁_B
    change (∫⁻ ν', (TauCeti.Probability.samplingKernel Θ ν') B
      ∂((ENNReal.ofReal α)⁻¹ • (P : Measure (ProbabilityMeasure Θ)).restrict U)) =
      (ν : Measure Θ) B at hν₁_B
    rw [lintegral_smul_measure, hα_eq] at hν₁_B
    simp only [TauCeti.Probability.samplingKernel_apply, smul_eq_mul] at hν₁_B
    calc ∫⁻ ν' in U, (ν' : Measure Θ) B ∂(P : Measure (ProbabilityMeasure Θ))
        = (P : Measure (ProbabilityMeasure Θ)) U *
            (((P : Measure (ProbabilityMeasure Θ)) U)⁻¹ *
              ∫⁻ ν' in U, (ν' : Measure Θ) B ∂(P : Measure (ProbabilityMeasure Θ))) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hU0 (measure_ne_top _ _), one_mul]
      _ = (P : Measure (ProbabilityMeasure Θ)) U * (ν : Measure Θ) B := by
          rw [hν₁_B]
  have h_ae_B : ∀ (B : Set Θ), MeasurableSet B →
      Filter.Eventually (fun ν' : ProbabilityMeasure Θ ↦ (ν' : Measure Θ) B = (ν : Measure Θ) B)
        (ae (P : Measure (ProbabilityMeasure Θ))) := by
    intro B hB
    have h_meas_eval : Measurable fun ν' : ProbabilityMeasure Θ ↦ (ν' : Measure Θ) B := by
      have h_eq : (fun ν' : ProbabilityMeasure Θ ↦ (ν' : Measure Θ) B) =
          fun ν' : ProbabilityMeasure Θ ↦ TauCeti.Probability.samplingKernel Θ ν' B := by
        funext ν'
        exact congrArg (fun m : Measure Θ ↦ m B) (TauCeti.Probability.samplingKernel_apply ν').symm
      rw [h_eq]
      exact (TauCeti.Probability.samplingKernel Θ).measurable_coe hB
    have h_gt_zero : (P : Measure (ProbabilityMeasure Θ))
        {ν' | (ν : Measure Θ) B < (ν' : Measure Θ) B} = 0 := by
      have h_union : {ν' : ProbabilityMeasure Θ | (ν : Measure Θ) B < (ν' : Measure Θ) B} =
          ⋃ n : ℕ, {ν' : ProbabilityMeasure Θ |
            (ν : Measure Θ) B + (1 : ℝ≥0∞) / (n + 1) ≤ (ν' : Measure Θ) B} := by
        ext ν'
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · intro hlt
          obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt hlt).ne'
          refine ⟨n, ?_⟩
          have hn' : ((n : ℝ≥0∞) + 1)⁻¹ ≤ (ν' : Measure Θ) B - (ν : Measure Θ) B :=
            le_trans (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)) hn.le
          have h1 : (ν : Measure Θ) B + ((n : ℝ≥0∞) + 1)⁻¹ ≤
              (ν : Measure Θ) B + ((ν' : Measure Θ) B - (ν : Measure Θ) B) :=
            add_le_add_right hn' _
          rw [add_tsub_cancel_of_le hlt.le] at h1
          simpa [one_div] using h1
        · rintro ⟨n, hle⟩
          have hpos : (0 : ℝ≥0∞) < (1 : ℝ≥0∞) / (n + 1) :=
            ENNReal.div_pos one_ne_zero
              (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
          exact lt_of_lt_of_le (ENNReal.lt_add_right (measure_ne_top _ _) hpos.ne') hle
      rw [h_union]
      refine measure_iUnion_null fun n ↦ ?_
      let Un : Set (ProbabilityMeasure Θ) :=
        {ν' | (ν : Measure Θ) B + (1 : ℝ≥0∞) / (n + 1) ≤ (ν' : Measure Θ) B}
      have hUn_meas : MeasurableSet Un := measurableSet_le measurable_const h_meas_eval
      have h_eq_Un := h_set_eq Un hUn_meas B hB
      have h_ge_Un : (P : Measure (ProbabilityMeasure Θ)) Un *
          ((ν : Measure Θ) B + (1 : ℝ≥0∞) / (n + 1)) ≤
          ∫⁻ ν' in Un, (ν' : Measure Θ) B ∂(P : Measure (ProbabilityMeasure Θ)) := by
        have h_const : ∫⁻ _ in Un, ((ν : Measure Θ) B + (1 : ℝ≥0∞) / (n + 1))
            ∂(P : Measure (ProbabilityMeasure Θ)) =
            ((ν : Measure Θ) B + (1 : ℝ≥0∞) / (n + 1)) *
              (P : Measure (ProbabilityMeasure Θ)) Un :=
          setLIntegral_const Un _
        rw [mul_comm, ← h_const]
        exact setLIntegral_mono' hUn_meas fun _ h ↦ h
      rw [h_eq_Un, mul_add] at h_ge_Un
      have h_term0 : (P : Measure (ProbabilityMeasure Θ)) Un * ((1 : ℝ≥0∞) / (n + 1)) = 0 := by
        have h_fin : (P : Measure (ProbabilityMeasure Θ)) Un * (ν : Measure Θ) B ≠ ⊤ :=
          ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
        exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left h_fin).mp
          (h_ge_Un.trans (by simp)))
      rcases mul_eq_zero.mp h_term0 with h0 | h1
      · exact h0
      · exfalso
        have hpos : (0 : ℝ≥0∞) < (1 : ℝ≥0∞) / (n + 1) :=
          ENNReal.div_pos one_ne_zero
            (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
        exact hpos.ne' h1
    have h_lt_zero : (P : Measure (ProbabilityMeasure Θ))
        {ν' | (ν' : Measure Θ) B < (ν : Measure Θ) B} = 0 := by
      have h_union : {ν' : ProbabilityMeasure Θ | (ν' : Measure Θ) B < (ν : Measure Θ) B} =
          ⋃ n : ℕ, {ν' : ProbabilityMeasure Θ |
            (ν' : Measure Θ) B + (1 : ℝ≥0∞) / (n + 1) ≤ (ν : Measure Θ) B} := by
        ext ν'
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · intro hlt
          obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt hlt).ne'
          refine ⟨n, ?_⟩
          have hn' : ((n : ℝ≥0∞) + 1)⁻¹ ≤ (ν : Measure Θ) B - (ν' : Measure Θ) B :=
            le_trans (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)) hn.le
          have h1 : (ν' : Measure Θ) B + ((n : ℝ≥0∞) + 1)⁻¹ ≤
              (ν' : Measure Θ) B + ((ν : Measure Θ) B - (ν' : Measure Θ) B) :=
            add_le_add_right hn' _
          rw [add_tsub_cancel_of_le hlt.le] at h1
          simpa [one_div] using h1
        · rintro ⟨n, hle⟩
          have hpos : (0 : ℝ≥0∞) < (1 : ℝ≥0∞) / (n + 1) :=
            ENNReal.div_pos one_ne_zero
              (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
          exact lt_of_lt_of_le (ENNReal.lt_add_right (measure_ne_top _ _) hpos.ne') hle
      rw [h_union]
      refine measure_iUnion_null fun n ↦ ?_
      let Un : Set (ProbabilityMeasure Θ) :=
        {ν' | (ν' : Measure Θ) B + (1 : ℝ≥0∞) / (n + 1) ≤ (ν : Measure Θ) B}
      have hUn_meas : MeasurableSet Un :=
        measurableSet_le (h_meas_eval.add measurable_const) measurable_const
      have h_eq_Un := h_set_eq Un hUn_meas B hB
      have h_le_Un : ∫⁻ ν' in Un, (ν' : Measure Θ) B ∂(P : Measure (ProbabilityMeasure Θ)) +
          (P : Measure (ProbabilityMeasure Θ)) Un * ((1 : ℝ≥0∞) / (n + 1)) ≤
          (P : Measure (ProbabilityMeasure Θ)) Un * (ν : Measure Θ) B := by
        have h_const : ∫⁻ _ in Un, ((1 : ℝ≥0∞) / (n + 1))
            ∂(P : Measure (ProbabilityMeasure Θ)) =
            ((1 : ℝ≥0∞) / (n + 1)) * (P : Measure (ProbabilityMeasure Θ)) Un :=
          setLIntegral_const Un _
        rw [mul_comm ((P : Measure (ProbabilityMeasure Θ)) Un), ← h_const,
          ← lintegral_add_left h_meas_eval,
          mul_comm ((P : Measure (ProbabilityMeasure Θ)) Un),
          ← setLIntegral_const Un ((ν : Measure Θ) B)]
        exact setLIntegral_mono' (μ := (P : Measure (ProbabilityMeasure Θ)))
          (g := fun _ ↦ (ν : Measure Θ) B) hUn_meas fun _ h ↦ h
      rw [h_eq_Un, mul_comm ((P : Measure (ProbabilityMeasure Θ)) Un)] at h_le_Un
      have h_term0 : (P : Measure (ProbabilityMeasure Θ)) Un * ((1 : ℝ≥0∞) / (n + 1)) = 0 := by
        have h_fin : (ν : Measure Θ) B * (P : Measure (ProbabilityMeasure Θ)) Un ≠ ⊤ :=
          ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
        exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left h_fin).mp
          (h_le_Un.trans (by simp)))
      rcases mul_eq_zero.mp h_term0 with h0 | h1
      · exact h0
      · exfalso
        have hpos : (0 : ℝ≥0∞) < (1 : ℝ≥0∞) / (n + 1) :=
          ENNReal.div_pos one_ne_zero
            (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
        exact hpos.ne' h1
    have h_ne_zero : (P : Measure (ProbabilityMeasure Θ))
        {ν' | (ν' : Measure Θ) B ≠ (ν : Measure Θ) B} = 0 := by
      have h_sub : {ν' : ProbabilityMeasure Θ | (ν' : Measure Θ) B ≠ (ν : Measure Θ) B} ⊆
          {ν' | (ν : Measure Θ) B < (ν' : Measure Θ) B} ∪
            {ν' | (ν' : Measure Θ) B < (ν : Measure Θ) B} := by
        intro ν' hne
        rcases lt_trichotomy ((ν : Measure Θ) B) ((ν' : Measure Θ) B) with h1 | h2 | h3
        · exact Or.inl h1
        · exact False.elim (hne h2.symm)
        · exact Or.inr h3
      exact measure_mono_null h_sub (measure_union_null h_gt_zero h_lt_zero)
    exact ae_iff.mpr (by simpa using h_ne_zero)
  have h_ae_eq : ∀ᵐ ν' ∂(P : Measure (ProbabilityMeasure Θ)), ν' = ν := by
    have h_all : ∀ᵐ ν' ∂(P : Measure (ProbabilityMeasure Θ)),
        ∀ idx : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex Θ,
          TauCeti.MeasureTheory.probabilityMeasureCode ν' idx =
            TauCeti.MeasureTheory.probabilityMeasureCode ν idx := by
      rw [ae_all_iff]
      intro idx
      exact Filter.Eventually.mono
        (h_ae_B _ (TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex idx))
        fun ν' hν' ↦ by simpa only [TauCeti.MeasureTheory.probabilityMeasureCode_apply] using hν'
    filter_upwards [h_all] with ν' hν'
    exact TauCeti.MeasureTheory.probabilityMeasureCode_injective (funext hν')
  ext U hU
  rw [Measure.dirac_apply' _ hU]
  by_cases hmem : ν ∈ U
  · rw [Set.indicator_of_mem hmem, Pi.one_apply]
    have hUc0 : (P : Measure (ProbabilityMeasure Θ)) Uᶜ = 0 := by
      have hsub : Uᶜ ⊆ {ν' | ν' ≠ ν} := fun ν' hν' h_eq ↦ hν' (h_eq ▸ hmem)
      exact measure_mono_null hsub (ae_iff.mp h_ae_eq)
    have h1 := measure_add_measure_compl (μ := (P : Measure (ProbabilityMeasure Θ))) hU
    rw [hUc0, add_zero, measure_univ] at h1
    exact h1
  · rw [Set.indicator_of_notMem hmem]
    have hsub : U ⊆ {ν' | ν' ≠ ν} := fun ν' hν' h_eq ↦ hmem (h_eq ▸ hν')
    exact measure_mono_null hsub (ae_iff.mp h_ae_eq)

/-- For any compact subset `M ⊆ Δ(Θ)` on a Polish Borel space `Θ`, the set of extreme points
`exPostExtremePoints M` is a `Gδ` (hence Borel measurable) subset of `Δ(Θ)`. -/
theorem measurableSet_exPostExtremePoints {Θ : Type*}
    [MeasurableSpace Θ] [TopologicalSpace Θ] [PolishSpace Θ] [BorelSpace Θ]
    {M : Set (ProbabilityMeasure Θ)} (hM_comp : IsCompact M) :
    MeasurableSet (exPostExtremePoints M) := by
  have : BorelSpace (ProbabilityMeasure Θ) :=
    TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  let instM : MetricSpace (ProbabilityMeasure Θ) :=
    TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure Θ)
  let nonExtPiece : ℕ → Set (ProbabilityMeasure Θ) := fun n ↦
    {ν ∈ M | ∃ ν₁ ∈ M, ∃ ν₂ ∈ M,
      ∃ α ∈ Set.Icc (1 / (n + 2 : ℝ)) (1 - 1 / (n + 2 : ℝ)),
        (ν : Measure Θ) =
          ENNReal.ofReal α • (ν₁ : Measure Θ) + ENNReal.ofReal (1 - α) • (ν₂ : Measure Θ) ∧
        1 / (n + 2 : ℝ) ≤ dist ν₁ ν₂}
  have h_eq_diff : exPostExtremePoints M = M \ ⋃ n : ℕ, nonExtPiece n := by
    ext ν
    simp only [exPostExtremePoints, nonExtPiece, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_iUnion, not_exists, not_and]
    constructor
    · rintro ⟨hνM, hext⟩
      refine ⟨hνM, fun n _ ν₁ hν₁ ν₂ hν₂ α hα hcomb hdist ↦ ?_⟩
      have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα.1
      have hα_lt1 : α < 1 := lt_of_le_of_lt hα.2 (by
        have hpos : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
        linarith)
      obtain ⟨h1, h2⟩ := hext ν₁ hν₁ ν₂ hν₂ α hα_pos hα_lt1 hcomb
      subst h1 h2
      rw [dist_self] at hdist
      have hpos : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
      linarith
    · rintro ⟨hνM, hnot⟩
      refine ⟨hνM, fun ν₁ hν₁ ν₂ hν₂ α hα0 hα1 hcomb ↦ ?_⟩
      by_contra h_ne
      rw [not_and_or] at h_ne
      have h12 : ν₁ ≠ ν₂ := by
        intro heq
        subst heq
        have hν_eq : ν = ν₁ := by
          apply ProbabilityMeasure.toMeasure_injective
          rw [hcomb, ← add_smul, ← ENNReal.ofReal_add hα0.le (sub_nonneg.mpr hα1.le),
            add_sub_cancel, ENNReal.ofReal_one, one_smul]
        rcases h_ne with h | h <;> exact h hν_eq.symm
      have hd_pos : 0 < dist ν₁ ν₂ := by
        have hne : (dist ν₁ ν₂ = 0) → False := fun h0 ↦
          h12 ((@dist_eq_zero _ instM).mp h0)
        exact lt_of_le_of_ne dist_nonneg (Ne.symm hne)
      obtain ⟨n, hn⟩ := exists_nat_gt (max (max (1 / α) (1 / (1 - α))) (1 / dist ν₁ ν₂))
      have hn2 : (0 : ℝ) < n + 2 := by positivity
      have h_inv_le : 1 / (n + 2 : ℝ) ≤ min (min α (1 - α)) (dist ν₁ ν₂) := by
        have hn_pos : (0 : ℝ) < n := lt_trans (lt_of_lt_of_le (by positivity)
          (le_trans (le_max_left _ _) (le_max_left _ _))) hn
        have hn_lt : (n : ℝ) < n + 2 := by linarith
        refine le_min (le_min ?_ ?_) ?_
        · have h1 : 1 / α < n + 2 :=
            lt_trans (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hn) hn_lt
          have hmul : 1 ≤ α * ((n : ℝ) + 2) := by
            rw [mul_comm]
            exact ((div_lt_iff₀ hα0).mp h1).le
          exact (div_le_iff₀ hn2).mpr hmul
        · have h2 : 1 / (1 - α) < n + 2 :=
            lt_trans (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hn) hn_lt
          have hmul : 1 ≤ (1 - α) * ((n : ℝ) + 2) := by
            rw [mul_comm]
            exact ((div_lt_iff₀ (sub_pos.mpr hα1)).mp h2).le
          exact (div_le_iff₀ hn2).mpr hmul
        · have h3 : 1 / dist ν₁ ν₂ < n + 2 :=
            lt_trans (lt_of_le_of_lt (le_max_right _ _) hn) hn_lt
          have hmul : 1 ≤ dist ν₁ ν₂ * ((n : ℝ) + 2) := by
            rw [mul_comm]
            exact ((div_lt_iff₀ hd_pos).mp h3).le
          exact (div_le_iff₀ hn2).mpr hmul
      exact hnot n hνM ν₁ hν₁ ν₂ hν₂ α
        ⟨le_trans h_inv_le (le_trans (min_le_left _ _) (min_le_left _ _)),
          by linarith [le_trans h_inv_le (le_trans (min_le_left _ _) (min_le_right _ _))]⟩
        hcomb (le_trans h_inv_le (min_le_right _ _))
  rw [h_eq_diff]
  refine hM_comp.isClosed.measurableSet.diff (MeasurableSet.iUnion fun n ↦ ?_)
  let K_n : Set ((ProbabilityMeasure Θ × ProbabilityMeasure Θ) × ℝ) :=
    ((M ×ˢ M) ×ˢ Set.Icc (1 / (n + 2 : ℝ)) (1 - 1 / (n + 2 : ℝ))) ∩
      {p | 1 / (n + 2 : ℝ) ≤ dist p.1.1 p.1.2}
  have hK_comp : IsCompact K_n :=
    ((hM_comp.prod hM_comp).prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (continuous_fst.fst.dist continuous_fst.snd))
  let R_n : Set (((ProbabilityMeasure Θ × ProbabilityMeasure Θ) × ℝ) × ProbabilityMeasure Θ) :=
    (K_n ×ˢ M) ∩
      {q | bcfEval q.2 = q.1.2 • bcfEval q.1.1.1 + (1 - q.1.2) • bcfEval q.1.1.2}
  have hR_comp : IsCompact R_n := by
    refine (hK_comp.prod hM_comp).inter_right
      (isClosed_eq (continuous_bcfEval.comp continuous_snd) ?_)
    have h_f1 : Continuous fun q :
        ((ProbabilityMeasure Θ × ProbabilityMeasure Θ) × ℝ) × ProbabilityMeasure Θ ↦ q.1.2 :=
      continuous_fst.snd
    have h_f2 : Continuous fun q :
        ((ProbabilityMeasure Θ × ProbabilityMeasure Θ) × ℝ) × ProbabilityMeasure Θ ↦
        bcfEval q.1.1.1 :=
      continuous_bcfEval.comp continuous_fst.fst.fst
    have h_f3 : Continuous fun q :
        ((ProbabilityMeasure Θ × ProbabilityMeasure Θ) × ℝ) × ProbabilityMeasure Θ ↦
        bcfEval q.1.1.2 :=
      continuous_bcfEval.comp continuous_fst.fst.snd
    exact (h_f1.smul h_f2).add ((continuous_const.sub h_f1).smul h_f3)
  have h_img : nonExtPiece n = Prod.snd '' R_n := by
    ext ν
    simp only [nonExtPiece, R_n, K_n, Set.mem_image, Set.mem_inter_iff, Set.mem_prod,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hνM, ν₁, hν₁, ν₂, hν₂, α, hα, hcomb, hdist⟩
      have hα0 : 0 ≤ α := le_trans (by positivity) hα.1
      have hα1 : α ≤ 1 := le_trans hα.2 (by
        have hpos : (0 : ℝ) ≤ 1 / (n + 2 : ℝ) := by positivity
        linarith)
      refine ⟨⟨⟨⟨ν₁, ν₂⟩, α⟩, ν⟩,
        ⟨⟨⟨⟨⟨hν₁, hν₂⟩, hα⟩, hdist⟩, hνM⟩, bcfEval_affine ν₁ ν₂ ν hα0 hα1 hcomb⟩, rfl⟩
    · rintro ⟨⟨⟨⟨ν₁, ν₂⟩, α⟩, ν'⟩, ⟨⟨⟨⟨⟨hν₁, hν₂⟩, hα⟩, hdist⟩, hν'M⟩, h_aff⟩, rfl⟩
      have hα0 : 0 ≤ α := le_trans (by positivity) hα.1
      have hα1 : α ≤ 1 := le_trans hα.2 (by
        have hpos : (0 : ℝ) ≤ 1 / (n + 2 : ℝ) := by positivity
        linarith)
      let ν_comb : ProbabilityMeasure Θ :=
        ⟨ENNReal.ofReal α • (ν₁ : Measure Θ) + ENNReal.ofReal (1 - α) • (ν₂ : Measure Θ), by
          refine ⟨?_⟩
          simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
          rw [← ENNReal.ofReal_add hα0 (sub_nonneg.mpr hα1), add_sub_cancel, ENNReal.ofReal_one]⟩
      have h_eq_comb : ν' = ν_comb :=
        bcfEval_injective (h_aff.trans (bcfEval_affine ν₁ ν₂ ν_comb hα0 hα1 rfl).symm)
      exact ⟨hν'M, ν₁, hν₁, ν₂, hν₂, α, hα, congrArg Subtype.val h_eq_comb, hdist⟩
  rw [h_img]
  exact (hR_comp.image continuous_snd).isClosed.measurableSet

/-- If `M ⊆ Δ(Θ)` is compact, then `exPostPermissibleSet M` is sequentially weakly closed
(`pcs.tex`, line 452). -/
lemma isSeqClosedBeliefSet_exPostPermissibleSet {Θ : Type*}
    [MeasurableSpace Θ] [TopologicalSpace Θ] [TopologicalSpace.PseudoMetrizableSpace Θ]
    [OpensMeasurableSpace Θ] [BorelSpace Θ]
    [HereditarilyLindelofSpace (ProbabilityMeasure Θ)]
    [TopologicalSpace.PseudoMetrizableSpace (ProbabilityMeasure Θ)]
    {M : Set (ProbabilityMeasure Θ)} (hM_comp : IsCompact M) :
    IsSeqClosedBeliefSet (exPostPermissibleSet M) := by
  have : BorelSpace (ProbabilityMeasure Θ) :=
    TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  intro u γ hu htend
  have hM_open : IsOpen Mᶜ := hM_comp.isClosed.isOpen_compl
  have h_le := ProbabilityMeasure.le_liminf_measure_open_of_tendsto htend hM_open
  have h_lim : Filter.liminf (fun n ↦ (u n : Measure (ProbabilityMeasure Θ)) Mᶜ) atTop = 0 := by
    have h_eq : (fun n ↦ (u n : Measure (ProbabilityMeasure Θ)) Mᶜ) = fun _ ↦ 0 := funext hu
    rw [h_eq]
    exact liminf_const 0
  rw [h_lim] at h_le
  exact nonpos_iff_eq_zero.mp h_le

/-- If `M ⊆ Δ(Θ)` is compact and measure-convex, then `exPostPermissibleSet M` is downward closed
under Blackwell dominance (`pcs.tex`, line 452). -/
lemma isBlackwellLowerSet_exPostPermissibleSet {Θ : Type*}
    [MeasurableSpace Θ] [TopologicalSpace Θ] [PolishSpace Θ] [BorelSpace Θ]
    {M : Set (ProbabilityMeasure Θ)} (hM_comp : IsCompact M) (hM_conv : IsMeasureConvex M) :
    IsBlackwellLowerSet (exPostPermissibleSet M) := by
  have : BorelSpace (ProbabilityMeasure Θ) :=
    TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  intro γ' γ hγ' hdom
  rcases hdom with ⟨K, ⟨hK_markov, hK_mean⟩, hK_comp⟩
  have : IsMarkovKernel K := hK_markov
  have hMc_meas : MeasurableSet Mᶜ := hM_comp.isClosed.measurableSet.compl
  have h_int_zero : ∫⁻ ν, K ν Mᶜ ∂(γ : Measure (ProbabilityMeasure Θ)) = 0 := by
    rw [← Measure.bind_apply hMc_meas K.aemeasurable, ← hK_comp]
    exact hγ'
  have hae_K_supp : ∀ᵐ ν ∂(γ : Measure (ProbabilityMeasure Θ)), K ν Mᶜ = 0 :=
    (lintegral_eq_zero_iff (K.measurable_coe hMc_meas)).mp h_int_zero
  have hae_in_M : ∀ᵐ ν ∂(γ : Measure (ProbabilityMeasure Θ)), ν ∈ M := by
    filter_upwards [hae_K_supp, hK_mean] with ν hK_supp hmean
    let P_ν : ProbabilityMeasure (ProbabilityMeasure Θ) := ⟨K ν, inferInstance⟩
    have h_bary_eq : (⟨TauCeti.Probability.samplingKernel Θ ∘ₘ
        (P_ν : Measure (ProbabilityMeasure Θ)), inferInstance⟩ : ProbabilityMeasure Θ) = ν :=
      ProbabilityMeasure.toMeasure_injective hmean
    rw [← h_bary_eq]
    exact barycenter_mem_of_isCompact_isMeasureConvex hM_comp hM_conv P_ν hK_supp
  exact ae_iff.mpr hae_in_M

/-- **Proposition 1 (`\label{prp:extreme_points}`, Sufficiency)**: for any compact measure-convex
set `M ⊆ Δ(Θ)`, if `γ ∈ Γ` concentrates on the extreme points of `M` (`γ(ext ℳ) = 1`), then `γ`
belongs to the Blackwell frontier `frontier (exPostPermissibleSet M)` (`pcs.tex`, lines 461–463
and 634–637). -/
theorem mem_frontier_exPostPermissibleSet_of_ae_extremePoints {Θ : Type*}
    [MeasurableSpace Θ] [TopologicalSpace Θ] [PolishSpace Θ] [BorelSpace Θ]
    {M : Set (ProbabilityMeasure Θ)} (hM_comp : IsCompact M) (hM_conv : IsMeasureConvex M)
    {γ : ProbabilityMeasure (ProbabilityMeasure Θ)}
    (hγ_ext : (γ : Measure (ProbabilityMeasure Θ)) (exPostExtremePoints M)ᶜ = 0) :
    γ ∈ frontier (exPostPermissibleSet M) := by
  have : BorelSpace (ProbabilityMeasure Θ) :=
    TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  have hγ_mem : γ ∈ exPostPermissibleSet M :=
    exPostPermissibleSet_mono (exPostExtremePoints_subset M) hγ_ext
  refine mem_frontier_iff.mpr ⟨hγ_mem, ?_⟩
  rintro ⟨γ', hγ'_mem, hdom, h_not_rev⟩
  apply h_not_rev
  rcases hdom with ⟨K, ⟨hK_markov, hK_mean⟩, hK_comp⟩
  have : IsMarkovKernel K := hK_markov
  have hMc_meas : MeasurableSet Mᶜ := hM_comp.isClosed.measurableSet.compl
  have hae_K_supp : ∀ᵐ ν ∂(γ : Measure (ProbabilityMeasure Θ)), K ν Mᶜ = 0 := by
    refine (lintegral_eq_zero_iff (K.measurable_coe hMc_meas)).mp ?_
    rw [← Measure.bind_apply hMc_meas K.aemeasurable, ← hK_comp]
    exact hγ'_mem
  have hae_K_dirac : ∀ᵐ ν ∂(γ : Measure (ProbabilityMeasure Θ)),
      K ν = Measure.dirac ν := by
    filter_upwards [ae_iff.mpr hγ_ext, hae_K_supp, hK_mean]
      with ν hν_ext hK_supp hmean
    let P_ν : ProbabilityMeasure (ProbabilityMeasure Θ) := ⟨K ν, inferInstance⟩
    exact dilation_eq_dirac_of_extremePoint hM_comp hM_conv hν_ext P_ν hK_supp hmean
  have hγ'_eq_γ : γ' = γ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [hK_comp, Measure.bind_congr_right hae_K_dirac, Measure.bind_dirac]
  rw [hγ'_eq_γ]
  exact BlackwellDom.refl γ

end Proposition1

end Papers.arxiv_2511_21196
