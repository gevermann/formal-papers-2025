module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Ene, Huy Le Nguyen, Ta Duy Nguyen,
   Adrian Vladu, "Solving Linear Programs with Differential Privacy", arXiv:2507.10946,
   https://arxiv.org/abs/2507.10946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10946.PrivacyMechanisms
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Probability.Kernel.RadonNikodym

/-!
# Continuous Adaptive Composition via Sub-Probability Rényi Moments

This module provides a unified measure-theoretic adaptive composition framework for both
heterogeneous `(εᵢ, δᵢ)`-differentially private kernels (Dwork–Roth–Vadhan advanced composition,
generalizing `CslibFrontier.Privacy.DifferentialPrivacy.AdvancedComposition` from `PMF` to
arbitrary Markov kernels on countably generated spaces) and exact Gaussian zCDP composition
(Bun–Steinke 2016):

* `ApproxRenyiBound` and `KernelApproxRenyiBound`: approximate Rényi moment bounds via dominated
  sub-probability measures / sub-Markov kernels.
* `ApproxRenyiBound.compProd`: adaptive two-stage composition multiplying Rényi bounds and adding
  failure probabilities `δ₁ + δ₂`.
* `kernelApproxRenyiBound_of_dp`: converts any pointwise symmetric `(ε, δ)`-DP Markov kernel pair
  into a `KernelApproxRenyiBound` with moment bound
  `exp (tanh (ε / 2) · ε (α - 1) + (ε (α - 1))² / 2)`.
* `approxRenyiBound_gaussian` / `kernelApproxRenyiBound_gaussian`: exact Gaussian zCDP moment
  bound `exp (α (α - 1) ‖μ₁ - μ₂‖² / (2 σ²))` with `δ = 0`.
* `ApproxRenyiBound.to_dp_of_exp_quad`: converts quadratic Rényi moment bounds into
  `(ε', δ + δ')`-DP.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace ProbabilityTheory

public section

namespace Papers.arxiv_2507_10946

/-! ### Approximate Rényi Moment Bounds -/

/-- Two measures `μ, ν` satisfy an approximate Rényi moment bound `(δ, B)` if they dominate
sub-probability measures `μ₀ ≤ μ`, `ν₀ ≤ ν` with mass deficit `1 ≤ μ₀ univ + δ`, `μ₀ ≪ ν₀`, and
`∫ (dμ₀ / dν₀)^(t - 1) dμ₀ ≤ B t` for all `t > 1`. -/
def ApproxRenyiBound {R : Type*} [MeasurableSpace R]
    (μ ν : Measure R) (δ : ℝ≥0∞) (B : ℝ → ℝ≥0∞) : Prop :=
  ∃ (μ₀ ν₀ : Measure R),
    μ₀ ≤ μ ∧ ν₀ ≤ ν ∧
    1 ≤ μ₀ Set.univ + δ ∧
    μ₀ ≪ ν₀ ∧
    ∀ t : ℝ, 1 < t → ∫⁻ x, (μ₀.rnDeriv ν₀ x) ^ (t - 1) ∂μ₀ ≤ B t

/-- Pointwise kernel version of `ApproxRenyiBound` with measurable sub-Markov kernels `κ₀ ≤ κ`,
`η₀ ≤ η`. -/
def KernelApproxRenyiBound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (κ η : Kernel α β) (δ : ℝ≥0∞) (B : ℝ → ℝ≥0∞) : Prop :=
  ∃ (κ₀ η₀ : Kernel α β),
    IsFiniteKernel κ₀ ∧ IsFiniteKernel η₀ ∧
    κ₀ ≤ κ ∧ η₀ ≤ η ∧
    (∀ a, 1 ≤ κ₀ a Set.univ + δ) ∧
    (∀ a, κ₀ a ≪ η₀ a) ∧
    ∀ a, ∀ t : ℝ, 1 < t → ∫⁻ b, (κ₀.rnDeriv η₀ a b) ^ (t - 1) ∂(κ₀ a) ≤ B t

/-- Trivial approximate Rényi bound for equal probability measures: `δ = 0` and `B t = 1`. -/
theorem ApproxRenyiBound.refl {R : Type*} [MeasurableSpace R]
    (μ : Measure R) [IsProbabilityMeasure μ] :
    ApproxRenyiBound μ μ 0 (fun _ ↦ 1) := by
  refine ⟨μ, μ, le_rfl, le_rfl, by simp, Measure.AbsolutelyContinuous.rfl, fun t ht ↦ ?_⟩
  have hrn : μ.rnDeriv μ =ᵐ[μ] fun _ ↦ (1 : ℝ≥0∞) := Measure.rnDeriv_self μ
  rw [lintegral_congr_ae (hrn.mono fun x hx ↦ by rw [hx, ENNReal.one_rpow])]
  simp

/-- `ApproxRenyiBound` is preserved under measurable equivalences `e : α ≃ᵐ β`. -/
theorem ApproxRenyiBound.map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {δ : ℝ≥0∞} {B : ℝ → ℝ≥0∞}
    (h : ApproxRenyiBound μ ν δ B) (e : α ≃ᵐ β) :
    ApproxRenyiBound (μ.map e) (ν.map e) δ B := by
  obtain ⟨μ₀, ν₀, hμ₀, hν₀, hmass, hac, hren⟩ := h
  have hμ₀f : IsFiniteMeasure μ₀ := isFiniteMeasure_of_le μ hμ₀
  have hν₀f : IsFiniteMeasure ν₀ := isFiniteMeasure_of_le ν hν₀
  have hν₀map_f : IsFiniteMeasure (ν₀.map e) :=
    Measure.isFiniteMeasure_map ν₀ e
  have hle_map : ∀ {m₁ m₂ : Measure α}, m₁ ≤ m₂ → m₁.map e ≤ m₂.map e := fun hm ↦
    Measure.le_iff.mpr fun S hS ↦ by
      rw [Measure.map_apply e.measurable hS, Measure.map_apply e.measurable hS]
      exact hm _
  have hac_map : μ₀.map e ≪ ν₀.map e := hac.map e.measurable
  let f : β → ℝ≥0∞ := fun b ↦ μ₀.rnDeriv ν₀ (e.symm b)
  have hf_meas : Measurable f := (Measure.measurable_rnDeriv μ₀ ν₀).comp e.symm.measurable
  have hwd : μ₀.map e = (ν₀.map e).withDensity f := by
    ext S hS
    rw [Measure.map_apply e.measurable hS, withDensity_apply _ hS,
        ← lintegral_indicator hS,
        lintegral_map (hf_meas.indicator hS) e.measurable]
    have hind : ∀ a : α, S.indicator f (e a) = (e ⁻¹' S).indicator (μ₀.rnDeriv ν₀) a := by
      intro a
      by_cases ha : e a ∈ S
      · have ha' : a ∈ e ⁻¹' S := ha
        simp [Set.indicator_of_mem ha, Set.indicator_of_mem ha', f]
      · have ha' : a ∉ e ⁻¹' S := ha
        simp [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha']
    simp_rw [hind]
    rw [lintegral_indicator (e.measurable hS), Measure.setLIntegral_rnDeriv hac (e ⁻¹' S)]
  refine ⟨μ₀.map e, ν₀.map e, hle_map hμ₀, hle_map hν₀, ?_, hac_map, fun t ht ↦ ?_⟩
  · rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ]
    exact hmass
  · have hrn : (μ₀.map e).rnDeriv (ν₀.map e) =ᵐ[μ₀.map e] f := by
      refine hac_map ?_
      rw [hwd]
      exact Measure.rnDeriv_withDensity (ν₀.map e) hf_meas
    rw [lintegral_congr_ae (hrn.mono fun b hb ↦ by rw [hb]),
        lintegral_map (hf_meas.pow_const (t - 1)) e.measurable]
    simpa [f] using hren t ht

/-- Monotonicity of `ApproxRenyiBound` in `δ` and `B`. -/
theorem ApproxRenyiBound.mono {R : Type*} [MeasurableSpace R]
    {μ ν : Measure R} {δ₁ δ₂ : ℝ≥0∞} {B₁ B₂ : ℝ → ℝ≥0∞}
    (h : ApproxRenyiBound μ ν δ₁ B₁) (hδ : δ₁ ≤ δ₂) (hB : ∀ t, 1 < t → B₁ t ≤ B₂ t) :
    ApproxRenyiBound μ ν δ₂ B₂ := by
  obtain ⟨μ₀, ν₀, hμ, hν, hm, hac, hren⟩ := h
  exact ⟨μ₀, ν₀, hμ, hν, hm.trans (by gcongr), hac,
    fun t ht ↦ (hren t ht).trans (hB t ht)⟩

/-- Monotonicity of `KernelApproxRenyiBound` in `δ` and `B`. -/
theorem KernelApproxRenyiBound.mono {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {κ η : Kernel α β} {δ₁ δ₂ : ℝ≥0∞} {B₁ B₂ : ℝ → ℝ≥0∞}
    (h : KernelApproxRenyiBound κ η δ₁ B₁) (hδ : δ₁ ≤ δ₂) (hB : ∀ t, 1 < t → B₁ t ≤ B₂ t) :
    KernelApproxRenyiBound κ η δ₂ B₂ := by
  obtain ⟨κ₀, η₀, hκf, hηf, hκ, hη, hm, hac, hren⟩ := h
  exact ⟨κ₀, η₀, hκf, hηf, hκ, hη, fun a ↦ (hm a).trans (by gcongr), hac,
    fun a t ht ↦ (hren a t ht).trans (hB t ht)⟩

/-- **Adaptive two-stage composition** of approximate Rényi moment bounds via `Measure.compProd`. -/
theorem ApproxRenyiBound.compProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ η : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η]
    {δ₁ δ₂ : ℝ≥0∞} {B₁ B₂ : ℝ → ℝ≥0∞}
    (h1 : ApproxRenyiBound μ ν δ₁ B₁) (h2 : KernelApproxRenyiBound κ η δ₂ B₂) :
    ApproxRenyiBound (μ.compProd κ) (ν.compProd η) (δ₁ + δ₂) (fun t ↦ B₁ t * B₂ t) := by
  obtain ⟨μ₀, ν₀, hμ₀, hν₀, hm₁, hac₁, hren₁⟩ := h1
  obtain ⟨κ₀, η₀, hκ₀f, hη₀f, hκ₀, hη₀, hm₂, hac₂, hren₂⟩ := h2
  have hμ₀f : IsFiniteMeasure μ₀ := isFiniteMeasure_of_le μ hμ₀
  have hν₀f : IsFiniteMeasure ν₀ := isFiniteMeasure_of_le ν hν₀
  have hcomp_le : ∀ {m₁ m₂ : Measure α} [IsFiniteMeasure m₁] [IsFiniteMeasure m₂]
      {k₁ k₂ : Kernel α β} [IsFiniteKernel k₁] [IsFiniteKernel k₂],
      m₁ ≤ m₂ → k₁ ≤ k₂ → m₁.compProd k₁ ≤ m₂.compProd k₂ := by
    intro m₁ m₂ _ _ k₁ k₂ _ _ hm hk
    refine Measure.le_iff.mpr fun S hS ↦ ?_
    rw [Measure.compProd_apply hS, Measure.compProd_apply hS]
    calc ∫⁻ a, k₁ a (Prod.mk a ⁻¹' S) ∂m₁
        ≤ ∫⁻ a, k₂ a (Prod.mk a ⁻¹' S) ∂m₁ := lintegral_mono fun a ↦ hk a _
      _ ≤ ∫⁻ a, k₂ a (Prod.mk a ⁻¹' S) ∂m₂ := lintegral_mono' hm le_rfl
  have hac_prod : μ₀.compProd κ₀ ≪ ν₀.compProd η₀ := by
    refine Measure.AbsolutelyContinuous.mk fun S hS hzero ↦ ?_
    rw [Measure.compProd_apply hS] at hzero ⊢
    have hη0 : ∀ᵐ a ∂ν₀, η₀ a (Prod.mk a ⁻¹' S) = 0 :=
      (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS)).mp hzero
    have hη0' : ∀ᵐ a ∂μ₀, η₀ a (Prod.mk a ⁻¹' S) = 0 := hac₁ hη0
    have hκ0 : ∀ᵐ a ∂μ₀, κ₀ a (Prod.mk a ⁻¹' S) = 0 :=
      hη0'.mono fun a ha ↦ hac₂ a ha
    exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS)).mpr hκ0
  have hmass : 1 ≤ (μ₀.compProd κ₀) Set.univ + (δ₁ + δ₂) := by
    have hμ₀_le1 : μ₀ Set.univ ≤ 1 := (hμ₀ Set.univ).trans_eq measure_univ
    have hstep : μ₀ Set.univ ≤ (μ₀.compProd κ₀) Set.univ + δ₂ := by
      calc μ₀ Set.univ = ∫⁻ _ : α, (1 : ℝ≥0∞) ∂μ₀ := by simp
        _ ≤ ∫⁻ a, (κ₀ a Set.univ + δ₂) ∂μ₀ := lintegral_mono fun a ↦ hm₂ a
        _ = (∫⁻ a, κ₀ a Set.univ ∂μ₀) + μ₀ Set.univ * δ₂ := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, mul_comm]
        _ ≤ (μ₀.compProd κ₀) Set.univ + 1 * δ₂ := by
            rw [Measure.compProd_apply MeasurableSet.univ]
            have hpre : ∀ a : α, Prod.mk a ⁻¹' (Set.univ : Set (α × β)) = Set.univ :=
              fun _ ↦ Set.preimage_univ
            simp_rw [hpre]
            gcongr
        _ = (μ₀.compProd κ₀) Set.univ + δ₂ := by rw [one_mul]
    calc (1 : ℝ≥0∞) ≤ μ₀ Set.univ + δ₁ := hm₁
      _ ≤ ((μ₀.compProd κ₀) Set.univ + δ₂) + δ₁ := by gcongr
      _ = (μ₀.compProd κ₀) Set.univ + (δ₁ + δ₂) := by rw [add_assoc, add_comm δ₂ δ₁]
  refine ⟨μ₀.compProd κ₀, ν₀.compProd η₀, hcomp_le hμ₀ hκ₀, hcomp_le hν₀ hη₀,
    hmass, hac_prod, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t - 1 := sub_nonneg.mpr ht.le
  have hrn : (μ₀.compProd κ₀).rnDeriv (ν₀.compProd η₀) =ᵐ[μ₀.compProd κ₀]
      fun p ↦ μ₀.rnDeriv ν₀ p.1 * κ₀.rnDeriv η₀ p.1 p.2 :=
    hac_prod (rnDeriv_measure_compProd μ₀ ν₀ κ₀ η₀)
  have heq : ∫⁻ p, ((μ₀.compProd κ₀).rnDeriv (ν₀.compProd η₀) p) ^ (t - 1) ∂(μ₀.compProd κ₀) =
      ∫⁻ p, (μ₀.rnDeriv ν₀ p.1) ^ (t - 1) * (κ₀.rnDeriv η₀ p.1 p.2) ^ (t - 1)
        ∂(μ₀.compProd κ₀) := by
    refine lintegral_congr_ae (hrn.mono fun p hp ↦ ?_)
    dsimp only at hp ⊢
    rw [hp, ENNReal.mul_rpow_of_nonneg _ _ ht0]
  rw [heq]
  have hmeas_prod : Measurable fun p : α × β ↦
      (μ₀.rnDeriv ν₀ p.1) ^ (t - 1) * (κ₀.rnDeriv η₀ p.1 p.2) ^ (t - 1) :=
    ((Measure.measurable_rnDeriv μ₀ ν₀).comp measurable_fst |>.pow_const (t - 1)).mul
      ((Kernel.measurable_rnDeriv κ₀ η₀).pow_const (t - 1))
  rw [Measure.lintegral_compProd hmeas_prod]
  calc ∫⁻ a, ∫⁻ b, (μ₀.rnDeriv ν₀ a) ^ (t - 1) * (κ₀.rnDeriv η₀ a b) ^ (t - 1) ∂(κ₀ a) ∂μ₀
      = ∫⁻ a, (μ₀.rnDeriv ν₀ a) ^ (t - 1) *
          (∫⁻ b, (κ₀.rnDeriv η₀ a b) ^ (t - 1) ∂(κ₀ a)) ∂μ₀ := by
        refine lintegral_congr fun a ↦ ?_
        exact lintegral_const_mul _ ((Kernel.measurable_rnDeriv_right κ₀ η₀ a).pow_const (t - 1))
    _ ≤ ∫⁻ a, (μ₀.rnDeriv ν₀ a) ^ (t - 1) * B₂ t ∂μ₀ :=
        lintegral_mono fun a ↦ by gcongr; exact hren₂ a t ht
    _ = (∫⁻ a, (μ₀.rnDeriv ν₀ a) ^ (t - 1) ∂μ₀) * B₂ t :=
        lintegral_mul_const _ ((Measure.measurable_rnDeriv μ₀ ν₀).pow_const (t - 1))
    _ ≤ B₁ t * B₂ t := by gcongr; exact hren₁ t ht

/-- Conversion from `ApproxRenyiBound` to `(ε', δ + δ')`-DP via Markov's inequality. -/
theorem ApproxRenyiBound.measure_le_of_rpow {R : Type*} [MeasurableSpace R]
    {μ ν : Measure R} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {δ : ℝ≥0∞} {B : ℝ → ℝ≥0∞} (h : ApproxRenyiBound μ ν δ B)
    {t : ℝ} (ht : 1 < t) (ε' : ℝ) {S : Set R} (hS : MeasurableSet S) :
    μ S ≤ ENNReal.ofReal (Real.exp ε') * ν S +
      (ENNReal.ofReal (Real.exp (-((t - 1) * ε'))) * B t + δ) := by
  obtain ⟨μ₀, ν₀, hμ₀, hν₀, hmass, hac, hren⟩ := h
  have hμ₀_def : μ S ≤ μ₀ S + δ := by
    have h1 : μ S + μ₀ Sᶜ ≤ μ₀ S + μ₀ Sᶜ + δ := by
      calc μ S + μ₀ Sᶜ ≤ μ S + μ Sᶜ := by gcongr
        _ = μ Set.univ := measure_add_measure_compl hS
        _ = 1 := measure_univ
        _ ≤ μ₀ Set.univ + δ := hmass
        _ = μ₀ S + μ₀ Sᶜ + δ := by rw [measure_add_measure_compl hS]
    have hfin : μ₀ Sᶜ ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top μ Sᶜ) (hμ₀ Sᶜ)
    rw [add_right_comm] at h1
    exact (ENNReal.add_le_add_iff_right hfin).mp h1
  set E : ℝ≥0∞ := ENNReal.ofReal (Real.exp ε')
  set G : Set R := {x | μ₀.rnDeriv ν₀ x ≤ E}
  have hG : MeasurableSet G := measurableSet_le (Measure.measurable_rnDeriv μ₀ ν₀) measurable_const
  have hsplit : μ₀ S ≤ μ₀ (S ∩ G) + μ₀ (S ∩ Gᶜ) := by
    calc μ₀ S ≤ μ₀ ((S ∩ G) ∪ (S ∩ Gᶜ)) :=
          measure_mono fun x hx ↦ by
            by_cases hxg : x ∈ G
            · exact Or.inl ⟨hx, hxg⟩
            · exact Or.inr ⟨hx, hxg⟩
      _ ≤ μ₀ (S ∩ G) + μ₀ (S ∩ Gᶜ) := measure_union_le _ _
  have hgood : μ₀ (S ∩ G) ≤ E * ν S := by
    have hμ₀f : IsFiniteMeasure μ₀ := isFiniteMeasure_of_le μ hμ₀
    have hν₀f : IsFiniteMeasure ν₀ := isFiniteMeasure_of_le ν hν₀
    rw [← Measure.setLIntegral_rnDeriv hac (S ∩ G)]
    calc ∫⁻ x in S ∩ G, μ₀.rnDeriv ν₀ x ∂ν₀
        ≤ ∫⁻ _ in S ∩ G, E ∂ν₀ := setLIntegral_mono' (hS.inter hG) fun x hx ↦ hx.2
      _ = E * ν₀ (S ∩ G) := setLIntegral_const _ _
      _ ≤ E * ν (S ∩ G) := by gcongr
      _ ≤ E * ν S := by gcongr; exact Set.inter_subset_left
  have hbad : μ₀ (S ∩ Gᶜ) ≤ ENNReal.ofReal (Real.exp (-((t - 1) * ε'))) * B t := by
    have ht0 : 0 < t - 1 := sub_pos.mpr ht
    have hmarkov : ENNReal.ofReal (Real.exp ((t - 1) * ε')) * μ₀ (S ∩ Gᶜ) ≤ B t := by
      calc ENNReal.ofReal (Real.exp ((t - 1) * ε')) * μ₀ (S ∩ Gᶜ)
          = ∫⁻ _ in S ∩ Gᶜ, ENNReal.ofReal (Real.exp ((t - 1) * ε')) ∂μ₀ :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in S ∩ Gᶜ, (μ₀.rnDeriv ν₀ x) ^ (t - 1) ∂μ₀ := by
            refine setLIntegral_mono' (hS.inter hG.compl) fun x hx ↦ ?_
            have hxgt : E < μ₀.rnDeriv ν₀ x := not_le.mp hx.2
            have hpow : E ^ (t - 1) = ENNReal.ofReal (Real.exp ((t - 1) * ε')) := by
              dsimp only [E]
              rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos ε'), ← Real.exp_mul, mul_comm]
            rw [← hpow]
            exact ENNReal.rpow_le_rpow hxgt.le ht0.le
        _ ≤ ∫⁻ x, (μ₀.rnDeriv ν₀ x) ^ (t - 1) ∂μ₀ := setLIntegral_le_lintegral _ _
        _ ≤ B t := hren t ht
    have hinv : ENNReal.ofReal (Real.exp (-((t - 1) * ε'))) *
        ENNReal.ofReal (Real.exp ((t - 1) * ε')) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, ENNReal.ofReal_one]
    calc μ₀ (S ∩ Gᶜ)
        = (ENNReal.ofReal (Real.exp (-((t - 1) * ε'))) *
            ENNReal.ofReal (Real.exp ((t - 1) * ε'))) * μ₀ (S ∩ Gᶜ) := by rw [hinv, one_mul]
      _ = ENNReal.ofReal (Real.exp (-((t - 1) * ε'))) *
            (ENNReal.ofReal (Real.exp ((t - 1) * ε')) * μ₀ (S ∩ Gᶜ)) := by rw [mul_assoc]
      _ ≤ ENNReal.ofReal (Real.exp (-((t - 1) * ε'))) * B t := by gcongr
  calc μ S ≤ μ₀ S + δ := hμ₀_def
    _ ≤ (μ₀ (S ∩ G) + μ₀ (S ∩ Gᶜ)) + δ := by gcongr
    _ ≤ (E * ν S + ENNReal.ofReal (Real.exp (-((t - 1) * ε'))) * B t) + δ := by gcongr
    _ = E * ν S + (ENNReal.ofReal (Real.exp (-((t - 1) * ε'))) * B t + δ) := by rw [add_assoc]

/-- Quadratic-exponent Rényi bound conversion to `(C₁ + √(2 C₂ log(1/δ')), δ + δ')`-DP. -/
theorem ApproxRenyiBound.to_dp_of_exp_quad {R : Type*} [MeasurableSpace R]
    {μ ν : Measure R} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {δ : ℝ≥0∞} {B : ℝ → ℝ≥0∞} {C₁ C₂ δ' : ℝ}
    (hC₂ : 0 < C₂) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1)
    (h : ApproxRenyiBound μ ν δ B)
    (hB : ∀ t : ℝ, 1 < t →
      B t ≤ ENNReal.ofReal (Real.exp (C₁ * (t - 1) + C₂ * (t - 1) ^ 2 / 2)))
    {S : Set R} (hS : MeasurableSet S) :
    μ S ≤ ENNReal.ofReal (Real.exp (C₁ + Real.sqrt (2 * C₂ * Real.log (1 / δ')))) * ν S +
      (ENNReal.ofReal δ' + δ) := by
  rcases hδ'1.eq_or_lt with rfl | hδ'lt
  · calc μ S ≤ 1 := prob_le_one
      _ = ENNReal.ofReal (1 : ℝ) := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal 1 + δ := le_self_add
      _ ≤ _ := le_add_self
  have hlog : 0 < Real.log (1 / δ') := Real.log_pos ((one_lt_div hδ'0).mpr hδ'lt)
  set s : ℝ := Real.sqrt (2 * Real.log (1 / δ') / C₂)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  set t : ℝ := 1 + s
  have ht : 1 < t := by dsimp only [t]; linarith
  have htsub : t - 1 = s := by dsimp only [t]; ring
  set ε' : ℝ := C₁ + Real.sqrt (2 * C₂ * Real.log (1 / δ'))
  refine (h.measure_le_of_rpow ht ε' hS).trans ?_
  gcongr
  calc ENNReal.ofReal (Real.exp (-((t - 1) * ε'))) * B t
      ≤ ENNReal.ofReal (Real.exp (-((t - 1) * ε'))) *
          ENNReal.ofReal (Real.exp (C₁ * (t - 1) + C₂ * (t - 1) ^ 2 / 2)) := by
        gcongr; exact hB t ht
    _ = ENNReal.ofReal (Real.exp (-((t - 1) * ε') + (C₁ * (t - 1) + C₂ * (t - 1) ^ 2 / 2))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    _ = ENNReal.ofReal δ' := by
        congr 1
        have hsq : s ^ 2 = 2 * Real.log (1 / δ') / C₂ := Real.sq_sqrt (by positivity)
        have hprod : s * Real.sqrt (2 * C₂ * Real.log (1 / δ')) = 2 * Real.log (1 / δ') := by
          dsimp only [s]
          rw [← Real.sqrt_mul (by positivity)]
          have hmul : 2 * Real.log (1 / δ') / C₂ * (2 * C₂ * Real.log (1 / δ')) =
              (2 * Real.log (1 / δ')) ^ 2 := by field_simp
          rw [hmul, Real.sqrt_sq (by linarith)]
        have hexp_arg : -((t - 1) * ε') + (C₁ * (t - 1) + C₂ * (t - 1) ^ 2 / 2) =
            Real.log δ' := by
          rw [htsub]
          dsimp only [ε']
          have hterm1 : C₂ * s ^ 2 / 2 = Real.log (1 / δ') := by
            rw [hsq]; field_simp
          have hlog_inv : Real.log (1 / δ') = -Real.log δ' := by
            rw [one_div, Real.log_inv]
          linarith [hprod, hterm1, hlog_inv]
        rw [hexp_arg, Real.exp_log hδ'0]

/-! ### Exact Gaussian zCDP Rényi Moment Bound -/

/-- Exact Gaussian Rényi moment identity and absolute continuity helper. -/
private theorem gaussian_ac_and_renyiMoment {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : 0 < σ) :
    ((gaussianNoise d σ).map (μ₁ + ·) ≪ (gaussianNoise d σ).map (μ₂ + ·)) ∧
    ∀ t : ℝ, 1 < t →
      ∫⁻ x, (((gaussianNoise d σ).map (μ₁ + ·)).rnDeriv
          ((gaussianNoise d σ).map (μ₂ + ·)) x) ^ (t - 1)
          ∂((gaussianNoise d σ).map (μ₁ + ·)) =
        ENNReal.ofReal (Real.exp (t * (t - 1) * ‖μ₁ - μ₂‖ ^ 2 / (2 * σ ^ 2))) := by
  let P₁ := (gaussianNoise d σ).map (μ₁ + ·)
  let P₂ := (gaussianNoise d σ).map (μ₂ + ·)
  let c : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  let p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun μ z ↦ ENNReal.ofReal (c * Real.exp (-‖z - μ‖ ^ 2 / (2 * σ ^ 2)))
  have hwd : ∀ μ : EuclideanSpace ℝ (Fin d),
      (gaussianNoise d σ).map (μ + ·) = volume.withDensity (p μ) := fun μ ↦ by
    rw [← gaussianMechanism_eq_map (fun _ : Unit ↦ μ) σ ()]
    exact gaussianMechanism_eq_withDensity (fun _ : Unit ↦ μ) hσ.ne' ()
  have hp_meas : ∀ μ, Measurable (p μ) := by
    intro μ; dsimp only [p]; fun_prop
  have hp_pos : ∀ μ z, 0 < p μ z := fun μ z ↦
    ENNReal.ofReal_pos.mpr (mul_pos hc_pos (Real.exp_pos _))
  have hvol_ac : ∀ μ, volume ≪ (gaussianNoise d σ).map (μ + ·) := by
    intro μ
    rw [hwd μ]
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
    rw [withDensity_apply _ hs] at h0
    have hae : ∀ᵐ z ∂volume.restrict s, p μ z = 0 :=
      (lintegral_eq_zero_iff (hp_meas μ)).mp h0
    have hfalse : ∀ᵐ z ∂volume.restrict s, False :=
      hae.mono fun z hz ↦ (hp_pos μ z).ne' hz
    have hnull := ae_iff.mp hfalse
    simpa [Measure.restrict_apply_univ] using hnull
  have hac : P₁ ≪ P₂ := by
    change (gaussianNoise d σ).map (μ₁ + ·) ≪ (gaussianNoise d σ).map (μ₂ + ·)
    rw [hwd μ₁]
    exact (withDensity_absolutelyContinuous volume (p μ₁)).trans (hvol_ac μ₂)
  refine ⟨hac, fun t _ ↦ ?_⟩
  have hP1 : P₁ = volume.withDensity (p μ₁) := hwd μ₁
  have hP2 : P₂ = volume.withDensity (p μ₂) := hwd μ₂
  have hrn : P₁.rnDeriv P₂ =ᵐ[volume] fun z ↦ p μ₁ z / p μ₂ z := by
    have h1 := Measure.rnDeriv_withDensity volume (hp_meas μ₁)
    have h2 := Measure.rnDeriv_withDensity volume (hp_meas μ₂)
    have hdiv := Measure.rnDeriv_eq_div (ξ := volume) (μ := P₁) (ν := P₂)
      (by rw [hP1]; exact withDensity_absolutelyContinuous _ _)
      (by rw [hP2]; exact withDensity_absolutelyContinuous _ _)
    filter_upwards [hvol_ac μ₂ hdiv, h1, h2] with z hdz h1z h2z
    rw [hdz, hP1, hP2, h1z, h2z]
  have hP1_ac : P₁ ≪ volume := by
    rw [hP1]; exact withDensity_absolutelyContinuous _ _
  have hrn_P1 : P₁.rnDeriv P₂ =ᵐ[P₁] fun z ↦ p μ₁ z / p μ₂ z := hP1_ac hrn
  change ∫⁻ z, (P₁.rnDeriv P₂ z) ^ (t - 1) ∂P₁ = _
  have hpow_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ (p μ₁ z / p μ₂ z) ^ (t - 1)) :=
    ((hp_meas μ₁).div (hp_meas μ₂)).pow_const (t - 1)
  have hcongr : ∫⁻ z, (P₁.rnDeriv P₂ z) ^ (t - 1) ∂P₁ =
      ∫⁻ z, (p μ₁ z / p μ₂ z) ^ (t - 1) ∂P₁ :=
    lintegral_congr_ae (hrn_P1.mono fun z hz ↦ by simp only [hz])
  rw [hcongr, hP1, lintegral_withDensity_eq_lintegral_mul volume (hp_meas μ₁) hpow_meas]
  set μStar : EuclideanSpace ℝ (Fin d) := μ₁ + (t - 1) • (μ₁ - μ₂)
  have hpt : ∀ z : EuclideanSpace ℝ (Fin d),
      p μ₁ z * (p μ₁ z / p μ₂ z) ^ (t - 1) =
        ENNReal.ofReal (Real.exp (t * (t - 1) * ‖μ₁ - μ₂‖ ^ 2 / (2 * σ ^ 2))) * p μStar z := by
    intro z
    have hpos1 : 0 < c * Real.exp (-‖z - μ₁‖ ^ 2 / (2 * σ ^ 2)) :=
      mul_pos hc_pos (Real.exp_pos _)
    have hpos2 : 0 < c * Real.exp (-‖z - μ₂‖ ^ 2 / (2 * σ ^ 2)) :=
      mul_pos hc_pos (Real.exp_pos _)
    dsimp only [p]
    rw [← ENNReal.ofReal_div_of_pos hpos2,
        ENNReal.ofReal_rpow_of_pos (div_pos hpos1 hpos2),
        ← ENNReal.ofReal_mul hpos1.le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [mul_div_mul_left _ _ hc_pos.ne', ← Real.exp_sub, ← Real.exp_mul,
        mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
    congr 2
    set u := z - μ₁
    set v := μ₁ - μ₂
    have hz2 : z - μ₂ = u + v := by dsimp only [u, v]; abel
    have hzs : z - μStar = u - (t - 1) • v := by dsimp only [u, v, μStar]; abel
    rw [hz2, hzs, norm_add_sq_real u v, norm_sub_sq_real u ((t - 1) • v), norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    have hden : (2 * σ ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hcongr2 : ∫⁻ z, (p μ₁ * fun z ↦ (p μ₁ z / p μ₂ z) ^ (t - 1)) z ∂volume =
      ∫⁻ z, ENNReal.ofReal (Real.exp (t * (t - 1) * ‖μ₁ - μ₂‖ ^ 2 / (2 * σ ^ 2))) *
        p μStar z ∂volume :=
    lintegral_congr fun z ↦ hpt z
  rw [hcongr2, lintegral_const_mul _ (hp_meas μStar)]
  have hprob : ∫⁻ z, p μStar z ∂volume = 1 := by
    have h1 : ((gaussianNoise d σ).map (μStar + ·)) Set.univ = 1 := measure_univ
    rw [hwd μStar, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1
  rw [hprob, mul_one]

/-- Exact Rényi moment bound for two `d`-dimensional isotropic Gaussians `N(μ₁, σ² I)` and
`N(μ₂, σ² I)` (`σ > 0`): for every `t > 1`,
`∫ (dP₁ / dP₂)^(t - 1) dP₁ = exp (t (t - 1) ‖μ₁ - μ₂‖² / (2 σ²))`. -/
theorem approxRenyiBound_gaussian {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : 0 < σ) :
    ApproxRenyiBound
      ((gaussianNoise d σ).map (μ₁ + ·))
      ((gaussianNoise d σ).map (μ₂ + ·))
      0
      (fun t ↦ ENNReal.ofReal (Real.exp (t * (t - 1) * ‖μ₁ - μ₂‖ ^ 2 / (2 * σ ^ 2)))) := by
  obtain ⟨hac, hmom⟩ := gaussian_ac_and_renyiMoment μ₁ μ₂ hσ
  exact ⟨_, _, le_rfl, le_rfl, by simp, hac, fun t ht ↦ (hmom t ht).le⟩

/-- Kernel version of `approxRenyiBound_gaussian`: if `f₁, f₂ : α → EuclideanSpace ℝ (Fin d)` are
measurable with `∀ a, ‖f₁ a - f₂ a‖ ≤ Δ`, the corresponding Gaussian kernels satisfy
`KernelApproxRenyiBound` with `δ = 0` and `B t = exp (t (t - 1) Δ² / (2 σ²))`. -/
theorem kernelApproxRenyiBound_gaussian {α : Type*} [MeasurableSpace α] {d : ℕ}
    [MeasurableSpace.CountableOrCountablyGenerated α (EuclideanSpace ℝ (Fin d))]
    {f₁ f₂ : α → EuclideanSpace ℝ (Fin d)} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    {σ Δ : ℝ} (hσ : 0 < σ) (hΔ : ∀ a, ‖f₁ a - f₂ a‖ ≤ Δ) :
    KernelApproxRenyiBound
      (Kernel.deterministic f₁ hf₁ |>.compProd (Kernel.const _ (gaussianNoise d σ))
        |>.map (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + p.2))
      (Kernel.deterministic f₂ hf₂ |>.compProd (Kernel.const _ (gaussianNoise d σ))
        |>.map (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + p.2))
      0
      (fun t ↦ ENNReal.ofReal (Real.exp (t * (t - 1) * Δ ^ 2 / (2 * σ ^ 2)))) := by
  let κ : Kernel α (EuclideanSpace ℝ (Fin d)) :=
    (Kernel.deterministic f₁ hf₁ |>.compProd (Kernel.const _ (gaussianNoise d σ))
      |>.map (fun p ↦ p.1 + p.2))
  let η : Kernel α (EuclideanSpace ℝ (Fin d)) :=
    (Kernel.deterministic f₂ hf₂ |>.compProd (Kernel.const _ (gaussianNoise d σ))
      |>.map (fun p ↦ p.1 + p.2))
  have hκ_apply : ∀ a, κ a = (gaussianNoise d σ).map (f₁ a + ·) := by
    intro a
    ext s hs
    have hadd : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p.1 + p.2) := continuous_add.measurable
    rw [Kernel.map_apply' _ hadd a hs,
        Kernel.compProd_apply (hadd hs),
        Kernel.deterministic_apply]
    simp only [Kernel.const_apply]
    rw [lintegral_dirac' _ (measurable_measure_prodMk_left (hadd hs)),
        Measure.map_apply (measurable_const_add (f₁ a)) hs]
    rfl
  have hη_apply : ∀ a, η a = (gaussianNoise d σ).map (f₂ a + ·) := by
    intro a
    ext s hs
    have hadd : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p.1 + p.2) := continuous_add.measurable
    rw [Kernel.map_apply' _ hadd a hs,
        Kernel.compProd_apply (hadd hs),
        Kernel.deterministic_apply]
    simp only [Kernel.const_apply]
    rw [lintegral_dirac' _ (measurable_measure_prodMk_left (hadd hs)),
        Measure.map_apply (measurable_const_add (f₂ a)) hs]
    rfl
  have hκ_markov : IsMarkovKernel κ := by
    refine ⟨fun a ↦ ?_⟩
    rw [hκ_apply a]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_const_add (f₁ a)).aemeasurable).mpr
      inferInstance
  have hη_markov : IsMarkovKernel η := by
    refine ⟨fun a ↦ ?_⟩
    rw [hη_apply a]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_const_add (f₂ a)).aemeasurable).mpr
      inferInstance
  refine ⟨κ, η, inferInstance, inferInstance, le_rfl, le_rfl, fun a ↦ by simp,
    fun a ↦ by rw [hκ_apply a, hη_apply a]; exact (gaussian_ac_and_renyiMoment (f₁ a) (f₂ a) hσ).1,
    fun a t ht ↦ ?_⟩
  obtain ⟨hac, hmom⟩ := gaussian_ac_and_renyiMoment (f₁ a) (f₂ a) hσ
  have hkrn : κ.rnDeriv η a =ᵐ[κ a] (κ a).rnDeriv (η a) := by
    have hac' : κ a ≪ η a := by rw [hκ_apply a, hη_apply a]; exact hac
    exact hac' (Kernel.rnDeriv_eq_rnDeriv_measure)
  rw [lintegral_congr_ae (hkrn.mono fun b hb ↦ by rw [hb]), hκ_apply a, hη_apply a, hmom t ht]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hsq : ‖f₁ a - f₂ a‖ ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hΔ a) 2
  have htpos : 0 ≤ t * (t - 1) := mul_nonneg (by linarith) (by linarith)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq htpos) (by positivity)

/-! ### Continuous Advanced Composition from `(ε, δ)`-DP Kernels -/

/-- Chord bound for `x ↦ x^(1 + s)` on `[E⁻¹, E]`
(adapted from `CslibFrontier.Privacy.PrivacyLoss`). -/
private theorem chord_rpow_le {E s P Q : ℝ} (hE : 1 < E) (hs : 0 ≤ s) (hP : 0 < P)
    (hQ : 0 < Q) (hPQ : P ≤ E * Q) (hQP : Q ≤ E * P) :
    P * (P / Q) ^ s + (E ^ s - (E ^ s)⁻¹) / (E - E⁻¹) * Q ≤
      (E * E ^ s - (E * E ^ s)⁻¹) / (E - E⁻¹) * P := by
  have hE0 : 0 < E := by linarith
  have hEinv : E⁻¹ < E := (inv_lt_one_of_one_lt₀ hE).trans hE
  have hD : 0 < E - E⁻¹ := sub_pos.mpr hEinv
  have hw0 : 0 < P / Q := div_pos hP hQ
  have hwle : P / Q ≤ E := (div_le_iff₀ hQ).2 hPQ
  have hwge : E⁻¹ ≤ P / Q := (le_div_iff₀ hQ).2 ((inv_mul_le_iff₀ hE0).2 hQP)
  have ha : 0 ≤ (E - P / Q) / (E - E⁻¹) := div_nonneg (by linarith) hD.le
  have hb : 0 ≤ (P / Q - E⁻¹) / (E - E⁻¹) := div_nonneg (by linarith) hD.le
  have hab : (E - P / Q) / (E - E⁻¹) + (P / Q - E⁻¹) / (E - E⁻¹) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hD.ne']; ring
  have hconv := (convexOn_rpow (p := 1 + s) (by linarith)).2
    (Set.mem_Ici.mpr (inv_pos.mpr hE0).le) (Set.mem_Ici.mpr hE0.le) ha hb hab
  have hcomb : (E - P / Q) / (E - E⁻¹) * E⁻¹ + (P / Q - E⁻¹) / (E - E⁻¹) * E = P / Q := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD.ne']; ring
  simp only [smul_eq_mul] at hconv
  rw [hcomb, Real.rpow_add hw0, Real.rpow_one, Real.rpow_add (inv_pos.mpr hE0),
      Real.rpow_one, Real.rpow_add hE0, Real.rpow_one, Real.inv_rpow hE0.le] at hconv
  rw [show P * (P / Q) ^ s = Q * (P / Q * (P / Q) ^ s) by field_simp]
  calc Q * (P / Q * (P / Q) ^ s) + (E ^ s - (E ^ s)⁻¹) / (E - E⁻¹) * Q
      ≤ Q * ((E - P / Q) / (E - E⁻¹) * (E⁻¹ * (E ^ s)⁻¹) +
          (P / Q - E⁻¹) / (E - E⁻¹) * (E * E ^ s)) +
          (E ^ s - (E ^ s)⁻¹) / (E - E⁻¹) * Q := by gcongr
    _ = (E * E ^ s - (E * E ^ s)⁻¹) / (E - E⁻¹) * P := by
        generalize hDdef : E - E⁻¹ = D at *
        have hD0 : D ≠ 0 := hD.ne'
        field_simp; ring

/-- Continuous single-round Rényi moment bound for a pair of `ε`-close densities `p, q` with
`∫ p ≤ ∫ q ≤ 1`. -/
theorem lintegral_rpow_le_exp_of_le_mul {R : Type*} [MeasurableSpace R] (μBase : Measure R)
    {p q : R → ℝ≥0∞} (hp : Measurable p) (hq : Measurable q)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : 1 ≤ t)
    (hpq : ∀ x, p x ≤ ENNReal.ofReal (Real.exp ε) * q x)
    (hqp : ∀ x, q x ≤ ENNReal.ofReal (Real.exp ε) * p x)
    (hsum : ∫⁻ x, p x ∂μBase ≤ ∫⁻ x, q x ∂μBase) (hfin : ∫⁻ x, q x ∂μBase ≤ 1) :
    ∫⁻ x, p x * (p x / q x) ^ (t - 1) ∂μBase ≤
      ENNReal.ofReal (Real.exp (Real.tanh (ε / 2) * (ε * (t - 1)) +
        (ε * (t - 1)) ^ 2 / 2)) := by
  have hfinq : ∫⁻ x, q x ∂μBase ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hfin
  have hfinp : ∫⁻ x, p x ∂μBase ≠ ⊤ := ne_top_of_le_ne_top hfinq hsum
  have hp1 : ∫⁻ x, p x ∂μBase ≤ 1 := hsum.trans hfin
  set s : ℝ := t - 1
  have hs : 0 ≤ s := sub_nonneg.mpr ht
  have hmain : ∫⁻ x, p x * (p x / q x) ^ s ∂μBase ≤
      ENNReal.ofReal (Real.cosh (ε * s) + Real.tanh (ε / 2) * Real.sinh (ε * s)) *
        ∫⁻ x, p x ∂μBase := by
    rw [Real.tanh_half_eq_exp_sub_one_div]
    rcases hε.eq_or_lt with rfl | hεpos
    · have heq : ∀ x, p x = q x := fun x ↦ le_antisymm
        (by simpa using hpq x) (by simpa using hqp x)
      simp only [zero_mul, Real.cosh_zero, Real.sinh_zero, mul_zero, add_zero, ENNReal.ofReal_one,
        one_mul]
      refine lintegral_mono fun x ↦ ?_
      rw [heq x]
      rcases eq_or_ne (q x) 0 with h0 | h0
      · simp [h0]
      · rcases eq_or_ne (q x) ⊤ with htop | htop
        · simp [htop]
        · rw [ENNReal.div_self h0 htop, ENNReal.one_rpow, mul_one]
    set E := Real.exp ε
    have hE : 1 < E := Real.one_lt_exp_iff.mpr hεpos
    have hEinv : E⁻¹ < E := (inv_lt_one_of_one_lt₀ hE).trans hE
    have hD : 0 < E - E⁻¹ := sub_pos.mpr hEinv
    set Y := (E ^ s - (E ^ s)⁻¹) / (E - E⁻¹)
    set A := (E * E ^ s - (E * E ^ s)⁻¹) / (E - E⁻¹)
    have hF1 : 1 ≤ E ^ s := Real.one_le_rpow hE.le hs
    have hEF1 : 1 ≤ E * E ^ s := one_le_mul_of_one_le_of_one_le hE.le hF1
    have hY : 0 ≤ Y := div_nonneg (sub_nonneg.mpr ((inv_le_one_of_one_le₀ hF1).trans hF1)) hD.le
    have hA : 0 ≤ A := div_nonneg (sub_nonneg.mpr ((inv_le_one_of_one_le₀ hEF1).trans hEF1)) hD.le
    have hq_ae : ∀ᵐ x ∂μBase, q x ≠ ⊤ := ae_lt_top hq hfinq |>.mono fun _ hx ↦ hx.ne
    have hpt : ∀ᵐ x ∂μBase, p x * (p x / q x) ^ s + ENNReal.ofReal Y * q x ≤
        ENNReal.ofReal A * p x := by
      refine hq_ae.mono fun x hqtop ↦ ?_
      have hptop : p x ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hqtop)
        (hpq x)
      rcases eq_or_ne (q x) 0 with hq0 | hq0
      · have hp0 : p x = 0 := by simpa [hq0] using hpq x
        simp [hp0, hq0]
      have hp0 : p x ≠ 0 := fun hp0 ↦ hq0 (by simpa [hp0] using hqp x)
      have hP : 0 < (p x).toReal := ENNReal.toReal_pos hp0 hptop
      have hQ : 0 < (q x).toReal := ENNReal.toReal_pos hq0 hqtop
      have hPQ : (p x).toReal ≤ E * (q x).toReal := by
        have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hqtop) (hpq x)
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1
      have hQP : (q x).toReal ≤ E * (p x).toReal := by
        have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hptop) (hqp x)
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1
      have hreal := chord_rpow_le hE hs hP hQ hPQ hQP
      have hLHS : p x * (p x / q x) ^ s + ENNReal.ofReal Y * q x =
          ENNReal.ofReal ((p x).toReal * ((p x).toReal / (q x).toReal) ^ s + Y * (q x).toReal) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul hP.le, ENNReal.ofReal_mul hY,
            ← ENNReal.ofReal_rpow_of_pos (div_pos hP hQ),
            ENNReal.ofReal_div_of_pos hQ,
            ENNReal.ofReal_toReal hptop, ENNReal.ofReal_toReal hqtop]
      have hRHS : ENNReal.ofReal A * p x = ENNReal.ofReal (A * (p x).toReal) := by
        rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_toReal hptop]
      rw [hLHS, hRHS]
      exact ENNReal.ofReal_le_ofReal hreal
    have hsum' : (∫⁻ x, p x * (p x / q x) ^ s ∂μBase) + ENNReal.ofReal Y * ∫⁻ x, p x ∂μBase ≤
        ENNReal.ofReal A * ∫⁻ x, p x ∂μBase := by
      calc (∫⁻ x, p x * (p x / q x) ^ s ∂μBase) + ENNReal.ofReal Y * ∫⁻ x, p x ∂μBase
          ≤ (∫⁻ x, p x * (p x / q x) ^ s ∂μBase) + ENNReal.ofReal Y * ∫⁻ x, q x ∂μBase := by gcongr
        _ = ∫⁻ x, (p x * (p x / q x) ^ s + ENNReal.ofReal Y * q x) ∂μBase := by
            rw [← lintegral_const_mul _ hq,
                ← lintegral_add_left (f := fun x ↦ p x * (p x / q x) ^ s)
                  (hp.mul ((hp.div hq).pow_const s))]
        _ ≤ ∫⁻ x, ENNReal.ofReal A * p x ∂μBase := lintegral_mono_ae hpt
        _ = ENNReal.ofReal A * ∫⁻ x, p x ∂μBase := lintegral_const_mul _ hp
    calc ∫⁻ x, p x * (p x / q x) ^ s ∂μBase
        ≤ ENNReal.ofReal A * ∫⁻ x, p x ∂μBase - ENNReal.ofReal Y * ∫⁻ x, p x ∂μBase :=
          ENNReal.le_sub_of_add_le_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinp) hsum'
      _ = ENNReal.ofReal (A - Y) * ∫⁻ x, p x ∂μBase := by
          rw [ENNReal.ofReal_sub _ hY, ENNReal.sub_mul fun _ _ ↦ hfinp]
      _ = _ := by
          congr 2
          dsimp only [A, Y]
          rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, Real.exp_mul,
              ← sub_div, div_eq_iff hD.ne']
          have hE1 : E + 1 ≠ 0 := by positivity
          have hEs : E ^ s ≠ 0 := (Real.rpow_pos_of_pos (Real.exp_pos ε) s).ne'
          have hE0 : E ≠ 0 := (Real.exp_pos ε).ne'
          field_simp
          ring
  calc ∫⁻ x, p x * (p x / q x) ^ s ∂μBase
      ≤ ENNReal.ofReal (Real.cosh (ε * s) + Real.tanh (ε / 2) * Real.sinh (ε * s)) *
          ∫⁻ x, p x ∂μBase := hmain
    _ ≤ ENNReal.ofReal (Real.exp (Real.tanh (ε / 2) * (ε * s) + (ε * s) ^ 2 / 2)) * 1 := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hp1
        exact Real.cosh_add_mul_sinh_le_exp
          (Real.tanh_nonneg_iff.mpr (by linarith)) (mul_nonneg hε hs)
    _ = ENNReal.ofReal (Real.exp (Real.tanh (ε / 2) * (ε * s) + (ε * s) ^ 2 / 2)) := mul_one _

/-- Pointwise sub-probability clamping helper matching `CslibFrontier.Probability.HockeyStick`. -/
private theorem min_le_mul_min_ennreal {c : ℝ≥0∞} (hc : 1 ≤ c) (x y : ℝ≥0∞) :
    min y (c * x) ≤ c * min x (c * y) := by
  rcases le_total x (c * y) with h | h
  · simpa only [min_eq_left h] using min_le_right y (c * x)
  · simpa only [min_eq_right h] using (min_le_left y (c * x)).trans
      ((le_mul_of_one_le_left' hc).trans (le_mul_of_one_le_left' hc))

/-- Clamping density `f` at `c * g` loses at most `δ` mass under `(c, δ)`-hockey-stick bound. -/
private theorem clamp_mass_ge {β : Type*} [MeasurableSpace β]
    {μBase μ ν : Measure β} [IsProbabilityMeasure μ]
    {f g : β → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hμ : μBase.withDensity f = μ) (hν : μBase.withDensity g = ν)
    {c δ : ℝ≥0∞} (hdp : ∀ ⦃S : Set β⦄, MeasurableSet S → μ S ≤ c * ν S + δ) :
    1 ≤ (∫⁻ b, min (f b) (c * g b) ∂μBase) + δ := by
  set S : Set β := {b | c * g b < f b}
  have hS : MeasurableSet S := measurableSet_lt (measurable_const.mul hg) hf
  have h1 : μ S = ∫⁻ b in S, f b ∂μBase := by rw [← hμ, withDensity_apply _ hS]
  have h2 : ν S = ∫⁻ b in S, g b ∂μBase := by rw [← hν, withDensity_apply _ hS]
  have hdpS := hdp hS
  rw [h1, h2] at hdpS
  have hcompl : ∫⁻ b in Sᶜ, f b ∂μBase = ∫⁻ b in Sᶜ, min (f b) (c * g b) ∂μBase :=
    setLIntegral_congr_fun hS.compl fun b hb ↦ (min_eq_left (not_lt.mp hb)).symm
  have hS_min : ∫⁻ b in S, min (f b) (c * g b) ∂μBase = c * ∫⁻ b in S, g b ∂μBase := by
    rw [← lintegral_const_mul _ hg]
    exact setLIntegral_congr_fun hS fun b hb ↦ min_eq_right (le_of_lt hb)
  calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
    _ = μ S + μ Sᶜ := (measure_add_measure_compl hS).symm
    _ = (∫⁻ b in S, f b ∂μBase) + ∫⁻ b in Sᶜ, f b ∂μBase := by
        rw [h1, ← hμ, withDensity_apply _ hS.compl]
    _ ≤ (c * ∫⁻ b in S, g b ∂μBase + δ) + ∫⁻ b in Sᶜ, min (f b) (c * g b) ∂μBase := by
        rw [hcompl]; gcongr
    _ = ((∫⁻ b in S, min (f b) (c * g b) ∂μBase) +
          ∫⁻ b in Sᶜ, min (f b) (c * g b) ∂μBase) + δ := by
        rw [← hS_min]; ring
    _ = (∫⁻ b, min (f b) (c * g b) ∂μBase) + δ := by rw [lintegral_add_compl _ hS]

/-- Scalar mixing weight `s ∈ [0, 1]` interpolating `mp` down toward `mu` to stay `≤ mq` while
preserving total mass `≥ 1 - δ`. -/
private noncomputable def clampMixWeight (mp mq mu : ℝ≥0∞) : ℝ :=
  if mq < mp then ((mp).toReal - (mq).toReal) / ((mp).toReal - (mu).toReal) else 0

private theorem clampMixWeight_props {mp mq mu δ : ℝ≥0∞}
    (hmp1 : mp ≤ 1) (hmup : mu ≤ mp) (hmuq : mu ≤ mq)
    (hmp_m : 1 ≤ mp + δ) (hmq_m : 1 ≤ mq + δ) :
    let sa := clampMixWeight mp mq mu
    0 ≤ sa ∧ sa ≤ 1 ∧
      ENNReal.ofReal (1 - sa) * mp + ENNReal.ofReal sa * mu ≤ mq ∧
      1 ≤ ENNReal.ofReal (1 - sa) * mp + ENNReal.ofReal sa * mu + δ := by
  dsimp only [clampMixWeight]
  split_ifs with hlt
  · have hfp : mp ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hmp1
    have hfq : mq ≠ ⊤ := ne_top_of_lt hlt
    have hfu : mu ≠ ⊤ := ne_top_of_le_ne_top hfp hmup
    have hmuq' : mu.toReal ≤ mq.toReal := (ENNReal.toReal_le_toReal hfu hfq).mpr hmuq
    have hmqp' : mq.toReal < mp.toReal := (ENNReal.toReal_lt_toReal hfq hfp).mpr hlt
    have hden : 0 < mp.toReal - mu.toReal := by linarith
    set sa : ℝ := (mp.toReal - mq.toReal) / (mp.toReal - mu.toReal)
    have hsa0 : 0 ≤ sa := div_nonneg (by linarith) hden.le
    have hsa1 : sa ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hsd : sa * (mp.toReal - mu.toReal) = mp.toReal - mq.toReal := div_mul_cancel₀ _ hden.ne'
    have heq : ENNReal.ofReal (1 - sa) * mp + ENNReal.ofReal sa * mu = mq := by
      rw [← ENNReal.ofReal_toReal hfp, ← ENNReal.ofReal_toReal hfu, ← ENNReal.ofReal_toReal hfq,
          ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hsa0,
          ← ENNReal.ofReal_add (mul_nonneg (by linarith) ENNReal.toReal_nonneg)
            (mul_nonneg hsa0 ENNReal.toReal_nonneg)]
      congr 1; linear_combination -hsd
    exact ⟨hsa0, hsa1, heq.le, heq.symm ▸ hmq_m⟩
  · refine ⟨le_rfl, zero_le_one, ?_, ?_⟩
    · simpa using not_lt.mp hlt
    · simpa using hmp_m

/-- Radon-Nikodym derivative of two `withDensity` kernels with respect to a common finite base
kernel `κBase`. -/
private theorem withDensity_rnDeriv_div {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (κBase : Kernel α β) [IsFiniteKernel κBase]
    {k₀ q₀ : α → β → ℝ≥0∞}
    (hk₀_meas : Measurable (Function.uncurry k₀)) (hq₀_meas : Measurable (Function.uncurry q₀))
    [IsFiniteKernel (κBase.withDensity k₀)] [IsFiniteKernel (κBase.withDensity q₀)]
    (a : α) (hac : (κBase.withDensity k₀) a ≪ (κBase.withDensity q₀) a) :
    (κBase.withDensity k₀).rnDeriv (κBase.withDensity q₀) a =ᵐ[(κBase.withDensity k₀) a]
      fun b ↦ k₀ a b / q₀ a b := by
  have hk₀_a : Measurable (k₀ a) := hk₀_meas.comp measurable_prodMk_left
  have hq₀_a : Measurable (q₀ a) := hq₀_meas.comp measurable_prodMk_left
  have h1 : (κBase.withDensity k₀).rnDeriv (κBase.withDensity q₀) a =ᵐ[(κBase.withDensity q₀) a]
      ((κBase.withDensity k₀) a).rnDeriv ((κBase.withDensity q₀) a) :=
    Kernel.rnDeriv_eq_rnDeriv_measure
  have h2 : ((κBase.withDensity k₀) a).rnDeriv ((κBase.withDensity q₀) a)
      =ᵐ[(κBase.withDensity q₀) a] fun b ↦ ((κBase.withDensity k₀) a).rnDeriv (κBase a) b /
        ((κBase.withDensity q₀) a).rnDeriv (κBase a) b :=
    Measure.rnDeriv_eq_div (ξ := κBase a)
      (by rw [Kernel.withDensity_apply _ hk₀_meas]; exact withDensity_absolutelyContinuous _ _)
      (by rw [Kernel.withDensity_apply _ hq₀_meas]; exact withDensity_absolutelyContinuous _ _)
  have h3 : ((κBase.withDensity k₀) a).rnDeriv (κBase a) =ᵐ[κBase a] k₀ a := by
    rw [Kernel.withDensity_apply _ hk₀_meas]
    exact Measure.rnDeriv_withDensity (κBase a) hk₀_a
  have h4 : ((κBase.withDensity q₀) a).rnDeriv (κBase a) =ᵐ[κBase a] q₀ a := by
    rw [Kernel.withDensity_apply _ hq₀_meas]
    exact Measure.rnDeriv_withDensity (κBase a) hq₀_a
  have hηBase : (κBase.withDensity q₀) a ≪ κBase a := by
    rw [Kernel.withDensity_apply _ hq₀_meas]; exact withDensity_absolutelyContinuous _ _
  refine hac.ae_le ?_
  filter_upwards [h1, h2, hηBase h3, hηBase h4] with b hb1 hb2 hb3 hb4
  rw [hb1, hb2, hb3, hb4]

/-- Final assembly of `KernelApproxRenyiBound` from abstract clamped densities `k₀, q₀`, keeping
their definitions completely opaque during `Kernel.withDensity` / `rnDeriv` kernel checking. -/
private theorem kernelApproxRenyiBound_of_clamped {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {κ η κBase : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η] [IsFiniteKernel κBase]
    {p q k₀ q₀ : α → β → ℝ≥0∞}
    (hp_meas : Measurable (Function.uncurry p)) (hq_meas : Measurable (Function.uncurry q))
    (hk₀_meas : Measurable (Function.uncurry k₀)) (hq₀_meas : Measurable (Function.uncurry q₀))
    (hκ_eq : κBase.withDensity p = κ) (hη_eq : κBase.withDensity q = η)
    {ε δ : ℝ} (hε : 0 ≤ ε)
    (hk₀_le_p : ∀ a b, k₀ a b ≤ p a b) (hq₀_le_q : ∀ a b, q₀ a b ≤ q a b)
    (hk₀_le_cq₀ : ∀ a b, k₀ a b ≤ ENNReal.ofReal (Real.exp ε) * q₀ a b)
    (hq₀_le_ck₀ : ∀ a b, q₀ a b ≤ ENNReal.ofReal (Real.exp ε) * k₀ a b)
    (hk₀_sum : ∀ a, ∫⁻ b, k₀ a b ∂(κBase a) ≤ ∫⁻ b, q₀ a b ∂(κBase a))
    (hmq_le1 : ∀ a, ∫⁻ b, q₀ a b ∂(κBase a) ≤ 1)
    (hk₀_mass : ∀ a, 1 ≤ (∫⁻ b, k₀ a b ∂(κBase a)) + ENNReal.ofReal δ) :
    KernelApproxRenyiBound κ η (ENNReal.ofReal δ)
      (fun t ↦ ENNReal.ofReal (Real.exp (Real.tanh (ε / 2) * (ε * (t - 1)) +
        (ε * (t - 1)) ^ 2 / 2))) := by
  have hk₀_a : ∀ a, Measurable (k₀ a) := fun a ↦ hk₀_meas.comp measurable_prodMk_left
  have hq₀_a : ∀ a, Measurable (q₀ a) := fun a ↦ hq₀_meas.comp measurable_prodMk_left
  have hκ₀_le : κBase.withDensity k₀ ≤ κ := fun a S ↦ by
    rw [← hκ_eq, Kernel.withDensity_apply _ hk₀_meas, Kernel.withDensity_apply _ hp_meas]
    exact withDensity_mono (Filter.Eventually.of_forall (hk₀_le_p a)) S
  have hη₀_le : κBase.withDensity q₀ ≤ η := fun a S ↦ by
    rw [← hη_eq, Kernel.withDensity_apply _ hq₀_meas, Kernel.withDensity_apply _ hq_meas]
    exact withDensity_mono (Filter.Eventually.of_forall (hq₀_le_q a)) S
  have hκ₀_fin : IsFiniteKernel (κBase.withDensity k₀) := isFiniteKernel_of_le hκ₀_le
  have hη₀_fin : IsFiniteKernel (κBase.withDensity q₀) := isFiniteKernel_of_le hη₀_le
  have hac_a : ∀ a, (κBase.withDensity k₀) a ≪ (κBase.withDensity q₀) a := fun a ↦ by
    rw [Kernel.withDensity_apply _ hk₀_meas, Kernel.withDensity_apply _ hq₀_meas]
    refine Measure.AbsolutelyContinuous.mk fun S hS h0 ↦ ?_
    rw [withDensity_apply _ hS] at h0 ⊢
    have hae := (lintegral_eq_zero_iff (hq₀_a a)).mp h0
    refine (lintegral_eq_zero_iff (hk₀_a a)).mpr (hae.mono fun b hb ↦ ?_)
    have hle := hk₀_le_cq₀ a b
    simp only [Pi.zero_apply] at hb ⊢
    rw [hb, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  refine ⟨κBase.withDensity k₀, κBase.withDensity q₀, hκ₀_fin, hη₀_fin, hκ₀_le, hη₀_le,
    fun a ↦ ?_, hac_a, fun a t ht ↦ ?_⟩
  · rw [Kernel.withDensity_apply _ hk₀_meas, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ]
    exact hk₀_mass a
  · have hkrn := withDensity_rnDeriv_div κBase hk₀_meas hq₀_meas a (hac_a a)
    have hpow_m : Measurable (fun b : β ↦ (k₀ a b / q₀ a b) ^ (t - 1)) :=
      ((hk₀_a a).div (hq₀_a a)).pow_const (t - 1)
    have hcongr_k : ∫⁻ b, ((κBase.withDensity k₀).rnDeriv (κBase.withDensity q₀) a b) ^ (t - 1)
          ∂((κBase.withDensity k₀) a) =
        ∫⁻ b, (k₀ a b / q₀ a b) ^ (t - 1) ∂((κBase.withDensity k₀) a) :=
      lintegral_congr_ae (hkrn.mono fun b hb ↦ by simp only [hb])
    rw [hcongr_k, Kernel.withDensity_apply _ hk₀_meas,
        lintegral_withDensity_eq_lintegral_mul (κBase a) (hk₀_a a) hpow_m]
    exact lintegral_rpow_le_exp_of_le_mul (κBase a) (hk₀_a a) (hq₀_a a)
      hε ht.le (hk₀_le_cq₀ a) (hq₀_le_ck₀ a) (hk₀_sum a) (hmq_le1 a)

/-- Core sub-Markov clamping lemma parameterized by abstract densities `p, q` with respect to a
finite base kernel `κBase`. -/
private theorem kernelApproxRenyiBound_of_densities {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {κ η κBase : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η] [IsFiniteKernel κBase]
    (p q : α → β → ℝ≥0∞)
    (hp_meas : Measurable (Function.uncurry p)) (hq_meas : Measurable (Function.uncurry q))
    (hκ_eq : κBase.withDensity p = κ) (hη_eq : κBase.withDensity q = η)
    {ε δ : ℝ} (hε : 0 ≤ ε)
    (hκη : ∀ a, ∀ ⦃S : Set β⦄, MeasurableSet S →
      κ a S ≤ ENNReal.ofReal (Real.exp ε) * η a S + ENNReal.ofReal δ)
    (hηκ : ∀ a, ∀ ⦃S : Set β⦄, MeasurableSet S →
      η a S ≤ ENNReal.ofReal (Real.exp ε) * κ a S + ENNReal.ofReal δ) :
    KernelApproxRenyiBound κ η (ENNReal.ofReal δ)
      (fun t ↦ ENNReal.ofReal (Real.exp (Real.tanh (ε / 2) * (ε * (t - 1)) +
        (ε * (t - 1)) ^ 2 / 2))) := by
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ε)
  have hc : 1 ≤ c := ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε)
  let p₀ : α → β → ℝ≥0∞ := fun a b ↦ min (p a b) (c * q a b)
  let q₀ : α → β → ℝ≥0∞ := fun a b ↦ min (q a b) (c * p a b)
  let u : α → β → ℝ≥0∞ := fun a b ↦ min (p₀ a b) (q₀ a b)
  have hp₀_meas : Measurable (Function.uncurry p₀) :=
    hp_meas.min (measurable_const.mul hq_meas)
  have hq₀_meas : Measurable (Function.uncurry q₀) :=
    hq_meas.min (measurable_const.mul hp_meas)
  have hu_meas : Measurable (Function.uncurry u) := hp₀_meas.min hq₀_meas
  let mp : α → ℝ≥0∞ := fun a ↦ ∫⁻ b, p₀ a b ∂(κBase a)
  let mq : α → ℝ≥0∞ := fun a ↦ ∫⁻ b, q₀ a b ∂(κBase a)
  let mu : α → ℝ≥0∞ := fun a ↦ ∫⁻ b, u a b ∂(κBase a)
  have hmp_meas : Measurable mp := hp₀_meas.lintegral_kernel_prod_right
  have hmq_meas : Measurable mq := hq₀_meas.lintegral_kernel_prod_right
  have hmu_meas : Measurable mu := hu_meas.lintegral_kernel_prod_right
  let s : α → ℝ := fun a ↦ clampMixWeight (mp a) (mq a) (mu a)
  have hs_meas : Measurable s :=
    Measurable.ite (measurableSet_lt hmq_meas hmp_meas)
      ((hmp_meas.ennreal_toReal.sub hmq_meas.ennreal_toReal).div
        (hmp_meas.ennreal_toReal.sub hmu_meas.ennreal_toReal))
      measurable_const
  let k₀ : α → β → ℝ≥0∞ := fun a b ↦
    ENNReal.ofReal (1 - s a) * p₀ a b + ENNReal.ofReal (s a) * u a b
  have hk₀_meas : Measurable (Function.uncurry k₀) :=
    (((measurable_const.sub hs_meas).ennreal_ofReal.comp measurable_fst).mul hp₀_meas).add
      ((hs_meas.ennreal_ofReal.comp measurable_fst).mul hu_meas)
  have hp_a : ∀ a, Measurable (p a) := fun a ↦ hp_meas.comp measurable_prodMk_left
  have hq_a : ∀ a, Measurable (q a) := fun a ↦ hq_meas.comp measurable_prodMk_left
  have hp₀_a : ∀ a, Measurable (p₀ a) := fun a ↦ hp₀_meas.comp measurable_prodMk_left
  have hu_a : ∀ a, Measurable (u a) := fun a ↦ hu_meas.comp measurable_prodMk_left
  have hκ_a : ∀ a, (κBase a).withDensity (p a) = κ a := fun a ↦ by
    rw [← Kernel.withDensity_apply _ hp_meas, hκ_eq]
  have hη_a : ∀ a, (κBase a).withDensity (q a) = η a := fun a ↦ by
    rw [← Kernel.withDensity_apply _ hq_meas, hη_eq]
  have hmp_le1 : ∀ a, mp a ≤ 1 := fun a ↦ by
    calc mp a ≤ ∫⁻ b, p a b ∂(κBase a) := lintegral_mono fun b ↦ min_le_left _ _
      _ = ((κBase a).withDensity (p a)) Set.univ := by
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = 1 := by rw [hκ_a a]; exact measure_univ
  have hmq_le1 : ∀ a, mq a ≤ 1 := fun a ↦ by
    calc mq a ≤ ∫⁻ b, q a b ∂(κBase a) := lintegral_mono fun b ↦ min_le_left _ _
      _ = ((κBase a).withDensity (q a)) Set.univ := by
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = 1 := by rw [hη_a a]; exact measure_univ
  have hmix : ∀ a, 0 ≤ s a ∧ s a ≤ 1 ∧
      ENNReal.ofReal (1 - s a) * mp a + ENNReal.ofReal (s a) * mu a ≤ mq a ∧
      1 ≤ ENNReal.ofReal (1 - s a) * mp a + ENNReal.ofReal (s a) * mu a + ENNReal.ofReal δ :=
    fun a ↦ clampMixWeight_props (hmp_le1 a) (lintegral_mono fun _ ↦ min_le_left _ _)
      (lintegral_mono fun _ ↦ min_le_right _ _)
      (clamp_mass_ge (hp_a a) (hq_a a) (hκ_a a) (hη_a a) (hκη a))
      (clamp_mass_ge (hq_a a) (hp_a a) (hη_a a) (hκ_a a) (hηκ a))
  have hθ : ∀ a, ENNReal.ofReal (1 - s a) + ENNReal.ofReal (s a) = 1 := fun a ↦ by
    obtain ⟨h0, h1, _, _⟩ := hmix a
    rw [← ENNReal.ofReal_add (by linarith) h0, sub_add_cancel, ENNReal.ofReal_one]
  have hk₀_le_p : ∀ a b, k₀ a b ≤ p a b := fun a b ↦
    calc k₀ a b ≤ ENNReal.ofReal (1 - s a) * p a b + ENNReal.ofReal (s a) * p a b := by
          dsimp only [k₀]
          gcongr
          · exact min_le_left _ _
          · exact (min_le_left _ _).trans (min_le_left _ _)
      _ = p a b := by rw [← add_mul, hθ a, one_mul]
  have hk₀_le_cq₀ : ∀ a b, k₀ a b ≤ c * q₀ a b := fun a b ↦ by
    have h1 : p₀ a b ≤ c * q₀ a b := min_le_mul_min_ennreal hc _ _
    have h2 : u a b ≤ c * q₀ a b := (min_le_right _ _).trans (le_mul_of_one_le_left' hc)
    calc k₀ a b ≤ ENNReal.ofReal (1 - s a) * (c * q₀ a b) +
            ENNReal.ofReal (s a) * (c * q₀ a b) := by dsimp only [k₀]; gcongr
      _ = c * q₀ a b := by rw [← add_mul, hθ a, one_mul]
  have hq₀_le_ck₀ : ∀ a b, q₀ a b ≤ c * k₀ a b := fun a b ↦ by
    have h1 : q₀ a b ≤ c * p₀ a b := min_le_mul_min_ennreal hc _ _
    have h2 : q₀ a b ≤ c * u a b := by
      rcases le_total (p₀ a b) (q₀ a b) with hle | hle
      · simpa only [u, min_eq_left hle] using h1
      · simpa only [u, min_eq_right hle] using le_mul_of_one_le_left' hc
    calc q₀ a b = ENNReal.ofReal (1 - s a) * q₀ a b + ENNReal.ofReal (s a) * q₀ a b := by
          rw [← add_mul, hθ a, one_mul]
      _ ≤ ENNReal.ofReal (1 - s a) * (c * p₀ a b) + ENNReal.ofReal (s a) * (c * u a b) := by
          gcongr
      _ = c * k₀ a b := by dsimp only [k₀]; ring
  have hk₀_int : ∀ a, ∫⁻ b, k₀ a b ∂(κBase a) =
      ENNReal.ofReal (1 - s a) * mp a + ENNReal.ofReal (s a) * mu a := fun a ↦ by
    rw [lintegral_add_left ((hp₀_a a).const_mul _),
        lintegral_const_mul _ (hp₀_a a), lintegral_const_mul _ (hu_a a)]
  exact kernelApproxRenyiBound_of_clamped hp_meas hq_meas hk₀_meas hq₀_meas hκ_eq hη_eq hε
    hk₀_le_p (fun _ _ ↦ min_le_left _ _) hk₀_le_cq₀ hq₀_le_ck₀
    (fun a ↦ hk₀_int a ▸ (hmix a).2.2.1) hmq_le1 (fun a ↦ hk₀_int a ▸ (hmix a).2.2.2)

/-- Any pointwise symmetric `(ε, δ)`-DP pair of Markov kernels `κ, η` satisfies
`KernelApproxRenyiBound` with the sharp hyperbolic Rényi moment bound
`exp (tanh (ε / 2) · ε (t - 1) + (ε (t - 1))² / 2)`. -/
theorem kernelApproxRenyiBound_of_dp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {κ η : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η]
    {ε δ : ℝ} (hε : 0 ≤ ε) (_hδ : 0 ≤ δ)
    (hκη : ∀ a, ∀ ⦃S : Set β⦄, MeasurableSet S →
      κ a S ≤ ENNReal.ofReal (Real.exp ε) * η a S + ENNReal.ofReal δ)
    (hηκ : ∀ a, ∀ ⦃S : Set β⦄, MeasurableSet S →
      η a S ≤ ENNReal.ofReal (Real.exp ε) * κ a S + ENNReal.ofReal δ) :
    KernelApproxRenyiBound κ η (ENNReal.ofReal δ)
      (fun t ↦ ENNReal.ofReal (Real.exp (Real.tanh (ε / 2) * (ε * (t - 1)) +
        (ε * (t - 1)) ^ 2 / 2))) :=
  kernelApproxRenyiBound_of_densities (κBase := κ + η)
    (fun a b ↦ ((Kernel.rnDerivAux κ (κ + η) a b).toNNReal : ℝ≥0∞))
    (fun a b ↦ ((1 - Kernel.rnDerivAux κ (κ + η) a b).toNNReal : ℝ≥0∞))
    ((Kernel.measurable_rnDerivAux κ (κ + η)).real_toNNReal.coe_nnreal_ennreal)
    ((measurable_const.sub
      (Kernel.measurable_rnDerivAux κ (κ + η))).real_toNNReal.coe_nnreal_ennreal)
    (Kernel.withDensity_rnDerivAux κ η)
    (Kernel.withDensity_one_sub_rnDerivAux κ η)
    hε hκη hηκ

/-- Measure specialization of `kernelApproxRenyiBound_of_dp`: any symmetric `(ε, δ)`-DP pair of
probability measures `(μ, ν)` satisfies `ApproxRenyiBound`. -/
theorem approxRenyiBound_of_dp {R : Type*} [MeasurableSpace R]
    [MeasurableSpace.CountableOrCountablyGenerated Unit R]
    {μ ν : Measure R} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hμν : ∀ ⦃S : Set R⦄, MeasurableSet S →
      μ S ≤ ENNReal.ofReal (Real.exp ε) * ν S + ENNReal.ofReal δ)
    (hνμ : ∀ ⦃S : Set R⦄, MeasurableSet S →
      ν S ≤ ENNReal.ofReal (Real.exp ε) * μ S + ENNReal.ofReal δ) :
    ApproxRenyiBound μ ν (ENNReal.ofReal δ)
      (fun t ↦ ENNReal.ofReal (Real.exp (Real.tanh (ε / 2) * (ε * (t - 1)) +
        (ε * (t - 1)) ^ 2 / 2))) := by
  have hk := kernelApproxRenyiBound_of_dp (κ := Kernel.const Unit μ) (η := Kernel.const Unit ν)
    hε hδ (fun _ _ hS ↦ hμν hS) (fun _ _ hS ↦ hνμ hS)
  obtain ⟨κ₀, η₀, _, _, hκ₀, hη₀, hm, hac, hren⟩ := hk
  refine ⟨κ₀ (), η₀ (), hκ₀ (), hη₀ (), hm (), hac (), fun t ht ↦ ?_⟩
  have hrn : κ₀.rnDeriv η₀ () =ᵐ[κ₀ ()] (κ₀ ()).rnDeriv (η₀ ()) :=
    hac () (Kernel.rnDeriv_eq_rnDeriv_measure)
  have hcongr : ∫⁻ b, ((κ₀ ()).rnDeriv (η₀ ()) b) ^ (t - 1) ∂(κ₀ ()) =
      ∫⁻ b, (κ₀.rnDeriv η₀ () b) ^ (t - 1) ∂(κ₀ ()) :=
    lintegral_congr_ae (hrn.mono fun b hb ↦ by simp only [hb])
  rw [hcongr]
  exact hren () t ht

end Papers.arxiv_2507_10946
