module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina M. Gottschling, David Iagaru, Jakob
   Gawlikowski, Ioannis Sgouralis, "Average Kernel Sizes -- Computable Sharp Accuracy Bounds for
   Inverse Problems", arXiv:2510.10229, https://arxiv.org/abs/2510.10229. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10229.Defs
public import PaperLib.MeasureTheory.Constructions.MeasureDisintegration
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.Prod

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Forward Disintegration and Asymptotic Lower Bound

Formalization of the measure-theoretic setup from Section 5 (`sec:additionalassconv`) of
Gottschling et al. (`arXiv:2510.10229`), proved under standard Lean axioms:

1. Normalized signal and measurement measures (`normSignalMeasure`, `normMeasMeasure`), restricted
   measurable forward map (`restrictedForward`), and fiberwise disintegration
   (`exists_forwardDisintegration`).
2. Asymptotic average kernel size (`eq:kersizegudd`), generalization error, and a direct proof of
   the asymptotic lower bound `(1 / 2) * Γ ≤ E(φ)`
   (`half_asymptoticAverageKernelSize_le_generalizationError`,
   corresponding to `[Gottschling et al. 2023, Theorem 3.9]`).
3. Unnormalized scaling identities from Figure `fig:comaprisondiag`
   (`fig_comparison_diag_scaling`).
-/

public section

namespace Papers.arxiv_2510_10229

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Normalized Measures, Restricted Forward Map, and Fiberwise Disintegration -/

section DisintegrationSetup

/-- Normalized probability measure $\tilde{\mu} := \mu(\mathcal{X} \times \mathcal{Z})^{-1} \mu$.
-/
noncomputable def normSignalMeasure {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    Measure α := (μ Set.univ)⁻¹ • μ

theorem normSignalMeasure_def {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    normSignalMeasure μ = (μ Set.univ)⁻¹ • μ := by rfl

@[simp, grind =]
theorem normSignalMeasure_apply {α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Set α) :
    normSignalMeasure μ s = (μ Set.univ)⁻¹ * μ s := by rfl

theorem measure_univ_eq_of_compl_null {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hsupp : μ sᶜ = 0) : μ Set.univ = μ s :=
  le_antisymm ((measure_mono fun x _ ↦ em (x ∈ s)).trans
    ((measure_union_le s sᶜ).trans_eq (by rw [hsupp, add_zero])))
    (measure_mono (Set.subset_univ _))

theorem normSignalMeasure_eq_of_compl_null {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hsupp : μ sᶜ = 0) : normSignalMeasure μ = (μ s)⁻¹ • μ := by
  rw [normSignalMeasure_def, measure_univ_eq_of_compl_null μ hsupp]

theorem isProbabilityMeasure_normSignalMeasure {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (hpos : 0 < μ Set.univ) : IsProbabilityMeasure (normSignalMeasure μ) :=
  ⟨by rw [normSignalMeasure_apply, ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top μ _)]⟩

theorem normSignalMeasure_compl_null {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} (hsupp : μ sᶜ = 0) : normSignalMeasure μ sᶜ = 0 := by
  rw [normSignalMeasure_apply, hsupp, mul_zero]

/-- Normalized measurement pushforward measure
$\mu_F := \mu(\mathcal{X} \times \mathcal{Z})^{-1} F_* \mu$. -/
noncomputable def normMeasMeasure {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace Y] (F : X → Z → Y) (μ : Measure (X × Z)) : Measure Y :=
  (μ Set.univ)⁻¹ • (μ.map (Function.uncurry F))

theorem normMeasMeasure_def {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace Y] (F : X → Z → Y) (μ : Measure (X × Z)) :
    normMeasMeasure F μ = (μ Set.univ)⁻¹ • (μ.map (Function.uncurry F)) := by rfl

@[simp, grind =]
theorem normMeasMeasure_apply {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace Y] (F : X → Z → Y) (μ : Measure (X × Z)) (s : Set Y) :
    normMeasMeasure F μ s = (μ Set.univ)⁻¹ * (μ.map (Function.uncurry F)) s := by rfl

/-- Measurable extension of `Function.uncurry F` outside `M₁ ×ˢ E` by a constant value `y₀`. -/
noncomputable def restrictedForward {X Z Y : Type*} (F : X → Z → Y) (M₁ : Set X) (E : Set Z)
    (y₀ : Y) (q : X × Z) : Y := by
  classical exact if q ∈ M₁ ×ˢ E then F q.1 q.2 else y₀

theorem restrictedForward_def {X Z Y : Type*} (F : X → Z → Y) (M₁ : Set X) (E : Set Z)
    (y₀ : Y) : restrictedForward F M₁ E y₀ =
      fun q ↦ by classical exact if q ∈ M₁ ×ˢ E then F q.1 q.2 else y₀ := by rfl

theorem restrictedForward_of_mem {X Z Y : Type*} {F : X → Z → Y} {M₁ : Set X} {E : Set Z}
    {y₀ : Y} {q : X × Z} (hq : q ∈ M₁ ×ˢ E) : restrictedForward F M₁ E y₀ q = F q.1 q.2 := by
  classical rw [restrictedForward_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hq h

private lemma measurable_dite_mem {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {s : Set α} [DecidablePred (· ∈ s)] (hs : MeasurableSet s) {f : s → β} (hf : Measurable f)
    (b₀ : β) : Measurable (fun a : α ↦ if ha : a ∈ s then f ⟨a, ha⟩ else b₀) := by
  classical intro t ht
  have h1 : MeasurableSet (Subtype.val '' (f ⁻¹' t)) :=
    (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr (hf ht)
  by_cases hb : b₀ ∈ t
  · have himg : (fun a : α ↦ if ha : a ∈ s then f ⟨a, ha⟩ else b₀) ⁻¹' t =
        (Subtype.val '' (f ⁻¹' t)) ∪ sᶜ := by
      ext a; by_cases ha : a ∈ s <;> simp [ha, hb]
    rw [himg]; exact h1.union hs.compl
  · have himg : (fun a : α ↦ if ha : a ∈ s then f ⟨a, ha⟩ else b₀) ⁻¹' t =
        Subtype.val '' (f ⁻¹' t) := by
      ext a; by_cases ha : a ∈ s <;> simp [ha, hb]
    rw [himg]; exact h1

theorem measurable_restrictedForward {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace Y] {F : X → Z → Y} {M₁ : Set X} {E : Set Z} (hM₁ : MeasurableSet M₁)
    (hE : MeasurableSet E) (hF : Measurable ((M₁ ×ˢ E).domRestrict (Function.uncurry F)))
    (y₀ : Y) : Measurable (restrictedForward F M₁ E y₀) := by
  classical
  rw [show restrictedForward F M₁ E y₀ = fun q ↦
      if hq : q ∈ M₁ ×ˢ E then (M₁ ×ˢ E).domRestrict (Function.uncurry F) ⟨q, hq⟩ else y₀ by
    ext q; rw [restrictedForward_def]; by_cases hq : q ∈ M₁ ×ˢ E
    · simp only [hq, ↓reduceDIte, ↓reduceIte, Set.domRestrict_apply]; rfl
    · simp [hq]]
  exact measurable_dite_mem (hM₁.prod hE) hF y₀

theorem ae_eq_restrictedForward {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {μ : Measure (X × Z)} (hsupp : μ (M₁ ×ˢ E)ᶜ = 0)
    (y₀ : Y) : Function.uncurry F =ᵐ[μ] restrictedForward F M₁ E y₀ :=
  (measure_eq_zero_iff_ae_notMem.mp hsupp).mono fun _ hq ↦ by
    rw [restrictedForward_of_mem (not_not.mp hq), Function.uncurry_apply_pair]

theorem aemeasurable_uncurry_of_restrict {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace Y] {F : X → Z → Y} {M₁ : Set X} {E : Set Z} (hM₁ : MeasurableSet M₁)
    (hE : MeasurableSet E) (hF : Measurable ((M₁ ×ˢ E).domRestrict (Function.uncurry F)))
    {μ : Measure (X × Z)} (hsupp : μ (M₁ ×ˢ E)ᶜ = 0) :
    AEMeasurable (Function.uncurry F) μ := by
  rcases Set.eq_empty_or_nonempty (M₁ ×ˢ E) with hem | ⟨q₀, _⟩
  · have hμ0 : μ = 0 := by
      rw [← Measure.measure_univ_eq_zero]; rwa [hem, Set.compl_empty] at hsupp
    subst hμ0; exact aemeasurable_zero_measure
  · exact (measurable_restrictedForward hM₁ hE hF (F q₀.1 q₀.2)).aemeasurable.congr
      (ae_eq_restrictedForward hsupp (F q₀.1 q₀.2)).symm

theorem normMeasMeasure_eq_map_normSignalMeasure {X Z Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Z] [MeasurableSpace Y] {F : X → Z → Y} {M₁ : Set X} {E : Set Z}
    (hM₁ : MeasurableSet M₁) (hE : MeasurableSet E)
    (hF : Measurable ((M₁ ×ˢ E).domRestrict (Function.uncurry F))) {μ : Measure (X × Z)}
    (hsupp : μ (M₁ ×ˢ E)ᶜ = 0) :
    normMeasMeasure F μ = (normSignalMeasure μ).map (Function.uncurry F) := by
  rw [normMeasMeasure_def, normSignalMeasure_def]
  exact (Measure.map_smul _ (aemeasurable_uncurry_of_restrict hM₁ hE hF hsupp)).symm

theorem isProbabilityMeasure_normMeasMeasure {X Z Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Z] [MeasurableSpace Y] {F : X → Z → Y} {M₁ : Set X} {E : Set Z}
    (hM₁ : MeasurableSet M₁) (hE : MeasurableSet E)
    (hF : Measurable ((M₁ ×ˢ E).domRestrict (Function.uncurry F))) (μ : Measure (X × Z))
    [IsFiniteMeasure μ] (hsupp : μ (M₁ ×ˢ E)ᶜ = 0) (hpos : 0 < μ (M₁ ×ˢ E)) :
    IsProbabilityMeasure (normMeasMeasure F μ) := by
  have := isProbabilityMeasure_normSignalMeasure μ
    (lt_of_lt_of_le hpos (measure_mono (Set.subset_univ _)))
  rw [normMeasMeasure_eq_map_normSignalMeasure hM₁ hE hF hsupp, normSignalMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    ((aemeasurable_uncurry_of_restrict hM₁ hE hF hsupp).smul_measure _)).mpr
    (by rwa [← normSignalMeasure_def])

theorem normMeasMeasure_eq_inv_measImage_smul {X Z Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Z] [MeasurableSpace Y] {F : X → Z → Y} {M₁ : Set X} {E : Set Z}
    (hM₁ : MeasurableSet M₁) (hE : MeasurableSet E)
    (hF : Measurable ((M₁ ×ˢ E).domRestrict (Function.uncurry F))) (μ : Measure (X × Z))
    (hsupp : μ (M₁ ×ˢ E)ᶜ = 0) (hM₂ : MeasurableSet (measurementImage F M₁ E)) :
    normMeasMeasure F μ =
      ((μ.map (Function.uncurry F)) (measurementImage F M₁ E))⁻¹ •
        (μ.map (Function.uncurry F)) := by
  have hae := aemeasurable_uncurry_of_restrict hM₁ hE hF hsupp
  have hcompl : (μ.map (Function.uncurry F)) (measurementImage F M₁ E)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hae hM₂.compl]
    exact measure_mono_null (t := (M₁ ×ˢ E)ᶜ)
      (fun q hq hmem ↦ hq (mem_measurementImage_of_mem hmem.1 hmem.2)) hsupp
  have hμ_eq : μ Set.univ = (μ.map (Function.uncurry F)) Set.univ := by
    rw [Measure.map_apply_of_aemeasurable hae MeasurableSet.univ, Set.preimage_univ]
  rw [normMeasMeasure_def, hμ_eq, measure_univ_eq_of_compl_null _ hcompl]

/-- Pushforward of `μ` under `Function.uncurry F` assigns total mass `μ (M₁ ×ˢ E)` to
`measurementImage F M₁ E`, connecting the normalization factor in `fig:comaprisondiag`. -/
theorem map_uncurry_measurementImage_eq {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace Y] {F : X → Z → Y} {M₁ : Set X} {E : Set Z} (hM₁ : MeasurableSet M₁)
    (hE : MeasurableSet E) (hF : Measurable ((M₁ ×ˢ E).domRestrict (Function.uncurry F)))
    (μ : Measure (X × Z)) (hsupp : μ (M₁ ×ˢ E)ᶜ = 0)
    (hM₂ : MeasurableSet (measurementImage F M₁ E)) :
    (μ.map (Function.uncurry F)) (measurementImage F M₁ E) = μ (M₁ ×ˢ E) := by
  have hae := aemeasurable_uncurry_of_restrict hM₁ hE hF hsupp
  have hcompl : (μ.map (Function.uncurry F)) (measurementImage F M₁ E)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hae hM₂.compl]
    exact measure_mono_null (t := (M₁ ×ˢ E)ᶜ)
      (fun q hq hmem ↦ hq (mem_measurementImage_of_mem hmem.1 hmem.2)) hsupp
  calc
    (μ.map (Function.uncurry F)) (measurementImage F M₁ E)
        = (μ.map (Function.uncurry F)) Set.univ :=
          (measure_univ_eq_of_compl_null _ hcompl).symm
    _ = μ Set.univ := by
          rw [Measure.map_apply_of_aemeasurable hae MeasurableSet.univ, Set.preimage_univ]
    _ = μ (M₁ ×ˢ E) := measure_univ_eq_of_compl_null μ hsupp

/-- **Existence and fiberwise support of disintegration** (`arxivedited.tex:1604`). -/
theorem exists_forwardDisintegration {X Z Y : Type*}
    [MetricSpace X] [SecondCountableTopology X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Z] [SecondCountableTopology Z] [ProperSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} (hM₁ : IsCompact M₁) (hE : MeasurableSet E)
    (hF : Measurable ((M₁ ×ˢ E).domRestrict (Function.uncurry F)))
    (μ : Measure (X × Z)) [IsFiniteMeasure μ] (hsupp : μ (M₁ ×ˢ E)ᶜ = 0) :
    ∃ (N : Set Y) (κ : Kernel Y (X × Z)),
      IsFiberwiseDisintegration (Function.uncurry F) μ N κ ∧
        (∀ y : Y, κ y (M₁ ×ˢ E)ᶜ = 0) := by
  have hM := hM₁.isClosed.measurableSet.prod hE
  rcases Set.eq_empty_or_nonempty (M₁ ×ˢ E) with hem | ⟨q₀, _⟩
  · have hμ0 : μ = 0 := by
      rw [← Measure.measure_univ_eq_zero]; rwa [hem, Set.compl_empty] at hsupp
    subst hμ0
    refine ⟨Set.univ, 0, isFiberwiseDisintegration_iff.mpr ⟨MeasurableSet.univ, by simp,
      fun _ _ ↦ rfl, fun _ hy ↦ absurd (Set.mem_univ _) hy, fun _ _ ↦ by simp⟩, fun _ ↦ rfl⟩
  · let y₀ := F q₀.1 q₀.2; let s' := restrictedForward F M₁ E y₀
    have hs' := measurable_restrictedForward hM₁.isClosed.measurableSet hE hF y₀
    have hmap_eq : μ.map s' = μ.map (Function.uncurry F) :=
      Measure.map_congr (ae_eq_restrictedForward hsupp y₀).symm
    obtain ⟨N₀, κ₀, hdis₀⟩ := MeasureTheory.exists_isFiberwiseDisintegration hs' μ
    let N₁ : Set Y := {y : Y | κ₀ y (M₁ ×ˢ E)ᶜ ≠ 0}
    have hN₁_null : μ.map s' N₁ = 0 := (lintegral_eq_zero_iff (κ₀.measurable_coe hM.compl)).mp
      ((hdis₀.lintegral_apply_eq hM.compl).trans hsupp)
    let N := N₀ ∪ N₁
    have hN_meas : MeasurableSet N := hdis₀.measurableSet.union
      ((κ₀.measurable_coe hM.compl) (measurableSet_singleton 0).compl)
    have hN_null' := measure_union_null hdis₀.map_null hN₁_null
    classical let κ := Kernel.piecewise hN_meas 0 κ₀
    have hκ_mem : ∀ y ∈ N, κ y = 0 := fun y hy ↦ by
      classical
      change (Kernel.piecewise hN_meas 0 κ₀) y = 0
      rw [Kernel.piecewise_apply, ite_eq_left_iff.mpr fun h ↦ absurd hy h]; rfl
    have hκ_not : ∀ y ∉ N, κ y = κ₀ y := fun y hy ↦ by
      classical
      change (Kernel.piecewise hN_meas 0 κ₀) y = κ₀ y
      rw [Kernel.piecewise_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    refine ⟨N, κ, isFiberwiseDisintegration_iff.mpr
      ⟨hN_meas, hmap_eq ▸ hN_null', hκ_mem, ?_, ?_⟩, ?_⟩
    · intro y hy
      have hy₀ : y ∉ N₀ := fun h ↦ hy (Or.inl h)
      have hy₁ : κ₀ y (M₁ ×ˢ E)ᶜ = 0 := not_not.mp fun h ↦ hy (Or.inr h)
      rw [hκ_not y hy]
      refine ⟨hdis₀.isProbabilityMeasure_of_notMem hy₀,
        hdis₀.isFiniteMeasureOnCompacts_of_notMem hy₀, hdis₀.regular_of_notMem hy₀,
        measure_mono_null (fun q hq ↦ ?_)
          (measure_union_null hy₁ (hdis₀.fiber_compl_null_of_notMem hy₀))⟩
      by_cases hqM : q ∈ M₁ ×ˢ E
      · exact Or.inr fun hq' ↦ hq (by
          rw [Set.mem_preimage, Set.mem_singleton_iff, Function.uncurry_apply_pair]
          rw [← restrictedForward_of_mem (F := F) (M₁ := M₁) (E := E) (y₀ := y₀) hqM]
          exact hq')
      · exact Or.inl hqM
    · intro B hB; rw [← hmap_eq]
      rw [lintegral_congr_ae ((measure_eq_zero_iff_ae_notMem.mp hN_null').mono fun y hy ↦ by
        rw [hκ_not y hy])]
      exact hdis₀.lintegral_apply_eq hB
    · intro y; by_cases hy : y ∈ N
      · rw [hκ_mem y hy]; rfl
      · rw [hκ_not y hy]; exact not_not.mp fun h ↦ hy (Or.inr h)

end DisintegrationSetup

/-! ### 2. Asymptotic Average Kernel Size, Generalization Error, and `Γ ≤ E(φ)` -/

section AsymptoticLowerBound

section
variable {X Z Y : Type*} [PseudoMetricSpace X]
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]
  (F : X → Z → Y) (μ : Measure (X × Z)) (κ : Kernel Y (X × Z)) (p : ℝ)

/-- Asymptotic average kernel size
$\mathrm{kersize}^{\mathrm{a}}(F, \mathcal{M}_1, \mathcal{E}, p)$ (`eq:kersizegudd`). -/
noncomputable def asymptoticAverageKernelSize : ℝ :=
  (∫ y, ∫ q₁, ∫ q₂, (dist q₁.1 q₂.1) ^ p ∂(κ y) ∂(κ y) ∂(μ.map (Function.uncurry F))) ^ (1 / p)

theorem asymptoticAverageKernelSize_def : asymptoticAverageKernelSize F μ κ p =
    (∫ y, ∫ q₁, ∫ q₂, (dist q₁.1 q₂.1) ^ p ∂(κ y) ∂(κ y) ∂(μ.map (Function.uncurry F))) ^
      (1 / p) := by rfl

theorem asymptoticAverageKernelSize_nonneg : 0 ≤ asymptoticAverageKernelSize F μ κ p :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg p) _

theorem asymptoticAverageKernelSize_rpow_eq {p : ℝ} (hp : 0 < p) :
    (asymptoticAverageKernelSize F μ κ p) ^ p =
      ∫ y, ∫ q₁, ∫ q₂, (dist q₁.1 q₂.1) ^ p ∂(κ y) ∂(κ y) ∂(μ.map (Function.uncurry F)) := by
  rw [asymptoticAverageKernelSize_def, one_div]
  exact Real.rpow_inv_rpow (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg p) hp.ne'

/-- Normalized $p$-th power asymptotic average kernel size. -/
noncomputable def normAsymptoticAverageKernelSizePow : ℝ :=
  (μ Set.univ).toReal⁻¹ * (asymptoticAverageKernelSize F μ κ p) ^ p

theorem normAsymptoticAverageKernelSizePow_def : normAsymptoticAverageKernelSizePow F μ κ p =
    (μ Set.univ).toReal⁻¹ * (asymptoticAverageKernelSize F μ κ p) ^ p := by rfl

theorem normAsymptoticAverageKernelSizePow_nonneg :
    0 ≤ normAsymptoticAverageKernelSizePow F μ κ p :=
  mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (Real.rpow_nonneg (asymptoticAverageKernelSize_nonneg F μ κ p) p)

theorem normAsymptoticAverageKernelSizePow_eq_integral {p : ℝ} (hp : 0 < p) :
    normAsymptoticAverageKernelSizePow F μ κ p =
      ∫ y, ∫ q₁, ∫ q₂, (dist q₁.1 q₂.1) ^ p ∂(κ y) ∂(κ y) ∂(normMeasMeasure F μ) := by
  rw [normAsymptoticAverageKernelSizePow_def, asymptoticAverageKernelSize_rpow_eq F μ κ hp,
    normMeasMeasure_def, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]

/-- Normalized asymptotic average kernel size. -/
noncomputable def normAsymptoticAverageKernelSize : ℝ :=
  (normAsymptoticAverageKernelSizePow F μ κ p) ^ (1 / p)

theorem normAsymptoticAverageKernelSize_def : normAsymptoticAverageKernelSize F μ κ p =
    (normAsymptoticAverageKernelSizePow F μ κ p) ^ (1 / p) := by rfl

theorem normAsymptoticAverageKernelSize_nonneg :
    0 ≤ normAsymptoticAverageKernelSize F μ κ p :=
  Real.rpow_nonneg (normAsymptoticAverageKernelSizePow_nonneg F μ κ p) _

theorem normAsymptoticAverageKernelSize_rpow_eq {p : ℝ} (hp : 0 < p) :
    (normAsymptoticAverageKernelSize F μ κ p) ^ p =
      normAsymptoticAverageKernelSizePow F μ κ p := by
  rw [normAsymptoticAverageKernelSize_def, one_div]
  exact Real.rpow_inv_rpow (normAsymptoticAverageKernelSizePow_nonneg F μ κ p) hp.ne'

/-- Conditional expected pairwise $p$-th power distance on fiber $\kappa(y)$. -/
noncomputable def fiberKernelSizePow (κ : Kernel Y (X × Z)) (p : ℝ) (y : Y) : ℝ :=
  ∫ q₁, ∫ q₂, (dist q₁.1 q₂.1) ^ p ∂(κ y) ∂(κ y)

theorem fiberKernelSizePow_def (κ : Kernel Y (X × Z)) (p : ℝ) :
    fiberKernelSizePow κ p = fun y ↦ ∫ q₁, ∫ q₂, (dist q₁.1 q₂.1) ^ p ∂(κ y) ∂(κ y) := by rfl

theorem fiberKernelSizePow_apply (κ : Kernel Y (X × Z)) (p : ℝ) (y : Y) :
    fiberKernelSizePow κ p y = ∫ q₁, ∫ q₂, (dist q₁.1 q₂.1) ^ p ∂(κ y) ∂(κ y) := by rfl

theorem fiberKernelSizePow_nonneg (κ : Kernel Y (X × Z)) (p : ℝ) (y : Y) :
    0 ≤ fiberKernelSizePow κ p y :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg p

end

section
variable {X Z Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [MeasurableSpace Z]
  (F : X → Z → Y) (μ : Measure (X × Z)) (φ : Y → X) (p : ℝ)

/-- $p$-th power generalization error
$\mathbb{E}_{\tilde{\mu}}(d_{\mathcal{X}}(x, \phi(F(x, e)))^p)$. -/
noncomputable def generalizationErrorPow : ℝ :=
  ∫ q, (dist q.1 (φ (F q.1 q.2))) ^ p ∂(normSignalMeasure μ)

theorem generalizationErrorPow_def : generalizationErrorPow F μ φ p =
    ∫ q, (dist q.1 (φ (F q.1 q.2))) ^ p ∂(normSignalMeasure μ) := by rfl

theorem generalizationErrorPow_nonneg : 0 ≤ generalizationErrorPow F μ φ p :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg p

/-- Generalization error $\mathcal{E}(\phi)$. -/
noncomputable def generalizationError : ℝ := (generalizationErrorPow F μ φ p) ^ (1 / p)

theorem generalizationError_def :
    generalizationError F μ φ p = (generalizationErrorPow F μ φ p) ^ (1 / p) := by rfl

theorem generalizationError_nonneg : 0 ≤ generalizationError F μ φ p :=
  Real.rpow_nonneg (generalizationErrorPow_nonneg F μ φ p) _

theorem generalizationError_rpow_eq {p : ℝ} (hp : 0 < p) :
    (generalizationError F μ φ p) ^ p = generalizationErrorPow F μ φ p := by
  rw [generalizationError_def, one_div]
  exact Real.rpow_inv_rpow (generalizationErrorPow_nonneg F μ φ p) hp.ne'

end

/-- Maximum fiberwise pairwise $p$-th power distance $v_{\max}$. -/
noncomputable def maxFiberPairDistPow {X Z Y : Type*} [PseudoMetricSpace X]
    (F : X → Z → Y) (M₁ : Set X) (E : Set Z) (p : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ y ∈ measurementImage F M₁ E,
    ∃ x₁ ∈ feasibleSet F M₁ E y, ∃ x₂ ∈ feasibleSet F M₁ E y, r = (dist x₁ x₂) ^ p}

theorem maxFiberPairDistPow_def {X Z Y : Type*} [PseudoMetricSpace X]
    (F : X → Z → Y) (M₁ : Set X) (E : Set Z) (p : ℝ) : maxFiberPairDistPow F M₁ E p =
      sSup {r : ℝ | ∃ y ∈ measurementImage F M₁ E,
        ∃ x₁ ∈ feasibleSet F M₁ E y, ∃ x₂ ∈ feasibleSet F M₁ E y, r = (dist x₁ x₂) ^ p} := by rfl

theorem maxFiberPairDistPow_bddAbove {X Z Y : Type*} [PseudoMetricSpace X]
    (F : X → Z → Y) {M₁ : Set X} (hM₁ : IsCompact M₁) (E : Set Z) {p : ℝ} (hp : 0 ≤ p) :
    BddAbove {r : ℝ | ∃ y ∈ measurementImage F M₁ E,
      ∃ x₁ ∈ feasibleSet F M₁ E y, ∃ x₂ ∈ feasibleSet F M₁ E y, r = (dist x₁ x₂) ^ p} := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hM₁.isBounded
  refine ⟨C ^ p, fun r ⟨y, _, x₁, hx₁, x₂, hx₂, hr⟩ ↦ hr ▸ Real.rpow_le_rpow dist_nonneg
    (hC (feasibleSet_subset F M₁ E y hx₁) (feasibleSet_subset F M₁ E y hx₂)) hp⟩

theorem maxFiberPairDistPow_nonneg {X Z Y : Type*} [PseudoMetricSpace X]
    (F : X → Z → Y) (M₁ : Set X) (E : Set Z) (p : ℝ) : 0 ≤ maxFiberPairDistPow F M₁ E p :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, hr⟩ ↦ hr ▸ Real.rpow_nonneg dist_nonneg p

theorem dist_rpow_le_maxFiberPairDistPow {X Z Y : Type*} [PseudoMetricSpace X]
    {F : X → Z → Y} {M₁ : Set X} (hM₁ : IsCompact M₁) {E : Set Z} {p : ℝ} (hp : 0 ≤ p)
    {y : Y} (hy : y ∈ measurementImage F M₁ E)
    {x₁ x₂ : X} (hx₁ : x₁ ∈ feasibleSet F M₁ E y) (hx₂ : x₂ ∈ feasibleSet F M₁ E y) :
    (dist x₁ x₂) ^ p ≤ maxFiberPairDistPow F M₁ E p :=
  le_csSup (maxFiberPairDistPow_bddAbove F hM₁ E hp) ⟨y, hy, x₁, hx₁, x₂, hx₂, rfl⟩

private lemma real_add_rpow_le_two_rpow_sub_one_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 1 ≤ p) : (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  simpa only [NNReal.coe_rpow, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat,
    Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb] using
    NNReal.coe_le_coe.mpr (NNReal.rpow_add_le_mul_rpow_add_rpow (Real.toNNReal a)
      (Real.toNNReal b) hp)

/-- Continuity of `(q₁, q₂) ↦ dist q₁.1 q₂.1 ^ p` for `0 ≤ p`. -/
theorem continuous_pairDistPow (X Z : Type*) [PseudoMetricSpace X] [TopologicalSpace Z]
    {p : ℝ} (hp : 0 ≤ p) :
    Continuous (fun q : (X × Z) × (X × Z) ↦ (dist q.1.1 q.2.1) ^ p) :=
  ((continuous_fst.fst).dist (continuous_snd.fst)).rpow_const fun _ ↦ Or.inr hp

/-- A.e. fiberwise support of `κ y` inside `(M₁ ×ˢ E) ∩ uncurry F ⁻¹' {y}` -/
theorem ae_fiber_mem_support {X Z Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace Y] {F : X → Z → Y} {M₁ : Set X} {E : Set Z} (hM : MeasurableSet (M₁ ×ˢ E))
    {μ : Measure (X × Z)} (hsupp : μ (M₁ ×ˢ E)ᶜ = 0) {N : Set Y} {κ : Kernel Y (X × Z)}
    (hdis : IsFiberwiseDisintegration (Function.uncurry F) μ N κ) :
    ∀ᵐ y ∂(μ.map (Function.uncurry F)), y ∉ N ∧
      ∀ᵐ q ∂(κ y), q ∈ M₁ ×ˢ E ∧ Function.uncurry F q = y := by
  have : IsFiniteKernel κ := hdis.isFiniteKernel
  have hκ_M : ∀ᵐ y ∂(μ.map (Function.uncurry F)), κ y (M₁ ×ˢ E)ᶜ = 0 :=
    (lintegral_eq_zero_iff (κ.measurable_coe hM.compl)).mp
      ((hdis.lintegral_apply_eq hM.compl).trans hsupp)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hdis.map_null, hκ_M] with y hyN hyM
  refine ⟨hyN, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hyM,
    measure_eq_zero_iff_ae_notMem.mp (hdis.fiber_compl_null_of_notMem hyN)] with q h1 h2
  have h1' : q ∈ M₁ ×ˢ E := not_not.mp h1
  have h2' : Function.uncurry F q = y := by
    change q ∉ (Function.uncurry F ⁻¹' {y})ᶜ at h2
    exact not_not.mp h2
  exact ⟨h1', h2'⟩

/-- A.e. equality between `fiberKernelSizePow` and the `κ ×ₖ κ` Lebesgue integral, bounded by
`maxFiberPairDistPow`. -/
theorem fiberKernelSizePow_ae_eq_toReal {X Z Y : Type*}
    [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    [MeasurableSpace Y] {F : X → Z → Y} {M₁ : Set X} {E : Set Z} (hM₁ : IsCompact M₁)
    (hE : MeasurableSet E) {μ : Measure (X × Z)} (hsupp : μ (M₁ ×ˢ E)ᶜ = 0) {N : Set Y}
    {κ : Kernel Y (X × Z)} (hdis : IsFiberwiseDisintegration (Function.uncurry F) μ N κ)
    {p : ℝ} (hp : 0 ≤ p) :
    let f : (X × Z) × (X × Z) → ℝ := fun q ↦ (dist q.1.1 q.2.1) ^ p
    ∀ᵐ y ∂(μ.map (Function.uncurry F)),
      fiberKernelSizePow κ p y = (∫⁻ q, ENNReal.ofReal (f q) ∂(κ ×ₖ κ) y).toReal ∧
        ∫⁻ q, ENNReal.ofReal (f q) ∂(κ ×ₖ κ) y ≤ ENNReal.ofReal (maxFiberPairDistPow F M₁ E p) := by
  intro f; have : IsFiniteKernel κ := hdis.isFiniteKernel
  have hf_meas : Measurable f := (continuous_pairDistPow X Z hp).measurable
  have hf_enn := ENNReal.measurable_ofReal.comp hf_meas
  let v_max := maxFiberPairDistPow F M₁ E p
  filter_upwards [ae_fiber_mem_support (hM₁.isClosed.measurableSet.prod hE) hsupp hdis]
    with y ⟨hyN, hae_M⟩
  have : IsProbabilityMeasure (κ y) := hdis.isProbabilityMeasure_of_notMem hyN
  have h_in : ∀ᵐ q₁ ∂(κ y), ∫ q₂, f (q₁, q₂) ∂(κ y) =
      (∫⁻ q₂, ENNReal.ofReal (f (q₁, q₂)) ∂(κ y)).toReal ∧
      ∫⁻ q₂, ENNReal.ofReal (f (q₁, q₂)) ∂(κ y) ≤ ENNReal.ofReal v_max :=
    hae_M.mono fun q₁ ⟨hq₁M, hq₁F⟩ ↦
      ⟨integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.rpow_nonneg dist_nonneg p)
        (hf_meas.comp measurable_prodMk_left).aestronglyMeasurable,
       (lintegral_mono_ae (hae_M.mono fun q₂ ⟨hq₂M, hq₂F⟩ ↦ ENNReal.ofReal_le_ofReal
         (dist_rpow_le_maxFiberPairDistPow hM₁ hp (hq₁F ▸ mem_measurementImage_of_mem hq₁M.1 hq₁M.2)
            (mem_feasibleSet_iff.mpr ⟨hq₁M.1, q₁.2, hq₁M.2, hq₁F⟩)
            (mem_feasibleSet_iff.mpr ⟨hq₂M.1, q₂.2, hq₂M.2, hq₂F⟩)))).trans_eq (by
          simp only [lintegral_const, measure_univ, mul_one, v_max])⟩
  have h_out : Measurable (fun q₁ ↦ (∫⁻ q₂, ENNReal.ofReal (f (q₁, q₂)) ∂(κ y)).toReal) :=
    ENNReal.measurable_toReal.comp
      (Measurable.lintegral_kernel_prod_right' (κ := Kernel.const (X × Z) (κ y)) hf_enn)
  rw [fiberKernelSizePow_apply, integral_congr_ae (h_in.mono fun _ h ↦ h.1),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
      h_out.aestronglyMeasurable,
    lintegral_congr_ae (h_in.mono fun _ ⟨_, hle⟩ ↦
      ENNReal.ofReal_toReal (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne)]
  have hprod : (∫⁻ q₁, ∫⁻ q₂, ENNReal.ofReal (f (q₁, q₂)) ∂(κ y) ∂(κ y)) =
      ∫⁻ q, ENNReal.ofReal (f q) ∂(κ ×ₖ κ) y := (Kernel.lintegral_prod κ κ y hf_enn).symm
  rw [hprod]
  refine ⟨rfl, ?_⟩
  rw [← hprod]
  exact (lintegral_mono_ae (h_in.mono fun _ h ↦ h.2)).trans_eq (by simp [v_max])

/-- Domain-restricted set-integral representation of the $p$-th power asymptotic average kernel
size matching `eq:kersizegudd` (`arxivedited.tex:1606-1608`). -/
theorem asymptoticAverageKernelSize_rpow_eq_setIntegral {X Z Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Z] [MeasurableSpace Z]
    [MeasurableSpace Y] {F : X → Z → Y} {M₁ : Set X} {E : Set Z} (hM₁ : IsCompact M₁)
    (hE : MeasurableSet E) {μ : Measure (X × Z)} (hsupp : μ (M₁ ×ˢ E)ᶜ = 0)
    (hM₂ : MeasurableSet (measurementImage F M₁ E))
    {N : Set Y} {κ : Kernel Y (X × Z)}
    (hdis : IsFiberwiseDisintegration (Function.uncurry F) μ N κ) {p : ℝ} (hp : 0 < p) :
    (asymptoticAverageKernelSize F μ κ p) ^ p =
      ∫ y in measurementImage F M₁ E,
        ∫ q₁ in (M₁ ×ˢ E) ∩ Function.uncurry F ⁻¹' {y},
          ∫ q₂ in (M₁ ×ˢ E) ∩ Function.uncurry F ⁻¹' {y},
            (dist q₁.1 q₂.1) ^ p ∂(κ y) ∂(κ y) ∂(μ.map (Function.uncurry F)) := by
  have hM : MeasurableSet (M₁ ×ˢ E) := hM₁.isClosed.measurableSet.prod hE
  have hM₂_null : (μ.map (Function.uncurry F)) (measurementImage F M₁ E)ᶜ = 0 := by
    by_cases hae : AEMeasurable (Function.uncurry F) μ
    · rw [Measure.map_apply_of_aemeasurable hae hM₂.compl]
      exact measure_mono_null (t := (M₁ ×ˢ E)ᶜ)
        (fun q hq hmem ↦ hq (mem_measurementImage_of_mem hmem.1 hmem.2)) hsupp
    · by_cases hμ0 : μ = 0
      · rw [hμ0, Measure.map_zero]; rfl
      · have : Nonempty Y := by
          by_contra hY
          have : IsEmpty Y := not_nonempty_iff.mp hY
          have : IsEmpty (X × Z) := Function.isEmpty (Function.uncurry F)
          exact hμ0 (Subsingleton.elim μ 0)
        let y₀ : Y := Classical.ofNonempty
        have hmap : μ.map (Function.uncurry F) = Measure.dirac y₀ :=
          Measure.map_of_not_aemeasurable_of_ne_zero hae hμ0
        have hy₀N : y₀ ∉ N := by
          intro hyN
          have hN0 := hdis.map_null
          rw [hmap, Measure.dirac_apply' _ hdis.measurableSet, Set.indicator_of_mem hyN] at hN0
          exact one_ne_zero hN0
        have hκM : κ y₀ (M₁ ×ˢ E)ᶜ = 0 := by
          have h0 : ∫⁻ y, κ y (M₁ ×ˢ E)ᶜ ∂(μ.map (Function.uncurry F)) = 0 :=
            (hdis.lintegral_apply_eq hM.compl).trans hsupp
          rwa [hmap, lintegral_dirac' _ (κ.measurable_coe hM.compl)] at h0
        have hκF := hdis.fiber_compl_null_of_notMem hy₀N
        have hκ_inter : κ y₀ ((M₁ ×ˢ E) ∩ Function.uncurry F ⁻¹' {y₀})ᶜ = 0 := by
          rw [Set.compl_inter]
          exact measure_union_null hκM hκF
        have := hdis.isProbabilityMeasure_of_notMem hy₀N
        have hne : ((M₁ ×ˢ E) ∩ Function.uncurry F ⁻¹' {y₀}).Nonempty := by
          rw [Set.nonempty_iff_ne_empty]
          intro hem
          rw [hem, Set.compl_empty, measure_univ] at hκ_inter
          exact one_ne_zero hκ_inter
        obtain ⟨q, hqM, hqF⟩ := hne
        have hy₀M₂ : y₀ ∈ measurementImage F M₁ E :=
          (Set.mem_singleton_iff.mp hqF) ▸ mem_measurementImage_of_mem hqM.1 hqM.2
        rw [hmap, Measure.dirac_apply' _ hM₂.compl, Set.indicator_of_notMem (not_not.mpr hy₀M₂)]
  rw [Measure.restrict_eq_self_of_ae_mem
        ((measure_eq_zero_iff_ae_notMem.mp hM₂_null).mono fun _ h ↦ not_not.mp h),
      asymptoticAverageKernelSize_rpow_eq F μ κ hp]
  refine integral_congr_ae ((ae_fiber_mem_support hM hsupp hdis).mono fun y ⟨_, hae_q⟩ ↦ ?_)
  have hres : (κ y).restrict ((M₁ ×ˢ E) ∩ Function.uncurry F ⁻¹' {y}) = κ y :=
    Measure.restrict_eq_self_of_ae_mem hae_q
  dsimp only
  rw [hres]

/-- Domain-restricted set-integral representation of the $p$-th power generalization error. -/
theorem generalizationErrorPow_eq_setIntegral {X Z Y : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [MeasurableSpace Z] {F : X → Z → Y} {M₁ : Set X} {E : Set Z}
    (hM₁ : MeasurableSet M₁) (hE : MeasurableSet E) {μ : Measure (X × Z)}
    (hsupp : μ (M₁ ×ˢ E)ᶜ = 0) (φ : Y → X) (p : ℝ) :
    generalizationErrorPow F μ φ p =
      ∫ q in M₁ ×ˢ E, (dist q.1 (φ (F q.1 q.2))) ^ p ∂(normSignalMeasure μ) := by
  have hres : (normSignalMeasure μ).restrict (M₁ ×ˢ E) = normSignalMeasure μ := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.restrict_apply hs, ← measure_inter_add_sdiff s (hM₁.prod hE)]
    have hdiff : normSignalMeasure μ (s \ (M₁ ×ˢ E)) = 0 :=
      measure_mono_null (Set.sdiff_subset_compl s (M₁ ×ˢ E)) (normSignalMeasure_compl_null μ hsupp)
    rw [hdiff, add_zero]
  rw [generalizationErrorPow_def, hres]

/-- **Direct proof of `[Gottschling et al. 2023, Theorem 3.9]` (`Γ ≤ E(φ)`)** under standard Lean
axioms. -/
theorem half_asymptoticAverageKernelSize_le_generalizationError {X Z Y : Type*}
    [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    [MeasurableSpace Y] {F : X → Z → Y} {M₁ : Set X} {E : Set Z} (hM₁ : IsCompact M₁)
    (hE : MeasurableSet E) (μ : Measure (X × Z)) [IsFiniteMeasure μ] (hsupp : μ (M₁ ×ˢ E)ᶜ = 0)
    (hpos : 0 < μ (M₁ ×ˢ E)) {N : Set Y} {κ : Kernel Y (X × Z)}
    (hdis : IsFiberwiseDisintegration (Function.uncurry F) μ N κ) (φ : Y → X) {p : ℝ} (hp : 1 ≤ p)
    (hg_int : Integrable (fun q : X × Z ↦ (dist q.1 (φ (F q.1 q.2))) ^ p) μ) :
    (1 / 2 : ℝ) * normAsymptoticAverageKernelSize F μ κ p ≤ generalizationError F μ φ p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have : IsFiniteKernel κ := hdis.isFiniteKernel
  let s := Function.uncurry F; let g : X × Z → ℝ := fun q ↦ (dist q.1 (φ (F q.1 q.2))) ^ p
  let g₀ := hg_int.aestronglyMeasurable.mk g
  have hg₀_meas := hg_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_ae : g =ᵐ[μ] g₀ := hg_int.aestronglyMeasurable.ae_eq_mk
  obtain ⟨B, hB_sub, hB_meas, hB_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hg_ae)
  have hκ_B : ∀ᵐ y ∂(μ.map s), κ y B = 0 := (lintegral_eq_zero_iff (κ.measurable_coe hB_meas)).mp
    ((hdis.lintegral_apply_eq hB_meas).trans hB_null)
  let f : (X × Z) × (X × Z) → ℝ := fun q ↦ (dist q.1.1 q.2.1) ^ p
  have hf_enn : Measurable (fun q : (X × Z) × (X × Z) ↦ ENNReal.ofReal (f q)) :=
    ENNReal.measurable_ofReal.comp (continuous_pairDistPow X Z hp_pos.le).measurable
  have hg₀_enn : Measurable (fun q : X × Z ↦ ENNReal.ofReal (g₀ q)) :=
    ENNReal.measurable_ofReal.comp hg₀_meas
  have h_pt : ∀ᵐ y ∂(μ.map s), ∫⁻ q₁, ∫⁻ q₂, ENNReal.ofReal (f (q₁, q₂)) ∂(κ y) ∂(κ y) ≤
      ENNReal.ofReal ((2 : ℝ) ^ p) * ∫⁻ q, ENNReal.ofReal (g₀ q) ∂(κ y) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hdis.map_null, hκ_B] with y hyN hyB
    have : IsProbabilityMeasure (κ y) := hdis.isProbabilityMeasure_of_notMem hyN
    have hae_q : ∀ᵐ q ∂(κ y), q ∈ s ⁻¹' {y} ∧ g q = g₀ q := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hdis.fiber_compl_null_of_notMem hyN),
        measure_eq_zero_iff_ae_notMem.mp hyB] with q h1 h2
      have h1' : q ∈ s ⁻¹' {y} := not_not.mp h1
      exact ⟨h1', by_contra fun hne ↦ h2 (hB_sub hne)⟩
    have h_out : ∫⁻ q₁, ∫⁻ q₂, ENNReal.ofReal (f (q₁, q₂)) ∂(κ y) ∂(κ y) ≤
        ∫⁻ q₁, ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
          (ENNReal.ofReal (g₀ q₁) + ∫⁻ q₂, ENNReal.ofReal (g₀ q₂) ∂(κ y)) ∂(κ y) := by
      refine lintegral_mono_ae (hae_q.mono fun q₁ ⟨hq₁s, hq₁g⟩ ↦ ?_)
      calc ∫⁻ q₂, ENNReal.ofReal (f (q₁, q₂)) ∂(κ y)
          ≤ ∫⁻ q₂, ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
              (ENNReal.ofReal (g₀ q₁) + ENNReal.ofReal (g₀ q₂)) ∂(κ y) := by
            refine lintegral_mono_ae (hae_q.mono fun q₂ ⟨hq₂s, hq₂g⟩ ↦ ?_)
            have hpow := (Real.rpow_le_rpow dist_nonneg (dist_triangle_right q₁.1 q₂.1 (φ y))
              hp_pos.le).trans (real_add_rpow_le_two_rpow_sub_one_mul dist_nonneg dist_nonneg hp)
            rw [show (dist q₁.1 (φ y)) ^ p = g₀ q₁ by
                  rw [← hq₁g]; simp [g, show F q₁.1 q₁.2 = y from hq₁s],
                show (dist q₂.1 (φ y)) ^ p = g₀ q₂ by
                  rw [← hq₂g]; simp [g, show F q₂.1 q₂.2 = y from hq₂s]] at hpow
            refine (ENNReal.ofReal_le_ofReal hpow).trans ?_
            rw [ENNReal.ofReal_mul (by positivity)]; gcongr; exact ENNReal.ofReal_add_le
        _ = ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
              (ENNReal.ofReal (g₀ q₁) + ∫⁻ q₂, ENNReal.ofReal (g₀ q₂) ∂(κ y)) := by
            have hadd : ∫⁻ q₂, (ENNReal.ofReal (g₀ q₁) + ENNReal.ofReal (g₀ q₂)) ∂(κ y) =
                ENNReal.ofReal (g₀ q₁) + ∫⁻ q₂, ENNReal.ofReal (g₀ q₂) ∂(κ y) := by
              rw [lintegral_add_left (f := fun _ ↦ ENNReal.ofReal (g₀ q₁)) measurable_const
                (fun q₂ ↦ ENNReal.ofReal (g₀ q₂)), lintegral_const, measure_univ, mul_one]
            have hm_in : Measurable (fun q₂ ↦ ENNReal.ofReal (g₀ q₁) + ENNReal.ofReal (g₀ q₂)) :=
              measurable_const.add hg₀_enn
            rw [lintegral_const_mul (ENNReal.ofReal ((2 : ℝ) ^ (p - 1))) hm_in, hadd]
    refine h_out.trans_eq ?_
    have hm_outer : Measurable (fun q₁ ↦
        ENNReal.ofReal (g₀ q₁) + ∫⁻ q₂, ENNReal.ofReal (g₀ q₂) ∂(κ y)) :=
      hg₀_enn.add measurable_const
    have hadd_outer : ∫⁻ q₁, (ENNReal.ofReal (g₀ q₁) +
          ∫⁻ q₂, ENNReal.ofReal (g₀ q₂) ∂(κ y)) ∂(κ y) =
        2 * ∫⁻ q, ENNReal.ofReal (g₀ q) ∂(κ y) := by
      rw [lintegral_add_left (f := fun q₁ ↦ ENNReal.ofReal (g₀ q₁)) hg₀_enn
          (fun _ ↦ ∫⁻ q₂, ENNReal.ofReal (g₀ q₂) ∂(κ y)),
        lintegral_const, measure_univ, mul_one, ← two_mul]
    rw [lintegral_const_mul _ hm_outer, hadd_outer, ← mul_assoc, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by positivity),
      show (2 : ℝ) ^ (p - 1) * 2 = (2 : ℝ) ^ p by
        simpa using (Real.rpow_add two_pos (p - 1) 1).symm]
  have h_lint_le : ∫⁻ y, ∫⁻ q, ENNReal.ofReal (f q) ∂(κ ×ₖ κ) y ∂(μ.map s) ≤
      ENNReal.ofReal ((2 : ℝ) ^ p) * ENNReal.ofReal (∫ q, g q ∂μ) := by
    have hprod_eq : ∀ y, ∫⁻ q, ENNReal.ofReal (f q) ∂(κ ×ₖ κ) y =
        ∫⁻ q₁, ∫⁻ q₂, ENNReal.ofReal (f (q₁, q₂)) ∂(κ y) ∂(κ y) := fun y ↦
      Kernel.lintegral_prod κ κ y hf_enn
    simp_rw [hprod_eq]
    calc ∫⁻ y, ∫⁻ q₁, ∫⁻ q₂, ENNReal.ofReal (f (q₁, q₂)) ∂(κ y) ∂(κ y) ∂(μ.map s)
        ≤ ∫⁻ y, ENNReal.ofReal ((2 : ℝ) ^ p) * ∫⁻ q, ENNReal.ofReal (g₀ q) ∂(κ y) ∂(μ.map s) :=
          lintegral_mono_ae h_pt
      _ = ENNReal.ofReal ((2 : ℝ) ^ p) * ENNReal.ofReal (∫ q, g q ∂μ) := by
          have hdis_g : ∫⁻ y, ∫⁻ q, ENNReal.ofReal (g₀ q) ∂(κ y) ∂(μ.map s) =
              ∫⁻ q, ENNReal.ofReal (g₀ q) ∂μ := (hdis.lintegral_eq hg₀_enn).symm
          rw [lintegral_const_mul _ hg₀_enn.lintegral_kernel, hdis_g,
            ← ofReal_integral_eq_lintegral_ofReal (hg_int.congr hg_ae)
              (hg_ae.mono fun _ h ↦ h ▸ Real.rpow_nonneg dist_nonneg p),
            integral_congr_ae hg_ae.symm]
  have hf_ae := fiberKernelSizePow_ae_eq_toReal hM₁ hE hsupp hdis hp_pos.le
  have h_ker_le : (asymptoticAverageKernelSize F μ κ p) ^ p ≤ (2 : ℝ) ^ p * ∫ q, g q ∂μ := by
    rw [asymptoticAverageKernelSize_rpow_eq F μ κ hp_pos]
    change ∫ y, fiberKernelSizePow κ p y ∂(μ.map s) ≤ (2 : ℝ) ^ p * ∫ q, g q ∂μ
    rw [integral_congr_ae (hf_ae.mono fun _ h ↦ h.1), integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
        (ENNReal.measurable_toReal.comp hf_enn.lintegral_kernel).aestronglyMeasurable,
      lintegral_congr_ae (hf_ae.mono fun _ ⟨_, hle⟩ ↦
        ENNReal.ofReal_toReal (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne)]
    have h_nn : 0 ≤ ∫ q, g q ∂μ := integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg p
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (h_lint_le.trans_eq (ENNReal.ofReal_mul (by positivity)).symm)
  have hμ_pos : 0 < (μ Set.univ).toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le hpos (measure_mono (Set.subset_univ _))).ne'
      (measure_ne_top μ _)
  have h_norm_le : normAsymptoticAverageKernelSizePow F μ κ p ≤
      (2 : ℝ) ^ p * generalizationErrorPow F μ φ p := by
    rw [normAsymptoticAverageKernelSizePow_def, generalizationErrorPow_def, normSignalMeasure_def,
      integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
    exact (mul_le_mul_of_nonneg_left h_ker_le (inv_nonneg.mpr hμ_pos.le)).trans_eq (by ring)
  have h_rpow : normAsymptoticAverageKernelSize F μ κ p ≤ 2 * generalizationError F μ φ p := by
    rw [normAsymptoticAverageKernelSize_def, generalizationError_def]
    calc (normAsymptoticAverageKernelSizePow F μ κ p) ^ (1 / p)
        ≤ ((2 : ℝ) ^ p * generalizationErrorPow F μ φ p) ^ (1 / p) :=
          Real.rpow_le_rpow (normAsymptoticAverageKernelSizePow_nonneg F μ κ p) h_norm_le
            (one_div_pos.mpr hp_pos).le
      _ = 2 * (generalizationErrorPow F μ φ p) ^ (1 / p) := by
          rw [Real.mul_rpow (by positivity) (generalizationErrorPow_nonneg F μ φ p),
            ← Real.rpow_mul (by norm_num), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  linarith

/-- Unnormalized scaling identities from Figure `fig:comaprisondiag` (`arxivedited.tex:1646-1690`):
multiplication by `(μ (M₁ ×ˢ E)).toReal ^ (1 / p)` (equivalently
`((μ.map (Function.uncurry F)) (measurementImage F M₁ E)).toReal ^ (1 / p)`) recovers
`asymptoticAverageKernelSize` and the unnormalized generalization error
`(∫ q, dist q.1 (φ (F q.1 q.2)) ^ p ∂μ) ^ (1 / p)`, preserving the factor-`1 / 2` bound. -/
theorem fig_comparison_diag_scaling {X Z Y : Type*}
    [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    [MeasurableSpace Y] {F : X → Z → Y} {M₁ : Set X} {E : Set Z} (hM₁ : IsCompact M₁)
    (hE : MeasurableSet E) (hF : Measurable ((M₁ ×ˢ E).domRestrict (Function.uncurry F)))
    (μ : Measure (X × Z)) [IsFiniteMeasure μ] (hsupp : μ (M₁ ×ˢ E)ᶜ = 0)
    (hpos : 0 < μ (M₁ ×ˢ E)) (hM₂ : MeasurableSet (measurementImage F M₁ E))
    {N : Set Y} {κ : Kernel Y (X × Z)}
    (hdis : IsFiberwiseDisintegration (Function.uncurry F) μ N κ) (φ : Y → X) {p : ℝ}
    (hp : 1 ≤ p) (hg_int : Integrable (fun q : X × Z ↦ (dist q.1 (φ (F q.1 q.2))) ^ p) μ) :
    let c : ℝ := ((μ.map (Function.uncurry F)) (measurementImage F M₁ E)).toReal ^ (1 / p)
    ((μ.map (Function.uncurry F)) (measurementImage F M₁ E) = μ (M₁ ×ˢ E)) ∧
      c * normAsymptoticAverageKernelSize F μ κ p = asymptoticAverageKernelSize F μ κ p ∧
      c * generalizationError F μ φ p =
        (∫ q : X × Z, (dist q.1 (φ (F q.1 q.2))) ^ p ∂μ) ^ (1 / p) ∧
      (1 / 2 : ℝ) * asymptoticAverageKernelSize F μ κ p ≤
        (∫ q : X × Z, (dist q.1 (φ (F q.1 q.2))) ^ p ∂μ) ^ (1 / p) := by
  intro c
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have himg := map_uncurry_measurementImage_eq hM₁.isClosed.measurableSet hE hF μ hsupp hM₂
  have huniv_eq : μ Set.univ = μ (M₁ ×ˢ E) := measure_univ_eq_of_compl_null μ hsupp
  have hμ_pos : 0 < (μ Set.univ).toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le hpos (measure_mono (Set.subset_univ _))).ne'
      (measure_ne_top μ _)
  have hc_eq : c = (μ Set.univ).toReal ^ (1 / p) := by simp [c, himg, huniv_eq]
  have hpow_ker : c * normAsymptoticAverageKernelSize F μ κ p =
      asymptoticAverageKernelSize F μ κ p := by
    rw [hc_eq, normAsymptoticAverageKernelSize_def, normAsymptoticAverageKernelSizePow_def,
      ← Real.mul_rpow hμ_pos.le (mul_nonneg (inv_nonneg.mpr hμ_pos.le)
        (Real.rpow_nonneg (asymptoticAverageKernelSize_nonneg F μ κ p) p)),
      ← mul_assoc, mul_inv_cancel₀ hμ_pos.ne', one_mul,
      ← Real.rpow_mul (asymptoticAverageKernelSize_nonneg F μ κ p),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hpow_err : c * generalizationError F μ φ p =
      (∫ q : X × Z, (dist q.1 (φ (F q.1 q.2))) ^ p ∂μ) ^ (1 / p) := by
    rw [hc_eq, generalizationError_def, generalizationErrorPow_def, normSignalMeasure_def,
      integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ← Real.mul_rpow hμ_pos.le (mul_nonneg (inv_nonneg.mpr hμ_pos.le)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg p)),
      ← mul_assoc, mul_inv_cancel₀ hμ_pos.ne', one_mul]
  have hle := half_asymptoticAverageKernelSize_le_generalizationError hM₁ hE μ hsupp hpos hdis φ hp
    hg_int
  have hmul : (1 / 2 : ℝ) * (c * normAsymptoticAverageKernelSize F μ κ p) ≤
      c * generalizationError F μ φ p := by
    rw [← mul_left_comm]
    exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  exact ⟨himg, hpow_ker, hpow_err, hpow_ker ▸ hpow_err ▸ hmul⟩

end AsymptoticLowerBound

end Papers.arxiv_2510_10229
