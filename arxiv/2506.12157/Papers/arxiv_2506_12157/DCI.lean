module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Troy Butler, John Jakeman, Michael Pilosov, Scott Walsh, and Timothy Wildey, "Optimal
Experimental Design Criteria for Data-Consistent Inversion", arXiv:2506.12157 (v1),
https://arxiv.org/abs/2506.12157v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Data-Consistent Inversion Setup and Pullback Consistency

This module formalizes the measure-theoretic formulation of Data-Consistent Inversion (DCI)
on arbitrary measurable spaces `(Λ, μΛ)` and `(D, μD)`, together with a concrete non-vacuity
example on `EuclideanSpace ℝ (Fin 2)` and `ℝ`.

## Main declarations

* `IsConsistent`, `initMeas`, `predMeas`, `predDens`, `PredictabilityAssumption`.
* `updateRatio`, `updatedDens`, `updatedMeas`, `updatedMeas_eq_initMeas_withDensity`.
* `absolutelyContinuous_obsMeas_of_predictability`, `updatedMeas_isConsistent`,
  `lintegral_updateRatio_eq_one`, `ae_updateRatio_le_of_predictability`,
  `ae_eq_div_predDens_of_isConsistent`, `withDensity_comp_eq_updatedMeas_of_isConsistent`.
* `updatedMeas_example_isConsistent`, `lintegral_updateRatio_example_eq_one`: non-vacuity witness
  on `EuclideanSpace ℝ (Fin 2)` and `ℝ`.

## Source correspondence & errata

* `OED-SVD-main.tex`, Section `sec:DCI-review` (lines 282–392),
  `arXiv:2506.12157v1`: `eq:consistent`, `assump:dom`, `eq:upd_dens`, and lines 370–390.
* In `assump:dom` (`OED-SVD-main.tex:367`), `∃ C_α > 0` is followed by `C_p` in the display;
  formalized with the single constant `C`.
-/

public section

namespace Papers.arxiv_2506_12157

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

section Consistency

variable {Λ D : Type*} [MeasurableSpace Λ] [MeasurableSpace D]

/-- A measure `P` on `Λ` satisfies the DCI consistency condition for `Q : Λ → D` and `obs` on `D`
when `P.map Q = obs`. -/
def IsConsistent (Q : Λ → D) (P : Measure Λ) (obs : Measure D) : Prop :=
  P.map Q = obs

theorem isConsistent_def :
    (IsConsistent : (Λ → D) → Measure Λ → Measure D → Prop) =
      fun Q P obs ↦ P.map Q = obs := by rfl

@[simp]
theorem isConsistent_iff (Q : Λ → D) (P : Measure Λ) (obs : Measure D) :
    IsConsistent Q P obs ↔ P.map Q = obs := by rfl

theorem IsConsistent.map_eq {Q : Λ → D} {P : Measure Λ} {obs : Measure D}
    (h : IsConsistent Q P obs) : P.map Q = obs := by exact h

theorem IsConsistent.apply_preimage {Q : Λ → D} {P : Measure Λ} {obs : Measure D}
    (h : IsConsistent Q P obs) (hQ : Measurable Q) {A : Set D} (hA : MeasurableSet A) :
    P (Q ⁻¹' A) = obs A := by rw [← Measure.map_apply hQ hA, h.map_eq]

theorem IsConsistent.apply_preimage_of_aemeasurable {Q : Λ → D} {P : Measure Λ}
    {obs : Measure D} (h : IsConsistent Q P obs) (hQ : AEMeasurable Q P) {A : Set D}
    (hA : MeasurableSet A) : P (Q ⁻¹' A) = obs A := by
  rw [← Measure.map_apply_of_aemeasurable hQ hA, h.map_eq]

/-- Pushforward consistency holds iff `obs A = P (Q ⁻¹' A)` for all measurable `A : Set D`. -/
theorem isConsistent_iff_forall_preimage {Q : Λ → D} {P : Measure Λ} (hQ : Measurable Q)
    (obs : Measure D) :
    IsConsistent Q P obs ↔ ∀ A : Set D, MeasurableSet A → obs A = P (Q ⁻¹' A) := by
  rw [isConsistent_iff, Measure.ext_iff]
  refine forall₂_congr fun A hA ↦ ?_
  rw [Measure.map_apply hQ hA, eq_comm]

end Consistency

section InitialMeasure

variable {Λ : Type*} [MeasurableSpace Λ]

/-- The initial measure on `Λ` formed by weighting the dominating measure `μΛ` by `initDens`. -/
noncomputable def initMeas (μΛ : Measure Λ) (initDens : Λ → ℝ≥0∞) : Measure Λ :=
  μΛ.withDensity initDens

theorem initMeas_def :
    (initMeas : Measure Λ → (Λ → ℝ≥0∞) → Measure Λ) =
      fun μΛ initDens ↦ μΛ.withDensity initDens := by rfl

theorem initMeas_eq_withDensity (μΛ : Measure Λ) (initDens : Λ → ℝ≥0∞) :
    initMeas μΛ initDens = μΛ.withDensity initDens := by rfl

@[simp]
theorem initMeas_apply (μΛ : Measure Λ) (initDens : Λ → ℝ≥0∞) {s : Set Λ}
    (hs : MeasurableSet s) : initMeas μΛ initDens s = ∫⁻ x in s, initDens x ∂μΛ := by
  rw [initMeas_eq_withDensity, withDensity_apply initDens hs]

theorem initMeas_absolutelyContinuous (μΛ : Measure Λ) (initDens : Λ → ℝ≥0∞) :
    initMeas μΛ initDens ≪ μΛ := by
  rw [initMeas_eq_withDensity]; exact withDensity_absolutelyContinuous μΛ initDens

/-- If `initDens` integrates to `1` wrt `μΛ`, `initMeas μΛ initDens` is a probability measure. -/
theorem isProbabilityMeasure_initMeas (μΛ : Measure Λ) (initDens : Λ → ℝ≥0∞)
    (h_one : ∫⁻ x, initDens x ∂μΛ = 1) : IsProbabilityMeasure (initMeas μΛ initDens) where
  measure_univ := by rw [initMeas_apply _ _ MeasurableSet.univ, Measure.restrict_univ, h_one]

/-- If `initDens` has finite integral wrt `μΛ`, `initMeas μΛ initDens` is a finite measure. -/
theorem isFiniteMeasure_initMeas (μΛ : Measure Λ) (initDens : Λ → ℝ≥0∞)
    (h_ne_top : ∫⁻ x, initDens x ∂μΛ ≠ ∞) : IsFiniteMeasure (initMeas μΛ initDens) := by
  rw [initMeas_eq_withDensity]; exact isFiniteMeasure_withDensity h_ne_top

end InitialMeasure

section PredictedMeasure

variable {Λ D : Type*} [MeasurableSpace Λ] [MeasurableSpace D]

/-- The predicted measure on `D` obtained by pushing forward `initMeas μΛ initDens` along `Q`. -/
noncomputable def predMeas (μΛ : Measure Λ) (initDens : Λ → ℝ≥0∞) (Q : Λ → D) : Measure D :=
  (initMeas μΛ initDens).map Q

theorem predMeas_def :
    (predMeas : Measure Λ → (Λ → ℝ≥0∞) → (Λ → D) → Measure D) =
      fun μΛ initDens Q ↦ (initMeas μΛ initDens).map Q := by rfl

theorem predMeas_eq_map (μΛ : Measure Λ) (initDens : Λ → ℝ≥0∞) (Q : Λ → D) :
    predMeas μΛ initDens Q = (initMeas μΛ initDens).map Q := by rfl

@[simp]
theorem predMeas_apply (μΛ : Measure Λ) (initDens : Λ → ℝ≥0∞) {Q : Λ → D} (hQ : Measurable Q)
    {A : Set D} (hA : MeasurableSet A) :
    predMeas μΛ initDens Q A = ∫⁻ x in Q ⁻¹' A, initDens x ∂μΛ := by
  rw [predMeas_eq_map, Measure.map_apply hQ hA, initMeas_apply _ _ (hQ hA)]

theorem isConsistent_initMeas_predMeas (μΛ : Measure Λ) (initDens : Λ → ℝ≥0∞) (Q : Λ → D) :
    IsConsistent Q (initMeas μΛ initDens) (predMeas μΛ initDens Q) := by
  rw [isConsistent_iff, predMeas_eq_map]

/-- When `initDens` integrates to `1`, `predMeas μΛ initDens Q` is a probability measure. -/
theorem isProbabilityMeasure_predMeas (μΛ : Measure Λ) (initDens : Λ → ℝ≥0∞) (Q : Λ → D)
    (h_one : ∫⁻ x, initDens x ∂μΛ = 1) : IsProbabilityMeasure (predMeas μΛ initDens Q) := by
  have := isProbabilityMeasure_initMeas μΛ initDens h_one
  rw [predMeas_eq_map]; infer_instance

/-- When `initDens` has finite integral, `predMeas μΛ initDens Q` is a finite measure. -/
theorem isFiniteMeasure_predMeas (μΛ : Measure Λ) (initDens : Λ → ℝ≥0∞) (Q : Λ → D)
    (h_ne_top : ∫⁻ x, initDens x ∂μΛ ≠ ∞) : IsFiniteMeasure (predMeas μΛ initDens Q) := by
  have := isFiniteMeasure_initMeas μΛ initDens h_ne_top
  rw [predMeas_eq_map]; exact Measure.isFiniteMeasure_map _ Q

/-- The predicted density on `D`, defined as the Radon–Nikodym derivative of `predMeas` wrt
`μD`. -/
noncomputable def predDens (μΛ : Measure Λ) (μD : Measure D) (initDens : Λ → ℝ≥0∞)
    (Q : Λ → D) : D → ℝ≥0∞ :=
  (predMeas μΛ initDens Q).rnDeriv μD

theorem predDens_def :
    (predDens : Measure Λ → Measure D → (Λ → ℝ≥0∞) → (Λ → D) → D → ℝ≥0∞) =
      fun μΛ μD initDens Q ↦ (predMeas μΛ initDens Q).rnDeriv μD := by rfl

theorem predDens_eq_rnDeriv (μΛ : Measure Λ) (μD : Measure D) (initDens : Λ → ℝ≥0∞)
    (Q : Λ → D) : predDens μΛ μD initDens Q = (predMeas μΛ initDens Q).rnDeriv μD := by rfl

@[fun_prop]
theorem measurable_predDens (μΛ : Measure Λ) (μD : Measure D) (initDens : Λ → ℝ≥0∞)
    (Q : Λ → D) : Measurable (predDens μΛ μD initDens Q) := by
  rw [predDens_eq_rnDeriv]; exact Measure.measurable_rnDeriv _ _

/-- Under `predMeas ≪ μD` and `SigmaFinite μD`, weighting `μD` by `predDens` recovers
`predMeas`. -/
theorem withDensity_predDens_eq (μΛ : Measure Λ) (μD : Measure D) [SigmaFinite μD]
    (initDens : Λ → ℝ≥0∞) (Q : Λ → D) (h_ac : predMeas μΛ initDens Q ≪ μD) :
    μD.withDensity (predDens μΛ μD initDens Q) = predMeas μΛ initDens Q := by
  have : SFinite (predMeas μΛ initDens Q) := sfinite_of_absolutelyContinuous h_ac
  rw [predDens_eq_rnDeriv]; exact Measure.withDensity_rnDeriv_eq (predMeas μΛ initDens Q) μD h_ac

/-- For a `σ`-finite predicted measure, `predDens` is finite `μD`-almost everywhere. -/
theorem predDens_ae_ne_top (μΛ : Measure Λ) (μD : Measure D) (initDens : Λ → ℝ≥0∞)
    (Q : Λ → D) [SigmaFinite (predMeas μΛ initDens Q)] :
    ∀ᵐ q ∂μD, predDens μΛ μD initDens Q q ≠ ∞ := by
  rw [predDens_eq_rnDeriv]; exact Measure.rnDeriv_ne_top (predMeas μΛ initDens Q) μD

end PredictedMeasure

section Predictability

variable {D : Type*} [MeasurableSpace D]

/-- The DCI predictability assumption: `∃ C > 0` such that `obsDens ≤ C * predDens` `μD`-a.e. -/
def PredictabilityAssumption (μD : Measure D) (obsDens predDens : D → ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᵐ q ∂μD, obsDens q ≤ ENNReal.ofReal C * predDens q

theorem predictabilityAssumption_def :
    (PredictabilityAssumption : Measure D → (D → ℝ≥0∞) → (D → ℝ≥0∞) → Prop) =
      fun μD obsDens predDens ↦
        ∃ C : ℝ, 0 < C ∧ ∀ᵐ q ∂μD, obsDens q ≤ ENNReal.ofReal C * predDens q := by rfl

@[simp]
theorem predictabilityAssumption_iff (μD : Measure D) (obsDens predDens : D → ℝ≥0∞) :
    PredictabilityAssumption μD obsDens predDens ↔
      ∃ C : ℝ, 0 < C ∧ ∀ᵐ q ∂μD, obsDens q ≤ ENNReal.ofReal C * predDens q := by rfl

/-- Predictability is invariant under `μD`-almost everywhere modifications of the densities. -/
theorem PredictabilityAssumption.congr_ae {μD : Measure D}
    {obsDens obsDens' predDens₁ predDens₂ : D → ℝ≥0∞}
    (h : PredictabilityAssumption μD obsDens predDens₁)
    (h_obs : obsDens =ᵐ[μD] obsDens') (h_pred : predDens₁ =ᵐ[μD] predDens₂) :
    PredictabilityAssumption μD obsDens' predDens₂ := by
  obtain ⟨C, hC_pos, hC⟩ := (predictabilityAssumption_iff μD obsDens predDens₁).mp h
  refine (predictabilityAssumption_iff μD obsDens' predDens₂).mpr ⟨C, hC_pos, ?_⟩
  filter_upwards [hC, h_obs, h_pred] with q hq hqo hqp
  simpa only [← hqo, ← hqp] using hq

/-- If `obsDens` satisfies `PredictabilityAssumption` relative to `predDens'`, then
`μD.withDensity obsDens ≪ μD.withDensity predDens'`. -/
theorem absolutelyContinuous_withDensity_of_predictability {μD : Measure D}
    {obsDens predDens' : D → ℝ≥0∞} (h_dom : PredictabilityAssumption μD obsDens predDens') :
    μD.withDensity obsDens ≪ μD.withDensity predDens' := by
  obtain ⟨C, _, hC⟩ := (predictabilityAssumption_iff μD obsDens predDens').mp h_dom
  refine Measure.absolutelyContinuous_of_le_smul (c := ENNReal.ofReal C) ?_
  calc μD.withDensity obsDens
    _ ≤ μD.withDensity (fun q ↦ ENNReal.ofReal C * predDens' q) := withDensity_mono hC
    _ = ENNReal.ofReal C • μD.withDensity predDens' :=
        withDensity_smul' (ENNReal.ofReal C) predDens' ENNReal.ofReal_ne_top

end Predictability

section UpdateDefinitions

variable {Λ D : Type*}

/-- The DCI density update ratio `r(x) = obsDens(Q x) / predDens(Q x)`. -/
noncomputable def updateRatio (obsDens predDens : D → ℝ≥0∞) (Q : Λ → D) (x : Λ) : ℝ≥0∞ :=
  obsDens (Q x) / predDens (Q x)

theorem updateRatio_def :
    (updateRatio : (D → ℝ≥0∞) → (D → ℝ≥0∞) → (Λ → D) → Λ → ℝ≥0∞) =
      fun obsDens predDens Q x ↦ obsDens (Q x) / predDens (Q x) := by rfl

@[simp]
theorem updateRatio_apply (obsDens predDens : D → ℝ≥0∞) (Q : Λ → D) (x : Λ) :
    updateRatio obsDens predDens Q x = obsDens (Q x) / predDens (Q x) := by rfl

@[fun_prop]
theorem measurable_updateRatio [MeasurableSpace Λ] [MeasurableSpace D]
    {obsDens predDens : D → ℝ≥0∞} {Q : Λ → D} (h_obs : Measurable obsDens)
    (h_pred : Measurable predDens) (hQ : Measurable Q) :
    Measurable (updateRatio obsDens predDens Q) := by
  change Measurable (fun x ↦ obsDens (Q x) / predDens (Q x)); exact (h_obs.div h_pred).comp hQ

/-- The DCI updated parameter density `initDens(x) * r(x)`. -/
noncomputable def updatedDens (initDens : Λ → ℝ≥0∞) (obsDens predDens : D → ℝ≥0∞)
    (Q : Λ → D) (x : Λ) : ℝ≥0∞ :=
  initDens x * updateRatio obsDens predDens Q x

theorem updatedDens_def :
    (updatedDens : (Λ → ℝ≥0∞) → (D → ℝ≥0∞) → (D → ℝ≥0∞) → (Λ → D) → Λ → ℝ≥0∞) =
      fun initDens obsDens predDens Q x ↦ initDens x * updateRatio obsDens predDens Q x := by rfl

@[simp]
theorem updatedDens_apply (initDens : Λ → ℝ≥0∞) (obsDens predDens : D → ℝ≥0∞) (Q : Λ → D)
    (x : Λ) :
    updatedDens initDens obsDens predDens Q x =
      initDens x * (obsDens (Q x) / predDens (Q x)) := by rfl

@[fun_prop]
theorem measurable_updatedDens [MeasurableSpace Λ] [MeasurableSpace D]
    {initDens : Λ → ℝ≥0∞} {obsDens predDens : D → ℝ≥0∞} {Q : Λ → D}
    (h_init : Measurable initDens) (h_obs : Measurable obsDens)
    (h_pred : Measurable predDens) (hQ : Measurable Q) :
    Measurable (updatedDens initDens obsDens predDens Q) := by
  change Measurable (fun x ↦ initDens x * updateRatio obsDens predDens Q x)
  exact h_init.mul (measurable_updateRatio h_obs h_pred hQ)

/-- The DCI updated measure on parameter space `Λ` with density `updatedDens` wrt `μΛ`. -/
noncomputable def updatedMeas [MeasurableSpace Λ] (μΛ : Measure Λ) (initDens : Λ → ℝ≥0∞)
    (obsDens predDens : D → ℝ≥0∞) (Q : Λ → D) : Measure Λ :=
  μΛ.withDensity (updatedDens initDens obsDens predDens Q)

theorem updatedMeas_def [MeasurableSpace Λ] :
    (updatedMeas : Measure Λ → (Λ → ℝ≥0∞) → (D → ℝ≥0∞) → (D → ℝ≥0∞) →
      (Λ → D) → Measure Λ) =
      fun μΛ initDens obsDens predDens Q ↦
        μΛ.withDensity (updatedDens initDens obsDens predDens Q) := by rfl

theorem updatedMeas_eq_withDensity [MeasurableSpace Λ] (μΛ : Measure Λ) (initDens : Λ → ℝ≥0∞)
    (obsDens predDens : D → ℝ≥0∞) (Q : Λ → D) :
    updatedMeas μΛ initDens obsDens predDens Q =
      μΛ.withDensity (updatedDens initDens obsDens predDens Q) := by rfl

@[simp]
theorem updatedMeas_apply [MeasurableSpace Λ] (μΛ : Measure Λ) (initDens : Λ → ℝ≥0∞)
    (obsDens predDens : D → ℝ≥0∞) (Q : Λ → D) {s : Set Λ} (hs : MeasurableSet s) :
    updatedMeas μΛ initDens obsDens predDens Q s =
      ∫⁻ x in s, initDens x * (obsDens (Q x) / predDens (Q x)) ∂μΛ := by
  rw [updatedMeas_eq_withDensity, withDensity_apply _ hs]; simp only [updatedDens_apply]

/-- The updated measure equals `initMeas` weighted by `updateRatio`. -/
theorem updatedMeas_eq_initMeas_withDensity [MeasurableSpace Λ] (μΛ : Measure Λ)
    {initDens : Λ → ℝ≥0∞} {obsDens predDens : D → ℝ≥0∞} {Q : Λ → D}
    (h_init : AEMeasurable initDens μΛ)
    (h_ratio : AEMeasurable (updateRatio obsDens predDens Q) μΛ) :
    updatedMeas μΛ initDens obsDens predDens Q =
      (initMeas μΛ initDens).withDensity (updateRatio obsDens predDens Q) := by
  rw [updatedMeas_eq_withDensity, initMeas_eq_withDensity, ← withDensity_mul₀ h_init h_ratio]; rfl

end UpdateDefinitions

section MainTheorems

variable {Λ D : Type*} [MeasurableSpace Λ] [MeasurableSpace D]

private lemma mul_div_ae_eq_of_predictability {μD : Measure D}
    {obsDens predDens' : D → ℝ≥0∞} (h_dom : PredictabilityAssumption μD obsDens predDens')
    (h_ne_top : ∀ᵐ q ∂μD, predDens' q ≠ ∞) :
    (fun q ↦ predDens' q * (obsDens q / predDens' q)) =ᵐ[μD] obsDens := by
  obtain ⟨C, _, hC⟩ := (predictabilityAssumption_iff μD obsDens predDens').mp h_dom
  filter_upwards [hC, h_ne_top] with q hq hq_top
  refine ENNReal.mul_div_cancel' (fun h0 ↦ ?_) (fun htop ↦ absurd htop hq_top)
  rw [h0, mul_zero, nonpos_iff_eq_zero] at hq; exact hq

/-- Under `PredictabilityAssumption` and `predMeas = μD.withDensity predDens'`, observed
measure `μD.withDensity obsDens` is absolutely continuous wrt `predMeas`. -/
theorem absolutelyContinuous_obsMeas_of_predictability_of_eq (μΛ : Measure Λ) (μD : Measure D)
    (initDens : Λ → ℝ≥0∞) (obsDens predDens' : D → ℝ≥0∞) (Q : Λ → D)
    (h_eq : predMeas μΛ initDens Q = μD.withDensity predDens')
    (h_dom : PredictabilityAssumption μD obsDens predDens') :
    μD.withDensity obsDens ≪ predMeas μΛ initDens Q := by
  rw [h_eq]; exact absolutelyContinuous_withDensity_of_predictability h_dom

/-- Under `PredictabilityAssumption`, `predMeas ≪ μD`, and `SigmaFinite μD`, observed
measure `μD.withDensity obsDens` is absolutely continuous wrt `predMeas`. -/
theorem absolutelyContinuous_obsMeas_of_predictability (μΛ : Measure Λ) (μD : Measure D)
    [SigmaFinite μD] (initDens : Λ → ℝ≥0∞) (obsDens : D → ℝ≥0∞) (Q : Λ → D)
    (h_ac : predMeas μΛ initDens Q ≪ μD)
    (h_dom : PredictabilityAssumption μD obsDens (predDens μΛ μD initDens Q)) :
    μD.withDensity obsDens ≪ predMeas μΛ initDens Q :=
  absolutelyContinuous_obsMeas_of_predictability_of_eq μΛ μD initDens obsDens
    (predDens μΛ μD initDens Q) Q (withDensity_predDens_eq μΛ μD initDens Q h_ac).symm h_dom

/-- DCI consistency for any `μD`-a.e. finite density `predDens'` presenting `predMeas`. -/
theorem updatedMeas_isConsistent_of_eq (μΛ : Measure Λ) (μD : Measure D)
    (initDens : Λ → ℝ≥0∞) (obsDens predDens' : D → ℝ≥0∞) (Q : Λ → D)
    (hQ : Measurable Q) (h_init : AEMeasurable initDens μΛ) (h_obs : Measurable obsDens)
    (h_pred : Measurable predDens') (h_eq : predMeas μΛ initDens Q = μD.withDensity predDens')
    (h_ne_top : ∀ᵐ q ∂μD, predDens' q ≠ ∞)
    (h_dom : PredictabilityAssumption μD obsDens predDens') :
    IsConsistent Q (updatedMeas μΛ initDens obsDens predDens' Q) (μD.withDensity obsDens) := by
  have hg : Measurable (fun q ↦ obsDens q / predDens' q) := h_obs.div h_pred
  have h_ratio : AEMeasurable (updateRatio obsDens predDens' Q) μΛ :=
    (measurable_updateRatio h_obs h_pred hQ).aemeasurable
  have h_comp : updateRatio obsDens predDens' Q = (fun q ↦ obsDens q / predDens' q) ∘ Q := by
    ext x; exact updateRatio_apply obsDens predDens' Q x
  rw [isConsistent_iff, updatedMeas_eq_initMeas_withDensity μΛ h_init h_ratio, h_comp,
    Measure.map_withDensity_comp hQ hg, ← predMeas_eq_map, h_eq, ← withDensity_mul μD h_pred hg]
  exact withDensity_congr_ae (mul_div_ae_eq_of_predictability h_dom h_ne_top)

/-- Main DCI consistency theorem: under `PredictabilityAssumption`, `predMeas ≪ μD`,
`SigmaFinite μD`, and `SigmaFinite (predMeas μΛ initDens Q)`, `updatedMeas` pushes forward
under `Q` to `μD.withDensity obsDens`. -/
theorem updatedMeas_isConsistent (μΛ : Measure Λ) (μD : Measure D) [SigmaFinite μD]
    (initDens : Λ → ℝ≥0∞) (obsDens : D → ℝ≥0∞) (Q : Λ → D)
    [SigmaFinite (predMeas μΛ initDens Q)] (hQ : Measurable Q)
    (h_init : AEMeasurable initDens μΛ) (h_obs : Measurable obsDens)
    (h_ac : predMeas μΛ initDens Q ≪ μD)
    (h_dom : PredictabilityAssumption μD obsDens (predDens μΛ μD initDens Q)) :
    IsConsistent Q (updatedMeas μΛ initDens obsDens (predDens μΛ μD initDens Q) Q)
      (μD.withDensity obsDens) :=
  updatedMeas_isConsistent_of_eq μΛ μD initDens obsDens (predDens μΛ μD initDens Q) Q hQ
    h_init h_obs (measurable_predDens μΛ μD initDens Q)
    (withDensity_predDens_eq μΛ μD initDens Q h_ac).symm
    (predDens_ae_ne_top μΛ μD initDens Q) h_dom

/-- Main DCI consistency theorem assuming `initDens` integrates to `1`. -/
theorem updatedMeas_isConsistent_of_lintegral_eq_one (μΛ : Measure Λ) (μD : Measure D)
    [SigmaFinite μD] (initDens : Λ → ℝ≥0∞) (obsDens : D → ℝ≥0∞) (Q : Λ → D)
    (h_init_one : ∫⁻ x, initDens x ∂μΛ = 1) (hQ : Measurable Q)
    (h_init : AEMeasurable initDens μΛ) (h_obs : Measurable obsDens)
    (h_ac : predMeas μΛ initDens Q ≪ μD)
    (h_dom : PredictabilityAssumption μD obsDens (predDens μΛ μD initDens Q)) :
    IsConsistent Q (updatedMeas μΛ initDens obsDens (predDens μΛ μD initDens Q) Q)
      (μD.withDensity obsDens) := by
  have := isProbabilityMeasure_predMeas μΛ initDens Q h_init_one
  exact updatedMeas_isConsistent μΛ μD initDens obsDens Q hQ h_init h_obs h_ac h_dom

/-- `initMeas`-integral of `updateRatio` equals `μD`-integral of `obsDens` for a given
`predDens'`. -/
theorem lintegral_updateRatio_eq_lintegral_obsDens_of_eq (μΛ : Measure Λ) (μD : Measure D)
    (initDens : Λ → ℝ≥0∞) (obsDens predDens' : D → ℝ≥0∞) (Q : Λ → D)
    (hQ : Measurable Q) (h_obs : Measurable obsDens) (h_pred : Measurable predDens')
    (h_eq : predMeas μΛ initDens Q = μD.withDensity predDens')
    (h_ne_top : ∀ᵐ q ∂μD, predDens' q ≠ ∞)
    (h_dom : PredictabilityAssumption μD obsDens predDens') :
    ∫⁻ x, updateRatio obsDens predDens' Q x ∂(initMeas μΛ initDens) =
      ∫⁻ q, obsDens q ∂μD := by
  have hg : Measurable (fun q ↦ obsDens q / predDens' q) := h_obs.div h_pred
  simp only [updateRatio_apply]
  rw [← lintegral_map hg hQ, ← predMeas_eq_map, h_eq,
    lintegral_withDensity_eq_lintegral_mul μD h_pred hg]
  exact lintegral_congr_ae (mul_div_ae_eq_of_predictability h_dom h_ne_top)

/-- Diagnostic identity for a given `predDens'`: normalized `obsDens` gives expected update
ratio `1`. -/
theorem lintegral_updateRatio_eq_one_of_eq (μΛ : Measure Λ) (μD : Measure D)
    (initDens : Λ → ℝ≥0∞) (obsDens predDens' : D → ℝ≥0∞) (Q : Λ → D)
    (hQ : Measurable Q) (h_obs : Measurable obsDens) (h_pred : Measurable predDens')
    (h_eq : predMeas μΛ initDens Q = μD.withDensity predDens')
    (h_ne_top : ∀ᵐ q ∂μD, predDens' q ≠ ∞)
    (h_dom : PredictabilityAssumption μD obsDens predDens')
    (h_obs_one : ∫⁻ q, obsDens q ∂μD = 1) :
    ∫⁻ x, updateRatio obsDens predDens' Q x ∂(initMeas μΛ initDens) = 1 := by
  rw [lintegral_updateRatio_eq_lintegral_obsDens_of_eq μΛ μD initDens obsDens predDens' Q
    hQ h_obs h_pred h_eq h_ne_top h_dom, h_obs_one]

/-- Diagnostic identity (`E_init(r) = 1`): under `PredictabilityAssumption` and normalized
`obsDens`, the expected update ratio under `initMeas` equals `1`. -/
theorem lintegral_updateRatio_eq_one (μΛ : Measure Λ) (μD : Measure D) [SigmaFinite μD]
    (initDens : Λ → ℝ≥0∞) (obsDens : D → ℝ≥0∞) (Q : Λ → D)
    [SigmaFinite (predMeas μΛ initDens Q)]
    (hQ : Measurable Q) (h_obs : Measurable obsDens) (h_ac : predMeas μΛ initDens Q ≪ μD)
    (h_dom : PredictabilityAssumption μD obsDens (predDens μΛ μD initDens Q))
    (h_obs_one : ∫⁻ q, obsDens q ∂μD = 1) :
    ∫⁻ x, updateRatio obsDens (predDens μΛ μD initDens Q) Q x ∂(initMeas μΛ initDens) = 1 :=
  lintegral_updateRatio_eq_one_of_eq μΛ μD initDens obsDens (predDens μΛ μD initDens Q) Q hQ
    h_obs (measurable_predDens μΛ μD initDens Q)
    (withDensity_predDens_eq μΛ μD initDens Q h_ac).symm
    (predDens_ae_ne_top μΛ μD initDens Q) h_dom h_obs_one

/-- The updated density integrates to `1` wrt `μΛ` for a given `predDens'`. -/
theorem lintegral_updatedDens_eq_one_of_eq (μΛ : Measure Λ) (μD : Measure D)
    (initDens : Λ → ℝ≥0∞) (obsDens predDens' : D → ℝ≥0∞) (Q : Λ → D)
    (hQ : Measurable Q) (h_init : AEMeasurable initDens μΛ) (h_obs : Measurable obsDens)
    (h_pred : Measurable predDens') (h_eq : predMeas μΛ initDens Q = μD.withDensity predDens')
    (h_ne_top : ∀ᵐ q ∂μD, predDens' q ≠ ∞)
    (h_dom : PredictabilityAssumption μD obsDens predDens')
    (h_obs_one : ∫⁻ q, obsDens q ∂μD = 1) :
    ∫⁻ x, updatedDens initDens obsDens predDens' Q x ∂μΛ = 1 := by
  have h_ratio : AEMeasurable (updateRatio obsDens predDens' Q) μΛ :=
    (measurable_updateRatio h_obs h_pred hQ).aemeasurable
  have h_mul : updatedDens initDens obsDens predDens' Q =
      initDens * updateRatio obsDens predDens' Q := by
    ext x; simp only [updatedDens_apply, updateRatio_apply, Pi.mul_apply]
  rw [h_mul, ← lintegral_withDensity_eq_lintegral_mul₀ h_init h_ratio, ← initMeas_eq_withDensity]
  exact lintegral_updateRatio_eq_one_of_eq μΛ μD initDens obsDens predDens' Q hQ h_obs h_pred
    h_eq h_ne_top h_dom h_obs_one

/-- Under `PredictabilityAssumption` and normalized `obsDens`, `updatedDens` integrates to `1`
wrt `μΛ`. -/
theorem lintegral_updatedDens_eq_one (μΛ : Measure Λ) (μD : Measure D) [SigmaFinite μD]
    (initDens : Λ → ℝ≥0∞) (obsDens : D → ℝ≥0∞) (Q : Λ → D)
    [SigmaFinite (predMeas μΛ initDens Q)] (hQ : Measurable Q)
    (h_init : AEMeasurable initDens μΛ) (h_obs : Measurable obsDens)
    (h_ac : predMeas μΛ initDens Q ≪ μD)
    (h_dom : PredictabilityAssumption μD obsDens (predDens μΛ μD initDens Q))
    (h_obs_one : ∫⁻ q, obsDens q ∂μD = 1) :
    ∫⁻ x, updatedDens initDens obsDens (predDens μΛ μD initDens Q) Q x ∂μΛ = 1 :=
  lintegral_updatedDens_eq_one_of_eq μΛ μD initDens obsDens (predDens μΛ μD initDens Q) Q hQ
    h_init h_obs (measurable_predDens μΛ μD initDens Q)
    (withDensity_predDens_eq μΛ μD initDens Q h_ac).symm
    (predDens_ae_ne_top μΛ μD initDens Q) h_dom h_obs_one

/-- For any `predDens'` presenting `predMeas` and normalized `obsDens`, `updatedMeas` is a
probability measure. -/
theorem isProbabilityMeasure_updatedMeas_of_eq (μΛ : Measure Λ) (μD : Measure D)
    (initDens : Λ → ℝ≥0∞) (obsDens predDens' : D → ℝ≥0∞) (Q : Λ → D)
    (hQ : Measurable Q) (h_init : AEMeasurable initDens μΛ) (h_obs : Measurable obsDens)
    (h_pred : Measurable predDens') (h_eq : predMeas μΛ initDens Q = μD.withDensity predDens')
    (h_ne_top : ∀ᵐ q ∂μD, predDens' q ≠ ∞)
    (h_dom : PredictabilityAssumption μD obsDens predDens')
    (h_obs_one : ∫⁻ q, obsDens q ∂μD = 1) :
    IsProbabilityMeasure (updatedMeas μΛ initDens obsDens predDens' Q) where
  measure_univ := by
    rw [updatedMeas_eq_withDensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_updatedDens_eq_one_of_eq μΛ μD initDens obsDens predDens' Q hQ h_init
      h_obs h_pred h_eq h_ne_top h_dom h_obs_one

/-- Under `PredictabilityAssumption` and normalized `obsDens`, `updatedMeas` with canonical
`predDens` is a probability measure. -/
theorem isProbabilityMeasure_updatedMeas (μΛ : Measure Λ) (μD : Measure D) [SigmaFinite μD]
    (initDens : Λ → ℝ≥0∞) (obsDens : D → ℝ≥0∞) (Q : Λ → D)
    [SigmaFinite (predMeas μΛ initDens Q)] (hQ : Measurable Q)
    (h_init : AEMeasurable initDens μΛ) (h_obs : Measurable obsDens)
    (h_ac : predMeas μΛ initDens Q ≪ μD)
    (h_dom : PredictabilityAssumption μD obsDens (predDens μΛ μD initDens Q))
    (h_obs_one : ∫⁻ q, obsDens q ∂μD = 1) :
    IsProbabilityMeasure (updatedMeas μΛ initDens obsDens (predDens μΛ μD initDens Q) Q) :=
  isProbabilityMeasure_updatedMeas_of_eq μΛ μD initDens obsDens (predDens μΛ μD initDens Q) Q
    hQ h_init h_obs (measurable_predDens μΛ μD initDens Q)
    (withDensity_predDens_eq μΛ μD initDens Q h_ac).symm
    (predDens_ae_ne_top μΛ μD initDens Q) h_dom h_obs_one

/-- Rejection-sampling bound for explicit `C`: `obsDens ≤ C * predDens'` `μD`-a.e. and
`predMeas ≪ μD` imply `updateRatio obsDens predDens' Q ≤ C` `initMeas`-a.e. -/
theorem ae_updateRatio_le_of_bound (μΛ : Measure Λ) (μD : Measure D)
    (initDens : Λ → ℝ≥0∞) (obsDens predDens' : D → ℝ≥0∞) (Q : Λ → D) (C : ℝ)
    (hQ : Measurable Q) (h_obs : Measurable obsDens) (h_pred : Measurable predDens')
    (h_ac : predMeas μΛ initDens Q ≪ μD)
    (hC : ∀ᵐ q ∂μD, obsDens q ≤ ENNReal.ofReal C * predDens' q) :
    ∀ᵐ x ∂(initMeas μΛ initDens), updateRatio obsDens predDens' Q x ≤ ENNReal.ofReal C := by
  have h_ae_div : ∀ᵐ q ∂μD, obsDens q / predDens' q ≤ ENNReal.ofReal C := by
    filter_upwards [hC] with q hq
    by_cases h0 : predDens' q = 0
    · rw [h0, mul_zero, nonpos_iff_eq_zero] at hq; simp [hq]
    · by_cases htop : predDens' q = ∞
      · simp [htop]
      · exact (ENNReal.div_le_iff h0 htop).mpr (by simpa [mul_comm] using hq)
  have h_ae_pred : ∀ᵐ q ∂(predMeas μΛ initDens Q),
      obsDens q / predDens' q ≤ ENNReal.ofReal C := h_ac.ae_le h_ae_div
  have hs : MeasurableSet {q : D | obsDens q / predDens' q ≤ ENNReal.ofReal C} :=
    measurableSet_le (h_obs.div h_pred) measurable_const
  rw [predMeas_eq_map, ae_map_iff hQ.aemeasurable hs] at h_ae_pred
  simpa only [updateRatio_apply] using h_ae_pred

/-- Rejection-sampling upper bound from `PredictabilityAssumption`: `∃ C > 0` bounding
`updateRatio` `initMeas`-almost everywhere. -/
theorem ae_updateRatio_le_of_predictability (μΛ : Measure Λ) (μD : Measure D)
    (initDens : Λ → ℝ≥0∞) (obsDens : D → ℝ≥0∞) (Q : Λ → D)
    (hQ : Measurable Q) (h_obs : Measurable obsDens)
    (h_ac : predMeas μΛ initDens Q ≪ μD)
    (h_dom : PredictabilityAssumption μD obsDens (predDens μΛ μD initDens Q)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ x ∂(initMeas μΛ initDens),
      updateRatio obsDens (predDens μΛ μD initDens Q) Q x ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC_pos, hC⟩ :=
    (predictabilityAssumption_iff μD obsDens (predDens μΛ μD initDens Q)).mp h_dom
  exact ⟨C, hC_pos, ae_updateRatio_le_of_bound μΛ μD initDens obsDens
    (predDens μΛ μD initDens Q) Q C hQ h_obs (measurable_predDens μΛ μD initDens Q) h_ac hC⟩

/-- Uniqueness among `Q`-measurable densities for a given `predDens'`. -/
theorem ae_eq_div_of_isConsistent_of_eq (μΛ : Measure Λ) (μD : Measure D) [SigmaFinite μD]
    (initDens : Λ → ℝ≥0∞) (obsDens predDens' : D → ℝ≥0∞) (Q : Λ → D) (g : D → ℝ≥0∞)
    (hQ : Measurable Q) (hg : Measurable g) (h_obs : Measurable obsDens)
    (h_pred : Measurable predDens') (h_eq : predMeas μΛ initDens Q = μD.withDensity predDens')
    (h_ne_top : ∀ᵐ q ∂μD, predDens' q ≠ ∞)
    (h_cons : IsConsistent Q ((initMeas μΛ initDens).withDensity (g ∘ Q))
      (μD.withDensity obsDens)) :
    ∀ᵐ q ∂(predMeas μΛ initDens Q), g q = obsDens q / predDens' q := by
  have h_meas_eq : μD.withDensity (predDens' * g) = μD.withDensity obsDens := by
    rw [withDensity_mul μD h_pred hg, ← h_eq, predMeas_eq_map,
      ← Measure.map_withDensity_comp hQ hg, h_cons.map_eq]
  have h_ae_mul :=
    (withDensity_eq_iff_of_sigmaFinite (h_pred.mul hg).aemeasurable h_obs.aemeasurable).mp
      h_meas_eq
  rw [h_eq, ae_withDensity_iff h_pred]
  filter_upwards [h_ae_mul, h_ne_top] with q hq_mul hq_top hq_ne_zero
  have hq1 : g q = g q * predDens' q / predDens' q :=
    (ENNReal.mul_div_cancel_right hq_ne_zero hq_top).symm
  rw [hq1, mul_comm, ← Pi.mul_apply, hq_mul]

/-- Uniqueness of the DCI update factor: any consistent `Q`-measurable factor `g` agrees
`predMeas`-a.e. with `obsDens / predDens`. -/
theorem ae_eq_div_predDens_of_isConsistent (μΛ : Measure Λ) (μD : Measure D) [SigmaFinite μD]
    (initDens : Λ → ℝ≥0∞) (obsDens : D → ℝ≥0∞) (Q : Λ → D) (g : D → ℝ≥0∞)
    [SigmaFinite (predMeas μΛ initDens Q)] (hQ : Measurable Q) (hg : Measurable g)
    (h_obs : Measurable obsDens) (h_ac : predMeas μΛ initDens Q ≪ μD)
    (h_cons : IsConsistent Q ((initMeas μΛ initDens).withDensity (g ∘ Q))
      (μD.withDensity obsDens)) :
    ∀ᵐ q ∂(predMeas μΛ initDens Q), g q = obsDens q / predDens μΛ μD initDens Q q :=
  ae_eq_div_of_isConsistent_of_eq μΛ μD initDens obsDens (predDens μΛ μD initDens Q) Q g hQ
    hg h_obs (measurable_predDens μΛ μD initDens Q)
    (withDensity_predDens_eq μΛ μD initDens Q h_ac).symm
    (predDens_ae_ne_top μΛ μD initDens Q) h_cons

/-- Pullback uniqueness on `Λ`: any consistent `g ∘ Q` agrees `initMeas`-a.e. with
`updateRatio`. -/
theorem ae_comp_eq_updateRatio_of_isConsistent (μΛ : Measure Λ) (μD : Measure D)
    [SigmaFinite μD] (initDens : Λ → ℝ≥0∞) (obsDens : D → ℝ≥0∞) (Q : Λ → D) (g : D → ℝ≥0∞)
    [SigmaFinite (predMeas μΛ initDens Q)] (hQ : Measurable Q) (hg : Measurable g)
    (h_obs : Measurable obsDens) (h_ac : predMeas μΛ initDens Q ≪ μD)
    (h_cons : IsConsistent Q ((initMeas μΛ initDens).withDensity (g ∘ Q))
      (μD.withDensity obsDens)) :
    ∀ᵐ x ∂(initMeas μΛ initDens),
      g (Q x) = updateRatio obsDens (predDens μΛ μD initDens Q) Q x := by
  have h_pred : ∀ᵐ q ∂((initMeas μΛ initDens).map Q),
      g q = obsDens q / predDens μΛ μD initDens Q q := by
    rw [← predMeas_eq_map]
    exact ae_eq_div_predDens_of_isConsistent μΛ μD initDens obsDens Q g hQ hg h_obs h_ac h_cons
  filter_upwards [ae_eq_comp hQ.aemeasurable h_pred] with x hx
  rw [updateRatio_apply]; exact hx

/-- Measure-level uniqueness: any consistent update of `initMeas` by `g ∘ Q` equals
`updatedMeas`. -/
theorem withDensity_comp_eq_updatedMeas_of_isConsistent (μΛ : Measure Λ) (μD : Measure D)
    [SigmaFinite μD] (initDens : Λ → ℝ≥0∞) (obsDens : D → ℝ≥0∞) (Q : Λ → D) (g : D → ℝ≥0∞)
    [SigmaFinite (predMeas μΛ initDens Q)] (hQ : Measurable Q)
    (h_init : AEMeasurable initDens μΛ) (hg : Measurable g) (h_obs : Measurable obsDens)
    (h_ac : predMeas μΛ initDens Q ≪ μD)
    (h_cons : IsConsistent Q ((initMeas μΛ initDens).withDensity (g ∘ Q))
      (μD.withDensity obsDens)) :
    (initMeas μΛ initDens).withDensity (g ∘ Q) =
      updatedMeas μΛ initDens obsDens (predDens μΛ μD initDens Q) Q := by
  have h_ratio : AEMeasurable (updateRatio obsDens (predDens μΛ μD initDens Q) Q) μΛ :=
    (measurable_updateRatio h_obs (measurable_predDens μΛ μD initDens Q) hQ).aemeasurable
  rw [updatedMeas_eq_initMeas_withDensity μΛ h_init h_ratio]
  exact withDensity_congr_ae
    (ae_comp_eq_updateRatio_of_isConsistent μΛ μD initDens obsDens Q g hQ hg h_obs h_ac h_cons)

end MainTheorems

section NonVacuityWitness

/-- Unit square `[0, 1]²` in `EuclideanSpace ℝ (Fin 2)` for the concrete DCI witness. -/
def exampleUnitSquare : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1}

/-- First-coordinate projection `Q x = x 0` on `EuclideanSpace ℝ (Fin 2)`. -/
def exampleQ (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0

/-- Uniform initial probability density on `[0, 1]²`. -/
noncomputable def exampleInitDens : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
  exampleUnitSquare.indicator 1

/-- Non-constant observed density `2 * q` on `[0, 1]`. -/
noncomputable def exampleObsDens : ℝ → ℝ≥0∞ :=
  (Icc (0 : ℝ) 1).indicator fun q ↦ ENNReal.ofReal (2 * q)

/-- Uniform predicted density `1` on `[0, 1]` induced by `exampleQ` on `[0, 1]²`. -/
noncomputable def examplePredDens : ℝ → ℝ≥0∞ := (Icc (0 : ℝ) 1).indicator 1

private noncomputable def exampleToProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo fun _ ↦ ℝ)

private lemma exampleToProd_apply (x : EuclideanSpace ℝ (Fin 2)) :
    exampleToProd x = (x 0, x 1) := rfl

private lemma measurePreserving_exampleToProd :
    MeasurePreserving exampleToProd
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) (volume : Measure (ℝ × ℝ)) :=
  (volume_preserving_piFinTwo fun _ ↦ ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma exampleUnitSquare_eq_preimage :
    exampleUnitSquare = exampleToProd ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  ext x; simp only [mem_preimage, mem_prod, exampleUnitSquare, mem_ofPred_eq, exampleToProd_apply]

private lemma measurableSet_exampleUnitSquare : MeasurableSet exampleUnitSquare := by
  rw [exampleUnitSquare_eq_preimage]
  exact exampleToProd.measurable (measurableSet_Icc.prod measurableSet_Icc)

theorem measurable_exampleQ : Measurable exampleQ :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable

theorem measurable_exampleInitDens : Measurable exampleInitDens :=
  measurable_one.indicator measurableSet_exampleUnitSquare

theorem measurable_exampleObsDens : Measurable exampleObsDens :=
  (measurable_const.mul measurable_id).ennreal_ofReal.indicator measurableSet_Icc

theorem measurable_examplePredDens : Measurable examplePredDens :=
  measurable_one.indicator measurableSet_Icc

/-- The uniform initial density on `[0, 1]²` integrates to `1`. -/
theorem lintegral_exampleInitDens_eq_one : ∫⁻ x, exampleInitDens x ∂volume = 1 := by
  rw [exampleInitDens, lintegral_indicator_one measurableSet_exampleUnitSquare,
    exampleUnitSquare_eq_preimage, measurePreserving_exampleToProd.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
  change (volume.prod volume) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 1
  rw [Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, one_mul]

/-- The observed density `2 * q` on `[0, 1]` integrates to `1`. -/
theorem lintegral_exampleObsDens_eq_one : ∫⁻ q, exampleObsDens q ∂volume = 1 := by
  have h_pow : ∫⁻ q in Ioo (0 : ℝ) 1, ENNReal.ofReal q ∂volume = (ENNReal.ofReal (1 + 1))⁻¹ := by
    simpa using TauCeti.lintegral_ofReal_pow_Ioo 1 (zero_le_one : (0 : ℝ) ≤ 1)
  rw [exampleObsDens, lintegral_indicator measurableSet_Icc, setLIntegral_congr Ioo_ae_eq_Icc.symm]
  have h2 : ∫⁻ q in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * q) ∂volume =
      2 * ∫⁻ q in Ioo (0 : ℝ) 1, ENNReal.ofReal q ∂volume := by
    rw [← lintegral_const_mul _ ENNReal.measurable_ofReal]
    refine setLIntegral_congr_fun measurableSet_Ioo fun q _ ↦ ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  rw [h2, h_pow, show (1 + 1 : ℝ) = 2 by norm_num, ENNReal.ofReal_ofNat]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- The predicted measure of the uniform `[0, 1]²` initial distribution under `Q x = x 0` is
`volume.withDensity examplePredDens`. -/
theorem predMeas_example_eq :
    predMeas volume exampleInitDens exampleQ = volume.withDensity examplePredDens := by
  ext A hA
  have h_inter : exampleUnitSquare ∩ exampleQ ⁻¹' A =
      exampleToProd ⁻¹' ((Icc (0 : ℝ) 1 ∩ A) ×ˢ Icc (0 : ℝ) 1) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_prod, exampleUnitSquare, mem_ofPred_eq,
      exampleQ, exampleToProd_apply]
    tauto
  rw [predMeas_apply _ _ measurable_exampleQ hA, exampleInitDens,
    setLIntegral_indicator measurableSet_exampleUnitSquare]
  simp only [Pi.one_apply, setLIntegral_one]
  rw [h_inter, measurePreserving_exampleToProd.measure_preimage
      ((measurableSet_Icc.inter hA).prod measurableSet_Icc).nullMeasurableSet]
  change (volume.prod volume) ((Icc (0 : ℝ) 1 ∩ A) ×ˢ Icc (0 : ℝ) 1) =
    (volume.withDensity examplePredDens) A
  rw [Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one,
    examplePredDens, withDensity_indicator_one measurableSet_Icc,
    Measure.restrict_apply hA, inter_comm]

theorem predMeas_example_absolutelyContinuous :
    predMeas volume exampleInitDens exampleQ ≪ volume := by
  rw [predMeas_example_eq]; exact withDensity_absolutelyContinuous volume examplePredDens

theorem predDens_example_ae_eq :
    predDens volume volume exampleInitDens exampleQ =ᵐ[volume] examplePredDens := by
  rw [predDens_eq_rnDeriv, predMeas_example_eq]
  exact Measure.rnDeriv_withDensity volume measurable_examplePredDens

theorem exampleObsDens_le_two_mul_examplePredDens (q : ℝ) :
    exampleObsDens q ≤ ENNReal.ofReal 2 * examplePredDens q := by
  by_cases hq : q ∈ Icc (0 : ℝ) 1
  · simp only [exampleObsDens, examplePredDens, indicator_of_mem hq, Pi.one_apply, mul_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [hq.2])
  · simp [exampleObsDens, examplePredDens, hq]

/-- The concrete example satisfies `PredictabilityAssumption` with constant `C = 2`. -/
theorem predictabilityAssumption_examplePredDens :
    PredictabilityAssumption volume exampleObsDens examplePredDens :=
  (predictabilityAssumption_iff volume exampleObsDens examplePredDens).mpr
    ⟨2, by norm_num, ae_of_all _ exampleObsDens_le_two_mul_examplePredDens⟩

/-- The concrete example satisfies `PredictabilityAssumption` for canonical `predDens`. -/
theorem predictabilityAssumption_example :
    PredictabilityAssumption volume exampleObsDens
      (predDens volume volume exampleInitDens exampleQ) :=
  predictabilityAssumption_examplePredDens.congr_ae Filter.EventuallyEq.rfl
    predDens_example_ae_eq.symm

/-- The predicted measure of the concrete example is a probability measure. -/
theorem isProbabilityMeasure_predMeas_example :
    IsProbabilityMeasure (predMeas volume exampleInitDens exampleQ) :=
  isProbabilityMeasure_predMeas _ _ _ lintegral_exampleInitDens_eq_one

/-- Non-vacuity witness: `updatedMeas` on `[0, 1]²` with `Q x = x 0` and observed density `2 * q`
pushes forward to `volume.withDensity exampleObsDens`. -/
theorem updatedMeas_example_isConsistent :
    IsConsistent exampleQ
      (updatedMeas volume exampleInitDens exampleObsDens
        (predDens volume volume exampleInitDens exampleQ) exampleQ)
      (volume.withDensity exampleObsDens) := by
  have := isProbabilityMeasure_predMeas_example
  exact updatedMeas_isConsistent _ _ _ _ _ measurable_exampleQ
    measurable_exampleInitDens.aemeasurable measurable_exampleObsDens
    predMeas_example_absolutelyContinuous predictabilityAssumption_example

/-- Non-vacuity witness: the expected update ratio under `initMeas` equals `1`. -/
theorem lintegral_updateRatio_example_eq_one :
    ∫⁻ x, updateRatio exampleObsDens (predDens volume volume exampleInitDens exampleQ)
        exampleQ x ∂(initMeas volume exampleInitDens) = 1 := by
  have := isProbabilityMeasure_predMeas_example
  exact lintegral_updateRatio_eq_one _ _ _ _ _ measurable_exampleQ measurable_exampleObsDens
    predMeas_example_absolutelyContinuous predictabilityAssumption_example
    lintegral_exampleObsDens_eq_one

/-- Non-vacuity witness: the updated measure is a probability measure. -/
theorem isProbabilityMeasure_updatedMeas_example :
    IsProbabilityMeasure (updatedMeas volume exampleInitDens exampleObsDens
      (predDens volume volume exampleInitDens exampleQ) exampleQ) := by
  have := isProbabilityMeasure_predMeas_example
  exact isProbabilityMeasure_updatedMeas _ _ _ _ _ measurable_exampleQ
    measurable_exampleInitDens.aemeasurable measurable_exampleObsDens
    predMeas_example_absolutelyContinuous predictabilityAssumption_example
    lintegral_exampleObsDens_eq_one

/-- Non-vacuity witness: the update ratio is bounded almost everywhere by `2`. -/
theorem ae_updateRatio_example_le_two :
    ∀ᵐ x ∂(initMeas volume exampleInitDens),
      updateRatio exampleObsDens (predDens volume volume exampleInitDens exampleQ)
        exampleQ x ≤ ENNReal.ofReal 2 := by
  have hC : ∀ᵐ q ∂(volume : Measure ℝ), exampleObsDens q ≤
      ENNReal.ofReal 2 * predDens volume volume exampleInitDens exampleQ q := by
    filter_upwards [predDens_example_ae_eq] with q hq
    rw [hq]; exact exampleObsDens_le_two_mul_examplePredDens q
  exact ae_updateRatio_le_of_bound _ _ _ _ _ _ 2 measurable_exampleQ measurable_exampleObsDens
    (measurable_predDens _ _ _ _) predMeas_example_absolutelyContinuous hC

/-- On the unit square `[0, 1]²`, the explicit updated density equals `2 * x 0`. -/
theorem updatedDens_example_eq_on_square :
    ∀ x ∈ exampleUnitSquare,
      updatedDens exampleInitDens exampleObsDens examplePredDens exampleQ x =
        ENNReal.ofReal (2 * x 0) := by
  intro x hx
  have hx0 : exampleQ x ∈ Icc (0 : ℝ) 1 := hx.1
  rw [updatedDens_apply, exampleInitDens, exampleObsDens, examplePredDens,
    indicator_of_mem hx, indicator_of_mem hx0, indicator_of_mem hx0]
  simp only [Pi.one_apply, one_mul, div_one]; rfl

end NonVacuityWitness

end Papers.arxiv_2506_12157
