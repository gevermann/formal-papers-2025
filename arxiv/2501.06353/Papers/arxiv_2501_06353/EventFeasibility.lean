module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ovalle, Stefan Mazzadi, Carl D.
   Laird, Ignacio E. Grossmann, Joshua L. Pulsipher, "Event Constrained Programming",
   arXiv:2501.06353, https://arxiv.org/abs/2501.06353v1, DOI:
   https://doi.org/10.1016/j.compchemeng.2025.109145. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06353.EventLogic
public import PaperLib.Optimization.ChanceConstrained.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Event-Constrained InfiniteOpt Feasibility, Weightings, and Chance-Constrained Bridges

Formalization of measure-, density-, and sample-based event-constrained `InfiniteOpt`
feasibility predicates, domain-generalizing time-horizon density weightings (`uniformTimeDensity`
and `truncExpDensity`), the deterministic-to-stochastic single-atom embedding, and bridges to
canonical joint chance constraints from `arXiv:2501.06353v1` (Sections 2.1, 2.2, 3.1--3.3, 4.2),
proved under standard Lean axioms.

## Main declarations

- **Event feasibility predicates**: `Papers.arxiv_2501_06353.constraintBool`,
  `Papers.arxiv_2501_06353.eventSatisfiedSet`,
  `Papers.arxiv_2501_06353.measurableSet_eventSatisfiedSet`,
  `Papers.arxiv_2501_06353.IsMeasureEventFeasible`,
  `Papers.arxiv_2501_06353.isMeasureEventFeasible_iff_integral`,
  `Papers.arxiv_2501_06353.IsDensityEventFeasible`,
  `Papers.arxiv_2501_06353.isDensityEventFeasible_iff_integral`,
  `Papers.arxiv_2501_06353.IsSampleEventFeasible`.
- **InfiniteOpt abstraction, time weightings, and single-atom embedding**:
  `Papers.arxiv_2501_06353.IsEventProgramFeasible`,
  `Papers.arxiv_2501_06353.isEventProgramFeasible_dirac`,
  `Papers.arxiv_2501_06353.uniformTimeDensity`,
  `Papers.arxiv_2501_06353.integral_uniformTimeDensity`,
  `Papers.arxiv_2501_06353.truncExpDensity`,
  `Papers.arxiv_2501_06353.integral_truncExpDensity`,
  `Papers.arxiv_2501_06353.truncExpDensity_antitoneOn`.
- **Chance-constrained bridges and tertiary witnesses**:
  `Papers.arxiv_2501_06353.isMeasureEventFeasible_logicAll_iff_isMeasureJCCFeasible`,
  `Papers.arxiv_2501_06353.isSampleEventFeasible_logicAll_iff_isSampleJCCFeasible`,
  `Papers.arxiv_2501_06353.isDensityEventFeasible_tertiary_atLeast_two`,
  `Papers.arxiv_2501_06353.isDensityEventFeasible_tertiary_andOr`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2501.06353v1`):
- `\label{sec:chance_constrs}`,
  `\label{eq:SAA_binary_chance_constr}`: `isMeasureEventFeasible_logicAll_iff_isMeasureJCCFeasible`,
  `isSampleEventFeasible_logicAll_iff_isSampleJCCFeasible`.
- `\label{sec:abstraction}`,
  `\label{sec:approximations}`: `IsEventProgramFeasible`, `isEventProgramFeasible_dirac`.
- `\label{sec:general_domain}`,
  `\label{eq:uniform_time}`: `constraintBool`, `eventSatisfiedSet`,
  `measurableSet_eventSatisfiedSet`, `IsMeasureEventFeasible`, `IsDensityEventFeasible`,
  `IsSampleEventFeasible`, `uniformTimeDensity`, `truncExpDensity`.
- `\label{fig:and-or}`, `\label{fig:atleast}`: `tertiaryTimeConstraints`,
  `isDensityEventFeasible_tertiary_atLeast_two`, `isDensityEventFeasible_tertiary_andOr`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2501_06353

/-! ### 1. Constraint satisfaction sets and measurability -/

section SetDefs
variable {D : Type*} {n : ℕ}

/-- Pointwise Boolean constraint-satisfaction vector `i ↦ decide (h i d ≤ 0)` at `d : D`. -/
noncomputable def constraintBool (h : Fin n → D → ℝ) (d : D) : Fin n → Bool :=
  fun i ↦ decide (h i d ≤ 0)
lemma constraintBool_def (h : Fin n → D → ℝ) (d : D) :
    constraintBool h d = fun i ↦ decide (h i d ≤ 0) := by rfl
@[simp, grind =] lemma constraintBool_apply (h : Fin n → D → ℝ) (d : D) (i : Fin n) :
    constraintBool h d i = decide (h i d ≤ 0) := by rfl

/-- Pointwise relaxation `h₂ ≤ h₁` increases the Boolean satisfaction vector `constraintBool`. -/
theorem constraintBool_le_of_le {h₁ h₂ : Fin n → D → ℝ} {d : D}
    (hle : ∀ i, h₂ i d ≤ h₁ i d) : constraintBool h₁ d ≤ constraintBool h₂ d := by
  intro i; simp only [constraintBool_apply]
  by_cases h1 : h₁ i d ≤ 0
  · simp [h1, (hle i).trans h1]
  · simp [h1]

/-- Domain subset `{d : D | Ω (constraintBool h d) = true}` on which the constraint family `h`
satisfies the event logic `Ω`. -/
def eventSatisfiedSet (Ω : EventLogic n) (h : Fin n → D → ℝ) : Set D :=
  {d | Ω (constraintBool h d) = true}
lemma eventSatisfiedSet_def (Ω : EventLogic n) (h : Fin n → D → ℝ) :
    eventSatisfiedSet Ω h = {d | Ω (constraintBool h d) = true} := by rfl
@[simp, grind =] theorem mem_eventSatisfiedSet_iff {Ω : EventLogic n} {h : Fin n → D → ℝ} {d : D} :
    d ∈ eventSatisfiedSet Ω h ↔ Ω (constraintBool h d) = true := by exact Iff.rfl

/-- Pointwise inclusion `eventSatisfiedSet Ω₁ h ⊆ eventSatisfiedSet Ω₂ h` when `Ω₁ ≤ Ω₂`. -/
theorem eventSatisfiedSet_mono {Ω₁ Ω₂ : EventLogic n} (hΩ : Ω₁ ≤ Ω₂) (h : Fin n → D → ℝ) :
    eventSatisfiedSet Ω₁ h ⊆ eventSatisfiedSet Ω₂ h :=
  fun d hd ↦ Bool.le_iff_imp.mp (hΩ (constraintBool h d)) hd

/-- Under a monotone event logic `Ω`, relaxing constraints (`h₂ ≤ h₁`) enlarges
`eventSatisfiedSet Ω`. -/
theorem eventSatisfiedSet_mono_constraint {Ω : EventLogic n} (hΩ : IsMonotoneLogic Ω)
    {h₁ h₂ : Fin n → D → ℝ} (hle : ∀ i d, h₂ i d ≤ h₁ i d) :
    eventSatisfiedSet Ω h₁ ⊆ eventSatisfiedSet Ω h₂ :=
  fun d hd ↦
    Bool.le_iff_imp.mp ((isMonotoneLogic_iff.mp hΩ) (constraintBool_le_of_le fun i ↦ hle i d)) hd

@[simp, grind =] theorem eventSatisfiedSet_logicAnd (Ω₁ Ω₂ : EventLogic n) (h : Fin n → D → ℝ) :
    eventSatisfiedSet (logicAnd Ω₁ Ω₂) h = eventSatisfiedSet Ω₁ h ∩ eventSatisfiedSet Ω₂ h := by
  ext d; simp
@[simp, grind =] theorem eventSatisfiedSet_logicOr (Ω₁ Ω₂ : EventLogic n) (h : Fin n → D → ℝ) :
    eventSatisfiedSet (logicOr Ω₁ Ω₂) h = eventSatisfiedSet Ω₁ h ∪ eventSatisfiedSet Ω₂ h := by
  ext d; simp
@[simp, grind =] theorem eventSatisfiedSet_logicNot (Ω : EventLogic n) (h : Fin n → D → ℝ) :
    eventSatisfiedSet (logicNot Ω) h = (eventSatisfiedSet Ω h)ᶜ := by ext d; simp

/-- Under `logicAll`, `eventSatisfiedSet` is the intersection `⋂ i, {d | h i d ≤ 0}`. -/
theorem eventSatisfiedSet_logicAll (h : Fin n → D → ℝ) :
    eventSatisfiedSet logicAll h = ⋂ i : Fin n, {d | h i d ≤ 0} := by ext d; simp

/-- Under `logicAny`, `eventSatisfiedSet` is the union `⋃ i, {d | h i d ≤ 0}`. -/
theorem eventSatisfiedSet_logicAny (h : Fin n → D → ℝ) :
    eventSatisfiedSet logicAny h = ⋃ i : Fin n, {d | h i d ≤ 0} := by ext d; simp

/-- Measurability of `eventSatisfiedSet Ω h` for arbitrary Boolean event logic `Ω : EventLogic n`
whenever every component constraint `h i` is measurable. -/
theorem measurableSet_eventSatisfiedSet [MeasurableSpace D] (Ω : EventLogic n)
    (h : Fin n → D → ℝ) (hh : ∀ i, Measurable (h i)) :
    MeasurableSet (eventSatisfiedSet Ω h) := by
  have heq : eventSatisfiedSet Ω h =
      ⋃ b ∈ (Finset.univ.filter fun b : Fin n → Bool ↦ Ω b = true),
        ⋂ i : Fin n, if b i then {d | h i d ≤ 0} else {d | h i d ≤ 0}ᶜ := by
    ext d; simp only [mem_eventSatisfiedSet_iff, mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_iInter]
    refine ⟨fun hd ↦ ⟨constraintBool h d, hd, fun i ↦ ?_⟩, fun ⟨b, hb, hdb⟩ ↦ ?_⟩
    · cases hbi : constraintBool h d i
      · simp only [Bool.false_eq_true, ↓reduceIte, mem_compl_iff, Set.mem_ofPred_eq]
        simpa [constraintBool_apply] using hbi
      · simp only [↓reduceIte, Set.mem_ofPred_eq]; simpa [constraintBool_apply] using hbi
    · have hcb : constraintBool h d = b := by
        ext i; have hi := hdb i; cases hbi : b i
        · simp only [hbi, Bool.false_eq_true, ↓reduceIte, mem_compl_iff, Set.mem_ofPred_eq] at hi
          simp [constraintBool_apply, hi]
        · simp only [hbi, ↓reduceIte, Set.mem_ofPred_eq] at hi; simp [constraintBool_apply, hi]
      rw [hcb, hb]
  rw [heq]; refine Finset.measurableSet_biUnion _ fun b _ ↦ MeasurableSet.iInter fun i ↦ ?_
  have hmeas : MeasurableSet {d | h i d ≤ 0} := measurableSet_le (hh i) measurable_const
  split_ifs
  · exact hmeas
  · exact hmeas.compl

end SetDefs

/-! ### 2. Measure-, density-, and sample-based event feasibility -/

section MeasureAndDensity
variable {D : Type*} [MeasurableSpace D] {n : ℕ}

/-- Measure-theoretic event-constraint feasibility: `α ≤ P.real (eventSatisfiedSet Ω h)`. -/
def IsMeasureEventFeasible (P : Measure D) (Ω : EventLogic n) (h : Fin n → D → ℝ) (α : ℝ) : Prop :=
  α ≤ P.real (eventSatisfiedSet Ω h)
lemma isMeasureEventFeasible_def (P : Measure D) (Ω : EventLogic n) (h : Fin n → D → ℝ) (α : ℝ) :
    IsMeasureEventFeasible P Ω h α = (α ≤ P.real (eventSatisfiedSet Ω h)) := by rfl
@[simp, grind =] theorem isMeasureEventFeasible_iff {P : Measure D} {Ω : EventLogic n}
    {h : Fin n → D → ℝ} {α : ℝ} :
    IsMeasureEventFeasible P Ω h α ↔ α ≤ P.real (eventSatisfiedSet Ω h) := by exact Iff.rfl

/-- Monotonicity of `IsMeasureEventFeasible` when lowering the satisfaction threshold `α`. -/
theorem IsMeasureEventFeasible.mono_alpha {P : Measure D} {Ω : EventLogic n} {h : Fin n → D → ℝ}
    {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (hfeas : IsMeasureEventFeasible P Ω h α₂) :
    IsMeasureEventFeasible P Ω h α₁ := hα.trans hfeas

/-- Monotonicity of `IsMeasureEventFeasible` under pointwise relaxation `Ω₁ ≤ Ω₂` on finite `P`. -/
theorem IsMeasureEventFeasible.mono_logic {P : Measure D} [IsFiniteMeasure P]
    {Ω₁ Ω₂ : EventLogic n} {h : Fin n → D → ℝ} {α : ℝ} (hΩ : Ω₁ ≤ Ω₂)
    (hfeas : IsMeasureEventFeasible P Ω₁ h α) : IsMeasureEventFeasible P Ω₂ h α :=
  hfeas.trans (measureReal_mono (eventSatisfiedSet_mono hΩ h))

/-- Monotonicity of `IsMeasureEventFeasible` under constraint relaxation `h₂ ≤ h₁` on finite `P`. -/
theorem IsMeasureEventFeasible.mono_constraint {P : Measure D} [IsFiniteMeasure P]
    {Ω : EventLogic n} {h₁ h₂ : Fin n → D → ℝ} {α : ℝ} (hΩ : IsMonotoneLogic Ω)
    (hle : ∀ i d, h₂ i d ≤ h₁ i d) (hfeas : IsMeasureEventFeasible P Ω h₁ α) :
    IsMeasureEventFeasible P Ω h₂ α :=
  hfeas.trans (measureReal_mono (eventSatisfiedSet_mono_constraint hΩ hle))

/-- Under measurability of `eventSatisfiedSet Ω h`, the real measure of the event equals the
Bochner integral of its `{0, 1}`-indicator. -/
theorem measure_real_eventSatisfiedSet_eq_integral (P : Measure D) (Ω : EventLogic n)
    (h : Fin n → D → ℝ) (hm : MeasurableSet (eventSatisfiedSet Ω h)) :
    P.real (eventSatisfiedSet Ω h) = ∫ d, (eventSatisfiedSet Ω h).indicator (1 : D → ℝ) d ∂P :=
  (integral_indicator_one hm).symm

/-- Integral indicator characterization of `IsMeasureEventFeasible` under
`MeasurableSet (eventSatisfiedSet Ω h)`. -/
theorem isMeasureEventFeasible_iff_integral (P : Measure D) (Ω : EventLogic n)
    (h : Fin n → D → ℝ) (α : ℝ) (hm : MeasurableSet (eventSatisfiedSet Ω h)) :
    IsMeasureEventFeasible P Ω h α ↔
      α ≤ ∫ d, (eventSatisfiedSet Ω h).indicator (1 : D → ℝ) d ∂P := by
  rw [isMeasureEventFeasible_iff, measure_real_eventSatisfiedSet_eq_integral P Ω h hm]

/-- Weighted-density event-constraint feasibility with respect to reference measure `μ` and
weighting function `p : D → ℝ`. -/
def IsDensityEventFeasible (μ : Measure D) (p : D → ℝ) (Ω : EventLogic n) (h : Fin n → D → ℝ)
    (α : ℝ) : Prop :=
  α ≤ (μ.withDensity (fun d ↦ ENNReal.ofReal (p d))).real (eventSatisfiedSet Ω h)
lemma isDensityEventFeasible_def (μ : Measure D) (p : D → ℝ) (Ω : EventLogic n)
    (h : Fin n → D → ℝ) (α : ℝ) : IsDensityEventFeasible μ p Ω h α =
      (α ≤ (μ.withDensity (fun d ↦ ENNReal.ofReal (p d))).real (eventSatisfiedSet Ω h)) := by rfl
@[simp, grind =] theorem isDensityEventFeasible_iff {μ : Measure D} {p : D → ℝ} {Ω : EventLogic n}
    {h : Fin n → D → ℝ} {α : ℝ} : IsDensityEventFeasible μ p Ω h α ↔
      α ≤ (μ.withDensity (fun d ↦ ENNReal.ofReal (p d))).real (eventSatisfiedSet Ω h) := by
  exact Iff.rfl

/-- `IsDensityEventFeasible μ p` is `IsMeasureEventFeasible` under `μ.withDensity (ofReal ∘ p)`. -/
theorem isDensityEventFeasible_iff_isMeasureEventFeasible (μ : Measure D) (p : D → ℝ)
    (Ω : EventLogic n) (h : Fin n → D → ℝ) (α : ℝ) :
    IsDensityEventFeasible μ p Ω h α ↔
      IsMeasureEventFeasible (μ.withDensity (fun d ↦ ENNReal.ofReal (p d))) Ω h α := by
  exact Iff.rfl

/-- Monotonicity of `IsDensityEventFeasible` when lowering the threshold `α`. -/
theorem IsDensityEventFeasible.mono_alpha {μ : Measure D} {p : D → ℝ} {Ω : EventLogic n}
    {h : Fin n → D → ℝ} {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    (hfeas : IsDensityEventFeasible μ p Ω h α₂) : IsDensityEventFeasible μ p Ω h α₁ :=
  hα.trans hfeas

/-- Monotonicity of `IsDensityEventFeasible` in `Ω₁ ≤ Ω₂` when `p` is `μ`-integrable. -/
theorem IsDensityEventFeasible.mono_logic {μ : Measure D} {p : D → ℝ} {Ω₁ Ω₂ : EventLogic n}
    {h : Fin n → D → ℝ} {α : ℝ} (hp_int : Integrable p μ) (hΩ : Ω₁ ≤ Ω₂)
    (hfeas : IsDensityEventFeasible μ p Ω₁ h α) : IsDensityEventFeasible μ p Ω₂ h α := by
  have : IsFiniteMeasure (μ.withDensity (fun d ↦ ENNReal.ofReal (p d))) :=
    isFiniteMeasure_withDensity_ofReal hp_int.2
  exact IsMeasureEventFeasible.mono_logic hΩ hfeas

/-- Monotonicity of `IsDensityEventFeasible` under constraint relaxation `h₂ ≤ h₁` when `p` is
`μ`-integrable and `Ω` is monotone. -/
theorem IsDensityEventFeasible.mono_constraint {μ : Measure D} {p : D → ℝ} {Ω : EventLogic n}
    {h₁ h₂ : Fin n → D → ℝ} {α : ℝ} (hp_int : Integrable p μ) (hΩ : IsMonotoneLogic Ω)
    (hle : ∀ i d, h₂ i d ≤ h₁ i d) (hfeas : IsDensityEventFeasible μ p Ω h₁ α) :
    IsDensityEventFeasible μ p Ω h₂ α := by
  have : IsFiniteMeasure (μ.withDensity (fun d ↦ ENNReal.ofReal (p d))) :=
    isFiniteMeasure_withDensity_ofReal hp_int.2
  exact IsMeasureEventFeasible.mono_constraint hΩ hle hfeas

/-- For nonnegative `μ`-integrable density `p` and measurable `eventSatisfiedSet Ω h`, the
weighted density measure equals `∫ d, (eventSatisfiedSet Ω h).indicator 1 d * p d ∂μ`. -/
theorem withDensity_real_eventSatisfiedSet_eq_integral (μ : Measure D) (p : D → ℝ)
    (Ω : EventLogic n) (h : Fin n → D → ℝ) (hp_nonneg : 0 ≤ p) (hp_int : Integrable p μ)
    (hm : MeasurableSet (eventSatisfiedSet Ω h)) :
    (μ.withDensity (fun d ↦ ENNReal.ofReal (p d))).real (eventSatisfiedSet Ω h) =
      ∫ d, (eventSatisfiedSet Ω h).indicator (1 : D → ℝ) d * p d ∂μ := by
  rw [Measure.real, withDensity_apply _ hm]
  have hint_eq : (∫⁻ d in eventSatisfiedSet Ω h, ENNReal.ofReal (p d) ∂μ).toReal =
      ∫ d in eventSatisfiedSet Ω h, p d ∂μ :=
    (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hp_nonneg)
      hp_int.integrableOn.aestronglyMeasurable).symm
  rw [hint_eq, ← integral_indicator hm]
  refine integral_congr_ae (Eventually.of_forall fun d ↦ ?_)
  by_cases hd : d ∈ eventSatisfiedSet Ω h <;> simp [hd]

/-- Weighted-integral characterization of `IsDensityEventFeasible` when `0 ≤ p`, `Integrable p μ`,
and `MeasurableSet (eventSatisfiedSet Ω h)`. -/
theorem isDensityEventFeasible_iff_integral (μ : Measure D) (p : D → ℝ) (Ω : EventLogic n)
    (h : Fin n → D → ℝ) (α : ℝ) (hp_nonneg : 0 ≤ p) (hp_int : Integrable p μ)
    (hm : MeasurableSet (eventSatisfiedSet Ω h)) :
    IsDensityEventFeasible μ p Ω h α ↔
      α ≤ ∫ d, (eventSatisfiedSet Ω h).indicator (1 : D → ℝ) d * p d ∂μ := by
  rw [isDensityEventFeasible_iff,
    withDensity_real_eventSatisfiedSet_eq_integral μ p Ω h hp_nonneg hp_int hm]

end MeasureAndDensity

section SampleFeasibility
variable {D : Type*} {n N : ℕ}

/-- Sample-average approximation (SAA) / finite-discretization event-constraint feasibility over
`d : Fin N → D` (`0` on right-hand side when `N = 0`). -/
def IsSampleEventFeasible (d : Fin N → D) (Ω : EventLogic n) (h : Fin n → D → ℝ) (α : ℝ) : Prop :=
  α ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, if Ω (constraintBool h (d k)) = true then (1 : ℝ) else 0
lemma isSampleEventFeasible_def (d : Fin N → D) (Ω : EventLogic n) (h : Fin n → D → ℝ) (α : ℝ) :
    IsSampleEventFeasible d Ω h α =
      (α ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, if Ω (constraintBool h (d k)) = true then (1 : ℝ) else 0) :=
  by rfl
@[simp, grind =] theorem isSampleEventFeasible_iff {d : Fin N → D} {Ω : EventLogic n}
    {h : Fin n → D → ℝ} {α : ℝ} : IsSampleEventFeasible d Ω h α ↔
      α ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, if Ω (constraintBool h (d k)) = true then (1 : ℝ) else 0 :=
  by exact Iff.rfl

/-- Monotonicity of `IsSampleEventFeasible` when lowering the threshold `α`. -/
theorem IsSampleEventFeasible.mono_alpha {d : Fin N → D} {Ω : EventLogic n} {h : Fin n → D → ℝ}
    {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (hfeas : IsSampleEventFeasible d Ω h α₂) :
    IsSampleEventFeasible d Ω h α₁ := hα.trans hfeas

/-- Monotonicity of `IsSampleEventFeasible` under pointwise relaxation `Ω₁ ≤ Ω₂`. -/
theorem IsSampleEventFeasible.mono_logic {d : Fin N → D} {Ω₁ Ω₂ : EventLogic n}
    {h : Fin n → D → ℝ} {α : ℝ} (hΩ : Ω₁ ≤ Ω₂) (hfeas : IsSampleEventFeasible d Ω₁ h α) :
    IsSampleEventFeasible d Ω₂ h α := by
  rw [isSampleEventFeasible_iff] at hfeas ⊢
  refine hfeas.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg N)))
  cases h1 : Ω₁ (constraintBool h (d k))
  · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
  · simp [Bool.le_iff_imp.mp (hΩ (constraintBool h (d k))) h1]

/-- Monotonicity of `IsSampleEventFeasible` under constraint relaxation `h₂ ≤ h₁` when `Ω` is
monotone. -/
theorem IsSampleEventFeasible.mono_constraint {d : Fin N → D} {Ω : EventLogic n}
    {h₁ h₂ : Fin n → D → ℝ} {α : ℝ} (hΩ : IsMonotoneLogic Ω)
    (hle : ∀ i x, h₂ i x ≤ h₁ i x) (hfeas : IsSampleEventFeasible d Ω h₁ α) :
    IsSampleEventFeasible d Ω h₂ α := by
  rw [isSampleEventFeasible_iff] at hfeas ⊢
  refine hfeas.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg N)))
  cases h1 : Ω (constraintBool h₁ (d k))
  · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
  · simp [show Ω (constraintBool h₂ (d k)) = true from eventSatisfiedSet_mono_constraint hΩ hle h1]

/-- Sample-based event feasibility coincides with `IsMeasureEventFeasible` under
`TauCeti.Probability.empiricalFiniteMeasure` whenever `eventSatisfiedSet Ω h` is measurable. -/
theorem isSampleEventFeasible_iff_empiricalFiniteMeasure [MeasurableSpace D] (d : Fin N → D)
    (Ω : EventLogic n) (h : Fin n → D → ℝ) (α : ℝ) (hm : MeasurableSet (eventSatisfiedSet Ω h)) :
    IsSampleEventFeasible d Ω h α ↔
      IsMeasureEventFeasible (TauCeti.Probability.empiricalFiniteMeasure d : Measure D) Ω h α := by
  rw [isSampleEventFeasible_iff, isMeasureEventFeasible_iff, Measure.real,
    TauCeti.Probability.empiricalFiniteMeasure_apply hm, Fintype.card_fin, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum fun k _ ↦ by
      by_cases hk : d k ∈ eventSatisfiedSet Ω h <;> simp [hk]]
  have hsum : (∑ k : Fin N, if Ω (constraintBool h (d k)) = true then (1 : ℝ) else 0) =
      ∑ k : Fin N, ((eventSatisfiedSet Ω h).indicator (1 : D → ℝ≥0∞) (d k)).toReal :=
    Finset.sum_congr rfl fun k _ ↦ by by_cases hk : Ω (constraintBool h (d k)) = true <;> simp [hk]
  rw [hsum]

end SampleFeasibility

/-! ### 3. InfiniteOpt event-program feasibility, single-atom embedding, and domain weightings -/

section InfiniteOptAndDensities

section Program
variable {Z Q D : Type*} [MeasurableSpace D] {m n : ℕ}

/-- Feasibility predicate for an event-constrained infinite-dimensional optimization program:
finite decision `z ∈ Zset`, infinite variable `q ∈ Qset` (`D → Q`), pointwise algebraic constraints
`g j z q d ≤ 0` on `D`, and event constraint `IsMeasureEventFeasible P Ω (h z q) α`. -/
def IsEventProgramFeasible (P : Measure D) (Zset : Set Z) (Qset : Set (D → Q))
    (g : Fin m → Z → (D → Q) → D → ℝ) (Ω : EventLogic n) (h : Z → (D → Q) → Fin n → D → ℝ)
    (α : ℝ) (z : Z) (q : D → Q) : Prop :=
  z ∈ Zset ∧ q ∈ Qset ∧ (∀ j d, g j z q d ≤ 0) ∧ IsMeasureEventFeasible P Ω (h z q) α
lemma isEventProgramFeasible_def (P : Measure D) (Zset : Set Z) (Qset : Set (D → Q))
    (g : Fin m → Z → (D → Q) → D → ℝ) (Ω : EventLogic n) (h : Z → (D → Q) → Fin n → D → ℝ)
    (α : ℝ) (z : Z) (q : D → Q) :
    IsEventProgramFeasible P Zset Qset g Ω h α z q =
      (z ∈ Zset ∧ q ∈ Qset ∧ (∀ j d, g j z q d ≤ 0) ∧ IsMeasureEventFeasible P Ω (h z q) α) :=
  by rfl
@[simp, grind =] theorem isEventProgramFeasible_iff {P : Measure D} {Zset : Set Z}
    {Qset : Set (D → Q)} {g : Fin m → Z → (D → Q) → D → ℝ} {Ω : EventLogic n}
    {h : Z → (D → Q) → Fin n → D → ℝ} {α : ℝ} {z : Z} {q : D → Q} :
    IsEventProgramFeasible P Zset Qset g Ω h α z q ↔
      z ∈ Zset ∧ q ∈ Qset ∧ (∀ j d, g j z q d ≤ 0) ∧ IsMeasureEventFeasible P Ω (h z q) α :=
  by exact Iff.rfl

/-- Deterministic single-atom embedding: any deterministic infinite-dimensional program over a
single domain point `d₀ : D` embeds into `IsEventProgramFeasible` via `Measure.dirac d₀`, where
for `α ∈ (0, 1]` event feasibility is equivalent to pointwise satisfaction of `Ω` at `d₀`. -/
theorem isEventProgramFeasible_dirac [MeasurableSingletonClass D] (d₀ : D) {Zset : Set Z}
    {Qset : Set (D → Q)} {g : Fin m → Z → (D → Q) → D → ℝ} {Ω : EventLogic n}
    {h : Z → (D → Q) → Fin n → D → ℝ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {z : Z} {q : D → Q} :
    IsEventProgramFeasible (Measure.dirac d₀) Zset Qset g Ω h α z q ↔
      z ∈ Zset ∧ q ∈ Qset ∧ (∀ j d, g j z q d ≤ 0) ∧
        Ω (constraintBool (h z q) d₀) = true := by
  have hreal : (Measure.dirac d₀).real (eventSatisfiedSet Ω (h z q)) =
      if Ω (constraintBool (h z q) d₀) = true then (1 : ℝ) else 0 := by
    by_cases hd : Ω (constraintBool (h z q) d₀) = true
    · have hmem : d₀ ∈ eventSatisfiedSet Ω (h z q) := hd
      simp [Measure.real, hd, Measure.dirac_apply_of_mem hmem]
    · have hsub : eventSatisfiedSet Ω (h z q) ⊆ {d₀}ᶜ := fun d hdm heq ↦
        hd (heq ▸ hdm)
      have hcompl : Measure.dirac d₀ {d₀}ᶜ = 0 := by
        rw [Measure.dirac_apply' d₀ (measurableSet_singleton d₀).compl]; simp
      have h0 : Measure.dirac d₀ (eventSatisfiedSet Ω (h z q)) = 0 :=
        measure_mono_null hsub hcompl
      simp [Measure.real, hd, h0]
  rw [isEventProgramFeasible_iff, isMeasureEventFeasible_iff, hreal]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  by_cases hd : Ω (constraintBool (h z q) d₀) = true <;> simp [hd, hα0, hα1]

end Program

section TimeDensities

/-- Uniform time-horizon weighting `p(t) = 1 / t_f` on `[0, t_f]` (`0` elsewhere). -/
noncomputable def uniformTimeDensity (tf t : ℝ) : ℝ :=
  if t ∈ Set.Icc (0 : ℝ) tf then (1 : ℝ) / tf else 0
lemma uniformTimeDensity_def (tf t : ℝ) :
    uniformTimeDensity tf t = if t ∈ Set.Icc (0 : ℝ) tf then (1 : ℝ) / tf else 0 := by rfl
lemma uniformTimeDensity_of_mem {tf t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) tf) :
    uniformTimeDensity tf t = 1 / tf := by simp [uniformTimeDensity_def, ht]
lemma uniformTimeDensity_nonneg {tf : ℝ} (htf : 0 ≤ tf) (t : ℝ) :
    0 ≤ uniformTimeDensity tf t := by
  rw [uniformTimeDensity_def]; split_ifs <;> positivity

/-- `uniformTimeDensity tf` integrates to `1` over `[0, tf]` whenever `0 < tf`. -/
theorem integral_uniformTimeDensity {tf : ℝ} (htf : 0 < tf) :
    ∫ t in (0 : ℝ)..tf, uniformTimeDensity tf t = 1 := by
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) tf, uniformTimeDensity tf t = 1 / tf := fun t ht ↦ by
    rw [Set.uIcc_of_le htf.le] at ht; exact uniformTimeDensity_of_mem ht
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, one_div, mul_inv_cancel₀ htf.ne']

/-- Truncated exponential time-horizon weighting
`p(t; ν) = exp(-t / ν) / (ν - ν * exp(-t_f / ν))` on `[0, t_f]` (`0` elsewhere), placing higher
weight on earlier times. -/
noncomputable def truncExpDensity (ν tf t : ℝ) : ℝ :=
  if t ∈ Set.Icc (0 : ℝ) tf then Real.exp (-t / ν) / (ν - ν * Real.exp (-tf / ν)) else 0
lemma truncExpDensity_def (ν tf t : ℝ) :
    truncExpDensity ν tf t =
      if t ∈ Set.Icc (0 : ℝ) tf then Real.exp (-t / ν) / (ν - ν * Real.exp (-tf / ν)) else 0 :=
  by rfl
lemma truncExpDensity_of_mem {ν tf t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) tf) :
    truncExpDensity ν tf t = Real.exp (-t / ν) / (ν - ν * Real.exp (-tf / ν)) := by
  simp [truncExpDensity_def, ht]

private lemma truncExpDenom_pos {ν tf : ℝ} (hν : 0 < ν) (htf : 0 < tf) :
    0 < ν - ν * Real.exp (-tf / ν) := by
  have hexp : Real.exp (-tf / ν) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr htf) hν)
  have hmul : ν * Real.exp (-tf / ν) < ν * 1 := mul_lt_mul_of_pos_left hexp hν
  linarith

/-- Nonnegativity of `truncExpDensity ν tf` whenever `0 < ν` and `0 < tf`. -/
theorem truncExpDensity_nonneg {ν tf : ℝ} (hν : 0 < ν) (htf : 0 < tf) (t : ℝ) :
    0 ≤ truncExpDensity ν tf t := by
  rw [truncExpDensity_def]; split_ifs
  · exact div_nonneg (Real.exp_pos _).le (truncExpDenom_pos hν htf).le
  · exact le_rfl

/-- `truncExpDensity ν tf` is antitone (nonincreasing) on `[0, tf]`, prioritizing earlier times. -/
theorem truncExpDensity_antitoneOn {ν tf : ℝ} (hν : 0 < ν) (htf : 0 < tf) :
    AntitoneOn (truncExpDensity ν tf) (Set.Icc 0 tf) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rw [truncExpDensity_of_mem ht₁, truncExpDensity_of_mem ht₂]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (truncExpDenom_pos hν htf).le
  exact div_le_div_of_nonneg_right (neg_le_neg hle) hν.le

/-- `truncExpDensity ν tf` integrates to `1` over `[0, tf]` whenever `0 < ν` and `0 < tf`. -/
theorem integral_truncExpDensity {ν tf : ℝ} (hν : 0 < ν) (htf : 0 < tf) :
    ∫ t in (0 : ℝ)..tf, truncExpDensity ν tf t = 1 := by
  set D := ν - ν * Real.exp (-tf / ν)
  have hD : 0 < D := truncExpDenom_pos hν htf
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) tf,
      truncExpDensity ν tf t = D⁻¹ * Real.exp (-(1 / ν) * t) := fun t ht ↦ by
    rw [Set.uIcc_of_le htf.le] at ht
    rw [truncExpDensity_of_mem ht, div_eq_mul_inv, mul_comm]
    congr 2; ring
  have hneg : -(1 / ν) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero hν.ne')
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    TauCeti.integral_exp_mul hneg]
  have heq : (Real.exp (-(1 / ν) * tf) - Real.exp (-(1 / ν) * 0)) / -(1 / ν) = D := by
    dsimp only [D]
    simp only [mul_zero, Real.exp_zero]
    rw [show -(1 / ν) * tf = -tf / ν by ring]
    field_simp [hν.ne']
    ring
  rw [heq, inv_mul_cancel₀ hD.ne']

end TimeDensities

end InfiniteOptAndDensities

/-! ### 4. Chance-constrained bridges -/

section ChanceConstrainedBridge
variable {X D : Type*} {n N : ℕ}

/-- Under intersection logic `logicAll`, `eventSatisfiedSet` specializes to
`ChanceConstrained.jointSatisfiedEvent`. -/
theorem eventSatisfiedSet_logicAll_eq_jointSatisfiedEvent (g : Fin n → X → D → ℝ) (x : X) :
    eventSatisfiedSet logicAll (fun i d ↦ g i x d) =
      ChanceConstrained.jointSatisfiedEvent g x := by ext d; simp

/-- Measure-theoretic event feasibility under `logicAll` at threshold `1 - ε` is equivalent to
`ChanceConstrained.IsMeasureJCCFeasible`. -/
theorem isMeasureEventFeasible_logicAll_iff_isMeasureJCCFeasible [MeasurableSpace D]
    (P : Measure D) (g : Fin n → X → D → ℝ) (ε : ℝ) (x : X) :
    IsMeasureEventFeasible P logicAll (fun i d ↦ g i x d) (1 - ε) ↔
      ChanceConstrained.IsMeasureJCCFeasible P g ε x := by
  rw [isMeasureEventFeasible_iff, ChanceConstrained.isMeasureJCCFeasible_iff,
    eventSatisfiedSet_logicAll_eq_jointSatisfiedEvent]

/-- Sample-based event feasibility under `logicAll` at threshold `1 - ε` is equivalent to
`ChanceConstrained.IsSampleJCCFeasible`. -/
theorem isSampleEventFeasible_logicAll_iff_isSampleJCCFeasible (d : Fin N → D)
    (g : Fin n → X → D → ℝ) (ε : ℝ) (x : X) :
    IsSampleEventFeasible d logicAll (fun i ξ ↦ g i x ξ) (1 - ε) ↔
      ChanceConstrained.IsSampleJCCFeasible g d ε x := by
  rw [isSampleEventFeasible_iff, ChanceConstrained.isSampleJCCFeasible_iff,
    ChanceConstrained.sampleJCCRate_def]
  have hsum :
      (∑ k : Fin N, if logicAll (constraintBool (fun i ξ ↦ g i x ξ) (d k)) = true
        then (1 : ℝ) else 0) =
      ∑ k : Fin N, (ChanceConstrained.jointSatisfiedEvent g x).indicator (1 : D → ℝ) (d k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← eventSatisfiedSet_logicAll_eq_jointSatisfiedEvent]
    by_cases hk : logicAll (constraintBool (fun i ξ ↦ g i x ξ) (d k)) = true <;> simp [hk]
  rw [hsum]

end ChanceConstrainedBridge

/-! ### 5. Concrete intended-domain positive and negative witnesses -/

section Witnesses

/-- Tertiary continuous-domain path constraint system on `ℝ` (`n = 3`):
`h 0 t = t - 1`, `h 1 t = 1 - t`, and `h 2 t = t - 3 / 2`. -/
noncomputable def tertiaryTimeConstraints : Fin 3 → ℝ → ℝ :=
  ![fun t ↦ t - 1, fun t ↦ 1 - t, fun t ↦ t - 3 / 2]

/-- Uniform probability density `p(t) = 1 / 2` on `[0, 2]` (`0` outside `[0, 2]`). -/
noncomputable def uniformIntervalTwoDensity : ℝ → ℝ :=
  (Icc (0 : ℝ) 2).indicator fun _ ↦ (1 / 2 : ℝ)

/-- Four-point sample grid `![0, 1 / 2, 5 / 4, 7 / 4]` inside `[0, 2]`. -/
noncomputable def tertiarySampleGrid : Fin 4 → ℝ := ![0, 1 / 2, 5 / 4, 7 / 4]

private lemma eventSatisfiedSet_atLeast_two_tertiary :
    eventSatisfiedSet (logicAtLeast 2) tertiaryTimeConstraints = Iic (3 / 2 : ℝ) := by
  ext t; rw [mem_eventSatisfiedSet_iff, logicAtLeast_eq_true_iff, mem_Iic]
  refine ⟨fun hcard ↦ ?_, fun ht ↦ ?_⟩
  · by_contra hgt; push Not at hgt
    have hsub : (Finset.univ.filter fun i : Fin 3 ↦
        constraintBool tertiaryTimeConstraints t i = true) ⊆ {1} := by
      intro i hi; rw [Finset.mem_filter] at hi; fin_cases i
      · simp [tertiaryTimeConstraints] at hi; linarith
      · simp
      · simp [tertiaryTimeConstraints] at hi; linarith
    have hle1 := (Finset.card_le_card hsub).trans (by simp : ({1} : Finset (Fin 3)).card ≤ 1)
    omega
  · by_cases ht1 : t ≤ 1
    · have hsub : ({0, 2} : Finset (Fin 3)) ⊆ Finset.univ.filter fun i : Fin 3 ↦
          constraintBool tertiaryTimeConstraints t i = true := by
        intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [tertiaryTimeConstraints] <;> linarith
      exact (show 2 ≤ ({0, 2} : Finset (Fin 3)).card by decide).trans (Finset.card_le_card hsub)
    · have hsub : ({1, 2} : Finset (Fin 3)) ⊆ Finset.univ.filter fun i : Fin 3 ↦
          constraintBool tertiaryTimeConstraints t i = true := by
        intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [tertiaryTimeConstraints] <;> linarith
      exact (show 2 ≤ ({1, 2} : Finset (Fin 3)).card by decide).trans (Finset.card_le_card hsub)

private lemma eventSatisfiedSet_andOr_tertiary :
    eventSatisfiedSet logicAndOr tertiaryTimeConstraints = Iic (1 : ℝ) := by
  ext t; rw [mem_eventSatisfiedSet_iff, logicAndOr_apply, Bool.and_eq_true, Bool.or_eq_true,
    mem_Iic]
  simp only [constraintBool_apply, decide_eq_true_eq]
  simp only [tertiaryTimeConstraints, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨fun ⟨ht, _⟩ ↦ by linarith, fun ht ↦ ⟨by linarith, Or.inr (by linarith)⟩⟩

private lemma eventSatisfiedSet_logicAll_tertiary :
    eventSatisfiedSet logicAll tertiaryTimeConstraints = {1} := by
  ext t; rw [mem_eventSatisfiedSet_iff, logicAll_eq_true_iff, mem_singleton_iff]
  refine ⟨fun hall ↦ ?_, fun h1 i ↦ ?_⟩
  · have h0 := hall 0; have h1 := hall 1; simp [tertiaryTimeConstraints] at h0 h1; linarith
  · subst h1; fin_cases i <;> simp [tertiaryTimeConstraints]; norm_num

private lemma icc_zero_two_inter_iic (c : ℝ) (hc2 : c ≤ 2) :
    Icc (0 : ℝ) 2 ∩ Iic c = Icc 0 c := by
  ext t; simp only [mem_inter_iff, mem_Icc, mem_Iic]
  exact ⟨fun ⟨⟨h0, _⟩, h3⟩ ↦ ⟨h0, h3⟩, fun ⟨h0, h3⟩ ↦ ⟨⟨h0, h3.trans hc2⟩, h3⟩⟩

private lemma uniformIntervalTwoDensity_real_Iic (c : ℝ) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    (volume.withDensity (fun t ↦ ENNReal.ofReal (uniformIntervalTwoDensity t))).real
        (Iic c) = c / 2 := by
  rw [Measure.real, withDensity_apply _ measurableSet_Iic]
  have hfn : (fun t : ℝ ↦ ENNReal.ofReal (uniformIntervalTwoDensity t)) =
      (Icc (0 : ℝ) 2).indicator (fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ)) := by
    ext t; by_cases ht : t ∈ Icc (0 : ℝ) 2 <;> simp [uniformIntervalTwoDensity, ht]
  rw [hfn, lintegral_indicator measurableSet_Icc, lintegral_const,
    Measure.restrict_restrict measurableSet_Icc, Measure.restrict_apply_univ,
    icc_zero_two_inter_iic c hc2, Real.volume_Icc, sub_zero, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal hc0]; ring

/-- Positive continuous-domain density witness for `logicAtLeast 2`: under uniform density on
`[0, 2]`, `tertiaryTimeConstraints` satisfies `logicAtLeast 2` over exact fraction `3 / 4` of the
time horizon. -/
theorem isDensityEventFeasible_tertiary_atLeast_two :
    IsDensityEventFeasible volume uniformIntervalTwoDensity (logicAtLeast 2)
      tertiaryTimeConstraints (3 / 4) := by
  rw [isDensityEventFeasible_iff, eventSatisfiedSet_atLeast_two_tertiary,
    uniformIntervalTwoDensity_real_Iic (3 / 2) (by norm_num) (by norm_num)]; norm_num

/-- Positive continuous-domain density witness for `logicAndOr`: under uniform density on `[0, 2]`,
`tertiaryTimeConstraints` satisfies `logicAndOr` over exact fraction `1 / 2` of the time horizon. -/
theorem isDensityEventFeasible_tertiary_andOr :
    IsDensityEventFeasible volume uniformIntervalTwoDensity logicAndOr
      tertiaryTimeConstraints (1 / 2) := by
  rw [isDensityEventFeasible_iff, eventSatisfiedSet_andOr_tertiary,
    uniformIntervalTwoDensity_real_Iic 1 zero_le_one one_le_two]

/-- Negative continuous-domain density witness: `tertiaryTimeConstraints` is infeasible under
`logicAtLeast 2` at threshold `α = 4 / 5 > 3 / 4`. -/
theorem not_isDensityEventFeasible_tertiary_atLeast_two_four_fifths :
    ¬ IsDensityEventFeasible volume uniformIntervalTwoDensity (logicAtLeast 2)
        tertiaryTimeConstraints (4 / 5) := by
  rw [isDensityEventFeasible_iff, eventSatisfiedSet_atLeast_two_tertiary,
    uniformIntervalTwoDensity_real_Iic (3 / 2) (by norm_num) (by norm_num)]; norm_num

/-- Strict separation from classical intersection logic on `[0, 2]`: under `logicAll`, the
satisfied set `{1}` has Lebesgue density measure `0`, so even `α = 1 / 4` is infeasible. -/
theorem not_isDensityEventFeasible_tertiary_logicAll :
    ¬ IsDensityEventFeasible volume uniformIntervalTwoDensity logicAll
        tertiaryTimeConstraints (1 / 4) := by
  rw [isDensityEventFeasible_iff, Measure.real, eventSatisfiedSet_logicAll_tertiary,
    withDensity_apply _ (measurableSet_singleton 1),
    Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]; norm_num

/-- Positive measure-theoretic witness on `volume.restrict (Icc 0 2)`: `tertiaryTimeConstraints`
satisfies `logicAtLeast 2` on Lebesgue measure `3 / 2`. -/
theorem isMeasureEventFeasible_tertiary_atLeast_two :
    IsMeasureEventFeasible (volume.restrict (Icc (0 : ℝ) 2)) (logicAtLeast 2)
      tertiaryTimeConstraints (3 / 2) := by
  rw [isMeasureEventFeasible_iff, Measure.real, eventSatisfiedSet_atLeast_two_tertiary,
    Measure.restrict_apply measurableSet_Iic, inter_comm,
    icc_zero_two_inter_iic (3 / 2) (by norm_num),
    Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num

private lemma sample_sum_atLeast_two_tertiary :
    (∑ k : Fin 4,
      if logicAtLeast 2 (constraintBool tertiaryTimeConstraints (tertiarySampleGrid k)) = true
      then (1 : ℝ) else 0) = 3 := by
  have hsum : (∑ k : Fin 4,
      if logicAtLeast 2 (constraintBool tertiaryTimeConstraints (tertiarySampleGrid k)) = true
      then (1 : ℝ) else 0) =
      ∑ k : Fin 4, if tertiarySampleGrid k ≤ 3 / 2 then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun k _ ↦ if_congr
      (by simpa [mem_eventSatisfiedSet_iff, mem_Iic] using
        Set.ext_iff.mp eventSatisfiedSet_atLeast_two_tertiary (tertiarySampleGrid k)) rfl rfl
  rw [hsum]
  simp only [Fin.sum_univ_four, tertiarySampleGrid, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; norm_num

/-- Positive 4-sample witness: `tertiaryTimeConstraints` on `tertiarySampleGrid` satisfies
`logicAtLeast 2` on `3` of `4` points (`α = 3 / 4`). -/
theorem isSampleEventFeasible_tertiary_atLeast_two :
    IsSampleEventFeasible tertiarySampleGrid (logicAtLeast 2) tertiaryTimeConstraints (3 / 4) := by
  rw [isSampleEventFeasible_iff, sample_sum_atLeast_two_tertiary]; norm_num

/-- Negative 4-sample witness: `tertiaryTimeConstraints` on `tertiarySampleGrid` fails
`logicAtLeast 2` at `α = 4 / 5` and fails `logicAll` even at `α = 1 / 4`. -/
theorem not_isSampleEventFeasible_tertiary_atLeast_two_four_fifths :
    ¬ IsSampleEventFeasible tertiarySampleGrid (logicAtLeast 2) tertiaryTimeConstraints (4 / 5) ∧
      ¬ IsSampleEventFeasible tertiarySampleGrid logicAll tertiaryTimeConstraints (1 / 4) := by
  refine ⟨by rw [isSampleEventFeasible_iff, sample_sum_atLeast_two_tertiary]; norm_num, ?_⟩
  rw [isSampleEventFeasible_iff]
  have hsumAll : (∑ k : Fin 4,
      if logicAll (constraintBool tertiaryTimeConstraints (tertiarySampleGrid k)) = true
      then (1 : ℝ) else 0) =
      ∑ k : Fin 4, if tertiarySampleGrid k = 1 then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun k _ ↦ if_congr
      (by simpa [mem_eventSatisfiedSet_iff, mem_singleton_iff] using
        Set.ext_iff.mp eventSatisfiedSet_logicAll_tertiary (tertiarySampleGrid k)) rfl rfl
  rw [hsumAll]
  simp only [Fin.sum_univ_four, tertiarySampleGrid, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; norm_num

end Witnesses

end Papers.arxiv_2501_06353
