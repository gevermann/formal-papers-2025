module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson Melchor Hernandez, Davide
   Pastorello, Giacomo De Palma, "Mean-field limit from general mixtures of experts to quantum
   neural networks", arXiv:2501.14660v1, https://arxiv.org/abs/2501.14660, DOI:
   https://doi.org/10.1007/s11005-026-02065-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2501_14660.MeanFieldDynamics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.IsLUB

/-!
# Propagation of Chaos and Mixture-of-Experts Objective Definitions

This module defines process-level pathwise and pointwise propagation of chaos on the torus,
together with the general single-expert regularity hypotheses, torus-lifted expert predictor and
gradient, uniform mixture-of-experts output, empirical quadratic loss, and rescaled gradient-flow
mean-field drift for `arXiv:2501.14660v1`. All results in this module are proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2501_14660.PathwisePropagationOfChaos`
* `Papers.arxiv_2501_14660.PointwisePropagationOfChaos`
* `Papers.arxiv_2501_14660.PropagationOfChaos`
* `Papers.arxiv_2501_14660.ExpertRegularity`
* `Papers.arxiv_2501_14660.torusExpert`, `Papers.arxiv_2501_14660.torusExpertGrad`
* `Papers.arxiv_2501_14660.moeOutput`, `Papers.arxiv_2501_14660.empiricalLoss`
* `Papers.arxiv_2501_14660.moeDrift`, `Papers.arxiv_2501_14660.labelBound`

## Source correspondence

* Section 2.3 (`propchaos`):
  `PathwisePropagationOfChaos`, `PointwisePropagationOfChaos`, `PropagationOfChaos`.
* Section 3 (`sec:generalmean`, `mixMoE`, `costfunct1`, `ourfield`, `asummpt1`):
  `ExpertRegularity`, `torusExpert`, `torusExpertGrad`, `moeOutput`, `empiricalLoss`,
  `moeDrift`, `labelBound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_14660

open MeasureTheory ProbabilityTheory Topology Filter Set
open scoped ENNReal NNReal

/-! ### Process-level propagation of chaos by trajectory coupling -/

/-- Integrability of the pathwise supremum of the `p`-th power trajectory discrepancy on `[0, T]`
for measurable, path-continuous torus processes. -/
theorem integrable_ciSup_norm_sub_rpow {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {T p : ℝ} (hT : 0 ≤ T) (hp : 0 ≤ p)
    {u v : ℝ → Ω → Torus d}
    (hu_meas : ∀ t ∈ Icc 0 T, AEMeasurable (u t) P)
    (hv_meas : ∀ t ∈ Icc 0 T, AEMeasurable (v t) P)
    (hu_cont : ∀ ω, ContinuousOn (fun t ↦ u t ω) (Icc 0 T))
    (hv_cont : ∀ ω, ContinuousOn (fun t ↦ v t ω) (Icc 0 T)) :
    Integrable (fun ω ↦ ⨆ t : Icc 0 T, ‖u t.1 ω - v t.1 ω‖ ^ p) P := by
  obtain ⟨S, hS_cnt, hS_dense⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  have : Countable S := hS_cnt.to_subtype
  have hsup_eq : ∀ ω, (⨆ t : Icc 0 T, ‖u t.1 ω - v t.1 ω‖ ^ p) =
      ⨆ s : S, ‖u s.1.1 ω - v s.1.1 ω‖ ^ p := fun ω ↦ by
    refine (hS_dense.ciSup' ?_).symm
    have hdiff : Continuous fun t : Icc 0 T ↦ ‖u t.1 ω - v t.1 ω‖ :=
      continuous_norm.comp
        (continuousOn_iff_continuous_domRestrict.mp ((hu_cont ω).sub (hv_cont ω)))
    exact hdiff.rpow_const fun _ ↦ Or.inr hp
  have hae : AEMeasurable (fun ω ↦ ⨆ t : Icc 0 T, ‖u t.1 ω - v t.1 ω‖ ^ p) P := by
    simp_rw [hsup_eq]
    exact AEMeasurable.iSup fun s ↦
      (((hu_meas s.1.1 s.1.2).sub (hv_meas s.1.1 s.1.2)).norm).pow_const p
  have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, left_mem_Icc.mpr hT⟩⟩
  refine Integrable.of_bound hae.aestronglyMeasurable ((2 * d * Real.pi) ^ p)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.iSup_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
  refine ciSup_le fun t ↦ Real.rpow_le_rpow (norm_nonneg _) ?_ hp
  simpa [dist_eq_norm] using dist_torus_le (u t.1 ω) (v t.1 ω)

/-- Pathwise propagation of chaos by trajectory coupling on `[0, T]` with exponent `p ≥ 1`, with
process-level independence of the reference trajectories. -/
structure PathwisePropagationOfChaos {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (T p : ℝ)
    (Θ Θbar : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d)
    (μ : ℝ → ProbabilityMeasure (Torus d)) (ε : ℕ → ℝ) : Prop where
  horizon_pos : 0 < T
  exponent_ge_one : 1 ≤ p
  measurable_particles : ∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc 0 T, Measurable (Θ N t)
  continuousOn_particles : ∀ (N : ℕ) [NeZero N] ω (i : Fin N),
    ContinuousOn (fun t ↦ Θ N t ω i) (Icc 0 T)
  continuousOn_ref : ∀ (N : ℕ) [NeZero N] ω (i : Fin N),
    ContinuousOn (fun t ↦ Θbar N t ω i) (Icc 0 T)
  indep_ref_process : ∀ (N : ℕ) [NeZero N],
    ProbabilityTheory.iIndepFun (fun i ω (t : Icc 0 T) ↦ Θbar N t.1 ω i) P
  hasLaw_ref : ∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc 0 T, ∀ i : Fin N,
    ProbabilityTheory.HasLaw (fun ω ↦ Θbar N t ω i) (μ t : Measure (Torus d)) P
  init_ae_eq : ∀ (N : ℕ) [NeZero N] (i : Fin N),
    (fun ω ↦ Θ N 0 ω i) =ᵐ[P] (fun ω ↦ Θbar N 0 ω i)
  tendsto_rate : Tendsto ε atTop (𝓝 0)
  pathwise_bound : ∀ (N : ℕ) [NeZero N],
    (N : ℝ)⁻¹ * ∑ i : Fin N,
      ∫ ω, (⨆ t : Icc 0 T, ‖Θ N t.1 ω i - Θbar N t.1 ω i‖ ^ p) ∂P ≤ ε N

/-- Single-time mutual independence of the `N` reference particles at every `t ∈ [0, T]`,
projected from process-level independence. -/
theorem PathwisePropagationOfChaos.indep_ref {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T p : ℝ}
    {Θ Θbar : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d}
    {μ : ℝ → ProbabilityMeasure (Torus d)} {ε : ℕ → ℝ}
    (h : PathwisePropagationOfChaos P T p Θ Θbar μ ε)
    (N : ℕ) [NeZero N] {t : ℝ} (ht : t ∈ Icc 0 T) :
    ProbabilityTheory.iIndepFun (fun i ω ↦ Θbar N t ω i) P :=
  (h.indep_ref_process N).comp (fun _ (f : Icc 0 T → Torus d) ↦ f ⟨t, ht⟩)
    (fun _ ↦ measurable_pi_apply (⟨t, ht⟩ : Icc 0 T))

/-- Product-law identity `Law(Θbar_t^N) = μ_t^{⊗ N}` at every `t ∈ [0, T]` under
`PathwisePropagationOfChaos`. -/
theorem PathwisePropagationOfChaos.hasLaw_ref_product {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T p : ℝ}
    {Θ Θbar : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d}
    {μ : ℝ → ProbabilityMeasure (Torus d)} {ε : ℕ → ℝ}
    (h : PathwisePropagationOfChaos P T p Θ Θbar μ ε)
    (N : ℕ) [NeZero N] {t : ℝ} (ht : t ∈ Icc 0 T) :
    ProbabilityTheory.HasLaw (fun ω ↦ Θbar N t ω)
      (Measure.pi fun _ : Fin N ↦ (μ t : Measure (Torus d))) P :=
  (h.indep_ref N ht).hasLaw_pi (fun i ↦ h.hasLaw_ref N t ht i)

/-- Pointwise-in-time propagation of chaos by trajectory coupling on `[0, T]` with exponent
`p ≥ 1`, with process-level independence of the reference trajectories. -/
structure PointwisePropagationOfChaos {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (T p : ℝ)
    (Θ Θbar : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d)
    (μ : ℝ → ProbabilityMeasure (Torus d)) (ε : ℕ → ℝ) : Prop where
  horizon_pos : 0 < T
  exponent_ge_one : 1 ≤ p
  measurable_particles : ∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc 0 T, Measurable (Θ N t)
  indep_ref_process : ∀ (N : ℕ) [NeZero N],
    ProbabilityTheory.iIndepFun (fun i ω (t : Icc 0 T) ↦ Θbar N t.1 ω i) P
  hasLaw_ref : ∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc 0 T, ∀ i : Fin N,
    ProbabilityTheory.HasLaw (fun ω ↦ Θbar N t ω i) (μ t : Measure (Torus d)) P
  init_ae_eq : ∀ (N : ℕ) [NeZero N] (i : Fin N),
    (fun ω ↦ Θ N 0 ω i) =ᵐ[P] (fun ω ↦ Θbar N 0 ω i)
  tendsto_rate : Tendsto ε atTop (𝓝 0)
  pointwise_bound : ∀ (N : ℕ) [NeZero N],
    (N : ℝ)⁻¹ * ∑ i : Fin N,
      (⨆ t : Icc 0 T, ∫ ω, ‖Θ N t.1 ω i - Θbar N t.1 ω i‖ ^ p ∂P) ≤ ε N

/-- Single-time mutual independence of the `N` reference particles at every `t ∈ [0, T]` under
`PointwisePropagationOfChaos`. -/
theorem PointwisePropagationOfChaos.indep_ref {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T p : ℝ}
    {Θ Θbar : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d}
    {μ : ℝ → ProbabilityMeasure (Torus d)} {ε : ℕ → ℝ}
    (h : PointwisePropagationOfChaos P T p Θ Θbar μ ε)
    (N : ℕ) [NeZero N] {t : ℝ} (ht : t ∈ Icc 0 T) :
    ProbabilityTheory.iIndepFun (fun i ω ↦ Θbar N t ω i) P :=
  (h.indep_ref_process N).comp (fun _ (f : Icc 0 T → Torus d) ↦ f ⟨t, ht⟩)
    (fun _ ↦ measurable_pi_apply (⟨t, ht⟩ : Icc 0 T))

/-- Product-law identity `Law(Θbar_t^N) = μ_t^{⊗ N}` at every `t ∈ [0, T]` under
`PointwisePropagationOfChaos`. -/
theorem PointwisePropagationOfChaos.hasLaw_ref_product {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T p : ℝ}
    {Θ Θbar : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d}
    {μ : ℝ → ProbabilityMeasure (Torus d)} {ε : ℕ → ℝ}
    (h : PointwisePropagationOfChaos P T p Θ Θbar μ ε)
    (N : ℕ) [NeZero N] {t : ℝ} (ht : t ∈ Icc 0 T) :
    ProbabilityTheory.HasLaw (fun ω ↦ Θbar N t ω)
      (Measure.pi fun _ : Fin N ↦ (μ t : Measure (Torus d))) P :=
  (h.indep_ref N ht).hasLaw_pi (fun i ↦ h.hasLaw_ref N t ht i)

/-- Propagation of chaos holding in either the pathwise or pointwise coupling sense. -/
def PropagationOfChaos {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (T p : ℝ)
    (Θ Θbar : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d)
    (μ : ℝ → ProbabilityMeasure (Torus d)) (ε : ℕ → ℝ) : Prop :=
  PathwisePropagationOfChaos P T p Θ Θbar μ ε ∨
    PointwisePropagationOfChaos P T p Θ Θbar μ ε

theorem propagationOfChaos_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (T p : ℝ) :
    (@PropagationOfChaos d Ω _ P _ T p) = fun Θ Θbar μ ε ↦
      PathwisePropagationOfChaos P T p Θ Θbar μ ε ∨
        PointwisePropagationOfChaos P T p Θ Θbar μ ε := by rfl

@[simp]
theorem propagationOfChaos_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T p : ℝ}
    {Θ Θbar : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d}
    {μ : ℝ → ProbabilityMeasure (Torus d)} {ε : ℕ → ℝ} :
    PropagationOfChaos P T p Θ Θbar μ ε ↔
      PathwisePropagationOfChaos P T p Θ Θbar μ ε ∨
        PointwisePropagationOfChaos P T p Θ Θbar μ ε := by rfl

/-- Pathwise propagation of chaos implies pointwise-in-time propagation of chaos with the same
rate. -/
theorem PathwisePropagationOfChaos.toPointwise {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T p : ℝ}
    {Θ Θbar : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d}
    {μ : ℝ → ProbabilityMeasure (Torus d)} {ε : ℕ → ℝ}
    (h : PathwisePropagationOfChaos P T p Θ Θbar μ ε) :
    PointwisePropagationOfChaos P T p Θ Θbar μ ε where
  horizon_pos := h.horizon_pos
  exponent_ge_one := h.exponent_ge_one
  measurable_particles := h.measurable_particles
  indep_ref_process := h.indep_ref_process
  hasLaw_ref := h.hasLaw_ref
  init_ae_eq := h.init_ae_eq
  tendsto_rate := h.tendsto_rate
  pointwise_bound := by
    intro N _
    have hp0 : 0 ≤ p := zero_le_one.trans h.exponent_ge_one
    have hT0 : 0 ≤ T := h.horizon_pos.le
    have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, left_mem_Icc.mpr hT0⟩⟩
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg N))).trans (h.pathwise_bound N)
    have hint_sup := integrable_ciSup_norm_sub_rpow P hT0 hp0
      (fun t ht ↦ ((measurable_pi_apply i).comp (h.measurable_particles N t ht)).aemeasurable)
      (fun t ht ↦ (h.hasLaw_ref N t ht i).aemeasurable)
      (fun ω ↦ h.continuousOn_particles N ω i) (fun ω ↦ h.continuousOn_ref N ω i)
    refine ciSup_le fun t₀ ↦ ?_
    have hae : AEMeasurable (fun ω ↦ ‖Θ N t₀.1 ω i - Θbar N t₀.1 ω i‖ ^ p) P :=
      ((((measurable_pi_apply i).comp (h.measurable_particles N t₀.1 t₀.2)).aemeasurable.sub
        (h.hasLaw_ref N t₀.1 t₀.2 i).aemeasurable).norm).pow_const p
    have hint_t : Integrable (fun ω ↦ ‖Θ N t₀.1 ω i - Θbar N t₀.1 ω i‖ ^ p) P :=
      Integrable.of_bound hae.aestronglyMeasurable ((2 * d * Real.pi) ^ p)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
          refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0
          simpa [dist_eq_norm] using dist_torus_le (Θ N t₀.1 ω i) (Θbar N t₀.1 ω i))
    refine integral_mono hint_t hint_sup fun ω ↦
      le_ciSup (f := fun t : Icc 0 T ↦ ‖Θ N t.1 ω i - Θbar N t.1 ω i‖ ^ p)
        ⟨(2 * d * Real.pi) ^ p, ?_⟩ t₀
    rintro _ ⟨t, rfl⟩
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0
    simpa [dist_eq_norm] using dist_torus_le (Θ N t.1 ω i) (Θbar N t.1 ω i)

/-- Inclusion of `PathwisePropagationOfChaos` into `PropagationOfChaos`. -/
theorem PathwisePropagationOfChaos.toPropagationOfChaos {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T p : ℝ}
    {Θ Θbar : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d}
    {μ : ℝ → ProbabilityMeasure (Torus d)} {ε : ℕ → ℝ}
    (h : PathwisePropagationOfChaos P T p Θ Θbar μ ε) :
    PropagationOfChaos P T p Θ Θbar μ ε := Or.inl h

/-- Inclusion of `PointwisePropagationOfChaos` into `PropagationOfChaos`. -/
theorem PointwisePropagationOfChaos.toPropagationOfChaos {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T p : ℝ}
    {Θ Θbar : ∀ N : ℕ, [NeZero N] → ℝ → Ω → Fin N → Torus d}
    {μ : ℝ → ProbabilityMeasure (Torus d)} {ε : ℕ → ℝ}
    (h : PointwisePropagationOfChaos P T p Θ Θbar μ ε) :
    PropagationOfChaos P T p Θ Θbar μ ε := Or.inr h

/-! ### Mixture-of-experts model, quadratic loss, mean-field drift, and regularity -/

/-- Regularity, periodicity, boundedness, and first/second partial derivative bounds for a single
expert model function on `ℝ^d × X`. -/
structure ExpertRegularity {d : ℕ} {X : Type*}
    (f : (Fin d → ℝ) → X → ℝ) (α β : ℝ) : Prop where
  α_pos : 0 < α
  β_pos : 0 < β
  continuous_theta : ∀ x, Continuous (fun θ ↦ f θ x)
  periodic_theta : ∀ x, IsTwoPiPeriodic (fun θ ↦ f θ x)
  abs_le_one : ∀ θ x, |f θ x| ≤ 1
  differentiable_coord : ∀ x i θ, DifferentiableAt ℝ (fun r ↦ f (Function.update θ i r) x) (θ i)
  abs_partial_le : ∀ x i θ, |coordPartial (fun z ↦ f z x) i θ| ≤ α
  differentiable_partial2 : ∀ x i j θ,
    DifferentiableAt ℝ (fun r ↦ coordPartial (fun z ↦ f z x) j (Function.update θ i r)) (θ i)
  abs_partial2_le : ∀ x i j θ, |coordPartial (coordPartial (fun z ↦ f z x) j) i θ| ≤ β

/-- Single expert model function lifted to the `d`-dimensional `2π`-periodic torus. -/
noncomputable def torusExpert {d : ℕ} {X : Type*}
    (f : (Fin d → ℝ) → X → ℝ) (θ : Torus d) (x : X) : ℝ :=
  liftPeriodicToTorus (fun z ↦ f z x) θ

theorem torusExpert_def {d : ℕ} {X : Type*} :
    (@torusExpert d X) = fun f θ x ↦ liftPeriodicToTorus (fun z ↦ f z x) θ := by rfl

@[simp]
theorem torusExpert_apply {d : ℕ} {X : Type*}
    (f : (Fin d → ℝ) → X → ℝ) (θ : Torus d) (x : X) :
    torusExpert f θ x = liftPeriodicToTorus (fun z ↦ f z x) θ := by rfl

/-- Evaluation of `torusExpert` on `toTorus d v` for `2π`-periodic expert functions. -/
theorem torusExpert_toTorus {d : ℕ} {X : Type*} {f : (Fin d → ℝ) → X → ℝ} {x : X}
    (hper : IsTwoPiPeriodic (fun z ↦ f z x)) (v : TangentL1 d) :
    torusExpert f (toTorus d v) x = f v x :=
  hper.liftPeriodicToTorus_toTorus v

/-- Uniform bound `|torusExpert f θ x| ≤ 1` under `ExpertRegularity`. -/
theorem ExpertRegularity.abs_torusExpert_le_one {d : ℕ} {X : Type*}
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β)
    (θ : Torus d) (x : X) :
    |torusExpert f θ x| ≤ 1 := by
  rw [torusExpert_apply, liftPeriodicToTorus_apply]
  exact hf.abs_le_one _ x

/-- Continuity of `θ ↦ torusExpert f θ x` on `Torus d` under `ExpertRegularity`. -/
theorem ExpertRegularity.continuous_torusExpert {d : ℕ} {X : Type*}
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β) (x : X) :
    Continuous (fun θ : Torus d ↦ torusExpert f θ x) :=
  (hf.periodic_theta x).continuous_liftPeriodicToTorus (hf.continuous_theta x)

/-- Bochner integrability of `θ ↦ torusExpert f θ x` with respect to any finite measure on
`Torus d` under `ExpertRegularity`. -/
theorem ExpertRegularity.integrable_torusExpert {d : ℕ} {X : Type*}
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β)
    (μ : Measure (Torus d)) [IsFiniteMeasure μ] (x : X) :
    Integrable (fun θ : Torus d ↦ torusExpert f θ x) μ :=
  Integrable.of_bound (hf.continuous_torusExpert x).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun θ ↦ by
      rw [Real.norm_eq_abs]; exact hf.abs_torusExpert_le_one θ x)

/-- Parameter gradient of a single expert model function lifted to the `ℓ¹` tangent space over
the torus. -/
noncomputable def torusExpertGrad {d : ℕ} {X : Type*}
    (f : (Fin d → ℝ) → X → ℝ) (θ : Torus d) (x : X) : TangentL1 d :=
  WithLp.toLp 1 (fun k ↦ liftPeriodicToTorus (coordPartial (fun z ↦ f z x) k) θ)

theorem torusExpertGrad_def {d : ℕ} {X : Type*} :
    (@torusExpertGrad d X) = fun f θ x ↦
      WithLp.toLp 1 (fun k ↦ liftPeriodicToTorus (coordPartial (fun z ↦ f z x) k) θ) := by rfl

@[simp]
theorem torusExpertGrad_apply {d : ℕ} {X : Type*}
    (f : (Fin d → ℝ) → X → ℝ) (θ : Torus d) (x : X) (k : Fin d) :
    torusExpertGrad f θ x k = liftPeriodicToTorus (coordPartial (fun z ↦ f z x) k) θ := by rfl

/-- Coordinatewise evaluation of `torusExpertGrad` on `toTorus d v`. -/
theorem torusExpertGrad_toTorus_apply {d : ℕ} {X : Type*} {f : (Fin d → ℝ) → X → ℝ} {x : X}
    (hper : IsTwoPiPeriodic (fun z ↦ f z x)) (v : TangentL1 d) (k : Fin d) :
    torusExpertGrad f (toTorus d v) x k = coordPartial (fun z ↦ f z x) k v :=
  (hper.coordPartial k).liftPeriodicToTorus_toTorus v

/-- Uniform `ℓ¹` norm bound `‖torusExpertGrad f θ x‖ ≤ d * α` under `ExpertRegularity`. -/
theorem ExpertRegularity.norm_torusExpertGrad_le {d : ℕ} {X : Type*}
    {f : (Fin d → ℝ) → X → ℝ} {α β : ℝ} (hf : ExpertRegularity f α β)
    (θ : Torus d) (x : X) :
    ‖torusExpertGrad f θ x‖ ≤ d * α := by
  rw [PiLp.norm_eq_of_L1]
  refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ α) fun k _ ↦ ?_).trans_eq (by simp)
  change ‖torusExpertGrad f θ x k‖ ≤ α
  rw [Real.norm_eq_abs, torusExpertGrad_apply, liftPeriodicToTorus_apply]
  exact hf.abs_partial_le x k _

/-- Uniform mixture-of-experts predictor averaging `N` identical torus-parametrized experts. -/
noncomputable def moeOutput {d N : ℕ} {X : Type*}
    (f : (Fin d → ℝ) → X → ℝ) (Θ : Fin N → Torus d) (x : X) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, torusExpert f (Θ i) x

theorem moeOutput_def {d N : ℕ} {X : Type*} :
    (@moeOutput d N X) = fun f Θ x ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, torusExpert f (Θ i) x := by rfl

@[simp]
theorem moeOutput_apply {d N : ℕ} {X : Type*}
    (f : (Fin d → ℝ) → X → ℝ) (Θ : Fin N → Torus d) (x : X) :
    moeOutput f Θ x = (N : ℝ)⁻¹ * ∑ i : Fin N, torusExpert f (Θ i) x := by rfl

/-- Representation of `moeOutput` as integration against `empiricalTorusMeasure Θ`. -/
theorem moeOutput_eq_integral_empirical {d N : ℕ} [NeZero N] {X : Type*}
    (f : (Fin d → ℝ) → X → ℝ) (Θ : Fin N → Torus d) (x : X) :
    moeOutput f Θ x = ∫ αbar, torusExpert f αbar x ∂(empiricalTorusMeasure Θ : Measure (Torus d)) :=
  (integral_empiricalTorusMeasure Θ (fun αbar ↦ torusExpert f αbar x)).symm

/-- Mean squared error empirical loss of a mixture of `N` experts over a finite training dataset. -/
noncomputable def empiricalLoss {d N n : ℕ} {X : Type*}
    (f : (Fin d → ℝ) → X → ℝ) (data : Fin n → X × ℝ) (Θ : Fin N → Torus d) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin n, (moeOutput f Θ (data j).1 - (data j).2) ^ 2

theorem empiricalLoss_def {d N n : ℕ} {X : Type*} :
    (@empiricalLoss d N n X) = fun f data Θ ↦
      (1 / 2 : ℝ) * ∑ j : Fin n, (moeOutput f Θ (data j).1 - (data j).2) ^ 2 := by rfl

@[simp]
theorem empiricalLoss_apply {d N n : ℕ} {X : Type*}
    (f : (Fin d → ℝ) → X → ℝ) (data : Fin n → X × ℝ) (Θ : Fin N → Torus d) :
    empiricalLoss f data Θ =
      (1 / 2 : ℝ) * ∑ j : Fin n, (moeOutput f Θ (data j).1 - (data j).2) ^ 2 := by rfl

/-- Mean-field vector field on `Torus d × ProbabilityMeasure (Torus d)` induced by rescaled
gradient flow of the empirical quadratic loss. -/
noncomputable def moeDrift {d n : ℕ} {X : Type*}
    (f : (Fin d → ℝ) → X → ℝ) (data : Fin n → X × ℝ) :
    Torus d × ProbabilityMeasure (Torus d) → TangentL1 d :=
  fun ⟨θ, μ⟩ ↦ ∑ j : Fin n,
    ((data j).2 - ∫ αbar, torusExpert f αbar (data j).1 ∂(μ : Measure (Torus d))) •
      torusExpertGrad f θ (data j).1

theorem moeDrift_def {d n : ℕ} {X : Type*}
    (f : (Fin d → ℝ) → X → ℝ) (data : Fin n → X × ℝ) :
    moeDrift f data = fun ⟨θ, μ⟩ ↦ ∑ j : Fin n,
      ((data j).2 - ∫ αbar, torusExpert f αbar (data j).1 ∂(μ : Measure (Torus d))) •
        torusExpertGrad f θ (data j).1 := by rfl

@[simp]
theorem moeDrift_apply {d n : ℕ} {X : Type*}
    (f : (Fin d → ℝ) → X → ℝ) (data : Fin n → X × ℝ)
    (θ : Torus d) (μ : ProbabilityMeasure (Torus d)) :
    moeDrift f data (θ, μ) = ∑ j : Fin n,
      ((data j).2 - ∫ αbar, torusExpert f αbar (data j).1 ∂(μ : Measure (Torus d))) •
        torusExpertGrad f θ (data j).1 := by rfl

/-- Maximum absolute label magnitude `max_{1 ≤ j ≤ n} |y_j|` of a finite training dataset. -/
noncomputable def labelBound {n : ℕ} {X : Type*} (data : Fin n → X × ℝ) : ℝ :=
  (((Finset.univ : Finset (Fin n)).sup fun j ↦ ‖(data j).2‖₊ : ℝ≥0) : ℝ)

theorem labelBound_def {n : ℕ} {X : Type*} :
    (@labelBound n X) = fun data ↦
      (((Finset.univ : Finset (Fin n)).sup fun j ↦ ‖(data j).2‖₊ : ℝ≥0) : ℝ) := by rfl

@[simp]
theorem labelBound_apply {n : ℕ} {X : Type*} (data : Fin n → X × ℝ) :
    labelBound data =
      (((Finset.univ : Finset (Fin n)).sup fun j ↦ ‖(data j).2‖₊ : ℝ≥0) : ℝ) := by rfl

/-- Nonnegativity of `labelBound data`. -/
theorem labelBound_nonneg {n : ℕ} {X : Type*} (data : Fin n → X × ℝ) :
    0 ≤ labelBound data := NNReal.coe_nonneg _

/-- Pointwise bound `|y_j| ≤ labelBound data` for every training example `j`. -/
theorem abs_label_le_labelBound {n : ℕ} {X : Type*} (data : Fin n → X × ℝ) (j : Fin n) :
    |(data j).2| ≤ labelBound data := by
  rw [labelBound_apply]
  have hle : ‖(data j).2‖₊ ≤ (Finset.univ : Finset (Fin n)).sup fun i ↦ ‖(data i).2‖₊ :=
    Finset.le_sup (f := fun i : Fin n ↦ ‖(data i).2‖₊) (Finset.mem_univ j)
  exact mod_cast hle

/-- Identification of `labelBound data` with `Finset.sup'` for nonempty datasets (`0 < n`). -/
theorem labelBound_eq_sup' {n : ℕ} {X : Type*} (hn : 0 < n) (data : Fin n → X × ℝ) :
    labelBound data =
      (Finset.univ : Finset (Fin n)).sup'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun j ↦ |(data j).2|) := by
  let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  refine le_antisymm ?_ (Finset.sup'_le hne _ fun j _ ↦ abs_label_le_labelBound data j)
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin n ↦ ‖(data j).2‖₊)
  have hcoe : ((‖(data j₀).2‖₊ : ℝ≥0) : ℝ) = |(data j₀).2| := by
    rw [coe_nnNorm, Real.norm_eq_abs]
  rw [labelBound_apply, ← Finset.sup'_eq_sup hne, hj₀, hcoe]
  exact Finset.le_sup' (f := fun j : Fin n ↦ |(data j).2|) (Finset.mem_univ j₀)

end Papers.arxiv_2501_14660
