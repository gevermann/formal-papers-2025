module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edmund Ross, Claudia Drygala, Leonhard
   Schwarz, Samir Kaiser, Francesca di Mare, Tobias Breiten, Hanno Gottschalk, "When do World
   Models Successfully Learn Dynamical Systems?", arXiv:2507.04898,
   https://arxiv.org/abs/2507.04898. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2507_04898.DynamicalSystem
public import Papers.arxiv_2507_04898.NeuralNetworkApprox

import PaperLib.Dynamics.Birkhoff.BochnerErgodic
import PaperLib.Statistics.Asymptotic.UniformSLLN
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Dynamics.BirkhoffSum.Basic
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Bases

/-!
# Single-Trajectory Ergodic PAC Learning of World Models

Formalization of the single-trajectory (`N = 1, T → ∞`) ergodic learning counterpart of Theorems 4
and 5 (`Content/Theoretical_Foundations.tex`, line 250; `Content/Appendix/A_1.tex`, line 47) of
Ross et al., *When do World Models Successfully Learn Dynamical Systems?* (`arXiv:2507.04898`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `stepLossG`, `stepLossRecon`, `ergEmpLossG`, `ergEmpLossRecon`, `ergPopLossG`,
  `ergPopLossRecon`, `ergEmpLossG_eq_single_trajectory`, `ergEmpLossRecon_eq_single_trajectory`:
  single-step trajectory losses, `N = 1` Birkhoff empirical risks, and invariant population risks.
* `continuous_ergPopLossG_param`, `continuous_ergPopLossRecon_param`,
  `ae_uniform_tendsto_ergEmpLossG`, `ae_tendsto_sSup_ergEmpLossG`,
  `ae_uniform_tendsto_ergEmpLossRecon`, `ae_tendsto_sSup_ergEmpLossRecon`:
  uniform Birkhoff ergodic convergence on compact neural-network parameter cubes `paramCube`.
* `IsSingleTrajERMOn`, `pac_single_trajectory_ergodic_g`, `pac_single_trajectory_ergodic_recon`,
  `autoregOperatorRisk`, `autoreg_pac_single_trajectory_ergodic`: single-trajectory (`N = 1, T → ∞`)
  PAC learning of `g`, `G`, and the autoregressive time-`Δ` flow `S_Δ`.
* `witness_circleRot_single_trajectory_autoreg_pac`: non-vacuity witness via irrational circle
  rotation in `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence & errata

* `Content/Theoretical_Foundations.tex` (line 250) and `Content/Appendix/A_1.tex` (line 47):
  replaces the i.i.d. multi-trajectory limit `N → ∞` by the single-trajectory large-time limit
  `T → ∞` via Birkhoff's pointwise ergodic theorem when `μ` is an invariant ergodic probability
  measure of `timeStepFlow f hf Δ`. Source discrepancies: none.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2507_04898

/-! ### 1. Single-trajectory Birkhoff empirical risks and population risks -/

section Risks

variable {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  {L : ℝ≥0} (hf : LipschitzWith L f) (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))

/-- Single-step one-step-ahead latent prediction squared error along the trajectory from `x`. -/
@[expose] def stepLossG (k : ℕ) (Δ : ℝ)
    (η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖η_g (measurementSeq f hf h k Δ ((k : ℝ) * Δ) x) -
    tokenizedOutput f hf h (((k + 1 : ℕ) : ℝ) * Δ) x‖ ^ 2

theorem stepLossG_def (k : ℕ) (Δ : ℝ)
    (η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    stepLossG f hf h k Δ η_g x = ‖η_g (measurementSeq f hf h k Δ ((k : ℝ) * Δ) x) -
      tokenizedOutput f hf h (((k + 1 : ℕ) : ℝ) * Δ) x‖ ^ 2 := rfl

@[simp] theorem stepLossG_apply (k : ℕ) (Δ : ℝ)
    (η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    stepLossG f hf h k Δ η_g x = ‖η_g (measurementSeq f hf h k Δ ((k : ℝ) * Δ) x) -
      tokenizedOutput f hf h (((k + 1 : ℕ) : ℝ) * Δ) x‖ ^ 2 := rfl

/-- Single-step full-state reconstruction squared error along the trajectory from `x`. -/
@[expose] def stepLossRecon (k : ℕ) (Δ : ℝ)
    (η_G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖η_G (measurementSeq f hf h k Δ ((k : ℝ) * Δ) x) - flow f hf ((k : ℝ) * Δ) x‖ ^ 2

theorem stepLossRecon_def (k : ℕ) (Δ : ℝ)
    (η_G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    stepLossRecon f hf h k Δ η_G x =
      ‖η_G (measurementSeq f hf h k Δ ((k : ℝ) * Δ) x) - flow f hf ((k : ℝ) * Δ) x‖ ^ 2 := rfl

@[simp] theorem stepLossRecon_apply (k : ℕ) (Δ : ℝ)
    (η_G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    stepLossRecon f hf h k Δ η_G x =
      ‖η_G (measurementSeq f hf h k Δ ((k : ℝ) * Δ) x) - flow f hf ((k : ℝ) * Δ) x‖ ^ 2 := rfl

/-- Single-trajectory (`N = 1`) Birkhoff empirical risk for `η_g` over `T_steps` steps. -/
@[expose] def ergEmpLossG (k : ℕ) (Δ : ℝ)
    (η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    (T_steps : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  birkhoffAverage ℝ (timeStepFlow f hf Δ) (stepLossG f hf h k Δ η_g) T_steps x₀

theorem ergEmpLossG_def (k : ℕ) (Δ : ℝ)
    (η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    (T_steps : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ergEmpLossG f hf h k Δ η_g T_steps x₀ =
      birkhoffAverage ℝ (timeStepFlow f hf Δ) (stepLossG f hf h k Δ η_g) T_steps x₀ := rfl

/-- Single-trajectory (`N = 1`) Birkhoff empirical risk for `η_G` over `T_steps` steps. -/
@[expose] def ergEmpLossRecon (k : ℕ) (Δ : ℝ)
    (η_G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n))
    (T_steps : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  birkhoffAverage ℝ (timeStepFlow f hf Δ) (stepLossRecon f hf h k Δ η_G) T_steps x₀

theorem ergEmpLossRecon_def (k : ℕ) (Δ : ℝ)
    (η_G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n))
    (T_steps : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ergEmpLossRecon f hf h k Δ η_G T_steps x₀ =
      birkhoffAverage ℝ (timeStepFlow f hf Δ) (stepLossRecon f hf h k Δ η_G) T_steps x₀ := rfl

/-- Invariant-measure population risk for `η_g`. -/
@[expose] def ergPopLossG (μ : Measure (EuclideanSpace ℝ (Fin n))) (k : ℕ) (Δ : ℝ)
    (η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ x, stepLossG f hf h k Δ η_g x ∂μ

theorem ergPopLossG_def (μ : Measure (EuclideanSpace ℝ (Fin n))) (k : ℕ) (Δ : ℝ)
    (η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)) :
    ergPopLossG f hf h μ k Δ η_g = ∫ x, stepLossG f hf h k Δ η_g x ∂μ := rfl

/-- Invariant-measure population risk for `η_G`. -/
@[expose] def ergPopLossRecon (μ : Measure (EuclideanSpace ℝ (Fin n))) (k : ℕ) (Δ : ℝ)
    (η_G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x, stepLossRecon f hf h k Δ η_G x ∂μ

theorem ergPopLossRecon_def (μ : Measure (EuclideanSpace ℝ (Fin n))) (k : ℕ) (Δ : ℝ)
    (η_G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n)) :
    ergPopLossRecon f hf h μ k Δ η_G = ∫ x, stepLossRecon f hf h k Δ η_G x ∂μ := rfl

private lemma measurementSeq_k_iterate_timeStepFlow (k l : ℕ) (Δ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    measurementSeq f hf h k Δ ((k : ℝ) * Δ) ((timeStepFlow f hf Δ)^[l] x₀) =
      measurementSeq f hf h k Δ (((k + l : ℕ) : ℝ) * Δ) x₀ := by
  rw [iterate_timeStepFlow]; funext j
  rw [measurementSeq_apply, measurementSeq_apply, ← tokenizedOutput_add]; congr 1; push_cast; ring

/-- `ergEmpLossG` averages `‖η_g(y_seq((k+l)Δ; x₀)) - y((k+l+1)Δ; x₀)‖^2` along the single
trajectory `x₀` for `l = 0, ..., T_steps - 1`. -/
theorem ergEmpLossG_eq_single_trajectory (k : ℕ) (Δ : ℝ)
    (η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    (T_steps : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ergEmpLossG f hf h k Δ η_g T_steps x₀ =
      (T_steps : ℝ)⁻¹ * ∑ l ∈ Finset.range T_steps,
        ‖η_g (measurementSeq f hf h k Δ (((k + l : ℕ) : ℝ) * Δ) x₀) -
          tokenizedOutput f hf h (((k + l + 1 : ℕ) : ℝ) * Δ) x₀‖ ^ 2 := by
  rw [ergEmpLossG_def, birkhoffAverage, birkhoffSum, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [stepLossG_apply, measurementSeq_k_iterate_timeStepFlow, iterate_timeStepFlow,
    ← tokenizedOutput_add]; congr 4; push_cast; ring

/-- `ergEmpLossRecon` averages `‖η_G(y_seq((k+l)Δ; x₀)) - x((k+l)Δ; x₀)‖^2` along the single
trajectory `x₀`. -/
theorem ergEmpLossRecon_eq_single_trajectory (k : ℕ) (Δ : ℝ)
    (η_G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n))
    (T_steps : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ergEmpLossRecon f hf h k Δ η_G T_steps x₀ =
      (T_steps : ℝ)⁻¹ * ∑ l ∈ Finset.range T_steps,
        ‖η_G (measurementSeq f hf h k Δ (((k + l : ℕ) : ℝ) * Δ) x₀) -
          flow f hf (((k + l : ℕ) : ℝ) * Δ) x₀‖ ^ 2 := by
  rw [ergEmpLossRecon_def, birkhoffAverage, birkhoffSum, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [stepLossRecon_apply, measurementSeq_k_iterate_timeStepFlow, iterate_timeStepFlow,
    ← flow_add]
  congr 4; push_cast; ring

end Risks

/-! ### 2. Generic operator-loss regularity, uniform Birkhoff, and single-trajectory PAC -/

section GenericOperatorPAC

private def stepLossOp {n m dOut : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {L : ℝ≥0} (hf : LipschitzWith L f) (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k : ℕ) (Δ : ℝ) (target : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin dOut))
    (η : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin dOut))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖η (measurementSeq f hf h k Δ ((k : ℝ) * Δ) x) - target x‖ ^ 2

private def ergEmpLossOp {n m dOut : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {L : ℝ≥0} (hf : LipschitzWith L f) (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k : ℕ) (Δ : ℝ) (target : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin dOut))
    (η : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin dOut))
    (T_steps : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  birkhoffAverage ℝ (timeStepFlow f hf Δ) (stepLossOp f hf h k Δ target η) T_steps x₀

private def ergPopLossOp {n m dOut : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {L : ℝ≥0} (hf : LipschitzWith L f) (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (k : ℕ) (Δ : ℝ)
    (target : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin dOut))
    (η : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin dOut)) : ℝ :=
  ∫ x, stepLossOp f hf h k Δ target η x ∂μ

private lemma ae_mem_of_measure_eq_one {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {X : Set E} (hXm : MeasurableSet X) (hμX : μ X = 1) :
    ∀ᵐ x ∂μ, x ∈ X := by
  rw [ae_iff]; change μ Xᶜ = 0; rw [prob_compl_eq_zero_iff hXm]; exact hμX

private lemma measureReal_compl_eq_one_sub {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {S : Set E} (hSm : MeasurableSet S) :
    μ.real Sᶜ = 1 - μ.real S := by
  have h := measureReal_add_measureReal_compl (μ := μ) hSm
  simp only [Measure.real, measure_univ, ENNReal.toReal_one] at h ⊢; linarith

private lemma measurable_indicator_of_continuousOn {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hXm : MeasurableSet X)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContinuousOn φ X) :
    Measurable (X.indicator φ) := by
  have heq : X.indicator φ = Function.extend (Subtype.val : X → _) (fun y : X ↦ φ y.1)
      (fun _ ↦ 0) := by
    funext x; by_cases hx : x ∈ X
    · rw [Set.indicator_of_mem hx, Subtype.val_injective.extend_apply _ _ ⟨x, hx⟩]
    · rw [Set.indicator_of_notMem hx, Function.extend_apply']
      rintro ⟨⟨y, hy⟩, rfl⟩; exact hx hy
  rw [heq]; exact (MeasurableEmbedding.subtype_coe hXm).measurable_extend
    hφ.domRestrict.measurable measurable_const

private lemma integrable_of_continuousOn_closed {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    {X : Set (EuclideanSpace ℝ (Fin n))} (hXc : IsCompact X) (hμX : μ X = 1)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContinuousOn φ X) {C : ℝ}
    (hbdd : ∀ x ∈ X, ‖φ x‖ ≤ C) : Integrable φ μ := by
  have hXm : MeasurableSet X := hXc.isClosed.measurableSet
  refine (Integrable.of_bound (measurable_indicator_of_continuousOn hXm hφ).aestronglyMeasurable
    (max C 0) (Eventually.of_forall fun x ↦ ?_)).congr ?_
  · by_cases hx : x ∈ X
    · simp only [Set.indicator_of_mem hx]; exact (hbdd x hx).trans (le_max_left C 0)
    · simp [Set.indicator_of_notMem hx]
  · filter_upwards [ae_mem_of_measure_eq_one hXm hμX] with x hx; exact Set.indicator_of_mem hx φ

private lemma exists_norm_bound_on_compact {α β : Type*} [TopologicalSpace α]
    [SeminormedAddCommGroup β] {X : Set α} (hX : IsCompact X) {φ : α → β}
    (hφ : ContinuousOn φ X) : ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ X, ‖φ x‖ ≤ R := by
  obtain ⟨R, hR⟩ := (hX.image_of_continuousOn hφ).isBounded.exists_norm_le
  exact ⟨max R 0, le_max_right R 0, fun x hx ↦ (hR (φ x) ⟨x, hx, rfl⟩).trans (le_max_left R 0)⟩

variable {n m : ℕ}
  {X : Set (EuclideanSpace ℝ (Fin n))} {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  [hX : IsCompactSmoothDomain X ν] {L : ℝ≥0}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : LipschitzWith L f)
  (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0)
  {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hh : ContinuousOn h X)

include hX htan hh in
private lemma integrable_stepLossOp {dOut W : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    {target : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin dOut)}
    (htarg : ContinuousOn target X)
    (k : ℕ) (Δ : ℝ) (θ : VecParamVec (k * m) dOut W) :
    Integrable (stepLossOp f hf h k Δ target (evalParamSeqTanh θ)) μ := by
  have hcont : ContinuousOn (stepLossOp f hf h k Δ target (evalParamSeqTanh θ)) X :=
    (((continuous_evalParamSeqTanh_state θ).comp_continuousOn
      (continuousOn_measurementSeq hf htan hh k Δ ((k : ℝ) * Δ))).sub htarg).norm.pow 2
  obtain ⟨C, _, hC⟩ := exists_norm_bound_on_compact hX.isCompact hcont
  exact integrable_of_continuousOn_closed hX.isCompact hμX hcont hC

include hX htan hh in
private lemma exists_param_lipschitz_ergEmpLossOp {dOut W : ℕ}
    {target : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin dOut)}
    (htarg : ContinuousOn target X)
    (k : ℕ) (Δ : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ Lop : ℝ, 0 ≤ Lop ∧ ∀ (T_steps : ℕ) {x₀ : EuclideanSpace ℝ (Fin n)} (_ : x₀ ∈ X)
      {θ₁ θ₂ : VecParamVec (k * m) dOut W},
      θ₁ ∈ paramCube (k * m) dOut W M → θ₂ ∈ paramCube (k * m) dOut W M →
      |ergEmpLossOp f hf h k Δ target (evalParamSeqTanh θ₁) T_steps x₀ -
        ergEmpLossOp f hf h k Δ target (evalParamSeqTanh θ₂) T_steps x₀| ≤ Lop * dist θ₁ θ₂ := by
  obtain ⟨Ry, hRy0, hRy⟩ := exists_norm_bound_on_compact hX.isCompact
    (continuousOn_measurementSeq hf htan hh k Δ ((k : ℝ) * Δ))
  obtain ⟨Bt, _, hBt⟩ := exists_norm_bound_on_compact hX.isCompact htarg
  let Lop := paramLipschitzConst k m dOut W M Ry * (2 * (√(dOut : ℝ) * ((W : ℝ) * M)) + 2 * Bt)
  have hLop0 : 0 ≤ Lop := by have := paramLipschitzConst_nonneg k m dOut W hM hRy0; positivity
  refine ⟨Lop, hLop0, fun T_steps {x₀} hx₀ {θ₁ θ₂} hθ₁ hθ₂ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos T_steps with rfl | hn
  · simpa [ergEmpLossOp, birkhoffAverage] using mul_nonneg hLop0 dist_nonneg
  · rw [ergEmpLossOp, ergEmpLossOp, birkhoffAverage, birkhoffAverage, smul_eq_mul, smul_eq_mul,
      ← mul_sub, abs_mul, abs_of_nonneg (by positivity), birkhoffSum, birkhoffSum,
      ← Finset.sum_sub_distrib]
    calc (T_steps : ℝ)⁻¹ * |∑ l ∈ Finset.range T_steps, _|
        ≤ (T_steps : ℝ)⁻¹ * ∑ l ∈ Finset.range T_steps,
            |stepLossOp f hf h k Δ target (evalParamSeqTanh θ₁) ((timeStepFlow f hf Δ)^[l] x₀) -
              stepLossOp f hf h k Δ target (evalParamSeqTanh θ₂)
                ((timeStepFlow f hf Δ)^[l] x₀)| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (T_steps : ℝ)⁻¹ * ∑ _l ∈ Finset.range T_steps, (Lop * dist θ₁ θ₂) := by
          gcongr with l _
          set x_l := (timeStepFlow f hf Δ)^[l] x₀
          have hxl : x_l ∈ X := by
            dsimp only [x_l]; rw [iterate_timeStepFlow]; exact flow_mem_of_tangential hf htan hx₀ _
          set y_l := measurementSeq f hf h k Δ ((k : ℝ) * Δ) x_l
          set u := evalParamSeqTanh θ₁ y_l; set v := evalParamSeqTanh θ₂ y_l; set z := target x_l
          rw [stepLossOp, stepLossOp,
            show ‖u - z‖ ^ 2 - ‖v - z‖ ^ 2 = (‖u - z‖ - ‖v - z‖) * (‖u - z‖ + ‖v - z‖) by ring,
            abs_mul]
          have h1 : |‖u - z‖ - ‖v - z‖| ≤ paramLipschitzConst k m dOut W M Ry * dist θ₁ θ₂ := by
            have htri : |‖u - z‖ - ‖v - z‖| ≤ ‖(u - z) - (v - z)‖ := abs_norm_sub_norm_le _ _
            rw [show (u - z) - (v - z) = u - v by abel] at htri
            exact htri.trans (norm_evalParamSeqTanh_sub_le_param hM hRy0 hθ₁ hθ₂ (hRy _ hxl))
          have h2 : |‖u - z‖ + ‖v - z‖| ≤ 2 * (√(dOut : ℝ) * ((W : ℝ) * M)) + 2 * Bt := by
            rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
            linarith [norm_sub_le u z, norm_sub_le v z,
              norm_evalParamSeqTanh_le hM hθ₁ y_l, norm_evalParamSeqTanh_le hM hθ₂ y_l, hBt _ hxl]
          exact (mul_le_mul h1 h2 (abs_nonneg _)
            (mul_nonneg (paramLipschitzConst_nonneg k m dOut W hM hRy0) dist_nonneg)).trans_eq
            (by dsimp only [Lop]; ring)
      _ = Lop * dist θ₁ θ₂ := by simp [(Nat.cast_pos.mpr hn).ne']

include hX htan hh in
private lemma continuous_ergPopLossOp_param {dOut W : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    {target : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin dOut)}
    (htarg : ContinuousOn target X)
    (k : ℕ) (Δ : ℝ) :
    Continuous (fun θ : VecParamVec (k * m) dOut W ↦
      ergPopLossOp f hf h μ k Δ target (evalParamSeqTanh θ)) := by
  rw [continuous_iff_continuousAt]; intro θ₀
  let M : ℝ := ‖θ₀‖ + 1
  obtain ⟨Lop, _, hLip⟩ := exists_param_lipschitz_ergEmpLossOp hf htan hh htarg k Δ
    (by positivity : 0 ≤ M)
  have hball : ∀ θ ∈ Metric.ball θ₀ 1, θ ∈ paramCube (k * m) dOut W M := fun θ hθ ↦ by
    rw [mem_paramCube_iff]; intro r
    have hnorm : ‖θ‖ ≤ M := by
      have := norm_sub_norm_le θ θ₀
      rw [← dist_eq_norm] at this; linarith [Metric.mem_ball.mp hθ]
    have hr : |θ r| ≤ ‖θ‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm θ r
    exact hr.trans hnorm
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.ball_mem_nhds θ₀ zero_lt_one,
    Metric.ball_mem_nhds θ₀ (div_pos hε (by positivity : (0 : ℝ) < Lop + 1))] with θ hθ1 hθ2
  rw [Real.dist_eq]
  have hpop_lip : |ergPopLossOp f hf h μ k Δ target (evalParamSeqTanh θ) -
      ergPopLossOp f hf h μ k Δ target (evalParamSeqTanh θ₀)| ≤ Lop * dist θ θ₀ := by
    rw [ergPopLossOp, ergPopLossOp,
      ← integral_sub (integrable_stepLossOp hf htan hh hμX htarg k Δ θ)
        (integrable_stepLossOp hf htan hh hμX htarg k Δ θ₀)]
    calc |∫ x, _ ∂μ| ≤ ∫ x, |stepLossOp f hf h k Δ target (evalParamSeqTanh θ) x -
              stepLossOp f hf h k Δ target (evalParamSeqTanh θ₀) x| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _, Lop * dist θ θ₀ ∂μ := by
          refine integral_mono_ae ((integrable_stepLossOp hf htan hh hμX htarg k Δ θ).sub
            (integrable_stepLossOp hf htan hh hμX htarg k Δ θ₀)).abs (integrable_const _) ?_
          filter_upwards [ae_mem_of_measure_eq_one hX.isClosed.measurableSet hμX] with x hx
          simpa [ergEmpLossOp, birkhoffAverage_one] using
            hLip 1 hx (hball θ hθ1) (hball θ₀ (Metric.mem_ball_self zero_lt_one))
      _ = Lop * dist θ θ₀ := by simp
  have hlt : dist θ θ₀ < ε / (Lop + 1) := Metric.mem_ball.mp hθ2
  calc |ergPopLossOp f hf h μ k Δ target (evalParamSeqTanh θ) -
          ergPopLossOp f hf h μ k Δ target (evalParamSeqTanh θ₀)|
      ≤ Lop * dist θ θ₀ := hpop_lip
    _ ≤ (Lop + 1) * dist θ θ₀ := by gcongr; linarith
    _ < (Lop + 1) * (ε / (Lop + 1)) := mul_lt_mul_of_pos_left hlt (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

include hX htan hh in
private lemma ae_uniform_tendsto_ergEmpLossOp {dOut W : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    {target : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin dOut)}
    (htarg : ContinuousOn target X)
    {k : ℕ} {Δ : ℝ} (herg : Ergodic (timeStepFlow f hf Δ) μ) {M : ℝ} (hM : 0 ≤ M) :
    ∀ᵐ x₀ ∂μ, ∀ ε > 0, ∀ᶠ T_steps in atTop,
      ∀ θ ∈ paramCube (k * m) dOut W M,
        |ergEmpLossOp f hf h k Δ target (evalParamSeqTanh θ) T_steps x₀ -
          ergPopLossOp f hf h μ k Δ target (evalParamSeqTanh θ)| < ε := by
  let Θ := paramCube (k * m) dOut W M
  obtain ⟨D, hD_count, hD_sub, hD_dense⟩ := TopologicalSpace.exists_countable_dense_subset Θ
  obtain ⟨Lop, _, hLip⟩ := exists_param_lipschitz_ergEmpLossOp hf htan hh htarg k Δ hM
  have hae_D : ∀ᵐ x₀ ∂μ, ∀ θ ∈ D,
      Tendsto (fun T_steps ↦ ergEmpLossOp f hf h k Δ target (evalParamSeqTanh θ) T_steps x₀)
        atTop (𝓝 (ergPopLossOp f hf h μ k Δ target (evalParamSeqTanh θ))) := by
    rw [ae_ball_iff hD_count]; intro θ _
    exact herg.ae_tendsto_bochner_birkhoffAverage_integral
      (integrable_stepLossOp hf htan hh hμX htarg k Δ θ)
  filter_upwards [ae_mem_of_measure_eq_one hX.isClosed.measurableSet hμX, hae_D] with x₀ hx₀ hpt
  exact ProbabilityTheory.uniform_tendsto_of_lipschitz_of_dense_of_isCompact
    (isCompact_paramCube (k * m) dOut W M)
    (continuous_ergPopLossOp_param hf htan hh hμX htarg k Δ).continuousOn
    hD_sub hD_dense (fun T_steps p₁ hp₁ p₂ hp₂ ↦ hLip T_steps hx₀ hp₁ hp₂)
    ⟨Lop, Eventually.of_forall fun _ ↦ le_rfl⟩ hpt

include hX htan hh in
private lemma ae_tendsto_sSup_ergEmpLossOp {dOut W : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    {target : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin dOut)}
    (htarg : ContinuousOn target X)
    {k : ℕ} {Δ : ℝ} (herg : Ergodic (timeStepFlow f hf Δ) μ) {M : ℝ} (hM : 0 ≤ M) :
    ∀ᵐ x₀ ∂μ, Tendsto (fun T_steps ↦ sSup
      { |ergEmpLossOp f hf h k Δ target (evalParamSeqTanh θ) T_steps x₀ -
          ergPopLossOp f hf h μ k Δ target (evalParamSeqTanh θ)| |
        θ ∈ paramCube (k * m) dOut W M }) atTop (𝓝 0) := by
  obtain ⟨θ₀, hθ₀⟩ := nonempty_paramCube (dIn := k * m) (dOut := dOut) (W := W) hM
  filter_upwards [ae_uniform_tendsto_ergEmpLossOp hf htan hh hμX htarg herg hM] with x₀ hunif
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hunif (ε / 2) (by positivity))
  refine ⟨T₀, fun T_steps hT ↦ ?_⟩
  let S := { |ergEmpLossOp f hf h k Δ target (evalParamSeqTanh θ) T_steps x₀ -
      ergPopLossOp f hf h μ k Δ target (evalParamSeqTanh θ)| | θ ∈ paramCube (k * m) dOut W M }
  have hS_bdd : BddAbove S := ⟨ε / 2, by rintro _ ⟨θ, hθ, rfl⟩; exact (hT₀ T_steps hT θ hθ).le⟩
  have hnonneg : 0 ≤ sSup S := (abs_nonneg _).trans (le_csSup hS_bdd ⟨θ₀, hθ₀, rfl⟩)
  have hle : sSup S ≤ ε / 2 :=
    csSup_le ⟨_, ⟨θ₀, hθ₀, rfl⟩⟩ (by rintro _ ⟨θ, hθ, rfl⟩; exact (hT₀ T_steps hT θ hθ).le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]; linarith

include hX htan hh in
/-- Continuity of `θ ↦ ergPopLossG μ ... (evalParamSeqTanh θ)` across all parameter vectors. -/
theorem continuous_ergPopLossG_param {W : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    (k : ℕ) (Δ : ℝ) :
    Continuous (fun θ : VecParamVec (k * m) m W ↦
      ergPopLossG f hf h μ k Δ (evalParamSeqTanh θ)) :=
  continuous_ergPopLossOp_param hf htan hh hμX
    (continuousOn_tokenizedOutput hf htan hh (((k + 1 : ℕ) : ℝ) * Δ)) k Δ

include hX htan hh in
/-- Continuity of `θ ↦ ergPopLossRecon μ ... (evalParamSeqTanh θ)` across all parameter vectors. -/
theorem continuous_ergPopLossRecon_param {W : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    (k : ℕ) (Δ : ℝ) :
    Continuous (fun θ : VecParamVec (k * m) n W ↦
      ergPopLossRecon f hf h μ k Δ (evalParamSeqTanh θ)) :=
  continuous_ergPopLossOp_param hf htan hh hμX
    (continuous_flow_apply f hf ((k : ℝ) * Δ)).continuousOn k Δ

include hX htan hh in
/-- **Uniform Birkhoff Ergodic Theorem for `g` on `paramCube`**: for `μ`-almost every `x₀`,
`ergEmpLossG` converges uniformly over `θ ∈ paramCube (k * m) m W M` to `ergPopLossG`. -/
theorem ae_uniform_tendsto_ergEmpLossG {W : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    {k : ℕ} {Δ : ℝ} (herg : Ergodic (timeStepFlow f hf Δ) μ) {M : ℝ} (hM : 0 ≤ M) :
    ∀ᵐ x₀ ∂μ, ∀ ε > 0, ∀ᶠ T_steps in atTop,
      ∀ θ ∈ paramCube (k * m) m W M,
        |ergEmpLossG f hf h k Δ (evalParamSeqTanh θ) T_steps x₀ -
          ergPopLossG f hf h μ k Δ (evalParamSeqTanh θ)| < ε :=
  ae_uniform_tendsto_ergEmpLossOp hf htan hh hμX
    (continuousOn_tokenizedOutput hf htan hh (((k + 1 : ℕ) : ℝ) * Δ)) herg hM

include hX htan hh in
/-- Supremum-norm formulation of `ae_uniform_tendsto_ergEmpLossG`. -/
theorem ae_tendsto_sSup_ergEmpLossG {W : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    {k : ℕ} {Δ : ℝ} (herg : Ergodic (timeStepFlow f hf Δ) μ) {M : ℝ} (hM : 0 ≤ M) :
    ∀ᵐ x₀ ∂μ, Tendsto (fun T_steps ↦ sSup
      { |ergEmpLossG f hf h k Δ (evalParamSeqTanh θ) T_steps x₀ -
          ergPopLossG f hf h μ k Δ (evalParamSeqTanh θ)| |
        θ ∈ paramCube (k * m) m W M }) atTop (𝓝 0) :=
  ae_tendsto_sSup_ergEmpLossOp hf htan hh hμX
    (continuousOn_tokenizedOutput hf htan hh (((k + 1 : ℕ) : ℝ) * Δ)) herg hM

include hX htan hh in
/-- **Uniform Birkhoff Ergodic Theorem for `G` on `paramCube`**: for `μ`-almost every `x₀`,
`ergEmpLossRecon` converges uniformly over `θ ∈ paramCube (k * m) n W M` to `ergPopLossRecon`. -/
theorem ae_uniform_tendsto_ergEmpLossRecon {W : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    {k : ℕ} {Δ : ℝ} (herg : Ergodic (timeStepFlow f hf Δ) μ) {M : ℝ} (hM : 0 ≤ M) :
    ∀ᵐ x₀ ∂μ, ∀ ε > 0, ∀ᶠ T_steps in atTop,
      ∀ θ ∈ paramCube (k * m) n W M,
        |ergEmpLossRecon f hf h k Δ (evalParamSeqTanh θ) T_steps x₀ -
          ergPopLossRecon f hf h μ k Δ (evalParamSeqTanh θ)| < ε :=
  ae_uniform_tendsto_ergEmpLossOp hf htan hh hμX
    (continuous_flow_apply f hf ((k : ℝ) * Δ)).continuousOn herg hM

include hX htan hh in
/-- Supremum-norm formulation of `ae_uniform_tendsto_ergEmpLossRecon`. -/
theorem ae_tendsto_sSup_ergEmpLossRecon {W : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    {k : ℕ} {Δ : ℝ} (herg : Ergodic (timeStepFlow f hf Δ) μ) {M : ℝ} (hM : 0 ≤ M) :
    ∀ᵐ x₀ ∂μ, Tendsto (fun T_steps ↦ sSup
      { |ergEmpLossRecon f hf h k Δ (evalParamSeqTanh θ) T_steps x₀ -
          ergPopLossRecon f hf h μ k Δ (evalParamSeqTanh θ)| |
        θ ∈ paramCube (k * m) n W M }) atTop (𝓝 0) :=
  ae_tendsto_sSup_ergEmpLossOp hf htan hh hμX
    (continuous_flow_apply f hf ((k : ℝ) * Δ)).continuousOn herg hM

/-- Empirical risk minimizer predicate on a parameter set `Θ`. -/
@[expose] def IsSingleTrajERMOn {P : Type*} (Θ : Set P) (L_emp : P → ℝ) (θHat : P) : Prop :=
  θHat ∈ Θ ∧ ∀ θ ∈ Θ, L_emp θHat ≤ L_emp θ

theorem isSingleTrajERMOn_def {P : Type*} (Θ : Set P) (L_emp : P → ℝ) (θHat : P) :
    IsSingleTrajERMOn Θ L_emp θHat = (θHat ∈ Θ ∧ ∀ θ ∈ Θ, L_emp θHat ≤ L_emp θ) := rfl

theorem isSingleTrajERMOn_iff {P : Type*} {Θ : Set P} {L_emp : P → ℝ} {θHat : P} :
    IsSingleTrajERMOn Θ L_emp θHat ↔ θHat ∈ Θ ∧ ∀ θ ∈ Θ, L_emp θHat ≤ L_emp θ := Iff.rfl

include hX htan hh in
private lemma pac_single_trajectory_ergodic_op {dOut : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    {target : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin dOut)}
    (htarg : ContinuousOn target X)
    (k : ℕ) {Δ : ℝ} (herg : Ergodic (timeStepFlow f hf Δ) μ)
    {F : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin dOut)}
    (hF_cont : ContinuousOn F (trajHistoryMap f hf h k Δ '' X))
    (hF_eq : ∀ x ∈ X, F (measurementSeq f hf h k Δ ((k : ℝ) * Δ) x) = target x)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (W : ℕ) (M : ℝ) (T₀ : ℕ), 0 ≤ M ∧
      ∀ T_steps ≥ T₀,
        ∀ θHat : EuclideanSpace ℝ (Fin n) → VecParamVec (k * m) dOut W,
          Measurable θHat →
          (∀ x₀ ∈ X, IsSingleTrajERMOn (paramCube (k * m) dOut W M)
            (fun θ ↦ ergEmpLossOp f hf h k Δ target (evalParamSeqTanh θ) T_steps x₀) (θHat x₀)) →
          1 - δ ≤ μ.real {x₀ | ergPopLossOp f hf h μ k Δ target
            (evalParamSeqTanh (θHat x₀)) ≤ ε} := by
  obtain ⟨W, M, θStar, hM, hθStar_mem, hθStar_approx⟩ :=
    exists_evalParamSeqTanh_approx_continuousOn
      (isCompact_trajHistoryMap_image hf htan hh k Δ) hF_cont
      (Real.sqrt_pos.mpr (by positivity : 0 < ε / 2))
  let Θ := paramCube (k * m) dOut W M
  have hpop_star : ergPopLossOp f hf h μ k Δ target (evalParamSeqTanh θStar) ≤ ε / 2 := by
    rw [ergPopLossOp]
    calc ∫ x, stepLossOp f hf h k Δ target (evalParamSeqTanh θStar) x ∂μ ≤ ∫ _, ε / 2 ∂μ := by
          refine integral_mono_ae (integrable_stepLossOp hf htan hh hμX htarg k Δ θStar)
            (integrable_const _) ?_
          filter_upwards [ae_mem_of_measure_eq_one hX.isClosed.measurableSet hμX] with x hx
          rw [stepLossOp, ← hF_eq x hx]
          have hlt := hθStar_approx _
            (measurementSeq_mem_trajHistoryMap_image hf htan h k Δ ((k : ℝ) * Δ) hx)
          calc ‖evalParamSeqTanh θStar (measurementSeq f hf h k Δ ((k : ℝ) * Δ) x) -
                  F (measurementSeq f hf h k Δ ((k : ℝ) * Δ) x)‖ ^ 2
              ≤ (√(ε / 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
            _ = ε / 2 := Real.sq_sqrt (by positivity)
      _ = ε / 2 := by simp
  obtain ⟨Lop, _, hLip⟩ := exists_param_lipschitz_ergEmpLossOp hf htan hh htarg k Δ hM
  let gap : ℕ → EuclideanSpace ℝ (Fin n) → VecParamVec (k * m) dOut W → ℝ := fun T_steps x₀ θ ↦
    |ergEmpLossOp f hf h k Δ target (evalParamSeqTanh θ) T_steps x₀ -
      ergPopLossOp f hf h μ k Δ target (evalParamSeqTanh θ)|
  let supGap : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun T_steps x₀ ↦
    sSup { gap T_steps x₀ θ | θ ∈ Θ }
  have hgap_cont : ∀ T_steps, ∀ x₀ ∈ X, ContinuousOn (gap T_steps x₀) Θ := by
    intro T_steps x₀ hx₀
    have hemp : ContinuousOn
        (fun θ ↦ ergEmpLossOp f hf h k Δ target (evalParamSeqTanh θ) T_steps x₀) Θ := by
      rw [Metric.continuousOn_iff]; intro θ₁ _ η hη
      refine ⟨η / (Lop + 1), div_pos hη (by positivity), fun θ₂ hθ₂ hdist ↦ ?_⟩
      rw [Real.dist_eq]
      calc |ergEmpLossOp f hf h k Δ target (evalParamSeqTanh θ₂) T_steps x₀ -
              ergEmpLossOp f hf h k Δ target (evalParamSeqTanh θ₁) T_steps x₀|
          ≤ Lop * dist θ₂ θ₁ := hLip T_steps hx₀ hθ₂ ‹_›
        _ ≤ (Lop + 1) * dist θ₂ θ₁ := by gcongr; linarith
        _ < (Lop + 1) * (η / (Lop + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
        _ = η := mul_div_cancel₀ η (by positivity)
    exact (hemp.sub (continuous_ergPopLossOp_param hf htan hh hμX htarg k Δ).continuousOn).abs
  have hgap_meas : ∀ T_steps θ, Measurable (X.indicator fun x₀ ↦ gap T_steps x₀ θ) := by
    intro T_steps θ
    have hind := measurable_indicator_of_continuousOn hX.isClosed.measurableSet
      ((((continuous_evalParamSeqTanh_state θ).comp_continuousOn
        (continuousOn_measurementSeq hf htan hh k Δ ((k : ℝ) * Δ))).sub htarg).norm.pow 2)
    have hbirk : Measurable (fun x₀ ↦ birkhoffAverage ℝ (timeStepFlow f hf Δ)
        (X.indicator (stepLossOp f hf h k Δ target (evalParamSeqTanh θ))) T_steps x₀) := by
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
      exact measurable_const.mul (Finset.measurable_sum _ fun l _ ↦
        hind.comp ((continuous_timeStepFlow f hf Δ).iterate l).measurable)
    have heq : (X.indicator fun x₀ ↦ gap T_steps x₀ θ) =
        X.indicator fun x₀ ↦ |birkhoffAverage ℝ (timeStepFlow f hf Δ)
          (X.indicator (stepLossOp f hf h k Δ target (evalParamSeqTanh θ))) T_steps x₀ -
          ergPopLossOp f hf h μ k Δ target (evalParamSeqTanh θ)| := by
      funext x₀; by_cases hx₀ : x₀ ∈ X
      · simp only [Set.indicator_of_mem hx₀, gap, ergEmpLossOp, birkhoffAverage, birkhoffSum]
        congr 3; refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hxl : (timeStepFlow f hf Δ)^[l] x₀ ∈ X := by
          rw [iterate_timeStepFlow]; exact flow_mem_of_tangential hf htan hx₀ _
        rw [Set.indicator_of_mem hxl]
      · simp [Set.indicator_of_notMem hx₀]
    rw [heq]; exact ((hbirk.sub measurable_const).norm).indicator hX.isClosed.measurableSet
  obtain ⟨D, hD_count, hD_sub, hD_dense⟩ := TopologicalSpace.exists_countable_dense_subset Θ
  obtain ⟨θ₀, hθ₀⟩ := nonempty_paramCube (dIn := k * m) (dOut := dOut) (W := W) hM
  have hD_ne : D.Nonempty := by
    by_contra hDe; rw [Set.not_nonempty_iff_eq_empty] at hDe
    have := hD_dense hθ₀; simp [hDe] at this
  have : Countable D := hD_count.to_subtype
  have : Nonempty D := hD_ne.to_subtype
  have hmeas_supGap : ∀ T_steps, AEStronglyMeasurable (supGap T_steps) μ := by
    intro T_steps
    refine ((measurable_coe_nnreal_real.comp (Measurable.iSup fun d : D ↦
      (hgap_meas T_steps d.1).real_toNNReal)).indicator
        hX.isClosed.measurableSet).aestronglyMeasurable.congr ?_
    filter_upwards [ae_mem_of_measure_eq_one hX.isClosed.measurableSet hμX] with x₀ hx₀
    have hS_bdd : BddAbove { gap T_steps x₀ θ | θ ∈ Θ } :=
      ((isCompact_paramCube (k * m) dOut W M).image_of_continuousOn
        (hgap_cont T_steps x₀ hx₀)).bddAbove
    have hD_bdd : BddAbove
        (Set.range fun d : D ↦ (X.indicator (fun y ↦ gap T_steps y d.1) x₀).toNNReal) := by
      obtain ⟨B, hB⟩ := hS_bdd
      exact ⟨B.toNNReal, by
        rintro _ ⟨d, rfl⟩; dsimp only; rw [Set.indicator_of_mem hx₀]
        exact Real.toNNReal_mono (hB ⟨d.1, hD_sub d.2, rfl⟩)⟩
    have h0_le : 0 ≤ sSup { gap T_steps x₀ θ | θ ∈ Θ } :=
      (abs_nonneg _).trans (le_csSup hS_bdd ⟨θ₀, hθ₀, rfl⟩)
    rw [Set.indicator_of_mem hx₀]; dsimp only [Function.comp, supGap]
    rw [← Real.coe_toNNReal _ h0_le]; congr 1; apply le_antisymm
    · refine ciSup_le fun d ↦ ?_
      rw [Set.indicator_of_mem hx₀]
      exact Real.toNNReal_mono (le_csSup hS_bdd ⟨d.1, hD_sub d.2, rfl⟩)
    · refine Real.toNNReal_le_iff_le_coe.mpr (csSup_le ⟨gap T_steps x₀ θ₀, θ₀, hθ₀, rfl⟩ ?_)
      rintro _ ⟨θ, hθ, rfl⟩; by_contra hlt; push Not at hlt
      have hev := (hgap_cont T_steps x₀ hx₀ θ hθ).eventually (Ioi_mem_nhds hlt)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨r, hr, hball⟩ := hev
      obtain ⟨d, hdD, hdist⟩ := Metric.mem_closure_iff.mp (hD_dense hθ) r hr
      have hlt_d := hball (by simpa [dist_comm] using hdist) (hD_sub hdD)
      have hle_d : (X.indicator (fun y ↦ gap T_steps y (⟨d, hdD⟩ : D).1) x₀).toNNReal ≤
          ⨆ d' : D, (X.indicator (fun y ↦ gap T_steps y d'.1) x₀).toNNReal :=
        le_ciSup hD_bdd ⟨d, hdD⟩
      rw [Set.indicator_of_mem hx₀] at hle_d
      linarith [Real.toNNReal_le_iff_le_coe.mp hle_d]
  have hsup_nonneg : ∀ T_steps x₀, 0 ≤ supGap T_steps x₀ := fun T_steps x₀ ↦ by
    by_cases hbdd : BddAbove { gap T_steps x₀ θ | θ ∈ Θ }
    · exact (abs_nonneg _).trans (le_csSup hbdd ⟨θ₀, hθ₀, rfl⟩)
    · simp [supGap, Real.sSup_of_not_bddAbove hbdd]
  have htm : TendstoInMeasure μ supGap atTop (fun _ ↦ (0 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae hmeas_supGap
      (ae_tendsto_sSup_ergEmpLossOp hf htan hh hμX htarg herg hM)
  have hev_bad : ∀ᶠ T_steps in atTop, μ.real {x₀ | ε / 4 ≤ supGap T_steps x₀} ≤ δ := by
    have hlim := (tendstoInMeasure_iff_measureReal_norm.mp htm (ε / 4) (by positivity)).eventually
      (Iio_mem_nhds hδ)
    filter_upwards [hlim] with T_steps hT
    have heq_set : {x₀ | ε / 4 ≤ ‖supGap T_steps x₀ - 0‖} = {x₀ | ε / 4 ≤ supGap T_steps x₀} := by
      ext x₀; simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs,
        abs_of_nonneg (hsup_nonneg T_steps x₀)]
    rw [← heq_set]; exact hT.le
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev_bad
  refine ⟨W, M, T₀, hM, fun T_steps hT θHat hθHat_meas herm ↦ ?_⟩
  let G₀ := X ∩ {x₀ | ergPopLossOp f hf h μ k Δ target (evalParamSeqTanh (θHat x₀)) ≤ ε}
  have hG₀m : MeasurableSet G₀ := hX.isClosed.measurableSet.inter (measurableSet_le
    ((continuous_ergPopLossOp_param hf htan hh hμX htarg k Δ).measurable.comp hθHat_meas)
    measurable_const)
  have hG₀c_sub : G₀ᶜ ⊆ Xᶜ ∪ {x₀ | ε / 4 ≤ supGap T_steps x₀} := by
    intro x₀ hx₀; by_cases hxX : x₀ ∈ X
    · right; rw [Set.mem_ofPred_eq]; by_contra hlt; push Not at hlt
      have hS_bdd : BddAbove { gap T_steps x₀ θ | θ ∈ Θ } :=
        ((isCompact_paramCube (k * m) dOut W M).image_of_continuousOn
          (hgap_cont T_steps x₀ hxX)).bddAbove
      have hgap_all : ∀ θ ∈ Θ, gap T_steps x₀ θ < ε / 4 := fun θ hθ ↦
        (le_csSup hS_bdd ⟨θ, hθ, rfl⟩).trans_lt hlt
      have h1 : ergPopLossOp f hf h μ k Δ target (evalParamSeqTanh (θHat x₀)) -
          ergEmpLossOp f hf h k Δ target (evalParamSeqTanh (θHat x₀)) T_steps x₀ < ε / 4 := by
        have := hgap_all (θHat x₀) (herm x₀ hxX).1
        dsimp only [gap] at this; rw [abs_sub_comm] at this; exact (le_abs_self _).trans_lt this
      have h2 := (herm x₀ hxX).2 θStar hθStar_mem
      have h3 : ergEmpLossOp f hf h k Δ target (evalParamSeqTanh θStar) T_steps x₀ -
          ergPopLossOp f hf h μ k Δ target (evalParamSeqTanh θStar) < ε / 4 :=
        (le_abs_self _).trans_lt (hgap_all θStar hθStar_mem)
      exact hx₀ ⟨hxX, by simp only [Set.mem_ofPred_eq]; linarith⟩
    · exact Or.inl hxX
  have hXc0 : μ.real Xᶜ = 0 := by
    rw [measureReal_def, (prob_compl_eq_zero_iff hX.isClosed.measurableSet).mpr hμX,
      ENNReal.toReal_zero]
  have hG₀c_le : μ.real G₀ᶜ ≤ δ := by
    calc μ.real G₀ᶜ ≤ μ.real (Xᶜ ∪ {x₀ | ε / 4 ≤ supGap T_steps x₀}) := measureReal_mono hG₀c_sub
      _ ≤ μ.real Xᶜ + μ.real {x₀ | ε / 4 ≤ supGap T_steps x₀} := measureReal_union_le _ _
      _ ≤ 0 + δ := add_le_add hXc0.le (hT₀ T_steps hT)
      _ = δ := zero_add δ
  rw [measureReal_compl_eq_one_sub hG₀m] at hG₀c_le
  exact (by linarith : 1 - δ ≤ μ.real G₀).trans (measureReal_mono Set.inter_subset_right)

private lemma measurementSeq_k_eq_trajHistoryMap_timeStepFlow (k : ℕ) (Δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    measurementSeq f hf h k Δ ((k : ℝ) * Δ) x =
      trajHistoryMap f hf h k Δ (timeStepFlow f hf Δ x) := by
  rw [measurementSeq_eq_trajHistoryMap, timeStepFlow_def]; congr 2; ring

private lemma flow_k_eq_flow_pred_timeStepFlow {k : ℕ} (hk : 1 ≤ k) (Δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    flow f hf ((k : ℝ) * Δ) x = flow f hf (((k - 1 : ℕ) : ℝ) * Δ) (timeStepFlow f hf Δ x) := by
  rw [timeStepFlow_def, ← flow_add]; congr 1
  have hkcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  rw [hkcast]; ring

include hX htan hh in
/-- **Single-Trajectory (`N = 1, T → ∞`) PAC Learning of `g`**: given a continuous reconstruction
map `G` on `trajHistoryMap f hf h k Δ '' X` and an ergodic invariant probability measure `μ` of
`timeStepFlow f hf Δ`, any single-trajectory ERM estimator `θHat_g` achieves population risk `≤ ε`
with `μ`-probability `≥ 1 - δ` for all sufficiently long trajectories `T_steps ≥ T₀`. -/
theorem pac_single_trajectory_ergodic_g
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (herg : Ergodic (timeStepFlow f hf Δ) μ)
    {G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n)}
    (hG_cont : ContinuousOn G (trajHistoryMap f hf h k Δ '' X))
    (hG_recon : ∀ x ∈ X, G (trajHistoryMap f hf h k Δ x) = flow f hf (((k - 1 : ℕ) : ℝ) * Δ) x)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (W : ℕ) (M : ℝ) (T₀ : ℕ), 0 ≤ M ∧
      ∀ T_steps ≥ T₀,
        ∀ θHat : EuclideanSpace ℝ (Fin n) → VecParamVec (k * m) m W,
          Measurable θHat →
          (∀ x₀ ∈ X, IsSingleTrajERMOn (paramCube (k * m) m W M)
            (fun θ ↦ ergEmpLossG f hf h k Δ (evalParamSeqTanh θ) T_steps x₀) (θHat x₀)) →
          1 - δ ≤ μ.real {x₀ | ergPopLossG f hf h μ k Δ (evalParamSeqTanh (θHat x₀)) ≤ ε} := by
  let gMap : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m) :=
    fun y ↦ h (timeStepFlow f hf Δ (G y))
  have hgMap_cont : ContinuousOn gMap (trajHistoryMap f hf h k Δ '' X) := by
    refine hh.comp ((continuous_timeStepFlow f hf Δ).continuousOn.comp hG_cont
      (fun _ _ ↦ Set.mem_univ _)) ?_
    rintro _ ⟨x, hx, rfl⟩; dsimp only [Function.comp_apply]; rw [hG_recon x hx]
    exact timeStepFlow_mem_of_tangential hf htan (flow_mem_of_tangential hf htan hx _) Δ
  have hgMap_eq : ∀ x ∈ X, gMap (measurementSeq f hf h k Δ ((k : ℝ) * Δ) x) =
      tokenizedOutput f hf h (((k + 1 : ℕ) : ℝ) * Δ) x := fun x hx ↦ by
    dsimp only [gMap]
    rw [measurementSeq_k_eq_trajHistoryMap_timeStepFlow,
      hG_recon _ (timeStepFlow_mem_of_tangential hf htan hx Δ),
      ← flow_k_eq_flow_pred_timeStepFlow hf hk Δ x, timeStepFlow_def, ← flow_add,
      tokenizedOutput_def]; congr 2; push_cast; ring
  exact pac_single_trajectory_ergodic_op hf htan hh hμX
    (continuousOn_tokenizedOutput hf htan hh (((k + 1 : ℕ) : ℝ) * Δ)) k herg
    hgMap_cont hgMap_eq hε hδ

include hX htan hh in
/-- **Single-Trajectory (`N = 1, T → ∞`) PAC Learning of `G`**: given a continuous reconstruction
map `G` on `trajHistoryMap f hf h k Δ '' X` and an ergodic invariant probability measure `μ` of
`timeStepFlow f hf Δ`, any single-trajectory ERM estimator `θHat_G` achieves reconstruction
population risk `≤ ε` with `μ`-probability `≥ 1 - δ` for all `T_steps ≥ T₀`. -/
theorem pac_single_trajectory_ergodic_recon
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (herg : Ergodic (timeStepFlow f hf Δ) μ)
    {G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n)}
    (hG_cont : ContinuousOn G (trajHistoryMap f hf h k Δ '' X))
    (hG_recon : ∀ x ∈ X, G (trajHistoryMap f hf h k Δ x) = flow f hf (((k - 1 : ℕ) : ℝ) * Δ) x)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (W : ℕ) (M : ℝ) (T₀ : ℕ), 0 ≤ M ∧
      ∀ T_steps ≥ T₀,
        ∀ θHat : EuclideanSpace ℝ (Fin n) → VecParamVec (k * m) n W,
          Measurable θHat →
          (∀ x₀ ∈ X, IsSingleTrajERMOn (paramCube (k * m) n W M)
            (fun θ ↦ ergEmpLossRecon f hf h k Δ (evalParamSeqTanh θ) T_steps x₀) (θHat x₀)) →
          1 - δ ≤ μ.real {x₀ | ergPopLossRecon f hf h μ k Δ (evalParamSeqTanh (θHat x₀)) ≤ ε} := by
  have hG_eq : ∀ x ∈ X,
      G (measurementSeq f hf h k Δ ((k : ℝ) * Δ) x) = flow f hf ((k : ℝ) * Δ) x := fun x hx ↦ by
    rw [measurementSeq_k_eq_trajHistoryMap_timeStepFlow,
      hG_recon _ (timeStepFlow_mem_of_tangential hf htan hx Δ),
      ← flow_k_eq_flow_pred_timeStepFlow hf hk Δ x]
  exact pac_single_trajectory_ergodic_op hf htan hh hμX
    (continuous_flow_apply f hf ((k : ℝ) * Δ)).continuousOn k herg hG_cont hG_eq hε hδ

end GenericOperatorPAC

/-! ### 3. Single-trajectory autoregressive PAC learning of `S_Δ` -/

section AutoregressivePAC

/-- Autoregressive one-step state-propagation population risk `L_S(η_g, η_G)` under `μ`. -/
@[expose] def autoregOperatorRisk {n m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {L : ℝ≥0} (hf : LipschitzWith L f)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {k : ℕ} (hk : 1 ≤ k) (Δ : ℝ)
    (η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    (η_G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x, ‖timeStepFlow f hf Δ x -
    η_G (fun i : Fin k ↦ Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin m))
      (pastInitSeq f hf h k Δ x) (η_g (pastSeq f hf h k Δ x))
      (Fin.cast (Nat.sub_add_cancel hk).symm i))‖ ^ 2 ∂μ

theorem autoregOperatorRisk_def {n m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {L : ℝ≥0} (hf : LipschitzWith L f)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {k : ℕ} (hk : 1 ≤ k) (Δ : ℝ)
    (η_g : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    (η_G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n)) :
    autoregOperatorRisk μ f hf h hk Δ η_g η_G =
      ∫ x, ‖timeStepFlow f hf Δ x -
        η_G (fun i : Fin k ↦ Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin m))
          (pastInitSeq f hf h k Δ x) (η_g (pastSeq f hf h k Δ x))
          (Fin.cast (Nat.sub_add_cancel hk).symm i))‖ ^ 2 ∂μ := rfl

private def iterateTimeStepHomeomorph {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {L : ℝ≥0} (hf : LipschitzWith L f) (Δ : ℝ) (j : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun := (timeStepFlow f hf Δ)^[j]
  invFun := (timeStepFlow f hf (-Δ))^[j]
  left_inv x := by
    rw [iterate_timeStepFlow, iterate_timeStepFlow, ← flow_add]
    convert flow_zero f hf x using 2; ring
  right_inv x := by
    rw [iterate_timeStepFlow, iterate_timeStepFlow, ← flow_add]
    convert flow_zero f hf x using 2; ring
  continuous_toFun := (continuous_timeStepFlow f hf Δ).iterate j
  continuous_invFun := (continuous_timeStepFlow f hf (-Δ)).iterate j

variable {n m : ℕ}
  {X : Set (EuclideanSpace ℝ (Fin n))} {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  [hX : IsCompactSmoothDomain X ν] {L : ℝ≥0}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : LipschitzWith L f)
  (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0)
  {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hh : ContinuousOn h X)

include hX htan hh in
private lemma autoregOperatorRisk_le_two_mul {Wg WG : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (hmp : MeasurePreserving (timeStepFlow f hf Δ) μ μ)
    {MG : ℝ} (θ_g : VecParamVec (k * m) m Wg)
    {θ_G : VecParamVec (k * m) n WG} (hθ_G : θ_G ∈ paramCube (k * m) n WG MG) :
    autoregOperatorRisk μ f hf h hk Δ (evalParamSeqTanh θ_g) (evalParamSeqTanh θ_G) ≤
      2 * ergPopLossRecon f hf h μ k Δ (evalParamSeqTanh θ_G) +
        2 * (stateLipschitzConst k m n WG MG : ℝ) ^ 2 *
          ergPopLossG f hf h μ k Δ (evalParamSeqTanh θ_g) := by
  let LG_lip := stateLipschitzConst k m n WG MG
  have hLipG := lipschitzWith_evalParamSeqTanh_state hθ_G
  let termG : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ ‖timeStepFlow f hf Δ x - evalParamSeqTanh θ_G (measurementSeq f hf h k Δ Δ x)‖ ^ 2
  let termg : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ ‖tokenizedOutput f hf h Δ x - evalParamSeqTanh θ_g (pastSeq f hf h k Δ x)‖ ^ 2
  let integrand : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    ‖timeStepFlow f hf Δ x - evalParamSeqTanh θ_G (fun i : Fin k ↦
      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin m))
        (pastInitSeq f hf h k Δ x) (evalParamSeqTanh θ_g (pastSeq f hf h k Δ x))
        (Fin.cast (Nat.sub_add_cancel hk).symm i))‖ ^ 2
  have htermG_cont : ContinuousOn termG X :=
    (((continuous_timeStepFlow f hf Δ).continuousOn.sub
      ((continuous_evalParamSeqTanh_state θ_G).comp_continuousOn
        (continuousOn_measurementSeq hf htan hh k Δ Δ))).norm).pow 2
  have htermg_cont : ContinuousOn termg X :=
    (((continuousOn_tokenizedOutput hf htan hh Δ).sub
      ((continuous_evalParamSeqTanh_state θ_g).comp_continuousOn
        (continuousOn_pastSeq hf htan hh k Δ))).norm).pow 2
  have hinteg_cont : ContinuousOn integrand X := by
    have hsnoc_cont : ContinuousOn (fun x ↦ fun i : Fin k ↦
        Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin m))
          (pastInitSeq f hf h k Δ x) (evalParamSeqTanh θ_g (pastSeq f hf h k Δ x))
          (Fin.cast (Nat.sub_add_cancel hk).symm i)) X := by
      rw [continuousOn_pi]; intro i
      by_cases hi : i.1 < k - 1
      · have hcast : Fin.cast (Nat.sub_add_cancel hk).symm i = Fin.castSucc ⟨i.1, hi⟩ := by
          ext; rfl
        exact (continuousOn_tokenizedOutput hf htan hh (-(((k : ℝ) - 2 - (i.1 : ℝ)) * Δ))).congr
          fun x _ ↦ by rw [hcast, Fin.snoc_castSucc, pastInitSeq_apply]
      · have hcast : Fin.cast (Nat.sub_add_cancel hk).symm i = Fin.last (k - 1) := by
          ext; simp [show i.1 = k - 1 by omega]
        exact ((continuous_evalParamSeqTanh_state θ_g).comp_continuousOn
          (continuousOn_pastSeq hf htan hh k Δ)).congr fun x _ ↦ by simp [hcast]
    exact (((continuous_timeStepFlow f hf Δ).continuousOn.sub
      ((continuous_evalParamSeqTanh_state θ_G).comp_continuousOn hsnoc_cont)).norm).pow 2
  obtain ⟨CG, _, hCG⟩ := exists_norm_bound_on_compact hX.isCompact htermG_cont
  obtain ⟨Cg, _, hCg⟩ := exists_norm_bound_on_compact hX.isCompact htermg_cont
  obtain ⟨CI, _, hCI⟩ := exists_norm_bound_on_compact hX.isCompact hinteg_cont
  have hshift_G : ∫ x, termG x ∂μ = ergPopLossRecon f hf h μ k Δ (evalParamSeqTanh θ_G) := by
    have hmp_e :
        MeasurePreserving (iterateTimeStepHomeomorph f hf Δ (k - 1)).toMeasurableEquiv μ μ :=
      hmp.iterate (k - 1)
    rw [← hmp_e.integral_comp' termG, ergPopLossRecon_def]
    change ∫ x, termG ((timeStepFlow f hf Δ)^[k - 1] x) ∂μ = _
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [termG]; rw [stepLossRecon_apply]
    have h1 : timeStepFlow f hf Δ ((timeStepFlow f hf Δ)^[k - 1] x) =
        flow f hf ((k : ℝ) * Δ) x := by
      rw [← Function.iterate_succ_apply' (timeStepFlow f hf Δ), Nat.succ_eq_add_one,
        Nat.sub_add_cancel hk, iterate_timeStepFlow]
    have h2 : measurementSeq f hf h k Δ Δ ((timeStepFlow f hf Δ)^[k - 1] x) =
        measurementSeq f hf h k Δ ((k : ℝ) * Δ) x := by
      rw [measurementSeq_eq_trajHistoryMap, measurementSeq_eq_trajHistoryMap,
        iterate_timeStepFlow, ← flow_add]
      congr 2
      have hkcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
      rw [hkcast]; ring
    rw [h1, h2, norm_sub_rev]
  have hshift_g : ∫ x, termg x ∂μ = ergPopLossG f hf h μ k Δ (evalParamSeqTanh θ_g) := by
    have hmp_e : MeasurePreserving (iterateTimeStepHomeomorph f hf Δ k).toMeasurableEquiv μ μ :=
      hmp.iterate k
    rw [← hmp_e.integral_comp' termg, ergPopLossG_def]
    change ∫ x, termg ((timeStepFlow f hf Δ)^[k] x) ∂μ = _
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [termg]; rw [stepLossG_apply]
    have h1 : tokenizedOutput f hf h Δ ((timeStepFlow f hf Δ)^[k] x) =
        tokenizedOutput f hf h (((k + 1 : ℕ) : ℝ) * Δ) x := by
      rw [iterate_timeStepFlow, ← tokenizedOutput_add]; congr 1; push_cast; ring
    have h2 : pastSeq f hf h k Δ ((timeStepFlow f hf Δ)^[k] x) =
        measurementSeq f hf h k Δ ((k : ℝ) * Δ) x := by
      rw [pastSeq_eq_trajHistoryMap, measurementSeq_eq_trajHistoryMap,
        iterate_timeStepFlow, ← flow_add]
      congr 2
    rw [h1, h2, norm_sub_rev]
  have hintG := (integrable_of_continuousOn_closed hX.isCompact hμX htermG_cont hCG).const_mul 2
  have hintg := (integrable_of_continuousOn_closed hX.isCompact hμX htermg_cont hCg).const_mul
    (2 * (LG_lip : ℝ) ^ 2)
  rw [autoregOperatorRisk_def, ← hshift_G, ← hshift_g, ← integral_const_mul, ← integral_const_mul,
    ← integral_add hintG hintg]
  refine integral_mono_ae (integrable_of_continuousOn_closed hX.isCompact hμX hinteg_cont hCI)
    (hintG.add hintg) (Eventually.of_forall fun x ↦ ?_)
  set y_true := measurementSeq f hf h k Δ Δ x
  set y_hat : Fin k → EuclideanSpace ℝ (Fin m) := fun i ↦
    Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin m))
      (pastInitSeq f hf h k Δ x) (evalParamSeqTanh θ_g (pastSeq f hf h k Δ x))
      (Fin.cast (Nat.sub_add_cancel hk).symm i)
  have hdist : dist y_true y_hat ≤
      ‖tokenizedOutput f hf h Δ x - evalParamSeqTanh θ_g (pastSeq f hf h k Δ x)‖ := by
    rw [dist_pi_le_iff (norm_nonneg _)]; intro i
    have hsnoc := snoc_pastInitSeq_eq_measurementSeq f hf h hk Δ x i
    by_cases hi : i.1 < k - 1
    · have hcast : Fin.cast (Nat.sub_add_cancel hk).symm i = Fin.castSucc ⟨i.1, hi⟩ := by ext; rfl
      rw [hcast, Fin.snoc_castSucc] at hsnoc
      dsimp only [y_true, y_hat]; rw [hcast, Fin.snoc_castSucc, hsnoc, dist_self]
      exact norm_nonneg _
    · have hcast : Fin.cast (Nat.sub_add_cancel hk).symm i = Fin.last (k - 1) := by
        ext; simp [show i.1 = k - 1 by omega]
      rw [hcast, Fin.snoc_last] at hsnoc
      dsimp only [y_true, y_hat]; rw [hcast, Fin.snoc_last, dist_eq_norm, ← hsnoc]
  have hLip_apply : ‖evalParamSeqTanh θ_G y_true - evalParamSeqTanh θ_G y_hat‖ ≤
      (LG_lip : ℝ) * dist y_true y_hat := by
    rw [← dist_eq_norm]; exact hLipG.dist_le_mul y_true y_hat
  have htri : ‖timeStepFlow f hf Δ x - evalParamSeqTanh θ_G y_hat‖ ≤
      ‖timeStepFlow f hf Δ x - evalParamSeqTanh θ_G y_true‖ +
        ‖evalParamSeqTanh θ_G y_true - evalParamSeqTanh θ_G y_hat‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have ha : ‖timeStepFlow f hf Δ x - evalParamSeqTanh θ_G y_hat‖ ≤
      ‖timeStepFlow f hf Δ x - evalParamSeqTanh θ_G y_true‖ +
        (LG_lip : ℝ) * ‖tokenizedOutput f hf h Δ x - evalParamSeqTanh θ_g (pastSeq f hf h k Δ x)‖ :=
    htri.trans (add_le_add le_rfl (hLip_apply.trans
      (mul_le_mul_of_nonneg_left hdist (NNReal.coe_nonneg _))))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ha 2
  dsimp only [integrand, termG, termg]
  nlinarith [sq_nonneg (‖timeStepFlow f hf Δ x - evalParamSeqTanh θ_G y_true‖ -
    (LG_lip : ℝ) * ‖tokenizedOutput f hf h Δ x - evalParamSeqTanh θ_g (pastSeq f hf h k Δ x)‖)]

include hX htan hh in
/-- **Single-Trajectory (`N = 1, T → ∞`) Autoregressive PAC Learning of `S_Δ`**:
when `μ` is an ergodic invariant probability measure of `timeStepFlow f hf Δ`, any pair of
single-trajectory ERM estimators `(θHat_g, θHat_G)` achieves autoregressive state-propagation risk
`autoregOperatorRisk ≤ ε` with `μ`-probability `≥ 1 - δ` for all `T_steps ≥ max T_g T_G`. -/
theorem autoreg_pac_single_trajectory_ergodic
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (herg : Ergodic (timeStepFlow f hf Δ) μ)
    {G : (Fin k → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin n)}
    (hG_cont : ContinuousOn G (trajHistoryMap f hf h k Δ '' X))
    (hG_recon : ∀ x ∈ X, G (trajHistoryMap f hf h k Δ x) = flow f hf (((k - 1 : ℕ) : ℝ) * Δ) x)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (W_g W_G : ℕ) (M_g M_G : ℝ) (T_g T_G : ℕ), 0 ≤ M_g ∧ 0 ≤ M_G ∧
      ∀ T_steps ≥ max T_g T_G,
        ∀ (θHat_g : EuclideanSpace ℝ (Fin n) → VecParamVec (k * m) m W_g)
          (θHat_G : EuclideanSpace ℝ (Fin n) → VecParamVec (k * m) n W_G),
          Measurable θHat_g → Measurable θHat_G →
          (∀ x₀ ∈ X, IsSingleTrajERMOn (paramCube (k * m) m W_g M_g)
            (fun θ ↦ ergEmpLossG f hf h k Δ (evalParamSeqTanh θ) T_steps x₀) (θHat_g x₀)) →
          (∀ x₀ ∈ X, IsSingleTrajERMOn (paramCube (k * m) n W_G M_G)
            (fun θ ↦ ergEmpLossRecon f hf h k Δ (evalParamSeqTanh θ) T_steps x₀) (θHat_G x₀)) →
          1 - δ ≤ μ.real {x₀ | autoregOperatorRisk μ f hf h hk Δ
            (evalParamSeqTanh (θHat_g x₀)) (evalParamSeqTanh (θHat_G x₀)) ≤ ε} := by
  obtain ⟨W_G, M_G, T_G, hM_G, hPAC_G⟩ := pac_single_trajectory_ergodic_recon
    hf htan hh hμX hk herg hG_cont hG_recon (by positivity : 0 < ε / 4) (by positivity : 0 < δ / 2)
  let LG_lip : ℝ := stateLipschitzConst k m n W_G M_G
  let ε_g : ℝ := ε / (4 * (LG_lip ^ 2 + 1))
  obtain ⟨W_g, M_g, T_g, hM_g, hPAC_g⟩ := pac_single_trajectory_ergodic_g
    hf htan hh hμX hk herg hG_cont hG_recon (by positivity : 0 < ε_g) (by positivity : 0 < δ / 2)
  refine ⟨W_g, W_G, M_g, M_G, T_g, T_G, hM_g, hM_G,
    fun T_steps hT θHat_g θHat_G hmg hmG hermg hermG ↦ ?_⟩
  let EG := {x₀ | ergPopLossRecon f hf h μ k Δ (evalParamSeqTanh (θHat_G x₀)) ≤ ε / 4}
  let Eg := {x₀ | ergPopLossG f hf h μ k Δ (evalParamSeqTanh (θHat_g x₀)) ≤ ε_g}
  have hEGm : MeasurableSet EG := measurableSet_le
    ((continuous_ergPopLossRecon_param hf htan hh hμX k Δ).measurable.comp hmG) measurable_const
  have hEgm : MeasurableSet Eg := measurableSet_le
    ((continuous_ergPopLossG_param hf htan hh hμX k Δ).measurable.comp hmg) measurable_const
  have hEGc : μ.real EGᶜ ≤ δ / 2 := by
    rw [measureReal_compl_eq_one_sub hEGm]
    linarith [hPAC_G T_steps ((le_max_right T_g T_G).trans hT) θHat_G hmG hermG]
  have hEgc : μ.real Egᶜ ≤ δ / 2 := by
    rw [measureReal_compl_eq_one_sub hEgm]
    linarith [hPAC_g T_steps ((le_max_left T_g T_G).trans hT) θHat_g hmg hermg]
  let G₀ := X ∩ (EG ∩ Eg)
  have hG₀m : MeasurableSet G₀ := hX.isClosed.measurableSet.inter (hEGm.inter hEgm)
  have hG₀_sub : G₀ ⊆ {x₀ | autoregOperatorRisk μ f hf h hk Δ
      (evalParamSeqTanh (θHat_g x₀)) (evalParamSeqTanh (θHat_G x₀)) ≤ ε} := by
    intro x₀ ⟨hxX, hxG, hxg⟩
    have hrisk := autoregOperatorRisk_le_two_mul hf htan hh hμX hk herg.toMeasurePreserving
      (θHat_g x₀) (isSingleTrajERMOn_iff.mp (hermG x₀ hxX)).1
    have hterm2 : 2 * LG_lip ^ 2 *
        ergPopLossG f hf h μ k Δ (evalParamSeqTanh (θHat_g x₀)) ≤ ε / 2 := by
      calc 2 * LG_lip ^ 2 * ergPopLossG f hf h μ k Δ (evalParamSeqTanh (θHat_g x₀))
          ≤ 2 * LG_lip ^ 2 * ε_g := by gcongr; exact hxg
        _ ≤ 2 * (LG_lip ^ 2 + 1) * ε_g := by gcongr; linarith
        _ = ε / 2 := by
            dsimp only [ε_g]; have hpos : (0 : ℝ) < LG_lip ^ 2 + 1 := by positivity
            field_simp [hpos.ne']; ring
    rw [Set.mem_ofPred_eq]; linarith [show ergPopLossRecon f hf h μ k Δ
      (evalParamSeqTanh (θHat_G x₀)) ≤ ε / 4 from hxG]
  have hG₀c_sub : G₀ᶜ ⊆ Xᶜ ∪ (EGᶜ ∪ Egᶜ) := by
    intro x₀ hx₀; simp only [G₀, Set.mem_compl_iff, Set.mem_inter_iff] at hx₀
    by_cases hxX : x₀ ∈ X
    · right; by_cases hxG : x₀ ∈ EG
      · exact Or.inr fun hxg ↦ hx₀ ⟨hxX, hxG, hxg⟩
      · exact Or.inl hxG
    · exact Or.inl hxX
  have hXc0 : μ.real Xᶜ = 0 := by
    rw [measureReal_def, (prob_compl_eq_zero_iff hX.isClosed.measurableSet).mpr hμX,
      ENNReal.toReal_zero]
  have hG₀c_le : μ.real G₀ᶜ ≤ δ := by
    calc μ.real G₀ᶜ ≤ μ.real (Xᶜ ∪ (EGᶜ ∪ Egᶜ)) := measureReal_mono hG₀c_sub
      _ ≤ μ.real Xᶜ + (μ.real EGᶜ + μ.real Egᶜ) :=
          (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
      _ ≤ 0 + (δ / 2 + δ / 2) := add_le_add hXc0.le (add_le_add hEGc hEgc)
      _ = δ := by ring
  rw [measureReal_compl_eq_one_sub hG₀m] at hG₀c_le
  exact (by linarith : 1 - δ ≤ μ.real G₀).trans (measureReal_mono hG₀_sub)

end AutoregressivePAC

/-! ### 4. Intended-domain non-vacuity witness (irrational circle rotation on `Fin 2`) -/

section CircleRotationWitness

local instance instFactZeroLtOneCircleRot : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Planar harmonic-oscillator vector field `f(x₀, x₁) = (-2π x₁, 2π x₀)` on `ℝ²`. -/
def circleRotField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(2 * Real.pi) * x.ofLp 1, (2 * Real.pi) * x.ofLp 0]

/-- Explicit Lipschitz constant `2π` of `circleRotField`. -/
def circleRotLip : ℝ≥0 := ⟨2 * Real.pi, by positivity⟩

/-- `circleRotField` is globally `circleRotLip`-Lipschitz. -/
theorem lipschitzWith_circleRotField : LipschitzWith circleRotLip circleRotField := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, show (circleRotLip : ℝ) = 2 * Real.pi from rfl,
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _)), mul_pow,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, circleRotField, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (x.ofLp 0 - y.ofLp 0), sq_nonneg (x.ofLp 1 - y.ofLp 1)]

/-- `circleRotField` is orthogonal to `x` everywhere, hence tangent to
`frontier (Metric.closedBall 0 1)`. -/
theorem circleRotField_tangential (x : EuclideanSpace ℝ (Fin 2))
    (_ : x ∈ frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    ⟪circleRotField x, id x⟫_ℝ = 0 := by
  simp only [id_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    circleRotField, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]; ring

private lemma flow_circleRotField_eq (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    flow circleRotField lipschitzWith_circleRotField t x =
      WithLp.toLp 2
        ![x.ofLp 0 * Real.cos (2 * Real.pi * t) - x.ofLp 1 * Real.sin (2 * Real.pi * t),
          x.ofLp 0 * Real.sin (2 * Real.pi * t) + x.ofLp 1 * Real.cos (2 * Real.pi * t)] := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ WithLp.toLp 2
    ![x.ofLp 0 * Real.cos (2 * Real.pi * s) - x.ofLp 1 * Real.sin (2 * Real.pi * s),
      x.ofLp 0 * Real.sin (2 * Real.pi * s) + x.ofLp 1 * Real.cos (2 * Real.pi * s)]
  have hγ : ∀ s : ℝ, HasDerivAt γ (circleRotField (γ s)) s := fun s ↦ by
    have harg : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * u) (2 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
    have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos (2 * Real.pi * u))
        (-Real.sin (2 * Real.pi * s) * (2 * Real.pi)) s :=
      (Real.hasDerivAt_cos (2 * Real.pi * s)).comp s harg
    have hsin : HasDerivAt (fun u : ℝ ↦ Real.sin (2 * Real.pi * u))
        (Real.cos (2 * Real.pi * s) * (2 * Real.pi)) s :=
      (Real.hasDerivAt_sin (2 * Real.pi * s)).comp s harg
    have hpi : HasDerivAt (fun u : ℝ ↦ fun i : Fin 2 ↦
        if i = 0 then x.ofLp 0 * Real.cos (2 * Real.pi * u) - x.ofLp 1 * Real.sin (2 * Real.pi * u)
        else x.ofLp 0 * Real.sin (2 * Real.pi * u) + x.ofLp 1 * Real.cos (2 * Real.pi * u))
        (fun i : Fin 2 ↦ (circleRotField (γ s)).ofLp i) s := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · change HasDerivAt (fun u : ℝ ↦
            x.ofLp 0 * Real.cos (2 * Real.pi * u) - x.ofLp 1 * Real.sin (2 * Real.pi * u))
          ((circleRotField (γ s)).ofLp 0) s
        convert (hcos.const_mul (x.ofLp 0)).sub (hsin.const_mul (x.ofLp 1)) using 1
        dsimp only [γ, circleRotField, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      · change HasDerivAt (fun u : ℝ ↦
            x.ofLp 0 * Real.sin (2 * Real.pi * u) + x.ofLp 1 * Real.cos (2 * Real.pi * u))
          ((circleRotField (γ s)).ofLp 1) s
        convert (hsin.const_mul (x.ofLp 0)).add (hcos.const_mul (x.ofLp 1)) using 1
        dsimp only [γ, circleRotField, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have heq_fn : (fun u : ℝ ↦ fun i : Fin 2 ↦
        if i = 0 then x.ofLp 0 * Real.cos (2 * Real.pi * u) - x.ofLp 1 * Real.sin (2 * Real.pi * u)
        else x.ofLp 0 * Real.sin (2 * Real.pi * u) + x.ofLp 1 * Real.cos (2 * Real.pi * u)) =
        fun u : ℝ ↦ (γ u).ofLp := by
      funext u i; fin_cases i <;> rfl
    rw [heq_fn] at hpi
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
      s hpi
  have heq := ODE.eq_globalSolution circleRotField lipschitzWith_circleRotField hγ
  have hγ0 : γ 0 = x := by ext i; fin_cases i <;> simp [γ]
  rw [flow_def]
  exact (congrArg
    (fun z ↦ ODE.globalSolution circleRotField lipschitzWith_circleRotField z t) hγ0.symm).trans
    (congrFun heq t).symm

private def unitCircleEmbed (u : AddCircle (1 : ℝ)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(AddCircle.toCircle u : ℂ).re, (AddCircle.toCircle u : ℂ).im]

private lemma continuous_unitCircleEmbed : Continuous unitCircleEmbed :=
  (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact Complex.continuous_re.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle)
    · exact Complex.continuous_im.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle))

private lemma unitCircleEmbed_coe (r : ℝ) :
    unitCircleEmbed (r : AddCircle (1 : ℝ)) =
      WithLp.toLp 2 ![Real.cos (2 * Real.pi * r), Real.sin (2 * Real.pi * r)] := by
  ext i; fin_cases i
  · change (AddCircle.toCircle (r : AddCircle (1 : ℝ)) : ℂ).re = Real.cos (2 * Real.pi * r)
    rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
    exact Complex.exp_ofReal_mul_I_re (2 * Real.pi * r)
  · change (AddCircle.toCircle (r : AddCircle (1 : ℝ)) : ℂ).im = Real.sin (2 * Real.pi * r)
    rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
    exact Complex.exp_ofReal_mul_I_im (2 * Real.pi * r)

private lemma flow_unitCircleEmbed (t : ℝ) (u : AddCircle (1 : ℝ)) :
    flow circleRotField lipschitzWith_circleRotField t (unitCircleEmbed u) =
      unitCircleEmbed ((t : AddCircle (1 : ℝ)) + u) := by
  induction u using QuotientAddGroup.induction_on with
  | @H r =>
    rw [← QuotientAddGroup.mk_add, unitCircleEmbed_coe, unitCircleEmbed_coe, flow_circleRotField_eq]
    ext i; fin_cases i
    · change Real.cos (2 * Real.pi * r) * Real.cos (2 * Real.pi * t) -
        Real.sin (2 * Real.pi * r) * Real.sin (2 * Real.pi * t) = Real.cos (2 * Real.pi * (t + r))
      rw [mul_add, Real.cos_add]; ring
    · change Real.cos (2 * Real.pi * r) * Real.sin (2 * Real.pi * t) +
        Real.sin (2 * Real.pi * r) * Real.cos (2 * Real.pi * t) = Real.sin (2 * Real.pi * (t + r))
      rw [mul_add, Real.sin_add]; ring

private lemma addOrderOf_sqrt_two_addCircle :
    addOrderOf ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
  rw [addOrderOf_eq_zero_iff]; intro hfin
  obtain ⟨n, hn_pos, hn_zero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff] at hn_zero
  obtain ⟨m, hm⟩ := hn_zero; rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hm
  have hrat : Real.sqrt 2 = (m : ℝ) / (n : ℝ) := by
    field_simp [Nat.cast_ne_zero.mpr hn_pos.ne']; linarith
  exact (Nat.Prime.irrational_sqrt Nat.prime_two).ne_rat (m / n) (by push_cast; exact hrat)

/-- Invariant ergodic probability measure supported on the unit circle in `ℝ²`. -/
def circleRotMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume : Measure (AddCircle (1 : ℝ))).map unitCircleEmbed

instance instIsProbabilityMeasureCircleRotMeasure : IsProbabilityMeasure circleRotMeasure :=
  ⟨by rw [circleRotMeasure, Measure.map_apply continuous_unitCircleEmbed.measurable
    MeasurableSet.univ, Set.preimage_univ, AddCircle.volume_eq_smul_haarAddCircle,
    smul_apply, measure_univ, ENNReal.ofReal_one, one_smul]⟩

/-- `circleRotMeasure` assigns full mass `1` to `Metric.closedBall 0 1`. -/
theorem circleRotMeasure_closedBall_eq_one :
    circleRotMeasure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = 1 := by
  have huniv :
      unitCircleEmbed ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 = Set.univ := by
    refine Set.eq_univ_of_forall fun u ↦ ?_
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      ← sq_le_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, unitCircleEmbed, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, one_pow]
    have hnorm : ‖(AddCircle.toCircle u : ℂ)‖ ^ 2 = 1 := by simp
    rw [Complex.sq_norm, Complex.normSq_apply] at hnorm; linarith
  rw [circleRotMeasure, Measure.map_apply continuous_unitCircleEmbed.measurable
    measurableSet_closedBall, huniv, ← Set.preimage_univ (f := unitCircleEmbed),
    ← Measure.map_apply continuous_unitCircleEmbed.measurable MeasurableSet.univ,
    ← circleRotMeasure]
  exact measure_univ

/-- The time-`√2` propagator of `circleRotField` is ergodic with respect to `circleRotMeasure`. -/
theorem ergodic_timeStepFlow_circleRot :
    Ergodic (timeStepFlow circleRotField lipschitzWith_circleRotField (Real.sqrt 2))
      circleRotMeasure := by
  have hmp : MeasurePreserving unitCircleEmbed
      (volume : Measure (AddCircle (1 : ℝ)))
      ((volume : Measure (AddCircle (1 : ℝ))).map unitCircleEmbed) :=
    MeasurePreserving.mk continuous_unitCircleEmbed.measurable rfl
  exact hmp.ergodic_of_ergodic_semiconj
    (AddCircle.ergodic_add_left.mpr addOrderOf_sqrt_two_addCircle)
    (continuous_timeStepFlow circleRotField lipschitzWith_circleRotField (Real.sqrt 2)).measurable
    fun u ↦ by rw [timeStepFlow_def, flow_unitCircleEmbed]

/-- First-coordinate observation map `h(x₀, x₁) = (x₀)` on `ℝ²`. -/
def circleRotObs (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![x.ofLp 0]

/-- Exact linear state-reconstruction map of `x(√2)` from 2-step observations at step `Δ = √2`. -/
def circleRotRecon (y : Fin 2 → EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(y 1).ofLp 0,
      ((y 0).ofLp 0 - (y 1).ofLp 0 * Real.cos (2 * Real.pi * Real.sqrt 2)) /
        Real.sin (2 * Real.pi * Real.sqrt 2)]

private lemma sin_two_pi_sqrt_two_ne_zero : Real.sin (2 * Real.pi * Real.sqrt 2) ≠ 0 := by
  intro hsin; obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
  have hrat : Real.sqrt 2 = (m : ℝ) / 2 := by
    have heq : 2 * Real.sqrt 2 = (m : ℝ) := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    linarith
  exact (Nat.Prime.irrational_sqrt Nat.prime_two).ne_rat (m / 2) (by push_cast; exact hrat)

/-- **Intended-domain non-vacuity witness**: the planar irrational circle rotation on
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` with step `Δ = √2`, history length `k = 2`,
and first-coordinate tokenization jointly satisfies all hypotheses of single-trajectory
autoregressive PAC learning (`autoreg_pac_single_trajectory_ergodic`). -/
theorem witness_circleRot_single_trajectory_autoreg_pac {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (W_g W_G : ℕ) (M_g M_G : ℝ) (T_g T_G : ℕ), 0 ≤ M_g ∧ 0 ≤ M_G ∧
      ∀ T_steps ≥ max T_g T_G,
        ∀ (θHat_g : EuclideanSpace ℝ (Fin 2) → VecParamVec (2 * 1) 1 W_g)
          (θHat_G : EuclideanSpace ℝ (Fin 2) → VecParamVec (2 * 1) 2 W_G),
          Measurable θHat_g → Measurable θHat_G →
          (∀ x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
            IsSingleTrajERMOn (paramCube (2 * 1) 1 W_g M_g)
              (fun θ ↦ ergEmpLossG circleRotField lipschitzWith_circleRotField circleRotObs
                2 (Real.sqrt 2) (evalParamSeqTanh θ) T_steps x₀) (θHat_g x₀)) →
          (∀ x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
            IsSingleTrajERMOn (paramCube (2 * 1) 2 W_G M_G)
              (fun θ ↦ ergEmpLossRecon circleRotField lipschitzWith_circleRotField circleRotObs
                2 (Real.sqrt 2) (evalParamSeqTanh θ) T_steps x₀) (θHat_G x₀)) →
          1 - δ ≤ circleRotMeasure.real {x₀ | autoregOperatorRisk circleRotMeasure
            circleRotField lipschitzWith_circleRotField circleRotObs
            (by decide : 1 ≤ 2) (Real.sqrt 2)
            (evalParamSeqTanh (θHat_g x₀)) (evalParamSeqTanh (θHat_G x₀)) ≤ ε} := by
  have hh_cont : Continuous circleRotObs :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
  have hG_cont : ContinuousOn circleRotRecon
      (trajHistoryMap circleRotField lipschitzWith_circleRotField circleRotObs 2 (Real.sqrt 2) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    refine ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ ?_)).continuousOn
    have hp0 : Continuous fun y : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦ (y 0).ofLp 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp (continuous_apply 0)
    have hp1 : Continuous fun y : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦ (y 1).ofLp 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp (continuous_apply 1)
    fin_cases i
    · exact hp1
    · exact (hp0.sub (hp1.mul continuous_const)).div_const _
  have hG_recon : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      circleRotRecon (trajHistoryMap circleRotField lipschitzWith_circleRotField circleRotObs
        2 (Real.sqrt 2) x) =
      flow circleRotField lipschitzWith_circleRotField (((2 - 1 : ℕ) : ℝ) * Real.sqrt 2) x := by
    intro x _
    rw [show (((2 - 1 : ℕ) : ℝ) * Real.sqrt 2) = Real.sqrt 2 by simp]
    have hy0 : (trajHistoryMap circleRotField lipschitzWith_circleRotField circleRotObs
        2 (Real.sqrt 2) x 0).ofLp 0 = x.ofLp 0 := by
      simp [trajHistoryMap_apply, tokenizedOutput_zero, circleRotObs]
    have hy1 : (trajHistoryMap circleRotField lipschitzWith_circleRotField circleRotObs
        2 (Real.sqrt 2) x 1).ofLp 0 =
        x.ofLp 0 * Real.cos (2 * Real.pi * Real.sqrt 2) -
          x.ofLp 1 * Real.sin (2 * Real.pi * Real.sqrt 2) := by
      simp [trajHistoryMap_apply, tokenizedOutput_def, circleRotObs, flow_circleRotField_eq]
    ext i; fin_cases i
    · change (trajHistoryMap circleRotField lipschitzWith_circleRotField circleRotObs
        2 (Real.sqrt 2) x 1).ofLp 0 =
        (flow circleRotField lipschitzWith_circleRotField (Real.sqrt 2) x).ofLp 0
      rw [hy1]; simp [flow_circleRotField_eq, Matrix.cons_val_zero]
    · change ((trajHistoryMap circleRotField lipschitzWith_circleRotField circleRotObs
          2 (Real.sqrt 2) x 0).ofLp 0 -
          (trajHistoryMap circleRotField lipschitzWith_circleRotField circleRotObs
            2 (Real.sqrt 2) x 1).ofLp 0 * Real.cos (2 * Real.pi * Real.sqrt 2)) /
          Real.sin (2 * Real.pi * Real.sqrt 2) =
        (flow circleRotField lipschitzWith_circleRotField (Real.sqrt 2) x).ofLp 1
      rw [hy0, hy1]
      simp only [flow_circleRotField_eq, WithLp.ofLp_toLp, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      have hnum : x.ofLp 0 - (x.ofLp 0 * Real.cos (2 * Real.pi * Real.sqrt 2) -
          x.ofLp 1 * Real.sin (2 * Real.pi * Real.sqrt 2)) * Real.cos (2 * Real.pi * Real.sqrt 2) =
          (x.ofLp 0 * Real.sin (2 * Real.pi * Real.sqrt 2) +
            x.ofLp 1 * Real.cos (2 * Real.pi * Real.sqrt 2)) *
          Real.sin (2 * Real.pi * Real.sqrt 2) := by
        linear_combination -x.ofLp 0 * Real.sin_sq_add_cos_sq (2 * Real.pi * Real.sqrt 2)
      rw [hnum, mul_div_cancel_right₀ _ sin_two_pi_sqrt_two_ne_zero]
  exact autoreg_pac_single_trajectory_ergodic
    lipschitzWith_circleRotField circleRotField_tangential hh_cont.continuousOn
    circleRotMeasure_closedBall_eq_one (by decide : 1 ≤ 2) ergodic_timeStepFlow_circleRot
    hG_cont hG_recon hε hδ

end CircleRotationWitness

end Papers.arxiv_2507_04898
