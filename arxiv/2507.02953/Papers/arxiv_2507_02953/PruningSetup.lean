module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Shamrai, "Closed-Form Robustness
   Bounds for Second-Order Pruning of Neural Controller Policies", arXiv:2507.02953 (v1),
   https://arxiv.org/abs/2507.02953. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2507_02953.Dynamics

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.AEMeasurableSequence

/-!
# Discounted Return, Second-Order OBD Pruning Criterion, and Control-Error Formulation

Formalizes Definition `def:return` and Sections 2.2–2.3 (`eq:activ-loss`, `eq:obd-saliency`,
`eq:control-bound`) in Section 2 (`sec:setup`) of Maksym Shamrai, *Closed-Form Robustness Bounds
for Second-Order Pruning of Neural Controller Policies* (`arXiv:2507.02953v1`), under standard Lean
axioms:

1. **Discounted return (`def:return`)**: expected infinite-horizon discounted return
   `discountedReturn` and `mlpReturn`, geometric series summability
   (`summable_discounted_reward_on`, `summable_discounted_reward`), trajectory return bounds
   (`abs_tsum_discounted_reward_le_on`, `abs_tsum_discounted_reward_le`), Bochner integrability
   (`integrable_discounted_reward`), expected return bounds (`abs_discountedReturn_le_on`,
   `abs_discountedReturn_le_on_of_isProbabilityMeasure`, `abs_discountedReturn_le`,
   `abs_discountedReturn_le_of_isProbabilityMeasure`), and policy optimality (`IsOptimalPolicy`).
2. **Second-order OBD pruning criterion (`eq:activ-loss`, `eq:obd-saliency`)**: Frobenius-norm
   pre-activation loss `activationLoss`, first- and second-order directional derivatives
   (`hasDerivAt_activationLoss_line`, `secondDeriv_activationLoss_line`,
   `activationLoss_eq_half_secondDeriv`, `secondDeriv_activationLoss_line_eq_quadForm`), genuine
   block-diagonal layer Hessian `layerHessian` with quadratic-form expansion
   (`activationLoss_eq_half_quadForm_layerHessian`) and inverse (`layerHessian_inv_apply`),
   single-entry weight zeroing (`zeroEntry`), entry-zeroing pruning predicate
   (`IsEntryZeroingPruning`), single-weight pre-activation loss (`activationLoss_zeroEntry`),
   Optimal Brain Damage/Surgeon saliency (`obdSaliency`), inverse-Hessian lower bounds
   (`obdSaliency_layerHessian_le_activationLoss`,
   `obdSaliency_layerHessian_le_activationLoss_zeroEntry`), and diagonal-Hessian equivalences
   (`obdSaliency_diag_eq_activationLoss_zeroEntry`,
   `obdSaliency_layerHessian_eq_activationLoss_zeroEntry_of_isDiag`).
3. **Pruning robustness problem (`eq:control-bound`)**: uniform control-error bound predicate
   `SatisfiesControlErrorBound` and one-step transition deviation bound
   `oneStep_transition_deviation_le`.

## Source correspondence

`main.tex` (`sec:setup`):
* `def:return`: `discountedReturn`, `discountedReturn_def`, `mlpReturn`, `mlpReturn_def`,
  `summable_discounted_reward_on`, `summable_discounted_reward`,
  `abs_tsum_discounted_reward_le_on`, `abs_tsum_discounted_reward_le`,
  `integrable_discounted_reward`, `abs_discountedReturn_le_on`,
  `abs_discountedReturn_le_on_of_isProbabilityMeasure`, `abs_discountedReturn_le`,
  `abs_discountedReturn_le_of_isProbabilityMeasure`, `IsOptimalPolicy`, `IsOptimalPolicy_def`,
  `isOptimalPolicy_nonvacuity_witness`.
* `eq:activ-loss`: `activationLoss`, `activationLoss_def`, `activationLoss_nonneg`,
  `activationLoss_self`, `activationLoss_perturb`, `activationLoss_eq_sum_sq`,
  `hasDerivAt_activationLoss_line`, `secondDeriv_activationLoss_line`,
  `activationLoss_eq_half_secondDeriv`, `secondDeriv_activationLoss_line_eq_quadForm`,
  `layerHessian`, `layerHessian_def`, `layerHessian_diag`, `layerHessian_isSymm`,
  `activationLoss_eq_half_quadForm_layerHessian`, `layerHessian_inv_apply`,
  `activationLoss_zeroEntry`.
* `eq:obd-saliency`: `zeroEntry`, `zeroEntry_def`, `zeroEntry_apply_self`,
  `zeroEntry_apply_ne`, `zeroEntry_sub_self`, `IsEntryZeroingPruning`,
  `IsEntryZeroingPruning_def`, `zeroEntry_isEntryZeroingPruning`, `obdSaliency`, `obdSaliency_def`,
  `obdSaliency_nonneg`, `obdSaliency_pos`, `obdSaliency_zero`,
  `obdSaliency_diag_eq_activationLoss_zeroEntry`, `obdSaliency_layerHessian_le_activationLoss`,
  `obdSaliency_layerHessian_le_activationLoss_zeroEntry`,
  `obdSaliency_layerHessian_eq_activationLoss_zeroEntry_of_isDiag`,
  `obdSaliency_nonvacuity_witness`.
* `eq:control-bound`: `SatisfiesControlErrorBound`, `SatisfiesControlErrorBound_def`,
  `SatisfiesControlErrorBound.mono`, `SatisfiesControlErrorBound.nonneg`,
  `SatisfiesControlErrorBound.trans`, `oneStep_transition_deviation_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_02953

open NeuralNetwork
open scoped Matrix

/-! ### 1. Discounted Return and Optimal Policies (`def:return`) -/

section DiscountedReturn

/-- Expected infinite-horizon discounted return
`J(π) = 𝔼_{x₀ ~ μ}[∑_{t=0}^∞ γ^t r(x_t, π(x_t))]`. -/
@[expose] noncomputable def discountedReturn {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (γ : ℝ)
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ x₀, (∑' t : ℕ, γ ^ t * r (closedLoopTraj f π x₀ t) (π (closedLoopTraj f π x₀ t))) ∂μ

/-- Definitional unfolding of `discountedReturn`. -/
theorem discountedReturn_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (γ : ℝ)
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    discountedReturn f r γ μ π =
      ∫ x₀, (∑' t : ℕ, γ ^ t * r (closedLoopTraj f π x₀ t) (π (closedLoopTraj f π x₀ t))) ∂μ :=
  rfl

/-- Expected infinite-horizon discounted return `J(θ)` of a neural policy `neuralPolicy M θ`. -/
@[expose] noncomputable def mlpReturn {L : ℕ} (M : EuclideanMLP L)
    (f : EuclideanSpace ℝ (Fin (M.width 0)) → EuclideanSpace ℝ (Fin (M.width (Fin.last L))) →
      EuclideanSpace ℝ (Fin (M.width 0)))
    (r : EuclideanSpace ℝ (Fin (M.width 0)) → EuclideanSpace ℝ (Fin (M.width (Fin.last L))) → ℝ)
    (γ : ℝ) (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (M.width 0))))
    (θ : M.Params) : ℝ :=
  discountedReturn f r γ μ (neuralPolicy M θ)

/-- Definitional unfolding of `mlpReturn`. -/
theorem mlpReturn_def {L : ℕ} (M : EuclideanMLP L)
    (f : EuclideanSpace ℝ (Fin (M.width 0)) → EuclideanSpace ℝ (Fin (M.width (Fin.last L))) →
      EuclideanSpace ℝ (Fin (M.width 0)))
    (r : EuclideanSpace ℝ (Fin (M.width 0)) → EuclideanSpace ℝ (Fin (M.width (Fin.last L))) → ℝ)
    (γ : ℝ) (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (M.width 0))))
    (θ : M.Params) :
    mlpReturn M f r γ μ θ = discountedReturn f r γ μ (neuralPolicy M θ) :=
  rfl

/-- Summability of the discounted reward series along closed-loop trajectories starting in `X`. -/
theorem summable_discounted_reward_on {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    {γ B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hf : ∀ x ∈ X, ∀ a ∈ U, f x a ∈ X)
    (hr : ∀ x ∈ X, ∀ a ∈ U, |r x a| ≤ B)
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hπ : ∀ x ∈ X, π x ∈ U)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) :
    Summable (fun t : ℕ ↦
      γ ^ t * r (closedLoopTraj f π x₀ t) (π (closedLoopTraj f π x₀ t))) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ0 hγ1).mul_right B) fun t ↦ ?_
  have hxt : closedLoopTraj f π x₀ t ∈ X := closedLoopTraj_mem f π X U hf hπ hx₀ t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
  exact mul_le_mul_of_nonneg_left (hr _ hxt _ (hπ _ hxt)) (pow_nonneg hγ0 t)

/-- Summability of the discounted reward series along any closed-loop trajectory. -/
theorem summable_discounted_reward {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    {γ B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr : ∀ x a, |r x a| ≤ B)
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Summable (fun t : ℕ ↦
      γ ^ t * r (closedLoopTraj f π x₀ t) (π (closedLoopTraj f π x₀ t))) :=
  summable_discounted_reward_on f r Set.univ Set.univ hγ0 hγ1 (fun _ _ _ _ ↦ Set.mem_univ _)
    (fun x _ a _ ↦ hr x a) π (fun _ _ ↦ Set.mem_univ _) (Set.mem_univ x₀)

/-- Pointwise geometric bound `|∑' t, γ^t r(x_t, π(x_t))| ≤ B / (1 - γ)` on `X`. -/
theorem abs_tsum_discounted_reward_le_on {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    {γ B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hf : ∀ x ∈ X, ∀ a ∈ U, f x a ∈ X)
    (hr : ∀ x ∈ X, ∀ a ∈ U, |r x a| ≤ B)
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hπ : ∀ x ∈ X, π x ∈ U)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) :
    |∑' t : ℕ, γ ^ t * r (closedLoopTraj f π x₀ t) (π (closedLoopTraj f π x₀ t))| ≤
      B / (1 - γ) := by
  have hgeom : Summable (fun t : ℕ ↦ γ ^ t * B) :=
    (summable_geometric_of_lt_one hγ0 hγ1).mul_right B
  have hnorm_sum : Summable (fun t : ℕ ↦
      ‖γ ^ t * r (closedLoopTraj f π x₀ t) (π (closedLoopTraj f π x₀ t))‖) :=
    (summable_discounted_reward_on f r X U hγ0 hγ1 hf hr π hπ hx₀).norm
  have hle : ∀ t : ℕ,
      ‖γ ^ t * r (closedLoopTraj f π x₀ t) (π (closedLoopTraj f π x₀ t))‖ ≤ γ ^ t * B := by
    intro t; have hxt : closedLoopTraj f π x₀ t ∈ X := closedLoopTraj_mem f π X U hf hπ hx₀ t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
    exact mul_le_mul_of_nonneg_left (hr _ hxt _ (hπ _ hxt)) (pow_nonneg hγ0 t)
  calc |∑' t : ℕ, γ ^ t * r (closedLoopTraj f π x₀ t) (π (closedLoopTraj f π x₀ t))|
      = ‖∑' t : ℕ, γ ^ t * r (closedLoopTraj f π x₀ t) (π (closedLoopTraj f π x₀ t))‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∑' t : ℕ, ‖γ ^ t * r (closedLoopTraj f π x₀ t) (π (closedLoopTraj f π x₀ t))‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' t : ℕ, γ ^ t * B := hnorm_sum.tsum_le_tsum hle hgeom
    _ = (∑' t : ℕ, γ ^ t) * B := tsum_mul_right
    _ = (1 - γ)⁻¹ * B := by rw [tsum_geometric_of_lt_one hγ0 hγ1]
    _ = B / (1 - γ) := inv_mul_eq_div (1 - γ) B

/-- Pointwise geometric bound `|∑' t, γ^t r(x_t, π(x_t))| ≤ B / (1 - γ)` on trajectories. -/
theorem abs_tsum_discounted_reward_le {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    {γ B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr : ∀ x a, |r x a| ≤ B)
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    |∑' t : ℕ, γ ^ t * r (closedLoopTraj f π x₀ t) (π (closedLoopTraj f π x₀ t))| ≤
      B / (1 - γ) :=
  abs_tsum_discounted_reward_le_on f r Set.univ Set.univ hγ0 hγ1 (fun _ _ _ _ ↦ Set.mem_univ _)
    (fun x _ a _ ↦ hr x a) π (fun _ _ ↦ Set.mem_univ _) (Set.mem_univ x₀)

/-- Bochner integrability of the discounted trajectory return under any finite measure `μ`. -/
theorem integrable_discounted_reward {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    {γ B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr : ∀ x a, |r x a| ≤ B)
    (hf_meas : Measurable (Function.uncurry f)) (hr_meas : Measurable (Function.uncurry r))
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) [MeasureTheory.IsFiniteMeasure μ]
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hπ_meas : Measurable π) :
    MeasureTheory.Integrable
      (fun x₀ ↦ ∑' t : ℕ, γ ^ t * r (closedLoopTraj f π x₀ t) (π (closedLoopTraj f π x₀ t)))
      μ := by
  have htraj_meas : ∀ t : ℕ, Measurable (fun x₀ ↦ closedLoopTraj f π x₀ t) := by
    intro t; induction t with
    | zero => exact measurable_id
    | succ t ih => simp only [closedLoopTraj_succ]; exact hf_meas.comp (ih.prodMk (hπ_meas.comp ih))
  have hterm_meas : ∀ t : ℕ, Measurable (fun x₀ ↦
      γ ^ t * r (closedLoopTraj f π x₀ t) (π (closedLoopTraj f π x₀ t))) := fun t ↦
    measurable_const.mul (hr_meas.comp ((htraj_meas t).prodMk (hπ_meas.comp (htraj_meas t))))
  have hsum_meas : ∀ N : ℕ, Measurable (fun x₀ ↦ ∑ t ∈ Finset.range N,
      γ ^ t * r (closedLoopTraj f π x₀ t) (π (closedLoopTraj f π x₀ t))) := fun N ↦
    Finset.measurable_sum (Finset.range N) fun t _ ↦ hterm_meas t
  have htend : ∀ x₀, Filter.Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range N,
      γ ^ t * r (closedLoopTraj f π x₀ t) (π (closedLoopTraj f π x₀ t))) Filter.atTop
      (nhds (∑' t : ℕ, γ ^ t * r (closedLoopTraj f π x₀ t) (π (closedLoopTraj f π x₀ t)))) :=
    fun x₀ ↦ (summable_discounted_reward f r hγ0 hγ1 hr π x₀).hasSum.tendsto_sum_nat
  have hmeas : Measurable (fun x₀ ↦
      ∑' t : ℕ, γ ^ t * r (closedLoopTraj f π x₀ t) (π (closedLoopTraj f π x₀ t))) :=
    measurable_of_tendsto_metrizable hsum_meas (tendsto_pi_nhds.mpr htend)
  refine MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable (B / (1 - γ))
    (Filter.Eventually.of_forall fun x₀ ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_tsum_discounted_reward_le f r hγ0 hγ1 hr π x₀

/-- Upper bound on the magnitude of `discountedReturn` under any finite initial measure `μ`. -/
theorem abs_discountedReturn_le {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    {γ B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr : ∀ x a, |r x a| ≤ B)
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) [MeasureTheory.IsFiniteMeasure μ]
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    |discountedReturn f r γ μ π| ≤ (B / (1 - γ)) * μ.real Set.univ := by
  rw [discountedReturn_def, ← Real.norm_eq_abs]
  refine MeasureTheory.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x₀ ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_tsum_discounted_reward_le f r hγ0 hγ1 hr π x₀

/-- Under an initial probability distribution `μ`, `|discountedReturn f r γ μ π| ≤ B / (1 - γ)`. -/
theorem abs_discountedReturn_le_of_isProbabilityMeasure {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    {γ B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr : ∀ x a, |r x a| ≤ B)
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) [MeasureTheory.IsProbabilityMeasure μ]
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    |discountedReturn f r γ μ π| ≤ B / (1 - γ) := by
  simpa using abs_discountedReturn_le f r hγ0 hγ1 hr μ π

/-- Return magnitude bound on an `f`-invariant set `X` under `μ`-a.e. initial membership. -/
theorem abs_discountedReturn_le_on {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    {γ B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hf : ∀ x ∈ X, ∀ a ∈ U, f x a ∈ X)
    (hr : ∀ x ∈ X, ∀ a ∈ U, |r x a| ≤ B) (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))
    [MeasureTheory.IsFiniteMeasure μ] (hμ : ∀ᵐ x₀ ∂μ, x₀ ∈ X)
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hπ : ∀ x ∈ X, π x ∈ U) :
    |discountedReturn f r γ μ π| ≤ (B / (1 - γ)) * μ.real Set.univ := by
  rw [discountedReturn_def, ← Real.norm_eq_abs]
  refine MeasureTheory.norm_integral_le_of_norm_le_const (hμ.mono fun x₀ hx₀ ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_tsum_discounted_reward_le_on f r X U hγ0 hγ1 hf hr π hπ hx₀

/-- Probability-measure return bound on an `f`-invariant set `X`. -/
theorem abs_discountedReturn_le_on_of_isProbabilityMeasure {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    {γ B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hf : ∀ x ∈ X, ∀ a ∈ U, f x a ∈ X)
    (hr : ∀ x ∈ X, ∀ a ∈ U, |r x a| ≤ B) (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))
    [MeasureTheory.IsProbabilityMeasure μ] (hμ : ∀ᵐ x₀ ∂μ, x₀ ∈ X)
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hπ : ∀ x ∈ X, π x ∈ U) :
    |discountedReturn f r γ μ π| ≤ B / (1 - γ) := by
  simpa using abs_discountedReturn_le_on f r X U hγ0 hγ1 hf hr μ hμ π hπ

/-- Predicate stating that `θStar : M.Params` maximizes `mlpReturn M f r γ μ`. -/
@[expose] def IsOptimalPolicy {L : ℕ} (M : EuclideanMLP L)
    (f : EuclideanSpace ℝ (Fin (M.width 0)) → EuclideanSpace ℝ (Fin (M.width (Fin.last L))) →
      EuclideanSpace ℝ (Fin (M.width 0)))
    (r : EuclideanSpace ℝ (Fin (M.width 0)) → EuclideanSpace ℝ (Fin (M.width (Fin.last L))) → ℝ)
    (γ : ℝ) (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (M.width 0))))
    (θStar : M.Params) : Prop :=
  ∀ θ : M.Params, mlpReturn M f r γ μ θ ≤ mlpReturn M f r γ μ θStar

/-- Definitional characterization of `IsOptimalPolicy`. -/
theorem IsOptimalPolicy_def {L : ℕ} (M : EuclideanMLP L)
    (f : EuclideanSpace ℝ (Fin (M.width 0)) → EuclideanSpace ℝ (Fin (M.width (Fin.last L))) →
      EuclideanSpace ℝ (Fin (M.width 0)))
    (r : EuclideanSpace ℝ (Fin (M.width 0)) → EuclideanSpace ℝ (Fin (M.width (Fin.last L))) → ℝ)
    (γ : ℝ) (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (M.width 0))))
    (θStar : M.Params) :
    IsOptimalPolicy M f r γ μ θStar ↔
      ∀ θ : M.Params, mlpReturn M f r γ μ θ ≤ mlpReturn M f r γ μ θStar :=
  Iff.rfl

/-- Non-degenerate witness inhabiting `IsOptimalPolicy` with a depth-`1`, width-`2` ReLU network,
discount factor `γ ∈ (0, 1)`, bounded reward `|r x a| ≤ 1`, and a probability measure `μ`. -/
theorem isOptimalPolicy_nonvacuity_witness :
    ∃ (M : EuclideanMLP 1)
      (f : EuclideanSpace ℝ (Fin (M.width 0)) →
        EuclideanSpace ℝ (Fin (M.width (Fin.last 1))) →
        EuclideanSpace ℝ (Fin (M.width 0)))
      (r : EuclideanSpace ℝ (Fin (M.width 0)) →
        EuclideanSpace ℝ (Fin (M.width (Fin.last 1))) → ℝ)
      (γ : ℝ)
      (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (M.width 0))))
      (θStar : M.Params),
      M.width = (fun _ ↦ 2) ∧ 0 < γ ∧ γ < 1 ∧ MeasureTheory.IsProbabilityMeasure μ ∧
        (∀ x a, |r x a| ≤ 1) ∧ IsOptimalPolicy M f r γ μ θStar := by
  let M : EuclideanMLP 1 := { width := fun _ ↦ 2, activation := fun _ ↦ Real.relu }
  let f : EuclideanSpace ℝ (Fin (M.width 0)) →
      EuclideanSpace ℝ (Fin (M.width (Fin.last 1))) →
      EuclideanSpace ℝ (Fin (M.width 0)) := fun _ _ ↦ 0
  let r : EuclideanSpace ℝ (Fin (M.width 0)) →
      EuclideanSpace ℝ (Fin (M.width (Fin.last 1))) → ℝ := fun _ a ↦ -min (‖a‖ ^ 2) 1
  let μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (M.width 0))) :=
    MeasureTheory.Measure.dirac (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))
  let θStar : M.Params := fun _ ↦ (0, 0)
  refine ⟨M, f, r, 1 / 2, μ, θStar, rfl, by norm_num, by norm_num,
    MeasureTheory.Measure.dirac.isProbabilityMeasure, ?_, ?_⟩
  · intro x a
    have hnn : 0 ≤ min (‖a‖ ^ 2) (1 : ℝ) := le_min (sq_nonneg _) zero_le_one
    rw [abs_neg, abs_of_nonneg hnn]
    exact min_le_right _ _
  · intro θ
    have hstar_pi : ∀ x, neuralPolicy M θStar x = 0 := by
      intro x
      rw [neuralPolicy_succ]
      change EuclideanSpace.compMap Real.relu
        (WithLp.toLp 2 ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
          M.evalPrefix θStar x (Fin.last 0).castSucc) + 0) = 0
      rw [Matrix.zero_mulVec, add_zero]
      exact EuclideanSpace.compMap_zero_of_map_zero Real.relu_zero
    have hstar_ret : mlpReturn M f r (1 / 2) μ θStar = 0 := by
      rw [mlpReturn_def, discountedReturn_def]
      have hterm : ∀ x₀ t, (1 / 2 : ℝ) ^ t *
          r (closedLoopTraj f (neuralPolicy M θStar) x₀ t)
            (neuralPolicy M θStar (closedLoopTraj f (neuralPolicy M θStar) x₀ t)) = 0 := by
        intro x₀ t
        rw [hstar_pi]
        simp [r]
      simp_rw [hterm]
      simp
    rw [hstar_ret, mlpReturn_def, discountedReturn_def]
    refine MeasureTheory.integral_nonpos fun x₀ ↦ tsum_nonpos fun t ↦ ?_
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (neg_nonpos.mpr (le_min (sq_nonneg _) zero_le_one))

end DiscountedReturn

/-! ### 2. Second-Order OBD Pruning Criterion (`eq:activ-loss`, `eq:obd-saliency`) -/

section FrobeniusPruning

open scoped Matrix.Norms.Frobenius

/-- Pre-activation output change `E_ℓ(W, W_hat) = ‖(W - W_hat) X_batch‖_F^2` measured in the
Frobenius norm on an input mini-batch `X_batch`. -/
@[expose] noncomputable def activationLoss {dOut dIn N : ℕ}
    (W W_hat : Matrix (Fin dOut) (Fin dIn) ℝ)
    (X_batch : Matrix (Fin dIn) (Fin N) ℝ) : ℝ :=
  ‖(W - W_hat) * X_batch‖ ^ 2

/-- Definitional unfolding of `activationLoss`. -/
theorem activationLoss_def {dOut dIn N : ℕ}
    (W W_hat : Matrix (Fin dOut) (Fin dIn) ℝ)
    (X_batch : Matrix (Fin dIn) (Fin N) ℝ) :
    activationLoss W W_hat X_batch = ‖(W - W_hat) * X_batch‖ ^ 2 :=
  rfl

/-- `activationLoss` is everywhere nonnegative. -/
theorem activationLoss_nonneg {dOut dIn N : ℕ}
    (W W_hat : Matrix (Fin dOut) (Fin dIn) ℝ)
    (X_batch : Matrix (Fin dIn) (Fin N) ℝ) :
    0 ≤ activationLoss W W_hat X_batch :=
  sq_nonneg _

/-- `activationLoss` vanishes when `W_hat = W`. -/
@[simp]
theorem activationLoss_self {dOut dIn N : ℕ}
    (W : Matrix (Fin dOut) (Fin dIn) ℝ)
    (X_batch : Matrix (Fin dIn) (Fin N) ℝ) :
    activationLoss W W X_batch = 0 := by
  simp [activationLoss_def]

/-- Perturbing `W` to `W + δW` gives `activationLoss W (W + δW) X_batch = ‖δW * X_batch‖_F^2`. -/
theorem activationLoss_perturb {dOut dIn N : ℕ}
    (W δW : Matrix (Fin dOut) (Fin dIn) ℝ)
    (X_batch : Matrix (Fin dIn) (Fin N) ℝ) :
    activationLoss W (W + δW) X_batch = ‖δW * X_batch‖ ^ 2 := by
  rw [activationLoss_def, show W - (W + δW) = -δW by abel, Matrix.neg_mul, norm_neg]

/-- Entrywise Frobenius-norm squared identity for `activationLoss`. -/
theorem activationLoss_eq_sum_sq {dOut dIn N : ℕ}
    (W W_hat : Matrix (Fin dOut) (Fin dIn) ℝ)
    (X_batch : Matrix (Fin dIn) (Fin N) ℝ) :
    activationLoss W W_hat X_batch =
      ∑ i : Fin dOut, ∑ j : Fin N, ((W - W_hat) * X_batch) i j ^ 2 := by
  rw [activationLoss_def, Matrix.frobenius_norm_def]
  set S : ℝ := ∑ i : Fin dOut, ∑ j : Fin N, ‖((W - W_hat) * X_batch) i j‖ ^ (2 : ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  have hexp : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [hexp, Real.rpow_one]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- Directional first derivative along `t ↦ W + t • δW` showing that `t ↦ E(W, W + t • δW)` has
derivative `2 t ‖δW X_batch‖_F^2`. -/
theorem hasDerivAt_activationLoss_line {dOut dIn N : ℕ}
    (W δW : Matrix (Fin dOut) (Fin dIn) ℝ)
    (X_batch : Matrix (Fin dIn) (Fin N) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ activationLoss W (W + s • δW) X_batch)
      (2 * t * ‖δW * X_batch‖ ^ 2) t := by
  have hfun : (fun s : ℝ ↦ activationLoss W (W + s • δW) X_batch) =
      fun s : ℝ ↦ s ^ 2 * ‖δW * X_batch‖ ^ 2 := by
    funext s
    rw [activationLoss_perturb, Matrix.smul_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hfun]
  simpa using (hasDerivAt_pow 2 t).mul_const (‖δW * X_batch‖ ^ 2)

/-- Directional second derivative along `t ↦ W + t • δW`, showing
`d²/dt² E(W, W + t • δW) = 2 ‖δW X_batch‖_F^2`. -/
theorem secondDeriv_activationLoss_line {dOut dIn N : ℕ}
    (W δW : Matrix (Fin dOut) (Fin dIn) ℝ)
    (X_batch : Matrix (Fin dIn) (Fin N) ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ deriv (fun s : ℝ ↦ activationLoss W (W + s • δW) X_batch) u)
      (2 * ‖δW * X_batch‖ ^ 2) t := by
  have hderiv : (fun u : ℝ ↦ deriv (fun s : ℝ ↦ activationLoss W (W + s • δW) X_batch) u) =
      fun u : ℝ ↦ (2 * ‖δW * X_batch‖ ^ 2) * u := by
    funext u
    rw [(hasDerivAt_activationLoss_line W δW X_batch u).deriv]
    ring
  rw [hderiv]
  simpa using (hasDerivAt_id t).const_mul (2 * ‖δW * X_batch‖ ^ 2)

/-- Exact second-order Taylor identity:
`E(W, W + δW) = (1 / 2) * (d²/dt²|_{t=0} E(W, W + t • δW))`. -/
theorem activationLoss_eq_half_secondDeriv {dOut dIn N : ℕ}
    (W δW : Matrix (Fin dOut) (Fin dIn) ℝ)
    (X_batch : Matrix (Fin dIn) (Fin N) ℝ) :
    activationLoss W (W + δW) X_batch =
      (1 / 2 : ℝ) *
        deriv (fun u : ℝ ↦ deriv (fun s : ℝ ↦ activationLoss W (W + s • δW) X_batch) u) 0 := by
  rw [(secondDeriv_activationLoss_line W δW X_batch 0).deriv, activationLoss_perturb]
  ring

/-- Block-diagonal layer Hessian `H_ℓ = I_{dOut} ⊗ (2 X_batch X_batchᵀ)` of `activationLoss`. -/
@[expose] noncomputable def layerHessian (dOut : ℕ) {dIn N : ℕ}
    (X_batch : Matrix (Fin dIn) (Fin N) ℝ) :
    Matrix (Fin dOut × Fin dIn) (Fin dOut × Fin dIn) ℝ :=
  fun p q ↦ if p.1 = q.1 then 2 * (X_batch * X_batchᵀ) p.2 q.2 else 0

/-- Definitional unfolding of `layerHessian`. -/
theorem layerHessian_def (dOut : ℕ) {dIn N : ℕ} (X_batch : Matrix (Fin dIn) (Fin N) ℝ) :
    layerHessian dOut X_batch =
      fun p q ↦ if p.1 = q.1 then 2 * (X_batch * X_batchᵀ) p.2 q.2 else 0 := rfl

/-- Diagonal entries of `layerHessian` equal `2 ∑_j X_{qj}^2`. -/
theorem layerHessian_diag {dOut dIn N : ℕ} (X_batch : Matrix (Fin dIn) (Fin N) ℝ)
    (p : Fin dOut) (q : Fin dIn) :
    layerHessian dOut X_batch (p, q) (p, q) = 2 * ∑ j : Fin N, X_batch q j ^ 2 := by
  simp [layerHessian, Matrix.mul_apply, sq]

/-- `layerHessian dOut X_batch` is symmetric. -/
theorem layerHessian_isSymm (dOut : ℕ) {dIn N : ℕ} (X_batch : Matrix (Fin dIn) (Fin N) ℝ) :
    (layerHessian dOut X_batch).IsSymm := by
  ext p q; simp only [Matrix.transpose_apply, layerHessian, eq_comm (a := p.1) (b := q.1)]
  split_ifs <;> simp [Matrix.mul_apply, mul_comm]

private theorem two_mul_mat_eq_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    2 * A = (2 : ℝ) • A := by rw [two_mul A, two_smul]

private theorem row_quadForm_eq {dIn N : ℕ} (w : Fin dIn → ℝ)
    (X_batch : Matrix (Fin dIn) (Fin N) ℝ) :
    dotProduct w (((2 : ℝ) • (X_batch * X_batchᵀ)) *ᵥ w) =
      2 * ∑ j : Fin N, (∑ r : Fin dIn, w r * X_batch r j) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, sq]
  trans ∑ r : Fin dIn, ∑ j : Fin N, ∑ s : Fin dIn,
      2 * ((w r * X_batch r j) * (w s * X_batch s j))
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [← Finset.mul_sum]; refine congrArg (2 * ·) ?_; rw [Finset.sum_mul]

/-- Quadratic-form identity `E(W, W + δW) = (1 / 2) vec(δW)ᵀ H_ℓ vec(δW)`. -/
theorem activationLoss_eq_half_quadForm_layerHessian {dOut dIn N : ℕ}
    (W δW : Matrix (Fin dOut) (Fin dIn) ℝ) (X_batch : Matrix (Fin dIn) (Fin N) ℝ) :
    activationLoss W (W + δW) X_batch =
      (1 / 2 : ℝ) * dotProduct (fun pq : Fin dOut × Fin dIn ↦ δW pq.1 pq.2)
        (layerHessian dOut X_batch *ᵥ fun pq : Fin dOut × Fin dIn ↦ δW pq.1 pq.2) := by
  have hrhs : dotProduct (fun pq : Fin dOut × Fin dIn ↦ δW pq.1 pq.2)
      (layerHessian dOut X_batch *ᵥ fun pq : Fin dOut × Fin dIn ↦ δW pq.1 pq.2) =
      ∑ i : Fin dOut, dotProduct (δW i) (((2 : ℝ) • (X_batch * X_batchᵀ)) *ᵥ δW i) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, layerHessian,
      Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ congrArg (δW i r * ·) ?_
    rw [Finset.sum_comm]; simp
  rw [hrhs, activationLoss_eq_sum_sq]; simp_rw [row_quadForm_eq, ← Finset.mul_sum]
  rw [← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.mul_apply]

/-- Second directional derivative along `t ↦ W + t • δW` equals the `layerHessian` form. -/
theorem secondDeriv_activationLoss_line_eq_quadForm {dOut dIn N : ℕ}
    (W δW : Matrix (Fin dOut) (Fin dIn) ℝ) (X_batch : Matrix (Fin dIn) (Fin N) ℝ) (t : ℝ) :
    deriv (fun u : ℝ ↦ deriv (fun s : ℝ ↦ activationLoss W (W + s • δW) X_batch) u) t =
      dotProduct (fun pq : Fin dOut × Fin dIn ↦ δW pq.1 pq.2)
        (layerHessian dOut X_batch *ᵥ fun pq : Fin dOut × Fin dIn ↦ δW pq.1 pq.2) := by
  rw [(secondDeriv_activationLoss_line W δW X_batch t).deriv, ← activationLoss_perturb W δW,
    activationLoss_eq_half_quadForm_layerHessian]; ring

/-- Block-diagonal inverse of `layerHessian` when `X_batch * X_batchᵀ` is nonsingular. -/
theorem layerHessian_inv_apply {dOut dIn N : ℕ}
    (X_batch : Matrix (Fin dIn) (Fin N) ℝ) (hdet : IsUnit (X_batch * X_batchᵀ).det)
    (p q : Fin dOut × Fin dIn) :
    (layerHessian dOut X_batch)⁻¹ p q =
      if p.1 = q.1 then
        (2 * (X_batch * X_batchᵀ) : Matrix (Fin dIn) (Fin dIn) ℝ)⁻¹ p.2 q.2
      else 0 := by
  set M : Matrix (Fin dIn) (Fin dIn) ℝ := (2 : ℝ) • (X_batch * X_batchᵀ)
  have hMdet : IsUnit M.det := by
    rw [Matrix.det_smul]; exact (Ne.isUnit (by positivity)).mul hdet
  let B : Matrix (Fin dOut × Fin dIn) (Fin dOut × Fin dIn) ℝ :=
    fun a b ↦ if a.1 = b.1 then M⁻¹ a.2 b.2 else 0
  have hmul : layerHessian dOut X_batch * B = 1 := by
    ext a b; rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp only [layerHessian, B]
    have hrow : ∀ i : Fin dOut, (∑ s : Fin dIn, (if a1 = i then 2 * (X_batch * X_batchᵀ) a2 s
        else 0) * (if i = b1 then M⁻¹ s b2 else 0)) =
        if a1 = i then if i = b1 then (M * M⁻¹) a2 b2 else 0 else 0 := by
      intro i; split_ifs <;> simp [M, Matrix.mul_apply]
    simp_rw [hrow]; rw [Matrix.mul_nonsing_inv M hMdet]
    by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;>
      simp [Matrix.one_apply, h1, h2, Prod.ext_iff]
  rw [Matrix.inv_eq_right_inv hmul, two_mul_mat_eq_smul]

/-- Sets entry `(p, q)` of a weight matrix `W` to `0` while preserving all other entries. -/
@[expose] def zeroEntry {dOut dIn : ℕ} (W : Matrix (Fin dOut) (Fin dIn) ℝ)
    (p : Fin dOut) (q : Fin dIn) : Matrix (Fin dOut) (Fin dIn) ℝ :=
  fun i j ↦ if i = p ∧ j = q then 0 else W i j

/-- Definitional unfolding of `zeroEntry`. -/
theorem zeroEntry_def {dOut dIn : ℕ} (W : Matrix (Fin dOut) (Fin dIn) ℝ)
    (p : Fin dOut) (q : Fin dIn) :
    zeroEntry W p q = fun i j ↦ if i = p ∧ j = q then 0 else W i j := rfl

/-- Evaluating `zeroEntry W p q` at the pruned coordinate `(p, q)` gives `0`. -/
@[simp]
theorem zeroEntry_apply_self {dOut dIn : ℕ} (W : Matrix (Fin dOut) (Fin dIn) ℝ)
    (p : Fin dOut) (q : Fin dIn) : zeroEntry W p q p q = 0 := by simp [zeroEntry]

/-- Evaluating `zeroEntry W p q` at any coordinate `(i, j) ≠ (p, q)` preserves `W i j`. -/
@[simp]
theorem zeroEntry_apply_ne {dOut dIn : ℕ} (W : Matrix (Fin dOut) (Fin dIn) ℝ)
    (p : Fin dOut) (q : Fin dIn) {i : Fin dOut} {j : Fin dIn} (h : i ≠ p ∨ j ≠ q) :
    zeroEntry W p q i j = W i j := by
  have hnot : ¬ (i = p ∧ j = q) := fun ⟨hi, hj⟩ ↦ h.elim (· hi) (· hj)
  simp [zeroEntry, hnot]

/-- Subtracting `W` from `zeroEntry W p q` yields `Matrix.single p q (-W p q)`. -/
@[simp]
theorem zeroEntry_sub_self {dOut dIn : ℕ} (W : Matrix (Fin dOut) (Fin dIn) ℝ)
    (p : Fin dOut) (q : Fin dIn) :
    zeroEntry W p q - W = Matrix.single p q (-W p q) := by
  ext i j; change zeroEntry W p q i j - W i j = Matrix.single p q (-W p q) i j
  simp [zeroEntry_def, Matrix.single_apply]; split_ifs <;> simp_all

/-- Predicate expressing that `W_hat` is obtained from `W` by zeroing a subset of entries. -/
@[expose] def IsEntryZeroingPruning {dOut dIn : ℕ}
    (W_hat W : Matrix (Fin dOut) (Fin dIn) ℝ) : Prop :=
  ∀ i j, W_hat i j = W i j ∨ W_hat i j = 0

/-- Definitional characterization of `IsEntryZeroingPruning`. -/
theorem IsEntryZeroingPruning_def {dOut dIn : ℕ}
    (W_hat W : Matrix (Fin dOut) (Fin dIn) ℝ) :
    IsEntryZeroingPruning W_hat W ↔ ∀ i j, W_hat i j = W i j ∨ W_hat i j = 0 := Iff.rfl

/-- Zeroing a single weight `(p, q)` produces a valid entry-zeroing pruning of `W`. -/
theorem zeroEntry_isEntryZeroingPruning {dOut dIn : ℕ}
    (W : Matrix (Fin dOut) (Fin dIn) ℝ) (p : Fin dOut) (q : Fin dIn) :
    IsEntryZeroingPruning (zeroEntry W p q) W := by
  intro i j; by_cases h : i = p ∧ j = q
  · right; simp [zeroEntry, h]
  · left; simp [zeroEntry, h]

/-- Exact pre-activation loss incurred by pruning a single weight `(p, q)` to zero. -/
theorem activationLoss_zeroEntry {dOut dIn N : ℕ}
    (W : Matrix (Fin dOut) (Fin dIn) ℝ) (p : Fin dOut) (q : Fin dIn)
    (X_batch : Matrix (Fin dIn) (Fin N) ℝ) :
    activationLoss W (zeroEntry W p q) X_batch =
      W p q ^ 2 * ∑ j : Fin N, X_batch q j ^ 2 := by
  rw [activationLoss_eq_sum_sq]
  have hsub : W - zeroEntry W p q = Matrix.single p q (W p q) := by
    ext i j; change W i j - zeroEntry W p q i j = Matrix.single p q (W p q) i j
    simp [zeroEntry_def, Matrix.single_apply]; split_ifs <;> simp_all
  rw [hsub]
  have hmul : ∀ (i : Fin dOut) (j : Fin N),
      (Matrix.single p q (W p q) * X_batch) i j = if i = p then W p q * X_batch q j else 0 := by
    intro i j; simp only [Matrix.mul_apply, Matrix.single_apply]
    rcases eq_or_ne i p with rfl | hi
    · simp
    · simp [hi, hi.symm]
  simp_rw [hmul]; rw [Finset.sum_eq_single p]
  · simp [mul_pow, ← Finset.mul_sum]
  · intro i _ hi; simp [hi]
  · intro hp; exact absurd (Finset.mem_univ p) hp

end FrobeniusPruning

section OBDSaliency

/-- Optimal Brain Damage (OBD) saliency score `ΔE_q = w_q^2 / (2 h_q)`. -/
@[expose] noncomputable def obdSaliency (w hDiag : ℝ) : ℝ := w ^ 2 / (2 * hDiag)

/-- Definitional unfolding of `obdSaliency`. -/
theorem obdSaliency_def (w hDiag : ℝ) : obdSaliency w hDiag = w ^ 2 / (2 * hDiag) := rfl

/-- `obdSaliency` is nonnegative whenever `0 ≤ hDiag`. -/
theorem obdSaliency_nonneg {w hDiag : ℝ} (hh : 0 ≤ hDiag) : 0 ≤ obdSaliency w hDiag := by
  rw [obdSaliency_def]; positivity

/-- `obdSaliency` is strictly positive for any nonzero weight `w ≠ 0` when `0 < hDiag`. -/
theorem obdSaliency_pos {w hDiag : ℝ} (hw : w ≠ 0) (hh : 0 < hDiag) : 0 < obdSaliency w hDiag := by
  rw [obdSaliency_def]; positivity

/-- Pruning a zero weight incurs zero OBD saliency. -/
@[simp]
theorem obdSaliency_zero (hDiag : ℝ) : obdSaliency 0 hDiag = 0 := by simp [obdSaliency_def]

/-- Under the diagonal Hessian approximation `hDiag = (2 ∑_j X_{qj}^2)⁻¹`, OBD saliency equals
`activationLoss W (zeroEntry W p q) X_batch`. -/
theorem obdSaliency_diag_eq_activationLoss_zeroEntry {dOut dIn N : ℕ}
    (W : Matrix (Fin dOut) (Fin dIn) ℝ) (p : Fin dOut) (q : Fin dIn)
    (X_batch : Matrix (Fin dIn) (Fin N) ℝ) (hX : ∑ j : Fin N, X_batch q j ^ 2 ≠ 0) :
    obdSaliency (W p q) (2 * ∑ j : Fin N, X_batch q j ^ 2)⁻¹ =
      activationLoss W (zeroEntry W p q) X_batch := by
  rw [obdSaliency_def, activationLoss_zeroEntry]; field_simp [hX]

/-- Inverse-Hessian OBD saliency lower bound for any perturbation `(W + δW) p q = 0`. -/
theorem obdSaliency_layerHessian_le_activationLoss {dOut dIn N : ℕ}
    (W δW : Matrix (Fin dOut) (Fin dIn) ℝ) (p : Fin dOut) (q : Fin dIn)
    (X_batch : Matrix (Fin dIn) (Fin N) ℝ) (hdet : IsUnit (X_batch * X_batchᵀ).det)
    (hzero : (W + δW) p q = 0) :
    0 < (layerHessian dOut X_batch)⁻¹ (p, q) (p, q) ∧
      obdSaliency (W p q) ((layerHessian dOut X_batch)⁻¹ (p, q) (p, q)) ≤
        activationLoss W (W + δW) X_batch := by
  set M : Matrix (Fin dIn) (Fin dIn) ℝ := (2 : ℝ) • (X_batch * X_batchᵀ)
  have hMdet : IsUnit M.det := by
    rw [Matrix.det_smul]; exact (Ne.isUnit (by positivity)).mul hdet
  have hMsymm : M.IsSymm := by ext r s; simp [M, Matrix.mul_apply, mul_comm]
  have hquad_nn : ∀ v : Fin dIn → ℝ, 0 ≤ dotProduct v (M *ᵥ v) := fun v ↦ by
    rw [row_quadForm_eq]; positivity
  set u : Fin dIn → ℝ := M⁻¹ *ᵥ Pi.single q 1
  have hMu : M *ᵥ u = Pi.single q 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hMdet, Matrix.one_mulVec]
  have huq : (layerHessian dOut X_batch)⁻¹ (p, q) (p, q) = u q := by
    rw [layerHessian_inv_apply X_batch hdet (p, q) (p, q), two_mul_mat_eq_smul]
    simp only [↓reduceIte]; dsimp [u]; rw [Matrix.mulVec_apply, dotProduct_single, mul_one]; rfl
  have hdot_u : dotProduct u (M *ᵥ u) = u q := by rw [hMu, dotProduct_single, mul_one]
  have huq_pos : 0 < u q := by
    refine lt_of_le_of_ne (hdot_u ▸ hquad_nn u) (fun h0 ↦ ?_)
    have hsum0 : ∑ j : Fin N, (∑ r : Fin dIn, u r * X_batch r j) ^ 2 = 0 := by
      linarith [hdot_u ▸ row_quadForm_eq u X_batch, h0]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _] at hsum0
    have hq0 : (M *ᵥ u) q = 0 := by
      simp only [M, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.transpose_apply]
      have hswap : (∑ x : Fin dIn, 2 * (∑ j : Fin N, X_batch q j * X_batch x j) * u x) =
          2 * ∑ j : Fin N, X_batch q j * ∑ x : Fin dIn, u x * X_batch x j := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hswap]; simp [sq_eq_zero_iff.mp (hsum0 _ (Finset.mem_univ _))]
    have hq1 : (M *ᵥ u) q = 1 := by rw [hMu]; simp
    linarith
  refine ⟨huq ▸ huq_pos, ?_⟩; rw [huq]
  set δw : Fin dIn → ℝ := δW p; set c : ℝ := W p q / u q
  have hδwq : δw q = -W p q := by linarith [show W p q + δW p q = 0 from hzero]
  have hdot_δw : dotProduct δw (M *ᵥ u) = -W p q := by
    rw [hMu, dotProduct_single, mul_one, hδwq]
  have hdot_uδw : dotProduct u (M *ᵥ δw) = -W p q := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMsymm.eq, dotProduct_comm, hdot_δw]
  have hexp : 0 ≤ dotProduct (δw + c • u) (M *ᵥ (δw + c • u)) := hquad_nn (δw + c • u)
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hdot_δw, hdot_uδw, hdot_u] at hexp
  have hrow_obd : obdSaliency (W p q) (u q) ≤ (1 / 2 : ℝ) * dotProduct δw (M *ᵥ δw) := by
    rw [obdSaliency_def]; have hne : u q ≠ 0 := huq_pos.ne'
    have hid : (1 / 2 : ℝ) * dotProduct δw (M *ᵥ δw) - W p q ^ 2 / (2 * u q) =
        (1 / 2 : ℝ) * (dotProduct δw (M *ᵥ δw) + c * -W p q +
          (c * -W p q + c * (c * u q))) := by dsimp [c]; field_simp; ring
    linarith
  have hact : activationLoss W (W + δW) X_batch =
      ∑ i : Fin dOut, (1 / 2 : ℝ) * dotProduct (δW i) (M *ᵥ δW i) := by
    rw [activationLoss_eq_sum_sq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [row_quadForm_eq (δW i) X_batch, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.mul_apply]
  rw [hact]
  exact hrow_obd.trans (Finset.single_le_sum
    (fun i _ ↦ mul_nonneg (by norm_num) (hquad_nn (δW i))) (Finset.mem_univ p))

/-- Single-weight pruning specialization of `obdSaliency_layerHessian_le_activationLoss`. -/
theorem obdSaliency_layerHessian_le_activationLoss_zeroEntry {dOut dIn N : ℕ}
    (W : Matrix (Fin dOut) (Fin dIn) ℝ) (p : Fin dOut) (q : Fin dIn)
    (X_batch : Matrix (Fin dIn) (Fin N) ℝ) (hdet : IsUnit (X_batch * X_batchᵀ).det) :
    obdSaliency (W p q) ((layerHessian dOut X_batch)⁻¹ (p, q) (p, q)) ≤
      activationLoss W (zeroEntry W p q) X_batch := by
  have hadd : W + (zeroEntry W p q - W) = zeroEntry W p q := add_sub_cancel W _
  have h := (obdSaliency_layerHessian_le_activationLoss W (zeroEntry W p q - W)
    p q X_batch hdet (by simp)).2
  rwa [hadd] at h

/-- When `X_batch * X_batchᵀ` is diagonal and nonsingular, inverse-Hessian OBD saliency equals
`activationLoss W (zeroEntry W p q) X_batch`. -/
theorem obdSaliency_layerHessian_eq_activationLoss_zeroEntry_of_isDiag {dOut dIn N : ℕ}
    (W : Matrix (Fin dOut) (Fin dIn) ℝ) (p : Fin dOut) (q : Fin dIn)
    (X_batch : Matrix (Fin dIn) (Fin N) ℝ) (hdet : IsUnit (X_batch * X_batchᵀ).det)
    (hdiag : (X_batch * X_batchᵀ).IsDiag) :
    obdSaliency (W p q) ((layerHessian dOut X_batch)⁻¹ (p, q) (p, q)) =
      activationLoss W (zeroEntry W p q) X_batch := by
  set M : Matrix (Fin dIn) (Fin dIn) ℝ := (2 : ℝ) • (X_batch * X_batchᵀ)
  have hMdet : IsUnit M.det := by
    rw [Matrix.det_smul]; exact (Ne.isUnit (by positivity)).mul hdet
  have hMdiag : M.IsDiag := hdiag.smul 2
  have hprod : M q q * M⁻¹ q q = 1 := by
    have hMM : (M * M⁻¹) q q = 1 := by rw [Matrix.mul_nonsing_inv M hMdet]; simp
    rw [Matrix.mul_apply, Finset.sum_eq_single q
      (fun r _ hr ↦ by rw [hMdiag hr.symm, zero_mul])
      (fun hq ↦ absurd (Finset.mem_univ q) hq)] at hMM
    exact hMM
  have hMq : M q q = 2 * ∑ j : Fin N, X_batch q j ^ 2 := by simp [M, Matrix.mul_apply, sq]
  have hX : ∑ j : Fin N, X_batch q j ^ 2 ≠ 0 := by
    intro h0; have hne := left_ne_zero_of_mul_eq_one hprod
    rw [hMq, h0, mul_zero] at hne; exact hne rfl
  rw [layerHessian_inv_apply X_batch hdet (p, q) (p, q), two_mul_mat_eq_smul]
  simp only [↓reduceIte]; rw [eq_inv_of_mul_eq_one_right hprod, hMq]
  exact obdSaliency_diag_eq_activationLoss_zeroEntry W p q X_batch hX

/-- Non-degenerate witness inhabiting `obdSaliency` and the inverse-Hessian lower bound with a
nonzero weight matrix and nonsingular input Gram matrix. -/
theorem obdSaliency_nonvacuity_witness :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (X_batch : Matrix (Fin 2) (Fin 2) ℝ),
      W ≠ 0 ∧ IsUnit (X_batch * X_batchᵀ).det ∧
        0 < (layerHessian 2 X_batch)⁻¹ (0, 0) (0, 0) ∧
        0 < obdSaliency (W 0 0) ((layerHessian 2 X_batch)⁻¹ (0, 0) (0, 0)) ∧
        obdSaliency (W 0 0) ((layerHessian 2 X_batch)⁻¹ (0, 0) (0, 0)) ≤
          activationLoss W (zeroEntry W 0 0) X_batch := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![0, 1]]
  let X_batch : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hW : W ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    norm_num [W] at h0
  have hdet : IsUnit (X_batch * X_batchᵀ).det := by
    simp [X_batch]
  have hinv_pos : 0 < (layerHessian 2 X_batch)⁻¹ (0, 0) (0, 0) :=
    (obdSaliency_layerHessian_le_activationLoss W (zeroEntry W 0 0 - W) 0 0 X_batch hdet
      (by simp)).1
  have hobd_pos : 0 < obdSaliency (W 0 0) ((layerHessian 2 X_batch)⁻¹ (0, 0) (0, 0)) :=
    obdSaliency_pos (by norm_num [W]) hinv_pos
  have hobd_le : obdSaliency (W 0 0) ((layerHessian 2 X_batch)⁻¹ (0, 0) (0, 0)) ≤
      activationLoss W (zeroEntry W 0 0) X_batch :=
    obdSaliency_layerHessian_le_activationLoss_zeroEntry W 0 0 X_batch hdet
  exact ⟨W, X_batch, hW, hdet, hinv_pos, hobd_pos, hobd_le⟩

end OBDSaliency

/-! ### 3. Pruning Robustness Problem (`eq:control-bound`) -/

section RobustnessProblem

/-- Uniform control-error bound predicate on state space `X`. -/
@[expose] def SatisfiesControlErrorBound {L : ℕ} (M : EuclideanMLP L)
    (X : Set (EuclideanSpace ℝ (Fin (M.width 0)))) (θ θ_hat : M.Params) (B : ℝ) : Prop :=
  ∀ x ∈ X, ‖neuralPolicy M θ x - neuralPolicy M θ_hat x‖ ≤ B

/-- Definitional characterization of `SatisfiesControlErrorBound`. -/
theorem SatisfiesControlErrorBound_def {L : ℕ} (M : EuclideanMLP L)
    (X : Set (EuclideanSpace ℝ (Fin (M.width 0)))) (θ θ_hat : M.Params) (B : ℝ) :
    SatisfiesControlErrorBound M X θ θ_hat B ↔
      ∀ x ∈ X, ‖neuralPolicy M θ x - neuralPolicy M θ_hat x‖ ≤ B := Iff.rfl

/-- Monotonicity of `SatisfiesControlErrorBound` in the control-error budget `B`. -/
theorem SatisfiesControlErrorBound.mono {L : ℕ} {M : EuclideanMLP L}
    {X : Set (EuclideanSpace ℝ (Fin (M.width 0)))} {θ θ_hat : M.Params} {B₁ B₂ : ℝ}
    (h : SatisfiesControlErrorBound M X θ θ_hat B₁) (hB : B₁ ≤ B₂) :
    SatisfiesControlErrorBound M X θ θ_hat B₂ :=
  fun x hx ↦ (h x hx).trans hB

/-- If `X` is nonempty, any valid control-error budget `B` is nonnegative. -/
theorem SatisfiesControlErrorBound.nonneg {L : ℕ} {M : EuclideanMLP L}
    {X : Set (EuclideanSpace ℝ (Fin (M.width 0)))} {θ θ_hat : M.Params} {B : ℝ}
    (h : SatisfiesControlErrorBound M X θ θ_hat B)
    {x₀ : EuclideanSpace ℝ (Fin (M.width 0))} (hx₀ : x₀ ∈ X) : 0 ≤ B :=
  (norm_nonneg _).trans (h x₀ hx₀)

/-- Triangle inequality for `SatisfiesControlErrorBound` across sequential parameter updates. -/
theorem SatisfiesControlErrorBound.trans {L : ℕ} {M : EuclideanMLP L}
    {X : Set (EuclideanSpace ℝ (Fin (M.width 0)))} {θ₁ θ₂ θ₃ : M.Params} {B₁ B₂ : ℝ}
    (h₁ : SatisfiesControlErrorBound M X θ₁ θ₂ B₁)
    (h₂ : SatisfiesControlErrorBound M X θ₂ θ₃ B₂) :
    SatisfiesControlErrorBound M X θ₁ θ₃ (B₁ + B₂) := by
  intro x hx
  calc ‖neuralPolicy M θ₁ x - neuralPolicy M θ₃ x‖
      ≤ ‖neuralPolicy M θ₁ x - neuralPolicy M θ₂ x‖ +
        ‖neuralPolicy M θ₂ x - neuralPolicy M θ₃ x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ B₁ + B₂ := add_le_add (h₁ x hx) (h₂ x hx)

/-- One-step state transition deviation bound on `X`. -/
theorem oneStep_transition_deviation_le {L : ℕ} (M : EuclideanMLP L)
    (f : EuclideanSpace ℝ (Fin (M.width 0)) → EuclideanSpace ℝ (Fin (M.width (Fin.last L))) →
      EuclideanSpace ℝ (Fin (M.width 0)))
    (X : Set (EuclideanSpace ℝ (Fin (M.width 0)))) (θ θ_hat : M.Params) {Lu B : ℝ}
    (hf : ∀ x u₁ u₂, ‖f x u₁ - f x u₂‖ ≤ Lu * ‖u₁ - u₂‖) (hLu : 0 ≤ Lu)
    (hB : SatisfiesControlErrorBound M X θ θ_hat B)
    {x : EuclideanSpace ℝ (Fin (M.width 0))} (hx : x ∈ X) :
    ‖f x (neuralPolicy M θ x) - f x (neuralPolicy M θ_hat x)‖ ≤ Lu * B :=
  (hf x (neuralPolicy M θ x) (neuralPolicy M θ_hat x)).trans
    (mul_le_mul_of_nonneg_left (hB x hx) hLu)

end RobustnessProblem

end Papers.arxiv_2507_02953
