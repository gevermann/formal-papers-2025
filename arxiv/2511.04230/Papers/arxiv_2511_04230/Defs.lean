module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Fiedler, Alessandro Scagliotti,
   "Towards optimal control of ensembles of discrete-time systems", arXiv:2511.04230,
   https://arxiv.org/abs/2511.04230. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Topology.Semicontinuity.GammaRemarks
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Core Definitions and Standing Assumptions for Discrete-Time Ensemble Optimal Control

This module defines the discrete-time ensemble control dynamics, stage and terminal cost
functionals, ensemble average cost functional, value function, and standing regularity,
measurability, coercivity, and weak-convergence assumptions from Section 2–4 of
Fiedler and Scagliotti, *Towards optimal control of ensembles of discrete-time systems*
(`arXiv:2511.04230`).

## Main declarations

* `Papers.arxiv_2511_04230.extendControl`,
  `Papers.arxiv_2511_04230.stateTrajectorySeq`,
  `Papers.arxiv_2511_04230.stateTrajectory`: recursive discrete-time state trajectories
  $\phi_{\underline{u}, x_0}^\theta(n)$ for a control sequence $\underline{u} \in U^N$.
* `Papers.arxiv_2511_04230.totalCost0`, `Papers.arxiv_2511_04230.totalCost`: individual
  finite-horizon costs $J_N^0$ and $J_N$.
* `Papers.arxiv_2511_04230.avgCost`, `Papers.arxiv_2511_04230.valueFunc`: ensemble average
  cost functional $\bar{J}_N(\bar{x}_0, \underline{u}, \mu)$ and value function
  $\bar{V}_N(\bar{x}_0, \mu)$.
* `Papers.arxiv_2511_04230.TransitionContinuityAssump`,
  `Papers.arxiv_2511_04230.LossContinuityAssump`,
  `Papers.arxiv_2511_04230.MeasurabilityAssump`,
  `Papers.arxiv_2511_04230.StageCostCoercivityAssump`,
  `Papers.arxiv_2511_04230.AdditionalContinuityAssump`,
  `Papers.arxiv_2511_04230.IntegralTermsConvergenceAssump`: standing hypotheses of the paper.

## Source correspondence

* `main.tex` (`arXiv:2511.04230`):
  - Equation (1): `stateTrajectorySeq`, `stateTrajectory`
  - Equations (2)–(3): `totalCost0`, `totalCost`
  - Equations (5)–(7): `avgCost`, `valueFunc`
  - Assumption 1: `TransitionContinuityAssump`
  - Assumption 2: `LossContinuityAssump`
  - Assumption 3: `MeasurabilityAssump`
  - Assumption 4: `StageCostCoercivityAssump`
  - Assumption 5: `AdditionalContinuityAssump`
  - Assumption 6: `IntegralTermsConvergenceAssump`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_04230

/-! ### Discrete-Time Ensemble Dynamics and Trajectories -/

section Dynamics

variable {X U Θ : Type*}

/-- Extend a finite-horizon control sequence `u : Fin N → U` (`0 < N`) to `ℕ → U` by repeating
`u ⟨0, hN⟩` after step `N - 1`. Only values on `n < N` affect horizon-`N` trajectories. -/
def extendControl {N : ℕ} (hN : 0 < N) (u : Fin N → U) (n : ℕ) : U :=
  if h : n < N then u ⟨n, h⟩ else u ⟨0, hN⟩

/-- Unfolding lemma for `extendControl`. -/
theorem extendControl_def {N : ℕ} (hN : 0 < N) (u : Fin N → U) (n : ℕ) :
    extendControl hN u n = if h : n < N then u ⟨n, h⟩ else u ⟨0, hN⟩ :=
  rfl

/-- Evaluation of `extendControl` at an index `n < N`. -/
@[simp]
theorem extendControl_of_lt {N : ℕ} (hN : 0 < N) (u : Fin N → U) {n : ℕ} (hn : n < N) :
    extendControl hN u n = u ⟨n, hn⟩ :=
  dite_eq_left hn

/-- Recursive state trajectory `ϕ_{u, x₀}^θ : ℕ → X` driven by an infinite control sequence
`u : ℕ → U` starting from `x₀ : X` at parameter `θ : Θ`. -/
def stateTrajectorySeq (f : X → U → Θ → X) (u : ℕ → U) (x₀ : X) (θ : Θ) : ℕ → X
  | 0 => x₀
  | n + 1 => f (stateTrajectorySeq f u x₀ θ n) (u n) θ

/-- Initial state of `stateTrajectorySeq`. -/
@[simp]
theorem stateTrajectorySeq_zero (f : X → U → Θ → X) (u : ℕ → U) (x₀ : X) (θ : Θ) :
    stateTrajectorySeq f u x₀ θ 0 = x₀ :=
  rfl

/-- One-step recursion for `stateTrajectorySeq`. -/
@[simp]
theorem stateTrajectorySeq_succ (f : X → U → Θ → X) (u : ℕ → U) (x₀ : X) (θ : Θ) (n : ℕ) :
    stateTrajectorySeq f u x₀ θ (n + 1) = f (stateTrajectorySeq f u x₀ θ n) (u n) θ :=
  rfl

/-- State trajectory `ϕ_{u, x₀}^θ : ℕ → X` for a finite-horizon control sequence
`u : Fin N → U` (`0 < N`). -/
def stateTrajectory {N : ℕ} (hN : 0 < N) (f : X → U → Θ → X) (u : Fin N → U) (x₀ : X)
    (θ : Θ) (n : ℕ) : X :=
  stateTrajectorySeq f (extendControl hN u) x₀ θ n

/-- Definitional unfolding of `stateTrajectory`. -/
theorem stateTrajectory_def {N : ℕ} (hN : 0 < N) (f : X → U → Θ → X) (u : Fin N → U) (x₀ : X)
    (θ : Θ) (n : ℕ) :
    stateTrajectory hN f u x₀ θ n = stateTrajectorySeq f (extendControl hN u) x₀ θ n :=
  rfl

/-- Initial state of `stateTrajectory`. -/
@[simp]
theorem stateTrajectory_zero {N : ℕ} (hN : 0 < N) (f : X → U → Θ → X) (u : Fin N → U) (x₀ : X)
    (θ : Θ) :
    stateTrajectory hN f u x₀ θ 0 = x₀ :=
  rfl

/-- One-step recursion of `stateTrajectory` for `n < N`. -/
@[simp]
theorem stateTrajectory_succ_of_lt {N : ℕ} (hN : 0 < N) (f : X → U → Θ → X) (u : Fin N → U)
    (x₀ : X) (θ : Θ) {n : ℕ} (hn : n < N) :
    stateTrajectory hN f u x₀ θ (n + 1) =
      f (stateTrajectory hN f u x₀ θ n) (u ⟨n, hn⟩) θ := by
  simp [stateTrajectory_def, extendControl_of_lt hN u hn]

/-- Horizon-`M` state trajectories depend only on the first `M` control inputs. -/
theorem stateTrajectorySeq_congr_lt (f : X → U → Θ → X) {u₁ u₂ : ℕ → U} (x₀ : X) (θ : Θ)
    {M : ℕ} (hu : ∀ n < M, u₁ n = u₂ n) :
    stateTrajectorySeq f u₁ x₀ θ M = stateTrajectorySeq f u₂ x₀ θ M := by
  induction M with
  | zero => rfl
  | succ m ih =>
    simp only [stateTrajectorySeq_succ]
    rw [ih (fun n hn ↦ hu n (Nat.lt_succ_of_lt hn)), hu m (Nat.lt_succ_self m)]

end Dynamics

/-! ### Stage, Terminal, Individual, and Ensemble Average Cost Functionals -/

section Costs

variable {X U Θ : Type*}

/-- State- and parameter-dependent part `J_N^0(x₀, u, θ)` of the individual horizon-`N` cost
(excluding the pure-input penalty `ℓu`). -/
noncomputable def totalCost0 {N : ℕ} (hN : 0 < N) (f : X → U → Θ → X) (ℓ₀ : X → U → Θ → ℝ)
    (F_N : X → Θ → ℝ) (u : Fin N → U) (x₀ : X) (θ : Θ) : ℝ :=
  (∑ n : Fin N, ℓ₀ (stateTrajectory hN f u x₀ θ n) (u n) θ) +
    F_N (stateTrajectory hN f u x₀ θ N) θ

/-- Defining formula for `totalCost0`. -/
theorem totalCost0_def {N : ℕ} (hN : 0 < N) (f : X → U → Θ → X) (ℓ₀ : X → U → Θ → ℝ)
    (F_N : X → Θ → ℝ) (u : Fin N → U) (x₀ : X) (θ : Θ) :
    totalCost0 hN f ℓ₀ F_N u x₀ θ =
      (∑ n : Fin N, ℓ₀ (stateTrajectory hN f u x₀ θ n) (u n) θ) +
        F_N (stateTrajectory hN f u x₀ θ N) θ :=
  rfl

/-- Total individual horizon-`N` cost `J_N(x₀, u, θ)` for split stage cost
`ℓ(x, u, θ) = ℓu(u) + ℓ₀(x, u, θ)`. -/
noncomputable def totalCost {N : ℕ} (hN : 0 < N) (f : X → U → Θ → X) (ℓ₀ : X → U → Θ → ℝ)
    (ℓu : U → ℝ) (F_N : X → Θ → ℝ) (u : Fin N → U) (x₀ : X) (θ : Θ) : ℝ :=
  (∑ n : Fin N, (ℓu (u n) + ℓ₀ (stateTrajectory hN f u x₀ θ n) (u n) θ)) +
    F_N (stateTrajectory hN f u x₀ θ N) θ

/-- Defining formula for `totalCost`. -/
theorem totalCost_def {N : ℕ} (hN : 0 < N) (f : X → U → Θ → X) (ℓ₀ : X → U → Θ → ℝ)
    (ℓu : U → ℝ) (F_N : X → Θ → ℝ) (u : Fin N → U) (x₀ : X) (θ : Θ) :
    totalCost hN f ℓ₀ ℓu F_N u x₀ θ =
      (∑ n : Fin N, (ℓu (u n) + ℓ₀ (stateTrajectory hN f u x₀ θ n) (u n) θ)) +
        F_N (stateTrajectory hN f u x₀ θ N) θ :=
  rfl

/-- Decomposition of `totalCost` into the pure-control sum and `totalCost0`. -/
theorem totalCost_eq_sum_add_totalCost0 {N : ℕ} (hN : 0 < N) (f : X → U → Θ → X)
    (ℓ₀ : X → U → Θ → ℝ) (ℓu : U → ℝ) (F_N : X → Θ → ℝ) (u : Fin N → U) (x₀ : X) (θ : Θ) :
    totalCost hN f ℓ₀ ℓu F_N u x₀ θ =
      (∑ n : Fin N, ℓu (u n)) + totalCost0 hN f ℓ₀ F_N u x₀ θ := by
  simp only [totalCost_def, totalCost0_def, Finset.sum_add_distrib, add_assoc]

/-- Nonnegativity of `totalCost0` when `ℓ₀` and `F_N` are nonnegative. -/
theorem totalCost0_nonneg {N : ℕ} (hN : 0 < N) (f : X → U → Θ → X) {ℓ₀ : X → U → Θ → ℝ}
    {F_N : X → Θ → ℝ} (hℓ₀ : ∀ x u θ, 0 ≤ ℓ₀ x u θ) (hF : ∀ x θ, 0 ≤ F_N x θ)
    (u : Fin N → U) (x₀ : X) (θ : Θ) :
    0 ≤ totalCost0 hN f ℓ₀ F_N u x₀ θ := by
  rw [totalCost0_def]
  exact add_nonneg (Finset.sum_nonneg fun n _ ↦ hℓ₀ _ _ _) (hF _ _)

/-- Nonnegativity of `totalCost` when `ℓ₀`, `ℓu`, and `F_N` are nonnegative. -/
theorem totalCost_nonneg {N : ℕ} (hN : 0 < N) (f : X → U → Θ → X) {ℓ₀ : X → U → Θ → ℝ}
    {ℓu : U → ℝ} {F_N : X → Θ → ℝ} (hℓ₀ : ∀ x u θ, 0 ≤ ℓ₀ x u θ) (hℓu : ∀ u, 0 ≤ ℓu u)
    (hF : ∀ x θ, 0 ≤ F_N x θ) (u : Fin N → U) (x₀ : X) (θ : Θ) :
    0 ≤ totalCost hN f ℓ₀ ℓu F_N u x₀ θ := by
  rw [totalCost_eq_sum_add_totalCost0]
  exact add_nonneg (Finset.sum_nonneg fun n _ ↦ hℓu _) (totalCost0_nonneg hN f hℓ₀ hF u x₀ θ)

/-- Ensemble average total cost functional
`\bar{J}_N(\bar{x}_0, u, μ) = ∫⁻ θ, ENNReal.ofReal (J_N(\bar{x}_0(θ), u, θ)) ∂μ ∈ ℝ≥0∞`. -/
noncomputable def avgCost [MeasurableSpace Θ] {N : ℕ} (hN : 0 < N) (f : X → U → Θ → X)
    (ℓ₀ : X → U → Θ → ℝ) (ℓu : U → ℝ) (F_N : X → Θ → ℝ) (xBar₀ : Θ → X) (u : Fin N → U)
    (μ : ProbabilityMeasure Θ) : ℝ≥0∞ :=
  ∫⁻ θ, ENNReal.ofReal (totalCost hN f ℓ₀ ℓu F_N u (xBar₀ θ) θ) ∂(μ : Measure Θ)

/-- Defining formula for `avgCost`. -/
theorem avgCost_def [MeasurableSpace Θ] {N : ℕ} (hN : 0 < N) (f : X → U → Θ → X)
    (ℓ₀ : X → U → Θ → ℝ) (ℓu : U → ℝ) (F_N : X → Θ → ℝ) (xBar₀ : Θ → X) (u : Fin N → U)
    (μ : ProbabilityMeasure Θ) :
    avgCost hN f ℓ₀ ℓu F_N xBar₀ u μ =
      ∫⁻ θ, ENNReal.ofReal (totalCost hN f ℓ₀ ℓu F_N u (xBar₀ θ) θ) ∂(μ : Measure Θ) :=
  rfl

/-- Ensemble optimal control value function
`\bar{V}_N(\bar{x}_0, μ) = \inf_{u ∈ U^N} \bar{J}_N(\bar{x}_0, u, μ) ∈ ℝ≥0∞`. -/
noncomputable def valueFunc [MeasurableSpace Θ] {N : ℕ} (hN : 0 < N) (f : X → U → Θ → X)
    (ℓ₀ : X → U → Θ → ℝ) (ℓu : U → ℝ) (F_N : X → Θ → ℝ) (xBar₀ : Θ → X)
    (μ : ProbabilityMeasure Θ) : ℝ≥0∞ :=
  ⨅ u : Fin N → U, avgCost hN f ℓ₀ ℓu F_N xBar₀ u μ

/-- Defining formula for `valueFunc`. -/
theorem valueFunc_def [MeasurableSpace Θ] {N : ℕ} (hN : 0 < N) (f : X → U → Θ → X)
    (ℓ₀ : X → U → Θ → ℝ) (ℓu : U → ℝ) (F_N : X → Θ → ℝ) (xBar₀ : Θ → X)
    (μ : ProbabilityMeasure Θ) :
    valueFunc hN f ℓ₀ ℓu F_N xBar₀ μ =
      ⨅ u : Fin N → U, avgCost hN f ℓ₀ ℓu F_N xBar₀ u μ :=
  rfl

/-- Expansion of `avgCost` into terminal cost integral, pure-input sum, and stage cost integrals
(Equations in proofs of Lemma 4 and Theorem 9 of `arXiv:2511.04230`). -/
theorem avgCost_eq_lintegral_finalCost_add_sum [MeasurableSpace Θ] {N : ℕ} (hN : 0 < N)
    (f : X → U → Θ → X) {ℓ₀ : X → U → Θ → ℝ} {ℓu : U → ℝ} {F_N : X → Θ → ℝ} (xBar₀ : Θ → X)
    (hℓ₀_nonneg : ∀ x u θ, 0 ≤ ℓ₀ x u θ) (hℓu_nonneg : ∀ u, 0 ≤ ℓu u)
    (hF_nonneg : ∀ x θ, 0 ≤ F_N x θ)
    (hℓ₀_meas : ∀ (u : Fin N → U) (n : Fin N),
      Measurable (fun θ ↦ ℓ₀ (stateTrajectory hN f u (xBar₀ θ) θ n) (u n) θ))
    (u : Fin N → U) (μ : ProbabilityMeasure Θ) :
    avgCost hN f ℓ₀ ℓu F_N xBar₀ u μ =
      (∫⁻ θ, ENNReal.ofReal (F_N (stateTrajectory hN f u (xBar₀ θ) θ N) θ) ∂(μ : Measure Θ)) +
        (∑ n : Fin N, ENNReal.ofReal (ℓu (u n))) +
        ∑ n : Fin N, ∫⁻ θ, ENNReal.ofReal
          (ℓ₀ (stateTrajectory hN f u (xBar₀ θ) θ n) (u n) θ) ∂(μ : Measure Θ) := by
  have hpoint :
      (fun θ ↦ ENNReal.ofReal (totalCost hN f ℓ₀ ℓu F_N u (xBar₀ θ) θ)) =
        fun θ ↦ ENNReal.ofReal (F_N (stateTrajectory hN f u (xBar₀ θ) θ N) θ) +
          ((∑ n : Fin N, ENNReal.ofReal (ℓu (u n))) +
            ∑ n : Fin N, ENNReal.ofReal
              (ℓ₀ (stateTrajectory hN f u (xBar₀ θ) θ n) (u n) θ)) := by
    ext θ
    rw [totalCost_eq_sum_add_totalCost0, totalCost0_def]
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun n _ ↦ hℓu_nonneg _)
      (add_nonneg (Finset.sum_nonneg fun n _ ↦ hℓ₀_nonneg _ _ _) (hF_nonneg _ _))]
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun n _ ↦ hℓ₀_nonneg _ _ _) (hF_nonneg _ _)]
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hℓu_nonneg _]
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hℓ₀_nonneg _ _ _]
    ac_rfl
  have hm_stage :
      Measurable (fun θ ↦ ∑ n : Fin N, ENNReal.ofReal
        (ℓ₀ (stateTrajectory hN f u (xBar₀ θ) θ n) (u n) θ)) :=
    Finset.measurable_sum Finset.univ fun n _ ↦ (hℓ₀_meas u n).ennreal_ofReal
  rw [avgCost_def, hpoint]
  rw [lintegral_add_right _ (hm_stage.const_add _)]
  rw [lintegral_add_left measurable_const]
  rw [lintegral_const, measure_univ, mul_one]
  rw [lintegral_finsetSum Finset.univ fun n _ ↦ (hℓ₀_meas u n).ennreal_ofReal]
  ring

end Costs

/-! ### Standing Assumptions (`Assumptions 1–6` of `arXiv:2511.04230`) -/

section Assumptions

variable {X U Θ : Type*}

/-- **Assumption 1**: uniform
$\mathcal{K}_\infty$-continuity of the transition map `f` in `(x, u)`. -/
def TransitionContinuityAssump [MetricSpace X] [MetricSpace U] (f : X → U → Θ → X) : Prop :=
  ∃ α_x α_u : ℝ → ℝ, ODE.IsClassKInf α_x ∧ ODE.IsClassKInf α_u ∧
    ∀ x x' u u' θ, dist (f x u θ) (f x' u' θ) ≤ α_x (dist x x') + α_u (dist u u')

/-- Defining formula for `TransitionContinuityAssump`. -/
theorem transitionContinuityAssump_def [MetricSpace X] [MetricSpace U] (f : X → U → Θ → X) :
    TransitionContinuityAssump f =
      (∃ α_x α_u : ℝ → ℝ, ODE.IsClassKInf α_x ∧ ODE.IsClassKInf α_u ∧
        ∀ x x' u u' θ, dist (f x u θ) (f x' u' θ) ≤ α_x (dist x x') + α_u (dist u u')) :=
  rfl

/-- Characterization of `TransitionContinuityAssump`. -/
@[simp]
theorem transitionContinuityAssump_iff [MetricSpace X] [MetricSpace U] {f : X → U → Θ → X} :
    TransitionContinuityAssump f ↔
      ∃ α_x α_u : ℝ → ℝ, ODE.IsClassKInf α_x ∧ ODE.IsClassKInf α_u ∧
        ∀ x x' u u' θ, dist (f x u θ) (f x' u' θ) ≤ α_x (dist x x') + α_u (dist u u') :=
  Iff.rfl

/-- **Assumption 2**: uniform
$\mathcal{K}_\infty$-continuity of `ℓ₀` and `F_N`, and lower semicontinuity of `ℓu`. -/
def LossContinuityAssump [MetricSpace X] [MetricSpace U] (ℓ₀ : X → U → Θ → ℝ)
    (ℓu : U → ℝ) (F_N : X → Θ → ℝ) : Prop :=
  (∃ γ_x γ_u : ℝ → ℝ, ODE.IsClassKInf γ_x ∧ ODE.IsClassKInf γ_u ∧
    ∀ x x' u u' θ, |ℓ₀ x u θ - ℓ₀ x' u' θ| ≤ γ_x (dist x x') + γ_u (dist u u')) ∧
  LowerSemicontinuous ℓu ∧
  (∃ γ_N : ℝ → ℝ, ODE.IsClassKInf γ_N ∧
    ∀ x x' θ, |F_N x θ - F_N x' θ| ≤ γ_N (dist x x'))

/-- Defining formula for `LossContinuityAssump`. -/
theorem lossContinuityAssump_def [MetricSpace X] [MetricSpace U] (ℓ₀ : X → U → Θ → ℝ)
    (ℓu : U → ℝ) (F_N : X → Θ → ℝ) :
    LossContinuityAssump ℓ₀ ℓu F_N =
      ((∃ γ_x γ_u : ℝ → ℝ, ODE.IsClassKInf γ_x ∧ ODE.IsClassKInf γ_u ∧
        ∀ x x' u u' θ, |ℓ₀ x u θ - ℓ₀ x' u' θ| ≤ γ_x (dist x x') + γ_u (dist u u')) ∧
      LowerSemicontinuous ℓu ∧
      (∃ γ_N : ℝ → ℝ, ODE.IsClassKInf γ_N ∧
        ∀ x x' θ, |F_N x θ - F_N x' θ| ≤ γ_N (dist x x'))) :=
  rfl

/-- Characterization of `LossContinuityAssump`. -/
@[simp]
theorem lossContinuityAssump_iff [MetricSpace X] [MetricSpace U] {ℓ₀ : X → U → Θ → ℝ}
    {ℓu : U → ℝ} {F_N : X → Θ → ℝ} :
    LossContinuityAssump ℓ₀ ℓu F_N ↔
      (∃ γ_x γ_u : ℝ → ℝ, ODE.IsClassKInf γ_x ∧ ODE.IsClassKInf γ_u ∧
        ∀ x x' u u' θ, |ℓ₀ x u θ - ℓ₀ x' u' θ| ≤ γ_x (dist x x') + γ_u (dist u u')) ∧
      LowerSemicontinuous ℓu ∧
      (∃ γ_N : ℝ → ℝ, ODE.IsClassKInf γ_N ∧
        ∀ x x' θ, |F_N x θ - F_N x' θ| ≤ γ_N (dist x x')) :=
  Iff.rfl

/-- **Assumption 3**: joint Borel measurability of
`f(·, u, ·)`, `ℓ₀(·, u, ·)`, and `F_N`. -/
def MeasurabilityAssump [MeasurableSpace X] [MeasurableSpace Θ] (f : X → U → Θ → X)
    (ℓ₀ : X → U → Θ → ℝ) (F_N : X → Θ → ℝ) : Prop :=
  (∀ u : U, Measurable (fun p : X × Θ ↦ f p.1 u p.2)) ∧
  (∀ u : U, Measurable (fun p : X × Θ ↦ ℓ₀ p.1 u p.2)) ∧
  Measurable (fun p : X × Θ ↦ F_N p.1 p.2)

/-- Defining formula for `MeasurabilityAssump`. -/
theorem measurabilityAssump_def [MeasurableSpace X] [MeasurableSpace Θ] (f : X → U → Θ → X)
    (ℓ₀ : X → U → Θ → ℝ) (F_N : X → Θ → ℝ) :
    MeasurabilityAssump f ℓ₀ F_N =
      ((∀ u : U, Measurable (fun p : X × Θ ↦ f p.1 u p.2)) ∧
      (∀ u : U, Measurable (fun p : X × Θ ↦ ℓ₀ p.1 u p.2)) ∧
      Measurable (fun p : X × Θ ↦ F_N p.1 p.2)) :=
  rfl

/-- Characterization of `MeasurabilityAssump`. -/
@[simp]
theorem measurabilityAssump_iff [MeasurableSpace X] [MeasurableSpace Θ] {f : X → U → Θ → X}
    {ℓ₀ : X → U → Θ → ℝ} {F_N : X → Θ → ℝ} :
    MeasurabilityAssump f ℓ₀ F_N ↔
      (∀ u : U, Measurable (fun p : X × Θ ↦ f p.1 u p.2)) ∧
      (∀ u : U, Measurable (fun p : X × Θ ↦ ℓ₀ p.1 u p.2)) ∧
      Measurable (fun p : X × Θ ↦ F_N p.1 p.2) :=
  Iff.rfl

/-- **Assumption 4**: existence of a coercive
nonnegative lower bound `r : U → ℝ` on the stage cost `ℓ(x, u, θ) = ℓu(u) + ℓ₀(x, u, θ)`. -/
def StageCostCoercivityAssump [TopologicalSpace U] (ℓ₀ : X → U → Θ → ℝ) (ℓu : U → ℝ) : Prop :=
  ∃ r : U → ℝ, (∀ u, 0 ≤ r u) ∧
    TauCeti.IsCoerciveFunctional (fun u ↦ ENNReal.ofReal (r u)) ∧
    ∀ x u θ, r u ≤ ℓu u + ℓ₀ x u θ

/-- Defining formula for `StageCostCoercivityAssump`. -/
theorem stageCostCoercivityAssump_def [TopologicalSpace U] (ℓ₀ : X → U → Θ → ℝ) (ℓu : U → ℝ) :
    StageCostCoercivityAssump ℓ₀ ℓu =
      (∃ r : U → ℝ, (∀ u, 0 ≤ r u) ∧
        TauCeti.IsCoerciveFunctional (fun u ↦ ENNReal.ofReal (r u)) ∧
        ∀ x u θ, r u ≤ ℓu u + ℓ₀ x u θ) :=
  rfl

/-- Characterization of `StageCostCoercivityAssump`. -/
@[simp]
theorem stageCostCoercivityAssump_iff [TopologicalSpace U] {ℓ₀ : X → U → Θ → ℝ} {ℓu : U → ℝ} :
    StageCostCoercivityAssump ℓ₀ ℓu ↔
      ∃ r : U → ℝ, (∀ u, 0 ≤ r u) ∧
        TauCeti.IsCoerciveFunctional (fun u ↦ ENNReal.ofReal (r u)) ∧
        ∀ x u θ, r u ≤ ℓu u + ℓ₀ x u θ :=
  Iff.rfl

/-- **Assumption 5**: joint continuity of
`xBar₀`, `f`, `ℓ₀`, and `F_N`. -/
def AdditionalContinuityAssump [TopologicalSpace X] [TopologicalSpace U] [TopologicalSpace Θ]
    (f : X → U → Θ → X) (ℓ₀ : X → U → Θ → ℝ) (F_N : X → Θ → ℝ) (xBar₀ : Θ → X) : Prop :=
  Continuous xBar₀ ∧
  Continuous (fun p : X × U × Θ ↦ f p.1 p.2.1 p.2.2) ∧
  Continuous (fun p : X × U × Θ ↦ ℓ₀ p.1 p.2.1 p.2.2) ∧
  Continuous (fun p : X × Θ ↦ F_N p.1 p.2)

/-- Defining formula for `AdditionalContinuityAssump`. -/
theorem additionalContinuityAssump_def [TopologicalSpace X] [TopologicalSpace U]
    [TopologicalSpace Θ] (f : X → U → Θ → X) (ℓ₀ : X → U → Θ → ℝ) (F_N : X → Θ → ℝ)
    (xBar₀ : Θ → X) :
    AdditionalContinuityAssump f ℓ₀ F_N xBar₀ =
      (Continuous xBar₀ ∧
      Continuous (fun p : X × U × Θ ↦ f p.1 p.2.1 p.2.2) ∧
      Continuous (fun p : X × U × Θ ↦ ℓ₀ p.1 p.2.1 p.2.2) ∧
      Continuous (fun p : X × Θ ↦ F_N p.1 p.2)) :=
  rfl

/-- Characterization of `AdditionalContinuityAssump`. -/
@[simp]
theorem additionalContinuityAssump_iff [TopologicalSpace X] [TopologicalSpace U]
    [TopologicalSpace Θ] {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} {F_N : X → Θ → ℝ}
    {xBar₀ : Θ → X} :
    AdditionalContinuityAssump f ℓ₀ F_N xBar₀ ↔
      Continuous xBar₀ ∧
      Continuous (fun p : X × U × Θ ↦ f p.1 p.2.1 p.2.2) ∧
      Continuous (fun p : X × U × Θ ↦ ℓ₀ p.1 p.2.1 p.2.2) ∧
      Continuous (fun p : X × Θ ↦ F_N p.1 p.2) :=
  Iff.rfl

/-- **Assumption 6**: convergence along
`μ_seq` to `μ` of the stage-loss and terminal-loss integrals for every control sequence `u`. -/
def IntegralTermsConvergenceAssump [MeasurableSpace Θ] {N : ℕ} (hN : 0 < N)
    (f : X → U → Θ → X) (ℓ₀ : X → U → Θ → ℝ) (F_N : X → Θ → ℝ) (xBar₀ : Θ → X)
    (μ_seq : ℕ → ProbabilityMeasure Θ) (μ : ProbabilityMeasure Θ) : Prop :=
  ∀ u : Fin N → U,
    (∀ n : Fin N,
      Tendsto
        (fun k ↦ ∫⁻ θ, ENNReal.ofReal
          (ℓ₀ (stateTrajectory hN f u (xBar₀ θ) θ n) (u n) θ) ∂(μ_seq k : Measure Θ))
        atTop
        (𝓝 (∫⁻ θ, ENNReal.ofReal
          (ℓ₀ (stateTrajectory hN f u (xBar₀ θ) θ n) (u n) θ) ∂(μ : Measure Θ)))) ∧
    Tendsto
      (fun k ↦ ∫⁻ θ, ENNReal.ofReal
        (F_N (stateTrajectory hN f u (xBar₀ θ) θ N) θ) ∂(μ_seq k : Measure Θ))
      atTop
      (𝓝 (∫⁻ θ, ENNReal.ofReal
        (F_N (stateTrajectory hN f u (xBar₀ θ) θ N) θ) ∂(μ : Measure Θ)))

/-- Defining formula for `IntegralTermsConvergenceAssump`. -/
theorem integralTermsConvergenceAssump_def [MeasurableSpace Θ] {N : ℕ} (hN : 0 < N)
    (f : X → U → Θ → X) (ℓ₀ : X → U → Θ → ℝ) (F_N : X → Θ → ℝ) (xBar₀ : Θ → X)
    (μ_seq : ℕ → ProbabilityMeasure Θ) (μ : ProbabilityMeasure Θ) :
    IntegralTermsConvergenceAssump hN f ℓ₀ F_N xBar₀ μ_seq μ =
      (∀ u : Fin N → U,
        (∀ n : Fin N,
          Tendsto
            (fun k ↦ ∫⁻ θ, ENNReal.ofReal
              (ℓ₀ (stateTrajectory hN f u (xBar₀ θ) θ n) (u n) θ) ∂(μ_seq k : Measure Θ))
            atTop
            (𝓝 (∫⁻ θ, ENNReal.ofReal
              (ℓ₀ (stateTrajectory hN f u (xBar₀ θ) θ n) (u n) θ) ∂(μ : Measure Θ)))) ∧
        Tendsto
          (fun k ↦ ∫⁻ θ, ENNReal.ofReal
            (F_N (stateTrajectory hN f u (xBar₀ θ) θ N) θ) ∂(μ_seq k : Measure Θ))
          atTop
          (𝓝 (∫⁻ θ, ENNReal.ofReal
            (F_N (stateTrajectory hN f u (xBar₀ θ) θ N) θ) ∂(μ : Measure Θ)))) :=
  rfl

/-- Characterization of `IntegralTermsConvergenceAssump`. -/
@[simp]
theorem integralTermsConvergenceAssump_iff [MeasurableSpace Θ] {N : ℕ} (hN : 0 < N)
    {f : X → U → Θ → X} {ℓ₀ : X → U → Θ → ℝ} {F_N : X → Θ → ℝ} {xBar₀ : Θ → X}
    {μ_seq : ℕ → ProbabilityMeasure Θ} {μ : ProbabilityMeasure Θ} :
    IntegralTermsConvergenceAssump hN f ℓ₀ F_N xBar₀ μ_seq μ ↔
      ∀ u : Fin N → U,
        (∀ n : Fin N,
          Tendsto
            (fun k ↦ ∫⁻ θ, ENNReal.ofReal
              (ℓ₀ (stateTrajectory hN f u (xBar₀ θ) θ n) (u n) θ) ∂(μ_seq k : Measure Θ))
            atTop
            (𝓝 (∫⁻ θ, ENNReal.ofReal
              (ℓ₀ (stateTrajectory hN f u (xBar₀ θ) θ n) (u n) θ) ∂(μ : Measure Θ)))) ∧
        Tendsto
          (fun k ↦ ∫⁻ θ, ENNReal.ofReal
            (F_N (stateTrajectory hN f u (xBar₀ θ) θ N) θ) ∂(μ_seq k : Measure Θ))
          atTop
          (𝓝 (∫⁻ θ, ENNReal.ofReal
            (F_N (stateTrajectory hN f u (xBar₀ θ) θ N) θ) ∂(μ : Measure Θ))) :=
  Iff.rfl

end Assumptions

end Papers.arxiv_2511_04230
