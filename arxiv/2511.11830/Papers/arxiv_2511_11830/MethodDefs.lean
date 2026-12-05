module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barış Ata, Wouter van Eekelen, Yuan Zhong,
   "A Computational Method for Solving the Stochastic Joint Replenishment Problem in High
   Dimensions", arXiv:2511.11830 (v2), https://arxiv.org/abs/2511.11830. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11830.Defs

/-!
# Algorithm, Policy Extraction, and Benchmark Definitions for High-Dimensional SJRP

Definitions for the Euler–Maruyama jump-diffusion discretization, the penalized Lagrangian loss,
HJB policy extraction and first-order stationarity, neural-network hyperparameter configurations,
and `(R, S)` / `(Q, S)` / `(R, Q, S)` / can-order / relative comparison benchmarks from
`minor1.tex` (`arXiv:2511.11830v2`).

## Main declarations

* Euler–Maruyama & penalized BSDE loss (§5):
  `Papers.«arxiv-2511.11830».squaredRectifier`,
  `Papers.«arxiv-2511.11830».sjrpEulerStep`,
  `Papers.«arxiv-2511.11830».sjrpEulerTrajectory`,
  `Papers.«arxiv-2511.11830».sjrpEulerOrderIncrement`,
  `Papers.«arxiv-2511.11830».sjrpEmpiricalLoss`.
* Policy extraction, order-up-to reduction & hyperparameters (§5, App. B.2, App. D):
  `Papers.«arxiv-2511.11830».sjrpNoActionCondition`,
  `Papers.«arxiv-2511.11830».sjrpObstacleCondition`,
  `Papers.«arxiv-2511.11830».sjrpApproxIntervene`,
  `Papers.«arxiv-2511.11830».sjrpImpulseObjective`,
  `Papers.«arxiv-2511.11830».sjrpImpulseObjectiveAlt`,
  `Papers.«arxiv-2511.11830».sjrpSingleOrderUpToObj`,
  `Papers.«arxiv-2511.11830».sjrpOrderUpToFixedAffineObj`,
  `Papers.«arxiv-2511.11830».sjrpStationarityCondition`,
  `Papers.«arxiv-2511.11830».TrainingHyperparameters`,
  `Papers.«arxiv-2511.11830».sulemOneDimHyperparameters`,
  `Papers.«arxiv-2511.11830».twoDimHyperparameters`,
  `Papers.«arxiv-2511.11830».twelveDimHyperparameters`,
  `Papers.«arxiv-2511.11830».fiftyDimHyperparameters`.
* Benchmark policies & evaluation (§6–7, App. C.2):
  `Papers.«arxiv-2511.11830».rsFixedCostZero`,
  `Papers.«arxiv-2511.11830».rsFixedCostPos`,
  `Papers.«arxiv-2511.11830».rsItemCost`,
  `Papers.«arxiv-2511.11830».rsOptimalBaseStockObj`,
  `Papers.«arxiv-2511.11830».qsAggregateStoppingTime`,
  `Papers.«arxiv-2511.11830».qsFixedCostFormula`,
  `Papers.«arxiv-2511.11830».qsItemCostFormula`,
  `Papers.«arxiv-2511.11830».qsOptimalBaseStockObj`,
  `Papers.«arxiv-2511.11830».rqsAggregateStoppingTime`,
  `Papers.«arxiv-2511.11830».rqsFixedCostFormula`,
  `Papers.«arxiv-2511.11830».rqsFixedCostExact`,
  `Papers.«arxiv-2511.11830».rqsItemCostFormula`,
  `Papers.«arxiv-2511.11830».rqsOptimalBaseStockObj`,
  `Papers.«arxiv-2511.11830».canOrderLevel`,
  `Papers.«arxiv-2511.11830».sjrpPolicyMatches`,
  `Papers.«arxiv-2511.11830».sjrpPolicyBeats`.

## Source correspondence

* `minor1.tex` (`arXiv:2511.11830v2`): §5 (`algo:euler`–
  `eq:stationary_conditionZ`), §7 (`matches`/`beats`), App. B.2 (`tab:hyperparams`), App. C.2
  (`eq:RS_ordering0`–`eq:optimalbasestock_QS`, `prop:RQS`, `eq:optimalbasestock_RQS`, can-order),
  App. D (1D hyperparameters).
-/

public section

noncomputable section

open MeasureTheory Filter Set Finset InnerProductSpace
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2511_11830

/-! ### Algorithm, Loss Function, Policy Extraction, and Hyperparameters (§5, App. B) -/

section AlgorithmDefs

/-- Squared rectifier penalty $l(x) = [\max(x, 0)]^2$ (`eq:squaredrectloss`). -/
def squaredRectifier (x : ℝ) : ℝ := (max x 0) ^ 2

theorem squaredRectifier_def (x : ℝ) : squaredRectifier x = (max x 0) ^ 2  := by rfl

@[simp, grind =]
theorem squaredRectifier_of_nonpos {x : ℝ} (hx : x ≤ 0) : squaredRectifier x = 0 := by
  simp [squaredRectifier, hx]

@[simp, grind =]
theorem squaredRectifier_of_nonneg {x : ℝ} (hx : 0 ≤ x) : squaredRectifier x = x ^ 2 := by
  simp [squaredRectifier, hx]

theorem squaredRectifier_nonneg (x : ℝ) : 0 ≤ squaredRectifier x := sq_nonneg _

/-- Single Euler–Maruyama jump-diffusion step (`algo:euler`):
given current state `x`, Bernoulli jump indicator `jumpInd : Bool`, candidate order-up-to `Z`,
exponential kick `ζ`, Brownian increment `ΔB`, step size `Δt`, drift `μ`, and volatility `σ`,
returns `(ΔU, xNext)`. -/
def sjrpEulerStep {d d' : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (Δt : ℝ) (x : EuclideanSpace ℝ (Fin d)) (jumpInd : Bool)
    (Z ζ : EuclideanSpace ℝ (Fin d)) (ΔB : EuclideanSpace ℝ (Fin d')) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  let ΔU : EuclideanSpace ℝ (Fin d) :=
    if jumpInd then WithLp.toLp 2 fun i ↦ max (Z i - x i) (ζ i) else 0
  let xNext := x - Δt • μ - WithLp.toLp 2 (σ.mulVec ΔB.ofLp) + ΔU
  (ΔU, xNext)

theorem sjrpEulerStep_def {d d' : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (σ : Matrix (Fin d) (Fin d') ℝ) (Δt : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (jumpInd : Bool) (Z ζ : EuclideanSpace ℝ (Fin d)) (ΔB : EuclideanSpace ℝ (Fin d')) :
    sjrpEulerStep μ σ Δt x jumpInd Z ζ ΔB =
      let ΔU : EuclideanSpace ℝ (Fin d) :=
        if jumpInd then WithLp.toLp 2 fun i ↦ max (Z i - x i) (ζ i) else 0
      (ΔU, x - Δt • μ - WithLp.toLp 2 (σ.mulVec ΔB.ofLp) + ΔU)  := by rfl

/-- Discretized Euler–Maruyama trajectory $\tilde{X}(t_n)$ for $n = 0, \dots, N$ (`algo:euler`). -/
def sjrpEulerTrajectory {d d' : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (σ : Matrix (Fin d) (Fin d') ℝ) (Δt : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (jumpInd : ℕ → Bool) (Z ζ : ℕ → EuclideanSpace ℝ (Fin d))
    (ΔB : ℕ → EuclideanSpace ℝ (Fin d')) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | n + 1 => (sjrpEulerStep μ σ Δt
      (sjrpEulerTrajectory μ σ Δt x₀ jumpInd Z ζ ΔB n) (jumpInd n) (Z n) (ζ n) (ΔB n)).2

@[simp, grind =]
theorem sjrpEulerTrajectory_zero {d d' : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (σ : Matrix (Fin d) (Fin d') ℝ) (Δt : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (jumpInd : ℕ → Bool) (Z ζ : ℕ → EuclideanSpace ℝ (Fin d))
    (ΔB : ℕ → EuclideanSpace ℝ (Fin d')) :
    sjrpEulerTrajectory μ σ Δt x₀ jumpInd Z ζ ΔB 0 = x₀  := by rfl

theorem sjrpEulerTrajectory_succ {d d' : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (σ : Matrix (Fin d) (Fin d') ℝ) (Δt : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (jumpInd : ℕ → Bool) (Z ζ : ℕ → EuclideanSpace ℝ (Fin d))
    (ΔB : ℕ → EuclideanSpace ℝ (Fin d')) (n : ℕ) :
    sjrpEulerTrajectory μ σ Δt x₀ jumpInd Z ζ ΔB (n + 1) =
      (sjrpEulerStep μ σ Δt (sjrpEulerTrajectory μ σ Δt x₀ jumpInd Z ζ ΔB n)
        (jumpInd n) (Z n) (ζ n) (ΔB n)).2  := by rfl

/-- Discretized reference impulse increment $\Delta U(t_n)$ at step `n` (`algo:euler`). -/
def sjrpEulerOrderIncrement {d d' : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (σ : Matrix (Fin d) (Fin d') ℝ) (Δt : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (jumpInd : ℕ → Bool) (Z ζ : ℕ → EuclideanSpace ℝ (Fin d))
    (ΔB : ℕ → EuclideanSpace ℝ (Fin d')) (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (sjrpEulerStep μ σ Δt (sjrpEulerTrajectory μ σ Δt x₀ jumpInd Z ζ ΔB n)
    (jumpInd n) (Z n) (ζ n) (ΔB n)).1

theorem sjrpEulerOrderIncrement_def {d d' : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (σ : Matrix (Fin d) (Fin d') ℝ) (Δt : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (jumpInd : ℕ → Bool) (Z ζ : ℕ → EuclideanSpace ℝ (Fin d))
    (ΔB : ℕ → EuclideanSpace ℝ (Fin d')) (n : ℕ) :
    sjrpEulerOrderIncrement μ σ Δt x₀ jumpInd Z ζ ΔB n =
      (sjrpEulerStep μ σ Δt (sjrpEulerTrajectory μ σ Δt x₀ jumpInd Z ζ ΔB n)
        (jumpInd n) (Z n) (ζ n) (ΔB n)).1  := by rfl

/-- Empirical penalized Lagrangian loss $L_\beta(\theta, \vartheta)$ across $K$ sample paths
and $N$ discretization intervals (`eq:lossfunction`, Algorithm `algo`). -/
def sjrpEmpiricalLoss {d d' K N : ℕ} (C : SJRPCosts d) (σ : Matrix (Fin d) (Fin d') ℝ)
    (Δt β : ℝ) (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradApprox : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Fin K → Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (ΔB : Fin K → Fin N → EuclideanSpace ℝ (Fin d'))
    (ΔU : Fin K → Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K,
    (-H (X k 0) + β * squaredRectifier (
      H (X k 0) - Real.exp (-C.discount * ((N : ℝ) * Δt)) * H (X k ⟨N, Nat.lt_succ_self N⟩)
      - ∑ n : Fin N, Real.exp (-C.discount * ((n.val : ℝ) * Δt)) *
          ⟪gradApprox (X k n.castSucc), WithLp.toLp 2 (σ.mulVec (ΔB k n).ofLp)⟫_ℝ
      - ∑ n : Fin N, Real.exp (-C.discount * ((n.val : ℝ) * Δt)) *
          sjrpStateCost C (X k n.castSucc) * Δt
      - ∑ n : Fin N, Real.exp (-C.discount * ((n.val : ℝ) * Δt)) *
          sjrpOrderCost C (ΔU k n)))

theorem sjrpEmpiricalLoss_def {d d' K N : ℕ} (C : SJRPCosts d) (σ : Matrix (Fin d) (Fin d') ℝ)
    (Δt β : ℝ) (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradApprox : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Fin K → Fin (N + 1) → EuclideanSpace ℝ (Fin d))
    (ΔB : Fin K → Fin N → EuclideanSpace ℝ (Fin d'))
    (ΔU : Fin K → Fin N → EuclideanSpace ℝ (Fin d)) :
    sjrpEmpiricalLoss C σ Δt β H gradApprox X ΔB ΔU =
      (1 / (K : ℝ)) * ∑ k : Fin K,
        (-H (X k 0) + β * squaredRectifier (
          H (X k 0) - Real.exp (-C.discount * ((N : ℝ) * Δt)) * H (X k ⟨N, Nat.lt_succ_self N⟩)
          - ∑ n : Fin N, Real.exp (-C.discount * ((n.val : ℝ) * Δt)) *
              ⟪gradApprox (X k n.castSucc), WithLp.toLp 2 (σ.mulVec (ΔB k n).ofLp)⟫_ℝ
          - ∑ n : Fin N, Real.exp (-C.discount * ((n.val : ℝ) * Δt)) *
              sjrpStateCost C (X k n.castSucc) * Δt
          - ∑ n : Fin N, Real.exp (-C.discount * ((n.val : ℝ) * Δt)) *
              sjrpOrderCost C (ΔU k n)))  := by rfl

/-- HJB no-action condition (`eq:qvi_diffusion`). -/
def sjrpNoActionCondition {d d' : ℕ} (C : SJRPCosts d)
    (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  sjrpHJBOperatorTerm C μ σ V x = 0

@[simp, grind =]
theorem sjrpNoActionCondition_iff {d d' : ℕ} (C : SJRPCosts d)
    (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sjrpNoActionCondition C μ σ V x ↔ sjrpHJBOperatorTerm C μ σ V x = 0  := by rfl

/-- HJB intervention condition (`eq:qvi_obstacle`). -/
def sjrpObstacleCondition {d : ℕ} (C : SJRPCosts d)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  sjrpHJBObstacleTerm C V x = 0

@[simp, grind =]
theorem sjrpObstacleCondition_iff {d : ℕ} (C : SJRPCosts d)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sjrpObstacleCondition C V x ↔ sjrpHJBObstacleTerm C V x = 0  := by rfl

/-- Approximate numerical intervention rule (`eq:qvi_diffusion_approx`):
intervene when `(ℒ + r) V(x) - f(x) ≤ -ε`. -/
def sjrpApproxIntervene {d d' : ℕ} (C : SJRPCosts d)
    (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  sjrpHJBOperatorTerm C μ σ V x ≤ -ε

@[simp, grind =]
theorem sjrpApproxIntervene_iff {d d' : ℕ} (C : SJRPCosts d)
    (μ : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d') ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sjrpApproxIntervene C μ σ V ε x ↔ sjrpHJBOperatorTerm C μ σ V x ≤ -ε  := by rfl

/-- Exact intervention minimization objective `H_θ(x + y) + c(y)` (`eq:argminimpulse`). -/
def sjrpImpulseObjective {d : ℕ} (C : SJRPCosts d) (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  H (x + y) + sjrpOrderCost C y

theorem sjrpImpulseObjective_def {d : ℕ} (C : SJRPCosts d) (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    sjrpImpulseObjective C H x y = H (x + y) + sjrpOrderCost C y  := by rfl

/-- Shifted minimization objective `H_θ(x + y) + c(y) + ∑_i c_i x_i` (`eq:argminimpulse_alt`). -/
def sjrpImpulseObjectiveAlt {d : ℕ} (C : SJRPCosts d) (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  H (x + y) + sjrpOrderCost C y + ∑ i : Fin d, C.varCost i * x i

theorem sjrpImpulseObjectiveAlt_def {d : ℕ} (C : SJRPCosts d)
    (H : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    sjrpImpulseObjectiveAlt C H x y =
      H (x + y) + sjrpOrderCost C y + ∑ i : Fin d, C.varCost i * x i  := by rfl

/-- Literally printed middle expression of `eq:single_order_up_to_level` (`H_θ(z) + c(z)`). -/
def sjrpSingleOrderUpToObj {d : ℕ} (C : SJRPCosts d) (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  H z + sjrpOrderCost C z

theorem sjrpSingleOrderUpToObj_def {d : ℕ} (C : SJRPCosts d) (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    sjrpSingleOrderUpToObj C H z = H z + sjrpOrderCost C z  := by rfl

/-- Repaired order-up-to target objective $H_\theta(z) + c_0 + \sum_{i=1}^d c_i z_i$ for
strictly positive orders `0 < ∑ i, y_i` in `eq:single_order_up_to_level`. -/
def sjrpOrderUpToFixedAffineObj {d : ℕ} (C : SJRPCosts d) (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  H z + C.fixedCost + ∑ i : Fin d, C.varCost i * z i

theorem sjrpOrderUpToFixedAffineObj_def {d : ℕ} (C : SJRPCosts d)
    (H : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    sjrpOrderUpToFixedAffineObj C H z = H z + C.fixedCost + ∑ i : Fin d, C.varCost i * z i :=by
  rfl

/-- First-order stationarity equation $G_\vartheta(z^*) = -c$ (`eq:stationary_conditionZ`). -/
def sjrpStationarityCondition {d : ℕ} (C : SJRPCosts d)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) : Prop :=
  G z = -C.varCost

@[simp, grind =]
theorem sjrpStationarityCondition_iff {d : ℕ} (C : SJRPCosts d)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    sjrpStationarityCondition C G z ↔ G z = -C.varCost  := by rfl

/-- Neural-network and penalty hyperparameter architecture (`tab:hyperparams`). -/
@[ext]
structure TrainingHyperparameters where
  /-- Number of hidden layers in each neural network. -/
  hiddenLayers : ℕ
  /-- Width (neurons) per hidden layer. -/
  neuronsPerLayer : ℕ
  /-- Simulation batch size $K$. -/
  batchSize : ℕ
  /-- Number of discretization time intervals $N$. -/
  timeIntervals : ℕ
  /-- Total number of optimization iterations. -/
  numIterations : ℕ
  /-- Cost-scaling factor $\kappa$ applied during training. -/
  costScaling : ℝ
  /-- Terminal penalty multiplier $\beta_{\mathrm{final}}$. -/
  finalPenalty : ℝ

/-- 1-dimensional Sulem validation hyperparameters (App. D, `minor1.tex` lines 3589–3594). -/
def sulemOneDimHyperparameters : TrainingHyperparameters where
  hiddenLayers := 4
  neuronsPerLayer := 250
  batchSize := 1250
  timeIntervals := 200
  numIterations := 15000
  costScaling := 1
  finalPenalty := 2 * 10 ^ 5

theorem sulemOneDimHyperparameters_def :
    sulemOneDimHyperparameters = ⟨4, 250, 1250, 200, 15000, 1, 2 * 10 ^ 5⟩  := by rfl

@[simp, grind =]
theorem sulemOneDimHyperparameters_costScaling :
    sulemOneDimHyperparameters.costScaling = 1  := by rfl

/-- 2-dimensional training hyperparameters (`tab:hyperparams`, `tab:hyperparams-2d`,
`minor1.tex` lines 2665–2672, 2703–2709): 5 hidden layers, 100 neurons/layer, batch size
2500, 100 time intervals, 25000 iterations, scaling `0.1`, and instance-tuned `βFinal`
(`10^7` for Base Case, `c_0 = 20`, `p = 10`, `p = 100`; `10^6` for Low/High CV;
`10^5` for `c_0 = 100`). -/
def twoDimHyperparameters (βFinal : ℝ) : TrainingHyperparameters where
  hiddenLayers := 5
  neuronsPerLayer := 100
  batchSize := 2500
  timeIntervals := 100
  numIterations := 25000
  costScaling := 0.1
  finalPenalty := βFinal

theorem twoDimHyperparameters_def (βFinal : ℝ) :
    twoDimHyperparameters βFinal = ⟨5, 100, 2500, 100, 25000, 0.1, βFinal⟩  := by rfl

@[simp, grind =]
theorem twoDimHyperparameters_costScaling (βFinal : ℝ) :
    (twoDimHyperparameters βFinal).costScaling = 0.1  := by rfl

/-- 12-dimensional training hyperparameters (`tab:hyperparams`, `minor1.tex` lines 2665–2672). -/
def twelveDimHyperparameters (βFinal : ℝ) : TrainingHyperparameters where
  hiddenLayers := 3
  neuronsPerLayer := 1000
  batchSize := 5000
  timeIntervals := 100
  numIterations := 40000
  costScaling := 0.1
  finalPenalty := βFinal

theorem twelveDimHyperparameters_def (βFinal : ℝ) :
    twelveDimHyperparameters βFinal = ⟨3, 1000, 5000, 100, 40000, 0.1, βFinal⟩  := by rfl

@[simp, grind =]
theorem twelveDimHyperparameters_costScaling (βFinal : ℝ) :
    (twelveDimHyperparameters βFinal).costScaling = 0.1  := by rfl

/-- 50-dimensional training hyperparameters (`tab:hyperparams`, `minor1.tex` lines 1459,
2665–2672). -/
def fiftyDimHyperparameters (βFinal : ℝ) : TrainingHyperparameters where
  hiddenLayers := 4
  neuronsPerLayer := 1000
  batchSize := 5000
  timeIntervals := 100
  numIterations := 40000
  costScaling := 0.01
  finalPenalty := βFinal

theorem fiftyDimHyperparameters_def (βFinal : ℝ) :
    fiftyDimHyperparameters βFinal = ⟨4, 1000, 5000, 100, 40000, 0.01, βFinal⟩  := by rfl

@[simp, grind =]
theorem fiftyDimHyperparameters_costScaling (βFinal : ℝ) :
    (fiftyDimHyperparameters βFinal).costScaling = 0.01  := by rfl

end AlgorithmDefs

/-! ### Benchmark Policies & Performance Evaluation (§6–7, App. C.2) -/

section BenchmarkDefs

/-- $(R,S)$ expected discounted fixed cost when $S = 0$ (`eq:RS_ordering0`). -/
def rsFixedCostZero (c₀ γ : ℝ) (R : ℕ) (probPos : ℝ) : ℝ :=
  (c₀ * γ ^ R / (1 - γ ^ R)) * probPos

theorem rsFixedCostZero_def (c₀ γ : ℝ) (R : ℕ) (probPos : ℝ) :
    rsFixedCostZero c₀ γ R probPos = (c₀ * γ ^ R / (1 - γ ^ R)) * probPos  := by rfl

/-- $(R,S)$ expected discounted fixed cost when $\exists i, S_i > 0$ (`eq:RS_ordering1`). -/
def rsFixedCostPos (c₀ γ : ℝ) (R : ℕ) (probPos : ℝ) : ℝ :=
  c₀ + (c₀ * γ ^ R / (1 - γ ^ R)) * probPos

theorem rsFixedCostPos_def (c₀ γ : ℝ) (R : ℕ) (probPos : ℝ) :
    rsFixedCostPos c₀ γ R probPos = c₀ + (c₀ * γ ^ R / (1 - γ ^ R)) * probPos  := by rfl

/-- $(R,S)$ per-item expected discounted holding, backlog, and variable ordering cost
(`prop:RS`(b), `eq:RS_inv`, `minor1.tex` line 2978):
$c_i S_i + \frac{1}{1-\gamma^R}\sum_{r=0}^{R-1}\gamma^r \mathbb{E}[f_i(S_i - D_i^{(r+1)})]
+ \frac{\gamma^R}{1-\gamma^R} c_i \mathbb{E}[D_i^{(R)}]$. -/
def rsItemCost (cᵢ Sᵢ γ : ℝ) (R : ℕ) (expStateCost : Fin R → ℝ) (expDemandR : ℝ) : ℝ :=
  cᵢ * Sᵢ + (1 / (1 - γ ^ R)) * ∑ r : Fin R, γ ^ (r : ℕ) * expStateCost r +
    (γ ^ R / (1 - γ ^ R)) * (cᵢ * expDemandR)

theorem rsItemCost_def (cᵢ Sᵢ γ : ℝ) (R : ℕ) (expStateCost : Fin R → ℝ)
    (expDemandR : ℝ) :
    rsItemCost cᵢ Sᵢ γ R expStateCost expDemandR =
      cᵢ * Sᵢ + (1 / (1 - γ ^ R)) * ∑ r : Fin R, γ ^ (r : ℕ) * expStateCost r +
        (γ ^ R / (1 - γ ^ R)) * (cᵢ * expDemandR)  := by rfl

/-- Single-item objective for computing $S_i^*(R)$ (`eq:optimalbasestock`). -/
def rsOptimalBaseStockObj (cᵢ γ : ℝ) (R : ℕ) (expStateCostAt : ℝ → Fin R → ℝ) (y : ℝ) : ℝ :=
  (1 - γ ^ R) * cᵢ * y + ∑ r : Fin R, γ ^ (r : ℕ) * expStateCostAt y r

theorem rsOptimalBaseStockObj_def (cᵢ γ : ℝ) (R : ℕ) (expStateCostAt : ℝ → Fin R → ℝ)
    (y : ℝ) :
    rsOptimalBaseStockObj cᵢ γ R expStateCostAt y =
      (1 - γ ^ R) * cᵢ * y + ∑ r : Fin R, γ ^ (r : ℕ) * expStateCostAt y r  := by rfl

/-- Random $(Q,S)$ review stopping time $R_Q = \min \{r \ge 1 : \sum_{i=1}^d D_i^{(r)} \ge Q\}$
(`eq:R_Q`), defined on a realization `D : ℕ → ℝ` of cumulative aggregate demand. -/
def qsAggregateStoppingTime (D : ℕ → ℝ) (Q : ℝ) : ℕ :=
  sInf {r : ℕ | 1 ≤ r ∧ Q ≤ D r}

theorem qsAggregateStoppingTime_def (D : ℕ → ℝ) (Q : ℝ) :
    qsAggregateStoppingTime D Q = sInf {r : ℕ | 1 ≤ r ∧ Q ≤ D r}  := by rfl

theorem one_le_qsAggregateStoppingTime {D : ℕ → ℝ} {Q : ℝ}
    (hne : {r : ℕ | 1 ≤ r ∧ Q ≤ D r}.Nonempty) : 1 ≤ qsAggregateStoppingTime D Q :=
  (Nat.sInf_mem hne).1

theorem le_eval_qsAggregateStoppingTime {D : ℕ → ℝ} {Q : ℝ}
    (hne : {r : ℕ | 1 ≤ r ∧ Q ≤ D r}.Nonempty) : Q ≤ D (qsAggregateStoppingTime D Q) :=
  (Nat.sInf_mem hne).2

theorem qsAggregateStoppingTime_le {D : ℕ → ℝ} {Q : ℝ} {r : ℕ} (hr1 : 1 ≤ r) (hrQ : Q ≤ D r) :
    qsAggregateStoppingTime D Q ≤ r :=
  Nat.sInf_le ⟨hr1, hrQ⟩

/-- $(Q,S)$ expected discounted fixed cost (`eq:QS_fixed_cost`, Prop. `prop:QS`(a)). -/
def qsFixedCostFormula (c₀ expGammaRQ : ℝ) : ℝ :=
  c₀ / (1 - expGammaRQ)

theorem qsFixedCostFormula_def (c₀ expGammaRQ : ℝ) :
    qsFixedCostFormula c₀ expGammaRQ = c₀ / (1 - expGammaRQ)  := by rfl

/-- $(Q,S)$ per-item expected discounted holding, backlog, and variable ordering cost
(`eq:QS_item_cost`, Prop. `prop:QS`(b)). -/
def qsItemCostFormula (cᵢ Sᵢ expGammaRQ expCycleStateCost expDiscountedDemand : ℝ) : ℝ :=
  cᵢ * Sᵢ + (expCycleStateCost + cᵢ * expDiscountedDemand) / (1 - expGammaRQ)

theorem qsItemCostFormula_def (cᵢ Sᵢ expGammaRQ expCycleStateCost expDiscountedDemand : ℝ) :
    qsItemCostFormula cᵢ Sᵢ expGammaRQ expCycleStateCost expDiscountedDemand =
      cᵢ * Sᵢ + (expCycleStateCost + cᵢ * expDiscountedDemand) / (1 - expGammaRQ)  := by rfl

/-- $(Q,S)$ base-stock optimization objective (`eq:optimalbasestock_QS`). -/
def qsOptimalBaseStockObj {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (cᵢ γ hᵢ pᵢ : ℝ) (R_Q : Ω → ℕ) (Dᵢ : ℕ → Ω → ℝ) (y : ℝ) : ℝ :=
  ∫ ω, (1 - γ ^ R_Q ω) * cᵢ * y +
    ∑ r ∈ Finset.range (R_Q ω), γ ^ r * sjrpItemStateCost hᵢ pᵢ (y - Dᵢ (r + 1) ω) ∂P

theorem qsOptimalBaseStockObj_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (cᵢ γ hᵢ pᵢ : ℝ) (R_Q : Ω → ℕ) (Dᵢ : ℕ → Ω → ℝ) (y : ℝ) :
    qsOptimalBaseStockObj P cᵢ γ hᵢ pᵢ R_Q Dᵢ y =
      ∫ ω, (1 - γ ^ R_Q ω) * cᵢ * y +
        ∑ r ∈ Finset.range (R_Q ω), γ ^ r * sjrpItemStateCost hᵢ pᵢ (y - Dᵢ (r + 1) ω) ∂P  := by rfl

/-- Hybrid $(R,Q,S)$ capped random review stopping time $\tilde{R} = \min\{R_Q, R\}$
(`minor1.tex` lines 3224–3228). -/
def rqsAggregateStoppingTime (R : ℕ) (D : ℕ → ℝ) (Q : ℝ) : ℕ :=
  min R (qsAggregateStoppingTime D Q)

theorem rqsAggregateStoppingTime_def (R : ℕ) (D : ℕ → ℝ) (Q : ℝ) :
    rqsAggregateStoppingTime R D Q = min R (qsAggregateStoppingTime D Q)  := by rfl

/-- $(R,Q,S)$ expected discounted fixed cost formula `c₀ / (1 - E[γ^{\tilde{R}}])`
(`prop:RQS`(a), `minor1.tex` line 3239). -/
def rqsFixedCostFormula (c₀ expGammaRtilde : ℝ) : ℝ :=
  c₀ / (1 - expGammaRtilde)

theorem rqsFixedCostFormula_def (c₀ expGammaRtilde : ℝ) :
    rqsFixedCostFormula c₀ expGammaRtilde = c₀ / (1 - expGammaRtilde)  := by rfl

/-- Exact $(R,Q,S)$ expected discounted fixed ordering cost under `sjrpOrderCost` when
an order is placed at $t = 0$ ($\exists i, S_i > 0$) and subsequent cycles incur `c₀` iff total
cycle demand is strictly positive:
`c₀ + (c₀ * E[1_{0 < D_agg} γ^{\tilde{R}}]) / (1 - E[γ^{\tilde{R}}])`. -/
def rqsFixedCostExact (c₀ expGammaRtilde expGammaRtildePos : ℝ) : ℝ :=
  c₀ + (c₀ * expGammaRtildePos) / (1 - expGammaRtilde)

theorem rqsFixedCostExact_def (c₀ expGammaRtilde expGammaRtildePos : ℝ) :
    rqsFixedCostExact c₀ expGammaRtilde expGammaRtildePos =
      c₀ + (c₀ * expGammaRtildePos) / (1 - expGammaRtilde)  := by rfl

/-- $(R,Q,S)$ per-item expected discounted holding, backlog, and variable ordering cost
(`prop:RQS`(b), `minor1.tex` line 3243). -/
abbrev rqsItemCostFormula (cᵢ Sᵢ expGammaRtilde expCycleStateCost expDiscountedDemand : ℝ) : ℝ :=
  qsItemCostFormula cᵢ Sᵢ expGammaRtilde expCycleStateCost expDiscountedDemand

/-- $(R,Q,S)$ base-stock optimization objective (`eq:optimalbasestock_RQS`,
`minor1.tex` line 3261). -/
abbrev rqsOptimalBaseStockObj {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (cᵢ γ hᵢ pᵢ : ℝ) (R_tilde : Ω → ℕ) (Dᵢ : ℕ → Ω → ℝ) (y : ℝ) : ℝ :=
  qsOptimalBaseStockObj P cᵢ γ hᵢ pᵢ R_tilde Dᵢ y

/-- Can-order level $o_i = \omega s_i + (1 - \omega) S_i$ (App. C.2, `minor1.tex` line 3312). -/
def canOrderLevel (ω sᵢ Sᵢ : ℝ) : ℝ := ω * sᵢ + (1 - ω) * Sᵢ

@[grind =]
theorem canOrderLevel_apply (ω sᵢ Sᵢ : ℝ) : canOrderLevel ω sᵢ Sᵢ = ω * sᵢ + (1 - ω) * Sᵢ  := by rfl

/-- Relative cost comparison *matches* (`≤ 1%`, §7, `minor1.tex` line 1441):
$|B - N| / N \le 0.01$. -/
def sjrpPolicyMatches (costNN costBenchmark : ℝ) : Prop :=
  0 < costNN ∧ |costBenchmark - costNN| / costNN ≤ (1 / 100 : ℝ)

@[grind =]
theorem sjrpPolicyMatches_iff (costNN costBenchmark : ℝ) :
    sjrpPolicyMatches costNN costBenchmark ↔
      0 < costNN ∧ |costBenchmark - costNN| / costNN ≤ (1 / 100 : ℝ)  := by rfl

/-- Relative cost comparison *beats* (`> 1%`, §7, `minor1.tex` line 1445):
$(B - N) / N > 0.01$. -/
def sjrpPolicyBeats (costNN costBenchmark : ℝ) : Prop :=
  0 < costNN ∧ (1 / 100 : ℝ) < (costBenchmark - costNN) / costNN

@[grind =]
theorem sjrpPolicyBeats_iff (costNN costBenchmark : ℝ) :
    sjrpPolicyBeats costNN costBenchmark ↔
      0 < costNN ∧ (1 / 100 : ℝ) < (costBenchmark - costNN) / costNN  := by rfl

end BenchmarkDefs

end Papers.arxiv_2511_11830

end
