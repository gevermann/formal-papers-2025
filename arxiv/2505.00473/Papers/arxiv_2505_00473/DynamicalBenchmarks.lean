module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuwen Sun, Lihong Feng, Peter Benner,
   "Spatially-Enhanced Temporal Fusion Transformer: Interpretable Multi-Output Prediction for
   Parametric Dynamical Systems with Time-Varying Inputs", arXiv:2505.00473 (v2),
   https://arxiv.org/abs/2505.00473. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parametric Dynamical Systems, Error Measure, and Benchmark Models

This module formalizes Section 2.1 and Section 4 of Shuwen Sun, Lihong Feng, and Peter Benner,
*"Spatially-Enhanced Temporal Fusion Transformer: Interpretable Multi-Output Prediction for
Parametric Dynamical Systems with Time-Varying Inputs"* (`arXiv:2505.00473v2`).

## Main declarations

* `Papers.«arxiv-2505.00473».ParametricDAE`,
  `Papers.«arxiv-2505.00473».ParametricDAE.IsSolution`,
  `Papers.«arxiv-2505.00473».ParametricDAE.outputTrajectory`,
  `Papers.«arxiv-2505.00473».ParametricDAE.isSolution_iff_ode_of_massMatrix_one`: parametric
  differential-algebraic equation (DAE) systems with time-varying inputs and multiple outputs
  (Section 2.1, Eq. (1)).
* `Papers.«arxiv-2505.00473».meanRelativeL2Error`,
  `Papers.«arxiv-2505.00473».meanRelativeL2Error_nonneg`,
  `Papers.«arxiv-2505.00473».meanRelativeL2Error_self`: mean relative $\mathcal{L}_2$ output
  prediction error $\epsilon_k$ (Section 4, Eq. (11)), together with the v1 piecewise
  absolute/relative error indicator `Papers.«arxiv-2505.00473».outputErrorIndicator`.
* `Papers.«arxiv-2505.00473».lorenz63RHS`,
  `Papers.«arxiv-2505.00473».lorenz63DAE`,
  `Papers.«arxiv-2505.00473».lorenz63RHS_origin`,
  `Papers.«arxiv-2505.00473».lorenz63RHS_nontrivial_equilibrium`: Lorenz-63 chaotic ODE benchmark
  parametrized by initial conditions and its equilibrium states (Section 4.1, Eq. (12)).
* `Papers.«arxiv-2505.00473».fitzHughNagumoReaction`,
  `Papers.«arxiv-2505.00473».fitzHughNagumoStimulus`,
  `Papers.«arxiv-2505.00473».IsFitzHughNagumoSolution`,
  `Papers.«arxiv-2505.00473».fitzHughNagumoBoundaryOutput`: FitzHugh-Nagumo reaction-diffusion
  PDE benchmark with cubic nonlinearity and boundary Neumann stimulus (Section 4.2,
  Eqs. (13)–(14)).
* `Papers.«arxiv-2505.00473».ferrocyanideVoltageInput`,
  `Papers.«arxiv-2505.00473».butlerVolmerReactionRate`,
  `Papers.«arxiv-2505.00473».butlerVolmerReactionRate_equilibrium_eq_zero`,
  `Papers.«arxiv-2505.00473».IsFerrocyanideSolution`,
  `Papers.«arxiv-2505.00473».ferrocyanideOutput`: Ferrocyanide oxidation reaction PDE-ODE
  benchmark governed by Fick's second law, charge balance, and Butler-Volmer kinetics
  (Section 4.3, Eqs. (15)–(18)).

## Source correspondence

* Section 2.1 (`\label{sec:sys}`, `\label{eq:fom}`): `ParametricDAE`,
  `ParametricDAE.IsSolution`, `ParametricDAE.outputTrajectory`,
  `ParametricDAE.isSolution_iff_ode_of_massMatrix_one`.
* Section 4 (`\label{sec:pred_results}`, `\label{eq:err_ind}`): `meanRelativeL2Error`,
  `meanRelativeL2Error_nonneg`, `meanRelativeL2Error_self`, and (from v1)
  `outputErrorIndicator`, `outputErrorIndicator_nonneg`, `outputErrorIndicator_self`.
* Section 4.1 (`\label{sec:Lorenz}`, `\label{eq:Lorenz}`): `lorenz63Sigma`, `lorenz63Rho`,
  `lorenz63Beta`, `lorenz63ParamDomain`, `lorenz63RHS`, `lorenz63DAE`,
  `lorenz63RHS_origin`, `lorenz63RHS_nontrivial_equilibrium`.
* Section 4.2 (`\label{sec:FitzHugh}`, `\label{eq:FitzHugh}`, `\label{eq:FitzHughIB}`):
  `fitzHughNagumoParamDomain`, `fitzHughNagumoReaction`, `fitzHughNagumoStimulus`,
  `fitzHughNagumoStimulus_nonneg`, `IsFitzHughNagumoSolution`, `fitzHughNagumoBoundaryOutput`.
* Section 4.3 (`\label{eq:fc_fick}`, `\label{eq:fc_charge}`, `\label{eq:ferr_reactionrate}`):
  `ferrocyanideParamDomain`, `ferrocyanideAngularFreq`, `ferrocyanideAngularFreq_mem_Icc`,
  `ferrocyanideVoltageInput`, `butlerVolmerReactionRate`,
  `butlerVolmerReactionRate_equilibrium_eq_zero`, `IsFerrocyanideSolution`,
  `ferrocyanideOutput`.
-/

@[expose] public section

namespace Papers.arxiv_2505_00473

open Matrix

/-! ### Section 2.1: Parametric Differential-Algebraic Equation Systems -/

/-- A parametric differential-algebraic equation (DAE) dynamical system (`\label{eq:fom}`) with
`p` static parameters, `N` state variables, `nI` external inputs, and `no` output quantities of
interest:
$\frac{d}{dt}(\boldsymbol{E}(\boldsymbol{\mu})\boldsymbol{x}(t, \boldsymbol{\mu})) =
F(\boldsymbol{x}(t, \boldsymbol{\mu}), \boldsymbol{\mu}) +
\boldsymbol{B}(\boldsymbol{\mu})\boldsymbol{u}(\boldsymbol{\mu}, t)$,
$\boldsymbol{x}(0, \boldsymbol{\mu}) = \boldsymbol{x}_0(\boldsymbol{\mu})$,
$\boldsymbol{y}(t, \boldsymbol{\mu}) =
\boldsymbol{C}(\boldsymbol{\mu})\boldsymbol{x}(t, \boldsymbol{\mu})$. -/
structure ParametricDAE (p N nI no : ℕ) where
  /-- Parameter domain $\mathcal{P} \subseteq \mathbb{R}^p$. -/
  paramDomain : Set (Fin p → ℝ)
  /-- Parameter-dependent mass matrix $\boldsymbol{E}(\boldsymbol{\mu}) \in
  \mathbb{R}^{N \times N}$. -/
  massMatrix : (Fin p → ℝ) → Matrix (Fin N) (Fin N) ℝ
  /-- Parameter-dependent input matrix $\boldsymbol{B}(\boldsymbol{\mu}) \in
  \mathbb{R}^{N \times n_I}$. -/
  inputMatrix : (Fin p → ℝ) → Matrix (Fin N) (Fin nI) ℝ
  /-- Parameter-dependent output matrix $\boldsymbol{C}(\boldsymbol{\mu}) \in
  \mathbb{R}^{n_o \times N}$. -/
  outputMatrix : (Fin p → ℝ) → Matrix (Fin no) (Fin N) ℝ
  /-- Nonlinear system vector field $F : \mathbb{R}^N \times \mathcal{P} \to \mathbb{R}^N$. -/
  nonlinearOp : (Fin N → ℝ) → (Fin p → ℝ) → (Fin N → ℝ)
  /-- External time-varying input signal
  $\boldsymbol{u}(\boldsymbol{\mu}, t) \in \mathbb{R}^{n_I}$. -/
  externalInput : (Fin p → ℝ) → ℝ → (Fin nI → ℝ)
  /-- Initial state $\boldsymbol{x}_0(\boldsymbol{\mu}) \in \mathbb{R}^N$. -/
  initialState : (Fin p → ℝ) → (Fin N → ℝ)

/-- A state trajectory `x : ℝ → Fin N → ℝ` solves `D : ParametricDAE p N nI no` on `[0, T]` at
parameter `μ` iff `μ ∈ D.paramDomain`, `x 0 = D.initialState μ`, and
$\frac{d}{dt}(\boldsymbol{E}(\boldsymbol{\mu})\boldsymbol{x}(t)) =
F(\boldsymbol{x}(t), \boldsymbol{\mu}) +
\boldsymbol{B}(\boldsymbol{\mu})\boldsymbol{u}(\boldsymbol{\mu}, t)$
for every $t \in [0, T]$ (`\label{eq:fom}`). -/
def ParametricDAE.IsSolution {p N nI no : ℕ} (D : ParametricDAE p N nI no)
    (T : ℝ) (μ : Fin p → ℝ) (x : ℝ → Fin N → ℝ) : Prop :=
  μ ∈ D.paramDomain ∧
    x 0 = D.initialState μ ∧
    ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ D.massMatrix μ *ᵥ x s)
        (D.nonlinearOp (x t) μ + D.inputMatrix μ *ᵥ D.externalInput μ t) (Set.Icc 0 T) t

/-- Output trajectory $\boldsymbol{y}(t, \boldsymbol{\mu}) =
\boldsymbol{C}(\boldsymbol{\mu})\boldsymbol{x}(t, \boldsymbol{\mu}) \in \mathbb{R}^{n_o}$
extracted from a state trajectory `x` (`\label{eq:fom}`). -/
def ParametricDAE.outputTrajectory {p N nI no : ℕ} (D : ParametricDAE p N nI no)
    (μ : Fin p → ℝ) (x : ℝ → Fin N → ℝ) (t : ℝ) : Fin no → ℝ :=
  D.outputMatrix μ *ᵥ x t

/-- When the mass matrix is the identity ($\boldsymbol{E}(\boldsymbol{\mu}) = I_N$), the DAE
system (`\label{eq:fom}`) reduces directly to an explicit system of ODEs. -/
theorem ParametricDAE.isSolution_iff_ode_of_massMatrix_one {p N nI no : ℕ}
    (D : ParametricDAE p N nI no) {T : ℝ} {μ : Fin p → ℝ}
    (hE : D.massMatrix μ = 1) (x : ℝ → Fin N → ℝ) :
    D.IsSolution T μ x ↔
      μ ∈ D.paramDomain ∧
      x 0 = D.initialState μ ∧
      ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt x
          (D.nonlinearOp (x t) μ + D.inputMatrix μ *ᵥ D.externalInput μ t) (Set.Icc 0 T) t := by
  simp [ParametricDAE.IsSolution, hE, Matrix.one_mulVec]

/-! ### Section 4: Output Error Measures -/

/-- Mean relative $\mathcal{L}_2$ error $\epsilon_k$ across `N` testing parameter samples
(v2, `\label{eq:err_ind}`, Eq. (11)):
$\epsilon_k = \frac{1}{N} \sum_{j=1}^N \frac{\|\hat{\boldsymbol{y}}_k^j - \boldsymbol{y}_k^j\|_2}
{\|\boldsymbol{y}_k^j\|_2}$. -/
noncomputable def meanRelativeL2Error {ι : Type*}
    (evalIdx : Finset ι) (N : ℕ) (yTrue yPred : Fin N → ι → ℝ) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ j : Fin N,
    Real.sqrt (∑ i ∈ evalIdx, (yPred j i - yTrue j i) ^ 2) /
      Real.sqrt (∑ i ∈ evalIdx, (yTrue j i) ^ 2)

/-- The mean relative $\mathcal{L}_2$ error $\epsilon_k$ (`\label{eq:err_ind}`) is always
nonnegative. -/
theorem meanRelativeL2Error_nonneg {ι : Type*}
    (evalIdx : Finset ι) (N : ℕ) (yTrue yPred : Fin N → ι → ℝ) :
    0 ≤ meanRelativeL2Error evalIdx N yTrue yPred := by
  unfold meanRelativeL2Error
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun j _ ↦ div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Exact prediction (`yPred = yTrue`) yields zero mean relative $\mathcal{L}_2$ error
$\epsilon_k = 0$. -/
@[simp]
theorem meanRelativeL2Error_self {ι : Type*}
    (evalIdx : Finset ι) (N : ℕ) (yTrue : Fin N → ι → ℝ) :
    meanRelativeL2Error evalIdx N yTrue yTrue = 0 := by
  simp [meanRelativeL2Error]

/-- Scalar output error indicator $\epsilon_y(\mu)$ (from `arXiv:2505.00473v1`,
`\label{eq:err_ind}`):
uses mean absolute error when the mean reference magnitude
$\frac{1}{n_t}\sum_{i \in I} |y(t_i, \mu)| \le 1$, and mean relative error
$\frac{1}{n_t}\sum_{i \in I} |\tilde{y}(t_i, \mu) - y(t_i, \mu)| / |y(t_i, \mu)|$
otherwise. -/
noncomputable def outputErrorIndicator {ι : Type*}
    (evalIdx : Finset ι) (nt : ℕ) (yTrue yPred : ι → ℝ) : ℝ :=
  if ((nt : ℝ)⁻¹) * ∑ i ∈ evalIdx, |yTrue i| ≤ 1 then
    ((nt : ℝ)⁻¹) * ∑ i ∈ evalIdx, |yPred i - yTrue i|
  else
    ((nt : ℝ)⁻¹) * ∑ i ∈ evalIdx, |yPred i - yTrue i| / |yTrue i|

/-- The v1 error indicator $\epsilon_y(\mu)$ is always nonnegative. -/
theorem outputErrorIndicator_nonneg {ι : Type*}
    (evalIdx : Finset ι) (nt : ℕ) (yTrue yPred : ι → ℝ) :
    0 ≤ outputErrorIndicator evalIdx nt yTrue yPred := by
  unfold outputErrorIndicator
  split_ifs
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg nt))
      (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg nt))
      (Finset.sum_nonneg fun i _ ↦ div_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Exact prediction (`yPred = yTrue`) yields zero v1 error indicator $\epsilon_y(\mu) = 0$. -/
@[simp]
theorem outputErrorIndicator_self {ι : Type*}
    (evalIdx : Finset ι) (nt : ℕ) (yTrue : ι → ℝ) :
    outputErrorIndicator evalIdx nt yTrue yTrue = 0 := by
  unfold outputErrorIndicator
  split_ifs <;> simp

/-! ### Section 4.1: Lorenz-63 Chaotic ODE Benchmark -/

/-- Standard Lorenz-63 Prandtl parameter $\sigma = 10$ (Section 4.1). -/
def lorenz63Sigma : ℝ := 10

/-- Standard Lorenz-63 Rayleigh parameter $\rho = 28$ (Section 4.1). -/
def lorenz63Rho : ℝ := 28

/-- Standard Lorenz-63 geometric parameter $\beta = 8/3$ (Section 4.1). -/
noncomputable def lorenz63Beta : ℝ := 8 / 3

/-- Initial-condition parameter domain
$[-20, 20] \times [-20, 20] \times [10, 40] \subset \mathbb{R}^3$
for the Lorenz-63 benchmark (Section 4.1). -/
def lorenz63ParamDomain : Set (Fin 3 → ℝ) :=
  {μ | μ 0 ∈ Set.Icc (-20) 20 ∧ μ 1 ∈ Set.Icc (-20) 20 ∧ μ 2 ∈ Set.Icc 10 40}

/-- Right-hand side vector field of the Lorenz-63 ODE system (`\label{eq:Lorenz}`):
$(\sigma(y_2 - y_1),\; y_1(\rho - y_3) - y_2,\; y_1 y_2 - \beta y_3)^T$. -/
def lorenz63RHS (σ ρ β : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![σ * (y 1 - y 0), y 0 * (ρ - y 2) - y 1, y 0 * y 1 - β * y 2]

/-- The Lorenz-63 benchmark formulated as a `ParametricDAE 3 3 1 3` with $\boldsymbol{E} = I_3$,
zero external input $\boldsymbol{B} = 0$, full-state observation $\boldsymbol{C} = I_3$, and
initial state $\boldsymbol{x}_0(\boldsymbol{\mu}) = \boldsymbol{\mu}$ (Section 4.1). -/
noncomputable def lorenz63DAE : ParametricDAE 3 3 1 3 where
  paramDomain := lorenz63ParamDomain
  massMatrix := fun _ ↦ 1
  inputMatrix := fun _ ↦ 0
  outputMatrix := fun _ ↦ 1
  nonlinearOp := fun y _ ↦ lorenz63RHS lorenz63Sigma lorenz63Rho lorenz63Beta y
  externalInput := fun _ _ ↦ 0
  initialState := fun μ ↦ μ

/-- The origin $(0, 0, 0)$ is an equilibrium of the Lorenz-63 vector field (`\label{eq:Lorenz}`). -/
theorem lorenz63RHS_origin (σ ρ β : ℝ) :
    lorenz63RHS σ ρ β 0 = 0 := by
  ext i
  fin_cases i <;> simp [lorenz63RHS]

/-- Any point $(s, s, \rho - 1)$ with $s^2 = \beta(\rho - 1)$ is a nontrivial convective
equilibrium of the Lorenz-63 vector field (`\label{eq:Lorenz}`). -/
theorem lorenz63RHS_nontrivial_equilibrium (σ ρ β s : ℝ) (hs : s ^ 2 = β * (ρ - 1)) :
    lorenz63RHS σ ρ β ![s, s, ρ - 1] = 0 := by
  ext i
  fin_cases i
  · simp [lorenz63RHS]
  · simp [lorenz63RHS]
  · simp [lorenz63RHS]
    linear_combination hs

/-! ### Section 4.2: FitzHugh-Nagumo Reaction-Diffusion PDE Benchmark -/

/-- Parameter domain $[0.01, 0.04] \times [0.025, 0.075]$ for
$\boldsymbol{\mu} = (\varepsilon, c)^T$ in the FitzHugh-Nagumo benchmark (Section 4.2). -/
noncomputable def fitzHughNagumoParamDomain : Set (Fin 2 → ℝ) :=
  {μ | μ 0 ∈ Set.Icc (1 / 100) (4 / 100) ∧ μ 1 ∈ Set.Icc (25 / 1000) (75 / 1000)}

/-- Cubic FitzHugh-Nagumo reaction nonlinearity $f(v) = v(v - 0.1)(1 - v)$ (Section 4.2). -/
noncomputable def fitzHughNagumoReaction (v : ℝ) : ℝ :=
  v * (v - 1 / 10) * (1 - v)

lemma fitzHughNagumoReaction_zero : fitzHughNagumoReaction 0 = 0 := by
  norm_num [fitzHughNagumoReaction]

lemma fitzHughNagumoReaction_tenth : fitzHughNagumoReaction (1 / 10) = 0 := by
  norm_num [fitzHughNagumoReaction]

lemma fitzHughNagumoReaction_one : fitzHughNagumoReaction 1 = 0 := by
  norm_num [fitzHughNagumoReaction]

/-- Boundary stimulus current $i_0(t) = 5 \times 10^4 t^3 e^{-15 t}$ (Section 4.2). -/
noncomputable def fitzHughNagumoStimulus (t : ℝ) : ℝ :=
  50000 * t ^ 3 * Real.exp (-15 * t)

@[simp]
lemma fitzHughNagumoStimulus_zero : fitzHughNagumoStimulus 0 = 0 := by
  simp [fitzHughNagumoStimulus]

/-- For all $t \ge 0$, the stimulus current $i_0(t)$ is nonnegative. -/
theorem fitzHughNagumoStimulus_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ fitzHughNagumoStimulus t := by
  unfold fitzHughNagumoStimulus
  positivity

/-- Governing PDE, initial conditions, and Neumann boundary conditions for the FitzHugh-Nagumo
model (`\label{eq:FitzHugh}`, `\label{eq:FitzHughIB}`) on $x \in [0, 1]$, $t \in [0, 5]$ with
$b = 0.5$ and $\gamma = 2$. -/
noncomputable def IsFitzHughNagumoSolution (μ : Fin 2 → ℝ) (v w : ℝ → ℝ → ℝ) : Prop :=
  μ ∈ fitzHughNagumoParamDomain ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, v x 0 = 0 ∧ w x 0 = 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 5,
      deriv (fun x ↦ v x t) 0 = -fitzHughNagumoStimulus t ∧
      deriv (fun x ↦ v x t) 1 = 0) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 5,
      μ 0 * deriv (fun s ↦ v x s) t =
        μ 0 * deriv (fun ξ ↦ deriv (fun η ↦ v η t) ξ) x +
          fitzHughNagumoReaction (v x t) - w x t + μ 1 ∧
      deriv (fun s ↦ w x s) t = (1 / 2) * v x t - 2 * w x t + μ 1)

/-- Two-component boundary output $\boldsymbol{y}(t, \boldsymbol{\mu}) =
(v(0, t, \boldsymbol{\mu}), w(0, t, \boldsymbol{\mu}))^T \in \mathbb{R}^2$ (Section 4.2). -/
def fitzHughNagumoBoundaryOutput (v w : ℝ → ℝ → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ![v 0 t, w 0 t]

/-! ### Section 4.3: Ferrocyanide Oxidation Reaction PDE-ODE Benchmark -/

/-- Parameter domain $[5, 500] \times [500, 5000]$ for $\boldsymbol{\mu} = (f, \omega_r)^T$
in the Ferrocyanide oxidation reaction benchmark (Section 4.3). -/
def ferrocyanideParamDomain : Set (Fin 2 → ℝ) :=
  {μ | μ 0 ∈ Set.Icc 5 500 ∧ μ 1 ∈ Set.Icc 500 5000}

/-- Angular frequency $\omega = 2 \pi f$ associated with ordinary frequency $f$ (Section 4.3). -/
noncomputable def ferrocyanideAngularFreq (f : ℝ) : ℝ :=
  2 * Real.pi * f

/-- Sampling $f \in [5, 500]$ places the angular frequency $\omega = 2\pi f$ inside
$[10\pi, 1000\pi]$ (Section 4.3). -/
theorem ferrocyanideAngularFreq_mem_Icc {f : ℝ} (hf : f ∈ Set.Icc (5 : ℝ) 500) :
    ferrocyanideAngularFreq f ∈ Set.Icc (10 * Real.pi) (1000 * Real.pi) := by
  unfold ferrocyanideAngularFreq
  have hpi : 0 ≤ Real.pi := Real.pi_nonneg
  constructor <;> nlinarith [hf.1, hf.2]

/-- Sinusoidal external voltage input $u(\omega, t) = E_0 + A \cos(\omega t)$ with $E_0 = 0.107$
and $A = 0.0536$ (Eq. (17)). -/
noncomputable def ferrocyanideVoltageInput (ω t : ℝ) : ℝ :=
  107 / 1000 + (536 / 10000) * Real.cos (ω * t)

/-- The sinusoidal voltage input oscillates within $0.0536$ of $E_0 = 0.107$. -/
theorem abs_ferrocyanideVoltageInput_sub_le (ω t : ℝ) :
    |ferrocyanideVoltageInput ω t - 107 / 1000| ≤ 536 / 10000 := by
  unfold ferrocyanideVoltageInput
  have hsub : 107 / 1000 + (536 / 10000) * Real.cos (ω * t) - 107 / 1000 =
      (536 / 10000) * Real.cos (ω * t) := by ring
  rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 536 / 10000)]
  exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)

/-- Butler-Volmer electrochemical reaction rate (`\label{eq:ferr_reactionrate}`):
$f_r = k_r \{ c_{\mathrm{red}} e^{\beta g (E - E_r)} -
c_{\mathrm{ox}} e^{-(1 - \beta) g (E - E_r)} \}$. -/
noncomputable def butlerVolmerReactionRate (kr Er β g cRed cOx E : ℝ) : ℝ :=
  kr * (cRed * Real.exp (β * g * (E - Er)) - cOx * Real.exp (-(1 - β) * g * (E - Er)))

/-- At equilibrium potential $E = E_r$ and equal dimensionless surface concentrations
$c_{\mathrm{red}} = c_{\mathrm{ox}}$, the net Butler-Volmer reaction rate vanishes. -/
theorem butlerVolmerReactionRate_equilibrium_eq_zero (kr Er β g c : ℝ) :
    butlerVolmerReactionRate kr Er β g c c Er = 0 := by
  simp [butlerVolmerReactionRate]

/-- Coupled Fickian diffusion PDEs (`\label{eq:fc_fick}`), double-layer charge balance ODE
(`\label{eq:fc_charge}`), and Butler-Volmer boundary flux conditions for the Ferrocyanide
oxidation reaction model (Section 4.3). -/
noncomputable def IsFerrocyanideSolution
    (Dox Dred Cdl Fa kr Er β g : ℝ)
    (cOxInf cRedInf : ℝ → ℝ → ℝ)
    (J : ℝ → ℝ → ℝ)
    (μ : Fin 2 → ℝ)
    (cOx cRed : ℝ → ℝ → ℝ)
    (ePot : ℝ → ℝ) : Prop :=
  μ ∈ ferrocyanideParamDomain ∧
    (∀ z > 0, ∀ t ≥ 0,
      deriv (fun s ↦ cOx z s) t = Dox * deriv (fun ζ ↦ deriv (fun η ↦ cOx η t) ζ) z ∧
      deriv (fun s ↦ cRed z s) t = Dred * deriv (fun ζ ↦ deriv (fun η ↦ cRed η t) ζ) z) ∧
    (∀ t ≥ 0,
      let fr := butlerVolmerReactionRate kr Er β g
        (cRed 0 t / cRedInf t (μ 1)) (cOx 0 t / cOxInf t (μ 1)) (ePot t)
      Dred * deriv (fun ζ ↦ cRed ζ t) 0 = fr ∧
      Dox * deriv (fun ζ ↦ cOx ζ t) 0 = -fr ∧
      Cdl * deriv ePot t =
        J (ePot t) (ferrocyanideVoltageInput (ferrocyanideAngularFreq (μ 0)) t) - Fa * fr)

/-- Three-component output $\boldsymbol{y}(t, \boldsymbol{\mu}) =
(J(E(t), u(\omega, t)), C_{\mathrm{ox}}(0, t), C_{\mathrm{red}}(0, t))^T \in \mathbb{R}^3$
of the Ferrocyanide oxidation reaction benchmark (Section 4.3). -/
noncomputable def ferrocyanideOutput
    (J : ℝ → ℝ → ℝ) (μ : Fin 2 → ℝ) (cOx cRed : ℝ → ℝ → ℝ) (ePot : ℝ → ℝ) (t : ℝ) :
    Fin 3 → ℝ :=
  ![J (ePot t) (ferrocyanideVoltageInput (ferrocyanideAngularFreq (μ 0)) t), cOx 0 t, cRed 0 t]

end Papers.arxiv_2505_00473
