module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas de Jong, Siep Weiland, Mircea Lazar, "A Kernelized Operator Approach to Nonlinear
Data-Enabled Predictive Control", arXiv:2501.17500v1, https://arxiv.org/abs/2501.17500. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2501_17500.Defs

/-!
# Discretized Van der Pol Oscillator and Stacked vs. Product Gaussian Kernels

This module formalizes Section V (*Illustrative example*) of Thomas de Jong, Siep Weiland, and
Mircea Lazar, *"A Kernelized Operator Approach to Nonlinear Data-Enabled Predictive Control"*
(`arXiv:2501.17500v1`, `root.tex` lines 454--565):

1. **Discretized Van der Pol oscillator**: `vanDerPolSystem` and its benchmark specialization
   `vanDerPolBenchmark` ($T_s = 1/10$, $\mu = 1$), complete coordinate evaluation APIs, exact
   controlled equilibrium characterization (`vanDerPolSystem_equilibrium_iff`,
   `vanDerPolSystem_target_equilibrium`), explicit 1-step and 2-step rollout formulas exhibiting
   the cubic-linear damping term $T_s \mu (1 - x_0^2) x_1$, and proofs of genuine state and
   multi-step output nonlinearity (`vanDerPolSystem_not_linear`,
   `vanDerPolSystem_not_linear_state_input`, `vanDerPolSystem_horizonOutput_not_linear`).
2. **Anisotropic stacked Gaussian kernel vs. product Gaussian kernel**: `StackedSpace`,
   `weightedStackedGaussian`, `stackedGram`, `stackedKernelVec`, `stackedPredictor`, and
   `productPredictorVec`, proving Hadamard Gram structure on general stacked datasets
   (`stackedGram_eq_hadamard`), exact kernel coincidence with `RKHS.prodKernel` via
   `Real.exp_add` (`weightedStackedGaussian_eq_prodKernel`), strict positive definiteness
   (`isStrictPdKernel_weightedStackedGaussian`, `benchmarkGaussianProduct_isStrictPdKernel`),
   exact product-grid Gram, Kronecker, and predictor equivalence (`stackedGram_eq_prodGram`,
   `stackedGram_eq_kronecker`, `stackedPredictor_eq_productPredictorVec`), and exact interpolation
   on any invertible training dataset (`productPredictorVec_outputDataMatrix_train`).
3. **Concrete non-degenerate Van der Pol dataset witness**: `benchmarkInputs`, `benchmarkStates`,
   and `vanDerPol_concrete_dataset_witness`, providing an explicit $N = 2$, $T_u = 2$, $T_x = 2$
   dataset for `vanDerPolBenchmark` that exercises the nonlinear Van der Pol damping term, yields
   strictly positive-definite and invertible input, state, and product Gram matrices at the
   benchmark bandwidths $\sigma_u = 50$ and $\sigma_x = 3$, produces an explicitly computed
   $2 \times 4$ output data matrix $Y$ of full row rank (`Function.Injective Y.vecMul` and
   `(Y * Yᵀ).PosDef`), and achieves exact multi-step output interpolation on every training pair.

## Main declarations

* `Papers.«arxiv-2501.17500».vanDerPolSystem`, `Papers.«arxiv-2501.17500».vanDerPolBenchmark`,
  `Papers.«arxiv-2501.17500».vanDerPolSystem_dynamics_zero`,
  `Papers.«arxiv-2501.17500».vanDerPolSystem_dynamics_one`,
  `Papers.«arxiv-2501.17500».vanDerPolSystem_outputMap_zero`.
* `Papers.«arxiv-2501.17500».vanDerPolSystem_equilibrium_iff`,
  `Papers.«arxiv-2501.17500».vanDerPolSystem_target_equilibrium`,
  `Papers.«arxiv-2501.17500».vanDerPolSystem_stateTraj_one_zero`,
  `Papers.«arxiv-2501.17500».vanDerPolSystem_stateTraj_one_one`,
  `Papers.«arxiv-2501.17500».vanDerPolSystem_outputTraj_one_zero`,
  `Papers.«arxiv-2501.17500».vanDerPolSystem_outputTraj_two_zero`,
  `Papers.«arxiv-2501.17500».vanDerPolSystem_horizonOutput_two_zero`,
  `Papers.«arxiv-2501.17500».vanDerPolSystem_horizonOutput_two_one`,
  `Papers.«arxiv-2501.17500».vanDerPolSystem_not_linear`,
  `Papers.«arxiv-2501.17500».vanDerPolSystem_not_linear_state_input`,
  `Papers.«arxiv-2501.17500».vanDerPolSystem_horizonOutput_not_linear`.
* `Papers.«arxiv-2501.17500».StackedSpace`, `Papers.«arxiv-2501.17500».weightedStackedGaussian`,
  `Papers.«arxiv-2501.17500».stackedGram`, `Papers.«arxiv-2501.17500».stackedKernelVec`,
  `Papers.«arxiv-2501.17500».stackedPredictor`, `Papers.«arxiv-2501.17500».productPredictorVec`.
* `Papers.«arxiv-2501.17500».weightedStackedGaussian_eq_exp_sum`,
  `Papers.«arxiv-2501.17500».weightedStackedGaussian_eq_prodKernel`,
  `Papers.«arxiv-2501.17500».isStrictPdKernel_weightedStackedGaussian`,
  `Papers.«arxiv-2501.17500».stackedGram_eq_hadamard`,
  `Papers.«arxiv-2501.17500».stackedGram_eq_prodGram`,
  `Papers.«arxiv-2501.17500».stackedGram_eq_kronecker`,
  `Papers.«arxiv-2501.17500».stackedKernelVec_eq_prodKernelVec`,
  `Papers.«arxiv-2501.17500».posDef_stackedGram_and_prodGram`,
  `Papers.«arxiv-2501.17500».stackedPredictor_eq_productPredictorVec`,
  `Papers.«arxiv-2501.17500».benchmarkGaussianProduct_isStrictPdKernel`,
  `Papers.«arxiv-2501.17500».productPredictorVec_outputDataMatrix_train`.
* `Papers.«arxiv-2501.17500».benchmarkInputs`, `Papers.«arxiv-2501.17500».benchmarkStates`,
  `Papers.«arxiv-2501.17500».vanDerPolBenchmark_outputDataMatrix_entries`,
  `Papers.«arxiv-2501.17500».vecMul_injective_vanDerPolBenchmark_outputDataMatrix`,
  `Papers.«arxiv-2501.17500».posDef_mul_transpose_vanDerPolBenchmark_outputDataMatrix`,
  `Papers.«arxiv-2501.17500».vanDerPol_concrete_dataset_witness`.

## Source correspondence

* `root.tex` (`arXiv:2501.17500v1`, Section V, lines 454--565):
  - Discretized Van der Pol oscillator Eq. (16) (lines 456--480) —
    `vanDerPolSystem`, `vanDerPolBenchmark`, `vanDerPolSystem_equilibrium_iff`,
    `vanDerPolSystem_target_equilibrium`, `vanDerPolSystem_outputTraj_one_zero`,
    `vanDerPolSystem_outputTraj_two_zero`, `vanDerPolSystem_not_linear`.
  - Gaussian factor kernels with $\sigma_u = 50$, $\sigma_x = 3$ (lines 509--513) —
    `benchmarkGaussianProduct_isStrictPdKernel`.
  - Stacked variable $\mathbf{z}_i = \mathrm{col}(x_i, \mathbf{u}_i)$, kernel vector
    $\mathbf{k}_z(\mathbf{z})$, and Gram matrix $K_z$ in Eq. (17) (lines 513--527) —
    `StackedSpace`, `stackedKernelVec`, `stackedGram`, `stackedGram_eq_hadamard`.
  - Multi-step product and stacked predictors $\mathbf{y}^{\mathrm{product}}_{[1,N]}$ and
    $\mathbf{y}^{\mathrm{stacked}}_{[1,N]}$ in Eqs. (18)--(19) (lines 529--532) —
    `productPredictorVec`, `stackedPredictor`, `willemsSystem_stacked_iff`,
    `willemsSystem_prod_iff_productPredictorVec`, `productPredictorVec_outputDataMatrix_train`.
  - Anisotropic weighted stacked Gaussian kernel and comparison with the product Gaussian kernel
    (line 533) — `weightedStackedGaussian`, `weightedStackedGaussian_eq_exp_sum`,
    `weightedStackedGaussian_eq_prodKernel`, `stackedGram_eq_prodGram`,
    `stackedGram_eq_kronecker`, `stackedPredictor_eq_productPredictorVec`.
  - Non-degenerate Van der Pol dataset and full-row-rank output matrix verification —
    `benchmarkInputs`, `benchmarkStates`, `vanDerPol_concrete_dataset_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2501_17500

open Matrix
open scoped Kronecker InnerProductSpace

/-! ### Discretized Van der Pol oscillator -/

section VanDerPol

/-- Forward-Euler discretized controlled Van der Pol oscillator with sampling period `Ts` and
damping parameter `μ`, having state dimension `2`, scalar input dimension `1`, and scalar position
readout `y = x₀`. -/
noncomputable def vanDerPolSystem (Ts μ : ℝ) : StateSpaceSystem 2 1 1 where
  dynamics x u :=
    WithLp.toLp 2
      ![x 0 + Ts * x 1, -Ts * x 0 + x 1 + Ts * u 0 + Ts * μ * (1 - x 0 ^ 2) * x 1]
  outputMap x := WithLp.toLp 2 ![x 0]

/-- Definitional equation for `Papers.«arxiv-2501.17500».vanDerPolSystem`. -/
theorem vanDerPolSystem_def (Ts μ : ℝ) :
    vanDerPolSystem Ts μ =
      { dynamics := fun x u ↦
          WithLp.toLp 2
            ![x 0 + Ts * x 1, -Ts * x 0 + x 1 + Ts * u 0 + Ts * μ * (1 - x 0 ^ 2) * x 1]
        outputMap := fun x ↦ WithLp.toLp 2 ![x 0] } :=
  rfl

/-- First state coordinate update $x_0^+ = x_0 + T_s x_1$ of `vanDerPolSystem`. -/
@[simp, grind =]
theorem vanDerPolSystem_dynamics_zero (Ts μ : ℝ) (x : StateSpace 2)
    (u : EuclideanSpace ℝ (Fin 1)) :
    (vanDerPolSystem Ts μ).dynamics x u 0 = x 0 + Ts * x 1 :=
  rfl

/-- Second state coordinate update
$x_1^+ = -T_s x_0 + x_1 + T_s u_0 + T_s \mu (1 - x_0^2) x_1$ of `vanDerPolSystem`. -/
@[simp, grind =]
theorem vanDerPolSystem_dynamics_one (Ts μ : ℝ) (x : StateSpace 2)
    (u : EuclideanSpace ℝ (Fin 1)) :
    (vanDerPolSystem Ts μ).dynamics x u 1 =
      -Ts * x 0 + x 1 + Ts * u 0 + Ts * μ * (1 - x 0 ^ 2) * x 1 :=
  rfl

/-- Scalar position readout $y_0 = x_0$ of `vanDerPolSystem`. -/
@[simp, grind =]
theorem vanDerPolSystem_outputMap_zero (Ts μ : ℝ) (x : StateSpace 2) :
    (vanDerPolSystem Ts μ).outputMap x 0 = x 0 :=
  rfl

/-- Benchmark discretized Van der Pol oscillator with sampling period $T_s = 1/10$ and damping
parameter $\mu = 1$. -/
noncomputable def vanDerPolBenchmark : StateSpaceSystem 2 1 1 :=
  vanDerPolSystem (1 / 10) 1

/-- Definitional equation for `Papers.«arxiv-2501.17500».vanDerPolBenchmark`. -/
theorem vanDerPolBenchmark_def :
    vanDerPolBenchmark = vanDerPolSystem (1 / 10) 1 :=
  rfl

@[simp, grind =]
theorem vanDerPolBenchmark_dynamics_zero (x : StateSpace 2) (u : EuclideanSpace ℝ (Fin 1)) :
    vanDerPolBenchmark.dynamics x u 0 = x 0 + (1 / 10) * x 1 :=
  rfl

@[simp, grind =]
theorem vanDerPolBenchmark_dynamics_one (x : StateSpace 2) (u : EuclideanSpace ℝ (Fin 1)) :
    vanDerPolBenchmark.dynamics x u 1 =
      -(1 / 10) * x 0 + x 1 + (1 / 10) * u 0 + (1 / 10) * (1 - x 0 ^ 2) * x 1 := by
  rw [vanDerPolBenchmark_def, vanDerPolSystem_dynamics_one, mul_one]

@[simp, grind =]
theorem vanDerPolBenchmark_outputMap_zero (x : StateSpace 2) :
    vanDerPolBenchmark.outputMap x 0 = x 0 :=
  rfl

/-- The origin `x = 0` under zero input `u = 0` is a fixed point of `vanDerPolSystem Ts μ` for all
parameters `Ts` and `μ`. -/
@[simp]
theorem vanDerPolSystem_dynamics_zero_zero (Ts μ : ℝ) :
    (vanDerPolSystem Ts μ).dynamics 0 0 = 0 := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp

/-- Exact controlled equilibrium characterization for `vanDerPolSystem`: whenever the sampling
period satisfies `Ts ≠ 0`, a state-input pair `(x, u)` is a fixed point `dynamics x u = x` if and
only if the velocity coordinate vanishes (`x 1 = 0`) and the scalar control matches the position
coordinate (`u 0 = x 0`). -/
theorem vanDerPolSystem_equilibrium_iff {Ts : ℝ} (hTs : Ts ≠ 0) (μ : ℝ)
    (x : StateSpace 2) (u : EuclideanSpace ℝ (Fin 1)) :
    (vanDerPolSystem Ts μ).dynamics x u = x ↔ x 1 = 0 ∧ u 0 = x 0 := by
  rw [PiLp.ext_iff, Fin.forall_fin_two, vanDerPolSystem_dynamics_zero,
    vanDerPolSystem_dynamics_one]
  constructor
  · rintro ⟨h0, h1⟩
    have hx1 : x 1 = 0 := by
      have hmul : Ts * x 1 = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hTs
    rw [hx1] at h1
    have hu0 : u 0 = x 0 := by
      have hmul : Ts * (u 0 - x 0) = 0 := by ring_nf; linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hTs)
    exact ⟨hx1, hu0⟩
  · rintro ⟨hx1, hu0⟩
    rw [hx1, hu0]
    constructor <;> ring

/-- Reference-tracking equilibrium property: for every scalar output target `r : ℝ`, the state
`x = (r, 0)` paired with constant input `u = r` is an equilibrium of `vanDerPolSystem Ts μ` with
readout `y = r`. -/
theorem vanDerPolSystem_target_equilibrium (Ts μ r : ℝ) :
    let x : StateSpace 2 := WithLp.toLp 2 ![r, 0]
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![r]
    (vanDerPolSystem Ts μ).dynamics x u = x ∧
      (vanDerPolSystem Ts μ).outputMap x = WithLp.toLp 2 ![r] := by
  refine ⟨PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩), PiLp.ext (Fin.forall_fin_one.mpr ?_)⟩
  · simp
  · simp
  · simp

/-- Explicit 1-step first state coordinate rollout of `vanDerPolSystem`. -/
theorem vanDerPolSystem_stateTraj_one_zero (Ts μ : ℝ) (x₀ : StateSpace 2)
    (u : ℕ → EuclideanSpace ℝ (Fin 1)) :
    (vanDerPolSystem Ts μ).stateTraj x₀ u 1 0 = x₀ 0 + Ts * x₀ 1 := by
  simp

/-- Explicit 1-step second state coordinate rollout of `vanDerPolSystem`, exhibiting the nonlinear
damping term `Ts * μ * (1 - x₀ 0 ^ 2) * x₀ 1`. -/
theorem vanDerPolSystem_stateTraj_one_one (Ts μ : ℝ) (x₀ : StateSpace 2)
    (u : ℕ → EuclideanSpace ℝ (Fin 1)) :
    (vanDerPolSystem Ts μ).stateTraj x₀ u 1 1 =
      -Ts * x₀ 0 + x₀ 1 + Ts * u 0 0 + Ts * μ * (1 - x₀ 0 ^ 2) * x₀ 1 := by
  simp

/-- Explicit 1-step output rollout $y(1) = x_0(0) + T_s x_1(0)$ of `vanDerPolSystem`. -/
theorem vanDerPolSystem_outputTraj_one_zero (Ts μ : ℝ) (x₀ : StateSpace 2)
    (u : ℕ → EuclideanSpace ℝ (Fin 1)) :
    (vanDerPolSystem Ts μ).outputTraj x₀ u 1 0 = x₀ 0 + Ts * x₀ 1 := by
  simp

/-- Explicit 2-step output rollout $y(2)$ of `vanDerPolSystem`, showing how the nonlinear state
interaction $T_s \mu (1 - x_0^2) x_1$ enters the observed position output at step `2`. -/
theorem vanDerPolSystem_outputTraj_two_zero (Ts μ : ℝ) (x₀ : StateSpace 2)
    (u : ℕ → EuclideanSpace ℝ (Fin 1)) :
    (vanDerPolSystem Ts μ).outputTraj x₀ u 2 0 =
      x₀ 0 + Ts * x₀ 1 +
        Ts * (-Ts * x₀ 0 + x₀ 1 + Ts * u 0 0 + Ts * μ * (1 - x₀ 0 ^ 2) * x₀ 1) := by
  change (vanDerPolSystem Ts μ).outputTraj x₀ u (1 + 1) 0 = _
  simp

/-- Explicit 1-step finite-horizon output coordinate `(0, 0)` of `vanDerPolSystem` on horizon
`N = 2`. -/
theorem vanDerPolSystem_horizonOutput_two_zero (Ts μ : ℝ) (u : InputSpace 2 1)
    (x₀ : StateSpace 2) :
    (vanDerPolSystem Ts μ).horizonOutput u x₀ (0, 0) = x₀ 0 + Ts * x₀ 1 := by
  rw [StateSpaceSystem.horizonOutput_apply, vanDerPolSystem_outputMap_zero,
    StateSpaceSystem.horizonState_succ, Fin.castSucc_zero, StateSpaceSystem.horizonState_zero,
    vanDerPolSystem_dynamics_zero]

/-- Explicit 2-step finite-horizon output coordinate `(1, 0)` of `vanDerPolSystem` on horizon
`N = 2`. -/
theorem vanDerPolSystem_horizonOutput_two_one (Ts μ : ℝ) (u : InputSpace 2 1)
    (x₀ : StateSpace 2) :
    (vanDerPolSystem Ts μ).horizonOutput u x₀ (1, 0) =
      x₀ 0 + Ts * x₀ 1 +
        Ts * (-Ts * x₀ 0 + x₀ 1 + Ts * u (0, 0) + Ts * μ * (1 - x₀ 0 ^ 2) * x₀ 1) := by
  have h1 : ((1 : Fin 2).castSucc : Fin 3) = (0 : Fin 2).succ := rfl
  rw [StateSpaceSystem.horizonOutput_apply, vanDerPolSystem_outputMap_zero,
    StateSpaceSystem.horizonState_succ, h1, StateSpaceSystem.horizonState_succ,
    Fin.castSucc_zero, StateSpaceSystem.horizonState_zero, vanDerPolSystem_dynamics_zero,
    vanDerPolSystem_dynamics_zero, vanDerPolSystem_dynamics_one, inputAt_apply]

/-- Genuine state nonlinearity of `vanDerPolSystem`: whenever `Ts ≠ 0` and `μ ≠ 0`, the unforced
state transition map `x ↦ (vanDerPolSystem Ts μ).dynamics x 0` is not represented by any linear map
on `StateSpace 2`. -/
theorem vanDerPolSystem_not_linear {Ts μ : ℝ} (hTs : Ts ≠ 0) (hμ : μ ≠ 0) :
    ¬ ∃ A : StateSpace 2 →ₗ[ℝ] StateSpace 2,
      ∀ x : StateSpace 2, (vanDerPolSystem Ts μ).dynamics x 0 = A x := by
  rintro ⟨A, hA⟩
  let e₀ : StateSpace 2 := WithLp.toLp 2 ![1, 0]
  let e₁ : StateSpace 2 := WithLp.toLp 2 ![0, 1]
  have hlin :
      (vanDerPolSystem Ts μ).dynamics (e₀ + e₁) 0 =
        (vanDerPolSystem Ts μ).dynamics e₀ 0 + (vanDerPolSystem Ts μ).dynamics e₁ 0 := by
    rw [hA (e₀ + e₁), map_add, ← hA e₀, ← hA e₁]
  have hcoord := congrArg (fun v : StateSpace 2 ↦ v 1) hlin
  simp only [PiLp.add_apply, vanDerPolSystem_dynamics_one, PiLp.zero_apply, e₀, e₁,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hcoord
  have hprod : Ts * μ = 0 := by linarith
  exact mul_ne_zero hTs hμ hprod

/-- Corollary of `vanDerPolSystem_not_linear`: for `Ts ≠ 0` and `μ ≠ 0`, `vanDerPolSystem Ts μ`
cannot be written as a linear time-invariant state transition `A x + B u`. -/
theorem vanDerPolSystem_not_linear_state_input {Ts μ : ℝ} (hTs : Ts ≠ 0) (hμ : μ ≠ 0) :
    ¬ ∃ (A : StateSpace 2 →ₗ[ℝ] StateSpace 2)
        (B : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] StateSpace 2),
      ∀ (x : StateSpace 2) (u : EuclideanSpace ℝ (Fin 1)),
        (vanDerPolSystem Ts μ).dynamics x u = A x + B u := by
  rintro ⟨A, B, hAB⟩
  refine vanDerPolSystem_not_linear hTs hμ ⟨A, fun x ↦ ?_⟩
  rw [hAB x 0, map_zero, add_zero]

/-- Genuine multi-step input-output nonlinearity of `vanDerPolSystem`: for `Ts ≠ 0` and `μ ≠ 0`,
the 2-step zero-input output map `x₀ ↦ (vanDerPolSystem Ts μ).horizonOutput 0 x₀` is not linear in
the initial state `x₀`. -/
theorem vanDerPolSystem_horizonOutput_not_linear {Ts μ : ℝ} (hTs : Ts ≠ 0) (hμ : μ ≠ 0) :
    ¬ ∃ L : StateSpace 2 →ₗ[ℝ] OutputSpace 2 1,
      ∀ x₀ : StateSpace 2, (vanDerPolSystem Ts μ).horizonOutput (0 : InputSpace 2 1) x₀ = L x₀ := by
  rintro ⟨L, hL⟩
  let e₀ : StateSpace 2 := WithLp.toLp 2 ![1, 0]
  let e₁ : StateSpace 2 := WithLp.toLp 2 ![0, 1]
  have hlin :
      (vanDerPolSystem Ts μ).horizonOutput (0 : InputSpace 2 1) (e₀ + e₁) =
        (vanDerPolSystem Ts μ).horizonOutput (0 : InputSpace 2 1) e₀ +
          (vanDerPolSystem Ts μ).horizonOutput (0 : InputSpace 2 1) e₁ := by
    rw [hL (e₀ + e₁), map_add, ← hL e₀, ← hL e₁]
  have hcoord := congrArg (fun y : OutputSpace 2 1 ↦ y (1, 0)) hlin
  simp only [PiLp.add_apply, vanDerPolSystem_horizonOutput_two_one, PiLp.zero_apply, e₀, e₁,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hcoord
  have hprod : Ts ^ 2 * μ = 0 := by linarith
  exact mul_ne_zero (pow_ne_zero 2 hTs) hμ hprod

end VanDerPol

/-! ### Weighted stacked Gaussian kernel vs. product Gaussian kernel -/

section StackedVsProduct

/-- Stacked initial-state and finite-horizon input space $\mathbb{R}^n \times \mathcal{U}$ modeling
$\mathbf{z} = \mathrm{col}(x, \mathbf{u})$. -/
abbrev StackedSpace (N n m : ℕ) : Type :=
  StateSpace n × InputSpace N m

/-- Anisotropic weighted Gaussian radial basis kernel on `StackedSpace N n m` with state bandwidth
`σ_x` and input-sequence bandwidth `σ_u`:
$$k(\mathbf{z}_1, \mathbf{z}_2) =
  \exp\!\left(-\left(\frac{1}{\sigma_x^2}\|x_1 - x_2\|_2^2 +
    \frac{1}{\sigma_u^2}\|\mathbf{u}_1 - \mathbf{u}_2\|_2^2\right)\right).$$ -/
noncomputable def weightedStackedGaussian {N n m : ℕ} (σ_x σ_u : ℝ)
    (z₁ z₂ : StackedSpace N n m) : ℝ :=
  Real.exp (-((1 / σ_x ^ 2) * ‖z₁.1 - z₂.1‖ ^ 2 + (1 / σ_u ^ 2) * ‖z₁.2 - z₂.2‖ ^ 2))

/-- Definitional equation for `Papers.«arxiv-2501.17500».weightedStackedGaussian`. -/
theorem weightedStackedGaussian_def {N n m : ℕ} (σ_x σ_u : ℝ)
    (z₁ z₂ : StackedSpace N n m) :
    weightedStackedGaussian σ_x σ_u z₁ z₂ =
      Real.exp (-((1 / σ_x ^ 2) * ‖z₁.1 - z₂.1‖ ^ 2 + (1 / σ_u ^ 2) * ‖z₁.2 - z₂.2‖ ^ 2)) :=
  rfl

@[simp, grind =]
theorem weightedStackedGaussian_self {N n m : ℕ} (σ_x σ_u : ℝ) (z : StackedSpace N n m) :
    weightedStackedGaussian σ_x σ_u z z = 1 := by
  simp [weightedStackedGaussian_def]

/-- Symmetry of `weightedStackedGaussian`. -/
theorem weightedStackedGaussian_symm {N n m : ℕ} (σ_x σ_u : ℝ)
    (z₁ z₂ : StackedSpace N n m) :
    weightedStackedGaussian σ_x σ_u z₁ z₂ = weightedStackedGaussian σ_x σ_u z₂ z₁ := by
  simp only [weightedStackedGaussian_def, norm_sub_rev]

/-- Strict positivity of every value of `weightedStackedGaussian`. -/
theorem weightedStackedGaussian_pos {N n m : ℕ} (σ_x σ_u : ℝ)
    (z₁ z₂ : StackedSpace N n m) :
    0 < weightedStackedGaussian σ_x σ_u z₁ z₂ :=
  Real.exp_pos _

/-- Coordinatewise weighted-sum representation of `weightedStackedGaussian`, matching
$\exp\!\left(-\sum_{i=1}^n \frac{1}{\sigma_x^2} (x_{1,i} - x_{2,i})^2
  - \sum_{k,j} \frac{1}{\sigma_u^2} (u_{1,k,j} - u_{2,k,j})^2\right)$. -/
theorem weightedStackedGaussian_eq_exp_sum {N n m : ℕ} (σ_x σ_u : ℝ)
    (z₁ z₂ : StackedSpace N n m) :
    weightedStackedGaussian σ_x σ_u z₁ z₂ =
      Real.exp
        (-((∑ i : Fin n, (1 / σ_x ^ 2) * (z₁.1 i - z₂.1 i) ^ 2) +
            ∑ kj : Fin N × Fin m, (1 / σ_u ^ 2) * (z₁.2 kj - z₂.2 kj) ^ 2)) := by
  rw [weightedStackedGaussian_def, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.mul_sum]
  simp only [PiLp.sub_apply]

/-- Stacked Gram matrix $K_z \in \mathbb{R}^{\iota \times \iota}$ associated with a stacked kernel
`k_z` and sample family `z : ι → StackedSpace N n m`. -/
def stackedGram {N n m : ℕ} {ι : Type*} (k_z : StackedSpace N n m → StackedSpace N n m → ℝ)
    (z : ι → StackedSpace N n m) : Matrix ι ι ℝ :=
  RKHS.gramMatrix k_z z

/-- Definitional equation for `Papers.«arxiv-2501.17500».stackedGram`. -/
theorem stackedGram_def {N n m : ℕ} {ι : Type*}
    (k_z : StackedSpace N n m → StackedSpace N n m → ℝ) (z : ι → StackedSpace N n m) :
    stackedGram k_z z = RKHS.gramMatrix k_z z :=
  rfl

@[simp, grind =]
theorem stackedGram_apply {N n m : ℕ} {ι : Type*}
    (k_z : StackedSpace N n m → StackedSpace N n m → ℝ) (z : ι → StackedSpace N n m) (i j : ι) :
    stackedGram k_z z i j = k_z (z i) (z j) := by
  rw [stackedGram_def, RKHS.gramMatrix_apply]

/-- Stacked kernel evaluation vector $\mathbf{k}_z(\mathbf{w})$ at query point
`w : StackedSpace N n m` against sample family `z : ι → StackedSpace N n m`. -/
def stackedKernelVec {N n m : ℕ} {ι : Type*} (k_z : StackedSpace N n m → StackedSpace N n m → ℝ)
    (z : ι → StackedSpace N n m) (w : StackedSpace N n m) : ι → ℝ :=
  RKHS.kernelVec k_z z w

/-- Definitional equation for `Papers.«arxiv-2501.17500».stackedKernelVec`. -/
theorem stackedKernelVec_def {N n m : ℕ} {ι : Type*}
    (k_z : StackedSpace N n m → StackedSpace N n m → ℝ) (z : ι → StackedSpace N n m)
    (w : StackedSpace N n m) :
    stackedKernelVec k_z z w = RKHS.kernelVec k_z z w :=
  rfl

@[simp, grind =]
theorem stackedKernelVec_apply {N n m : ℕ} {ι : Type*}
    (k_z : StackedSpace N n m → StackedSpace N n m → ℝ) (z : ι → StackedSpace N n m)
    (w : StackedSpace N n m) (i : ι) :
    stackedKernelVec k_z z w i = k_z w (z i) := by
  rw [stackedKernelVec_def, RKHS.kernelVec_apply]

/-- Multi-step output predictor $\mathbf{y}^{\mathrm{stacked}} = Y K_z^{-1} \mathbf{k}_z(x, u)$
for the stacked kernel formulation. -/
noncomputable def stackedPredictor {N n m : ℕ} {r ι : Type*} [Fintype ι] [DecidableEq ι]
    (k_z : StackedSpace N n m → StackedSpace N n m → ℝ) (z : ι → StackedSpace N n m)
    (Y : Matrix r ι ℝ) (x : StateSpace n) (u : InputSpace N m) : r → ℝ :=
  Y *ᵥ ((stackedGram k_z z)⁻¹ *ᵥ stackedKernelVec k_z z (x, u))

/-- Definitional equation for `Papers.«arxiv-2501.17500».stackedPredictor`. -/
theorem stackedPredictor_def {N n m : ℕ} {r ι : Type*} [Fintype ι] [DecidableEq ι]
    (k_z : StackedSpace N n m → StackedSpace N n m → ℝ) (z : ι → StackedSpace N n m)
    (Y : Matrix r ι ℝ) (x : StateSpace n) (u : InputSpace N m) :
    stackedPredictor k_z z Y x u =
      Y *ᵥ ((stackedGram k_z z)⁻¹ *ᵥ stackedKernelVec k_z z (x, u)) :=
  rfl

/-- Multi-step output predictor $\mathbf{y}^{\mathrm{product}} = Y K_\otimes^{-1}
\mathbf{k}_\otimes(u, x)$ for the product-kernel formulation. -/
noncomputable def productPredictorVec {N n m T_u T_x : ℕ} {r : Type*}
    (k_u : InputSpace N m → InputSpace N m → ℝ) (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (Y : Matrix r (Fin T_u × Fin T_x) ℝ) (u : InputSpace N m) (x : StateSpace n) : r → ℝ :=
  Y *ᵥ ((prodGram k_u k_x U X₀)⁻¹ *ᵥ prodKernelVec k_u k_x U X₀ u x)

/-- Definitional equation for `Papers.«arxiv-2501.17500».productPredictorVec`. -/
theorem productPredictorVec_def {N n m T_u T_x : ℕ} {r : Type*}
    (k_u : InputSpace N m → InputSpace N m → ℝ) (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (Y : Matrix r (Fin T_u × Fin T_x) ℝ) (u : InputSpace N m) (x : StateSpace n) :
    productPredictorVec k_u k_x U X₀ Y u x =
      Y *ᵥ ((prodGram k_u k_x U X₀)⁻¹ *ᵥ prodKernelVec k_u k_x U X₀ u x) :=
  rfl

/-- When `stackedGram k_z z` is invertible, the stacked Willems linear system uniquely characterizes
`stackedPredictor`. -/
theorem willemsSystem_stacked_iff {N n m : ℕ} {r ι : Type*} [Fintype ι] [DecidableEq ι]
    {k_z : StackedSpace N n m → StackedSpace N n m → ℝ} {z : ι → StackedSpace N n m}
    (hK : IsUnit (stackedGram k_z z)) (Y : Matrix r ι ℝ) (x : StateSpace n)
    (u : InputSpace N m) (g : ι → ℝ) (y : r → ℝ) :
    WillemsSystem (stackedGram k_z z) (stackedKernelVec k_z z (x, u)) Y g y ↔
      g = (stackedGram k_z z)⁻¹ *ᵥ stackedKernelVec k_z z (x, u) ∧
        y = stackedPredictor k_z z Y x u :=
  willemsSystem_unique_output_of_isUnit hK (stackedKernelVec k_z z (x, u)) Y g y

/-- When `prodGram k_u k_x U X₀` is invertible, the product-kernel Willems linear system uniquely
characterizes `productPredictorVec`. -/
theorem willemsSystem_prod_iff_productPredictorVec {N n m T_u T_x : ℕ} {r : Type*}
    {k_u : InputSpace N m → InputSpace N m → ℝ} {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    (hK : IsUnit (prodGram k_u k_x U X₀)) (Y : Matrix r (Fin T_u × Fin T_x) ℝ)
    (u : InputSpace N m) (x : StateSpace n) (g : Fin T_u × Fin T_x → ℝ) (y : r → ℝ) :
    WillemsSystem (prodGram k_u k_x U X₀) (prodKernelVec k_u k_x U X₀ u x) Y g y ↔
      g = (prodGram k_u k_x U X₀)⁻¹ *ᵥ prodKernelVec k_u k_x U X₀ u x ∧
        y = productPredictorVec k_u k_x U X₀ Y u x :=
  willemsSystem_unique_output_of_isUnit hK (prodKernelVec k_u k_x U X₀ u x) Y g y

/-- Exact kernel identity: for all real bandwidth parameters `σ_x, σ_u : ℝ`, the anisotropic
weighted stacked Gaussian kernel on `(x₁, u₁)` and `(x₂, u₂)` coincides with the product of the
input Gaussian kernel `RKHS.gaussianKernel σ_u` and state Gaussian kernel
`RKHS.gaussianKernel σ_x` evaluated on `(u₁, x₁)` and `(u₂, x₂)`. -/
theorem weightedStackedGaussian_eq_prodKernel {N n m : ℕ} (σ_x σ_u : ℝ)
    (x₁ x₂ : StateSpace n) (u₁ u₂ : InputSpace N m) :
    weightedStackedGaussian σ_x σ_u (x₁, u₁) (x₂, u₂) =
      RKHS.prodKernel
        (RKHS.gaussianKernel (E := InputSpace N m) σ_u)
        (RKHS.gaussianKernel (E := StateSpace n) σ_x)
        (u₁, x₁) (u₂, x₂) := by
  rw [weightedStackedGaussian_def, RKHS.prodKernel_apply, RKHS.gaussianKernel_def,
    RKHS.gaussianKernel_def, ← Real.exp_add]
  congr 1
  ring

/-- Same-order product-kernel factorization of `weightedStackedGaussian` on `StackedSpace N n m`. -/
theorem weightedStackedGaussian_eq_prodKernel_sameOrder {N n m : ℕ} (σ_x σ_u : ℝ)
    (z₁ z₂ : StackedSpace N n m) :
    weightedStackedGaussian σ_x σ_u z₁ z₂ =
      RKHS.prodKernel
        (RKHS.gaussianKernel (E := StateSpace n) σ_x)
        (RKHS.gaussianKernel (E := InputSpace N m) σ_u)
        z₁ z₂ := by
  rw [weightedStackedGaussian_def, RKHS.prodKernel_apply, RKHS.gaussianKernel_def,
    RKHS.gaussianKernel_def, ← Real.exp_add]
  congr 1
  ring

/-- For positive bandwidths `0 < σ_x` and `0 < σ_u`, `weightedStackedGaussian σ_x σ_u` is a
strictly positive-definite scalar kernel on `StackedSpace N n m`. -/
theorem isStrictPdKernel_weightedStackedGaussian {N n m : ℕ} {σ_x σ_u : ℝ}
    (hσx : 0 < σ_x) (hσu : 0 < σ_u) :
    RKHS.IsStrictPdKernel (weightedStackedGaussian (N := N) (n := n) (m := m) σ_x σ_u) := by
  have heq : weightedStackedGaussian (N := N) (n := n) (m := m) σ_x σ_u =
      RKHS.prodKernel
        (RKHS.gaussianKernel (E := StateSpace n) σ_x)
        (RKHS.gaussianKernel (E := InputSpace N m) σ_u) := by
    ext z₁ z₂
    exact weightedStackedGaussian_eq_prodKernel_sameOrder σ_x σ_u z₁ z₂
  rw [heq]
  exact (RKHS.isStrictPdKernel_gaussianKernel hσx).prod (RKHS.isStrictPdKernel_gaussianKernel hσu)

/-- On an arbitrary stacked trajectory dataset `z : ι → StackedSpace N n m`, the stacked Gram matrix
of `weightedStackedGaussian σ_x σ_u` factors entrywise as the Hadamard product of the state and
input Gaussian Gram matrices along `z`. -/
theorem stackedGram_eq_hadamard {N n m : ℕ} {ι : Type*} (σ_x σ_u : ℝ)
    (z : ι → StackedSpace N n m) :
    stackedGram (weightedStackedGaussian σ_x σ_u) z =
      Matrix.hadamard
        (RKHS.gramMatrix (RKHS.gaussianKernel σ_x) (Prod.fst ∘ z))
        (RKHS.gramMatrix (RKHS.gaussianKernel σ_u) (Prod.snd ∘ z)) := by
  ext i j
  rw [stackedGram_apply, weightedStackedGaussian_eq_prodKernel_sameOrder, RKHS.prodKernel_apply,
    Matrix.hadamard_apply, RKHS.gramMatrix_apply, RKHS.gramMatrix_apply]
  rfl

/-- On any Cartesian product grid `ij ↦ (X₀ ij.2, U ij.1)`, the stacked Gram matrix of
`weightedStackedGaussian σ_x σ_u` coincides identically with `prodGram`. -/
theorem stackedGram_eq_prodGram {N n m T_u T_x : ℕ} (σ_x σ_u : ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n) :
    stackedGram (weightedStackedGaussian σ_x σ_u) (fun ij ↦ (X₀ ij.2, U ij.1)) =
      prodGram (RKHS.gaussianKernel σ_u) (RKHS.gaussianKernel σ_x) U X₀ := by
  ext p q
  rw [stackedGram_apply, weightedStackedGaussian_eq_prodKernel, RKHS.prodKernel_apply,
    prodGram_apply]

/-- On any Cartesian product grid `ij ↦ (X₀ ij.2, U ij.1)`, the stacked Gram matrix of
`weightedStackedGaussian σ_x σ_u` decouples as the Kronecker product `inputGram ⊗ₖ stateGram`. -/
theorem stackedGram_eq_kronecker {N n m T_u T_x : ℕ} (σ_x σ_u : ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n) :
    stackedGram (weightedStackedGaussian σ_x σ_u) (fun ij ↦ (X₀ ij.2, U ij.1)) =
      inputGram (RKHS.gaussianKernel σ_u) U ⊗ₖ stateGram (RKHS.gaussianKernel σ_x) X₀ := by
  rw [stackedGram_eq_prodGram, prodGram_eq_kronecker]

/-- On any Cartesian product grid `ij ↦ (X₀ ij.2, U ij.1)`, the stacked kernel evaluation vector
coincides with `prodKernelVec`. -/
theorem stackedKernelVec_eq_prodKernelVec {N n m T_u T_x : ℕ} (σ_x σ_u : ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (x : StateSpace n) (u : InputSpace N m) :
    stackedKernelVec (weightedStackedGaussian σ_x σ_u) (fun ij ↦ (X₀ ij.2, U ij.1)) (x, u) =
      prodKernelVec (RKHS.gaussianKernel σ_u) (RKHS.gaussianKernel σ_x) U X₀ u x := by
  ext ij
  rw [stackedKernelVec_apply, weightedStackedGaussian_eq_prodKernel, RKHS.prodKernel_apply,
    prodKernelVec_eval]

/-- For `σ_u > 0`, `σ_x > 0`, and injective sample families `U` and `X₀`, both the product-grid
`stackedGram` and `prodGram` are strictly positive definite. -/
theorem posDef_stackedGram_and_prodGram {N n m T_u T_x : ℕ} {σ_x σ_u : ℝ}
    (hσx : 0 < σ_x) (hσu : 0 < σ_u)
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    (hU : Function.Injective U) (hX₀ : Function.Injective X₀) :
    (stackedGram (weightedStackedGaussian σ_x σ_u)
      (fun ij : Fin T_u × Fin T_x ↦ (X₀ ij.2, U ij.1))).PosDef ∧
      (prodGram (RKHS.gaussianKernel σ_u) (RKHS.gaussianKernel σ_x) U X₀).PosDef := by
  have hprod : (prodGram (RKHS.gaussianKernel σ_u) (RKHS.gaussianKernel σ_x) U X₀).PosDef :=
    posDef_prodGram_of_isStrictPdKernel (RKHS.isStrictPdKernel_gaussianKernel hσu)
      (RKHS.isStrictPdKernel_gaussianKernel hσx) hU hX₀
  rw [stackedGram_eq_prodGram]
  exact ⟨hprod, hprod⟩

/-- Exact predictor equivalence on the Cartesian product grid: for all bandwidths `σ_x, σ_u : ℝ`,
all datasets `(U, X₀)` and output matrices `Y`, and all query pairs `(x, u)`, the stacked Gaussian
predictor coincides identically with the product Gaussian predictor. -/
theorem stackedPredictor_eq_productPredictorVec {N n m T_u T_x : ℕ} {r : Type*}
    (σ_x σ_u : ℝ) (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (Y : Matrix r (Fin T_u × Fin T_x) ℝ) (x : StateSpace n) (u : InputSpace N m) :
    stackedPredictor (weightedStackedGaussian σ_x σ_u) (fun ij ↦ (X₀ ij.2, U ij.1)) Y x u =
      productPredictorVec (RKHS.gaussianKernel σ_u) (RKHS.gaussianKernel σ_x) U X₀ Y u x := by
  rw [stackedPredictor_def, productPredictorVec_def, stackedGram_eq_prodGram,
    stackedKernelVec_eq_prodKernelVec]

/-- Strict positive definiteness of the Gaussian product kernel at the Van der Pol benchmark
dimensions (`N = 10`, `m = 1`, `n = 2`) and bandwidths (`σ_u = 50`, `σ_x = 3`). -/
theorem benchmarkGaussianProduct_isStrictPdKernel :
    RKHS.IsStrictPdKernel
      (RKHS.prodKernel
        (RKHS.gaussianKernel (E := InputSpace 10 1) 50)
        (RKHS.gaussianKernel (E := StateSpace 2) 3)) :=
  isStrictPdKernel_prod_gaussianKernel (by norm_num) (by norm_num)

/-- Multiplying `prodGram` by the `(i, j)` standard basis vector recovers the product kernel
evaluation vector at the `(i, j)` training sample whenever `k_u` and `k_x` are symmetric. -/
theorem prodGram_mulVec_single_one {N n m T_u T_x : ℕ}
    {k_u : InputSpace N m → InputSpace N m → ℝ} {k_x : StateSpace n → StateSpace n → ℝ}
    (hk_u : ∀ u₁ u₂, k_u u₁ u₂ = k_u u₂ u₁) (hk_x : ∀ x₁ x₂, k_x x₁ x₂ = k_x x₂ x₁)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (i : Fin T_u) (j : Fin T_x) :
    prodGram k_u k_x U X₀ *ᵥ Pi.single (i, j) 1 =
      prodKernelVec k_u k_x U X₀ (U i) (X₀ j) := by
  ext q
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_boole, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, prodGram_apply, prodKernelVec_eval, hk_u (U q.1) (U i),
    hk_x (X₀ q.2) (X₀ j)]

/-- Whenever `prodGram k_u k_x U X₀` is invertible and `k_u`, `k_x` are symmetric, the inverse Gram
weight vector at training pair `(U i, X₀ j)` is the standard basis vector `Pi.single (i, j) 1`. -/
theorem inv_prodGram_mulVec_prodKernelVec_train {N n m T_u T_x : ℕ}
    {k_u : InputSpace N m → InputSpace N m → ℝ} {k_x : StateSpace n → StateSpace n → ℝ}
    (hk_u : ∀ u₁ u₂, k_u u₁ u₂ = k_u u₂ u₁) (hk_x : ∀ x₁ x₂, k_x x₁ x₂ = k_x x₂ x₁)
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    (hK : IsUnit (prodGram k_u k_x U X₀)) (i : Fin T_u) (j : Fin T_x) :
    (prodGram k_u k_x U X₀)⁻¹ *ᵥ prodKernelVec k_u k_x U X₀ (U i) (X₀ j) =
      Pi.single (i, j) 1 := by
  have hdet : IsUnit (prodGram k_u k_x U X₀).det := (Matrix.isUnit_iff_isUnit_det _).mp hK
  rw [← prodGram_mulVec_single_one hk_u hk_x U X₀ i j, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Exact training-set interpolation: for any state-space system `sys`, symmetric kernels `k_u` and
`k_x`, and dataset `(U, X₀)` with invertible `prodGram`, `productPredictorVec` reproduces the true
finite-horizon system output `sys.horizonOutput (U i) (X₀ j)` on every training pair `(i, j)`. -/
theorem productPredictorVec_outputDataMatrix_train {n m p N T_u T_x : ℕ}
    (sys : StateSpaceSystem n m p)
    {k_u : InputSpace N m → InputSpace N m → ℝ} {k_x : StateSpace n → StateSpace n → ℝ}
    (hk_u : ∀ u₁ u₂, k_u u₁ u₂ = k_u u₂ u₁) (hk_x : ∀ x₁ x₂, k_x x₁ x₂ = k_x x₂ x₁)
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    (hK : IsUnit (prodGram k_u k_x U X₀)) (i : Fin T_u) (j : Fin T_x) :
    productPredictorVec k_u k_x U X₀ (sys.outputDataMatrix U X₀) (U i) (X₀ j) =
      WithLp.ofLp (sys.horizonOutput (U i) (X₀ j)) := by
  rw [productPredictorVec_def, inv_prodGram_mulVec_prodKernelVec_train hk_u hk_x hK i j]
  ext row
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_boole, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, StateSpaceSystem.outputDataMatrix_apply]

end StackedVsProduct

/-! ### Concrete non-degenerate Van der Pol dataset witness -/

section ConcreteWitness

/-- Two distinct 2-step scalar input sequences for the concrete Van der Pol benchmark dataset:
`benchmarkInputs 0` applies `(0, 0)` and `benchmarkInputs 1` applies `(10, 0)`. -/
noncomputable def benchmarkInputs : Fin 2 → InputSpace 2 1
  | 0 => 0
  | 1 => WithLp.toLp 2 fun kj ↦ if kj.1 = 0 then (10 : ℝ) else 0

/-- Definitional equation for `Papers.«arxiv-2501.17500».benchmarkInputs` at index `0`. -/
@[simp, grind =]
theorem benchmarkInputs_zero : benchmarkInputs 0 = 0 :=
  rfl

/-- Coordinate evaluation of `Papers.«arxiv-2501.17500».benchmarkInputs` at index `1`. -/
@[simp, grind =]
theorem benchmarkInputs_one_apply (k : Fin 2) (j : Fin 1) :
    benchmarkInputs 1 (k, j) = if k = 0 then (10 : ℝ) else 0 :=
  rfl

/-- Two distinct initial states for the concrete Van der Pol benchmark dataset:
`benchmarkStates 0 = (0, 0)` and `benchmarkStates 1 = (2, 1)`, where `(2, 1)` actively exercises
the cubic-linear Van der Pol damping term `(1 - x₀^2) x₁ = -3 ≠ 0`. -/
noncomputable def benchmarkStates : Fin 2 → StateSpace 2
  | 0 => 0
  | 1 => WithLp.toLp 2 ![2, 1]

/-- Definitional equation for `Papers.«arxiv-2501.17500».benchmarkStates` at index `0`. -/
@[simp, grind =]
theorem benchmarkStates_zero : benchmarkStates 0 = 0 :=
  rfl

@[simp, grind =]
theorem benchmarkStates_one_zero : benchmarkStates 1 0 = 2 :=
  rfl

@[simp, grind =]
theorem benchmarkStates_one_one : benchmarkStates 1 1 = 1 :=
  rfl

/-- Non-degeneracy of the Van der Pol cubic-linear damping factor `(1 - x₀^2) x₁` at
`benchmarkStates 1`. -/
theorem benchmarkStates_nonlinear_term_ne_zero :
    (1 - benchmarkStates 1 0 ^ 2) * benchmarkStates 1 1 ≠ 0 := by
  norm_num

/-- Injectivity of the 2-element input trajectory dataset `benchmarkInputs`. -/
theorem benchmarkInputs_injective : Function.Injective benchmarkInputs := by
  intro i j hij
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · rfl
  · have h := congrArg (fun u : InputSpace 2 1 ↦ u (0, 0)) hij
    simp at h
  · have h := congrArg (fun u : InputSpace 2 1 ↦ u (0, 0)) hij
    simp at h
  · rfl

/-- Injectivity of the 2-element initial-state dataset `benchmarkStates`. -/
theorem benchmarkStates_injective : Function.Injective benchmarkStates := by
  intro i j hij
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · rfl
  · have h := congrArg (fun x : StateSpace 2 ↦ x 0) hij
    simp at h
  · have h := congrArg (fun x : StateSpace 2 ↦ x 0) hij
    simp at h
  · rfl

/-- Explicit rational entries of all four columns of the $2 \times 4$ output data matrix
`vanDerPolBenchmark.outputDataMatrix benchmarkInputs benchmarkStates`. -/
theorem vanDerPolBenchmark_outputDataMatrix_entries :
    let Y := vanDerPolBenchmark.outputDataMatrix benchmarkInputs benchmarkStates
    Y (0, 0) (0, 0) = 0 ∧ Y (1, 0) (0, 0) = 0 ∧
      Y (0, 0) (1, 0) = 0 ∧ Y (1, 0) (1, 0) = 1 / 10 ∧
      Y (0, 0) (0, 1) = 21 / 10 ∧ Y (1, 0) (0, 1) = 43 / 20 ∧
      Y (0, 0) (1, 1) = 21 / 10 ∧ Y (1, 0) (1, 1) = 9 / 4 := by
  dsimp only
  simp only [StateSpaceSystem.outputDataMatrix_apply, vanDerPolBenchmark_def,
    vanDerPolSystem_horizonOutput_two_zero, vanDerPolSystem_horizonOutput_two_one,
    benchmarkInputs_zero, benchmarkInputs_one_apply, benchmarkStates_zero,
    benchmarkStates_one_zero, benchmarkStates_one_one, PiLp.zero_apply, ↓reduceIte]
  norm_num

/-- Full row rank (`Function.Injective Y.vecMul`) of the $2 \times 4$ Van der Pol benchmark output
data matrix `Y = vanDerPolBenchmark.outputDataMatrix benchmarkInputs benchmarkStates`. -/
theorem vecMul_injective_vanDerPolBenchmark_outputDataMatrix :
    Function.Injective
      (vanDerPolBenchmark.outputDataMatrix benchmarkInputs benchmarkStates).vecMul := by
  obtain ⟨_, _, h00_10, h10_10, h00_01, h10_01, _, _⟩ :=
    vanDerPolBenchmark_outputDataMatrix_entries
  intro v w hvw
  have hsub :
      (v - w) ᵥ* vanDerPolBenchmark.outputDataMatrix benchmarkInputs benchmarkStates = 0 := by
    rw [Matrix.sub_vecMul]
    exact sub_eq_zero.mpr hvw
  have hcol10 := congrFun hsub (1, 0)
  have hcol01 := congrFun hsub (0, 1)
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
    Pi.sub_apply, Pi.zero_apply, h00_10, h10_10, h00_01, h10_01] at hcol10 hcol01
  have hv1 : v (1, 0) = w (1, 0) := by linarith
  have hv0 : v (0, 0) = w (0, 0) := by linarith
  ext ⟨k, l⟩
  rw [Fin.eq_zero l]
  rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
  · exact hv0
  · exact hv1

/-- Strict positive definiteness (and hence invertibility for right-pseudoinverse construction) of
`Y * Yᵀ` for `Y = vanDerPolBenchmark.outputDataMatrix benchmarkInputs benchmarkStates`. -/
theorem posDef_mul_transpose_vanDerPolBenchmark_outputDataMatrix :
    (vanDerPolBenchmark.outputDataMatrix benchmarkInputs benchmarkStates *
      (vanDerPolBenchmark.outputDataMatrix benchmarkInputs benchmarkStates)ᵀ).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.mul_conjTranspose_self
      (vanDerPolBenchmark.outputDataMatrix benchmarkInputs benchmarkStates)
      vecMul_injective_vanDerPolBenchmark_outputDataMatrix

/-- End-to-end concrete dataset witness for `vanDerPolBenchmark` (`T_s = 1/10`, `μ = 1`, `N = 2`,
`T_u = 2`, `T_x = 2`, `σ_u = 50`, `σ_x = 3`):
1. `benchmarkInputs` and `benchmarkStates` are injective and activate the Van der Pol nonlinearity;
2. `inputGram`, `stateGram`, and `prodGram` are strictly positive definite and invertible;
3. `Y := vanDerPolBenchmark.outputDataMatrix benchmarkInputs benchmarkStates` has full row rank
   (`Function.Injective Y.vecMul`) with `Y * Yᵀ` positive definite and invertible;
4. Both the product-kernel predictor and the product-grid stacked-kernel predictor interpolate
   `vanDerPolBenchmark.horizonOutput` identically on all four training pairs `(i, j)`. -/
theorem vanDerPol_concrete_dataset_witness :
    let k_u := RKHS.gaussianKernel (E := InputSpace 2 1) 50
    let k_x := RKHS.gaussianKernel (E := StateSpace 2) 3
    let Y := vanDerPolBenchmark.outputDataMatrix benchmarkInputs benchmarkStates
    (Function.Injective benchmarkInputs ∧ Function.Injective benchmarkStates) ∧
      ((inputGram k_u benchmarkInputs).PosDef ∧ IsUnit (inputGram k_u benchmarkInputs) ∧
        (stateGram k_x benchmarkStates).PosDef ∧ IsUnit (stateGram k_x benchmarkStates) ∧
        (prodGram k_u k_x benchmarkInputs benchmarkStates).PosDef ∧
        IsUnit (prodGram k_u k_x benchmarkInputs benchmarkStates)) ∧
      (Function.Injective Y.vecMul ∧ (Y * Yᵀ).PosDef ∧ IsUnit (Y * Yᵀ)) ∧
      ∀ (i : Fin 2) (j : Fin 2),
        Y *ᵥ ((prodGram k_u k_x benchmarkInputs benchmarkStates)⁻¹ *ᵥ
            prodKernelVec k_u k_x benchmarkInputs benchmarkStates
              (benchmarkInputs i) (benchmarkStates j)) =
          WithLp.ofLp
            (vanDerPolBenchmark.horizonOutput (benchmarkInputs i) (benchmarkStates j)) := by
  dsimp only
  have hk_u : RKHS.IsStrictPdKernel (RKHS.gaussianKernel (E := InputSpace 2 1) 50) :=
    RKHS.isStrictPdKernel_gaussianKernel (by norm_num)
  have hk_x : RKHS.IsStrictPdKernel (RKHS.gaussianKernel (E := StateSpace 2) 3) :=
    RKHS.isStrictPdKernel_gaussianKernel (by norm_num)
  have hKu_pd :
      (inputGram (RKHS.gaussianKernel (E := InputSpace 2 1) 50) benchmarkInputs).PosDef := by
    rw [inputGram_def]
    exact hk_u.posDef_gramMatrix benchmarkInputs_injective
  have hKx_pd :
      (stateGram (RKHS.gaussianKernel (E := StateSpace 2) 3) benchmarkStates).PosDef := by
    rw [stateGram_def]
    exact hk_x.posDef_gramMatrix benchmarkStates_injective
  have hKprod_pd :
      (prodGram (RKHS.gaussianKernel 50) (RKHS.gaussianKernel 3)
        benchmarkInputs benchmarkStates).PosDef :=
    posDef_prodGram_of_posDef hKu_pd hKx_pd
  have hYYT_pd := posDef_mul_transpose_vanDerPolBenchmark_outputDataMatrix
  refine ⟨⟨benchmarkInputs_injective, benchmarkStates_injective⟩,
    ⟨hKu_pd, hKu_pd.isUnit, hKx_pd, hKx_pd.isUnit, hKprod_pd, hKprod_pd.isUnit⟩,
    ⟨vecMul_injective_vanDerPolBenchmark_outputDataMatrix, hYYT_pd, hYYT_pd.isUnit⟩,
    fun i j ↦ ?_⟩
  rw [← productPredictorVec_def]
  exact productPredictorVec_outputDataMatrix_train vanDerPolBenchmark
    (RKHS.gaussianKernel_symm 50) (RKHS.gaussianKernel_symm 3) hKprod_pd.isUnit i j

end ConcreteWitness

end Papers.arxiv_2501_17500
