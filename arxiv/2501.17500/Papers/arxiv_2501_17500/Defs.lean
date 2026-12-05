module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas de Jong, Siep Weiland, Mircea Lazar, "A Kernelized Operator Approach to Nonlinear
Data-Enabled Predictive Control", arXiv:2501.17500v1, https://arxiv.org/abs/2501.17500. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.ReproducingKernel.ProductKernel
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Convex.Combination

/-!
# KerODeePC Core Spaces, State-Space Systems, Product Kernels, and Operator Learning

This module formalizes the foundational mathematical objects and preliminary results from
Sections I--III of Thomas de Jong, Siep Weiland, and Mircea Lazar, *"A Kernelized Operator Approach
to Nonlinear Data-Enabled Predictive Control"* (`arXiv:2501.17500v1`, `root.tex` lines 169--364):

1. **Finite-horizon $\ell_2$ Hilbert spaces**: `StateSpace n`, `InputSpace N m`, and
   `OutputSpace N p` as `EuclideanSpace ℝ` carriers, together with step projections `inputAt` and
   `outputAt` and explicit $\ell_2$ norm/inner-product decompositions.
2. **Discrete-time nonlinear MIMO state-space systems**: `StateSpaceSystem n m p` with infinite-
   horizon rollouts `stateTraj` / `outputTraj` and finite-horizon $N$-step rollouts
   `horizonState` / `horizonOutput`.
3. **Offline dataset matrices and product Gram structure**: `outputDataMatrix`, `inputGram`,
   `stateGram`, `prodGram`, and `prodKernelVec`, including Kronecker-product factorization,
   inversion (`inv_prodGram_eq_kronecker`), invertibility equivalence (`isUnit_prodGram_iff`), and
   positive definiteness (`posDef_prodGram_of_posDef`).
4. **Algorithm 1 centroid invariance**: `clusterMean` and `clusterMean_mem_of_convex`, proving
   that k-means cluster centroids of points in a convex constraint set $\mathbb{X}$ remain in
   $\mathbb{X}$.
5. **Frobenius-norm operator learning**: `operatorLearningObj` and its normal-equation and unique
   global minimizer characterizations (`isGlobalMinimizer_operatorLearningObj_iff_normalEq`,
   `isUniqueGlobalMinimizer_operatorLearningObj`).
6. **Product-kernel Willems system and single-initial-condition specialization**: `WillemsSystem`,
   `willemsSystem_unique_output_of_isUnit`, `willemsSystem_prod_finOne_scaled_iff`,
   `willemsSystem_prod_finOne_iff`, `willemsSystem_prod_finOne_self_iff`, and
   `willemsSystem_prod_finOne_const_iff`.
7. **Gaussian and multiquadric radial kernels**: `isStrictPdKernel_prod_gaussianKernel`,
   `isStrictPdKernel_prod_inverseMultiquadric`,
   `not_isPsdKernel_hardyForwardMultiquadric_stateSpace`, and
   `radialKernels_gaussian_hardy_summary`.

## Main declarations

* `Papers.«arxiv-2501.17500».StateSpace`, `Papers.«arxiv-2501.17500».InputSpace`,
  `Papers.«arxiv-2501.17500».OutputSpace`, `Papers.«arxiv-2501.17500».inputAt`,
  `Papers.«arxiv-2501.17500».outputAt`, `Papers.«arxiv-2501.17500».norm_sq_inputSpace_eq`,
  `Papers.«arxiv-2501.17500».norm_sq_outputSpace_eq`.
* `Papers.«arxiv-2501.17500».StateSpaceSystem`,
  `Papers.«arxiv-2501.17500».StateSpaceSystem.stateTraj`,
  `Papers.«arxiv-2501.17500».StateSpaceSystem.outputTraj`,
  `Papers.«arxiv-2501.17500».StateSpaceSystem.horizonState`,
  `Papers.«arxiv-2501.17500».StateSpaceSystem.horizonOutput`.
* `Papers.«arxiv-2501.17500».StateSpaceSystem.outputDataMatrix`,
  `Papers.«arxiv-2501.17500».inputGram`, `Papers.«arxiv-2501.17500».stateGram`,
  `Papers.«arxiv-2501.17500».prodGram`, `Papers.«arxiv-2501.17500».prodKernelVec`,
  `Papers.«arxiv-2501.17500».prodGram_eq_kronecker`,
  `Papers.«arxiv-2501.17500».inv_prodGram_eq_kronecker`,
  `Papers.«arxiv-2501.17500».isUnit_prodGram_iff`,
  `Papers.«arxiv-2501.17500».posDef_prodGram_of_posDef`.
* `Papers.«arxiv-2501.17500».clusterMean`, `Papers.«arxiv-2501.17500».clusterMean_mem_of_convex`.
* `Papers.«arxiv-2501.17500».operatorLearningObj`,
  `Papers.«arxiv-2501.17500».isGlobalMinimizer_operatorLearningObj_iff_normalEq`,
  `Papers.«arxiv-2501.17500».isUniqueGlobalMinimizer_operatorLearningObj`.
* `Papers.«arxiv-2501.17500».WillemsSystem`,
  `Papers.«arxiv-2501.17500».willemsSystem_unique_output_of_isUnit`,
  `Papers.«arxiv-2501.17500».willemsSystem_prod_finOne_iff`,
  `Papers.«arxiv-2501.17500».willemsSystem_prod_finOne_self_iff`,
  `Papers.«arxiv-2501.17500».willemsSystem_prod_finOne_const_iff`.
* `Papers.«arxiv-2501.17500».isStrictPdKernel_prod_gaussianKernel`,
  `Papers.«arxiv-2501.17500».isStrictPdKernel_prod_inverseMultiquadric`,
  `Papers.«arxiv-2501.17500».not_isPsdKernel_hardyForwardMultiquadric_stateSpace`,
  `Papers.«arxiv-2501.17500».radialKernels_gaussian_hardy_summary`.

## Source correspondence

* `root.tex` (`arXiv:2501.17500v1`, lines 169--364):
  - Eq. (1) (lines 181--186) — `StateSpaceSystem`, `StateSpaceSystem.stateTraj`,
    `StateSpaceSystem.outputTraj`.
  - Section II Hilbert spaces (line 224) — `StateSpace`, `InputSpace`, `OutputSpace`, `inputAt`,
    `outputAt`, `norm_sq_inputSpace_eq`, `inner_inputSpace_eq`, `norm_sq_outputSpace_eq`,
    `inner_outputSpace_eq`, `StateSpaceSystem.horizonState`, `StateSpaceSystem.horizonOutput`.
  - Definitions 2.1--2.2 and Eqs. (3)--(4) (lines 190--222) —
    `isStrictPdKernel_prod_gaussianKernel`, `isStrictPdKernel_prod_inverseMultiquadric`,
    `not_isPsdKernel_hardyForwardMultiquadric_stateSpace`, `radialKernels_gaussian_hardy_summary`.
  - Eqs. (5)--(7) (lines 237--252) — `prodGram`, `prodKernelVec`,
    `prodGram_eq_kronecker`, `prodKernelVec_apply`, `WillemsSystem`,
    `willemsSystem_unique_output_of_isUnit`.
  - Remark 2.3 and Eq. (8) (lines 253--264) —
    `willemsSystem_prod_finOne_scaled_iff`, `willemsSystem_prod_finOne_iff`,
    `willemsSystem_prod_finOne_self_iff`, `willemsSystem_prod_finOne_const_iff`.
  - Eq. (9) (lines 274--276) — `operatorLearningObj`,
    `operatorLearningObj_eq_zero_of_eq_mul_inv`,
    `isGlobalMinimizer_operatorLearningObj_iff_normalEq`,
    `isUniqueGlobalMinimizer_operatorLearningObj`, `willemsSystem_output_eq_learned_operator`.
  - Remark 3.1 (lines 283--285) — `inv_prodGram_eq_kronecker`, `isUnit_prodGram_iff`,
    `posDef_prodGram_of_posDef`.
  - Assumption 3.3 and Algorithm 1 (lines 305--333) — `clusterMean`,
    `clusterMean_mem_of_convex`.
  - Algorithm 2 and data matrices (lines 335--362) — `outputDataMatrix`,
    `inputGram`, `stateGram`.

## Formalization notes

* Eq. (4) (`root.tex`, lines 219--221) writes
  $k(z_1, z_1) = \left(1 + \frac{1}{\sigma^2} \|z_1 - z_2\|_2^2\right)^{1/2}$ with exponent
  $+1/2$ (and $z_1, z_1$ on the left-hand side) under the name "Hardy reverse multiquadratics
  kernels", classifying it as a universal positive-definite kernel. The positive exponent $+1/2$
  defines the Hardy forward multiquadric, which fails to be positive semidefinite on
  $\mathbb{R}^n$ for every $n \ge 1$ and $\sigma > 0$ (witnessed by
  `not_isPsdKernel_hardyForwardMultiquadric_stateSpace`). With the negative exponent $-1/2$, the
  inverse multiquadric `RKHS.inverseMultiquadric` is strictly positive definite for all $\sigma > 0$
  and satisfies $k(x, x) = 1$, matching both the universal-kernel property and Remark 2.3
  (`radialKernels_gaussian_hardy_summary`).
-/

@[expose] public section

namespace Papers.arxiv_2501_17500

open Matrix
open scoped InnerProductSpace Kronecker

/-! ### Finite-horizon $\ell_2$ Hilbert spaces -/

section HilbertSpaces

/-- The finite-dimensional real Euclidean state space $\mathbb{R}^n$ equipped with the standard
$\ell_2$ inner product and norm. -/
abbrev StateSpace (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n)

/-- The finite-horizon input sequence Hilbert space $\ell_2(\{0, \dots, N-1\}, \mathbb{R}^m)$,
modeled canonically as `EuclideanSpace ℝ (Fin N × Fin m)`. -/
abbrev InputSpace (N m : ℕ) : Type :=
  EuclideanSpace ℝ (Fin N × Fin m)

/-- The finite-horizon output sequence Hilbert space $\ell_2(\{1, \dots, N\}, \mathbb{R}^p)$,
modeled canonically as `EuclideanSpace ℝ (Fin N × Fin p)`. -/
abbrev OutputSpace (N p : ℕ) : Type :=
  EuclideanSpace ℝ (Fin N × Fin p)

/-- Extracts the input vector $u_k \in \mathbb{R}^m$ at step `k : Fin N` from a stacked input
trajectory `u : InputSpace N m`. -/
def inputAt {N m : ℕ} (u : InputSpace N m) (k : Fin N) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j ↦ u (k, j))

/-- Definitional equation for `Papers.«arxiv-2501.17500».inputAt`. -/
theorem inputAt_def {N m : ℕ} (u : InputSpace N m) (k : Fin N) :
    inputAt u k = WithLp.toLp 2 (fun j ↦ u (k, j)) :=
  rfl

@[simp, grind =]
theorem inputAt_apply {N m : ℕ} (u : InputSpace N m) (k : Fin N) (j : Fin m) :
    inputAt u k j = u (k, j) :=
  rfl

@[simp]
theorem inputAt_zero {N m : ℕ} (k : Fin N) :
    inputAt (0 : InputSpace N m) k = 0 := by
  ext j
  simp

@[simp]
theorem inputAt_add {N m : ℕ} (u v : InputSpace N m) (k : Fin N) :
    inputAt (u + v) k = inputAt u k + inputAt v k := by
  ext j
  simp

@[simp]
theorem inputAt_sub {N m : ℕ} (u v : InputSpace N m) (k : Fin N) :
    inputAt (u - v) k = inputAt u k - inputAt v k := by
  ext j
  simp

@[simp]
theorem inputAt_smul {N m : ℕ} (c : ℝ) (u : InputSpace N m) (k : Fin N) :
    inputAt (c • u) k = c • inputAt u k := by
  ext j
  simp

/-- Two trajectories in `InputSpace N m` coincide if and only if all step slices `inputAt`
coincide. -/
theorem inputSpace_ext_at {N m : ℕ} {u v : InputSpace N m}
    (h : ∀ k : Fin N, inputAt u k = inputAt v k) : u = v := by
  ext ⟨k, j⟩
  exact congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w j) (h k)

/-- Exact $\ell_2$ norm decomposition `‖u‖ ^ 2 = ∑ k, ‖inputAt u k‖ ^ 2` identifying
`InputSpace N m` with $\ell_2(\{0, \dots, N-1\}, \mathbb{R}^m)$. -/
theorem norm_sq_inputSpace_eq {N m : ℕ} (u : InputSpace N m) :
    ‖u‖ ^ 2 = ∑ k : Fin N, ‖inputAt u k‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, inputAt_apply]

/-- Exact $\ell_2$ inner-product decomposition `⟪u, v⟫_ℝ = ∑ k, ⟪inputAt u k, inputAt v k⟫_ℝ`. -/
theorem inner_inputSpace_eq {N m : ℕ} (u v : InputSpace N m) :
    ⟪u, v⟫_ℝ = ∑ k : Fin N, ⟪inputAt u k, inputAt v k⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, inputAt_apply]

/-- Extracts the output vector $y_{k+1} \in \mathbb{R}^p$ at horizon index `k : Fin N` from a
stacked output trajectory `y : OutputSpace N p`. -/
def outputAt {N p : ℕ} (y : OutputSpace N p) (k : Fin N) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun j ↦ y (k, j))

/-- Definitional equation for `Papers.«arxiv-2501.17500».outputAt`. -/
theorem outputAt_def {N p : ℕ} (y : OutputSpace N p) (k : Fin N) :
    outputAt y k = WithLp.toLp 2 (fun j ↦ y (k, j)) :=
  rfl

@[simp, grind =]
theorem outputAt_apply {N p : ℕ} (y : OutputSpace N p) (k : Fin N) (j : Fin p) :
    outputAt y k j = y (k, j) :=
  rfl

@[simp]
theorem outputAt_zero {N p : ℕ} (k : Fin N) :
    outputAt (0 : OutputSpace N p) k = 0 := by
  ext j
  simp

@[simp]
theorem outputAt_add {N p : ℕ} (y₁ y₂ : OutputSpace N p) (k : Fin N) :
    outputAt (y₁ + y₂) k = outputAt y₁ k + outputAt y₂ k := by
  ext j
  simp

@[simp]
theorem outputAt_sub {N p : ℕ} (y₁ y₂ : OutputSpace N p) (k : Fin N) :
    outputAt (y₁ - y₂) k = outputAt y₁ k - outputAt y₂ k := by
  ext j
  simp

@[simp]
theorem outputAt_smul {N p : ℕ} (c : ℝ) (y : OutputSpace N p) (k : Fin N) :
    outputAt (c • y) k = c • outputAt y k := by
  ext j
  simp

/-- Two trajectories in `OutputSpace N p` coincide if and only if all step slices `outputAt`
coincide. -/
theorem outputSpace_ext_at {N p : ℕ} {y₁ y₂ : OutputSpace N p}
    (h : ∀ k : Fin N, outputAt y₁ k = outputAt y₂ k) : y₁ = y₂ := by
  ext ⟨k, j⟩
  exact congrArg (fun w : EuclideanSpace ℝ (Fin p) ↦ w j) (h k)

/-- Exact $\ell_2$ norm decomposition `‖y‖ ^ 2 = ∑ k, ‖outputAt y k‖ ^ 2` identifying
`OutputSpace N p` with $\ell_2(\{1, \dots, N\}, \mathbb{R}^p)$. -/
theorem norm_sq_outputSpace_eq {N p : ℕ} (y : OutputSpace N p) :
    ‖y‖ ^ 2 = ∑ k : Fin N, ‖outputAt y k‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, outputAt_apply]

/-- Exact $\ell_2$ inner-product decomposition
`⟪y₁, y₂⟫_ℝ = ∑ k, ⟪outputAt y₁ k, outputAt y₂ k⟫_ℝ`. -/
theorem inner_outputSpace_eq {N p : ℕ} (y₁ y₂ : OutputSpace N p) :
    ⟪y₁, y₂⟫_ℝ = ∑ k : Fin N, ⟪outputAt y₁ k, outputAt y₂ k⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, outputAt_apply]

end HilbertSpaces

/-! ### Discrete-time nonlinear MIMO state-space system -/

/-- A discrete-time nonlinear MIMO state-space system with state dimension `n`, input dimension `m`,
and output dimension `p`, governed by $x_{k+1} = f(x_k, u_k)$ and $y_k = h(x_k)$. -/
@[ext]
structure StateSpaceSystem (n m p : ℕ) where
  /-- State transition map $f : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}^n$. -/
  dynamics : StateSpace n → EuclideanSpace ℝ (Fin m) → StateSpace n
  /-- Output readout map $h : \mathbb{R}^n \to \mathbb{R}^p$. -/
  outputMap : StateSpace n → EuclideanSpace ℝ (Fin p)

namespace StateSpaceSystem

section Rollout

variable {n m p : ℕ}

/-- Infinite-horizon state rollout `stateTraj sys x₀ u k` starting from `x₀` under input
sequence `u : ℕ → ℝ^m`. -/
def stateTraj (sys : StateSpaceSystem n m p) (x₀ : StateSpace n)
    (u : ℕ → EuclideanSpace ℝ (Fin m)) : ℕ → StateSpace n
  | 0 => x₀
  | k + 1 => sys.dynamics (sys.stateTraj x₀ u k) (u k)

@[simp, grind =]
theorem stateTraj_zero (sys : StateSpaceSystem n m p) (x₀ : StateSpace n)
    (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    sys.stateTraj x₀ u 0 = x₀ :=
  rfl

@[simp, grind =]
theorem stateTraj_succ (sys : StateSpaceSystem n m p) (x₀ : StateSpace n)
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    sys.stateTraj x₀ u (k + 1) = sys.dynamics (sys.stateTraj x₀ u k) (u k) :=
  rfl

/-- Infinite-horizon output rollout `outputTraj sys x₀ u k = sys.outputMap (stateTraj ...)`. -/
def outputTraj (sys : StateSpaceSystem n m p) (x₀ : StateSpace n)
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) : EuclideanSpace ℝ (Fin p) :=
  sys.outputMap (sys.stateTraj x₀ u k)

/-- Definitional equation for `Papers.«arxiv-2501.17500».StateSpaceSystem.outputTraj`. -/
theorem outputTraj_def (sys : StateSpaceSystem n m p) (x₀ : StateSpace n)
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    sys.outputTraj x₀ u k = sys.outputMap (sys.stateTraj x₀ u k) :=
  rfl

@[simp, grind =]
theorem outputTraj_zero (sys : StateSpaceSystem n m p) (x₀ : StateSpace n)
    (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    sys.outputTraj x₀ u 0 = sys.outputMap x₀ :=
  rfl

@[simp, grind =]
theorem outputTraj_succ (sys : StateSpaceSystem n m p) (x₀ : StateSpace n)
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    sys.outputTraj x₀ u (k + 1) =
      sys.outputMap (sys.dynamics (sys.stateTraj x₀ u k) (u k)) :=
  rfl

/-- Finite-horizon $N$-step state trajectory $x_0, x_1, \dots, x_N$ generated from initial state
`x₀` and finite-horizon input sequence `u : InputSpace N m`. -/
def horizonState (sys : StateSpaceSystem n m p) {N : ℕ} (x₀ : StateSpace n)
    (u : InputSpace N m) (k : Fin (N + 1)) : StateSpace n :=
  sys.stateTraj x₀ (fun i ↦ if hi : i < N then inputAt u ⟨i, hi⟩ else 0) k.val

/-- Definitional equation for `Papers.«arxiv-2501.17500».StateSpaceSystem.horizonState`. -/
theorem horizonState_def (sys : StateSpaceSystem n m p) {N : ℕ} (x₀ : StateSpace n)
    (u : InputSpace N m) (k : Fin (N + 1)) :
    sys.horizonState x₀ u k =
      sys.stateTraj x₀ (fun i ↦ if hi : i < N then inputAt u ⟨i, hi⟩ else 0) k.val :=
  rfl

@[simp, grind =]
theorem horizonState_zero (sys : StateSpaceSystem n m p) {N : ℕ} (x₀ : StateSpace n)
    (u : InputSpace N m) :
    sys.horizonState x₀ u 0 = x₀ :=
  rfl

@[simp, grind =]
theorem horizonState_succ (sys : StateSpaceSystem n m p) {N : ℕ} (x₀ : StateSpace n)
    (u : InputSpace N m) (k : Fin N) :
    sys.horizonState x₀ u k.succ =
      sys.dynamics (sys.horizonState x₀ u k.castSucc) (inputAt u k) := by
  simp [horizonState, Fin.val_castSucc, k.isLt]

/-- Agreement of the finite-horizon state rollout `horizonState` with any infinite-horizon
state rollout `stateTraj` sharing the first `N` inputs. -/
theorem horizonState_eq_stateTraj (sys : StateSpaceSystem n m p) {N : ℕ} (x₀ : StateSpace n)
    (u : InputSpace N m) (u_ext : ℕ → EuclideanSpace ℝ (Fin m))
    (hu : ∀ k : Fin N, u_ext k.val = inputAt u k) (k : Fin (N + 1)) :
    sys.horizonState x₀ u k = sys.stateTraj x₀ u_ext k.val := by
  have haux : ∀ (i : ℕ) (hi : i < N + 1),
      sys.horizonState x₀ u ⟨i, hi⟩ = sys.stateTraj x₀ u_ext i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hjN : j < N := Nat.succ_lt_succ_iff.mp hj
      let kf : Fin N := ⟨j, hjN⟩
      have hkf : (⟨j + 1, hj⟩ : Fin (N + 1)) = kf.succ := rfl
      rw [hkf, horizonState_succ, stateTraj_succ, hu kf]
      have hprev := ih (Nat.lt_succ_of_lt hjN)
      exact congrArg (fun x ↦ sys.dynamics x (inputAt u kf)) hprev
  exact haux k.val k.isLt

/-- Finite-horizon $N$-step output operator $\mathbf{y} = [y_1^\top, \dots, y_N^\top]^\top \in
\mathcal{Y}$ mapping `(u, x₀)` to the outputs $y_1, \dots, y_N$. -/
def horizonOutput (sys : StateSpaceSystem n m p) {N : ℕ} (u : InputSpace N m)
    (x₀ : StateSpace n) : OutputSpace N p :=
  WithLp.toLp 2 (fun kp : Fin N × Fin p ↦ sys.outputMap (sys.horizonState x₀ u kp.1.succ) kp.2)

/-- Definitional equation for `Papers.«arxiv-2501.17500».StateSpaceSystem.horizonOutput`. -/
theorem horizonOutput_def (sys : StateSpaceSystem n m p) {N : ℕ} (u : InputSpace N m)
    (x₀ : StateSpace n) :
    sys.horizonOutput u x₀ =
      WithLp.toLp 2
        (fun kp : Fin N × Fin p ↦ sys.outputMap (sys.horizonState x₀ u kp.1.succ) kp.2) :=
  rfl

@[simp, grind =]
theorem horizonOutput_apply (sys : StateSpaceSystem n m p) {N : ℕ} (u : InputSpace N m)
    (x₀ : StateSpace n) (k : Fin N) (j : Fin p) :
    sys.horizonOutput u x₀ (k, j) = sys.outputMap (sys.horizonState x₀ u k.succ) j :=
  rfl

@[simp, grind =]
theorem outputAt_horizonOutput (sys : StateSpaceSystem n m p) {N : ℕ} (u : InputSpace N m)
    (x₀ : StateSpace n) (k : Fin N) :
    outputAt (sys.horizonOutput u x₀) k = sys.outputMap (sys.horizonState x₀ u k.succ) := by
  ext j
  simp

/-- Agreement of the `k`-th slice of `horizonOutput` with `outputTraj` at time `k + 1`. -/
theorem outputAt_horizonOutput_eq_outputTraj (sys : StateSpaceSystem n m p) {N : ℕ}
    (x₀ : StateSpace n) (u : InputSpace N m) (u_ext : ℕ → EuclideanSpace ℝ (Fin m))
    (hu : ∀ i : Fin N, u_ext i.val = inputAt u i) (k : Fin N) :
    outputAt (sys.horizonOutput u x₀) k = sys.outputTraj x₀ u_ext (k.val + 1) := by
  rw [outputAt_horizonOutput, outputTraj_def, sys.horizonState_eq_stateTraj x₀ u u_ext hu k.succ]
  rfl

end Rollout

section Dataset

variable {n m p : ℕ}

/-- Offline output trajectory matrix $\mathbf{Y} \in \mathbb{R}^{(Np) \times (T_u T_x)}$
generated by simulating `sys` across every pair `(U i, X₀ j)` in the input/initial-state grid.
Column `(i, j) : Fin T_u × Fin T_x` aligns directly with `K_u ⊗ₖ K_x`. -/
def outputDataMatrix (sys : StateSpaceSystem n m p) {N T_u T_x : ℕ}
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n) :
    Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ :=
  Matrix.of fun row col ↦ sys.horizonOutput (U col.1) (X₀ col.2) row

/-- Definitional equation for `Papers.«arxiv-2501.17500».StateSpaceSystem.outputDataMatrix`. -/
theorem outputDataMatrix_def (sys : StateSpaceSystem n m p) {N T_u T_x : ℕ}
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n) :
    sys.outputDataMatrix U X₀ =
      Matrix.of fun row col ↦ sys.horizonOutput (U col.1) (X₀ col.2) row :=
  rfl

@[simp, grind =]
theorem outputDataMatrix_apply (sys : StateSpaceSystem n m p) {N T_u T_x : ℕ}
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (row : Fin N × Fin p) (col : Fin T_u × Fin T_x) :
    sys.outputDataMatrix U X₀ row col = sys.horizonOutput (U col.1) (X₀ col.2) row :=
  rfl

end Dataset

end StateSpaceSystem

/-! ### Product-kernel Gram matrices and Remark 3.1 -/

section ProductGram

variable {N m n T_u T_x : ℕ}

/-- Input-trajectory Gram matrix $K_u \in \mathbb{R}^{T_u \times T_u}$ for kernel `k_u` and
samples `U`. -/
def inputGram (k_u : InputSpace N m → InputSpace N m → ℝ)
    (U : Fin T_u → InputSpace N m) : Matrix (Fin T_u) (Fin T_u) ℝ :=
  RKHS.gramMatrix k_u U

/-- Definitional equation for `Papers.«arxiv-2501.17500».inputGram`. -/
theorem inputGram_def (k_u : InputSpace N m → InputSpace N m → ℝ)
    (U : Fin T_u → InputSpace N m) :
    inputGram k_u U = RKHS.gramMatrix k_u U :=
  rfl

@[simp, grind =]
theorem inputGram_apply (k_u : InputSpace N m → InputSpace N m → ℝ)
    (U : Fin T_u → InputSpace N m) (i j : Fin T_u) :
    inputGram k_u U i j = k_u (U i) (U j) := by
  rw [inputGram_def, RKHS.gramMatrix_apply]

/-- Initial-state Gram matrix $K_x \in \mathbb{R}^{T_x \times T_x}$ for kernel `k_x` and
samples `X₀`. -/
def stateGram (k_x : StateSpace n → StateSpace n → ℝ)
    (X₀ : Fin T_x → StateSpace n) : Matrix (Fin T_x) (Fin T_x) ℝ :=
  RKHS.gramMatrix k_x X₀

/-- Definitional equation for `Papers.«arxiv-2501.17500».stateGram`. -/
theorem stateGram_def (k_x : StateSpace n → StateSpace n → ℝ)
    (X₀ : Fin T_x → StateSpace n) :
    stateGram k_x X₀ = RKHS.gramMatrix k_x X₀ :=
  rfl

@[simp, grind =]
theorem stateGram_apply (k_x : StateSpace n → StateSpace n → ℝ)
    (X₀ : Fin T_x → StateSpace n) (i j : Fin T_x) :
    stateGram k_x X₀ i j = k_x (X₀ i) (X₀ j) := by
  rw [stateGram_def, RKHS.gramMatrix_apply]

/-- Product-kernel Gram matrix $K_\otimes \in \mathbb{R}^{(T_u T_x) \times (T_u T_x)}$ on the
product sample grid `(i, j) ↦ (U i, X₀ j)`. -/
def prodGram (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n) :
    Matrix (Fin T_u × Fin T_x) (Fin T_u × Fin T_x) ℝ :=
  RKHS.gramMatrix (RKHS.prodKernel k_u k_x) (fun ij ↦ (U ij.1, X₀ ij.2))

/-- Definitional equation for `Papers.«arxiv-2501.17500».prodGram`. -/
theorem prodGram_def (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n) :
    prodGram k_u k_x U X₀ =
      RKHS.gramMatrix (RKHS.prodKernel k_u k_x) (fun ij ↦ (U ij.1, X₀ ij.2)) :=
  rfl

@[simp, grind =]
theorem prodGram_apply (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (p q : Fin T_u × Fin T_x) :
    prodGram k_u k_x U X₀ p q = k_u (U p.1) (U q.1) * k_x (X₀ p.2) (X₀ q.2) := by
  rw [prodGram_def, RKHS.gramMatrix_apply, RKHS.prodKernel_apply]

/-- Product-kernel evaluation vector $\mathbf{k}_\otimes(\mathbf{u}, x)$ at query `(u, x)`. -/
def prodKernelVec (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (u : InputSpace N m) (x : StateSpace n) : Fin T_u × Fin T_x → ℝ :=
  RKHS.kernelVec (RKHS.prodKernel k_u k_x) (fun ij ↦ (U ij.1, X₀ ij.2)) (u, x)

/-- Definitional equation for `Papers.«arxiv-2501.17500».prodKernelVec`. -/
theorem prodKernelVec_def (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (u : InputSpace N m) (x : StateSpace n) :
    prodKernelVec k_u k_x U X₀ u x =
      RKHS.kernelVec (RKHS.prodKernel k_u k_x) (fun ij ↦ (U ij.1, X₀ ij.2)) (u, x) :=
  rfl

/-- Factorization of `prodKernelVec` into the entrywise product of the input and state kernel
evaluation vectors `RKHS.kernelVec`. -/
theorem prodKernelVec_apply (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (u : InputSpace N m) (x : StateSpace n) (ij : Fin T_u × Fin T_x) :
    prodKernelVec k_u k_x U X₀ u x ij =
      RKHS.kernelVec k_u U u ij.1 * RKHS.kernelVec k_x X₀ x ij.2 := by
  rw [prodKernelVec_def, RKHS.kernelVec_apply, RKHS.kernelVec_apply, RKHS.kernelVec_apply,
    RKHS.prodKernel_apply]

@[simp, grind =]
theorem prodKernelVec_eval (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (u : InputSpace N m) (x : StateSpace n) (ij : Fin T_u × Fin T_x) :
    prodKernelVec k_u k_x U X₀ u x ij = k_u u (U ij.1) * k_x x (X₀ ij.2) := by
  rw [prodKernelVec_def, RKHS.kernelVec_apply, RKHS.prodKernel_apply]

/-- Kronecker-product factorization
`prodGram k_u k_x U X₀ = inputGram k_u U ⊗ₖ stateGram k_x X₀`. -/
theorem prodGram_eq_kronecker (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n) :
    prodGram k_u k_x U X₀ = inputGram k_u U ⊗ₖ stateGram k_x X₀ := by
  ext p q
  simp [Matrix.kroneckerMap_apply]

/-- When `inputGram k_u U` and `stateGram k_x X₀` are invertible, the inverse of the product Gram
matrix factors as `(prodGram k_u k_x U X₀)⁻¹ = (inputGram k_u U)⁻¹ ⊗ₖ (stateGram k_x X₀)⁻¹`. -/
theorem inv_prodGram_eq_kronecker (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (hu : IsUnit (inputGram k_u U)) (hx : IsUnit (stateGram k_x X₀)) :
    (prodGram k_u k_x U X₀)⁻¹ = (inputGram k_u U)⁻¹ ⊗ₖ (stateGram k_x X₀)⁻¹ := by
  rw [prodGram_eq_kronecker]
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.mul_kronecker_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hx),
    Matrix.one_kronecker_one]

/-- For nonempty sample counts `0 < T_u` and `0 < T_x`, the product Gram matrix is invertible if
and only if both factor Gram matrices `inputGram k_u U` and `stateGram k_x X₀` are invertible. -/
theorem isUnit_prodGram_iff (hTu : 0 < T_u) (hTx : 0 < T_x)
    (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n) :
    IsUnit (prodGram k_u k_x U X₀) ↔
      IsUnit (inputGram k_u U) ∧ IsUnit (stateGram k_x X₀) := by
  refine ⟨fun hprod ↦ ?_, fun ⟨hu, hx⟩ ↦ ?_⟩
  · rw [prodGram_eq_kronecker, Matrix.isUnit_iff_isUnit_det, Matrix.det_kronecker,
      Fintype.card_fin, Fintype.card_fin, IsUnit.mul_iff,
      isUnit_pow_iff hTx.ne', isUnit_pow_iff hTu.ne'] at hprod
    exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hprod.1,
      (Matrix.isUnit_iff_isUnit_det _).mpr hprod.2⟩
  · rw [prodGram_eq_kronecker]
    exact hu.kronecker hx

/-- If `inputGram k_u U` and `stateGram k_x X₀` are positive definite, then `prodGram k_u k_x U X₀`
is positive definite. -/
theorem posDef_prodGram_of_posDef {k_u : InputSpace N m → InputSpace N m → ℝ}
    {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    (hu : (inputGram k_u U).PosDef) (hx : (stateGram k_x X₀).PosDef) :
    (prodGram k_u k_x U X₀).PosDef := by
  rw [prodGram_eq_kronecker]
  exact hu.kronecker hx

/-- If `k_u` and `k_x` are strictly positive-definite kernels and `U`, `X₀` consist of distinct
samples, then `prodGram k_u k_x U X₀` is positive definite (and in particular invertible). -/
theorem posDef_prodGram_of_isStrictPdKernel {k_u : InputSpace N m → InputSpace N m → ℝ}
    {k_x : StateSpace n → StateSpace n → ℝ}
    (hk_u : RKHS.IsStrictPdKernel k_u) (hk_x : RKHS.IsStrictPdKernel k_x)
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    (hU : Function.Injective U) (hX₀ : Function.Injective X₀) :
    (prodGram k_u k_x U X₀).PosDef :=
  posDef_prodGram_of_posDef (hk_u.posDef_gramMatrix hU) (hk_x.posDef_gramMatrix hX₀)

end ProductGram

/-! ### Algorithm 1: cluster centroid invariance in convex sets -/

section ClusterMean

/-- Arithmetic mean (centroid) of a finite cluster `pts` in `StateSpace n`. -/
noncomputable def clusterMean {n : ℕ} (pts : Finset (StateSpace n)) : StateSpace n :=
  (pts.card : ℝ)⁻¹ • ∑ x ∈ pts, x

/-- Definitional equation for `Papers.«arxiv-2501.17500».clusterMean`. -/
theorem clusterMean_def {n : ℕ} (pts : Finset (StateSpace n)) :
    clusterMean pts = (pts.card : ℝ)⁻¹ • ∑ x ∈ pts, x :=
  rfl

/-- Expresses `clusterMean pts` as `Finset.centerMass` with uniform unit weights. -/
theorem clusterMean_eq_centerMass {n : ℕ} (pts : Finset (StateSpace n)) :
    clusterMean pts = pts.centerMass (fun _ ↦ (1 : ℝ)) id := by
  simp [clusterMean_def, Finset.centerMass]

@[simp, grind =]
theorem clusterMean_singleton {n : ℕ} (x : StateSpace n) :
    clusterMean ({x} : Finset (StateSpace n)) = x := by
  simp [clusterMean_def]

/-- Convexity invariance of k-means centroids: if `Xset` is convex and every point of a nonempty
finite cluster `pts` belongs to `Xset`, then `clusterMean pts ∈ Xset`. -/
theorem clusterMean_mem_of_convex {n : ℕ} {Xset : Set (StateSpace n)}
    (hX : Convex ℝ Xset) {pts : Finset (StateSpace n)} (hpts : pts.Nonempty)
    (hmem : ∀ x ∈ pts, x ∈ Xset) :
    clusterMean pts ∈ Xset := by
  rw [clusterMean_eq_centerMass]
  refine hX.centerMass_mem (fun _ _ ↦ zero_le_one) ?_ hmem
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_pos.mpr hpts.card_pos

end ClusterMean

/-! ### Frobenius-norm operator learning (Eq. (9)) -/

section OperatorLearning

open scoped Matrix.Norms.Frobenius

/-- Squared Frobenius-norm operator learning objective `‖Y - Θ * K‖_F ^ 2`. -/
noncomputable def operatorLearningObj {r c : Type*} [Fintype r] [Fintype c]
    (Y : Matrix r c ℝ) (K : Matrix c c ℝ) (Θ : Matrix r c ℝ) : ℝ :=
  ‖Y - Θ * K‖ ^ 2

/-- Definitional equation for `Papers.«arxiv-2501.17500».operatorLearningObj`. -/
theorem operatorLearningObj_def {r c : Type*} [Fintype r] [Fintype c]
    (Y : Matrix r c ℝ) (K : Matrix c c ℝ) (Θ : Matrix r c ℝ) :
    operatorLearningObj Y K Θ = ‖Y - Θ * K‖ ^ 2 :=
  rfl

/-- Nonnegativity of the squared Frobenius-norm operator learning objective. -/
theorem operatorLearningObj_nonneg {r c : Type*} [Fintype r] [Fintype c]
    (Y : Matrix r c ℝ) (K : Matrix c c ℝ) (Θ : Matrix r c ℝ) :
    0 ≤ operatorLearningObj Y K Θ :=
  sq_nonneg _

private theorem frobenius_inner_mul_right {r c : Type*} [Fintype r] [Fintype c]
    (M Δ : Matrix r c ℝ) (K : Matrix c c ℝ) :
    ⟪M, Δ * K⟫_ℝ = ⟪M * Kᵀ, Δ⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- When `K` is invertible, `Θ = Y * K⁻¹` attains zero operator learning loss. -/
theorem operatorLearningObj_eq_zero_of_eq_mul_inv {r c : Type*} [Fintype r] [Fintype c]
    [DecidableEq c] (Y : Matrix r c ℝ) {K : Matrix c c ℝ} (hK : IsUnit K) :
    operatorLearningObj Y K (Y * K⁻¹) = 0 := by
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK
  rw [operatorLearningObj_def, Matrix.mul_assoc, K.nonsing_inv_mul hdet, Matrix.mul_one,
    sub_self, norm_zero, sq, mul_zero]

/-- Characterization of zero operator learning loss when `K` is invertible. -/
theorem operatorLearningObj_eq_zero_iff {r c : Type*} [Fintype r] [Fintype c]
    [DecidableEq c] (Y : Matrix r c ℝ) {K : Matrix c c ℝ} (hK : IsUnit K) (Θ : Matrix r c ℝ) :
    operatorLearningObj Y K Θ = 0 ↔ Θ = Y * K⁻¹ := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK
    rw [operatorLearningObj_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
    calc Θ = Θ * 1 := (Matrix.mul_one Θ).symm
      _ = Θ * (K * K⁻¹) := by rw [K.mul_nonsing_inv hdet]
      _ = (Θ * K) * K⁻¹ := (Matrix.mul_assoc Θ K K⁻¹).symm
      _ = Y * K⁻¹ := by rw [← h0]
  · rintro rfl
    exact operatorLearningObj_eq_zero_of_eq_mul_inv Y hK

/-- Normal-equation characterization of global minimizers of `operatorLearningObj Y K` for
arbitrary `K`. -/
theorem isGlobalMinimizer_operatorLearningObj_iff_normalEq {r c : Type*} [Fintype r] [Fintype c]
    (Y : Matrix r c ℝ) (K : Matrix c c ℝ) (Θ : Matrix r c ℝ) :
    (∀ Θ' : Matrix r c ℝ, operatorLearningObj Y K Θ ≤ operatorLearningObj Y K Θ') ↔
      (Y - Θ * K) * Kᵀ = 0 := by
  constructor
  · intro hmin
    let R : Matrix r c ℝ := (Y - Θ * K) * Kᵀ
    by_contra hR
    have hRnorm_pos : 0 < ‖R‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hR)
    let t : ℝ := ‖R‖ ^ 2 / (‖R * K‖ ^ 2 + 1)
    have ht_pos : 0 < t := div_pos hRnorm_pos (by positivity)
    have hstep := hmin (Θ + t • R)
    have hsub : Y - (Θ + t • R) * K = (Y - Θ * K) - t • (R * K) := by
      rw [Matrix.add_mul, Matrix.smul_mul, sub_add_eq_sub_sub]
    rw [operatorLearningObj_def, operatorLearningObj_def, hsub,
      norm_sub_sq_real (Y - Θ * K) (t • (R * K)), real_inner_comm (t • (R * K)) (Y - Θ * K),
      Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
      real_inner_comm (Y - Θ * K) (R * K), frobenius_inner_mul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at hstep
    change ‖Y - Θ * K‖ ^ 2 ≤ ‖Y - Θ * K‖ ^ 2 - 2 * (t * ‖R‖ ^ 2) + t ^ 2 * ‖R * K‖ ^ 2 at hstep
    have hquad : 2 * ‖R‖ ^ 2 ≤ t * ‖R * K‖ ^ 2 := by
      have hmul : 2 * (t * ‖R‖ ^ 2) ≤ t * (t * ‖R * K‖ ^ 2) := by linarith
      exact (mul_le_mul_iff_of_pos_left ht_pos).mp (by linarith)
    have hlt : t * ‖R * K‖ ^ 2 < ‖R‖ ^ 2 := by
      dsimp only [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  · intro hnorm Θ'
    have hsub : Y - Θ' * K = (Y - Θ * K) - (Θ' - Θ) * K := by
      rw [Matrix.sub_mul]
      abel
    rw [operatorLearningObj_def, operatorLearningObj_def, hsub,
      norm_sub_sq_real (Y - Θ * K) ((Θ' - Θ) * K), frobenius_inner_mul_right, hnorm,
      inner_zero_left, mul_zero, sub_zero]
    linarith [sq_nonneg ‖(Θ' - Θ) * K‖]

/-- When `K` is invertible, `Θ = Y * K⁻¹` is the unique global minimizer of the squared
Frobenius-norm operator learning objective `operatorLearningObj Y K`. -/
theorem isUniqueGlobalMinimizer_operatorLearningObj {r c : Type*} [Fintype r] [Fintype c]
    [DecidableEq c] (Y : Matrix r c ℝ) {K : Matrix c c ℝ} (hK : IsUnit K) (Θ : Matrix r c ℝ) :
    (∀ Θ' : Matrix r c ℝ, operatorLearningObj Y K Θ ≤ operatorLearningObj Y K Θ') ↔
      Θ = Y * K⁻¹ := by
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hle := hmin (Y * K⁻¹)
    rw [operatorLearningObj_eq_zero_of_eq_mul_inv Y hK] at hle
    exact (operatorLearningObj_eq_zero_iff Y hK Θ).mp
      (le_antisymm hle (operatorLearningObj_nonneg Y K Θ))
  · rintro rfl Θ'
    rw [operatorLearningObj_eq_zero_of_eq_mul_inv Y hK]
    exact operatorLearningObj_nonneg Y K Θ'

end OperatorLearning

/-! ### Product-kernel Willems system (Eq. (7)) and Remark 2.3 -/

section WillemsSystem

/-- The kernelized Willems linear system `K *ᵥ g = kv ∧ Y *ᵥ g = y`. -/
def WillemsSystem {ι r : Type*} [Fintype ι] (K : Matrix ι ι ℝ) (kv : ι → ℝ)
    (Y : Matrix r ι ℝ) (g : ι → ℝ) (y : r → ℝ) : Prop :=
  K *ᵥ g = kv ∧ Y *ᵥ g = y

/-- Definitional equation for `Papers.«arxiv-2501.17500».WillemsSystem`. -/
theorem willemsSystem_def {ι r : Type*} [Fintype ι] (K : Matrix ι ι ℝ) (kv : ι → ℝ)
    (Y : Matrix r ι ℝ) (g : ι → ℝ) (y : r → ℝ) :
    WillemsSystem K kv Y g y = (K *ᵥ g = kv ∧ Y *ᵥ g = y) :=
  rfl

@[simp, grind =]
theorem willemsSystem_iff {ι r : Type*} [Fintype ι] (K : Matrix ι ι ℝ) (kv : ι → ℝ)
    (Y : Matrix r ι ℝ) (g : ι → ℝ) (y : r → ℝ) :
    WillemsSystem K kv Y g y ↔ K *ᵥ g = kv ∧ Y *ᵥ g = y :=
  Iff.rfl

/-- When `K` is invertible, `WillemsSystem K kv Y g y` uniquely determines both `g = K⁻¹ *ᵥ kv`
and `y = Y *ᵥ (K⁻¹ *ᵥ kv)`. -/
theorem willemsSystem_unique_output_of_isUnit {ι r : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : IsUnit K) (kv : ι → ℝ) (Y : Matrix r ι ℝ)
    (g : ι → ℝ) (y : r → ℝ) :
    WillemsSystem K kv Y g y ↔ g = K⁻¹ *ᵥ kv ∧ y = Y *ᵥ (K⁻¹ *ᵥ kv) := by
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK
  rw [willemsSystem_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
  · have hg : g = K⁻¹ *ᵥ kv := by
      calc g = 1 *ᵥ g := (Matrix.one_mulVec g).symm
        _ = (K⁻¹ * K) *ᵥ g := by rw [K.nonsing_inv_mul hdet]
        _ = K⁻¹ *ᵥ (K *ᵥ g) := (Matrix.mulVec_mulVec g K⁻¹ K).symm
        _ = K⁻¹ *ᵥ kv := by rw [h1]
    exact ⟨hg, by rw [← h2, hg]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, rfl⟩
    rw [Matrix.mulVec_mulVec, K.mul_nonsing_inv hdet, Matrix.one_mulVec]

/-- Whenever `prodGram` is invertible, any solution `(g, y)` to the product-kernel Willems system
satisfies `y = (Y * (prodGram k_u k_x U X₀)⁻¹) *ᵥ prodKernelVec k_u k_x U X₀ u x`. -/
theorem willemsSystem_output_eq_learned_operator {N m n T_u T_x : ℕ} {r : Type*}
    {k_u : InputSpace N m → InputSpace N m → ℝ}
    {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    (hK : IsUnit (prodGram k_u k_x U X₀)) (Y : Matrix r (Fin T_u × Fin T_x) ℝ)
    (u : InputSpace N m) (x : StateSpace n) {g : Fin T_u × Fin T_x → ℝ} {y : r → ℝ}
    (hw : WillemsSystem (prodGram k_u k_x U X₀) (prodKernelVec k_u k_x U X₀ u x) Y g y) :
    y = (Y * (prodGram k_u k_x U X₀)⁻¹) *ᵥ prodKernelVec k_u k_x U X₀ u x := by
  have huniq := (willemsSystem_unique_output_of_isUnit hK
    (prodKernelVec k_u k_x U X₀ u x) Y g y).mp hw
  rw [huniq.2, Matrix.mulVec_mulVec]

/-- Single-initial-condition (`T_x = 1`) reduction of the product-kernel Willems system for an
arbitrary query state `x`, showing that `k_x x (X₀ 0)` scales the input kernel evaluation vector
when `k_x (X₀ 0) (X₀ 0) = 1`. -/
theorem willemsSystem_prod_finOne_scaled_iff {N m n T_u : ℕ} {r : Type*}
    {k_u : InputSpace N m → InputSpace N m → ℝ}
    {k_x : StateSpace n → StateSpace n → ℝ}
    (U : Fin T_u → InputSpace N m) (X₀ : Fin 1 → StateSpace n)
    (Y : Matrix r (Fin T_u × Fin 1) ℝ) (u : InputSpace N m) (x : StateSpace n)
    (hx₀x₀ : k_x (X₀ 0) (X₀ 0) = 1) (g : Fin T_u × Fin 1 → ℝ) (y : r → ℝ) :
    WillemsSystem (prodGram k_u k_x U X₀) (prodKernelVec k_u k_x U X₀ u x) Y g y ↔
      WillemsSystem (inputGram k_u U) (k_x x (X₀ 0) • RKHS.kernelVec k_u U u)
        (Matrix.of fun row i ↦ Y row (i, 0)) (fun i ↦ g (i, 0)) y := by
  simp only [willemsSystem_iff, funext_iff, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_one, prodGram_apply, prodKernelVec_eval, inputGram_apply,
    Matrix.of_apply, Pi.smul_apply, smul_eq_mul, RKHS.kernelVec_apply]
  constructor
  · rintro ⟨hK, hY⟩
    refine ⟨fun i ↦ ?_, hY⟩
    simpa [hx₀x₀, mul_comm (k_x x (X₀ 0))] using hK (i, 0)
  · rintro ⟨hK, hY⟩
    refine ⟨fun ⟨i, j⟩ ↦ ?_, hY⟩
    rw [Fin.eq_zero j]
    simpa [hx₀x₀, mul_comm (k_x x (X₀ 0))] using hK i

/-- Single-initial-condition (`T_x = 1`) equivalence: when `k_x (X₀ 0) (X₀ 0) = 1` and
`k_x x (X₀ 0) = 1`, the product-kernel Willems system is equivalent to the input-only
kernelized Willems system `K_u g = k_u(u)`, `Y g = y`. -/
theorem willemsSystem_prod_finOne_iff {N m n T_u : ℕ} {r : Type*}
    {k_u : InputSpace N m → InputSpace N m → ℝ}
    {k_x : StateSpace n → StateSpace n → ℝ}
    (U : Fin T_u → InputSpace N m) (X₀ : Fin 1 → StateSpace n)
    (Y : Matrix r (Fin T_u × Fin 1) ℝ) (u : InputSpace N m) {x : StateSpace n}
    (hxx₀ : k_x x (X₀ 0) = 1) (hx₀x₀ : k_x (X₀ 0) (X₀ 0) = 1)
    (g : Fin T_u × Fin 1 → ℝ) (y : r → ℝ) :
    WillemsSystem (prodGram k_u k_x U X₀) (prodKernelVec k_u k_x U X₀ u x) Y g y ↔
      WillemsSystem (inputGram k_u U) (RKHS.kernelVec k_u U u)
        (Matrix.of fun row i ↦ Y row (i, 0)) (fun i ↦ g (i, 0)) y := by
  rw [willemsSystem_prod_finOne_scaled_iff U X₀ Y u x hx₀x₀ g y, hxx₀, one_smul]

/-- Single-initial-condition specialization at the dataset's initial state `x = X₀ 0` for any
unit-diagonal state kernel (`∀ z, k_x z z = 1`, e.g., Gaussian or inverse multiquadric). -/
theorem willemsSystem_prod_finOne_self_iff {N m n T_u : ℕ} {r : Type*}
    {k_u : InputSpace N m → InputSpace N m → ℝ}
    {k_x : StateSpace n → StateSpace n → ℝ}
    (hdiag : ∀ z : StateSpace n, k_x z z = 1)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin 1 → StateSpace n)
    (Y : Matrix r (Fin T_u × Fin 1) ℝ) (u : InputSpace N m)
    (g : Fin T_u × Fin 1 → ℝ) (y : r → ℝ) :
    WillemsSystem (prodGram k_u k_x U X₀) (prodKernelVec k_u k_x U X₀ u (X₀ 0)) Y g y ↔
      WillemsSystem (inputGram k_u U) (RKHS.kernelVec k_u U u)
        (Matrix.of fun row i ↦ Y row (i, 0)) (fun i ↦ g (i, 0)) y :=
  willemsSystem_prod_finOne_iff U X₀ Y u (hdiag (X₀ 0)) (hdiag (X₀ 0)) g y

/-- Single-initial-condition specialization for arbitrary query states `x` when the state kernel
is identically `1`. -/
theorem willemsSystem_prod_finOne_const_iff {N m n T_u : ℕ} {r : Type*}
    {k_u : InputSpace N m → InputSpace N m → ℝ}
    {k_x : StateSpace n → StateSpace n → ℝ}
    (hconst : ∀ z₁ z₂ : StateSpace n, k_x z₁ z₂ = 1)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin 1 → StateSpace n)
    (Y : Matrix r (Fin T_u × Fin 1) ℝ) (u : InputSpace N m) (x : StateSpace n)
    (g : Fin T_u × Fin 1 → ℝ) (y : r → ℝ) :
    WillemsSystem (prodGram k_u k_x U X₀) (prodKernelVec k_u k_x U X₀ u x) Y g y ↔
      WillemsSystem (inputGram k_u U) (RKHS.kernelVec k_u U u)
        (Matrix.of fun row i ↦ Y row (i, 0)) (fun i ↦ g (i, 0)) y :=
  willemsSystem_prod_finOne_iff U X₀ Y u (hconst x (X₀ 0)) (hconst (X₀ 0) (X₀ 0)) g y

end WillemsSystem

/-! ### Gaussian, inverse multiquadric, and Hardy forward multiquadric kernels -/

section RadialKernels

/-- For `σ_u > 0` and `σ_x > 0`, the product of Gaussian radial basis kernels on
`InputSpace N m × StateSpace n` is strictly positive definite. -/
theorem isStrictPdKernel_prod_gaussianKernel {N m n : ℕ} {σ_u σ_x : ℝ}
    (hσu : 0 < σ_u) (hσx : 0 < σ_x) :
    RKHS.IsStrictPdKernel
      (RKHS.prodKernel
        (RKHS.gaussianKernel (E := InputSpace N m) σ_u)
        (RKHS.gaussianKernel (E := StateSpace n) σ_x)) :=
  (RKHS.isStrictPdKernel_gaussianKernel hσu).prod (RKHS.isStrictPdKernel_gaussianKernel hσx)

/-- For `σ_u > 0` and `σ_x > 0`, the product of inverse multiquadric kernels on
`InputSpace N m × StateSpace n` is strictly positive definite. -/
theorem isStrictPdKernel_prod_inverseMultiquadric {N m n : ℕ} {σ_u σ_x : ℝ}
    (hσu : 0 < σ_u) (hσx : 0 < σ_x) :
    RKHS.IsStrictPdKernel
      (RKHS.prodKernel
        (RKHS.inverseMultiquadric (E := InputSpace N m) σ_u)
        (RKHS.inverseMultiquadric (E := StateSpace n) σ_x)) :=
  (RKHS.isStrictPdKernel_inverseMultiquadric hσu).prod
    (RKHS.isStrictPdKernel_inverseMultiquadric hσx)

private theorem not_isPsdKernel_hardyForwardMultiquadric_of_ne_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E} (hv : v ≠ 0) {σ : ℝ} (hσ : 0 < σ) :
    ¬ RKHS.IsPsdKernel (RKHS.hardyForwardMultiquadric (E := E) σ) := by
  intro hpsd
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : E := (σ / ‖v‖) • v
  have hw_norm : ‖w‖ = σ := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hσ hvnorm).le, div_mul_cancel₀ σ hvnorm.ne']
  let z : Fin 2 → E := ![0, w]
  let c : Fin 2 → ℝ := ![1, -1]
  have hnonneg :
      0 ≤ star c ⬝ᵥ RKHS.gramMatrix (RKHS.hardyForwardMultiquadric σ) z *ᵥ c :=
    (hpsd.posSemidef_gramMatrix z).dotProduct_mulVec_nonneg c
  have hσ2 : (1 / σ ^ 2) * σ ^ 2 = 1 := by field_simp [hσ.ne']
  have h00 : RKHS.hardyForwardMultiquadric σ (0 : E) (0 : E) = 1 := by
    rw [RKHS.hardyForwardMultiquadric_def]
    simp
  have h11 : RKHS.hardyForwardMultiquadric σ w w = 1 := by
    rw [RKHS.hardyForwardMultiquadric_def]
    simp
  have h01 : RKHS.hardyForwardMultiquadric σ (0 : E) w = Real.sqrt 2 := by
    rw [RKHS.hardyForwardMultiquadric_def, zero_sub, norm_neg, hw_norm, hσ2]
    norm_num
  have h10 : RKHS.hardyForwardMultiquadric σ w (0 : E) = Real.sqrt 2 := by
    rw [RKHS.hardyForwardMultiquadric_def, sub_zero, hw_norm, hσ2]
    norm_num
  have hval :
      star c ⬝ᵥ RKHS.gramMatrix (RKHS.hardyForwardMultiquadric σ) z *ᵥ c =
        2 - 2 * Real.sqrt 2 := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Fin.sum_univ_two,
      RKHS.gramMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, c, z,
      h00, h11, h01, h10]
    ring
  rw [hval] at hnonneg
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- On `StateSpace n` for any positive dimension `0 < n` and bandwidth `0 < σ`, the positive-
exponent Hardy forward multiquadric fails to be positive semidefinite. -/
theorem not_isPsdKernel_hardyForwardMultiquadric_stateSpace {n : ℕ} (hn : 0 < n)
    {σ : ℝ} (hσ : 0 < σ) :
    ¬ RKHS.IsPsdKernel (RKHS.hardyForwardMultiquadric (E := StateSpace n) σ) := by
  let v : StateSpace n := WithLp.toLp 2 (fun i : Fin n ↦ if i.val = 0 then (1 : ℝ) else 0)
  have hv : v ≠ 0 := by
    intro hzero
    have h0 := congrArg (fun x : StateSpace n ↦ x ⟨0, hn⟩) hzero
    simp [v] at h0
  exact not_isPsdKernel_hardyForwardMultiquadric_of_ne_zero hv hσ

/-- Combined summary of the radial basis kernels on `StateSpace n` for `0 < n` and `0 < σ`:
1. The Gaussian kernel `RKHS.gaussianKernel σ` is strictly positive definite and unit-diagonal.
2. The positive-exponent Hardy forward multiquadric `RKHS.hardyForwardMultiquadric σ` is not
   positive semidefinite.
3. The inverse multiquadric `RKHS.inverseMultiquadric σ` is strictly positive definite and
   unit-diagonal. -/
theorem radialKernels_gaussian_hardy_summary {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) :
    (RKHS.IsStrictPdKernel (RKHS.gaussianKernel (E := StateSpace n) σ) ∧
        ∀ x : StateSpace n, RKHS.gaussianKernel σ x x = 1) ∧
      ¬ RKHS.IsPsdKernel (RKHS.hardyForwardMultiquadric (E := StateSpace n) σ) ∧
      (RKHS.IsStrictPdKernel (RKHS.inverseMultiquadric (E := StateSpace n) σ) ∧
        ∀ x : StateSpace n, RKHS.inverseMultiquadric σ x x = 1) :=
  ⟨⟨RKHS.isStrictPdKernel_gaussianKernel hσ, RKHS.gaussianKernel_self σ⟩,
    not_isPsdKernel_hardyForwardMultiquadric_stateSpace hn hσ,
    ⟨RKHS.isStrictPdKernel_inverseMultiquadric hσ, RKHS.inverseMultiquadric_self σ⟩⟩

end RadialKernels

end Papers.arxiv_2501_17500
