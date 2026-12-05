/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Vijay, Kartik A. Pant, Minhyun Cho,
   Inseok Hwang, "A Dynamically Weighted ADMM Framework for Byzantine Resilience",
   arXiv:2508.11572 (v1), https://arxiv.org/abs/2508.11572, DOI:
   https://doi.org/10.1109/LCSYS.2025.3635522. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11572.SupportingLemmas

import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Error-Free Lyapunov Descent and Global Optimal Convergence of DW-ADMM

This module formalizes the Byzantine error inner-product decomposition
(`\eqref{eq:convexity_result}`), the three-point block-diagonal Lyapunov energy descent
inequality, telescoping partial-sum bounds for consecutive primal and dual step differences, and
Theorem 1 (`\label{thm:1}`, error-free convergence to a global consensual optimal solution) from
Section V-B of Vijay, Pant, Cho, and Hwang, "A Dynamically Weighted ADMM Framework for Byzantine
Resilience" (`arXiv:2508.11572v1`).

## Main declarations

- **Byzantine error inner product (`\eqref{eq:convexity_result}`)**: `byzantineErrorTerm`,
  `byzantineErrorTerm_def`, `byzantineErrorTerm_eq_zero_of_error_eq_zero`,
  `inner_primal_sub_collectiveGrad_sub_eq`, `convexity_lyapunov_bound`.
- **Three-point block Lyapunov descent**: `inv_mul_signedLapSqrt_mul_prevCumUpdate_eq`,
  `block_energy_descent_step`, `error_free_block_energy_descent_ineq`.
- **Telescoping partial sums & step-difference convergence**: `sum_block_energy_step_diff_le`,
  `tendsto_error_free_step_diff_zero`.
- **Theorem 1 (`\label{thm:1}`, error-free global convergence)**:
  `connected_of_isHonestSubgraphConnected_empty`, `isConsensual_of_lapMatrix_mul_eq_zero`,
  `isOptimalConsensual_of_first_order_opt`, `error_free_convergence_to_optimal`.

## Source correspondence

Corresponds to `sections/5_boundedness_result.tex`,
`\eqref{eq:convexity_result}` and Theorem 1 (`\label{thm:1}`).
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius MatrixOrder

namespace Papers.arxiv_2508_11572

/-! ### 1. Byzantine Error Inner Product (`\eqref{eq:convexity_result}`) -/

section ByzantineErrorBound

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- The Byzantine error inner-product term `\mathcal{E}^{k+1}` from `\eqref{eq:convexity_result}`:
`\mathcal{E}^{k+1} = \langle E^{k+1}, L_+^k(Z^{k+1} - Z^k) + (\Lambda^{k+1} - \Lambda^*) +
2 D^k (X^{k+1} - X^*) \rangle`. -/
noncomputable def byzantineErrorTerm {G : SimpleGraph V} (w : DynamicEdgeWeights G)
    (traj : DWADMMTraj V n) (XStar LambdaStar : Matrix V (Fin n) ℝ) (k : ℕ) : ℝ :=
  ⟪traj.error (k + 1),
    signlessLaplacian w k * (traj.received (k + 1) - traj.received k) +
      (traj.dual (k + 1) - LambdaStar) +
      (2 : ℝ) • (weightedDegMatrix w k * (traj.primal (k + 1) - XStar))⟫_ℝ

/-- Definitional expansion of `byzantineErrorTerm`. -/
theorem byzantineErrorTerm_def {G : SimpleGraph V} (w : DynamicEdgeWeights G)
    (traj : DWADMMTraj V n) (XStar LambdaStar : Matrix V (Fin n) ℝ) (k : ℕ) :
    byzantineErrorTerm w traj XStar LambdaStar k =
      ⟪traj.error (k + 1),
        signlessLaplacian w k * (traj.received (k + 1) - traj.received k) +
          (traj.dual (k + 1) - LambdaStar) +
          (2 : ℝ) • (weightedDegMatrix w k * (traj.primal (k + 1) - XStar))⟫_ℝ := by
  unfold byzantineErrorTerm
  rfl

/-- In the error-free case (`E^{k+1} = 0`), the Byzantine error term `\mathcal{E}^{k+1}`
vanishes identically. -/
@[simp]
theorem byzantineErrorTerm_eq_zero_of_error_eq_zero {G : SimpleGraph V} (w : DynamicEdgeWeights G)
    (traj : DWADMMTraj V n) (XStar LambdaStar : Matrix V (Fin n) ℝ) (k : ℕ)
    (herr : traj.error (k + 1) = 0) :
    byzantineErrorTerm w traj XStar LambdaStar k = 0 := by
  rw [byzantineErrorTerm_def, herr, inner_zero_left]

/-- Exact inner-product decomposition of
`\langle X^{k+1} - X^*, \nabla f(X^{k+1}) - \nabla f(X^*) \rangle` into the signless-Laplacian
step term, dual residual term, and Byzantine error term `\mathcal{E}^{k+1}`. -/
theorem inner_primal_sub_collectiveGrad_sub_eq {G : SimpleGraph V}
    {m : ByzantineModel V} {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    {w : DynamicEdgeWeights G} {traj : DWADMMTraj V n}
    (hbyz : IsValidByzantineTrajectory m traj) (halg : IsMatrixLevelDWADMM f w traj)
    {XStar LambdaStar : Matrix V (Fin n) ℝ}
    (hopt_eq : 0 = collectiveGrad f XStar + LambdaStar) (k : ℕ) :
    ⟪traj.primal (k + 1) - XStar,
        collectiveGrad f (traj.primal (k + 1)) - collectiveGrad f XStar⟫_ℝ =
      ⟪traj.received (k + 1) - XStar,
          signlessLaplacian w k * (traj.received k - traj.received (k + 1))⟫_ℝ +
        ⟪traj.received (k + 1) - XStar, -(traj.dual (k + 1) - LambdaStar)⟫_ℝ +
        byzantineErrorTerm w traj XStar LambdaStar k := by
  have hbyz' := (isValidByzantineTrajectory_iff m traj).mp hbyz
  have hgrad := dwadmm_shifted_grad_eq hbyz halg hopt_eq k
  have hx_sub : traj.primal (k + 1) - XStar =
      (traj.received (k + 1) - XStar) - traj.error (k + 1) := by rw [hbyz'.1 (k + 1)]; abel
  have hg_sub : collectiveGrad f (traj.primal (k + 1)) - collectiveGrad f XStar =
      signlessLaplacian w k * (traj.received k - traj.received (k + 1)) +
        -(traj.dual (k + 1) - LambdaStar) +
        (2 : ℝ) • (weightedDegMatrix w k * traj.error (k + 1)) := by rw [hgrad]; abel
  let A := signlessLaplacian w k * (traj.received k - traj.received (k + 1))
  let B := -(traj.dual (k + 1) - LambdaStar)
  let C := (2 : ℝ) • (weightedDegMatrix w k * traj.error (k + 1))
  have hsplit : ⟪(traj.received (k + 1) - XStar) - traj.error (k + 1), A + B + C⟫_ℝ =
      ⟪traj.received (k + 1) - XStar, A⟫_ℝ + ⟪traj.received (k + 1) - XStar, B⟫_ℝ +
        (⟪traj.received (k + 1) - XStar, C⟫_ℝ - ⟪traj.error (k + 1), C⟫_ℝ -
          ⟪traj.error (k + 1), A⟫_ℝ - ⟪traj.error (k + 1), B⟫_ℝ) := by
    rw [inner_sub_left, inner_add_right, inner_add_right, inner_add_right, inner_add_right]; ring
  have hinner_smul : ∀ (c : ℝ) (U W : Matrix V (Fin n) ℝ), ⟪U, c • W⟫_ℝ = c * ⟪U, W⟫_ℝ := by
    intro c U W
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  have hdeg_term : ⟪traj.received (k + 1) - XStar, C⟫_ℝ - ⟪traj.error (k + 1), C⟫_ℝ =
      ⟪traj.error (k + 1),
        (2 : ℝ) • (weightedDegMatrix w k * (traj.primal (k + 1) - XStar))⟫_ℝ := by
    dsimp only [C]
    rw [hinner_smul, hinner_smul, hinner_smul,
      frobenius_inner_mul_comm_of_isSymm (isSymm_weightedDegMatrix w k),
      ← mul_sub, ← inner_sub_right, ← Matrix.mul_sub, ← hx_sub]
  have hnegA : -⟪traj.error (k + 1), A⟫_ℝ =
      ⟪traj.error (k + 1),
        signlessLaplacian w k * (traj.received (k + 1) - traj.received k)⟫_ℝ := by
    dsimp only [A]
    have hsub : traj.received (k + 1) - traj.received k =
        -(traj.received k - traj.received (k + 1)) := by abel
    rw [hsub, Matrix.mul_neg, inner_neg_right]
  have hnegB : -⟪traj.error (k + 1), B⟫_ℝ =
      ⟪traj.error (k + 1), traj.dual (k + 1) - LambdaStar⟫_ℝ := by
    dsimp only [B]; rw [inner_neg_right, neg_neg]
  rw [hx_sub, hg_sub, hsplit, hdeg_term, byzantineErrorTerm_def, inner_add_right, inner_add_right]
  linarith [hnegA, hnegB]

/-- Convexity and smoothness Lyapunov inequality `\eqref{eq:convexity_result}`:
`0 \le \langle Z^{k+1} - X^*, L_+^k(Z^k - Z^{k+1}) \rangle +
\langle Z^{k+1} - X^*, -(\Lambda^{k+1} - \Lambda^*) \rangle + \mathcal{E}^{k+1}`. -/
theorem convexity_lyapunov_bound {G : SimpleGraph V}
    {m : ByzantineModel V} {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    {w : DynamicEdgeWeights G} {traj : DWADMMTraj V n}
    (hbyz : IsValidByzantineTrajectory m traj) (halg : IsMatrixLevelDWADMM f w traj)
    (hf : IsConvexSmoothLocalObj f) {XStar LambdaStar : Matrix V (Fin n) ℝ}
    (hopt_eq : 0 = collectiveGrad f XStar + LambdaStar) (k : ℕ) :
    0 ≤ ⟪traj.received (k + 1) - XStar,
          signlessLaplacian w k * (traj.received k - traj.received (k + 1))⟫_ℝ +
        ⟪traj.received (k + 1) - XStar, -(traj.dual (k + 1) - LambdaStar)⟫_ℝ +
        byzantineErrorTerm w traj XStar LambdaStar k := by
  rw [← inner_primal_sub_collectiveGrad_sub_eq hbyz halg hopt_eq k]
  exact collectiveGrad_monotone hf (traj.primal (k + 1)) XStar

end ByzantineErrorBound

/-! ### 2. Three-Point Block Lyapunov Descent Step -/

section BlockLyapunovStep

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- When `M_0^{k-1}` is positive definite and commutes with `N = (L_-^0)^{1/2}`, its matrix
inverse `P = (M_0^{k-1})^{-1}` is symmetric, positive definite, and satisfies
`P * (N * M_0^{k-1}) = N`. -/
theorem inv_mul_signedLapSqrt_mul_prevCumUpdate_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : ℕ → Matrix V V ℝ} {k : ℕ}
    (hM_pos : (prevCumUpdate M k).PosDef)
    (hM_comm : prevCumUpdate M k * signedLapSqrt G = signedLapSqrt G * prevCumUpdate M k) :
    ((prevCumUpdate M k)⁻¹).IsSymm ∧
      ((prevCumUpdate M k)⁻¹).PosDef ∧
      (prevCumUpdate M k)⁻¹ * (signedLapSqrt G * prevCumUpdate M k) = signedLapSqrt G := by
  have hP_pos : (prevCumUpdate M k)⁻¹.PosDef := hM_pos.inv
  have hP_symm : (prevCumUpdate M k)⁻¹.IsSymm := by
    have hh := hP_pos.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  refine ⟨hP_symm, hP_pos, ?_⟩
  rw [← hM_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM_pos.det_pos.ne'.isUnit,
    Matrix.one_mul]

/-- Three-point block Lyapunov descent identity:
`\langle Z^{k+1} - X^*, L_+^k(Z^k - Z^{k+1}) \rangle +
\langle Z^{k+1} - X^*, -(\Lambda^{k+1} - \Lambda^*) \rangle` equals half the block-weighted
energy difference in `(Y, Z)` under metric `diag(P, L_+^k)` whenever
`P * (N * M_0^{k-1}) = N` and `\Lambda^* = N Y^*`. -/
theorem block_energy_descent_step {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {w : DynamicEdgeWeights G}
    {M : ℕ → Matrix V V ℝ} {c : ℕ → ℝ} {traj : DWADMMTraj V n}
    (halg : IsMatrixLevelDWADMM f w traj) (hL : IsLaplacianUpdateRule G w M)
    (hM_one : ∀ j : ℕ, M j *ᵥ (1 : V → ℝ) = c j • (1 : V → ℝ))
    {XStar LambdaStar YStar : Matrix V (Fin n) ℝ}
    (hcons : IsConsensual XStar) (hLambdaStar : LambdaStar = signedLapSqrt G * YStar)
    {P : Matrix V V ℝ} (hP_symm : P.IsSymm) {k : ℕ}
    (hP_mul : P * (signedLapSqrt G * prevCumUpdate M k) = signedLapSqrt G) :
    ⟪traj.received (k + 1) - XStar,
        signlessLaplacian w k * (traj.received k - traj.received (k + 1))⟫_ℝ +
      ⟪traj.received (k + 1) - XStar, -(traj.dual (k + 1) - LambdaStar)⟫_ℝ =
      (matEnergy P (dualFactorSeq G M traj.received k - YStar) -
        matEnergy P (dualFactorSeq G M traj.received (k + 1) - YStar) -
        matEnergy P (dualFactorSeq G M traj.received k - dualFactorSeq G M traj.received (k + 1)) +
        matEnergy (signlessLaplacian w k) (traj.received k - XStar) -
        matEnergy (signlessLaplacian w k) (traj.received (k + 1) - XStar) -
        matEnergy (signlessLaplacian w k) (traj.received k - traj.received (k + 1))) / 2 := by
  let Y := dualFactorSeq G M traj.received
  have hY_step : Y (k + 1) - Y k =
      signedLapSqrt G * prevCumUpdate M k * (traj.received (k + 1) - XStar) := by
    have h := dualFactorSeq_succ_sub_star (G := G) hM_one traj.received hcons k
    dsimp only [Y]; rw [h]; abel
  have hdual_inner :
      ⟪traj.received (k + 1) - XStar, -(traj.dual (k + 1) - LambdaStar)⟫_ℝ =
        ⟪Y (k + 1) - YStar, P * (Y k - Y (k + 1))⟫_ℝ := by
    have hlam := dual_eq_signedLapSqrt_mul_dualFactorSeq halg hL (k + 1)
    have hdiff : -(traj.dual (k + 1) - LambdaStar) = signedLapSqrt G * (YStar - Y (k + 1)) := by
      rw [hlam, hLambdaStar, Matrix.mul_sub]; abel
    have hPy : P * (Y k - Y (k + 1)) = -(signedLapSqrt G * (traj.received (k + 1) - XStar)) := by
      have hneg : Y k - Y (k + 1) = -(Y (k + 1) - Y k) := by abel
      rw [hneg, Matrix.mul_neg, hY_step, ← Matrix.mul_assoc, hP_mul]
    rw [hdiff, frobenius_inner_mul_comm_of_isSymm (isSymm_signedLapSqrt G), hPy,
      inner_neg_right, ← inner_neg_left]
    congr 1; abel
  rw [hdual_inner, inner_sub_mul_sub_eq (isSymm_signlessLaplacian w k),
    inner_sub_mul_sub_eq hP_symm]
  ring

/-- Single-step Lyapunov descent inequality in the error-free case (`E^{k+1} = 0`):
`‖Y^k - Y^{k+1}‖_{P_k}^2 + ‖X^k - X^{k+1}‖_{L_+^k}^2 \le
(‖Y^k - Y^*‖_{P_k}^2 + ‖X^k - X^*‖_{L_+^k}^2) -
(‖Y^{k+1} - Y^*‖_{P_k}^2 + ‖X^{k+1} - X^*‖_{L_+^k}^2)`. -/
theorem error_free_block_energy_descent_ineq {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ByzantineModel V} {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    {w : DynamicEdgeWeights G} {M : ℕ → Matrix V V ℝ} {c : ℕ → ℝ} {traj : DWADMMTraj V n}
    (hbyz : IsValidByzantineTrajectory m traj) (halg : IsMatrixLevelDWADMM f w traj)
    (hL : IsLaplacianUpdateRule G w M) (hf : IsConvexSmoothLocalObj f)
    (hM_one : ∀ j : ℕ, M j *ᵥ (1 : V → ℝ) = c j • (1 : V → ℝ))
    {XStar LambdaStar YStar : Matrix V (Fin n) ℝ}
    (hcons : IsConsensual XStar) (hopt_eq : 0 = collectiveGrad f XStar + LambdaStar)
    (hLambdaStar : LambdaStar = signedLapSqrt G * YStar)
    {P : Matrix V V ℝ} (hP_symm : P.IsSymm) {k : ℕ}
    (hP_mul : P * (signedLapSqrt G * prevCumUpdate M k) = signedLapSqrt G)
    (herr_k : traj.error k = 0) (herr_kp1 : traj.error (k + 1) = 0) :
    matEnergy P (dualFactorSeq G M traj.received k - dualFactorSeq G M traj.received (k + 1)) +
        matEnergy (signlessLaplacian w k) (traj.primal k - traj.primal (k + 1)) ≤
      (matEnergy P (dualFactorSeq G M traj.received k - YStar) +
          matEnergy (signlessLaplacian w k) (traj.primal k - XStar)) -
        (matEnergy P (dualFactorSeq G M traj.received (k + 1) - YStar) +
          matEnergy (signlessLaplacian w k) (traj.primal (k + 1) - XStar)) := by
  have hbyz' := (isValidByzantineTrajectory_iff m traj).mp hbyz
  have hzk : traj.received k = traj.primal k := by rw [hbyz'.1 k, herr_k, add_zero]
  have hzkp1 : traj.received (k + 1) = traj.primal (k + 1) := by
    rw [hbyz'.1 (k + 1), herr_kp1, add_zero]
  have hconv := convexity_lyapunov_bound hbyz halg hf hopt_eq k
  rw [byzantineErrorTerm_eq_zero_of_error_eq_zero w traj XStar LambdaStar k herr_kp1,
    add_zero, block_energy_descent_step halg hL hM_one hcons hLambdaStar hP_symm hP_mul,
    hzk, hzkp1] at hconv
  linarith

end BlockLyapunovStep

/-! ### 3. Telescoping Partial Sums and Step-Difference Convergence -/

section StepDifferenceConvergence

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- Telescoping partial-sum bound for consecutive primal and dual step differences in the
error-free case when the block metric `(P_k, L_+^k)` is positive semidefinite and monotone
nonincreasing (`P_k - P_{k+1} \succeq 0` and `L_+^k - L_+^{k+1} \succeq 0`). -/
theorem sum_block_energy_step_diff_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ByzantineModel V} {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    {w : DynamicEdgeWeights G} {M : ℕ → Matrix V V ℝ} {c : ℕ → ℝ} {traj : DWADMMTraj V n}
    (hbyz : IsValidByzantineTrajectory m traj) (halg : IsMatrixLevelDWADMM f w traj)
    (hL : IsLaplacianUpdateRule G w M) (hf : IsConvexSmoothLocalObj f)
    (hM_one : ∀ j : ℕ, M j *ᵥ (1 : V → ℝ) = c j • (1 : V → ℝ))
    {XStar LambdaStar YStar : Matrix V (Fin n) ℝ}
    (hcons : IsConsensual XStar) (hopt_eq : 0 = collectiveGrad f XStar + LambdaStar)
    (hLambdaStar : LambdaStar = signedLapSqrt G * YStar)
    {P : ℕ → Matrix V V ℝ} (hP_symm : ∀ k, (P k).IsSymm)
    (hP_psd : ∀ k, (P k).PosSemidef)
    (hP_mul : ∀ k, P k * (signedLapSqrt G * prevCumUpdate M k) = signedLapSqrt G)
    (hP_mono : ∀ k, (P k - P (k + 1)).PosSemidef)
    (hL_mono : ∀ k, (signlessLaplacian w k - signlessLaplacian w (k + 1)).PosSemidef)
    (herr : ∀ k, traj.error k = 0) (K : ℕ) :
    ∑ k ∈ Finset.range K,
        (matEnergy (P k)
            (dualFactorSeq G M traj.received k - dualFactorSeq G M traj.received (k + 1)) +
          matEnergy (signlessLaplacian w k) (traj.primal k - traj.primal (k + 1))) ≤
      matEnergy (P 0) (dualFactorSeq G M traj.received 0 - YStar) +
        matEnergy (signlessLaplacian w 0) (traj.primal 0 - XStar) := by
  let Y := dualFactorSeq G M traj.received
  let Vlyap : ℕ → ℕ → ℝ := fun idx step ↦
    matEnergy (P idx) (Y step - YStar) +
      matEnergy (signlessLaplacian w idx) (traj.primal step - XStar)
  let stepDiff : ℕ → ℝ := fun k ↦
    matEnergy (P k) (Y k - Y (k + 1)) +
      matEnergy (signlessLaplacian w k) (traj.primal k - traj.primal (k + 1))
  have htel : ∀ k : ℕ, (∑ j ∈ Finset.range k, stepDiff j) + Vlyap k k ≤ Vlyap 0 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hdesc := error_free_block_energy_descent_ineq hbyz halg hL hf hM_one hcons
        hopt_eq hLambdaStar (hP_symm k) (hP_mul k) (herr k) (herr (k + 1))
      have hVmono : Vlyap (k + 1) (k + 1) ≤ Vlyap k (k + 1) :=
        add_le_add (matEnergy_le_of_sub_posSemidef (hP_mono k) (Y (k + 1) - YStar))
          (matEnergy_le_of_sub_posSemidef (hL_mono k) (traj.primal (k + 1) - XStar))
      dsimp only [stepDiff, Vlyap] at ih hdesc hVmono ⊢
      linarith
  have hV_nonneg : 0 ≤ Vlyap K K :=
    add_nonneg (matEnergy_nonneg (hP_psd K) _)
      (matEnergy_nonneg (posSemidef_signlessLaplacian w K) _)
  have hK := htel K
  dsimp only [stepDiff, Vlyap] at hK hV_nonneg
  linarith

/-- Convergence of consecutive dual-factor and primal step differences to zero in Frobenius norm
(`‖Y^k - Y^{k+1}‖_F → 0` and `‖X^k - X^{k+1}‖_F → 0`) under uniform spectral lower bounds
`P_k \succeq \alpha^{-1} I` (`\alpha^{-1} > 0`) and `L_+^k \succeq \beta I` (`\beta > 0`). -/
theorem tendsto_error_free_step_diff_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ByzantineModel V} {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    {w : DynamicEdgeWeights G} {M : ℕ → Matrix V V ℝ} {c : ℕ → ℝ} {traj : DWADMMTraj V n}
    (hbyz : IsValidByzantineTrajectory m traj) (halg : IsMatrixLevelDWADMM f w traj)
    (hL : IsLaplacianUpdateRule G w M) (hf : IsConvexSmoothLocalObj f)
    (hM_one : ∀ j : ℕ, M j *ᵥ (1 : V → ℝ) = c j • (1 : V → ℝ))
    {XStar LambdaStar YStar : Matrix V (Fin n) ℝ}
    (hcons : IsConsensual XStar) (hopt_eq : 0 = collectiveGrad f XStar + LambdaStar)
    (hLambdaStar : LambdaStar = signedLapSqrt G * YStar)
    {P : ℕ → Matrix V V ℝ} (hP_symm : ∀ k, (P k).IsSymm)
    (hP_psd : ∀ k, (P k).PosSemidef)
    (hP_mul : ∀ k, P k * (signedLapSqrt G * prevCumUpdate M k) = signedLapSqrt G)
    (hP_mono : ∀ k, (P k - P (k + 1)).PosSemidef)
    (hL_mono : ∀ k, (signlessLaplacian w k - signlessLaplacian w (k + 1)).PosSemidef)
    {alphaInv beta : ℝ} (halpha : 0 < alphaInv) (hbeta : 0 < beta)
    (hP_lb : ∀ k, (P k - alphaInv • (1 : Matrix V V ℝ)).PosSemidef)
    (hL_lb : ∀ k, (signlessLaplacian w k - beta • (1 : Matrix V V ℝ)).PosSemidef)
    (herr : ∀ k, traj.error k = 0) :
    Filter.Tendsto
        (fun k ↦ ‖dualFactorSeq G M traj.received k - dualFactorSeq G M traj.received (k + 1)‖)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ ‖traj.primal k - traj.primal (k + 1)‖) Filter.atTop (nhds 0) := by
  let Y := dualFactorSeq G M traj.received
  let stepDiff : ℕ → ℝ := fun k ↦
    matEnergy (P k) (Y k - Y (k + 1)) +
      matEnergy (signlessLaplacian w k) (traj.primal k - traj.primal (k + 1))
  have hstep_nonneg : ∀ k : ℕ, 0 ≤ stepDiff k := fun k ↦
    add_nonneg (matEnergy_nonneg (hP_psd k) _)
      (matEnergy_nonneg (posSemidef_signlessLaplacian w k) _)
  have hsummable : Summable stepDiff := summable_of_sum_range_le hstep_nonneg
    (sum_block_energy_step_diff_le hbyz halg hL hf hM_one hcons hopt_eq hLambdaStar
      hP_symm hP_psd hP_mul hP_mono hL_mono herr)
  have hstep_tendsto : Filter.Tendsto stepDiff Filter.atTop (nhds 0) :=
    hsummable.tendsto_atTop_zero
  have hY_energy_tendsto :
      Filter.Tendsto (fun k ↦ matEnergy (P k) (Y k - Y (k + 1))) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hstep_tendsto
      (fun k ↦ matEnergy_nonneg (hP_psd k) _) (fun k ↦ ?_)
    have hnn := matEnergy_nonneg (posSemidef_signlessLaplacian w k)
      (traj.primal k - traj.primal (k + 1))
    dsimp only [stepDiff]; linarith
  have hX_energy_tendsto :
      Filter.Tendsto
        (fun k ↦ matEnergy (signlessLaplacian w k) (traj.primal k - traj.primal (k + 1)))
        Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hstep_tendsto
      (fun k ↦ matEnergy_nonneg (posSemidef_signlessLaplacian w k) _) (fun k ↦ ?_)
    have hnn := matEnergy_nonneg (hP_psd k) (Y k - Y (k + 1))
    dsimp only [stepDiff]; linarith
  constructor
  · have hsq_tendsto : Filter.Tendsto (fun k ↦ ‖Y k - Y (k + 1)‖ ^ 2) Filter.atTop (nhds 0) := by
      have hscaled : Filter.Tendsto (fun k ↦ alphaInv * ‖Y k - Y (k + 1)‖ ^ 2)
          Filter.atTop (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hY_energy_tendsto
          (fun k ↦ mul_nonneg halpha.le (sq_nonneg _))
          (fun k ↦ smul_frobenius_norm_sq_le_matEnergy (hP_lb k) (Y k - Y (k + 1)))
      simpa [halpha.ne'] using hscaled.const_mul alphaInv⁻¹
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  · have hsq_tendsto :
        Filter.Tendsto (fun k ↦ ‖traj.primal k - traj.primal (k + 1)‖ ^ 2)
          Filter.atTop (nhds 0) := by
      have hscaled : Filter.Tendsto (fun k ↦ beta * ‖traj.primal k - traj.primal (k + 1)‖ ^ 2)
          Filter.atTop (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hX_energy_tendsto
          (fun k ↦ mul_nonneg hbeta.le (sq_nonneg _))
          (fun k ↦ smul_frobenius_norm_sq_le_matEnergy (hL_lb k)
            (traj.primal k - traj.primal (k + 1)))
      simpa [hbeta.ne'] using hscaled.const_mul beta⁻¹
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

end StepDifferenceConvergence

/-! ### 4. Error-Free Global Optimal Convergence (Theorem 1, `\label{thm:1}`) -/

section TheoremOneConvergence

variable {V : Type*} {n : ℕ}

/-- When the Byzantine set is empty (`⟨∅⟩`), Assumption 2 (`IsHonestSubgraphConnected G ⟨∅⟩`)
implies connectivity of the full graph `G`. -/
theorem connected_of_isHonestSubgraphConnected_empty {G : SimpleGraph V}
    (hconn : IsHonestSubgraphConnected G ⟨∅⟩) : G.Connected := by
  rw [isHonestSubgraphConnected_iff] at hconn
  have hmem : ∀ v : V, v ∈ (⟨∅⟩ : ByzantineModel V).honest := fun v ↦ by simp
  obtain ⟨⟨v₀, _⟩⟩ := hconn.nonempty
  let _ : Nonempty V := ⟨v₀⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  obtain ⟨p⟩ := hconn ⟨u, hmem u⟩ ⟨v, hmem v⟩
  exact ⟨p.map (SimpleGraph.Embedding.induce (⟨∅⟩ : ByzantineModel V).honest).toHom⟩

/-- The difference of two consensual matrices is consensual. -/
theorem isConsensual_sub {X Y : Matrix V (Fin n) ℝ}
    (hX : IsConsensual X) (hY : IsConsensual Y) : IsConsensual (X - Y) := by
  rw [isConsensual_def] at hX hY ⊢
  intro i j; ext r
  have hi := congrFun (congrArg WithLp.ofLp (hX i j)) r
  have hj := congrFun (congrArg WithLp.ofLp (hY i j)) r
  simp only [rowVec_ofLp_apply, Matrix.sub_apply] at hi hj ⊢
  linarith

/-- Continuity of the stacked gradient `collectiveGrad f` under Assumption 4 (`ContDiff ℝ 1`). -/
theorem continuous_collectiveGrad {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsConvexSmoothLocalObj f) : Continuous (collectiveGrad f) := by
  rw [isConvexSmoothLocalObj_iff] at hf
  change Continuous (fun X : Matrix V (Fin n) ℝ ↦ fun i r ↦ collectiveGrad f X i r)
  rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro r
  have hgrad_cont : Continuous (gradient (f i)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      ((hf i).2.continuous_fderiv one_ne_zero)
  have htoLp : Continuous (fun v : Fin n → ℝ ↦ (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))) :=
    continuous_induced_rng.mpr continuous_id
  have hofLp : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp) := continuous_induced_dom
  have hrow_eq : (fun X : Matrix V (Fin n) ℝ ↦ rowVec X i) =
      fun X : Matrix V (Fin n) ℝ ↦ WithLp.toLp 2 (fun s : Fin n ↦ X i s) := by ext X s; simp
  have hrow_cont : Continuous (fun X : Matrix V (Fin n) ℝ ↦ rowVec X i) := by
    rw [hrow_eq]; exact htoLp.comp (continuous_apply i)
  have hcomp : Continuous (fun X : Matrix V (Fin n) ℝ ↦ (gradient (f i) (rowVec X i)).ofLp r) :=
    (continuous_apply r).comp (hofLp.comp (hgrad_cont.comp hrow_cont))
  simpa only [collectiveGrad_apply] using hcomp

variable [Fintype V] [DecidableEq V]

/-- On a connected finite graph `G`, any matrix `X` satisfying `L_-^0 * X = 0` is consensual. -/
theorem isConsensual_of_lapMatrix_mul_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {X : Matrix V (Fin n) ℝ} (hLX : G.lapMatrix ℝ * X = 0) :
    IsConsensual X := by
  rw [isConsensual_def]; intro i j; ext r
  simp only [rowVec_ofLp_apply]
  let v : V → ℝ := fun u ↦ X u r
  have hv_lap : signedLaplacian (unitEdgeWeights G) 0 *ᵥ v = 0 := by
    rw [signedLaplacian_unitEdgeWeights]; ext u
    have h := congrFun (congrFun hLX u) r
    simp only [Matrix.mul_apply, Matrix.zero_apply] at h
    simpa only [Matrix.mulVec, dotProduct, v, Pi.zero_apply] using h
  have hq := dotProduct_signedLaplacian_mulVec (unitEdgeWeights G) 0 v
  rw [hv_lap, dotProduct_zero] at hq
  have hsum0 : ∑ a : V, ∑ b : V, (unitEdgeWeights G).weight 0 a b * (v a - v b) ^ 2 = 0 := by
    linarith
  have hadj_eq : ∀ a b : V, G.Adj a b → v a = v b := by
    intro a b hab
    have hnonneg : ∀ x y : V, 0 ≤ (unitEdgeWeights G).weight 0 x y * (v x - v y) ^ 2 :=
      fun x y ↦ mul_nonneg ((unitEdgeWeights G).nonneg 0 x y) (sq_nonneg _)
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      Finset.sum_nonneg fun y _ ↦ hnonneg x y).mp hsum0 a (Finset.mem_univ a)
    have hab0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hnonneg a y).mp
      ha0 b (Finset.mem_univ b)
    have hw_eq : (2 : ℝ) * (unitEdgeWeights G).weight 0 a b =
        signlessLaplacian (unitEdgeWeights G) 0 a b -
          signedLaplacian (unitEdgeWeights G) 0 a b := by
      rw [signlessLaplacian_def, signedLaplacian_def, Matrix.add_apply, Matrix.sub_apply,
        weightedAdjMatrix_apply]; ring
    rw [signlessLaplacian_unitEdgeWeights, signedLaplacian_unitEdgeWeights] at hw_eq
    have hne : a ≠ b := G.ne_of_adj hab
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hne, hab] at hw_eq
    have hw1 : (unitEdgeWeights G).weight 0 a b = 1 := by linarith
    rw [hw1, one_mul, sq_eq_zero_iff, sub_eq_zero] at hab0; exact hab0
  obtain ⟨p⟩ := hconn i j
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih => exact (hadj_eq a b hab).trans ih

/-- Sufficient first-order KKT optimality condition (`\eqref{eq:l3}`): any consensual matrix
`\hat{X}` admitting `\hat{Y}` with `\nabla f(\hat{X}) + N \hat{Y} = 0` is a global consensual
minimizer (`IsOptimalConsensual f \hat{X}`). -/
theorem isOptimalConsensual_of_first_order_opt {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsConvexSmoothLocalObj f)
    {XHat YHat : Matrix V (Fin n) ℝ} (hcons : IsConsensual XHat)
    (hkkt : collectiveGrad f XHat + signedLapSqrt G * YHat = 0) :
    IsOptimalConsensual f XHat := by
  rw [isConvexSmoothLocalObj_iff] at hf; rw [isOptimalConsensual_iff]
  refine ⟨hcons, fun X hX_cons ↦ ?_⟩
  have hdiff : ∀ i : V, DifferentiableAt ℝ (f i) (rowVec XHat i) := fun i ↦
    ((hf i).2.differentiable one_ne_zero).differentiableAt
  have hsub_ge : ⟪collectiveGrad f XHat, X - XHat⟫_ℝ ≤
      collectiveObj f X - collectiveObj f XHat := by
    rw [collectiveObj_def, collectiveObj_def, ← Finset.sum_sub_distrib,
      Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hconv_i : ⟪gradient (f i) (rowVec XHat i), rowVec X i - rowVec XHat i⟫_ℝ ≤
        f i (rowVec X i) - f i (rowVec XHat i) := by
      let x₀ := rowVec XHat i; let x₁ := rowVec X i
      let φ : ℝ → ℝ := fun t ↦ f i (x₀ + t • (x₁ - x₀))
      have hφ_deriv : HasDerivAt φ ⟪gradient (f i) x₀, x₁ - x₀⟫_ℝ 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • (x₁ - x₀)) (x₁ - x₀) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x₁ - x₀)).const_add x₀
        have hf_at : HasFDerivAt (f i)
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient (f i) x₀))
            (x₀ + (0 : ℝ) • (x₁ - x₀)) := by
          simpa only [zero_smul, add_zero, x₀] using (hdiff i).hasGradientAt.hasFDerivAt
        simpa only [Function.comp_def, φ, InnerProductSpace.toDual_apply_apply,
          real_inner_comm] using hf_at.comp_hasDerivAt 0 hline
      have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (φ t - φ 0))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ⟪gradient (f i) x₀, x₁ - x₀⟫_ℝ) := by
        simpa only [zero_add] using
          hφ_deriv.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun t ht ↦ ne_of_gt ht)
      have hle_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t⁻¹ • (φ t - φ 0) ≤ f i x₁ - f i x₀ := by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
        have hconv_pt := (hf i).1.2 (Set.mem_univ x₀) (Set.mem_univ x₁)
          (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
        have hpt : (1 - t) • x₀ + t • x₁ = x₀ + t • (x₁ - x₀) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [hpt] at hconv_pt; simp only [φ, zero_smul, add_zero, smul_eq_mul] at hconv_pt ⊢
        have hdiff_le : f i (x₀ + t • (x₁ - x₀)) - f i x₀ ≤ t * (f i x₁ - f i x₀) := by linarith
        calc t⁻¹ * (f i (x₀ + t • (x₁ - x₀)) - f i x₀)
            ≤ t⁻¹ * (t * (f i x₁ - f i x₀)) :=
              mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr ht.1.le)
          _ = f i x₁ - f i x₀ := by rw [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul]
      exact le_of_tendsto hslope hle_ev
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply,
      rowVec_ofLp_apply] at hconv_i
    simp only [collectiveGrad_apply, Matrix.sub_apply]
    simpa only [mul_comm] using hconv_i
  have horth : ⟪collectiveGrad f XHat, X - XHat⟫_ℝ = 0 := by
    rw [eq_neg_of_add_eq_zero_left hkkt, inner_neg_left,
      frobenius_inner_mul_left_of_isSymm (isSymm_signedLapSqrt G),
      signedLapSqrt_mul_eq_zero_of_isConsensual G (isConsensual_sub hX_cons hcons),
      inner_zero_right, neg_zero]
  linarith [hsub_ge, horth]

private theorem tendsto_sum_finset {ι : Type*} (s : Finset ι) {g : ι → ℕ → ℝ} {L : ι → ℝ}
    (hg : ∀ l ∈ s, Filter.Tendsto (g l) Filter.atTop (nhds (L l))) :
    Filter.Tendsto (fun k ↦ ∑ l ∈ s, g l k) Filter.atTop (nhds (∑ l ∈ s, L l)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun l hl ↦ hg l (Finset.mem_insert_of_mem hl))

/-- Entrywise convergence of products of convergent matrix sequences. -/
theorem tendsto_matrix_mul {α β γ : Type*} [Fintype β]
    {A : ℕ → Matrix α β ℝ} {B : ℕ → Matrix β γ ℝ} {ALim : Matrix α β ℝ} {BLim : Matrix β γ ℝ}
    (hA : Filter.Tendsto A Filter.atTop (nhds ALim))
    (hB : Filter.Tendsto B Filter.atTop (nhds BLim)) :
    Filter.Tendsto (fun k ↦ A k * B k) Filter.atTop (nhds (ALim * BLim)) := by
  change Filter.Tendsto (fun k i r ↦ (A k * B k) i r) Filter.atTop
    (nhds (fun i r ↦ (ALim * BLim) i r))
  rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro r
  simp only [Matrix.mul_apply]
  refine tendsto_sum_finset Finset.univ fun l _ ↦ ?_
  exact ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hA) i)) l).mul
    ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hB) l)) r)

/-- **Theorem 1 (`\label{thm:1}`, Error-Free Convergence to Global Optimal Consensus)**:
Under Assumptions 1–4 (`IsNonBipartiteGraph G`, `IsHonestSubgraphConnected G ⟨∅⟩`,
`HasBoundedOptimalSolution f`, `IsConvexSmoothLocalObj f`), in the error-free case
(`∀ k, traj.error k = 0`) with a monotone positive-definite block metric `(P^k, L_+^k)`
(`α⁻¹ I ≼ P^k`, `β I ≼ L_+^k`, `α⁻¹, β > 0`), the consecutive primal and dual step differences
converge to zero (`‖Y^k - Y^{k+1}‖ → 0` and `‖X^k - X^{k+1}‖ → 0`), and every convergent limit
triple `(\hat{X}, \hat{Y}, \hat{M})` (`\hat{M} \succ 0`, `\hat{M} N = N \hat{M}`) yields a global
consensual optimal solution (`IsOptimalConsensual f \hat{X}`). -/
theorem error_free_convergence_to_optimal {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {w : DynamicEdgeWeights G}
    {M : ℕ → Matrix V V ℝ} {c : ℕ → ℝ} {traj : DWADMMTraj V n}
    (hnb : IsNonBipartiteGraph G) (hconn : IsHonestSubgraphConnected G ⟨∅⟩)
    (hopt_exist : HasBoundedOptimalSolution f) (hf : IsConvexSmoothLocalObj f)
    (herr : ∀ k, traj.error k = 0)
    (hbyz : IsValidByzantineTrajectory ⟨∅⟩ traj) (halg : IsMatrixLevelDWADMM f w traj)
    (hL : IsLaplacianUpdateRule G w M)
    (hM_one : ∀ j : ℕ, M j *ᵥ (1 : V → ℝ) = c j • (1 : V → ℝ))
    {P : ℕ → Matrix V V ℝ} (hPsymm : ∀ k : ℕ, (P k).IsSymm)
    (hP_inv : ∀ k : ℕ, P k * (signedLapSqrt G * prevCumUpdate M k) = signedLapSqrt G)
    (hP_mono : ∀ k : ℕ, (P k - P (k + 1)).PosSemidef)
    (hLplus_mono : ∀ k : ℕ, (signlessLaplacian w k - signlessLaplacian w (k + 1)).PosSemidef)
    {alphaInv : ℝ} (halpha : 0 < alphaInv)
    (hP_lower : ∀ k : ℕ, (P k - alphaInv • (1 : Matrix V V ℝ)).PosSemidef)
    {beta : ℝ} (hbeta : 0 < beta)
    (hLplus_lower : ∀ k : ℕ, (signlessLaplacian w k - beta • (1 : Matrix V V ℝ)).PosSemidef) :
    (Filter.Tendsto
        (fun k ↦ ‖dualFactorSeq G M traj.received k - dualFactorSeq G M traj.received (k + 1)‖)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ ‖traj.primal k - traj.primal (k + 1)‖)
        Filter.atTop (nhds 0)) ∧
    (G.signlessLapMatrix ℝ).PosDef ∧
    ∀ {XHat YHat : Matrix V (Fin n) ℝ} {MHat : Matrix V V ℝ},
      Filter.Tendsto traj.primal Filter.atTop (nhds XHat) →
      Filter.Tendsto (dualFactorSeq G M traj.received) Filter.atTop (nhds YHat) →
      Filter.Tendsto (prevCumUpdate M) Filter.atTop (nhds MHat) →
      MHat.PosDef →
      MHat * signedLapSqrt G = signedLapSqrt G * MHat →
      IsOptimalConsensual f XHat ∧
        ∀ XStar : Matrix V (Fin n) ℝ, IsOptimalConsensual f XStar →
          collectiveObj f XHat = collectiveObj f XStar := by
  have hG_conn : G.Connected := connected_of_isHonestSubgraphConnected_empty hconn
  have hLplus0_pos : (G.signlessLapMatrix ℝ).PosDef :=
    posDef_signlessLapMatrix_of_connected_nonBipartite hG_conn hnb
  obtain ⟨XStar₀, hXStar₀⟩ := (hasBoundedOptimalSolution_iff f).mp hopt_exist
  obtain ⟨YStar₀, _, hopt_eq₀, _, _⟩ :=
    exists_dualFactorStar_first_order_opt hG_conn hf hXStar₀
  have hPpsd : ∀ k : ℕ, (P k).PosSemidef := fun k ↦ by
    rw [show P k = (P k - alphaInv • (1 : Matrix V V ℝ)) + alphaInv • (1 : Matrix V V ℝ) by abel]
    exact (hP_lower k).add (Matrix.PosSemidef.one.smul halpha.le)
  have hstep_tendsto := tendsto_error_free_step_diff_zero hbyz halg hL hf hM_one
    ((isOptimalConsensual_iff f XStar₀).mp hXStar₀).1 hopt_eq₀ rfl
    hPsymm hPpsd hP_inv hP_mono hLplus_mono halpha hbeta hP_lower hLplus_lower herr
  refine ⟨hstep_tendsto, hLplus0_pos, ?_⟩
  intro XHat YHat MHat hX_lim hY_lim hM_lim hMHat_pos hMHat_comm
  have hbyz' := (isValidByzantineTrajectory_iff ⟨∅⟩ traj).mp hbyz
  have halg' := (isMatrixLevelDWADMM_iff f w traj).mp halg
  have hL' := (isLaplacianUpdateRule_iff G w M).mp hL
  have hZ_eq : traj.received = traj.primal := funext fun k ↦ by rw [hbyz'.1 k, herr k, add_zero]
  have hX_succ : Filter.Tendsto (fun k ↦ traj.primal (k + 1)) Filter.atTop (nhds XHat) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hX_lim
  have hY_succ : Filter.Tendsto (fun k ↦ dualFactorSeq G M traj.received (k + 1))
      Filter.atTop (nhds YHat) := (Filter.tendsto_add_atTop_iff_nat 1).mpr hY_lim
  have hNMX_lim : Filter.Tendsto
      (fun k ↦ signedLapSqrt G * prevCumUpdate M k * traj.received (k + 1))
      Filter.atTop (nhds (signedLapSqrt G * MHat * XHat)) := by
    rw [hZ_eq]
    exact tendsto_matrix_mul
      (tendsto_matrix_mul (tendsto_const_nhds (x := signedLapSqrt G)) hM_lim) hX_succ
  have hY_rhs_eq : (fun k ↦ dualFactorSeq G M traj.received (k + 1)) =
      (fun k ↦ dualFactorSeq G M traj.received k +
        signedLapSqrt G * prevCumUpdate M k * traj.received (k + 1)) :=
    funext fun k ↦ dualFactorSeq_succ G M traj.received k
  rw [hY_rhs_eq] at hY_succ
  have hY_stat : YHat = YHat + signedLapSqrt G * MHat * XHat :=
    tendsto_nhds_unique hY_succ (hY_lim.add hNMX_lim)
  have hNMX_zero : signedLapSqrt G * MHat * XHat = 0 := by
    have h := congrArg (fun A ↦ A - YHat) hY_stat
    simp only [sub_self, add_sub_cancel_left] at h; exact h.symm
  have hMNX_zero : MHat * (signedLapSqrt G * XHat) = 0 := by
    calc MHat * (signedLapSqrt G * XHat)
        = (MHat * signedLapSqrt G) * XHat := (Matrix.mul_assoc _ _ _).symm
      _ = (signedLapSqrt G * MHat) * XHat := by rw [hMHat_comm]
      _ = 0 := hNMX_zero
  have hNX_zero : signedLapSqrt G * XHat = 0 := by
    obtain ⟨Minv, hMinv⟩ := hMHat_pos.isUnit.exists_left_inv
    calc signedLapSqrt G * XHat = (Minv * MHat) * (signedLapSqrt G * XHat) := by
          rw [hMinv, Matrix.one_mul]
      _ = Minv * (MHat * (signedLapSqrt G * XHat)) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hMNX_zero, Matrix.mul_zero]
  have hLX_zero : G.lapMatrix ℝ * XHat = 0 := by
    rw [← signedLapSqrt_mul_self G, Matrix.mul_assoc, hNX_zero, Matrix.mul_zero]
  have hXHat_cons : IsConsensual XHat := isConsensual_of_lapMatrix_mul_eq_zero hG_conn hLX_zero
  have hprimal_eq : ∀ k : ℕ,
      collectiveGrad f (traj.primal (k + 1)) +
        signedLapSqrt G * dualFactorSeq G M traj.received k +
        (G.lapMatrix ℝ * prevCumUpdate M k) * traj.primal (k + 1) +
        (G.signlessLapMatrix ℝ * prevCumUpdate M k) *
          (traj.primal (k + 1) - traj.primal k) = 0 := by
    intro k
    have hx := halg'.2.1 k
    have h2D : (2 : ℝ) • weightedDegMatrix w k = signedLaplacian w k + signlessLaplacian w k :=
      (signedLaplacian_add_signlessLaplacian w k).symm
    rw [← Matrix.smul_mul, h2D, Matrix.add_mul, hZ_eq,
      dual_eq_signedLapSqrt_mul_dualFactorSeq halg hL k, hL'.1 k, hL'.2 k] at hx
    have hsub := congrArg
      (fun A ↦ A - (G.signlessLapMatrix ℝ * prevCumUpdate M k) * traj.primal k) hx
    simp only [sub_self] at hsub; rw [← hsub, Matrix.mul_sub]; abel
  have htotal_lim :=
    (((((continuous_collectiveGrad hf).tendsto XHat).comp hX_succ).add
      (tendsto_matrix_mul (tendsto_const_nhds (x := signedLapSqrt G)) hY_lim)).add
      (tendsto_matrix_mul
        (tendsto_matrix_mul (tendsto_const_nhds (x := G.lapMatrix ℝ)) hM_lim) hX_succ)).add
      (tendsto_matrix_mul
        (tendsto_matrix_mul (tendsto_const_nhds (x := G.signlessLapMatrix ℝ)) hM_lim)
        (hX_succ.sub hX_lim))
  have htotal_zero : Filter.Tendsto
      (fun k ↦ collectiveGrad f (traj.primal (k + 1)) +
        signedLapSqrt G * dualFactorSeq G M traj.received k +
        (G.lapMatrix ℝ * prevCumUpdate M k) * traj.primal (k + 1) +
        (G.signlessLapMatrix ℝ * prevCumUpdate M k) *
          (traj.primal (k + 1) - traj.primal k))
      Filter.atTop (nhds 0) := by simp only [hprimal_eq]; exact tendsto_const_nhds
  have hkkt_raw := tendsto_nhds_unique htotal_lim htotal_zero
  have hLMX_zero : (G.lapMatrix ℝ * MHat) * XHat = 0 := by
    rw [← signedLapSqrt_mul_self G, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (signedLapSqrt G) MHat XHat, hNMX_zero, Matrix.mul_zero]
  have hLplus_zero : (G.signlessLapMatrix ℝ * MHat) * (XHat - XHat) = 0 := by
    rw [sub_self, Matrix.mul_zero]
  rw [hLMX_zero, hLplus_zero, add_zero, add_zero] at hkkt_raw
  have hopt_hat : IsOptimalConsensual f XHat :=
    isOptimalConsensual_of_first_order_opt hf hXHat_cons hkkt_raw
  have hval_eq : ∀ XStar : Matrix V (Fin n) ℝ, IsOptimalConsensual f XStar →
      collectiveObj f XHat = collectiveObj f XStar := by
    intro XStar hXStar
    exact le_antisymm (((isOptimalConsensual_iff f XHat).mp hopt_hat).2 XStar
        ((isOptimalConsensual_iff f XStar).mp hXStar).1)
      (((isOptimalConsensual_iff f XStar).mp hXStar).2 XHat hXHat_cons)
  exact ⟨hopt_hat, hval_eq⟩

/-- Joint intended-domain non-vacuity of Theorem 1 (`error_free_convergence_to_optimal`):
on the non-bipartite triangle graph `K_3` (`Fin 3`) with quadratic local objectives
`f_i(x) = ‖y_i - x‖_2^2` (`y = (0, 3, 6)`), unit dynamic weights `w = unitEdgeWeights K_3`,
and `M^k = P^k = I_3`, all hypotheses of `error_free_convergence_to_optimal` are jointly
inhabited by a genuine DW-ADMM trajectory and yield the nontrivial optimal consensus
`X^* = (3, 3, 3)^T`. -/
theorem error_free_convergence_nonvacuous_on_K3 :
    let G : SimpleGraph (Fin 3) := ⊤
    let y : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ WithLp.toLp 2 fun _ ↦ (3 * (i : ℝ))
    let f : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i x ↦ ‖y i - x‖ ^ 2
    let w : DynamicEdgeWeights G := unitEdgeWeights G
    let M : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
    let P : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
    ∃ traj : DWADMMTraj (Fin 3) 1,
      IsNonBipartiteGraph G ∧
      IsHonestSubgraphConnected G ⟨∅⟩ ∧
      HasBoundedOptimalSolution f ∧
      IsConvexSmoothLocalObj f ∧
      (∀ k, traj.error k = 0) ∧
      IsValidByzantineTrajectory ⟨∅⟩ traj ∧
      IsMatrixLevelDWADMM f w traj ∧
      IsLaplacianUpdateRule G w M ∧
      (∀ j : ℕ, M j *ᵥ (1 : Fin 3 → ℝ) = (1 : ℝ) • (1 : Fin 3 → ℝ)) ∧
      (∀ k : ℕ, (P k).IsSymm) ∧
      (∀ k : ℕ, P k * (signedLapSqrt G * prevCumUpdate M k) = signedLapSqrt G) ∧
      (∀ k : ℕ, (P k - P (k + 1)).PosSemidef) ∧
      (∀ k : ℕ, (signlessLaplacian w k - signlessLaplacian w (k + 1)).PosSemidef) ∧
      (∀ k : ℕ, (P k - (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef) ∧
      (∀ k : ℕ, (signlessLaplacian w k - (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef) ∧
      IsOptimalConsensual f (matrixOfRows fun _ ↦ WithLp.toLp 2 fun _ ↦ 3) := by
  intro G y f w M P
  let YMat : Matrix (Fin 3) (Fin 1) ℝ := matrixOfRows y
  let state : ℕ → Matrix (Fin 3) (Fin 1) ℝ × Matrix (Fin 3) (Fin 1) ℝ :=
    Nat.rec (0, 0) fun _ prev ↦
      let Xnext := (1 / 6 : ℝ) • ((2 : ℝ) • YMat - prev.2 + G.signlessLapMatrix ℝ * prev.1)
      (Xnext, prev.2 + G.lapMatrix ℝ * Xnext)
  let traj : DWADMMTraj (Fin 3) 1 :=
    { primal := fun k ↦ (state k).1
      received := fun k ↦ (state k).1
      error := fun _ ↦ 0
      dual := fun k ↦ (state k).2 }
  have hf : IsConvexSmoothLocalObj f := by
    rw [isConvexSmoothLocalObj_iff]
    intro i
    refine ⟨⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩, ?_⟩
    · have haff : y i - (a • u + b • v) = a • (y i - u) + b • (y i - v) := by
        calc y i - (a • u + b • v) = (a + b) • y i - (a • u + b • v) := by rw [hab, one_smul]
          _ = a • (y i - u) + b • (y i - v) := by rw [add_smul, smul_sub, smul_sub]; abel
      have hnorm : ‖a • (y i - u) + b • (y i - v)‖ ≤ a * ‖y i - u‖ + b * ‖y i - v‖ := by
        simpa only [smul_eq_mul] using
          (convexOn_norm convex_univ).2 (Set.mem_univ (y i - u)) (Set.mem_univ (y i - v))
            ha hb hab
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have hid : (a + b) * (a * ‖y i - u‖ ^ 2 + b * ‖y i - v‖ ^ 2) -
          (a * ‖y i - u‖ + b * ‖y i - v‖) ^ 2 = a * b * (‖y i - u‖ - ‖y i - v‖) ^ 2 := by ring
      rw [hab, one_mul] at hid
      have hnn : 0 ≤ a * b * (‖y i - u‖ - ‖y i - v‖) ^ 2 := by positivity
      simp only [f, smul_eq_mul]; rw [haff]; linarith
    · exact (contDiff_norm_sq (𝕜 := ℝ)).comp (contDiff_const.sub contDiff_id)
  have hgrad_f : ∀ (X : Matrix (Fin 3) (Fin 1) ℝ),
      collectiveGrad f X = (2 : ℝ) • (X - YMat) := by
    intro X
    ext i r
    have hgrad_i : HasGradientAt (f i) ((2 : ℝ) • (rowVec X i - y i)) (rowVec X i) := by
      have hid : f i = fun x ↦ ‖x - y i‖ ^ 2 :=
        funext fun x ↦ by simp only [f, norm_sub_rev]
      rw [hid, hasGradientAt_iff_hasFDerivAt]
      have h1 := ((hasFDerivAt_id (rowVec X i)).sub_const (y i)).norm_sq
      exact h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
    have h := congrFun (congrArg WithLp.ofLp hgrad_i.gradient) r
    fin_cases r; fin_cases i <;>
      simp [collectiveGrad_apply, YMat, y, rowVec_ofLp_apply] at h ⊢ <;> linarith
  have hopt_witness : IsOptimalConsensual f (matrixOfRows fun _ ↦ WithLp.toLp 2 fun _ ↦ 3) := by
    rw [isOptimalConsensual_iff, isConsensual_def]
    refine ⟨fun i j ↦ by simp, fun X hcons ↦ ?_⟩
    have hcons' := (isConsensual_def X).mp hcons
    have h01 : X 1 0 = X 0 0 := by
      have h := congrFun (congrArg WithLp.ofLp (hcons' 1 0)) 0
      simpa only [rowVec_ofLp_apply] using h
    have h02 : X 2 0 = X 0 0 := by
      have h := congrFun (congrArg WithLp.ofLp (hcons' 2 0)) 0
      simpa only [rowVec_ofLp_apply] using h
    simp only [collectiveObj_def, f, Fin.sum_univ_three, PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, rowVec_matrixOfRows, rowVec_ofLp_apply,
      WithLp.ofLp_sub, Pi.sub_apply, y, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    nlinarith [sq_nonneg (X 0 0 - 3), h01, h02]
  have hcum_one : ∀ k : ℕ, prevCumUpdate M k = 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih => simp [prevCumUpdate_succ, ih, M]
  have h2D_eq : ∀ k : ℕ,
      (2 : ℝ) • weightedDegMatrix w k = G.lapMatrix ℝ + G.signlessLapMatrix ℝ := by
    intro k
    rw [← signedLaplacian_add_signlessLaplacian w k, signedLaplacian_unitEdgeWeights,
      signlessLaplacian_unitEdgeWeights]
  refine ⟨traj, ?_, ?_, (hasBoundedOptimalSolution_iff f).mpr ⟨_, hopt_witness⟩, hf, fun _ ↦ rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hopt_witness⟩
  · rw [isNonBipartiteGraph_iff]; rintro ⟨c⟩
    have h01 : c 0 ≠ c 1 := c.valid (by simp [G])
    have h02 : c 0 ≠ c 2 := c.valid (by simp [G])
    have h12 : c 1 ≠ c 2 := c.valid (by simp [G])
    omega
  · rw [isHonestSubgraphConnected_iff]
    refine { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨0, by simp⟩⟩ }
    by_cases hab : a = b
    · subst hab; exact SimpleGraph.Reachable.refl a
    · exact (show (G.induce (⟨∅⟩ : ByzantineModel (Fin 3)).honest).Adj a b from
        fun h ↦ hab (Subtype.ext h)).reachable
  · rw [isValidByzantineTrajectory_iff]
    exact ⟨fun _ ↦ (add_zero _).symm, fun _ i _ ↦ by ext r; simp [traj]⟩
  · rw [isMatrixLevelDWADMM_iff]
    refine ⟨rfl, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [hgrad_f, ← Matrix.smul_mul, h2D_eq, signlessLaplacian_unitEdgeWeights]
      ext i r; fin_cases r; fin_cases i <;>
        simp [traj, state, G, SimpleGraph.signlessLapMatrix_def, SimpleGraph.lapMatrix,
          SimpleGraph.adjMatrix, SimpleGraph.degMatrix] <;> ring
    · rw [signedLaplacian_unitEdgeWeights]
  · rw [isLaplacianUpdateRule_iff]
    exact ⟨fun k ↦ by rw [signedLaplacian_unitEdgeWeights, hcum_one, Matrix.mul_one],
      fun k ↦ by rw [signlessLaplacian_unitEdgeWeights, hcum_one, Matrix.mul_one]⟩
  · intro _; simp [M]
  · intro _; exact Matrix.isSymm_one
  · intro k; rw [hcum_one, Matrix.mul_one, Matrix.one_mul]
  · intro _; rw [sub_self]; exact Matrix.PosSemidef.zero
  · intro k
    rw [signlessLaplacian_unitEdgeWeights, signlessLaplacian_unitEdgeWeights, sub_self]
    exact Matrix.PosSemidef.zero
  · intro _; rw [one_smul, sub_self]; exact Matrix.PosSemidef.zero
  · intro k
    rw [signlessLaplacian_unitEdgeWeights, SimpleGraph.signlessLapMatrix_def, one_smul]
    refine ⟨(G.isHermitian_signlessLapMatrix ℝ).sub Matrix.isHermitian_one, fun x ↦ ?_⟩
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three,
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Fin.sum_univ_three, Matrix.sub_apply,
      SimpleGraph.adjMatrix, SimpleGraph.degMatrix, Matrix.one_apply, G, star_trivial]
    norm_num
    nlinarith [sq_nonneg (x 0 + x 1 + x 2)]

end TheoremOneConvergence

end Papers.arxiv_2508_11572
