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

public import Papers.arxiv_2508_11572.Convergence
public import Papers.arxiv_2508_11572.SupportingLemmas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Byzantine Resilience and Honest-Node Convergence for DW-ADMM

This module formalizes the Byzantine isolation analysis and Theorem 2 (boundedness of cumulative
step energy and convergence of consecutive honest-node iterates under Byzantine threat) from
Section V-B of Vijay, Pant, Cho, and Hwang, "A Dynamically Weighted ADMM Framework for Byzantine
Resilience" (`arXiv:2508.11572v1`).

## Main declarations

- **Byzantine isolation & perturbation vanishing**: `IsByzantineIsolatedAt`,
  `isByzantineIsolatedAt_iff`, `weightedDeg_eq_zero_of_isByzantineIsolatedAt`,
  `weightedDegMatrix_byzantine_row_eq_zero`, `signlessLaplacian_byzantine_row_eq_zero`,
  `signedLaplacian_byzantine_row_eq_zero`, `byzantinePerturbationTerm`,
  `byzantinePerturbationTerm_def`, `byzantinePerturbationTerm_eq_zero_of_isolated`.
- **Theorem 2 (`\label{thm:2}`, Boundedness & Honest-Node Convergence)**:
  `byzantine_step_convexity_ineq`, `byzantine_lyapunov_step_ineq`, `honestSubgraph`,
  `honestObj`, `honestRows`, `honestWeightsFrom`, `honestDualFactorSeq`,
  `honest_subgraph_dwadmm_from_isolation`, `byzantine_honest_sum_energy_step_diff_le`,
  `byzantine_honest_step_diff_tendsto_zero`.

## Source correspondence

Corresponds to `sections/5_boundedness_result.tex`, Theorem 2
(`\label{thm:2}`, `\eqref{eq:convexity_result}`).
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2508_11572

/-! ### 1. Byzantine Isolation and Vanishing of the Perturbation Term -/

section ByzantineIsolation

variable {V : Type*} {n : ℕ}

/-- Isolation of Byzantine nodes `ℬ` at iteration `k`: all edge weights incident to any node
in `m.byzantine` vanish (`a^k_{ij} = 0` whenever `i ∈ ℬ` or `j ∈ ℬ`). -/
def IsByzantineIsolatedAt (m : ByzantineModel V) {G : SimpleGraph V}
    (w : DynamicEdgeWeights G) (k : ℕ) : Prop :=
  ∀ i j : V, (i ∈ m.byzantine ∨ j ∈ m.byzantine) → w.weight k i j = 0

/-- Definitional expansion of `IsByzantineIsolatedAt`. -/
theorem isByzantineIsolatedAt_iff (m : ByzantineModel V) {G : SimpleGraph V}
    (w : DynamicEdgeWeights G) (k : ℕ) :
    IsByzantineIsolatedAt m w k ↔
      ∀ i j : V, (i ∈ m.byzantine ∨ j ∈ m.byzantine) → w.weight k i j = 0 :=
  Iff.rfl

variable [Fintype V]

/-- Under `IsByzantineIsolatedAt m w k`, every Byzantine node has zero weighted degree. -/
theorem weightedDeg_eq_zero_of_isByzantineIsolatedAt {m : ByzantineModel V} {G : SimpleGraph V}
    {w : DynamicEdgeWeights G} {k : ℕ} (hiso : IsByzantineIsolatedAt m w k)
    {i : V} (hi : i ∈ m.byzantine) :
    weightedDeg w k i = 0 := by
  rw [weightedDeg_def]
  exact Finset.sum_eq_zero fun j _ ↦ hiso i j (Or.inl hi)

variable [DecidableEq V]

/-- Under `IsByzantineIsolatedAt m w k`, row `i` of `D^k * W` vanishes for `i ∈ ℬ`. -/
theorem weightedDegMatrix_byzantine_row_eq_zero {m : ByzantineModel V} {G : SimpleGraph V}
    {w : DynamicEdgeWeights G} {k : ℕ} (hiso : IsByzantineIsolatedAt m w k)
    {i : V} (hi : i ∈ m.byzantine) (W : Matrix V (Fin n) ℝ) :
    (weightedDegMatrix w k * W) i = 0 := by
  ext r
  simp only [Matrix.mul_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    rw [weightedDegMatrix_apply_eq, weightedDeg_eq_zero_of_isByzantineIsolatedAt hiso hi,
      zero_mul]
  · rw [weightedDegMatrix_apply_ne w k hij, zero_mul]

/-- Under `IsByzantineIsolatedAt m w k`, row `i` of `L_+^k * W` vanishes for `i ∈ ℬ`. -/
theorem signlessLaplacian_byzantine_row_eq_zero {m : ByzantineModel V} {G : SimpleGraph V}
    {w : DynamicEdgeWeights G} {k : ℕ} (hiso : IsByzantineIsolatedAt m w k)
    {i : V} (hi : i ∈ m.byzantine) (W : Matrix V (Fin n) ℝ) :
    (signlessLaplacian w k * W) i = 0 := by
  ext r
  simp only [signlessLaplacian_def, Matrix.add_apply, Matrix.mul_apply, weightedAdjMatrix_apply,
    Pi.zero_apply, add_mul, Finset.sum_add_distrib]
  have hd := congrFun (weightedDegMatrix_byzantine_row_eq_zero hiso hi W) r
  simp only [Matrix.mul_apply, Pi.zero_apply] at hd
  have ha : ∑ j : V, w.weight k i j * W j r = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hiso i j (Or.inl hi), zero_mul]
  linarith

/-- Under `IsByzantineIsolatedAt m w k`, row `i` of `L_-^k * W` vanishes for `i ∈ ℬ`. -/
theorem signedLaplacian_byzantine_row_eq_zero {m : ByzantineModel V} {G : SimpleGraph V}
    {w : DynamicEdgeWeights G} {k : ℕ} (hiso : IsByzantineIsolatedAt m w k)
    {i : V} (hi : i ∈ m.byzantine) (W : Matrix V (Fin n) ℝ) :
    (signedLaplacian w k * W) i = 0 := by
  ext r
  simp only [signedLaplacian_def, Matrix.sub_apply, Matrix.mul_apply, weightedAdjMatrix_apply,
    Pi.zero_apply, sub_mul, Finset.sum_sub_distrib]
  have hd := congrFun (weightedDegMatrix_byzantine_row_eq_zero hiso hi W) r
  simp only [Matrix.mul_apply, Pi.zero_apply] at hd
  have ha : ∑ j : V, w.weight k i j * W j r = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hiso i j (Or.inl hi), zero_mul]
  linarith

/-- Byzantine perturbation inner-product term `\mathcal{E}^{k+1}` (`\eqref{eq:convexity_result}`):
`⟪E^{k+1}, L_+^k (Z^{k+1} - Z^k) + (Λ^{k+1} - Λ^*) + 2 D^k (X^{k+1} - X^*)⟫_ℝ`. -/
noncomputable def byzantinePerturbationTerm {G : SimpleGraph V}
    (w : DynamicEdgeWeights G) (traj : DWADMMTraj V n)
    (XStar LambdaStar : Matrix V (Fin n) ℝ) (k : ℕ) : ℝ :=
  ⟪traj.error (k + 1),
    signlessLaplacian w k * (traj.received (k + 1) - traj.received k) +
      (traj.dual (k + 1) - LambdaStar) +
      (2 : ℝ) • (weightedDegMatrix w k * (traj.primal (k + 1) - XStar))⟫_ℝ

/-- Definitional expansion of `byzantinePerturbationTerm`. -/
theorem byzantinePerturbationTerm_def {G : SimpleGraph V}
    (w : DynamicEdgeWeights G) (traj : DWADMMTraj V n)
    (XStar LambdaStar : Matrix V (Fin n) ℝ) (k : ℕ) :
    byzantinePerturbationTerm w traj XStar LambdaStar k =
      ⟪traj.error (k + 1),
        signlessLaplacian w k * (traj.received (k + 1) - traj.received k) +
          (traj.dual (k + 1) - LambdaStar) +
          (2 : ℝ) • (weightedDegMatrix w k * (traj.primal (k + 1) - XStar))⟫_ℝ := by
  unfold byzantinePerturbationTerm; rfl

/-- Once Byzantine nodes are isolated at iteration `k`, their dual rows remain invariant
(`\lambda_i^{k+1} = \lambda_i^k = \lambda_i^*`). -/
theorem dual_byzantine_row_succ_eq_of_isolated {G : SimpleGraph V}
    {m : ByzantineModel V} {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    {w : DynamicEdgeWeights G} {traj : DWADMMTraj V n}
    (halg : IsMatrixLevelDWADMM f w traj) {k : ℕ} (hiso : IsByzantineIsolatedAt m w k)
    {LambdaStar : Matrix V (Fin n) ℝ}
    (hdual : ∀ i ∈ m.byzantine, rowVec (traj.dual k) i = rowVec LambdaStar i)
    {i : V} (hi : i ∈ m.byzantine) :
    rowVec (traj.dual (k + 1)) i = rowVec LambdaStar i := by
  have hlam := (isMatrixLevelDWADMM_iff f w traj).mp halg |>.2.2 k
  have hLrow := signedLaplacian_byzantine_row_eq_zero hiso hi (traj.received (k + 1))
  ext r
  have h1 := congrFun (congrFun hlam i) r
  have h2 := congrFun hLrow r
  have h3 := congrFun (congrArg WithLp.ofLp (hdual i hi)) r
  simp only [Matrix.add_apply, Pi.zero_apply, rowVec_ofLp_apply] at h1 h2 h3 ⊢
  linarith

/-- Inductively, if Byzantine nodes are isolated for all `k ≥ k'`, their dual rows equal those of
`LambdaStar` at every `k ≥ k'`. -/
theorem dual_byzantine_row_eq_of_isolated_ge {G : SimpleGraph V}
    {m : ByzantineModel V} {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    {w : DynamicEdgeWeights G} {traj : DWADMMTraj V n}
    (halg : IsMatrixLevelDWADMM f w traj) {k' : ℕ}
    (hiso : ∀ k ≥ k', IsByzantineIsolatedAt m w k)
    {LambdaStar : Matrix V (Fin n) ℝ}
    (hdual : ∀ i ∈ m.byzantine, rowVec (traj.dual k') i = rowVec LambdaStar i)
    {k : ℕ} (hk : k' ≤ k) {i : V} (hi : i ∈ m.byzantine) :
    rowVec (traj.dual k) i = rowVec LambdaStar i := by
  have hall : ∀ k ≥ k', ∀ i ∈ m.byzantine, rowVec (traj.dual k) i = rowVec LambdaStar i := by
    intro m_k hm_k
    induction m_k, hm_k using Nat.le_induction with
    | base => exact hdual
    | succ m_k hm_k ih =>
      exact fun j hj ↦ dual_byzantine_row_succ_eq_of_isolated halg (hiso m_k hm_k) ih hj
  exact hall k hk i hi

/-- When Byzantine nodes are isolated at iteration `k`, the perturbation inner product
`\mathcal{E}^{k+1}` vanishes identically (`\mathcal{E}^{k+1} = 0`). -/
theorem byzantinePerturbationTerm_eq_zero_of_isolated {G : SimpleGraph V}
    {m : ByzantineModel V} {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    {w : DynamicEdgeWeights G} {traj : DWADMMTraj V n}
    (hbyz : IsValidByzantineTrajectory m traj) (halg : IsMatrixLevelDWADMM f w traj)
    {k : ℕ} (hiso : IsByzantineIsolatedAt m w k)
    {XStar LambdaStar : Matrix V (Fin n) ℝ}
    (hdual : ∀ i ∈ m.byzantine, rowVec (traj.dual k) i = rowVec LambdaStar i) :
    byzantinePerturbationTerm w traj XStar LambdaStar k = 0 := by
  rw [byzantinePerturbationTerm_def, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hi : i ∈ m.byzantine
  · have hLplus := congrFun (signlessLaplacian_byzantine_row_eq_zero hiso hi
      (traj.received (k + 1) - traj.received k)) r
    have hD := congrFun (weightedDegMatrix_byzantine_row_eq_zero hiso hi
      (traj.primal (k + 1) - XStar)) r
    have hlam := congrFun (congrArg WithLp.ofLp
      (dual_byzantine_row_succ_eq_of_isolated halg hiso hdual hi)) r
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.zero_apply, rowVec_ofLp_apply] at hLplus hD hlam ⊢
    have hzero : (signlessLaplacian w k * (traj.received (k + 1) - traj.received k)) i r +
        (traj.dual (k + 1) i r - LambdaStar i r) +
        2 * (weightedDegMatrix w k * (traj.primal (k + 1) - XStar)) i r = 0 := by linarith
    rw [hzero, mul_zero]
  · have herr := congrFun (congrArg WithLp.ofLp
      ((isValidByzantineTrajectory_iff m traj).mp hbyz |>.2 (k + 1) i hi)) r
    simp only [rowVec_ofLp_apply, WithLp.ofLp_zero, Pi.zero_apply] at herr
    rw [herr, zero_mul]

end ByzantineIsolation

/-! ### 2. Theorem 2: Boundedness & Honest-Node Convergence under Byzantine Threat -/

section TheoremTwo

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- Single-step convexity inequality `\eqref{eq:convexity_result}` with Byzantine perturbation:
`0 ≤ ⟪Z^{k+1} - X^*, L_+^k(Z^k - Z^{k+1})⟫_ℝ + ⟪Z^{k+1} - X^*, -(Λ^{k+1} - Λ^*)⟫_ℝ + ℰ^{k+1}`. -/
theorem byzantine_step_convexity_ineq {G : SimpleGraph V}
    {m : ByzantineModel V} {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsConvexSmoothLocalObj f)
    {w : DynamicEdgeWeights G} {traj : DWADMMTraj V n}
    (hbyz : IsValidByzantineTrajectory m traj) (halg : IsMatrixLevelDWADMM f w traj)
    {XStar LambdaStar : Matrix V (Fin n) ℝ}
    (hopt_eq : 0 = collectiveGrad f XStar + LambdaStar) (k : ℕ) :
    0 ≤ ⟪traj.received (k + 1) - XStar,
          signlessLaplacian w k * (traj.received k - traj.received (k + 1))⟫_ℝ +
        ⟪traj.received (k + 1) - XStar, -(traj.dual (k + 1) - LambdaStar)⟫_ℝ +
        byzantinePerturbationTerm w traj XStar LambdaStar k := by
  have hmon := collectiveGrad_monotone hf (traj.primal (k + 1)) XStar
  have hgrad := dwadmm_shifted_grad_eq hbyz halg hopt_eq k
  have hz : traj.received (k + 1) = traj.primal (k + 1) + traj.error (k + 1) :=
    (isValidByzantineTrajectory_iff m traj).mp hbyz |>.1 (k + 1)
  have hx_eq : traj.primal (k + 1) - XStar =
      (traj.received (k + 1) - XStar) - traj.error (k + 1) := by rw [hz]; abel
  have hg_eq : collectiveGrad f (traj.primal (k + 1)) - collectiveGrad f XStar =
      -(traj.dual (k + 1) - LambdaStar) +
        signlessLaplacian w k * (traj.received k - traj.received (k + 1)) +
        (2 : ℝ) • (weightedDegMatrix w k * traj.error (k + 1)) := by rw [hgrad]; abel
  have hinner_two : ∀ A B : Matrix V (Fin n) ℝ, ⟪A, (2 : ℝ) • B⟫_ℝ = 2 * ⟪A, B⟫_ℝ := fun A B ↦ by
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  have hD_adj : ⟪traj.received (k + 1) - XStar,
        (2 : ℝ) • (weightedDegMatrix w k * traj.error (k + 1))⟫_ℝ -
      ⟪traj.error (k + 1), (2 : ℝ) • (weightedDegMatrix w k * traj.error (k + 1))⟫_ℝ =
      ⟪traj.error (k + 1),
        (2 : ℝ) • (weightedDegMatrix w k * (traj.primal (k + 1) - XStar))⟫_ℝ := by
    rw [hx_eq, hinner_two, hinner_two, hinner_two, ← mul_sub, ← inner_sub_left,
      frobenius_inner_mul_comm_of_isSymm (isSymm_weightedDegMatrix w k)]
  have hL_neg : -⟪traj.error (k + 1),
        signlessLaplacian w k * (traj.received k - traj.received (k + 1))⟫_ℝ =
      ⟪traj.error (k + 1),
        signlessLaplacian w k * (traj.received (k + 1) - traj.received k)⟫_ℝ := by
    have hsub : -(traj.received k - traj.received (k + 1)) =
        traj.received (k + 1) - traj.received k := by abel
    rw [← inner_neg_right, ← Matrix.mul_neg, hsub]
  rw [hx_eq, hg_eq, inner_sub_left, inner_add_right, inner_add_right, inner_add_right,
    inner_add_right, inner_neg_right, inner_neg_right] at hmon
  rw [byzantinePerturbationTerm_def, inner_add_right, inner_add_right, inner_neg_right]
  linarith

/-- Single-step Lyapunov descent inequality for DW-ADMM under Byzantine perturbations. -/
theorem byzantine_lyapunov_step_ineq {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ByzantineModel V} {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsConvexSmoothLocalObj f)
    {w : DynamicEdgeWeights G} {M : ℕ → Matrix V V ℝ} {c : ℕ → ℝ}
    {traj : DWADMMTraj V n}
    (hbyz : IsValidByzantineTrajectory m traj) (halg : IsMatrixLevelDWADMM f w traj)
    (hL : IsLaplacianUpdateRule G w M)
    (hM_one : ∀ j : ℕ, M j *ᵥ (1 : V → ℝ) = c j • (1 : V → ℝ))
    {XStar YStar : Matrix V (Fin n) ℝ} (hcons : IsConsensual XStar)
    (hopt_eq : 0 = collectiveGrad f XStar + signedLapSqrt G * YStar)
    {P : ℕ → Matrix V V ℝ} (hPsymm : ∀ k : ℕ, (P k).IsSymm)
    (hP_inv : ∀ k : ℕ, P k * (signedLapSqrt G * prevCumUpdate M k) = signedLapSqrt G)
    (hP_mono : ∀ k : ℕ, (P k - P (k + 1)).PosSemidef)
    (hLplus_mono : ∀ k : ℕ, (signlessLaplacian w k - signlessLaplacian w (k + 1)).PosSemidef)
    (k : ℕ) :
    matEnergy (P k) (dualFactorSeq G M traj.received k - dualFactorSeq G M traj.received (k + 1)) +
      matEnergy (signlessLaplacian w k) (traj.received k - traj.received (k + 1)) ≤
    (matEnergy (P k) (dualFactorSeq G M traj.received k - YStar) +
      matEnergy (signlessLaplacian w k) (traj.received k - XStar)) -
    (matEnergy (P (k + 1)) (dualFactorSeq G M traj.received (k + 1) - YStar) +
      matEnergy (signlessLaplacian w (k + 1)) (traj.received (k + 1) - XStar)) +
    2 * byzantinePerturbationTerm w traj XStar (signedLapSqrt G * YStar) k := by
  have hconv := byzantine_step_convexity_ineq hf hbyz halg hopt_eq k
  have hdual_eq : traj.dual (k + 1) - signedLapSqrt G * YStar =
      signedLapSqrt G * (dualFactorSeq G M traj.received (k + 1) - YStar) := by
    rw [dual_eq_signedLapSqrt_mul_dualFactorSeq halg hL (k + 1), Matrix.mul_sub]
  have hY_step : (signedLapSqrt G * prevCumUpdate M k) * (traj.received (k + 1) - XStar) =
      dualFactorSeq G M traj.received (k + 1) - dualFactorSeq G M traj.received k := by
    rw [dualFactorSeq_succ_sub_star hM_one traj.received hcons k]; abel
  have hdual_inner : ⟪traj.received (k + 1) - XStar,
      -(traj.dual (k + 1) - signedLapSqrt G * YStar)⟫_ℝ =
      ⟪dualFactorSeq G M traj.received (k + 1) - YStar,
        P k * (dualFactorSeq G M traj.received k - dualFactorSeq G M traj.received (k + 1))⟫_ℝ := by
    rw [hdual_eq, ← Matrix.mul_neg,
      ← frobenius_inner_mul_left_of_isSymm (isSymm_signedLapSqrt G),
      ← hP_inv k, Matrix.mul_assoc, hY_step,
      frobenius_inner_mul_left_of_isSymm (hPsymm k), real_inner_comm]
    have h1 : -(dualFactorSeq G M traj.received (k + 1) - dualFactorSeq G M traj.received k) =
        dualFactorSeq G M traj.received k - dualFactorSeq G M traj.received (k + 1) := by abel
    rw [frobenius_inner_mul_left_of_isSymm (hPsymm k), inner_neg_left, ← inner_neg_right,
      ← Matrix.mul_neg, h1]
  have hcosY := inner_sub_mul_sub_eq (hPsymm k)
    (dualFactorSeq G M traj.received (k + 1)) (dualFactorSeq G M traj.received k) YStar
  have hcosZ := inner_sub_mul_sub_eq (isSymm_signlessLaplacian w k)
    (traj.received (k + 1)) (traj.received k) XStar
  have hmonoY := matEnergy_le_of_sub_posSemidef (hP_mono k)
    (dualFactorSeq G M traj.received (k + 1) - YStar)
  have hmonoZ := matEnergy_le_of_sub_posSemidef (hLplus_mono k) (traj.received (k + 1) - XStar)
  rw [hdual_inner, hcosY, hcosZ] at hconv
  linarith

/-! ### 2. Honest-Subgraph Decoupling and Theorem 2 -/

section HonestHelpers

variable {V : Type*} {n : ℕ}

/-- Induced honest subgraph `ℋ = G[𝒱 \ ℬ]` on the non-Byzantine nodes `m.honest`. -/
abbrev honestSubgraph (G : SimpleGraph V) (m : ByzantineModel V) : SimpleGraph m.honest :=
  G.induce m.honest

/-- Restriction of local objective functions `f` to the honest nodes `m.honest`. -/
def honestObj (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (m : ByzantineModel V) :
    m.honest → EuclideanSpace ℝ (Fin n) → ℝ :=
  fun i x ↦ f i.1 x

/-- Definitional expansion of `honestObj`. -/
theorem honestObj_def (f : V → EuclideanSpace ℝ (Fin n) → ℝ) (m : ByzantineModel V)
    (i : m.honest) (x : EuclideanSpace ℝ (Fin n)) :
    honestObj f m i x = f i.1 x := by
  unfold honestObj; rfl

/-- Restriction of a node-indexed matrix `X ∈ ℝ^{V × n}` to the honest rows `m.honest`. -/
def honestRows (m : ByzantineModel V) (X : Matrix V (Fin n) ℝ) : Matrix m.honest (Fin n) ℝ :=
  Matrix.of fun i r ↦ X i.1 r

/-- Entry access for `honestRows`. -/
@[simp, grind =]
theorem honestRows_apply (m : ByzantineModel V) (X : Matrix V (Fin n) ℝ)
    (i : m.honest) (r : Fin n) :
    honestRows m X i r = X i.1 r := by
  unfold honestRows; rfl

/-- Row vector access for `honestRows`. -/
@[simp]
theorem rowVec_honestRows (m : ByzantineModel V) (X : Matrix V (Fin n) ℝ) (i : m.honest) :
    rowVec (honestRows m X) i = rowVec X i.1 := by
  ext r; simp only [rowVec_ofLp_apply, honestRows_apply]

/-- Restriction of dynamic edge weights `w` to the honest subgraph `honestSubgraph G m`, shifted
by isolation time `k'` (`t ↦ k' + t`). -/
def honestWeightsFrom {G : SimpleGraph V} (m : ByzantineModel V)
    (w : DynamicEdgeWeights G) (k' : ℕ) : DynamicEdgeWeights (honestSubgraph G m) where
  weight t i j := w.weight (k' + t) i.1 j.1
  nonneg t i j := w.nonneg (k' + t) i.1 j.1
  diag_zero t i := w.diag_zero (k' + t) i.1
  support_adj t i j hij := w.support_adj (k' + t) i.1 j.1 hij
  symm t i j := w.symm (k' + t) i.1 j.1

/-- Weight accessor for `honestWeightsFrom`. -/
@[simp]
theorem honestWeightsFrom_weight {G : SimpleGraph V} (m : ByzantineModel V)
    (w : DynamicEdgeWeights G) (k' t : ℕ) (i j : m.honest) :
    (honestWeightsFrom m w k').weight t i j = w.weight (k' + t) i.1 j.1 := by
  unfold honestWeightsFrom; rfl

/-- Assumption 4 (`IsConvexSmoothLocalObj`) restricts to the honest nodes `m.honest`. -/
theorem isConvexSmoothLocalObj_honestObj {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsConvexSmoothLocalObj f) (m : ByzantineModel V) :
    IsConvexSmoothLocalObj (honestObj f m) := by
  rw [isConvexSmoothLocalObj_iff] at hf ⊢
  intro i; exact hf i.1

end HonestHelpers

/-- Honest-subgraph auxiliary dual factor sequence `Y_ℋ^t ∈ ℝ^{m.honest × n}` starting at
`Y_ℋ^0 = Y0` (where `Λ_ℋ^{k'} = N_ℋ Y0`) and evolving by
`Y_ℋ^{t+1} = Y_ℋ^t + N_ℋ M_{0,ℋ}^{t-1} X_ℋ^{t+1}`. -/
noncomputable def honestDualFactorSeq {G : SimpleGraph V} [DecidableRel G.Adj]
    (m : ByzantineModel V) (M_H : ℕ → Matrix m.honest m.honest ℝ)
    (Y0 : Matrix m.honest (Fin n) ℝ) (X_H : ℕ → Matrix m.honest (Fin n) ℝ) :
    ℕ → Matrix m.honest (Fin n) ℝ
  | 0 => Y0
  | t + 1 =>
    honestDualFactorSeq (G := G) m M_H Y0 X_H t +
      signedLapSqrt (honestSubgraph G m) * prevCumUpdate M_H t * X_H (t + 1)

/-- Base case `Y_ℋ^0 = Y0` for `honestDualFactorSeq`. -/
@[simp]
theorem honestDualFactorSeq_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (m : ByzantineModel V) (M_H : ℕ → Matrix m.honest m.honest ℝ)
    (Y0 : Matrix m.honest (Fin n) ℝ) (X_H : ℕ → Matrix m.honest (Fin n) ℝ) :
    honestDualFactorSeq (G := G) m M_H Y0 X_H 0 = Y0 := by
  unfold honestDualFactorSeq; rfl

/-- Recursive step `Y_ℋ^{t+1} = Y_ℋ^t + N_ℋ M_{0,ℋ}^{t-1} X_ℋ^{t+1}` for
`honestDualFactorSeq`. -/
@[simp]
theorem honestDualFactorSeq_succ {G : SimpleGraph V} [DecidableRel G.Adj]
    (m : ByzantineModel V) (M_H : ℕ → Matrix m.honest m.honest ℝ)
    (Y0 : Matrix m.honest (Fin n) ℝ) (X_H : ℕ → Matrix m.honest (Fin n) ℝ) (t : ℕ) :
    honestDualFactorSeq (G := G) m M_H Y0 X_H (t + 1) =
      honestDualFactorSeq (G := G) m M_H Y0 X_H t +
        signedLapSqrt (honestSubgraph G m) * prevCumUpdate M_H t * X_H (t + 1) := by
  conv_lhs => unfold honestDualFactorSeq

/-- Once Byzantine nodes `ℬ` are isolated from iteration `k'` onward (`∀ k ≥ k',
IsByzantineIsolatedAt m w k`), the honest rows `X_ℋ^t = X^{k'+t}_{m.honest}` and
`Λ_ℋ^t = Λ^{k'+t}_{m.honest}` satisfy the exact error-free DW-ADMM matrix equations on the
induced honest subgraph `ℋ = G[𝒱 \ ℬ]`. -/
theorem honest_subgraph_dwadmm_from_isolation {G : SimpleGraph V}
    {m : ByzantineModel V} {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    {w : DynamicEdgeWeights G} {traj : DWADMMTraj V n}
    (hbyz : IsValidByzantineTrajectory m traj) (halg : IsMatrixLevelDWADMM f w traj)
    {k' : ℕ} (hiso : ∀ k ≥ k', IsByzantineIsolatedAt m w k) :
    let w_H := honestWeightsFrom m w k'
    let X_H : ℕ → Matrix m.honest (Fin n) ℝ := fun t ↦ honestRows m (traj.primal (k' + t))
    let Λ_H : ℕ → Matrix m.honest (Fin n) ℝ := fun t ↦ honestRows m (traj.dual (k' + t))
    (∀ t : ℕ,
      collectiveGrad (honestObj f m) (X_H (t + 1)) + Λ_H t +
          (2 : ℝ) • (weightedDegMatrix w_H t * X_H (t + 1)) =
        signlessLaplacian w_H t * X_H t) ∧
    (∀ t : ℕ,
      Λ_H (t + 1) = Λ_H t + signedLaplacian w_H t * X_H (t + 1)) := by
  intro w_H X_H Λ_H
  have hnode := (isNodeLevelDWADMM_iff f w traj).mp
    ((isNodeLevelDWADMM_iff_isMatrixLevelDWADMM f w traj).mpr halg)
  have hbyz' := (isValidByzantineTrajectory_iff m traj).mp hbyz
  have hdeg_eq : ∀ (t : ℕ) (i : m.honest),
      weightedDeg w (k' + t) i.1 = weightedDeg w_H t i := by
    intro t i
    rw [weightedDeg_def, weightedDeg_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : V ↦ j ∉ m.byzantine)]
    have hbyz_zero : ∑ j ∈ Finset.filter (fun j : V ↦ ¬ j ∉ m.byzantine) Finset.univ,
        w.weight (k' + t) i.1 j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjB : j ∈ m.byzantine := not_not.mp (Finset.mem_filter.mp hj).2
      exact hiso (k' + t) (Nat.le_add_right k' t) i.1 j (Or.inr hjB)
    rw [hbyz_zero, add_zero, Finset.sum_subtype
      (Finset.filter (fun j : V ↦ j ∉ m.byzantine) Finset.univ)
      (p := (· ∈ m.honest))
      (fun j ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        ByzantineModel.mem_honest_iff])]
    rfl
  have hz_self : ∀ (s : ℕ) (i : m.honest),
      rowVec (traj.received (k' + s)) i.1 = rowVec (X_H s) i := by
    intro s i; ext r
    have h1 := congrFun (congrFun (hbyz'.1 (k' + s)) i.1) r
    have h2 := congrFun (congrArg WithLp.ofLp (hbyz'.2 (k' + s) i.1 i.2)) r
    simp only [Matrix.add_apply, rowVec_ofLp_apply, WithLp.ofLp_zero, Pi.zero_apply] at h1 h2 ⊢
    dsimp only [X_H]
    rw [honestRows_apply]
    linarith
  have hsum_z_step : ∀ (t s : ℕ) (i : m.honest),
      ∑ j : V, w.weight (k' + t) i.1 j • rowVec (traj.received (k' + s)) j =
        ∑ j : m.honest, w_H.weight t i j • rowVec (X_H s) j := by
    intro t s i
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : V ↦ j ∉ m.byzantine)]
    have hbyz_zero : ∑ j ∈ Finset.filter (fun j : V ↦ ¬ j ∉ m.byzantine) Finset.univ,
        w.weight (k' + t) i.1 j • rowVec (traj.received (k' + s)) j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjB : j ∈ m.byzantine := not_not.mp (Finset.mem_filter.mp hj).2
      rw [hiso (k' + t) (Nat.le_add_right k' t) i.1 j (Or.inr hjB), zero_smul]
    rw [hbyz_zero, add_zero, Finset.sum_subtype
      (Finset.filter (fun j : V ↦ j ∉ m.byzantine) Finset.univ)
      (p := (· ∈ m.honest))
      (fun j ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        ByzantineModel.mem_honest_iff])]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hz_self s j]; rfl
  have hdeg_sum : ∀ (t : ℕ) (g : m.honest → ℝ) (i : m.honest),
      ∑ x, weightedDegMatrix w_H t i x * g x = weightedDeg w_H t i * g i := by
    intro t g i
    rw [Finset.sum_eq_single i
      (fun j _ hj ↦ by rw [weightedDegMatrix_apply_ne _ _ hj.symm, zero_mul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), weightedDegMatrix_apply_eq]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · ext i r
    have hx := hnode.2.1 (k' + t) i.1
    rw [show k' + t + 1 = k' + (t + 1) by omega, hdeg_eq t i, hz_self t i,
      hsum_z_step t t i] at hx
    have hrow := congrFun (congrArg WithLp.ofLp hx) r
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply, rowVec_ofLp_apply, honestRows_apply,
      X_H] at hrow
    have hgrad_hon : gradient (honestObj f m i) (rowVec (traj.primal (k' + (t + 1))) i.1) =
        gradient (f i.1) (rowVec (traj.primal (k' + (t + 1))) i.1) := rfl
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, collectiveGrad_apply,
      signlessLaplacian_def, Matrix.mul_apply, add_mul, Finset.sum_add_distrib,
      weightedAdjMatrix_apply, rowVec_honestRows, honestRows_apply, X_H, Λ_H, hdeg_sum]
    rw [hgrad_hon]
    linarith
  · ext i r
    have hlam := hnode.2.2 (k' + t) i.1
    rw [show k' + t + 1 = k' + (t + 1) by omega, hdeg_eq t i, hz_self (t + 1) i,
      hsum_z_step t (t + 1) i] at hlam
    have hrow := congrFun (congrArg WithLp.ofLp hlam) r
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_sum,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      rowVec_ofLp_apply, honestRows_apply, X_H] at hrow
    simp only [signedLaplacian_def, Matrix.add_apply, Matrix.sub_mul, Matrix.sub_apply,
      Matrix.mul_apply, weightedAdjMatrix_apply, honestRows_apply, X_H, Λ_H, hdeg_sum]
    linarith

/-- Representation `Λ_ℋ^t = N_ℋ Y_ℋ^t` of the honest dual matrix for all `t ≥ 0` once
`Λ_ℋ^0 = N_ℋ Y0`. -/
theorem honestDual_eq_signedLapSqrt_mul {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ByzantineModel V} {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    {w : DynamicEdgeWeights G} {traj : DWADMMTraj V n}
    (hbyz : IsValidByzantineTrajectory m traj) (halg : IsMatrixLevelDWADMM f w traj)
    {k' : ℕ} (hiso : ∀ k ≥ k', IsByzantineIsolatedAt m w k)
    {M_H : ℕ → Matrix m.honest m.honest ℝ}
    (hL_H : IsLaplacianUpdateRule (honestSubgraph G m) (honestWeightsFrom m w k') M_H)
    {Y0 : Matrix m.honest (Fin n) ℝ}
    (hdual_init : honestRows m (traj.dual k') = signedLapSqrt (honestSubgraph G m) * Y0)
    (t : ℕ) :
    honestRows m (traj.dual (k' + t)) =
      signedLapSqrt (honestSubgraph G m) *
        honestDualFactorSeq (G := G) m M_H Y0
          (fun s ↦ honestRows m (traj.primal (k' + s))) t := by
  have hlam := (honest_subgraph_dwadmm_from_isolation hbyz halg hiso).2
  dsimp only at hlam
  have hL' := (isLaplacianUpdateRule_iff _ _ M_H).mp hL_H
  induction t with
  | zero => simpa only [Nat.add_zero, honestDualFactorSeq_zero] using hdual_init
  | succ t ih =>
    rw [hlam t, ih, honestDualFactorSeq_succ, Matrix.mul_add, hL'.1 t,
      ← signedLapSqrt_mul_self (honestSubgraph G m)]
    simp only [Matrix.mul_assoc]

/-- Shifted dual factor recursion `Y_ℋ^{t+1} = Y_ℋ^t + N_ℋ M_{0,ℋ}^{t-1} (X_ℋ^{t+1} - X^*_ℋ)`
on the honest subgraph whenever `M_H^j *ᵥ 1 = c_j • 1`. -/
theorem honestDualFactorSeq_succ_sub_star {G : SimpleGraph V} [DecidableRel G.Adj]
    (m : ByzantineModel V) {M_H : ℕ → Matrix m.honest m.honest ℝ} {c : ℕ → ℝ}
    (hM_one : ∀ j : ℕ, M_H j *ᵥ (1 : m.honest → ℝ) = c j • (1 : m.honest → ℝ))
    (Y0 : Matrix m.honest (Fin n) ℝ) (X_H : ℕ → Matrix m.honest (Fin n) ℝ)
    {XStar_H : Matrix m.honest (Fin n) ℝ} (hcons : IsConsensual XStar_H) (t : ℕ) :
    honestDualFactorSeq (G := G) m M_H Y0 X_H (t + 1) =
      honestDualFactorSeq (G := G) m M_H Y0 X_H t +
        signedLapSqrt (honestSubgraph G m) * prevCumUpdate M_H t * (X_H (t + 1) - XStar_H) := by
  have hstep := dualFactorSeq_succ_sub_star (G := honestSubgraph G m) hM_one X_H hcons t
  have hdiff : dualFactorSeq (honestSubgraph G m) M_H X_H (t + 1) -
      dualFactorSeq (honestSubgraph G m) M_H X_H t =
      signedLapSqrt (honestSubgraph G m) * prevCumUpdate M_H t * (X_H (t + 1) - XStar_H) := by
    rw [hstep]; abel
  have hdiff0 : dualFactorSeq (honestSubgraph G m) M_H X_H (t + 1) -
      dualFactorSeq (honestSubgraph G m) M_H X_H t =
      signedLapSqrt (honestSubgraph G m) * prevCumUpdate M_H t * X_H (t + 1) := by
    rw [dualFactorSeq_succ]; abel
  rw [honestDualFactorSeq_succ, ← hdiff0, hdiff]

/-- Theorem 2 (`\label{thm:2}`, finite-horizon honest-subgraph energy bound): once Byzantine
nodes `ℬ` are isolated from iteration `k'` onward, the cumulative honest-subgraph block step
energy over `T` subsequent steps is bounded by the honest-subgraph Lyapunov energy at `k'`. -/
theorem byzantine_honest_sum_energy_step_diff_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ByzantineModel V} {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsConvexSmoothLocalObj f)
    {w : DynamicEdgeWeights G} {traj : DWADMMTraj V n}
    (hbyz : IsValidByzantineTrajectory m traj) (halg : IsMatrixLevelDWADMM f w traj)
    {k' : ℕ} (hiso : ∀ k ≥ k', IsByzantineIsolatedAt m w k)
    {M_H : ℕ → Matrix m.honest m.honest ℝ} {c : ℕ → ℝ}
    (hL_H : IsLaplacianUpdateRule (honestSubgraph G m) (honestWeightsFrom m w k') M_H)
    (hM_one : ∀ j : ℕ, M_H j *ᵥ (1 : m.honest → ℝ) = c j • (1 : m.honest → ℝ))
    {Y0 : Matrix m.honest (Fin n) ℝ}
    (hdual_init : honestRows m (traj.dual k') = signedLapSqrt (honestSubgraph G m) * Y0)
    {XStar_H YStar_H : Matrix m.honest (Fin n) ℝ} (hcons : IsConsensual XStar_H)
    (hopt_eq : 0 = collectiveGrad (honestObj f m) XStar_H +
      signedLapSqrt (honestSubgraph G m) * YStar_H)
    {P_H : ℕ → Matrix m.honest m.honest ℝ}
    (hPsymm : ∀ t : ℕ, (P_H t).IsSymm) (hPpsd : ∀ t : ℕ, (P_H t).PosSemidef)
    (hP_inv : ∀ t : ℕ,
      P_H t * (signedLapSqrt (honestSubgraph G m) * prevCumUpdate M_H t) =
        signedLapSqrt (honestSubgraph G m))
    (hP_mono : ∀ t : ℕ, (P_H t - P_H (t + 1)).PosSemidef)
    (hLplus_mono : ∀ t : ℕ,
      (signlessLaplacian (honestWeightsFrom m w k') t -
        signlessLaplacian (honestWeightsFrom m w k') (t + 1)).PosSemidef)
    (T : ℕ) :
    let w_H := honestWeightsFrom m w k'
    let X_H : ℕ → Matrix m.honest (Fin n) ℝ := fun t ↦ honestRows m (traj.primal (k' + t))
    let Y_H := honestDualFactorSeq (G := G) m M_H Y0 X_H
    ∑ t ∈ Finset.range T,
      (matEnergy (P_H t) (Y_H t - Y_H (t + 1)) +
        matEnergy (signlessLaplacian w_H t) (X_H t - X_H (t + 1))) ≤
    matEnergy (P_H 0) (Y0 - YStar_H) +
      matEnergy (signlessLaplacian w_H 0) (X_H 0 - XStar_H) := by
  intro w_H X_H Y_H
  have hdwadmm := honest_subgraph_dwadmm_from_isolation hbyz halg hiso
  have hf_H := isConvexSmoothLocalObj_honestObj hf m
  have hstep_ineq : ∀ t : ℕ,
      matEnergy (P_H t) (Y_H t - Y_H (t + 1)) +
        matEnergy (signlessLaplacian w_H t) (X_H t - X_H (t + 1)) ≤
      (matEnergy (P_H t) (Y_H t - YStar_H) +
        matEnergy (signlessLaplacian w_H t) (X_H t - XStar_H)) -
      (matEnergy (P_H (t + 1)) (Y_H (t + 1) - YStar_H) +
        matEnergy (signlessLaplacian w_H (t + 1)) (X_H (t + 1) - XStar_H)) := by
    intro t
    have hmon := collectiveGrad_monotone hf_H (X_H (t + 1)) XStar_H
    have hx := hdwadmm.1 t
    have hlam := hdwadmm.2 t
    dsimp only at hx hlam
    have h2D : (2 : ℝ) • weightedDegMatrix w_H t =
        signedLaplacian w_H t + signlessLaplacian w_H t :=
      (signedLaplacian_add_signlessLaplacian w_H t).symm
    have hg_eq : collectiveGrad (honestObj f m) (X_H (t + 1)) -
        collectiveGrad (honestObj f m) XStar_H =
        -(signedLapSqrt (honestSubgraph G m) * (Y_H (t + 1) - YStar_H)) +
          signlessLaplacian w_H t * (X_H t - X_H (t + 1)) := by
      have h1 : collectiveGrad (honestObj f m) (X_H (t + 1)) =
          -(honestRows m (traj.dual (k' + t)) + signedLaplacian w_H t * X_H (t + 1)) +
            signlessLaplacian w_H t * (X_H t - X_H (t + 1)) := by
        rw [← Matrix.smul_mul, h2D, Matrix.add_mul] at hx
        dsimp only [X_H, w_H] at hx ⊢
        rw [Matrix.mul_sub, ← hx]; abel
      have hopt' : collectiveGrad (honestObj f m) XStar_H =
          -(signedLapSqrt (honestSubgraph G m) * YStar_H) :=
        eq_neg_of_add_eq_zero_left hopt_eq.symm
      dsimp only [X_H, Y_H]
      rw [h1, ← hlam, honestDual_eq_signedLapSqrt_mul hbyz halg hiso hL_H hdual_init (t + 1),
        hopt', Matrix.mul_sub, Matrix.mul_sub]; abel
    have hY_step : (signedLapSqrt (honestSubgraph G m) * prevCumUpdate M_H t) *
        (X_H (t + 1) - XStar_H) = Y_H (t + 1) - Y_H t := by
      dsimp only [Y_H]
      rw [honestDualFactorSeq_succ_sub_star m hM_one Y0 X_H hcons t]; abel
    have hdual_inner : ⟪X_H (t + 1) - XStar_H,
        -(signedLapSqrt (honestSubgraph G m) * (Y_H (t + 1) - YStar_H))⟫_ℝ =
        ⟪Y_H (t + 1) - YStar_H, P_H t * (Y_H t - Y_H (t + 1))⟫_ℝ := by
      rw [← Matrix.mul_neg,
        ← frobenius_inner_mul_left_of_isSymm (isSymm_signedLapSqrt (honestSubgraph G m)),
        ← hP_inv t, Matrix.mul_assoc, hY_step,
        frobenius_inner_mul_left_of_isSymm (hPsymm t), real_inner_comm]
      have h1 : -(Y_H (t + 1) - Y_H t) = Y_H t - Y_H (t + 1) := by abel
      rw [frobenius_inner_mul_left_of_isSymm (hPsymm t), inner_neg_left, ← inner_neg_right,
        ← Matrix.mul_neg, h1]
    have hcosY := inner_sub_mul_sub_eq (hPsymm t) (Y_H (t + 1)) (Y_H t) YStar_H
    have hcosZ := inner_sub_mul_sub_eq (isSymm_signlessLaplacian w_H t)
      (X_H (t + 1)) (X_H t) XStar_H
    have hmonoY := matEnergy_le_of_sub_posSemidef (hP_mono t) (Y_H (t + 1) - YStar_H)
    have hmonoZ := matEnergy_le_of_sub_posSemidef (hLplus_mono t) (X_H (t + 1) - XStar_H)
    rw [hg_eq, inner_add_right, hdual_inner, hcosY, hcosZ] at hmon
    linarith
  let lyap : ℕ → ℝ := fun t ↦ matEnergy (P_H t) (Y_H t - YStar_H) +
    matEnergy (signlessLaplacian w_H t) (X_H t - XStar_H)
  have htel : ∀ N : ℕ, ∑ t ∈ Finset.range N,
      (matEnergy (P_H t) (Y_H t - Y_H (t + 1)) +
        matEnergy (signlessLaplacian w_H t) (X_H t - X_H (t + 1))) ≤
      lyap 0 - lyap N := by
    intro N; induction N with
    | zero => simp [lyap]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hs := hstep_ineq N
      dsimp only [lyap] at ih ⊢; linarith
  have hT := htel T
  have hlyapT : 0 ≤ lyap T :=
    add_nonneg (matEnergy_nonneg (hPpsd T) _)
      (matEnergy_nonneg (posSemidef_signlessLaplacian w_H T) _)
  have hlyap0 : lyap 0 = matEnergy (P_H 0) (Y0 - YStar_H) +
      matEnergy (signlessLaplacian w_H 0) (X_H 0 - XStar_H) := by
    simp only [lyap, Y_H, honestDualFactorSeq_zero]
  linarith

private lemma tendsto_norm_zero_of_scaled_sq_le {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → E} {s : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hs : Filter.Tendsto s Filter.atTop (nhds 0)) (hle : ∀ k : ℕ, c * ‖u k‖ ^ 2 ≤ s k) :
    Filter.Tendsto (fun k ↦ ‖u k‖) Filter.atTop (nhds 0) := by
  have hscaled : Filter.Tendsto (fun k ↦ c * ‖u k‖ ^ 2) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ ↦ by positivity) hle
  have hsq : Filter.Tendsto (fun k ↦ ‖u k‖ ^ 2) Filter.atTop (nhds 0) := by
    simpa [hc.ne'] using hscaled.const_mul c⁻¹
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

/-- **Theorem 2 (`\label{thm:2}`, Boundedness & Honest-Node Convergence under Byzantine Threat)**:
Under standing Assumptions 1–4 (`IsNonBipartiteGraph (honestSubgraph G m)`,
`IsHonestSubgraphConnected G m`, `HasBoundedOptimalSolution (honestObj f m)`,
`IsConvexSmoothLocalObj f`), once Byzantine nodes `ℬ` are isolated from iteration `k'` onward
(`∀ k ≥ k', IsByzantineIsolatedAt m w k`) and the honest-subgraph block metric `(P_ℋ^t, L_{+,ℋ}^t)`
is monotone and uniformly positive definite (`α⁻¹ I ≼ P_ℋ^t`, `β I ≼ L_{+,ℋ}^t`), the
consecutive honest dual-factor and honest-node primal step differences converge to zero
(`‖Y_ℋ^t - Y_ℋ^{t+1}‖ → 0` and `∀ i ∉ ℬ, ‖x_i^k - x_i^{k+1}‖ → 0`), and every convergent
honest limit triple `(\hat{X}_ℋ, \hat{Y}_ℋ, \hat{M}_ℋ)` yields a global consensual optimal
solution for the honest network (`IsOptimalConsensual (honestObj f m) \hat{X}_ℋ`). -/
theorem byzantine_honest_step_diff_tendsto_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ByzantineModel V} {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    (hnb_H : IsNonBipartiteGraph (honestSubgraph G m))
    (hconn : IsHonestSubgraphConnected G m)
    (hopt_exist : HasBoundedOptimalSolution (honestObj f m))
    (hf : IsConvexSmoothLocalObj f)
    {w : DynamicEdgeWeights G} {traj : DWADMMTraj V n}
    (hbyz : IsValidByzantineTrajectory m traj) (halg : IsMatrixLevelDWADMM f w traj)
    {k' : ℕ} (hiso : ∀ k ≥ k', IsByzantineIsolatedAt m w k)
    {M_H : ℕ → Matrix m.honest m.honest ℝ} {c : ℕ → ℝ}
    (hL_H : IsLaplacianUpdateRule (honestSubgraph G m) (honestWeightsFrom m w k') M_H)
    (hM_one : ∀ j : ℕ, M_H j *ᵥ (1 : m.honest → ℝ) = c j • (1 : m.honest → ℝ))
    {Y0 : Matrix m.honest (Fin n) ℝ}
    (hdual_init : honestRows m (traj.dual k') = signedLapSqrt (honestSubgraph G m) * Y0)
    {P_H : ℕ → Matrix m.honest m.honest ℝ} (hPsymm : ∀ t : ℕ, (P_H t).IsSymm)
    (hP_inv : ∀ t : ℕ,
      P_H t * (signedLapSqrt (honestSubgraph G m) * prevCumUpdate M_H t) =
        signedLapSqrt (honestSubgraph G m))
    (hP_mono : ∀ t : ℕ, (P_H t - P_H (t + 1)).PosSemidef)
    (hLplus_mono : ∀ t : ℕ,
      (signlessLaplacian (honestWeightsFrom m w k') t -
        signlessLaplacian (honestWeightsFrom m w k') (t + 1)).PosSemidef)
    {alphaInv : ℝ} (halpha : 0 < alphaInv)
    (hP_lower : ∀ t : ℕ, (P_H t - alphaInv • (1 : Matrix m.honest m.honest ℝ)).PosSemidef)
    {beta : ℝ} (hbeta : 0 < beta)
    (hLplus_lower : ∀ t : ℕ,
      (signlessLaplacian (honestWeightsFrom m w k') t -
        beta • (1 : Matrix m.honest m.honest ℝ)).PosSemidef) :
    let X_H : ℕ → Matrix m.honest (Fin n) ℝ := fun t ↦ honestRows m (traj.primal (k' + t))
    let Y_H := honestDualFactorSeq (G := G) m M_H Y0 X_H
    (Filter.Tendsto (fun t ↦ ‖Y_H t - Y_H (t + 1)‖) Filter.atTop (nhds 0) ∧
      ∀ i ∉ m.byzantine,
        Filter.Tendsto (fun k ↦ ‖rowVec (traj.primal k) i - rowVec (traj.primal (k + 1)) i‖)
          Filter.atTop (nhds 0)) ∧
    ((honestSubgraph G m).signlessLapMatrix ℝ).PosDef ∧
    ∀ {XHat_H YHat_H : Matrix m.honest (Fin n) ℝ} {MHat_H : Matrix m.honest m.honest ℝ},
      Filter.Tendsto X_H Filter.atTop (nhds XHat_H) →
      Filter.Tendsto Y_H Filter.atTop (nhds YHat_H) →
      Filter.Tendsto (prevCumUpdate M_H) Filter.atTop (nhds MHat_H) →
      MHat_H.PosDef →
      MHat_H * signedLapSqrt (honestSubgraph G m) =
        signedLapSqrt (honestSubgraph G m) * MHat_H →
      IsOptimalConsensual (honestObj f m) XHat_H ∧
        ∀ XStar_H : Matrix m.honest (Fin n) ℝ, IsOptimalConsensual (honestObj f m) XStar_H →
          collectiveObj (honestObj f m) XHat_H = collectiveObj (honestObj f m) XStar_H := by
  intro X_H Y_H
  have hH_conn : (honestSubgraph G m).Connected := (isHonestSubgraphConnected_iff G m).mp hconn
  have hLplusH_pos : ((honestSubgraph G m).signlessLapMatrix ℝ).PosDef :=
    posDef_signlessLapMatrix_of_connected_nonBipartite hH_conn hnb_H
  have hf_H := isConvexSmoothLocalObj_honestObj hf m
  obtain ⟨XStar₀, hXStar₀⟩ := (hasBoundedOptimalSolution_iff (honestObj f m)).mp hopt_exist
  obtain ⟨YStar₀, _, hopt_eq₀, _, _⟩ :=
    exists_dualFactorStar_first_order_opt hH_conn hf_H hXStar₀
  have hPpsd : ∀ t : ℕ, (P_H t).PosSemidef := fun t ↦ by
    rw [show P_H t = (P_H t - alphaInv • (1 : Matrix m.honest m.honest ℝ)) +
      alphaInv • (1 : Matrix m.honest m.honest ℝ) by abel]
    exact (hP_lower t).add (Matrix.PosSemidef.one.smul halpha.le)
  let w_H := honestWeightsFrom m w k'
  let stepE : ℕ → ℝ := fun t ↦
    matEnergy (P_H t) (Y_H t - Y_H (t + 1)) +
      matEnergy (signlessLaplacian w_H t) (X_H t - X_H (t + 1))
  let bound : ℝ := matEnergy (P_H 0) (Y0 - YStar₀) +
    matEnergy (signlessLaplacian w_H 0) (X_H 0 - XStar₀)
  have hstep_nn : ∀ t : ℕ, 0 ≤ stepE t := fun t ↦
    add_nonneg (matEnergy_nonneg (hPpsd t) _)
      (matEnergy_nonneg (posSemidef_signlessLaplacian w_H t) _)
  have hsum_le : ∀ T : ℕ, ∑ t ∈ Finset.range T, stepE t ≤ bound :=
    byzantine_honest_sum_energy_step_diff_le hf hbyz halg hiso hL_H hM_one hdual_init
      ((isOptimalConsensual_iff (honestObj f m) XStar₀).mp hXStar₀).1 hopt_eq₀
      hPsymm hPpsd hP_inv hP_mono hLplus_mono
  have hstep_tendsto : Filter.Tendsto stepE Filter.atTop (nhds 0) :=
    (summable_of_sum_range_le hstep_nn hsum_le).tendsto_atTop_zero
  have hY_tendsto : Filter.Tendsto (fun t ↦ ‖Y_H t - Y_H (t + 1)‖) Filter.atTop (nhds 0) := by
    refine tendsto_norm_zero_of_scaled_sq_le halpha hstep_tendsto fun t ↦ ?_
    have h1 := smul_frobenius_norm_sq_le_matEnergy (hP_lower t) (Y_H t - Y_H (t + 1))
    have h2 := matEnergy_nonneg (posSemidef_signlessLaplacian w_H t) (X_H t - X_H (t + 1))
    dsimp only [stepE]; linarith
  have hX_tendsto : Filter.Tendsto (fun t ↦ ‖X_H t - X_H (t + 1)‖) Filter.atTop (nhds 0) := by
    refine tendsto_norm_zero_of_scaled_sq_le hbeta hstep_tendsto fun t ↦ ?_
    have h1 := smul_frobenius_norm_sq_le_matEnergy (hLplus_lower t) (X_H t - X_H (t + 1))
    have h2 := matEnergy_nonneg (hPpsd t) (Y_H t - Y_H (t + 1))
    dsimp only [stepE]; linarith
  have hnode_tendsto : ∀ i ∉ m.byzantine,
      Filter.Tendsto (fun k ↦ ‖rowVec (traj.primal k) i - rowVec (traj.primal (k + 1)) i‖)
        Filter.atTop (nhds 0) := by
    intro i hi
    rw [← Filter.tendsto_add_atTop_iff_nat k']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hX_tendsto
      (fun _ ↦ norm_nonneg _) fun t ↦ ?_
    have hrow_norm : ‖rowVec (traj.primal (t + k')) i - rowVec (traj.primal (t + k' + 1)) i‖ ≤
        ‖X_H t - X_H (t + 1)‖ := by
      have hsq : ‖rowVec (X_H t - X_H (t + 1)) ⟨i, hi⟩‖ ^ 2 ≤ ‖X_H t - X_H (t + 1)‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, ← real_inner_self_eq_norm_sq,
          Matrix.frobenius_real_inner_eq_sum_mul]
        simp only [rowVec_ofLp_apply, Real.norm_eq_abs, sq_abs, ← sq]
        exact Finset.single_le_sum (f := fun j ↦ ∑ r : Fin n, (X_H t - X_H (t + 1)) j r ^ 2)
          (fun j _ ↦ Finset.sum_nonneg fun r _ ↦ sq_nonneg _) (Finset.mem_univ _)
      have hrow_eq : rowVec (X_H t - X_H (t + 1)) ⟨i, hi⟩ =
          rowVec (traj.primal (t + k')) i - rowVec (traj.primal (t + k' + 1)) i := by
        ext r
        simp only [rowVec_ofLp_apply, Matrix.sub_apply, WithLp.ofLp_sub, Pi.sub_apply, X_H]
        exact congrArg₂ (· - ·)
          (congrArg (fun s ↦ traj.primal s i r) (by omega))
          (congrArg (fun s ↦ traj.primal s i r) (by omega))
      rw [← hrow_eq]
      nlinarith [norm_nonneg (rowVec (X_H t - X_H (t + 1)) ⟨i, hi⟩),
        norm_nonneg (X_H t - X_H (t + 1))]
    exact hrow_norm
  refine ⟨⟨hY_tendsto, hnode_tendsto⟩, hLplusH_pos, ?_⟩
  intro XHat_H YHat_H MHat_H hX_lim hY_lim hM_lim hMHat_pos hMHat_comm
  have hdwadmm := honest_subgraph_dwadmm_from_isolation hbyz halg hiso
  have hL' := (isLaplacianUpdateRule_iff _ _ M_H).mp hL_H
  have hX_succ : Filter.Tendsto (fun t ↦ X_H (t + 1)) Filter.atTop (nhds XHat_H) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hX_lim
  have hY_succ : Filter.Tendsto (fun t ↦ Y_H (t + 1)) Filter.atTop (nhds YHat_H) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hY_lim
  have hNMX_lim : Filter.Tendsto
      (fun t ↦ signedLapSqrt (honestSubgraph G m) * prevCumUpdate M_H t * X_H (t + 1))
      Filter.atTop (nhds (signedLapSqrt (honestSubgraph G m) * MHat_H * XHat_H)) :=
    tendsto_matrix_mul
      (tendsto_matrix_mul (tendsto_const_nhds (x := signedLapSqrt (honestSubgraph G m))) hM_lim)
      hX_succ
  have hY_rhs_eq : (fun t ↦ Y_H (t + 1)) =
      (fun t ↦ Y_H t + signedLapSqrt (honestSubgraph G m) * prevCumUpdate M_H t * X_H (t + 1)) :=
    funext fun t ↦ honestDualFactorSeq_succ m M_H Y0 X_H t
  rw [hY_rhs_eq] at hY_succ
  have hY_stat : YHat_H = YHat_H + signedLapSqrt (honestSubgraph G m) * MHat_H * XHat_H :=
    tendsto_nhds_unique hY_succ (hY_lim.add hNMX_lim)
  have hNMX_zero : signedLapSqrt (honestSubgraph G m) * MHat_H * XHat_H = 0 := by
    have h := congrArg (fun A ↦ A - YHat_H) hY_stat
    simp only [sub_self, add_sub_cancel_left] at h; exact h.symm
  have hMNX_zero : MHat_H * (signedLapSqrt (honestSubgraph G m) * XHat_H) = 0 := by
    calc MHat_H * (signedLapSqrt (honestSubgraph G m) * XHat_H)
        = (MHat_H * signedLapSqrt (honestSubgraph G m)) * XHat_H := (Matrix.mul_assoc _ _ _).symm
      _ = (signedLapSqrt (honestSubgraph G m) * MHat_H) * XHat_H := by rw [hMHat_comm]
      _ = 0 := hNMX_zero
  have hNX_zero : signedLapSqrt (honestSubgraph G m) * XHat_H = 0 := by
    obtain ⟨Minv, hMinv⟩ := hMHat_pos.isUnit.exists_left_inv
    calc signedLapSqrt (honestSubgraph G m) * XHat_H
        = (Minv * MHat_H) * (signedLapSqrt (honestSubgraph G m) * XHat_H) := by
          rw [hMinv, Matrix.one_mul]
      _ = Minv * (MHat_H * (signedLapSqrt (honestSubgraph G m) * XHat_H)) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hMNX_zero, Matrix.mul_zero]
  have hLX_zero : (honestSubgraph G m).lapMatrix ℝ * XHat_H = 0 := by
    rw [← signedLapSqrt_mul_self (honestSubgraph G m), Matrix.mul_assoc, hNX_zero, Matrix.mul_zero]
  have hXHat_cons : IsConsensual XHat_H :=
    isConsensual_of_lapMatrix_mul_eq_zero hH_conn hLX_zero
  have hprimal_eq : ∀ t : ℕ,
      collectiveGrad (honestObj f m) (X_H (t + 1)) +
        signedLapSqrt (honestSubgraph G m) * Y_H t +
        ((honestSubgraph G m).lapMatrix ℝ * prevCumUpdate M_H t) * X_H (t + 1) +
        ((honestSubgraph G m).signlessLapMatrix ℝ * prevCumUpdate M_H t) *
          (X_H (t + 1) - X_H t) = 0 := by
    intro t
    have hx := hdwadmm.1 t
    dsimp only at hx
    have h2D : (2 : ℝ) • weightedDegMatrix w_H t =
        signedLaplacian w_H t + signlessLaplacian w_H t :=
      (signedLaplacian_add_signlessLaplacian w_H t).symm
    rw [← Matrix.smul_mul, h2D, Matrix.add_mul,
      honestDual_eq_signedLapSqrt_mul hbyz halg hiso hL_H hdual_init t,
      hL'.1 t, hL'.2 t] at hx
    dsimp only [X_H, Y_H]
    rw [Matrix.mul_sub, ← hx]; abel
  have htotal_lim :=
    (((((continuous_collectiveGrad hf_H).tendsto XHat_H).comp hX_succ).add
      (tendsto_matrix_mul
        (tendsto_const_nhds (x := signedLapSqrt (honestSubgraph G m))) hY_lim)).add
      (tendsto_matrix_mul
        (tendsto_matrix_mul
          (tendsto_const_nhds (x := (honestSubgraph G m).lapMatrix ℝ)) hM_lim) hX_succ)).add
      (tendsto_matrix_mul
        (tendsto_matrix_mul
          (tendsto_const_nhds (x := (honestSubgraph G m).signlessLapMatrix ℝ)) hM_lim)
        (hX_succ.sub hX_lim))
  have htotal_zero : Filter.Tendsto
      (fun t ↦ collectiveGrad (honestObj f m) (X_H (t + 1)) +
        signedLapSqrt (honestSubgraph G m) * Y_H t +
        ((honestSubgraph G m).lapMatrix ℝ * prevCumUpdate M_H t) * X_H (t + 1) +
        ((honestSubgraph G m).signlessLapMatrix ℝ * prevCumUpdate M_H t) *
          (X_H (t + 1) - X_H t))
      Filter.atTop (nhds 0) := by simp only [hprimal_eq]; exact tendsto_const_nhds
  have hkkt_raw := tendsto_nhds_unique htotal_lim htotal_zero
  have hLMX_zero : ((honestSubgraph G m).lapMatrix ℝ * MHat_H) * XHat_H = 0 := by
    rw [← signedLapSqrt_mul_self (honestSubgraph G m), Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (signedLapSqrt (honestSubgraph G m)) MHat_H XHat_H, hNMX_zero,
      Matrix.mul_zero]
  have hLplus_zero :
      ((honestSubgraph G m).signlessLapMatrix ℝ * MHat_H) * (XHat_H - XHat_H) = 0 := by
    rw [sub_self, Matrix.mul_zero]
  rw [hLMX_zero, hLplus_zero, add_zero, add_zero] at hkkt_raw
  have hopt_hat : IsOptimalConsensual (honestObj f m) XHat_H :=
    isOptimalConsensual_of_first_order_opt hf_H hXHat_cons hkkt_raw
  have hval_eq : ∀ XStar_H : Matrix m.honest (Fin n) ℝ,
      IsOptimalConsensual (honestObj f m) XStar_H →
      collectiveObj (honestObj f m) XHat_H = collectiveObj (honestObj f m) XStar_H := by
    intro XStar_H hXStar
    exact le_antisymm
      (((isOptimalConsensual_iff (honestObj f m) XHat_H).mp hopt_hat).2 XStar_H
        ((isOptimalConsensual_iff (honestObj f m) XStar_H).mp hXStar).1)
      (((isOptimalConsensual_iff (honestObj f m) XStar_H).mp hXStar).2 XHat_H hXHat_cons)
  exact ⟨hopt_hat, hval_eq⟩

end TheoremTwo

end Papers.arxiv_2508_11572
