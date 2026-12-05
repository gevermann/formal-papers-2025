module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Amiri, Mehdi Hosseinzadeh, "REAP-T:
   A MATLAB Toolbox for Implementing Robust-to-Early Termination Model Predictive Control",
   arXiv:2507.00863, https://arxiv.org/abs/2507.00863v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00863.SystemAndConstraints
public import Papers.arxiv_2507_00863.VirtualREAPFlow
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import PaperLib.Optimization.Control.InvariantSet
public import PaperLib.Optimization.NonlinearProgramming.ParametricQuadratic.CondensedLQR

import TauCeti.Analysis.Matrix.QuadraticBounds
import Mathlib.Topology.Order.Compact

/-!
# Finite-Horizon MPC Formulation, DARE Terminal Design, and Closed-Loop REAP Stability

This module formalizes the finite-horizon Model Predictive Control (MPC) optimization problem,
region of attraction, Discrete Algebraic Riccati Equation (DARE) terminal cost and gain design,
warm-starting and acceptance/rejection mechanisms, and closed-loop asymptotic stability under
arbitrary early termination in the REAP-T framework (Amiri and Hosseinzadeh, `arXiv:2507.00863`,
Sections 2.1, 3.4, 3.6, and 3.8):

1. **Weighted quadratic forms & MPC problem**: `quadWeightNormSq`, `mpcPredState`, `mpcCost`,
   `IsMPCFeasible`, `regionOfAttraction`, `IsMPCOptimal`, convexity (`convex_mpcFeasibleSet`,
   `convex_regionOfAttraction`), existence (`exists_mpcOptimal_of_mem_regionOfAttraction`), and
   uniqueness (`mpcOptimal_unique_on_horizon`).
2. **DARE & terminal control law**: `dareOperator`, `IsDARE`, `terminalGain`,
   `terminalControlLaw`, equivalence with Riccati/LQR (`dareOperator_eq_riccatiStep`,
   `isDARE_iff_riccatiStep`, `terminalGain_eq_neg_lqrGain`), closed-loop error & Stein identities
   (`closedLoop_terminalControlLaw_sub`, `steinLinearMap_closedLoop_of_isDARE`), and unique
   stabilizing DARE solution (`existsUnique_stabilizingDARE_of_isControllable`).
3. **Warm starting, AR mechanism & closed-loop REAP stability**: `warmStartControl`
   (`isMPCFeasible_warmStartControl`, `mpcCost_warmStartControl_eq`, `mpcCost_warmStartControl_le`),
   `acceptRejectSelect` (`isMPCFeasible_acceptRejectSelect`, `mpcCost_acceptRejectSelect_le`), and
   `reapClosedLoopTraj` (`reapClosedLoopTraj_feasible`, `reapClosedLoopTraj_cost_antitone`,
   `reapClosedLoopTraj_summable_stateError_sq`, `tendsto_reapClosedLoopTraj_steadyState`,
   `tendsto_reapClosedLoopTraj_output`, `tendsto_reapClosedLoopTraj_output_of_D_eq_zero`,
   `exists_reapClosedLoop_witness`).

## Main declarations

- `quadWeightNormSq`, `quadWeightNormSq_def`, `quadWeightNormSq_apply`, `quadWeightNormSq_nonneg`,
  `quadWeightNormSq_pos`, `exists_pos_mul_dotProduct_le_quadWeightNormSq`.
- `mpcPredState`, `mpcPredState_def`, `mpcPredState_zero`, `mpcPredState_succ`,
  `mpcPredState_sub_steadyState`, `mpcCost`, `mpcCost_def`, `mpcCost_zero`, `mpcCost_succ`,
  `mpcCost_eq_lqrFiniteCost`, `mpcCost_nonneg`, `mpcCost_eq_zero_at_steadyState`.
- `IsMPCFeasible`, `isMPCFeasible_def`, `isMPCFeasible_iff`, `regionOfAttraction`,
  `regionOfAttraction_def`, `mem_regionOfAttraction_iff`, `IsMPCOptimal`, `isMPCOptimal_def`,
  `isMPCOptimal_iff`, `convex_mpcFeasibleSet`, `convex_regionOfAttraction`,
  `exists_mpcOptimal_of_mem_regionOfAttraction`, `mpcOptimal_unique_on_horizon`.
- `dareOperator`, `dareOperator_def`, `dareOperator_apply`, `IsDARE`, `isDARE_def`, `isDARE_iff`,
  `terminalGain`, `terminalGain_def`, `terminalGain_apply`, `terminalControlLaw`,
  `terminalControlLaw_def`, `terminalControlLaw_apply`, `dareOperator_eq_riccatiStep`,
  `isDARE_iff_riccatiStep`, `terminalGain_eq_neg_lqrGain`, `closedLoop_terminalControlLaw_sub`,
  `steinLinearMap_closedLoop_of_isDARE`, `posSemidef_steinLinearMap_sub_of_isDARE`,
  `existsUnique_stabilizingDARE_of_isControllable`.
- `warmStartControl`, `warmStartControl_def`, `warmStartControl_apply`,
  `isMPCFeasible_warmStartControl`, `mpcCost_warmStartControl_eq`, `mpcCost_warmStartControl_le`,
  `acceptRejectSelect`, `acceptRejectSelect_def`, `acceptRejectSelect_apply`,
  `isMPCFeasible_acceptRejectSelect`, `mpcCost_acceptRejectSelect_le`, `reapClosedLoopTraj`,
  `reapClosedLoopTraj_def`, `reapClosedLoopTraj_zero`, `reapClosedLoopTraj_succ`,
  `reapClosedLoopTraj_feasible`, `reapClosedLoopTraj_cost_antitone`,
  `reapClosedLoopTraj_summable_stateError_sq`, `tendsto_reapClosedLoopTraj_steadyState`,
  `tendsto_reapClosedLoopTraj_output`, `tendsto_reapClosedLoopTraj_output_of_D_eq_zero`,
  `exists_reapClosedLoop_witness`.

## Source correspondence

Corresponds to `mainarXive.tex`:
- Section 2.1: finite-horizon MPC
  objective and state/input/terminal constraints.
- Section 3.4: region of attraction `regionOfAttraction`, DARE terminal cost matrix $Q_N$, and
  existence/uniqueness of optimal MPC control sequences.
- Section 3.6: terminal control law
  $\kappa(x, r) = \bar{\mathbf{u}}_r + K (x - \bar{\mathbf{x}}_r)$, feedback gain
  $K = -(Q_u + B^\top Q_N B)^{-1} B^\top Q_N A$, and positive invariance of $\Omega$.
- Section 3.8: warm-starting (`Warmstarting`), logic-based acceptance/rejection (`ARMechanism`),
  recursive feasibility, and closed-loop convergence under early termination.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Set
open scoped Topology Matrix

namespace Papers.arxiv_2507_00863

/-! ### 1. Weighted Quadratic Forms and Finite-Horizon MPC Problem -/

section WeightedQuadratic

/-- Weighted squared Euclidean norm $\|v\|_Q^2 = v^\top Q v$ on `d → ℝ`. -/
def quadWeightNormSq {d : Type*} [Fintype d] (Q : Matrix d d ℝ) (v : d → ℝ) : ℝ := v ⬝ᵥ (Q *ᵥ v)

/-- Definitional unfolding of `quadWeightNormSq`. -/
theorem quadWeightNormSq_def {d : Type*} [Fintype d] (Q : Matrix d d ℝ) (v : d → ℝ) :
    quadWeightNormSq Q v = v ⬝ᵥ (Q *ᵥ v) := rfl

/-- Pointwise evaluation of `quadWeightNormSq`. -/
@[simp, grind =]
lemma quadWeightNormSq_apply {d : Type*} [Fintype d] (Q : Matrix d d ℝ) (v : d → ℝ) :
    quadWeightNormSq Q v = v ⬝ᵥ (Q *ᵥ v) := rfl

lemma quadWeightNormSq_zero {d : Type*} [Fintype d] (Q : Matrix d d ℝ) :
    quadWeightNormSq Q 0 = 0 := by simp [quadWeightNormSq_apply]

lemma quadWeightNormSq_zero_matrix {d : Type*} [Fintype d] (v : d → ℝ) :
    quadWeightNormSq (0 : Matrix d d ℝ) v = 0 := by simp [quadWeightNormSq_apply]

private lemma posDef_one_fin (k : ℕ) : (1 : Matrix (Fin k) (Fin k) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  have hex : ∃ i, x i ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
  obtain ⟨i, hi⟩ := hex
  simpa [dotProduct] using Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- Nonnegativity of `quadWeightNormSq Q v` when `Q` is positive semidefinite. -/
theorem quadWeightNormSq_nonneg {d : Type*} [Fintype d] {Q : Matrix d d ℝ}
    (hQ : Q.PosSemidef) (v : d → ℝ) : 0 ≤ quadWeightNormSq Q v := by
  simpa only [quadWeightNormSq_apply, star_trivial] using hQ.dotProduct_mulVec_nonneg v

/-- Strict positivity of `quadWeightNormSq Q v` when `Q` is positive definite and `v ≠ 0`. -/
theorem quadWeightNormSq_pos {d : Type*} [Fintype d] {Q : Matrix d d ℝ}
    (hQ : Q.PosDef) {v : d → ℝ} (hv : v ≠ 0) : 0 < quadWeightNormSq Q v := by
  simpa only [quadWeightNormSq_apply, star_trivial] using hQ.dotProduct_mulVec_pos hv

/-- Uniform positive coercivity lower bound $\mu (v \cdot v) \le \|v\|_Q^2$ for a positive
definite matrix `Q`. -/
theorem exists_pos_mul_dotProduct_le_quadWeightNormSq {d : Type*} [Fintype d]
    {Q : Matrix d d ℝ} (hQ : Q.PosDef) :
    ∃ μ > 0, ∀ v : d → ℝ, μ * (v ⬝ᵥ v) ≤ quadWeightNormSq Q v := by
  classical
  obtain ⟨μ, _, hμ, _, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ Q) continuous_const fun _ ↦ hQ
  refine ⟨μ, hμ, fun v ↦ ?_⟩
  have hnorm_sq : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ d)‖ ^ 2 = v ⬝ᵥ v := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)
  simpa [quadWeightNormSq_apply, hnorm_sq, Matrix.toQuadraticForm'_apply] using
    (hbds () (WithLp.toLp 2 v)).1

private lemma quadWeightNormSq_mulVec {a b : Type*} [Fintype a] [Fintype b]
    (S : Matrix a a ℝ) (M : Matrix a b ℝ) (v : b → ℝ) :
    quadWeightNormSq S (M *ᵥ v) = quadWeightNormSq (Mᵀ * S * M) v := by
  rw [quadWeightNormSq_apply, quadWeightNormSq_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v Mᵀ (S *ᵥ (M *ᵥ v)),
    Matrix.vecMul_transpose]

private lemma quadWeightNormSq_convex_combo_eq {d : Type*} [Fintype d]
    {Q : Matrix d d ℝ} (hQ : Q.IsSymm) (u v : d → ℝ) {a b : ℝ} (hab : a + b = 1) :
    a * quadWeightNormSq Q u + b * quadWeightNormSq Q v -
        quadWeightNormSq Q (a • u + b • v) =
      a * b * quadWeightNormSq Q (u - v) := by
  have hsym : u ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (Q *ᵥ u) := hQ.dotProduct_mulVec_comm
  simp only [quadWeightNormSq_apply, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
    add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hsym]
  have ha : a = 1 - b := eq_sub_of_add_eq hab
  subst ha
  ring

private lemma continuous_mulVec_comp {a b E : Type*} [Fintype b] [TopologicalSpace E]
    (M : Matrix a b ℝ) {g : E → b → ℝ} (hg : Continuous g) : Continuous (fun z ↦ M *ᵥ g z) :=
  continuous_pi fun _ ↦
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((continuous_apply j).comp hg)

private lemma continuous_quadWeightNormSq_comp {d E : Type*} [Fintype d] [TopologicalSpace E]
    (Q : Matrix d d ℝ) {g : E → d → ℝ} (hg : Continuous g) :
    Continuous (fun z ↦ quadWeightNormSq Q (g z)) := by
  simp only [quadWeightNormSq_apply]
  exact continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp hg).mul ((continuous_apply i).comp (continuous_mulVec_comp Q hg))

end WeightedQuadratic

section MPCProblem

/-- Predicted state $\hat{x}(s|k)$ at horizon step `s` starting from initial state `x₀` under
control sequence `u`. -/
def mpcPredState {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (x₀ : n → ℝ) (u : ℕ → p → ℝ) (s : ℕ) : n → ℝ :=
  sys.stateTraj x₀ u s

/-- Definitional unfolding of `mpcPredState`. -/
theorem mpcPredState_def {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (x₀ : n → ℝ) (u : ℕ → p → ℝ) (s : ℕ) :
    mpcPredState sys x₀ u s = sys.stateTraj x₀ u s := rfl

/-- Initial condition $\hat{x}(0|k) = x_0$ for `mpcPredState`. -/
@[simp, grind =]
lemma mpcPredState_zero {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (x₀ : n → ℝ) (u : ℕ → p → ℝ) :
    mpcPredState sys x₀ u 0 = x₀ := rfl

/-- One-step prediction recursion $\hat{x}(s+1|k) = A \hat{x}(s|k) + B u(s|k)$ for
`mpcPredState`. -/
@[simp, grind =]
lemma mpcPredState_succ {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (x₀ : n → ℝ) (u : ℕ → p → ℝ) (s : ℕ) :
    mpcPredState sys x₀ u (s + 1) = sys.A *ᵥ mpcPredState sys x₀ u s + sys.B *ᵥ u s := rfl

/-- Relative to a steady-state configuration `(xr, ur)`, the predicted state error
`mpcPredState sys x₀ u s - xr` equals the linear trajectory from `x₀ - xr` driven by
`k ↦ u k - ur`. -/
theorem mpcPredState_sub_steadyState {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur) (x₀ : n → ℝ) (u : ℕ → p → ℝ) (s : ℕ) :
    mpcPredState sys x₀ u s - xr =
      Matrix.controlTrajectory sys.A sys.B (x₀ - xr) (fun k ↦ u k - ur) s := by
  have hconst := stateTraj_eq_const_of_isSteadyState hss s
  rw [mpcPredState_def]; nth_rw 1 [← hconst]
  rw [DiscreteLTISystem.stateTraj_def, DiscreteLTISystem.stateTraj_def]
  exact (Matrix.controlTrajectory_sub sys.A sys.B x₀ xr u (fun _ ↦ ur) s).symm

private lemma mpcPredState_convex_comb {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (x₁ x₂ : n → ℝ) (u₁ u₂ : ℕ → p → ℝ) (a b : ℝ) (s : ℕ) :
    mpcPredState sys (a • x₁ + b • x₂) (a • u₁ + b • u₂) s =
      a • mpcPredState sys x₁ u₁ s + b • mpcPredState sys x₂ u₂ s := by
  simp only [mpcPredState_def, DiscreteLTISystem.stateTraj_def, Matrix.controlTrajectory_add,
    Matrix.controlTrajectory_smul]

private lemma mpcPredState_congr {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (x₀ : n → ℝ) {u v : ℕ → p → ℝ} {s : ℕ}
    (huv : ∀ k < s, u k = v k) : mpcPredState sys x₀ u s = mpcPredState sys x₀ v s :=
  Matrix.controlTrajectory_congr huv

/-- Finite-horizon MPC tracking cost functional with horizon `N`, state weight `Qx`, input weight
`Qu`, terminal weight `QN`, and target steady-state configuration `(xr, ur)`. -/
def mpcCost {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ) (u : ℕ → p → ℝ) : ℝ :=
  (∑ s ∈ Finset.range N, quadWeightNormSq Qx (mpcPredState sys x₀ u s - xr)) +
    (∑ s ∈ Finset.range N, quadWeightNormSq Qu (u s - ur)) +
    quadWeightNormSq QN (mpcPredState sys x₀ u N - xr)

/-- Definitional unfolding of `mpcCost`. -/
theorem mpcCost_def {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ) (u : ℕ → p → ℝ) :
    mpcCost sys Qx Qu QN N x₀ xr ur u =
      (∑ s ∈ Finset.range N, quadWeightNormSq Qx (mpcPredState sys x₀ u s - xr)) +
        (∑ s ∈ Finset.range N, quadWeightNormSq Qu (u s - ur)) +
        quadWeightNormSq QN (mpcPredState sys x₀ u N - xr) := rfl

/-- At horizon `N = 0`, `mpcCost` reduces to the terminal weighted norm squared
`quadWeightNormSq QN (x₀ - xr)`. -/
@[simp, grind =]
lemma mpcCost_zero {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (x₀ xr : n → ℝ) (ur : p → ℝ) (u : ℕ → p → ℝ) :
    mpcCost sys Qx Qu QN 0 x₀ xr ur u = quadWeightNormSq QN (x₀ - xr) := by simp [mpcCost_def]

/-- Horizon-extension recursion for `mpcCost` at `N + 1`. -/
theorem mpcCost_succ {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ) (u : ℕ → p → ℝ) :
    mpcCost sys Qx Qu QN (N + 1) x₀ xr ur u =
      (∑ s ∈ Finset.range N, quadWeightNormSq Qx (mpcPredState sys x₀ u s - xr)) +
        quadWeightNormSq Qx (mpcPredState sys x₀ u N - xr) +
        ((∑ s ∈ Finset.range N, quadWeightNormSq Qu (u s - ur)) +
          quadWeightNormSq Qu (u N - ur)) +
        quadWeightNormSq QN (mpcPredState sys x₀ u (N + 1) - xr) := by
  rw [mpcCost_def, Finset.sum_range_succ, Finset.sum_range_succ]

/-- At any steady-state configuration `(r, xr, ur)`, `mpcCost` equals `Matrix.lqrFiniteCost` on the
shifted error state `x₀ - xr` and shifted control sequence `fun k ↦ u k - ur`. -/
theorem mpcCost_eq_lqrFiniteCost {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (x₀ : n → ℝ) (u : ℕ → p → ℝ) :
    mpcCost sys Qx Qu QN N x₀ xr ur u =
      Matrix.lqrFiniteCost sys.A sys.B Qx Qu QN N (x₀ - xr) (fun k ↦ u k - ur) := by
  rw [mpcCost_def, Matrix.lqrFiniteCost_def, ← Finset.sum_add_distrib]
  simp_rw [mpcPredState_sub_steadyState hss, quadWeightNormSq_apply]

/-- Nonnegativity of `mpcCost` whenever `Qx`, `Qu`, and `QN` are positive semidefinite. -/
theorem mpcCost_nonneg {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ} {QN : Matrix n n ℝ}
    (hQx : Qx.PosSemidef) (hQu : Qu.PosSemidef) (hQN : QN.PosSemidef)
    (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ) (u : ℕ → p → ℝ) :
    0 ≤ mpcCost sys Qx Qu QN N x₀ xr ur u := by
  rw [mpcCost_def]
  exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ quadWeightNormSq_nonneg hQx _)
    (Finset.sum_nonneg fun _ _ ↦ quadWeightNormSq_nonneg hQu _)) (quadWeightNormSq_nonneg hQN _)

/-- At a steady-state configuration `(r, xr, ur)` under constant input `ur`, `mpcCost` vanishes. -/
theorem mpcCost_eq_zero_at_steadyState {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) : mpcCost sys Qx Qu QN N xr xr ur (fun _ ↦ ur) = 0 := by
  have hpred : ∀ s, mpcPredState sys xr (fun _ ↦ ur) s = xr := fun s ↦
    mpcPredState_def sys xr (fun _ ↦ ur) s ▸ stateTraj_eq_const_of_isSteadyState hss s
  simp [mpcCost_def, hpred]

private lemma mpcCost_congr {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ) {u v : ℕ → p → ℝ} (huv : ∀ s < N, u s = v s) :
    mpcCost sys Qx Qu QN N x₀ xr ur u = mpcCost sys Qx Qu QN N x₀ xr ur v := by
  rw [mpcCost_def, mpcCost_def]
  have hstate : ∀ s ≤ N, mpcPredState sys x₀ u s = mpcPredState sys x₀ v s := fun s hs ↦
    mpcPredState_congr sys x₀ fun k hk ↦ huv k (lt_of_lt_of_le hk hs)
  have h1 : (∑ s ∈ Finset.range N, quadWeightNormSq Qx (mpcPredState sys x₀ u s - xr)) =
      ∑ s ∈ Finset.range N, quadWeightNormSq Qx (mpcPredState sys x₀ v s - xr) :=
    Finset.sum_congr rfl fun s hs ↦ by rw [hstate s (Finset.mem_range.mp hs).le]
  have h2 : (∑ s ∈ Finset.range N, quadWeightNormSq Qu (u s - ur)) =
      ∑ s ∈ Finset.range N, quadWeightNormSq Qu (v s - ur) :=
    Finset.sum_congr rfl fun s hs ↦ by rw [huv s (Finset.mem_range.mp hs)]
  rw [h1, h2, hstate N le_rfl]

private lemma sum_quadWeightNormSq_convex_combo_eq {d : Type*} [Fintype d]
    {Q : Matrix d d ℝ} (hQ : Q.IsSymm) (f g : ℕ → d → ℝ) (N : ℕ) {a b : ℝ} (hab : a + b = 1) :
    a * (∑ s ∈ Finset.range N, quadWeightNormSq Q (f s)) +
        b * (∑ s ∈ Finset.range N, quadWeightNormSq Q (g s)) -
        (∑ s ∈ Finset.range N, quadWeightNormSq Q (a • f s + b • g s)) =
      a * b * ∑ s ∈ Finset.range N, quadWeightNormSq Q (f s - g s) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ quadWeightNormSq_convex_combo_eq hQ _ _ hab

private lemma mpcCost_convex_combo_eq {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ}
    {QN : Matrix n n ℝ} (hQx : Qx.IsSymm) (hQu : Qu.IsSymm) (hQN : QN.IsSymm)
    (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ) (u₁ u₂ : ℕ → p → ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    a * mpcCost sys Qx Qu QN N x₀ xr ur u₁ + b * mpcCost sys Qx Qu QN N x₀ xr ur u₂ -
        mpcCost sys Qx Qu QN N x₀ xr ur (a • u₁ + b • u₂) =
      a * b *
        ((∑ s ∈ Finset.range N,
            quadWeightNormSq Qx (mpcPredState sys x₀ u₁ s - mpcPredState sys x₀ u₂ s)) +
          (∑ s ∈ Finset.range N, quadWeightNormSq Qu (u₁ s - u₂ s)) +
          quadWeightNormSq QN (mpcPredState sys x₀ u₁ N - mpcPredState sys x₀ u₂ N)) := by
  have hx_comb : ∀ s, mpcPredState sys x₀ (a • u₁ + b • u₂) s - xr =
      a • (mpcPredState sys x₀ u₁ s - xr) + b • (mpcPredState sys x₀ u₂ s - xr) := fun s ↦ by
    have hx₀ : x₀ = a • x₀ + b • x₀ := by rw [← add_smul, hab, one_smul]
    have hxr : xr = a • xr + b • xr := by rw [← add_smul, hab, one_smul]
    nth_rw 1 [hx₀, hxr]; rw [mpcPredState_convex_comb, smul_sub, smul_sub]; abel
  have hu_comb : ∀ s, (a • u₁ + b • u₂) s - ur = a • (u₁ s - ur) + b • (u₂ s - ur) := fun s ↦ by
    have hur : ur = a • ur + b • ur := by rw [← add_smul, hab, one_smul]
    simp only [Pi.add_apply, Pi.smul_apply]; nth_rw 1 [hur]; rw [smul_sub, smul_sub]; abel
  have hstate := sum_quadWeightNormSq_convex_combo_eq hQx
    (fun s ↦ mpcPredState sys x₀ u₁ s - xr) (fun s ↦ mpcPredState sys x₀ u₂ s - xr) N hab
  have hinput := sum_quadWeightNormSq_convex_combo_eq hQu
    (fun s ↦ u₁ s - ur) (fun s ↦ u₂ s - ur) N hab
  simp_rw [← hx_comb, sub_sub_sub_cancel_right] at hstate
  simp_rw [← hu_comb, sub_sub_sub_cancel_right] at hinput
  have hterm :
      a * quadWeightNormSq QN (mpcPredState sys x₀ u₁ N - xr) +
          b * quadWeightNormSq QN (mpcPredState sys x₀ u₂ N - xr) -
          quadWeightNormSq QN (mpcPredState sys x₀ (a • u₁ + b • u₂) N - xr) =
        a * b * quadWeightNormSq QN (mpcPredState sys x₀ u₁ N - mpcPredState sys x₀ u₂ N) := by
    rw [hx_comb N, quadWeightNormSq_convex_combo_eq hQN _ _ hab, sub_sub_sub_cancel_right]
  rw [mpcCost_def, mpcCost_def, mpcCost_def]
  linarith

/-- Feasibility predicate for the finite-horizon MPC problem at initial state `x₀` and reference
`r`: stage states lie in `X`, stage inputs lie in `U`, and `(x(N|k), r) ∈ Ω`. -/
def IsMPCFeasible {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (X : Set (n → ℝ)) (U : Set (p → ℝ))
    (Ω : Set ((n → ℝ) × (m → ℝ))) (N : ℕ) (x₀ : n → ℝ) (r : m → ℝ) (u : ℕ → p → ℝ) : Prop :=
  (∀ s < N, mpcPredState sys x₀ u s ∈ X ∧ u s ∈ U) ∧ (mpcPredState sys x₀ u N, r) ∈ Ω

/-- Definitional unfolding of `IsMPCFeasible`. -/
theorem isMPCFeasible_def {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (X : Set (n → ℝ)) (U : Set (p → ℝ))
    (Ω : Set ((n → ℝ) × (m → ℝ))) (N : ℕ) (x₀ : n → ℝ) (r : m → ℝ) (u : ℕ → p → ℝ) :
    IsMPCFeasible sys X U Ω N x₀ r u =
      ((∀ s < N, mpcPredState sys x₀ u s ∈ X ∧ u s ∈ U) ∧ (mpcPredState sys x₀ u N, r) ∈ Ω) := rfl

/-- Equivalence characterization of `IsMPCFeasible`. -/
@[simp, grind =]
lemma isMPCFeasible_iff {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} {N : ℕ} {x₀ : n → ℝ} {r : m → ℝ} {u : ℕ → p → ℝ} :
    IsMPCFeasible sys X U Ω N x₀ r u ↔
      (∀ s < N, mpcPredState sys x₀ u s ∈ X ∧ u s ∈ U) ∧ (mpcPredState sys x₀ u N, r) ∈ Ω := Iff.rfl

/-- Region of attraction of the finite-horizon MPC problem: the set of initial states `x₀`
admitting at least one feasible control sequence `u`. -/
def regionOfAttraction {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (X : Set (n → ℝ)) (U : Set (p → ℝ))
    (Ω : Set ((n → ℝ) × (m → ℝ))) (N : ℕ) (r : m → ℝ) : Set (n → ℝ) :=
  {x₀ | ∃ u, IsMPCFeasible sys X U Ω N x₀ r u}

/-- Definitional unfolding of `regionOfAttraction`. -/
theorem regionOfAttraction_def {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (X : Set (n → ℝ)) (U : Set (p → ℝ))
    (Ω : Set ((n → ℝ) × (m → ℝ))) (N : ℕ) (r : m → ℝ) :
    regionOfAttraction sys X U Ω N r = {x₀ | ∃ u, IsMPCFeasible sys X U Ω N x₀ r u} := rfl

/-- Membership characterization for `regionOfAttraction`. -/
@[simp, grind =]
lemma mem_regionOfAttraction_iff {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} {N : ℕ} {r : m → ℝ} {x₀ : n → ℝ} :
    x₀ ∈ regionOfAttraction sys X U Ω N r ↔ ∃ u, IsMPCFeasible sys X U Ω N x₀ r u := Iff.rfl

/-- Global optimality predicate for the finite-horizon MPC problem. -/
def IsMPCOptimal {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (X : Set (n → ℝ)) (U : Set (p → ℝ))
    (Ω : Set ((n → ℝ) × (m → ℝ))) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ) (r : m → ℝ) (uStar : ℕ → p → ℝ) : Prop :=
  IsMPCFeasible sys X U Ω N x₀ r uStar ∧
    ∀ u, IsMPCFeasible sys X U Ω N x₀ r u →
      mpcCost sys Qx Qu QN N x₀ xr ur uStar ≤ mpcCost sys Qx Qu QN N x₀ xr ur u

/-- Definitional unfolding of `IsMPCOptimal`. -/
theorem isMPCOptimal_def {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (X : Set (n → ℝ)) (U : Set (p → ℝ))
    (Ω : Set ((n → ℝ) × (m → ℝ))) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ) (r : m → ℝ) (uStar : ℕ → p → ℝ) :
    IsMPCOptimal sys X U Ω Qx Qu QN N x₀ xr ur r uStar =
      (IsMPCFeasible sys X U Ω N x₀ r uStar ∧
        ∀ u, IsMPCFeasible sys X U Ω N x₀ r u →
          mpcCost sys Qx Qu QN N x₀ xr ur uStar ≤ mpcCost sys Qx Qu QN N x₀ xr ur u) := rfl

/-- Equivalence characterization of `IsMPCOptimal`. -/
@[simp, grind =]
lemma isMPCOptimal_iff {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ}
    {QN : Matrix n n ℝ} {N : ℕ} {x₀ xr : n → ℝ} {ur : p → ℝ} {r : m → ℝ}
    {uStar : ℕ → p → ℝ} :
    IsMPCOptimal sys X U Ω Qx Qu QN N x₀ xr ur r uStar ↔
      IsMPCFeasible sys X U Ω N x₀ r uStar ∧
        ∀ u, IsMPCFeasible sys X U Ω N x₀ r u →
          mpcCost sys Qx Qu QN N x₀ xr ur uStar ≤ mpcCost sys Qx Qu QN N x₀ xr ur u := Iff.rfl

private lemma isMPCFeasible_convex_comb {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} {r : m → ℝ}
    (hX : Convex ℝ X) (hU : Convex ℝ U) (hΩ : Convex ℝ {x | (x, r) ∈ Ω})
    {N : ℕ} {x₁ x₂ : n → ℝ} {u₁ u₂ : ℕ → p → ℝ}
    (h₁ : IsMPCFeasible sys X U Ω N x₁ r u₁) (h₂ : IsMPCFeasible sys X U Ω N x₂ r u₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsMPCFeasible sys X U Ω N (a • x₁ + b • x₂) r (a • u₁ + b • u₂) := by
  rw [isMPCFeasible_iff] at h₁ h₂ ⊢
  refine ⟨fun s hs ↦ ⟨?_, hU (h₁.1 s hs).2 (h₂.1 s hs).2 ha hb hab⟩, ?_⟩
  · rw [mpcPredState_convex_comb]
    exact hX (h₁.1 s hs).1 (h₂.1 s hs).1 ha hb hab
  · change mpcPredState sys (a • x₁ + b • x₂) (a • u₁ + b • u₂) N ∈ {x | (x, r) ∈ Ω}
    rw [mpcPredState_convex_comb]
    exact hΩ h₁.2 h₂.2 ha hb hab

/-- Convexity of the MPC feasible control set at a fixed initial state `x₀`. -/
theorem convex_mpcFeasibleSet {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} (N : ℕ) (x₀ : n → ℝ) {r : m → ℝ}
    (hX : Convex ℝ X) (hU : Convex ℝ U) (hΩ : Convex ℝ {x | (x, r) ∈ Ω}) :
    Convex ℝ {u : ℕ → p → ℝ | IsMPCFeasible sys X U Ω N x₀ r u} := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  have hx₀ : a • x₀ + b • x₀ = x₀ := by rw [← add_smul, hab, one_smul]
  have hcomb := isMPCFeasible_convex_comb sys hX hU hΩ hu₁ hu₂ ha hb hab
  rwa [hx₀] at hcomb

/-- Convexity of the MPC region of attraction `regionOfAttraction sys X U Ω N r`. -/
theorem convex_regionOfAttraction {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} (N : ℕ) {r : m → ℝ}
    (hX : Convex ℝ X) (hU : Convex ℝ U) (hΩ : Convex ℝ {x | (x, r) ∈ Ω}) :
    Convex ℝ (regionOfAttraction sys X U Ω N r) := by
  rintro x₁ ⟨u₁, hu₁⟩ x₂ ⟨u₂, hu₂⟩ a b ha hb hab
  exact ⟨a • u₁ + b • u₂, isMPCFeasible_convex_comb sys hX hU hΩ hu₁ hu₂ ha hb hab⟩

private def unstackFinControl {p : Type*} (N : ℕ) (v : Fin N → p → ℝ) (s : ℕ) : p → ℝ :=
  PaperLib.Optimization.unstackControl N (fun q ↦ v q.1 q.2) s

private lemma unstackFinControl_apply_of_lt {p : Type*} {N : ℕ} (v : Fin N → p → ℝ)
    {s : ℕ} (hs : s < N) : unstackFinControl N v s = v ⟨s, hs⟩ := by
  simp [unstackFinControl, PaperLib.Optimization.unstackControl_apply_of_lt _ hs]

private lemma unstackFinControl_apply_of_ge {p : Type*} {N : ℕ} (v : Fin N → p → ℝ)
    {s : ℕ} (hs : N ≤ s) : unstackFinControl N v s = 0 := by
  simp [unstackFinControl, PaperLib.Optimization.unstackControl_apply_of_ge _ hs]

private lemma continuous_unstackFinControl {p : Type*} (N s : ℕ) :
    Continuous (fun v : Fin N → p → ℝ ↦ unstackFinControl N v s) := by
  by_cases hs : s < N
  · have heq : (fun v : Fin N → p → ℝ ↦ unstackFinControl N v s) =
        fun v ↦ v (⟨s, hs⟩ : Fin N) := funext fun v ↦ unstackFinControl_apply_of_lt v hs
    exact heq ▸ continuous_apply (⟨s, hs⟩ : Fin N)
  · have heq : (fun v : Fin N → p → ℝ ↦ unstackFinControl N v s) = fun _ ↦ 0 :=
      funext fun v ↦ unstackFinControl_apply_of_ge v (Nat.le_of_not_lt hs)
    exact heq ▸ continuous_const

/-- Existence of a globally optimal MPC control sequence for any initial state in the region of
attraction when `X` is closed, `U` is compact, and the terminal slice `{x | (x, r) ∈ Ω}` is closed.
-/
theorem exists_mpcOptimal_of_mem_regionOfAttraction {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) {x₀ : n → ℝ} (xr : n → ℝ) (ur : p → ℝ) {r : m → ℝ}
    (hX : IsClosed X) (hU : IsCompact U) (hΩ : IsClosed {x | (x, r) ∈ Ω})
    (hx₀ : x₀ ∈ regionOfAttraction sys X U Ω N r) :
    ∃ uStar : ℕ → p → ℝ, IsMPCOptimal sys X U Ω Qx Qu QN N x₀ xr ur r uStar := by
  have hcont_state : ∀ s : ℕ,
      Continuous (fun v : Fin N → p → ℝ ↦ mpcPredState sys x₀ (unstackFinControl N v) s) := by
    intro s; induction s with
    | zero => simpa only [mpcPredState_zero] using continuous_const
    | succ s ih =>
      simp only [mpcPredState_succ]
      exact (continuous_mulVec_comp sys.A ih).add
        (continuous_mulVec_comp sys.B (continuous_unstackFinControl N s))
  let K₀ : Set (Fin N → p → ℝ) := Set.univ.pi fun _ : Fin N ↦ U
  let F : Set (Fin N → p → ℝ) :=
    {v | (∀ s : Fin N, mpcPredState sys x₀ (unstackFinControl N v) s.1 ∈ X) ∧
      (mpcPredState sys x₀ (unstackFinControl N v) N, r) ∈ Ω}
  have hF : IsClosed F := by
    have hF1 : IsClosed {v : Fin N → p → ℝ |
        ∀ s : Fin N, mpcPredState sys x₀ (unstackFinControl N v) s.1 ∈ X} := by
      rw [Set.ofPred_forall]; exact isClosed_iInter fun s : Fin N ↦ hX.preimage (hcont_state s.1)
    exact hF1.inter (hΩ.preimage (hcont_state N))
  have hK : IsCompact (K₀ ∩ F) := (isCompact_univ_pi fun _ ↦ hU).inter_right hF
  have hmem_iff : ∀ u : ℕ → p → ℝ, IsMPCFeasible sys X U Ω N x₀ r u →
      (fun s : Fin N ↦ u s.1) ∈ K₀ ∩ F := by
    intro u hu; let v : Fin N → p → ℝ := fun s ↦ u s.1
    have hstate : ∀ s ≤ N, mpcPredState sys x₀ (unstackFinControl N v) s =
        mpcPredState sys x₀ u s := fun s hs ↦
      mpcPredState_congr sys x₀ fun k hk ↦ unstackFinControl_apply_of_lt v (lt_of_lt_of_le hk hs)
    refine ⟨Set.mem_univ_pi.mpr fun s ↦ (hu.1 s.1 s.2).2, ⟨fun s ↦ ?_, ?_⟩⟩
    · rw [hstate s.1 s.2.le]; exact (hu.1 s.1 s.2).1
    · rw [hstate N le_rfl]; exact hu.2
  obtain ⟨u₀, hu₀⟩ := mem_regionOfAttraction_iff.mp hx₀
  let J : (Fin N → p → ℝ) → ℝ :=
    fun v ↦ mpcCost sys Qx Qu QN N x₀ xr ur (unstackFinControl N v)
  have hJ : Continuous J := by
    simp only [J, mpcCost_def]
    exact ((continuous_finsetSum _ fun s _ ↦
      continuous_quadWeightNormSq_comp Qx ((hcont_state s).sub continuous_const)).add
      (continuous_finsetSum _ fun s _ ↦
        continuous_quadWeightNormSq_comp Qu
          ((continuous_unstackFinControl N s).sub continuous_const))).add
      (continuous_quadWeightNormSq_comp QN ((hcont_state N).sub continuous_const))
  obtain ⟨vStar, hvStar_mem, hvStar_min⟩ :=
    hK.exists_isMinOn ⟨fun s : Fin N ↦ u₀ s.1, hmem_iff u₀ hu₀⟩ hJ.continuousOn
  refine ⟨unstackFinControl N vStar, ⟨fun s hs ↦ ⟨hvStar_mem.2.1 ⟨s, hs⟩, ?_⟩, hvStar_mem.2.2⟩,
    fun u hu ↦ ?_⟩
  · rw [unstackFinControl_apply_of_lt vStar hs]
    exact Set.mem_univ_pi.mp hvStar_mem.1 ⟨s, hs⟩
  · have hcongr : J (fun s : Fin N ↦ u s.1) = mpcCost sys Qx Qu QN N x₀ xr ur u :=
      mpcCost_congr sys Qx Qu QN N x₀ xr ur fun s hs ↦
        unstackFinControl_apply_of_lt (fun k : Fin N ↦ u k.1) hs
    exact hcongr ▸ hvStar_min (hmem_iff u hu)

/-- Uniqueness of optimal MPC control inputs on the prediction horizon `s < N` when `Qu` is
positive definite and `Qx`, `QN` are positive semidefinite over convex constraint sets. -/
theorem mpcOptimal_unique_on_horizon {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ} {QN : Matrix n n ℝ}
    (hQx : Qx.PosSemidef) (hQu : Qu.PosDef) (hQN : QN.PosSemidef)
    {r : m → ℝ} (hX : Convex ℝ X) (hU : Convex ℝ U) (hΩ : Convex ℝ {x | (x, r) ∈ Ω})
    {N : ℕ} {x₀ xr : n → ℝ} {ur : p → ℝ} {u₁ u₂ : ℕ → p → ℝ}
    (hu₁ : IsMPCOptimal sys X U Ω Qx Qu QN N x₀ xr ur r u₁)
    (hu₂ : IsMPCOptimal sys X U Ω Qx Qu QN N x₀ xr ur r u₂) :
    ∀ s < N, u₁ s = u₂ s := by
  intro s hs
  have hu_mid : IsMPCFeasible sys X U Ω N x₀ r ((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂) :=
    convex_mpcFeasibleSet sys N x₀ (r := r) hX hU hΩ hu₁.1 hu₂.1
      (by norm_num) (by norm_num) (by norm_num)
  have hcost1 := hu₁.2 _ hu_mid; have hcost2 := hu₂.2 _ hu_mid
  have hcomb := mpcCost_convex_combo_eq sys hQx.isHermitian.isSymm hQu.isHermitian.isSymm
    hQN.isHermitian.isSymm N x₀ xr ur u₁ u₂ (by norm_num : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1)
  have hsingle : quadWeightNormSq Qu (u₁ s - u₂ s) ≤
      ∑ k ∈ Finset.range N, quadWeightNormSq Qu (u₁ k - u₂ k) :=
    Finset.single_le_sum (f := fun k ↦ quadWeightNormSq Qu (u₁ k - u₂ k))
      (fun k _ ↦ quadWeightNormSq_nonneg hQu.posSemidef _) (Finset.mem_range.mpr hs)
  have h1 : 0 ≤ ∑ k ∈ Finset.range N,
      quadWeightNormSq Qx (mpcPredState sys x₀ u₁ k - mpcPredState sys x₀ u₂ k) :=
    Finset.sum_nonneg fun k _ ↦ quadWeightNormSq_nonneg hQx _
  have h3 : 0 ≤ quadWeightNormSq QN (mpcPredState sys x₀ u₁ N - mpcPredState sys x₀ u₂ N) :=
    quadWeightNormSq_nonneg hQN _
  have hq_le : quadWeightNormSq Qu (u₁ s - u₂ s) ≤ 0 := by linarith
  by_contra hne
  exact absurd (quadWeightNormSq_pos hQu (sub_ne_zero.mpr hne)) (not_lt.mpr hq_le)

end MPCProblem

/-! ### 2. Discrete Algebraic Riccati Equation (DARE) and Terminal Control Law -/

section DARETerminal

/-- Discrete Algebraic Riccati Equation (DARE) operator
$\mathcal{T}(Q_N) = A^\top Q_N A - (A^\top Q_N B)(Q_u + B^\top Q_N B)^{-1}(B^\top Q_N A) + Q_x$. -/
noncomputable def dareOperator {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) : Matrix n n ℝ :=
  sys.Aᵀ * QN * sys.A -
    (sys.Aᵀ * QN * sys.B) * (Qu + sys.Bᵀ * QN * sys.B)⁻¹ * (sys.Bᵀ * QN * sys.A) + Qx

/-- Definitional unfolding of `dareOperator`. -/
theorem dareOperator_def {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ) (QN : Matrix n n ℝ) :
    dareOperator sys Qx Qu QN =
      sys.Aᵀ * QN * sys.A -
        (sys.Aᵀ * QN * sys.B) * (Qu + sys.Bᵀ * QN * sys.B)⁻¹ * (sys.Bᵀ * QN * sys.A) + Qx := rfl

/-- Entrywise evaluation of `dareOperator`. -/
@[simp, grind =]
lemma dareOperator_apply {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (i j : n) :
    dareOperator sys Qx Qu QN i j =
      (sys.Aᵀ * QN * sys.A -
        (sys.Aᵀ * QN * sys.B) * (Qu + sys.Bᵀ * QN * sys.B)⁻¹ * (sys.Bᵀ * QN * sys.A) + Qx) i j :=
  rfl

/-- Predicate asserting that `QN` satisfies the Discrete Algebraic Riccati Equation
$Q_N = \mathcal{T}(Q_N)$. -/
def IsDARE {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) : Prop := QN = dareOperator sys Qx Qu QN

/-- Definitional unfolding of `IsDARE`. -/
theorem isDARE_def {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ) (QN : Matrix n n ℝ) :
    IsDARE sys Qx Qu QN = (QN = dareOperator sys Qx Qu QN) := rfl

/-- Equivalence characterization of `IsDARE`. -/
@[simp, grind =]
lemma isDARE_iff {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    {sys : DiscreteLTISystem n p m} {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ}
    {QN : Matrix n n ℝ} : IsDARE sys Qx Qu QN ↔ QN = dareOperator sys Qx Qu QN := Iff.rfl

/-- Terminal LQR state-feedback gain matrix
$K = -(Q_u + B^\top Q_N B)^{-1} B^\top Q_N A$. -/
noncomputable def terminalGain {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) (Qu : Matrix p p ℝ) (QN : Matrix n n ℝ) : Matrix p n ℝ :=
  -(Qu + sys.Bᵀ * QN * sys.B)⁻¹ * (sys.Bᵀ * QN * sys.A)

/-- Definitional unfolding of `terminalGain`. -/
theorem terminalGain_def {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) (Qu : Matrix p p ℝ) (QN : Matrix n n ℝ) :
    terminalGain sys Qu QN = -(Qu + sys.Bᵀ * QN * sys.B)⁻¹ * (sys.Bᵀ * QN * sys.A) := rfl

/-- Entrywise evaluation of `terminalGain`. -/
@[simp, grind =]
lemma terminalGain_apply {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) (Qu : Matrix p p ℝ) (QN : Matrix n n ℝ) (i : p) (j : n) :
    terminalGain sys Qu QN i j =
      (-(Qu + sys.Bᵀ * QN * sys.B)⁻¹ * (sys.Bᵀ * QN * sys.A)) i j := rfl

/-- Affine terminal state-feedback control law
$\kappa(x, r) = \bar{\mathbf{u}}_r + K (x - \bar{\mathbf{x}}_r)$. -/
def terminalControlLaw {n p : Type*} [Fintype n]
    (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ) (x : n → ℝ) : p → ℝ := ur + K *ᵥ (x - xr)

/-- Definitional unfolding of `terminalControlLaw`. -/
theorem terminalControlLaw_def {n p : Type*} [Fintype n]
    (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ) (x : n → ℝ) :
    terminalControlLaw K xr ur x = ur + K *ᵥ (x - xr) := rfl

/-- Pointwise evaluation of `terminalControlLaw`. -/
@[simp, grind =]
lemma terminalControlLaw_apply {n p : Type*} [Fintype n]
    (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ) (x : n → ℝ) :
    terminalControlLaw K xr ur x = ur + K *ᵥ (x - xr) := rfl

/-- Exact agreement between `dareOperator sys Qx Qu QN` and `Matrix.riccatiStep`. -/
theorem dareOperator_eq_riccatiStep {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ) (QN : Matrix n n ℝ) :
    dareOperator sys Qx Qu QN = Matrix.riccatiStep sys.A sys.B Qx Qu QN := by
  rw [dareOperator_def, Matrix.riccatiStep_def, Matrix.lqrControlHessian_def]
  simp only [Matrix.mul_assoc]; abel

/-- Equivalence between `IsDARE sys Qx Qu QN` and the fixed-point equation
`Matrix.riccatiStep sys.A sys.B Qx Qu QN = QN`. -/
theorem isDARE_iff_riccatiStep {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    {sys : DiscreteLTISystem n p m} {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ}
    {QN : Matrix n n ℝ} : IsDARE sys Qx Qu QN ↔ Matrix.riccatiStep sys.A sys.B Qx Qu QN = QN := by
  rw [isDARE_iff, dareOperator_eq_riccatiStep, eq_comm]

/-- Exact sign relation `terminalGain sys Qu QN = -Matrix.lqrGain sys.A sys.B Qu QN`. -/
theorem terminalGain_eq_neg_lqrGain {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) (Qu : Matrix p p ℝ) (QN : Matrix n n ℝ) :
    terminalGain sys Qu QN = -Matrix.lqrGain sys.A sys.B Qu QN := by
  rw [terminalGain_def, Matrix.lqrGain_def, Matrix.lqrControlHessian_def, Matrix.neg_mul]

/-- Closed-loop state error transition under `terminalControlLaw K xr ur` relative to a
steady-state configuration `(r, xr, ur)`. -/
theorem closedLoop_terminalControlLaw_sub {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur) (K : Matrix p n ℝ) (x : n → ℝ) :
    sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x - xr =
      (sys.A + sys.B * K) *ᵥ (x - xr) := by
  rw [terminalControlLaw_apply]
  conv_lhs => arg 2; rw [hss.1]
  simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  abel

/-- Closed-loop Stein identity satisfied by any positive semidefinite DARE solution `QN` and its
associated terminal gain `K = terminalGain sys Qu QN`. -/
theorem steinLinearMap_closedLoop_of_isDARE {n p m : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] (sys : DiscreteLTISystem n p m)
    {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ} {QN : Matrix n n ℝ}
    (hQx : Qx.PosSemidef) (hQu : Qu.PosDef) (hQN : QN.PosSemidef)
    (hdare : IsDARE sys Qx Qu QN) :
    Matrix.steinLinearMap (sys.A + sys.B * terminalGain sys Qu QN) QN =
      Qx + (terminalGain sys Qu QN)ᵀ * Qu * terminalGain sys Qu QN := by
  have hcl : sys.A + sys.B * terminalGain sys Qu QN =
      sys.A - sys.B * Matrix.lqrGain sys.A sys.B Qu QN := by
    rw [terminalGain_eq_neg_lqrGain, Matrix.mul_neg, sub_eq_add_neg]
  have hquad : (terminalGain sys Qu QN)ᵀ * Qu * terminalGain sys Qu QN =
      (Matrix.lqrGain sys.A sys.B Qu QN)ᵀ * Qu * Matrix.lqrGain sys.A sys.B Qu QN := by
    simp only [terminalGain_eq_neg_lqrGain, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg]
  rw [hcl, hquad]
  exact Matrix.steinLinearMap_of_dare hQx hQu hQN (isDARE_iff_riccatiStep.mp hdare)

/-- Any positive semidefinite DARE solution `QN` with `K = terminalGain sys Qu QN` satisfies
the terminal Stein Lyapunov matrix inequality with equality. -/
theorem posSemidef_steinLinearMap_sub_of_isDARE {n p m : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] (sys : DiscreteLTISystem n p m)
    {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ} {QN : Matrix n n ℝ}
    (hQx : Qx.PosSemidef) (hQu : Qu.PosDef) (hQN : QN.PosSemidef) (hdare : IsDARE sys Qx Qu QN) :
    (Matrix.steinLinearMap (sys.A + sys.B * terminalGain sys Qu QN) QN -
      (Qx + (terminalGain sys Qu QN)ᵀ * Qu * terminalGain sys Qu QN)).PosSemidef := by
  rw [steinLinearMap_closedLoop_of_isDARE sys hQx hQu hQN hdare, sub_self]
  exact Matrix.PosSemidef.zero

/-- Existence and uniqueness of the positive-definite stabilizing DARE solution `QN` and Schur
stabilizing terminal gain `terminalGain sys Qu QN` for any controllable pair `(sys.A, sys.B)`
with `Qx.PosDef` and `Qu.PosDef`. -/
theorem existsUnique_stabilizingDARE_of_isControllable {n p m : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ}
    (hctrl : Matrix.IsControllable sys.A sys.B) (hQx : Qx.PosDef) (hQu : Qu.PosDef) :
    ∃! QN : Matrix n n ℝ,
      QN.PosDef ∧ IsDARE sys Qx Qu QN ∧
        (sys.A + sys.B * terminalGain sys Qu QN).IsSchurStable := by
  let QNstar : Matrix n n ℝ := Matrix.loewnerLim (Matrix.riccatiIter sys.A sys.B Qx Qu 0)
  obtain ⟨hQNstar_psd, hdare_step⟩ :=
    Matrix.riccatiStep_loewnerLim_riccatiIter hQx.posSemidef hQu hctrl.isStabilizable
  have hdare : IsDARE sys Qx Qu QNstar := isDARE_iff_riccatiStep.mpr hdare_step
  let Kstar : Matrix p n ℝ := terminalGain sys Qu QNstar
  have hKstar_quad : (Kstarᵀ * Qu * Kstar).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hQu.posSemidef.conjTranspose_mul_mul_same Kstar
  have hcl_psd :
      ((sys.A + sys.B * Kstar)ᵀ * QNstar * (sys.A + sys.B * Kstar)).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hQNstar_psd.conjTranspose_mul_mul_same _
  have hQNstar_pos : QNstar.PosDef := by
    have hj := Matrix.riccatiStep_eq_joseph sys.A sys.B hQx.posSemidef hQu hQNstar_psd
    rw [hdare_step] at hj
    have hj' : QNstar = Qx + Kstarᵀ * Qu * Kstar +
        (sys.A + sys.B * Kstar)ᵀ * QNstar * (sys.A + sys.B * Kstar) := by
      simpa [Kstar, terminalGain_eq_neg_lqrGain, Matrix.transpose_neg, Matrix.neg_mul,
        Matrix.mul_neg, sub_eq_add_neg] using hj
    rw [hj']
    exact (hQx.add_posSemidef hKstar_quad).add_posSemidef hcl_psd
  have hstein := steinLinearMap_closedLoop_of_isDARE sys hQx.posSemidef hQu hQNstar_psd hdare
  have hstab_cl : (sys.A + sys.B * Kstar).IsSchurStable :=
    Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
      ⟨QNstar, Qx + Kstarᵀ * Qu * Kstar, hQNstar_pos, hQx.add_posSemidef hKstar_quad, hstein⟩
  refine ⟨QNstar, ⟨hQNstar_pos, hdare, hstab_cl⟩, fun QN ⟨hQN_pos, hQN_dare, hQN_stab⟩ ↦ ?_⟩
  have h1 : Matrix.IsStabilizingDARE sys.A sys.B Qx Qu QN := by
    rw [Matrix.isStabilizingDARE_iff]
    refine ⟨hQN_pos.posSemidef, isDARE_iff_riccatiStep.mp hQN_dare, ?_⟩
    simpa [terminalGain_eq_neg_lqrGain, Matrix.mul_neg, sub_eq_add_neg] using hQN_stab
  have h2 : Matrix.IsStabilizingDARE sys.A sys.B Qx Qu QNstar := by
    rw [Matrix.isStabilizingDARE_iff]
    refine ⟨hQNstar_psd, hdare_step, ?_⟩
    simpa [Kstar, terminalGain_eq_neg_lqrGain, Matrix.mul_neg, sub_eq_add_neg] using hstab_cl
  exact Matrix.eq_of_isStabilizingDARE hQx.posSemidef hQu h1 h2

end DARETerminal

/-! ### 3. Warm Starting, Acceptance/Rejection, and Closed-Loop REAP Stability -/

section WarmStartAndAR

/-- Warm-started control sequence obtained by shifting `u` backward by one step on
`0 ≤ s < N - 1` and appending the terminal control law `terminalControlLaw K xr ur xN` at
`s ≥ N - 1`. -/
def warmStartControl {n p : Type*} [Fintype n]
    (N : ℕ) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ) (xN : n → ℝ)
    (u : ℕ → p → ℝ) (s : ℕ) : p → ℝ :=
  if s < N - 1 then u (s + 1) else terminalControlLaw K xr ur xN

/-- Definitional unfolding of `warmStartControl`. -/
theorem warmStartControl_def {n p : Type*} [Fintype n]
    (N : ℕ) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ) (xN : n → ℝ) (u : ℕ → p → ℝ) :
    warmStartControl N K xr ur xN u =
      fun s ↦ if s < N - 1 then u (s + 1) else terminalControlLaw K xr ur xN := rfl

/-- Pointwise evaluation of `warmStartControl`. -/
@[simp, grind =]
lemma warmStartControl_apply {n p : Type*} [Fintype n]
    (N : ℕ) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ) (xN : n → ℝ) (u : ℕ → p → ℝ) (s : ℕ) :
    warmStartControl N K xr ur xN u s =
      if s < N - 1 then u (s + 1) else terminalControlLaw K xr ur xN := rfl

lemma warmStartControl_of_lt {n p : Type*} [Fintype n] (N : ℕ) (K : Matrix p n ℝ)
    (xr : n → ℝ) (ur : p → ℝ) (xN : n → ℝ) (u : ℕ → p → ℝ) {s : ℕ} (hs : s < N - 1) :
    warmStartControl N K xr ur xN u s = u (s + 1) := ite_eq_left_iff.mpr fun h ↦ (h hs).elim

lemma warmStartControl_of_ge {n p : Type*} [Fintype n] (N : ℕ) (K : Matrix p n ℝ)
    (xr : n → ℝ) (ur : p → ℝ) (xN : n → ℝ) (u : ℕ → p → ℝ) {s : ℕ} (hs : N - 1 ≤ s) :
    warmStartControl N K xr ur xN u s = terminalControlLaw K xr ur xN :=
  ite_eq_right_iff.mpr fun h ↦ (Nat.not_lt.mpr hs h).elim

private lemma mpcPredState_warmStartControl_le {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (N : ℕ) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (x₀ : n → ℝ) (u : ℕ → p → ℝ) {s : ℕ} (hs : s ≤ N - 1) :
    mpcPredState sys (sys.A *ᵥ x₀ + sys.B *ᵥ u 0)
        (warmStartControl N K xr ur (mpcPredState sys x₀ u N) u) s =
      mpcPredState sys x₀ u (s + 1) := by
  induction s with
  | zero => rw [mpcPredState_zero, zero_add, mpcPredState_succ, mpcPredState_zero]
  | succ s ih =>
    rw [mpcPredState_succ, ih (Nat.le_of_succ_le hs), warmStartControl_of_lt N K xr ur _ u hs]; rfl

private lemma mpcPredState_warmStartControl_terminal {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {N : ℕ} (hN : 0 < N)
    (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ) (x₀ : n → ℝ) (u : ℕ → p → ℝ) :
    mpcPredState sys (sys.A *ᵥ x₀ + sys.B *ᵥ u 0)
        (warmStartControl N K xr ur (mpcPredState sys x₀ u N) u) N =
      sys.A *ᵥ mpcPredState sys x₀ u N +
        sys.B *ᵥ terminalControlLaw K xr ur (mpcPredState sys x₀ u N) := by
  have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN
  conv_lhs => arg 4; rw [← hN1]
  rw [mpcPredState_succ,
    mpcPredState_warmStartControl_le sys N K xr ur x₀ u (le_rfl : N - 1 ≤ N - 1), hN1,
    warmStartControl_of_ge N K xr ur _ u (le_rfl : N - 1 ≤ N - 1)]

/-- Recursive feasibility of warm starting: if `u` is feasible from `x₀`, `Ω` is positively
invariant under `x ↦ A x + B κ(x, r)` inside `X`, and `κ(x, r) ∈ U` on `Ω`, then
`warmStartControl` is feasible from the successor state `A x₀ + B u(0)`. -/
theorem isMPCFeasible_warmStartControl {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} {N : ℕ} (hN : 0 < N)
    (K : Matrix p n ℝ) {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hinv : Dynamics.IsPositiveInvariantSet
      (fun x ↦ sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x) X {x | (x, r) ∈ Ω})
    (htermU : ∀ x, (x, r) ∈ Ω → terminalControlLaw K xr ur x ∈ U)
    {x₀ : n → ℝ} {u : ℕ → p → ℝ} (hfeas : IsMPCFeasible sys X U Ω N x₀ r u) :
    IsMPCFeasible sys X U Ω N (sys.A *ᵥ x₀ + sys.B *ᵥ u 0) r
      (warmStartControl N K xr ur (mpcPredState sys x₀ u N) u) := by
  rw [isMPCFeasible_iff] at hfeas ⊢
  refine ⟨fun s hs ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [mpcPredState_warmStartControl_le sys N K xr ur x₀ u (Nat.le_pred_of_lt hs)]
    by_cases hs_lt : s < N - 1
    · exact (hfeas.1 (s + 1) (by omega)).1
    · have hs_eq : s + 1 = N := by omega
      exact hs_eq ▸ hinv.subset hfeas.2
  · by_cases hs_lt : N - 1 ≤ s
    · rw [warmStartControl_of_ge N K xr ur _ u hs_lt]; exact htermU _ hfeas.2
    · rw [warmStartControl_of_lt N K xr ur _ u (Nat.lt_of_not_le hs_lt)]
      exact (hfeas.1 (s + 1) (by omega)).2
  · change mpcPredState sys (sys.A *ᵥ x₀ + sys.B *ᵥ u 0)
        (warmStartControl N K xr ur (mpcPredState sys x₀ u N) u) N ∈ {x | (x, r) ∈ Ω}
    rw [mpcPredState_warmStartControl_terminal sys hN K xr ur x₀ u]; exact hinv.mapsTo hfeas.2

private lemma mpcCost_warmStartControl_sub_stein {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) {N : ℕ} (hN : 0 < N) {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur) (K : Matrix p n ℝ) (x₀ : n → ℝ) (u : ℕ → p → ℝ) :
    mpcCost sys Qx Qu QN N (sys.A *ᵥ x₀ + sys.B *ᵥ u 0) xr ur
        (warmStartControl N K xr ur (mpcPredState sys x₀ u N) u) =
      mpcCost sys Qx Qu QN N x₀ xr ur u - quadWeightNormSq Qx (x₀ - xr) -
        quadWeightNormSq Qu (u 0 - ur) -
        quadWeightNormSq
          (Matrix.steinLinearMap (sys.A + sys.B * K) QN - (Qx + Kᵀ * Qu * K))
          (mpcPredState sys x₀ u N - xr) := by
  let x₀' : n → ℝ := sys.A *ᵥ x₀ + sys.B *ᵥ u 0
  let xN : n → ℝ := mpcPredState sys x₀ u N
  let uWarm : ℕ → p → ℝ := warmStartControl N K xr ur xN u
  let e : ℕ → n → ℝ := fun s ↦ mpcPredState sys x₀ u s - xr
  let v : ℕ → p → ℝ := fun s ↦ u s - ur
  have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hstate_sum :
      (∑ s ∈ Finset.range N, quadWeightNormSq Qx (mpcPredState sys x₀' uWarm s - xr)) =
        (∑ s ∈ Finset.range (N - 1), quadWeightNormSq Qx (e (s + 1))) +
          quadWeightNormSq Qx (e N) := by
    have hcongr :
        (∑ s ∈ Finset.range N, quadWeightNormSq Qx (mpcPredState sys x₀' uWarm s - xr)) =
          ∑ s ∈ Finset.range N, quadWeightNormSq Qx (e (s + 1)) :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [mpcPredState_warmStartControl_le sys N K xr ur x₀ u
          (Nat.le_pred_of_lt (Finset.mem_range.mp hs))]
    rw [hcongr]; nth_rw 1 [← hN1]; rw [Finset.sum_range_succ, hN1]
  have hinput_sum :
      (∑ s ∈ Finset.range N, quadWeightNormSq Qu (uWarm s - ur)) =
        (∑ s ∈ Finset.range (N - 1), quadWeightNormSq Qu (v (s + 1))) +
          quadWeightNormSq Qu (K *ᵥ e N) := by
    nth_rw 1 [← hN1]; rw [Finset.sum_range_succ]
    have hcongr : (∑ s ∈ Finset.range (N - 1), quadWeightNormSq Qu (uWarm s - ur)) =
        ∑ s ∈ Finset.range (N - 1), quadWeightNormSq Qu (v (s + 1)) :=
      Finset.sum_congr rfl fun s hs ↦ by
        dsimp only [uWarm]; rw [warmStartControl_of_lt N K xr ur xN u (Finset.mem_range.mp hs)]
    have hlast : uWarm (N - 1) - ur = K *ᵥ e N := by
      dsimp only [uWarm]
      rw [warmStartControl_of_ge N K xr ur xN u le_rfl, terminalControlLaw_apply,
        add_sub_cancel_left]
    rw [hcongr, hlast]
  have hterm : quadWeightNormSq QN (mpcPredState sys x₀' uWarm N - xr) =
      quadWeightNormSq QN ((sys.A + sys.B * K) *ᵥ e N) := by
    rw [mpcPredState_warmStartControl_terminal sys hN K xr ur x₀ u,
      closedLoop_terminalControlLaw_sub hss K xN]
  have horig_state : (∑ s ∈ Finset.range N, quadWeightNormSq Qx (e s)) =
      quadWeightNormSq Qx (x₀ - xr) +
        ∑ s ∈ Finset.range (N - 1), quadWeightNormSq Qx (e (s + 1)) := by
    nth_rw 1 [← hN1]; rw [Finset.sum_range_succ', add_comm]; dsimp only [e]; rw [mpcPredState_zero]
  have horig_input : (∑ s ∈ Finset.range N, quadWeightNormSq Qu (v s)) =
      quadWeightNormSq Qu (u 0 - ur) +
        ∑ s ∈ Finset.range (N - 1), quadWeightNormSq Qu (v (s + 1)) := by
    nth_rw 1 [← hN1]; rw [Finset.sum_range_succ', add_comm]
  have hstein_diff :
      quadWeightNormSq Qx (e N) + quadWeightNormSq Qu (K *ᵥ e N) +
          quadWeightNormSq QN ((sys.A + sys.B * K) *ᵥ e N) =
        quadWeightNormSq QN (e N) -
          quadWeightNormSq
            (Matrix.steinLinearMap (sys.A + sys.B * K) QN - (Qx + Kᵀ * Qu * K)) (e N) := by
    rw [quadWeightNormSq_mulVec Qu K (e N), quadWeightNormSq_mulVec QN (sys.A + sys.B * K) (e N)]
    simp only [quadWeightNormSq_apply, Matrix.steinLinearMap_apply, Matrix.sub_mulVec,
      Matrix.add_mulVec, dotProduct_sub, dotProduct_add]
    ring
  rw [mpcCost_def, mpcCost_def]
  change (∑ s ∈ Finset.range N, quadWeightNormSq Qx (mpcPredState sys x₀' uWarm s - xr)) +
      (∑ s ∈ Finset.range N, quadWeightNormSq Qu (uWarm s - ur)) +
      quadWeightNormSq QN (mpcPredState sys x₀' uWarm N - xr) =
    (∑ s ∈ Finset.range N, quadWeightNormSq Qx (e s)) +
      (∑ s ∈ Finset.range N, quadWeightNormSq Qu (v s)) +
      quadWeightNormSq QN (e N) - quadWeightNormSq Qx (x₀ - xr) -
      quadWeightNormSq Qu (u 0 - ur) -
      quadWeightNormSq
        (Matrix.steinLinearMap (sys.A + sys.B * K) QN - (Qx + Kᵀ * Qu * K)) (e N)
  rw [hstate_sum, hinput_sum, hterm, horig_state, horig_input]
  linarith [hstein_diff]

/-- One-step cost decrease inequality for warm starting under the terminal Stein Lyapunov
inequality $\mathcal{L}_{A + B K}(Q_N) \succeq Q_x + K^\top Q_u K$. -/
theorem mpcCost_warmStartControl_le {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ}
    {QN : Matrix n n ℝ} {N : ℕ} (hN : 0 < N) {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur) (K : Matrix p n ℝ)
    (hLyap : (Matrix.steinLinearMap (sys.A + sys.B * K) QN - (Qx + Kᵀ * Qu * K)).PosSemidef)
    (x₀ : n → ℝ) (u : ℕ → p → ℝ) :
    mpcCost sys Qx Qu QN N (sys.A *ᵥ x₀ + sys.B *ᵥ u 0) xr ur
        (warmStartControl N K xr ur (mpcPredState sys x₀ u N) u) ≤
      mpcCost sys Qx Qu QN N x₀ xr ur u - quadWeightNormSq Qx (x₀ - xr) -
        quadWeightNormSq Qu (u 0 - ur) := by
  rw [mpcCost_warmStartControl_sub_stein sys Qx Qu QN hN hss K x₀ u]
  linarith [quadWeightNormSq_nonneg hLyap (mpcPredState sys x₀ u N - xr)]

/-- Exact one-step cost decrease identity for warm starting when `QN` solves the DARE and
`K = terminalGain sys Qu QN`. -/
theorem mpcCost_warmStartControl_eq {n p m : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (sys : DiscreteLTISystem n p m) {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ}
    {QN : Matrix n n ℝ} {N : ℕ} (hN : 0 < N) {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur) (hQx : Qx.PosSemidef) (hQu : Qu.PosDef)
    (hQN : QN.PosSemidef) (hdare : IsDARE sys Qx Qu QN)
    {K : Matrix p n ℝ} (hK : K = terminalGain sys Qu QN)
    (x₀ : n → ℝ) (u : ℕ → p → ℝ) :
    mpcCost sys Qx Qu QN N (sys.A *ᵥ x₀ + sys.B *ᵥ u 0) xr ur
        (warmStartControl N K xr ur (mpcPredState sys x₀ u N) u) =
      mpcCost sys Qx Qu QN N x₀ xr ur u - quadWeightNormSq Qx (x₀ - xr) -
        quadWeightNormSq Qu (u 0 - ur) := by
  subst hK
  rw [mpcCost_warmStartControl_sub_stein sys Qx Qu QN hN hss (terminalGain sys Qu QN) x₀ u,
    steinLinearMap_closedLoop_of_isDARE sys hQx hQu hQN hdare, sub_self,
    quadWeightNormSq_zero_matrix, sub_zero]

/-- Logic-based Acceptance/Rejection (`ARMechanism`) selector: accepts candidate `uCand` over the
warm-started sequence `uInit` if and only if `uCand` achieves a strictly smaller MPC cost. -/
noncomputable def acceptRejectSelect {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ)
    (uInit uCand : ℕ → p → ℝ) : ℕ → p → ℝ :=
  if mpcCost sys Qx Qu QN N x₀ xr ur uCand < mpcCost sys Qx Qu QN N x₀ xr ur uInit then
    uCand
  else
    uInit

/-- Definitional unfolding of `acceptRejectSelect`. -/
theorem acceptRejectSelect_def {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ) (uInit uCand : ℕ → p → ℝ) :
    acceptRejectSelect sys Qx Qu QN N x₀ xr ur uInit uCand =
      if mpcCost sys Qx Qu QN N x₀ xr ur uCand < mpcCost sys Qx Qu QN N x₀ xr ur uInit then
        uCand else uInit := rfl

/-- Pointwise evaluation of `acceptRejectSelect`. -/
@[simp, grind =]
lemma acceptRejectSelect_apply {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ) (uInit uCand : ℕ → p → ℝ) :
    acceptRejectSelect sys Qx Qu QN N x₀ xr ur uInit uCand =
      if mpcCost sys Qx Qu QN N x₀ xr ur uCand < mpcCost sys Qx Qu QN N x₀ xr ur uInit then
        uCand else uInit := rfl

/-- Feasibility preservation for `acceptRejectSelect`: if both `uInit` and `uCand` are feasible,
the selected sequence is feasible. -/
theorem isMPCFeasible_acceptRejectSelect {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ) (r : m → ℝ)
    {uInit uCand : ℕ → p → ℝ} (hInit : IsMPCFeasible sys X U Ω N x₀ r uInit)
    (hCand : IsMPCFeasible sys X U Ω N x₀ r uCand) :
    IsMPCFeasible sys X U Ω N x₀ r
      (acceptRejectSelect sys Qx Qu QN N x₀ xr ur uInit uCand) := by
  rw [acceptRejectSelect_apply]
  split_ifs
  · exact hCand
  · exact hInit

/-- Cost monotonicity of `acceptRejectSelect`: the selected sequence never has higher MPC cost
than the warm-started sequence `uInit`. -/
theorem mpcCost_acceptRejectSelect_le {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ) (uInit uCand : ℕ → p → ℝ) :
    mpcCost sys Qx Qu QN N x₀ xr ur
        (acceptRejectSelect sys Qx Qu QN N x₀ xr ur uInit uCand) ≤
      mpcCost sys Qx Qu QN N x₀ xr ur uInit := by
  rw [acceptRejectSelect_apply]
  split_ifs with hlt
  · exact hlt.le
  · exact le_rfl

/-- Closed-loop REAP trajectory `(x_k, u_k)` driven at each sampling instant `k + 1` by
warm starting `warmStartControl` followed by `acceptRejectSelect` against an arbitrary
early-terminated solver candidate generator `cand`. -/
noncomputable def reapClosedLoopTraj {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (cand : ℕ → (n → ℝ) → (ℕ → p → ℝ) → (ℕ → p → ℝ))
    (x₀ : n → ℝ) (u₀ : ℕ → p → ℝ) : ℕ → (n → ℝ) × (ℕ → p → ℝ)
  | 0 => (x₀, u₀)
  | k + 1 =>
    let prev := reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k
    let xNext := sys.A *ᵥ prev.1 + sys.B *ᵥ prev.2 0
    let uWarm := warmStartControl N K xr ur (mpcPredState sys prev.1 prev.2 N) prev.2
    (xNext, acceptRejectSelect sys Qx Qu QN N xNext xr ur uWarm (cand (k + 1) xNext uWarm))

/-- Structural recursion characterization of `reapClosedLoopTraj`. -/
theorem reapClosedLoopTraj_def {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (cand : ℕ → (n → ℝ) → (ℕ → p → ℝ) → (ℕ → p → ℝ)) (x₀ : n → ℝ) (u₀ : ℕ → p → ℝ) :
    reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ =
      Nat.rec (x₀, u₀) (fun k prev ↦
        let xNext := sys.A *ᵥ prev.1 + sys.B *ᵥ prev.2 0
        let uWarm := warmStartControl N K xr ur (mpcPredState sys prev.1 prev.2 N) prev.2
        (xNext, acceptRejectSelect sys Qx Qu QN N xNext xr ur uWarm
          (cand (k + 1) xNext uWarm))) := by
  funext k; induction k with
  | zero => rfl
  | succ k ih => simp only [reapClosedLoopTraj, ih]

/-- Initial state and control sequence of `reapClosedLoopTraj` at `k = 0`. -/
@[simp, grind =]
lemma reapClosedLoopTraj_zero {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (cand : ℕ → (n → ℝ) → (ℕ → p → ℝ) → (ℕ → p → ℝ)) (x₀ : n → ℝ) (u₀ : ℕ → p → ℝ) :
    reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ 0 = (x₀, u₀) := rfl

/-- One-step closed-loop transition of `reapClosedLoopTraj` at step `k + 1`. -/
@[simp, grind =]
lemma reapClosedLoopTraj_succ {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (K : Matrix p n ℝ) (xr : n → ℝ) (ur : p → ℝ)
    (cand : ℕ → (n → ℝ) → (ℕ → p → ℝ) → (ℕ → p → ℝ))
    (x₀ : n → ℝ) (u₀ : ℕ → p → ℝ) (k : ℕ) :
    reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ (k + 1) =
      let prev := reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k
      let xNext := sys.A *ᵥ prev.1 + sys.B *ᵥ prev.2 0
      let uWarm := warmStartControl N K xr ur (mpcPredState sys prev.1 prev.2 N) prev.2
      (xNext, acceptRejectSelect sys Qx Qu QN N xNext xr ur uWarm
        (cand (k + 1) xNext uWarm)) := rfl

/-- Recursive closed-loop feasibility along `reapClosedLoopTraj` for any feasibility-preserving
early-terminated solver candidate generator `cand`. -/
theorem reapClosedLoopTraj_feasible {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) {N : ℕ} (hN : 0 < N) (K : Matrix p n ℝ)
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hinv : Dynamics.IsPositiveInvariantSet
      (fun x ↦ sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x) X {x | (x, r) ∈ Ω})
    (htermU : ∀ x, (x, r) ∈ Ω → terminalControlLaw K xr ur x ∈ U)
    (cand : ℕ → (n → ℝ) → (ℕ → p → ℝ) → (ℕ → p → ℝ))
    (hcand : ∀ k x uInit, IsMPCFeasible sys X U Ω N x r uInit →
      IsMPCFeasible sys X U Ω N x r (cand k x uInit))
    {x₀ : n → ℝ} {u₀ : ℕ → p → ℝ} (hu₀ : IsMPCFeasible sys X U Ω N x₀ r u₀) (k : ℕ) :
    IsMPCFeasible sys X U Ω N
      (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1 r
      (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).2 := by
  induction k with
  | zero => exact hu₀
  | succ k ih =>
    rw [reapClosedLoopTraj_succ]; dsimp only
    have hwarm := isMPCFeasible_warmStartControl sys hN K hinv htermU ih
    exact isMPCFeasible_acceptRejectSelect sys Qx Qu QN N _ xr ur r hwarm
      (hcand (k + 1) _ _ hwarm)

private lemma reapClosedLoopTraj_step_cost_le {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) {N : ℕ} (hN : 0 < N) (K : Matrix p n ℝ)
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ} (hss : IsSteadyState sys r xr ur)
    (hLyap : (Matrix.steinLinearMap (sys.A + sys.B * K) QN - (Qx + Kᵀ * Qu * K)).PosSemidef)
    (cand : ℕ → (n → ℝ) → (ℕ → p → ℝ) → (ℕ → p → ℝ))
    (x₀ : n → ℝ) (u₀ : ℕ → p → ℝ) (k : ℕ) :
    let traj := reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀
    mpcCost sys Qx Qu QN N (traj (k + 1)).1 xr ur (traj (k + 1)).2 ≤
      mpcCost sys Qx Qu QN N (traj k).1 xr ur (traj k).2 -
        quadWeightNormSq Qx ((traj k).1 - xr) - quadWeightNormSq Qu ((traj k).2 0 - ur) := by
  dsimp only; rw [reapClosedLoopTraj_succ]; dsimp only
  set prev := reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k
  set xNext := sys.A *ᵥ prev.1 + sys.B *ᵥ prev.2 0
  set uWarm := warmStartControl N K xr ur (mpcPredState sys prev.1 prev.2 N) prev.2
  exact (mpcCost_acceptRejectSelect_le sys Qx Qu QN N xNext xr ur uWarm
    (cand (k + 1) xNext uWarm)).trans
    (mpcCost_warmStartControl_le sys hN hss K hLyap prev.1 prev.2)

/-- Monotone descent of the MPC Lyapunov cost along `reapClosedLoopTraj`. -/
theorem reapClosedLoopTraj_cost_antitone {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ} {QN : Matrix n n ℝ}
    (hQx : Qx.PosSemidef) (hQu : Qu.PosSemidef) {N : ℕ} (hN : 0 < N) (K : Matrix p n ℝ)
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ} (hss : IsSteadyState sys r xr ur)
    (hLyap : (Matrix.steinLinearMap (sys.A + sys.B * K) QN - (Qx + Kᵀ * Qu * K)).PosSemidef)
    (cand : ℕ → (n → ℝ) → (ℕ → p → ℝ) → (ℕ → p → ℝ)) (x₀ : n → ℝ) (u₀ : ℕ → p → ℝ) :
    Antitone (fun k ↦ mpcCost sys Qx Qu QN N
      (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1 xr ur
      (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).2) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hstep := reapClosedLoopTraj_step_cost_le sys Qx Qu QN hN K hss hLyap cand x₀ u₀ k
  dsimp only at hstep
  have h1 := quadWeightNormSq_nonneg hQx
    ((reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1 - xr)
  have h2 := quadWeightNormSq_nonneg hQu
    ((reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).2 0 - ur)
  linarith

private lemma summable_dotProduct_of_step_quad_le {d : Type*} [Fintype d]
    {Q : Matrix d d ℝ} (hQ : Q.PosDef) {V : ℕ → ℝ} (hV_nonneg : ∀ k, 0 ≤ V k)
    {w : ℕ → d → ℝ} (hstep : ∀ k, quadWeightNormSq Q (w k) ≤ V k - V (k + 1)) :
    Summable (fun k ↦ w k ⬝ᵥ w k) := by
  obtain ⟨μ, hμ_pos, hμ_le⟩ := exists_pos_mul_dotProduct_le_quadWeightNormSq hQ
  refine summable_of_sum_range_le (c := V 0 / μ)
    (fun k ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w k i)) fun M ↦ ?_
  have htele : (∑ k ∈ Finset.range M, quadWeightNormSq Q (w k)) ≤ V 0 - V M := by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ]; linarith [hstep M]
  have hmul : μ * ∑ k ∈ Finset.range M, w k ⬝ᵥ w k ≤ V 0 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun k _ ↦ hμ_le (w k)).trans
      (htele.trans (sub_le_self (V 0) (hV_nonneg M)))
  exact (le_div_iff₀' hμ_pos).mpr hmul

/-- Summability of the squared Euclidean state tracking error `‖x_k - xr‖²` along
`reapClosedLoopTraj`. -/
theorem reapClosedLoopTraj_summable_stateError_sq {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ} {QN : Matrix n n ℝ}
    (hQx : Qx.PosDef) (hQu : Qu.PosSemidef) (hQN : QN.PosSemidef) {N : ℕ} (hN : 0 < N)
    (K : Matrix p n ℝ) {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ} (hss : IsSteadyState sys r xr ur)
    (hLyap : (Matrix.steinLinearMap (sys.A + sys.B * K) QN - (Qx + Kᵀ * Qu * K)).PosSemidef)
    (cand : ℕ → (n → ℝ) → (ℕ → p → ℝ) → (ℕ → p → ℝ)) (x₀ : n → ℝ) (u₀ : ℕ → p → ℝ) :
    Summable (fun k ↦
      ((reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1 - xr) ⬝ᵥ
        ((reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1 - xr)) := by
  let traj := reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀
  let V : ℕ → ℝ := fun k ↦ mpcCost sys Qx Qu QN N (traj k).1 xr ur (traj k).2
  refine summable_dotProduct_of_step_quad_le hQx
    (fun k ↦ mpcCost_nonneg sys hQx.posSemidef hQu hQN N (traj k).1 xr ur (traj k).2)
    fun k ↦ ?_
  have hstep := reapClosedLoopTraj_step_cost_le sys Qx Qu QN hN K hss hLyap cand x₀ u₀ k
  have hu_nn := quadWeightNormSq_nonneg hQu ((traj k).2 0 - ur)
  change quadWeightNormSq Qx ((traj k).1 - xr) ≤ V k - V (k + 1)
  linarith

private lemma tendsto_zero_of_summable_dotProduct {d : Type*} [Fintype d]
    {w : ℕ → d → ℝ} (hsum : Summable (fun k ↦ w k ⬝ᵥ w k)) : Tendsto w atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]; intro i
  have hsq : Tendsto (fun k ↦ (w k i) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hsum.tendsto_atTop_zero
    simp only [dotProduct, sq]
    exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w k j)) (Finset.mem_univ i)
  have habs : Tendsto (fun k ↦ |w k i|) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k ↦ √((w k i) ^ 2)) atTop (𝓝 √0) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq_eq_abs (w k i)
  simpa [Pi.zero_apply] using
    (tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs))

/-- Closed-loop recursive feasibility and asymptotic convergence of the state trajectory to `xr`
along `reapClosedLoopTraj` under arbitrary early termination. -/
theorem tendsto_reapClosedLoopTraj_steadyState {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ} {QN : Matrix n n ℝ}
    (hQx : Qx.PosDef) (hQu : Qu.PosSemidef) (hQN : QN.PosSemidef) {N : ℕ} (hN : 0 < N)
    (K : Matrix p n ℝ) {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ} (hss : IsSteadyState sys r xr ur)
    (hLyap : (Matrix.steinLinearMap (sys.A + sys.B * K) QN - (Qx + Kᵀ * Qu * K)).PosSemidef)
    (hinv : Dynamics.IsPositiveInvariantSet
      (fun x ↦ sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x) X {x | (x, r) ∈ Ω})
    (htermU : ∀ x, (x, r) ∈ Ω → terminalControlLaw K xr ur x ∈ U)
    (cand : ℕ → (n → ℝ) → (ℕ → p → ℝ) → (ℕ → p → ℝ))
    (hcand : ∀ k x uInit, IsMPCFeasible sys X U Ω N x r uInit →
      IsMPCFeasible sys X U Ω N x r (cand k x uInit))
    {x₀ : n → ℝ} {u₀ : ℕ → p → ℝ} (hu₀ : IsMPCFeasible sys X U Ω N x₀ r u₀) :
    (∀ k, IsMPCFeasible sys X U Ω N
      (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1 r
      (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).2) ∧
    Tendsto (fun k ↦ (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1)
      atTop (𝓝 xr) := by
  refine ⟨reapClosedLoopTraj_feasible sys Qx Qu QN hN K hinv htermU cand hcand hu₀, ?_⟩
  have herr := tendsto_zero_of_summable_dotProduct
    (reapClosedLoopTraj_summable_stateError_sq sys hQx hQu hQN hN K hss hLyap cand x₀ u₀)
  simpa using herr.add_const xr

/-- Closed-loop recursive feasibility, state convergence to `xr`, and output convergence to `r`
along `reapClosedLoopTraj` when `Qu` is positive definite. -/
theorem tendsto_reapClosedLoopTraj_output {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ} {QN : Matrix n n ℝ}
    (hQx : Qx.PosDef) (hQu : Qu.PosDef) (hQN : QN.PosSemidef) {N : ℕ} (hN : 0 < N)
    (K : Matrix p n ℝ) {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ} (hss : IsSteadyState sys r xr ur)
    (hLyap : (Matrix.steinLinearMap (sys.A + sys.B * K) QN - (Qx + Kᵀ * Qu * K)).PosSemidef)
    (hinv : Dynamics.IsPositiveInvariantSet
      (fun x ↦ sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x) X {x | (x, r) ∈ Ω})
    (htermU : ∀ x, (x, r) ∈ Ω → terminalControlLaw K xr ur x ∈ U)
    (cand : ℕ → (n → ℝ) → (ℕ → p → ℝ) → (ℕ → p → ℝ))
    (hcand : ∀ k x uInit, IsMPCFeasible sys X U Ω N x r uInit →
      IsMPCFeasible sys X U Ω N x r (cand k x uInit))
    {x₀ : n → ℝ} {u₀ : ℕ → p → ℝ} (hu₀ : IsMPCFeasible sys X U Ω N x₀ r u₀) :
    (∀ k, IsMPCFeasible sys X U Ω N
      (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1 r
      (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).2) ∧
    Tendsto (fun k ↦ (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1)
      atTop (𝓝 xr) ∧
    Tendsto (fun k ↦
      sys.outputTraj (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1
        (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).2 0)
      atTop (𝓝 r) := by
  obtain ⟨hfeas, hx_lim⟩ :=
    tendsto_reapClosedLoopTraj_steadyState sys hQx hQu.posSemidef hQN hN K hss hLyap hinv htermU
      cand hcand hu₀
  let traj := reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀
  let V : ℕ → ℝ := fun k ↦ mpcCost sys Qx Qu QN N (traj k).1 xr ur (traj k).2
  have hsum_u : Summable (fun k ↦ ((traj k).2 0 - ur) ⬝ᵥ ((traj k).2 0 - ur)) := by
    refine summable_dotProduct_of_step_quad_le hQu
      (fun k ↦ mpcCost_nonneg sys hQx.posSemidef hQu.posSemidef hQN N (traj k).1 xr ur
        (traj k).2)
      fun k ↦ ?_
    have hstep := reapClosedLoopTraj_step_cost_le sys Qx Qu QN hN K hss hLyap cand x₀ u₀ k
    have hx_nn := quadWeightNormSq_nonneg hQx.posSemidef ((traj k).1 - xr)
    change quadWeightNormSq Qu ((traj k).2 0 - ur) ≤ V k - V (k + 1)
    linarith
  have hu_lim : Tendsto (fun k ↦ (traj k).2 0) atTop (𝓝 ur) := by
    simpa using (tendsto_zero_of_summable_dotProduct hsum_u).add_const ur
  refine ⟨hfeas, hx_lim, ?_⟩
  have hout : (fun k ↦ sys.outputTraj (traj k).1 (traj k).2 0) =
      fun k ↦ sys.C *ᵥ (traj k).1 + sys.D *ᵥ (traj k).2 0 := by
    funext k; rw [DiscreteLTISystem.outputTraj_apply, DiscreteLTISystem.stateTraj_zero]
  rw [hout, hss.2]
  exact ((continuous_mulVec_comp sys.C continuous_id).tendsto xr |>.comp hx_lim).add
    ((continuous_mulVec_comp sys.D continuous_id).tendsto ur |>.comp hu_lim)

/-- Closed-loop output convergence to `r` along `reapClosedLoopTraj` for strictly proper systems
(`sys.D = 0`) under positive semidefinite `Qu`. -/
theorem tendsto_reapClosedLoopTraj_output_of_D_eq_zero {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ} {QN : Matrix n n ℝ}
    (hQx : Qx.PosDef) (hQu : Qu.PosSemidef) (hQN : QN.PosSemidef) (hD : sys.D = 0)
    {N : ℕ} (hN : 0 < N) (K : Matrix p n ℝ) {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur)
    (hLyap : (Matrix.steinLinearMap (sys.A + sys.B * K) QN - (Qx + Kᵀ * Qu * K)).PosSemidef)
    (hinv : Dynamics.IsPositiveInvariantSet
      (fun x ↦ sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x) X {x | (x, r) ∈ Ω})
    (htermU : ∀ x, (x, r) ∈ Ω → terminalControlLaw K xr ur x ∈ U)
    (cand : ℕ → (n → ℝ) → (ℕ → p → ℝ) → (ℕ → p → ℝ))
    (hcand : ∀ k x uInit, IsMPCFeasible sys X U Ω N x r uInit →
      IsMPCFeasible sys X U Ω N x r (cand k x uInit))
    {x₀ : n → ℝ} {u₀ : ℕ → p → ℝ} (hu₀ : IsMPCFeasible sys X U Ω N x₀ r u₀) :
    Tendsto (fun k ↦
      sys.outputTraj (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1
        (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).2 0)
      atTop (𝓝 r) := by
  have hx_lim := (tendsto_reapClosedLoopTraj_steadyState sys hQx hQu hQN hN K hss hLyap hinv
    htermU cand hcand hu₀).2
  have hout : (fun k ↦ sys.outputTraj
        (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1
        (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).2 0) =
      fun k ↦ sys.C *ᵥ (reapClosedLoopTraj sys Qx Qu QN N K xr ur cand x₀ u₀ k).1 := by
    funext k
    rw [DiscreteLTISystem.outputTraj_apply, DiscreteLTISystem.stateTraj_zero, hD,
      Matrix.zero_mulVec, add_zero]
  have hr : r = sys.C *ᵥ xr := by
    have h2 := hss.2; rw [hD, Matrix.zero_mulVec, add_zero] at h2; exact h2
  rw [hout, hr]
  exact (continuous_mulVec_comp sys.C continuous_id).tendsto xr |>.comp hx_lim

end WarmStartAndAR

/-! ### 4. Concrete Benchmark Witness -/

section BenchmarkWitness

private lemma sublevel_isPositiveInvariant {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {X : Set (n → ℝ)} {QN : Matrix n n ℝ}
    (K : Matrix p n ℝ) {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ} (hss : IsSteadyState sys r xr ur)
    (hLyap : (Matrix.steinLinearMap (sys.A + sys.B * K) QN).PosSemidef)
    (δ : ℝ) (hsub : {x : n → ℝ | quadWeightNormSq QN (x - xr) ≤ δ} ⊆ X) :
    Dynamics.IsPositiveInvariantSet
      (fun x ↦ sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x)
      X {x | (x, r) ∈ {p : (n → ℝ) × (m → ℝ) | quadWeightNormSq QN (p.1 - xr) ≤ δ ∧ p.2 = r}} := by
  rw [Dynamics.isPositiveInvariantSet_iff]
  refine ⟨fun x ⟨hx, _⟩ ↦ hsub hx, fun x ⟨hx, _⟩ ↦ ⟨?_, rfl⟩⟩
  change quadWeightNormSq QN (sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x - xr) ≤ δ
  rw [closedLoop_terminalControlLaw_sub hss K x, quadWeightNormSq_mulVec]
  have hstein := quadWeightNormSq_nonneg hLyap (x - xr)
  simp only [quadWeightNormSq_apply, Matrix.steinLinearMap_apply, Matrix.sub_mulVec, dotProduct_sub,
    sub_nonneg] at hstein
  exact hstein.trans hx

/-- Concrete controllable 2-state, 1-input, 1-output discrete-time double-integrator witness
instantiating DARE stabilization, positively invariant terminal set construction, MPC optimal
control existence, and closed-loop state and output convergence under arbitrary early-terminated
candidate generators from a non-equilibrium initial state `x₀ ≠ xr`. -/
theorem exists_reapClosedLoop_witness :
    ∃ (sys : DiscreteLTISystem (Fin 2) (Fin 1) (Fin 1))
      (X : Set (Fin 2 → ℝ)) (U : Set (Fin 1 → ℝ)) (Ω : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ)))
      (QN : Matrix (Fin 2) (Fin 2) ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ)
      (r : Fin 1 → ℝ) (xr : Fin 2 → ℝ) (ur : Fin 1 → ℝ),
      Matrix.IsControllable sys.A sys.B ∧ QN.PosDef ∧ IsDARE sys 1 1 QN ∧
      (sys.A + sys.B * K).IsSchurStable ∧
      Dynamics.IsPositiveInvariantSet
        (fun x ↦ sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x) X {x | (x, r) ∈ Ω} ∧
      (∀ x, (x, r) ∈ Ω → terminalControlLaw K xr ur x ∈ U) ∧
      ∃ x₀ ∈ regionOfAttraction sys X U Ω 2 r, x₀ ≠ xr ∧
        ∃ uStar : ℕ → Fin 1 → ℝ, IsMPCOptimal sys X U Ω 1 1 QN 2 x₀ xr ur r uStar ∧
        ∀ (cand : ℕ → (Fin 2 → ℝ) → (ℕ → Fin 1 → ℝ) → (ℕ → Fin 1 → ℝ)),
          (∀ k x uInit, IsMPCFeasible sys X U Ω 2 x r uInit →
            IsMPCFeasible sys X U Ω 2 x r (cand k x uInit)) →
          Tendsto (fun k ↦ (reapClosedLoopTraj sys 1 1 QN 2 K xr ur cand x₀ uStar k).1)
            atTop (𝓝 xr) ∧
          Tendsto (fun k ↦ sys.outputTraj
            (reapClosedLoopTraj sys 1 1 QN 2 K xr ur cand x₀ uStar k).1
            (reapClosedLoopTraj sys 1 1 QN 2 K xr ur cand x₀ uStar k).2 0)
            atTop (𝓝 r) := by
  let sys : DiscreteLTISystem (Fin 2) (Fin 1) (Fin 1) :=
    { A := !![1, 1; 0, 1], B := !![0; 1], C := !![1, 0], D := 0 }
  have hctrl : Matrix.IsControllable sys.A sys.B := by
    have hA : ∀ x : Fin 2 → ℝ, sys.A *ᵥ x = ![x 0 + x 1, x 1] := fun x ↦ by
      ext i; fin_cases i <;> simp [sys, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hB : ∀ u : Fin 1 → ℝ, sys.B *ᵥ u = ![0, u 0] := fun u ↦ by
      ext i; fin_cases i <;> simp [sys, Matrix.mulVec, dotProduct]
    rw [Matrix.isControllable_iff_forall_exists_control]
    intro x₀ x_f
    refine ⟨2, fun k ↦ if k = 0 then ![x_f 0 - x₀ 0 - 2 * x₀ 1] else
      ![x_f 1 - (x_f 0 - x₀ 0 - x₀ 1)], ?_⟩
    rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero,
      hA, hB, hA, hB]
    ext i; fin_cases i <;> simp <;> ring
  have hI2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := posDef_one_fin 2
  have hI1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := posDef_one_fin 1
  obtain ⟨QN, ⟨hQN_pos, hQN_dare, hcl_stab⟩, _⟩ :=
    existsUnique_stabilizingDARE_of_isControllable sys hctrl hI2 hI1
  let K : Matrix (Fin 1) (Fin 2) ℝ := terminalGain sys 1 QN
  let r : Fin 1 → ℝ := ![1]; let xr : Fin 2 → ℝ := ![1, 0]; let ur : Fin 1 → ℝ := ![0]
  have hss : IsSteadyState sys r xr ur := by
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [sys, r, xr, ur]
  obtain ⟨μ, hμ_pos, hμ_le⟩ := exists_pos_mul_dotProduct_le_quadWeightNormSq hQN_pos
  let c : ℝ := 1 + |K 0 0| + |K 0 1|
  have hc_pos : 0 < c := by positivity
  let δ : ℝ := μ / (2 * c ^ 2)
  have hδ_pos : 0 < δ := by positivity
  let X : Set (Fin 2 → ℝ) := stateBox ![-10, -10] ![10, 10]
  let U : Set (Fin 1 → ℝ) := inputBox ![-5] ![5]
  let Ω : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ)) := {p | quadWeightNormSq QN (p.1 - xr) ≤ δ ∧ p.2 = r}
  have hcoord_bd : ∀ x : Fin 2 → ℝ, quadWeightNormSq QN (x - xr) ≤ δ →
      ∀ i : Fin 2, |x i - xr i| ≤ 1 / c := by
    intro x hx i
    have hsq_le : (x i - xr i) ^ 2 ≤ (1 / c) ^ 2 := by
      have hi : (x i - xr i) ^ 2 ≤ (x - xr) ⬝ᵥ (x - xr) := by
        simp only [dotProduct, sq, Pi.sub_apply]
        exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j - xr j)) (Finset.mem_univ i)
      have hdot : (x - xr) ⬝ᵥ (x - xr) ≤ 1 / (2 * c ^ 2) := by
        have hdiv : δ / μ = 1 / (2 * c ^ 2) := by dsimp [δ]; field_simp [hμ_pos.ne', hc_pos.ne']
        exact hdiv ▸ (le_div_iff₀' hμ_pos).mpr ((hμ_le (x - xr)).trans hx)
      have hhalf : (1 : ℝ) / (2 * c ^ 2) ≤ (1 / c) ^ 2 :=
        (one_div_pow c 2).symm ▸ one_div_le_one_div_of_le (sq_pos_of_pos hc_pos)
          (by nlinarith [sq_nonneg c])
      exact hi.trans (hdot.trans hhalf)
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (by positivity))
  have hsubX : {x : Fin 2 → ℝ | quadWeightNormSq QN (x - xr) ≤ δ} ⊆ X := by
    intro x hx; rw [mem_stateBox_iff]
    have h0 := abs_le.mp (hcoord_bd x hx 0); have h1 := abs_le.mp (hcoord_bd x hx 1)
    have h1c : (1 : ℝ) / c ≤ 1 :=
      div_le_self zero_le_one (by dsimp [c]; linarith [abs_nonneg (K 0 0), abs_nonneg (K 0 1)])
    simp only [xr, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    intro i; fin_cases i <;> simp <;> constructor <;> linarith
  have hLyap0 : (Matrix.steinLinearMap (sys.A + sys.B * K) QN).PosSemidef := by
    rw [steinLinearMap_closedLoop_of_isDARE sys hI2.posSemidef hI1 hQN_pos.posSemidef hQN_dare]
    refine hI2.posSemidef.add ?_
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hI1.posSemidef.conjTranspose_mul_mul_same K
  have hinv := sublevel_isPositiveInvariant sys K hss hLyap0 δ hsubX
  have htermU : ∀ x, (x, r) ∈ Ω → terminalControlLaw K xr ur x ∈ U := by
    intro x ⟨hx, _⟩; rw [mem_inputBox_iff]
    have h0 := hcoord_bd x hx 0; have h1 := hcoord_bd x hx 1
    have habs : |terminalControlLaw K xr ur x 0| ≤ 1 := by
      have hval : terminalControlLaw K xr ur x 0 = K 0 0 * (x 0 - xr 0) + K 0 1 * (x 1 - xr 1) := by
        simp [terminalControlLaw_apply, ur, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hval]
      calc |K 0 0 * (x 0 - xr 0) + K 0 1 * (x 1 - xr 1)|
          ≤ |K 0 0| * |x 0 - xr 0| + |K 0 1| * |x 1 - xr 1| := by
            simpa [abs_mul] using abs_add_le (K 0 0 * (x 0 - xr 0)) (K 0 1 * (x 1 - xr 1))
        _ ≤ |K 0 0| * (1 / c) + |K 0 1| * (1 / c) := by gcongr
        _ = (|K 0 0| + |K 0 1|) / c := by ring
        _ ≤ c / c := by gcongr; dsimp [c]; linarith
        _ = 1 := div_self hc_pos.ne'
    obtain ⟨hl, hu⟩ := abs_le.mp habs
    intro i; fin_cases i
    change -5 ≤ terminalControlLaw K xr ur x 0 ∧ terminalControlLaw K xr ur x 0 ≤ 5
    constructor <;> linarith
  obtain ⟨_, β, _, hβ_pos, hbds_QN⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ QN) continuous_const
      fun _ ↦ hQN_pos
  let ε : ℝ := √(δ / β)
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos hδ_pos hβ_pos)
  let x₀ : Fin 2 → ℝ := xr + ![ε, 0]
  have hx₀_ne : x₀ ≠ xr := by
    intro h; have h0 : x₀ 0 = xr 0 := congrFun h 0
    simp only [x₀, Pi.add_apply, Matrix.cons_val_zero] at h0; linarith
  have hx₀_mem : (x₀, r) ∈ Ω := by
    have hnorm_sq : ‖(WithLp.toLp 2 (x₀ - xr) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        (x₀ - xr) ⬝ᵥ (x₀ - xr) := by
      simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (x₀ - xr))
    have hdot_eq : (x₀ - xr) ⬝ᵥ (x₀ - xr) = δ / β := by
      have hsub : x₀ - xr = ![ε, 0] := by simp [x₀]
      rw [hsub]
      simp [dotProduct, Fin.sum_univ_two, ε, Real.mul_self_sqrt (div_pos hδ_pos hβ_pos).le]
    have hup := (hbds_QN () (WithLp.toLp 2 (x₀ - xr))).2
    simp only [Matrix.toQuadraticForm'_apply, hnorm_sq, hdot_eq] at hup
    exact ⟨(quadWeightNormSq_apply QN (x₀ - xr) ▸ hup).trans_eq (mul_div_cancel₀ δ hβ_pos.ne'), rfl⟩
  let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ sys.A *ᵥ x + sys.B *ᵥ terminalControlLaw K xr ur x
  let uInit : ℕ → Fin 1 → ℝ := fun s ↦ terminalControlLaw K xr ur (g^[s] x₀)
  have hg_mem : ∀ s : ℕ, (g^[s] x₀, r) ∈ Ω := fun s ↦ Nat.rec hx₀_mem
    (fun k ih ↦ by rw [Function.iterate_succ_apply']; exact hinv.mapsTo ih) s
  have hstate_eq : ∀ s : ℕ, mpcPredState sys x₀ uInit s = g^[s] x₀ := fun s ↦ Nat.rec rfl
    (fun k ih ↦ by rw [mpcPredState_succ, ih, Function.iterate_succ_apply']) s
  have hroa : x₀ ∈ regionOfAttraction sys X U Ω 2 r :=
    mem_regionOfAttraction_iff.mpr ⟨uInit, fun s _ ↦ ⟨hstate_eq s ▸ hinv.subset (hg_mem s),
      htermU _ (hg_mem s)⟩, hstate_eq 2 ▸ hg_mem 2⟩
  have hΩ_closed : IsClosed {x : Fin 2 → ℝ | (x, r) ∈ Ω} := by
    simpa [Ω] using isClosed_le
      (continuous_quadWeightNormSq_comp QN (continuous_id.sub continuous_const)) continuous_const
  obtain ⟨uStar, huStar⟩ := exists_mpcOptimal_of_mem_regionOfAttraction sys 1 1 QN 2 xr ur
    (isClosed_stateBox _ _) (isCompact_inputBox _ _) hΩ_closed hroa
  refine ⟨sys, X, U, Ω, QN, K, r, xr, ur, hctrl, hQN_pos, hQN_dare, hcl_stab, hinv, htermU,
    x₀, hroa, hx₀_ne, uStar, huStar, fun cand hcand ↦ ?_⟩
  have hres := tendsto_reapClosedLoopTraj_output sys hI2 hI1 hQN_pos.posSemidef
    (by norm_num : 0 < 2) K hss
    (posSemidef_steinLinearMap_sub_of_isDARE sys hI2.posSemidef hI1 hQN_pos.posSemidef hQN_dare)
    hinv htermU cand hcand huStar.1
  exact ⟨hres.2.1, hres.2.2⟩

end BenchmarkWitness

end Papers.arxiv_2507_00863

end
