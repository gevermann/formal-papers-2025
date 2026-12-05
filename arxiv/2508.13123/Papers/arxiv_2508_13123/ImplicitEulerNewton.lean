module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Beilina, I. Gainova, G. Bocharov, "A
   time-adaptive optimization approach for reconstructing immune response in a mathematical
   model of acute HIV infection using clinical data", arXiv:2508.13123 (v1),
   https://arxiv.org/abs/2508.13123v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2508_13123.AdjointOptimality
public import Papers.arxiv_2508_13123.TimeMeshFEM

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Implicit Euler Broken-$P^0$ Discretization and Newton Solvers for Acute HIV Optimality

This module formalizes Section 5 (`\label{sec:fem}`, lines 980--1184) of `arXiv:2508.13123v1` in
Lean under standard Lean axioms:

1. **Broken-$P^0$ spaces, Euler step residuals, and variational equivalences**: API completion for
   `TimePartition.allAtOnceFEMSet`, Euclidean `StateVec`-valued spaces (`stateVecFEMSet`,
   `stateZeroVecFEMSpace`, `adjointVecFEMSpace`, `allAtOnceVecFEMSet`), cellwise assembly
   `assembleStateVec`, implicit Euler residuals (`forwardEulerResidual`, `adjointEulerResidual`),
   equivalence of `\label{4.33old}` and `\label{4.33new}`, and equivalence between $L^2(0, T)$
   variational orthogonality and cellwise residual vanishing (including on the affine trial set
   $V_\tau^u(u_0)$ for general $u_0 \ne 0$).
2. **Explicit $3 \times 3$ Jacobians, transpose duality, and Fréchet derivatives**:
   `hivForwardJacobian`, `hivAdjointJacobian`, transpose duality $\tilde{f}' = -(f')^\top$, the
   continuous linear operator bridge `stateMatToCLM`, and `HasFDerivAt` theorems for
   `hivVectorField`, `forwardEulerResidual`, `hivAdjointVectorField`, and `adjointEulerResidual`.
3. **Newton iteration maps and exact 1-step backward adjoint convergence**: `forwardNewtonMatrix`,
   `forwardNewtonStep`, `adjointNewtonMatrix`, `adjointNewtonStep`, fixed-point characterizations,
   transpose identity $R'(\tilde{\lambda}) = V'(\tilde{u})^\top$, initial-guess independence, and
   exact 1-step convergence `adjointEulerResidual_adjointNewtonStep_eq_zero`.
4. **Determinant analysis, Table 1 singularity counterexample, and small-step invertibility**:
   closed-form determinants `det_hivForwardJacobian` and `det_hivAdjointJacobian`, strict sign
   regimes, the positive clinical counterexample
   `exists_positive_state_det_hivForwardJacobian_eq_zero_table1` to lines 1177--1179, and the
   explicit step bound `newtonStepBound` ensuring simultaneous invertibility of
   $I - \tau_k f'(u)$ and $I + \tau_k \tilde{f}'(u)$ for $|\tau_k| < \text{newtonStepBound}$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology intervalIntegral
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2508_13123

/-! ### 1. All-at-Once Broken-$P^0$ Spaces, Residuals, and Variational Characterization -/

namespace TimePartition

variable {T : ℝ}

theorem allAtOnceFEMSet_def (Q : TimePartition T) (u₀ : Fin 3 → ℝ) :
    Q.allAtOnceFEMSet u₀ = Q.stateFEMSet u₀ ×ˢ (Q.adjointFEMSpace : Set (ℝ → Fin 3 → ℝ)) ×ˢ
      (Q.piecewiseConstSpace : Set (ℝ → ℝ)) := by rfl
@[simp, grind =] theorem mem_allAtOnceFEMSet_iff (Q : TimePartition T) (u₀ : Fin 3 → ℝ)
    {v : (ℝ → Fin 3 → ℝ) × (ℝ → Fin 3 → ℝ) × (ℝ → ℝ)} : v ∈ Q.allAtOnceFEMSet u₀ ↔
      v.1 ∈ Q.stateFEMSet u₀ ∧ v.2.1 ∈ Q.adjointFEMSpace ∧ v.2.2 ∈ Q.piecewiseConstSpace := by rfl
theorem nonempty_allAtOnceFEMSet (Q : TimePartition T) (u₀ : Fin 3 → ℝ) :
    (Q.allAtOnceFEMSet u₀).Nonempty :=
  ⟨⟨fun _ j ↦ u₀ j, 0, 0⟩, ⟨fun j ↦ Q.isPiecewiseConstOn_const (u₀ j), rfl⟩,
    Q.adjointFEMSpace.zero_mem, Q.piecewiseConstSpace.zero_mem⟩

/-- Euclidean `StateVec`-valued broken-$P^0$ state trial set $V_\tau^u$ pinned at $u(0) = u_0$. -/
def stateVecFEMSet (Q : TimePartition T) (u₀ : StateVec) : Set (ℝ → StateVec) :=
  { u | (∀ j : Fin 3, Q.IsPiecewiseConstOn (fun t ↦ u t j)) ∧ u 0 = u₀ }

theorem stateVecFEMSet_def (Q : TimePartition T) (u₀ : StateVec) : Q.stateVecFEMSet u₀ =
    { u | (∀ j : Fin 3, Q.IsPiecewiseConstOn (fun t ↦ u t j)) ∧ u 0 = u₀ } := by rfl
@[simp, grind =] theorem mem_stateVecFEMSet_iff (Q : TimePartition T) (u₀ : StateVec)
    {u : ℝ → StateVec} : u ∈ Q.stateVecFEMSet u₀ ↔
      (∀ j : Fin 3, Q.IsPiecewiseConstOn (fun t ↦ u t j)) ∧ u 0 = u₀ := by rfl
theorem mem_stateVecFEMSet_iff_ofLp (Q : TimePartition T) (u₀ : StateVec) {u : ℝ → StateVec} :
    u ∈ Q.stateVecFEMSet u₀ ↔ (fun t ↦ (u t).ofLp) ∈ Q.stateFEMSet u₀.ofLp :=
  ⟨fun ⟨hpc, h0⟩ ↦ ⟨hpc, congrArg WithLp.ofLp h0⟩,
   fun ⟨hpc, h0⟩ ↦ ⟨hpc, congrArg (WithLp.toLp 2) h0⟩⟩
theorem nonempty_stateVecFEMSet (Q : TimePartition T) (u₀ : StateVec) :
    (Q.stateVecFEMSet u₀).Nonempty := ⟨fun _ ↦ u₀, fun j ↦ Q.isPiecewiseConstOn_const (u₀ j), rfl⟩

/-- Homogeneous initial-zero broken-$P^0$ state test submodule $V_{\tau,0}^u$. -/
def stateZeroVecFEMSpace (Q : TimePartition T) : Submodule ℝ (ℝ → StateVec) where
  carrier := { v | (∀ j : Fin 3, Q.IsPiecewiseConstOn (fun t ↦ v t j)) ∧ v 0 = 0 }
  zero_mem' := ⟨fun _ ↦ Q.isPiecewiseConstOn_zero, rfl⟩
  add_mem' ha hb := ⟨fun j ↦ (ha.1 j).add (hb.1 j), by simp [ha.2, hb.2]⟩
  smul_mem' c _ ha := ⟨fun j ↦ (ha.1 j).smul c, by simp [ha.2]⟩

@[simp, grind =] theorem mem_stateZeroVecFEMSpace_iff (Q : TimePartition T) {v : ℝ → StateVec} :
    v ∈ Q.stateZeroVecFEMSpace ↔
      (∀ j : Fin 3, Q.IsPiecewiseConstOn (fun t ↦ v t j)) ∧ v 0 = 0 := by rfl

/-- Euclidean `StateVec`-valued broken-$P^0$ adjoint submodule $V_\tau^\lambda$ ($\lambda(T) = 0$).
-/
def adjointVecFEMSpace (Q : TimePartition T) : Submodule ℝ (ℝ → StateVec) where
  carrier := { lam | (∀ j : Fin 3, Q.IsPiecewiseConstOn (fun t ↦ lam t j)) ∧ lam T = 0 }
  zero_mem' := ⟨fun _ ↦ Q.isPiecewiseConstOn_zero, rfl⟩
  add_mem' ha hb := ⟨fun j ↦ (ha.1 j).add (hb.1 j), by simp [ha.2, hb.2]⟩
  smul_mem' c _ ha := ⟨fun j ↦ (ha.1 j).smul c, by simp [ha.2]⟩

@[simp, grind =] theorem mem_adjointVecFEMSpace_iff (Q : TimePartition T) {lam : ℝ → StateVec} :
    lam ∈ Q.adjointVecFEMSpace ↔
      (∀ j : Fin 3, Q.IsPiecewiseConstOn (fun t ↦ lam t j)) ∧ lam T = 0 := by rfl
theorem mem_adjointVecFEMSpace_iff_ofLp (Q : TimePartition T) {lam : ℝ → StateVec} :
    lam ∈ Q.adjointVecFEMSpace ↔ (fun t ↦ (lam t).ofLp) ∈ Q.adjointFEMSpace :=
  ⟨fun ⟨hpc, hT⟩ ↦ ⟨hpc, congrArg WithLp.ofLp hT⟩,
   fun ⟨hpc, hT⟩ ↦ ⟨hpc, congrArg (WithLp.toLp 2) hT⟩⟩

/-- Euclidean `StateVec`-valued all-at-once broken-$P^0$ product set $U_\tau = V_\tau^u \times
V_\tau^\lambda \times V_\tau^E$. -/
def allAtOnceVecFEMSet (Q : TimePartition T) (u₀ : StateVec) :
    Set ((ℝ → StateVec) × (ℝ → StateVec) × (ℝ → ℝ)) :=
  { v | v.1 ∈ Q.stateVecFEMSet u₀ ∧ v.2.1 ∈ Q.adjointVecFEMSpace ∧ v.2.2 ∈ Q.piecewiseConstSpace }

theorem allAtOnceVecFEMSet_def (Q : TimePartition T) (u₀ : StateVec) :
    Q.allAtOnceVecFEMSet u₀ = { v | v.1 ∈ Q.stateVecFEMSet u₀ ∧
      v.2.1 ∈ Q.adjointVecFEMSpace ∧ v.2.2 ∈ Q.piecewiseConstSpace } := by rfl
@[simp, grind =] theorem mem_allAtOnceVecFEMSet_iff (Q : TimePartition T) (u₀ : StateVec)
    {v : (ℝ → StateVec) × (ℝ → StateVec) × (ℝ → ℝ)} : v ∈ Q.allAtOnceVecFEMSet u₀ ↔
      v.1 ∈ Q.stateVecFEMSet u₀ ∧ v.2.1 ∈ Q.adjointVecFEMSpace ∧ v.2.2 ∈ Q.piecewiseConstSpace := by
  rfl
theorem nonempty_allAtOnceVecFEMSet (Q : TimePartition T) (u₀ : StateVec) :
    (Q.allAtOnceVecFEMSet u₀).Nonempty :=
  ⟨⟨fun _ ↦ u₀, 0, 0⟩, ⟨fun j ↦ Q.isPiecewiseConstOn_const (u₀ j), rfl⟩,
    Q.adjointVecFEMSpace.zero_mem, Q.piecewiseConstSpace.zero_mem⟩

private def assembleStateVecWithInit (Q : TimePartition T) (v₀ : StateVec)
    (c : Fin Q.N → StateVec) (t : ℝ) : StateVec :=
  mkStateVec (Q.assemblePiecewiseConst (v₀ 0) (fun k ↦ c k 0) t)
    (Q.assemblePiecewiseConst (v₀ 1) (fun k ↦ c k 1) t)
    (Q.assemblePiecewiseConst (v₀ 2) (fun k ↦ c k 2) t)

private lemma assembleStateVecWithInit_mem (Q : TimePartition T) (u₀ : StateVec)
    (c : Fin Q.N → StateVec) : Q.assembleStateVecWithInit u₀ c ∈ Q.stateVecFEMSet u₀ :=
  ⟨fun j ↦ by fin_cases j <;> simpa [assembleStateVecWithInit] using
      Q.isPiecewiseConstOn_assemblePiecewiseConst _ _, by simp [assembleStateVecWithInit]⟩

private lemma assembleStateVecWithInit_of_mem_cell (Q : TimePartition T) (v₀ : StateVec)
    (c : Fin Q.N → StateVec) {k : Fin Q.N} {t : ℝ} (ht : t ∈ Q.cell k) :
    Q.assembleStateVecWithInit v₀ c t = c k := by
  simp [assembleStateVecWithInit, Q.assemblePiecewiseConst_of_mem_cell _ _ ht]

/-- Assembles a cellwise vector family `R_cell : Fin Q.N → StateVec` into a homogeneous
initial-zero broken-$P^0$ function on `Q`. -/
def assembleStateVec (Q : TimePartition T) (R_cell : Fin Q.N → StateVec) (t : ℝ) : StateVec :=
  mkStateVec (Q.assemblePiecewiseConst 0 (fun k ↦ R_cell k 0) t)
    (Q.assemblePiecewiseConst 0 (fun k ↦ R_cell k 1) t)
    (Q.assemblePiecewiseConst 0 (fun k ↦ R_cell k 2) t)

theorem assembleStateVec_def (Q : TimePartition T) (R_cell : Fin Q.N → StateVec) (t : ℝ) :
    Q.assembleStateVec R_cell t = mkStateVec (Q.assemblePiecewiseConst 0 (fun k ↦ R_cell k 0) t)
      (Q.assemblePiecewiseConst 0 (fun k ↦ R_cell k 1) t)
      (Q.assemblePiecewiseConst 0 (fun k ↦ R_cell k 2) t) := by rfl
@[simp] theorem assembleStateVec_zero (Q : TimePartition T) (R_cell : Fin Q.N → StateVec) :
    Q.assembleStateVec R_cell 0 = 0 := by simp [assembleStateVec]
theorem assembleStateVec_of_mem_cell (Q : TimePartition T) (R_cell : Fin Q.N → StateVec)
    {k : Fin Q.N} {t : ℝ} (ht : t ∈ Q.cell k) : Q.assembleStateVec R_cell t = R_cell k := by
  simp [assembleStateVec, Q.assemblePiecewiseConst_of_mem_cell _ _ ht]
@[simp] theorem assembleStateVec_nodes_succ (Q : TimePartition T) (R_cell : Fin Q.N → StateVec)
    (k : Fin Q.N) : Q.assembleStateVec R_cell (Q.nodes k.succ) = R_cell k :=
  Q.assembleStateVec_of_mem_cell R_cell (Q.nodes_succ_mem_cell k)
theorem isPiecewiseConstOn_assembleStateVec_coord (Q : TimePartition T)
    (R_cell : Fin Q.N → StateVec) (j : Fin 3) :
    Q.IsPiecewiseConstOn (fun t ↦ Q.assembleStateVec R_cell t j) := by
  fin_cases j <;> simpa [assembleStateVec] using Q.isPiecewiseConstOn_assemblePiecewiseConst _ _
theorem assembleStateVec_mem_stateZeroVecFEMSpace (Q : TimePartition T)
    (R_cell : Fin Q.N → StateVec) : Q.assembleStateVec R_cell ∈ Q.stateZeroVecFEMSpace :=
  ⟨Q.isPiecewiseConstOn_assembleStateVec_coord R_cell, Q.assembleStateVec_zero R_cell⟩

/-- Exact quadrature formula for the $L^2(0, T)$ inner product of broken-$P^0$ `StateVec` curves. -/
theorem integral_inner_of_isPiecewiseConstOn (Q : TimePartition T) {v w : ℝ → StateVec}
    (hv : ∀ j : Fin 3, Q.IsPiecewiseConstOn (fun t ↦ v t j))
    (hw : ∀ j : Fin 3, Q.IsPiecewiseConstOn (fun t ↦ w t j)) :
    ∫ t in (0 : ℝ)..T, ⟪v t, w t⟫_ℝ =
      ∑ k : Fin Q.N, Q.step k * ⟪v (Q.nodes k.succ), w (Q.nodes k.succ)⟫_ℝ := by
  have hpc : Q.IsPiecewiseConstOn (fun t ↦ ⟪v t, w t⟫_ℝ) := by
    rw [show (fun t ↦ ⟪v t, w t⟫_ℝ) = fun t ↦ (v t 0 * w t 0 + v t 1 * w t 1) + v t 2 * w t 2
      from funext fun _ ↦ by simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]]
    exact (((hv 0).mul (hw 0)).add ((hv 1).mul (hw 1))).add ((hv 2).mul (hw 2))
  rw [Q.integral_of_isPiecewiseConstOn hpc]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Q.cellValue_def]

theorem integral_inner_assembleStateVec (Q : TimePartition T) (R_cell : Fin Q.N → StateVec)
    {vBar : ℝ → StateVec} (hv : ∀ j : Fin 3, Q.IsPiecewiseConstOn (fun t ↦ vBar t j)) :
    ∫ t in (0 : ℝ)..T, ⟪Q.assembleStateVec R_cell t, vBar t⟫_ℝ =
      ∑ k : Fin Q.N, Q.step k * ⟪R_cell k, vBar (Q.nodes k.succ)⟫_ℝ := by
  rw [Q.integral_inner_of_isPiecewiseConstOn (Q.isPiecewiseConstOn_assembleStateVec_coord R_cell)
    hv]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Q.assembleStateVec_nodes_succ]

/-- Broken-$P^0$ variational equivalence on homogeneous initial-zero test functions:
$\int_0^T \langle R_\tau(t), \bar{v}(t)\rangle\,dt = 0$ for all $\bar{v} \in V_{\tau,0}^u$ iff
$R_k = 0$ for every cell $k$. -/
theorem integral_inner_assembleStateVec_eq_zero_iff_stateZero (Q : TimePartition T)
    (R_cell : Fin Q.N → StateVec) :
    (∀ vBar ∈ Q.stateZeroVecFEMSpace,
        ∫ t in (0 : ℝ)..T, ⟪Q.assembleStateVec R_cell t, vBar t⟫_ℝ = 0) ↔
      ∀ k : Fin Q.N, R_cell k = 0 := by
  refine ⟨fun h k ↦ ?_, fun hzero vBar hv ↦ ?_⟩
  · have hself := h (Q.assembleStateVec R_cell) (Q.assembleStateVec_mem_stateZeroVecFEMSpace R_cell)
    rw [Q.integral_inner_assembleStateVec R_cell
      (Q.isPiecewiseConstOn_assembleStateVec_coord R_cell)] at hself
    have hnn : ∀ j ∈ Finset.univ,
        0 ≤ Q.step j * ⟪R_cell j, Q.assembleStateVec R_cell (Q.nodes j.succ)⟫_ℝ := fun j _ ↦ by
      rw [Q.assembleStateVec_nodes_succ]; exact mul_nonneg (Q.step_pos j).le real_inner_self_nonneg
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hself k (Finset.mem_univ k)
    rw [Q.assembleStateVec_nodes_succ, mul_eq_zero] at hk0
    exact hk0.elim (fun hs ↦ absurd hs (Q.step_pos k).ne') inner_self_eq_zero.mp
  · rw [Q.integral_inner_assembleStateVec R_cell hv.1]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hzero k, inner_zero_left, mul_zero]

/-- Broken-$P^0$ variational equivalence on the affine state trial/test set $V_\tau^u(u_0)$
(`\label{varform3}`--`\label{varform4}`): even when $u_0 \ne 0$, orthogonality against all
$\bar{u} \in V_\tau^u(u_0)$ holds iff $R_k = 0$ on every cell $k$. -/
theorem integral_inner_assembleStateVec_eq_zero_iff_stateFEMSet (Q : TimePartition T)
    (u₀ : StateVec) (R_cell : Fin Q.N → StateVec) :
    (∀ uBar ∈ Q.stateVecFEMSet u₀,
        ∫ t in (0 : ℝ)..T, ⟪Q.assembleStateVec R_cell t, uBar t⟫_ℝ = 0) ↔
      ∀ k : Fin Q.N, R_cell k = 0 := by
  refine ⟨fun h ↦ (Q.integral_inner_assembleStateVec_eq_zero_iff_stateZero R_cell).mp ?_,
    fun hzero uBar hu ↦ ?_⟩
  · intro vBar hv
    let uBar := Q.assembleStateVecWithInit u₀ fun k ↦ vBar (Q.nodes k.succ)
    have hu : uBar ∈ Q.stateVecFEMSet u₀ := Q.assembleStateVecWithInit_mem u₀ _
    have heq : ∫ t in (0 : ℝ)..T, ⟪Q.assembleStateVec R_cell t, vBar t⟫_ℝ =
        ∫ t in (0 : ℝ)..T, ⟪Q.assembleStateVec R_cell t, uBar t⟫_ℝ := by
      rw [Q.integral_inner_assembleStateVec R_cell hv.1,
        Q.integral_inner_assembleStateVec R_cell hu.1]
      exact Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [uBar]
        rw [Q.assembleStateVecWithInit_of_mem_cell u₀ _ (Q.nodes_succ_mem_cell k)]
    exact heq.trans (h uBar hu)
  · rw [Q.integral_inner_assembleStateVec R_cell hu.1]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hzero k, inner_zero_left, mul_zero]

/-- Broken-$P^0$ variational equivalence on unconstrained piecewise-constant `StateVec` tests. -/
theorem integral_inner_assembleStateVec_eq_zero_iff_piecewiseConst (Q : TimePartition T)
    (R_cell : Fin Q.N → StateVec) :
    (∀ vBar : ℝ → StateVec, (∀ j : Fin 3, Q.IsPiecewiseConstOn (fun t ↦ vBar t j)) →
        ∫ t in (0 : ℝ)..T, ⟪Q.assembleStateVec R_cell t, vBar t⟫_ℝ = 0) ↔
      ∀ k : Fin Q.N, R_cell k = 0 :=
  ⟨fun h ↦ (Q.integral_inner_assembleStateVec_eq_zero_iff_stateZero R_cell).mp
    fun vBar hv ↦ h vBar hv.1,
   fun hzero vBar hv ↦ by
    rw [Q.integral_inner_assembleStateVec R_cell hv]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hzero k, inner_zero_left, mul_zero]⟩

/-- Variational characterization on `adjointVecFEMSpace`: because $T = t_N \in J_{N-1}$, pinning
$\bar{\lambda}(T) = 0$ forces $\bar{\lambda}|_{J_{N-1}} \equiv 0$, so orthogonality against
`Q.adjointVecFEMSpace` characterizes $R_k = 0$ on all pre-terminal cells $k < N - 1$. -/
theorem integral_inner_assembleStateVec_eq_zero_iff_adjointVecFEMSpace (Q : TimePartition T)
    (R_cell : Fin Q.N → StateVec) :
    (∀ lamBar ∈ Q.adjointVecFEMSpace,
        ∫ t in (0 : ℝ)..T, ⟪Q.assembleStateVec R_cell t, lamBar t⟫_ℝ = 0) ↔
      ∀ k : Fin Q.N, k.1 + 1 < Q.N → R_cell k = 0 := by
  have hNpos := Q.N_pos
  let kLast : Fin Q.N := ⟨Q.N - 1, Nat.sub_lt hNpos Nat.one_pos⟩
  have hkLast_succ : kLast.succ = Fin.last Q.N := by
    ext; simp only [Fin.val_succ, Fin.val_last, kLast]; omega
  have hnodes_last : Q.nodes kLast.succ = T := by rw [hkLast_succ, Q.nodes_last]
  refine ⟨fun h k hk ↦ ?_, fun hzero lamBar hlam ↦ ?_⟩
  · let c : Fin Q.N → StateVec := fun j ↦ if j = k then R_cell k else 0
    let lamBar := Q.assembleStateVec c
    have hne : kLast ≠ k := fun heq ↦ by
      have hval := congrArg Fin.val heq; simp only [kLast] at hval; omega
    have hlam : lamBar ∈ Q.adjointVecFEMSpace :=
      ⟨Q.isPiecewiseConstOn_assembleStateVec_coord c, by rw [← hnodes_last]; simp [lamBar, c, hne]⟩
    have htest := h lamBar hlam
    rw [Q.integral_inner_assembleStateVec R_cell hlam.1, Finset.sum_eq_single k
      (fun j _ hjk ↦ by simp [lamBar, c, hjk])
      (fun hk_mem ↦ absurd (Finset.mem_univ k) hk_mem)] at htest
    simp only [lamBar, c, Q.assembleStateVec_nodes_succ, ↓reduceIte, mul_eq_zero] at htest
    exact htest.elim (fun hs ↦ absurd hs (Q.step_pos k).ne') inner_self_eq_zero.mp
  · rw [Q.integral_inner_assembleStateVec R_cell hlam.1]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k.1 + 1 < Q.N
    · rw [hzero k hk, inner_zero_left, mul_zero]
    · have hk2 := k.2; have hk_eq : k = kLast := by ext; simp only [kLast]; omega
      rw [hk_eq, hnodes_last, hlam.2, inner_zero_right, mul_zero]

/-- Single-cell $P^0(J_k)$ variational equivalence (`\label{varform4}` and `\label{4.35}`). -/
theorem cell_integral_inner_eq_zero_iff (Q : TimePartition T) (k : Fin Q.N) (R : StateVec) :
    (∀ w : StateVec, ∫ _ in Q.nodes k.castSucc..Q.nodes k.succ, ⟪R, w⟫_ℝ = 0) ↔ R = 0 := by
  refine ⟨fun h ↦ ?_, fun hR w ↦ by simp [hR]⟩
  have hself := h R
  rw [intervalIntegral.integral_const, smul_eq_mul, ← Q.step_def k, mul_eq_zero] at hself
  exact hself.elim (fun hs ↦ absurd hs (Q.step_pos k).ne') inner_self_eq_zero.mp

end TimePartition

/-- Forward implicit Euler residual $V(\tilde{u}) = \tilde{u} - \tau_k f(t, \tilde{u}, E(t)) -
u_\tau^k$. -/
def forwardEulerResidual (P : HIVRates) (d E : ℝ → ℝ) (t τ_k : ℝ) (uPrev uNext : StateVec) :
    StateVec := uNext - τ_k • hivVectorField P d E t uNext - uPrev

theorem forwardEulerResidual_def (P : HIVRates) (d E : ℝ → ℝ) (t τ_k : ℝ)
    (uPrev uNext : StateVec) : forwardEulerResidual P d E t τ_k uPrev uNext =
      uNext - τ_k • hivVectorField P d E t uNext - uPrev := by rfl
@[simp, grind =] theorem forwardEulerResidual_zero (P : HIVRates) (d E : ℝ → ℝ) (t τ_k : ℝ)
    (uPrev uNext : StateVec) : forwardEulerResidual P d E t τ_k uPrev uNext 0 =
      uNext 0 - τ_k * (P.s - P.β₁ * uNext 0 * uNext 2 - P.μ * uNext 0) - uPrev 0 := by rfl
@[simp, grind =] theorem forwardEulerResidual_one (P : HIVRates) (d E : ℝ → ℝ) (t τ_k : ℝ)
    (uPrev uNext : StateVec) : forwardEulerResidual P d E t τ_k uPrev uNext 1 =
      uNext 1 - τ_k * (P.β₁ * uNext 0 * uNext 2 - d t * E t * uNext 1) - uPrev 1 := by rfl
@[simp, grind =] theorem forwardEulerResidual_two (P : HIVRates) (d E : ℝ → ℝ) (t τ_k : ℝ)
    (uPrev uNext : StateVec) : forwardEulerResidual P d E t τ_k uPrev uNext 2 =
      uNext 2 - τ_k * (P.ρ * uNext 1 - P.β₂ * uNext 0 * uNext 2 - P.c * uNext 2) - uPrev 2 := by
  rfl
theorem forwardEulerResidual_eq_zero_iff (P : HIVRates) (d E : ℝ → ℝ) (t τ_k : ℝ)
    (uPrev uNext : StateVec) : forwardEulerResidual P d E t τ_k uPrev uNext = 0 ↔
      uNext = uPrev + τ_k • hivVectorField P d E t uNext := by
  rw [forwardEulerResidual_def, sub_eq_zero, sub_eq_iff_eq_add, add_comm]

/-- Backward adjoint implicit Euler residual $R(\tilde{\lambda}) = \tilde{\lambda} +
\tau_k \tilde{f}(t, \tilde{\lambda}, u(t), E(t)) - \lambda_\tau^{k+1}$. -/
def adjointEulerResidual (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ) (u : ℝ → StateVec)
    (t τ_k : ℝ) (lamNext lamCurr : StateVec) : StateVec :=
  lamCurr + τ_k • hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t lamCurr - lamNext

theorem adjointEulerResidual_def (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ) (u : ℝ → StateVec)
    (t τ_k : ℝ) (lamNext lamCurr : StateVec) :
    adjointEulerResidual P d E g₁ g₂ z₁ z₂ u t τ_k lamNext lamCurr =
      lamCurr + τ_k • hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t lamCurr - lamNext := by rfl
@[simp, grind =] theorem adjointEulerResidual_zero (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ)
    (u : ℝ → StateVec) (t τ_k : ℝ) (lamNext lamCurr : StateVec) :
    adjointEulerResidual P d E g₁ g₂ z₁ z₂ u t τ_k lamNext lamCurr 0 =
      lamCurr 0 + τ_k * hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t lamCurr 0 - lamNext 0 := by rfl
@[simp, grind =] theorem adjointEulerResidual_one (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ)
    (u : ℝ → StateVec) (t τ_k : ℝ) (lamNext lamCurr : StateVec) :
    adjointEulerResidual P d E g₁ g₂ z₁ z₂ u t τ_k lamNext lamCurr 1 =
      lamCurr 1 + τ_k * hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t lamCurr 1 - lamNext 1 := by rfl
@[simp, grind =] theorem adjointEulerResidual_two (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ)
    (u : ℝ → StateVec) (t τ_k : ℝ) (lamNext lamCurr : StateVec) :
    adjointEulerResidual P d E g₁ g₂ z₁ z₂ u t τ_k lamNext lamCurr 2 =
      lamCurr 2 + τ_k * hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t lamCurr 2 - lamNext 2 := by rfl
theorem neg_adjointEulerResidual_eq (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ) (u : ℝ → StateVec)
    (t τ_k : ℝ) (lamNext lamCurr : StateVec) :
    lamNext - lamCurr - τ_k • hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t lamCurr =
      -adjointEulerResidual P d E g₁ g₂ z₁ z₂ u t τ_k lamNext lamCurr := by
  rw [adjointEulerResidual_def]; abel

/-- Equivalence of the variational inner-product equations `\label{4.33old}` and `\label{4.33new}`.
-/
theorem inner_adjointEuler_old_eq_zero_iff (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ)
    (u : ℝ → StateVec) (t τ_k : ℝ) (lamNext lamCurr lamBar : StateVec) :
    ⟪lamNext - lamCurr - τ_k • hivAdjointVectorField P d E g₁ g₂ z₁ z₂ u t lamCurr, lamBar⟫_ℝ = 0 ↔
      ⟪adjointEulerResidual P d E g₁ g₂ z₁ z₂ u t τ_k lamNext lamCurr, lamBar⟫_ℝ = 0 := by
  rw [neg_adjointEulerResidual_eq, inner_neg_left, neg_eq_zero]

/-! ### 2. Explicit $3 \times 3$ Jacobians, `stateMatToCLM`, Transpose Duality, and `HasFDerivAt` -/

/-- Continuous linear operator on `StateVec` ($\mathbb{R}^3$) induced by a $3 \times 3$ matrix. -/
def stateMatToCLM (M : Matrix (Fin 3) (Fin 3) ℝ) : StateVec →L[ℝ] StateVec :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 ↦
      ∑ j : Fin 3, M i j • (EuclideanSpace.proj (𝕜 := ℝ) j))

theorem stateMatToCLM_def (M : Matrix (Fin 3) (Fin 3) ℝ) : stateMatToCLM M =
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        ∑ j : Fin 3, M i j • (EuclideanSpace.proj (𝕜 := ℝ) j)) := by rfl
@[simp] theorem stateMatToCLM_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (v : StateVec) (i : Fin 3) :
    stateMatToCLM M v i = ∑ j : Fin 3, M i j * v j := by simp [stateMatToCLM]
@[simp] theorem stateMatToCLM_zero : stateMatToCLM 0 = 0 := by ext v i; simp
@[simp] theorem stateMatToCLM_one : stateMatToCLM 1 = ContinuousLinearMap.id ℝ StateVec := by
  ext v i; fin_cases i <;> simp [Matrix.one_apply]
theorem stateMatToCLM_add (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    stateMatToCLM (A + B) = stateMatToCLM A + stateMatToCLM B := by
  ext v i; simp [Fin.sum_univ_three]; ring
theorem stateMatToCLM_sub (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    stateMatToCLM (A - B) = stateMatToCLM A - stateMatToCLM B := by
  ext v i; simp [Fin.sum_univ_three]; ring
theorem stateMatToCLM_neg (A : Matrix (Fin 3) (Fin 3) ℝ) :
    stateMatToCLM (-A) = -stateMatToCLM A := by ext v i; simp [Fin.sum_univ_three]
theorem stateMatToCLM_smul (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    stateMatToCLM (c • A) = c • stateMatToCLM A := by ext v i; simp [Fin.sum_univ_three]; ring
theorem stateMatToCLM_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    stateMatToCLM (A * B) = (stateMatToCLM A).comp (stateMatToCLM B) := by
  ext v i; simp only [stateMatToCLM_apply, ContinuousLinearMap.comp_apply, Matrix.mul_apply,
    Fin.sum_univ_three]; ring
theorem stateMatToCLM_mul_inv_apply {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsUnit M)
    (v : StateVec) : stateMatToCLM M (stateMatToCLM M⁻¹ v) = v := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hcomp := congrArg (fun L : StateVec →L[ℝ] StateVec ↦ L v) (stateMatToCLM_mul M M⁻¹)
  simpa [Matrix.mul_nonsing_inv M hdet] using hcomp.symm
theorem stateMatToCLM_inv_mul_apply {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsUnit M)
    (v : StateVec) : stateMatToCLM M⁻¹ (stateMatToCLM M v) = v := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hcomp := congrArg (fun L : StateVec →L[ℝ] StateVec ↦ L v) (stateMatToCLM_mul M⁻¹ M)
  simpa [Matrix.nonsing_inv_mul M hdet] using hcomp.symm
theorem inner_stateMatToCLM_left (M : Matrix (Fin 3) (Fin 3) ℝ) (u v : StateVec) :
    ⟪stateMatToCLM M u, v⟫_ℝ = ⟪u, stateMatToCLM M.transpose v⟫_ℝ := by
  simp only [PiLp.inner_apply, stateMatToCLM_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial]; ring

/-- Explicit $3 \times 3$ Jacobian matrix $f'(u)$ of `hivVectorField`. -/
def hivForwardJacobian (P : HIVRates) (d_t E_t : ℝ) (u : StateVec) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ match i.1, j.1 with
    | 0, 0 => -P.β₁ * u 2 - P.μ | 0, 1 => 0 | 0, 2 => -P.β₁ * u 0
    | 1, 0 => P.β₁ * u 2 | 1, 1 => -d_t * E_t | 1, 2 => P.β₁ * u 0
    | 2, 0 => -P.β₂ * u 2 | 2, 1 => P.ρ | _, _ => -P.β₂ * u 0 - P.c

theorem hivForwardJacobian_def (P : HIVRates) (d_t E_t : ℝ) (u : StateVec) :
    hivForwardJacobian P d_t E_t u = Matrix.of fun i j : Fin 3 ↦ match i.1, j.1 with
      | 0, 0 => -P.β₁ * u 2 - P.μ | 0, 1 => 0 | 0, 2 => -P.β₁ * u 0
      | 1, 0 => P.β₁ * u 2 | 1, 1 => -d_t * E_t | 1, 2 => P.β₁ * u 0
      | 2, 0 => -P.β₂ * u 2 | 2, 1 => P.ρ | _, _ => -P.β₂ * u 0 - P.c := by rfl

/-- Explicit $3 \times 3$ Jacobian matrix $\tilde{f}'(\lambda)$ of `hivAdjointVectorField` (lines
1157--1173). -/
def hivAdjointJacobian (P : HIVRates) (d_t E_t : ℝ) (u : StateVec) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ match i.1, j.1 with
    | 0, 0 => P.β₁ * u 2 + P.μ | 0, 1 => -P.β₁ * u 2 | 0, 2 => P.β₂ * u 2
    | 1, 0 => 0 | 1, 1 => d_t * E_t | 1, 2 => -P.ρ
    | 2, 0 => P.β₁ * u 0 | 2, 1 => -P.β₁ * u 0 | _, _ => P.c + P.β₂ * u 0

theorem hivAdjointJacobian_def (P : HIVRates) (d_t E_t : ℝ) (u : StateVec) :
    hivAdjointJacobian P d_t E_t u = Matrix.of fun i j : Fin 3 ↦ match i.1, j.1 with
      | 0, 0 => P.β₁ * u 2 + P.μ | 0, 1 => -P.β₁ * u 2 | 0, 2 => P.β₂ * u 2
      | 1, 0 => 0 | 1, 1 => d_t * E_t | 1, 2 => -P.ρ
      | 2, 0 => P.β₁ * u 0 | 2, 1 => -P.β₁ * u 0 | _, _ => P.c + P.β₂ * u 0 := by rfl

section JacobianEntries
variable (P : HIVRates) (d_t E_t : ℝ) (u : StateVec)
@[simp] theorem hivForwardJacobian_00 : hivForwardJacobian P d_t E_t u 0 0 = -P.β₁ * u 2 - P.μ := by
  rfl
@[simp] theorem hivForwardJacobian_01 : hivForwardJacobian P d_t E_t u 0 1 = 0 := by rfl
@[simp] theorem hivForwardJacobian_02 : hivForwardJacobian P d_t E_t u 0 2 = -P.β₁ * u 0 := by rfl
@[simp] theorem hivForwardJacobian_10 : hivForwardJacobian P d_t E_t u 1 0 = P.β₁ * u 2 := by rfl
@[simp] theorem hivForwardJacobian_11 : hivForwardJacobian P d_t E_t u 1 1 = -d_t * E_t := by rfl
@[simp] theorem hivForwardJacobian_12 : hivForwardJacobian P d_t E_t u 1 2 = P.β₁ * u 0 := by rfl
@[simp] theorem hivForwardJacobian_20 : hivForwardJacobian P d_t E_t u 2 0 = -P.β₂ * u 2 := by rfl
@[simp] theorem hivForwardJacobian_21 : hivForwardJacobian P d_t E_t u 2 1 = P.ρ := by rfl
@[simp] theorem hivForwardJacobian_22 : hivForwardJacobian P d_t E_t u 2 2 = -P.β₂ * u 0 - P.c := by
  rfl
@[simp] theorem hivAdjointJacobian_00 : hivAdjointJacobian P d_t E_t u 0 0 = P.β₁ * u 2 + P.μ := by
  rfl
@[simp] theorem hivAdjointJacobian_01 : hivAdjointJacobian P d_t E_t u 0 1 = -P.β₁ * u 2 := by rfl
@[simp] theorem hivAdjointJacobian_02 : hivAdjointJacobian P d_t E_t u 0 2 = P.β₂ * u 2 := by rfl
@[simp] theorem hivAdjointJacobian_10 : hivAdjointJacobian P d_t E_t u 1 0 = 0 := by rfl
@[simp] theorem hivAdjointJacobian_11 : hivAdjointJacobian P d_t E_t u 1 1 = d_t * E_t := by rfl
@[simp] theorem hivAdjointJacobian_12 : hivAdjointJacobian P d_t E_t u 1 2 = -P.ρ := by rfl
@[simp] theorem hivAdjointJacobian_20 : hivAdjointJacobian P d_t E_t u 2 0 = P.β₁ * u 0 := by rfl
@[simp] theorem hivAdjointJacobian_21 : hivAdjointJacobian P d_t E_t u 2 1 = -P.β₁ * u 0 := by rfl
@[simp] theorem hivAdjointJacobian_22 : hivAdjointJacobian P d_t E_t u 2 2 = P.c + P.β₂ * u 0 := by
  rfl
end JacobianEntries

/-- Exact transpose duality: $\tilde{f}'(\lambda) = -(f'(u))^\top$. -/
theorem hivAdjointJacobian_eq_neg_transpose (P : HIVRates) (d_t E_t : ℝ) (u : StateVec) :
    hivAdjointJacobian P d_t E_t u = -(hivForwardJacobian P d_t E_t u).transpose := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [hivAdjointJacobian_def, hivForwardJacobian_def, Matrix.neg_apply,
      Matrix.transpose_apply, Matrix.of_apply] <;> ring

theorem hivVectorField_sub_linearization (P : HIVRates) (d E : ℝ → ℝ) (t : ℝ) (u y : StateVec) :
    hivVectorField P d E t y - hivVectorField P d E t u -
        stateMatToCLM (hivForwardJacobian P (d t) (E t) u) (y - u) =
      mkStateVec (-P.β₁ * (y 0 - u 0) * (y 2 - u 2)) (P.β₁ * (y 0 - u 0) * (y 2 - u 2))
        (-P.β₂ * (y 0 - u 0) * (y 2 - u 2)) := by
  ext i; fin_cases i <;> simp [PiLp.sub_apply, Fin.sum_univ_three] <;> ring

theorem hivAdjointVectorField_eq_zero_add_jacobian (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ)
    (uCurve : ℝ → StateVec) (t : ℝ) (lam : StateVec) :
    hivAdjointVectorField P d E g₁ g₂ z₁ z₂ uCurve t lam =
      hivAdjointVectorField P d E g₁ g₂ z₁ z₂ uCurve t 0 +
        stateMatToCLM (hivAdjointJacobian P (d t) (E t) (uCurve t)) lam := by
  ext i; fin_cases i <;> simp [PiLp.add_apply, Fin.sum_univ_three] <;> ring

/-- Fréchet differentiability of `hivVectorField` with Jacobian `hivForwardJacobian`. -/
theorem hasFDerivAt_hivVectorField (P : HIVRates) (d E : ℝ → ℝ) (t : ℝ) (u : StateVec) :
    HasFDerivAt (hivVectorField P d E t)
      (stateMatToCLM (hivForwardJacobian P (d t) (E t) u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  let C : ℝ := 2 * |P.β₁| + |P.β₂| + 1
  have hC : 0 < C := by positivity
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : StateVec) (div_pos hε hC)] with h hh_ball
  have hh_lt : ‖h‖ < ε / C := by simpa [Metric.mem_ball, dist_zero_right] using hh_ball
  have hCh : C * ‖h‖ ≤ ε := by have hle := hh_lt.le; rwa [le_div_iff₀ hC, mul_comm] at hle
  have hrem := hivVectorField_sub_linearization P d E t u (u + h)
  simp only [add_sub_cancel_left, PiLp.add_apply] at hrem
  have h02 : |h 0 * h 2| ≤ ‖h‖ ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (coord_le_norm h 0) (coord_le_norm h 2) (abs_nonneg _) (norm_nonneg _)
  have hnorm_rem : ‖mkStateVec (-P.β₁ * h 0 * h 2) (P.β₁ * h 0 * h 2) (-P.β₂ * h 0 * h 2)‖ ≤
      C * ‖h‖ ^ 2 := by
    calc ‖mkStateVec (-P.β₁ * h 0 * h 2) (P.β₁ * h 0 * h 2) (-P.β₂ * h 0 * h 2)‖
        ≤ |-P.β₁ * h 0 * h 2| + |P.β₁ * h 0 * h 2| + |-P.β₂ * h 0 * h 2| := norm_le_sum_abs _
      _ = (2 * |P.β₁| + |P.β₂|) * |h 0 * h 2| := by simp only [mul_assoc, abs_mul, abs_neg]; ring
      _ ≤ (2 * |P.β₁| + |P.β₂|) * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_left h02 (by positivity)
      _ ≤ C * ‖h‖ ^ 2 := by dsimp only [C]; nlinarith [sq_nonneg ‖h‖]
  rw [hrem]
  calc ‖mkStateVec (-P.β₁ * h 0 * h 2) (P.β₁ * h 0 * h 2) (-P.β₂ * h 0 * h 2)‖
      ≤ C * ‖h‖ ^ 2 := hnorm_rem
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hCh (norm_nonneg h)

/-- Fréchet differentiability of `forwardEulerResidual`: $V'(u) = I - \tau_k f'(u)$. -/
theorem hasFDerivAt_forwardEulerResidual (P : HIVRates) (d E : ℝ → ℝ) (t τ_k : ℝ)
    (uPrev u : StateVec) : HasFDerivAt (forwardEulerResidual P d E t τ_k uPrev)
      (stateMatToCLM (1 - τ_k • hivForwardJacobian P (d t) (E t) u)) u := by
  have hd : HasFDerivAt (fun x : StateVec ↦ (x - τ_k • hivVectorField P d E t x) - uPrev)
      (ContinuousLinearMap.id ℝ StateVec -
        τ_k • stateMatToCLM (hivForwardJacobian P (d t) (E t) u)) u :=
    ((hasFDerivAt_id u).sub
      ((hasFDerivAt_hivVectorField P d E t u).const_smul τ_k)).sub_const uPrev
  rwa [stateMatToCLM_sub, stateMatToCLM_one, stateMatToCLM_smul]

/-- Fréchet differentiability of `hivAdjointVectorField` with Jacobian `hivAdjointJacobian`. -/
theorem hasFDerivAt_hivAdjointVectorField (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ)
    (uCurve : ℝ → StateVec) (t : ℝ) (lam : StateVec) :
    HasFDerivAt (hivAdjointVectorField P d E g₁ g₂ z₁ z₂ uCurve t)
      (stateMatToCLM (hivAdjointJacobian P (d t) (E t) (uCurve t))) lam := by
  let L := stateMatToCLM (hivAdjointJacobian P (d t) (E t) (uCurve t))
  rw [funext (hivAdjointVectorField_eq_zero_add_jacobian P d E g₁ g₂ z₁ z₂ uCurve t)]
  have hd := (hasFDerivAt_const (hivAdjointVectorField P d E g₁ g₂ z₁ z₂ uCurve t 0) lam).add
    (L.hasFDerivAt (x := lam))
  rwa [zero_add] at hd

/-- Fréchet differentiability of `adjointEulerResidual`: $R'(\lambda) = I + \tau_k \tilde{f}'$. -/
theorem hasFDerivAt_adjointEulerResidual (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ)
    (uCurve : ℝ → StateVec) (t τ_k : ℝ) (lamNext lam : StateVec) :
    HasFDerivAt (adjointEulerResidual P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext)
      (stateMatToCLM (1 + τ_k • hivAdjointJacobian P (d t) (E t) (uCurve t))) lam := by
  have hdAdj := hasFDerivAt_hivAdjointVectorField P d E g₁ g₂ z₁ z₂ uCurve t lam
  have hd : HasFDerivAt
      (fun x : StateVec ↦
        (x + τ_k • hivAdjointVectorField P d E g₁ g₂ z₁ z₂ uCurve t x) - lamNext)
      (ContinuousLinearMap.id ℝ StateVec +
        τ_k • stateMatToCLM (hivAdjointJacobian P (d t) (E t) (uCurve t))) lam :=
    ((hasFDerivAt_id lam).add (hdAdj.const_smul τ_k)).sub_const lamNext
  rwa [stateMatToCLM_add, stateMatToCLM_one, stateMatToCLM_smul]

/-! ### 3. Newton Iteration Maps and Exact 1-Step Adjoint Convergence -/

/-- Forward implicit Euler Newton matrix $V'(\tilde{u}) = I - \tau_k f'(\tilde{u})$. -/
def forwardNewtonMatrix (P : HIVRates) (d_t E_t τ_k : ℝ) (u : StateVec) :
    Matrix (Fin 3) (Fin 3) ℝ := 1 - τ_k • hivForwardJacobian P d_t E_t u

theorem forwardNewtonMatrix_def (P : HIVRates) (d_t E_t τ_k : ℝ) (u : StateVec) :
    forwardNewtonMatrix P d_t E_t τ_k u = 1 - τ_k • hivForwardJacobian P d_t E_t u := by rfl

/-- Single Newton update $\tilde{u}^{n+1} = \tilde{u}^n - [V'(\tilde{u}^n)]^{-1} V(\tilde{u}^n)$. -/
def forwardNewtonStep (P : HIVRates) (d E : ℝ → ℝ) (t τ_k : ℝ) (uPrev u : StateVec) : StateVec :=
  u - stateMatToCLM (forwardNewtonMatrix P (d t) (E t) τ_k u)⁻¹
    (forwardEulerResidual P d E t τ_k uPrev u)

theorem forwardNewtonStep_def (P : HIVRates) (d E : ℝ → ℝ) (t τ_k : ℝ) (uPrev u : StateVec) :
    forwardNewtonStep P d E t τ_k uPrev u =
      u - stateMatToCLM (forwardNewtonMatrix P (d t) (E t) τ_k u)⁻¹
        (forwardEulerResidual P d E t τ_k uPrev u) := by rfl
theorem forwardNewtonStep_eq_self_iff (P : HIVRates) (d E : ℝ → ℝ) (t τ_k : ℝ)
    (uPrev u : StateVec) (hUnit : IsUnit (forwardNewtonMatrix P (d t) (E t) τ_k u)) :
    forwardNewtonStep P d E t τ_k uPrev u = u ↔
      forwardEulerResidual P d E t τ_k uPrev u = 0 := by
  rw [forwardNewtonStep_def, sub_eq_self]
  exact ⟨fun h ↦ by simpa [h] using
    (stateMatToCLM_mul_inv_apply hUnit (forwardEulerResidual P d E t τ_k uPrev u)).symm,
    fun h ↦ by simp [h]⟩
theorem forwardNewtonStep_eq_self_iff_of_det_ne_zero (P : HIVRates) (d E : ℝ → ℝ) (t τ_k : ℝ)
    (uPrev u : StateVec) (hdet : (forwardNewtonMatrix P (d t) (E t) τ_k u).det ≠ 0) :
    forwardNewtonStep P d E t τ_k uPrev u = u ↔
      forwardEulerResidual P d E t τ_k uPrev u = 0 :=
  forwardNewtonStep_eq_self_iff P d E t τ_k uPrev u
    ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit)

/-- Backward adjoint implicit Euler Newton matrix $R'(\tilde{\lambda}) = I + \tau_k \tilde{f}'(u)$.
-/
def adjointNewtonMatrix (P : HIVRates) (d_t E_t τ_k : ℝ) (u : StateVec) :
    Matrix (Fin 3) (Fin 3) ℝ := 1 + τ_k • hivAdjointJacobian P d_t E_t u

theorem adjointNewtonMatrix_def (P : HIVRates) (d_t E_t τ_k : ℝ) (u : StateVec) :
    adjointNewtonMatrix P d_t E_t τ_k u = 1 + τ_k • hivAdjointJacobian P d_t E_t u := by rfl

/-- Exact transpose identity: $I + \tau_k \tilde{f}'(u) = (I - \tau_k f'(u))^\top$. -/
theorem adjointNewtonMatrix_eq_transpose_forwardNewtonMatrix (P : HIVRates) (d_t E_t τ_k : ℝ)
    (u : StateVec) :
    adjointNewtonMatrix P d_t E_t τ_k u = (forwardNewtonMatrix P d_t E_t τ_k u).transpose := by
  rw [adjointNewtonMatrix_def, forwardNewtonMatrix_def, hivAdjointJacobian_eq_neg_transpose,
    Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, smul_neg, sub_eq_add_neg]

@[simp] theorem det_adjointNewtonMatrix (P : HIVRates) (d_t E_t τ_k : ℝ) (u : StateVec) :
    (adjointNewtonMatrix P d_t E_t τ_k u).det = (forwardNewtonMatrix P d_t E_t τ_k u).det := by
  rw [adjointNewtonMatrix_eq_transpose_forwardNewtonMatrix, Matrix.det_transpose]
theorem isUnit_adjointNewtonMatrix_iff (P : HIVRates) (d_t E_t τ_k : ℝ) (u : StateVec) :
    IsUnit (adjointNewtonMatrix P d_t E_t τ_k u) ↔
      IsUnit (forwardNewtonMatrix P d_t E_t τ_k u) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, det_adjointNewtonMatrix]
theorem adjointEulerResidual_eq_zero_add_newtonMatrix (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ)
    (uCurve : ℝ → StateVec) (t τ_k : ℝ) (lamNext lam : StateVec) :
    adjointEulerResidual P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext lam =
      adjointEulerResidual P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext 0 +
        stateMatToCLM (adjointNewtonMatrix P (d t) (E t) τ_k (uCurve t)) lam := by
  ext i; fin_cases i <;>
    simp [adjointEulerResidual_def, adjointNewtonMatrix_def, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, Matrix.one_apply, Fin.sum_univ_three] <;> ring

/-- Single Newton update $\tilde{\lambda}^{n+1} = \tilde{\lambda}^n -
[R'(\tilde{\lambda}^n)]^{-1} R(\tilde{\lambda}^n)$. -/
def adjointNewtonStep (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ) (uCurve : ℝ → StateVec)
    (t τ_k : ℝ) (lamNext lam : StateVec) : StateVec :=
  lam - stateMatToCLM (adjointNewtonMatrix P (d t) (E t) τ_k (uCurve t))⁻¹
    (adjointEulerResidual P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext lam)

theorem adjointNewtonStep_def (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ) (uCurve : ℝ → StateVec)
    (t τ_k : ℝ) (lamNext lam : StateVec) :
    adjointNewtonStep P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext lam =
      lam - stateMatToCLM (adjointNewtonMatrix P (d t) (E t) τ_k (uCurve t))⁻¹
        (adjointEulerResidual P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext lam) := by rfl
theorem adjointNewtonStep_eq_self_iff (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ)
    (uCurve : ℝ → StateVec) (t τ_k : ℝ) (lamNext lam : StateVec)
    (hUnit : IsUnit (adjointNewtonMatrix P (d t) (E t) τ_k (uCurve t))) :
    adjointNewtonStep P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext lam = lam ↔
      adjointEulerResidual P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext lam = 0 := by
  rw [adjointNewtonStep_def, sub_eq_self]
  exact ⟨fun h ↦ by simpa [h] using (stateMatToCLM_mul_inv_apply hUnit
      (adjointEulerResidual P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext lam)).symm,
    fun h ↦ by simp [h]⟩
theorem adjointNewtonStep_eq_neg_inv_residual_zero (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ)
    (uCurve : ℝ → StateVec) (t τ_k : ℝ) (lamNext lam₁ : StateVec)
    (hUnit : IsUnit (adjointNewtonMatrix P (d t) (E t) τ_k (uCurve t))) :
    adjointNewtonStep P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext lam₁ =
      -stateMatToCLM (adjointNewtonMatrix P (d t) (E t) τ_k (uCurve t))⁻¹
        (adjointEulerResidual P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext 0) := by
  rw [adjointNewtonStep_def,
    adjointEulerResidual_eq_zero_add_newtonMatrix P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext lam₁,
    map_add, stateMatToCLM_inv_mul_apply hUnit]; abel
theorem adjointNewtonStep_independent_of_guess (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ)
    (uCurve : ℝ → StateVec) (t τ_k : ℝ) (lamNext lam₁ lam₂ : StateVec)
    (hUnit : IsUnit (adjointNewtonMatrix P (d t) (E t) τ_k (uCurve t))) :
    adjointNewtonStep P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext lam₁ =
      adjointNewtonStep P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext lam₂ := by
  rw [adjointNewtonStep_eq_neg_inv_residual_zero P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext lam₁ hUnit,
    adjointNewtonStep_eq_neg_inv_residual_zero P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext lam₂ hUnit]

/-- **Exact 1-step convergence of Newton's method for the backward adjoint Euler equation**:
whenever `adjointNewtonMatrix` is invertible, a single Newton step from **any** initial guess
$\lambda_1 \in \mathbb{R}^3$ solves `adjointEulerResidual = 0` exactly. -/
theorem adjointEulerResidual_adjointNewtonStep_eq_zero (P : HIVRates) (d E g₁ g₂ z₁ z₂ : ℝ → ℝ)
    (uCurve : ℝ → StateVec) (t τ_k : ℝ) (lamNext lam₁ : StateVec)
    (hUnit : IsUnit (adjointNewtonMatrix P (d t) (E t) τ_k (uCurve t))) :
    adjointEulerResidual P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext
      (adjointNewtonStep P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext lam₁) = 0 := by
  rw [adjointNewtonStep_eq_neg_inv_residual_zero P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext lam₁ hUnit,
    adjointEulerResidual_eq_zero_add_newtonMatrix, map_neg, stateMatToCLM_mul_inv_apply hUnit,
    add_neg_cancel]

theorem adjointEulerResidual_eq_zero_iff_eq_adjointNewtonStep (P : HIVRates)
    (d E g₁ g₂ z₁ z₂ : ℝ → ℝ) (uCurve : ℝ → StateVec) (t τ_k : ℝ) (lamNext lam : StateVec)
    (hUnit : IsUnit (adjointNewtonMatrix P (d t) (E t) τ_k (uCurve t))) :
    adjointEulerResidual P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext lam = 0 ↔
      lam = adjointNewtonStep P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext 0 :=
  ⟨fun h0 ↦ by
    have hs := adjointNewtonStep_independent_of_guess P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext lam 0
      hUnit
    rwa [adjointNewtonStep_def, h0, map_zero, sub_zero] at hs,
   fun hlam ↦ hlam ▸
    adjointEulerResidual_adjointNewtonStep_eq_zero P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext 0 hUnit⟩

/-! ### 4. Jacobian Determinants, Table 1 Singularity Counterexample, and Small-Step Bounds -/

/-- Closed-form determinant of `hivForwardJacobian`. -/
theorem det_hivForwardJacobian (P : HIVRates) (d_t E_t : ℝ) (u : StateVec) :
    (hivForwardJacobian P d_t E_t u).det =
      -(d_t * E_t * (P.μ * P.c + P.μ * P.β₂ * u 0 + P.c * P.β₁ * u 2)) +
        P.ρ * P.β₁ * P.μ * u 0 := by rw [Matrix.det_fin_three]; simp; ring

/-- Determinant duality: $\det \tilde{f}'(\lambda) = -\det f'(u)$. -/
theorem det_hivAdjointJacobian (P : HIVRates) (d_t E_t : ℝ) (u : StateVec) :
    (hivAdjointJacobian P d_t E_t u).det = -(hivForwardJacobian P d_t E_t u).det := by
  rw [hivAdjointJacobian_eq_neg_transpose, Matrix.det_neg, Fintype.card_fin, Matrix.det_transpose]
  ring

/-- Sign regime when $\rho \beta_1 \le d_t E_t \beta_2$: $\det f'(u) < 0 < \det \tilde{f}'$. -/
theorem det_hivForwardJacobian_neg_of_le (P : HIVRates) [IsPhysiologicalRates P]
    {d_t E_t : ℝ} (hd : 0 < d_t) (hE : 0 < E_t) {u : StateVec} (hu0 : 0 ≤ u 0)
    (hu2 : 0 ≤ u 2) (hreg : P.ρ * P.β₁ ≤ d_t * E_t * P.β₂) :
    (hivForwardJacobian P d_t E_t u).det < 0 ∧ 0 < (hivAdjointJacobian P d_t E_t u).det := by
  have hμ := IsPhysiologicalRates.μ_pos (P := P)
  have hc := IsPhysiologicalRates.c_pos (P := P)
  have hβ₁ := IsPhysiologicalRates.β₁_pos (P := P)
  have hdet : (hivForwardJacobian P d_t E_t u).det < 0 := by
    rw [det_hivForwardJacobian]
    have hbase : 0 < d_t * E_t * (P.μ * P.c + P.c * P.β₁ * u 2) := by positivity
    have hslope : P.μ * (P.ρ * P.β₁ - d_t * E_t * P.β₂) * u 0 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hμ.le (sub_nonpos.mpr hreg))
        hu0
    linarith
  exact ⟨hdet, by rw [det_hivAdjointJacobian]; linarith⟩

/-- Sign regime at $u_1 = 0$: $\det f'(u) < 0 < \det \tilde{f}'(\lambda)$ for all $u_3 \ge 0$. -/
theorem det_hivForwardJacobian_neg_of_u0_eq_zero (P : HIVRates) [IsPhysiologicalRates P]
    {d_t E_t : ℝ} (hd : 0 < d_t) (hE : 0 < E_t) {u : StateVec} (hu0 : u 0 = 0)
    (hu2 : 0 ≤ u 2) :
    (hivForwardJacobian P d_t E_t u).det < 0 ∧ 0 < (hivAdjointJacobian P d_t E_t u).det := by
  have hμ := IsPhysiologicalRates.μ_pos (P := P)
  have hc := IsPhysiologicalRates.c_pos (P := P)
  have hβ₁ := IsPhysiologicalRates.β₁_pos (P := P)
  have hdet : (hivForwardJacobian P d_t E_t u).det < 0 := by
    rw [det_hivForwardJacobian, hu0]
    have hpos : 0 < d_t * E_t * (P.μ * P.c + P.c * P.β₁ * u 2) := by positivity
    linarith
  exact ⟨hdet, by rw [det_hivAdjointJacobian]; linarith⟩

/-- General positive-state Jacobian singularity theorem when $d_t E_t \beta_2 < \rho \beta_1$. -/
theorem exists_positive_state_det_hivForwardJacobian_eq_zero (P : HIVRates)
    [IsPhysiologicalRates P] {d_t E_t : ℝ} (hd : 0 < d_t) (hE : 0 < E_t)
    (hsuper : d_t * E_t * P.β₂ < P.ρ * P.β₁) {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) :
    ∃ u : StateVec, (∀ i : Fin 3, 0 < u i) ∧ IsAdmissibleInitState u ∧
      u 1 = u₁ ∧ u 2 = u₂ ∧ (hivForwardJacobian P d_t E_t u).det = 0 ∧
      (hivAdjointJacobian P d_t E_t u).det = 0 := by
  have hμ := IsPhysiologicalRates.μ_pos (P := P)
  have hc := IsPhysiologicalRates.c_pos (P := P)
  have hβ₁ := IsPhysiologicalRates.β₁_pos (P := P)
  let num : ℝ := d_t * E_t * (P.μ * P.c + P.c * P.β₁ * u₂)
  let den : ℝ := P.μ * (P.ρ * P.β₁ - d_t * E_t * P.β₂)
  have hnum : 0 < num := by dsimp only [num]; positivity
  have hden : 0 < den := mul_pos hμ (sub_pos.mpr hsuper)
  let u₀ : ℝ := num / den
  have hu₀ : 0 < u₀ := div_pos hnum hden
  let u : StateVec := mkStateVec u₀ u₁ u₂
  have hall : ∀ i : Fin 3, 0 < u i := fun i ↦ by fin_cases i <;> simp [u, hu₀, hu₁, hu₂]
  have hdet_f : (hivForwardJacobian P d_t E_t u).det = 0 := by
    rw [det_hivForwardJacobian]; simp only [u, mkStateVec_zero, mkStateVec_two]
    have hmul : den * u₀ = num := mul_div_cancel₀ num hden.ne'
    dsimp only [num, den] at hmul; linarith
  exact ⟨u, hall, ⟨hu₀, hu₁.le, hu₂⟩, rfl, rfl, hdet_f,
    by rw [det_hivAdjointJacobian, hdet_f, neg_zero]⟩

private lemma table1Rates_β₁_val : table1Rates.β₁ = 24 / 10 ^ 9 := by rfl
private lemma table1Rates_β₂_val : table1Rates.β₂ = 24 / 10 ^ 9 := by rfl
private lemma table1Rates_ρ_val : table1Rates.ρ = 10 ^ 3 := by rfl
private lemma table1DeathRate_val : table1DeathRate = 26 / 100 := by rfl

/-- Clinical Table 1 singularity counterexample across the entire admissible range
$E_t \in [1, 10]$. -/
theorem exists_positive_state_det_hivForwardJacobian_eq_zero_table1_of_mem_Icc
    {E_t : ℝ} (hE : E_t ∈ Set.Icc (1 : ℝ) 10) :
    ∃ u : StateVec, (∀ i : Fin 3, 0 < u i) ∧ IsAdmissibleInitState u ∧
      u 1 = 1 ∧ u 2 = 1 ∧ (hivForwardJacobian table1Rates table1DeathRate E_t u).det = 0 ∧
      (hivAdjointJacobian table1Rates table1DeathRate E_t u).det = 0 := by
  have hsuper : table1DeathRate * E_t * table1Rates.β₂ < table1Rates.ρ * table1Rates.β₁ := by
    rw [table1DeathRate_val, table1Rates_β₂_val, table1Rates_ρ_val, table1Rates_β₁_val]
    nlinarith [hE.2]
  exact exists_positive_state_det_hivForwardJacobian_eq_zero table1Rates
    table1DeathRate_pos (lt_of_lt_of_le zero_lt_one hE.1) hsuper zero_lt_one zero_lt_one

/-- **Counterexample to `arXiv:2508.13123v1`, Section 5, lines 1177--1179**: for `table1Rates`,
`table1DeathRate = 0.26`, and $E_t = 1$, there exists $u = (u_1, 1, 1)^\top \in (0, \infty)^3$ at
which both `hivForwardJacobian` and `hivAdjointJacobian` have zero determinant. -/
theorem exists_positive_state_det_hivForwardJacobian_eq_zero_table1 :
    ∃ u : StateVec, (∀ i : Fin 3, 0 < u i) ∧ IsAdmissibleInitState u ∧
      u 1 = 1 ∧ u 2 = 1 ∧ (hivForwardJacobian table1Rates table1DeathRate 1 u).det = 0 ∧
      (hivAdjointJacobian table1Rates table1DeathRate 1 u).det = 0 :=
  exists_positive_state_det_hivForwardJacobian_eq_zero_table1_of_mem_Icc ⟨le_rfl, by norm_num⟩

private def matTrace3 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := A 0 0 + A 1 1 + A 2 2
private def matPrinMinorSum3 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
    (A 1 1 * A 2 2 - A 1 2 * A 2 1)
private lemma det_one_sub_smul_fin_three (A : Matrix (Fin 3) (Fin 3) ℝ) (τ : ℝ) :
    (1 - τ • A).det = 1 - matTrace3 A * τ + matPrinMinorSum3 A * τ ^ 2 - A.det * τ ^ 3 := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [matTrace3, matPrinMinorSum3, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul]; norm_num; ring

/-- Explicit strictly positive time-step threshold guaranteeing simultaneous nonsingularity of both
Newton matrices $V'(u) = I - \tau_k f'(u)$ and $R'(\lambda) = I + \tau_k \tilde{f}'(u)$. -/
def newtonStepBound (P : HIVRates) (d_t E_t : ℝ) (u : StateVec) : ℝ :=
  let A := hivForwardJacobian P d_t E_t u
  1 / (2 * (|matTrace3 A| + |matPrinMinorSum3 A| + |A.det| + 1))

theorem newtonStepBound_pos (P : HIVRates) (d_t E_t : ℝ) (u : StateVec) :
    0 < newtonStepBound P d_t E_t u := by dsimp only [newtonStepBound]; positivity

theorem half_lt_det_forwardNewtonMatrix_of_abs_lt (P : HIVRates) (d_t E_t : ℝ) (u : StateVec)
    {τ_k : ℝ} (hτ : |τ_k| < newtonStepBound P d_t E_t u) :
    (1 / 2 : ℝ) < (forwardNewtonMatrix P d_t E_t τ_k u).det := by
  let A := hivForwardJacobian P d_t E_t u
  let B : ℝ := |matTrace3 A| + |matPrinMinorSum3 A| + |A.det| + 1
  have hB_ge_one : 1 ≤ B := by
    dsimp only [B]; linarith [abs_nonneg (matTrace3 A), abs_nonneg (matPrinMinorSum3 A),
      abs_nonneg A.det]
  have h2B_pos : 0 < 2 * B := by positivity
  have hBτ : B * |τ_k| < 1 / 2 := by
    have hlt : |τ_k| < 1 / (2 * B) := hτ; rw [lt_div_iff₀ h2B_pos] at hlt; linarith
  have hτ_le_one : |τ_k| ≤ 1 := by nlinarith [abs_nonneg τ_k]
  have hτ2 : |τ_k| ^ 2 ≤ |τ_k| := by nlinarith [abs_nonneg τ_k]
  have hτ3 : |τ_k| ^ 3 ≤ |τ_k| := by nlinarith [abs_nonneg τ_k, sq_nonneg |τ_k|]
  rw [forwardNewtonMatrix_def, det_one_sub_smul_fin_three A τ_k]
  have hrem : |-(matTrace3 A * τ_k) + matPrinMinorSum3 A * τ_k ^ 2 - A.det * τ_k ^ 3| ≤
      (|matTrace3 A| + |matPrinMinorSum3 A| + |A.det|) * |τ_k| := by
    have h1 := abs_sub (-(matTrace3 A * τ_k) + matPrinMinorSum3 A * τ_k ^ 2) (A.det * τ_k ^ 3)
    have h2 := abs_add_le (-(matTrace3 A * τ_k)) (matPrinMinorSum3 A * τ_k ^ 2)
    simp only [abs_neg, abs_mul, abs_pow] at h1 h2
    nlinarith [abs_nonneg (matTrace3 A), abs_nonneg (matPrinMinorSum3 A), abs_nonneg A.det]
  have hrem_lt : |-(matTrace3 A * τ_k) + matPrinMinorSum3 A * τ_k ^ 2 - A.det * τ_k ^ 3| <
      1 / 2 := by dsimp only [B] at hBτ; nlinarith [abs_nonneg τ_k]
  linarith [neg_lt_of_abs_lt hrem_lt]

/-- **Genuine small-step repair for Newton's method**: for every
$|\tau_k| < \text{newtonStepBound}(P, d_t, E_t, u)$, both `forwardNewtonMatrix` and
`adjointNewtonMatrix` are invertible (`IsUnit`). -/
theorem isUnit_forwardNewtonMatrix_and_adjointNewtonMatrix (P : HIVRates) (d_t E_t : ℝ)
    (u : StateVec) {τ_k : ℝ} (hτ : |τ_k| < newtonStepBound P d_t E_t u) :
    IsUnit (forwardNewtonMatrix P d_t E_t τ_k u) ∧
      IsUnit (adjointNewtonMatrix P d_t E_t τ_k u) := by
  have hdet_pos : (0 : ℝ) < (forwardNewtonMatrix P d_t E_t τ_k u).det :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans
      (half_lt_det_forwardNewtonMatrix_of_abs_lt P d_t E_t u hτ)
  have hUnit_f : IsUnit (forwardNewtonMatrix P d_t E_t τ_k u) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet_pos.ne'.isUnit
  exact ⟨hUnit_f, (isUnit_adjointNewtonMatrix_iff P d_t E_t τ_k u).mpr hUnit_f⟩

/-- Small-step exact 1-step convergence corollary for `adjointNewtonStep`. -/
theorem adjointEulerResidual_adjointNewtonStep_eq_zero_of_lt_newtonStepBound (P : HIVRates)
    (d E g₁ g₂ z₁ z₂ : ℝ → ℝ) (uCurve : ℝ → StateVec) (t : ℝ) {τ_k : ℝ} (hτ0 : 0 ≤ τ_k)
    (hτ : τ_k < newtonStepBound P (d t) (E t) (uCurve t)) (lamNext lam₁ : StateVec) :
    adjointEulerResidual P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext
      (adjointNewtonStep P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext lam₁) = 0 := by
  have habs : |τ_k| < newtonStepBound P (d t) (E t) (uCurve t) := by rwa [abs_of_nonneg hτ0]
  exact adjointEulerResidual_adjointNewtonStep_eq_zero P d E g₁ g₂ z₁ z₂ uCurve t τ_k lamNext lam₁
    (isUnit_forwardNewtonMatrix_and_adjointNewtonMatrix P (d t) (E t) (uCurve t) habs).2

end Papers.arxiv_2508_13123

end
