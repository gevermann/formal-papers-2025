module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Sun, Xianping Wu, Xun Li, "Weak
   Closed-loop Solvability for Discrete-time Linear-Quadratic Optimal Control",
   arXiv:2502.11415, https://arxiv.org/abs/2502.11415. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11415.RiccatiBase

import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Closed-Loop Solvability via the Generalized Riccati Equation

Necessary and sufficient conditions for closed-loop solvability of discrete-time indefinite
linear-quadratic optimal control problems (`arXiv:2502.11415v1`, Section II, Theorem 1).

## Main declarations

- `LQSystem.closedLoopSolvable_of_riccati`: Theorem 1 (Sufficiency).
- `LQSystem.closedLoopTransition`, `LQSystem.riccatiBackwardSeq`: homogeneous closed-loop
  fundamental matrix $\Phi_{t,0}$ and backward Riccati recursion starting from $P_N = H$.
- `LQSystem.riccati_of_closedLoopSolvable`,
  `LQSystem.closedLoopSolvable_iff_riccati_of_surjective`: Theorem 1 (Necessity and equivalence
  under surjective closed-loop state transitions).

## Source correspondence

Compiled source `main.tex` (`arXiv:2502.11415v1`), Section II:
- Theorem 1: `LQSystem.closedLoopSolvable_of_riccati`, `LQSystem.riccati_of_closedLoopSolvable`,
  `LQSystem.closedLoopSolvable_iff_riccati_of_surjective`.

## Formalization notes

In Theorem 1, the necessity inference from
$(\hat{R}_t K^*_t + B_t^\top P_{t+1} A_t + S_t)\bar{x}_t = 0$ to the range inclusion and gain
stationarity equation holds on the image of the closed-loop state transition matrix $\Phi_{t,0}$,
and globally whenever $\Phi_{t,0}$ is surjective for all $t < N$; see
`README.md#formalization-notes` and `Papers/arxiv_2502_11415/Examples.lean`.
-/

public section

open Filter Finset
open scoped Matrix

namespace Papers.arxiv_2502_11415

section MatrixHelpers

private lemma posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hS) fun x ↦ by simpa using h x

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma range_mulVecLin_le_iff_mul_hermitianPseudoInverse_mul
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {R : Matrix m m ℝ} (hR : R.IsSymm) (M : Matrix m n ℝ) :
    LinearMap.range M.mulVecLin ≤ LinearMap.range R.mulVecLin ↔
      R * R.hermitianPseudoInverse * M = M := by
  have hRh : R.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hR
  refine ⟨fun hsub ↦ ?_, fun heq v hv ↦ ?_⟩
  · ext i j
    classical
    have hmem : M *ᵥ Pi.single j 1 ∈ LinearMap.range R.mulVecLin :=
      hsub ⟨Pi.single j 1, rfl⟩
    rcases hmem with ⟨y, hy⟩
    rw [Matrix.mulVecLin_apply] at hy
    have hproj : (R * R.hermitianPseudoInverse) *ᵥ (M *ᵥ Pi.single j 1) = M *ᵥ Pi.single j 1 := by
      rw [← hy, Matrix.mulVec_mulVec, Matrix.mul_hermitianPseudoInverse_mul hRh]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hproj
    exact congrFun hproj i
  · rcases hv with ⟨x, rfl⟩
    refine ⟨(R.hermitianPseudoInverse * M) *ᵥ x, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, heq]

end MatrixHelpers

namespace LQSystem

variable {n m : Type*} [Fintype n] [Fintype m] {N : ℕ}

section GeneralizedRiccati

/-- **Theorem 1 (Sufficiency)**: If the generalized Riccati equation admits
a regular solution $P_t$, then for any arbitrary sequences $z_t \in \mathbb{R}^{m \times n}$ and
$y_t \in \mathbb{R}^m$, the pair
$K^*_t = \hat{K}_t + (I - \hat{R}_t^\dagger \hat{R}_t) z_t$,
$v^*_t = (I - \hat{R}_t^\dagger \hat{R}_t) y_t$
is a closed-loop optimal solution to Problem (LQ), and $V(x_0) = x_0^\top P_0 x_0$. -/
theorem closedLoopSolvable_of_riccati [DecidableEq m] (sys : LQSystem n m N) {P : ℕ → Matrix n n ℝ}
    (hreg : sys.IsRegularRiccatiSol P)
    (z : ℕ → Matrix m n ℝ) (y : ℕ → m → ℝ) :
    let Kstar : ℕ → Matrix m n ℝ := fun t ↦
      sys.riccatiKhat P t + (1 - (sys.riccatiRhat P t).hermitianPseudoInverse *
        sys.riccatiRhat P t) * z t
    let vstar : ℕ → m → ℝ := fun t ↦
      (1 - (sys.riccatiRhat P t).hermitianPseudoInverse * sys.riccatiRhat P t) *ᵥ y t
    sys.IsClosedLoopOptimal Kstar vstar ∧
    ∀ x₀ : n → ℝ, sys.valueFn x₀ = x₀ ⬝ᵥ (P 0 *ᵥ x₀) := by
  dsimp only
  set Kstar : ℕ → Matrix m n ℝ := fun t ↦
    sys.riccatiKhat P t + (1 - (sys.riccatiRhat P t).hermitianPseudoInverse *
      sys.riccatiRhat P t) * z t
  set vstar : ℕ → m → ℝ := fun t ↦
    (1 - (sys.riccatiRhat P t).hermitianPseudoInverse * sys.riccatiRhat P t) *ᵥ y t
  have hzero_term : ∀ x₀ : n → ℝ,
      (∑ t ∈ Finset.range N,
        (sys.closedLoopControl Kstar vstar x₀ t -
          sys.riccatiKhat P t *ᵥ sys.stateTraj x₀ (sys.closedLoopControl Kstar vstar x₀) t) ⬝ᵥ
          (sys.riccatiRhat P t *ᵥ
            (sys.closedLoopControl Kstar vstar x₀ t -
              sys.riccatiKhat P t *ᵥ
                sys.stateTraj x₀ (sys.closedLoopControl Kstar vstar x₀) t))) = 0 := by
    intro x₀
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have htN : t < N := Finset.mem_range.mp ht
    have hRhat_herm : (sys.riccatiRhat P t).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr
        (sys.isSymm_riccatiRhat htN (hreg.1 (t + 1) (by omega)))
    have hproj0 : sys.riccatiRhat P t *
        (1 - (sys.riccatiRhat P t).hermitianPseudoInverse * sys.riccatiRhat P t) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.mul_hermitianPseudoInverse_mul hRhat_herm, sub_self]
    set xs := sys.stateTraj x₀ (sys.closedLoopControl Kstar vstar x₀) t
    have hdiff : sys.closedLoopControl Kstar vstar x₀ t - sys.riccatiKhat P t *ᵥ xs =
        (1 - (sys.riccatiRhat P t).hermitianPseudoInverse * sys.riccatiRhat P t) *ᵥ
          (z t *ᵥ xs + y t) := by
      rw [closedLoopControl_def, ← sys.stateTraj_closedLoopControl]
      simp only [Kstar, vstar, xs, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_add]
      abel
    rw [hdiff, Matrix.mulVec_mulVec, hproj0, Matrix.zero_mulVec, dotProduct_zero]
  have hop : ∀ x₀ : n → ℝ, sys.IsOpenLoopOptimal x₀ (sys.closedLoopControl Kstar vstar x₀) := by
    intro x₀ u
    have hcomp_u := sys.riccati_completion_of_squares hreg x₀ u
    have hcomp_star :=
      sys.riccati_completion_of_squares hreg x₀ (sys.closedLoopControl Kstar vstar x₀)
    have hnonneg :
        0 ≤ ∑ t ∈ Finset.range N,
          (u t - sys.riccatiKhat P t *ᵥ sys.stateTraj x₀ u t) ⬝ᵥ
            (sys.riccatiRhat P t *ᵥ (u t - sys.riccatiKhat P t *ᵥ sys.stateTraj x₀ u t)) :=
      Finset.sum_nonneg fun t ht ↦
        posSemidef_quad_nonneg (hreg.2.2 t (Finset.mem_range.mp ht)).2.1 _
    linarith [hzero_term x₀]
  refine ⟨(sys.isClosedLoopOptimal_iff_forall_control Kstar vstar).mpr hop, fun x₀ ↦ ?_⟩
  rw [sys.valueFn_eq_of_isOpenLoopOptimal (hop x₀)]
  have hcomp_star :=
    sys.riccati_completion_of_squares hreg x₀ (sys.closedLoopControl Kstar vstar x₀)
  linarith [hzero_term x₀]

/-- Homogeneous closed-loop fundamental matrix $\Phi(t, 0) = \prod_{s=0}^{t-1} (A_s + B_s K_s)$
mapping initial state $x_0$ to $\bar{x}_t$. -/
@[expose]
def closedLoopTransition [DecidableEq n] (sys : LQSystem n m N) (K : ℕ → Matrix m n ℝ) :
    ℕ → Matrix n n ℝ
  | 0 => 1
  | t + 1 => (sys.A t + sys.B t * K t) * sys.closedLoopTransition K t

/-- At $t = 0$, `LQSystem.closedLoopTransition` is the identity matrix. -/
@[simp, grind =]
lemma closedLoopTransition_zero [DecidableEq n] (sys : LQSystem n m N) (K : ℕ → Matrix m n ℝ) :
    sys.closedLoopTransition K 0 = 1 := rfl

/-- One-step recursion for `LQSystem.closedLoopTransition`. -/
@[simp, grind =]
lemma closedLoopTransition_succ [DecidableEq n] (sys : LQSystem n m N)
    (K : ℕ → Matrix m n ℝ) (t : ℕ) :
    sys.closedLoopTransition K (t + 1) =
      (sys.A t + sys.B t * K t) * sys.closedLoopTransition K t := rfl

/-- Affine decomposition $x_t = \Phi_{t,0} x_0 + x^{(0)}_t$ for closed-loop trajectories. -/
theorem closedLoopTraj_eq_transition_add_zero [DecidableEq n] (sys : LQSystem n m N)
    (K : ℕ → Matrix m n ℝ) (v : ℕ → m → ℝ) (x₀ : n → ℝ) (t : ℕ) :
    sys.closedLoopTraj K v x₀ t =
      sys.closedLoopTransition K t *ᵥ x₀ + sys.closedLoopTraj K v 0 t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [sys.closedLoopTraj_succ, sys.closedLoopTransition_succ, ih, Matrix.mulVec_add,
      Matrix.mulVec_mulVec]
    abel

/-- Auxiliary backward Riccati iteration indexed by remaining steps $k = N - t$. -/
@[expose]
noncomputable def riccatiBackwardAux [DecidableEq m] (sys : LQSystem n m N) :
    ℕ → Matrix n n ℝ
  | 0 => sys.H
  | k + 1 => sys.riccatiOp (fun _ ↦ sys.riccatiBackwardAux k) (N - (k + 1))

/-- Backward Riccati sequence generated by `riccatiOp` starting from $P_N = H$. -/
@[expose]
noncomputable def riccatiBackwardSeq [DecidableEq m] (sys : LQSystem n m N) (t : ℕ) :
    Matrix n n ℝ :=
  if t < N then sys.riccatiBackwardAux (N - t) else sys.H

/-- Terminal value $P_N = H$ of `LQSystem.riccatiBackwardSeq`. -/
theorem riccatiBackwardSeq_end [DecidableEq m] (sys : LQSystem n m N) :
    sys.riccatiBackwardSeq N = sys.H := by
  simp [riccatiBackwardSeq]

/-- One-step recursion $P_t = \mathrm{riccatiOp}\ P\ t$ ($t < N$) of
`LQSystem.riccatiBackwardSeq`. -/
theorem riccatiBackwardSeq_step [DecidableEq m] (sys : LQSystem n m N) {t : ℕ} (ht : t < N) :
    sys.riccatiBackwardSeq t = sys.riccatiOp sys.riccatiBackwardSeq t := by
  have hsub : N - t = N - (t + 1) + 1 := by omega
  have hidx : N - (N - (t + 1) + 1) = t := by omega
  have hnext : sys.riccatiBackwardAux (N - (t + 1)) = sys.riccatiBackwardSeq (t + 1) := by
    by_cases ht1 : t + 1 < N
    · simp [riccatiBackwardSeq, ht1]
    · have heq : t + 1 = N := by omega
      simp [riccatiBackwardSeq, riccatiBackwardAux, heq]
  simp only [riccatiBackwardSeq, ht, ite_true]
  rw [hsub, riccatiBackwardAux, hidx, hnext]
  rfl

/-- Symmetry of every matrix $P_t$ ($t \le N$) in `LQSystem.riccatiBackwardSeq`. -/
theorem isSymm_riccatiBackwardSeq [DecidableEq m] (sys : LQSystem n m N) :
    ∀ t ≤ N, (sys.riccatiBackwardSeq t).IsSymm := by
  intro t ht
  have hdown : ∀ k ≤ N, (sys.riccatiBackwardSeq (N - k)).IsSymm := by
    intro k hk
    induction k with
    | zero => simpa [riccatiBackwardSeq_end] using sys.hH
    | succ k ih =>
      have hlt : N - (k + 1) < N := by omega
      have hsucc : N - (k + 1) + 1 = N - k := by omega
      rw [sys.riccatiBackwardSeq_step hlt]
      refine sys.isSymm_riccatiOp hlt ?_
      rw [hsucc]
      exact ih (by omega)
  have hsub : N - (N - t) = t := Nat.sub_sub_self ht
  rw [← hsub]
  exact hdown (N - t) (Nat.sub_le N t)

-- Multi-step backward induction combining closed-loop FBDEs with Moore-Penrose Riccati identities
/-- **Theorem 1 (Necessity)**: If $(K^*, v^*)$ is a closed-loop optimal
solution and the homogeneous closed-loop transition matrices $\Phi_{t,0}$ are surjective for all
$t < N$ (e.g. $A_t + B_t K^*_t$ invertible, or $t = 0$), then `riccatiBackwardSeq` is a regular
solution of the generalized Riccati equation, $V(x_0) = x_0^\top P_0 x_0$, and $(K^*, v^*)$ has
the Moore–Penrose feedback parameterization (Eqs. `(16)`–`(17)`). -/
theorem riccati_of_closedLoopSolvable [DecidableEq n] [DecidableEq m] (sys : LQSystem n m N)
    {Kstar : ℕ → Matrix m n ℝ} {vstar : ℕ → m → ℝ}
    (hcl : sys.IsClosedLoopOptimal Kstar vstar)
    (hsurj : ∀ t < N, Function.Surjective (sys.closedLoopTransition Kstar t).mulVecLin) :
    sys.IsRegularRiccatiSol sys.riccatiBackwardSeq ∧
    (∀ t < N, ∃ (z : Matrix m n ℝ) (y : m → ℝ),
      Kstar t = sys.riccatiKhat sys.riccatiBackwardSeq t +
        (1 - (sys.riccatiRhat sys.riccatiBackwardSeq t).hermitianPseudoInverse *
          sys.riccatiRhat sys.riccatiBackwardSeq t) * z ∧
      vstar t = (1 - (sys.riccatiRhat sys.riccatiBackwardSeq t).hermitianPseudoInverse *
        sys.riccatiRhat sys.riccatiBackwardSeq t) *ᵥ y) ∧
    ∀ x₀ : n → ℝ, sys.valueFn x₀ = x₀ ⬝ᵥ (sys.riccatiBackwardSeq 0 *ᵥ x₀) := by
  obtain ⟨P, hP_def⟩ : ∃ P, P = sys.riccatiBackwardSeq := ⟨_, rfl⟩
  have hPsymm : ∀ t ≤ N, (P t).IsSymm := hP_def ▸ sys.isSymm_riccatiBackwardSeq
  have hPN : P N = sys.H := hP_def ▸ sys.riccatiBackwardSeq_end
  have hPstep : ∀ {t : ℕ}, t < N → P t = sys.riccatiOp P t := fun ht ↦
    hP_def ▸ sys.riccatiBackwardSeq_step ht
  have hhom : ∀ (x₀ : n → ℝ) (t : ℕ) (ht : t < N),
      (sys.R t * Kstar t + sys.S t) *ᵥ (sys.closedLoopTransition Kstar t *ᵥ x₀) +
        (sys.B t)ᵀ *ᵥ
          (sys.costateTraj x₀ (sys.closedLoopControl Kstar vstar x₀) t -
            sys.costateTraj 0 (sys.closedLoopControl Kstar vstar 0) t) = 0 := by
    intro x₀ t ht
    have hx_sub :
        sys.closedLoopTraj Kstar vstar x₀ t - sys.closedLoopTraj Kstar vstar 0 t =
          sys.closedLoopTransition Kstar t *ᵥ x₀ := by
      rw [sys.closedLoopTraj_eq_transition_add_zero]
      abel
    have h1 := (sys.closedLoop_fbde_necessary hcl x₀).2.2 t ht
    have h0 := (sys.closedLoop_fbde_necessary hcl 0).2.2 t ht
    have hsub := congrArg₂ (· - ·) h1 h0
    rw [sub_zero, add_sub_add_comm, add_sub_add_comm, sub_self, add_zero,
      ← Matrix.mulVec_sub, ← Matrix.mulVec_sub, hx_sub] at hsub
    exact hsub
  have hPt_formula : ∀ t < N,
      sys.riccatiRhat P t * Kstar t + sys.riccatiCross P t = 0 →
      P t = sys.Q t + (sys.A t)ᵀ * P (t + 1) * sys.A t +
        ((sys.A t)ᵀ * P (t + 1) * sys.B t + (sys.S t)ᵀ) * Kstar t := by
    intro t ht hK0
    have hRhat_symm : (sys.riccatiRhat P t).IsSymm :=
      sys.isSymm_riccatiRhat ht (hPsymm (t + 1) (by omega))
    have hRhat_herm : (sys.riccatiRhat P t).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr hRhat_symm
    have hcross_neg : sys.riccatiCross P t = -(sys.riccatiRhat P t * Kstar t) :=
      eq_neg_of_add_eq_zero_right hK0
    have habsorb : sys.riccatiRhat P t * (sys.riccatiRhat P t).hermitianPseudoInverse *
        sys.riccatiCross P t = sys.riccatiCross P t := by
      rw [hcross_neg, Matrix.mul_neg, ← Matrix.mul_assoc,
        Matrix.mul_hermitianPseudoInverse_mul hRhat_herm]
    have hCtr : (sys.riccatiCross P t)ᵀ =
        (sys.A t)ᵀ * P (t + 1) * sys.B t + (sys.S t)ᵀ := by
      rw [riccatiCross_def, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hPsymm (t + 1) (by omega), Matrix.mul_assoc]
    have hC_pinv : (sys.riccatiCross P t)ᵀ * (sys.riccatiRhat P t).hermitianPseudoInverse *
        sys.riccatiCross P t = -(Kstar t)ᵀ * sys.riccatiCross P t := by
      have h1 : (sys.riccatiCross P t)ᵀ = -(Kstar t)ᵀ * sys.riccatiRhat P t := by
        rw [hcross_neg, Matrix.transpose_neg, Matrix.transpose_mul, hRhat_symm.eq,
          Matrix.neg_mul]
      rw [h1, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (sys.riccatiRhat P t),
        habsorb]
    have hK_sym : (Kstar t)ᵀ * sys.riccatiCross P t =
        ((sys.A t)ᵀ * P (t + 1) * sys.B t + (sys.S t)ᵀ) * Kstar t := by
      have h1 : (Kstar t)ᵀ * sys.riccatiCross P t =
          -((Kstar t)ᵀ * (sys.riccatiRhat P t * Kstar t)) := by
        rw [hcross_neg, Matrix.mul_neg]
      have hsym_quad : ((Kstar t)ᵀ * (sys.riccatiRhat P t * Kstar t))ᵀ =
          (Kstar t)ᵀ * (sys.riccatiRhat P t * Kstar t) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          hRhat_symm.eq, Matrix.mul_assoc]
      have h2 := congrArg Matrix.transpose h1
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hCtr, Matrix.transpose_neg,
        hsym_quad] at h2
      exact h1.trans h2.symm
    rw [hPstep ht, riccatiOp_def, hC_pinv, Matrix.neg_mul, hK_sym]
    abel
  have hlam_rep : ∀ (k : ℕ) (hk : k ≤ N) (x₀ : n → ℝ),
      sys.costateAux x₀ (sys.closedLoopControl Kstar vstar x₀) (N - k) -
        sys.costateAux 0 (sys.closedLoopControl Kstar vstar 0) (N - k) =
      P (N - k) *ᵥ (sys.closedLoopTransition Kstar (N - k) *ᵥ x₀) := by
    intro k hk
    induction k with
    | zero =>
      intro x₀
      simp only [Nat.sub_zero, costateAux_end, hPN]
      have hxN := sys.closedLoopTraj_eq_transition_add_zero Kstar vstar x₀ N
      rw [sys.stateTraj_closedLoopControl, sys.stateTraj_closedLoopControl, hxN, Matrix.mulVec_add]
      abel
    | succ k ih =>
      intro x₀
      have hlt : N - (k + 1) < N := by omega
      have hsucc : N - (k + 1) + 1 = N - k := by omega
      set t := N - (k + 1)
      have hx_diff :
          sys.stateTraj x₀ (sys.closedLoopControl Kstar vstar x₀) t -
            sys.stateTraj 0 (sys.closedLoopControl Kstar vstar 0) t =
          sys.closedLoopTransition Kstar t *ᵥ x₀ := by
        rw [sys.stateTraj_closedLoopControl, sys.stateTraj_closedLoopControl,
          sys.closedLoopTraj_eq_transition_add_zero]
        abel
      have hu_diff :
          sys.closedLoopControl Kstar vstar x₀ t - sys.closedLoopControl Kstar vstar 0 t =
            Kstar t *ᵥ (sys.closedLoopTransition Kstar t *ᵥ x₀) := by
        rw [closedLoopControl_def, closedLoopControl_def,
          sys.closedLoopTraj_eq_transition_add_zero Kstar vstar x₀ t, Matrix.mulVec_add]
        abel
      have hih : ∀ y₀ : n → ℝ,
          sys.costateTraj y₀ (sys.closedLoopControl Kstar vstar y₀) t -
            sys.costateTraj 0 (sys.closedLoopControl Kstar vstar 0) t =
          P (t + 1) *ᵥ (sys.closedLoopTransition Kstar (t + 1) *ᵥ y₀) := by
        intro y₀
        simp only [costateTraj_def, t, hsucc]
        exact ih (by omega) y₀
      have hcross_K : ∀ x : n → ℝ,
          (sys.riccatiRhat P t * Kstar t + sys.riccatiCross P t) *ᵥ x = 0 := by
        intro x
        rcases hsurj t hlt x with ⟨x₀', hx₀'⟩
        rw [Matrix.mulVecLin_apply] at hx₀'
        rw [← hx₀']
        have h1 := hhom x₀' t hlt
        rw [hih x₀', closedLoopTransition_succ] at h1
        have hlin : (sys.riccatiRhat P t * Kstar t + sys.riccatiCross P t) *ᵥ
              (sys.closedLoopTransition Kstar t *ᵥ x₀') =
            (sys.R t * Kstar t + sys.S t) *ᵥ (sys.closedLoopTransition Kstar t *ᵥ x₀') +
              (sys.B t)ᵀ *ᵥ (P (t + 1) *ᵥ (((sys.A t + sys.B t * Kstar t) *
                sys.closedLoopTransition Kstar t) *ᵥ x₀')) := by
          simp only [riccatiRhat_def, riccatiCross_def, Matrix.add_mulVec, Matrix.add_mul,
            Matrix.mulVec_add, Matrix.mul_assoc, Matrix.mulVec_mulVec]
          abel
        rw [hlin, h1]
      have hmat_eq : sys.riccatiRhat P t * Kstar t + sys.riccatiCross P t = 0 := by
        ext i j
        classical
        have hcol := congrFun (hcross_K (Pi.single j 1)) i
        simpa [Matrix.mulVec_single_one] using hcol
      have hPt_id := hPt_formula t hlt hmat_eq
      rw [costateAux_step sys x₀ _ hlt, costateAux_step sys 0 _ hlt]
      have haux_diff :
          sys.costateAux x₀ (sys.closedLoopControl Kstar vstar x₀) (t + 1) -
            sys.costateAux 0 (sys.closedLoopControl Kstar vstar 0) (t + 1) =
          P (t + 1) *ᵥ (sys.closedLoopTransition Kstar (t + 1) *ᵥ x₀) := by
        simpa only [costateTraj_def] using hih x₀
      calc _ = sys.Q t *ᵥ (sys.stateTraj x₀ (sys.closedLoopControl Kstar vstar x₀) t -
                sys.stateTraj 0 (sys.closedLoopControl Kstar vstar 0) t) +
              (sys.S t)ᵀ *ᵥ (sys.closedLoopControl Kstar vstar x₀ t -
                sys.closedLoopControl Kstar vstar 0 t) +
              (sys.A t)ᵀ *ᵥ (sys.costateAux x₀ (sys.closedLoopControl Kstar vstar x₀) (t + 1) -
                sys.costateAux 0 (sys.closedLoopControl Kstar vstar 0) (t + 1)) := by
            simp only [Matrix.mulVec_sub]; abel
        _ = (sys.Q t + (sys.A t)ᵀ * P (t + 1) * sys.A t +
              ((sys.A t)ᵀ * P (t + 1) * sys.B t + (sys.S t)ᵀ) * Kstar t) *ᵥ
              (sys.closedLoopTransition Kstar t *ᵥ x₀) := by
            rw [hx_diff, hu_diff, haux_diff, closedLoopTransition_succ]
            simp only [Matrix.add_mulVec, Matrix.add_mul, Matrix.mulVec_add, Matrix.mul_assoc,
              Matrix.mulVec_mulVec]
            abel
        _ = P t *ᵥ (sys.closedLoopTransition Kstar t *ᵥ x₀) := by rw [← hPt_id]
  have hK_eq : ∀ t < N, sys.riccatiRhat P t * Kstar t + sys.riccatiCross P t = 0 := by
    intro t ht
    ext i j
    classical
    rcases hsurj t ht (Pi.single j 1) with ⟨x₀, hx₀⟩
    rw [Matrix.mulVecLin_apply] at hx₀
    have h1 := hhom x₀ t ht
    have hlam_t :
        sys.costateTraj x₀ (sys.closedLoopControl Kstar vstar x₀) t -
          sys.costateTraj 0 (sys.closedLoopControl Kstar vstar 0) t =
        P (t + 1) *ᵥ (sys.closedLoopTransition Kstar (t + 1) *ᵥ x₀) := by
      have hsub : N - (N - (t + 1)) = t + 1 := by omega
      have hrep := hlam_rep (N - (t + 1)) (by omega) x₀
      rw [hsub] at hrep
      exact hrep
    rw [hlam_t, closedLoopTransition_succ, ← Matrix.mulVec_mulVec, hx₀] at h1
    have hlin : (sys.riccatiRhat P t * Kstar t + sys.riccatiCross P t) *ᵥ Pi.single j 1 =
        (sys.R t * Kstar t + sys.S t) *ᵥ Pi.single j 1 +
          (sys.B t)ᵀ *ᵥ (P (t + 1) *ᵥ ((sys.A t + sys.B t * Kstar t) *ᵥ Pi.single j 1)) := by
      simp only [riccatiRhat_def, riccatiCross_def, Matrix.add_mulVec, Matrix.add_mul,
        Matrix.mulVec_add, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      abel
    have hi := congrFun (hlin.trans h1) i
    simpa [Matrix.mulVec_single_one] using hi
  have hrange_all : ∀ t < N,
      LinearMap.range (sys.riccatiCross P t).mulVecLin ≤
        LinearMap.range (sys.riccatiRhat P t).mulVecLin := by
    intro t ht
    have hRhat_symm : (sys.riccatiRhat P t).IsSymm :=
      sys.isSymm_riccatiRhat ht (hPsymm (t + 1) (by omega))
    have hRhat_herm : (sys.riccatiRhat P t).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr hRhat_symm
    rw [range_mulVecLin_le_iff_mul_hermitianPseudoInverse_mul hRhat_symm]
    have hcross_neg : sys.riccatiCross P t = -(sys.riccatiRhat P t * Kstar t) :=
      eq_neg_of_add_eq_zero_right (hK_eq t ht)
    rw [hcross_neg, Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.mul_hermitianPseudoInverse_mul hRhat_herm]
  have hRhat_psd : ∀ t < N, (sys.riccatiRhat P t).PosSemidef := by
    have h0_opt : ∀ u : ℕ → m → ℝ, 0 ≤ sys.cost 0 u :=
      sys.zeroInit_cost_nonneg_of_openLoopSolvable
        ⟨sys.closedLoopControl Kstar vstar 0,
          (sys.isClosedLoopOptimal_iff_forall_control Kstar vstar).mp hcl 0⟩
    intro t ht
    have hRhat_symm : (sys.riccatiRhat P t).IsSymm :=
      sys.isSymm_riccatiRhat ht (hPsymm (t + 1) (by omega))
    refine posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg hRhat_symm fun w ↦ ?_
    rcases sys.exists_single_step_riccati_cost hPsymm hPN ht
      (fun s _ hsN ↦ ⟨hPstep hsN, hrange_all s hsN⟩) w
      with ⟨u', _, _, hcost_u'⟩
    rw [← hcost_u']
    exact h0_opt u'
  have hreg : sys.IsRegularRiccatiSol P :=
    ⟨hPsymm, hPN, fun t ht ↦ ⟨hPstep ht, hRhat_psd t ht, hrange_all t ht⟩⟩
  have heta_zero : ∀ k ≤ N,
      sys.costateAux 0 (sys.closedLoopControl Kstar vstar 0) (N - k) =
        P (N - k) *ᵥ sys.closedLoopTraj Kstar vstar 0 (N - k) := by
    intro k hk
    induction k with
    | zero =>
      simp [costateAux_end, hPN, sys.stateTraj_closedLoopControl]
    | succ k ih =>
      have hlt : N - (k + 1) < N := by omega
      have hsucc : N - (k + 1) + 1 = N - k := by omega
      set s := N - (k + 1)
      have hih_s :
          sys.costateTraj 0 (sys.closedLoopControl Kstar vstar 0) s =
            P (s + 1) *ᵥ sys.closedLoopTraj Kstar vstar 0 (s + 1) := by
        simp only [costateTraj_def, s, hsucc]
        exact ih (by omega)
      have heq_s := (sys.closedLoop_fbde_necessary hcl 0).2.2 s hlt
      rw [hih_s, closedLoopTraj_succ, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec] at heq_s
      have hRv_s : sys.riccatiRhat P s *ᵥ vstar s = 0 := by
        have hlin :
            (sys.riccatiRhat P s * Kstar s + sys.riccatiCross P s) *ᵥ
              sys.closedLoopTraj Kstar vstar 0 s +
            sys.riccatiRhat P s *ᵥ vstar s =
            (sys.R s * Kstar s + sys.S s) *ᵥ sys.closedLoopTraj Kstar vstar 0 s +
              sys.R s *ᵥ vstar s +
              (sys.B s)ᵀ *ᵥ ((P (s + 1) * (sys.A s + sys.B s * Kstar s)) *ᵥ
                sys.closedLoopTraj Kstar vstar 0 s +
                (P (s + 1) * sys.B s) *ᵥ vstar s) := by
          simp only [riccatiRhat_def, riccatiCross_def, Matrix.add_mulVec, Matrix.add_mul,
            Matrix.mul_add, Matrix.mulVec_add, Matrix.mul_assoc, Matrix.mulVec_mulVec]
          abel
        rw [hK_eq s hlt, Matrix.zero_mulVec, zero_add] at hlin
        exact hlin.trans heq_s
      have hRhat_symm : (sys.riccatiRhat P s).IsSymm :=
        sys.isSymm_riccatiRhat hlt (hPsymm (s + 1) (by omega))
      have hcross_neg : sys.riccatiCross P s = -(sys.riccatiRhat P s * Kstar s) :=
        eq_neg_of_add_eq_zero_right (hK_eq s hlt)
      have hCv_s : ((sys.A s)ᵀ * P (s + 1) * sys.B s + (sys.S s)ᵀ) *ᵥ vstar s = 0 := by
        have hCtr : (sys.riccatiCross P s)ᵀ =
            (sys.A s)ᵀ * P (s + 1) * sys.B s + (sys.S s)ᵀ := by
          rw [riccatiCross_def, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, hPsymm (s + 1) (by omega), Matrix.mul_assoc]
        rw [← hCtr, hcross_neg, Matrix.transpose_neg, Matrix.transpose_mul, hRhat_symm,
          Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hRv_s, Matrix.mulVec_zero, neg_zero]
      have hPs_id := hPt_formula s hlt (hK_eq s hlt)
      rw [costateAux_step sys 0 _ hlt, sys.stateTraj_closedLoopControl, closedLoopControl_def,
        show sys.costateAux 0 (sys.closedLoopControl Kstar vstar 0) (s + 1) =
          P (s + 1) *ᵥ sys.closedLoopTraj Kstar vstar 0 (s + 1) by
            simpa only [costateTraj_def] using hih_s,
        closedLoopTraj_succ]
      set xs := sys.closedLoopTraj Kstar vstar 0 s
      calc sys.Q s *ᵥ xs + (sys.S s)ᵀ *ᵥ (Kstar s *ᵥ xs + vstar s) +
            (sys.A s)ᵀ *ᵥ (P (s + 1) *ᵥ ((sys.A s + sys.B s * Kstar s) *ᵥ xs +
              sys.B s *ᵥ vstar s))
          = (sys.Q s + (sys.A s)ᵀ * P (s + 1) * sys.A s +
              ((sys.A s)ᵀ * P (s + 1) * sys.B s + (sys.S s)ᵀ) * Kstar s) *ᵥ xs +
            ((sys.A s)ᵀ * P (s + 1) * sys.B s + (sys.S s)ᵀ) *ᵥ vstar s := by
            simp only [Matrix.add_mulVec, Matrix.add_mul, Matrix.mulVec_add, Matrix.mul_assoc,
              Matrix.mulVec_mulVec]
            abel
        _ = P s *ᵥ xs := by rw [← hPs_id, hCv_s, add_zero]
  have hparam : ∀ t < N, ∃ (z : Matrix m n ℝ) (y : m → ℝ),
      Kstar t = sys.riccatiKhat P t +
        (1 - (sys.riccatiRhat P t).hermitianPseudoInverse * sys.riccatiRhat P t) * z ∧
      vstar t = (1 - (sys.riccatiRhat P t).hermitianPseudoInverse * sys.riccatiRhat P t) *ᵥ y := by
    intro t ht
    refine ⟨Kstar t, vstar t, ?_, ?_⟩
    · have hcross_neg : sys.riccatiCross P t = -(sys.riccatiRhat P t * Kstar t) :=
        eq_neg_of_add_eq_zero_right (hK_eq t ht)
      rw [riccatiKhat_def, hcross_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
        Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      abel
    · have hsub : N - (N - (t + 1)) = t + 1 := by omega
      have hlam_t :
          sys.costateTraj 0 (sys.closedLoopControl Kstar vstar 0) t =
            P (t + 1) *ᵥ sys.closedLoopTraj Kstar vstar 0 (t + 1) := by
        have hrep := heta_zero (N - (t + 1)) (by omega)
        rw [hsub] at hrep
        exact hrep
      have heq_t := (sys.closedLoop_fbde_necessary hcl 0).2.2 t ht
      rw [hlam_t, closedLoopTraj_succ, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec] at heq_t
      have hRv_t : sys.riccatiRhat P t *ᵥ vstar t = 0 := by
        have hlin :
            (sys.riccatiRhat P t * Kstar t + sys.riccatiCross P t) *ᵥ
              sys.closedLoopTraj Kstar vstar 0 t +
            sys.riccatiRhat P t *ᵥ vstar t =
            (sys.R t * Kstar t + sys.S t) *ᵥ sys.closedLoopTraj Kstar vstar 0 t +
              sys.R t *ᵥ vstar t +
              (sys.B t)ᵀ *ᵥ ((P (t + 1) * (sys.A t + sys.B t * Kstar t)) *ᵥ
                sys.closedLoopTraj Kstar vstar 0 t +
                (P (t + 1) * sys.B t) *ᵥ vstar t) := by
          simp only [riccatiRhat_def, riccatiCross_def, Matrix.add_mulVec, Matrix.add_mul,
            Matrix.mul_add, Matrix.mulVec_add, Matrix.mul_assoc, Matrix.mulVec_mulVec]
          abel
        rw [hK_eq t ht, Matrix.zero_mulVec, zero_add] at hlin
        exact hlin.trans heq_t
      calc vstar t = vstar t - ((sys.riccatiRhat P t).hermitianPseudoInverse *
              sys.riccatiRhat P t) *ᵥ vstar t := by
            rw [← Matrix.mulVec_mulVec, hRv_t, Matrix.mulVec_zero, sub_zero]
        _ = (1 - (sys.riccatiRhat P t).hermitianPseudoInverse * sys.riccatiRhat P t) *ᵥ
              vstar t := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  have hval := (sys.closedLoopSolvable_of_riccati hreg 0 0).2
  subst hP_def
  exact ⟨hreg, hparam, hval⟩

/-- **Theorem 1 (Equivalence under surjective transition)**: When the
closed-loop fundamental matrix is surjective, Problem (LQ) is closed-loop solvable if and only
if the generalized Riccati equation admits a regular solution. -/
theorem closedLoopSolvable_iff_riccati_of_surjective [DecidableEq n] [DecidableEq m]
    (sys : LQSystem n m N) :
    (∃ Kstar vstar, sys.IsClosedLoopOptimal Kstar vstar ∧
      ∀ t < N, Function.Surjective (sys.closedLoopTransition Kstar t).mulVecLin) ↔
    sys.IsRegularRiccatiSol sys.riccatiBackwardSeq ∧
      ∃ z : ℕ → Matrix m n ℝ, ∀ t < N,
        Function.Surjective (sys.closedLoopTransition (fun s ↦
          sys.riccatiKhat sys.riccatiBackwardSeq s +
            (1 - (sys.riccatiRhat sys.riccatiBackwardSeq s).hermitianPseudoInverse *
              sys.riccatiRhat sys.riccatiBackwardSeq s) * z s) t).mulVecLin := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Kstar, vstar, hcl, hsurj⟩
    rcases sys.riccati_of_closedLoopSolvable hcl hsurj with ⟨hreg, hparam, _⟩
    refine ⟨hreg, fun t ↦ if ht : t < N then (hparam t ht).choose else 0, fun t ht ↦ ?_⟩
    have heq : (fun s ↦ sys.riccatiKhat sys.riccatiBackwardSeq s +
        (1 - (sys.riccatiRhat sys.riccatiBackwardSeq s).hermitianPseudoInverse *
          sys.riccatiRhat sys.riccatiBackwardSeq s) *
        (if hs : s < N then (hparam s hs).choose else 0)) =
        fun s ↦ if hs : s < N then Kstar s else sys.riccatiKhat sys.riccatiBackwardSeq s := by
      funext s
      by_cases hs : s < N
      · have hch := (hparam s hs).choose_spec.choose_spec.1
        simp only [hs, dite_true, ← hch]
      · simp only [hs, dite_false, Matrix.mul_zero, add_zero]
    have htr : sys.closedLoopTransition (fun s ↦
        if hs : s < N then Kstar s else sys.riccatiKhat sys.riccatiBackwardSeq s) t =
        sys.closedLoopTransition Kstar t := by
      induction t with
      | zero => rfl
      | succ t ih =>
        have htN : t < N := by omega
        rw [closedLoopTransition_succ, ih htN]
        simp [htN]
    rw [heq, htr]
    exact hsurj t ht
  · rintro ⟨hreg, z, hsurj⟩
    exact ⟨_, _, (sys.closedLoopSolvable_of_riccati hreg z 0).1, hsurj⟩

end GeneralizedRiccati

end LQSystem

end Papers.arxiv_2502_11415
