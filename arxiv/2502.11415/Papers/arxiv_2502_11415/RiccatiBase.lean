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

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2502_11415.FBDE

import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Generalized Riccati Equations and Completion of Squares

Generalized Riccati difference equation via the Moore–Penrose pseudoinverse
`Matrix.hermitianPseudoInverse`, single-step and finite-horizon completion of squares for
discrete-time indefinite linear-quadratic optimal control problems (`arXiv:2502.11415v1`,
Section II, Eqs. `(12)`–`(15)` and `(27)`).

## Main declarations

- `LQSystem.riccatiRhat`, `LQSystem.riccatiCross`, `LQSystem.riccatiKhat`, `LQSystem.riccatiOp`,
  `LQSystem.IsRegularRiccatiSol`: generalized Riccati difference equation (Eqs. `(12)`–`(15)`).
- `LQSystem.riccati_completion_of_squares`, `LQSystem.exists_single_step_riccati_cost`:
  completion-of-squares identity (Eq. `(27)`) and single-step control injection.

## Source correspondence

Compiled source `main.tex` (`arXiv:2502.11415v1`), Section II:
- Eqs. `(12)`–`(15)` (`main.tex:389-401`) & Eq. `(27)` (`main.tex:539-556`):
  `LQSystem.IsRegularRiccatiSol`, `LQSystem.riccati_completion_of_squares`,
  `LQSystem.exists_single_step_riccati_cost`.
-/

public section

open Filter Finset
open scoped Matrix

namespace Papers.arxiv_2502_11415

section MatrixHelpers

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hS.eq, Matrix.mul_assoc]

private lemma posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hS) fun x ↦ by simpa using h x

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), Matrix.vecMul_transpose]

private lemma dotProduct_transpose_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (u : m → ℝ) (x : n → ℝ) :
    u ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (Mᵀ *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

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

/-- Effective control Hessian $\hat{R}_t = R_t + B_t^\top P_{t+1} B_t$. -/
@[expose]
def riccatiRhat (sys : LQSystem n m N) (P : ℕ → Matrix n n ℝ) (t : ℕ) : Matrix m m ℝ :=
  sys.R t + (sys.B t)ᵀ * P (t + 1) * sys.B t

/-- Definitional unfolding of `LQSystem.riccatiRhat`. -/
theorem riccatiRhat_def (sys : LQSystem n m N) (P : ℕ → Matrix n n ℝ) (t : ℕ) :
    sys.riccatiRhat P t = sys.R t + (sys.B t)ᵀ * P (t + 1) * sys.B t := rfl

/-- Cross-coupling matrix $B_t^\top P_{t+1} A_t + S_t$. -/
@[expose]
def riccatiCross (sys : LQSystem n m N) (P : ℕ → Matrix n n ℝ) (t : ℕ) : Matrix m n ℝ :=
  (sys.B t)ᵀ * P (t + 1) * sys.A t + sys.S t

/-- Definitional unfolding of `LQSystem.riccatiCross`. -/
theorem riccatiCross_def (sys : LQSystem n m N) (P : ℕ → Matrix n n ℝ) (t : ℕ) :
    sys.riccatiCross P t = (sys.B t)ᵀ * P (t + 1) * sys.A t + sys.S t := rfl

/-- Canonical generalized Riccati gain $\hat{K}_t = -\hat{R}_t^\dagger (B_t^\top P_{t+1} A_t + S_t)$
using the Hermitian Moore–Penrose pseudoinverse `Matrix.hermitianPseudoInverse`. -/
@[expose]
noncomputable def riccatiKhat [DecidableEq m] (sys : LQSystem n m N) (P : ℕ → Matrix n n ℝ)
    (t : ℕ) : Matrix m n ℝ :=
  -(sys.riccatiRhat P t).hermitianPseudoInverse * sys.riccatiCross P t

/-- Definitional unfolding of `LQSystem.riccatiKhat`. -/
theorem riccatiKhat_def [DecidableEq m] (sys : LQSystem n m N) (P : ℕ → Matrix n n ℝ)
    (t : ℕ) :
    sys.riccatiKhat P t = -(sys.riccatiRhat P t).hermitianPseudoInverse * sys.riccatiCross P t :=
  rfl

/-- Right-hand side of the generalized discrete-time Riccati difference equation:
$Q_t + A_t^\top P_{t+1} A_t - (A_t^\top P_{t+1} B_t + S_t^\top) \hat{R}_t^\dagger
(B_t^\top P_{t+1} A_t + S_t)$. -/
@[expose]
noncomputable def riccatiOp [DecidableEq m] (sys : LQSystem n m N) (P : ℕ → Matrix n n ℝ)
    (t : ℕ) : Matrix n n ℝ :=
  sys.Q t + (sys.A t)ᵀ * P (t + 1) * sys.A t -
    (sys.riccatiCross P t)ᵀ * (sys.riccatiRhat P t).hermitianPseudoInverse * sys.riccatiCross P t

/-- Definitional unfolding of `LQSystem.riccatiOp`. -/
theorem riccatiOp_def [DecidableEq m] (sys : LQSystem n m N) (P : ℕ → Matrix n n ℝ)
    (t : ℕ) :
    sys.riccatiOp P t =
      sys.Q t + (sys.A t)ᵀ * P (t + 1) * sys.A t -
        (sys.riccatiCross P t)ᵀ * (sys.riccatiRhat P t).hermitianPseudoInverse *
          sys.riccatiCross P t := rfl

/-- Symmetry of $\hat{R}_t$ when $t < N$ and $P_{t+1}$ is symmetric. -/
theorem isSymm_riccatiRhat (sys : LQSystem n m N) {P : ℕ → Matrix n n ℝ}
    {t : ℕ} (ht : t < N) (hP : (P (t + 1)).IsSymm) :
    (sys.riccatiRhat P t).IsSymm :=
  (sys.hR t ht).add (isSymm_transpose_mul_mul (sys.B t) hP)

/-- Symmetry of the Riccati operator output $\mathrm{riccatiOp}\ P\ t$ when $t < N$ and
$P_{t+1}$ is symmetric. -/
theorem isSymm_riccatiOp [DecidableEq m] (sys : LQSystem n m N) {P : ℕ → Matrix n n ℝ}
    {t : ℕ} (ht : t < N) (hP : (P (t + 1)).IsSymm) :
    (sys.riccatiOp P t).IsSymm := by
  refine ((sys.hQ t ht).add (isSymm_transpose_mul_mul (sys.A t) hP)).sub ?_
  have hpinv : (sys.riccatiRhat P t).hermitianPseudoInverse.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp
      (Matrix.isHermitian_hermitianPseudoInverse (sys.riccatiRhat P t))
  exact isSymm_transpose_mul_mul (sys.riccatiCross P t) hpinv

/-- Regular solvability of the generalized Riccati equation (Eqs. `(12)`–`(15)`): symmetric $P_t$
for $t \le N$ with $P_N = H$, $P_t = \mathrm{riccatiOp}\ P\ t$, $\hat{R}_t \succeq 0$, and
$\mathrm{Range}(B_t^\top P_{t+1} A_t + S_t) \subseteq \mathrm{Range}(\hat{R}_t)$ for all $t < N$. -/
@[expose]
def IsRegularRiccatiSol [DecidableEq m] (sys : LQSystem n m N) (P : ℕ → Matrix n n ℝ) : Prop :=
  (∀ t ≤ N, (P t).IsSymm) ∧
  P N = sys.H ∧
  ∀ t < N,
    P t = sys.riccatiOp P t ∧
    (sys.riccatiRhat P t).PosSemidef ∧
    LinearMap.range (sys.riccatiCross P t).mulVecLin ≤
      LinearMap.range (sys.riccatiRhat P t).mulVecLin

/-- **Completion-of-squares identity** (Eq. `(27)`): along any regular solution $P_t$ of the
generalized Riccati equation, for every initial state $x_0$ and control $u$,
$J(x_0, u) - x_0^\top P_0 x_0 = \sum_{t=0}^{N-1} (u_t - \hat{K}_t x_t)^\top \hat{R}_t
(u_t - \hat{K}_t x_t)$. -/
theorem riccati_completion_of_squares [DecidableEq m] (sys : LQSystem n m N)
    {P : ℕ → Matrix n n ℝ} (hreg : sys.IsRegularRiccatiSol P) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    sys.cost x₀ u - x₀ ⬝ᵥ (P 0 *ᵥ x₀) =
      ∑ t ∈ Finset.range N,
        (u t - sys.riccatiKhat P t *ᵥ sys.stateTraj x₀ u t) ⬝ᵥ
          (sys.riccatiRhat P t *ᵥ (u t - sys.riccatiKhat P t *ᵥ sys.stateTraj x₀ u t)) := by
  rcases hreg with ⟨hPsymm, hPN, hstep⟩
  have htele :
      (∑ t ∈ Finset.range N,
          (sys.stateTraj x₀ u (t + 1) ⬝ᵥ (P (t + 1) *ᵥ sys.stateTraj x₀ u (t + 1)) -
            sys.stateTraj x₀ u t ⬝ᵥ (P t *ᵥ sys.stateTraj x₀ u t))) =
        sys.stateTraj x₀ u N ⬝ᵥ (sys.H *ᵥ sys.stateTraj x₀ u N) - x₀ ⬝ᵥ (P 0 *ᵥ x₀) := by
    rw [Finset.sum_range_sub
      (fun t ↦ sys.stateTraj x₀ u t ⬝ᵥ (P t *ᵥ sys.stateTraj x₀ u t)) N,
      stateTraj_zero, hPN]
  have hsingle : ∀ t ∈ Finset.range N,
      sys.stageCost t (sys.stateTraj x₀ u t) (u t) +
        (sys.stateTraj x₀ u (t + 1) ⬝ᵥ (P (t + 1) *ᵥ sys.stateTraj x₀ u (t + 1)) -
          sys.stateTraj x₀ u t ⬝ᵥ (P t *ᵥ sys.stateTraj x₀ u t)) =
      (u t - sys.riccatiKhat P t *ᵥ sys.stateTraj x₀ u t) ⬝ᵥ
        (sys.riccatiRhat P t *ᵥ (u t - sys.riccatiKhat P t *ᵥ sys.stateTraj x₀ u t)) := by
    intro t ht
    have htN : t < N := Finset.mem_range.mp ht
    rcases hstep t htN with ⟨hPt, _, hrange⟩
    have hP1 : (P (t + 1)).IsSymm := hPsymm (t + 1) (by omega)
    have hRhat_symm : (sys.riccatiRhat P t).IsSymm := sys.isSymm_riccatiRhat htN hP1
    have hpinv_symm : (sys.riccatiRhat P t).hermitianPseudoInverse.IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp
        (Matrix.isHermitian_hermitianPseudoInverse (sys.riccatiRhat P t))
    have habsorb : sys.riccatiRhat P t * (sys.riccatiRhat P t).hermitianPseudoInverse *
        sys.riccatiCross P t = sys.riccatiCross P t :=
      (range_mulVecLin_le_iff_mul_hermitianPseudoInverse_mul hRhat_symm _).mp hrange
    have hRK : sys.riccatiRhat P t * sys.riccatiKhat P t = -sys.riccatiCross P t := by
      rw [riccatiKhat, ← Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, habsorb]
    have hKTRK : (sys.riccatiKhat P t)ᵀ * sys.riccatiRhat P t * sys.riccatiKhat P t =
        (sys.riccatiCross P t)ᵀ * (sys.riccatiRhat P t).hermitianPseudoInverse *
          sys.riccatiCross P t := by
      have habsorb' : sys.riccatiRhat P t *
          ((sys.riccatiRhat P t).hermitianPseudoInverse * sys.riccatiCross P t) =
          sys.riccatiCross P t := by
        rw [← Matrix.mul_assoc, habsorb]
      simp only [riccatiKhat, Matrix.transpose_mul, Matrix.transpose_neg, Matrix.mul_neg,
        Matrix.neg_mul, neg_neg, hpinv_symm.eq, Matrix.mul_assoc, habsorb']
    set x := sys.stateTraj x₀ u t
    set ut := u t
    set Rhat := sys.riccatiRhat P t
    set C := sys.riccatiCross P t
    set Khat := sys.riccatiKhat P t
    have hquad_next :
        sys.stateTraj x₀ u (t + 1) ⬝ᵥ (P (t + 1) *ᵥ sys.stateTraj x₀ u (t + 1)) =
        x ⬝ᵥ (((sys.A t)ᵀ * P (t + 1) * sys.A t) *ᵥ x) +
          2 * (ut ⬝ᵥ (((sys.B t)ᵀ * P (t + 1) * sys.A t) *ᵥ x)) +
          ut ⬝ᵥ (((sys.B t)ᵀ * P (t + 1) * sys.B t) *ᵥ ut) := by
      rw [stateTraj_succ, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
        ← dotProduct_transpose_mul_mul_mulVec (sys.A t) (P (t + 1)) x,
        ← dotProduct_transpose_mul_mul_mulVec (sys.B t) (P (t + 1)) ut,
        hP1.dotProduct_mulVec_comm,
        dotProduct_comm _ (P (t + 1) *ᵥ (sys.A t *ᵥ x)),
        dotProduct_transpose_mul_mulVec (sys.B t),
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, dotProduct_comm ut]
      ring
    have hquad_P : x ⬝ᵥ (P t *ᵥ x) =
        x ⬝ᵥ (sys.Q t *ᵥ x) + x ⬝ᵥ (((sys.A t)ᵀ * P (t + 1) * sys.A t) *ᵥ x) -
          (Khat *ᵥ x) ⬝ᵥ (Rhat *ᵥ (Khat *ᵥ x)) := by
      rw [hPt, riccatiOp, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
        ← hKTRK, dotProduct_transpose_mul_mul_mulVec Khat Rhat x]
    have hquad_rhs : (ut - Khat *ᵥ x) ⬝ᵥ (Rhat *ᵥ (ut - Khat *ᵥ x)) =
        ut ⬝ᵥ (Rhat *ᵥ ut) - 2 * (ut ⬝ᵥ (Rhat *ᵥ (Khat *ᵥ x))) +
          (Khat *ᵥ x) ⬝ᵥ (Rhat *ᵥ (Khat *ᵥ x)) := by
      rw [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, dotProduct_sub,
        hRhat_symm.dotProduct_mulVec_comm (x := Khat *ᵥ x) (y := ut)]
      ring
    have hcross_term : ut ⬝ᵥ (Rhat *ᵥ (Khat *ᵥ x)) = -(ut ⬝ᵥ (C *ᵥ x)) := by
      rw [Matrix.mulVec_mulVec, hRK, Matrix.neg_mulVec, dotProduct_neg]
    have hRhat_u : ut ⬝ᵥ (Rhat *ᵥ ut) =
        ut ⬝ᵥ (sys.R t *ᵥ ut) + ut ⬝ᵥ (((sys.B t)ᵀ * P (t + 1) * sys.B t) *ᵥ ut) := by
      dsimp only [Rhat]
      rw [riccatiRhat, Matrix.add_mulVec, dotProduct_add]
    have hC_x : ut ⬝ᵥ (C *ᵥ x) =
        ut ⬝ᵥ (((sys.B t)ᵀ * P (t + 1) * sys.A t) *ᵥ x) + ut ⬝ᵥ (sys.S t *ᵥ x) := by
      dsimp only [C]
      rw [riccatiCross, Matrix.add_mulVec, dotProduct_add]
    rw [stageCost_def, hquad_next, hquad_P, hquad_rhs, hcross_term, hRhat_u, hC_x]
    ring
  rw [cost_def]
  have hsum := Finset.sum_congr rfl hsingle
  simp only [Finset.sum_add_distrib] at hsum
  linarith

/-- Single-step control injection: given `P` satisfying the backward Riccati recursion and range
inclusion strictly after `t₀`, injecting `w` at time `t₀` and using feedback `riccatiKhat P s`
for `s > t₀` produces a zero-initial-state control `u'` with `u' s = 0` for `s < t₀`,
`u' t₀ = w`, and `cost 0 u' = w ⬝ᵥ (riccatiRhat P t₀ *ᵥ w)`. -/
theorem exists_single_step_riccati_cost [DecidableEq m] (sys : LQSystem n m N)
    {P : ℕ → Matrix n n ℝ} (hPsymm : ∀ s ≤ N, (P s).IsSymm) (hPN : P N = sys.H)
    {t₀ : ℕ} (ht₀ : t₀ < N)
    (hstep_after : ∀ s, t₀ < s → s < N →
      P s = sys.riccatiOp P s ∧
      LinearMap.range (sys.riccatiCross P s).mulVecLin ≤
        LinearMap.range (sys.riccatiRhat P s).mulVecLin)
    (w : m → ℝ) :
    ∃ u' : ℕ → m → ℝ,
      (∀ s < t₀, u' s = 0) ∧
      u' t₀ = w ∧
      sys.cost 0 u' = w ⬝ᵥ (sys.riccatiRhat P t₀ *ᵥ w) := by
  let xu : ℕ → (n → ℝ) × (m → ℝ) :=
    Nat.rec (0, if 0 = t₀ then w else 0) fun s prev ↦
      let xnext := sys.A s *ᵥ prev.1 + sys.B s *ᵥ prev.2
      let unext :=
        if s + 1 = t₀ then w
        else if t₀ < s + 1 then sys.riccatiKhat P (s + 1) *ᵥ xnext
        else 0
      (xnext, unext)
  let u' : ℕ → m → ℝ := fun s ↦ (xu s).2
  have hxu_traj : ∀ s, sys.stateTraj 0 u' s = (xu s).1 := by
    intro s
    induction s with
    | zero => rfl
    | succ s ihs => rw [stateTraj_succ, ihs]
  have hxu_before : ∀ s < t₀, (xu s).1 = 0 ∧ u' s = 0 := by
    intro s hs
    induction s with
    | zero =>
      refine ⟨rfl, ?_⟩
      simp [u', xu, Nat.ne_of_lt hs]
    | succ s ihs =>
      rcases ihs (by omega) with ⟨hx_prev, hu_prev⟩
      have hne : s + 1 ≠ t₀ := by omega
      have hnlt : ¬ t₀ < s + 1 := by omega
      refine ⟨?_, ?_⟩
      · change sys.A s *ᵥ (xu s).1 + sys.B s *ᵥ u' s = 0
        rw [hx_prev, hu_prev, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
      · simp only [u', xu, hne, ite_false, hnlt]
  have hxu_at_x : (xu t₀).1 = 0 := by
    cases t₀ with
    | zero => rfl
    | succ s =>
      rcases hxu_before s (Nat.lt_succ_self s) with ⟨h1, h2⟩
      change sys.A s *ᵥ (xu s).1 + sys.B s *ᵥ u' s = 0
      rw [h1, h2, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
  have hxu_at_u : u' t₀ = w := by
    cases t₀ with
    | zero => simp [u', xu]
    | succ s => simp [u', xu]
  have hxu_after : ∀ s, t₀ < s → u' s = sys.riccatiKhat P s *ᵥ sys.stateTraj 0 u' s := by
    intro s hs
    cases s with
    | zero => omega
    | succ s =>
      have hne : s + 1 ≠ t₀ := by omega
      rw [hxu_traj]
      simp only [u', xu, hne, ite_false, hs, ite_true]
  have htail :
      (∑ s ∈ Finset.Ico (t₀ + 1) N,
        sys.stageCost s (sys.stateTraj 0 u' s) (u' s)) +
      sys.stateTraj 0 u' N ⬝ᵥ (sys.H *ᵥ sys.stateTraj 0 u' N) =
      sys.stateTraj 0 u' (t₀ + 1) ⬝ᵥ (P (t₀ + 1) *ᵥ sys.stateTraj 0 u' (t₀ + 1)) := by
    have hsub_sum :
        (∑ s ∈ Finset.Ico (t₀ + 1) N,
          (sys.stageCost s (sys.stateTraj 0 u' s) (u' s) +
            (sys.stateTraj 0 u' (s + 1) ⬝ᵥ (P (s + 1) *ᵥ sys.stateTraj 0 u' (s + 1)) -
              sys.stateTraj 0 u' s ⬝ᵥ (P s *ᵥ sys.stateTraj 0 u' s)))) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rcases Finset.mem_Ico.mp hs with ⟨hs1, hs2⟩
      rcases hstep_after s (by omega) hs2 with ⟨hPs, hrange_s⟩
      have hP1 : (P (s + 1)).IsSymm := hPsymm (s + 1) (by omega)
      have hRhat_s : (sys.riccatiRhat P s).IsSymm := sys.isSymm_riccatiRhat hs2 hP1
      have habsorb_s :=
        (range_mulVecLin_le_iff_mul_hermitianPseudoInverse_mul hRhat_s _).mp hrange_s
      have hus : u' s = sys.riccatiKhat P s *ᵥ sys.stateTraj 0 u' s :=
        hxu_after s (by omega)
      set xs := sys.stateTraj 0 u' s
      have hRK_s : sys.riccatiRhat P s * sys.riccatiKhat P s = -sys.riccatiCross P s := by
        rw [riccatiKhat, ← Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, habsorb_s]
      have hKTRK_s : (sys.riccatiKhat P s)ᵀ * sys.riccatiRhat P s * sys.riccatiKhat P s =
          (sys.riccatiCross P s)ᵀ * (sys.riccatiRhat P s).hermitianPseudoInverse *
            sys.riccatiCross P s := by
        have hpinv_s : (sys.riccatiRhat P s).hermitianPseudoInverse.IsSymm :=
          Matrix.isHermitian_iff_isSymm.mp
            (Matrix.isHermitian_hermitianPseudoInverse (sys.riccatiRhat P s))
        have habsorb_s' : sys.riccatiRhat P s *
            ((sys.riccatiRhat P s).hermitianPseudoInverse * sys.riccatiCross P s) =
            sys.riccatiCross P s := by
          rw [← Matrix.mul_assoc, habsorb_s]
        simp only [riccatiKhat, Matrix.transpose_mul, Matrix.transpose_neg, Matrix.mul_neg,
          Matrix.neg_mul, neg_neg, hpinv_s.eq, Matrix.mul_assoc, habsorb_s']
      have hquad_next :
          sys.stateTraj 0 u' (s + 1) ⬝ᵥ (P (s + 1) *ᵥ sys.stateTraj 0 u' (s + 1)) =
          xs ⬝ᵥ (((sys.A s)ᵀ * P (s + 1) * sys.A s) *ᵥ xs) +
            2 * (u' s ⬝ᵥ (((sys.B s)ᵀ * P (s + 1) * sys.A s) *ᵥ xs)) +
            u' s ⬝ᵥ (((sys.B s)ᵀ * P (s + 1) * sys.B s) *ᵥ u' s) := by
        rw [stateTraj_succ, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
          ← dotProduct_transpose_mul_mul_mulVec (sys.A s) (P (s + 1)) xs,
          ← dotProduct_transpose_mul_mul_mulVec (sys.B s) (P (s + 1)) (u' s),
          hP1.dotProduct_mulVec_comm,
          dotProduct_comm _ (P (s + 1) *ᵥ (sys.A s *ᵥ xs)),
          dotProduct_transpose_mul_mulVec (sys.B s),
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, dotProduct_comm (u' s)]
        ring
      have hquad_P : xs ⬝ᵥ (P s *ᵥ xs) =
          xs ⬝ᵥ (sys.Q s *ᵥ xs) + xs ⬝ᵥ (((sys.A s)ᵀ * P (s + 1) * sys.A s) *ᵥ xs) -
            (sys.riccatiKhat P s *ᵥ xs) ⬝ᵥ
              (sys.riccatiRhat P s *ᵥ (sys.riccatiKhat P s *ᵥ xs)) := by
        rw [hPs, riccatiOp, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
          ← hKTRK_s,
          dotProduct_transpose_mul_mul_mulVec (sys.riccatiKhat P s) (sys.riccatiRhat P s) xs]
      have hRhat_u : u' s ⬝ᵥ (sys.riccatiRhat P s *ᵥ u' s) =
          u' s ⬝ᵥ (sys.R s *ᵥ u' s) +
            u' s ⬝ᵥ (((sys.B s)ᵀ * P (s + 1) * sys.B s) *ᵥ u' s) := by
        rw [riccatiRhat, Matrix.add_mulVec, dotProduct_add]
      have hC_x : u' s ⬝ᵥ (sys.riccatiCross P s *ᵥ xs) =
          u' s ⬝ᵥ (((sys.B s)ᵀ * P (s + 1) * sys.A s) *ᵥ xs) +
            u' s ⬝ᵥ (sys.S s *ᵥ xs) := by
        rw [riccatiCross, Matrix.add_mulVec, dotProduct_add]
      have hcross_u : (sys.riccatiKhat P s *ᵥ xs) ⬝ᵥ
          (sys.riccatiRhat P s *ᵥ (sys.riccatiKhat P s *ᵥ xs)) =
          -(u' s ⬝ᵥ (sys.riccatiCross P s *ᵥ xs)) := by
        rw [Matrix.mulVec_mulVec, hRK_s, Matrix.neg_mulVec, dotProduct_neg, ← hus]
      have hsame : (sys.riccatiKhat P s *ᵥ xs) ⬝ᵥ
          (sys.riccatiRhat P s *ᵥ (sys.riccatiKhat P s *ᵥ xs)) =
          u' s ⬝ᵥ (sys.riccatiRhat P s *ᵥ u' s) := by
        simp only [← hus]
      rw [stageCost_def, hquad_next, hquad_P]
      linarith
    have htele_ico := Finset.sum_Ico_sub
      (fun s ↦ sys.stateTraj 0 u' s ⬝ᵥ (P s *ᵥ sys.stateTraj 0 u' s))
      (by omega : t₀ + 1 ≤ N)
    rw [hPN] at htele_ico
    simp only [Finset.sum_add_distrib] at hsub_sum
    linarith
  refine ⟨u', fun s hs ↦ (hxu_before s hs).2, hxu_at_u, ?_⟩
  rw [cost_def, ← Finset.sum_range_add_sum_Ico _ (by omega : t₀ + 1 ≤ N),
    Finset.sum_range_succ, add_assoc, htail]
  have hpre0 : (∑ s ∈ Finset.range t₀,
      sys.stageCost s (sys.stateTraj 0 u' s) (u' s)) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rcases hxu_before s (Finset.mem_range.mp hs) with ⟨hxs, hus⟩
    rw [hxu_traj]
    simp [stageCost_def, hxs, hus]
  have hxt0 : sys.stateTraj 0 u' t₀ = 0 := by rw [hxu_traj, hxu_at_x]
  have hxt1 : sys.stateTraj 0 u' (t₀ + 1) = sys.B t₀ *ᵥ w := by
    rw [stateTraj_succ, hxt0, hxu_at_u, Matrix.mulVec_zero, zero_add]
  rw [hpre0, zero_add, hxt0, hxu_at_u, hxt1, stageCost_def, riccatiRhat, Matrix.add_mulVec,
    dotProduct_add, dotProduct_transpose_mul_mul_mulVec (sys.B t₀) (P (t₀ + 1)) w]
  simp

end GeneralizedRiccati

end LQSystem

end Papers.arxiv_2502_11415
