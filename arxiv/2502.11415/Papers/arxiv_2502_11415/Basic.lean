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

public import PaperLib.Optimization.Control.Riccati.Basic

/-!
# Discrete-Time Linear-Quadratic Optimal Control: Problem Formulation and Solvability Concepts

Foundational definitions, trajectory linearity, quadratic cost expansion, and solvability notions
(open-loop, closed-loop, and weak closed-loop solvability) for the finite-horizon discrete-time
indefinite linear-quadratic (LQ) optimal control problem of Sun, Wu, and Li (`arXiv:2502.11415v1`,
Section II, `main.tex:197-609`).

## Main declarations

- `LQSystem`, `LQSystem.IsUniformlyBounded`: time-varying discrete-time LQ control data
  $(A_t, B_t, Q_t, R_t, S_t, H)$ with symmetric weighting matrices and uniform boundedness.
- `LQSystem.stateTraj`, `LQSystem.cost`, `LQSystem.valueFn`: forward state dynamics
  $x_{t+1} = A_t x_t + B_t u_t$, finite-horizon quadratic cost $J(x_0, u)$, and value function
  $V(x_0)$, together with bridges to `Matrix.controlTrajectory` and `Matrix.lqrFiniteCost`.
- `LQSystem.IsOpenLoopOptimal`, `LQSystem.IsOpenLoopSolvable`,
  `LQSystem.IsUniquelyOpenLoopSolvable`: open-loop optimality and solvability.
- `LQSystem.closedLoopTraj`, `LQSystem.closedLoopControl`, `LQSystem.IsClosedLoopOptimal`,
  `LQSystem.IsClosedLoopSolvable`: closed-loop feedback pairs $(K, v)$ and equivalence with
  global open-loop optimality.
- `LQSystem.IsWeakClosedLoopStrategy`, `LQSystem.IsWeakClosedLoopOptimal`,
  `LQSystem.IsWeakClosedLoopSolvable`: weak closed-loop feedback on $\tilde{\mathbb{N}}$ and
  equivalence with open-loop optimality.
- `LQSystem.cost_add_eq`: exact quadratic expansion of $J(x_0, u + w)$.

## Source correspondence

Compiled source `main.tex` (`arXiv:2502.11415v1`), Section II:
- State dynamics, cost functional & Problem `(LQ)` (`main.tex:198-236`, Eqs. `(5)`–`(6)`):
  `LQSystem`, `LQSystem.stateTraj`, `LQSystem.cost`, `LQSystem.valueFn`.
- Assumptions 1–2 (`main.tex:240-249`): `LQSystem.IsUniformlyBounded`.
- Definition 1 (`main.tex:259-267`): `LQSystem.IsOpenLoopOptimal`, `LQSystem.IsOpenLoopSolvable`,
  `LQSystem.IsUniquelyOpenLoopSolvable`.
- Definition 2 & Remark 1 (`main.tex:269-299`): `LQSystem.closedLoopTraj`,
  `LQSystem.closedLoopControl`, `LQSystem.IsClosedLoopOptimal`, `LQSystem.IsClosedLoopSolvable`,
  `LQSystem.isClosedLoopOptimal_iff_forall_control`.
- Definition 3 & Remark 2 (`main.tex:301-333`): `LQSystem.IsWeakClosedLoopStrategy`,
  `LQSystem.IsWeakClosedLoopOptimal`, `LQSystem.IsWeakClosedLoopSolvable`,
  `LQSystem.isWeakClosedLoopOptimal_iff_forall_control`.
- Lemma 3 (1) (`main.tex:587`): `LQSystem.zeroInit_cost_nonneg_of_openLoopSolvable`.

## Formalization notes

In Definition 3 (`main.tex:301-325`), $\tilde{\mathbb{N}} \subseteq \mathbb{N}$ is an arbitrary
subset of the horizon (specified in `main.tex:191` as $\{0, \dots, m\}$ with $m \le N - 2$, and
in Theorem 4 `main.tex:1022` as the full horizon $\mathbb{N} = \{0, \dots, N - 1\}$). When
`Ntilde = ∅` (or `Ntilde ∩ {t | t < N} = ∅`), the feedback constraint in
`IsWeakClosedLoopOptimal` is vacuous for `(Kstar, vstar)` while `IsOpenLoopOptimal x₀ ustar`
remains enforced; on nonempty subsets of `{t | t < N}` (such as `{t | t < N}` itself), genuine
linear feedback is enforced. See `README.md#formalization-notes`.
-/

public section

open Filter Finset
open scoped Matrix

namespace Papers.arxiv_2502_11415

section SystemAndTrajectories

/-- Time-varying discrete-time linear-quadratic optimal control system on state space `n → ℝ` and
control space `m → ℝ` over horizon `N : ℕ`:
$x_{t+1} = A_t x_t + B_t u_t$ with quadratic cost
$J(x_0, u) = \sum_{t=0}^{N-1} (x_t^\top Q_t x_t + 2 u_t^\top S_t x_t + u_t^\top R_t u_t) +
x_N^\top H x_N$. -/
structure LQSystem (n m : Type*) [Fintype n] [Fintype m] (N : ℕ) where
  /-- State transition matrices $A_t \in \mathbb{R}^{n \times n}$. -/
  A : ℕ → Matrix n n ℝ
  /-- Input matrices $B_t \in \mathbb{R}^{n \times m}$. -/
  B : ℕ → Matrix n m ℝ
  /-- State weighting matrices $Q_t \in \mathbb{R}^{n \times n}$. -/
  Q : ℕ → Matrix n n ℝ
  /-- Control weighting matrices $R_t \in \mathbb{R}^{m \times m}$. -/
  R : ℕ → Matrix m m ℝ
  /-- Cross-weighting matrices $S_t \in \mathbb{R}^{m \times n}$. -/
  S : ℕ → Matrix m n ℝ
  /-- Terminal state weighting matrix $H \in \mathbb{R}^{n \times n}$. -/
  H : Matrix n n ℝ
  /-- Symmetry of $Q_t$ on the horizon $t < N$. -/
  hQ : ∀ t < N, (Q t).IsSymm
  /-- Symmetry of $R_t$ on the horizon $t < N$. -/
  hR : ∀ t < N, (R t).IsSymm
  /-- Symmetry of the terminal weighting matrix $H$. -/
  hH : H.IsSymm

namespace LQSystem

variable {n m : Type*} [Fintype n] [Fintype m] {N : ℕ}

/-- Uniform entrywise boundedness of the matrix coefficients `(A, B, Q, R, S)` on `ℕ`
(Assumptions 1 and 2). -/
@[expose]
def IsUniformlyBounded (sys : LQSystem n m N) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ,
    (∀ i j, |sys.A t i j| ≤ C) ∧
    (∀ i j, |sys.B t i j| ≤ C) ∧
    (∀ i j, |sys.Q t i j| ≤ C) ∧
    (∀ i j, |sys.R t i j| ≤ C) ∧
    (∀ i j, |sys.S t i j| ≤ C)

/-- Unfolding lemma for `LQSystem.IsUniformlyBounded`. -/
theorem isUniformlyBounded_def (sys : LQSystem n m N) :
    sys.IsUniformlyBounded ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ,
        (∀ i j, |sys.A t i j| ≤ C) ∧
        (∀ i j, |sys.B t i j| ≤ C) ∧
        (∀ i j, |sys.Q t i j| ≤ C) ∧
        (∀ i j, |sys.R t i j| ≤ C) ∧
        (∀ i j, |sys.S t i j| ≤ C) := by rfl

/-- Discrete-time state trajectory $x_t$ governed by $x_{t+1} = A_t x_t + B_t u_t$ with initial
state $x_0$. -/
@[expose]
def stateTraj (sys : LQSystem n m N) (x₀ : n → ℝ) (u : ℕ → m → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | t + 1 => sys.A t *ᵥ sys.stateTraj x₀ u t + sys.B t *ᵥ u t

/-- Structural recursion characterization of `LQSystem.stateTraj`. -/
theorem stateTraj_def (sys : LQSystem n m N) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    sys.stateTraj x₀ u =
      Nat.rec x₀ (fun t xt ↦ sys.A t *ᵥ xt + sys.B t *ᵥ u t) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show sys.stateTraj x₀ u (t + 1) = sys.A t *ᵥ sys.stateTraj x₀ u t + sys.B t *ᵥ u t
      from rfl, ih]

/-- At $t = 0$, `LQSystem.stateTraj` equals the initial state $x_0$. -/
@[simp, grind =]
lemma stateTraj_zero (sys : LQSystem n m N) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    sys.stateTraj x₀ u 0 = x₀ := rfl

/-- One-step state recurrence $x_{t+1} = A_t x_t + B_t u_t$. -/
@[simp, grind =]
lemma stateTraj_succ (sys : LQSystem n m N) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    sys.stateTraj x₀ u (t + 1) = sys.A t *ᵥ sys.stateTraj x₀ u t + sys.B t *ᵥ u t := rfl

/-- Bridge to `Matrix.controlTrajectory` when $A_t \equiv A_0$ and $B_t \equiv B_0$ are
time-invariant. -/
theorem stateTraj_eq_controlTrajectory_of_const (sys : LQSystem n m N)
    (A₀ : Matrix n n ℝ) (B₀ : Matrix n m ℝ)
    (hA : sys.A = fun _ ↦ A₀) (hB : sys.B = fun _ ↦ B₀)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    sys.stateTraj x₀ u = Matrix.controlTrajectory A₀ B₀ x₀ u := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp [stateTraj_succ, Matrix.controlTrajectory_succ, hA, hB, ih]

/-- Joint additivity of `LQSystem.stateTraj` in `(x₀, u)`. -/
theorem stateTraj_add (sys : LQSystem n m N) (x₀ y₀ : n → ℝ) (u v : ℕ → m → ℝ) (t : ℕ) :
    sys.stateTraj (x₀ + y₀) (u + v) t = sys.stateTraj x₀ u t + sys.stateTraj y₀ v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [sys.stateTraj_succ, ih, Pi.add_apply, Matrix.mulVec_add]
    abel

/-- Joint scalar homogeneity of `LQSystem.stateTraj` in `(x₀, u)`. -/
theorem stateTraj_smul (sys : LQSystem n m N) (c : ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (t : ℕ) :
    sys.stateTraj (c • x₀) (c • u) t = c • sys.stateTraj x₀ u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [sys.stateTraj_succ, ih, Pi.smul_apply, Matrix.mulVec_smul, smul_add]

/-- Joint subtraction of `LQSystem.stateTraj` in `(x₀, u)`. -/
theorem stateTraj_sub (sys : LQSystem n m N) (x₀ y₀ : n → ℝ) (u v : ℕ → m → ℝ) (t : ℕ) :
    sys.stateTraj (x₀ - y₀) (u - v) t = sys.stateTraj x₀ u t - sys.stateTraj y₀ v t := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sys.stateTraj_add,
    show -y₀ = (-1 : ℝ) • y₀ by simp, show -v = (-1 : ℝ) • v by simp,
    sys.stateTraj_smul, neg_one_smul, ← sub_eq_add_neg]

/-- Zero initial state and zero control yield the identically zero trajectory. -/
@[simp]
theorem stateTraj_zero_zero (sys : LQSystem n m N) (t : ℕ) :
    sys.stateTraj 0 0 t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sys.stateTraj_succ, ih, Matrix.mulVec_zero, Pi.zero_apply, Matrix.mulVec_zero, add_zero]

/-- Causality of `LQSystem.stateTraj`: `stateTraj x₀ u t` depends only on `u s` for `s < t`. -/
theorem stateTraj_congr (sys : LQSystem n m N) {x₀ : n → ℝ} {u v : ℕ → m → ℝ} {t : ℕ}
    (huv : ∀ s < t, u s = v s) :
    sys.stateTraj x₀ u t = sys.stateTraj x₀ v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sys.stateTraj_succ, sys.stateTraj_succ,
      ih (fun s hs ↦ huv s (Nat.lt_succ_of_lt hs)), huv t (Nat.lt_succ_self t)]

/-- Stage cost at step $t$: $x_t^\top Q_t x_t + 2 u_t^\top S_t x_t + u_t^\top R_t u_t$. -/
@[expose]
def stageCost (sys : LQSystem n m N) (t : ℕ) (x : n → ℝ) (u : m → ℝ) : ℝ :=
  x ⬝ᵥ (sys.Q t *ᵥ x) + 2 * (u ⬝ᵥ (sys.S t *ᵥ x)) + u ⬝ᵥ (sys.R t *ᵥ u)

/-- Definitional formula for `LQSystem.stageCost`. -/
theorem stageCost_def (sys : LQSystem n m N) (t : ℕ) (x : n → ℝ) (u : m → ℝ) :
    sys.stageCost t x u =
      x ⬝ᵥ (sys.Q t *ᵥ x) + 2 * (u ⬝ᵥ (sys.S t *ᵥ x)) + u ⬝ᵥ (sys.R t *ᵥ u) := rfl

/-- Finite-horizon quadratic cost functional
$J(x_0, u) = \sum_{t=0}^{N-1} (x_t^\top Q_t x_t + 2 u_t^\top S_t x_t + u_t^\top R_t u_t) +
x_N^\top H x_N$. -/
@[expose]
def cost (sys : LQSystem n m N) (x₀ : n → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  (∑ t ∈ Finset.range N, sys.stageCost t (sys.stateTraj x₀ u t) (u t)) +
    sys.stateTraj x₀ u N ⬝ᵥ (sys.H *ᵥ sys.stateTraj x₀ u N)

/-- Definitional formula for `LQSystem.cost`. -/
theorem cost_def (sys : LQSystem n m N) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    sys.cost x₀ u =
      (∑ t ∈ Finset.range N, sys.stageCost t (sys.stateTraj x₀ u t) (u t)) +
        sys.stateTraj x₀ u N ⬝ᵥ (sys.H *ᵥ sys.stateTraj x₀ u N) := rfl

/-- Bridge to `Matrix.lqrFiniteCost` for time-invariant systems with zero cross-weight $S = 0$. -/
theorem cost_eq_lqrFiniteCost_of_const (sys : LQSystem n m N)
    (A₀ : Matrix n n ℝ) (B₀ : Matrix n m ℝ) (Q₀ : Matrix n n ℝ) (R₀ : Matrix m m ℝ)
    (hA : sys.A = fun _ ↦ A₀) (hB : sys.B = fun _ ↦ B₀)
    (hQ : sys.Q = fun _ ↦ Q₀) (hR : sys.R = fun _ ↦ R₀) (hS : sys.S = 0)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    sys.cost x₀ u = Matrix.lqrFiniteCost A₀ B₀ Q₀ R₀ sys.H N x₀ u := by
  have htr := sys.stateTraj_eq_controlTrajectory_of_const A₀ B₀ hA hB x₀ u
  simp [cost_def, Matrix.lqrFiniteCost_def, stageCost_def, hQ, hR, hS, htr]

/-- Congruence of `LQSystem.cost` when two controls agree on `t < N`. -/
theorem cost_congr (sys : LQSystem n m N) (x₀ : n → ℝ) {u v : ℕ → m → ℝ}
    (huv : ∀ t < N, u t = v t) :
    sys.cost x₀ u = sys.cost x₀ v := by
  simp only [cost_def]
  congr 1
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htN : t < N := Finset.mem_range.mp ht
    rw [sys.stateTraj_congr fun s hs ↦ huv s (lt_trans hs htN), huv t htN]
  · rw [sys.stateTraj_congr huv]

/-- Quadratic scaling of the zero-initial-state cost: $J(0, c u) = c^2 J(0, u)$. -/
theorem cost_zero_smul (sys : LQSystem n m N) (c : ℝ) (u : ℕ → m → ℝ) :
    sys.cost 0 (c • u) = c ^ 2 * sys.cost 0 u := by
  have htr : ∀ t, sys.stateTraj 0 (c • u) t = c • sys.stateTraj 0 u t := fun t ↦ by
    simpa using sys.stateTraj_smul c 0 u t
  simp only [cost_def, stageCost_def, htr, Pi.smul_apply, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  · ring

/-- Symmetric bilinear cross-term for the quadratic cost functional $J$. -/
@[expose]
def costBilinear (sys : LQSystem n m N) (x₀ : n → ℝ) (u w : ℕ → m → ℝ) : ℝ :=
  (∑ t ∈ Finset.range N,
      (sys.stateTraj x₀ u t ⬝ᵥ (sys.Q t *ᵥ sys.stateTraj 0 w t) +
        u t ⬝ᵥ (sys.S t *ᵥ sys.stateTraj 0 w t) +
        w t ⬝ᵥ (sys.S t *ᵥ sys.stateTraj x₀ u t) +
        u t ⬝ᵥ (sys.R t *ᵥ w t))) +
    sys.stateTraj x₀ u N ⬝ᵥ (sys.H *ᵥ sys.stateTraj 0 w N)

/-- Definitional formula for `LQSystem.costBilinear`. -/
theorem costBilinear_def (sys : LQSystem n m N) (x₀ : n → ℝ) (u w : ℕ → m → ℝ) :
    sys.costBilinear x₀ u w =
      (∑ t ∈ Finset.range N,
          (sys.stateTraj x₀ u t ⬝ᵥ (sys.Q t *ᵥ sys.stateTraj 0 w t) +
            u t ⬝ᵥ (sys.S t *ᵥ sys.stateTraj 0 w t) +
            w t ⬝ᵥ (sys.S t *ᵥ sys.stateTraj x₀ u t) +
            u t ⬝ᵥ (sys.R t *ᵥ w t))) +
        sys.stateTraj x₀ u N ⬝ᵥ (sys.H *ᵥ sys.stateTraj 0 w N) := rfl

/-- Exact quadratic expansion $J(x_0, u + w) = J(x_0, u) + 2 B(x_0, u; w) + J(0, w)$. -/
theorem cost_add_eq (sys : LQSystem n m N) (x₀ : n → ℝ) (u w : ℕ → m → ℝ) :
    sys.cost x₀ (u + w) = sys.cost x₀ u + 2 * sys.costBilinear x₀ u w + sys.cost 0 w := by
  have htr : ∀ t, sys.stateTraj x₀ (u + w) t = sys.stateTraj x₀ u t + sys.stateTraj 0 w t :=
    fun t ↦ by simpa using sys.stateTraj_add x₀ 0 u w t
  simp only [cost_def, costBilinear_def, stageCost_def, htr, Pi.add_apply, Matrix.mulVec_add,
    dotProduct_add, add_dotProduct, Finset.sum_add_distrib]
  have hterm : ∀ t ∈ Finset.range N,
      let x := sys.stateTraj x₀ u t
      let dx := sys.stateTraj 0 w t
      (x ⬝ᵥ (sys.Q t *ᵥ x) + x ⬝ᵥ (sys.Q t *ᵥ dx) +
        (dx ⬝ᵥ (sys.Q t *ᵥ x) + dx ⬝ᵥ (sys.Q t *ᵥ dx)) +
        2 * (u t ⬝ᵥ (sys.S t *ᵥ x) + u t ⬝ᵥ (sys.S t *ᵥ dx) +
          (w t ⬝ᵥ (sys.S t *ᵥ x) + w t ⬝ᵥ (sys.S t *ᵥ dx))) +
        (u t ⬝ᵥ (sys.R t *ᵥ u t) + u t ⬝ᵥ (sys.R t *ᵥ w t) +
          (w t ⬝ᵥ (sys.R t *ᵥ u t) + w t ⬝ᵥ (sys.R t *ᵥ w t)))) =
      (x ⬝ᵥ (sys.Q t *ᵥ x) + 2 * (u t ⬝ᵥ (sys.S t *ᵥ x)) + u t ⬝ᵥ (sys.R t *ᵥ u t)) +
        2 * (x ⬝ᵥ (sys.Q t *ᵥ dx) + u t ⬝ᵥ (sys.S t *ᵥ dx) +
          w t ⬝ᵥ (sys.S t *ᵥ x) + u t ⬝ᵥ (sys.R t *ᵥ w t)) +
        (dx ⬝ᵥ (sys.Q t *ᵥ dx) + 2 * (w t ⬝ᵥ (sys.S t *ᵥ dx)) + w t ⬝ᵥ (sys.R t *ᵥ w t)) := by
    intro t ht
    have htN : t < N := Finset.mem_range.mp ht
    have hQs : sys.stateTraj 0 w t ⬝ᵥ (sys.Q t *ᵥ sys.stateTraj x₀ u t) =
        sys.stateTraj x₀ u t ⬝ᵥ (sys.Q t *ᵥ sys.stateTraj 0 w t) :=
      (sys.hQ t htN).dotProduct_mulVec_comm
    have hRs : w t ⬝ᵥ (sys.R t *ᵥ u t) = u t ⬝ᵥ (sys.R t *ᵥ w t) :=
      (sys.hR t htN).dotProduct_mulVec_comm
    dsimp only
    rw [hQs, hRs]
    ring
  have hsum := Finset.sum_congr rfl hterm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum ⊢
  have hHs : sys.stateTraj 0 w N ⬝ᵥ (sys.H *ᵥ sys.stateTraj x₀ u N) =
      sys.stateTraj x₀ u N ⬝ᵥ (sys.H *ᵥ sys.stateTraj 0 w N) :=
    sys.hH.dotProduct_mulVec_comm
  linarith

/-- Value function $V(x_0) = \inf_u J(x_0, u)$ of Problem (LQ) at initial state $x_0$. -/
@[expose]
noncomputable def valueFn (sys : LQSystem n m N) (x₀ : n → ℝ) : ℝ :=
  sInf (Set.range (sys.cost x₀))

/-- Unfolding lemma for `LQSystem.valueFn`. -/
theorem valueFn_def (sys : LQSystem n m N) (x₀ : n → ℝ) :
    sys.valueFn x₀ = sInf (Set.range (sys.cost x₀)) := rfl

/-- When the cost set is bounded below, `valueFn x₀ ≤ cost x₀ u` for every control `u`. -/
theorem valueFn_le_cost (sys : LQSystem n m N) (x₀ : n → ℝ)
    (hbdd : BddBelow (Set.range (sys.cost x₀))) (u : ℕ → m → ℝ) :
    sys.valueFn x₀ ≤ sys.cost x₀ u :=
  csInf_le hbdd ⟨u, rfl⟩

section SolvabilityDefinitions

/-- A control sequence $\bar{u}$ is **open-loop optimal** for initial state $x_0$ if
$J(x_0, \bar{u}) \le J(x_0, u)$ for every admissible control $u$ (Definition 1). -/
@[expose]
def IsOpenLoopOptimal (sys : LQSystem n m N) (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) : Prop :=
  ∀ u : ℕ → m → ℝ, sys.cost x₀ ubar ≤ sys.cost x₀ u

/-- Unfolding lemma for `LQSystem.IsOpenLoopOptimal`. -/
theorem isOpenLoopOptimal_def (sys : LQSystem n m N) (x₀ : n → ℝ) (ubar : ℕ → m → ℝ) :
    sys.IsOpenLoopOptimal x₀ ubar ↔ ∀ u : ℕ → m → ℝ, sys.cost x₀ ubar ≤ sys.cost x₀ u := by rfl

/-- If $\bar{u}$ is open-loop optimal at $x_0$, then $V(x_0) = J(x_0, \bar{u})$. -/
theorem valueFn_eq_of_isOpenLoopOptimal (sys : LQSystem n m N) {x₀ : n → ℝ}
    {ubar : ℕ → m → ℝ} (hubar : sys.IsOpenLoopOptimal x₀ ubar) :
    sys.valueFn x₀ = sys.cost x₀ ubar := by
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨sys.cost x₀ ubar, by rintro _ ⟨u, rfl⟩; exact hubar u⟩ ⟨ubar, rfl⟩
  · exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨u, rfl⟩; exact hubar u)

/-- Problem (LQ) is **open-loop solvable** at $x_0$ if an open-loop optimal control exists. -/
@[expose]
def IsOpenLoopSolvableAt (sys : LQSystem n m N) (x₀ : n → ℝ) : Prop :=
  ∃ ubar : ℕ → m → ℝ, sys.IsOpenLoopOptimal x₀ ubar

/-- **Lemma 3 (1)**: If Problem (LQ) is open-loop solvable at $x_0 = 0$, then
$J(0, u) \ge 0$ for every admissible control $u$. -/
theorem zeroInit_cost_nonneg_of_openLoopSolvable (sys : LQSystem n m N)
    (hsol : sys.IsOpenLoopSolvableAt 0) (u : ℕ → m → ℝ) :
    0 ≤ sys.cost 0 u := by
  by_contra hneg
  push Not at hneg
  rcases hsol with ⟨ubar, hubar⟩
  set a := -sys.cost 0 u
  have ha : 0 < a := by linarith
  set c := (|sys.cost 0 ubar| + 1) / a + 1
  have hc1 : 1 ≤ c := by
    have : 0 ≤ (|sys.cost 0 ubar| + 1) / a := by positivity
    linarith
  have hc_le : (|sys.cost 0 ubar| + 1) / a ≤ c ^ 2 := by nlinarith
  have hle := hubar (c • u)
  rw [sys.cost_zero_smul] at hle
  have hval : c ^ 2 * sys.cost 0 u ≤ -(|sys.cost 0 ubar| + 1) := by
    have h1 : (|sys.cost 0 ubar| + 1) / a * (-a) = -(|sys.cost 0 ubar| + 1) := by field_simp
    nlinarith [show sys.cost 0 u = -a by simp [a]]
  linarith [neg_abs_le (sys.cost 0 ubar)]

/-- Problem (LQ) is **open-loop solvable** if it is open-loop solvable for every $x_0$
(Definition 1). -/
@[expose]
def IsOpenLoopSolvable (sys : LQSystem n m N) : Prop :=
  ∀ x₀ : n → ℝ, sys.IsOpenLoopSolvableAt x₀

/-- Problem (LQ) is **uniquely open-loop solvable** if at every initial state $x_0$ there exists an
open-loop optimal control, and any two open-loop optimal controls agree for all $t < N$. -/
@[expose]
def IsUniquelyOpenLoopSolvable (sys : LQSystem n m N) : Prop :=
  sys.IsOpenLoopSolvable ∧
    ∀ x₀ u₁ u₂, sys.IsOpenLoopOptimal x₀ u₁ → sys.IsOpenLoopOptimal x₀ u₂ →
      ∀ t < N, u₁ t = u₂ t

/-- Closed-loop state trajectory under linear feedback $u_t = K_t x_t + v_t$:
$x_{t+1} = (A_t + B_t K_t) x_t + B_t v_t$ with $x_0 = x_0$. -/
@[expose]
def closedLoopTraj (sys : LQSystem n m N) (K : ℕ → Matrix m n ℝ) (v : ℕ → m → ℝ)
    (x₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | t + 1 => (sys.A t + sys.B t * K t) *ᵥ sys.closedLoopTraj K v x₀ t + sys.B t *ᵥ v t

/-- At $t = 0$, `LQSystem.closedLoopTraj` equals $x_0$. -/
@[simp, grind =]
lemma closedLoopTraj_zero (sys : LQSystem n m N) (K : ℕ → Matrix m n ℝ) (v : ℕ → m → ℝ)
    (x₀ : n → ℝ) :
    sys.closedLoopTraj K v x₀ 0 = x₀ := rfl

/-- One-step recursion for `LQSystem.closedLoopTraj`. -/
@[simp, grind =]
lemma closedLoopTraj_succ (sys : LQSystem n m N) (K : ℕ → Matrix m n ℝ) (v : ℕ → m → ℝ)
    (x₀ : n → ℝ) (t : ℕ) :
    sys.closedLoopTraj K v x₀ (t + 1) =
      (sys.A t + sys.B t * K t) *ᵥ sys.closedLoopTraj K v x₀ t + sys.B t *ᵥ v t := rfl

/-- Open-loop control generated by a closed-loop pair $(K, v)$ from initial state $x_0$:
$u_t = K_t x_t + v_t$. -/
@[expose]
def closedLoopControl (sys : LQSystem n m N) (K : ℕ → Matrix m n ℝ) (v : ℕ → m → ℝ)
    (x₀ : n → ℝ) (t : ℕ) : m → ℝ :=
  K t *ᵥ sys.closedLoopTraj K v x₀ t + v t

/-- Definitional formula for `LQSystem.closedLoopControl`. -/
theorem closedLoopControl_def (sys : LQSystem n m N) (K : ℕ → Matrix m n ℝ) (v : ℕ → m → ℝ)
    (x₀ : n → ℝ) (t : ℕ) :
    sys.closedLoopControl K v x₀ t = K t *ᵥ sys.closedLoopTraj K v x₀ t + v t := rfl

/-- The open-loop state trajectory driven by `closedLoopControl K v x₀` coincides with
`closedLoopTraj K v x₀`. -/
theorem stateTraj_closedLoopControl (sys : LQSystem n m N) (K : ℕ → Matrix m n ℝ)
    (v : ℕ → m → ℝ) (x₀ : n → ℝ) (t : ℕ) :
    sys.stateTraj x₀ (sys.closedLoopControl K v x₀) t = sys.closedLoopTraj K v x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [sys.stateTraj_succ, sys.closedLoopTraj_succ, ih, closedLoopControl,
      Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_add]
    abel

/-- A closed-loop strategy $(K^*, v^*)$ is **closed-loop optimal** if for all $x_0$ and all
closed-loop pairs $(K, v)$, $J(x_0, K^* x^* + v^*) \le J(x_0, K x + v)$ (Definition 2). -/
@[expose]
def IsClosedLoopOptimal (sys : LQSystem n m N) (Kstar : ℕ → Matrix m n ℝ)
    (vstar : ℕ → m → ℝ) : Prop :=
  ∀ (x₀ : n → ℝ) (K : ℕ → Matrix m n ℝ) (v : ℕ → m → ℝ),
    sys.cost x₀ (sys.closedLoopControl Kstar vstar x₀) ≤
      sys.cost x₀ (sys.closedLoopControl K v x₀)

/-- Remark 1: $(K^*, v^*)$ is closed-loop optimal if and only if for every $x_0$, the realized
control $u^* = K^* x^* + v^*$ is open-loop optimal for $x_0$. -/
theorem isClosedLoopOptimal_iff_forall_control (sys : LQSystem n m N)
    (Kstar : ℕ → Matrix m n ℝ) (vstar : ℕ → m → ℝ) :
    sys.IsClosedLoopOptimal Kstar vstar ↔
      ∀ x₀ : n → ℝ, sys.IsOpenLoopOptimal x₀ (sys.closedLoopControl Kstar vstar x₀) := by
  refine ⟨fun h x₀ u ↦ ?_, fun h x₀ K v ↦ h x₀ (sys.closedLoopControl K v x₀)⟩
  have h0u : sys.closedLoopControl 0 u x₀ = u := by
    funext t
    simp [closedLoopControl]
  simpa only [h0u] using h x₀ 0 u

/-- Problem (LQ) is **closed-loop solvable** if there exists a closed-loop optimal strategy
$(K^*, v^*)$ (Definition 2). -/
@[expose]
def IsClosedLoopSolvable (sys : LQSystem n m N) : Prop :=
  ∃ Kstar vstar, sys.IsClosedLoopOptimal Kstar vstar

/-- Closed-loop solvability implies open-loop solvability (Remark 1). -/
theorem isOpenLoopSolvable_of_isClosedLoopSolvable (sys : LQSystem n m N)
    (hcl : sys.IsClosedLoopSolvable) : sys.IsOpenLoopSolvable := by
  rcases hcl with ⟨Kstar, vstar, hopt⟩
  intro x₀
  exact ⟨sys.closedLoopControl Kstar vstar x₀,
    (sys.isClosedLoopOptimal_iff_forall_control Kstar vstar).mp hopt x₀⟩

/-- A pair $(K, v)$ is a **weak closed-loop strategy** on $\tilde{\mathbb{N}} \subseteq \mathbb{N}$
if for every initial state $x_0$, there exists an admissible control $u$ realized in linear
feedback form $u_t = K_t x_t + v_t$ on $t \in \tilde{\mathbb{N}}$ (Definition 3). -/
@[expose]
def IsWeakClosedLoopStrategy (sys : LQSystem n m N) (Ntilde : Set ℕ)
    (K : ℕ → Matrix m n ℝ) (v : ℕ → m → ℝ) : Prop :=
  ∀ x₀ : n → ℝ, ∃ u : ℕ → m → ℝ,
    ∀ t ∈ Ntilde, u t = K t *ᵥ sys.stateTraj x₀ u t + v t

/-- $(K^*, v^*)$ is a **weak closed-loop optimal solution** on $\tilde{\mathbb{N}}$ if it is a weak
closed-loop strategy on $\tilde{\mathbb{N}}$ and for every $x_0$ realizes a control $u^*$
achieving $J(x_0, u^*) \le J(x_0, u)$ over all weak closed-loop controls $u$ (Definition 3). -/
@[expose]
def IsWeakClosedLoopOptimal (sys : LQSystem n m N) (Ntilde : Set ℕ)
    (Kstar : ℕ → Matrix m n ℝ) (vstar : ℕ → m → ℝ) : Prop :=
  ∀ x₀ : n → ℝ, ∃ ustar : ℕ → m → ℝ,
    (∀ t ∈ Ntilde, ustar t = Kstar t *ᵥ sys.stateTraj x₀ ustar t + vstar t) ∧
    ∀ (K : ℕ → Matrix m n ℝ) (v : ℕ → m → ℝ) (u : ℕ → m → ℝ),
      (∀ t ∈ Ntilde, u t = K t *ᵥ sys.stateTraj x₀ u t + v t) →
      sys.cost x₀ ustar ≤ sys.cost x₀ u

/-- Remark 2: $(K^*, v^*)$ is weak closed-loop optimal on $\tilde{\mathbb{N}}$ if and only if for
every $x_0$ it realizes a control $u^*$ on $\tilde{\mathbb{N}}$ that is open-loop optimal. -/
theorem isWeakClosedLoopOptimal_iff_forall_control (sys : LQSystem n m N) (Ntilde : Set ℕ)
    (Kstar : ℕ → Matrix m n ℝ) (vstar : ℕ → m → ℝ) :
    sys.IsWeakClosedLoopOptimal Ntilde Kstar vstar ↔
      ∀ x₀ : n → ℝ, ∃ ustar : ℕ → m → ℝ,
        (∀ t ∈ Ntilde, ustar t = Kstar t *ᵥ sys.stateTraj x₀ ustar t + vstar t) ∧
        sys.IsOpenLoopOptimal x₀ ustar := by
  refine ⟨fun h x₀ ↦ ?_, fun h x₀ ↦ ?_⟩
  · rcases h x₀ with ⟨ustar, hfb, hmin⟩
    refine ⟨ustar, hfb, fun u ↦ hmin 0 u u fun t _ ↦ by simp⟩
  · rcases h x₀ with ⟨ustar, hfb, hmin⟩
    exact ⟨ustar, hfb, fun _ _ u _ ↦ hmin u⟩

/-- Problem (LQ) is **weakly closed-loop solvable** on $\tilde{\mathbb{N}}$ if there exists a weak
closed-loop optimal strategy $(K^*, v^*)$ on $\tilde{\mathbb{N}}$ (Definition 3). -/
@[expose]
def IsWeakClosedLoopSolvable (sys : LQSystem n m N) (Ntilde : Set ℕ) : Prop :=
  ∃ Kstar vstar, sys.IsWeakClosedLoopOptimal Ntilde Kstar vstar

end SolvabilityDefinitions

end LQSystem

end SystemAndTrajectories

end Papers.arxiv_2502_11415
