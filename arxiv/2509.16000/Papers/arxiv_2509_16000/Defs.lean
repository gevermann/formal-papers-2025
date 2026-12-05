module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chi Xu, Zhenhua Wang, Nacim Meslem,
Tarek Raïssi, and Yacine Chitour, "Interval Estimation for Bounded Jacobian Nonlinear Systems by
Zonotope Analysis", arXiv:2509.16000, https://arxiv.org/abs/2509.16000. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2509.16000/README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.Geometry.Convex.ConstrainedZonotope
public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.NumericalAnalysis.IntervalArithmetic.IntervalMatrix.Basic
public import PaperLib.Optimization.Conic.SProcedure
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Shared Definitions for Interval Estimation of Bounded-Jacobian Nonlinear Systems

Core types, operators, and specification predicates for Chi Xu, Zhenhua Wang, Nacim Meslem,
Tarek Raïssi, and Yacine Chitour, *Interval Estimation for Bounded Jacobian Nonlinear Systems by
Zonotope Analysis* (`arXiv:2509.16000`), built on `EuclideanSpace ℝ n`,
`Convex.CenteredZonotope`, `Convex.unitBox`, `NumericalAnalysis.IntervalMatrix`, and
`Matrix.PosDef`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2509_16000

/-- Left multiplication by `M : Matrix n m ℝ` on `EuclideanSpace`. -/
def mulVecEuclidean {n m : Type*} [Fintype m] (M : Matrix n m ℝ) :
    EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ n where
  toFun ξ := WithLp.toLp 2 (M *ᵥ ξ.ofLp)
  map_add' _ _ := by ext i; simp [Matrix.mulVec_add]
  map_smul' _ _ := by ext i; simp [Matrix.mulVec_smul]

/-- A real square matrix `A` is negative definite (`A ≺ 0`) when `-A` is positive definite. -/
def NegDef {n : Type*} (A : Matrix n n ℝ) : Prop := (-A).PosDef

/-- Dilated block matrix `[-N, (U Q)ᵀ; U Q, M - U - Uᵀ]` from Lemma 1 (`\label{lem1}`). -/
def deOliveiraBlock {m n : Type*} [Fintype m] (M : Matrix m m ℝ) (N : Matrix n n ℝ)
    (Q : Matrix m n ℝ) (U : Matrix m m ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks (-N) (U * Q)ᵀ (U * Q) (M - U - Uᵀ)

/-- Jacobian matrix `(∂f/∂x)(x)` of `f : EuclideanSpace ℝ n → EuclideanSpace ℝ n`. -/
noncomputable def jacobianMatrix {n : Type*} [DecidableEq n]
    (f : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (x : EuclideanSpace ℝ n) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ f x (EuclideanSpace.single j 1)).ofLp i

/-- Symmetric `6 × 6` observer synthesis block matrix (`\label{eq20}`). -/
def observerLMI1 {n_x n_y n_w n_v : Type*} [Fintype n_x] [Fintype n_y]
    [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    (A : Matrix n_x n_x ℝ) (C : Matrix n_y n_x ℝ) (D₁ : Matrix n_x n_w ℝ)
    (D₂ : Matrix n_y n_v ℝ) (lam a b γ : ℝ) (P : Matrix n_x n_x ℝ) (W : Matrix n_x n_y ℝ)
    (U J : Matrix n_x n_x ℝ) : Matrix (((n_x ⊕ n_x) ⊕ (n_w ⊕ n_v)) ⊕ (n_x ⊕ n_x))
      (((n_x ⊕ n_x) ⊕ (n_w ⊕ n_v)) ⊕ (n_x ⊕ n_x)) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (Matrix.fromBlocks (lam • P - P + a • (J + Jᵀ)) (-(a • 1)) (-(a • 1))
      (-(b • 1))) 0 0 (Matrix.fromBlocks (-(γ • 1)) 0 0 (-(γ • 1))))
    (Matrix.fromBlocks (Matrix.fromCols (P * A - W * C) P)
      (Matrix.fromCols (P * D₁) (-(W * D₂))) (Matrix.fromCols (U * J) 0) 0)ᵀ
    (Matrix.fromBlocks (Matrix.fromCols (P * A - W * C) P)
      (Matrix.fromCols (P * D₁) (-(W * D₂))) (Matrix.fromCols (U * J) 0) 0)
    (Matrix.fromBlocks (-P) 0 0 (b • 1 - U - Uᵀ))

/-- Symmetric `4 × 4` peak-to-peak performance block matrix (`\label{eq21}`). -/
def observerLMI2 {n_x : Type*} (n_w n_v : Type*)
    [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    (lam γ μ_w μ_v : ℝ) (P : Matrix n_x n_x ℝ) :
    Matrix ((n_x ⊕ (n_w ⊕ n_v)) ⊕ n_x) ((n_x ⊕ (n_w ⊕ n_v)) ⊕ n_x) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (lam • P) 0 0 (Matrix.fromBlocks ((μ_w - γ) • 1) 0 0 ((μ_v - γ) • 1)))
    (Matrix.fromCols (1 : Matrix n_x n_x ℝ) 0)ᵀ
    (Matrix.fromCols (1 : Matrix n_x n_x ℝ) 0) ((μ_w + μ_v) • 1)

/-- Vertex matrix of an interval matrix indexed by `v : m → n → Bool`. -/
def intervalVertex {m n : Type*} (IM : NumericalAnalysis.IntervalMatrix m n)
    (v : m → n → Bool) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ if v i j then IM.hi i j else IM.lo i j

/-- Coordinatewise lower bound `p(i) - ‖M(i, :)‖₁` of a centered zonotope (`\label{eq6}`). -/
noncomputable def zonotopeLowerBound {n m : Type*} [Fintype m]
    (Z : Convex.CenteredZonotope n m) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (fun i ↦ Z.center.ofLp i - Z.gen.rowL1Norm i)

/-- Coordinatewise upper bound `p(i) + ‖M(i, :)‖₁` of a centered zonotope (`\label{eq6}`). -/
noncomputable def zonotopeUpperBound {n m : Type*} [Fintype m]
    (Z : Convex.CenteredZonotope n m) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (fun i ↦ Z.center.ofLp i + Z.gen.rowL1Norm i)

/-- Discrete-time nonlinear plant `x_{k+1} = A x_k + B u_k + f(x_k) + D₁ w_k`,
`y_k = C x_k + D₂ v_k` (`\label{eq11}`). -/
@[ext] structure NonlinearPlant (n_x n_y n_u n_w n_v : Type*) where
  /-- State transition matrix `A`. -/
  A : Matrix n_x n_x ℝ
  /-- Control input matrix `B`. -/
  B : Matrix n_x n_u ℝ
  /-- Measurement output matrix `C`. -/
  C : Matrix n_y n_x ℝ
  /-- Process disturbance matrix `D₁`. -/
  D₁ : Matrix n_x n_w ℝ
  /-- Measurement noise matrix `D₂`. -/
  D₂ : Matrix n_y n_v ℝ
  /-- Nonlinear drift `f`. -/
  f : EuclideanSpace ℝ n_x → EuclideanSpace ℝ n_x

/-- Trajectory `(x, y, u, w, v)` satisfying the plant equations at every step `k : ℕ`. -/
@[ext] structure PlantTrajectory {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w] [Fintype n_v]
    (sys : NonlinearPlant n_x n_y n_u n_w n_v) where
  /-- State trajectory `x_k`. -/
  x : ℕ → EuclideanSpace ℝ n_x
  /-- Measurement output `y_k`. -/
  y : ℕ → EuclideanSpace ℝ n_y
  /-- Control input `u_k`. -/
  u : ℕ → EuclideanSpace ℝ n_u
  /-- Process disturbance `w_k`. -/
  w : ℕ → EuclideanSpace ℝ n_w
  /-- Measurement noise `v_k`. -/
  v : ℕ → EuclideanSpace ℝ n_v
  /-- Discrete-time state step (`\label{eq11}`). -/
  state_step : ∀ k : ℕ, x (k + 1) =
    mulVecEuclidean sys.A (x k) + mulVecEuclidean sys.B (u k) +
      sys.f (x k) + mulVecEuclidean sys.D₁ (w k)
  /-- Discrete-time measurement equation (`\label{eq11}`). -/
  output_eq : ∀ k : ℕ, y k = mulVecEuclidean sys.C (x k) + mulVecEuclidean sys.D₂ (v k)

/-- Assumption 1: `f` is differentiable on `X` with Jacobian inside `J_int`. -/
def HasBoundedJacobianOn {n_x : Type*} [DecidableEq n_x]
    (f : EuclideanSpace ℝ n_x → EuclideanSpace ℝ n_x)
    (X : Set (EuclideanSpace ℝ n_x)) (J_int : NumericalAnalysis.IntervalMatrix n_x n_x) : Prop :=
  (∀ x ∈ X, DifferentiableAt ℝ f x) ∧ ∀ x ∈ X, J_int.mem (jacobianMatrix f x)

/-- Assumption 2: unknown-but-bounded `w_k`, `v_k`, and `x₀` (`\label{eq15}`). -/
def HasBoundedSignals {n_x n_w n_v : Type*}
    (w : ℕ → EuclideanSpace ℝ n_w) (v : ℕ → EuclideanSpace ℝ n_v)
    (x₀ p₀ x0_bar : EuclideanSpace ℝ n_x)
    (w_bar : EuclideanSpace ℝ n_w) (v_bar : EuclideanSpace ℝ n_v) : Prop :=
  (∀ k : ℕ, |w k| ≤ w_bar ∧ |v k| ≤ v_bar) ∧
    |x₀ - p₀| ≤ x0_bar

/-- Luenberger-like nonlinear observer parameters `(L, x̂₀)` (`\label{eq17}`). -/
@[ext] structure ObserverDesign (n_x n_y : Type*) where
  /-- Observer gain matrix `L`. -/
  L : Matrix n_x n_y ℝ
  /-- Initial state estimate `x̂₀`. -/
  xHat0 : EuclideanSpace ℝ n_x

/-- Recursive observer state `x̂_k` (`\label{eq17}`). -/
def observerState {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [Fintype n_u] [Fintype n_w] [Fintype n_v]
    (sys : NonlinearPlant n_x n_y n_u n_w n_v) (obs : ObserverDesign n_x n_y)
    (traj : PlantTrajectory sys) : ℕ → EuclideanSpace ℝ n_x
  | 0 => obs.xHat0
  | k + 1 =>
    let xh := observerState sys obs traj k
    mulVecEuclidean sys.A xh + mulVecEuclidean sys.B (traj.u k) + sys.f xh +
      mulVecEuclidean obs.L (traj.y k - mulVecEuclidean sys.C xh)

@[simp, grind =] theorem observerState_zero {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [Fintype n_u] [Fintype n_w] [Fintype n_v]
    (sys : NonlinearPlant n_x n_y n_u n_w n_v) (obs : ObserverDesign n_x n_y)
    (traj : PlantTrajectory sys) : observerState sys obs traj 0 = obs.xHat0 := rfl

@[simp, grind =] theorem observerState_succ {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [Fintype n_u] [Fintype n_w] [Fintype n_v]
    (sys : NonlinearPlant n_x n_y n_u n_w n_v) (obs : ObserverDesign n_x n_y)
    (traj : PlantTrajectory sys) (k : ℕ) :
    observerState sys obs traj (k + 1) =
      mulVecEuclidean sys.A (observerState sys obs traj k) +
        mulVecEuclidean sys.B (traj.u k) + sys.f (observerState sys obs traj k) +
        mulVecEuclidean obs.L
          (traj.y k - mulVecEuclidean sys.C (observerState sys obs traj k)) := rfl

/-- State estimation error `e_k = x_k - x̂_k` (`\label{eq18}`). -/
def estimationError {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [Fintype n_u] [Fintype n_w] [Fintype n_v]
    (sys : NonlinearPlant n_x n_y n_u n_w n_v) (obs : ObserverDesign n_x n_y)
    (traj : PlantTrajectory sys) (k : ℕ) : EuclideanSpace ℝ n_x :=
  traj.x k - observerState sys obs traj k

/-- Theorem 1 observer synthesis LMI feasibility conditions (`\label{eq20}`, `\label{eq21}`). -/
def ObserverFeasibleLMI {n_x n_y n_u n_w n_v : Type*}
    [Fintype n_x] [Fintype n_y] [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    (sys : NonlinearPlant n_x n_y n_u n_w n_v) (J_int : NumericalAnalysis.IntervalMatrix n_x n_x)
    (lam a b γ μ_w μ_v : ℝ) (P : Matrix n_x n_x ℝ)
    (W : Matrix n_x n_y ℝ) (U : Matrix n_x n_x ℝ) : Prop :=
  0 < lam ∧ lam < 1 ∧ 0 < a ∧ 0 < b ∧ 0 < γ ∧ 0 < μ_w ∧ 0 < μ_v ∧ P.PosDef ∧
    (∀ J : Matrix n_x n_x ℝ, J_int.mem J →
      NegDef (observerLMI1 sys.A sys.C sys.D₁ sys.D₂ lam a b γ P W U J)) ∧
    (observerLMI2 n_w n_v lam γ μ_w μ_v P).PosDef

/-- Quadratic Lyapunov candidate `V(e) = eᵀ P e`. -/
def lyapunovVal {n_x : Type*} [Fintype n_x] (P : Matrix n_x n_x ℝ)
    (e : EuclideanSpace ℝ n_x) : ℝ :=
  e.ofLp ⬝ᵥ (P *ᵥ e.ofLp)

/-- Peak-to-peak error envelope `φ_k` (`\label{eq23}`). -/
noncomputable def peakErrorRadius {n_x n_w n_v : Type*}
    [Fintype n_x] [Fintype n_w] [Fintype n_v]
    (lam μ_w μ_v : ℝ) (P : Matrix n_x n_x ℝ)
    (e₀ : EuclideanSpace ℝ n_x) (w_bar : EuclideanSpace ℝ n_w) (v_bar : EuclideanSpace ℝ n_v)
    (k : ℕ) : ℝ :=
  Real.sqrt ((μ_w + μ_v) * (lam * (1 - lam) ^ k * lyapunovVal P e₀ +
    μ_w * ‖w_bar‖ ^ 2 + μ_v * ‖v_bar‖ ^ 2))

/-- Offline peak-to-peak lower state bound `x̂_k - φ_k 1` (`\label{eq43}`). -/
noncomputable def offlineLowerBound {n_x : Type*} (xHat : EuclideanSpace ℝ n_x)
    (φ : ℝ) : EuclideanSpace ℝ n_x :=
  WithLp.toLp 2 (fun i : n_x ↦ xHat.ofLp i - φ)

/-- Offline peak-to-peak upper state bound `x̂_k + φ_k 1` (`\label{eq43}`). -/
noncomputable def offlineUpperBound {n_x : Type*} (xHat : EuclideanSpace ℝ n_x)
    (φ : ℝ) : EuclideanSpace ℝ n_x :=
  WithLp.toLp 2 (fun i : n_x ↦ xHat.ofLp i + φ)

/-- Comprehensive lower state bound `max(x̲_k^p, x̲_k^z)` (`\label{eq57}`). -/
noncomputable def comprehensiveLowerBound {n_x : Type*}
    (xLo_p xLo_z : EuclideanSpace ℝ n_x) : EuclideanSpace ℝ n_x :=
  WithLp.toLp 2 (fun i : n_x ↦ max (xLo_p.ofLp i) (xLo_z.ofLp i))

/-- Comprehensive upper state bound `min(x̅_k^p, x̅_k^z)` (`\label{eq57}`). -/
noncomputable def comprehensiveUpperBound {n_x : Type*}
    (xHi_p xHi_z : EuclideanSpace ℝ n_x) : EuclideanSpace ℝ n_x :=
  WithLp.toLp 2 (fun i : n_x ↦ min (xHi_p.ofLp i) (xHi_z.ofLp i))

end Papers.arxiv_2509_16000
