module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Geadah, Juncal Arbelaiz, Harrison
   Ritz, Nathaniel D. Daw, Jonathan D. Cohen, Jonathan W. Pillow, "Inferring System and Optimal
   Control Parameters of Closed-Loop Systems from Partial Observations", arXiv:2502.15014,
   https://arxiv.org/abs/2502.15014. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Core Definitions for Closed-Loop LQR Identifiability and LG-SSM Models

This module formalizes the foundational definitions of Geadah et al. (`arXiv:2502.15014`):
- **Definition 1** (`IsUnidentifiable`, `IsIdentifiable`): statistical (non-)identifiability
  of a parameterized family of distributions (Lehmann–Casella, Def. 5.2; `CDC24.tex:199-201`).
- **Section 2.1** (`lqrClosedLoop`, `finiteHorizonRiccati`, `finiteHorizonGain`,
  `finiteHorizonClosedLoop`, `sylvesterMap`, `InfHorizonLQRParams`): infinite- and
  finite-horizon discrete-time LQR closed-loop dynamics and Riccati recursion built on
  canonical `PaperLib.Optimization.Control` carriers (`Matrix.lqrGain`, `Matrix.riccatiStep`,
  `Matrix.riccatiIter`, `Matrix.IsStabilizingDARE`, `Matrix.IsControllable`, `Matrix.IsObservable`,
  `Matrix.IsStabilizable`).
- **Definition 2** (`LGSSMParams`, `lgssmJointDensityReal`, `lgssmMarginalDensityReal`,
  `lgssmDatasetLikelihood`, `lqrJointDensityReal`, `lqrMarginalDensityReal`,
  `lqrDatasetLikelihood`): linear Gaussian state-space models (LG-SSM) and closed-loop LQR
  observation likelihoods built on canonical `TauCeti.Probability.multivariateGaussianPDFReal`
  (`CDC24.tex:266-285, 666-672`).
- Standing-hypothesis non-vacuity (`exists_standing_lqr_system_fin_two`) demonstrating that all
  Section 2.1 standing assumptions hold jointly on a genuine nontrivial `2 × 2` system.
-/

public section

namespace Papers.arxiv_2502_15014

open Matrix MeasureTheory
open scoped Matrix BigOperators

/-! ### Definition 1: Statistical Identifiability (`CDC24.tex:199-201`) -/

/-- A parameter `θ` is *unidentifiable* under the statistical model `p : Θ → α` if there exist
two distinct parameters `θ₁ ≠ θ₂` yielding the same distribution `p θ₁ = p θ₂`
(Definition 1, `CDC24.tex:199-201`, citing Lehmann–Casella Def. 5.2). -/
def IsUnidentifiable {Θ α : Type*} (p : Θ → α) : Prop :=
  ∃ θ₁ θ₂ : Θ, θ₁ ≠ θ₂ ∧ p θ₁ = p θ₂

lemma isUnidentifiable_def {Θ α : Type*} (p : Θ → α) :
    IsUnidentifiable p = ∃ θ₁ θ₂ : Θ, θ₁ ≠ θ₂ ∧ p θ₁ = p θ₂ := by rfl

@[simp]
lemma isUnidentifiable_iff {Θ α : Type*} {p : Θ → α} :
    IsUnidentifiable p ↔ ∃ θ₁ θ₂ : Θ, θ₁ ≠ θ₂ ∧ p θ₁ = p θ₂ := by rfl

/-- A statistical model `p : Θ → α` is *identifiable* when distinct parameters induce distinct
distributions (`Function.Injective p`). -/
def IsIdentifiable {Θ α : Type*} (p : Θ → α) : Prop :=
  Function.Injective p

lemma isIdentifiable_def {Θ α : Type*} (p : Θ → α) :
    IsIdentifiable p = Function.Injective p := by rfl

@[simp]
lemma isIdentifiable_iff {Θ α : Type*} {p : Θ → α} :
    IsIdentifiable p ↔ Function.Injective p := by rfl

/-- A statistical model is identifiable if and only if it is not unidentifiable. -/
theorem isIdentifiable_iff_not_isUnidentifiable {Θ α : Type*} {p : Θ → α} :
    IsIdentifiable p ↔ ¬ IsUnidentifiable p := by
  simp only [isIdentifiable_iff, isUnidentifiable_iff, Function.Injective, not_exists, not_and]
  constructor
  · intro hinj θ₁ θ₂ hne heq
    exact hne (hinj heq)
  · intro h θ₁ θ₂ heq
    by_contra hne
    exact h θ₁ θ₂ hne heq

/-! ### Section 2.1: LQR Closed-Loop Dynamics, Riccati Recursion, and Sylvester Operator -/

section LQRDefs

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- The LQR closed-loop dynamics matrix `F = A - B K` with optimal feedback gain
`K = Matrix.lqrGain A B R P = (R + Bᵀ P B)⁻¹ Bᵀ P A` (`CDC24.tex:241, 254`). -/
noncomputable def lqrClosedLoop (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  A - B * Matrix.lqrGain A B R P

lemma lqrClosedLoop_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    lqrClosedLoop A B R P = A - B * Matrix.lqrGain A B R P := by rfl

@[simp]
lemma lqrClosedLoop_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (i j : n) :
    lqrClosedLoop A B R P i j = (A - B * Matrix.lqrGain A B R P) i j := by rfl

/-- Backward finite-horizon Riccati recursion `P_t` for `t ∈ {0, ..., T}` with terminal
condition `P_T = Q_T` (`CDC24.tex:236-239`), defined via canonical `Matrix.riccatiIter`. -/
noncomputable def finiteHorizonRiccati (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Q_T : Matrix n n ℝ) (T t : ℕ) : Matrix n n ℝ :=
  Matrix.riccatiIter A B Q R Q_T (T - t)

lemma finiteHorizonRiccati_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Q_T : Matrix n n ℝ) (T t : ℕ) :
    finiteHorizonRiccati A B Q R Q_T T t = Matrix.riccatiIter A B Q R Q_T (T - t) := by rfl

@[simp]
lemma finiteHorizonRiccati_terminal (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Q_T : Matrix n n ℝ) (T : ℕ) :
    finiteHorizonRiccati A B Q R Q_T T T = Q_T := by
  simp [finiteHorizonRiccati_def]

lemma finiteHorizonRiccati_step (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Q_T : Matrix n n ℝ) {T t : ℕ} (ht : t < T) :
    finiteHorizonRiccati A B Q R Q_T T t =
      Matrix.riccatiStep A B Q R (finiteHorizonRiccati A B Q R Q_T T (t + 1)) := by
  have hsub : T - t = (T - (t + 1)) + 1 := by omega
  rw [finiteHorizonRiccati_def, finiteHorizonRiccati_def, hsub, Matrix.riccatiIter_succ]

/-- Finite-horizon optimal feedback gain `K_t` at step `t` (`CDC24.tex:232-233`). -/
noncomputable def finiteHorizonGain (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Q_T : Matrix n n ℝ) (T t : ℕ) : Matrix m n ℝ :=
  Matrix.lqrGain A B R (finiteHorizonRiccati A B Q R Q_T T (t + 1))

lemma finiteHorizonGain_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Q_T : Matrix n n ℝ) (T t : ℕ) :
    finiteHorizonGain A B Q R Q_T T t =
      Matrix.lqrGain A B R (finiteHorizonRiccati A B Q R Q_T T (t + 1)) := by rfl

/-- Finite-horizon closed-loop dynamics matrix `F_t = A - B K_t` (`CDC24.tex:241`). -/
noncomputable def finiteHorizonClosedLoop (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Q_T : Matrix n n ℝ) (T t : ℕ) : Matrix n n ℝ :=
  lqrClosedLoop A B R (finiteHorizonRiccati A B Q R Q_T T (t + 1))

lemma finiteHorizonClosedLoop_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Q_T : Matrix n n ℝ) (T t : ℕ) :
    finiteHorizonClosedLoop A B Q R Q_T T t =
      lqrClosedLoop A B R (finiteHorizonRiccati A B Q R Q_T T (t + 1)) := by rfl

/-- The linear Sylvester operator `P ↦ P - Aᵀ P F` appearing in Propositions 1 and 2
(`CDC24.tex:412, 440`). -/
def sylvesterMap (A F : Matrix n n ℝ) : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ where
  toFun P := P - Aᵀ * P * F
  map_add' P₁ P₂ := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c P := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub]

lemma sylvesterMap_def (A F : Matrix n n ℝ) :
    ⇑(sylvesterMap A F) = fun P ↦ P - Aᵀ * P * F := by rfl

@[simp]
lemma sylvesterMap_apply (A F P : Matrix n n ℝ) :
    sylvesterMap A F P = P - Aᵀ * P * F := by rfl

end LQRDefs

/-! ### Parameter Structures for Infinite-Horizon LQR and LG-SSM (`CDC24.tex:275, 666-672`) -/

/-- Complete parameter tuple `θ = (A, B, Q, R, C, W₀, W, V, P)` for an infinite-horizon
stochastic LQR system with partial linear Gaussian observations, encoding the Section 2.1
standing assumptions (`CDC24.tex:208-275`). -/
structure InfHorizonLQRParams (n m d : Type*) [Fintype n] [Fintype m] [Fintype d]
    [DecidableEq n] [DecidableEq m] [DecidableEq d] where
  /-- Open-loop state transition matrix `A ∈ ℝ^{n × n}`. -/
  A : Matrix n n ℝ
  /-- Control input matrix `B ∈ ℝ^{n × m}`. -/
  B : Matrix n m ℝ
  /-- State cost matrix `Q ∈ ℝ^{n × n}`. -/
  Q : Matrix n n ℝ
  /-- Control cost matrix `R ∈ ℝ^{m × m}`. -/
  R : Matrix m m ℝ
  /-- Observation matrix `C ∈ ℝ^{d × n}`. -/
  C : Matrix d n ℝ
  /-- Initial state noise covariance `W₀ ∈ ℝ^{n × n}`. -/
  W₀ : Matrix n n ℝ
  /-- Process noise covariance `W ∈ ℝ^{n × n}`. -/
  W : Matrix n n ℝ
  /-- Observation noise covariance `V ∈ ℝ^{d × d}`. -/
  V : Matrix d d ℝ
  /-- Stabilizing DARE solution `P_{ss} ∈ ℝ^{n × n}`. -/
  P : Matrix n n ℝ
  /-- `Q` is symmetric positive semidefinite. -/
  hQ : Q.PosSemidef
  /-- `R` is symmetric positive definite. -/
  hR : R.PosDef
  /-- `(A, B)` is controllable (hence stabilizable). -/
  hCtrl : Matrix.IsControllable A B
  /-- `(A, C)` is observable. -/
  hObs : Matrix.IsObservable A C
  /-- `W₀` is symmetric positive definite. -/
  hW₀ : W₀.PosDef
  /-- `W` is symmetric positive definite. -/
  hW : W.PosDef
  /-- `V` is symmetric positive definite. -/
  hV : V.PosDef
  /-- `P` is a stabilizing solution to the discrete algebraic Riccati equation. -/
  hP : Matrix.IsStabilizingDARE A B Q R P

/-- Closed-loop dynamics map `ℱ(θ) = F_{ss} = A - B K_{ss}` (`CDC24.tex:254, 275`). -/
noncomputable def InfHorizonLQRParams.closedLoop {n m d : Type*} [Fintype n] [Fintype m]
    [Fintype d] [DecidableEq n] [DecidableEq m] [DecidableEq d]
    (θ : InfHorizonLQRParams n m d) : Matrix n n ℝ :=
  lqrClosedLoop θ.A θ.B θ.R θ.P

lemma InfHorizonLQRParams.closedLoop_def {n m d : Type*} [Fintype n] [Fintype m]
    [Fintype d] [DecidableEq n] [DecidableEq m] [DecidableEq d]
    (θ : InfHorizonLQRParams n m d) :
    θ.closedLoop = lqrClosedLoop θ.A θ.B θ.R θ.P := by rfl

/-- Parameters `φ = (F, C, W₀, W, V)` of a linear Gaussian state-space model (LG-SSM)
with positive definite noise covariances (Definition 2, `CDC24.tex:666-672`). -/
structure LGSSMParams (n d : Type*) [Fintype n] [Fintype d]
    [DecidableEq n] [DecidableEq d] where
  /-- Latent transition matrix `F ∈ ℝ^{n × n}`. -/
  F : Matrix n n ℝ
  /-- Observation matrix `C ∈ ℝ^{d × n}`. -/
  C : Matrix d n ℝ
  /-- Initial state covariance `W₀ ∈ ℝ^{n × n}`. -/
  W₀ : Matrix n n ℝ
  /-- Latent transition noise covariance `W ∈ ℝ^{n × n}`. -/
  W : Matrix n n ℝ
  /-- Observation noise covariance `V ∈ ℝ^{d × d}`. -/
  V : Matrix d d ℝ
  /-- `W₀` is positive definite. -/
  hW₀ : W₀.PosDef
  /-- `W` is positive definite. -/
  hW : W.PosDef
  /-- `V` is positive definite. -/
  hV : V.PosDef

/-- Embedding `θ ↦ {θ_o, ℱ(θ_s), θ_n}` mapping an infinite-horizon LQR parameter tuple
to its induced closed-loop LG-SSM parameter tuple (`CDC24.tex:275, 681, 705`). -/
noncomputable def InfHorizonLQRParams.toLGSSM {n m d : Type*} [Fintype n] [Fintype m]
    [Fintype d] [DecidableEq n] [DecidableEq m] [DecidableEq d]
    (θ : InfHorizonLQRParams n m d) : LGSSMParams n d where
  F := θ.closedLoop
  C := θ.C
  W₀ := θ.W₀
  W := θ.W
  V := θ.V
  hW₀ := θ.hW₀
  hW := θ.hW
  hV := θ.hV

@[simp]
lemma InfHorizonLQRParams.toLGSSM_F {n m d : Type*} [Fintype n] [Fintype m]
    [Fintype d] [DecidableEq n] [DecidableEq m] [DecidableEq d]
    (θ : InfHorizonLQRParams n m d) : θ.toLGSSM.F = θ.closedLoop := by rfl

@[simp]
lemma InfHorizonLQRParams.toLGSSM_C {n m d : Type*} [Fintype n] [Fintype m]
    [Fintype d] [DecidableEq n] [DecidableEq m] [DecidableEq d]
    (θ : InfHorizonLQRParams n m d) : θ.toLGSSM.C = θ.C := by rfl

@[simp]
lemma InfHorizonLQRParams.toLGSSM_W₀ {n m d : Type*} [Fintype n] [Fintype m]
    [Fintype d] [DecidableEq n] [DecidableEq m] [DecidableEq d]
    (θ : InfHorizonLQRParams n m d) : θ.toLGSSM.W₀ = θ.W₀ := by rfl

@[simp]
lemma InfHorizonLQRParams.toLGSSM_W {n m d : Type*} [Fintype n] [Fintype m]
    [Fintype d] [DecidableEq n] [DecidableEq m] [DecidableEq d]
    (θ : InfHorizonLQRParams n m d) : θ.toLGSSM.W = θ.W := by rfl

@[simp]
lemma InfHorizonLQRParams.toLGSSM_V {n m d : Type*} [Fintype n] [Fintype m]
    [Fintype d] [DecidableEq n] [DecidableEq m] [DecidableEq d]
    (θ : InfHorizonLQRParams n m d) : θ.toLGSSM.V = θ.V := by rfl

/-! ### Definition 2: LG-SSM and Closed-Loop LQR Densities (`CDC24.tex:283-286, 666-672`) -/

section Densities

variable {n m d : Type*} [Fintype n] [Fintype m] [Fintype d]
  [DecidableEq n] [DecidableEq m] [DecidableEq d]

/-- Latent-state trajectory density `q_φ(x_{0:T})` of an LG-SSM:
`𝒩(x₀; 0, W₀) · ∏_{t=0}^{T-1} 𝒩(x_{t+1}; F x_t, W)` (Definition 2, `CDC24.tex:669, 695`). -/
noncomputable def lgssmLatentDensityReal (φ : LGSSMParams n d) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ n) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal 0 φ.W₀ (x 0) *
    ∏ t : Fin T,
      TauCeti.Probability.multivariateGaussianPDFReal
        (φ.F.toEuclideanLin (x t.castSucc)) φ.W (x t.succ)

lemma lgssmLatentDensityReal_def (φ : LGSSMParams n d) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ n) :
    lgssmLatentDensityReal φ T x =
      TauCeti.Probability.multivariateGaussianPDFReal 0 φ.W₀ (x 0) *
        ∏ t : Fin T,
          TauCeti.Probability.multivariateGaussianPDFReal
            (φ.F.toEuclideanLin (x t.castSucc)) φ.W (x t.succ) := by rfl

/-- Conditional observation density `q_φ(y_{0:T} | x_{0:T}) = ∏_{t=0}^T 𝒩(y_t; C x_t, V)`
(Definition 2, `CDC24.tex:670`). -/
noncomputable def lgssmObsCondDensityReal (φ : LGSSMParams n d) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ n)
    (y : Fin (T + 1) → EuclideanSpace ℝ d) : ℝ :=
  ∏ t : Fin (T + 1),
    TauCeti.Probability.multivariateGaussianPDFReal (φ.C.toEuclideanLin (x t)) φ.V (y t)

lemma lgssmObsCondDensityReal_def (φ : LGSSMParams n d) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ n)
    (y : Fin (T + 1) → EuclideanSpace ℝ d) :
    lgssmObsCondDensityReal φ T x y =
      ∏ t : Fin (T + 1),
        TauCeti.Probability.multivariateGaussianPDFReal
          (φ.C.toEuclideanLin (x t)) φ.V (y t) := by rfl

/-- Joint density `q_φ(x_{0:T}, y_{0:T}) = q_φ(y_{0:T} | x_{0:T}) · q_φ(x_{0:T})` of an LG-SSM
(Definition 2, `CDC24.tex:667-671`). -/
noncomputable def lgssmJointDensityReal (φ : LGSSMParams n d) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ n)
    (y : Fin (T + 1) → EuclideanSpace ℝ d) : ℝ :=
  lgssmObsCondDensityReal φ T x y * lgssmLatentDensityReal φ T x

lemma lgssmJointDensityReal_def (φ : LGSSMParams n d) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ n)
    (y : Fin (T + 1) → EuclideanSpace ℝ d) :
    lgssmJointDensityReal φ T x y =
      lgssmObsCondDensityReal φ T x y * lgssmLatentDensityReal φ T x := by rfl

/-- Marginal observation density `q_φ(y_{0:T}) = ∫ q_φ(x_{0:T}, y_{0:T}) dx_{0:T}` of an LG-SSM
(`CDC24.tex:344, 700-704`). -/
noncomputable def lgssmMarginalDensityReal (φ : LGSSMParams n d) (T : ℕ)
    (y : Fin (T + 1) → EuclideanSpace ℝ d) : ℝ :=
  ∫ x : Fin (T + 1) → EuclideanSpace ℝ n, lgssmJointDensityReal φ T x y

lemma lgssmMarginalDensityReal_def (φ : LGSSMParams n d) (T : ℕ)
    (y : Fin (T + 1) → EuclideanSpace ℝ d) :
    lgssmMarginalDensityReal φ T y =
      ∫ x : Fin (T + 1) → EuclideanSpace ℝ n, lgssmJointDensityReal φ T x y := by rfl

/-- Dataset marginal likelihood `q_φ(𝐲) = ∏_{i=1}^N q_φ(y^{(i)}_{0:T})` for `N` i.i.d.
trajectories (`CDC24.tex:284`). -/
noncomputable def lgssmDatasetLikelihood (φ : LGSSMParams n d) (T N : ℕ)
    (ys : Fin N → Fin (T + 1) → EuclideanSpace ℝ d) : ℝ :=
  ∏ i : Fin N, lgssmMarginalDensityReal φ T (ys i)

lemma lgssmDatasetLikelihood_def (φ : LGSSMParams n d) (T N : ℕ)
    (ys : Fin N → Fin (T + 1) → EuclideanSpace ℝ d) :
    lgssmDatasetLikelihood φ T N ys =
      ∏ i : Fin N, lgssmMarginalDensityReal φ T (ys i) := by rfl

/-- Closed-loop LQR latent trajectory density `p_θ(x_{0:T})` formed directly from the
open-loop dynamics `A x_t + B u^*_t` with optimal feedback `u^*_t = -K_{ss} x_t`
(`CDC24.tex:217, 246, 254, 296`). -/
noncomputable def lqrLatentDensityReal (θ : InfHorizonLQRParams n m d) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ n) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal 0 θ.W₀ (x 0) *
    ∏ t : Fin T,
      TauCeti.Probability.multivariateGaussianPDFReal
        (θ.A.toEuclideanLin (x t.castSucc) +
          θ.B.toEuclideanLin (-((Matrix.lqrGain θ.A θ.B θ.R θ.P).toEuclideanLin (x t.castSucc))))
        θ.W (x t.succ)

lemma lqrLatentDensityReal_def (θ : InfHorizonLQRParams n m d) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ n) :
    lqrLatentDensityReal θ T x =
      TauCeti.Probability.multivariateGaussianPDFReal 0 θ.W₀ (x 0) *
        ∏ t : Fin T,
          TauCeti.Probability.multivariateGaussianPDFReal
            (θ.A.toEuclideanLin (x t.castSucc) +
              θ.B.toEuclideanLin
                (-((Matrix.lqrGain θ.A θ.B θ.R θ.P).toEuclideanLin (x t.castSucc))))
            θ.W (x t.succ) := by rfl

/-- Closed-loop LQR conditional observation density `p_θ(y_{0:T} | x_{0:T})`
(`CDC24.tex:267, 688`). -/
noncomputable def lqrObsCondDensityReal (θ : InfHorizonLQRParams n m d) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ n)
    (y : Fin (T + 1) → EuclideanSpace ℝ d) : ℝ :=
  ∏ t : Fin (T + 1),
    TauCeti.Probability.multivariateGaussianPDFReal (θ.C.toEuclideanLin (x t)) θ.V (y t)

lemma lqrObsCondDensityReal_def (θ : InfHorizonLQRParams n m d) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ n)
    (y : Fin (T + 1) → EuclideanSpace ℝ d) :
    lqrObsCondDensityReal θ T x y =
      ∏ t : Fin (T + 1),
        TauCeti.Probability.multivariateGaussianPDFReal
          (θ.C.toEuclideanLin (x t)) θ.V (y t) := by rfl

/-- Closed-loop LQR joint density `p_θ(x_{0:T}, y_{0:T})` (`CDC24.tex:217, 267, 699`). -/
noncomputable def lqrJointDensityReal (θ : InfHorizonLQRParams n m d) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ n)
    (y : Fin (T + 1) → EuclideanSpace ℝ d) : ℝ :=
  lqrObsCondDensityReal θ T x y * lqrLatentDensityReal θ T x

lemma lqrJointDensityReal_def (θ : InfHorizonLQRParams n m d) (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ n)
    (y : Fin (T + 1) → EuclideanSpace ℝ d) :
    lqrJointDensityReal θ T x y =
      lqrObsCondDensityReal θ T x y * lqrLatentDensityReal θ T x := by rfl

/-- Closed-loop LQR marginal observation density `p_θ(y_{0:T}) = ∫ p_θ(x_{0:T}, y_{0:T}) dx_{0:T}`
(`CDC24.tex:344, 700`). -/
noncomputable def lqrMarginalDensityReal (θ : InfHorizonLQRParams n m d) (T : ℕ)
    (y : Fin (T + 1) → EuclideanSpace ℝ d) : ℝ :=
  ∫ x : Fin (T + 1) → EuclideanSpace ℝ n, lqrJointDensityReal θ T x y

lemma lqrMarginalDensityReal_def (θ : InfHorizonLQRParams n m d) (T : ℕ)
    (y : Fin (T + 1) → EuclideanSpace ℝ d) :
    lqrMarginalDensityReal θ T y =
      ∫ x : Fin (T + 1) → EuclideanSpace ℝ n, lqrJointDensityReal θ T x y := by rfl

/-- Closed-loop LQR dataset marginal likelihood `p_θ(𝐲) = ∏_{i=1}^N p_θ(y^{(i)}_{0:T})`
(`CDC24.tex:284`). -/
noncomputable def lqrDatasetLikelihood (θ : InfHorizonLQRParams n m d) (T N : ℕ)
    (ys : Fin N → Fin (T + 1) → EuclideanSpace ℝ d) : ℝ :=
  ∏ i : Fin N, lqrMarginalDensityReal θ T (ys i)

lemma lqrDatasetLikelihood_def (θ : InfHorizonLQRParams n m d) (T N : ℕ)
    (ys : Fin N → Fin (T + 1) → EuclideanSpace ℝ d) :
    lqrDatasetLikelihood θ T N ys =
      ∏ i : Fin N, lqrMarginalDensityReal θ T (ys i) := by rfl

end Densities

/-! ### Standing-Hypothesis Non-Vacuity Witness -/

/-- All standing assumptions of Section 2.1 (`InfHorizonLQRParams`, with strictly positive
definite `Q, R, W₀, W, V`, controllable `(A, B)`, observable `(A, C)`, and stabilizing DARE
solution `P`) are jointly inhabited on a nontrivial `2 × 2` system (`A = B = Q = R = C = I₂`,
`P = ((1 + √5) / 2) • I₂`). -/
theorem exists_standing_lqr_system_fin_two :
    ∃ θ : InfHorizonLQRParams (Fin 2) (Fin 2) (Fin 2),
      θ.Q.PosDef ∧ θ.P.PosDef ∧ θ.closedLoop ≠ 0 := by
  have hI : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hCtrl : Matrix.IsControllable (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro x
    simpa using Matrix.mulVec_mem_reachableSubmodule (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 x
  have hObs : Matrix.IsObservable (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := hx 0
    simpa using h0
  have hDARE : Matrix.IsStabilizingDARE (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1
      (((1 + √5) / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    Matrix.isStabilizingDARE_goldenRatio_smul_one_fin_two
  let θ : InfHorizonLQRParams (Fin 2) (Fin 2) (Fin 2) :=
    { A := 1, B := 1, Q := 1, R := 1, C := 1, W₀ := 1, W := 1, V := 1,
      P := ((1 + √5) / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ),
      hQ := hI.posSemidef, hR := hI, hCtrl := hCtrl, hObs := hObs,
      hW₀ := hI, hW := hI, hV := hI, hP := hDARE }
  refine ⟨θ, hI, ?_, ?_⟩
  · have hφ : 0 < (1 + √5) / 2 := by positivity
    exact hI.smul hφ
  · intro hF
    have hentry : θ.closedLoop 0 0 = 0 := by rw [hF]; rfl
    have hH : Matrix.lqrControlHessian (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
        (((1 + √5) / 2 : ℝ) • 1) = ((3 + √5) / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [Matrix.lqrControlHessian_def]
      ext i j
      simp [Matrix.one_apply]
      split_ifs <;> ring
    have hden : ((3 + √5) / 2 : ℝ) ≠ 0 := by positivity
    have hinv : (Matrix.lqrControlHessian (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
        (((1 + √5) / 2 : ℝ) • 1))⁻¹ =
        (((3 + √5) / 2 : ℝ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hH]
      have h1 : (((3 + √5) / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          ((((3 + √5) / 2 : ℝ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, mul_inv_cancel₀ hden, one_smul]
      exact Matrix.inv_eq_right_inv h1
    have hcl : θ.closedLoop =
        (1 - ((3 + √5) / 2 : ℝ)⁻¹ * ((1 + √5) / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [InfHorizonLQRParams.closedLoop_def, lqrClosedLoop_def, Matrix.lqrGain_def, hinv]
      ext i j
      simp [θ, Matrix.one_apply]
      split_ifs <;> ring
    rw [hcl] at hentry
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hentry
    have hne : (1 : ℝ) - ((3 + √5) / 2 : ℝ)⁻¹ * ((1 + √5) / 2) ≠ 0 := by
      intro hzero
      have h1 : ((3 + √5) / 2 : ℝ) * (1 - ((3 + √5) / 2 : ℝ)⁻¹ * ((1 + √5) / 2)) = 0 := by
        rw [hzero, mul_zero]
      have h2 : ((3 + √5) / 2 : ℝ) * (1 - ((3 + √5) / 2 : ℝ)⁻¹ * ((1 + √5) / 2)) = 1 := by
        rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hden, one_mul]
        ring
      linarith
    exact hne hentry

end Papers.arxiv_2502_15014
