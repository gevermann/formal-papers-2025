module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongzhang Li, M. Kanat Camlibel,
   "Data-driven Synchronization for Network Systems with Noiseless Data", arXiv:2512.06136 (v1),
   https://arxiv.org/abs/2512.06136. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.Riccati.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Shared Definitions for Data-Driven Network Synchronization

Core definitions for Yongzhang Li and M. Kanat Camlibel, *Data-driven Synchronization for
Network Systems with Noiseless Data* (`arXiv:2512.06136v1`), on canonical `Mathlib` and
`PaperLib` carriers (`Matrix.IsSchurStable`, `Matrix.HasFullRowRank`,
`Matrix.controlTrajectory`, `Matrix.lqrGain`, and `Matrix.kronecker`).
-/

public section

open Filter
open scoped Topology Matrix Kronecker

namespace Papers.arxiv_2512_06136

/-- The $p$-dimensional all-ones vector $\mathbbm{1}_p \in \mathbb{R}^p$. -/
def onesVec (p : ℕ) : Fin p → ℝ := fun _ ↦ 1

theorem onesVec_def (p : ℕ) : onesVec p = fun _ ↦ (1 : ℝ) := by rfl
@[simp, grind =] theorem onesVec_apply (p : ℕ) (i : Fin p) : onesVec p i = 1 := by rfl

/-- Closed-loop network matrix $I_p \otimes A + C \otimes (B K)$. -/
def networkMatrix {p n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin p × Fin n) (Fin p × Fin n) ℝ :=
  (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ A + C ⊗ₖ (B * K)

theorem networkMatrix_def {p n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    networkMatrix A B C K =
      (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ A + C ⊗ₖ (B * K) := by rfl

@[simp, grind =]
theorem networkMatrix_apply {p n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (ir js : Fin p × Fin n) :
    networkMatrix A B C K ir js =
      ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ A + C ⊗ₖ (B * K)) ir js := by rfl

/-- Extraction of the $i$-th agent state $x_i \in \mathbb{R}^n$ from $x$. -/
def agentState {p n : ℕ} (x : (Fin p × Fin n) → ℝ) (i : Fin p) : Fin n → ℝ :=
  fun r ↦ x (i, r)

theorem agentState_def {p n : ℕ} (x : (Fin p × Fin n) → ℝ) (i : Fin p) :
    agentState x i = fun r ↦ x (i, r) := by rfl

@[simp, grind =]
theorem agentState_apply {p n : ℕ} (x : (Fin p × Fin n) → ℝ) (i : Fin p) (r : Fin n) :
    agentState x i r = x (i, r) := by rfl

/-- Pairwise asymptotic state synchronization for $I_p \otimes A + C \otimes (B K)$. -/
def IsSynchronized {p n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ x : ℕ → (Fin p × Fin n) → ℝ,
    (∀ k : ℕ, x (k + 1) = networkMatrix A B C K *ᵥ x k) →
    ∀ i j : Fin p,
      Tendsto (fun k : ℕ ↦ agentState (x k) i - agentState (x k) j) atTop (𝓝 0)

theorem isSynchronized_def {p n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    IsSynchronized A B C K =
      (∀ x : ℕ → (Fin p × Fin n) → ℝ,
        (∀ k : ℕ, x (k + 1) = networkMatrix A B C K *ᵥ x k) →
        ∀ i j : Fin p,
          Tendsto (fun k : ℕ ↦ agentState (x k) i - agentState (x k) j) atTop (𝓝 0)) := by rfl

@[simp, grind =]
theorem isSynchronized_iff {p n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} :
    IsSynchronized A B C K ↔
      ∀ x : ℕ → (Fin p × Fin n) → ℝ,
        (∀ k : ℕ, x (k + 1) = networkMatrix A B C K *ᵥ x k) →
        ∀ i j : Fin p,
          Tendsto (fun k : ℕ ↦ agentState (x k) i - agentState (x k) j) atTop (𝓝 0) := by rfl

/-- Standing spectral assumption on $C \in \mathbb{R}^{p \times p}$: $\mathbbm{1}_p$ is an
eigenvector for a simple real eigenvalue $\mu$, and all other eigenvalues are real and positive. -/
structure IsInterconnectionTopology {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) (μ : ℝ) : Prop where
  mulVec_onesVec : C *ᵥ onesVec p = μ • onesVec p
  rootMultiplicity_eq_one : C.charpoly.rootMultiplicity μ = 1
  other_eigenvalues_real_pos :
    ∀ z ∈ spectrum ℂ (C.map Complex.ofRealHom), z ≠ (μ : ℂ) → z.im = 0 ∧ 0 < z.re

/-- Smallest non-synchronization eigenvalue $\lambda_{\min}$ of $C$. -/
noncomputable def minNonSyncEigenvalue {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) (μ : ℝ) : ℝ :=
  sInf (spectrum ℝ C \ {μ})

theorem minNonSyncEigenvalue_def {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) (μ : ℝ) :
    minNonSyncEigenvalue C μ = sInf (spectrum ℝ C \ {μ}) := by rfl

/-- Largest non-synchronization eigenvalue $\lambda_{\max}$ of $C$. -/
noncomputable def maxNonSyncEigenvalue {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) (μ : ℝ) : ℝ :=
  sSup (spectrum ℝ C \ {μ})

theorem maxNonSyncEigenvalue_def {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) (μ : ℝ) :
    maxNonSyncEigenvalue C μ = sSup (spectrum ℝ C \ {μ}) := by rfl

/-- Synchronizing Riccati gain $K = -\lambda_{\max}^{-1} (B^\top P B + R)^{-1} B^\top P A$. -/
noncomputable def riccatiSyncGain {p n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin p) ℝ) (μ : ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  -(1 / maxNonSyncEigenvalue C μ) • Matrix.lqrGain A B R P

theorem riccatiSyncGain_def {p n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin p) ℝ) (μ : ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    riccatiSyncGain A B C μ R P =
      -(1 / maxNonSyncEigenvalue C μ) • Matrix.lqrGain A B R P := by rfl

/-- Zero-padded infinite extension of a finite input sequence `u : Fin T → Fin m → ℝ`. -/
def extendInput {m T : ℕ} (u : Fin T → Fin m → ℝ) (k : ℕ) : Fin m → ℝ :=
  if hk : k < T then u ⟨k, hk⟩ else 0

theorem extendInput_def {m T : ℕ} (u : Fin T → Fin m → ℝ) (k : ℕ) :
    extendInput u k = if hk : k < T then u ⟨k, hk⟩ else 0 := by rfl

/-- Finite noiseless LTI trajectory predicate via `Matrix.controlTrajectory`. -/
def IsTrajectoryOf {n m T : ℕ} (A_true : Matrix (Fin n) (Fin n) ℝ)
    (B_true : Matrix (Fin n) (Fin m) ℝ) (u : Fin T → Fin m → ℝ)
    (x : Fin (T + 1) → Fin n → ℝ) : Prop :=
  ∀ k : Fin (T + 1),
    x k = Matrix.controlTrajectory A_true B_true (x 0) (extendInput u) k

theorem isTrajectoryOf_def {n m T : ℕ} (A_true : Matrix (Fin n) (Fin n) ℝ)
    (B_true : Matrix (Fin n) (Fin m) ℝ) (u : Fin T → Fin m → ℝ)
    (x : Fin (T + 1) → Fin n → ℝ) :
    IsTrajectoryOf A_true B_true u x =
      (∀ k : Fin (T + 1),
        x k = Matrix.controlTrajectory A_true B_true (x 0) (extendInput u) k) := by rfl

/-- Input data matrix $U_- = \begin{bmatrix} u(0) & \cdots & u(T - 1) \end{bmatrix}$. -/
def inputDataMatrix {m T : ℕ} (u : Fin T → Fin m → ℝ) : Matrix (Fin m) (Fin T) ℝ :=
  Matrix.of fun i k ↦ u k i

theorem inputDataMatrix_def {m T : ℕ} (u : Fin T → Fin m → ℝ) :
    inputDataMatrix u = Matrix.of fun i k ↦ u k i := by rfl

@[simp, grind =]
theorem inputDataMatrix_apply {m T : ℕ} (u : Fin T → Fin m → ℝ) (i : Fin m) (k : Fin T) :
    inputDataMatrix u i k = u k i := by rfl

/-- Prior-state data matrix $X_- = \begin{bmatrix} x(0) & \cdots & x(T - 1) \end{bmatrix}$. -/
def priorStateMatrix {n T : ℕ} (x : Fin (T + 1) → Fin n → ℝ) : Matrix (Fin n) (Fin T) ℝ :=
  Matrix.of fun i k ↦ x k.castSucc i

theorem priorStateMatrix_def {n T : ℕ} (x : Fin (T + 1) → Fin n → ℝ) :
    priorStateMatrix x = Matrix.of fun i k ↦ x k.castSucc i := by rfl

@[simp, grind =]
theorem priorStateMatrix_apply {n T : ℕ} (x : Fin (T + 1) → Fin n → ℝ) (i : Fin n) (k : Fin T) :
    priorStateMatrix x i k = x k.castSucc i := by rfl

/-- Next-state data matrix $X_+ = \begin{bmatrix} x(1) & \cdots & x(T) \end{bmatrix}$. -/
def nextStateMatrix {n T : ℕ} (x : Fin (T + 1) → Fin n → ℝ) : Matrix (Fin n) (Fin T) ℝ :=
  Matrix.of fun i k ↦ x k.succ i

theorem nextStateMatrix_def {n T : ℕ} (x : Fin (T + 1) → Fin n → ℝ) :
    nextStateMatrix x = Matrix.of fun i k ↦ x k.succ i := by rfl

@[simp, grind =]
theorem nextStateMatrix_apply {n T : ℕ} (x : Fin (T + 1) → Fin n → ℝ) (i : Fin n) (k : Fin T) :
    nextStateMatrix x i k = x k.succ i := by rfl

/-- Data-consistent system set $\Sigma_{\mathcal{D}} = \{(A, B) : X_+ = A X_- + B U_-\}$. -/
def dataConsistentSet {n m T : ℕ} (U_minus : Matrix (Fin m) (Fin T) ℝ)
    (X_minus X_plus : Matrix (Fin n) (Fin T) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
  {AB | X_plus = AB.1 * X_minus + AB.2 * U_minus}

theorem dataConsistentSet_def {n m T : ℕ} (U_minus : Matrix (Fin m) (Fin T) ℝ)
    (X_minus X_plus : Matrix (Fin n) (Fin T) ℝ) :
    dataConsistentSet U_minus X_minus X_plus =
      {AB | X_plus = AB.1 * X_minus + AB.2 * U_minus} := by rfl

@[simp, grind =]
theorem mem_dataConsistentSet_iff {n m T : ℕ} {U_minus : Matrix (Fin m) (Fin T) ℝ}
    {X_minus X_plus : Matrix (Fin n) (Fin T) ℝ}
    {AB : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ} :
    AB ∈ dataConsistentSet U_minus X_minus X_plus ↔
      X_plus = AB.1 * X_minus + AB.2 * U_minus := by rfl

/-- Matrix right-inverse relation $M R = I_r$. -/
def IsRightInverse {r c : Type*} [Fintype c] [DecidableEq r]
    (M : Matrix r c ℝ) (R : Matrix c r ℝ) : Prop :=
  M * R = 1

theorem isRightInverse_def {r c : Type*} [Fintype c] [DecidableEq r]
    (M : Matrix r c ℝ) (R : Matrix c r ℝ) :
    IsRightInverse M R = (M * R = 1) := by rfl

@[simp, grind =]
theorem isRightInverse_iff {r c : Type*} [Fintype c] [DecidableEq r]
    {M : Matrix r c ℝ} {R : Matrix c r ℝ} :
    IsRightInverse M R ↔ M * R = 1 := by rfl

/-- Informativity for synchronizability with respect to $(C, \mu)$. -/
def IsInformativeForSync {p n m T : ℕ} (U_minus : Matrix (Fin m) (Fin T) ℝ)
    (X_minus X_plus : Matrix (Fin n) (Fin T) ℝ) (C : Matrix (Fin p) (Fin p) ℝ) (μ : ℝ) : Prop :=
  ∃ K : Matrix (Fin m) (Fin n) ℝ,
    ∀ r ∈ spectrum ℝ C \ {μ},
      ∀ AB ∈ dataConsistentSet U_minus X_minus X_plus,
        (AB.1 + r • (AB.2 * K)).IsSchurStable

theorem isInformativeForSync_def {p n m T : ℕ} (U_minus : Matrix (Fin m) (Fin T) ℝ)
    (X_minus X_plus : Matrix (Fin n) (Fin T) ℝ) (C : Matrix (Fin p) (Fin p) ℝ) (μ : ℝ) :
    IsInformativeForSync U_minus X_minus X_plus C μ =
      (∃ K : Matrix (Fin m) (Fin n) ℝ,
        ∀ r ∈ spectrum ℝ C \ {μ},
          ∀ AB ∈ dataConsistentSet U_minus X_minus X_plus,
            (AB.1 + r • (AB.2 * K)).IsSchurStable) := by rfl

@[simp, grind =]
theorem isInformativeForSync_iff_exists_gain {p n m T : ℕ}
    {U_minus : Matrix (Fin m) (Fin T) ℝ} {X_minus X_plus : Matrix (Fin n) (Fin T) ℝ}
    {C : Matrix (Fin p) (Fin p) ℝ} {μ : ℝ} :
    IsInformativeForSync U_minus X_minus X_plus C μ ↔
      ∃ K : Matrix (Fin m) (Fin n) ℝ,
        ∀ r ∈ spectrum ℝ C \ {μ},
          ∀ AB ∈ dataConsistentSet U_minus X_minus X_plus,
            (AB.1 + r • (AB.2 * K)).IsSchurStable := by rfl

/-- Data-driven synchronizing gain $K = \lambda_1^{-1} U_- (X_-^R)_1$. -/
noncomputable def dataDrivenGain {m T n ℓ : ℕ} [NeZero ℓ]
    (U_minus : Matrix (Fin m) (Fin T) ℝ)
    (XR : Fin ℓ → Matrix (Fin T) (Fin n) ℝ) (eig : Fin ℓ → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  (eig 0)⁻¹ • (U_minus * XR 0)

theorem dataDrivenGain_def {m T n ℓ : ℕ} [NeZero ℓ]
    (U_minus : Matrix (Fin m) (Fin T) ℝ)
    (XR : Fin ℓ → Matrix (Fin T) (Fin n) ℝ) (eig : Fin ℓ → ℝ) :
    dataDrivenGain U_minus XR eig = (eig 0)⁻¹ • (U_minus * XR 0) := by rfl

@[simp, grind =]
theorem dataDrivenGain_apply {m T n ℓ : ℕ} [NeZero ℓ]
    (U_minus : Matrix (Fin m) (Fin T) ℝ)
    (XR : Fin ℓ → Matrix (Fin T) (Fin n) ℝ) (eig : Fin ℓ → ℝ) (i : Fin m) (j : Fin n) :
    dataDrivenGain U_minus XR eig i j = ((eig 0)⁻¹ • (U_minus * XR 0)) i j := by rfl

end Papers.arxiv_2512_06136
