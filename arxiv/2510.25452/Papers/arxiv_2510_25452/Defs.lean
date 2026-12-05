module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, Tren M.
   J. T. Baltussen, W. P. M. H. Heemels, "Data-Driven Stabilization Using Prior Knowledge on
   Stabilizability and Controllability", arXiv:2510.25452 (v1),
   https://arxiv.org/abs/2510.25452, DOI: https://doi.org/10.1109/TAC.2026.3740618. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic

import PaperLib.Analysis.Complex.UnitDiskStability
import PaperLib.LinearAlgebra.KalmanObservability.RankSupport
import PaperLib.Optimization.Control.Controllability.Hautus
import PaperLib.Optimization.Control.DiscreteLyapunov.DiscreteKYPBase
import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import PaperLib.Optimization.Control.DiscreteH2.LqrSdp

/-!
# Data-Consistent Systems, Prior-Knowledge Informativity, and Canonical Decompositions

This module defines the data-driven stabilization objects and helper decompositions for
`arXiv:2510.25452v1` (*Data-Driven Stabilization Using Prior Knowledge on Stabilizability and
Controllability*), working directly on canonical `Mathlib` and `PaperLib` matrix carriers:

* Trajectory data matrices `trajInputMatrix`, `trajStateMinus`, `trajStatePlus` and consistency
  with $x(t+1) = A_{\mathrm{true}} x(t) + B_{\mathrm{true}} u(t)$ (`trajStatePlus_eq_of_lti`).
* Data-consistent system set `SigmaD`, homogeneous nullspace set `SigmaDZero`, and the prior
  knowledge classes `SigmaCont` and `SigmaStab` bridged to `Matrix.IsControllable` and
  `Matrix.IsStabilizable`.
* Data informativity for stabilization (`IsInformativeForStabilization`, Definition `def:1`) and
  $\Sigma_{\mathrm{pk}}$-informativity (`IsPkInformativeForStabilization`, Definition `def:2`).
* Conjugation invariance of `Matrix.IsControllable` and `Matrix.IsStabilizable`, block
  upper-triangular criteria, the Kalman controllable canonical decomposition
  (`exists_kalman_controllable_decomposition`), and state-space rank decomposition
  (`exists_rowSpace_decomp`) producing $S, \hat{X}_-, \hat{X}_+$.

## Main declarations

* `trajInputMatrix`, `trajStateMinus`, `trajStatePlus`, `trajStatePlus_eq_of_lti`.
* `SigmaD`, `SigmaDZero`, `SigmaCont`, `SigmaStab`.
* `IsInformativeForStabilization`, `IsPkInformativeForStabilization`.
* `isStabilizable_conj`, `isControllable_conj`, `isStabilizable_fromBlocks_zero₂₁_zero`.
* `kalmanCtrlBlockEquiv`, `exists_kalman_controllable_decomposition`, `rankBlockEquiv`,
  `exists_rowSpace_decomp`.

## Source correspondence

Corresponds to `arXiv:2510.25452`:
* `introduction.tex:17-20` and `problem_formulation.tex:4-60, 85-115`: LTI data matrices,
  $\Sigma_{\mathcal{D}}$, $\Sigma_{\mathrm{cont}}$, $\Sigma_{\mathrm{stab}}$.
* `\label{def:1}`, `\label{def:2}` (`problem_formulation.tex:61-64, 97-100`):
  `IsInformativeForStabilization`, `IsPkInformativeForStabilization`.
* `controllability.tex:82-85`: $\Sigma_{\mathcal{D}}^0$ (`SigmaDZero`).
* `stabilizability.tex:107-117, 462-474, 562-575`: Kalman controllable decomposition
  `exists_kalman_controllable_decomposition` and rank decomposition `exists_rowSpace_decomp`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2510_25452

/-! ### 1. Trajectory data matrices and data-consistent system sets -/

section DataSetup

variable {n m T : ℕ}

/-- Input data matrix $U_- = [u(0)\ \cdots\ u(T-1)] \in \mathbb{R}^{m \times T}$. -/
def trajInputMatrix (u : ℕ → Fin m → ℝ) (T : ℕ) : Matrix (Fin m) (Fin T) ℝ :=
  Matrix.of fun i t ↦ u (t : ℕ) i

/-- Definitional unfolding of `trajInputMatrix`. -/
theorem trajInputMatrix_def (u : ℕ → Fin m → ℝ) (T : ℕ) :
    trajInputMatrix u T = Matrix.of fun (i : Fin m) (t : Fin T) ↦ u (t : ℕ) i := by rfl

/-- Entrywise evaluation of `trajInputMatrix`. -/
@[simp, grind =]
theorem trajInputMatrix_apply (u : ℕ → Fin m → ℝ) (T : ℕ) (i : Fin m) (t : Fin T) :
    trajInputMatrix u T i t = u (t : ℕ) i := by rfl

/-- Past state data matrix $X_- = [x(0)\ \cdots\ x(T-1)] \in \mathbb{R}^{n \times T}$. -/
def trajStateMinus (x : ℕ → Fin n → ℝ) (T : ℕ) : Matrix (Fin n) (Fin T) ℝ :=
  Matrix.of fun i t ↦ x (t : ℕ) i

/-- Definitional unfolding of `trajStateMinus`. -/
theorem trajStateMinus_def (x : ℕ → Fin n → ℝ) (T : ℕ) :
    trajStateMinus x T = Matrix.of fun (i : Fin n) (t : Fin T) ↦ x (t : ℕ) i := by rfl

/-- Entrywise evaluation of `trajStateMinus`. -/
@[simp, grind =]
theorem trajStateMinus_apply (x : ℕ → Fin n → ℝ) (T : ℕ) (i : Fin n) (t : Fin T) :
    trajStateMinus x T i t = x (t : ℕ) i := by rfl

/-- Future state data matrix $X_+ = [x(1)\ \cdots\ x(T)] \in \mathbb{R}^{n \times T}$. -/
def trajStatePlus (x : ℕ → Fin n → ℝ) (T : ℕ) : Matrix (Fin n) (Fin T) ℝ :=
  Matrix.of fun i t ↦ x ((t : ℕ) + 1) i

/-- Definitional unfolding of `trajStatePlus`. -/
theorem trajStatePlus_def (x : ℕ → Fin n → ℝ) (T : ℕ) :
    trajStatePlus x T = Matrix.of fun (i : Fin n) (t : Fin T) ↦ x ((t : ℕ) + 1) i := by rfl

/-- Entrywise evaluation of `trajStatePlus`. -/
@[simp, grind =]
theorem trajStatePlus_apply (x : ℕ → Fin n → ℝ) (T : ℕ) (i : Fin n) (t : Fin T) :
    trajStatePlus x T i t = x ((t : ℕ) + 1) i := by rfl

/-- Any trajectory satisfying $x(t+1) = A_{\mathrm{true}} x(t) + B_{\mathrm{true}} u(t)$ for
$t < T$ satisfies the matrix identity $X_+ = A_{\mathrm{true}} X_- + B_{\mathrm{true}} U_-$. -/
theorem trajStatePlus_eq_of_lti {Atrue : Matrix (Fin n) (Fin n) ℝ}
    {Btrue : Matrix (Fin n) (Fin m) ℝ} {u : ℕ → Fin m → ℝ} {x : ℕ → Fin n → ℝ}
    (hlit : ∀ t < T, x (t + 1) = Atrue *ᵥ x t + Btrue *ᵥ u t) :
    trajStatePlus x T = Atrue * trajStateMinus x T + Btrue * trajInputMatrix u T := by
  ext i t
  have ht := congrFun (hlit t t.isLt) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using ht

/-- The set $\Sigma_{\mathcal{D}} = \{(A, B) \mid X_+ = A X_- + B U_-\}$ of systems consistent
with input-state data `(Xminus, Uminus, Xplus)`. -/
def SigmaD (Xminus : Matrix (Fin n) (Fin T) ℝ) (Uminus : Matrix (Fin m) (Fin T) ℝ)
    (Xplus : Matrix (Fin n) (Fin T) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
  {p | Xplus = p.1 * Xminus + p.2 * Uminus}

/-- Definitional unfolding of `SigmaD`. -/
theorem sigmaD_def (Xminus : Matrix (Fin n) (Fin T) ℝ) (Uminus : Matrix (Fin m) (Fin T) ℝ)
    (Xplus : Matrix (Fin n) (Fin T) ℝ) :
    SigmaD Xminus Uminus Xplus = {p | Xplus = p.1 * Xminus + p.2 * Uminus} := by rfl

/-- Membership characterization for `SigmaD`. -/
@[simp, grind =]
theorem mem_sigmaD_iff {Xminus : Matrix (Fin n) (Fin T) ℝ} {Uminus : Matrix (Fin m) (Fin T) ℝ}
    {Xplus : Matrix (Fin n) (Fin T) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} :
    (A, B) ∈ SigmaD Xminus Uminus Xplus ↔ Xplus = A * Xminus + B * Uminus := Iff.rfl

/-- The homogeneous nullspace set $\Sigma_{\mathcal{D}}^0 = \{(A_0, B_0) \mid
A_0 X_- + B_0 U_- = 0\}$ associated with data `(Xminus, Uminus)`. -/
def SigmaDZero (Xminus : Matrix (Fin n) (Fin T) ℝ) (Uminus : Matrix (Fin m) (Fin T) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
  {p | p.1 * Xminus + p.2 * Uminus = 0}

/-- Definitional unfolding of `SigmaDZero`. -/
theorem sigmaDZero_def (Xminus : Matrix (Fin n) (Fin T) ℝ) (Uminus : Matrix (Fin m) (Fin T) ℝ) :
    SigmaDZero Xminus Uminus = {p | p.1 * Xminus + p.2 * Uminus = 0} := by rfl

/-- Membership characterization for `SigmaDZero`. -/
@[simp, grind =]
theorem mem_sigmaDZero_iff {Xminus : Matrix (Fin n) (Fin T) ℝ}
    {Uminus : Matrix (Fin m) (Fin T) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} :
    (A₀, B₀) ∈ SigmaDZero Xminus Uminus ↔ A₀ * Xminus + B₀ * Uminus = 0 := Iff.rfl

/-- Translation by $\Sigma_{\mathcal{D}}^0$ preserves $\Sigma_{\mathcal{D}}$: when
$(A, B) \in \Sigma_{\mathcal{D}}$, $(A + A_0, B + B_0) \in \Sigma_{\mathcal{D}}$ iff
$(A_0, B_0) \in \Sigma_{\mathcal{D}}^0$. -/
theorem add_mem_sigmaD_iff {Xminus : Matrix (Fin n) (Fin T) ℝ}
    {Uminus : Matrix (Fin m) (Fin T) ℝ} {Xplus : Matrix (Fin n) (Fin T) ℝ}
    {A A₀ : Matrix (Fin n) (Fin n) ℝ} {B B₀ : Matrix (Fin n) (Fin m) ℝ}
    (hAB : (A, B) ∈ SigmaD Xminus Uminus Xplus) :
    (A + A₀, B + B₀) ∈ SigmaD Xminus Uminus Xplus ↔ (A₀, B₀) ∈ SigmaDZero Xminus Uminus := by
  rw [mem_sigmaD_iff, mem_sigmaDZero_iff]
  rw [mem_sigmaD_iff] at hAB
  rw [Matrix.add_mul, Matrix.add_mul]
  constructor
  · intro h
    have hsum : A * Xminus + B * Uminus + (A₀ * Xminus + B₀ * Uminus) =
        A * Xminus + B * Uminus := by
      calc A * Xminus + B * Uminus + (A₀ * Xminus + B₀ * Uminus)
          = (A * Xminus + A₀ * Xminus) + (B * Uminus + B₀ * Uminus) := by abel
        _ = Xplus := h.symm
        _ = A * Xminus + B * Uminus := hAB
    exact add_eq_left.mp hsum
  · intro h
    calc Xplus = A * Xminus + B * Uminus := hAB
      _ = A * Xminus + B * Uminus + (A₀ * Xminus + B₀ * Uminus) := by rw [h, add_zero]
      _ = A * Xminus + A₀ * Xminus + (B * Uminus + B₀ * Uminus) := by abel

/-- Difference of two pairs in $\Sigma_{\mathcal{D}}$ lies in $\Sigma_{\mathcal{D}}^0$. -/
theorem sub_mem_sigmaDZero {Xminus : Matrix (Fin n) (Fin T) ℝ}
    {Uminus : Matrix (Fin m) (Fin T) ℝ} {Xplus : Matrix (Fin n) (Fin T) ℝ}
    {A A' : Matrix (Fin n) (Fin n) ℝ} {B B' : Matrix (Fin n) (Fin m) ℝ}
    (hAB : (A, B) ∈ SigmaD Xminus Uminus Xplus)
    (hAB' : (A', B') ∈ SigmaD Xminus Uminus Xplus) :
    (A - A', B - B') ∈ SigmaDZero Xminus Uminus := by
  rw [mem_sigmaDZero_iff, Matrix.sub_mul, Matrix.sub_mul]
  rw [mem_sigmaD_iff] at hAB hAB'
  have heq : A * Xminus + B * Uminus = A' * Xminus + B' * Uminus := hAB.symm.trans hAB'
  calc (A * Xminus - A' * Xminus) + (B * Uminus - B' * Uminus)
      = (A * Xminus + B * Uminus) - (A' * Xminus + B' * Uminus) := by abel
    _ = 0 := sub_eq_zero.mpr heq

/-- Scalar multiples of elements of $\Sigma_{\mathcal{D}}^0$ remain in $\Sigma_{\mathcal{D}}^0$. -/
theorem smul_mem_sigmaDZero {Xminus : Matrix (Fin n) (Fin T) ℝ}
    {Uminus : Matrix (Fin m) (Fin T) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} (α : ℝ) (h : (A₀, B₀) ∈ SigmaDZero Xminus Uminus) :
    (α • A₀, α • B₀) ∈ SigmaDZero Xminus Uminus := by
  rw [mem_sigmaDZero_iff] at h ⊢
  rw [Matrix.smul_mul, Matrix.smul_mul, ← smul_add, h, smul_zero]

/-- Left-multiplication preserves membership in $\Sigma_{\mathcal{D}}^0$: if
$(A_0, B_0) \in \Sigma_{\mathcal{D}}^0$, then $(M A_0, M B_0) \in \Sigma_{\mathcal{D}}^0$. -/
theorem mul_mem_sigmaDZero {Xminus : Matrix (Fin n) (Fin T) ℝ}
    {Uminus : Matrix (Fin m) (Fin T) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} (M : Matrix (Fin n) (Fin n) ℝ)
    (h : (A₀, B₀) ∈ SigmaDZero Xminus Uminus) :
    (M * A₀, M * B₀) ∈ SigmaDZero Xminus Uminus := by
  rw [mem_sigmaDZero_iff] at h ⊢
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, h, Matrix.mul_zero]

end DataSetup

/-! ### 2. Controllable, stabilizable, and informative sets -/

section Informativity

variable {n m T : ℕ}

/-- The set $\Sigma_{\mathrm{cont}} \subseteq \mathbb{R}^{n \times n} \times
\mathbb{R}^{n \times m}$ of controllable LTI pairs. -/
def SigmaCont (n m : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
  {p | Matrix.IsControllable p.1 p.2}

/-- Definitional unfolding of `SigmaCont`. -/
theorem sigmaCont_def (n m : ℕ) :
    SigmaCont n m = {p | Matrix.IsControllable p.1 p.2} := by rfl

/-- Membership characterization for `SigmaCont`. -/
@[simp, grind =]
theorem mem_sigmaCont_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} :
    (A, B) ∈ SigmaCont n m ↔ Matrix.IsControllable A B := Iff.rfl

/-- The set $\Sigma_{\mathrm{stab}} \subseteq \mathbb{R}^{n \times n} \times
\mathbb{R}^{n \times m}$ of stabilizable LTI pairs. -/
def SigmaStab (n m : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
  {p | Matrix.IsStabilizable p.1 p.2}

/-- Definitional unfolding of `SigmaStab`. -/
theorem sigmaStab_def (n m : ℕ) :
    SigmaStab n m = {p | Matrix.IsStabilizable p.1 p.2} := by rfl

/-- Membership characterization for `SigmaStab`. -/
@[simp, grind =]
theorem mem_sigmaStab_iff {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} :
    (A, B) ∈ SigmaStab n m ↔ Matrix.IsStabilizable A B := Iff.rfl

/-- Sign-aligned characterization of `Matrix.IsStabilizable` matching $A + B K$ Schur
stability. -/
theorem exists_isSchurStable_add_iff_isStabilizable {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    (∃ K : Matrix m n ℝ, (A + B * K).IsSchurStable) ↔ Matrix.IsStabilizable A B := by
  exact ⟨fun ⟨K, hK⟩ ↦ ⟨-K, by simpa [Matrix.mul_neg, sub_neg_eq_add] using hK⟩,
    fun ⟨K, hK⟩ ↦ ⟨-K, by simpa [Matrix.mul_neg, sub_eq_add_neg] using hK⟩⟩

/-- Sign-aligned characterization of `SigmaStab` matching $A + B K$ Schur stability. -/
theorem mem_sigmaStab_iff_exists_add {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} :
    (A, B) ∈ SigmaStab n m ↔ ∃ K : Matrix (Fin m) (Fin n) ℝ, (A + B * K).IsSchurStable := by
  rw [mem_sigmaStab_iff, exists_isSchurStable_add_iff_isStabilizable]

/-- Every controllable pair is stabilizable: $\Sigma_{\mathrm{cont}} \subseteq
\Sigma_{\mathrm{stab}}$. -/
theorem sigmaCont_subset_sigmaStab (n m : ℕ) : SigmaCont n m ⊆ SigmaStab n m :=
  fun _ hp ↦ Matrix.IsControllable.isStabilizable hp

/-- **Definition 1** (`\label{def:1}`): data `(Xminus, Uminus, Xplus)` are *informative for
stabilization* if there exists $K \in \mathbb{R}^{m \times n}$ such that $A + B K$ is Schur stable
for all $(A, B) \in \Sigma_{\mathcal{D}}$. -/
def IsInformativeForStabilization (Xminus : Matrix (Fin n) (Fin T) ℝ)
    (Uminus : Matrix (Fin m) (Fin T) ℝ) (Xplus : Matrix (Fin n) (Fin T) ℝ) : Prop :=
  ∃ K : Matrix (Fin m) (Fin n) ℝ,
    ∀ p ∈ SigmaD Xminus Uminus Xplus, (p.1 + p.2 * K).IsSchurStable

/-- Definitional unfolding of `IsInformativeForStabilization`. -/
theorem isInformativeForStabilization_def (Xminus : Matrix (Fin n) (Fin T) ℝ)
    (Uminus : Matrix (Fin m) (Fin T) ℝ) (Xplus : Matrix (Fin n) (Fin T) ℝ) :
    IsInformativeForStabilization Xminus Uminus Xplus =
      (∃ K : Matrix (Fin m) (Fin n) ℝ,
        ∀ p ∈ SigmaD Xminus Uminus Xplus, (p.1 + p.2 * K).IsSchurStable) := by rfl

/-- Characterization of `IsInformativeForStabilization`. -/
@[simp, grind =]
theorem isInformativeForStabilization_iff {Xminus : Matrix (Fin n) (Fin T) ℝ}
    {Uminus : Matrix (Fin m) (Fin T) ℝ} {Xplus : Matrix (Fin n) (Fin T) ℝ} :
    IsInformativeForStabilization Xminus Uminus Xplus ↔
      ∃ K : Matrix (Fin m) (Fin n) ℝ,
        ∀ A B, (A, B) ∈ SigmaD Xminus Uminus Xplus → (A + B * K).IsSchurStable :=
  ⟨fun ⟨K, hK⟩ ↦ ⟨K, fun A B hAB ↦ hK (A, B) hAB⟩,
    fun ⟨K, hK⟩ ↦ ⟨K, fun p hp ↦ hK p.1 p.2 hp⟩⟩

/-- **Definition 2** (`\label{def:2}`): data `(Xminus, Uminus, Xplus)` are
$\Sigma_{\mathrm{pk}}$-informative for stabilization if there exists
$K \in \mathbb{R}^{m \times n}$ such that $A + B K$ is Schur stable for all
$(A, B) \in \Sigma_{\mathcal{D}} \cap \Sigma_{\mathrm{pk}}$. -/
def IsPkInformativeForStabilization (Xminus : Matrix (Fin n) (Fin T) ℝ)
    (Uminus : Matrix (Fin m) (Fin T) ℝ) (Xplus : Matrix (Fin n) (Fin T) ℝ)
    (SigmaPk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) : Prop :=
  ∃ K : Matrix (Fin m) (Fin n) ℝ,
    ∀ p ∈ SigmaD Xminus Uminus Xplus ∩ SigmaPk, (p.1 + p.2 * K).IsSchurStable

/-- Definitional unfolding of `IsPkInformativeForStabilization`. -/
theorem isPkInformativeForStabilization_def (Xminus : Matrix (Fin n) (Fin T) ℝ)
    (Uminus : Matrix (Fin m) (Fin T) ℝ) (Xplus : Matrix (Fin n) (Fin T) ℝ)
    (SigmaPk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) :
    IsPkInformativeForStabilization Xminus Uminus Xplus SigmaPk =
      (∃ K : Matrix (Fin m) (Fin n) ℝ,
        ∀ p ∈ SigmaD Xminus Uminus Xplus ∩ SigmaPk, (p.1 + p.2 * K).IsSchurStable) := by rfl

/-- Characterization of `IsPkInformativeForStabilization`. -/
@[simp, grind =]
theorem isPkInformativeForStabilization_iff {Xminus : Matrix (Fin n) (Fin T) ℝ}
    {Uminus : Matrix (Fin m) (Fin T) ℝ} {Xplus : Matrix (Fin n) (Fin T) ℝ}
    {SigmaPk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)} :
    IsPkInformativeForStabilization Xminus Uminus Xplus SigmaPk ↔
      ∃ K : Matrix (Fin m) (Fin n) ℝ, ∀ A B,
        (A, B) ∈ SigmaD Xminus Uminus Xplus ∩ SigmaPk → (A + B * K).IsSchurStable :=
  ⟨fun ⟨K, hK⟩ ↦ ⟨K, fun A B hAB ↦ hK (A, B) hAB⟩,
    fun ⟨K, hK⟩ ↦ ⟨K, fun p hp ↦ hK p.1 p.2 hp⟩⟩

/-- Informativity with universal prior knowledge `Set.univ` equals
`IsInformativeForStabilization`. -/
theorem isPkInformative_univ_iff {Xminus : Matrix (Fin n) (Fin T) ℝ}
    {Uminus : Matrix (Fin m) (Fin T) ℝ} {Xplus : Matrix (Fin n) (Fin T) ℝ} :
    IsPkInformativeForStabilization Xminus Uminus Xplus Set.univ ↔
      IsInformativeForStabilization Xminus Uminus Xplus := by
  simp only [isPkInformativeForStabilization_def, isInformativeForStabilization_def,
    Set.inter_univ]

/-- If data are informative for stabilization, they are $\Sigma_{\mathrm{pk}}$-informative for
every prior knowledge set $\Sigma_{\mathrm{pk}}$. -/
theorem IsInformativeForStabilization.isPkInformative {Xminus : Matrix (Fin n) (Fin T) ℝ}
    {Uminus : Matrix (Fin m) (Fin T) ℝ} {Xplus : Matrix (Fin n) (Fin T) ℝ}
    (h : IsInformativeForStabilization Xminus Uminus Xplus)
    (SigmaPk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) :
    IsPkInformativeForStabilization Xminus Uminus Xplus SigmaPk := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun p hp ↦ hK p hp.1⟩

/-- Monotonicity of $\Sigma_{\mathrm{pk}}$-informativity under inclusion of prior-knowledge sets. -/
theorem IsPkInformativeForStabilization.mono {Xminus : Matrix (Fin n) (Fin T) ℝ}
    {Uminus : Matrix (Fin m) (Fin T) ℝ} {Xplus : Matrix (Fin n) (Fin T) ℝ}
    {SigmaPk₁ SigmaPk₂ : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (hsub : SigmaPk₁ ⊆ SigmaPk₂)
    (h : IsPkInformativeForStabilization Xminus Uminus Xplus SigmaPk₂) :
    IsPkInformativeForStabilization Xminus Uminus Xplus SigmaPk₁ := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun p ⟨hpD, hp1⟩ ↦ hK p ⟨hpD, hsub hp1⟩⟩

end Informativity

/-! ### 3. Conjugation, block criteria, and canonical decompositions -/

section ConjugationAndBlocks

/-- Conjugation by an invertible matrix `P` preserves `Matrix.IsStabilizable`. -/
theorem isStabilizable_conj {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A P : Matrix n n ℝ} {B : Matrix n m ℝ} (hP : IsUnit P.det) :
    Matrix.IsStabilizable (P * A * P⁻¹) (P * B) ↔ Matrix.IsStabilizable A B := by
  simp only [← exists_isSchurStable_add_iff_isStabilizable]
  have h1 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have h2 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K * P, ?_⟩
    have heq : P * (A + B * (K * P)) * P⁻¹ = P * A * P⁻¹ + P * B * K := by
      rw [Matrix.mul_add, Matrix.add_mul]
      simp only [Matrix.mul_assoc]
      rw [h2, Matrix.mul_one]
    exact (Matrix.isSchurStable_conj hP).mp (heq ▸ hK)
  · rintro ⟨K, hK⟩
    refine ⟨K * P⁻¹, ?_⟩
    have heq : P * A * P⁻¹ + P * B * (K * P⁻¹) = P * (A + B * K) * P⁻¹ := by
      rw [Matrix.mul_add, Matrix.add_mul]
      simp only [Matrix.mul_assoc]
    rw [heq]
    exact (Matrix.isSchurStable_conj hP).mpr hK

/-- Conjugation by an invertible matrix `P` preserves `Matrix.IsControllable`. -/
theorem isControllable_conj {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A P : Matrix n n ℝ} {B : Matrix n m ℝ} (hP : IsUnit P.det) :
    Matrix.IsControllable (P * A * P⁻¹) (P * B) ↔ Matrix.IsControllable A B := by
  have h1 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have h2 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  have hpow : ∀ k : ℕ, (P * A * P⁻¹) ^ k * (P * B) = P * (A ^ k * B) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc (P * A * P⁻¹) ^ (k + 1) * (P * B)
          = (P * A * P⁻¹) * ((P * A * P⁻¹) ^ k * (P * B)) := by
            rw [pow_succ', Matrix.mul_assoc]
        _ = (P * A * P⁻¹) * (P * (A ^ k * B)) := by rw [ih]
        _ = P * A * (P⁻¹ * P) * (A ^ k * B) := by simp only [Matrix.mul_assoc]
        _ = P * (A * A ^ k * B) := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = P * (A ^ (k + 1) * B) := by rw [← pow_succ']
  let hlinEquiv : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) :=
    { toLinearMap := P.mulVecLin
      invFun := fun y ↦ P⁻¹ *ᵥ y
      left_inv := fun x ↦ by
        change P⁻¹ *ᵥ (P *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
      right_inv := fun y ↦ by
        change P *ᵥ (P⁻¹ *ᵥ y) = y
        rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec] }
  have hmap : Matrix.reachableSubmodule (P * A * P⁻¹) (P * B) =
      Submodule.map hlinEquiv.toLinearMap (Matrix.reachableSubmodule A B) := by
    rw [Matrix.reachableSubmodule_def, Matrix.reachableSubmodule_def, Submodule.map_iSup]
    refine iSup_congr fun k ↦ ?_
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, Matrix.mulVecLin_apply, hpow k]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨(A ^ k * B) *ᵥ u, ⟨u, rfl⟩, ?_⟩
      change P *ᵥ ((A ^ k * B) *ᵥ u) = (P * (A ^ k * B)) *ᵥ u
      rw [Matrix.mulVec_mulVec]
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨u, ?_⟩
      change (P * (A ^ k * B)) *ᵥ u = P *ᵥ ((A ^ k * B) *ᵥ u)
      rw [Matrix.mulVec_mulVec]
  rw [Matrix.isControllable_iff, Matrix.isControllable_iff, hmap]
  constructor
  · intro h
    ext v
    have hv : hlinEquiv v ∈ Submodule.map hlinEquiv.toLinearMap (Matrix.reachableSubmodule A B) :=
      h ▸ Submodule.mem_top
    obtain ⟨w, hw, hweq⟩ := Submodule.mem_map.mp hv
    have hvw : w = v := hlinEquiv.injective hweq
    simpa [hvw] using hw
  · intro h
    rw [h, Submodule.map_top, LinearMap.range_eq_top]
    exact hlinEquiv.surjective

/-- A block upper-triangular pair `(fromBlocks A₁₁ A₁₂ 0 A₂₂, fromRows B₁ 0)` is stabilizable
if and only if `(A₁₁, B₁)` is stabilizable and `A₂₂` is Schur stable. -/
theorem isStabilizable_fromBlocks_zero₂₁_zero {n₁ n₂ m : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype m]
    {A₁₁ : Matrix n₁ n₁ ℝ} {A₁₂ : Matrix n₁ n₂ ℝ} {A₂₂ : Matrix n₂ n₂ ℝ}
    {B₁ : Matrix n₁ m ℝ} :
    Matrix.IsStabilizable (Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂) (Matrix.fromRows B₁ 0) ↔
      Matrix.IsStabilizable A₁₁ B₁ ∧ A₂₂.IsSchurStable := by
  simp only [← exists_isSchurStable_add_iff_isStabilizable]
  constructor
  · rintro ⟨K, hK⟩
    let K₁ : Matrix m n₁ ℝ := K.toCols₁
    let K₂ : Matrix m n₂ ℝ := K.toCols₂
    have hKeq : K = Matrix.fromCols K₁ K₂ := (Matrix.fromCols_toCols K).symm
    have hblk : Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂ + Matrix.fromRows B₁ 0 * K =
        Matrix.fromBlocks (A₁₁ + B₁ * K₁) (A₁₂ + B₁ * K₂) 0 A₂₂ := by
      rw [hKeq, Matrix.fromRows_mul_fromCols, Matrix.zero_mul, Matrix.zero_mul,
        Matrix.fromBlocks_add, add_zero, add_zero]
    rw [hblk, Matrix.isSchurStable_fromBlocks_zero₂₁] at hK
    exact ⟨⟨K₁, hK.1⟩, hK.2⟩
  · rintro ⟨⟨K₁, hK₁⟩, hA₂₂⟩
    refine ⟨Matrix.fromCols K₁ 0, ?_⟩
    have hblk : Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂ +
          Matrix.fromRows B₁ 0 * Matrix.fromCols K₁ (0 : Matrix m n₂ ℝ) =
        Matrix.fromBlocks (A₁₁ + B₁ * K₁) A₁₂ 0 A₂₂ := by
      rw [Matrix.fromRows_mul_fromCols, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.fromBlocks_add, add_zero, add_zero, add_zero]
    rw [hblk, Matrix.isSchurStable_fromBlocks_zero₂₁]
    exact ⟨hK₁, hA₂₂⟩

/-- Block-partition equivalence `Fin r ⊕ Fin (n - r) ≃ Fin n` placing the first `r` coordinates
before the remaining `n - r` coordinates. -/
def kalmanCtrlBlockEquiv {n r : ℕ} (hr : r ≤ n) : Fin r ⊕ Fin (n - r) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hr))

/-- Left-summand evaluation of `kalmanCtrlBlockEquiv`. -/
@[simp]
theorem kalmanCtrlBlockEquiv_inl {n r : ℕ} (hr : r ≤ n) (i : Fin r) :
    kalmanCtrlBlockEquiv hr (Sum.inl i) =
      Fin.cast (Nat.add_sub_cancel' hr) (Fin.castAdd (n - r) i) := by
  rfl

/-- Right-summand evaluation of `kalmanCtrlBlockEquiv`. -/
@[simp]
theorem kalmanCtrlBlockEquiv_inr {n r : ℕ} (hr : r ≤ n) (j : Fin (n - r)) :
    kalmanCtrlBlockEquiv hr (Sum.inr j) =
      Fin.cast (Nat.add_sub_cancel' hr) (Fin.natAdd r j) := by
  rfl


/-- **Kalman controllable canonical decomposition**: for any `(A, B)` with
`n₁ = Matrix.controllabilityRank A B`, there exists an invertible change of basis
`T : Matrix (Fin n) (Fin n) ℝ` such that `T * A * T⁻¹` is block upper-triangular with controllable
pair `(A₁₁, B₁)` on `Fin n₁`, and the first `n₁` columns of `T⁻¹` form a basis of
`Matrix.reachableSubmodule A B` (while `T⁻¹ *ᵥ` on `Fin n₁ ⊕ Fin (n - n₁)` splits `ℝⁿ` into
`reachableSubmodule A B ⊕ S`). -/
theorem exists_kalman_controllable_decomposition {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    let n₁ := Matrix.controllabilityRank A B
    let e := kalmanCtrlBlockEquiv (by simpa using Matrix.controllabilityRank_le A B)
    ∃ (T : Matrix (Fin n) (Fin n) ℝ)
      (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
      (A₁₂ : Matrix (Fin n₁) (Fin (n - n₁)) ℝ)
      (A₂₂ : Matrix (Fin (n - n₁)) (Fin (n - n₁)) ℝ)
      (B₁ : Matrix (Fin n₁) (Fin m) ℝ),
      IsUnit T.det ∧
      (T * A * T⁻¹).submatrix e e = Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂ ∧
      (T * B).submatrix e id = Matrix.fromRows B₁ 0 ∧
      Matrix.IsControllable A₁₁ B₁ ∧
      (∀ i : Fin n₁, (T⁻¹).col (e (Sum.inl i)) ∈ Matrix.reachableSubmodule A B) ∧
      (∀ v ∈ Matrix.reachableSubmodule A B,
        ∀ j : Fin (n - n₁), (T *ᵥ v) (e (Sum.inr j)) = 0) := by
  classical
  intro n₁ e
  let R : Submodule ℝ (Fin n → ℝ) := Matrix.reachableSubmodule A B
  have hRdim : Module.finrank ℝ R = n₁ := by
    rw [show n₁ = Matrix.controllabilityRank A B from rfl,
      Matrix.controllabilityRank_def, Matrix.controllabilitySubspace_eq_reachableSubmodule]
  obtain ⟨S, hRS⟩ := Submodule.exists_isCompl R
  have hSdim : Module.finrank ℝ S = n - n₁ := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hRS
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hRdim] at hsum
    omega
  let bR : Module.Basis (Fin n₁) ℝ R := (Module.finBasis ℝ R).reindex (finCongr hRdim)
  let bS : Module.Basis (Fin (n - n₁)) ℝ S := (Module.finBasis ℝ S).reindex (finCongr hSdim)
  let eRS : (R × S) ≃ₗ[ℝ] (Fin n → ℝ) := Submodule.prodEquivOfIsCompl R S hRS
  let bSum : Module.Basis (Fin n₁ ⊕ Fin (n - n₁)) ℝ (Fin n → ℝ) := (bR.prod bS).map eRS
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) := bSum.reindex e
  let bStd : Module.Basis (Fin n) ℝ (Fin n → ℝ) := Pi.basisFun ℝ (Fin n)
  let T : Matrix (Fin n) (Fin n) ℝ := b.toMatrix bStd
  let Q : Matrix (Fin n) (Fin n) ℝ := bStd.toMatrix b
  have hTQ : T * Q = 1 := b.toMatrix_mul_toMatrix_flip bStd
  have hTdet : IsUnit T.det := Matrix.isUnit_det_of_right_inverse hTQ
  have hTinv : T⁻¹ = Q := Matrix.inv_eq_right_inv hTQ
  have hTAT : T * A * T⁻¹ = LinearMap.toMatrix b b A.mulVecLin := by
    have hAstd : LinearMap.toMatrix bStd bStd A.mulVecLin = A := by
      ext i j; simp [bStd]
    calc T * A * T⁻¹
        = b.toMatrix bStd * LinearMap.toMatrix bStd bStd A.mulVecLin * bStd.toMatrix b := by
          rw [hTinv, hAstd]
      _ = LinearMap.toMatrix b b A.mulVecLin :=
          basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b bStd b bStd A.mulVecLin
  have hTB : T * B = LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) b B.mulVecLin := by
    have hBstd : LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) bStd B.mulVecLin = B := by
      ext i j; simp [bStd]
    calc T * B = b.toMatrix bStd * LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) bStd B.mulVecLin := by
          rw [hBstd]
      _ = LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) b B.mulVecLin :=
          basis_toMatrix_mul_linearMap_toMatrix (Pi.basisFun ℝ (Fin m)) b bStd B.mulVecLin
  have hbSum_inl (i : Fin n₁) : bSum (Sum.inl i) ∈ R := by
    change eRS ((bR.prod bS) (Sum.inl i)) ∈ R
    simp [eRS, Module.Basis.prod, Submodule.coe_prodEquivOfIsCompl']
  have hbSum_repr_inr {v : Fin n → ℝ} (hv : v ∈ R) (j : Fin (n - n₁)) :
      bSum.repr v (Sum.inr j) = 0 := by
    change (bR.prod bS).repr (eRS.symm v) (Sum.inr j) = 0
    have heq : eRS.symm v = ((⟨v, hv⟩ : R), (0 : S)) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left R S hRS (⟨v, hv⟩ : R)
    rw [heq]
    simp [Module.Basis.prod_repr_inr]
  have hb_inl (i : Fin n₁) : b (e (Sum.inl i)) = bSum (Sum.inl i) := by simp [b]
  have hb_repr_inr (v : Fin n → ℝ) (j : Fin (n - n₁)) :
      b.repr v (e (Sum.inr j)) = bSum.repr v (Sum.inr j) := by simp [b]
  let Ablk : Matrix (Fin n₁ ⊕ Fin (n - n₁)) (Fin n₁ ⊕ Fin (n - n₁)) ℝ :=
    (T * A * T⁻¹).submatrix e e
  let Bblk : Matrix (Fin n₁ ⊕ Fin (n - n₁)) (Fin m) ℝ := (T * B).submatrix e id
  let A₁₁ := Ablk.toBlocks₁₁
  let A₁₂ := Ablk.toBlocks₁₂
  let A₂₂ := Ablk.toBlocks₂₂
  let B₁ := Bblk.toRows₁
  have hAblk_eq : Ablk = Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂ := by
    ext (i | j) (i' | j')
    · rfl
    · rfl
    · simp only [Ablk, Matrix.submatrix_apply, hTAT, LinearMap.toMatrix_apply,
        Matrix.mulVecLin_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      rw [hb_inl, hb_repr_inr]
      exact hbSum_repr_inr
        (Matrix.map_mulVecLin_reachableSubmodule_le A B ⟨bSum (Sum.inl i'), hbSum_inl i', rfl⟩) j
    · rfl
  have hBblk_eq : Bblk = Matrix.fromRows B₁ 0 := by
    ext (i | j) l
    · rfl
    · simp only [Bblk, Matrix.submatrix_apply, id_eq, hTB, LinearMap.toMatrix_apply,
        Matrix.mulVecLin_apply, Matrix.fromRows_apply_inr, Matrix.zero_apply]
      rw [Pi.basisFun_apply]
      have hBl : B *ᵥ Pi.single l (1 : ℝ) ∈ R := Matrix.mulVec_mem_reachableSubmodule A B _
      rw [hb_repr_inr]
      exact hbSum_repr_inr hBl j
  have hpow_blk : ∀ k : ℕ, Ablk ^ k * Bblk = Matrix.fromRows (A₁₁ ^ k * B₁) 0 := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, Matrix.one_mul, hBblk_eq, pow_zero, Matrix.one_mul]
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, hAblk_eq, Matrix.fromBlocks_mul_fromRows]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]
      rw [← Matrix.mul_assoc, ← pow_succ']
  have hb_mulVec : ∀ w : Fin n → ℝ, T *ᵥ w = b.repr w := by
    intro w
    have hw : (bStd.repr w : Fin n → ℝ) = w := by
      ext p; simp [bStd, Pi.basisFun_repr]
    simpa [T, hw] using bStd.toMatrix_mulVec_repr b w
  have hCtrl_A11 : Matrix.IsControllable A₁₁ B₁ := by
    rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro x₁
    let v : Fin n → ℝ := ∑ i : Fin n₁, x₁ i • bSum (Sum.inl i)
    have hvR : v ∈ R := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hbSum_inl i)
    obtain ⟨N, u, hu⟩ :=
      Matrix.mem_reachableSubmodule_iff_exists_control.mp hvR
    have hsum : v = ∑ k ∈ Finset.range N, (A ^ (N - 1 - k) * B) *ᵥ u k := by
      rw [← hu, Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero, zero_add]
    have hTsum : (T *ᵥ v) ∘ e ∘ Sum.inl =
        ∑ k ∈ Finset.range N, (A₁₁ ^ (N - 1 - k) * B₁) *ᵥ u k := by
      have hTv : T *ᵥ v =
          ∑ k ∈ Finset.range N, ((T * A * T⁻¹) ^ (N - 1 - k) * (T * B)) *ᵥ u k := by
        rw [hsum, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hpowT : (T * A * T⁻¹) ^ (N - 1 - k) * (T * B) =
            T * (A ^ (N - 1 - k) * B) := by
          have hTinvT : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hTdet
          clear hsum hu hvR v x₁ hBblk_eq hAblk_eq hpow_blk hb_mulVec
          induction (N - 1 - k) with
          | zero => simp
          | succ t ih =>
            calc (T * A * T⁻¹) ^ (t + 1) * (T * B)
                = (T * A * T⁻¹) * ((T * A * T⁻¹) ^ t * (T * B)) := by
                  rw [pow_succ', Matrix.mul_assoc]
              _ = (T * A * T⁻¹) * (T * (A ^ t * B)) := by rw [ih]
              _ = T * A * (T⁻¹ * T) * (A ^ t * B) := by simp only [Matrix.mul_assoc]
              _ = T * (A * A ^ t * B) := by
                  rw [hTinvT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = T * (A ^ (t + 1) * B) := by rw [← pow_succ']
        rw [hpowT]
        exact Matrix.mulVec_mulVec (u k) T (A ^ (N - 1 - k) * B)
      ext i
      have hTi := congrFun hTv (e (Sum.inl i))
      have hsub_pow : ∀ j : ℕ,
          (((T * A * T⁻¹) ^ j * (T * B)).submatrix e id) = Ablk ^ j * Bblk := by
        intro j
        have hpow_sub : ((T * A * T⁻¹) ^ j).submatrix e e = Ablk ^ j := by
          clear hsum hu hvR v x₁ hTv hTi hBblk_eq hAblk_eq hpow_blk hb_mulVec
          induction j with
          | zero => simp [Matrix.submatrix_one_equiv]
          | succ j ih =>
            rw [pow_succ', pow_succ', ← ih]
            ext p q
            simp only [Matrix.submatrix_apply, Matrix.mul_apply]
            exact (Equiv.sum_comp e _).symm
        rw [← hpow_sub]
        ext p l
        simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Bblk]
        exact (Equiv.sum_comp e _).symm
      rw [Function.comp_apply, Function.comp_apply, hTi, Finset.sum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hleft :
          (((T * A * T⁻¹) ^ (N - 1 - k) * (T * B)) *ᵥ u k) (e (Sum.inl i)) =
            ((((T * A * T⁻¹) ^ (N - 1 - k) * (T * B)).submatrix e id) *ᵥ u k) (Sum.inl i) :=
        rfl
      rw [hleft, hsub_pow (N - 1 - k), hpow_blk (N - 1 - k)]
      rfl
    have hx₁_eq : x₁ = (T *ᵥ v) ∘ e ∘ Sum.inl := by
      ext i
      rw [Function.comp_apply, Function.comp_apply, hb_mulVec v]
      have hrepr_v : b.repr v =
          ∑ c : Fin n₁, x₁ c • b.repr (b (e (Sum.inl c))) := by
        dsimp [v]
        simp only [map_sum, map_smul, hb_inl]
      rw [hrepr_v]
      have hsum_eval : ∀ s : Finset (Fin n₁),
          (∑ c ∈ s, x₁ c • b.repr (b (e (Sum.inl c)))) (e (Sum.inl i)) =
            ∑ c ∈ s, x₁ c * (b.repr (b (e (Sum.inl c)))) (e (Sum.inl i)) := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | @insert c s hcs ih =>
          rw [Finset.sum_insert hcs, Finset.sum_insert hcs, Finsupp.coe_add, Pi.add_apply, ih,
            Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [hsum_eval Finset.univ]
      simp [Module.Basis.repr_self, Finsupp.single_apply]
    rw [hx₁_eq, hTsum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    exact Matrix.pow_mul_mulVec_mem_reachableSubmodule A₁₁ B₁ (N - 1 - k) (u k)
  refine ⟨T, A₁₁, A₁₂, A₂₂, B₁, hTdet, hAblk_eq, hBblk_eq, hCtrl_A11, ?_, ?_⟩
  · intro i
    have hcol : (T⁻¹).col (e (Sum.inl i)) = b (e (Sum.inl i)) := by
      ext k
      rw [Matrix.col_apply, hTinv]
      change bStd.toMatrix b k (e (Sum.inl i)) = b (e (Sum.inl i)) k
      rw [bStd.toMatrix_apply, Pi.basisFun_repr]
    rw [hcol, hb_inl]
    exact hbSum_inl i
  · intro v hv j
    rw [hb_mulVec v, hb_repr_inr]
    exact hbSum_repr_inr hv j

/-- State-space rank decomposition: for any matrix `Xminus : Matrix (Fin n) (Fin T) ℝ` with
`r = Xminus.rank`, there exist an invertible `S : Matrix (Fin n) (Fin n) ℝ` and a full-row-rank
matrix `XhatMinus : Matrix (Fin r) (Fin T) ℝ` (`XhatMinus.rank = r`) such that
`(S * Xminus).submatrix (kalmanCtrlBlockEquiv _) id = fromRows XhatMinus 0`. -/
theorem exists_rowSpace_decomp {n T : ℕ} (Xminus : Matrix (Fin n) (Fin T) ℝ) :
    let r := Xminus.rank
    let e := kalmanCtrlBlockEquiv (by simpa using Xminus.rank_le_card_height)
    ∃ (S : Matrix (Fin n) (Fin n) ℝ) (XhatMinus : Matrix (Fin r) (Fin T) ℝ),
      IsUnit S.det ∧
      XhatMinus.rank = r ∧
      (S * Xminus).submatrix e id = Matrix.fromRows XhatMinus 0 := by
  classical
  intro r e
  let V : Submodule ℝ (Fin n → ℝ) := LinearMap.range Xminus.mulVecLin
  have hVdim : Module.finrank ℝ V = r := rfl
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  have hWdim : Module.finrank ℝ W = n - r := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hVW
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hVdim] at hsum
    omega
  let bV : Module.Basis (Fin r) ℝ V := (Module.finBasis ℝ V).reindex (finCongr hVdim)
  let bW : Module.Basis (Fin (n - r)) ℝ W := (Module.finBasis ℝ W).reindex (finCongr hWdim)
  let eVW : (V × W) ≃ₗ[ℝ] (Fin n → ℝ) := Submodule.prodEquivOfIsCompl V W hVW
  let bSum : Module.Basis (Fin r ⊕ Fin (n - r)) ℝ (Fin n → ℝ) := (bV.prod bW).map eVW
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) := bSum.reindex e
  let bStd : Module.Basis (Fin n) ℝ (Fin n → ℝ) := Pi.basisFun ℝ (Fin n)
  let S : Matrix (Fin n) (Fin n) ℝ := b.toMatrix bStd
  let Q : Matrix (Fin n) (Fin n) ℝ := bStd.toMatrix b
  have hSQ : S * Q = 1 := b.toMatrix_mul_toMatrix_flip bStd
  have hQS : Q * S = 1 := bStd.toMatrix_mul_toMatrix_flip b
  have hSdet : IsUnit S.det := Matrix.isUnit_det_of_right_inverse hSQ
  have hSX : S * Xminus = LinearMap.toMatrix (Pi.basisFun ℝ (Fin T)) b Xminus.mulVecLin := by
    have hXstd : LinearMap.toMatrix (Pi.basisFun ℝ (Fin T)) bStd Xminus.mulVecLin = Xminus := by
      ext i j; simp [bStd]
    calc S * Xminus =
          b.toMatrix bStd * LinearMap.toMatrix (Pi.basisFun ℝ (Fin T)) bStd Xminus.mulVecLin := by
          rw [hXstd]
      _ = LinearMap.toMatrix (Pi.basisFun ℝ (Fin T)) b Xminus.mulVecLin :=
          basis_toMatrix_mul_linearMap_toMatrix (Pi.basisFun ℝ (Fin T)) b bStd Xminus.mulVecLin
  have hbSum_repr_inr {v : Fin n → ℝ} (hv : v ∈ V) (j : Fin (n - r)) :
      bSum.repr v (Sum.inr j) = 0 := by
    change (bV.prod bW).repr (eVW.symm v) (Sum.inr j) = 0
    have heq : eVW.symm v = ((⟨v, hv⟩ : V), (0 : W)) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left V W hVW (⟨v, hv⟩ : V)
    rw [heq]
    simp [Module.Basis.prod_repr_inr]
  let SXblk : Matrix (Fin r ⊕ Fin (n - r)) (Fin T) ℝ := (S * Xminus).submatrix e id
  let XhatMinus : Matrix (Fin r) (Fin T) ℝ := SXblk.toRows₁
  have hSXblk : SXblk = Matrix.fromRows XhatMinus 0 := by
    ext (i | j) t
    · rfl
    · simp only [SXblk, Matrix.submatrix_apply, id_eq, hSX, LinearMap.toMatrix_apply,
        Matrix.mulVecLin_apply, Matrix.fromRows_apply_inr, Matrix.zero_apply]
      rw [Pi.basisFun_apply]
      have hXt : Xminus *ᵥ Pi.single t (1 : ℝ) ∈ V := ⟨Pi.single t 1, rfl⟩
      have hbrepr : b.repr (Xminus *ᵥ Pi.single t 1) (e (Sum.inr j)) =
          bSum.repr (Xminus *ᵥ Pi.single t 1) (Sum.inr j) := by simp [b]
      rw [hbrepr]
      exact hbSum_repr_inr hXt j
  have hSX_rank : SXblk.rank = r := by
    let eS : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
      { toLinearMap := S.mulVecLin
        invFun := fun y ↦ Q *ᵥ y
        left_inv := fun x ↦ by
          change Q *ᵥ (S *ᵥ x) = x
          rw [Matrix.mulVec_mulVec, hQS, Matrix.one_mulVec]
        right_inv := fun y ↦ by
          change S *ᵥ (Q *ᵥ y) = y
          rw [Matrix.mulVec_mulVec, hSQ, Matrix.one_mulVec] }
    have hmul_rank : (S * Xminus).rank = Xminus.rank := by
      rw [Matrix.rank, Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp]
      exact LinearEquiv.finrank_map_eq eS _
    have hsub_rank : SXblk.rank = (S * Xminus).rank := by
      rw [← Matrix.rank_transpose, ← Matrix.rank_transpose (S * Xminus)]
      change (Matrix.submatrix (S * Xminus) e id)ᵀ.rank = (S * Xminus)ᵀ.rank
      rw [Matrix.transpose_submatrix]
      have hrng : LinearMap.range ((S * Xminus)ᵀ.submatrix id e).mulVecLin =
          LinearMap.range (S * Xminus)ᵀ.mulVecLin := by
        ext w
        simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
        constructor
        · rintro ⟨z, rfl⟩
          refine ⟨z ∘ e.symm, ?_⟩
          ext k
          simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
          calc ∑ i : Fin n, (S * Xminus)ᵀ k i * z (e.symm i)
              = ∑ i : Fin r ⊕ Fin (n - r), (S * Xminus)ᵀ k (e i) * z (e.symm (e i)) :=
                (Equiv.sum_comp e fun i ↦ (S * Xminus)ᵀ k i * z (e.symm i)).symm
            _ = ∑ i : Fin r ⊕ Fin (n - r), (S * Xminus)ᵀ k (e i) * z i := by
                refine Finset.sum_congr rfl fun i _ ↦ by simp
        · rintro ⟨z, rfl⟩
          refine ⟨z ∘ e, ?_⟩
          ext k
          simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
          exact Equiv.sum_comp e fun i ↦ (S * Xminus)ᵀ k i * z i
      rw [Matrix.rank, Matrix.rank, hrng]
    exact hsub_rank.trans hmul_rank
  have hXhat_rank : XhatMinus.rank = r := by
    have h0 : XhatMinus.rank =
        (Matrix.fromRows XhatMinus (0 : Matrix (Fin (n - r)) (Fin T) ℝ)).rank := by
      rw [← Matrix.rank_transpose XhatMinus,
        ← Matrix.rank_transpose (Matrix.fromRows XhatMinus (0 : Matrix (Fin (n - r)) (Fin T) ℝ)),
        Matrix.transpose_fromRows, Matrix.transpose_zero, Matrix.rank_fromCols_zero_right]
    rw [h0, ← hSXblk, hSX_rank]
  exact ⟨S, XhatMinus, hSdet, hXhat_rank, hSXblk⟩

end ConjugationAndBlocks

end Papers.arxiv_2510_25452

