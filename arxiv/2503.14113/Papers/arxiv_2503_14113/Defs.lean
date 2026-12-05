module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Harms, Michael Herty, Chiara
   Segala, Eva Zerz, "Sparse control in microscopic and mean-field leader-follower models",
   arXiv:2503.14113, https://arxiv.org/abs/2503.14113. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Tactic.Positivity

/-!
# Microscopic, Linearized, and Leader-Follower Definitions

Foundational definitions and API for microscopic multi-agent consensus dynamics, linearized
feedback stabilization matrices, and microscopic leader-follower sparse control models.

## Main declarations

- **Interaction kernels**:
  - `Papers.arxiv_2503_14113.IsSymmetricKernel`
  - `Papers.arxiv_2503_14113.IsPosOffDiagKernel`
  - `Papers.arxiv_2503_14113.cuckerSmaleAttractionKernel`
- **Microscopic consensus dynamics**:
  - `Papers.arxiv_2503_14113.consensusState`
  - `Papers.arxiv_2503_14113.interactionField`
  - `Papers.arxiv_2503_14113.meanFeedback`
  - `Papers.arxiv_2503_14113.IsMicroControlledSol`
  - `Papers.arxiv_2503_14113.IsMicroFeedbackSol`
  - `Papers.arxiv_2503_14113.microLyapunov`
- **Linearization and stabilization matrices**:
  - `Papers.arxiv_2503_14113.consensusLaplacian`
  - `Papers.arxiv_2503_14113.inputMatrix`
  - `Papers.arxiv_2503_14113.feedbackMatrix`
  - `Papers.arxiv_2503_14113.controlledMatrix`
  - `Papers.arxiv_2503_14113.IsHurwitzMatrix`
  - `Papers.arxiv_2503_14113.IsStabilizablePair`
- **Microscopic leader-follower model**:
  - `Papers.arxiv_2503_14113.IsLeaderFollowerMicroSol`
  - `Papers.arxiv_2503_14113.followerLyapunov`
  - `Papers.arxiv_2503_14113.leaderLyapunov`
  - `Papers.arxiv_2503_14113.followerMean`
  - `Papers.arxiv_2503_14113.leaderMean`

## Source correspondence

Formalizes the finite-dimensional definitions from `main.tex`
(`arXiv:2503.14113`, v1):
- Section 2: Eq. (1), Assumption 2.1
- Section 2.1: Eq. (2), Eq. (4), Eq. (5), Eq. (6)
- Section 3: Eq. (8)
- Section 4: Assumption 4.1, microscopic Lyapunov functionals
- Section 5: Cucker--Smale attraction kernel
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2503_14113

/-! ### 1. Interaction kernels -/

section Kernels

/-- A two-variable real interaction kernel `P` is symmetric if `P x y = P y x` for all
`x, y : ℝ`. -/
def IsSymmetricKernel (P : ℝ → ℝ → ℝ) : Prop := ∀ x y, P x y = P y x

/-- Definitional equality for `IsSymmetricKernel`. -/
theorem isSymmetricKernel_def (P : ℝ → ℝ → ℝ) :
    IsSymmetricKernel P = ∀ x y, P x y = P y x := rfl

/-- Characterization of `IsSymmetricKernel`. -/
theorem isSymmetricKernel_iff (P : ℝ → ℝ → ℝ) :
    IsSymmetricKernel P ↔ ∀ x y, P x y = P y x := Iff.rfl

/-- Symmetry evaluation for a symmetric interaction kernel. -/
theorem IsSymmetricKernel.symm {P : ℝ → ℝ → ℝ} (hP : IsSymmetricKernel P) (x y : ℝ) :
    P x y = P y x := hP x y

/-- An interaction kernel `P` is nonnegative everywhere and strictly positive off the diagonal. -/
def IsPosOffDiagKernel (P : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y, 0 ≤ P x y) ∧ (∀ x y, x ≠ y → 0 < P x y)

/-- Definitional equality for `IsPosOffDiagKernel`. -/
theorem isPosOffDiagKernel_def (P : ℝ → ℝ → ℝ) :
    IsPosOffDiagKernel P = ((∀ x y, 0 ≤ P x y) ∧ (∀ x y, x ≠ y → 0 < P x y)) := rfl

/-- Characterization of `IsPosOffDiagKernel`. -/
theorem isPosOffDiagKernel_iff (P : ℝ → ℝ → ℝ) :
    IsPosOffDiagKernel P ↔ (∀ x y, 0 ≤ P x y) ∧ (∀ x y, x ≠ y → 0 < P x y) := Iff.rfl

/-- Nonnegativity of a kernel satisfying `IsPosOffDiagKernel`. -/
theorem IsPosOffDiagKernel.nonneg {P : ℝ → ℝ → ℝ} (hP : IsPosOffDiagKernel P) (x y : ℝ) :
    0 ≤ P x y := hP.1 x y

/-- Strict positivity off the diagonal for `IsPosOffDiagKernel`. -/
theorem IsPosOffDiagKernel.pos_of_ne {P : ℝ → ℝ → ℝ} (hP : IsPosOffDiagKernel P)
    {x y : ℝ} (hxy : x ≠ y) : 0 < P x y := hP.2 x y hxy

/-- The Cucker--Smale-type attraction kernel `pBar / (1 + (x - y) ^ 2) ^ 2` with maximum
attraction strength `pBar`. -/
def cuckerSmaleAttractionKernel (pBar x y : ℝ) : ℝ := pBar / (1 + (x - y) ^ 2) ^ 2

/-- Definitional equality for `cuckerSmaleAttractionKernel`. -/
theorem cuckerSmaleAttractionKernel_def (pBar x y : ℝ) :
    cuckerSmaleAttractionKernel pBar x y = pBar / (1 + (x - y) ^ 2) ^ 2 := rfl

/-- Pointwise evaluation of `cuckerSmaleAttractionKernel`. -/
@[simp]
theorem cuckerSmaleAttractionKernel_apply (pBar x y : ℝ) :
    cuckerSmaleAttractionKernel pBar x y = pBar / (1 + (x - y) ^ 2) ^ 2 := rfl

/-- Value of the Cucker--Smale attraction kernel on the diagonal `x = y`. -/
theorem cuckerSmaleAttractionKernel_self (pBar x : ℝ) :
    cuckerSmaleAttractionKernel pBar x x = pBar := by simp

/-- The Cucker--Smale attraction kernel is symmetric for every `pBar : ℝ`. -/
theorem isSymmetricKernel_cuckerSmaleAttractionKernel (pBar : ℝ) :
    IsSymmetricKernel (cuckerSmaleAttractionKernel pBar) := by
  intro x y; simp only [cuckerSmaleAttractionKernel_apply]; ring_nf

/-- When `0 < pBar`, the Cucker--Smale attraction kernel is strictly positive everywhere. -/
theorem cuckerSmaleAttractionKernel_pos {pBar : ℝ} (hp : 0 < pBar) (x y : ℝ) :
    0 < cuckerSmaleAttractionKernel pBar x y := by
  rw [cuckerSmaleAttractionKernel_apply]; positivity

/-- When `0 < pBar`, the Cucker--Smale attraction kernel is nonnegative and strictly positive off
the diagonal. -/
theorem isPosOffDiagKernel_cuckerSmaleAttractionKernel {pBar : ℝ} (hp : 0 < pBar) :
    IsPosOffDiagKernel (cuckerSmaleAttractionKernel pBar) :=
  ⟨fun x y ↦ (cuckerSmaleAttractionKernel_pos hp x y).le,
    fun x y _ ↦ cuckerSmaleAttractionKernel_pos hp x y⟩

end Kernels

/-! ### 2. Microscopic dynamics -/

section Microscopic

/-- The consensus state in `Fin N → ℝ` with every agent at position `c`. -/
def consensusState (N : ℕ) (c : ℝ) : Fin N → ℝ := fun _ ↦ c

/-- Definitional equality for `consensusState`. -/
theorem consensusState_def (N : ℕ) (c : ℝ) : consensusState N c = fun _ ↦ c := rfl

/-- Coordinate evaluation of `consensusState`. -/
@[simp]
theorem consensusState_apply (N : ℕ) (c : ℝ) (i : Fin N) : consensusState N c i = c := rfl

/-- The nonlinear pairwise interaction field acting on agent `i` in state `x : Fin N → ℝ` with
kernel `P`. -/
def interactionField (P : ℝ → ℝ → ℝ) (N : ℕ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  (1 / (N : ℝ)) * ∑ j : Fin N, P (x i) (x j) * (x j - x i)

/-- Definitional equality for `interactionField`. -/
theorem interactionField_def (P : ℝ → ℝ → ℝ) (N : ℕ) (x : Fin N → ℝ) (i : Fin N) :
    interactionField P N x i = (1 / (N : ℝ)) * ∑ j : Fin N, P (x i) (x j) * (x j - x i) := rfl

/-- Evaluation of `interactionField`. -/
@[simp]
theorem interactionField_apply (P : ℝ → ℝ → ℝ) (N : ℕ) (x : Fin N → ℝ) (i : Fin N) :
    interactionField P N x i = (1 / (N : ℝ)) * ∑ j : Fin N, P (x i) (x j) * (x j - x i) := rfl

/-- Every consensus state is an equilibrium of the interaction field. -/
theorem interactionField_consensusState (P : ℝ → ℝ → ℝ) (N : ℕ) (c : ℝ) (i : Fin N) :
    interactionField P N (consensusState N c) i = 0 := by simp

/-- For a constant kernel `fun _ _ ↦ pBar`, the interaction field factors out `pBar / N`. -/
theorem interactionField_const_kernel (pBar : ℝ) (N : ℕ) (x : Fin N → ℝ) (i : Fin N) :
    interactionField (fun _ _ ↦ pBar) N x i =
      (pBar / (N : ℝ)) * ∑ j : Fin N, (x j - x i) := by
  rw [interactionField_apply, ← Finset.mul_sum]; ring

/-- The linear state feedback control `k * ((1 / N) * ∑ j, x j - c)` driving the mean state toward
the target `c`. -/
def meanFeedback (N : ℕ) (k c : ℝ) (x : Fin N → ℝ) : ℝ :=
  k * ((1 / (N : ℝ)) * ∑ j : Fin N, x j - c)

/-- Definitional equality for `meanFeedback`. -/
theorem meanFeedback_def (N : ℕ) (k c : ℝ) (x : Fin N → ℝ) :
    meanFeedback N k c x = k * ((1 / (N : ℝ)) * ∑ j : Fin N, x j - c) := rfl

/-- For `0 < N`, `meanFeedback` can be written as a scaled sum of centered positions `x j - c`. -/
theorem meanFeedback_eq_sum_sub {N : ℕ} (hN : 0 < N) (k c : ℝ) (x : Fin N → ℝ) :
    meanFeedback N k c x = k * ((1 / (N : ℝ)) * ∑ j : Fin N, (x j - c)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [meanFeedback_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- For `0 < N`, the mean feedback vanishes at the consensus state `consensusState N c`. -/
@[simp]
theorem meanFeedback_consensusState {N : ℕ} (hN : 0 < N) (k c : ℝ) :
    meanFeedback N k c (consensusState N c) = 0 := by
  rw [meanFeedback_eq_sum_sub hN]
  simp

/-- A trajectory `x : ℝ → Fin N → ℝ` is a global controlled microscopic solution for kernel `P`,
input weights `b`, and control signal `u` if each coordinate satisfies the ODE everywhere on `ℝ`. -/
def IsMicroControlledSol (P : ℝ → ℝ → ℝ) (N : ℕ) (b : Fin N → ℝ) (u : ℝ → ℝ)
    (x : ℝ → Fin N → ℝ) : Prop :=
  ∀ t : ℝ, ∀ i : Fin N,
    HasDerivAt (fun s ↦ x s i) (interactionField P N (x t) i + b i * u t) t

/-- Definitional equality for `IsMicroControlledSol`. -/
theorem isMicroControlledSol_def (P : ℝ → ℝ → ℝ) (N : ℕ) (b : Fin N → ℝ) (u : ℝ → ℝ)
    (x : ℝ → Fin N → ℝ) :
    IsMicroControlledSol P N b u x =
      ∀ t : ℝ, ∀ i : Fin N,
        HasDerivAt (fun s ↦ x s i) (interactionField P N (x t) i + b i * u t) t :=
  rfl

/-- Characterization of `IsMicroControlledSol`. -/
theorem isMicroControlledSol_iff (P : ℝ → ℝ → ℝ) (N : ℕ) (b : Fin N → ℝ) (u : ℝ → ℝ)
    (x : ℝ → Fin N → ℝ) :
    IsMicroControlledSol P N b u x ↔
      ∀ t : ℝ, ∀ i : Fin N,
        HasDerivAt (fun s ↦ x s i) (interactionField P N (x t) i + b i * u t) t :=
  Iff.rfl

/-- Derivative identity for an agent in a controlled microscopic solution. -/
theorem IsMicroControlledSol.hasDerivAt {P : ℝ → ℝ → ℝ} {N : ℕ} {b : Fin N → ℝ} {u : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} (hx : IsMicroControlledSol P N b u x) (t : ℝ) (i : Fin N) :
    HasDerivAt (fun s ↦ x s i) (interactionField P N (x t) i + b i * u t) t :=
  hx t i

/-- A trajectory `x : ℝ → Fin N → ℝ` is a global closed-loop microscopic solution under the mean
feedback control `meanFeedback N k c`. -/
def IsMicroFeedbackSol (P : ℝ → ℝ → ℝ) (N : ℕ) (b : Fin N → ℝ) (k c : ℝ)
    (x : ℝ → Fin N → ℝ) : Prop :=
  IsMicroControlledSol P N b (fun t ↦ meanFeedback N k c (x t)) x

/-- Definitional equality for `IsMicroFeedbackSol`. -/
theorem isMicroFeedbackSol_def (P : ℝ → ℝ → ℝ) (N : ℕ) (b : Fin N → ℝ) (k c : ℝ)
    (x : ℝ → Fin N → ℝ) :
    IsMicroFeedbackSol P N b k c x =
      IsMicroControlledSol P N b (fun t ↦ meanFeedback N k c (x t)) x :=
  rfl

/-- Characterization of `IsMicroFeedbackSol` in terms of coordinate derivatives. -/
theorem isMicroFeedbackSol_iff (P : ℝ → ℝ → ℝ) (N : ℕ) (b : Fin N → ℝ) (k c : ℝ)
    (x : ℝ → Fin N → ℝ) :
    IsMicroFeedbackSol P N b k c x ↔
      ∀ t : ℝ, ∀ i : Fin N,
        HasDerivAt (fun s ↦ x s i)
          (interactionField P N (x t) i + b i * meanFeedback N k c (x t)) t :=
  Iff.rfl

/-- Derivative identity for an agent in a closed-loop feedback microscopic solution. -/
theorem IsMicroFeedbackSol.hasDerivAt {P : ℝ → ℝ → ℝ} {N : ℕ} {b : Fin N → ℝ} {k c : ℝ}
    {x : ℝ → Fin N → ℝ} (hx : IsMicroFeedbackSol P N b k c x) (t : ℝ) (i : Fin N) :
    HasDerivAt (fun s ↦ x s i)
      (interactionField P N (x t) i + b i * meanFeedback N k c (x t)) t :=
  hx t i

/-- The microscopic Lyapunov functional `(1 / N) * ∑ i, (x i - c) ^ 2` measuring average squared
deviation from the target `c`. -/
def microLyapunov (N : ℕ) (c : ℝ) (x : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (x i - c) ^ 2

/-- Definitional equality for `microLyapunov`. -/
theorem microLyapunov_def (N : ℕ) (c : ℝ) (x : Fin N → ℝ) :
    microLyapunov N c x = (1 / (N : ℝ)) * ∑ i : Fin N, (x i - c) ^ 2 :=
  rfl

/-- The microscopic Lyapunov functional is always nonnegative. -/
theorem microLyapunov_nonneg (N : ℕ) (c : ℝ) (x : Fin N → ℝ) :
    0 ≤ microLyapunov N c x := by
  rw [microLyapunov_def]
  positivity

/-- For `0 < N`, the microscopic Lyapunov functional vanishes if and only if the state equals
`consensusState N c`. -/
theorem microLyapunov_eq_zero_iff {N : ℕ} (hN : 0 < N) {c : ℝ} {x : Fin N → ℝ} :
    microLyapunov N c x = 0 ↔ x = consensusState N c := by
  have hinv : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  rw [microLyapunov_def, mul_eq_zero, or_iff_right hinv.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (x i - c))]
  constructor
  · intro h
    ext i
    have hi : (x i - c) ^ 2 = 0 := h i (Finset.mem_univ i)
    rw [consensusState_apply]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  · intro h i _
    rw [h, consensusState_apply, sub_self, sq, mul_zero]

/-- The microscopic Lyapunov functional vanishes at the consensus state `consensusState N c`. -/
@[simp]
theorem microLyapunov_consensusState (N : ℕ) (c : ℝ) :
    microLyapunov N c (consensusState N c) = 0 := by
  simp [microLyapunov_def]

end Microscopic

/-! ### 3. Linearization and stabilization matrices -/

section Linearization

/-- The linearized consensus Laplacian matrix `-pBar • 1 + (pBar / N) • 1_{N × N}`. -/
def consensusLaplacian (pBar : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  -pBar • (1 : Matrix (Fin N) (Fin N) ℝ) + (pBar / (N : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ))

/-- Definitional equality for `consensusLaplacian`. -/
theorem consensusLaplacian_def (pBar : ℝ) (N : ℕ) :
    consensusLaplacian pBar N =
      -pBar • (1 : Matrix (Fin N) (Fin N) ℝ) +
        (pBar / (N : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ)) :=
  rfl

/-- Diagonal entry of `consensusLaplacian`. -/
@[simp]
theorem consensusLaplacian_apply_diag (pBar : ℝ) {N : ℕ} (i : Fin N) :
    consensusLaplacian pBar N i i = -pBar + pBar / (N : ℝ) := by
  simp [consensusLaplacian_def]

/-- Off-diagonal entry of `consensusLaplacian`. -/
@[simp]
theorem consensusLaplacian_apply_ne (pBar : ℝ) {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    consensusLaplacian pBar N i j = pBar / (N : ℝ) := by
  simp [consensusLaplacian_def, hij]

/-- General entrywise formula for `consensusLaplacian`. -/
theorem consensusLaplacian_apply (pBar : ℝ) {N : ℕ} (i j : Fin N) :
    consensusLaplacian pBar N i j =
      if i = j then -pBar + pBar / (N : ℝ) else pBar / (N : ℝ) := by
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- The consensus Laplacian matrix is symmetric. -/
theorem isSymm_consensusLaplacian (pBar : ℝ) (N : ℕ) :
    (consensusLaplacian pBar N).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Action of `consensusLaplacian` on a vector `x : Fin N → ℝ`. -/
theorem consensusLaplacian_mulVec_apply (pBar : ℝ) {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    (consensusLaplacian pBar N *ᵥ x) i = -pBar * x i + (pBar / (N : ℝ)) * ∑ j : Fin N, x j := by
  rw [consensusLaplacian_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Matrix.mulVec, dotProduct]
  simp only [Matrix.of_apply, one_mul, Finset.mul_sum]

/-- Every consensus state lies in the kernel of `consensusLaplacian`. -/
theorem consensusLaplacian_mulVec_consensusState (pBar : ℝ) (N : ℕ) (c : ℝ) :
    consensusLaplacian pBar N *ᵥ consensusState N c = 0 := by
  ext i
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  rw [consensusLaplacian_mulVec_apply]
  simp only [consensusState_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Pi.zero_apply]
  field_simp
  ring

/-- For a constant kernel `fun _ _ ↦ pBar`, `interactionField` equals the action of
`consensusLaplacian`. -/
theorem interactionField_const_kernel_eq_mulVec (pBar : ℝ) (N : ℕ) (x : Fin N → ℝ)
    (i : Fin N) :
    interactionField (fun _ _ ↦ pBar) N x i = (consensusLaplacian pBar N *ᵥ x) i := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  rw [interactionField_const_kernel, consensusLaplacian_mulVec_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The control input column matrix `N × 1` formed from the weight vector `b : Fin N → ℝ`. -/
def inputMatrix (N : ℕ) (b : Fin N → ℝ) : Matrix (Fin N) (Fin 1) ℝ :=
  Matrix.replicateCol (Fin 1) b

/-- Definitional equality for `inputMatrix`. -/
theorem inputMatrix_def (N : ℕ) (b : Fin N → ℝ) :
    inputMatrix N b = Matrix.replicateCol (Fin 1) b :=
  rfl

/-- Entrywise evaluation of `inputMatrix`. -/
@[simp]
theorem inputMatrix_apply (N : ℕ) (b : Fin N → ℝ) (i : Fin N) (j : Fin 1) :
    inputMatrix N b i j = b i :=
  rfl

/-- The `1 × N` mean-state feedback matrix with all entries equal to `k / N`. -/
def feedbackMatrix (N : ℕ) (k : ℝ) : Matrix (Fin 1) (Fin N) ℝ :=
  Matrix.of (fun _ _ ↦ k / (N : ℝ))

/-- Definitional equality for `feedbackMatrix`. -/
theorem feedbackMatrix_def (N : ℕ) (k : ℝ) :
    feedbackMatrix N k = Matrix.of (fun _ _ ↦ k / (N : ℝ)) :=
  rfl

/-- Entrywise evaluation of `feedbackMatrix`. -/
@[simp]
theorem feedbackMatrix_apply (N : ℕ) (k : ℝ) (i : Fin 1) (j : Fin N) :
    feedbackMatrix N k i j = k / (N : ℝ) :=
  rfl

/-- For `0 < N`, multiplying `feedbackMatrix N k` by `x - consensusState N c` evaluates to
`meanFeedback N k c x`. -/
theorem feedbackMatrix_mulVec_sub_consensusState {N : ℕ} (hN : 0 < N) (k c : ℝ)
    (x : Fin N → ℝ) :
    (feedbackMatrix N k *ᵥ (x - consensusState N c)) 0 = meanFeedback N k c x := by
  rw [Matrix.mulVec_apply_eq_sum, meanFeedback_eq_sum_sub hN, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [feedbackMatrix_apply, Pi.sub_apply, consensusState_apply]
  ring

/-- The closed-loop state matrix `consensusLaplacian pBar N + inputMatrix N b * feedbackMatrix N k`.
-/
def controlledMatrix (pBar : ℝ) (N : ℕ) (b : Fin N → ℝ) (k : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  consensusLaplacian pBar N + inputMatrix N b * feedbackMatrix N k

/-- Definitional equality for `controlledMatrix`. -/
theorem controlledMatrix_def (pBar : ℝ) (N : ℕ) (b : Fin N → ℝ) (k : ℝ) :
    controlledMatrix pBar N b k =
      consensusLaplacian pBar N + inputMatrix N b * feedbackMatrix N k :=
  rfl

/-- Diagonal entry of `controlledMatrix`. -/
@[simp]
theorem controlledMatrix_apply_diag (pBar : ℝ) {N : ℕ} (b : Fin N → ℝ) (k : ℝ) (i : Fin N) :
    controlledMatrix pBar N b k i i = -pBar + pBar / (N : ℝ) + b i * (k / (N : ℝ)) := by
  rw [controlledMatrix_def, Matrix.add_apply, consensusLaplacian_apply_diag, Matrix.mul_apply]
  simp

/-- Off-diagonal entry of `controlledMatrix`. -/
@[simp]
theorem controlledMatrix_apply_ne (pBar : ℝ) {N : ℕ} (b : Fin N → ℝ) (k : ℝ)
    {i j : Fin N} (hij : i ≠ j) :
    controlledMatrix pBar N b k i j = pBar / (N : ℝ) + b i * (k / (N : ℝ)) := by
  rw [controlledMatrix_def, Matrix.add_apply, consensusLaplacian_apply_ne pBar hij,
    Matrix.mul_apply]
  simp

/-- General entrywise formula for `controlledMatrix`. -/
theorem controlledMatrix_apply (pBar : ℝ) {N : ℕ} (b : Fin N → ℝ) (k : ℝ) (i j : Fin N) :
    controlledMatrix pBar N b k i j =
      if i = j then -pBar + pBar / (N : ℝ) + b i * (k / (N : ℝ))
      else pBar / (N : ℝ) + b i * (k / (N : ℝ)) := by
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Action of `controlledMatrix` on a vector `x : Fin N → ℝ`. -/
theorem controlledMatrix_mulVec_apply (pBar : ℝ) {N : ℕ} (b : Fin N → ℝ) (k : ℝ)
    (x : Fin N → ℝ) (i : Fin N) :
    (controlledMatrix pBar N b k *ᵥ x) i =
      -pBar * x i + ((pBar + b i * k) / (N : ℝ)) * ∑ j : Fin N, x j := by
  rw [controlledMatrix_def, Matrix.add_mulVec, Pi.add_apply, consensusLaplacian_mulVec_apply,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_apply_eq_sum]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    inputMatrix_apply, Matrix.mulVec_apply_eq_sum, feedbackMatrix_apply, ← Finset.mul_sum]
  ring

/-- A real square matrix `M` is Hurwitz if every complex root of its characteristic polynomial has
strictly negative real part. -/
def IsHurwitzMatrix {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) : Prop :=
  ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.IsRoot μ → μ.re < 0

/-- Definitional equality for `IsHurwitzMatrix`. -/
theorem isHurwitzMatrix_def {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    IsHurwitzMatrix M = ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.IsRoot μ → μ.re < 0 :=
  rfl

/-- Characterization of `IsHurwitzMatrix`. -/
theorem isHurwitzMatrix_iff {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    IsHurwitzMatrix M ↔ ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.IsRoot μ → μ.re < 0 :=
  Iff.rfl

/-- A matrix pair `(A, B)` is stabilizable if there exists a state-feedback gain matrix `K` such
that `A + B * K` is Hurwitz. -/
def IsStabilizablePair {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) : Prop :=
  ∃ K : Matrix m n ℝ, IsHurwitzMatrix (A + B * K)

/-- Definitional equality for `IsStabilizablePair`. -/
theorem isStabilizablePair_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    IsStabilizablePair A B = ∃ K : Matrix m n ℝ, IsHurwitzMatrix (A + B * K) :=
  rfl

/-- Characterization of `IsStabilizablePair`. -/
theorem isStabilizablePair_iff {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    IsStabilizablePair A B ↔ ∃ K : Matrix m n ℝ, IsHurwitzMatrix (A + B * K) :=
  Iff.rfl

end Linearization

/-! ### 4. Microscopic leader-follower model -/

section LeaderFollowerMicro

/-- A trajectory `x : ℝ → α → ℝ` is a global microscopic leader-follower solution for followers
`IF`, leaders `JL`, weights `ωF`, `ωL`, feedback gain `k`, and target `c` if followers obey pure
interaction dynamics and leaders additionally receive the weighted mean feedback. -/
def IsLeaderFollowerMicroSol (P : ℝ → ℝ → ℝ) {α : Type*} (IF JL : Finset α)
    (ωF ωL k c : ℝ) (x : ℝ → α → ℝ) : Prop :=
  (∀ t : ℝ, ∀ i ∈ IF, HasDerivAt (fun s ↦ x s i)
    (ωF * ∑ j ∈ IF, P (x t i) (x t j) * (x t j - x t i) +
      ωL * ∑ j ∈ JL, P (x t i) (x t j) * (x t j - x t i)) t) ∧
  (∀ t : ℝ, ∀ i ∈ JL, HasDerivAt (fun s ↦ x s i)
    (ωF * ∑ j ∈ IF, P (x t i) (x t j) * (x t j - x t i) +
      ωL * ∑ j ∈ JL, P (x t i) (x t j) * (x t j - x t i) +
      k * (ωF * ∑ j ∈ IF, (x t j - c) + ωL * ∑ j ∈ JL, (x t j - c))) t)

/-- Definitional equality for `IsLeaderFollowerMicroSol`. -/
theorem isLeaderFollowerMicroSol_def (P : ℝ → ℝ → ℝ) {α : Type*} (IF JL : Finset α)
    (ωF ωL k c : ℝ) (x : ℝ → α → ℝ) :
    IsLeaderFollowerMicroSol P IF JL ωF ωL k c x =
      ((∀ t : ℝ, ∀ i ∈ IF, HasDerivAt (fun s ↦ x s i)
        (ωF * ∑ j ∈ IF, P (x t i) (x t j) * (x t j - x t i) +
          ωL * ∑ j ∈ JL, P (x t i) (x t j) * (x t j - x t i)) t) ∧
      (∀ t : ℝ, ∀ i ∈ JL, HasDerivAt (fun s ↦ x s i)
        (ωF * ∑ j ∈ IF, P (x t i) (x t j) * (x t j - x t i) +
          ωL * ∑ j ∈ JL, P (x t i) (x t j) * (x t j - x t i) +
          k * (ωF * ∑ j ∈ IF, (x t j - c) + ωL * ∑ j ∈ JL, (x t j - c))) t)) :=
  rfl

/-- Characterization of `IsLeaderFollowerMicroSol`. -/
theorem isLeaderFollowerMicroSol_iff (P : ℝ → ℝ → ℝ) {α : Type*} (IF JL : Finset α)
    (ωF ωL k c : ℝ) (x : ℝ → α → ℝ) :
    IsLeaderFollowerMicroSol P IF JL ωF ωL k c x ↔
      (∀ t : ℝ, ∀ i ∈ IF, HasDerivAt (fun s ↦ x s i)
        (ωF * ∑ j ∈ IF, P (x t i) (x t j) * (x t j - x t i) +
          ωL * ∑ j ∈ JL, P (x t i) (x t j) * (x t j - x t i)) t) ∧
      (∀ t : ℝ, ∀ i ∈ JL, HasDerivAt (fun s ↦ x s i)
        (ωF * ∑ j ∈ IF, P (x t i) (x t j) * (x t j - x t i) +
          ωL * ∑ j ∈ JL, P (x t i) (x t j) * (x t j - x t i) +
          k * (ωF * ∑ j ∈ IF, (x t j - c) + ωL * ∑ j ∈ JL, (x t j - c))) t) :=
  Iff.rfl

/-- Derivative identity for a follower agent in a microscopic leader-follower solution. -/
theorem IsLeaderFollowerMicroSol.hasDerivAt_follower {P : ℝ → ℝ → ℝ} {α : Type*}
    {IF JL : Finset α} {ωF ωL k c : ℝ} {x : ℝ → α → ℝ}
    (hx : IsLeaderFollowerMicroSol P IF JL ωF ωL k c x) (t : ℝ) {i : α} (hi : i ∈ IF) :
    HasDerivAt (fun s ↦ x s i)
      (ωF * ∑ j ∈ IF, P (x t i) (x t j) * (x t j - x t i) +
        ωL * ∑ j ∈ JL, P (x t i) (x t j) * (x t j - x t i)) t :=
  hx.1 t i hi

/-- Derivative identity for a leader agent in a microscopic leader-follower solution. -/
theorem IsLeaderFollowerMicroSol.hasDerivAt_leader {P : ℝ → ℝ → ℝ} {α : Type*}
    {IF JL : Finset α} {ωF ωL k c : ℝ} {x : ℝ → α → ℝ}
    (hx : IsLeaderFollowerMicroSol P IF JL ωF ωL k c x) (t : ℝ) {i : α} (hi : i ∈ JL) :
    HasDerivAt (fun s ↦ x s i)
      (ωF * ∑ j ∈ IF, P (x t i) (x t j) * (x t j - x t i) +
        ωL * ∑ j ∈ JL, P (x t i) (x t j) * (x t j - x t i) +
        k * (ωF * ∑ j ∈ IF, (x t j - c) + ωL * ∑ j ∈ JL, (x t j - c))) t :=
  hx.2 t i hi

/-- The microscopic follower Lyapunov functional `ωF * ∑ i ∈ IF, (x i - c) ^ 2`. -/
def followerLyapunov {α : Type*} (IF : Finset α) (ωF c : ℝ) (x : α → ℝ) : ℝ :=
  ωF * ∑ i ∈ IF, (x i - c) ^ 2

/-- Definitional equality for `followerLyapunov`. -/
theorem followerLyapunov_def {α : Type*} (IF : Finset α) (ωF c : ℝ) (x : α → ℝ) :
    followerLyapunov IF ωF c x = ωF * ∑ i ∈ IF, (x i - c) ^ 2 :=
  rfl

/-- Nonnegativity of `followerLyapunov` when `0 ≤ ωF`. -/
theorem followerLyapunov_nonneg {α : Type*} (IF : Finset α) {ωF : ℝ} (hω : 0 ≤ ωF)
    (c : ℝ) (x : α → ℝ) : 0 ≤ followerLyapunov IF ωF c x := by
  rw [followerLyapunov_def]
  exact mul_nonneg hω (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i - c))

/-- The microscopic leader Lyapunov functional `ωL * ∑ i ∈ JL, (x i - c) ^ 2`. -/
def leaderLyapunov {α : Type*} (JL : Finset α) (ωL c : ℝ) (x : α → ℝ) : ℝ :=
  ωL * ∑ i ∈ JL, (x i - c) ^ 2

/-- Definitional equality for `leaderLyapunov`. -/
theorem leaderLyapunov_def {α : Type*} (JL : Finset α) (ωL c : ℝ) (x : α → ℝ) :
    leaderLyapunov JL ωL c x = ωL * ∑ i ∈ JL, (x i - c) ^ 2 :=
  rfl

/-- Nonnegativity of `leaderLyapunov` when `0 ≤ ωL`. -/
theorem leaderLyapunov_nonneg {α : Type*} (JL : Finset α) {ωL : ℝ} (hω : 0 ≤ ωL)
    (c : ℝ) (x : α → ℝ) : 0 ≤ leaderLyapunov JL ωL c x := by
  rw [leaderLyapunov_def]
  exact mul_nonneg hω (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i - c))

/-- The weighted mean position `ωF * ∑ i ∈ IF, x i` of the follower population. -/
def followerMean {α : Type*} (IF : Finset α) (ωF : ℝ) (x : α → ℝ) : ℝ :=
  ωF * ∑ i ∈ IF, x i

/-- Definitional equality for `followerMean`. -/
theorem followerMean_def {α : Type*} (IF : Finset α) (ωF : ℝ) (x : α → ℝ) :
    followerMean IF ωF x = ωF * ∑ i ∈ IF, x i :=
  rfl

/-- The weighted mean position `ωL * ∑ i ∈ JL, x i` of the leader population. -/
def leaderMean {α : Type*} (JL : Finset α) (ωL : ℝ) (x : α → ℝ) : ℝ :=
  ωL * ∑ i ∈ JL, x i

/-- Definitional equality for `leaderMean`. -/
theorem leaderMean_def {α : Type*} (JL : Finset α) (ωL : ℝ) (x : α → ℝ) :
    leaderMean JL ωL x = ωL * ∑ i ∈ JL, x i :=
  rfl

end LeaderFollowerMicro

end Papers.arxiv_2503_14113
