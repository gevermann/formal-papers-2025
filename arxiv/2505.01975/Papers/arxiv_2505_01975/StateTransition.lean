module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asmaa Eldesoukey, Mahmoud Abdelgalil,
   Tryphon T. Georgiou, "Collective steering: Tracer-informed dynamics", arXiv:2505.01975,
   https://arxiv.org/abs/2505.01975. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Matrix Calculus, Square-Integrable Gains, and Carathéodory State-Transition Flows

This module develops the foundational Frobenius matrix geometry, `C¹` matrix curve calculus on
`[0, 1]`, $L^2([0, 1])$ matrix gains, global Carathéodory state-transition pairs
$\dot{\Phi}_t = K_t \Phi_t$, covariance/tracer propagation, $C^1$ regularity bootstrapping, and
backward affine costate equations used across the formalization of Eldesoukey, Abdelgalil, and
Georgiou, *Collective steering: Tracer-informed dynamics* (`arXiv:2505.01975`). All results are
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2505.01975».symPosDefSet`, `Papers.«arxiv-2505.01975».glSet`,
  `Papers.«arxiv-2505.01975».frobenius_norm_sq_eq_trace_transpose_mul`,
  `Papers.«arxiv-2505.01975».frobenius_norm_sq_eq_trace_mul_transpose`,
  `Papers.«arxiv-2505.01975».frobenius_norm_mul_le`:
  the cone $\mathrm{Sym}^+(n)$ of symmetric positive-definite matrices and the real general linear
  group locus $\mathrm{GL}(n) \subseteq \mathbb{R}^{n \times n}$, together with Frobenius inner
  product and norm identities.
* `Papers.«arxiv-2505.01975».IsC1Curve`, `Papers.«arxiv-2505.01975».timeDeriv`:
  continuously differentiable curves on `[0, 1]` and their canonical derivative within `[0, 1]`,
  including matrix product, transpose, and nonsingular inverse differentiation rules.
* `Papers.«arxiv-2505.01975».IsSquareIntegrableOn`,
  `Papers.«arxiv-2505.01975».IsStateTransitionPair`,
  `Papers.«arxiv-2505.01975».stateTransition`,
  `Papers.«arxiv-2505.01975».alignedGain`,
  `Papers.«arxiv-2505.01975».backwardAffineMatrixODE`:
  square-integrable matrix curves on `[0, 1]`, Carathéodory state-transition pairs satisfying
  $\dot{\Phi}_t = K_t \Phi_t$ with $\Phi_0 = I$ and $\Phi_t \in \mathrm{GL}(n)$, global existence,
  uniqueness, invertibility, inverse dynamics, covariance/tracer propagation, $C^1$ regularity
  bootstrapping, and backward affine costate equations.

## Source correspondence

* Section II (`\label{sec:setting}`, lines 157–206 of `main.tex`):
  * Positive-definite covariance cone $\mathrm{Sym}^+(n)$ and general linear group $\mathrm{GL}(n)$:
    `symPosDefSet`, `glSet`.
  * State-transition ODE (`\eqref{eq:state-transition}`): `IsStateTransitionPair`,
    `stateTransition`, `alignedGain`.
  * Covariance and tracer propagation (`\eqref{eq:covariance-constraint}`,
    `\eqref{eq:Yt-constraint}`, `\eqref{eq:lyap}`, `\eqref{eq:linear-eqn}`):
    `lyapunov_of_isStateTransitionPair`, `covariance_eq_of_isStateTransitionPair`,
    `tracer_deriv_of_isStateTransitionPair`, `tracer_eq_of_isStateTransitionPair`.
* Sections III.A–III.B (`\eqref{eq:neccP}`, `\eqref{eq:dynamics-Nt}`, `\eqref{eq:neccP2}`):
  `backwardAffineMatrixODE`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius MatrixOrder NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2505_01975

/-! ### Scoped Frobenius Matrix Instances -/

namespace FrobeniusInstances

/-- Topology on finite matrices induced by Mathlib's Frobenius norm. -/
protected noncomputable abbrev frobeniusTopologicalSpace (m n : Type*) [Fintype m] [Fintype n]
    (α : Type*) [NormedAddCommGroup α] : TopologicalSpace (Matrix m n α) :=
  (Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := α)).toPseudoMetricSpace
    |>.toUniformSpace |>.toTopologicalSpace

/-- Uniformity on finite matrices induced by Mathlib's Frobenius norm. -/
protected noncomputable abbrev frobeniusUniformSpace (m n : Type*) [Fintype m] [Fintype n]
    (α : Type*) [NormedAddCommGroup α] : UniformSpace (Matrix m n α) :=
  (Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := α)).toPseudoMetricSpace
    |>.toUniformSpace

/-- Additive group structure underlying Mathlib's Frobenius norm on finite matrices. -/
protected noncomputable abbrev frobeniusAddCommGroup (m n : Type*) [Fintype m] [Fintype n]
    (α : Type*) [NormedAddCommGroup α] : AddCommGroup (Matrix m n α) :=
  (Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := α)).toAddCommGroup

/-- Scalar module structure underlying Mathlib's Frobenius normed space on finite matrices. -/
protected noncomputable abbrev frobeniusModule (R m n α : Type*) [NormedField R]
    [NormedAddCommGroup α] [NormedSpace R α] [Fintype m] [Fintype n] :
    Module R (Matrix m n α) :=
  (Matrix.frobeniusNormedSpace (R := R) (m := m) (n := n) (α := α)).toModule

/-- Finite matrices over a complete normed group are complete for the Frobenius uniformity. -/
protected theorem frobeniusCompleteSpace {R p q : Type*} [NormedAddCommGroup R]
    [CompleteSpace R] [Fintype p] [Fintype q] :
    @CompleteSpace (Matrix p q R)
      (Matrix.frobeniusNormedAddCommGroup (m := p) (n := q) (α := R)).toUniformSpace :=
  inferInstanceAs (CompleteSpace (p → q → R))

/-- Extended normed additive commutative monoid instance for finite matrices with the Frobenius
norm. -/
@[instance_reducible]
protected noncomputable def frobeniusENormedAddCommMonoid {m n E : Type*}
    [Fintype m] [Fintype n] [NormedAddCommGroup E] :
    ENormedAddCommMonoid (Matrix m n E) :=
  @NormedAddCommGroup.toENormedAddCommMonoid (Matrix m n E) Matrix.frobeniusNormedAddCommGroup

end FrobeniusInstances

namespace Frobenius
attribute [scoped instance 2000] FrobeniusInstances.frobeniusTopologicalSpace
attribute [scoped instance 2000] FrobeniusInstances.frobeniusUniformSpace
attribute [scoped instance 2000] FrobeniusInstances.frobeniusAddCommGroup
attribute [scoped instance 2000] FrobeniusInstances.frobeniusModule
attribute [scoped instance] FrobeniusInstances.frobeniusCompleteSpace
attribute [scoped instance] FrobeniusInstances.frobeniusENormedAddCommMonoid
end Frobenius

open scoped Papers.arxiv_2505_01975.Frobenius

/-! ### Frobenius Matrix Algebra, $\mathrm{Sym}^+(n)$, and $\mathrm{GL}(n)$ -/

section FrobeniusAndMatrixSets

/-- Over `ℝ`, the Frobenius inner product of two `p × q` matrices equals `(Aᵀ * B).trace`. -/
theorem frobenius_inner_real {p q : Type*} [Fintype p] [Fintype q] (A B : Matrix p q ℝ) :
    ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

/-- The squared Frobenius norm of a real matrix `A` equals `(Aᵀ * A).trace`. -/
theorem frobenius_norm_sq_eq_trace_transpose_mul {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p q ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_real]

/-- The squared Frobenius norm of a real matrix `A` equals `(A * Aᵀ).trace`. -/
theorem frobenius_norm_sq_eq_trace_mul_transpose {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p q ℝ) : ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.trace_mul_comm]

/-- Submultiplicativity of the Frobenius norm on rectangular real matrices:
`‖A * B‖ ≤ ‖A‖ * ‖B‖`. -/
theorem frobenius_norm_mul_le {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    (A : Matrix p q ℝ) (B : Matrix q r ℝ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  Matrix.frobenius_norm_mul A B

/-- The trace of a product of a symmetric matrix and a skew-symmetric matrix vanishes. -/
theorem trace_mul_eq_zero_of_isSymm_of_skew {n : ℕ} {S Ω : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) (hΩ : Ωᵀ = -Ω) : (S * Ω).trace = 0 := by
  have h1 : (S * Ω).trace = -(S * Ω).trace := by
    calc (S * Ω).trace
      _ = (S * Ω)ᵀ.trace := (Matrix.trace_transpose (S * Ω)).symm
      _ = (Ωᵀ * Sᵀ).trace := by rw [Matrix.transpose_mul]
      _ = (-Ω * S).trace := by rw [hΩ, hS.eq]
      _ = -(S * Ω).trace := by rw [Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm]
  linarith

/-- The cone $\mathrm{Sym}^+(n)$ of symmetric positive-definite `n × n` real matrices. -/
def symPosDefSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {S | S.PosDef}

/-- Definitional unfolding of `symPosDefSet`. -/
theorem symPosDefSet_def (n : ℕ) :
    symPosDefSet n = {S : Matrix (Fin n) (Fin n) ℝ | S.PosDef} := rfl

@[simp, grind =]
theorem mem_symPosDefSet_iff {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} :
    S ∈ symPosDefSet n ↔ S.PosDef := Iff.rfl

/-- Characterization of $\mathrm{Sym}^+(n)$ by symmetry and strict positivity of quadratic forms
on nonzero vectors. -/
theorem mem_symPosDefSet_iff_isSymm_and_dotProduct_pos {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} :
    S ∈ symPosDefSet n ↔ S.IsSymm ∧ ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ S *ᵥ x := by
  rw [mem_symPosDefSet_iff, Matrix.posDef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  simp only [star_trivial]

/-- Every matrix in $\mathrm{Sym}^+(n)$ is symmetric. -/
theorem isSymm_of_mem_symPosDefSet {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S ∈ symPosDefSet n) : S.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hS.isHermitian

/-- Every matrix in $\mathrm{Sym}^+(n)$ is invertible. -/
theorem isUnit_of_mem_symPosDefSet {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S ∈ symPosDefSet n) : IsUnit S :=
  hS.isUnit

/-- The subset $\mathrm{GL}(n) \subseteq \mathbb{R}^{n \times n}$ of invertible `n × n` real
matrices. -/
def glSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Φ | IsUnit Φ}

/-- Definitional unfolding of `glSet`. -/
theorem glSet_def (n : ℕ) :
    glSet n = {Φ : Matrix (Fin n) (Fin n) ℝ | IsUnit Φ} := rfl

@[simp, grind =]
theorem mem_glSet_iff {n : ℕ} {Φ : Matrix (Fin n) (Fin n) ℝ} :
    Φ ∈ glSet n ↔ IsUnit Φ := Iff.rfl

/-- A real `n × n` matrix lies in `glSet n` if and only if its determinant is nonzero. -/
theorem mem_glSet_iff_det_ne_zero {n : ℕ} {Φ : Matrix (Fin n) (Fin n) ℝ} :
    Φ ∈ glSet n ↔ Φ.det ≠ 0 := by
  rw [mem_glSet_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem one_mem_glSet (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ glSet n :=
  isUnit_one

theorem mul_mem_glSet {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ glSet n) (hB : B ∈ glSet n) : A * B ∈ glSet n :=
  hA.mul hB

theorem inv_mem_glSet {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ glSet n) :
    A⁻¹ ∈ glSet n :=
  Matrix.isUnit_nonsing_inv_iff.mpr hA

theorem transpose_mem_glSet {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ glSet n) :
    Aᵀ ∈ glSet n := by
  rwa [mem_glSet_iff, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose,
    ← Matrix.isUnit_iff_isUnit_det]

end FrobeniusAndMatrixSets

/-! ### Continuously Differentiable Matrix Curves and Calculus on `[0, 1]` -/

section C1CurvesAndMatrixCalculus

/-- Unique differentiability on the unit time interval `[0, 1]`. -/
theorem uniqueDiffOn_unitInterval : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) :=
  uniqueDiffOn_Icc_zero_one

/-- A curve `γ : ℝ → E` in a normed space is continuously differentiable on `[0, 1]` when
`ContDiffOn ℝ 1 γ (Set.Icc 0 1)` holds. -/
def IsC1Curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (γ : ℝ → E) : Prop :=
  ContDiffOn ℝ 1 γ (Icc (0 : ℝ) 1)

/-- Definitional unfolding of `IsC1Curve`. -/
theorem isC1Curve_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (γ : ℝ → E) :
    IsC1Curve γ = ContDiffOn ℝ 1 γ (Icc (0 : ℝ) 1) := rfl

@[simp, grind =]
theorem isC1Curve_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E} :
    IsC1Curve γ ↔ ContDiffOn ℝ 1 γ (Icc (0 : ℝ) 1) := Iff.rfl

/-- Canonical time derivative of a curve `γ : ℝ → E` within the closed unit interval `[0, 1]`. -/
noncomputable def timeDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → E) (t : ℝ) : E :=
  derivWithin γ (Icc (0 : ℝ) 1) t

/-- Definitional unfolding of `timeDeriv`. -/
theorem timeDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → E) (t : ℝ) : timeDeriv γ t = derivWithin γ (Icc (0 : ℝ) 1) t := rfl

@[simp, grind =]
theorem timeDeriv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → E) (t : ℝ) : timeDeriv γ t = derivWithin γ (Icc (0 : ℝ) 1) t := rfl

/-- Characterization of `IsC1Curve` via differentiability on `[0, 1]` and continuity of
`timeDeriv`. -/
theorem isC1Curve_iff_differentiableOn_and_continuousOn_timeDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E} :
    IsC1Curve γ ↔
      DifferentiableOn ℝ γ (Icc (0 : ℝ) 1) ∧ ContinuousOn (timeDeriv γ) (Icc (0 : ℝ) 1) :=
  contDiffOn_one_iff_derivWithin uniqueDiffOn_unitInterval

theorem IsC1Curve.continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} (hγ : IsC1Curve γ) : ContinuousOn γ (Icc (0 : ℝ) 1) :=
  ContDiffOn.continuousOn hγ

theorem IsC1Curve.differentiableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} (hγ : IsC1Curve γ) : DifferentiableOn ℝ γ (Icc (0 : ℝ) 1) :=
  (isC1Curve_iff_differentiableOn_and_continuousOn_timeDeriv.mp hγ).1

theorem IsC1Curve.continuousOn_timeDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} (hγ : IsC1Curve γ) : ContinuousOn (timeDeriv γ) (Icc (0 : ℝ) 1) :=
  (isC1Curve_iff_differentiableOn_and_continuousOn_timeDeriv.mp hγ).2

theorem IsC1Curve.hasDerivWithinAt_timeDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} (hγ : IsC1Curve γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt γ (timeDeriv γ t) (Icc (0 : ℝ) 1) t :=
  (hγ.differentiableOn t ht).hasDerivWithinAt

theorem IsC1Curve.hasDerivAt_timeDeriv_of_mem_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ → E} (hγ : IsC1Curve γ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt γ (timeDeriv γ t) t :=
  (hγ.hasDerivWithinAt_timeDeriv (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Uniqueness of `timeDeriv` on `[0, 1]` from any `HasDerivWithinAt` witness. -/
theorem timeDeriv_eq_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {v : E} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : HasDerivWithinAt γ v (Icc (0 : ℝ) 1) t) : timeDeriv γ t = v :=
  h.derivWithin (uniqueDiffOn_unitInterval t ht)

/-- Every `IsC1Curve` in a real normed space is absolutely continuous on `[0, 1]`. -/
theorem IsC1Curve.absolutelyContinuousOnInterval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ → E} (hγ : IsC1Curve γ) :
    AbsolutelyContinuousOnInterval γ 0 1 := by
  refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    (f' := timeDeriv γ) (s := ∅)
    (by rw [uIcc_of_le zero_le_one]; exact hγ.continuousOn) countable_empty ?_ ?_
  · intro t ht
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one, sdiff_empty] at ht
    exact hγ.hasDerivAt_timeDeriv_of_mem_Ioo ht
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact hγ.continuousOn_timeDeriv.integrableOn_Icc

/-- Continuous linear map extracting the `(i, j)` entry of a matrix. -/
noncomputable def matrixEntryCLM {p q : Type*} [Fintype p] [Fintype q] (i : p) (j : q) :
    Matrix p q ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖
      simpa only [one_mul] using Matrix.norm_apply_le_frobenius_norm A i j)

@[simp, grind =]
theorem matrixEntryCLM_apply {p q : Type*} [Fintype p] [Fintype q] (i : p) (j : q)
    (A : Matrix p q ℝ) : matrixEntryCLM i j A = A i j := rfl

/-- Continuous linear map taking the transpose of a matrix. -/
noncomputable def matrixTransposeCLM {p q : Type*} [Fintype p] [Fintype q] :
    Matrix p q ℝ →L[ℝ] Matrix q p ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.transpose
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by
      change ‖Aᵀ‖ ≤ 1 * ‖A‖
      rw [one_mul, Matrix.frobenius_norm_transpose])

@[simp, grind =]
theorem matrixTransposeCLM_apply {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p q ℝ) : matrixTransposeCLM A = Aᵀ := rfl

/-- Continuous bilinear map for rectangular matrix multiplication. -/
noncomputable def matrixMulCLM {p q r : Type*} [Fintype p] [Fintype q] [Fintype r] :
    Matrix p q ℝ →L[ℝ] Matrix q r ℝ →L[ℝ] Matrix p r ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (· * ·)
      (fun A B C ↦ Matrix.add_mul A B C)
      (fun c A B ↦ Matrix.smul_mul c A B)
      (fun A B C ↦ Matrix.mul_add A B C)
      (fun c A B ↦ Matrix.mul_smul A c B))
    1 (fun A B ↦ by
      change ‖A * B‖ ≤ 1 * ‖A‖ * ‖B‖
      simpa only [one_mul] using Matrix.frobenius_norm_mul A B)

@[simp, grind =]
theorem matrixMulCLM_apply {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    (A : Matrix p q ℝ) (B : Matrix q r ℝ) : matrixMulCLM A B = A * B := rfl

theorem isBoundedBilinearMap_matrix_mul {p q r : Type*} [Fintype p] [Fintype q] [Fintype r] :
    IsBoundedBilinearMap ℝ (fun x : Matrix p q ℝ × Matrix q r ℝ ↦ x.1 * x.2) := by
  simpa only [matrixMulCLM_apply] using
    (matrixMulCLM (p := p) (q := q) (r := r)).isBoundedBilinearMap

/-- Product rule for `HasDerivWithinAt` of rectangular matrix curves. -/
theorem hasDerivWithinAt_matrix_mul {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    {F : ℝ → Matrix p q ℝ} {G : ℝ → Matrix q r ℝ} {F' : Matrix p q ℝ} {G' : Matrix q r ℝ}
    {s : Set ℝ} {t : ℝ} (hF : HasDerivWithinAt F F' s t) (hG : HasDerivWithinAt G G' s t) :
    HasDerivWithinAt (fun τ ↦ F τ * G τ) (F' * G t + F t * G') s t := by
  have h := ((isBoundedBilinearMap_matrix_mul (p := p) (q := q) (r := r)).hasFDerivAt
    (F t, G t)).comp_hasDerivWithinAt t (hF.prodMk hG)
  exact h.congr_deriv (add_comm (F t * G') (F' * G t))

/-- Product rule for `HasDerivAt` of rectangular matrix curves. -/
theorem hasDerivAt_matrix_mul {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    {F : ℝ → Matrix p q ℝ} {G : ℝ → Matrix q r ℝ} {F' : Matrix p q ℝ} {G' : Matrix q r ℝ}
    {t : ℝ} (hF : HasDerivAt F F' t) (hG : HasDerivAt G G' t) :
    HasDerivAt (fun τ ↦ F τ * G τ) (F' * G t + F t * G') t := by
  rw [← hasDerivWithinAt_univ] at hF hG ⊢
  exact hasDerivWithinAt_matrix_mul hF hG

/-- Transpose rule for `HasDerivWithinAt` of matrix curves. -/
theorem hasDerivWithinAt_matrix_transpose {p q : Type*} [Fintype p] [Fintype q]
    {F : ℝ → Matrix p q ℝ} {F' : Matrix p q ℝ} {s : Set ℝ} {t : ℝ}
    (hF : HasDerivWithinAt F F' s t) :
    HasDerivWithinAt (fun τ ↦ (F τ)ᵀ) F'ᵀ s t :=
  (matrixTransposeCLM (p := p) (q := q)).hasFDerivAt.comp_hasDerivWithinAt t hF

/-- Transpose rule for `HasDerivAt` of matrix curves. -/
theorem hasDerivAt_matrix_transpose {p q : Type*} [Fintype p] [Fintype q]
    {F : ℝ → Matrix p q ℝ} {F' : Matrix p q ℝ} {t : ℝ} (hF : HasDerivAt F F' t) :
    HasDerivAt (fun τ ↦ (F τ)ᵀ) F'ᵀ t := by
  rw [← hasDerivWithinAt_univ] at hF ⊢
  exact hasDerivWithinAt_matrix_transpose hF

/-- Continuity of rectangular matrix multiplication along curves on a set. -/
theorem continuousOn_matrix_mul {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    {F : ℝ → Matrix p q ℝ} {G : ℝ → Matrix q r ℝ} {s : Set ℝ}
    (hF : ContinuousOn F s) (hG : ContinuousOn G s) :
    ContinuousOn (fun t ↦ F t * G t) s :=
  (isBoundedBilinearMap_matrix_mul (p := p) (q := q) (r := r)).continuous.comp_continuousOn
    (hF.prodMk hG)

theorem IsC1Curve.transpose {p q : Type*} [Fintype p] [Fintype q]
    {F : ℝ → Matrix p q ℝ} (hF : IsC1Curve F) : IsC1Curve (fun t ↦ (F t)ᵀ) :=
  (matrixTransposeCLM (p := p) (q := q)).contDiff.comp_contDiffOn hF

theorem IsC1Curve.timeDeriv_transpose {p q : Type*} [Fintype p] [Fintype q]
    {F : ℝ → Matrix p q ℝ} (hF : IsC1Curve F) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    timeDeriv (fun s ↦ (F s)ᵀ) t = (timeDeriv F t)ᵀ :=
  timeDeriv_eq_of_hasDerivWithinAt ht
    (hasDerivWithinAt_matrix_transpose (hF.hasDerivWithinAt_timeDeriv ht))

theorem IsC1Curve.mul {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    {F : ℝ → Matrix p q ℝ} {G : ℝ → Matrix q r ℝ}
    (hF : IsC1Curve F) (hG : IsC1Curve G) : IsC1Curve (fun t ↦ F t * G t) :=
  (isBoundedBilinearMap_matrix_mul (p := p) (q := q) (r := r)).contDiff.comp_contDiffOn
    (hF.prodMk hG)

theorem IsC1Curve.timeDeriv_mul {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    {F : ℝ → Matrix p q ℝ} {G : ℝ → Matrix q r ℝ}
    (hF : IsC1Curve F) (hG : IsC1Curve G) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    timeDeriv (fun s ↦ F s * G s) t = timeDeriv F t * G t + F t * timeDeriv G t :=
  timeDeriv_eq_of_hasDerivWithinAt ht
    (hasDerivWithinAt_matrix_mul (hF.hasDerivWithinAt_timeDeriv ht)
      (hG.hasDerivWithinAt_timeDeriv ht))

/-- If a symmetric matrix curve is `C¹` on `[0, 1]`, its `timeDeriv` is symmetric at every
`t ∈ [0, 1]`. -/
theorem IsC1Curve.isSymm_timeDeriv {n : ℕ} {S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hS : IsC1Curve S) (hsym : ∀ t ∈ Icc (0 : ℝ) 1, (S t).IsSymm)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (timeDeriv S t).IsSymm := by
  rw [Matrix.IsSymm, ← hS.timeDeriv_transpose ht]
  exact Filter.EventuallyEq.derivWithin_eq
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ (hsym s hs).eq))
    (hsym t ht).eq

private lemma contDiff_matrix_of_entries {E p q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype p] [Fintype q] {k : ℕ∞ω} {f : E → Matrix p q ℝ}
    (hf : ∀ i j, ContDiff ℝ k (fun x ↦ f x i j)) : ContDiff ℝ k f := by
  classical
  have heq : f = fun x ↦ ∑ i : p, ∑ j : q, f x i j • Matrix.single i j (1 : ℝ) := by
    ext x i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j] <;> simp_all
  rw [heq]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hf i j).smul contDiff_const

private lemma contDiff_matrix_det {n : ℕ} :
    ContDiff ℝ ∞ (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.det) :=
  ContDiff.matrix_det (E := Matrix (Fin n) (Fin n) ℝ) (𝕜 := ℝ) (𝔸 := ℝ)
    fun i j ↦ (matrixEntryCLM i j).contDiff

private lemma contDiff_matrix_adjugate {n : ℕ} :
    ContDiff ℝ ∞ (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.adjugate) := by
  refine contDiff_matrix_of_entries fun i j ↦ ?_
  have heq : (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.adjugate i j) =
      fun A ↦ (A.updateRow j (Pi.single i 1)).det := by
    ext A; exact Matrix.adjugate_apply A i j
  rw [heq]
  refine contDiff_matrix_det.comp (contDiff_matrix_of_entries fun r c ↦ ?_)
  by_cases hr : r = j
  · subst hr; simp [Matrix.updateRow_self, contDiff_const]
  · simp only [Matrix.updateRow_ne hr]
    exact (matrixEntryCLM r c).contDiff

private lemma contDiffAt_matrix_inv {n : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℝ} (hA₀ : IsUnit A₀) :
    ContDiffAt ℝ ∞ (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A⁻¹) A₀ := by
  have hdet : A₀.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A₀).mp hA₀)
  have heq : (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A⁻¹) =
      fun A ↦ (A.det)⁻¹ • A.adjugate := by
    ext A i j
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact (contDiff_matrix_det.contDiffAt.inv hdet).smul contDiff_matrix_adjugate.contDiffAt

/-- Continuity of matrix inversion at any invertible matrix. -/
theorem continuousAt_matrix_inv {n : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℝ} (hA₀ : IsUnit A₀) :
    ContinuousAt (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A⁻¹) A₀ :=
  (contDiffAt_matrix_inv hA₀).continuousAt

/-- Continuity of pointwise matrix inversion along a continuous curve in $\mathrm{GL}(n)$. -/
theorem continuousOn_matrix_inv {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ}
    (hA : ContinuousOn A s) (hU : ∀ t ∈ s, IsUnit (A t)) :
    ContinuousOn (fun t ↦ (A t)⁻¹) s :=
  fun t ht ↦ (continuousAt_matrix_inv (hU t ht)).comp_continuousWithinAt (hA t ht)

private lemma isOpen_glSet (n : ℕ) : IsOpen (glSet n) := by
  have heq : glSet n = Matrix.det ⁻¹' {(0 : ℝ)}ᶜ := by
    ext A
    rw [mem_preimage, mem_compl_iff, mem_singleton_iff, mem_glSet_iff_det_ne_zero]
  rw [heq]
  exact isOpen_compl_singleton.preimage contDiff_matrix_det.continuous

private lemma hasFDerivAt_matrix_inv {n : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℝ} (hA₀ : IsUnit A₀) :
    HasFDerivAt (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A⁻¹)
      (ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) (-A₀⁻¹) A₀⁻¹) A₀ := by
  have hdiff : DifferentiableAt ℝ (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A⁻¹) A₀ :=
    (contDiffAt_matrix_inv hA₀).differentiableAt (by simp)
  set L := fderiv ℝ (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A⁻¹) A₀
  have hL : HasFDerivAt (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A⁻¹) L A₀ := hdiff.hasFDerivAt
  suffices hEq : L = ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) (-A₀⁻¹) A₀⁻¹ by
    rwa [← hEq]
  ext1 H
  have hline : HasDerivAt (fun τ : ℝ ↦ A₀ + τ • H) H 0 := by
    have hsmul : HasDerivAt (fun τ : ℝ ↦ τ • H) H 0 := by
      have hsm := (hasDerivAt_id (0 : ℝ)).smul (hasDerivAt_const (0 : ℝ) H)
      simp only [id_eq, one_smul, zero_smul, zero_add] at hsm
      exact hsm
    exact hsmul.const_add A₀
  have hinv_line : HasDerivAt (fun τ : ℝ ↦ (A₀ + τ • H)⁻¹) (L H) 0 :=
    (by simpa only [zero_smul, add_zero] using hL :
      HasFDerivAt (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A⁻¹) L (A₀ + (0 : ℝ) • H)).comp_hasDerivAt
      0 hline
  have hprod : HasDerivAt (fun τ : ℝ ↦ (A₀ + τ • H) * (A₀ + τ • H)⁻¹)
      (H * A₀⁻¹ + A₀ * L H) 0 := by
    simpa only [zero_smul, add_zero] using hasDerivAt_matrix_mul hline hinv_line
  have hev : (fun τ : ℝ ↦ (A₀ + τ • H) * (A₀ + τ • H)⁻¹) =ᶠ[𝓝 0] fun _ ↦ 1 := by
    have hcont : Continuous (fun τ : ℝ ↦ A₀ + τ • H) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem : {τ : ℝ | A₀ + τ • H ∈ glSet n} ∈ 𝓝 (0 : ℝ) :=
      ((isOpen_glSet n).preimage hcont).mem_nhds (by simpa using hA₀)
    filter_upwards [hmem] with τ hτ
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hτ)
  have hzero : H * A₀⁻¹ + A₀ * L H = 0 :=
    hprod.unique ((hasDerivAt_const (0 : ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)).congr_of_eventuallyEq
      hev)
  have hA₀_det : IsUnit A₀.det := (Matrix.isUnit_iff_isUnit_det A₀).mp hA₀
  calc L H
    _ = A₀⁻¹ * (A₀ * L H) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA₀_det, one_mul]
    _ = A₀⁻¹ * (-(H * A₀⁻¹)) := by rw [eq_neg_of_add_eq_zero_right hzero]
    _ = -A₀⁻¹ * H * A₀⁻¹ := by simp [Matrix.mul_assoc]

/-- Derivative rule for pointwise matrix inversion along a curve on any subset of `ℝ`. -/
theorem hasDerivWithinAt_matrix_inv {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A' : Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ} {t : ℝ}
    (hA : HasDerivWithinAt A A' s t) (hU : IsUnit (A t)) :
    HasDerivWithinAt (fun τ ↦ (A τ)⁻¹) (-(A t)⁻¹ * A' * (A t)⁻¹) s t :=
  (hasFDerivAt_matrix_inv hU).comp_hasDerivWithinAt t hA

/-- Derivative rule for pointwise matrix inversion along a curve at `t : ℝ`. -/
theorem hasDerivAt_matrix_inv {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {A' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (hA : HasDerivAt A A' t) (hU : IsUnit (A t)) :
    HasDerivAt (fun τ ↦ (A τ)⁻¹) (-(A t)⁻¹ * A' * (A t)⁻¹) t :=
  (hasFDerivAt_matrix_inv hU).comp_hasDerivAt t hA

/-- Pointwise matrix inversion preserves `IsC1Curve` for curves valued in $\mathrm{GL}(n)$. -/
theorem IsC1Curve.inv {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : IsC1Curve A)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (A t)) : IsC1Curve (fun t ↦ (A t)⁻¹) := by
  intro t ht
  exact ((contDiffAt_matrix_inv (hU t ht)).of_le (by simp)).comp_contDiffWithinAt t (hA t ht)

theorem IsC1Curve.timeDeriv_inv {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : IsC1Curve A)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (A t)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    timeDeriv (fun s ↦ (A s)⁻¹) t = -(A t)⁻¹ * timeDeriv A t * (A t)⁻¹ :=
  timeDeriv_eq_of_hasDerivWithinAt ht
    (hasDerivWithinAt_matrix_inv (hA.hasDerivWithinAt_timeDeriv ht) (hU t ht))

/-- Uniform Frobenius norm bound for any continuous matrix curve on compact `[0, 1]`. -/
theorem exists_norm_bound_of_continuousOn_unitInterval {p q : Type*} [Fintype p] [Fintype q]
    {A : ℝ → Matrix p q ℝ} (hA : ContinuousOn A (Icc (0 : ℝ) 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖A t‖ ≤ C := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  exact ⟨max M 0, le_max_right M 0, fun t ht ↦ (hM t ht).trans (le_max_left M 0)⟩

end C1CurvesAndMatrixCalculus

/-! ### Square-Integrable Matrix Curves and Linear Carathéodory State-Transition Theory -/

section SquareIntegrableAndStateTransition

/-- A matrix curve `A : ℝ → Matrix p q ℝ` is square-integrable on `[0, 1]` when it belongs to
`MemLp A 2 (volume.restrict (Set.Icc 0 1))` with respect to the Frobenius norm. -/
def IsSquareIntegrableOn {p q : Type*} [Fintype p] [Fintype q] (A : ℝ → Matrix p q ℝ) : Prop :=
  MemLp A 2 (volume.restrict (Icc (0 : ℝ) 1))

/-- Definitional unfolding of `IsSquareIntegrableOn`. -/
theorem isSquareIntegrableOn_def {p q : Type*} [Fintype p] [Fintype q] (A : ℝ → Matrix p q ℝ) :
    IsSquareIntegrableOn A = MemLp A 2 (volume.restrict (Icc (0 : ℝ) 1)) := rfl

@[simp, grind =]
theorem isSquareIntegrableOn_iff {p q : Type*} [Fintype p] [Fintype q] {A : ℝ → Matrix p q ℝ} :
    IsSquareIntegrableOn A ↔ MemLp A 2 (volume.restrict (Icc (0 : ℝ) 1)) := Iff.rfl

/-- Characterization of `IsSquareIntegrableOn` by square-integrability of every matrix entry on
`[0, 1]`. -/
theorem isSquareIntegrableOn_iff_entries {p q : Type*} [Fintype p] [Fintype q]
    {A : ℝ → Matrix p q ℝ} :
    IsSquareIntegrableOn A ↔
      ∀ (i : p) (j : q), MemLp (fun t ↦ A t i j) 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  classical
  constructor
  · intro hA i j
    exact (matrixEntryCLM i j).comp_memLp' hA
  · intro hent
    have heq : A = fun t ↦ ∑ i : p, ∑ j : q, A t i j • Matrix.single i j (1 : ℝ) := by
      ext t i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j] <;> simp_all
    rw [IsSquareIntegrableOn, heq]
    exact memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum Finset.univ fun j _ ↦
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Matrix.single i j (1 : ℝ))).comp_memLp' (hent i j)

theorem isSquareIntegrableOn_zero {p q : Type*} [Fintype p] [Fintype q] :
    IsSquareIntegrableOn (0 : ℝ → Matrix p q ℝ) :=
  MemLp.zero

theorem IsSquareIntegrableOn.add {p q : Type*} [Fintype p] [Fintype q]
    {A B : ℝ → Matrix p q ℝ} (hA : IsSquareIntegrableOn A) (hB : IsSquareIntegrableOn B) :
    IsSquareIntegrableOn (fun t ↦ A t + B t) :=
  MemLp.add hA hB

theorem IsSquareIntegrableOn.sub {p q : Type*} [Fintype p] [Fintype q]
    {A B : ℝ → Matrix p q ℝ} (hA : IsSquareIntegrableOn A) (hB : IsSquareIntegrableOn B) :
    IsSquareIntegrableOn (fun t ↦ A t - B t) :=
  MemLp.sub hA hB

theorem IsSquareIntegrableOn.neg {p q : Type*} [Fintype p] [Fintype q]
    {A : ℝ → Matrix p q ℝ} (hA : IsSquareIntegrableOn A) :
    IsSquareIntegrableOn (fun t ↦ -A t) :=
  MemLp.neg hA

theorem IsSquareIntegrableOn.const_smul {p q : Type*} [Fintype p] [Fintype q]
    {A : ℝ → Matrix p q ℝ} (hA : IsSquareIntegrableOn A) (c : ℝ) :
    IsSquareIntegrableOn (fun t ↦ c • A t) :=
  MemLp.const_smul hA c

theorem IsSquareIntegrableOn.transpose {p q : Type*} [Fintype p] [Fintype q]
    {A : ℝ → Matrix p q ℝ} (hA : IsSquareIntegrableOn A) :
    IsSquareIntegrableOn (fun t ↦ (A t)ᵀ) :=
  (matrixTransposeCLM (p := p) (q := q)).comp_memLp' hA

theorem IsSquareIntegrableOn.congr_ae {p q : Type*} [Fintype p] [Fintype q]
    {A B : ℝ → Matrix p q ℝ} (hA : IsSquareIntegrableOn A)
    (hAB : A =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] B) : IsSquareIntegrableOn B :=
  MemLp.ae_eq hAB hA

/-- Every continuous matrix curve on `[0, 1]` is square-integrable on `[0, 1]`. -/
theorem isSquareIntegrableOn_of_continuousOn {p q : Type*} [Fintype p] [Fintype q]
    {A : ℝ → Matrix p q ℝ} (hA : ContinuousOn A (Icc (0 : ℝ) 1)) : IsSquareIntegrableOn A := by
  obtain ⟨M, _, hM⟩ := exists_norm_bound_of_continuousOn_unitInterval hA
  exact MemLp.of_bound (hA.aestronglyMeasurable measurableSet_Icc) M
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hM t ht)

/-- Left multiplication by a continuous matrix curve on `[0, 1]` preserves
`IsSquareIntegrableOn`. -/
theorem IsSquareIntegrableOn.continuousOn_mul {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    {C : ℝ → Matrix p q ℝ} {A : ℝ → Matrix q r ℝ}
    (hC : ContinuousOn C (Icc (0 : ℝ) 1)) (hA : IsSquareIntegrableOn A) :
    IsSquareIntegrableOn (fun t ↦ C t * A t) := by
  obtain ⟨M, _, hM⟩ := exists_norm_bound_of_continuousOn_unitInterval hC
  have hcont := (isBoundedBilinearMap_matrix_mul (p := p) (q := q) (r := r)).continuous
  refine MemLp.of_le_mul (c := M) hA
    (hcont.comp_aestronglyMeasurable₂
      (hC.aestronglyMeasurable measurableSet_Icc) hA.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (Matrix.frobenius_norm_mul (C t) (A t)).trans
    (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _))

/-- Right multiplication by a continuous matrix curve on `[0, 1]` preserves
`IsSquareIntegrableOn`. -/
theorem IsSquareIntegrableOn.mul_continuousOn {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    {A : ℝ → Matrix p q ℝ} {C : ℝ → Matrix q r ℝ}
    (hA : IsSquareIntegrableOn A) (hC : ContinuousOn C (Icc (0 : ℝ) 1)) :
    IsSquareIntegrableOn (fun t ↦ A t * C t) := by
  have heq : (fun t ↦ A t * C t) = fun t ↦ ((C t)ᵀ * (A t)ᵀ)ᵀ := by
    funext t
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  rw [heq]
  exact (hA.transpose.continuousOn_mul
    ((matrixTransposeCLM (p := q) (q := r)).continuous.comp_continuousOn hC)).transpose

/-- Every square-integrable matrix curve on `[0, 1]` is Bochner-integrable on `[0, 1]`. -/
theorem IsSquareIntegrableOn.integrableOn {p q : Type*} [Fintype p] [Fintype q]
    {A : ℝ → Matrix p q ℝ} (hA : IsSquareIntegrableOn A) : IntegrableOn A (Icc (0 : ℝ) 1) :=
  hA.integrable one_le_two

/-- Every square-integrable matrix curve on `[0, 1]` has integrable Frobenius norm on `[0, 1]`. -/
theorem IsSquareIntegrableOn.integrableOn_norm {p q : Type*} [Fintype p] [Fintype q]
    {A : ℝ → Matrix p q ℝ} (hA : IsSquareIntegrableOn A) :
    IntegrableOn (fun t ↦ ‖A t‖) (Icc (0 : ℝ) 1) :=
  hA.integrableOn.norm

/-- Every square-integrable matrix curve on `[0, 1]` has integrable squared Frobenius norm on
`[0, 1]`. -/
theorem IsSquareIntegrableOn.integrableOn_norm_sq {p q : Type*} [Fintype p] [Fintype q]
    {A : ℝ → Matrix p q ℝ} (hA : IsSquareIntegrableOn A) :
    IntegrableOn (fun t ↦ ‖A t‖ ^ 2) (Icc (0 : ℝ) 1) :=
  (memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).mp hA

/-- Every square-integrable matrix curve on `[0, 1]` has integrable Gram trace
`t ↦ (A t * (A t)ᵀ).trace` on `[0, 1]`. -/
theorem IsSquareIntegrableOn.integrableOn_trace_mul_transpose {p q : Type*} [Fintype p] [Fintype q]
    {A : ℝ → Matrix p q ℝ} (hA : IsSquareIntegrableOn A) :
    IntegrableOn (fun t ↦ (A t * (A t)ᵀ).trace) (Icc (0 : ℝ) 1) := by
  simpa only [frobenius_norm_sq_eq_trace_mul_transpose] using hA.integrableOn_norm_sq

/-- A pair `(K, Φ)` of `n × n` matrix curves on `[0, 1]` satisfies the linear state-transition
system when `Φ` is absolutely continuous on `[0, 1]`, starts at `Φ 0 = 1`, takes values in
$\mathrm{GL}(n)$ on `[0, 1]`, and satisfies `HasDerivWithinAt Φ (K t * Φ t) (Set.Icc 0 1) t`
whenever `Φ` is differentiable within `[0, 1]` at `t ∈ [0, 1]`. -/
def IsStateTransitionPair {n : ℕ} (K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  AbsolutelyContinuousOnInterval Φ 0 1 ∧
    Φ 0 = 1 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, IsUnit (Φ t)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ Φ (Icc (0 : ℝ) 1) t →
        HasDerivWithinAt Φ (K t * Φ t) (Icc (0 : ℝ) 1) t)

/-- Definitional unfolding of `IsStateTransitionPair`. -/
theorem isStateTransitionPair_def {n : ℕ} (K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsStateTransitionPair K Φ =
      (AbsolutelyContinuousOnInterval Φ 0 1 ∧
        Φ 0 = 1 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, IsUnit (Φ t)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          DifferentiableWithinAt ℝ Φ (Icc (0 : ℝ) 1) t →
            HasDerivWithinAt Φ (K t * Φ t) (Icc (0 : ℝ) 1) t)) := rfl

@[simp, grind =]
theorem isStateTransitionPair_iff {n : ℕ} {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsStateTransitionPair K Φ ↔
      AbsolutelyContinuousOnInterval Φ 0 1 ∧
        Φ 0 = 1 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, IsUnit (Φ t)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          DifferentiableWithinAt ℝ Φ (Icc (0 : ℝ) 1) t →
            HasDerivWithinAt Φ (K t * Φ t) (Icc (0 : ℝ) 1) t) := Iff.rfl

theorem IsStateTransitionPair.absolutelyContinuousOnInterval {n : ℕ}
    {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ} (h : IsStateTransitionPair K Φ) :
    AbsolutelyContinuousOnInterval Φ 0 1 := h.1

theorem IsStateTransitionPair.initial {n : ℕ} {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : IsStateTransitionPair K Φ) : Φ 0 = 1 := h.2.1

theorem IsStateTransitionPair.isUnit {n : ℕ} {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : IsStateTransitionPair K Φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : IsUnit (Φ t) :=
  h.2.2.1 t ht

theorem IsStateTransitionPair.hasDerivWithinAt {n : ℕ} {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : IsStateTransitionPair K Φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hd : DifferentiableWithinAt ℝ Φ (Icc (0 : ℝ) 1) t) :
    HasDerivWithinAt Φ (K t * Φ t) (Icc (0 : ℝ) 1) t :=
  h.2.2.2 t ht hd

theorem IsStateTransitionPair.continuousOn {n : ℕ} {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : IsStateTransitionPair K Φ) : ContinuousOn Φ (Icc (0 : ℝ) 1) := by
  simpa only [uIcc_of_le zero_le_one] using h.absolutelyContinuousOnInterval.continuousOn

theorem IsStateTransitionPair.hasDerivAt_of_mem_Ioo {n : ℕ} {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : IsStateTransitionPair K Φ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hd : DifferentiableAt ℝ Φ t) : HasDerivAt Φ (K t * Φ t) t :=
  (h.hasDerivWithinAt (Ioo_subset_Icc_self ht) hd.differentiableWithinAt).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- Every state-transition pair satisfies `HasDerivAt Φ (K t * Φ t) t` for almost every
`t ∈ [0, 1]`. -/
theorem IsStateTransitionPair.ae_hasDerivAt {n : ℕ} {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : IsStateTransitionPair K Φ) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt Φ (K t * Φ t) t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  have hne1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
  have hbv := h.absolutelyContinuousOnInterval.boundedVariationOn
  filter_upwards [hbv.ae_differentiableAt_of_mem_uIcc, hne0, hne1] with t hdiff ht0 ht1 ht
  exact h.hasDerivAt_of_mem_Ioo ⟨ht.1.lt_of_ne' ht0, ht.2.lt_of_ne ht1⟩
    (hdiff (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht))

/-- Every state-transition pair satisfies the Carathéodory integral equation
`Φ t = 1 + ∫ s in 0..t, K s * Φ s` on `[0, 1]`. -/
theorem IsStateTransitionPair.eq_one_add_intervalIntegral {n : ℕ}
    {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ} (h : IsStateTransitionPair K Φ) :
    ∀ t ∈ Icc (0 : ℝ) 1, Φ t = 1 + ∫ s in (0 : ℝ)..t, K s * Φ s := by
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc 0 1 := by
    rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2
  have hac_t : AbsolutelyContinuousOnInterval Φ 0 t := h.absolutelyContinuousOnInterval.mono hsub
  have hae_t : ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt Φ (K s * Φ s) s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h.ae_hasDerivAt] with s hs hmem
    rw [uIoc_of_le ht.1] at hmem
    exact hs ⟨hmem.1.le, hmem.2.trans ht.2⟩
  have hint := hac_t.integral_eq_sub_of_ae_hasDerivAt hae_t
  rw [h.initial] at hint
  exact eq_add_of_sub_eq' hint.symm

/-- Every state-transition pair automatically has a Bochner-integrable gain `K` on `[0, 1]`. -/
theorem IsStateTransitionPair.integrableOn_gain {n : ℕ} {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : IsStateTransitionPair K Φ) : IntegrableOn K (Icc (0 : ℝ) 1) := by
  have hae : ∀ᵐ s, s ∈ uIoc 0 1 → HasDerivAt Φ (K s * Φ s) s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h.ae_hasDerivAt] with s hs hmem
    rw [uIoc_of_le zero_le_one] at hmem
    exact hs (Ioc_subset_Icc_self hmem)
  have hKΦ : IntegrableOn (fun s ↦ K s * Φ s) (Icc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      (h.absolutelyContinuousOnInterval.intervalIntegrable_of_ae_hasDerivAt hae)
  have hΦinv : ContinuousOn (fun s ↦ (Φ s)⁻¹) (Icc (0 : ℝ) 1) :=
    continuousOn_matrix_inv h.continuousOn fun s hs ↦ h.isUnit hs
  obtain ⟨C, _, hC⟩ := exists_norm_bound_of_continuousOn_unitInterval hΦinv
  have hprod : IntegrableOn (fun s ↦ (K s * Φ s) * (Φ s)⁻¹) (Icc (0 : ℝ) 1) := by
    have hcont :=
      (isBoundedBilinearMap_matrix_mul (p := Fin n) (q := Fin n) (r := Fin n)).continuous
    refine (hKΦ.norm.mul_const C).mono'
      (hcont.comp_aestronglyMeasurable₂ hKΦ.aestronglyMeasurable
        (hΦinv.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (Matrix.frobenius_norm_mul _ _).trans
      (mul_le_mul_of_nonneg_left (hC s hs) (norm_nonneg _))
  refine hprod.congr_fun (fun s hs ↦ ?_) measurableSet_Icc
  exact Matrix.mul_nonsing_inv_cancel_right (A := Φ s) (K s)
    ((Matrix.isUnit_iff_isUnit_det (Φ s)).mp (h.isUnit hs))

lemma isCaratheodoryLipschitzOn_leftMul {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK : IntegrableOn K (Icc (0 : ℝ) 1)) :
    ODE.IsCaratheodoryLipschitzOn (fun t X ↦ K t * X) 0 1 (fun t ↦ ‖K t‖) := by
  refine ⟨zero_le_one, hK.norm, Eventually.of_forall fun _ ↦ norm_nonneg _,
    fun X ↦ ?_, by simp, Eventually.of_forall fun t X Y ↦ ?_⟩
  · exact ((matrixMulCLM (p := Fin n) (q := Fin n) (r := Fin n)).flip
      X).continuous.comp_aestronglyMeasurable hK.aestronglyMeasurable
  · rw [← Matrix.mul_sub]
    exact Matrix.frobenius_norm_mul (K t) (X - Y)

lemma isCaratheodoryLipschitzOn_negRightMul {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK : IntegrableOn K (Icc (0 : ℝ) 1)) :
    ODE.IsCaratheodoryLipschitzOn (fun t Y ↦ -(Y * K t)) 0 1 (fun t ↦ ‖K t‖) := by
  refine ⟨zero_le_one, hK.norm, Eventually.of_forall fun _ ↦ norm_nonneg _,
    fun Y ↦ ?_, by simp, Eventually.of_forall fun t X Y ↦ ?_⟩
  · exact ((matrixMulCLM (p := Fin n) (q := Fin n)
      (r := Fin n) Y).continuous.comp_aestronglyMeasurable hK.aestronglyMeasurable).neg
  · calc ‖-(X * K t) - -(Y * K t)‖
      _ = ‖(Y - X) * K t‖ := by rw [neg_sub_neg, ← Matrix.sub_mul]
      _ ≤ ‖Y - X‖ * ‖K t‖ := Matrix.frobenius_norm_mul _ _
      _ = ‖K t‖ * ‖X - Y‖ := by rw [norm_sub_rev, mul_comm]

/-- Global Carathéodory state-transition curve on `[0, 1]` associated with a matrix gain
`K : ℝ → Matrix (Fin n) (Fin n) ℝ` (defined as the unique Carathéodory solution of
`Φ(t) = 1 + ∫ s in 0..t, K s * Φ s` when `K` is integrable on `[0, 1]`, and the constant identity
matrix otherwise). -/
noncomputable def stateTransition {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    ℝ → Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact if hK : IntegrableOn K (Icc (0 : ℝ) 1)
    then (isCaratheodoryLipschitzOn_leftMul hK).forwardSol 1
    else fun _ ↦ 1

@[simp, grind =]
theorem stateTransition_zero {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    stateTransition K 0 = 1 := by
  classical
  dsimp [stateTransition]
  split_ifs with hK
  · exact (isCaratheodoryLipschitzOn_leftMul hK).forwardSol_initial 1
  · rfl

theorem continuousOn_stateTransition {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    ContinuousOn (stateTransition K) (Icc (0 : ℝ) 1) := by
  classical
  dsimp [stateTransition]
  split_ifs with hK
  · exact (isCaratheodoryLipschitzOn_leftMul hK).continuousOn_forwardSol 1
  · exact continuousOn_const

theorem absolutelyContinuousOnInterval_stateTransition {n : ℕ}
    {K : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    AbsolutelyContinuousOnInterval (stateTransition K) 0 1 := by
  classical
  dsimp [stateTransition]
  split_ifs with hK
  · exact (isCaratheodoryLipschitzOn_leftMul hK).absolutelyContinuousOnInterval_forwardSol 1
  · exact (LipschitzWith.const
      (1 : Matrix (Fin n) (Fin n) ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval

/-- Integral equation satisfied by `stateTransition K` on `[0, 1]` for integrable `K`. -/
theorem stateTransition_eq_one_add_intervalIntegral {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK : IntegrableOn K (Icc (0 : ℝ) 1)) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      stateTransition K t = 1 + ∫ s in (0 : ℝ)..t, K s * stateTransition K s := by
  classical
  have hdef : stateTransition K = (isCaratheodoryLipschitzOn_leftMul hK).forwardSol 1 := by
    simp [stateTransition, hK]
  rw [hdef]
  exact (isCaratheodoryLipschitzOn_leftMul hK).forwardSol_eq_add_intervalIntegral 1

/-- Almost-everywhere ODE satisfied by `stateTransition K` on `[0, 1]` for integrable `K`. -/
theorem ae_hasDerivAt_stateTransition {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK : IntegrableOn K (Icc (0 : ℝ) 1)) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      HasDerivAt (stateTransition K) (K t * stateTransition K t) t := by
  classical
  have hdef : stateTransition K = (isCaratheodoryLipschitzOn_leftMul hK).forwardSol 1 := by
    simp [stateTransition, hK]
  rw [hdef]
  exact (isCaratheodoryLipschitzOn_leftMul hK).ae_hasDerivAt_forwardSol 1

/-- Uniqueness of continuous solutions to `Φ t = 1 + ∫ s in 0..t, K s * Φ s` on `[0, 1]`. -/
theorem eqOn_stateTransition_of_eq_one_add_intervalIntegral {n : ℕ}
    {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hK : IntegrableOn K (Icc (0 : ℝ) 1))
    (hΦ : ContinuousOn Φ (Icc (0 : ℝ) 1))
    (hsol : ∀ t ∈ Icc (0 : ℝ) 1, Φ t = 1 + ∫ s in (0 : ℝ)..t, K s * Φ s) :
    EqOn Φ (stateTransition K) (Icc (0 : ℝ) 1) := by
  classical
  have hdef : stateTransition K = (isCaratheodoryLipschitzOn_leftMul hK).forwardSol 1 := by
    simp [stateTransition, hK]
  rw [hdef]
  exact (isCaratheodoryLipschitzOn_leftMul hK).eqOn_forwardSol_of_eq_add_intervalIntegral hΦ hsol

/-- Every `IsStateTransitionPair K Φ` agrees with `stateTransition K` on `[0, 1]`. -/
theorem IsStateTransitionPair.eqOn_stateTransition {n : ℕ} {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : IsStateTransitionPair K Φ) : EqOn Φ (stateTransition K) (Icc (0 : ℝ) 1) :=
  eqOn_stateTransition_of_eq_one_add_intervalIntegral h.integrableOn_gain h.continuousOn
    h.eq_one_add_intervalIntegral

/-- Almost-everywhere congruence of integrable gains preserves `stateTransition` on `[0, 1]`. -/
theorem stateTransition_eqOn_of_ae_eq {n : ℕ} {K₁ K₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK₁ : IntegrableOn K₁ (Icc (0 : ℝ) 1))
    (hae : K₁ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] K₂) :
    EqOn (stateTransition K₁) (stateTransition K₂) (Icc (0 : ℝ) 1) := by
  have hK₂ : IntegrableOn K₂ (Icc (0 : ℝ) 1) := hK₁.congr hae
  refine eqOn_stateTransition_of_eq_one_add_intervalIntegral hK₂ continuousOn_stateTransition
    fun t ht ↦ ?_
  rw [stateTransition_eq_one_add_intervalIntegral hK₁ t ht]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hmem
  rw [uIoc_of_le ht.1] at hmem
  rw [hs ⟨hmem.1.le, hmem.2.trans ht.2⟩]

private lemma adjointInverse_mul_stateTransition {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK : IntegrableOn K (Icc (0 : ℝ) 1)) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      (isCaratheodoryLipschitzOn_negRightMul hK).forwardSol 1 t * stateTransition K t = 1 := by
  set Ψ := (isCaratheodoryLipschitzOn_negRightMul hK).forwardSol 1
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc 0 1 := by
    rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2
  have hΨ_ac : AbsolutelyContinuousOnInterval Ψ 0 t :=
    ((isCaratheodoryLipschitzOn_negRightMul hK).absolutelyContinuousOnInterval_forwardSol 1).mono
      hsub
  have hΦ_ac : AbsolutelyContinuousOnInterval (stateTransition K) 0 t :=
    absolutelyContinuousOnInterval_stateTransition.mono hsub
  have hΨ_ae : ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt Ψ (-(Ψ s * K s)) s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      ((isCaratheodoryLipschitzOn_negRightMul hK).ae_hasDerivAt_forwardSol 1)] with s hs hmem
    rw [uIoc_of_le ht.1] at hmem
    exact hs ⟨hmem.1.le, hmem.2.trans ht.2⟩
  have hΦ_ae : ∀ᵐ s, s ∈ uIoc 0 t →
      HasDerivAt (stateTransition K) (K s * stateTransition K s) s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (ae_hasDerivAt_stateTransition hK)] with s hs hmem
    rw [uIoc_of_le ht.1] at hmem
    exact hs ⟨hmem.1.le, hmem.2.trans ht.2⟩
  have hibp := hΨ_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hΦ_ac hΨ_ae hΦ_ae
  have hΨ0 : Ψ 0 = 1 := (isCaratheodoryLipschitzOn_negRightMul hK).forwardSol_initial 1
  rw [hΨ0, stateTransition_zero, one_mul] at hibp
  have hcancel : (∫ s in (0 : ℝ)..t, Ψ s * (K s * stateTransition K s)) +
      (∫ s in (0 : ℝ)..t, -(Ψ s * K s) * stateTransition K s) = 0 := by
    have hi1 :=
      (hΦ_ac.intervalIntegrable_of_ae_hasDerivAt hΦ_ae).continuousOn_mul hΨ_ac.continuousOn
    have hi2 :=
      (hΨ_ac.intervalIntegrable_of_ae_hasDerivAt hΨ_ae).mul_continuousOn hΦ_ac.continuousOn
    rw [← intervalIntegral.integral_add hi1 hi2]
    convert intervalIntegral.integral_zero (a := (0 : ℝ)) (b := t) using 2
    ext s
    simp [Matrix.mul_assoc]
  have hsub0 : Ψ t * stateTransition K t - 1 = 0 := by
    have h1 := congrArg (· + ∫ s in (0 : ℝ)..t, -(Ψ s * K s) * stateTransition K s) hibp
    simpa only [sub_add_cancel, hcancel] using h1.symm
  exact sub_eq_zero.mp hsub0

/-- For every `K : ℝ → Matrix (Fin n) (Fin n) ℝ` and every `t ∈ [0, 1]`, `stateTransition K t` lies
in $\mathrm{GL}(n)$. -/
theorem isUnit_stateTransition {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : IsUnit (stateTransition K t) := by
  classical
  by_cases hK : IntegrableOn K (Icc (0 : ℝ) 1)
  · have hleft := adjointInverse_mul_stateTransition hK t ht
    have hdet : IsUnit (stateTransition K t).det :=
      isUnit_iff_exists_inv'.mpr ⟨_, by rw [← Matrix.det_mul, hleft, Matrix.det_one]⟩
    exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  · simp [stateTransition, hK]

/-- Pointwise inverse of `stateTransition K` is absolutely continuous on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_inv_stateTransition {n : ℕ}
    (K : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ (stateTransition K t)⁻¹) 0 1 := by
  classical
  by_cases hK : IntegrableOn K (Icc (0 : ℝ) 1)
  · refine (((isCaratheodoryLipschitzOn_negRightMul hK).absolutelyContinuousOnInterval_forwardSol
      1).congr fun t ht ↦ ?_)
    rw [uIcc_of_le zero_le_one] at ht
    exact (Matrix.inv_eq_left_inv (adjointInverse_mul_stateTransition hK t ht)).symm
  · have heq : (fun t ↦ (stateTransition K t)⁻¹) = fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext t; simp [stateTransition, hK]
    rw [heq]
    exact (LipschitzWith.const
      (1 : Matrix (Fin n) (Fin n) ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval

/-- Almost-everywhere derivative of `t ↦ (stateTransition K t)⁻¹` on `[0, 1]` for integrable `K`. -/
theorem ae_hasDerivAt_inv_stateTransition {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK : IntegrableOn K (Icc (0 : ℝ) 1)) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      HasDerivAt (fun s ↦ (stateTransition K s)⁻¹) (-(stateTransition K t)⁻¹ * K t) t := by
  set Ψ := (isCaratheodoryLipschitzOn_negRightMul hK).forwardSol 1
  have hEq : ∀ s ∈ Icc (0 : ℝ) 1, (stateTransition K s)⁻¹ = Ψ s :=
    fun s hs ↦ Matrix.inv_eq_left_inv (adjointInverse_mul_stateTransition hK s hs)
  rw [ae_restrict_iff' measurableSet_Icc]
  have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  have hne1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
    ((isCaratheodoryLipschitzOn_negRightMul hK).ae_hasDerivAt_forwardSol 1),
    hne0, hne1] with t hΨt ht0 ht1 ht
  have hoo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.lt_of_ne' ht0, ht.2.lt_of_ne ht1⟩
  have hd : HasDerivAt Ψ (-(stateTransition K t)⁻¹ * K t) t := by
    simpa only [hEq t ht, Matrix.neg_mul] using hΨt ht
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hoo.1 hoo.2] with s hs
  exact hEq s hs

/-- For any `IsStateTransitionPair K Φ`, the inverse curve `t ↦ (Φ t)⁻¹` is absolutely continuous on
`[0, 1]`. -/
theorem IsStateTransitionPair.absolutelyContinuousOnInterval_inv {n : ℕ}
    {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ} (h : IsStateTransitionPair K Φ) :
    AbsolutelyContinuousOnInterval (fun t ↦ (Φ t)⁻¹) 0 1 := by
  refine (absolutelyContinuousOnInterval_inv_stateTransition K).congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [h.eqOn_stateTransition ht]

/-- For any `IsStateTransitionPair K Φ`, the inverse curve satisfies
`HasDerivAt (fun s ↦ (Φ s)⁻¹) (-(Φ t)⁻¹ * K t) t` for almost every `t ∈ [0, 1]`. -/
theorem IsStateTransitionPair.ae_hasDerivAt_inv {n : ℕ}
    {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ} (h : IsStateTransitionPair K Φ) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      HasDerivAt (fun s ↦ (Φ s)⁻¹) (-(Φ t)⁻¹ * K t) t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  have hne1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
    (ae_hasDerivAt_inv_stateTransition h.integrableOn_gain),
    hne0, hne1] with t hinv ht0 ht1 ht
  have hoo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.lt_of_ne' ht0, ht.2.lt_of_ne ht1⟩
  have hd : HasDerivAt (fun s ↦ (stateTransition K s)⁻¹) (-(Φ t)⁻¹ * K t) t := by
    simpa only [h.eqOn_stateTransition ht] using hinv ht
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hoo.1 hoo.2] with s hs
  rw [h.eqOn_stateTransition hs]

/-- Canonical version of an integrable matrix gain `K` aligned with `stateTransition K` at every
point of `[0, 1]` where `stateTransition K` is differentiable within `[0, 1]`. -/
noncomputable def alignedGain {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact if t ∈ Icc (0 : ℝ) 1 ∧
      DifferentiableWithinAt ℝ (stateTransition K) (Icc (0 : ℝ) 1) t
    then timeDeriv (stateTransition K) t * (stateTransition K t)⁻¹
    else K t

/-- `alignedGain K` agrees with `K` almost everywhere on `[0, 1]` whenever `K` is integrable on
`[0, 1]`. -/
theorem alignedGain_ae_eq {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK : IntegrableOn K (Icc (0 : ℝ) 1)) :
    alignedGain K =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] K := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
    (ae_hasDerivAt_stateTransition hK)] with t hderiv ht
  have hdw : HasDerivWithinAt (stateTransition K) (K t * stateTransition K t) (Icc (0 : ℝ) 1) t :=
    (hderiv ht).hasDerivWithinAt
  have hd : DifferentiableWithinAt ℝ (stateTransition K) (Icc (0 : ℝ) 1) t :=
    hdw.differentiableWithinAt
  have htd : timeDeriv (stateTransition K) t = K t * stateTransition K t :=
    timeDeriv_eq_of_hasDerivWithinAt ht hdw
  classical
  simp only [alignedGain, ht, hd, and_self, ↓reduceIte, htd]
  exact Matrix.mul_nonsing_inv_cancel_right (A := stateTransition K t) (K t)
    ((Matrix.isUnit_iff_isUnit_det (stateTransition K t)).mp (isUnit_stateTransition K ht))

/-- `alignedGain K` preserves square-integrability on `[0, 1]`. -/
theorem IsSquareIntegrableOn.alignedGain {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hK : IsSquareIntegrableOn K) : IsSquareIntegrableOn (alignedGain K) :=
  hK.congr_ae (alignedGain_ae_eq hK.integrableOn).symm

/-- For every integrable gain `K` on `[0, 1]`, `(alignedGain K, stateTransition K)` is a genuine
`IsStateTransitionPair`. -/
theorem isStateTransitionPair_alignedGain {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (_hK : IntegrableOn K (Icc (0 : ℝ) 1)) :
    IsStateTransitionPair (alignedGain K) (stateTransition K) := by
  refine ⟨absolutelyContinuousOnInterval_stateTransition, stateTransition_zero K,
    fun t ht ↦ isUnit_stateTransition K ht, fun t ht hd ↦ ?_⟩
  classical
  have hdet : IsUnit (stateTransition K t).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_stateTransition K ht)
  have hgain : alignedGain K t * stateTransition K t = timeDeriv (stateTransition K) t := by
    simp only [alignedGain, ht, hd, and_self, ↓reduceIte,
      Matrix.nonsing_inv_mul_cancel_right _ _ hdet]
  rw [hgain]
  exact hd.hasDerivWithinAt

/-- When `K` is continuous on `[0, 1]`, `stateTransition K` is `C¹` on `[0, 1]` and
`(K, stateTransition K)` satisfies `IsStateTransitionPair` directly with `timeDeriv` equal to
`K t * stateTransition K t` everywhere on `[0, 1]`. -/
theorem isC1Curve_and_isStateTransitionPair_of_continuousOn {n : ℕ}
    {K : ℝ → Matrix (Fin n) (Fin n) ℝ} (hK : ContinuousOn K (Icc (0 : ℝ) 1)) :
    IsC1Curve (stateTransition K) ∧
      IsStateTransitionPair K (stateTransition K) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, timeDeriv (stateTransition K) t = K t * stateTransition K t := by
  have hK_int : IntegrableOn K (Icc (0 : ℝ) 1) := hK.integrableOn_Icc
  set g : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ K s * stateTransition K s
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    continuousOn_matrix_mul hK continuousOn_stateTransition
  have hg_ii : ∀ t ∈ Icc (0 : ℝ) 1, IntervalIntegrable g volume 0 t :=
    fun t ht ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hg_cont.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (stateTransition K) (g t) (Icc (0 : ℝ) 1) t := by
    intro t ht
    have := Fact.mk ht
    have hftc : HasDerivWithinAt (fun u ↦ (1 : Matrix (Fin n) (Fin n) ℝ) + ∫ s in (0 : ℝ)..u, g s)
        (g t) (Icc (0 : ℝ) 1) t :=
      (intervalIntegral.integral_hasDerivWithinAt_right (hg_ii t ht)
        (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
        (hg_cont t ht)).const_add 1
    exact hftc.congr (fun u hu ↦ stateTransition_eq_one_add_intervalIntegral hK_int u hu)
      (stateTransition_eq_one_add_intervalIntegral hK_int t ht)
  have htd : ∀ t ∈ Icc (0 : ℝ) 1, timeDeriv (stateTransition K) t = g t :=
    fun t ht ↦ timeDeriv_eq_of_hasDerivWithinAt ht (hderiv t ht)
  have hc1 : IsC1Curve (stateTransition K) :=
    isC1Curve_iff_differentiableOn_and_continuousOn_timeDeriv.mpr
      ⟨fun t ht ↦ (hderiv t ht).differentiableWithinAt,
        hg_cont.congr fun t ht ↦ htd t ht⟩
  refine ⟨hc1, ⟨absolutelyContinuousOnInterval_stateTransition, stateTransition_zero K,
    fun t ht ↦ isUnit_stateTransition K ht, fun t ht _ ↦ hderiv t ht⟩, htd⟩

/-- **Regularity bootstrap for state-transition pairs**: if `IsStateTransitionPair K Φ` and `K`
agrees a.e. on `[0, 1]` with a matrix curve `K_cont` that is continuous on `[0, 1]`, then `Φ` is
`C¹` on `[0, 1]`, `K` equals `K_cont` everywhere on `[0, 1]`, and `timeDeriv Φ t = K t * Φ t` holds
for every `t ∈ [0, 1]`. -/
theorem eq_and_isC1Curve_of_isStateTransitionPair_of_ae_eq_continuousOn {n : ℕ}
    {K K_cont Φ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hPair : IsStateTransitionPair K Φ)
    (hK_cont : ContinuousOn K_cont (Icc (0 : ℝ) 1))
    (hae : K =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] K_cont) :
    EqOn Φ (stateTransition K_cont) (Icc (0 : ℝ) 1) ∧
      IsC1Curve Φ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, K t = K_cont t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Φ (K t * Φ t) (Icc (0 : ℝ) 1) t) := by
  have heq_Φ : EqOn Φ (stateTransition K_cont) (Icc (0 : ℝ) 1) :=
    hPair.eqOn_stateTransition.trans (stateTransition_eqOn_of_ae_eq hPair.integrableOn_gain hae)
  obtain ⟨hc1_st, _, htd_st⟩ := isC1Curve_and_isStateTransitionPair_of_continuousOn hK_cont
  have hc1_Φ : IsC1Curve Φ := hc1_st.congr heq_Φ
  have hK_eq : ∀ t ∈ Icc (0 : ℝ) 1, K t = K_cont t := by
    intro t ht
    have hd_cont : HasDerivWithinAt Φ (K_cont t * Φ t) (Icc (0 : ℝ) 1) t := by
      have h1 := (hc1_st.hasDerivWithinAt_timeDeriv ht).congr heq_Φ (heq_Φ ht)
      rwa [htd_st t ht, ← heq_Φ ht] at h1
    have hd_K : HasDerivWithinAt Φ (K t * Φ t) (Icc (0 : ℝ) 1) t :=
      hPair.hasDerivWithinAt ht hd_cont.differentiableWithinAt
    have hmul_eq : K t * Φ t = K_cont t * Φ t :=
      (uniqueDiffOn_unitInterval t ht).eq_deriv _ hd_K hd_cont
    have hdet : IsUnit (Φ t).det := (Matrix.isUnit_iff_isUnit_det _).mp (hPair.isUnit ht)
    calc K t
      _ = (K t * Φ t) * (Φ t)⁻¹ := (Matrix.mul_nonsing_inv_cancel_right (A := Φ t) (K t) hdet).symm
      _ = (K_cont t * Φ t) * (Φ t)⁻¹ := by rw [hmul_eq]
      _ = K_cont t := Matrix.mul_nonsing_inv_cancel_right (A := Φ t) (K_cont t) hdet
  refine ⟨heq_Φ, hc1_Φ, hK_eq, fun t ht ↦ ?_⟩
  have h1 := (hc1_st.hasDerivWithinAt_timeDeriv ht).congr heq_Φ (heq_Φ ht)
  rw [htd_st t ht, ← heq_Φ ht, ← hK_eq t ht] at h1
  exact h1

/-- Differentiating `S t = Φ t * S 0 * (Φ t)ᵀ` along any state-transition pair yields the Lyapunov
equation `timeDeriv S t = K t * S t + S t * (K t)ᵀ` at every point of `[0, 1]` where `Φ` is
differentiable within `[0, 1]` (and hence a.e. on `[0, 1]`). -/
theorem lyapunov_of_isStateTransitionPair {n : ℕ} {S K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (_hS : IsC1Curve S) (hPair : IsStateTransitionPair K Φ)
    (hcov : ∀ t ∈ Icc (0 : ℝ) 1, S t = Φ t * S 0 * (Φ t)ᵀ) :
    (∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ Φ (Icc (0 : ℝ) 1) t →
        timeDeriv S t = K t * S t + S t * (K t)ᵀ) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        timeDeriv S t = K t * S t + S t * (K t)ᵀ) := by
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ Φ (Icc (0 : ℝ) 1) t →
        timeDeriv S t = K t * S t + S t * (K t)ᵀ := by
    intro t ht hd
    have hΦ' := hPair.hasDerivWithinAt ht hd
    have hΦS₀ : HasDerivWithinAt (fun s ↦ Φ s * S 0) (K t * Φ t * S 0) (Icc (0 : ℝ) 1) t := by
      simpa only [Matrix.mul_zero, add_zero] using
        hasDerivWithinAt_matrix_mul hΦ' (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (S 0))
    have hprod : HasDerivWithinAt (fun s ↦ Φ s * S 0 * (Φ s)ᵀ)
        ((K t * Φ t * S 0) * (Φ t)ᵀ + (Φ t * S 0) * (K t * Φ t)ᵀ) (Icc (0 : ℝ) 1) t :=
      hasDerivWithinAt_matrix_mul hΦS₀ (hasDerivWithinAt_matrix_transpose hΦ')
    have hS' : HasDerivWithinAt S
        (K t * (Φ t * S 0 * (Φ t)ᵀ) + (Φ t * S 0 * (Φ t)ᵀ) * (K t)ᵀ) (Icc (0 : ℝ) 1) t := by
      refine (hprod.congr (fun s hs ↦ hcov s hs) (hcov t ht)).congr_deriv ?_
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← hcov t ht] at hS'
    exact timeDeriv_eq_of_hasDerivWithinAt ht hS'
  refine ⟨hpt, ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hPair.ae_hasDerivAt] with t hdt ht
  exact hpt t ht (hdt ht).hasDerivWithinAt.differentiableWithinAt

/-- Converse covariance propagation: if `S` is `C¹` on `[0, 1]`, `(K, Φ)` is a state-transition
pair, and the Lyapunov equation `timeDeriv S t = K t * S t + S t * (K t)ᵀ` holds a.e. on `[0, 1]`,
then `S t = Φ t * S 0 * (Φ t)ᵀ` holds for all `t ∈ [0, 1]`. -/
theorem covariance_eq_of_isStateTransitionPair {n : ℕ} {S K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hS : IsC1Curve S) (hPair : IsStateTransitionPair K Φ)
    (hlyap : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      timeDeriv S t = K t * S t + S t * (K t)ᵀ) :
    ∀ t ∈ Icc (0 : ℝ) 1, S t = Φ t * S 0 * (Φ t)ᵀ := by
  set Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ (Φ s)⁻¹
  have hΨ_ac : AbsolutelyContinuousOnInterval Ψ 0 1 := hPair.absolutelyContinuousOnInterval_inv
  have hΨt_ac : AbsolutelyContinuousOnInterval (fun s ↦ (Ψ s)ᵀ) 0 1 :=
    (matrixTransposeCLM (p := Fin n)
      (q := Fin n)).lipschitzWith.comp_absolutelyContinuousOnInterval hΨ_ac
  have hmul_c1 : ContDiff ℝ 1
      (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 * p.2) :=
    (isBoundedBilinearMap_matrix_mul (p := Fin n) (q := Fin n) (r := Fin n)).contDiff
  have hΨS_ac : AbsolutelyContinuousOnInterval (fun s ↦ Ψ s * S s) 0 1 :=
    (hΨ_ac.prodMk hS.absolutelyContinuousOnInterval).comp_of_contDiffAt
      (φ := fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 * p.2)
      fun _ _ ↦ hmul_c1.contDiffAt
  have hQ_ac : AbsolutelyContinuousOnInterval (fun s ↦ Ψ s * S s * (Ψ s)ᵀ) 0 1 :=
    (hΨS_ac.prodMk hΨt_ac).comp_of_contDiffAt
      (φ := fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ p.1 * p.2)
      fun _ _ ↦ hmul_c1.contDiffAt
  have hQ_zero : ∀ᵐ s, s ∈ uIcc (0 : ℝ) 1 →
      HasDerivAt (fun τ ↦ Ψ τ * S τ * (Ψ τ)ᵀ) 0 s := by
    have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
    have hne1 : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hPair.ae_hasDerivAt_inv,
      (ae_restrict_iff' measurableSet_Icc).mp hlyap, hne0, hne1] with s hdΨ hly hs0 hs1 hmem
    rw [uIcc_of_le zero_le_one] at hmem
    have hs_ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hmem.1.lt_of_ne' hs0, hmem.2.lt_of_ne hs1⟩
    have hdS : HasDerivAt S (timeDeriv S s) s := hS.hasDerivAt_timeDeriv_of_mem_Ioo hs_ioo
    have hdΨ' : HasDerivAt Ψ (-Ψ s * K s) s := hdΨ hmem
    have hdΨt : HasDerivAt (fun τ ↦ (Ψ τ)ᵀ) (-Ψ s * K s)ᵀ s :=
      hasDerivAt_matrix_transpose hdΨ'
    have hd_all := hasDerivAt_matrix_mul (hasDerivAt_matrix_mul hdΨ' hdS) hdΨt
    refine hd_all.congr_deriv ?_
    rw [hly hmem]
    simp [Matrix.transpose_mul, Matrix.mul_add, Matrix.mul_assoc]
  obtain ⟨C, hC⟩ := hQ_ac.const_of_ae_hasDerivAt_zero hQ_zero
  have hC0 : C = S 0 := by
    have h0 := hC 0 left_mem_uIcc
    simpa [Ψ, hPair.initial] using h0.symm
  intro t ht
  have ht_eq : Ψ t * S t * (Ψ t)ᵀ = S 0 := by
    rw [← hC0]; exact hC t (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht)
  have hdet : IsUnit (Φ t).det := (Matrix.isUnit_iff_isUnit_det _).mp (hPair.isUnit ht)
  have hdet_t : IsUnit (Φ t)ᵀ.det := by simpa using hdet
  have hΦΨ : Φ t * Ψ t = 1 := Matrix.mul_nonsing_inv (Φ t) hdet
  have hΨtΦt : (Ψ t)ᵀ * (Φ t)ᵀ = 1 := by
    simpa only [Ψ, Matrix.transpose_nonsing_inv] using Matrix.nonsing_inv_mul (Φ t)ᵀ hdet_t
  calc S t
    _ = (Φ t * Ψ t) * S t * ((Ψ t)ᵀ * (Φ t)ᵀ) := by rw [hΦΨ, hΨtΦt, one_mul, mul_one]
    _ = Φ t * (Ψ t * S t * (Ψ t)ᵀ) * (Φ t)ᵀ := by simp [Matrix.mul_assoc]
    _ = Φ t * S 0 * (Φ t)ᵀ := by rw [ht_eq]

/-- Differentiating `Y t = Φ t * Y 0` along any state-transition pair yields
`timeDeriv Y t = K t * Y t` at every point of `[0, 1]` where `Φ` is differentiable within `[0, 1]`
(and hence a.e. on `[0, 1]`). -/
theorem tracer_deriv_of_isStateTransitionPair {n m : ℕ}
    {Y : ℝ → Matrix (Fin n) (Fin m) ℝ} {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (_hY : IsC1Curve Y) (hPair : IsStateTransitionPair K Φ)
    (htr : ∀ t ∈ Icc (0 : ℝ) 1, Y t = Φ t * Y 0) :
    (∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ Φ (Icc (0 : ℝ) 1) t →
        timeDeriv Y t = K t * Y t) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), timeDeriv Y t = K t * Y t) := by
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ Φ (Icc (0 : ℝ) 1) t → timeDeriv Y t = K t * Y t := by
    intro t ht hd
    have hΦ' := hPair.hasDerivWithinAt ht hd
    have hprod : HasDerivWithinAt (fun s ↦ Φ s * Y 0) (K t * Φ t * Y 0) (Icc (0 : ℝ) 1) t := by
      simpa only [Matrix.mul_zero, add_zero] using
        hasDerivWithinAt_matrix_mul hΦ' (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (Y 0))
    have hY' : HasDerivWithinAt Y (K t * Y t) (Icc (0 : ℝ) 1) t := by
      refine (hprod.congr (fun s hs ↦ htr s hs) (htr t ht)).congr_deriv ?_
      rw [Matrix.mul_assoc, ← htr t ht]
    exact timeDeriv_eq_of_hasDerivWithinAt ht hY'
  refine ⟨hpt, ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hPair.ae_hasDerivAt] with t hdt ht
  exact hpt t ht (hdt ht).hasDerivWithinAt.differentiableWithinAt

/-- Converse tracer propagation: if `Y` is `C¹` on `[0, 1]`, `(K, Φ)` is a state-transition pair,
and `timeDeriv Y t = K t * Y t` holds a.e. on `[0, 1]`, then `Y t = Φ t * Y 0` holds for all
`t ∈ [0, 1]`. -/
theorem tracer_eq_of_isStateTransitionPair {n m : ℕ}
    {Y : ℝ → Matrix (Fin n) (Fin m) ℝ} {K Φ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hY : IsC1Curve Y) (hPair : IsStateTransitionPair K Φ)
    (hdyn : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), timeDeriv Y t = K t * Y t) :
    ∀ t ∈ Icc (0 : ℝ) 1, Y t = Φ t * Y 0 := by
  set Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ (Φ s)⁻¹
  have hΨ_ac : AbsolutelyContinuousOnInterval Ψ 0 1 := hPair.absolutelyContinuousOnInterval_inv
  have hmul_c1 : ContDiff ℝ 1
      (fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ ↦ p.1 * p.2) :=
    (isBoundedBilinearMap_matrix_mul (p := Fin n) (q := Fin n) (r := Fin m)).contDiff
  have hQ_ac : AbsolutelyContinuousOnInterval (fun s ↦ Ψ s * Y s) 0 1 :=
    (hΨ_ac.prodMk hY.absolutelyContinuousOnInterval).comp_of_contDiffAt
      (φ := fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ ↦ p.1 * p.2)
      fun _ _ ↦ hmul_c1.contDiffAt
  have hQ_zero : ∀ᵐ s, s ∈ uIcc (0 : ℝ) 1 → HasDerivAt (fun τ ↦ Ψ τ * Y τ) 0 s := by
    have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
    have hne1 : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hPair.ae_hasDerivAt_inv,
      (ae_restrict_iff' measurableSet_Icc).mp hdyn, hne0, hne1] with s hdΨ hdy hs0 hs1 hmem
    rw [uIcc_of_le (zero_le_one (α := ℝ))] at hmem
    have hs_ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨hmem.1.lt_of_ne' hs0, hmem.2.lt_of_ne hs1⟩
    have hdY : HasDerivAt Y (timeDeriv Y s) s := hY.hasDerivAt_timeDeriv_of_mem_Ioo hs_ioo
    refine (hasDerivAt_matrix_mul (hdΨ hmem) hdY).congr_deriv ?_
    rw [hdy hmem]
    simp [Matrix.mul_assoc]
  obtain ⟨C, hC⟩ := hQ_ac.const_of_ae_hasDerivAt_zero hQ_zero
  have hC0 : C = Y 0 := by
    have h0 := hC 0 left_mem_uIcc
    simpa [Ψ, hPair.initial] using h0.symm
  intro t ht
  have ht_eq : Ψ t * Y t = Y 0 := by
    rw [← hC0]; exact hC t (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht)
  have hdet : IsUnit (Φ t).det := (Matrix.isUnit_iff_isUnit_det _).mp (hPair.isUnit ht)
  calc Y t
    _ = (1 : Matrix (Fin n) (Fin n) ℝ) * Y t := (Matrix.one_mul _).symm
    _ = (Φ t * Ψ t) * Y t := by rw [Matrix.mul_nonsing_inv (Φ t) hdet]
    _ = Φ t * (Ψ t * Y t) := by rw [Matrix.mul_assoc]
    _ = Φ t * Y 0 := by rw [ht_eq]

lemma isCaratheodoryLipschitzOn_affineMatrix {n : ℕ}
    {A B : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IntegrableOn A (Icc (0 : ℝ) 1)) (hB : IntegrableOn B (Icc (0 : ℝ) 1)) :
    ODE.IsCaratheodoryLipschitzOn (fun t P ↦ A t * P + B t) 0 1 (fun t ↦ ‖A t‖) := by
  refine ⟨zero_le_one, hA.norm, Eventually.of_forall fun _ ↦ norm_nonneg _,
    fun P ↦ ?_, by simpa using hB, Eventually.of_forall fun t X Y ↦ ?_⟩
  · exact (((matrixMulCLM (p := Fin n) (q := Fin n) (r := Fin n)).flip
      P).continuous.comp_aestronglyMeasurable hA.aestronglyMeasurable).add hB.aestronglyMeasurable
  · rw [add_sub_add_right_eq_sub, ← Matrix.mul_sub]
    exact Matrix.frobenius_norm_mul (A t) (X - Y)

/-- Global backward Carathéodory solution on `[0, 1]` of the affine matrix costate equation
`P(t) = P₁ - ∫ s in t..1, (A s * P s + B s)` from terminal value `P(1) = P₁`. -/
noncomputable def backwardAffineMatrixODE {n : ℕ} (A B : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (P₁ : Matrix (Fin n) (Fin n) ℝ) : ℝ → Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact if hAB : IntegrableOn A (Icc (0 : ℝ) 1) ∧ IntegrableOn B (Icc (0 : ℝ) 1)
    then (isCaratheodoryLipschitzOn_affineMatrix hAB.1 hAB.2).backwardSol P₁
    else fun _ ↦ P₁

@[simp, grind =]
theorem backwardAffineMatrixODE_one {n : ℕ} (A B : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (P₁ : Matrix (Fin n) (Fin n) ℝ) : backwardAffineMatrixODE A B P₁ 1 = P₁ := by
  classical
  dsimp [backwardAffineMatrixODE]
  split_ifs with hAB
  · exact (isCaratheodoryLipschitzOn_affineMatrix hAB.1 hAB.2).backwardSol_terminal P₁
  · rfl

theorem continuousOn_backwardAffineMatrixODE {n : ℕ} {A B : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {P₁ : Matrix (Fin n) (Fin n) ℝ} :
    ContinuousOn (backwardAffineMatrixODE A B P₁) (Icc (0 : ℝ) 1) := by
  classical
  dsimp [backwardAffineMatrixODE]
  split_ifs with hAB
  · exact (isCaratheodoryLipschitzOn_affineMatrix hAB.1 hAB.2).continuousOn_backwardSol P₁
  · exact continuousOn_const

theorem absolutelyContinuousOnInterval_backwardAffineMatrixODE {n : ℕ}
    {A B : ℝ → Matrix (Fin n) (Fin n) ℝ} {P₁ : Matrix (Fin n) (Fin n) ℝ} :
    AbsolutelyContinuousOnInterval (backwardAffineMatrixODE A B P₁) 0 1 := by
  classical
  dsimp [backwardAffineMatrixODE]
  split_ifs with hAB
  · exact (isCaratheodoryLipschitzOn_affineMatrix hAB.1
      hAB.2).absolutelyContinuousOnInterval_backwardSol P₁
  · exact (LipschitzWith.const P₁).lipschitzOnWith.absolutelyContinuousOnInterval

theorem backwardAffineMatrixODE_eq_sub_intervalIntegral {n : ℕ}
    {A B : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : IntegrableOn A (Icc (0 : ℝ) 1))
    (hB : IntegrableOn B (Icc (0 : ℝ) 1)) (P₁ : Matrix (Fin n) (Fin n) ℝ) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      backwardAffineMatrixODE A B P₁ t =
        P₁ - ∫ s in t..1, (A s * backwardAffineMatrixODE A B P₁ s + B s) := by
  classical
  have hAB : IntegrableOn A (Icc (0 : ℝ) 1) ∧ IntegrableOn B (Icc (0 : ℝ) 1) := ⟨hA, hB⟩
  have hdef : backwardAffineMatrixODE A B P₁ =
      (isCaratheodoryLipschitzOn_affineMatrix hAB.1 hAB.2).backwardSol P₁ := by
    simp [backwardAffineMatrixODE, hAB]
  rw [hdef]
  exact (isCaratheodoryLipschitzOn_affineMatrix hAB.1 hAB.2).backwardSol_eq_sub_intervalIntegral P₁

theorem ae_hasDerivAt_backwardAffineMatrixODE {n : ℕ}
    {A B : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : IntegrableOn A (Icc (0 : ℝ) 1))
    (hB : IntegrableOn B (Icc (0 : ℝ) 1)) (P₁ : Matrix (Fin n) (Fin n) ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      HasDerivAt (backwardAffineMatrixODE A B P₁)
        (A t * backwardAffineMatrixODE A B P₁ t + B t) t := by
  classical
  have hAB : IntegrableOn A (Icc (0 : ℝ) 1) ∧ IntegrableOn B (Icc (0 : ℝ) 1) := ⟨hA, hB⟩
  have hdef : backwardAffineMatrixODE A B P₁ =
      (isCaratheodoryLipschitzOn_affineMatrix hAB.1 hAB.2).backwardSol P₁ := by
    simp [backwardAffineMatrixODE, hAB]
  rw [hdef]
  exact (isCaratheodoryLipschitzOn_affineMatrix hAB.1 hAB.2).ae_hasDerivAt_backwardSol P₁

/-- When `A` and `B` are continuous on `[0, 1]`, `backwardAffineMatrixODE A B P₁` is `C¹` on
`[0, 1]` and satisfies `HasDerivWithinAt` everywhere on `[0, 1]`. -/
theorem isC1Curve_and_hasDerivWithinAt_backwardAffineMatrixODE {n : ℕ}
    {A B : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : ContinuousOn A (Icc (0 : ℝ) 1))
    (hB : ContinuousOn B (Icc (0 : ℝ) 1)) (P₁ : Matrix (Fin n) (Fin n) ℝ) :
    IsC1Curve (backwardAffineMatrixODE A B P₁) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (backwardAffineMatrixODE A B P₁)
          (A t * backwardAffineMatrixODE A B P₁ t + B t) (Icc (0 : ℝ) 1) t := by
  set P := backwardAffineMatrixODE A B P₁
  set g : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ A s * P s + B s
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    (continuousOn_matrix_mul hA continuousOn_backwardAffineMatrixODE).add hB
  have hg_ii : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hg_cont.integrableOn_Icc
  have hsol := backwardAffineMatrixODE_eq_sub_intervalIntegral
    hA.integrableOn_Icc hB.integrableOn_Icc P₁
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt P (g t) (Icc (0 : ℝ) 1) t := by
    intro t ht
    have := Fact.mk ht
    have hgi : IntervalIntegrable g volume t 1 :=
      hg_ii.mono_set (by
        rw [uIcc_of_le ht.2, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_left ht.1)
    have hftc : HasDerivWithinAt (fun u ↦ P₁ - ∫ s in u..1, g s) (g t) (Icc (0 : ℝ) 1) t := by
      have hleft : HasDerivWithinAt (fun u ↦ ∫ s in u..1, g s) (-g t) (Icc (0 : ℝ) 1) t :=
        intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_left hgi
          (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
          ((hg_cont t ht).mono_left inf_le_left)
      have hneg : HasDerivWithinAt (fun u ↦ -∫ s in u..1, g s) (g t) (Icc (0 : ℝ) 1) t := by
        have hneg1 := hleft.neg
        simp only [neg_neg] at hneg1
        exact hneg1
      simpa only [sub_eq_add_neg] using hneg.const_add P₁
    exact hftc.congr (fun u hu ↦ hsol u hu) (hsol t ht)
  have htd : ∀ t ∈ Icc (0 : ℝ) 1, timeDeriv P t = g t :=
    fun t ht ↦ timeDeriv_eq_of_hasDerivWithinAt ht (hderiv t ht)
  refine ⟨isC1Curve_iff_differentiableOn_and_continuousOn_timeDeriv.mpr
    ⟨fun t ht ↦ (hderiv t ht).differentiableWithinAt,
      hg_cont.congr fun t ht ↦ htd t ht⟩, hderiv⟩

end SquareIntegrableAndStateTransition

end Papers.arxiv_2505_01975
