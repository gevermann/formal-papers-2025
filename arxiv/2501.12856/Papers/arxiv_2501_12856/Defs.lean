module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Syafiie, Aries Subiantoro, Vivi
   Andasari, Fernando Tadeo, "Systems of ODEs Parameters Estimation by Using Stochastic
   Newton-Raphson and Gradient Descent Methods", arXiv:2501.12856,
   https://arxiv.org/abs/2501.12856. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.NonuniformForward
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Ring

/-!
# Definitions for ODE Parameter Estimation via Stochastic Newton-Raphson and Gradient Descent

Core mathematical definitions and `@[simp]` evaluation APIs for `arXiv:2501.12856`
(*Systems of ODEs Parameters Estimation by Using Stochastic Newton-Raphson and Gradient Descent
Methods* by S. Syafiie, A. Subiantoro, V. Andasari, and F. Tadeo):
non-uniform discrete derivative approximations along sample grids, stacked ODE residual vectors,
Fréchet parameter Jacobian matrices, Gauss-Newton / Newton-Raphson updates, uniform subset-sampling
Stochastic Newton-Raphson (SNR), adaptive step-size Gradient Descent (GD), Stochastic Gradient
Descent (SGD), and constrained Nonlinear Least Squares (NLS) objectives.

## Main declarations

* `Papers.arxiv_2501_12856.discreteDeriv1`, `Papers.arxiv_2501_12856.discreteDeriv2`:
  first-order and second-order non-uniform forward discrete derivative approximations along data
  grids.
* `Papers.arxiv_2501_12856.stackedResidual`, `Papers.arxiv_2501_12856.jacobianMatrix`,
  `Papers.arxiv_2501_12856.paramJacobian`: stacked ODE residual vector `E(t, x, a)` and
  Fréchet parameter Jacobian matrices `∇_a g(a)` and `∇_a F(t, x, a)`.
* `Papers.arxiv_2501_12856.gaussNewtonStep`, `Papers.arxiv_2501_12856.gaussNewtonIter`,
  `Papers.arxiv_2501_12856.squareNewtonStep`, `Papers.arxiv_2501_12856.squareNewtonIter`:
  Gauss-Newton and square Newton-Raphson parameter estimation updates and iterates.
* `Papers.arxiv_2501_12856.SubsetIndex`, `Papers.arxiv_2501_12856.snrUniformPMF`,
  `Papers.arxiv_2501_12856.subsetResidual`, `Papers.arxiv_2501_12856.subsetJacobian`,
  `Papers.arxiv_2501_12856.snrStep`, `Papers.arxiv_2501_12856.snrIter`:
  uniform `r`-subset sampling space and Stochastic Newton-Raphson updates.
* `Papers.arxiv_2501_12856.gdObjective`, `Papers.arxiv_2501_12856.gdDirection`,
  `Papers.arxiv_2501_12856.gdCurvature`, `Papers.arxiv_2501_12856.gdAdaptiveStepSize`,
  `Papers.arxiv_2501_12856.gdStep`, `Papers.arxiv_2501_12856.gdIter`,
  `Papers.arxiv_2501_12856.sgdStep`, `Papers.arxiv_2501_12856.sgdIter`:
  adaptive step-size Gradient Descent and Stochastic Gradient Descent updates.
* `Papers.arxiv_2501_12856.nlsResidual`, `Papers.arxiv_2501_12856.nlsObjective`,
  `Papers.arxiv_2501_12856.nlsFeasible`: trajectory-fitting Nonlinear Least Squares objective and
  constraint feasibility predicate.

## Source correspondence

`MyArXivFirstArticle.tex` (`arXiv:2501.12856v1`):
* Section 2 (`\label{methodology}`, Eq. (1), Eqs. (5)–(12), labels `eq01`, `eqT1`–`eqT4`):
  `discreteDeriv1`, `discreteDeriv2`.
* Section 2.1 (Eqs. (14)–(16), labels `NR01`–`NR03`, `\label{algorithm}`):
  `stackedResidual`, `jacobianMatrix`, `paramJacobian`, `gaussNewtonStep`, `gaussNewtonIter`,
  `squareNewtonStep`, `squareNewtonIter`.
* Section 2.1 (Eq. (17), label `SNR01`, `\label{algorithm_sNR}`): `SubsetIndex`, `snrUniformPMF`,
  `subsetResidual`, `subsetJacobian`, `snrStep`, `snrIter`.
* Section 2.2 (Eqs. (28), (30)–(31), (33), labels `GD01`, `GD02`, `l_rate`, `sGD`,
  `\label{algorithm2}`, `\label{algorithm22}`): `gdObjective`, `gdDirection`, `gdCurvature`,
  `gdAdaptiveStepSize`, `gdStep`, `gdIter`, `sgdStep`, `sgdIter`.
* Section 3 (`\label{Num_example}`, Eqs. (42)–(44)): `nlsResidual`, `nlsObjective`,
  `nlsFeasible`.

Note on transpose conventions (see `README.md`, Formalization Note 3): in Eqs. (16) and (30)
(labels `NR03` and `GD02`), the transpose on the parameter Jacobian multiplying the residual
vector (`∇_a Fᵀ E` and `∇_a Gᵀ G`) is omitted in the display text, whereas dimensional
compatibility and the step-size definition `v_i = ∇_a Gᵀ G` in Eq. (31) (label `l_rate`)
require the transpose; `gaussNewtonStep` and `gdDirection` use the dimensionally consistent
transpose forms.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2501_12856

/-! ### 1. Discrete Derivative Approximations Along Sample Grids -/

section DiscreteDerivatives

/-- First-order forward discrete derivative approximation `(t_{d+1} - t_d)⁻¹ • (x_{d+1} - x_d)`
along a sample grid `(t_d, x_d)` for `d : Fin (N - 1)`. -/
@[expose] noncomputable def discreteDeriv1 {N n : ℕ} (t : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (d : Fin (N - 1)) : EuclideanSpace ℝ (Fin n) :=
  let i₀ : Fin N := ⟨d.1, by omega⟩
  let i₁ : Fin N := ⟨d.1 + 1, by omega⟩
  (t i₁ - t i₀)⁻¹ • (x i₁ - x i₀)

lemma discreteDeriv1_def {N n : ℕ} (t : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (d : Fin (N - 1)) :
    discreteDeriv1 t x d =
      (t ⟨d.1 + 1, by omega⟩ - t ⟨d.1, by omega⟩)⁻¹ •
        (x ⟨d.1 + 1, by omega⟩ - x ⟨d.1, by omega⟩) :=
  rfl

@[simp, grind =]
lemma discreteDeriv1_apply {N n : ℕ} (t : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (d : Fin (N - 1)) :
    discreteDeriv1 t x d =
      (t ⟨d.1 + 1, by omega⟩ - t ⟨d.1, by omega⟩)⁻¹ •
        (x ⟨d.1 + 1, by omega⟩ - x ⟨d.1, by omega⟩) :=
  rfl

/-- Compatibility of `discreteDeriv1` with `NumericalAnalysis.fwdDiff1` whenever `x` samples a
trajectory `X : ℝ → EuclideanSpace ℝ (Fin n)` at the grid times `t`. -/
lemma discreteDeriv1_eq_fwdDiff1 {N n : ℕ} (t : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (X : ℝ → EuclideanSpace ℝ (Fin n))
    (hX : ∀ k : Fin N, X (t k) = x k) (d : Fin (N - 1)) :
    discreteDeriv1 t x d =
      NumericalAnalysis.fwdDiff1 X (t ⟨d.1, by omega⟩) (t ⟨d.1 + 1, by omega⟩) := by
  simp [discreteDeriv1_apply, NumericalAnalysis.fwdDiff1_apply, hX]

/-- Second-order non-uniform three-point forward discrete derivative approximation at grid node `d`
(`d : Fin (N - 2)`) eliminating `x''(t_d)` from the two-step Taylor expansion. -/
@[expose] noncomputable def discreteDeriv2 {N n : ℕ} (t : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (d : Fin (N - 2)) : EuclideanSpace ℝ (Fin n) :=
  let i₀ : Fin N := ⟨d.1, by omega⟩
  let i₁ : Fin N := ⟨d.1 + 1, by omega⟩
  let i₂ : Fin N := ⟨d.1 + 2, by omega⟩
  let h₁ : ℝ := t i₁ - t i₀
  let h₂ : ℝ := t i₂ - t i₀
  let h₁₂ : ℝ := t i₂ - t i₁
  (h₁ * (h₂ ^ 2 - h₁ ^ 2) - h₁₂ * h₁ ^ 2)⁻¹ •
    ((h₂ ^ 2 - h₁ ^ 2) • (x i₁ - x i₀) - h₁ ^ 2 • (x i₂ - x i₁))

lemma discreteDeriv2_def {N n : ℕ} (t : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (d : Fin (N - 2)) :
    discreteDeriv2 t x d =
      let i₀ : Fin N := ⟨d.1, by omega⟩
      let i₁ : Fin N := ⟨d.1 + 1, by omega⟩
      let i₂ : Fin N := ⟨d.1 + 2, by omega⟩
      let h₁ : ℝ := t i₁ - t i₀
      let h₂ : ℝ := t i₂ - t i₀
      let h₁₂ : ℝ := t i₂ - t i₁
      (h₁ * (h₂ ^ 2 - h₁ ^ 2) - h₁₂ * h₁ ^ 2)⁻¹ •
        ((h₂ ^ 2 - h₁ ^ 2) • (x i₁ - x i₀) - h₁ ^ 2 • (x i₂ - x i₁)) :=
  rfl

@[simp, grind =]
lemma discreteDeriv2_apply {N n : ℕ} (t : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (d : Fin (N - 2)) :
    discreteDeriv2 t x d =
      let i₀ : Fin N := ⟨d.1, by omega⟩
      let i₁ : Fin N := ⟨d.1 + 1, by omega⟩
      let i₂ : Fin N := ⟨d.1 + 2, by omega⟩
      let h₁ : ℝ := t i₁ - t i₀
      let h₂ : ℝ := t i₂ - t i₀
      let h₁₂ : ℝ := t i₂ - t i₁
      (h₁ * (h₂ ^ 2 - h₁ ^ 2) - h₁₂ * h₁ ^ 2)⁻¹ •
        ((h₂ ^ 2 - h₁ ^ 2) • (x i₁ - x i₀) - h₁ ^ 2 • (x i₂ - x i₁)) :=
  rfl

/-- Compatibility of `discreteDeriv2` with `NumericalAnalysis.fwdDiff2` whenever `x` samples a
trajectory `X : ℝ → EuclideanSpace ℝ (Fin n)` at the grid times `t`. -/
lemma discreteDeriv2_eq_fwdDiff2 {N n : ℕ} (t : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin n)) (X : ℝ → EuclideanSpace ℝ (Fin n))
    (hX : ∀ k : Fin N, X (t k) = x k) (d : Fin (N - 2)) :
    discreteDeriv2 t x d =
      NumericalAnalysis.fwdDiff2 X
        (t ⟨d.1, by omega⟩) (t ⟨d.1 + 1, by omega⟩) (t ⟨d.1 + 2, by omega⟩) := by
  simp [discreteDeriv2_apply, NumericalAnalysis.fwdDiff2_apply, hX]

end DiscreteDerivatives

/-! ### 2. Stacked ODE Residual Vector and Parameter Jacobian Matrices -/

section ResidualAndJacobian

/-- Stacked ODE residual vector `E(t, x, a) ∈ EuclideanSpace ℝ (Fin (N - 1) × Fin n)` whose
`(d, j)`-th component is `F_j(t_d, x_d, a) - dx_{d, j}`. -/
@[expose] noncomputable def stackedResidual {N n m : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (t : Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin n))
    (dx : Fin (N - 1) → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (N - 1) × Fin n) :=
  WithLp.toLp 2 fun idx : Fin (N - 1) × Fin n ↦
    F (t ⟨idx.1.1, by omega⟩) (x ⟨idx.1.1, by omega⟩) a idx.2 - dx idx.1 idx.2

lemma stackedResidual_def {N n m : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (t : Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin n))
    (dx : Fin (N - 1) → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin m)) :
    stackedResidual F t x dx a =
      WithLp.toLp 2 fun idx : Fin (N - 1) × Fin n ↦
        F (t ⟨idx.1.1, by omega⟩) (x ⟨idx.1.1, by omega⟩) a idx.2 - dx idx.1 idx.2 :=
  rfl

@[simp, grind =]
lemma stackedResidual_apply {N n m : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (t : Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin n))
    (dx : Fin (N - 1) → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin m))
    (idx : Fin (N - 1) × Fin n) :
    stackedResidual F t x dx a idx =
      F (t ⟨idx.1.1, by omega⟩) (x ⟨idx.1.1, by omega⟩) a idx.2 - dx idx.1 idx.2 :=
  rfl

/-- Fréchet Jacobian matrix `∇_a g(a) ∈ Matrix (Fin n) (Fin m) ℝ` of a map
`g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def jacobianMatrix {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin m)) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun j l ↦ fderiv ℝ g a (EuclideanSpace.single l 1) j

lemma jacobianMatrix_def {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin m)) :
    jacobianMatrix g a = Matrix.of fun j l ↦ fderiv ℝ g a (EuclideanSpace.single l 1) j :=
  rfl

@[simp, grind =]
lemma jacobianMatrix_apply {m n : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin m)) (j : Fin n) (l : Fin m) :
    jacobianMatrix g a j l = fderiv ℝ g a (EuclideanSpace.single l 1) j :=
  rfl

/-- Stacked parameter Jacobian matrix `∇_a F(t, x, a) ∈ Matrix (Fin (N - 1) × Fin n) (Fin m) ℝ`
formed from the Fréchet derivatives of `a' ↦ F(t_d, x_d, a')` at `a`. -/
@[expose] noncomputable def paramJacobian {N n m : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (t : Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin m)) : Matrix (Fin (N - 1) × Fin n) (Fin m) ℝ :=
  Matrix.of fun (idx : Fin (N - 1) × Fin n) (l : Fin m) ↦
    fderiv ℝ (fun a' ↦ F (t ⟨idx.1.1, by omega⟩) (x ⟨idx.1.1, by omega⟩) a') a
      (EuclideanSpace.single l 1) idx.2

lemma paramJacobian_def {N n m : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (t : Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin m)) :
    paramJacobian F t x a =
      Matrix.of fun (idx : Fin (N - 1) × Fin n) (l : Fin m) ↦
        fderiv ℝ (fun a' ↦ F (t ⟨idx.1.1, by omega⟩) (x ⟨idx.1.1, by omega⟩) a') a
          (EuclideanSpace.single l 1) idx.2 :=
  rfl

@[simp, grind =]
lemma paramJacobian_apply {N n m : ℕ}
    (F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (t : Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin m)) (idx : Fin (N - 1) × Fin n) (l : Fin m) :
    paramJacobian F t x a idx l =
      fderiv ℝ (fun a' ↦ F (t ⟨idx.1.1, by omega⟩) (x ⟨idx.1.1, by omega⟩) a') a
        (EuclideanSpace.single l 1) idx.2 :=
  rfl

end ResidualAndJacobian

/-! ### 3. Newton-Raphson, Gauss-Newton, and Stochastic Newton-Raphson -/

section NewtonRaphson

/-- Gauss-Newton / rectangular Newton-Raphson update
`a_next = a - ((Jᵀ * J)⁻¹ * Jᵀ) E`. -/
@[expose] noncomputable def gaussNewtonStep {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (J : Matrix ι (Fin m) ℝ) (E : EuclideanSpace ℝ ι)
    (a : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  a - ((Jᵀ * J)⁻¹ * Jᵀ).toEuclideanLin E

lemma gaussNewtonStep_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (J : Matrix ι (Fin m) ℝ) (E : EuclideanSpace ℝ ι)
    (a : EuclideanSpace ℝ (Fin m)) :
    gaussNewtonStep J E a = a - ((Jᵀ * J)⁻¹ * Jᵀ).toEuclideanLin E :=
  rfl

@[simp, grind =]
lemma gaussNewtonStep_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (J : Matrix ι (Fin m) ℝ) (E : EuclideanSpace ℝ ι)
    (a : EuclideanSpace ℝ (Fin m)) :
    gaussNewtonStep J E a = a - ((Jᵀ * J)⁻¹ * Jᵀ).toEuclideanLin E :=
  rfl

/-- Gauss-Newton iteration sequence `a_{i+1} = gaussNewtonStep (J a_i) (E a_i) a_i`. -/
@[expose] noncomputable def gaussNewtonIter {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (E : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ (Fin m) → Matrix ι (Fin m) ℝ)
    (a₀ : EuclideanSpace ℝ (Fin m)) : ℕ → EuclideanSpace ℝ (Fin m)
  | 0 => a₀
  | i + 1 => gaussNewtonStep (J (gaussNewtonIter E J a₀ i)) (E (gaussNewtonIter E J a₀ i))
      (gaussNewtonIter E J a₀ i)

@[simp]
lemma gaussNewtonIter_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (E : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ (Fin m) → Matrix ι (Fin m) ℝ)
    (a₀ : EuclideanSpace ℝ (Fin m)) :
    gaussNewtonIter E J a₀ 0 = a₀ :=
  rfl

@[simp]
lemma gaussNewtonIter_succ {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (E : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ (Fin m) → Matrix ι (Fin m) ℝ)
    (a₀ : EuclideanSpace ℝ (Fin m)) (i : ℕ) :
    gaussNewtonIter E J a₀ (i + 1) =
      gaussNewtonStep (J (gaussNewtonIter E J a₀ i)) (E (gaussNewtonIter E J a₀ i))
        (gaussNewtonIter E J a₀ i) :=
  rfl

/-- Square Newton-Raphson step `a_next = a - (Jg a)⁻¹ g(a)`. -/
@[expose] noncomputable def squareNewtonStep {m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (Jg : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (a : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  a - (Jg a)⁻¹.toEuclideanLin (g a)

lemma squareNewtonStep_def {m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (Jg : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (a : EuclideanSpace ℝ (Fin m)) :
    squareNewtonStep g Jg a = a - (Jg a)⁻¹.toEuclideanLin (g a) :=
  rfl

@[simp, grind =]
lemma squareNewtonStep_apply {m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (Jg : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (a : EuclideanSpace ℝ (Fin m)) :
    squareNewtonStep g Jg a = a - (Jg a)⁻¹.toEuclideanLin (g a) :=
  rfl

/-- Square Newton-Raphson iteration sequence using `jacobianMatrix g`. -/
@[expose] noncomputable def squareNewtonIter {m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (a₀ : EuclideanSpace ℝ (Fin m)) : ℕ → EuclideanSpace ℝ (Fin m)
  | 0 => a₀
  | i + 1 => squareNewtonStep g (jacobianMatrix g) (squareNewtonIter g a₀ i)

@[simp]
lemma squareNewtonIter_zero {m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (a₀ : EuclideanSpace ℝ (Fin m)) :
    squareNewtonIter g a₀ 0 = a₀ :=
  rfl

@[simp]
lemma squareNewtonIter_succ {m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (a₀ : EuclideanSpace ℝ (Fin m)) (i : ℕ) :
    squareNewtonIter g a₀ (i + 1) =
      squareNewtonStep g (jacobianMatrix g) (squareNewtonIter g a₀ i) :=
  rfl

/-- Sample space `ℛ` of all `r`-element subsets of `{0, ..., n - 1}` for Stochastic
Newton-Raphson and Stochastic Gradient Descent. -/
abbrev SubsetIndex (n r : ℕ) : Type :=
  {ρ : Finset (Fin n) // ρ.card = r}

/-- Uniform probability mass function over all `r`-element equation subsets (`r ≤ n`). -/
@[expose] noncomputable def snrUniformPMF (n r : ℕ) (hr : r ≤ n) : PMF (SubsetIndex n r) :=
  PMF.ofFintype (fun _ : SubsetIndex n r ↦ (Fintype.card (SubsetIndex n r) : ENNReal)⁻¹) (by
    have hne : Nonempty (SubsetIndex n r) := by
      obtain ⟨s, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
        (by simpa using hr)
      exact ⟨⟨s, hs.2⟩⟩
    have hpos : 0 < Fintype.card (SubsetIndex n r) := Fintype.card_pos
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _))

@[simp, grind =]
lemma snrUniformPMF_apply (n r : ℕ) (hr : r ≤ n) (ρ : SubsetIndex n r) :
    snrUniformPMF n r hr ρ = (Fintype.card (SubsetIndex n r) : ENNReal)⁻¹ :=
  rfl

/-- Restriction of the stacked residual vector `E` to the equation subset `ρ ⊆ Fin n`. -/
@[expose] noncomputable def subsetResidual {N n : ℕ}
    (E : EuclideanSpace ℝ (Fin (N - 1) × Fin n)) (ρ : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin (N - 1) × {j : Fin n // j ∈ ρ}) :=
  WithLp.toLp 2 fun idx ↦ E (idx.1, idx.2.1)

@[simp, grind =]
lemma subsetResidual_apply {N n : ℕ}
    (E : EuclideanSpace ℝ (Fin (N - 1) × Fin n)) (ρ : Finset (Fin n))
    (idx : Fin (N - 1) × {j : Fin n // j ∈ ρ}) :
    subsetResidual E ρ idx = E (idx.1, idx.2.1) :=
  rfl

/-- Restriction of the stacked parameter Jacobian `J` to the equation subset `ρ ⊆ Fin n`. -/
@[expose] noncomputable def subsetJacobian {N n m : ℕ}
    (J : Matrix (Fin (N - 1) × Fin n) (Fin m) ℝ) (ρ : Finset (Fin n)) :
    Matrix (Fin (N - 1) × {j : Fin n // j ∈ ρ}) (Fin m) ℝ :=
  Matrix.of fun idx l ↦ J (idx.1, idx.2.1) l

@[simp, grind =]
lemma subsetJacobian_apply {N n m : ℕ}
    (J : Matrix (Fin (N - 1) × Fin n) (Fin m) ℝ) (ρ : Finset (Fin n))
    (idx : Fin (N - 1) × {j : Fin n // j ∈ ρ}) (l : Fin m) :
    subsetJacobian J ρ idx l = J (idx.1, idx.2.1) l :=
  rfl

/-- Stochastic Newton-Raphson (SNR) step using a selected equation subset `ρ ⊆ Fin n`. -/
@[expose] noncomputable def snrStep {N n m : ℕ}
    (J : Matrix (Fin (N - 1) × Fin n) (Fin m) ℝ)
    (E : EuclideanSpace ℝ (Fin (N - 1) × Fin n)) (ρ : Finset (Fin n))
    (a : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  gaussNewtonStep (subsetJacobian J ρ) (subsetResidual E ρ) a

lemma snrStep_def {N n m : ℕ}
    (J : Matrix (Fin (N - 1) × Fin n) (Fin m) ℝ)
    (E : EuclideanSpace ℝ (Fin (N - 1) × Fin n)) (ρ : Finset (Fin n))
    (a : EuclideanSpace ℝ (Fin m)) :
    snrStep J E ρ a = gaussNewtonStep (subsetJacobian J ρ) (subsetResidual E ρ) a :=
  rfl

/-- Stochastic Newton-Raphson iteration sequence driven by a subset schedule `ρSeq`. -/
@[expose] noncomputable def snrIter {N n m : ℕ}
    (E : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (N - 1) × Fin n))
    (J : EuclideanSpace ℝ (Fin m) → Matrix (Fin (N - 1) × Fin n) (Fin m) ℝ)
    (ρSeq : ℕ → Finset (Fin n))
    (a₀ : EuclideanSpace ℝ (Fin m)) : ℕ → EuclideanSpace ℝ (Fin m)
  | 0 => a₀
  | i + 1 => snrStep (J (snrIter E J ρSeq a₀ i)) (E (snrIter E J ρSeq a₀ i)) (ρSeq i)
      (snrIter E J ρSeq a₀ i)

@[simp]
lemma snrIter_zero {N n m : ℕ}
    (E : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (N - 1) × Fin n))
    (J : EuclideanSpace ℝ (Fin m) → Matrix (Fin (N - 1) × Fin n) (Fin m) ℝ)
    (ρSeq : ℕ → Finset (Fin n)) (a₀ : EuclideanSpace ℝ (Fin m)) :
    snrIter E J ρSeq a₀ 0 = a₀ :=
  rfl

@[simp]
lemma snrIter_succ {N n m : ℕ}
    (E : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (N - 1) × Fin n))
    (J : EuclideanSpace ℝ (Fin m) → Matrix (Fin (N - 1) × Fin n) (Fin m) ℝ)
    (ρSeq : ℕ → Finset (Fin n)) (a₀ : EuclideanSpace ℝ (Fin m)) (i : ℕ) :
    snrIter E J ρSeq a₀ (i + 1) =
      snrStep (J (snrIter E J ρSeq a₀ i)) (E (snrIter E J ρSeq a₀ i)) (ρSeq i)
        (snrIter E J ρSeq a₀ i) :=
  rfl

end NewtonRaphson

/-! ### 4. Adaptive-Step Gradient Descent and Stochastic Gradient Descent -/

section GradientDescent

/-- Least-squares residual objective `Φ(G) = (1 / 2) * ‖G‖²`. -/
@[expose] noncomputable def gdObjective {ι : Type*} [Fintype ι] (G : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ‖G‖ ^ 2

lemma gdObjective_def {ι : Type*} [Fintype ι] (G : EuclideanSpace ℝ ι) :
    gdObjective G = (1 / 2 : ℝ) * ‖G‖ ^ 2 :=
  rfl

/-- Gradient direction `v = Jᵀ G` of `(1 / 2) * ‖G(a)‖²`. -/
@[expose] noncomputable def gdDirection {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (J : Matrix ι (Fin m) ℝ) (G : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (Fin m) :=
  Jᵀ.toEuclideanLin G

lemma gdDirection_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (J : Matrix ι (Fin m) ℝ) (G : EuclideanSpace ℝ ι) :
    gdDirection J G = Jᵀ.toEuclideanLin G :=
  rfl

/-- Linearized residual displacement `δ = J Jᵀ G = J (gdDirection J G)`. -/
@[expose] noncomputable def gdCurvature {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (J : Matrix ι (Fin m) ℝ) (G : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  J.toEuclideanLin (gdDirection J G)

lemma gdCurvature_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (J : Matrix ι (Fin m) ℝ) (G : EuclideanSpace ℝ ι) :
    gdCurvature J G = J.toEuclideanLin (gdDirection J G) :=
  rfl

/-- Explicit adaptive step size `η = ⟪δ, G⟫ / ‖δ‖²` (evaluating to `0` at stationary points where
`δ = 0`). -/
@[expose] noncomputable def gdAdaptiveStepSize {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (J : Matrix ι (Fin m) ℝ) (G : EuclideanSpace ℝ ι) : ℝ :=
  inner ℝ (gdCurvature J G) G / ‖gdCurvature J G‖ ^ 2

lemma gdAdaptiveStepSize_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (J : Matrix ι (Fin m) ℝ) (G : EuclideanSpace ℝ ι) :
    gdAdaptiveStepSize J G = inner ℝ (gdCurvature J G) G / ‖gdCurvature J G‖ ^ 2 :=
  rfl

/-- Adaptive-step Gradient Descent update `a_next = a - η • (Jᵀ G)`. -/
@[expose] noncomputable def gdStep {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (J : Matrix ι (Fin m) ℝ) (G : EuclideanSpace ℝ ι)
    (a : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  a - gdAdaptiveStepSize J G • gdDirection J G

lemma gdStep_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (J : Matrix ι (Fin m) ℝ) (G : EuclideanSpace ℝ ι)
    (a : EuclideanSpace ℝ (Fin m)) :
    gdStep J G a = a - gdAdaptiveStepSize J G • gdDirection J G :=
  rfl

/-- Adaptive-step Gradient Descent iteration sequence
`a_{i+1} = gdStep (∇_a G(a_i)) (G(a_i)) a_i`. -/
@[expose] noncomputable def gdIter {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ (Fin m) → Matrix ι (Fin m) ℝ)
    (a₀ : EuclideanSpace ℝ (Fin m)) : ℕ → EuclideanSpace ℝ (Fin m)
  | 0 => a₀
  | i + 1 => gdStep (J (gdIter G J a₀ i)) (G (gdIter G J a₀ i)) (gdIter G J a₀ i)

@[simp]
lemma gdIter_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ (Fin m) → Matrix ι (Fin m) ℝ)
    (a₀ : EuclideanSpace ℝ (Fin m)) :
    gdIter G J a₀ 0 = a₀ :=
  rfl

@[simp]
lemma gdIter_succ {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ ι)
    (J : EuclideanSpace ℝ (Fin m) → Matrix ι (Fin m) ℝ)
    (a₀ : EuclideanSpace ℝ (Fin m)) (i : ℕ) :
    gdIter G J a₀ (i + 1) =
      gdStep (J (gdIter G J a₀ i)) (G (gdIter G J a₀ i)) (gdIter G J a₀ i) :=
  rfl

/-- Stochastic Gradient Descent (SGD) update on equation subset `ρ ⊆ Fin n`. -/
@[expose] noncomputable def sgdStep {N n m : ℕ}
    (J : Matrix (Fin (N - 1) × Fin n) (Fin m) ℝ)
    (G : EuclideanSpace ℝ (Fin (N - 1) × Fin n)) (ρ : Finset (Fin n))
    (a : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  gdStep (subsetJacobian J ρ) (subsetResidual G ρ) a

lemma sgdStep_def {N n m : ℕ}
    (J : Matrix (Fin (N - 1) × Fin n) (Fin m) ℝ)
    (G : EuclideanSpace ℝ (Fin (N - 1) × Fin n)) (ρ : Finset (Fin n))
    (a : EuclideanSpace ℝ (Fin m)) :
    sgdStep J G ρ a = gdStep (subsetJacobian J ρ) (subsetResidual G ρ) a :=
  rfl

/-- Stochastic Gradient Descent iteration sequence driven by a subset schedule `ρSeq`. -/
@[expose] noncomputable def sgdIter {N n m : ℕ}
    (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (N - 1) × Fin n))
    (J : EuclideanSpace ℝ (Fin m) → Matrix (Fin (N - 1) × Fin n) (Fin m) ℝ)
    (ρSeq : ℕ → Finset (Fin n))
    (a₀ : EuclideanSpace ℝ (Fin m)) : ℕ → EuclideanSpace ℝ (Fin m)
  | 0 => a₀
  | i + 1 => sgdStep (J (sgdIter G J ρSeq a₀ i)) (G (sgdIter G J ρSeq a₀ i)) (ρSeq i)
      (sgdIter G J ρSeq a₀ i)

@[simp]
lemma sgdIter_zero {N n m : ℕ}
    (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (N - 1) × Fin n))
    (J : EuclideanSpace ℝ (Fin m) → Matrix (Fin (N - 1) × Fin n) (Fin m) ℝ)
    (ρSeq : ℕ → Finset (Fin n)) (a₀ : EuclideanSpace ℝ (Fin m)) :
    sgdIter G J ρSeq a₀ 0 = a₀ :=
  rfl

@[simp]
lemma sgdIter_succ {N n m : ℕ}
    (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (N - 1) × Fin n))
    (J : EuclideanSpace ℝ (Fin m) → Matrix (Fin (N - 1) × Fin n) (Fin m) ℝ)
    (ρSeq : ℕ → Finset (Fin n)) (a₀ : EuclideanSpace ℝ (Fin m)) (i : ℕ) :
    sgdIter G J ρSeq a₀ (i + 1) =
      sgdStep (J (sgdIter G J ρSeq a₀ i)) (G (sgdIter G J ρSeq a₀ i)) (ρSeq i)
        (sgdIter G J ρSeq a₀ i) :=
  rfl

end GradientDescent

/-! ### 5. Constrained Nonlinear Least Squares (NLS) Formulation -/

section NonlinearLeastSquares

/-- Trajectory-fitting residual vector `e_{d, k}(a) = x^v_k(t_d, a) - x^d_k`. -/
@[expose] noncomputable def nlsResidual {N n m : ℕ}
    (traj : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin N × Fin n) :=
  WithLp.toLp 2 fun idx : Fin N × Fin n ↦ traj idx.1 a idx.2 - xData idx.1 idx.2

@[simp, grind =]
lemma nlsResidual_apply {N n m : ℕ}
    (traj : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin m))
    (idx : Fin N × Fin n) :
    nlsResidual traj xData a idx = traj idx.1 a idx.2 - xData idx.1 idx.2 :=
  rfl

/-- Sum-of-squares trajectory fitting objective `∑_{d, k} (x^v_k(t_d, a) - x^d_k)^2`. -/
@[expose] noncomputable def nlsObjective {N n m : ℕ}
    (traj : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖nlsResidual traj xData a‖ ^ 2

lemma nlsObjective_def {N n m : ℕ}
    (traj : Fin N → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin m)) :
    nlsObjective traj xData a = ‖nlsResidual traj xData a‖ ^ 2 :=
  rfl

/-- Feasibility predicate `b_p(a) = α_p` (`p : Fin u`) and `c_q(a) ≥ β_q` (`q : Fin v`) for
constrained Nonlinear Least Squares parameter estimation. -/
def nlsFeasible {m u v : ℕ}
    (eqCon : Fin u → EuclideanSpace ℝ (Fin m) → ℝ) (eqVal : Fin u → ℝ)
    (ineqCon : Fin v → EuclideanSpace ℝ (Fin m) → ℝ) (ineqVal : Fin v → ℝ)
    (a : EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ p : Fin u, eqCon p a = eqVal p) ∧ (∀ q : Fin v, ineqVal q ≤ ineqCon q a)

@[simp, grind =]
lemma nlsFeasible_iff {m u v : ℕ}
    (eqCon : Fin u → EuclideanSpace ℝ (Fin m) → ℝ) (eqVal : Fin u → ℝ)
    (ineqCon : Fin v → EuclideanSpace ℝ (Fin m) → ℝ) (ineqVal : Fin v → ℝ)
    (a : EuclideanSpace ℝ (Fin m)) :
    nlsFeasible eqCon eqVal ineqCon ineqVal a ↔
      (∀ p : Fin u, eqCon p a = eqVal p) ∧ (∀ q : Fin v, ineqVal q ≤ ineqCon q a) :=
  Iff.rfl

end NonlinearLeastSquares

end Papers.arxiv_2501_12856
