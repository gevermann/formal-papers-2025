module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mordechay Buzaglo, Nicolò Pollini,
   "First-order equivalent static loads for dynamic response structural optimization",
   arXiv:2508.07222v1, https://arxiv.org/abs/2508.07222v1, DOI:
   https://doi.org/10.1016/j.compstruc.2025.108071. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Dynamic Response Optimization, Equivalent Static Loads (ESL / F-ESL), and Sensitivities

Formalization of Sections 1–3 of Mordechay Buzaglo and Nicolò Pollini,
*First-order equivalent static loads for dynamic response structural optimization*
(`arXiv:2508.07222v1`, `manuscript.tex`).
See `DirectSensitivity` for Appendix A.1 (Direct Sensitivity Analysis and Newmark-$\beta$
rollout).

## Main declarations

- **Directional & coordinate partial derivatives**:
  `Papers.arxiv_2508_07222.vecPartialDeriv`,
  `Papers.arxiv_2508_07222.IsMatrixDifferentiableAt`,
  `Papers.arxiv_2508_07222.IsMatrixContDiffAt`,
  `Papers.arxiv_2508_07222.matrixFDeriv`,
  `Papers.arxiv_2508_07222.matrixPartialDeriv`, matrix calculus rules
  (`matrixFDeriv_const`, `matrixFDeriv_add`, `matrixFDeriv_sub`, `matrixFDeriv_smul`,
  `matrixFDeriv_mul`, `differentiableAt_mulVec`, `contDiffAt_mulVec`, `fderiv_mulVec_apply`),
  and matrix-inverse regularity and derivative formulas (`eventually_isUnit_of_continuousAt`,
  `isMatrixDifferentiableAt_inv`, `isMatrixContDiffAt_inv`, `matrixFDeriv_inv`,
  `matrixPartialDeriv_inv`).
- **Dynamic equilibrium, ESL / F-ESL loads & displacements, and Algorithm 1 outer loop**:
  `Papers.arxiv_2508_07222.IsDynamicEquilibrium`,
  `Papers.arxiv_2508_07222.HasZeroInitialState`,
  `Papers.arxiv_2508_07222.equivStaticLoad`,
  `Papers.arxiv_2508_07222.eslLoad`,
  `Papers.arxiv_2508_07222.feslLoad`,
  `Papers.arxiv_2508_07222.fderiv_equivStaticLoad_apply`,
  `Papers.arxiv_2508_07222.vecPartialDeriv_equivStaticLoad`,
  `Papers.arxiv_2508_07222.feslLoad_eq_expanded`,
  `Papers.arxiv_2508_07222.feslLoad_self`,
  `Papers.arxiv_2508_07222.fderiv_eslLoad_const`,
  `Papers.arxiv_2508_07222.vecPartialDeriv_eslLoad_const`,
  `Papers.arxiv_2508_07222.fderiv_feslLoad_left`,
  `Papers.arxiv_2508_07222.vecPartialDeriv_feslLoad_left`,
  `Papers.arxiv_2508_07222.eslDispl`,
  `Papers.arxiv_2508_07222.feslDispl`,
  `Papers.arxiv_2508_07222.eslDispl_self`,
  `Papers.arxiv_2508_07222.feslDispl_self`,
  `Papers.arxiv_2508_07222.IsWithinStoppingTol`,
  `Papers.arxiv_2508_07222.outerIterSeq`,
  `Papers.arxiv_2508_07222.algo1LiteralPair`,
  `Papers.arxiv_2508_07222.algo1LiteralWhileGuard`,
  `Papers.arxiv_2508_07222.algo1FlippedWhileGuard`,
  `Papers.arxiv_2508_07222.algo1LiteralWhile_inversion_counterexample`,
  `Papers.arxiv_2508_07222.algo1FlippedWhile_zeroIter_trap`,
  `Papers.arxiv_2508_07222.IsRepairedStopStep`,
  `Papers.arxiv_2508_07222.IsFirstRepairedStop`,
  `Papers.arxiv_2508_07222.isRepairedStopStep_zero_iff`,
  `Papers.arxiv_2508_07222.isWithinStoppingTol_of_isRepairedStopStep`,
  `Papers.arxiv_2508_07222.isFirstRepairedStop_of_two_step_collapse`.
- **Sensitivity identities (Section 3)**:
  `Papers.arxiv_2508_07222.dynDispl_eq_inv_mulVec_rhs`,
  `Papers.arxiv_2508_07222.dynDispl_eq_inv_mulVec_equivStaticLoad`,
  `Papers.arxiv_2508_07222.fderiv_dynDispl_eq`,
  `Papers.arxiv_2508_07222.vecPartialDeriv_dynDispl_eq`,
  `Papers.arxiv_2508_07222.fderiv_equivStaticLoad_of_dynamicEquilibrium`,
  `Papers.arxiv_2508_07222.vecPartialDeriv_equivStaticLoad_of_dynamicEquilibrium`,
  `Papers.arxiv_2508_07222.fderiv_eslDispl_eq`,
  `Papers.arxiv_2508_07222.vecPartialDeriv_eslDispl_eq`,
  `Papers.arxiv_2508_07222.fderiv_feslDispl_eq`,
  `Papers.arxiv_2508_07222.vecPartialDeriv_feslDispl_eq`,
  `Papers.arxiv_2508_07222.fderiv_feslDispl_eq_expanded`,
  `Papers.arxiv_2508_07222.vecPartialDeriv_feslDispl_eq_expanded`.
- **Nonlinear program builders for $(\mathcal{P}_D)$ and $(\mathcal{P}_{S,W})$**:
  `Papers.arxiv_2508_07222.responseProgram`,
  `Papers.arxiv_2508_07222.dynResponseProgram`,
  `Papers.arxiv_2508_07222.eslSubproblemProgram`,
  `Papers.arxiv_2508_07222.feslSubproblemProgram`.

## Source correspondence

Anchored to `manuscript.tex` and `elements/pseudo_algo.tex`
(`arXiv:2508.07222v1`):

- Eq. (1): `IsDynamicEquilibrium`, `HasZeroInitialState`.
- Eq. (2) (`\label{eq:dynoptform}`, `$(\mathcal{P}_D)$`): `dynResponseProgram`.
- Eq. (3) (`\label{eq:statoptform}`, `$(\mathcal{P}_{S,W})$`): `eslDispl`, `feslDispl`,
  `eslSubproblemProgram`, `feslSubproblemProgram`.
- Eqs. (4)–(8): `equivStaticLoad`, `eslLoad`, `feslLoad`,
  `fderiv_equivStaticLoad_apply`, `vecPartialDeriv_equivStaticLoad`, `feslLoad_eq_expanded`,
  `IsWithinStoppingTol`.
- Algorithm 1 (`\label{pseudoalgo}`, `elements/pseudo_algo.tex`): `outerIterSeq`,
  `algo1LiteralPair`, `algo1LiteralWhileGuard`, `algo1FlippedWhileGuard`,
  `algo1LiteralWhile_inversion_counterexample`, `algo1FlippedWhile_zeroIter_trap`,
  `IsRepairedStopStep`, `IsFirstRepairedStop`, `isFirstRepairedStop_of_two_step_collapse`.
- `\label{eq:u_dyn}`: `dynDispl_eq_inv_mulVec_rhs`, `dynDispl_eq_inv_mulVec_equivStaticLoad`.
- `\label{eq:du_dx}`: `fderiv_dynDispl_eq`, `vecPartialDeriv_dynDispl_eq`.
- `\label{eq:dfESL_dx}`: `fderiv_equivStaticLoad_of_dynamicEquilibrium`,
  `vecPartialDeriv_equivStaticLoad_of_dynamicEquilibrium`.
- `\label{eq:dfesl_dxtilde}`: `fderiv_eslLoad_const`, `vecPartialDeriv_eslLoad_const`.
- `\label{eq:duESL_tilde_dx}`: `fderiv_eslDispl_eq`, `vecPartialDeriv_eslDispl_eq`.
- `\label{eq:duFESLf_tilde_dx}`, `\label{eq:duFESLf_tilde_dx_2}`: `fderiv_feslDispl_eq`,
  `vecPartialDeriv_feslDispl_eq`, `fderiv_feslDispl_eq_expanded`,
  `vecPartialDeriv_feslDispl_eq_expanded`.
- Section 4 inverse derivative identity (line 438): `matrixFDeriv_inv`,
  `matrixPartialDeriv_inv`.

## Formalization notes

- **Algorithm 1 guard (`elements/pseudo_algo.tex`, lines 6–10)**: Algorithm 1 initializes `W ← 1`,
  `x_1 ← x_0`, and enters `while ‖x_W - x_{W-1}‖ ≤ ε`, inverting the stopping criterion
  `‖x_W - x_{W-1}‖ ≤ ε` from a termination condition into a
  continuation condition (`algo1LiteralWhile_inversion_counterexample`). Moreover, simply flipping
  `≤` to `>` in a pre-test `while` loop (`algo1FlippedWhileGuard`) with `x_1 ← x_0` creates a
  0-iteration trap (`algo1FlippedWhile_zeroIter_trap`) because `‖x_1 - x_0‖ = 0 ≤ ε` at entry.
  The repaired outer loop executes at least one sub-problem solve (`repeat ... until
  ‖x_{W+1} - x_W‖ ≤ ε`, formalized by `IsRepairedStopStep` and `IsFirstRepairedStop`).
-/

public section

namespace Papers.arxiv_2508_07222

open Optimization Filter Matrix
open scoped Topology BigOperators ContDiff

/-! ### 1. Directional and Coordinate Partial Derivatives -/

section MatrixCalculus

/-- Coordinate partial derivative $\frac{\partial u}{\partial x_i}(x) = Du(x)(e_i)$ for a map
`u : EuclideanSpace ℝ ι → W` at `x` along standard basis vector `EuclideanSpace.single i 1`. -/
noncomputable def vecPartialDeriv {ι W : Type*} [DecidableEq ι]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (u : EuclideanSpace ℝ ι → W)
    (x : EuclideanSpace ℝ ι) (i : ι) : W :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `vecPartialDeriv`. -/
theorem vecPartialDeriv_def {ι W : Type*} [DecidableEq ι]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (u : EuclideanSpace ℝ ι → W) :
    vecPartialDeriv u = fun x i ↦ fderiv ℝ u x (EuclideanSpace.single i 1) := by rfl

@[simp, grind =] theorem vecPartialDeriv_apply {ι W : Type*} [DecidableEq ι]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (u : EuclideanSpace ℝ ι → W)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    vecPartialDeriv u x i = fderiv ℝ u x (EuclideanSpace.single i 1) := by rfl

/-- Entrywise Fréchet differentiability of a matrix-valued map `A : E → Matrix m n ℝ` at `x`. -/
def IsMatrixDifferentiableAt {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → Matrix m n ℝ) (x : E) : Prop :=
  ∀ a b, DifferentiableAt ℝ (fun y ↦ A y a b) x

/-- Definitional unfolding of `IsMatrixDifferentiableAt`. -/
theorem isMatrixDifferentiableAt_def {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → Matrix m n ℝ) (x : E) :
    IsMatrixDifferentiableAt A x = ∀ a b, DifferentiableAt ℝ (fun y ↦ A y a b) x := by rfl

@[simp, grind =] theorem isMatrixDifferentiableAt_iff {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : E → Matrix m n ℝ) (x : E) :
    IsMatrixDifferentiableAt A x ↔ ∀ a b, DifferentiableAt ℝ (fun y ↦ A y a b) x := by
  exact Iff.rfl

/-- Entrywise $C^k$ regularity of a matrix-valued map `A : E → Matrix m n ℝ` at `x`. -/
def IsMatrixContDiffAt {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : WithTop ℕ∞) (A : E → Matrix m n ℝ) (x : E) : Prop :=
  ∀ a b, ContDiffAt ℝ k (fun y ↦ A y a b) x

/-- Definitional unfolding of `IsMatrixContDiffAt`. -/
theorem isMatrixContDiffAt_def {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : WithTop ℕ∞) (A : E → Matrix m n ℝ) (x : E) :
    IsMatrixContDiffAt k A x = ∀ a b, ContDiffAt ℝ k (fun y ↦ A y a b) x := by rfl

@[simp, grind =] theorem isMatrixContDiffAt_iff {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k : WithTop ℕ∞) (A : E → Matrix m n ℝ) (x : E) :
    IsMatrixContDiffAt k A x ↔ ∀ a b, ContDiffAt ℝ k (fun y ↦ A y a b) x := by
  exact Iff.rfl

/-- An entrywise $C^k$ matrix-valued map with `k ≠ 0` is entrywise differentiable at `x`. -/
theorem IsMatrixContDiffAt.isMatrixDifferentiableAt {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : WithTop ℕ∞} {A : E → Matrix m n ℝ} {x : E}
    (hA : IsMatrixContDiffAt k A x) (hk : k ≠ 0) : IsMatrixDifferentiableAt A x :=
  fun a b ↦ (hA a b).differentiableAt hk

/-- An entrywise $C^k$ matrix-valued map is entrywise continuous at `x`. -/
theorem IsMatrixContDiffAt.continuousAt_entry {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : WithTop ℕ∞} {A : E → Matrix m n ℝ} {x : E}
    (hA : IsMatrixContDiffAt k A x) (a : m) (b : n) :
    ContinuousAt (fun y ↦ A y a b) x :=
  (hA a b).continuousAt

/-- Directional Fréchet derivative matrix $DA(x)(v)$ defined entrywise by
$(DA(x)(v))_{ab} = D(y \mapsto A(y)_{ab})(x)(v)$. -/
noncomputable def matrixFDeriv {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → Matrix m n ℝ) (x v : E) : Matrix m n ℝ :=
  Matrix.of fun a b ↦ fderiv ℝ (fun y ↦ A y a b) x v

/-- Definitional unfolding of `matrixFDeriv`. -/
theorem matrixFDeriv_def {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → Matrix m n ℝ) :
    matrixFDeriv A = fun x v ↦ Matrix.of fun a b ↦ fderiv ℝ (fun y ↦ A y a b) x v := by rfl

@[simp, grind =] theorem matrixFDeriv_apply {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : E → Matrix m n ℝ) (x v : E) (a : m) (b : n) :
    matrixFDeriv A x v a b = fderiv ℝ (fun y ↦ A y a b) x v := by rfl

/-- Coordinate partial derivative matrix $\frac{\partial A}{\partial x_i}(x) = DA(x)(e_i)$ along
`EuclideanSpace.single i 1`. -/
noncomputable def matrixPartialDeriv {ι m n : Type*} [Fintype ι] [DecidableEq ι]
    (A : EuclideanSpace ℝ ι → Matrix m n ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    Matrix m n ℝ :=
  matrixFDeriv A x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `matrixPartialDeriv`. -/
theorem matrixPartialDeriv_def {ι m n : Type*} [Fintype ι] [DecidableEq ι]
    (A : EuclideanSpace ℝ ι → Matrix m n ℝ) :
    matrixPartialDeriv A = fun x i ↦ matrixFDeriv A x (EuclideanSpace.single i 1) := by rfl

@[simp, grind =] theorem matrixPartialDeriv_apply {ι m n : Type*} [Fintype ι] [DecidableEq ι]
    (A : EuclideanSpace ℝ ι → Matrix m n ℝ) (x : EuclideanSpace ℝ ι) (i : ι) (a : m) (b : n) :
    matrixPartialDeriv A x i a b = vecPartialDeriv (fun y ↦ A y a b) x i := by rfl

private lemma isMatrixDifferentiableAt_const {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : Matrix m n ℝ) (x : E) :
    IsMatrixDifferentiableAt (fun _ : E ↦ A) x :=
  fun a b ↦ differentiableAt_const (A a b)

private lemma isMatrixDifferentiableAt_add {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A B : E → Matrix m n ℝ} {x : E}
    (hA : IsMatrixDifferentiableAt A x) (hB : IsMatrixDifferentiableAt B x) :
    IsMatrixDifferentiableAt (fun y ↦ A y + B y) x :=
  fun a b ↦ (hA a b).add (hB a b)

private lemma isMatrixDifferentiableAt_sub {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A B : E → Matrix m n ℝ} {x : E}
    (hA : IsMatrixDifferentiableAt A x) (hB : IsMatrixDifferentiableAt B x) :
    IsMatrixDifferentiableAt (fun y ↦ A y - B y) x :=
  fun a b ↦ (hA a b).sub (hB a b)

private lemma isMatrixDifferentiableAt_neg {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : E → Matrix m n ℝ} {x : E}
    (hA : IsMatrixDifferentiableAt A x) :
    IsMatrixDifferentiableAt (fun y ↦ -A y) x :=
  fun a b ↦ (hA a b).neg

private lemma isMatrixDifferentiableAt_smul {E m n : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c : E → ℝ} {A : E → Matrix m n ℝ} {x : E}
    (hc : DifferentiableAt ℝ c x) (hA : IsMatrixDifferentiableAt A x) :
    IsMatrixDifferentiableAt (fun y ↦ c y • A y) x :=
  fun a b ↦ hc.mul (hA a b)

private lemma isMatrixDifferentiableAt_mul {E m n p : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype n] {A : E → Matrix m n ℝ} {B : E → Matrix n p ℝ} {x : E}
    (hA : IsMatrixDifferentiableAt A x) (hB : IsMatrixDifferentiableAt B x) :
    IsMatrixDifferentiableAt (fun y ↦ A y * B y) x := fun a c ↦ by
  simp_rw [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun b _ ↦ (hA a b).mul (hB b c)

/-- Linearity of `matrixFDeriv` in the direction argument `v`. -/
theorem matrixFDeriv_linear {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → Matrix m n ℝ) (x : E) :
    IsLinearMap ℝ (fun v ↦ matrixFDeriv A x v) :=
  ⟨fun u v ↦ by ext a b; simp, fun c v ↦ by ext a b; simp⟩

/-- Directional derivative of a constant matrix-valued map vanishes. -/
@[simp] theorem matrixFDeriv_const {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Matrix m n ℝ) (x v : E) : matrixFDeriv (fun _ : E ↦ A) x v = 0 := by
  ext a b; simp

/-- Sum rule for `matrixFDeriv`. -/
theorem matrixFDeriv_add {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → Matrix m n ℝ} {x : E} (hA : IsMatrixDifferentiableAt A x)
    (hB : IsMatrixDifferentiableAt B x) (v : E) :
    matrixFDeriv (fun y ↦ A y + B y) x v = matrixFDeriv A x v + matrixFDeriv B x v := by
  ext a b
  simpa [matrixFDeriv_apply, Pi.add_apply] using
    congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (fderiv_fun_add (hA a b) (hB a b))

/-- Difference rule for `matrixFDeriv`. -/
theorem matrixFDeriv_sub {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → Matrix m n ℝ} {x : E} (hA : IsMatrixDifferentiableAt A x)
    (hB : IsMatrixDifferentiableAt B x) (v : E) :
    matrixFDeriv (fun y ↦ A y - B y) x v = matrixFDeriv A x v - matrixFDeriv B x v := by
  ext a b
  simpa [matrixFDeriv_apply, Pi.sub_apply] using
    congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (fderiv_fun_sub (hA a b) (hB a b))

/-- Negation rule for `matrixFDeriv`. -/
@[simp] theorem matrixFDeriv_neg {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → Matrix m n ℝ) (x v : E) :
    matrixFDeriv (fun y ↦ -A y) x v = -matrixFDeriv A x v := by
  ext a b; simp [matrixFDeriv_apply]

/-- Scalar-multiplication product rule for `matrixFDeriv`. -/
theorem matrixFDeriv_smul {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E → ℝ} {A : E → Matrix m n ℝ} {x : E} (hc : DifferentiableAt ℝ c x)
    (hA : IsMatrixDifferentiableAt A x) (v : E) :
    matrixFDeriv (fun y ↦ c y • A y) x v =
      fderiv ℝ c x v • A x + c x • matrixFDeriv A x v := by
  ext a b
  simpa [matrixFDeriv_apply, smul_eq_mul, add_comm, mul_comm] using
    congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (fderiv_fun_mul hc (hA a b))

/-- Matrix-multiplication product rule for `matrixFDeriv`. -/
theorem matrixFDeriv_mul {E m n p : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype n]
    {A : E → Matrix m n ℝ} {B : E → Matrix n p ℝ} {x : E}
    (hA : IsMatrixDifferentiableAt A x) (hB : IsMatrixDifferentiableAt B x) (v : E) :
    matrixFDeriv (fun y ↦ A y * B y) x v =
      matrixFDeriv A x v * B x + A x * matrixFDeriv B x v := by
  ext a c
  simp only [matrixFDeriv_apply, Matrix.add_apply, Matrix.mul_apply]
  have hterm : ∀ b, DifferentiableAt ℝ (fun y ↦ A y a b * B y b c) x :=
    fun b ↦ (hA a b).mul (hB b c)
  have hsum := congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
    (fderiv_fun_sum (u := Finset.univ) (A := fun b y ↦ A y a b * B y b c) (x := x)
      fun b _ ↦ hterm b)
  simp only [FunLike.coe_sum, Finset.sum_apply] at hsum
  have h_eq : fderiv ℝ (fun y ↦ ∑ j, A y a j * B y j c) x v =
      ∑ j, fderiv ℝ (fun y ↦ A y a j * B y j c) x v := hsum
  rw [h_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hmul := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (fderiv_fun_mul (hA a b) (hB b c))
  simp only [add_apply, smul_apply, smul_eq_mul] at hmul
  rw [hmul]
  ring

/-- Differentiability of a matrix-vector product `y ↦ A y *ᵥ u y` at `x`. -/
theorem differentiableAt_mulVec {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] {A : E → Matrix m n ℝ} {u : E → (n → ℝ)} {x : E}
    (hA : IsMatrixDifferentiableAt A x) (hu : DifferentiableAt ℝ u x) :
    DifferentiableAt ℝ (fun y ↦ A y *ᵥ u y) x := by
  rw [differentiableAt_pi]
  intro i
  have hui : ∀ j, DifferentiableAt ℝ (fun y ↦ u y j) x := differentiableAt_pi.1 hu
  simp_rw [Matrix.mulVec, dotProduct]
  exact DifferentiableAt.fun_sum fun j _ ↦ (hA i j).mul (hui j)

/-- $C^k$ regularity of a matrix-vector product `y ↦ A y *ᵥ u y` at `x`. -/
theorem contDiffAt_mulVec {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] {k : WithTop ℕ∞} {A : E → Matrix m n ℝ} {u : E → (n → ℝ)} {x : E}
    (hA : IsMatrixContDiffAt k A x) (hu : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun y ↦ A y *ᵥ u y) x := by
  rw [contDiffAt_pi]
  intro i
  have hui : ∀ j, ContDiffAt ℝ k (fun y ↦ u y j) x := contDiffAt_pi.1 hu
  simp_rw [Matrix.mulVec, dotProduct]
  exact ContDiffAt.sum fun j _ ↦ (hA i j).mul (hui j)

/-- Product rule for the directional Fréchet derivative of `y ↦ A y *ᵥ u y`. -/
theorem fderiv_mulVec_apply {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] {A : E → Matrix m n ℝ} {u : E → (n → ℝ)} {x : E}
    (hA : IsMatrixDifferentiableAt A x) (hu : DifferentiableAt ℝ u x) (v : E) :
    fderiv ℝ (fun y ↦ A y *ᵥ u y) x v =
      matrixFDeriv A x v *ᵥ u x + A x *ᵥ fderiv ℝ u x v := by
  have hui : ∀ j, DifferentiableAt ℝ (fun y ↦ u y j) x := differentiableAt_pi.1 hu
  have hmulVec : DifferentiableAt ℝ (fun y ↦ A y *ᵥ u y) x := differentiableAt_mulVec hA hu
  ext i
  have hf_entry : fderiv ℝ (fun y ↦ (A y *ᵥ u y) i) x v =
      fderiv ℝ (fun y ↦ A y *ᵥ u y) x v i := by
    rw [fderiv_apply hmulVec i]; rfl
  have hfui : ∀ j, fderiv ℝ (fun y ↦ u y j) x v = fderiv ℝ u x v j := fun j ↦ by
    rw [fderiv_apply hu j]; rfl
  have hsum := congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
    (fderiv_fun_sum (u := Finset.univ) (A := fun j y ↦ A y i j * u y j) (x := x)
      fun j _ ↦ (hA i j).mul (hui j))
  simp only [FunLike.coe_sum, Finset.sum_apply] at hsum
  have hmul_fn : (fun y ↦ (A y *ᵥ u y) i) = fun y ↦ ∑ j, A y i j * u y j := rfl
  rw [Pi.add_apply, ← hf_entry, hmul_fn, hsum, Matrix.mulVec, Matrix.mulVec, dotProduct,
    dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (fderiv_fun_mul (hA i j) (hui j))
  simpa [matrixFDeriv_apply, hfui j, add_comm, mul_comm] using hmul

/-- Openness of invertibility for an entrywise continuous matrix-valued map: if `K x` is a unit
and every entry of `K` is continuous at `x`, then `K y` is a unit on a neighborhood of `x`. -/
theorem eventually_isUnit_of_continuousAt {E ν : Type*} [TopologicalSpace E] [Fintype ν]
    [DecidableEq ν] {K : E → Matrix ν ν ℝ} {x : E} (hx : IsUnit (K x))
    (hK : ∀ a b, ContinuousAt (fun y ↦ K y a b) x) :
    ∀ᶠ y in 𝓝 x, IsUnit (K y) := by
  have hcont : ContinuousAt K x := continuousAt_pi.2 fun a ↦ continuousAt_pi.2 fun b ↦ hK a b
  have hdet_cont : ContinuousAt (fun y ↦ (K y).det) x :=
    (continuous_id.matrix_det.continuousAt).comp hcont
  have hdet_ne : (K x).det ≠ 0 := isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 hx)
  filter_upwards [hdet_cont.eventually_ne hdet_ne] with y hy
  exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hy)

private lemma contDiffAt_matrix_det {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ν] [DecidableEq ν] {k : WithTop ℕ∞} {K : E → Matrix ν ν ℝ} {x : E}
    (hK : IsMatrixContDiffAt k K x) :
    ContDiffAt ℝ k (fun y ↦ (K y).det) x := by
  have hdet : (fun y ↦ (K y).det) =
      fun y ↦ ∑ σ : Equiv.Perm ν, (Equiv.Perm.sign σ : ℝ) * ∏ i : ν, K y (σ i) i := by
    ext y
    rw [Matrix.det_apply']
  rw [hdet]
  exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ hK (σ i) i)

/-- Entrywise $C^k$ regularity of the matrix inverse $y \mapsto (K(y))^{-1}$ at `x` when `K x`
is invertible and `K` is entrywise $C^k$ at `x` (via Cramer's formula). -/
theorem isMatrixContDiffAt_inv {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ν] [DecidableEq ν] {k : WithTop ℕ∞} {K : E → Matrix ν ν ℝ} {x : E}
    (hx : IsUnit (K x)) (hK : IsMatrixContDiffAt k K x) :
    IsMatrixContDiffAt k (fun y ↦ (K y)⁻¹) x := by
  intro a b
  have hadj : ContDiffAt ℝ k (fun y ↦ (K y).adjugate a b) x := by
    have hdef : (fun y ↦ (K y).adjugate a b) =
        fun y ↦ ((K y).updateRow b (Pi.single a (1 : ℝ))).det := by
      ext y; exact Matrix.adjugate_apply (K y) a b
    rw [hdef]
    refine contDiffAt_matrix_det fun c d ↦ ?_
    by_cases hcb : c = b
    · subst hcb; simp only [Matrix.updateRow_self]; exact contDiffAt_const
    · simp only [Matrix.updateRow_ne hcb]; exact hK c d
  have hdet_ne : (K x).det ≠ 0 := isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 hx)
  have hinv_eq : (fun y ↦ (K y)⁻¹ a b) = fun y ↦ (K y).det⁻¹ * (K y).adjugate a b := by
    ext y; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact ((contDiffAt_matrix_det hK).inv hdet_ne).mul hadj

private lemma differentiableAt_matrix_det {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ν] [DecidableEq ν] {K : E → Matrix ν ν ℝ} {x : E}
    (hK : IsMatrixDifferentiableAt K x) :
    DifferentiableAt ℝ (fun y ↦ (K y).det) x := by
  have hdet : (fun y ↦ (K y).det) =
      fun y ↦ ∑ σ : Equiv.Perm ν, (Equiv.Perm.sign σ : ℝ) * ∏ i : ν, K y (σ i) i := by
    ext y
    rw [Matrix.det_apply']
  rw [hdet]
  refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_mul ?_ _
  have hprod : (fun y ↦ ∏ i : ν, K y (σ i) i) = ∏ i ∈ Finset.univ, fun y ↦ K y (σ i) i := by
    ext y; simp
  rw [hprod]
  exact Finset.prod_induction (fun i y ↦ K y (σ i) i)
    (fun f ↦ DifferentiableAt ℝ f x) (fun _ _ ha hb ↦ ha.mul hb) (differentiableAt_const 1)
    fun i _ ↦ hK (σ i) i

/-- Entrywise differentiability of the matrix inverse $y \mapsto (K(y))^{-1}$ at `x` when `K x`
is invertible and `K` is entrywise differentiable at `x`. -/
theorem isMatrixDifferentiableAt_inv {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ν] [DecidableEq ν] {K : E → Matrix ν ν ℝ} {x : E}
    (hx : IsUnit (K x)) (hK : IsMatrixDifferentiableAt K x) :
    IsMatrixDifferentiableAt (fun y ↦ (K y)⁻¹) x := by
  intro a b
  have hadj : DifferentiableAt ℝ (fun y ↦ (K y).adjugate a b) x := by
    have hdef : (fun y ↦ (K y).adjugate a b) =
        fun y ↦ ((K y).updateRow b (Pi.single a (1 : ℝ))).det := by
      ext y; exact Matrix.adjugate_apply (K y) a b
    rw [hdef]
    refine differentiableAt_matrix_det fun c d ↦ ?_
    by_cases hcb : c = b
    · subst hcb; simp only [Matrix.updateRow_self]; exact differentiableAt_const _
    · simp only [Matrix.updateRow_ne hcb]; exact hK c d
  have hdet_ne : (K x).det ≠ 0 := isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 hx)
  have hinv_eq : (fun y ↦ (K y)⁻¹ a b) = fun y ↦ (K y).det⁻¹ * (K y).adjugate a b := by
    ext y; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact ((differentiableAt_matrix_det hK).inv hdet_ne).mul hadj

/-- **Matrix-inverse Fréchet derivative formula**:
$D(K^{-1})(x)(v) = - K(x)^{-1} \, DK(x)(v) \, K(x)^{-1}$ whenever `K x` is invertible and `K`
is entrywise differentiable at `x`. -/
theorem matrixFDeriv_inv {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ν] [DecidableEq ν] {K : E → Matrix ν ν ℝ} {x : E}
    (hx : IsUnit (K x)) (hK : IsMatrixDifferentiableAt K x) (v : E) :
    matrixFDeriv (fun y ↦ (K y)⁻¹) x v = -((K x)⁻¹ * matrixFDeriv K x v * (K x)⁻¹) := by
  have hKinv : IsMatrixDifferentiableAt (fun y ↦ (K y)⁻¹) x := isMatrixDifferentiableAt_inv hx hK
  have hevt_unit : ∀ᶠ y in 𝓝 x, IsUnit (K y) :=
    eventually_isUnit_of_continuousAt hx fun a b ↦ (hK a b).continuousAt
  have hevt_prod : ∀ᶠ y in 𝓝 x, K y * (K y)⁻¹ = 1 := by
    filter_upwards [hevt_unit] with y hy
    exact Matrix.mul_nonsing_inv (K y) ((Matrix.isUnit_iff_isUnit_det _).1 hy)
  have hderiv_entry : ∀ a b,
      matrixFDeriv (fun y ↦ K y * (K y)⁻¹) x v a b = 0 := fun a b ↦ by
    have heq : (fun y ↦ (K y * (K y)⁻¹) a b) =ᶠ[𝓝 x] fun _ ↦ (1 : Matrix ν ν ℝ) a b :=
      hevt_prod.mono fun y hy ↦ congrArg (fun M : Matrix ν ν ℝ ↦ M a b) hy
    rw [matrixFDeriv_apply]
    simp [heq.fderiv_eq]
  have hsum_zero : matrixFDeriv K x v * (K x)⁻¹ + K x * matrixFDeriv (fun y ↦ (K y)⁻¹) x v = 0 := by
    rw [← matrixFDeriv_mul hK hKinv v]
    ext a b
    exact hderiv_entry a b
  have hdet_x : IsUnit (K x).det := (Matrix.isUnit_iff_isUnit_det _).1 hx
  have hmul_left := congrArg ((K x)⁻¹ * ·) hsum_zero
  rw [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet_x, Matrix.one_mul] at hmul_left
  calc matrixFDeriv (fun y ↦ (K y)⁻¹) x v
      = -( (K x)⁻¹ * matrixFDeriv K x v * (K x)⁻¹ ) := eq_neg_of_add_eq_zero_right hmul_left

/-- Coordinate partial derivative of a matrix inverse:
$\frac{\partial K^{-1}}{\partial x_i}(x) =
- K(x)^{-1} \frac{\partial K}{\partial x_i}(x) K(x)^{-1}$. -/
theorem matrixPartialDeriv_inv {ι ν : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ν] [DecidableEq ν] {K : EuclideanSpace ℝ ι → Matrix ν ν ℝ}
    {x : EuclideanSpace ℝ ι} (hx : IsUnit (K x)) (hK : IsMatrixDifferentiableAt K x) (i : ι) :
    matrixPartialDeriv (fun y ↦ (K y)⁻¹) x i =
      -((K x)⁻¹ * matrixPartialDeriv K x i * (K x)⁻¹) :=
  matrixFDeriv_inv hx hK (EuclideanSpace.single i 1)

end MatrixCalculus

/-! ### 2. Dynamic Equilibrium, ESL / F-ESL Loads, Static Displacements, and Stopping Criterion -/

section ESLDefinitions

/-- Structural dynamic equilibrium equation $\mathbf{M} \mathbf{a} + \mathbf{C} \mathbf{v} +
\mathbf{K} \mathbf{u} = \mathbf{f}$. -/
def IsDynamicEquilibrium {ν : Type*} [Fintype ν] (M C K : Matrix ν ν ℝ) (u v a f : ν → ℝ) :
    Prop :=
  M *ᵥ a + C *ᵥ v + K *ᵥ u = f

/-- Definitional unfolding of `IsDynamicEquilibrium`. -/
theorem isDynamicEquilibrium_def {ν : Type*} [Fintype ν] (M C K : Matrix ν ν ℝ)
    (u v a f : ν → ℝ) :
    IsDynamicEquilibrium M C K u v a f = (M *ᵥ a + C *ᵥ v + K *ᵥ u = f) := by rfl

@[simp, grind =] theorem isDynamicEquilibrium_iff {ν : Type*} [Fintype ν] (M C K : Matrix ν ν ℝ)
    (u v a f : ν → ℝ) :
    IsDynamicEquilibrium M C K u v a f ↔ M *ᵥ a + C *ᵥ v + K *ᵥ u = f := by exact Iff.rfl

/-- Zero initial state condition $\mathbf{u}_0 = \mathbf{0}$ and $\dot{\mathbf{u}}_0 = \mathbf{0}$.
-/
def HasZeroInitialState {ν : Type*} (u₀ v₀ : ν → ℝ) : Prop := u₀ = 0 ∧ v₀ = 0

/-- Definitional unfolding of `HasZeroInitialState`. -/
theorem hasZeroInitialState_def {ν : Type*} (u₀ v₀ : ν → ℝ) :
    HasZeroInitialState u₀ v₀ = (u₀ = 0 ∧ v₀ = 0) := by rfl

@[simp, grind =] theorem hasZeroInitialState_iff {ν : Type*} (u₀ v₀ : ν → ℝ) :
    HasZeroInitialState u₀ v₀ ↔ u₀ = 0 ∧ v₀ = 0 := by exact Iff.rfl

/-- Equivalent static load $\mathbf{f}^{\mathrm{eq}}_k(\mathbf{x}) = \mathbf{K}(\mathbf{x})
\mathbf{u}_k(\mathbf{x})$. -/
def equivStaticLoad {E ν : Type*} [Fintype ν] (K : E → Matrix ν ν ℝ) (u : E → (ν → ℝ))
    (x : E) : ν → ℝ :=
  K x *ᵥ u x

/-- Definitional unfolding of `equivStaticLoad`. -/
theorem equivStaticLoad_def {E ν : Type*} [Fintype ν] (K : E → Matrix ν ν ℝ)
    (u : E → (ν → ℝ)) :
    equivStaticLoad K u = fun x ↦ K x *ᵥ u x := by rfl

@[simp, grind =] theorem equivStaticLoad_apply {E ν : Type*} [Fintype ν] (K : E → Matrix ν ν ℝ)
    (u : E → (ν → ℝ)) (x : E) :
    equivStaticLoad K u x = K x *ᵥ u x := by rfl

/-- Zeroth-order ESL load $\mathbf{f}^{\mathrm{ESL}}_k(\mathbf{x}_W) =
\mathbf{f}^{\mathrm{eq}}_k(\mathbf{x}_W)$ frozen at reference design $\mathbf{x}_W$. -/
def eslLoad {E ν : Type*} [Fintype ν] (K : E → Matrix ν ν ℝ) (u : E → (ν → ℝ))
    (xW : E) : ν → ℝ :=
  equivStaticLoad K u xW

/-- Definitional unfolding of `eslLoad`. -/
theorem eslLoad_def {E ν : Type*} [Fintype ν] (K : E → Matrix ν ν ℝ) (u : E → (ν → ℝ)) :
    eslLoad K u = fun xW ↦ equivStaticLoad K u xW := by rfl

@[simp, grind =] theorem eslLoad_apply {E ν : Type*} [Fintype ν] (K : E → Matrix ν ν ℝ)
    (u : E → (ν → ℝ)) (xW : E) :
    eslLoad K u xW = equivStaticLoad K u xW := by rfl

/-- First-order F-ESL load $\mathbf{f}^{\mathrm{FESL}}_k(\mathbf{x}, \mathbf{x}_W) =
\mathbf{f}^{\mathrm{eq}}_k(\mathbf{x}_W) + D\mathbf{f}^{\mathrm{eq}}_k(\mathbf{x}_W)(\mathbf{x} -
\mathbf{x}_W)$ linearized about $\mathbf{x}_W$. -/
noncomputable def feslLoad {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ν]
    (K : E → Matrix ν ν ℝ) (u : E → (ν → ℝ)) (x xW : E) : ν → ℝ :=
  equivStaticLoad K u xW + fderiv ℝ (equivStaticLoad K u) xW (x - xW)

/-- Definitional unfolding of `feslLoad`. -/
theorem feslLoad_def {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ν]
    (K : E → Matrix ν ν ℝ) (u : E → (ν → ℝ)) :
    feslLoad K u = fun x xW ↦
      equivStaticLoad K u xW + fderiv ℝ (equivStaticLoad K u) xW (x - xW) := by rfl

@[simp, grind =] theorem feslLoad_apply {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ν] (K : E → Matrix ν ν ℝ) (u : E → (ν → ℝ)) (x xW : E) :
    feslLoad K u x xW = equivStaticLoad K u xW + fderiv ℝ (equivStaticLoad K u) xW (x - xW) := by
  rfl

/-- Product rule for the directional Fréchet derivative of `equivStaticLoad`:
$D\mathbf{f}^{\mathrm{eq}}_k(x)(v) = (D\mathbf{K}(x)(v)) \mathbf{u}_k(x) + \mathbf{K}(x)
(D\mathbf{u}_k(x)(v))$. -/
theorem fderiv_equivStaticLoad_apply {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ν] {K : E → Matrix ν ν ℝ} {u : E → (ν → ℝ)} {x : E}
    (hK : IsMatrixDifferentiableAt K x) (hu : DifferentiableAt ℝ u x) (v : E) :
    fderiv ℝ (equivStaticLoad K u) x v =
      matrixFDeriv K x v *ᵥ u x + K x *ᵥ fderiv ℝ u x v :=
  fderiv_mulVec_apply hK hu v

/-- Coordinate partial derivative of `equivStaticLoad`:
$\frac{\partial \mathbf{f}^{\mathrm{eq}}_k}{\partial x_i}(x) = \frac{\partial \mathbf{K}}{\partial
x_i}(x)\mathbf{u}_k(x) + \mathbf{K}(x)\frac{\partial \mathbf{u}_k}{\partial x_i}(x)$. -/
theorem vecPartialDeriv_equivStaticLoad {ι ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν]
    {K : EuclideanSpace ℝ ι → Matrix ν ν ℝ} {u : EuclideanSpace ℝ ι → (ν → ℝ)}
    {x : EuclideanSpace ℝ ι} (hK : IsMatrixDifferentiableAt K x) (hu : DifferentiableAt ℝ u x)
    (i : ι) :
    vecPartialDeriv (equivStaticLoad K u) x i =
      matrixPartialDeriv K x i *ᵥ u x + K x *ᵥ vecPartialDeriv u x i :=
  fderiv_equivStaticLoad_apply hK hu (EuclideanSpace.single i 1)

/-- Expanded form of `feslLoad`:
$\mathbf{f}^{\mathrm{FESL}}_k(x, x_W) = \mathbf{K}(x_W) \mathbf{u}_k(x_W) +
(D\mathbf{K}(x_W)(x - x_W)) \mathbf{u}_k(x_W) + \mathbf{K}(x_W) D\mathbf{u}_k(x_W)(x - x_W)$. -/
theorem feslLoad_eq_expanded {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ν]
    {K : E → Matrix ν ν ℝ} {u : E → (ν → ℝ)} {xW : E}
    (hK : IsMatrixDifferentiableAt K xW) (hu : DifferentiableAt ℝ u xW) (x : E) :
    feslLoad K u x xW =
      K xW *ᵥ u xW +
        (matrixFDeriv K xW (x - xW) *ᵥ u xW + K xW *ᵥ fderiv ℝ u xW (x - xW)) := by
  rw [feslLoad_apply, equivStaticLoad_apply, fderiv_equivStaticLoad_apply hK hu (x - xW)]

/-- At the anchor point `x = xW`, `feslLoad` agrees with `equivStaticLoad`. -/
@[grind =] theorem feslLoad_self {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ν]
    (K : E → Matrix ν ν ℝ) (u : E → (ν → ℝ)) (xW : E) :
    feslLoad K u xW xW = equivStaticLoad K u xW := by
  simp [feslLoad_apply]

/-- Differentiating the frozen ESL load `y ↦ eslLoad K u xW` yields zero. -/
theorem fderiv_eslLoad_const {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ν]
    (K : E → Matrix ν ν ℝ) (u : E → (ν → ℝ)) (x xW : E) :
    fderiv ℝ (fun _ : E ↦ eslLoad K u xW) x = 0 := by
  simp

/-- Coordinate partial derivative of the frozen ESL load vanishes identically. -/
theorem vecPartialDeriv_eslLoad_const {ι ν : Type*} [DecidableEq ι] [Fintype ν]
    (K : EuclideanSpace ℝ ι → Matrix ν ν ℝ) (u : EuclideanSpace ℝ ι → (ν → ℝ))
    (x xW : EuclideanSpace ℝ ι) (i : ι) :
    vecPartialDeriv (fun _ ↦ eslLoad K u xW) x i = 0 := by
  simp

/-- Directional derivative of `y ↦ feslLoad K u y xW` equals `fderiv ℝ (equivStaticLoad K u) xW`.
-/
theorem fderiv_feslLoad_left {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ν]
    (K : E → Matrix ν ν ℝ) (u : E → (ν → ℝ)) (x xW : E) :
    fderiv ℝ (fun y ↦ feslLoad K u y xW) x = fderiv ℝ (equivStaticLoad K u) xW := by
  let L : E →L[ℝ] (ν → ℝ) := fderiv ℝ (equivStaticLoad K u) xW
  have hL : HasFDerivAt (fun y ↦ equivStaticLoad K u xW + L (y - xW)) L x := by
    have hsub : HasFDerivAt (fun y : E ↦ y - xW) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const xW
    simpa [L] using (L.hasFDerivAt.comp x hsub).const_add (equivStaticLoad K u xW)
  exact hL.fderiv

/-- Coordinate partial derivative of `y ↦ feslLoad K u y xW` equals the coordinate partial
derivative of `equivStaticLoad K u` at `xW`. -/
theorem vecPartialDeriv_feslLoad_left {ι ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν]
    (K : EuclideanSpace ℝ ι → Matrix ν ν ℝ) (u : EuclideanSpace ℝ ι → (ν → ℝ))
    (x xW : EuclideanSpace ℝ ι) (i : ι) :
    vecPartialDeriv (fun y ↦ feslLoad K u y xW) x i =
      vecPartialDeriv (equivStaticLoad K u) xW i := by
  rw [vecPartialDeriv_apply, fderiv_feslLoad_left, vecPartialDeriv_apply]

/-- Linear static displacement under the zeroth-order ESL load:
$\tilde{\mathbf{u}}^{\mathrm{ESL}}_k(\mathbf{x}, \mathbf{x}_W) =
\mathbf{K}(\mathbf{x})^{-1} \mathbf{f}^{\mathrm{ESL}}_k(\mathbf{x}_W)$. -/
noncomputable def eslDispl {E ν : Type*} [Fintype ν] [DecidableEq ν]
    (K : E → Matrix ν ν ℝ) (u : E → (ν → ℝ)) (x xW : E) : ν → ℝ :=
  (K x)⁻¹ *ᵥ eslLoad K u xW

/-- Definitional unfolding of `eslDispl`. -/
theorem eslDispl_def {E ν : Type*} [Fintype ν] [DecidableEq ν] (K : E → Matrix ν ν ℝ)
    (u : E → (ν → ℝ)) :
    eslDispl K u = fun x xW ↦ (K x)⁻¹ *ᵥ eslLoad K u xW := by rfl

@[simp, grind =] theorem eslDispl_apply {E ν : Type*} [Fintype ν] [DecidableEq ν]
    (K : E → Matrix ν ν ℝ) (u : E → (ν → ℝ)) (x xW : E) :
    eslDispl K u x xW = (K x)⁻¹ *ᵥ eslLoad K u xW := by rfl

/-- Linear static displacement under the first-order F-ESL load:
$\tilde{\mathbf{u}}^{\mathrm{FESL}}_k(\mathbf{x}, \mathbf{x}_W) =
\mathbf{K}(\mathbf{x})^{-1} \mathbf{f}^{\mathrm{FESL}}_k(\mathbf{x}, \mathbf{x}_W)$. -/
noncomputable def feslDispl {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ν]
    [DecidableEq ν] (K : E → Matrix ν ν ℝ) (u : E → (ν → ℝ)) (x xW : E) : ν → ℝ :=
  (K x)⁻¹ *ᵥ feslLoad K u x xW

/-- Definitional unfolding of `feslDispl`. -/
theorem feslDispl_def {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ν]
    [DecidableEq ν] (K : E → Matrix ν ν ℝ) (u : E → (ν → ℝ)) :
    feslDispl K u = fun x xW ↦ (K x)⁻¹ *ᵥ feslLoad K u x xW := by rfl

@[simp, grind =] theorem feslDispl_apply {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ν] [DecidableEq ν] (K : E → Matrix ν ν ℝ) (u : E → (ν → ℝ)) (x xW : E) :
    feslDispl K u x xW = (K x)⁻¹ *ᵥ feslLoad K u x xW := by rfl

/-- Static equilibrium identity $\mathbf{K}(\mathbf{x})\,\tilde{\mathbf{u}}^{\mathrm{ESL}}_k =
\mathbf{f}^{\mathrm{ESL}}_k(\mathbf{x}_W)$ when `K x` is invertible. -/
theorem mulVec_eslDispl {E ν : Type*} [Fintype ν] [DecidableEq ν] {K : E → Matrix ν ν ℝ}
    (u : E → (ν → ℝ)) {x : E} (hx : IsUnit (K x)) (xW : E) :
    K x *ᵥ eslDispl K u x xW = eslLoad K u xW := by
  rw [eslDispl_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hx), Matrix.one_mulVec]

/-- Static equilibrium identity $\mathbf{K}(\mathbf{x})\,\tilde{\mathbf{u}}^{\mathrm{FESL}}_k =
\mathbf{f}^{\mathrm{FESL}}_k(\mathbf{x}, \mathbf{x}_W)$ when `K x` is invertible. -/
theorem mulVec_feslDispl {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ν]
    [DecidableEq ν] {K : E → Matrix ν ν ℝ} (u : E → (ν → ℝ)) {x : E} (hx : IsUnit (K x))
    (xW : E) :
    K x *ᵥ feslDispl K u x xW = feslLoad K u x xW := by
  rw [feslDispl_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hx), Matrix.one_mulVec]

/-- At the anchor point `x = xW`, `eslDispl` reproduces the dynamic displacement `u xW` when
`K xW` is invertible. -/
theorem eslDispl_self {E ν : Type*} [Fintype ν] [DecidableEq ν] {K : E → Matrix ν ν ℝ}
    (u : E → (ν → ℝ)) {xW : E} (hx : IsUnit (K xW)) :
    eslDispl K u xW xW = u xW := by
  rw [eslDispl_apply, eslLoad_apply, equivStaticLoad_apply, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hx), Matrix.one_mulVec]

/-- At the anchor point `x = xW`, `feslDispl` reproduces the dynamic displacement `u xW` when
`K xW` is invertible. -/
theorem feslDispl_self {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ν]
    [DecidableEq ν] {K : E → Matrix ν ν ℝ} (u : E → (ν → ℝ)) {xW : E} (hx : IsUnit (K xW)) :
    feslDispl K u xW xW = u xW := by
  rw [feslDispl_apply, feslLoad_self, equivStaticLoad_apply, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hx), Matrix.one_mulVec]

/-- Outer-loop stopping criterion $\| \mathbf{x}_{\mathrm{next}} - \mathbf{x}_{\mathrm{curr}} \|
\le \varepsilon$. -/
def IsWithinStoppingTol {E : Type*} [SeminormedAddCommGroup E] (ε : ℝ) (xNext xCurr : E) : Prop :=
  ‖xNext - xCurr‖ ≤ ε

/-- Definitional unfolding of `IsWithinStoppingTol`. -/
theorem isWithinStoppingTol_def {E : Type*} [SeminormedAddCommGroup E] (ε : ℝ)
    (xNext xCurr : E) :
    IsWithinStoppingTol ε xNext xCurr = (‖xNext - xCurr‖ ≤ ε) := by rfl

@[simp, grind =] theorem isWithinStoppingTol_iff {E : Type*} [SeminormedAddCommGroup E] (ε : ℝ)
    (xNext xCurr : E) :
    IsWithinStoppingTol ε xNext xCurr ↔ ‖xNext - xCurr‖ ≤ ε := by exact Iff.rfl

/-- At tolerance $\varepsilon = 0$ in a normed space, the stopping criterion holds iff the two
consecutive iterates coincide. -/
theorem isWithinStoppingTol_zero_iff {E : Type*} [NormedAddCommGroup E] (xNext xCurr : E) :
    IsWithinStoppingTol (0 : ℝ) xNext xCurr ↔ xNext = xCurr := by
  rw [isWithinStoppingTol_iff, norm_le_zero_iff, sub_eq_zero]

/-- Outer iteration sequence generated by iterating a sub-problem solver step `step : E → E`
from initial design `x₀`. -/
def outerIterSeq {E : Type*} (step : E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => step (outerIterSeq step x₀ k)

/-- Definitional unfolding of `outerIterSeq` at `0`. -/
@[simp] theorem outerIterSeq_zero {E : Type*} (step : E → E) (x₀ : E) :
    outerIterSeq step x₀ 0 = x₀ := by rfl

/-- Definitional unfolding of `outerIterSeq` at `k + 1`. -/
@[simp] theorem outerIterSeq_succ {E : Type*} (step : E → E) (x₀ : E) (k : ℕ) :
    outerIterSeq step x₀ (k + 1) = step (outerIterSeq step x₀ k) := by rfl

/-- State pair `(x_W, x_{W-1})` maintained by the literal `while` loop of Algorithm 1
(`elements/pseudo_algo.tex`, lines 6–10), initialized to `(x_1, x_0) = (x₀, x₀)` at `t = 0`
(`W = 1`) and updated at step `t + 1` via `(x_{W+1}, x_W) = (step x_W, x_W)`. -/
def algo1LiteralPair {E : Type*} (step : E → E) (x₀ : E) : ℕ → E × E
  | 0 => (x₀, x₀)
  | t + 1 => (step (algo1LiteralPair step x₀ t).1, (algo1LiteralPair step x₀ t).1)

/-- Definitional unfolding of `algo1LiteralPair`. -/
theorem algo1LiteralPair_def {E : Type*} (step : E → E) (x₀ : E) :
    algo1LiteralPair step x₀ = Nat.rec (x₀, x₀) fun _ p ↦ (step p.1, p.1) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp [algo1LiteralPair, ih]

/-- Initial state `(x_1, x_0) = (x₀, x₀)` of `algo1LiteralPair` at `t = 0`. -/
@[simp] theorem algo1LiteralPair_zero {E : Type*} (step : E → E) (x₀ : E) :
    algo1LiteralPair step x₀ 0 = (x₀, x₀) := by rfl

/-- Step recurrence `(x_{W+1}, x_W) = (step x_W, x_W)` of `algo1LiteralPair` at `t + 1`. -/
@[simp] theorem algo1LiteralPair_succ {E : Type*} (step : E → E) (x₀ : E) (t : ℕ) :
    algo1LiteralPair step x₀ (t + 1) =
      (step (algo1LiteralPair step x₀ t).1, (algo1LiteralPair step x₀ t).1) := by rfl

/-- Literal continuation guard `‖x_W - x_{W-1}‖ ≤ ε` printed in Algorithm 1
(`elements/pseudo_algo.tex`, line 10) at outer iteration `t` (`W = t + 1`). -/
def algo1LiteralWhileGuard {E : Type*} [SeminormedAddCommGroup E] (ε : ℝ) (step : E → E)
    (x₀ : E) (t : ℕ) : Prop :=
  IsWithinStoppingTol ε (algo1LiteralPair step x₀ t).1 (algo1LiteralPair step x₀ t).2

/-- Definitional unfolding of `algo1LiteralWhileGuard`. -/
theorem algo1LiteralWhileGuard_def {E : Type*} [SeminormedAddCommGroup E] (ε : ℝ) (step : E → E)
    (x₀ : E) (t : ℕ) :
    algo1LiteralWhileGuard ε step x₀ t =
      IsWithinStoppingTol ε (algo1LiteralPair step x₀ t).1 (algo1LiteralPair step x₀ t).2 := by
  rfl

/-- Characterization of `algo1LiteralWhileGuard`. -/
@[simp] theorem algo1LiteralWhileGuard_iff {E : Type*} [SeminormedAddCommGroup E] (ε : ℝ)
    (step : E → E) (x₀ : E) (t : ℕ) :
    algo1LiteralWhileGuard ε step x₀ t ↔
      ‖(algo1LiteralPair step x₀ t).1 - (algo1LiteralPair step x₀ t).2‖ ≤ ε := by exact Iff.rfl

/-- Flipped `while` continuation guard `ε < ‖x_W - x_{W-1}‖` obtained by reversing `≤` to `>`
while keeping the pre-test `while` loop and `x_1 ← x_0` initialization (`elements/pseudo_algo.tex`,
lines 6–10). -/
def algo1FlippedWhileGuard {E : Type*} [SeminormedAddCommGroup E] (ε : ℝ) (step : E → E)
    (x₀ : E) (t : ℕ) : Prop :=
  ε < ‖(algo1LiteralPair step x₀ t).1 - (algo1LiteralPair step x₀ t).2‖

/-- Definitional unfolding of `algo1FlippedWhileGuard`. -/
theorem algo1FlippedWhileGuard_def {E : Type*} [SeminormedAddCommGroup E] (ε : ℝ) (step : E → E)
    (x₀ : E) (t : ℕ) :
    algo1FlippedWhileGuard ε step x₀ t =
      (ε < ‖(algo1LiteralPair step x₀ t).1 - (algo1LiteralPair step x₀ t).2‖) := by rfl

/-- Characterization of `algo1FlippedWhileGuard`. -/
@[simp] theorem algo1FlippedWhileGuard_iff {E : Type*} [SeminormedAddCommGroup E] (ε : ℝ)
    (step : E → E) (x₀ : E) (t : ℕ) :
    algo1FlippedWhileGuard ε step x₀ t ↔
      ε < ‖(algo1LiteralPair step x₀ t).1 - (algo1LiteralPair step x₀ t).2‖ := by exact Iff.rfl

/-- **Erratum #4 counterexample (literal `while` guard inversion in Algorithm 1)**:
1. For `step x = x + 1` starting at `x₀ = 0` with `ε = 1 / 2`, the literal guard
   `‖x_W - x_{W-1}‖ ≤ ε` holds at loop entry (`t = 0`, `W = 1`) and fails after one iteration
   (`t = 1`, `W = 2`), exiting prematurely even though `¬ IsWithinStoppingTol (1 / 2) (step 0) 0`.
2. For the fixed-point map `step = id` starting at `x₀ = 0` with `ε = 1 / 2`, the literal guard
   holds for every `t : ℕ`, causing non-termination. -/
theorem algo1LiteralWhile_inversion_counterexample :
    (algo1LiteralWhileGuard (1 / 2 : ℝ) (fun x : ℝ ↦ x + 1) 0 0 ∧
      ¬ algo1LiteralWhileGuard (1 / 2 : ℝ) (fun x : ℝ ↦ x + 1) 0 1 ∧
      ¬ IsWithinStoppingTol (1 / 2 : ℝ) ((fun x : ℝ ↦ x + 1) 0) 0) ∧
    (∀ t : ℕ, algo1LiteralWhileGuard (1 / 2 : ℝ) id (0 : ℝ) t) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [algo1LiteralWhileGuard_iff, algo1LiteralPair_zero, sub_self, norm_zero]
    norm_num
  · simp only [algo1LiteralWhileGuard_iff, algo1LiteralPair_succ, algo1LiteralPair_zero,
      sub_zero, Real.norm_eq_abs]
    norm_num
  · simp only [isWithinStoppingTol_iff, sub_zero, Real.norm_eq_abs]
    norm_num
  · intro t
    have hpair : algo1LiteralPair (id : ℝ → ℝ) 0 t = (0, 0) := by
      induction t with
      | zero => rfl
      | succ t ih => simp [algo1LiteralPair_succ, ih]
    simp only [algo1LiteralWhileGuard_iff, hpair, sub_self, norm_zero]
    norm_num

/-- **Erratum #4 (zero-iteration trap when flipping `≤` to `>` in a pre-test `while` loop)**:
Because Algorithm 1 initializes `x_1 ← x_0` (`algo1LiteralPair step x₀ 0 = (x₀, x₀)`), for any
seminormed space `E`, update map `step : E → E`, initial point `x₀ : E`, and tolerance `0 ≤ ε`,
the flipped pre-test guard `ε < ‖x_1 - x_0‖` fails at `t = 0`, halting after zero iterations. -/
theorem algo1FlippedWhile_zeroIter_trap {E : Type*} [SeminormedAddCommGroup E] {ε : ℝ}
    (hε : 0 ≤ ε) (step : E → E) (x₀ : E) :
    ¬ algo1FlippedWhileGuard ε step x₀ 0 := by
  simp only [algo1FlippedWhileGuard_iff, algo1LiteralPair_zero, sub_self, norm_zero]
  exact not_lt_of_ge hε

/-- Concrete `ℝ` specialization of `algo1FlippedWhile_zeroIter_trap` for `step x = x + 1`,
`x₀ = 0`, and `ε = 1 / 2`. -/
theorem algo1FlippedWhile_zeroIter_trap_real :
    ¬ algo1FlippedWhileGuard (1 / 2 : ℝ) (fun x : ℝ ↦ x + 1) 0 0 :=
  algo1FlippedWhile_zeroIter_trap (by norm_num) (fun x : ℝ ↦ x + 1) 0

/-- Repaired post-test `repeat ... until` stopping condition at outer iteration `W`: after
computing `x_{W+1} = step x_W`, the loop terminates iff `‖x_{W+1} - x_W‖ ≤ ε`. -/
def IsRepairedStopStep {E : Type*} [SeminormedAddCommGroup E] (ε : ℝ) (step : E → E)
    (x₀ : E) (W : ℕ) : Prop :=
  IsWithinStoppingTol ε (outerIterSeq step x₀ (W + 1)) (outerIterSeq step x₀ W)

/-- Definitional unfolding of `IsRepairedStopStep`. -/
theorem isRepairedStopStep_def {E : Type*} [SeminormedAddCommGroup E] (ε : ℝ) (step : E → E)
    (x₀ : E) (W : ℕ) :
    IsRepairedStopStep ε step x₀ W =
      IsWithinStoppingTol ε (outerIterSeq step x₀ (W + 1)) (outerIterSeq step x₀ W) := by rfl

/-- Characterization of `IsRepairedStopStep`. -/
@[simp] theorem isRepairedStopStep_iff {E : Type*} [SeminormedAddCommGroup E] (ε : ℝ)
    (step : E → E) (x₀ : E) (W : ℕ) :
    IsRepairedStopStep ε step x₀ W ↔
      ‖outerIterSeq step x₀ (W + 1) - outerIterSeq step x₀ W‖ ≤ ε := by exact Iff.rfl

/-- `W` is the first outer iteration at which the repaired post-test `repeat ... until`
Algorithm 1 loop satisfies the stopping criterion `‖x_{W+1} - x_W‖ ≤ ε`. -/
def IsFirstRepairedStop {E : Type*} [SeminormedAddCommGroup E] (ε : ℝ) (step : E → E)
    (x₀ : E) (W : ℕ) : Prop :=
  IsRepairedStopStep ε step x₀ W ∧ ∀ k < W, ¬ IsRepairedStopStep ε step x₀ k

/-- Definitional unfolding of `IsFirstRepairedStop`. -/
theorem isFirstRepairedStop_def {E : Type*} [SeminormedAddCommGroup E] (ε : ℝ) (step : E → E)
    (x₀ : E) (W : ℕ) :
    IsFirstRepairedStop ε step x₀ W =
      (IsRepairedStopStep ε step x₀ W ∧ ∀ k < W, ¬ IsRepairedStopStep ε step x₀ k) := by rfl

/-- Characterization of `IsFirstRepairedStop`. -/
@[simp] theorem isFirstRepairedStop_iff {E : Type*} [SeminormedAddCommGroup E] (ε : ℝ)
    (step : E → E) (x₀ : E) (W : ℕ) :
    IsFirstRepairedStop ε step x₀ W ↔
      IsRepairedStopStep ε step x₀ W ∧ ∀ k < W, ¬ IsRepairedStopStep ε step x₀ k := by exact Iff.rfl

/-- At `W = 0` (after executing the first sub-problem solve `x_1 = step x₀`), the repaired
stopping predicate holds iff `IsWithinStoppingTol ε (step x₀) x₀`. -/
theorem isRepairedStopStep_zero_iff {E : Type*} [SeminormedAddCommGroup E] (ε : ℝ)
    (step : E → E) (x₀ : E) :
    IsRepairedStopStep ε step x₀ 0 ↔ IsWithinStoppingTol ε (step x₀) x₀ := by exact Iff.rfl

/-- Every repaired stopping step `W` guarantees `IsWithinStoppingTol ε x_{W+1} x_W`. -/
theorem isWithinStoppingTol_of_isRepairedStopStep {E : Type*} [SeminormedAddCommGroup E]
    {ε : ℝ} {step : E → E} {x₀ : E} {W : ℕ} (h : IsRepairedStopStep ε step x₀ W) :
    IsWithinStoppingTol ε (outerIterSeq step x₀ (W + 1)) (outerIterSeq step x₀ W) :=
  h

/-- **Two-step collapse under the repaired `repeat ... until` loop**: if `0 ≤ ε`, the first step
moves beyond tolerance (`ε < ‖step x₀ - x₀‖`), and the second step collapses to a fixed point
(`step (step x₀) = step x₀`), then `W = 1` is the first repaired stopping iteration. -/
theorem isFirstRepairedStop_of_two_step_collapse {E : Type*} [SeminormedAddCommGroup E]
    {ε : ℝ} (hε : 0 ≤ ε) {step : E → E} {x₀ : E}
    (hstep0 : ε < ‖step x₀ - x₀‖) (hcollapse : step (step x₀) = step x₀) :
    IsFirstRepairedStop ε step x₀ 1 := by
  refine ⟨?_, ?_⟩
  · simp only [isRepairedStopStep_iff, outerIterSeq_succ, outerIterSeq_zero, hcollapse,
      sub_self, norm_zero]
    exact hε
  · intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    simp only [isRepairedStopStep_iff, outerIterSeq_succ, outerIterSeq_zero]
    exact not_le_of_gt hstep0

end ESLDefinitions

/-! ### 3. Section 3 Sensitivity Identities -/

section SensitivityIdentities

/-- Dynamic displacement written by isolating the stiffness term:
$\mathbf{u}_k(x) = \mathbf{K}(x)^{-1}(-\mathbf{M}(x)\mathbf{a}_k(x) - \mathbf{C}(x)\mathbf{v}_k(x)
+ \mathbf{f})$. -/
theorem dynDispl_eq_inv_mulVec_rhs {E ν : Type*} [Fintype ν] [DecidableEq ν]
    {M C K : E → Matrix ν ν ℝ} {u v a : E → (ν → ℝ)} {f : ν → ℝ} {x : E}
    (hx : IsUnit (K x)) (heq : IsDynamicEquilibrium (M x) (C x) (K x) (u x) (v x) (a x) f) :
    u x = (K x)⁻¹ *ᵥ (-(M x *ᵥ a x) - C x *ᵥ v x + f) := by
  have hKu : K x *ᵥ u x = -(M x *ᵥ a x) - C x *ᵥ v x + f := by
    rw [← heq]; abel
  calc u x = (K x)⁻¹ *ᵥ (K x *ᵥ u x) := by
        rw [Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hx), Matrix.one_mulVec]
    _ = (K x)⁻¹ *ᵥ (-(M x *ᵥ a x) - C x *ᵥ v x + f) := by rw [hKu]

/-- Dynamic displacement in terms of `equivStaticLoad`:
$\mathbf{u}_k(x) = \mathbf{K}(x)^{-1} \mathbf{f}^{\mathrm{eq}}_k(x)$. -/
theorem dynDispl_eq_inv_mulVec_equivStaticLoad {E ν : Type*} [Fintype ν] [DecidableEq ν]
    {K : E → Matrix ν ν ℝ} (u : E → (ν → ℝ)) {x : E} (hx : IsUnit (K x)) :
    u x = (K x)⁻¹ *ᵥ equivStaticLoad K u x := by
  rw [equivStaticLoad_apply, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hx), Matrix.one_mulVec]

/-- Directional derivative of dynamic displacement via `equivStaticLoad`:
$D\mathbf{u}_k(x)(dir) = D(\mathbf{K}^{-1})(x)(dir)\,\mathbf{f}^{\mathrm{eq}}_k(x) +
\mathbf{K}(x)^{-1} D\mathbf{f}^{\mathrm{eq}}_k(x)(dir)$. -/
theorem fderiv_dynDispl_eq {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ν]
    [DecidableEq ν] {K : E → Matrix ν ν ℝ} {u : E → (ν → ℝ)} {x : E}
    (hx : IsUnit (K x)) (hK : IsMatrixDifferentiableAt K x) (hu : DifferentiableAt ℝ u x)
    (dir : E) :
    fderiv ℝ u x dir =
      matrixFDeriv (fun y ↦ (K y)⁻¹) x dir *ᵥ equivStaticLoad K u x +
        (K x)⁻¹ *ᵥ fderiv ℝ (equivStaticLoad K u) x dir := by
  have hevt_unit : ∀ᶠ y in 𝓝 x, IsUnit (K y) :=
    eventually_isUnit_of_continuousAt hx fun a b ↦ (hK a b).continuousAt
  have hevt_eq : u =ᶠ[𝓝 x] fun y ↦ (K y)⁻¹ *ᵥ equivStaticLoad K u y := by
    filter_upwards [hevt_unit] with y hy
    exact dynDispl_eq_inv_mulVec_equivStaticLoad u hy
  have hKinv : IsMatrixDifferentiableAt (fun y ↦ (K y)⁻¹) x := isMatrixDifferentiableAt_inv hx hK
  have hesl_diff : DifferentiableAt ℝ (equivStaticLoad K u) x :=
    differentiableAt_mulVec hK hu
  rw [hevt_eq.fderiv_eq]
  exact fderiv_mulVec_apply hKinv hesl_diff dir

/-- Coordinate partial derivative of dynamic displacement via `equivStaticLoad`. -/
theorem vecPartialDeriv_dynDispl_eq {ι ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν]
    [DecidableEq ν] {K : EuclideanSpace ℝ ι → Matrix ν ν ℝ} {u : EuclideanSpace ℝ ι → (ν → ℝ)}
    {x : EuclideanSpace ℝ ι} (hx : IsUnit (K x)) (hK : IsMatrixDifferentiableAt K x)
    (hu : DifferentiableAt ℝ u x) (i : ι) :
    vecPartialDeriv u x i =
      matrixPartialDeriv (fun y ↦ (K y)⁻¹) x i *ᵥ equivStaticLoad K u x +
        (K x)⁻¹ *ᵥ vecPartialDeriv (equivStaticLoad K u) x i :=
  fderiv_dynDispl_eq hx hK hu (EuclideanSpace.single i 1)

/-- Directional derivative of `equivStaticLoad` along a dynamic equilibrium branch with constant
external force `f`:
$D\mathbf{f}^{\mathrm{eq}}_k(x)(dir) = -D\mathbf{M}(x)(dir)\,\mathbf{a}_k(x) - \mathbf{M}(x)
D\mathbf{a}_k(x)(dir) - D\mathbf{C}(x)(dir)\,\mathbf{v}_k(x) - \mathbf{C}(x)
D\mathbf{v}_k(x)(dir)$. -/
theorem fderiv_equivStaticLoad_of_dynamicEquilibrium {E ν : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ν] {M C K : E → Matrix ν ν ℝ} {u v a : E → (ν → ℝ)}
    {f : ν → ℝ} {x : E}
    (hevt : ∀ᶠ y in 𝓝 x, IsDynamicEquilibrium (M y) (C y) (K y) (u y) (v y) (a y) f)
    (hM : IsMatrixDifferentiableAt M x) (hC : IsMatrixDifferentiableAt C x)
    (hv : DifferentiableAt ℝ v x) (ha : DifferentiableAt ℝ a x) (dir : E) :
    fderiv ℝ (equivStaticLoad K u) x dir =
      -(matrixFDeriv M x dir *ᵥ a x) - M x *ᵥ fderiv ℝ a x dir -
        matrixFDeriv C x dir *ᵥ v x - C x *ᵥ fderiv ℝ v x dir := by
  have hevt_eq : equivStaticLoad K u =ᶠ[𝓝 x] fun y ↦ f - M y *ᵥ a y - C y *ᵥ v y := by
    filter_upwards [hevt] with y hy
    change K y *ᵥ u y = f - M y *ᵥ a y - C y *ᵥ v y
    rw [isDynamicEquilibrium_iff] at hy
    rw [← hy]; abel
  have hMa : DifferentiableAt ℝ (fun y ↦ M y *ᵥ a y) x := differentiableAt_mulVec hM ha
  have hCv : DifferentiableAt ℝ (fun y ↦ C y *ᵥ v y) x := differentiableAt_mulVec hC hv
  have hf_diff : DifferentiableAt ℝ (fun y ↦ f - M y *ᵥ a y) x :=
    (differentiableAt_const f).sub hMa
  rw [hevt_eq.fderiv_eq, fderiv_fun_sub hf_diff hCv]
  simp only [sub_apply, fderiv_const_sub, neg_apply, fderiv_mulVec_apply hM ha dir,
    fderiv_mulVec_apply hC hv dir]
  abel

/-- Coordinate partial derivative of `equivStaticLoad` along a dynamic equilibrium branch with
constant external force `f`. -/
theorem vecPartialDeriv_equivStaticLoad_of_dynamicEquilibrium {ι ν : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ν] {M C K : EuclideanSpace ℝ ι → Matrix ν ν ℝ}
    {u v a : EuclideanSpace ℝ ι → (ν → ℝ)} {f : ν → ℝ} {x : EuclideanSpace ℝ ι}
    (hevt : ∀ᶠ y in 𝓝 x, IsDynamicEquilibrium (M y) (C y) (K y) (u y) (v y) (a y) f)
    (hM : IsMatrixDifferentiableAt M x) (hC : IsMatrixDifferentiableAt C x)
    (hv : DifferentiableAt ℝ v x) (ha : DifferentiableAt ℝ a x) (i : ι) :
    vecPartialDeriv (equivStaticLoad K u) x i =
      -(matrixPartialDeriv M x i *ᵥ a x) - M x *ᵥ vecPartialDeriv a x i -
        matrixPartialDeriv C x i *ᵥ v x - C x *ᵥ vecPartialDeriv v x i :=
  fderiv_equivStaticLoad_of_dynamicEquilibrium hevt hM hC hv ha (EuclideanSpace.single i 1)

/-- Directional derivative of the zeroth-order ESL static displacement:
$D\tilde{\mathbf{u}}^{\mathrm{ESL}}_k(\cdot, x_W)(x)(dir) = D(\mathbf{K}^{-1})(x)(dir)\,
\mathbf{f}^{\mathrm{ESL}}_k(x_W)$. -/
theorem fderiv_eslDispl_eq {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ν]
    [DecidableEq ν] {K : E → Matrix ν ν ℝ} (u : E → (ν → ℝ)) {x : E}
    (hx : IsUnit (K x)) (hK : IsMatrixDifferentiableAt K x) (xW dir : E) :
    fderiv ℝ (fun y ↦ eslDispl K u y xW) x dir =
      matrixFDeriv (fun y ↦ (K y)⁻¹) x dir *ᵥ eslLoad K u xW := by
  have hKinv : IsMatrixDifferentiableAt (fun y ↦ (K y)⁻¹) x := isMatrixDifferentiableAt_inv hx hK
  simpa [eslDispl_def] using
    fderiv_mulVec_apply hKinv (differentiableAt_const (eslLoad K u xW)) dir

/-- Coordinate partial derivative of the zeroth-order ESL static displacement. -/
theorem vecPartialDeriv_eslDispl_eq {ι ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν]
    [DecidableEq ν] {K : EuclideanSpace ℝ ι → Matrix ν ν ℝ} (u : EuclideanSpace ℝ ι → (ν → ℝ))
    {x : EuclideanSpace ℝ ι} (hx : IsUnit (K x)) (hK : IsMatrixDifferentiableAt K x)
    (xW : EuclideanSpace ℝ ι) (i : ι) :
    vecPartialDeriv (fun y ↦ eslDispl K u y xW) x i =
      matrixPartialDeriv (fun y ↦ (K y)⁻¹) x i *ᵥ eslLoad K u xW :=
  fderiv_eslDispl_eq u hx hK xW (EuclideanSpace.single i 1)

/-- Directional derivative of the first-order F-ESL static displacement:
$D\tilde{\mathbf{u}}^{\mathrm{FESL}}_k(\cdot, x_W)(x)(dir) =
D(\mathbf{K}^{-1})(x)(dir)\,\mathbf{f}^{\mathrm{FESL}}_k(x, x_W) +
\mathbf{K}(x)^{-1} D\mathbf{f}^{\mathrm{eq}}_k(x_W)(dir)$. -/
theorem fderiv_feslDispl_eq {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ν]
    [DecidableEq ν] {K : E → Matrix ν ν ℝ} (u : E → (ν → ℝ)) {x : E}
    (hx : IsUnit (K x)) (hK : IsMatrixDifferentiableAt K x) (xW dir : E) :
    fderiv ℝ (fun y ↦ feslDispl K u y xW) x dir =
      matrixFDeriv (fun y ↦ (K y)⁻¹) x dir *ᵥ feslLoad K u x xW +
        (K x)⁻¹ *ᵥ fderiv ℝ (equivStaticLoad K u) xW dir := by
  have hKinv : IsMatrixDifferentiableAt (fun y ↦ (K y)⁻¹) x := isMatrixDifferentiableAt_inv hx hK
  let L : E →L[ℝ] (ν → ℝ) := fderiv ℝ (equivStaticLoad K u) xW
  have hf_diff : DifferentiableAt ℝ (fun y ↦ feslLoad K u y xW) x := by
    have heq : (fun y ↦ feslLoad K u y xW) = fun y ↦ equivStaticLoad K u xW + L (y - xW) := rfl
    rw [heq]
    exact (differentiableAt_const _).add
      (L.differentiableAt.comp x (differentiableAt_id.sub_const xW))
  rw [show (fun y ↦ feslDispl K u y xW) = fun y ↦ (K y)⁻¹ *ᵥ feslLoad K u y xW from rfl,
    fderiv_mulVec_apply hKinv hf_diff dir, fderiv_feslLoad_left]

/-- Coordinate partial derivative of the first-order F-ESL static displacement. -/
theorem vecPartialDeriv_feslDispl_eq {ι ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν]
    [DecidableEq ν] {K : EuclideanSpace ℝ ι → Matrix ν ν ℝ} (u : EuclideanSpace ℝ ι → (ν → ℝ))
    {x : EuclideanSpace ℝ ι} (hx : IsUnit (K x)) (hK : IsMatrixDifferentiableAt K x)
    (xW : EuclideanSpace ℝ ι) (i : ι) :
    vecPartialDeriv (fun y ↦ feslDispl K u y xW) x i =
      matrixPartialDeriv (fun y ↦ (K y)⁻¹) x i *ᵥ feslLoad K u x xW +
        (K x)⁻¹ *ᵥ vecPartialDeriv (equivStaticLoad K u) xW i :=
  fderiv_feslDispl_eq u hx hK xW (EuclideanSpace.single i 1)

/-- Expanded F-ESL static displacement sensitivity identity:
$D\tilde{\mathbf{u}}^{\mathrm{FESL}}_k(\cdot, x_W)(x)(dir) =
\bigl(D(\mathbf{K}^{-1})(x)(dir) + \mathbf{K}(x)^{-1} D\mathbf{K}(x_W)(dir) \mathbf{K}(x_W)^{-1}
\bigr)\mathbf{f}^{\mathrm{eq}}_k(x_W) + D(\mathbf{K}^{-1})(x)(dir)\,
D\mathbf{f}^{\mathrm{eq}}_k(x_W)(x - x_W) + \mathbf{K}(x)^{-1} \mathbf{K}(x_W)
D\mathbf{u}_k(x_W)(dir)$. -/
theorem fderiv_feslDispl_eq_expanded {E ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ν] [DecidableEq ν] {K : E → Matrix ν ν ℝ} {u : E → (ν → ℝ)} {x xW : E}
    (hx : IsUnit (K x)) (hxW : IsUnit (K xW)) (hKx : IsMatrixDifferentiableAt K x)
    (hKxW : IsMatrixDifferentiableAt K xW) (huW : DifferentiableAt ℝ u xW) (dir : E) :
    fderiv ℝ (fun y ↦ feslDispl K u y xW) x dir =
      (matrixFDeriv (fun y ↦ (K y)⁻¹) x dir +
        (K x)⁻¹ * matrixFDeriv K xW dir * (K xW)⁻¹) *ᵥ equivStaticLoad K u xW +
        matrixFDeriv (fun y ↦ (K y)⁻¹) x dir *ᵥ fderiv ℝ (equivStaticLoad K u) xW (x - xW) +
        ((K x)⁻¹ * K xW) *ᵥ fderiv ℝ u xW dir := by
  have huW_eq : u xW = (K xW)⁻¹ *ᵥ equivStaticLoad K u xW :=
    dynDispl_eq_inv_mulVec_equivStaticLoad u hxW
  rw [fderiv_feslDispl_eq u hx hKx xW dir, feslLoad_apply, Matrix.mulVec_add,
    fderiv_equivStaticLoad_apply hKxW huW dir, Matrix.mulVec_add, Matrix.add_mulVec, huW_eq]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  abel

/-- Expanded coordinate partial derivative of the F-ESL static displacement. -/
theorem vecPartialDeriv_feslDispl_eq_expanded {ι ν : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ν] [DecidableEq ν] {K : EuclideanSpace ℝ ι → Matrix ν ν ℝ}
    {u : EuclideanSpace ℝ ι → (ν → ℝ)} {x xW : EuclideanSpace ℝ ι}
    (hx : IsUnit (K x)) (hxW : IsUnit (K xW)) (hKx : IsMatrixDifferentiableAt K x)
    (hKxW : IsMatrixDifferentiableAt K xW) (huW : DifferentiableAt ℝ u xW) (i : ι) :
    vecPartialDeriv (fun y ↦ feslDispl K u y xW) x i =
      (matrixPartialDeriv (fun y ↦ (K y)⁻¹) x i +
        (K x)⁻¹ * matrixPartialDeriv K xW i * (K xW)⁻¹) *ᵥ equivStaticLoad K u xW +
        matrixPartialDeriv (fun y ↦ (K y)⁻¹) x i *ᵥ fderiv ℝ (equivStaticLoad K u) xW (x - xW) +
        ((K x)⁻¹ * K xW) *ᵥ vecPartialDeriv u xW i :=
  fderiv_feslDispl_eq_expanded hx hxW hKx hKxW huW (EuclideanSpace.single i 1)

end SensitivityIdentities

/-! ### 4. `NonlinearProgram` Builders for $(\mathcal{P}_D)$ and $(\mathcal{P}_{S,W})$ -/

section NonlinearProgramBuilders

/-- Canonical `Optimization.NonlinearProgram` builder for structural response optimization over
`EuclideanSpace ℝ ι` with box bounds `xMin i ≤ x i ≤ xMax i` and response-dependent inequality
constraints `g j x (fun k ↦ resp k x) ≤ 0`.

Since `Optimization.NonlinearProgram` uses `0 ≤ ineqCon`, the inequality components are
`-g j x (fun k ↦ resp k x)`, `x i - xMin i`, and `xMax i - x i`. -/
def responseProgram {ι κ ν μIneq : Type*} (xMin xMax : ι → ℝ)
    (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (resp : κ → EuclideanSpace ℝ ι → (ν → ℝ)) :
    NonlinearProgram (EuclideanSpace ℝ ι) Empty (μIneq ⊕ (ι ⊕ ι)) where
  obj x := fc x (fun k ↦ resp k x)
  eqCon := isEmptyElim
  ineqCon j x := match j with
    | Sum.inl m => -g m x (fun k ↦ resp k x)
    | Sum.inr (Sum.inl i) => x i - xMin i
    | Sum.inr (Sum.inr i) => xMax i - x i

/-- Definitional unfolding of `responseProgram`. -/
theorem responseProgram_def {ι κ ν μIneq : Type*} (xMin xMax : ι → ℝ)
    (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (resp : κ → EuclideanSpace ℝ ι → (ν → ℝ)) :
    responseProgram xMin xMax fc g resp =
      { obj := fun x ↦ fc x (fun k ↦ resp k x)
        eqCon := isEmptyElim
        ineqCon := fun j x ↦ match j with
          | Sum.inl m => -g m x (fun k ↦ resp k x)
          | Sum.inr (Sum.inl i) => x i - xMin i
          | Sum.inr (Sum.inr i) => xMax i - x i } := by rfl

@[simp] theorem responseProgram_obj {ι κ ν μIneq : Type*} (xMin xMax : ι → ℝ)
    (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (resp : κ → EuclideanSpace ℝ ι → (ν → ℝ)) (x : EuclideanSpace ℝ ι) :
    (responseProgram xMin xMax fc g resp).obj x = fc x (fun k ↦ resp k x) := by rfl

@[simp] theorem responseProgram_eqCon {ι κ ν μIneq : Type*} (xMin xMax : ι → ℝ)
    (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (resp : κ → EuclideanSpace ℝ ι → (ν → ℝ)) (i : Empty) :
    (responseProgram xMin xMax fc g resp).eqCon i = isEmptyElim i := by rfl

@[simp] theorem responseProgram_ineqCon_inl {ι κ ν μIneq : Type*} (xMin xMax : ι → ℝ)
    (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (resp : κ → EuclideanSpace ℝ ι → (ν → ℝ)) (m : μIneq) (x : EuclideanSpace ℝ ι) :
    (responseProgram xMin xMax fc g resp).ineqCon (Sum.inl m) x =
      -g m x (fun k ↦ resp k x) := by rfl

@[simp] theorem responseProgram_ineqCon_lower {ι κ ν μIneq : Type*} (xMin xMax : ι → ℝ)
    (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (resp : κ → EuclideanSpace ℝ ι → (ν → ℝ)) (i : ι) (x : EuclideanSpace ℝ ι) :
    (responseProgram xMin xMax fc g resp).ineqCon (Sum.inr (Sum.inl i)) x = x i - xMin i := by rfl

@[simp] theorem responseProgram_ineqCon_upper {ι κ ν μIneq : Type*} (xMin xMax : ι → ℝ)
    (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (resp : κ → EuclideanSpace ℝ ι → (ν → ℝ)) (i : ι) (x : EuclideanSpace ℝ ι) :
    (responseProgram xMin xMax fc g resp).ineqCon (Sum.inr (Sum.inr i)) x = xMax i - x i := by rfl

/-- Characterization of feasibility for `responseProgram` in terms of inequality and box bounds. -/
theorem responseProgram_isFeasible_iff {ι κ ν μIneq : Type*} (xMin xMax : ι → ℝ)
    (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (resp : κ → EuclideanSpace ℝ ι → (ν → ℝ)) (x : EuclideanSpace ℝ ι) :
    (responseProgram xMin xMax fc g resp).IsFeasible x ↔
      (∀ m, g m x (fun k ↦ resp k x) ≤ 0) ∧ (∀ i, xMin i ≤ x i ∧ x i ≤ xMax i) := by
  rw [NonlinearProgram.isFeasible_iff]
  constructor
  · rintro ⟨_, hineq⟩
    refine ⟨fun m ↦ neg_nonneg.1 (hineq (Sum.inl m)), fun i ↦
      ⟨sub_nonneg.1 (hineq (Sum.inr (Sum.inl i))), sub_nonneg.1 (hineq (Sum.inr (Sum.inr i)))⟩⟩
  · rintro ⟨hg, hbox⟩
    refine ⟨isEmptyElim, fun j ↦ ?_⟩
    rcases j with m | (i | i)
    · exact neg_nonneg.2 (hg m)
    · exact sub_nonneg.2 (hbox i).1
    · exact sub_nonneg.2 (hbox i).2

/-- Explicit expansion of `lagrangian` for `responseProgram` matching the sign convention of
`arXiv:2508.07222v1`. -/
theorem responseProgram_lagrangian {ι κ ν μIneq : Type*} [Fintype ι]
    [Fintype μIneq] (xMin xMax : ι → ℝ)
    (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (resp : κ → EuclideanSpace ℝ ι → (ν → ℝ)) (x : EuclideanSpace ℝ ι)
    (μ : Empty → ℝ) (lam : μIneq ⊕ (ι ⊕ ι) → ℝ) :
    (responseProgram xMin xMax fc g resp).lagrangian x μ lam =
      fc x (fun k ↦ resp k x) +
        ∑ m : μIneq, lam (Sum.inl m) * g m x (fun k ↦ resp k x) +
        ∑ i : ι, lam (Sum.inr (Sum.inl i)) * (xMin i - x i) +
        ∑ i : ι, lam (Sum.inr (Sum.inr i)) * (x i - xMax i) := by
  rw [NonlinearProgram.lagrangian_apply]
  simp only [Fintype.sum_empty, sub_zero, Fintype.sum_sum_type,
    responseProgram_obj, responseProgram_ineqCon_inl, responseProgram_ineqCon_lower,
    responseProgram_ineqCon_upper, mul_neg, Finset.sum_neg_distrib]
  have h1 : -∑ i : ι, lam (Sum.inr (Sum.inl i)) * (x i - xMin i) =
      ∑ i : ι, lam (Sum.inr (Sum.inl i)) * (xMin i - x i) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : -∑ i : ι, lam (Sum.inr (Sum.inr i)) * (xMax i - x i) =
      ∑ i : ι, lam (Sum.inr (Sum.inr i)) * (x i - xMax i) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Canonical dynamic response optimization problem $(\mathcal{P}_D)$. -/
def dynResponseProgram {ι κ ν μIneq : Type*} (xMin xMax : ι → ℝ)
    (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (u : κ → EuclideanSpace ℝ ι → (ν → ℝ)) :
    NonlinearProgram (EuclideanSpace ℝ ι) Empty (μIneq ⊕ (ι ⊕ ι)) :=
  responseProgram xMin xMax fc g u

/-- Definitional unfolding of `dynResponseProgram`. -/
theorem dynResponseProgram_def {ι κ ν μIneq : Type*} (xMin xMax : ι → ℝ)
    (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (u : κ → EuclideanSpace ℝ ι → (ν → ℝ)) :
    dynResponseProgram xMin xMax fc g u = responseProgram xMin xMax fc g u := by rfl

@[simp] theorem dynResponseProgram_obj {ι κ ν μIneq : Type*} (xMin xMax : ι → ℝ)
    (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (u : κ → EuclideanSpace ℝ ι → (ν → ℝ)) (x : EuclideanSpace ℝ ι) :
    (dynResponseProgram xMin xMax fc g u).obj x = fc x (fun k ↦ u k x) := by rfl

@[simp] theorem dynResponseProgram_eqCon {ι κ ν μIneq : Type*} (xMin xMax : ι → ℝ)
    (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (u : κ → EuclideanSpace ℝ ι → (ν → ℝ)) (i : Empty) :
    (dynResponseProgram xMin xMax fc g u).eqCon i = isEmptyElim i := by rfl

@[simp] theorem dynResponseProgram_ineqCon_inl {ι κ ν μIneq : Type*} (xMin xMax : ι → ℝ)
    (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (u : κ → EuclideanSpace ℝ ι → (ν → ℝ)) (m : μIneq) (x : EuclideanSpace ℝ ι) :
    (dynResponseProgram xMin xMax fc g u).ineqCon (Sum.inl m) x = -g m x (fun k ↦ u k x) := by rfl

@[simp] theorem dynResponseProgram_ineqCon_lower {ι κ ν μIneq : Type*} (xMin xMax : ι → ℝ)
    (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (u : κ → EuclideanSpace ℝ ι → (ν → ℝ)) (i : ι) (x : EuclideanSpace ℝ ι) :
    (dynResponseProgram xMin xMax fc g u).ineqCon (Sum.inr (Sum.inl i)) x = x i - xMin i := by rfl

@[simp] theorem dynResponseProgram_ineqCon_upper {ι κ ν μIneq : Type*} (xMin xMax : ι → ℝ)
    (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (u : κ → EuclideanSpace ℝ ι → (ν → ℝ)) (i : ι) (x : EuclideanSpace ℝ ι) :
    (dynResponseProgram xMin xMax fc g u).ineqCon (Sum.inr (Sum.inr i)) x = xMax i - x i := by rfl

/-- Canonical zeroth-order ESL static sub-problem $(\mathcal{P}_{S,W})$ anchored at `xW`. -/
noncomputable def eslSubproblemProgram {ι κ ν μIneq : Type*} [Fintype ν] [DecidableEq ν]
    (xMin xMax : ι → ℝ) (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (K : EuclideanSpace ℝ ι → Matrix ν ν ℝ) (u : κ → EuclideanSpace ℝ ι → (ν → ℝ))
    (xW : EuclideanSpace ℝ ι) :
    NonlinearProgram (EuclideanSpace ℝ ι) Empty (μIneq ⊕ (ι ⊕ ι)) :=
  responseProgram xMin xMax fc g (fun k x ↦ eslDispl K (u k) x xW)

/-- Definitional unfolding of `eslSubproblemProgram`. -/
theorem eslSubproblemProgram_def {ι κ ν μIneq : Type*} [Fintype ν] [DecidableEq ν]
    (xMin xMax : ι → ℝ) (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (K : EuclideanSpace ℝ ι → Matrix ν ν ℝ) (u : κ → EuclideanSpace ℝ ι → (ν → ℝ))
    (xW : EuclideanSpace ℝ ι) :
    eslSubproblemProgram xMin xMax fc g K u xW =
      responseProgram xMin xMax fc g (fun k x ↦ eslDispl K (u k) x xW) := by rfl

@[simp] theorem eslSubproblemProgram_obj {ι κ ν μIneq : Type*} [Fintype ν] [DecidableEq ν]
    (xMin xMax : ι → ℝ) (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (K : EuclideanSpace ℝ ι → Matrix ν ν ℝ) (u : κ → EuclideanSpace ℝ ι → (ν → ℝ))
    (xW x : EuclideanSpace ℝ ι) :
    (eslSubproblemProgram xMin xMax fc g K u xW).obj x =
      fc x (fun k ↦ eslDispl K (u k) x xW) := by rfl

@[simp] theorem eslSubproblemProgram_eqCon {ι κ ν μIneq : Type*} [Fintype ν] [DecidableEq ν]
    (xMin xMax : ι → ℝ) (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (K : EuclideanSpace ℝ ι → Matrix ν ν ℝ) (u : κ → EuclideanSpace ℝ ι → (ν → ℝ))
    (xW : EuclideanSpace ℝ ι) (i : Empty) :
    (eslSubproblemProgram xMin xMax fc g K u xW).eqCon i = isEmptyElim i := by rfl

@[simp] theorem eslSubproblemProgram_ineqCon_inl {ι κ ν μIneq : Type*} [Fintype ν] [DecidableEq ν]
    (xMin xMax : ι → ℝ) (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (K : EuclideanSpace ℝ ι → Matrix ν ν ℝ) (u : κ → EuclideanSpace ℝ ι → (ν → ℝ))
    (xW : EuclideanSpace ℝ ι) (m : μIneq) (x : EuclideanSpace ℝ ι) :
    (eslSubproblemProgram xMin xMax fc g K u xW).ineqCon (Sum.inl m) x =
      -g m x (fun k ↦ eslDispl K (u k) x xW) := by rfl

@[simp] theorem eslSubproblemProgram_ineqCon_lower {ι κ ν μIneq : Type*} [Fintype ν]
    [DecidableEq ν] (xMin xMax : ι → ℝ) (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (K : EuclideanSpace ℝ ι → Matrix ν ν ℝ) (u : κ → EuclideanSpace ℝ ι → (ν → ℝ))
    (xW : EuclideanSpace ℝ ι) (i : ι) (x : EuclideanSpace ℝ ι) :
    (eslSubproblemProgram xMin xMax fc g K u xW).ineqCon (Sum.inr (Sum.inl i)) x =
      x i - xMin i := by rfl

@[simp] theorem eslSubproblemProgram_ineqCon_upper {ι κ ν μIneq : Type*} [Fintype ν]
    [DecidableEq ν] (xMin xMax : ι → ℝ) (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (K : EuclideanSpace ℝ ι → Matrix ν ν ℝ) (u : κ → EuclideanSpace ℝ ι → (ν → ℝ))
    (xW : EuclideanSpace ℝ ι) (i : ι) (x : EuclideanSpace ℝ ι) :
    (eslSubproblemProgram xMin xMax fc g K u xW).ineqCon (Sum.inr (Sum.inr i)) x =
      xMax i - x i := by rfl

/-- Canonical first-order F-ESL static sub-problem $(\mathcal{P}_{S,W})$ anchored at `xW`. -/
noncomputable def feslSubproblemProgram {ι κ ν μIneq : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ν] (xMin xMax : ι → ℝ) (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (K : EuclideanSpace ℝ ι → Matrix ν ν ℝ) (u : κ → EuclideanSpace ℝ ι → (ν → ℝ))
    (xW : EuclideanSpace ℝ ι) :
    NonlinearProgram (EuclideanSpace ℝ ι) Empty (μIneq ⊕ (ι ⊕ ι)) :=
  responseProgram xMin xMax fc g (fun k x ↦ feslDispl K (u k) x xW)

/-- Definitional unfolding of `feslSubproblemProgram`. -/
theorem feslSubproblemProgram_def {ι κ ν μIneq : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ν] (xMin xMax : ι → ℝ) (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (K : EuclideanSpace ℝ ι → Matrix ν ν ℝ) (u : κ → EuclideanSpace ℝ ι → (ν → ℝ))
    (xW : EuclideanSpace ℝ ι) :
    feslSubproblemProgram xMin xMax fc g K u xW =
      responseProgram xMin xMax fc g (fun k x ↦ feslDispl K (u k) x xW) := by rfl

@[simp] theorem feslSubproblemProgram_obj {ι κ ν μIneq : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ν] (xMin xMax : ι → ℝ) (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (K : EuclideanSpace ℝ ι → Matrix ν ν ℝ) (u : κ → EuclideanSpace ℝ ι → (ν → ℝ))
    (xW x : EuclideanSpace ℝ ι) :
    (feslSubproblemProgram xMin xMax fc g K u xW).obj x =
      fc x (fun k ↦ feslDispl K (u k) x xW) := by rfl

@[simp] theorem feslSubproblemProgram_eqCon {ι κ ν μIneq : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ν] (xMin xMax : ι → ℝ) (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (K : EuclideanSpace ℝ ι → Matrix ν ν ℝ) (u : κ → EuclideanSpace ℝ ι → (ν → ℝ))
    (xW : EuclideanSpace ℝ ι) (i : Empty) :
    (feslSubproblemProgram xMin xMax fc g K u xW).eqCon i = isEmptyElim i := by rfl

@[simp] theorem feslSubproblemProgram_ineqCon_inl {ι κ ν μIneq : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ν] (xMin xMax : ι → ℝ) (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (K : EuclideanSpace ℝ ι → Matrix ν ν ℝ) (u : κ → EuclideanSpace ℝ ι → (ν → ℝ))
    (xW : EuclideanSpace ℝ ι) (m : μIneq) (x : EuclideanSpace ℝ ι) :
    (feslSubproblemProgram xMin xMax fc g K u xW).ineqCon (Sum.inl m) x =
      -g m x (fun k ↦ feslDispl K (u k) x xW) := by rfl

@[simp] theorem feslSubproblemProgram_ineqCon_lower {ι κ ν μIneq : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ν] (xMin xMax : ι → ℝ) (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (K : EuclideanSpace ℝ ι → Matrix ν ν ℝ) (u : κ → EuclideanSpace ℝ ι → (ν → ℝ))
    (xW : EuclideanSpace ℝ ι) (i : ι) (x : EuclideanSpace ℝ ι) :
    (feslSubproblemProgram xMin xMax fc g K u xW).ineqCon (Sum.inr (Sum.inl i)) x =
      x i - xMin i := by rfl

@[simp] theorem feslSubproblemProgram_ineqCon_upper {ι κ ν μIneq : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ν] (xMin xMax : ι → ℝ) (fc : EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (g : μIneq → EuclideanSpace ℝ ι → (κ → ν → ℝ) → ℝ)
    (K : EuclideanSpace ℝ ι → Matrix ν ν ℝ) (u : κ → EuclideanSpace ℝ ι → (ν → ℝ))
    (xW : EuclideanSpace ℝ ι) (i : ι) (x : EuclideanSpace ℝ ι) :
    (feslSubproblemProgram xMin xMax fc g K u xW).ineqCon (Sum.inr (Sum.inr i)) x =
      xMax i - x i := by rfl

end NonlinearProgramBuilders

end Papers.arxiv_2508_07222
