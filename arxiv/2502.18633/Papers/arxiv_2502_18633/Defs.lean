module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Wang, Lei-Hong Zhang, Ren-Cang Li, "An
   NEPv Approach for Feature Selection via Orthogonal OCCA with the (2,1)-norm Regularization",
   arXiv:2502.18633v1, https://arxiv.org/abs/2502.18633v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.Analysis.Matrix.StiefelTangent
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt

/-!
# Definitions for Orthogonal OCCA with `(2,1)`-Norm Regularization and NEPv

Core matrix objects, objective functions, gradient and NEPv operators, KKT and NEPv solution
predicates, orthogonal polar factors, and LOCG subspace operators for Wang, Zhang, and Li,
*An NEPv Approach for Feature Selection via Orthogonal OCCA with the `(2,1)`-norm Regularization*
(`arXiv:2502.18633`), built directly on canonical matrix carriers (`Matrix.stiefelMatrixSet`,
`Matrix.rowL2Norm`, `Matrix.rowL2L1Norm`, `Matrix.nuclearNorm`, `Matrix.stiefelTangentProj`, and
`Matrix.Norms.Frobenius`).

## Main declarations

- **Centering and scatter matrices**: `centeringMatrix`, `scatterA`, `crossCovD`, `stdBasisVec`,
  `rankOneBasis`.
- **Optimization objectives and convex compositions**: `olsrObj`, `olsrCenteredObj`,
  `olsrTraceObj`, `olsrOSObj`, `olsrOS21Obj`, `occaObj`, `occa21Obj`, `occa21EpsObj`,
  `optimalScaling`, `traceMapT`, `convexPhi`, `convexPhiEps`.
- **Gradients, NEPv operators, and solution predicates**: `gradUnperturbed`,
  `nepvMatrixUnperturbed`, `gradPerturbed`, `nepvMatrixPerturbed`, `IsKKTPoint`,
  `IsNEPvSolution`, `IsKKTPointEps`, `IsNEPvSolutionEps`, `psdCrossSet`, `HasNoZeroRows`,
  `IsOrthogonalPolarFactor`.
- **LOCG subspace reduction and stopping residual**: `stiefelGradEps`, `kktResidualEps`,
  `reducedOcca21EpsObj`, `reducedGradEps`, `reducedNepvMatrixEps`.

## Source correspondence

- `OLSRL21V2.tex` (`arXiv:2502.18633`), Sections 1–3,
  Equations `(1.1)`–`(1.6)`, `(2.1)`–`(2.6)`, `(3.1)`–`(3.24)`.

## Formalization notes

- See `README.md#formalization-notes` for statement discrepancies in Theorems 3.2, 3.4, and
  3.5(b).
-/

public section

namespace Papers.arxiv_2502_18633

open Matrix
open scoped Matrix.Norms.Frobenius

/-- The `p × p` centering matrix `C_p = I_p - (1 / p) 1_p 1_pᵀ` (`eq:opt-OLSR-no-intercept`). -/
noncomputable def centeringMatrix (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  1 - ((p : ℝ)⁻¹) • Matrix.of fun _ _ ↦ (1 : ℝ)

theorem centeringMatrix_def (p : ℕ) :
    centeringMatrix p = 1 - ((p : ℝ)⁻¹) • Matrix.of fun _ _ ↦ (1 : ℝ) := by
  unfold centeringMatrix; rfl

@[simp]
theorem centeringMatrix_apply (p : ℕ) (i j : Fin p) :
    centeringMatrix p i j = (if i = j then 1 else 0) - (p : ℝ)⁻¹ := by
  unfold centeringMatrix
  simp [Matrix.one_apply]

/-- The symmetric sample scatter matrix `A = X * C_p * Xᵀ ∈ ℝ^{n × n}` (`eq:A-and-D`). -/
noncomputable def scatterA {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  X * centeringMatrix p * Xᵀ

theorem scatterA_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    scatterA X = X * centeringMatrix p * Xᵀ := by
  unfold scatterA; rfl

/-- The cross-covariance matrix `D = X * C_p * Yᵀ ∈ ℝ^{n × k}` (`eq:A-and-D`). -/
noncomputable def crossCovD {n p k : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : Matrix (Fin k) (Fin p) ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  X * centeringMatrix p * Yᵀ

theorem crossCovD_def {n p k : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin k) (Fin p) ℝ) :
    crossCovD X Y = X * centeringMatrix p * Yᵀ := by
  unfold crossCovD; rfl

/-- The `i`-th standard basis column vector `e_i ∈ ℝ^{n × 1}`. -/
def stdBasisVec (n : ℕ) (i : Fin n) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun r _ ↦ if r = i then 1 else 0

theorem stdBasisVec_def (n : ℕ) (i : Fin n) :
    stdBasisVec n i = Matrix.of fun r _ ↦ if r = i then 1 else 0 := by
  unfold stdBasisVec; rfl

@[simp]
theorem stdBasisVec_apply (n : ℕ) (i r : Fin n) (c : Fin 1) :
    stdBasisVec n i r c = if r = i then 1 else 0 := by
  unfold stdBasisVec; rfl

/-- The rank-one coordinate projector `e_i e_iᵀ ∈ ℝ^{n × n}`. -/
def rankOneBasis (n : ℕ) (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  stdBasisVec n i * (stdBasisVec n i)ᵀ

theorem rankOneBasis_def (n : ℕ) (i : Fin n) :
    rankOneBasis n i = stdBasisVec n i * (stdBasisVec n i)ᵀ := by
  unfold rankOneBasis; rfl

@[simp]
theorem rankOneBasis_apply (n : ℕ) (i r c : Fin n) :
    rankOneBasis n i r c = if r = i ∧ c = i then 1 else 0 := by
  unfold rankOneBasis
  simp [stdBasisVec, Matrix.mul_apply]
  split_ifs <;> simp_all

/-- The OLSR objective with intercept `‖(Pᵀ X + b 1_pᵀ) - Y‖_F^2` (`eq:opt-OLSR`). -/
def olsrObj {n p k : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin k) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin k) ℝ) (b : Fin k → ℝ) : ℝ :=
  ∑ r : Fin k, ∑ c : Fin p, ((Pᵀ * X) r c + b r - Y r c) ^ 2

theorem olsrObj_def {n p k : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin k) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin k) ℝ) (b : Fin k → ℝ) :
    olsrObj X Y P b = ∑ r : Fin k, ∑ c : Fin p, ((Pᵀ * X) r c + b r - Y r c) ^ 2 := by
  unfold olsrObj; rfl

/-- The intercept-eliminated OLSR objective `‖Pᵀ X C_p - Y C_p‖_F^2`
(`eq:opt-OLSR-no-intercept`). -/
noncomputable def olsrCenteredObj {n p k : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : Matrix (Fin k) (Fin p) ℝ) (P : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  ∑ r : Fin k, ∑ c : Fin p, ((Pᵀ * X * centeringMatrix p - Y * centeringMatrix p) r c) ^ 2

theorem olsrCenteredObj_def {n p k : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (Y : Matrix (Fin k) (Fin p) ℝ) (P : Matrix (Fin n) (Fin k) ℝ) :
    olsrCenteredObj X Y P =
      ∑ r : Fin k, ∑ c : Fin p, ((Pᵀ * X * centeringMatrix p - Y * centeringMatrix p) r c) ^ 2 := by
  unfold olsrCenteredObj; rfl

/-- The trace form `tr(Pᵀ A P) - 2 tr(Pᵀ D)` of OLSR (`eq:opt-OLSR-no-intercept'`). -/
def olsrTraceObj {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin k) ℝ)
    (P : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  (Pᵀ * A * P).trace - 2 * (Pᵀ * D).trace

theorem olsrTraceObj_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin k) ℝ)
    (P : Matrix (Fin n) (Fin k) ℝ) :
    olsrTraceObj A D P = (Pᵀ * A * P).trace - 2 * (Pᵀ * D).trace := by
  unfold olsrTraceObj; rfl

/-- The OLSR with optimal scaling objective `g(P, γ) = γ^2 tr(Pᵀ A P) - 2 γ tr(Pᵀ D)`
(`eq:opt-OLSR-OS'`). -/
def olsrOSObj {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin k) ℝ)
    (P : Matrix (Fin n) (Fin k) ℝ) (γ : ℝ) : ℝ :=
  γ ^ 2 * (Pᵀ * A * P).trace - 2 * γ * (Pᵀ * D).trace

theorem olsrOSObj_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin k) ℝ)
    (P : Matrix (Fin n) (Fin k) ℝ) (γ : ℝ) :
    olsrOSObj A D P γ = γ ^ 2 * (Pᵀ * A * P).trace - 2 * γ * (Pᵀ * D).trace := by
  unfold olsrOSObj; rfl

/-- The `(2,1)`-regularized OLSR-OS objective
`g(P, γ) = γ^2 tr(Pᵀ A P) - 2 γ tr(Pᵀ D) + α ‖P‖_{2,1}` (`eq:opt-OLSR-OS21`). -/
noncomputable def olsrOS21Obj {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (α : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) (γ : ℝ) : ℝ :=
  γ ^ 2 * (Pᵀ * A * P).trace - 2 * γ * (Pᵀ * D).trace + α * P.rowL2L1Norm

theorem olsrOS21Obj_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (α : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) (γ : ℝ) :
    olsrOS21Obj A D α P γ =
      γ ^ 2 * (Pᵀ * A * P).trace - 2 * γ * (Pᵀ * D).trace + α * P.rowL2L1Norm := by
  unfold olsrOS21Obj; rfl

/-- The unregularized OCCA objective `tr(Pᵀ D)^2 / tr(Pᵀ A P)` (`eq:opt-OCCA`). -/
noncomputable def occaObj {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin k) ℝ)
    (P : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  (Pᵀ * D).trace ^ 2 / (Pᵀ * A * P).trace

theorem occaObj_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin k) ℝ)
    (P : Matrix (Fin n) (Fin k) ℝ) :
    occaObj A D P = (Pᵀ * D).trace ^ 2 / (Pᵀ * A * P).trace := by
  unfold occaObj; rfl

/-- The `(2,1)`-regularized OCCA objective `f(P) = tr(Pᵀ D)^2 / tr(Pᵀ A P) - α ‖P‖_{2,1}`
(`eq:opt-OCCA+L21`). -/
noncomputable def occa21Obj {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (α : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  (Pᵀ * D).trace ^ 2 / (Pᵀ * A * P).trace - α * P.rowL2L1Norm

theorem occa21Obj_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (α : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) :
    occa21Obj A D α P = (Pᵀ * D).trace ^ 2 / (Pᵀ * A * P).trace - α * P.rowL2L1Norm := by
  unfold occa21Obj; rfl

/-- The `ε₀`-perturbed OCCA21 objective
`f_{ε₀}(P) = tr(Pᵀ D)^2 / tr(Pᵀ A P) - α ∑_{i=1}^n √(tr(Pᵀ e_i e_iᵀ P) + ε₀^2)`
(`eq:opt-OLSR+L21:work-eps`). -/
noncomputable def occa21EpsObj {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  (Pᵀ * D).trace ^ 2 / (Pᵀ * A * P).trace -
    α * ∑ i : Fin n, Real.sqrt ((Pᵀ * rankOneBasis n i * P).trace + ε₀ ^ 2)

theorem occa21EpsObj_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) :
    occa21EpsObj A D α ε₀ P =
      (Pᵀ * D).trace ^ 2 / (Pᵀ * A * P).trace -
        α * ∑ i : Fin n, Real.sqrt ((Pᵀ * rankOneBasis n i * P).trace + ε₀ ^ 2) := by
  unfold occa21EpsObj; rfl

/-- The optimal scaling ratio `h(P) = tr(Pᵀ D) / tr(Pᵀ A P)` (`eq:P2gamma`, `eq:h(P)`). -/
noncomputable def optimalScaling {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (P : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  (Pᵀ * D).trace / (Pᵀ * A * P).trace

theorem optimalScaling_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (P : Matrix (Fin n) (Fin k) ℝ) :
    optimalScaling A D P = (Pᵀ * D).trace / (Pᵀ * A * P).trace := by
  unfold optimalScaling; rfl

/-- The `(n + 2)`-component trace vector
`T(P) = (tr(Pᵀ A P), tr(Pᵀ D), (tr(Pᵀ e_i e_iᵀ P))_{i=1}^n)` (`eq:opt-OLSR+L21:-obj-3`). -/
def traceMapT {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin k) ℝ)
    (P : Matrix (Fin n) (Fin k) ℝ) : ℝ × ℝ × (Fin n → ℝ) :=
  ((Pᵀ * A * P).trace, (Pᵀ * D).trace, fun i : Fin n ↦ (Pᵀ * rankOneBasis n i * P).trace)

theorem traceMapT_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin k) ℝ)
    (P : Matrix (Fin n) (Fin k) ℝ) :
    traceMapT A D P =
      ((Pᵀ * A * P).trace, (Pᵀ * D).trace, fun i : Fin n ↦ (Pᵀ * rankOneBasis n i * P).trace) := by
  unfold traceMapT; rfl

/-- The convex composition function `ϕ(x) = x_2^2 / x_1 - α ∑_{i=1}^n √(x_{i+2})`
(`eq:opt-OLSR+L21:-obj-3`). -/
noncomputable def convexPhi {n : ℕ} (α : ℝ) (x : ℝ × ℝ × (Fin n → ℝ)) : ℝ :=
  x.2.1 ^ 2 / x.1 - α * ∑ i : Fin n, Real.sqrt (x.2.2 i)

theorem convexPhi_def {n : ℕ} (α : ℝ) (x : ℝ × ℝ × (Fin n → ℝ)) :
    convexPhi α x = x.2.1 ^ 2 / x.1 - α * ∑ i : Fin n, Real.sqrt (x.2.2 i) := by
  unfold convexPhi; rfl

/-- The perturbed convex composition function
`ϕ_{ε₀}(x) = x_2^2 / x_1 - α ∑_{i=1}^n √(x_{i+2} + ε₀^2)` (`eq:opt-OLSR+L21:work-eps`). -/
noncomputable def convexPhiEps {n : ℕ} (α ε₀ : ℝ) (x : ℝ × ℝ × (Fin n → ℝ)) : ℝ :=
  x.2.1 ^ 2 / x.1 - α * ∑ i : Fin n, Real.sqrt (x.2.2 i + ε₀ ^ 2)

theorem convexPhiEps_def {n : ℕ} (α ε₀ : ℝ) (x : ℝ × ℝ × (Fin n → ℝ)) :
    convexPhiEps α ε₀ x = x.2.1 ^ 2 / x.1 - α * ∑ i : Fin n, Real.sqrt (x.2.2 i + ε₀ ^ 2) := by
  unfold convexPhiEps; rfl

/-- The Euclidean gradient `ℋ(P) = ∂f(P)/∂P` (`eq:opt-OLSR+L21:scrH`) when `P` has no zero
rows. -/
noncomputable def gradUnperturbed {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (α : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin k) ℝ :=
  (2 * optimalScaling A D P) • (D - optimalScaling A D P • (A * P)) -
    α • ∑ i : Fin n,
      (Real.sqrt (Pᵀ * rankOneBasis n i * P).trace)⁻¹ • (rankOneBasis n i * P)

theorem gradUnperturbed_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (α : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) :
    gradUnperturbed A D α P =
      (2 * optimalScaling A D P) • (D - optimalScaling A D P • (A * P)) -
        α • ∑ i : Fin n,
          (Real.sqrt (Pᵀ * rankOneBasis n i * P).trace)⁻¹ • (rankOneBasis n i * P) := by
  unfold gradUnperturbed; rfl

/-- The symmetric NEPv matrix-valued operator `H(P) ∈ ℝ^{n × n}` (`eq:opt-OLSR+L21:H(P)`). -/
noncomputable def nepvMatrixUnperturbed {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (α : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (2 * optimalScaling A D P) • ((D * Pᵀ + P * Dᵀ) - optimalScaling A D P • A) -
    α • ∑ i : Fin n,
      (Real.sqrt (Pᵀ * rankOneBasis n i * P).trace)⁻¹ • rankOneBasis n i

theorem nepvMatrixUnperturbed_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (α : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) :
    nepvMatrixUnperturbed A D α P =
      (2 * optimalScaling A D P) • ((D * Pᵀ + P * Dᵀ) - optimalScaling A D P • A) -
        α • ∑ i : Fin n,
          (Real.sqrt (Pᵀ * rankOneBasis n i * P).trace)⁻¹ • rankOneBasis n i := by
  unfold nepvMatrixUnperturbed; rfl

/-- The perturbed Euclidean gradient `ℋ_{ε₀}(P) = ∂f_{ε₀}(P)/∂P`
(`eq:opt-OLSR+L21:scrH-eps`). -/
noncomputable def gradPerturbed {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin k) ℝ :=
  (2 * optimalScaling A D P) • (D - optimalScaling A D P • (A * P)) -
    α • ∑ i : Fin n,
      (Real.sqrt ((Pᵀ * rankOneBasis n i * P).trace + ε₀ ^ 2))⁻¹ • (rankOneBasis n i * P)

theorem gradPerturbed_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) :
    gradPerturbed A D α ε₀ P =
      (2 * optimalScaling A D P) • (D - optimalScaling A D P • (A * P)) -
        α • ∑ i : Fin n,
          (Real.sqrt ((Pᵀ * rankOneBasis n i * P).trace + ε₀ ^ 2))⁻¹ • (rankOneBasis n i * P) := by
  unfold gradPerturbed; rfl

/-- The perturbed symmetric NEPv matrix-valued operator `H_{ε₀}(P) ∈ ℝ^{n × n}`
(`eq:opt-OLSR+L21:H(P)-eps`). -/
noncomputable def nepvMatrixPerturbed {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (2 * optimalScaling A D P) • ((D * Pᵀ + P * Dᵀ) - optimalScaling A D P • A) -
    α • ∑ i : Fin n,
      (Real.sqrt ((Pᵀ * rankOneBasis n i * P).trace + ε₀ ^ 2))⁻¹ • rankOneBasis n i

theorem nepvMatrixPerturbed_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) :
    nepvMatrixPerturbed A D α ε₀ P =
      (2 * optimalScaling A D P) • ((D * Pᵀ + P * Dᵀ) - optimalScaling A D P • A) -
        α • ∑ i : Fin n,
          (Real.sqrt ((Pᵀ * rankOneBasis n i * P).trace + ε₀ ^ 2))⁻¹ • rankOneBasis n i := by
  unfold nepvMatrixPerturbed; rfl

/-- First-order KKT optimality condition `ℋ(P) = P Λ` with `Λ = Λᵀ` and `P ∈ 𝕆^{n × k}`
(`eq:opt-OLSR+L21:KKT`). -/
def IsKKTPoint {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin k) ℝ)
    (α : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) ∧
    ∃ Λ : Matrix (Fin k) (Fin k) ℝ, Λ.IsSymm ∧ gradUnperturbed A D α P = P * Λ

theorem isKKTPoint_iff {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {D : Matrix (Fin n) (Fin k) ℝ} {α : ℝ} {P : Matrix (Fin n) (Fin k) ℝ} :
    IsKKTPoint A D α P ↔
      P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) ∧
        ∃ Λ : Matrix (Fin k) (Fin k) ℝ, Λ.IsSymm ∧ gradUnperturbed A D α P = P * Λ := by
  unfold IsKKTPoint; rfl

/-- Unperturbed NEPv condition `H(P) P = P Ω` with `Ω = Ωᵀ` and `P ∈ 𝕆^{n × k}`
(`eq:opt-OLSR+L21:NEPv`). -/
def IsNEPvSolution {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin k) ℝ)
    (α : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) ∧
    ∃ Ω : Matrix (Fin k) (Fin k) ℝ, Ω.IsSymm ∧ nepvMatrixUnperturbed A D α P * P = P * Ω

theorem isNEPvSolution_iff {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {D : Matrix (Fin n) (Fin k) ℝ} {α : ℝ} {P : Matrix (Fin n) (Fin k) ℝ} :
    IsNEPvSolution A D α P ↔
      P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) ∧
        ∃ Ω : Matrix (Fin k) (Fin k) ℝ, Ω.IsSymm ∧ nepvMatrixUnperturbed A D α P * P = P * Ω := by
  unfold IsNEPvSolution; rfl

/-- Perturbed first-order KKT optimality condition `ℋ_{ε₀}(P) = P Λ` with `Λ = Λᵀ` and
`P ∈ 𝕆^{n × k}` (`eq:opt-OLSR+L21:KKT-eps`). -/
def IsKKTPointEps {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin k) ℝ)
    (α ε₀ : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) ∧
    ∃ Λ : Matrix (Fin k) (Fin k) ℝ, Λ.IsSymm ∧ gradPerturbed A D α ε₀ P = P * Λ

theorem isKKTPointEps_iff {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {D : Matrix (Fin n) (Fin k) ℝ} {α ε₀ : ℝ} {P : Matrix (Fin n) (Fin k) ℝ} :
    IsKKTPointEps A D α ε₀ P ↔
      P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) ∧
        ∃ Λ : Matrix (Fin k) (Fin k) ℝ, Λ.IsSymm ∧ gradPerturbed A D α ε₀ P = P * Λ := by
  unfold IsKKTPointEps; rfl

/-- Perturbed NEPv condition `H_{ε₀}(P) P = P Ω` with `Ω = Ωᵀ` and `P ∈ 𝕆^{n × k}`
(`eq:opt-OLSR+L21:NEPv-eps`). -/
def IsNEPvSolutionEps {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin k) ℝ)
    (α ε₀ : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) ∧
    ∃ Ω : Matrix (Fin k) (Fin k) ℝ, Ω.IsSymm ∧ nepvMatrixPerturbed A D α ε₀ P * P = P * Ω

theorem isNEPvSolutionEps_iff {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {D : Matrix (Fin n) (Fin k) ℝ} {α ε₀ : ℝ} {P : Matrix (Fin n) (Fin k) ℝ} :
    IsNEPvSolutionEps A D α ε₀ P ↔
      P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) ∧
        ∃ Ω : Matrix (Fin k) (Fin k) ℝ, Ω.IsSymm ∧
          nepvMatrixPerturbed A D α ε₀ P * P = P * Ω := by
  unfold IsNEPvSolutionEps; rfl

/-- The positive-semidefinite cross-product subset `ℙ = {P ∈ 𝕆^{n × k} : Pᵀ D ⪰ 0}`
(`eq:bbP`). -/
def psdCrossSet {n k : ℕ} (D : Matrix (Fin n) (Fin k) ℝ) : Set (Matrix (Fin n) (Fin k) ℝ) :=
  {P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) | (Pᵀ * D).PosSemidef}

theorem psdCrossSet_def {n k : ℕ} (D : Matrix (Fin n) (Fin k) ℝ) :
    psdCrossSet D = {P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) | (Pᵀ * D).PosSemidef} := by
  unfold psdCrossSet; rfl

@[simp]
theorem mem_psdCrossSet_iff {n k : ℕ} {D : Matrix (Fin n) (Fin k) ℝ}
    {P : Matrix (Fin n) (Fin k) ℝ} :
    P ∈ psdCrossSet D ↔
      P ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) ∧ (Pᵀ * D).PosSemidef := by
  unfold psdCrossSet; rfl

/-- Predicate asserting that every row of `P ∈ ℝ^{n × k}` is nonzero. -/
def HasNoZeroRows {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  ∀ i : Fin n, P.rowL2Norm i ≠ 0

theorem hasNoZeroRows_iff {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ} :
    HasNoZeroRows P ↔ ∀ i : Fin n, P.rowL2Norm i ≠ 0 := by
  unfold HasNoZeroRows; rfl

/-- Predicate asserting that `Q ∈ 𝕆^{k × k}` is an orthogonal polar factor of `C ∈ ℝ^{k × k}`,
so `Qᵀ Q = I_k`, `Qᵀ C ⪰ 0`, and `tr(Qᵀ C) = ‖C‖_{tr}`. -/
def IsOrthogonalPolarFactor {k : ℕ} (C Q : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  Qᵀ * Q = 1 ∧ (Qᵀ * C).PosSemidef ∧ (Qᵀ * C).trace = Matrix.nuclearNorm C

theorem isOrthogonalPolarFactor_iff {k : ℕ} {C Q : Matrix (Fin k) (Fin k) ℝ} :
    IsOrthogonalPolarFactor C Q ↔
      Qᵀ * Q = 1 ∧ (Qᵀ * C).PosSemidef ∧ (Qᵀ * C).trace = Matrix.nuclearNorm C := by
  unfold IsOrthogonalPolarFactor; rfl

/-- The Riemannian gradient `ℛ(P) = stiefelTangentProj P (ℋ_{ε₀}(P))`
`= ℋ_{ε₀}(P) - P (Pᵀ ℋ_{ε₀}(P) + ℋ_{ε₀}(P)ᵀ P)/2` on the Stiefel manifold (`eq:R(P)`). -/
noncomputable def stiefelGradEps {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin k) ℝ :=
  Matrix.stiefelTangentProj P (gradPerturbed A D α ε₀ P)

theorem stiefelGradEps_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) :
    stiefelGradEps A D α ε₀ P =
      Matrix.stiefelTangentProj P (gradPerturbed A D α ε₀ P) := by
  unfold stiefelGradEps; rfl

theorem stiefelGradEps_eq_sub_symm {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) :
    stiefelGradEps A D α ε₀ P =
      let G := gradPerturbed A D α ε₀ P
      G - P * (((1 : ℝ) / 2) • (Pᵀ * G + Gᵀ * P)) := by
  rw [stiefelGradEps_def, Matrix.stiefelTangentProj_eq_sub_symm]

/-- The normalized KKT stopping residual `ε_{KKT}(P)` (`eq:stop-1`) using the canonical
matrix Frobenius norm (`Matrix.Norms.Frobenius`). -/
noncomputable def kktResidualEps {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  ‖stiefelGradEps A D α ε₀ P‖ /
    (2 * optimalScaling A D P * (‖D‖ + optimalScaling A D P * ‖A‖) + (n : ℝ) * α)

theorem kktResidualEps_def {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (α ε₀ : ℝ) (P : Matrix (Fin n) (Fin k) ℝ) :
    kktResidualEps A D α ε₀ P =
      ‖stiefelGradEps A D α ε₀ P‖ /
        (2 * optimalScaling A D P * (‖D‖ + optimalScaling A D P * ‖A‖) + (n : ℝ) * α) := by
  unfold kktResidualEps; rfl

/-- The LOCG subspace-projected objective `f̃_{ε₀}(Z)` for `W ∈ 𝕆^{n × m}` and `Z ∈ 𝕆^{m × k}`
(`eq:LOCGsub-2`). -/
noncomputable def reducedOcca21EpsObj {n m k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (W : Matrix (Fin n) (Fin m) ℝ) (α ε₀ : ℝ)
    (Z : Matrix (Fin m) (Fin k) ℝ) : ℝ :=
  let Atilde := Wᵀ * A * W
  let Dtilde := Wᵀ * D
  (Zᵀ * Dtilde).trace ^ 2 / (Zᵀ * Atilde * Z).trace -
    α * ∑ i : Fin n,
      Real.sqrt ((Zᵀ * (Wᵀ * rankOneBasis n i * W) * Z).trace + ε₀ ^ 2)

theorem reducedOcca21EpsObj_def {n m k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (W : Matrix (Fin n) (Fin m) ℝ) (α ε₀ : ℝ)
    (Z : Matrix (Fin m) (Fin k) ℝ) :
    reducedOcca21EpsObj A D W α ε₀ Z =
      let Atilde := Wᵀ * A * W
      let Dtilde := Wᵀ * D
      (Zᵀ * Dtilde).trace ^ 2 / (Zᵀ * Atilde * Z).trace -
        α * ∑ i : Fin n,
          Real.sqrt ((Zᵀ * (Wᵀ * rankOneBasis n i * W) * Z).trace + ε₀ ^ 2) := by
  unfold reducedOcca21EpsObj; rfl

/-- The LOCG reduced gradient `ℋ̃_{ε₀}(Z)` (`eq:KKT-LOCG-2`). -/
noncomputable def reducedGradEps {n m k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (W : Matrix (Fin n) (Fin m) ℝ) (α ε₀ : ℝ)
    (Z : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  let Atilde := Wᵀ * A * W
  let Dtilde := Wᵀ * D
  let htilde := (Zᵀ * Dtilde).trace / (Zᵀ * Atilde * Z).trace
  (2 * htilde) • (Dtilde - htilde • (Atilde * Z)) -
    α • ∑ i : Fin n,
      (Real.sqrt ((Zᵀ * (Wᵀ * rankOneBasis n i * W) * Z).trace + ε₀ ^ 2))⁻¹ •
        ((Wᵀ * rankOneBasis n i * W) * Z)

theorem reducedGradEps_def {n m k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (W : Matrix (Fin n) (Fin m) ℝ) (α ε₀ : ℝ)
    (Z : Matrix (Fin m) (Fin k) ℝ) :
    reducedGradEps A D W α ε₀ Z =
      let Atilde := Wᵀ * A * W
      let Dtilde := Wᵀ * D
      let htilde := (Zᵀ * Dtilde).trace / (Zᵀ * Atilde * Z).trace
      (2 * htilde) • (Dtilde - htilde • (Atilde * Z)) -
        α • ∑ i : Fin n,
          (Real.sqrt ((Zᵀ * (Wᵀ * rankOneBasis n i * W) * Z).trace + ε₀ ^ 2))⁻¹ •
            ((Wᵀ * rankOneBasis n i * W) * Z) := by
  unfold reducedGradEps; rfl

/-- The LOCG reduced NEPv matrix `H̃_{ε₀}(Z) ∈ ℝ^{m × m}` (`eq:NEPv-LOCG-2`). -/
noncomputable def reducedNepvMatrixEps {n m k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (W : Matrix (Fin n) (Fin m) ℝ) (α ε₀ : ℝ)
    (Z : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  let Atilde := Wᵀ * A * W
  let Dtilde := Wᵀ * D
  let htilde := (Zᵀ * Dtilde).trace / (Zᵀ * Atilde * Z).trace
  (2 * htilde) • ((Dtilde * Zᵀ + Z * Dtildeᵀ) - htilde • Atilde) -
    α • ∑ i : Fin n,
      (Real.sqrt ((Zᵀ * (Wᵀ * rankOneBasis n i * W) * Z).trace + ε₀ ^ 2))⁻¹ •
        (Wᵀ * rankOneBasis n i * W)

theorem reducedNepvMatrixEps_def {n m k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin k) ℝ) (W : Matrix (Fin n) (Fin m) ℝ) (α ε₀ : ℝ)
    (Z : Matrix (Fin m) (Fin k) ℝ) :
    reducedNepvMatrixEps A D W α ε₀ Z =
      let Atilde := Wᵀ * A * W
      let Dtilde := Wᵀ * D
      let htilde := (Zᵀ * Dtilde).trace / (Zᵀ * Atilde * Z).trace
      (2 * htilde) • ((Dtilde * Zᵀ + Z * Dtildeᵀ) - htilde • Atilde) -
        α • ∑ i : Fin n,
          (Real.sqrt ((Zᵀ * (Wᵀ * rankOneBasis n i * W) * Z).trace + ε₀ ^ 2))⁻¹ •
            (Wᵀ * rankOneBasis n i * W) := by
  unfold reducedNepvMatrixEps; rfl

end Papers.arxiv_2502_18633
