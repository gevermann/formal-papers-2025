module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Burman, Elizabeth L. Ogburn, Abhirup
   Datta, "Robust Spatial Confounding Adjustment via Basis Voting", arXiv:2510.22464 (v2),
   https://arxiv.org/abs/2510.22464. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2510_22464.Defs

/-!
# Linear Spatial Data-Generating Process, Candidate Estimators, and Asymptotic Variances

Sampled vector and basis-evaluation matrices, column-space projection matrices, two-stage least
squares projection candidate estimators, residual-on-residual drop-one candidate estimators,
reduced drop-one weight matrices, and population asymptotic variance expressions.

## Main declarations

* `Papers.arxiv_2510_22464.exposureVec`, `Papers.arxiv_2510_22464.confounderVec`,
  `Papers.arxiv_2510_22464.noiseVec`, `Papers.arxiv_2510_22464.outcomeVec`: sampled spatial
  exposure, confounder, error, and linear outcome vectors.
* `Papers.arxiv_2510_22464.basisEvalVec`, `Papers.arxiv_2510_22464.basisEvalMatrix`,
  `Papers.arxiv_2510_22464.colProjMatrix`, `Papers.arxiv_2510_22464.basisProjMatrix`,
  `Papers.arxiv_2510_22464.singleBasisProjMatrix`: evaluated basis vectors/matrices and
  column-space orthogonal projection matrices.
* `Papers.arxiv_2510_22464.projCandidateEst`, `Papers.arxiv_2510_22464.basisProductVar`,
  `Papers.arxiv_2510_22464.basisProductCov`, `Papers.arxiv_2510_22464.projAsympVar`:
  projection-based candidate estimator and its asymptotic variance components.
* `Papers.arxiv_2510_22464.finiteSupportIndicator`,
  `Papers.arxiv_2510_22464.dropOneBasisMatrix`, `Papers.arxiv_2510_22464.dropOneProjMatrix`,
  `Papers.arxiv_2510_22464.dropOneCandidateEst`,
  `Papers.arxiv_2510_22464.dropOneWeightMatrix`, `Papers.arxiv_2510_22464.dropOneLimitMatrix`,
  `Papers.arxiv_2510_22464.tailResidualVar`, `Papers.arxiv_2510_22464.dropOneAsympVar`:
  drop-one candidate estimator, reduced `d × d` weight matrix, and asymptotic variance.
* `Papers.arxiv_2510_22464.dropOneSubspace`, `Papers.arxiv_2510_22464.dropOneUnitSphere`,
  `Papers.arxiv_2510_22464.basisCrossQuadInf`,
  `Papers.arxiv_2510_22464.minBasisCrossQuadForm`: leave-one-out basis spans and the minimum
  fourth-order cross-moment `c_*`.

## Source correspondence

From `arxiv.tex` (`arXiv:2510.22464v2`):
* `\label{eq:dgp}`, `\label{thm:IV-est-prop}`:
  `exposureVec`, `confounderVec`, `noiseVec`, `outcomeVec`, `basisEvalVec`, `basisEvalMatrix`,
  `colProjMatrix`, `basisProjMatrix`, `singleBasisProjMatrix`, `projExposureVec`,
  `projOutcomeVec`, `projCandidateEst`, `basisProductVar`, `basisProductCov`, `projAsympVar`.
* `\label{sec:drop-one-method}`, `\label{lem:A-lim}` (Lemma 7,
  Section S4.3): `finiteSupportIndicator`, `dropOneBasisMatrix`, `dropOneProjMatrix`,
  `dropOneCandidateEst`, `dropOneWeightMatrix`, `dropOneLimitMatrix`, `tailResidualVar`,
  `dropOneAsympVar`.
* `\label{lem:truncated-variance}` (Lemma 6, Section S3), `\label{lem:non-zero-proj}` (Lemma 5,
  Section S3), `\label{thm:asm-var-comparison}` (Theorem 4): `dropOneSubspace`,
  `dropOneUnitSphere`, `basisCrossQuadInf`, `minBasisCrossQuadForm`.

## Formalization notes

None in this module; see `Papers/arxiv_2510_22464/README.md` (`## Formalization Notes`) for
downstream theorem notes.
-/

public section

namespace Papers.arxiv_2510_22464

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ### 1. Sampled Outcome Process and Candidate Estimators -/

section SampleEstimators

variable {α Ω : Type*}

/-- Sampled exposure vector `X_n(ω) = (X(S_0(ω)), ..., X(S_{n-1}(ω)))`. -/
def exposureVec (X : α → ℝ) (S : ℕ → Ω → α) (n : ℕ) (ω : Ω) : Fin n → ℝ :=
  fun i ↦ X (S i ω)

@[simp, grind =]
theorem exposureVec_apply (X : α → ℝ) (S : ℕ → Ω → α) (n : ℕ) (ω : Ω) (i : Fin n) :
    exposureVec X S n ω i = X (S i ω) := by rfl

/-- Sampled unmeasured confounder vector `U_n(ω) = (U(S_0(ω)), ..., U(S_{n-1}(ω)))`. -/
def confounderVec (U : α → ℝ) (S : ℕ → Ω → α) (n : ℕ) (ω : Ω) : Fin n → ℝ :=
  fun i ↦ U (S i ω)

@[simp, grind =]
theorem confounderVec_apply (U : α → ℝ) (S : ℕ → Ω → α) (n : ℕ) (ω : Ω) (i : Fin n) :
    confounderVec U S n ω i = U (S i ω) := by rfl

/-- Sampled noise vector `ε_n(ω) = (ε_0(ω), ..., ε_{n-1}(ω))`. -/
def noiseVec (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin n → ℝ :=
  fun i ↦ ε i ω

@[simp, grind =]
theorem noiseVec_apply (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (i : Fin n) :
    noiseVec ε n ω i = ε i ω := by rfl

/-- Sampled outcome vector `Y_n(ω)_i = β * X(S_i(ω)) + U(S_i(ω)) + ε_i(ω)` under the linear
spatial confounding data-generating process. -/
def outcomeVec (β : ℝ) (X U : α → ℝ) (S : ℕ → Ω → α) (ε : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : Fin n → ℝ :=
  fun i ↦ β * X (S i ω) + U (S i ω) + ε i ω

/-- Unfolding identity for `outcomeVec`. -/
theorem outcomeVec_def (β : ℝ) (X U : α → ℝ) (S : ℕ → Ω → α) (ε : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    outcomeVec β X U S ε n ω = fun (i : Fin n) ↦ β * X (S i ω) + U (S i ω) + ε i ω := by rfl

@[simp, grind =]
theorem outcomeVec_apply (β : ℝ) (X U : α → ℝ) (S : ℕ → Ω → α) (ε : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (i : Fin n) :
    outcomeVec β X U S ε n ω i = β * X (S i ω) + U (S i ω) + ε i ω := by rfl

/-- Evaluated `j`-th basis vector `h_{n,j}(ω) = (h_j(S_0(ω)), ..., h_j(S_{n-1}(ω)))`. -/
def basisEvalVec (h : ℕ → α → ℝ) (S : ℕ → Ω → α) (n j : ℕ) (ω : Ω) : Fin n → ℝ :=
  fun i ↦ h j (S i ω)

@[simp, grind =]
theorem basisEvalVec_apply (h : ℕ → α → ℝ) (S : ℕ → Ω → α) (n j : ℕ) (ω : Ω) (i : Fin n) :
    basisEvalVec h S n j ω i = h j (S i ω) := by rfl

/-- Evaluation matrix `H_{1:k}(ω)` of the first `k` basis functions at `n` sampled coordinates. -/
def basisEvalMatrix (h : ℕ → α → ℝ) (S : ℕ → Ω → α) (n k : ℕ) (ω : Ω) :
    Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i u ↦ h u (S i ω)

@[simp, grind =]
theorem basisEvalMatrix_apply (h : ℕ → α → ℝ) (S : ℕ → Ω → α) (n k : ℕ) (ω : Ω)
    (i : Fin n) (u : Fin k) :
    basisEvalMatrix h S n k ω i u = h u (S i ω) := by rfl

/-- Hat / column-space projection matrix `M (Mᵀ M)⁻¹ Mᵀ` associated with `M : Matrix ι κ ℝ`. -/
noncomputable def colProjMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  M * (Mᵀ * M)⁻¹ * Mᵀ

/-- Unfolding identity for `colProjMatrix`. -/
theorem colProjMatrix_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) : colProjMatrix M = M * (Mᵀ * M)⁻¹ * Mᵀ := by rfl

/-- Projection matrix `P_k(ω) = H_{1:k}(H_{1:k}ᵀ H_{1:k})⁻¹ H_{1:k}ᵀ` onto the first `k`
evaluated basis functions. -/
noncomputable def basisProjMatrix (h : ℕ → α → ℝ) (S : ℕ → Ω → α) (n k : ℕ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℝ :=
  colProjMatrix (basisEvalMatrix h S n k ω)

/-- Unfolding identity for `basisProjMatrix`. -/
theorem basisProjMatrix_def (h : ℕ → α → ℝ) (S : ℕ → Ω → α) (n k : ℕ) (ω : Ω) :
    basisProjMatrix h S n k ω = colProjMatrix (basisEvalMatrix h S n k ω) := by rfl

/-- Single-basis projection matrix `P_{n,j}(ω) = h_{n,j} (h_{n,j}ᵀ h_{n,j})⁻¹ h_{n,j}ᵀ`. -/
noncomputable def singleBasisProjMatrix (h : ℕ → α → ℝ) (S : ℕ → Ω → α) (n j : ℕ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℝ :=
  colProjMatrix (Matrix.of fun (i : Fin n) (_ : Unit) ↦ h j (S i ω))

/-- Unfolding identity for `singleBasisProjMatrix`. -/
theorem singleBasisProjMatrix_def (h : ℕ → α → ℝ) (S : ℕ → Ω → α) (n j : ℕ) (ω : Ω) :
    singleBasisProjMatrix h S n j ω =
      colProjMatrix (Matrix.of fun (i : Fin n) (_ : Unit) ↦ h j (S i ω)) := by rfl

/-- Projected exposure vector `X_{n,d}(ω) = P_d(ω) X_n(ω)` onto the first `d` basis functions. -/
noncomputable def projExposureVec (X : α → ℝ) (h : ℕ → α → ℝ) (S : ℕ → Ω → α)
    (n d : ℕ) (ω : Ω) : Fin n → ℝ :=
  (basisProjMatrix h S n d ω).mulVec (exposureVec X S n ω)

/-- Unfolding identity for `projExposureVec`. -/
theorem projExposureVec_def (X : α → ℝ) (h : ℕ → α → ℝ) (S : ℕ → Ω → α)
    (n d : ℕ) (ω : Ω) :
    projExposureVec X h S n d ω =
      (basisProjMatrix h S n d ω).mulVec (exposureVec X S n ω) := by rfl

/-- Projected outcome vector `Y_{n,d}(ω) = P_d(ω) Y_n(ω)` onto the first `d` basis functions. -/
noncomputable def projOutcomeVec (β : ℝ) (X U : α → ℝ) (h : ℕ → α → ℝ) (S : ℕ → Ω → α)
    (ε : ℕ → Ω → ℝ) (n d : ℕ) (ω : Ω) : Fin n → ℝ :=
  (basisProjMatrix h S n d ω).mulVec (outcomeVec β X U S ε n ω)

/-- Unfolding identity for `projOutcomeVec`. -/
theorem projOutcomeVec_def (β : ℝ) (X U : α → ℝ) (h : ℕ → α → ℝ) (S : ℕ → Ω → α)
    (ε : ℕ → Ω → ℝ) (n d : ℕ) (ω : Ω) :
    projOutcomeVec β X U h S ε n d ω =
      (basisProjMatrix h S n d ω).mulVec (outcomeVec β X U S ε n ω) := by rfl

/-- Projection-based two-stage least squares candidate estimator
`β̂^{PROJ}_{j,n} = ((P_{n,j} X_n)ᵀ (P_{n,j} X_n))⁻¹ (P_{n,j} X_n)ᵀ (P_{n,j} Y_n)`. -/
noncomputable def projCandidateEst (β : ℝ) (X U : α → ℝ) (h : ℕ → α → ℝ) (S : ℕ → Ω → α)
    (ε : ℕ → Ω → ℝ) (j n : ℕ) (ω : Ω) : ℝ :=
  let pX := (singleBasisProjMatrix h S n j ω).mulVec (exposureVec X S n ω)
  let pY := (singleBasisProjMatrix h S n j ω).mulVec (outcomeVec β X U S ε n ω)
  (dotProduct pX pX)⁻¹ * dotProduct pX pY

/-- Unfolding identity for `projCandidateEst`. -/
theorem projCandidateEst_def (β : ℝ) (X U : α → ℝ) (h : ℕ → α → ℝ) (S : ℕ → Ω → α)
    (ε : ℕ → Ω → ℝ) (j n : ℕ) (ω : Ω) :
    projCandidateEst β X U h S ε j n ω =
      let pX := (singleBasisProjMatrix h S n j ω).mulVec (exposureVec X S n ω)
      let pY := (singleBasisProjMatrix h S n j ω).mulVec (outcomeVec β X U S ε n ω)
      (dotProduct pX pX)⁻¹ * dotProduct pX pY := by rfl

/-- Drop-one basis evaluation matrix `H_{-j|1:d}(ω)` retaining all columns `u : Fin d` except
`j`. -/
def dropOneBasisMatrix (h : ℕ → α → ℝ) (S : ℕ → Ω → α) (n d : ℕ) (j : Fin d) (ω : Ω) :
    Matrix (Fin n) {u : Fin d // u ≠ j} ℝ :=
  Matrix.of fun i u ↦ h u.1 (S i ω)

@[simp, grind =]
theorem dropOneBasisMatrix_apply (h : ℕ → α → ℝ) (S : ℕ → Ω → α) (n d : ℕ) (j : Fin d)
    (ω : Ω) (i : Fin n) (u : {u : Fin d // u ≠ j}) :
    dropOneBasisMatrix h S n d j ω i u = h u.1 (S i ω) := by rfl

/-- Drop-one projection matrix `P_{-j,d}(ω) = H_{-j|1:d} (H_{-j|1:d}ᵀ H_{-j|1:d})⁻¹ H_{-j|1:d}ᵀ`. -/
noncomputable def dropOneProjMatrix (h : ℕ → α → ℝ) (S : ℕ → Ω → α) (n d : ℕ) (j : Fin d)
    (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
  colProjMatrix (dropOneBasisMatrix h S n d j ω)

/-- Unfolding identity for `dropOneProjMatrix`. -/
theorem dropOneProjMatrix_def (h : ℕ → α → ℝ) (S : ℕ → Ω → α) (n d : ℕ) (j : Fin d) (ω : Ω) :
    dropOneProjMatrix h S n d j ω = colProjMatrix (dropOneBasisMatrix h S n d j ω) := by rfl

/-- Drop-one residual-on-residual candidate estimator
`β̂_{-j,n} = (X_{n,d}ᵀ (I_n - P_{-j,d}) X_{n,d})⁻¹ (X_{n,d}ᵀ (I_n - P_{-j,d}) Y_{n,d})`. -/
noncomputable def dropOneCandidateEst (β : ℝ) (X U : α → ℝ) (h : ℕ → α → ℝ) (S : ℕ → Ω → α)
    (ε : ℕ → Ω → ℝ) (d : ℕ) (j : Fin d) (n : ℕ) (ω : Ω) : ℝ :=
  let Xnd := projExposureVec X h S n d ω
  let Ynd := projOutcomeVec β X U h S ε n d ω
  let resProj := (1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S n d j ω
  (dotProduct Xnd (resProj.mulVec Xnd))⁻¹ * dotProduct Xnd (resProj.mulVec Ynd)

/-- Unfolding identity for `dropOneCandidateEst`. -/
theorem dropOneCandidateEst_def (β : ℝ) (X U : α → ℝ) (h : ℕ → α → ℝ) (S : ℕ → Ω → α)
    (ε : ℕ → Ω → ℝ) (d : ℕ) (j : Fin d) (n : ℕ) (ω : Ω) :
    dropOneCandidateEst β X U h S ε d j n ω =
      let Xnd := projExposureVec X h S n d ω
      let Ynd := projOutcomeVec β X U h S ε n d ω
      let resProj := (1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S n d j ω
      (dotProduct Xnd (resProj.mulVec Xnd))⁻¹ * dotProduct Xnd (resProj.mulVec Ynd) := by rfl

/-- Reduced `d × d` drop-one weight matrix
`A_{j,d} = M_n⁻¹ (M_n - C_nᵀ D_n⁻¹ C_n) M_n⁻¹` where `M_n = n⁻¹ H_dᵀ H_d`,
`C_n = n⁻¹ H_{-j,d}ᵀ H_d`, and `D_n = n⁻¹ H_{-j,d}ᵀ H_{-j,d}`. -/
noncomputable def dropOneWeightMatrix (h : ℕ → α → ℝ) (S : ℕ → Ω → α) (n d : ℕ) (j : Fin d)
    (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  let Hd := basisEvalMatrix h S n d ω
  let Hmj := dropOneBasisMatrix h S n d j ω
  let Mn : Matrix (Fin d) (Fin d) ℝ := (n : ℝ)⁻¹ • (Hdᵀ * Hd)
  let Cn : Matrix {u : Fin d // u ≠ j} (Fin d) ℝ := (n : ℝ)⁻¹ • (Hmjᵀ * Hd)
  let Dn : Matrix {u : Fin d // u ≠ j} {u : Fin d // u ≠ j} ℝ := (n : ℝ)⁻¹ • (Hmjᵀ * Hmj)
  Mn⁻¹ * (Mn - Cnᵀ * Dn⁻¹ * Cn) * Mn⁻¹

/-- Unfolding identity for `dropOneWeightMatrix`. -/
theorem dropOneWeightMatrix_def (h : ℕ → α → ℝ) (S : ℕ → Ω → α) (n d : ℕ) (j : Fin d)
    (ω : Ω) :
    dropOneWeightMatrix h S n d j ω =
      let Hd := basisEvalMatrix h S n d ω
      let Hmj := dropOneBasisMatrix h S n d j ω
      let Mn : Matrix (Fin d) (Fin d) ℝ := (n : ℝ)⁻¹ • (Hdᵀ * Hd)
      let Cn : Matrix {u : Fin d // u ≠ j} (Fin d) ℝ := (n : ℝ)⁻¹ • (Hmjᵀ * Hd)
      let Dn : Matrix {u : Fin d // u ≠ j} {u : Fin d // u ≠ j} ℝ := (n : ℝ)⁻¹ • (Hmjᵀ * Hmj)
      Mn⁻¹ * (Mn - Cnᵀ * Dn⁻¹ * Cn) * Mn⁻¹ := by rfl

/-- Probability limit `A^{lim}_{j,d} = diag(I(u = j))` of `dropOneWeightMatrix`. -/
def dropOneLimitMatrix (d : ℕ) (j : Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun u : Fin d ↦ if u = j then 1 else 0

/-- Unfolding identity for `dropOneLimitMatrix`. -/
theorem dropOneLimitMatrix_def (d : ℕ) (j : Fin d) :
    dropOneLimitMatrix d j = Matrix.diagonal fun u : Fin d ↦ if u = j then 1 else 0 := by rfl

@[simp, grind =]
theorem dropOneLimitMatrix_apply (d : ℕ) (j u v : Fin d) :
    dropOneLimitMatrix d j u v = if u = v ∧ u = j then 1 else 0 := by
  rw [dropOneLimitMatrix_def, Matrix.diagonal_apply]
  by_cases huv : u = v <;> by_cases huj : u = j <;> simp [huv, huj]

/-- Subspace `V_j = span {h_k : k ∈ Fin d, k ≠ j}` of `α → ℝ` spanned by the first `d` basis
functions excluding `h_j`. -/
def dropOneSubspace (h : ℕ → α → ℝ) (d : ℕ) (j : Fin d) : Submodule ℝ (α → ℝ) :=
  Submodule.span ℝ (Set.range fun u : {u : Fin d // u ≠ j} ↦ h u.1)

/-- Unfolding identity for `dropOneSubspace`. -/
theorem dropOneSubspace_def (h : ℕ → α → ℝ) (d : ℕ) (j : Fin d) :
    dropOneSubspace h d j =
      Submodule.span ℝ (Set.range fun u : {u : Fin d // u ≠ j} ↦ h u.1) := by rfl

end SampleEstimators

/-! ### 2. Population Asymptotic Variances and Cross-Moment Infima -/

section PopulationVariances

variable {α : Type*} [MeasurableSpace α]

/-- Variance `σ²_{g,j} = ∫ (h_j(s) g(s))² dμ(s) - (α_g^(j))²` of `h_j(S) g(S)` under `μ`. -/
noncomputable def basisProductVar (μ : Measure α) (h : ℕ → α → ℝ) (g : α → ℝ) (j : ℕ) : ℝ :=
  (∫ s, (h j s * g s) ^ 2 ∂μ) - (basisCoeff μ h g j) ^ 2

/-- Unfolding identity for `basisProductVar`. -/
theorem basisProductVar_def (μ : Measure α) (h : ℕ → α → ℝ) (g : α → ℝ) (j : ℕ) :
    basisProductVar μ h g j = (∫ s, (h j s * g s) ^ 2 ∂μ) - (basisCoeff μ h g j) ^ 2 := by rfl

/-- Covariance `σ_{U,X,j} = ∫ h_j(s)² X(s) U(s) dμ(s) - α_U^(j) α_X^(j)` between `h_j(S) X(S)`
and `h_j(S) U(S)` under `μ`. -/
noncomputable def basisProductCov (μ : Measure α) (h : ℕ → α → ℝ) (X U : α → ℝ) (j : ℕ) : ℝ :=
  (∫ s, (h j s * X s) * (h j s * U s) ∂μ) - basisCoeff μ h U j * basisCoeff μ h X j

/-- Unfolding identity for `basisProductCov`. -/
theorem basisProductCov_def (μ : Measure α) (h : ℕ → α → ℝ) (X U : α → ℝ) (j : ℕ) :
    basisProductCov μ h X U j =
      (∫ s, (h j s * X s) * (h j s * U s) ∂μ) - basisCoeff μ h U j * basisCoeff μ h X j := by rfl

/-- Asymptotic variance `σ²_{j,d}` of `√n (β̂^{PROJ}_{j,n} - (β + r_{j,d}))`. -/
noncomputable def projAsympVar (μ : Measure α) (h : ℕ → α → ℝ) (X U : α → ℝ) (σ_ε : ℝ)
    (j : ℕ) : ℝ :=
  let αx := basisCoeff μ h X j
  let αu := basisCoeff μ h U j
  (basisProductVar μ h U j + σ_ε ^ 2) / αx ^ 2 +
    αu * ((αu / αx ^ 4) * basisProductVar μ h X j - (2 / αx ^ 3) * basisProductCov μ h X U j)

/-- Unfolding identity for `projAsympVar`. -/
theorem projAsympVar_def (μ : Measure α) (h : ℕ → α → ℝ) (X U : α → ℝ) (σ_ε : ℝ) (j : ℕ) :
    projAsympVar μ h X U σ_ε j =
      (basisProductVar μ h U j + σ_ε ^ 2) / (basisCoeff μ h X j) ^ 2 +
        basisCoeff μ h U j *
          ((basisCoeff μ h U j / (basisCoeff μ h X j) ^ 4) * basisProductVar μ h X j -
            (2 / (basisCoeff μ h X j) ^ 3) * basisProductCov μ h X U j) := by rfl

/-- Indicator `λ_d ∈ {0, 1}` equal to `1` if `U` is `μ`-almost-everywhere supported on the first
`d` basis functions (`U_{> d} =ᵐ[μ] 0`) and `0` otherwise. -/
noncomputable def finiteSupportIndicator (μ : Measure α) (h : ℕ → α → ℝ) (U : α → ℝ)
    (d : ℕ) : ℝ :=
  @ite ℝ (basisTail μ h U d =ᵐ[μ] 0) (Classical.propDecidable _) 1 0

/-- Unfolding identity for `finiteSupportIndicator`. -/
theorem finiteSupportIndicator_def (μ : Measure α) (h : ℕ → α → ℝ) (U : α → ℝ) (d : ℕ) :
    finiteSupportIndicator μ h U d =
      @ite ℝ (basisTail μ h U d =ᵐ[μ] 0) (Classical.propDecidable _) 1 0 := by rfl

/-- `finiteSupportIndicator μ h U d = 1` iff `U_{> d} =ᵐ[μ] 0`. -/
theorem finiteSupportIndicator_eq_one_iff {μ : Measure α} {h : ℕ → α → ℝ} {U : α → ℝ} {d : ℕ} :
    finiteSupportIndicator μ h U d = 1 ↔ basisTail μ h U d =ᵐ[μ] 0 := by
  classical
  simp [finiteSupportIndicator_def]

/-- `finiteSupportIndicator μ h U d = 0` iff `¬ (U_{> d} =ᵐ[μ] 0)`. -/
theorem finiteSupportIndicator_eq_zero_iff {μ : Measure α} {h : ℕ → α → ℝ} {U : α → ℝ} {d : ℕ} :
    finiteSupportIndicator μ h U d = 0 ↔ ¬ (basisTail μ h U d =ᵐ[μ] 0) := by
  classical
  simp [finiteSupportIndicator_def]

/-- Almost-everywhere identity `(1 - λ_d) U_{> d} =ᵐ[μ] U_{> d}` holding in both finite-support
(`λ_d = 1`) and infinite-support (`λ_d = 0`) regimes. -/
theorem one_sub_finiteSupportIndicator_mul_basisTail_ae (μ : Measure α) (h : ℕ → α → ℝ)
    (U : α → ℝ) (d : ℕ) :
    (fun s ↦ (1 - finiteSupportIndicator μ h U d) * basisTail μ h U d s) =ᵐ[μ]
      basisTail μ h U d := by
  classical
  by_cases h0 : basisTail μ h U d =ᵐ[μ] 0
  · filter_upwards [h0] with s hs
    have h1 : finiteSupportIndicator μ h U d = 1 := finiteSupportIndicator_eq_one_iff.mpr h0
    have hs0 : basisTail μ h U d s = 0 := hs
    rw [h1, sub_self, zero_mul, hs0]
  · have h1 : finiteSupportIndicator μ h U d = 0 := finiteSupportIndicator_eq_zero_iff.mpr h0
    exact ae_of_all _ fun s ↦ by simp [h1]

/-- Tail residual second moment `σ²_{U,j,>d} = ∫ (h_j(s) U_{> d}(s))² dμ(s)`. -/
noncomputable def tailResidualVar (μ : Measure α) (h : ℕ → α → ℝ) (U : α → ℝ)
    (d j : ℕ) : ℝ :=
  ∫ s, (h j s * basisTail μ h U d s) ^ 2 ∂μ

/-- Unfolding identity for `tailResidualVar`. -/
theorem tailResidualVar_def (μ : Measure α) (h : ℕ → α → ℝ) (U : α → ℝ) (d j : ℕ) :
    tailResidualVar μ h U d j = ∫ s, (h j s * basisTail μ h U d s) ^ 2 ∂μ := by rfl

/-- Asymptotic variance `((1 - λ_d) σ²_{U,j,>d} + σ²_ε) / (α_X^(j))²` of
`√n (β̂_{-j,n} - β)` for valid directions `j ∈ O_X`. -/
noncomputable def dropOneAsympVar (μ : Measure α) (h : ℕ → α → ℝ) (X U : α → ℝ) (σ_ε : ℝ)
    (d j : ℕ) : ℝ :=
  ((1 - finiteSupportIndicator μ h U d) * tailResidualVar μ h U d j + σ_ε ^ 2) /
    (basisCoeff μ h X j) ^ 2

/-- Unfolding identity for `dropOneAsympVar`. -/
theorem dropOneAsympVar_def (μ : Measure α) (h : ℕ → α → ℝ) (X U : α → ℝ) (σ_ε : ℝ)
    (d j : ℕ) :
    dropOneAsympVar μ h X U σ_ε d j =
      ((1 - finiteSupportIndicator μ h U d) * tailResidualVar μ h U d j + σ_ε ^ 2) /
        (basisCoeff μ h X j) ^ 2 := by rfl

/-- Unit sphere `S_j = {v ∈ V_j | ∫ v² dμ = 1}` in `dropOneSubspace h d j`. -/
def dropOneUnitSphere (μ : Measure α) (h : ℕ → α → ℝ) (d : ℕ) (j : Fin d) : Set (α → ℝ) :=
  {v : α → ℝ | v ∈ dropOneSubspace h d j ∧ ∫ s, (v s) ^ 2 ∂μ = 1}

/-- Unfolding identity for `dropOneUnitSphere`. -/
theorem dropOneUnitSphere_def (μ : Measure α) (h : ℕ → α → ℝ) (d : ℕ) (j : Fin d) :
    dropOneUnitSphere μ h d j =
      {v : α → ℝ | v ∈ dropOneSubspace h d j ∧ ∫ s, (v s) ^ 2 ∂μ = 1} := by rfl

/-- Minimum cross-moment `c_j = inf_{v ∈ S_j} ∫ h_j² v² dμ` at index `j : Fin d`. -/
noncomputable def basisCrossQuadInf (μ : Measure α) (h : ℕ → α → ℝ) (d : ℕ) (j : Fin d) : ℝ :=
  sInf ((fun v : α → ℝ ↦ ∫ s, (h j s) ^ 2 * (v s) ^ 2 ∂μ) '' dropOneUnitSphere μ h d j)

/-- Unfolding identity for `basisCrossQuadInf`. -/
theorem basisCrossQuadInf_def (μ : Measure α) (h : ℕ → α → ℝ) (d : ℕ) (j : Fin d) :
    basisCrossQuadInf μ h d j =
      sInf ((fun v : α → ℝ ↦ ∫ s, (h j s) ^ 2 * (v s) ^ 2 ∂μ) ''
        dropOneUnitSphere μ h d j) := by rfl

/-- Global minimum cross-moment `c_* = min_{j : Fin d} inf_{v ∈ S_j} ∫ h_j² v² dμ`. -/
noncomputable def minBasisCrossQuadForm (μ : Measure α) (h : ℕ → α → ℝ) (d : ℕ) : ℝ :=
  sInf (Set.range (basisCrossQuadInf μ h d))

/-- Unfolding identity for `minBasisCrossQuadForm`. -/
theorem minBasisCrossQuadForm_def (μ : Measure α) (h : ℕ → α → ℝ) (d : ℕ) :
    minBasisCrossQuadForm μ h d = sInf (Set.range (basisCrossQuadInf μ h d)) := by rfl

end PopulationVariances

end Papers.arxiv_2510_22464
