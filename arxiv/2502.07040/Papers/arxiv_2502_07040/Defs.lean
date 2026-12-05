module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nobile, Sébastien Riffaud, "High-order
   BUG dynamical low-rank integrators based on explicit Runge--Kutta methods",
   arXiv:2502.07040 (v7), https://arxiv.org/abs/2502.07040. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankManifold
public import PaperLib.NumericalAnalysis.TimeIntegration.FaaDiBrunoButcher

/-!
# Low-Rank Factorizations and First-Order BUG Integrator

Core rank-`r` factored matrix representations, tangent-space projection identities, the
Koch–Lubich factor evolution bridge, and the first-order forward Euler BUG integrator (Algorithm 1)
for *High-order BUG dynamical low-rank integrators based on explicit Runge--Kutta methods*
(`arXiv:2502.07040v7`).

## Main declarations

- `FactoredState`, `FactoredState.toMatrix`, `truncFactoredState`, `tangentProj`,
  `factoredTangentProj`, `hasDerivAt_kochLubich_factored`.
- `eulerBugKMat`, `eulerBugLMat`, `eulerBugLeftBasis`, `eulerBugRightBasis`,
  `eulerBugGalerkinCoeff`, `eulerBugAugmentedMatrix`, `eulerBugStepFactored`, `eulerBugStep`,
  `eulerBugRollout`.

## Source correspondence

- `main.tex` (`arXiv:2502.07040v7`):
  - Section 1, `\label{eq:tangent-space_projection}`: `FactoredState`,
    `FactoredState.toMatrix`, `tangentProj`, `factoredTangentProj`,
    `tangentProj_toMatrix_eq_of_isUnit`, `hasDerivAt_kochLubich_factored`.
  - Section 2.1, Algorithm 1: `eulerBugLeftBasis`,
    `eulerBugRightBasis`, `eulerBugGalerkinCoeff`, `eulerBugAugmentedMatrix`,
    `eulerBugStepFactored`, `eulerBugStep`, `eulerBugRollout`.
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2502_07040

/-! ### 1. Factored Rank-`r` States, Tangent-Space Projection, and Koch–Lubich ODEs -/

section FactoredStates

/-- SVD-like rank-`r` factored matrix representation `Y = U * S * Vᵀ` with orthonormal column
factors `U : Matrix ι (Fin r) ℝ` and `V : Matrix κ (Fin r) ℝ` and square core
`S : Matrix (Fin r) (Fin r) ℝ`. -/
@[ext]
structure FactoredState (ι κ : Type*) [Fintype ι] [Fintype κ] (r : ℕ) where
  /-- Left orthonormal factor `U ∈ ℝ^{|ι| × r}`. -/
  U : Matrix ι (Fin r) ℝ
  /-- Core coefficient matrix `S ∈ ℝ^{r × r}`. -/
  S : Matrix (Fin r) (Fin r) ℝ
  /-- Right orthonormal factor `V ∈ ℝ^{|κ| × r}`. -/
  V : Matrix κ (Fin r) ℝ
  /-- Orthonormality of the columns of `U`: `Uᵀ * U = 1`. -/
  U_unitary : U.IsUnitaryCols
  /-- Orthonormality of the columns of `V`: `Vᵀ * V = 1`. -/
  V_unitary : V.IsUnitaryCols

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Reconstructed full matrix `Y = U * S * Vᵀ` associated with a factored state `X`. -/
def FactoredState.toMatrix {r : ℕ} (X : FactoredState ι κ r) : Matrix ι κ ℝ :=
  X.U * X.S * X.Vᵀ

lemma FactoredState.toMatrix_def {r : ℕ} (X : FactoredState ι κ r) :
    X.toMatrix = X.U * X.S * X.Vᵀ := by
  rfl

/-- The reconstructed matrix `X.toMatrix` of a rank-`r` factored state has rank at most `r`. -/
theorem FactoredState.rank_toMatrix_le {r : ℕ} (X : FactoredState ι κ r) :
    X.toMatrix.rank ≤ r := by
  rw [FactoredState.toMatrix_def]
  have h1 : (X.U * X.S * X.Vᵀ).rank ≤ (X.U * X.S).rank := Matrix.rank_mul_le_left _ _
  have h2 : (X.U * X.S).rank ≤ X.U.rank := Matrix.rank_mul_le_left _ _
  have h3 : X.U.rank ≤ Fintype.card (Fin r) := X.U.rank_le_card_width
  simpa using h1.trans (h2.trans h3)

/-- Every reconstructed matrix `X.toMatrix` lies in the bounded-rank determinantal variety
`Matrix.lowRankClosure ι κ r`. -/
theorem FactoredState.toMatrix_mem_lowRankClosure {r : ℕ} (X : FactoredState ι κ r) :
    X.toMatrix ∈ Matrix.lowRankClosure ι κ r :=
  Matrix.mem_lowRankClosure_iff.mpr X.rank_toMatrix_le

/-- When the core factor `X.S` is nonsingular (`IsUnit X.S`), `X.toMatrix` lies on the fixed-rank
matrix manifold `Matrix.lowRankManifold ι κ r`. -/
theorem FactoredState.toMatrix_mem_lowRankManifold_of_isUnit {r : ℕ} {X : FactoredState ι κ r}
    (hS : IsUnit X.S) : X.toMatrix ∈ Matrix.lowRankManifold ι κ r :=
  Matrix.mem_lowRankManifold_of_isUnitaryCols_of_isUnit X.U_unitary X.V_unitary hS

/-- Rank-`r` truncated SVD reproduces `X.toMatrix` exactly. -/
@[simp]
theorem FactoredState.truncatedSVD_toMatrix_eq_self [DecidableEq κ] {r : ℕ}
    (X : FactoredState ι κ r) :
    X.toMatrix.truncatedSVD r = X.toMatrix :=
  Matrix.truncatedSVD_of_rank_le X.rank_toMatrix_le

open scoped Matrix.Norms.Frobenius in
/-- Orthonormal invariance of the Frobenius norm: `‖U * S * Vᵀ‖_F = ‖S‖_F`. -/
theorem FactoredState.frobenius_norm_toMatrix_eq {r : ℕ} (X : FactoredState ι κ r) :
    ‖X.toMatrix‖ = ‖X.S‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hUtU : X.Uᵀ * X.U = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isUnitaryCols_iff.mp X.U_unitary
  have hVtV : X.Vᵀ * X.V = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isUnitaryCols_iff.mp X.V_unitary
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  have htrace₁ : ∑ i, ∑ j, X.toMatrix i j * X.toMatrix i j =
      Matrix.trace (X.toMatrixᵀ * X.toMatrix) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  have htrace₂ : ∑ i, ∑ j, X.S i j * X.S i j = Matrix.trace (X.Sᵀ * X.S) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  rw [htrace₁, htrace₂, FactoredState.toMatrix_def]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc Matrix.trace ((X.V * (X.Sᵀ * X.Uᵀ)) * (X.U * X.S * X.Vᵀ))
      = Matrix.trace (X.V * (X.Sᵀ * (X.Uᵀ * X.U) * X.S) * X.Vᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (X.V * (X.Sᵀ * X.S) * X.Vᵀ) := by
          rw [hUtU, Matrix.mul_one]
    _ = Matrix.trace ((X.Sᵀ * X.S) * (X.Vᵀ * X.V)) := by
          rw [Matrix.mul_assoc X.V, Matrix.trace_mul_comm X.V, Matrix.mul_assoc]
    _ = Matrix.trace (X.Sᵀ * X.S) := by rw [hVtV, Matrix.mul_one]

/-- Rank-`r` truncated SVD factorization `⟦A⟧_r = U_r * Σ_r * V_rᵀ` packaged as a
`FactoredState ι κ r` whenever `r ≤ min(|ι|, |κ|)`. -/
noncomputable def truncFactoredState [DecidableEq κ] (A : Matrix ι κ ℝ) {r : ℕ}
    (hr : r ≤ min (Fintype.card ι) (Fintype.card κ)) : FactoredState ι κ r where
  U := A.truncatedSVDLeft hr
  S := A.truncatedSVDDiag r
  V := A.truncatedSVDRight hr
  U_unitary := A.isUnitaryCols_truncatedSVDLeft hr
  V_unitary := A.isUnitaryCols_truncatedSVDRight hr

@[simp]
theorem truncFactoredState_U [DecidableEq κ] (A : Matrix ι κ ℝ) {r : ℕ}
    (hr : r ≤ min (Fintype.card ι) (Fintype.card κ)) :
    (truncFactoredState A hr).U = A.truncatedSVDLeft hr := by
  rfl

@[simp]
theorem truncFactoredState_S [DecidableEq κ] (A : Matrix ι κ ℝ) {r : ℕ}
    (hr : r ≤ min (Fintype.card ι) (Fintype.card κ)) :
    (truncFactoredState A hr).S = A.truncatedSVDDiag r := by
  rfl

@[simp]
theorem truncFactoredState_V [DecidableEq κ] (A : Matrix ι κ ℝ) {r : ℕ}
    (hr : r ≤ min (Fintype.card ι) (Fintype.card κ)) :
    (truncFactoredState A hr).V = A.truncatedSVDRight hr := by
  rfl

/-- Reconstructing `truncFactoredState A hr` yields `A.truncatedSVD r`. -/
@[simp]
theorem toMatrix_truncFactoredState [DecidableEq κ] (A : Matrix ι κ ℝ) {r : ℕ}
    (hr : r ≤ min (Fintype.card ι) (Fintype.card κ)) :
    (truncFactoredState A hr).toMatrix = A.truncatedSVD r := by
  exact A.truncatedSVDLeft_mul_diag_mul_transpose_right hr

/-- Intrinsic orthogonal projection `P_r(Y) Z` onto the tangent space of `ℳ_r` at `Y`. -/
noncomputable def tangentProj [DecidableEq ι] [DecidableEq κ]
    (Y Z : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.lowRankTangentProj Y Z

lemma tangentProj_def [DecidableEq ι] [DecidableEq κ] (Y Z : Matrix ι κ ℝ) :
    tangentProj Y Z = Matrix.lowRankTangentProj Y Z := by
  rfl

/-- Factored tangent-space projection `U Uᵀ Z - U Uᵀ Z V Vᵀ + Z V Vᵀ` at `X = (U, S, V)`. -/
def factoredTangentProj {r : ℕ} (X : FactoredState ι κ r) (Z : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.factorTangentProj X.U X.V Z

lemma factoredTangentProj_def {r : ℕ} (X : FactoredState ι κ r) (Z : Matrix ι κ ℝ) :
    factoredTangentProj X Z = Matrix.factorTangentProj X.U X.V Z := by
  rfl

/-- When `X.S` is nonsingular, the intrinsic tangent-space projection `tangentProj X.toMatrix Z`
agrees with `factoredTangentProj X Z`. -/
theorem tangentProj_toMatrix_eq_of_isUnit [DecidableEq ι] [DecidableEq κ]
    {r : ℕ} {X : FactoredState ι κ r} (hS : IsUnit X.S) (Z : Matrix ι κ ℝ) :
    tangentProj X.toMatrix Z = factoredTangentProj X Z := by
  exact Matrix.lowRankTangentProj_mul_mul_transpose_of_isUnitaryCols_of_isUnit
    X.U_unitary X.V_unitary hS Z

/-- Koch–Lubich dynamical low-rank factor evolution: if a curve
`X : ℝ → FactoredState ι κ r` satisfies the Koch–Lubich differential equations at `t` with
`IsUnit (X t).S`, then `s ↦ (X s).toMatrix` solves the tangent-space projected ODE
`Y'(t) = P_r(Y(t)) F(t, Y(t))`. -/
theorem hasDerivAt_kochLubich_factored [DecidableEq ι] [DecidableEq κ]
    {r : ℕ} (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ)
    {X : ℝ → FactoredState ι κ r} {U' : Matrix ι (Fin r) ℝ} {S' : Matrix (Fin r) (Fin r) ℝ}
    {V' : Matrix κ (Fin r) ℝ} {t : ℝ}
    (hU : HasDerivAt (fun s ↦ (X s).U) U' t)
    (hS : HasDerivAt (fun s ↦ (X s).S) S' t)
    (hV : HasDerivAt (fun s ↦ (X s).V) V' t)
    (hSt : IsUnit (X t).S)
    (hU' : U' = (1 - (X t).U * (X t).Uᵀ) * F t (X t).toMatrix * (X t).V * (X t).S⁻¹)
    (hS' : S' = (X t).Uᵀ * F t (X t).toMatrix * (X t).V)
    (hV' : V' = (1 - (X t).V * (X t).Vᵀ) * (F t (X t).toMatrix)ᵀ * (X t).U * ((X t).S⁻¹)ᵀ) :
    (X t).Uᵀ * U' = 0 ∧ (X t).Vᵀ * V' = 0 ∧
      HasDerivAt (fun s ↦ (X s).toMatrix) (tangentProj (X t).toMatrix (F t (X t).toMatrix)) t := by
  obtain ⟨hgU, hgV, _, hproj⟩ := Matrix.hasDerivAt_kochLubich_mul hU hS hV
    (X t).U_unitary (X t).V_unitary hSt hU' hS' hV'
  exact ⟨hgU, hgV, hproj⟩

end FactoredStates

/-! ### 2. First-Order Forward Euler BUG Integrator (Algorithm 1) -/

section FirstOrderBUG

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Assembled K-step matrix `K = [U_k, F(t_k, Y_k) V_k]`. -/
def eulerBugKMat {r : ℕ} (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k : ℝ)
    (X : FactoredState ι κ r) : Matrix ι (Fin r ⊕ Fin r) ℝ :=
  Matrix.fromCols X.U (F t_k X.toMatrix * X.V)

lemma eulerBugKMat_def {r : ℕ} (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k : ℝ)
    (X : FactoredState ι κ r) :
    eulerBugKMat F t_k X = Matrix.fromCols X.U (F t_k X.toMatrix * X.V) := by rfl

/-- Assembled L-step matrix `L = [V_k, F(t_k, Y_k)ᵀ U_k]`. -/
def eulerBugLMat {r : ℕ} (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k : ℝ)
    (X : FactoredState ι κ r) : Matrix κ (Fin r ⊕ Fin r) ℝ :=
  Matrix.fromCols X.V ((F t_k X.toMatrix)ᵀ * X.U)

lemma eulerBugLMat_def {r : ℕ} (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k : ℝ)
    (X : FactoredState ι κ r) :
    eulerBugLMat F t_k X = Matrix.fromCols X.V ((F t_k X.toMatrix)ᵀ * X.U) := by rfl

/-- Orthonormal augmented left basis `Û_{k+1} = ortho([U_k, F_k V_k])`. -/
noncomputable def eulerBugLeftBasis {r : ℕ} (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k : ℝ)
    (X : FactoredState ι κ r) : Matrix ι (Fin (eulerBugKMat F t_k X).rank) ℝ :=
  (eulerBugKMat F t_k X).orthoCols

/-- Orthonormal augmented right basis `V̂_{k+1} = ortho([V_k, F_kᵀ U_k])`. -/
noncomputable def eulerBugRightBasis {r : ℕ} (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k : ℝ)
    (X : FactoredState ι κ r) : Matrix κ (Fin (eulerBugLMat F t_k X).rank) ℝ :=
  (eulerBugLMat F t_k X).orthoCols

/-- Augmented Galerkin core matrix `Ŝ_{k+1} = Û_{k+1}ᵀ [Y_k + h F_k] V̂_{k+1}`. -/
noncomputable def eulerBugGalerkinCoeff {r : ℕ} (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ)
    (t_k h : ℝ) (X : FactoredState ι κ r) :
    Matrix (Fin (eulerBugKMat F t_k X).rank) (Fin (eulerBugLMat F t_k X).rank) ℝ :=
  (eulerBugLeftBasis F t_k X)ᵀ * (X.toMatrix + h • F t_k X.toMatrix) *
    (eulerBugRightBasis F t_k X)

/-- Untruncated augmented solution `Ŷ_{k+1} = Û_{k+1} Ŝ_{k+1} V̂_{k+1}ᵀ` (Algorithm 1, line 7). -/
noncomputable def eulerBugAugmentedMatrix {r : ℕ} (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ)
    (t_k h : ℝ) (X : FactoredState ι κ r) : Matrix ι κ ℝ :=
  eulerBugLeftBasis F t_k X * eulerBugGalerkinCoeff F t_k h X * (eulerBugRightBasis F t_k X)ᵀ

/-- Projector form of `eulerBugAugmentedMatrix`:
`Ŷ_{k+1} = P_{K} (Y_k + h F(t_k, Y_k)) P_{L}`. -/
theorem eulerBugAugmentedMatrix_eq_rangeProjector {r : ℕ}
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ) (X : FactoredState ι κ r) :
    eulerBugAugmentedMatrix F t_k h X =
      (eulerBugKMat F t_k X).rangeProjector * (X.toMatrix + h • F t_k X.toMatrix) *
        (eulerBugLMat F t_k X).rangeProjector := by
  unfold eulerBugAugmentedMatrix eulerBugGalerkinCoeff eulerBugLeftBasis eulerBugRightBasis
  calc (eulerBugKMat F t_k X).orthoCols *
        ((eulerBugKMat F t_k X).orthoColsᵀ * (X.toMatrix + h • F t_k X.toMatrix) *
          (eulerBugLMat F t_k X).orthoCols) *
        (eulerBugLMat F t_k X).orthoColsᵀ
      = ((eulerBugKMat F t_k X).orthoCols * (eulerBugKMat F t_k X).orthoColsᵀ) *
          (X.toMatrix + h • F t_k X.toMatrix) *
          ((eulerBugLMat F t_k X).orthoCols * (eulerBugLMat F t_k X).orthoColsᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = (eulerBugKMat F t_k X).rangeProjector * (X.toMatrix + h • F t_k X.toMatrix) *
          (eulerBugLMat F t_k X).rangeProjector := by
          rw [Matrix.orthoCols_mul_transpose, Matrix.orthoCols_mul_transpose]

/-- One factored step `(U_{k+1}, S_{k+1}, V_{k+1})` of the first-order forward Euler BUG
integrator (`\label{eq:t_step}`, Algorithm 1). -/
noncomputable def eulerBugStepFactored [DecidableEq κ] {r : ℕ}
    (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ) (X : FactoredState ι κ r) :
    FactoredState ι κ r :=
  truncFactoredState (eulerBugAugmentedMatrix F t_k h X) hr

/-- One matrix step `Y_{k+1} = ⟦Ŷ_{k+1}⟧_r` of the first-order forward Euler BUG integrator
(Algorithm 1). -/
noncomputable def eulerBugStep [DecidableEq κ] {r : ℕ}
    (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ) (X : FactoredState ι κ r) :
    Matrix ι κ ℝ :=
  (eulerBugStepFactored hr F t_k h X).toMatrix

lemma eulerBugStep_eq_truncatedSVD [DecidableEq κ] {r : ℕ}
    (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (t_k h : ℝ) (X : FactoredState ι κ r) :
    eulerBugStep hr F t_k h X = (eulerBugAugmentedMatrix F t_k h X).truncatedSVD r := by
  unfold eulerBugStep eulerBugStepFactored
  exact toMatrix_truncFactoredState _ hr

/-- Multi-step rollout `k ↦ X_k` of the first-order BUG integrator starting from `X₀` at `t₀ = 0`
with fixed step size `h` (Algorithm 1). -/
noncomputable def eulerBugRollout [DecidableEq κ] {r : ℕ}
    (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (h : ℝ) (X₀ : FactoredState ι κ r) :
    ℕ → FactoredState ι κ r
  | 0 => X₀
  | k + 1 => eulerBugStepFactored hr F ((k : ℝ) * h) h (eulerBugRollout hr F h X₀ k)

@[simp]
lemma eulerBugRollout_zero [DecidableEq κ] {r : ℕ}
    (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (h : ℝ) (X₀ : FactoredState ι κ r) :
    eulerBugRollout hr F h X₀ 0 = X₀ := by rfl

lemma eulerBugRollout_succ [DecidableEq κ] {r : ℕ}
    (hr : r ≤ min (Fintype.card ι) (Fintype.card κ))
    (F : ℝ → Matrix ι κ ℝ → Matrix ι κ ℝ) (h : ℝ) (X₀ : FactoredState ι κ r) (k : ℕ) :
    eulerBugRollout hr F h X₀ (k + 1) =
      eulerBugStepFactored hr F ((k : ℝ) * h) h (eulerBugRollout hr F h X₀ k) := by rfl

end FirstOrderBUG

end Papers.arxiv_2502_07040
