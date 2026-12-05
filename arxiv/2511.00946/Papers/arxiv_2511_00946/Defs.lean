module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fenglong Song, Roland Schwan, Yuwen Chen,
   Colin N. Jones, "Parallel KKT Solver in PIQP for Multistage Optimization",
   arXiv:2511.00946 (v1), https://arxiv.org/abs/2511.00946. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MinimalCholesky
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Algebra.Order.Star.Real

/-!
# Multistage Optimization and Permuted Block-Tridiagonal-Arrow KKT Carriers

This module defines the foundational mathematical carriers for the formalization of
*Parallel KKT Solver in PIQP for Multistage Optimization* (`arXiv:2511.00946v1`):

1. **Positive-definite lower-triangular Cholesky API (`cholLower`)**: specializes
   `Matrix.PosSemidef.minimalCholesky` (`PaperLib.Analysis.Matrix.MinimalCholesky`) to real
   positive-definite matrices over arbitrary finite linear orders, providing
   `cholLower_isLowerTriangular`, `cholLower_diag_pos`, `cholLower_mul_transpose`, invertibility
   (`isUnit_cholLower`), triangular inverse properties, uniqueness of positive-diagonal
   lower-triangular Cholesky factors (`cholLower_eq_of_mul_transpose`), and agreement with
   `TauCeti.cholesky` on `Fin n` (`cholLower_eq_tauCeti_cholesky`).
2. **Schur-complement positive definiteness**: proves that for any positive-definite real block
   matrix `fromBlocks A B Bᵀ D`, the Schur complement `D - Bᵀ * A⁻¹ * B` is positive definite
   (`posDef_schurComplement_of_fromBlocks`) and `fromBlocks A B Bᵀ D` is positive definite iff `A`
   and `D - Bᵀ * A⁻¹ * B` are positive definite.
3. **Multistage quadratic program (`MultistageQP`)**: models Section 2's coupled multistage
   problem with horizon $N \in \mathbb{N}$, variable stage dimensions
   $n_i$, global dimension $n_g \in \mathbb{N}$ (supporting both $n_g = 0$ and $n_g > 0$), stage and
   terminal quadratic/linear costs, and coupled equality and inequality constraints.
4. **Block-tridiagonal-arrow KKT structure & thread-partition permutation (`BlockPartition`,
   `BlockTridiagArrowKKT`)**: represents Section 2–3's symmetric KKT matrix $\Psi$ with stage
   blocks grouped into $p$ segments separated by $p - 1$ coupling
   stages ($k = 2, \dots, p$ in 1-based indexing), constructs the canonical order-equipped
   block-permutation equivalence between temporal stage indices (`OrigBlock`) and
   permuted region indices (`PermBlock`) with its orthogonal permutation matrix $P$,
   and bridges `BlockTridiagArrowKKT.toMatrix` to $\hat{\Psi} = P \Psi Pᵀ$.

## Main declarations

- `Papers.arxiv_2511_00946.cholLower`,
  `Papers.arxiv_2511_00946.cholLower_isLowerTriangular`,
  `Papers.arxiv_2511_00946.cholLower_diag_pos`,
  `Papers.arxiv_2511_00946.cholLower_mul_transpose`,
  `Papers.arxiv_2511_00946.isUnit_cholLower`,
  `Papers.arxiv_2511_00946.cholLower_eq_of_mul_transpose`,
  `Papers.arxiv_2511_00946.posDef_schurComplement_of_fromBlocks`,
  `Papers.arxiv_2511_00946.posDef_fromBlocks_iff`.
- `Papers.arxiv_2511_00946.MultistageQP`,
  `Papers.arxiv_2511_00946.MultistageQP.stageCost`,
  `Papers.arxiv_2511_00946.MultistageQP.terminalCost`,
  `Papers.arxiv_2511_00946.MultistageQP.objective`,
  `Papers.arxiv_2511_00946.MultistageQP.IsFeasible`.
- `Papers.arxiv_2511_00946.PermBlock`, `Papers.arxiv_2511_00946.OrigBlock`,
  `Papers.arxiv_2511_00946.BlockPartition`,
  `Papers.arxiv_2511_00946.BlockPartition.blockEquiv`,
  `Papers.arxiv_2511_00946.BlockPartition.permMatrix`,
  `Papers.arxiv_2511_00946.BlockPartition.permMatrix_mul_transpose`.
- `Papers.arxiv_2511_00946.BlockTridiagArrowKKT`,
  `Papers.arxiv_2511_00946.BlockTridiagArrowKKT.toMatrix`,
  `Papers.arxiv_2511_00946.BlockTridiagArrowKKT.permutedMatrix`,
  `Papers.arxiv_2511_00946.BlockTridiagArrowKKT.permutedMatrix_eq_conj`.

## Source correspondence

- `ifacconf.tex` (`arXiv:2511.00946v1`):
  - Section 2 (`\label{eq:stage_problem}`, lines 110–193): `MultistageQP`, `objective`,
    `IsFeasible`.
  - Section 2 (`\label{eq:kkt_lin_sys}`, lines 236–250): `BlockTridiagArrowKKT`,
    `toMatrix`.
  - Section 3.1 (lines 287–346): `BlockPartition`, `PermBlock`, `permMatrix`, `permutedMatrix`,
    `permutedMatrix_eq_conj`.

## Formalization Notes

None in this foundational definitions module.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2511_00946

/-! ### 1. Positive-Definite Lower-Triangular Cholesky & Schur-Complement API -/

section CholeskyAPI

/-- Canonical lower-triangular Cholesky factor with positive diagonal entries for any real
positive-definite matrix over an arbitrary finite linear order `ι`, reusing
`Matrix.PosSemidef.minimalCholesky`. -/
noncomputable def cholLower {ι : Type*} [Fintype ι] [LinearOrder ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : Matrix ι ι ℝ :=
  hS.posSemidef.minimalCholesky

/-- Definitional unfolding of `cholLower`. -/
theorem cholLower_def {ι : Type*} [Fintype ι] [LinearOrder ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    cholLower hS = hS.posSemidef.minimalCholesky := rfl

/-- `cholLower hS` is lower triangular with strictly positive diagonal entries. -/
theorem cholLower_isPosDiag {ι : Type*} [Fintype ι] [LinearOrder ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : (cholLower hS).IsPosDiagLowerTriangular :=
  Matrix.PosSemidef.minimalCholesky_isPosDiag_of_posDef hS

/-- `cholLower hS` is lower triangular. -/
theorem cholLower_isLowerTriangular {ι : Type*} [Fintype ι] [LinearOrder ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : (cholLower hS).IsLowerTriangular :=
  (cholLower_isPosDiag hS).isLowerTriangular

/-- Every diagonal entry of `cholLower hS` is strictly positive. -/
theorem cholLower_diag_pos {ι : Type*} [Fintype ι] [LinearOrder ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) : 0 < cholLower hS i i :=
  (cholLower_isPosDiag hS).diag_pos i

/-- Every diagonal entry of `cholLower hS` is nonzero. -/
theorem cholLower_diag_ne_zero {ι : Type*} [Fintype ι] [LinearOrder ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (i : ι) : cholLower hS i i ≠ 0 :=
  (cholLower_diag_pos hS i).ne'

/-- Reconstruction identity `(cholLower hS) * (cholLower hS)ᵀ = S`. -/
@[simp]
theorem cholLower_mul_transpose {ι : Type*} [Fintype ι] [LinearOrder ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : cholLower hS * (cholLower hS)ᵀ = S :=
  hS.posSemidef.minimalCholesky_mul_transpose

/-- Reconstruction identity `S = (cholLower hS) * (cholLower hS)ᵀ`. -/
theorem eq_cholLower_mul_transpose {ι : Type*} [Fintype ι] [LinearOrder ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : S = cholLower hS * (cholLower hS)ᵀ :=
  (cholLower_mul_transpose hS).symm

/-- `cholLower hS` has strictly positive determinant. -/
theorem cholLower_det_pos {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : 0 < (cholLower hS).det := by
  rw [Matrix.det_of_isLowerTriangular (cholLower hS) (cholLower_isLowerTriangular hS)]
  exact Finset.prod_pos fun i _ ↦ cholLower_diag_pos hS i

/-- `cholLower hS` is invertible. -/
theorem isUnit_cholLower {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : IsUnit (cholLower hS) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (cholLower_det_pos hS).ne')

/-- `(cholLower hS)ᵀ` is invertible. -/
theorem isUnit_cholLower_transpose {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : IsUnit (cholLower hS)ᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact isUnit_iff_ne_zero.2 (cholLower_det_pos hS).ne'

/-- Left inverse identity `(cholLower hS)⁻¹ * cholLower hS = 1`. -/
@[simp]
theorem cholLower_inv_mul {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : (cholLower hS)⁻¹ * cholLower hS = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (cholLower_det_pos hS).ne')

/-- Right inverse identity `cholLower hS * (cholLower hS)⁻¹ = 1`. -/
@[simp]
theorem cholLower_mul_inv {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : cholLower hS * (cholLower hS)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (cholLower_det_pos hS).ne')

/-- Right-transpose inverse cancellation `X * (cholLower hS)⁻¹ᵀ * (cholLower hS)ᵀ = X`. -/
theorem mul_cholLower_inv_transpose_mul_transpose {m ι : Type*} [Fintype ι] [LinearOrder ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) (X : Matrix m ι ℝ) :
    X * (cholLower hS)⁻¹ᵀ * (cholLower hS)ᵀ = X := by
  rw [Matrix.mul_assoc, ← Matrix.transpose_mul, cholLower_mul_inv hS, Matrix.transpose_one,
    Matrix.mul_one]

/-- Uniqueness of positive-diagonal lower-triangular Cholesky factors: any `L` that is lower
triangular with positive diagonal and satisfies `L * Lᵀ = S` equals `cholLower hS`. -/
theorem cholLower_eq_of_mul_transpose {ι : Type*} [Fintype ι] [LinearOrder ι]
    {S L : Matrix ι ι ℝ} (hS : S.PosDef) (hL : L.IsLowerTriangular)
    (hLpos : ∀ i, 0 < L i i) (hgram : L * Lᵀ = S) : L = cholLower hS :=
  (hS.posSemidef.minimalCholesky_eq_of_isMinimal
    (Matrix.IsPosDiagLowerTriangular.isMinimalLowerTriangular ⟨hL, hLpos⟩) hgram).symm

/-- On `Fin p`, `cholLower` agrees with `TauCeti.cholesky`. -/
theorem cholLower_eq_tauCeti_cholesky {p : ℕ} (A : TauCeti.PosDefMatrix p) :
    cholLower A.2 = (TauCeti.cholesky A).1 :=
  Matrix.PosSemidef.minimalCholesky_eq_tauCeti_cholesky A

/-- For any positive-definite real block matrix `fromBlocks A B Bᵀ D`, the `(1,1)` Schur
complement `D - Bᵀ * A⁻¹ * B` is positive definite. -/
theorem posDef_schurComplement_of_fromBlocks {m n : Type*} [Fintype m] [Finite n]
    [DecidableEq m] {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (hM : (Matrix.fromBlocks A B Bᵀ D).PosDef) : (D - Bᵀ * A⁻¹ * B).PosDef := by
  classical
  have := Fintype.ofFinite n
  have hA : A.PosDef := hM.submatrix Sum.inl_injective
  let _ : Invertible A := hA.isUnit.invertible
  have hPSD : (D - Bᵀ * A⁻¹ * B).PosSemidef := by
    have h1 := Matrix.PosDef.fromBlocks₁₁ B D hA
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h1.mp hM.posSemidef
  rw [hPSD.posDef_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
  have hdetM : (Matrix.fromBlocks A B Bᵀ D).det ≠ 0 := hM.det_pos.ne'
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv] at hdetM
  exact isUnit_iff_ne_zero.2 fun h0 ↦ hdetM (by simp [h0])

/-- Characterization of positive definiteness for real `2 × 2` symmetric block matrices via the
top-left block and its Schur complement. -/
theorem posDef_fromBlocks_iff {m n : Type*} [Fintype m] [Finite n]
    [DecidableEq m] {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ} :
    (Matrix.fromBlocks A B Bᵀ D).PosDef ↔ A.PosDef ∧ (D - Bᵀ * A⁻¹ * B).PosDef := by
  classical
  have := Fintype.ofFinite n
  refine ⟨fun h ↦ ⟨h.submatrix Sum.inl_injective, posDef_schurComplement_of_fromBlocks h⟩, ?_⟩
  rintro ⟨hA, hS⟩
  let _ : Invertible A := hA.isUnit.invertible
  have hPSD : (Matrix.fromBlocks A B Bᵀ D).PosSemidef := by
    have h1 := Matrix.PosDef.fromBlocks₁₁ B D hA
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h1.mpr hS.posSemidef
  rw [hPSD.posDef_iff_isUnit, Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks₁₁,
    Matrix.invOf_eq_nonsing_inv, isUnit_iff_ne_zero]
  exact mul_ne_zero hA.det_pos.ne' hS.det_pos.ne'

/-- Rewrites the Schur complement `D - Bᵀ * A⁻¹ * B` in Cholesky-solve form
`D - (Bᵀ * (cholLower hA)⁻¹ᵀ) * (Bᵀ * (cholLower hA)⁻¹ᵀ)ᵀ`. -/
theorem schurComplement_eq_sub_chol_mul {m n : Type*} [Fintype m] [LinearOrder m]
    [DecidableEq m] {A : Matrix m m ℝ} (B : Matrix m n ℝ) (D : Matrix n n ℝ) (hA : A.PosDef) :
    D - Bᵀ * A⁻¹ * B = D - (Bᵀ * (cholLower hA)⁻¹ᵀ) * (Bᵀ * (cholLower hA)⁻¹ᵀ)ᵀ := by
  have hAinv : (cholLower hA)⁻¹ᵀ * (cholLower hA)⁻¹ = A⁻¹ := by
    have hL : IsUnit (cholLower hA) := isUnit_cholLower hA
    have hLt : IsUnit (cholLower hA)ᵀ := isUnit_cholLower_transpose hA
    let _ : Invertible (cholLower hA) := hL.invertible
    let _ : Invertible (cholLower hA)ᵀ := hLt.invertible
    let _ : Invertible A := hA.isUnit.invertible
    refine (Matrix.inv_eq_right_inv (A := A) (B := (cholLower hA)⁻¹ᵀ * (cholLower hA)⁻¹) ?_).symm
    calc
      A * ((cholLower hA)⁻¹ᵀ * (cholLower hA)⁻¹)
          = (cholLower hA * (cholLower hA)ᵀ) * ((cholLower hA)⁻¹ᵀ * (cholLower hA)⁻¹) := by
            rw [cholLower_mul_transpose hA]
      _ = cholLower hA * (((cholLower hA)ᵀ * (cholLower hA)⁻¹ᵀ) * (cholLower hA)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = cholLower hA * ((1 : Matrix m m ℝ) * (cholLower hA)⁻¹) := by
            rw [← Matrix.transpose_mul, cholLower_inv_mul hA, Matrix.transpose_one]
      _ = 1 := by rw [Matrix.one_mul, cholLower_mul_inv hA]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (cholLower hA)⁻¹ᵀ (cholLower hA)⁻¹ B, hAinv]

end CholeskyAPI

/-! ### 2. Multistage Optimization Problem Carrier -/

section MultistageQP

/-- Coupled multistage quadratic optimization problem (`\label{eq:stage_problem}` in Section 2):
decision variables are stage vectors $x_i \in \mathbb{R}^{n_i}$ for $i = 0, \dots, N$ together with
a global decision vector $g \in \mathbb{R}^{n_g}$ (allowing $n_g = 0$ for problems without global
variables). Equality constraints have dimension $p_i$ and inequality constraints have dimension
$m_i$ at each stage $i \in \{0, \dots, N\}$. -/
structure MultistageQP (N : ℕ) where
  /-- Stage primal dimension $n_i$ at stage $i \in \{0, \dots, N\}$. -/
  stageDim : Fin (N + 1) → ℕ
  /-- Global primal dimension $n_g \in \mathbb{N}$. -/
  globalDim : ℕ
  /-- Equality constraint dimension $p_i$ at stage $i \in \{0, \dots, N\}$. -/
  eqDim : Fin (N + 1) → ℕ
  /-- Inequality constraint dimension $m_i$ at stage $i \in \{0, \dots, N\}$. -/
  ineqDim : Fin (N + 1) → ℕ
  /-- Stage quadratic Hessian blocks $\bar{Q}_i \in \mathbb{S}_+^{n_i}$. -/
  Q : ∀ i : Fin (N + 1), Matrix (Fin (stageDim i)) (Fin (stageDim i)) ℝ
  /-- Proof that each $\bar{Q}_i$ is positive semidefinite. -/
  Q_posSemidef : ∀ i : Fin (N + 1), (Q i).PosSemidef
  /-- Adjacent-stage cost coupling $\bar{S}_i \in \mathbb{R}^{n_{i+1} \times n_i}$ ($i < N$). -/
  S : ∀ i : Fin N, Matrix (Fin (stageDim i.succ)) (Fin (stageDim i.castSucc)) ℝ
  /-- Stage-to-global cost coupling $\bar{T}_i \in \mathbb{R}^{n_g \times n_i}$ ($i \le N$). -/
  T : ∀ i : Fin (N + 1), Matrix (Fin globalDim) (Fin (stageDim i)) ℝ
  /-- Global Hessian block $\bar{Q}_g \in \mathbb{S}^{n_g}$ (symmetric). -/
  Qg : Matrix (Fin globalDim) (Fin globalDim) ℝ
  /-- Symmetry of $\bar{Q}_g$. -/
  Qg_symm : Qg.IsSymm
  /-- Linear stage cost vectors $\bar{c}_i \in \mathbb{R}^{n_i}$. -/
  c : ∀ i : Fin (N + 1), Fin (stageDim i) → ℝ
  /-- Linear global cost vector $\bar{c}_g \in \mathbb{R}^{n_g}$. -/
  cg : Fin globalDim → ℝ
  /-- Stage equality matrices $\bar{A}_i \in \mathbb{R}^{p_i \times n_i}$. -/
  A : ∀ i : Fin (N + 1), Matrix (Fin (eqDim i)) (Fin (stageDim i)) ℝ
  /-- Next-stage equality matrices $\bar{B}_i \in \mathbb{R}^{p_i \times n_{i+1}}$ ($i < N$). -/
  B : ∀ i : Fin N, Matrix (Fin (eqDim i.castSucc)) (Fin (stageDim i.succ)) ℝ
  /-- Global equality matrices $\bar{E}_i \in \mathbb{R}^{p_i \times n_g}$. -/
  E : ∀ i : Fin (N + 1), Matrix (Fin (eqDim i)) (Fin globalDim) ℝ
  /-- Stage equality RHS vectors $\bar{b}_i \in \mathbb{R}^{p_i}$. -/
  b : ∀ i : Fin (N + 1), Fin (eqDim i) → ℝ
  /-- Stage inequality matrices $\bar{C}_i \in \mathbb{R}^{m_i \times n_i}$ ($i < N$). -/
  C : ∀ i : Fin N, Matrix (Fin (ineqDim i.castSucc)) (Fin (stageDim i.castSucc)) ℝ
  /-- Next-stage inequality matrices $\bar{D}_i \in \mathbb{R}^{m_i \times n_{i+1}}$ ($i < N$). -/
  D : ∀ i : Fin N, Matrix (Fin (ineqDim i.castSucc)) (Fin (stageDim i.succ)) ℝ
  /-- Terminal inequality matrix $\bar{D}_N \in \mathbb{R}^{m_N \times n_N}$. -/
  DN : Matrix (Fin (ineqDim (Fin.last N))) (Fin (stageDim (Fin.last N))) ℝ
  /-- Global inequality matrices $\bar{F}_i \in \mathbb{R}^{m_i \times n_g}$. -/
  F : ∀ i : Fin (N + 1), Matrix (Fin (ineqDim i)) (Fin globalDim) ℝ
  /-- Inequality RHS bounds $\bar{h}_i \in \mathbb{R}^{m_i}$. -/
  h : ∀ i : Fin (N + 1), Fin (ineqDim i) → ℝ

namespace MultistageQP

variable {N : ℕ} (P : MultistageQP N)

/-- Coupled stage cost $\ell_i(x_i, x_{i+1}, g)$ for $0 \le i < N$. -/
noncomputable def stageCost (i : Fin N) (xi : Fin (P.stageDim i.castSucc) → ℝ)
    (xip1 : Fin (P.stageDim i.succ) → ℝ) (g : Fin P.globalDim → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (dotProduct xi (P.Q i.castSucc *ᵥ xi)) +
    dotProduct xip1 (P.S i *ᵥ xi) +
    dotProduct g (P.T i.castSucc *ᵥ xi) +
    dotProduct (P.c i.castSucc) xi

/-- Definitional unfolding of `MultistageQP.stageCost`. -/
theorem stageCost_def (i : Fin N) (xi : Fin (P.stageDim i.castSucc) → ℝ)
    (xip1 : Fin (P.stageDim i.succ) → ℝ) (g : Fin P.globalDim → ℝ) :
    P.stageCost i xi xip1 g =
      (1 / 2 : ℝ) * (dotProduct xi (P.Q i.castSucc *ᵥ xi)) +
        dotProduct xip1 (P.S i *ᵥ xi) +
        dotProduct g (P.T i.castSucc *ᵥ xi) +
        dotProduct (P.c i.castSucc) xi := rfl

/-- Terminal cost $\ell_N(x_N, g)$ at stage $N$. -/
noncomputable def terminalCost (xN : Fin (P.stageDim (Fin.last N)) → ℝ)
    (g : Fin P.globalDim → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (dotProduct xN (P.Q (Fin.last N) *ᵥ xN)) +
    dotProduct g (P.T (Fin.last N) *ᵥ xN) +
    (1 / 2 : ℝ) * (dotProduct g (P.Qg *ᵥ g)) +
    dotProduct (P.c (Fin.last N)) xN +
    dotProduct P.cg g

/-- Definitional unfolding of `MultistageQP.terminalCost`. -/
theorem terminalCost_def (xN : Fin (P.stageDim (Fin.last N)) → ℝ)
    (g : Fin P.globalDim → ℝ) :
    P.terminalCost xN g =
      (1 / 2 : ℝ) * (dotProduct xN (P.Q (Fin.last N) *ᵥ xN)) +
        dotProduct g (P.T (Fin.last N) *ᵥ xN) +
        (1 / 2 : ℝ) * (dotProduct g (P.Qg *ᵥ g)) +
        dotProduct (P.c (Fin.last N)) xN +
        dotProduct P.cg g := rfl

/-- Total objective $\sum_{i=0}^{N-1} \ell_i(x_i, x_{i+1}, g) + \ell_N(x_N, g)$ of the
multistage QP `\eqref{eq:stage_problem}`. -/
noncomputable def objective (x : ∀ i : Fin (N + 1), Fin (P.stageDim i) → ℝ)
    (g : Fin P.globalDim → ℝ) : ℝ :=
  (∑ i : Fin N, P.stageCost i (x i.castSucc) (x i.succ) g) +
    P.terminalCost (x (Fin.last N)) g

/-- Definitional unfolding of `MultistageQP.objective`. -/
theorem objective_def (x : ∀ i : Fin (N + 1), Fin (P.stageDim i) → ℝ)
    (g : Fin P.globalDim → ℝ) :
    P.objective x g =
      (∑ i : Fin N, P.stageCost i (x i.castSucc) (x i.succ) g) +
        P.terminalCost (x (Fin.last N)) g := rfl

/-- Feasibility of $(x, g)$ for all equality and inequality constraints in
`\eqref{eq:stage_problem}`. -/
def IsFeasible (x : ∀ i : Fin (N + 1), Fin (P.stageDim i) → ℝ)
    (g : Fin P.globalDim → ℝ) : Prop :=
  (∀ i : Fin N,
    P.A i.castSucc *ᵥ x i.castSucc + P.B i *ᵥ x i.succ + P.E i.castSucc *ᵥ g =
      P.b i.castSucc) ∧
  (∀ i : Fin N, ∀ r : Fin (P.ineqDim i.castSucc),
    (P.C i *ᵥ x i.castSucc + P.D i *ᵥ x i.succ + P.F i.castSucc *ᵥ g) r ≤
      P.h i.castSucc r) ∧
  (P.A (Fin.last N) *ᵥ x (Fin.last N) + P.E (Fin.last N) *ᵥ g = P.b (Fin.last N)) ∧
  (∀ r : Fin (P.ineqDim (Fin.last N)),
    (P.DN *ᵥ x (Fin.last N) + P.F (Fin.last N) *ᵥ g) r ≤ P.h (Fin.last N) r)

/-- Definitional characterization of `MultistageQP.IsFeasible`. -/
theorem isFeasible_iff (x : ∀ i : Fin (N + 1), Fin (P.stageDim i) → ℝ)
    (g : Fin P.globalDim → ℝ) :
    P.IsFeasible x g ↔
      (∀ i : Fin N,
        P.A i.castSucc *ᵥ x i.castSucc + P.B i *ᵥ x i.succ + P.E i.castSucc *ᵥ g =
          P.b i.castSucc) ∧
      (∀ i : Fin N, ∀ r : Fin (P.ineqDim i.castSucc),
        (P.C i *ᵥ x i.castSucc + P.D i *ᵥ x i.succ + P.F i.castSucc *ᵥ g) r ≤
          P.h i.castSucc r) ∧
      (P.A (Fin.last N) *ᵥ x (Fin.last N) + P.E (Fin.last N) *ᵥ g = P.b (Fin.last N)) ∧
      (∀ r : Fin (P.ineqDim (Fin.last N)),
        (P.DN *ᵥ x (Fin.last N) + P.F (Fin.last N) *ᵥ g) r ≤ P.h (Fin.last N) r) :=
  Iff.rfl

/-- Every quadratic stage cost matches the symmetric block quadratic form
$\frac{1}{2} [x_i^\top, x_{i+1}^\top, g^\top] M_i [x_i; x_{i+1}; g] + \bar{c}_i^\top x_i$. -/
theorem stageCost_eq_block_quadratic (i : Fin N) (xi : Fin (P.stageDim i.castSucc) → ℝ)
    (xip1 : Fin (P.stageDim i.succ) → ℝ) (g : Fin P.globalDim → ℝ) :
    P.stageCost i xi xip1 g =
      (1 / 2 : ℝ) * (dotProduct xi (P.Q i.castSucc *ᵥ xi)) +
        (1 / 2 : ℝ) * (dotProduct xi ((P.S i)ᵀ *ᵥ xip1) + dotProduct xip1 (P.S i *ᵥ xi)) +
        (1 / 2 : ℝ) *
          (dotProduct xi ((P.T i.castSucc)ᵀ *ᵥ g) + dotProduct g (P.T i.castSucc *ᵥ xi)) +
        dotProduct (P.c i.castSucc) xi := by
  have hS : dotProduct xi ((P.S i)ᵀ *ᵥ xip1) = dotProduct xip1 (P.S i *ᵥ xi) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hT : dotProduct xi ((P.T i.castSucc)ᵀ *ᵥ g) = dotProduct g (P.T i.castSucc *ᵥ xi) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [stageCost_def, hS, hT]
  ring

end MultistageQP

end MultistageQP

/-! ### 3. Block-Partition Index Types, Linear Ordering, and Permutation $P$ -/

section PartitionAndPermutation

/-- Block-level index type for the permuted KKT matrix $\hat{\Psi}$:
- `.seg k i` is stage `i` inside parallel segment `k` ($1$-based $1 \le k \le p, 1 \le i \le N_k$);
- `.sep s` is coupling separator stage $s$ (corresponding to $A_{s+2}$, $1$-based $2 \le k \le p$);
- `.glob` is the global-variable block $g$. -/
inductive PermBlock (p : ℕ) (segLen : Fin p → ℕ) : Type
  | seg : (k : Fin p) → Fin (segLen k) → PermBlock p segLen
  | sep : Fin (p - 1) → PermBlock p segLen
  | glob : PermBlock p segLen
  deriving DecidableEq

namespace PermBlock

variable {p : ℕ} {segLen : Fin p → ℕ}

/-- Lexicographical `(region, major, minor)` key putting segments in `(k, i)` order first,
separators in `s` order second, and `.glob` last. -/
def toKey : PermBlock p segLen → ℕ ×ₗ ℕ ×ₗ ℕ
  | .seg k i => toLex (0, toLex (k.val, i.val))
  | .sep s => toLex (1, toLex (s.val, 0))
  | .glob => toLex (2, toLex (0, 0))

theorem toKey_injective : Function.Injective (toKey (p := p) (segLen := segLen)) := by
  intro a b h
  cases a with
  | seg k₁ i₁ =>
    cases b with
    | seg k₂ i₂ =>
      simp only [toKey, toLex_inj, Prod.mk.injEq, true_and] at h
      obtain ⟨hk, hi⟩ := h
      have hkf : k₁ = k₂ := Fin.ext hk
      subst hkf
      exact congrArg (PermBlock.seg k₁) (Fin.ext hi)
    | sep _ => simp [toKey] at h
    | glob => simp [toKey] at h
  | sep s₁ =>
    cases b with
    | seg _ _ => simp [toKey] at h
    | sep s₂ =>
      simp only [toKey, toLex_inj, Prod.mk.injEq, and_true] at h
      exact congrArg PermBlock.sep (Fin.ext h.2)
    | glob => simp [toKey] at h
  | glob =>
    cases b with
    | seg _ _ => simp [toKey] at h
    | sep _ => simp [toKey] at h
    | glob => rfl

instance instFintype : Fintype (PermBlock p segLen) :=
  Fintype.ofEquiv (((k : Fin p) × Fin (segLen k)) ⊕ (Fin (p - 1) ⊕ Unit))
    { toFun := fun
        | Sum.inl ⟨k, i⟩ => .seg k i
        | Sum.inr (Sum.inl s) => .sep s
        | Sum.inr (Sum.inr ()) => .glob
      invFun := fun
        | .seg k i => Sum.inl ⟨k, i⟩
        | .sep s => Sum.inr (Sum.inl s)
        | .glob => Sum.inr (Sum.inr ())
      left_inv := by rintro (⟨k, i⟩ | s | ⟨⟩) <;> rfl
      right_inv := by rintro (⟨k, i⟩ | s | ⟨⟩) <;> rfl }

instance instLinearOrder : LinearOrder (PermBlock p segLen) :=
  LinearOrder.lift' toKey toKey_injective

@[simp]
theorem lt_seg_seg_iff (k₁ k₂ : Fin p) (i₁ : Fin (segLen k₁)) (i₂ : Fin (segLen k₂)) :
    (PermBlock.seg k₁ i₁ : PermBlock p segLen) < PermBlock.seg k₂ i₂ ↔
      k₁.val < k₂.val ∨ (k₁ = k₂ ∧ i₁.val < i₂.val) := by
  change toKey (PermBlock.seg k₁ i₁) < toKey (PermBlock.seg k₂ i₂) ↔ _
  simp only [toKey, Prod.Lex.lt_iff]
  constructor
  · rintro (h0 | ⟨_, h2⟩)
    · exact absurd h0 (Nat.lt_irrefl 0)
    · rcases h2 with hk | ⟨hk, hi⟩
      · exact Or.inl hk
      · exact Or.inr ⟨Fin.ext hk, hi⟩
  · rintro (hk | ⟨rfl, hi⟩)
    · exact Or.inr ⟨rfl, Or.inl hk⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨rfl, hi⟩⟩

@[simp]
theorem lt_seg_sep (k : Fin p) (i : Fin (segLen k)) (s : Fin (p - 1)) :
    (PermBlock.seg k i : PermBlock p segLen) < PermBlock.sep s := by
  change toKey (PermBlock.seg k i) < toKey (PermBlock.sep s)
  simp [toKey, Prod.Lex.lt_iff]

@[simp]
theorem lt_seg_glob (k : Fin p) (i : Fin (segLen k)) :
    (PermBlock.seg k i : PermBlock p segLen) < PermBlock.glob := by
  change toKey (PermBlock.seg k i) < toKey PermBlock.glob
  simp [toKey, Prod.Lex.lt_iff]

@[simp]
theorem lt_sep_sep_iff (s₁ s₂ : Fin (p - 1)) :
    (PermBlock.sep s₁ : PermBlock p segLen) < PermBlock.sep s₂ ↔ s₁ < s₂ := by
  change toKey (PermBlock.sep s₁) < toKey (PermBlock.sep s₂) ↔ _
  simp only [toKey, Prod.Lex.lt_iff]
  constructor
  · rintro (h0 | ⟨_, h2⟩)
    · exact absurd h0 (Nat.lt_irrefl 1)
    · rcases h2 with hs | ⟨_, h0⟩
      · exact hs
      · exact absurd h0 (Nat.lt_irrefl 0)
  · intro hs
    exact Or.inr ⟨rfl, Or.inl hs⟩

@[simp]
theorem lt_sep_glob (s : Fin (p - 1)) :
    (PermBlock.sep s : PermBlock p segLen) < PermBlock.glob := by
  change toKey (PermBlock.sep s) < toKey PermBlock.glob
  simp [toKey, Prod.Lex.lt_iff]

end PermBlock

/-- Block-level index type for the unpermuted KKT matrix $\Psi$, using the natural temporal stage
order (`0, ..., N`) followed by the global variable block `.glob`. -/
inductive OrigBlock (horizon : ℕ) : Type
  | stage : Fin (horizon + 1) → OrigBlock horizon
  | glob : OrigBlock horizon
  deriving DecidableEq

namespace OrigBlock

/-- Lexicographical `(isGlob, stage)` key for `OrigBlock`. -/
def toKey {horizon : ℕ} : OrigBlock horizon → ℕ ×ₗ ℕ
  | .stage i => toLex (0, i.val)
  | .glob => toLex (1, 0)

theorem toKey_injective {horizon : ℕ} :
    Function.Injective (toKey (horizon := horizon)) := by
  intro a b h
  cases a with
  | stage i₁ =>
    cases b with
    | stage i₂ =>
      simp only [toKey, toLex_inj, Prod.mk.injEq, true_and] at h
      exact congrArg OrigBlock.stage (Fin.ext h)
    | glob => simp [toKey] at h
  | glob =>
    cases b with
    | stage _ => simp [toKey] at h
    | glob => rfl

instance instFintype {horizon : ℕ} : Fintype (OrigBlock horizon) :=
  Fintype.ofEquiv (Fin (horizon + 1) ⊕ Unit)
    { toFun := fun | Sum.inl i => .stage i | Sum.inr () => .glob
      invFun := fun | .stage i => Sum.inl i | .glob => Sum.inr ()
      left_inv := by rintro (i | ⟨⟩) <;> rfl
      right_inv := by rintro (i | ⟨⟩) <;> rfl }

instance instLinearOrder {horizon : ℕ} : LinearOrder (OrigBlock horizon) :=
  LinearOrder.lift' toKey toKey_injective

@[simp]
theorem lt_stage_stage_iff {horizon : ℕ} (i j : Fin (horizon + 1)) :
    OrigBlock.stage i < OrigBlock.stage j ↔ i < j := by
  change toKey (OrigBlock.stage i) < toKey (OrigBlock.stage j) ↔ _
  simp only [toKey, Prod.Lex.lt_iff]
  constructor
  · rintro (h0 | ⟨_, h2⟩)
    · exact absurd h0 (Nat.lt_irrefl 0)
    · exact h2
  · intro hij
    exact Or.inr ⟨rfl, hij⟩

@[simp]
theorem lt_stage_glob {horizon : ℕ} (i : Fin (horizon + 1)) :
    OrigBlock.stage i < OrigBlock.glob := by
  change toKey (OrigBlock.stage i) < toKey OrigBlock.glob
  simp [toKey, Prod.Lex.lt_iff]

end OrigBlock

/-- Thread-partition configuration for splitting `N + 1` stages into `p ≥ 1` non-empty parallel
segments `segLen 0, ..., segLen (p - 1)` interleaved by `p - 1` separator stages, so that
`∑ k, segLen k + (p - 1) = N + 1` (matching Eq. `(13)` in `ifacconf.tex` line 777 when `N` is
total stages minus 1 or 1-based stage count with `p - 1` separators). -/
structure BlockPartition where
  /-- Number of parallel threads / segments $p \ge 1$. -/
  threads : ℕ
  /-- Positivity of $p$. -/
  threads_pos : 0 < threads
  /-- Number of stages $N_k \ge 1$ in segment $k$. -/
  segLen : Fin threads → ℕ
  /-- Every segment contains at least one stage ($N_k \ge 1$). -/
  segLen_pos : ∀ k : Fin threads, 0 < segLen k
  /-- Dimension $n_{i,k}$ of each segment stage. -/
  segDim : ∀ k : Fin threads, Fin (segLen k) → ℕ
  /-- Dimension of each separator stage ($k = 2, \dots, p$ in 1-based indexing). -/
  sepDim : Fin (threads - 1) → ℕ
  /-- Global variable dimension $n_g \in \mathbb{N}$ ($0$ when no global variable is present). -/
  globalDim : ℕ

namespace BlockPartition

variable (part : BlockPartition)

/-- 0-based horizon index $N$ such that there are $N + 1 = (\sum_k N_k) + (p - 1)$ stages. -/
def horizon : ℕ := (∑ k : Fin part.threads, part.segLen k) + (part.threads - 1) - 1

/-- Definitional unfolding of `BlockPartition.horizon`. -/
theorem horizon_def :
    part.horizon = (∑ k : Fin part.threads, part.segLen k) + (part.threads - 1) - 1 := rfl

/-- Total number of stages equals `part.horizon + 1`. -/
theorem sum_segLen_add_sep :
    (∑ k : Fin part.threads, part.segLen k) + (part.threads - 1) = part.horizon + 1 := by
  have h0 : (⟨0, part.threads_pos⟩ : Fin part.threads) ∈ Finset.univ := Finset.mem_univ _
  have hle : part.segLen ⟨0, part.threads_pos⟩ ≤ ∑ k : Fin part.threads, part.segLen k :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0
  have hpos : 0 < (∑ k : Fin part.threads, part.segLen k) + (part.threads - 1) :=
    Nat.add_pos_left (lt_of_lt_of_le (part.segLen_pos ⟨0, part.threads_pos⟩) hle) _
  rw [horizon_def]
  omega

/-- Prefix sum of segment-plus-separator offsets before segment `k`:
`offset k = ∑_{j < k} (segLen j + 1)`. -/
def segOffset (k : Fin part.threads) : ℕ :=
  ∑ j : Fin part.threads, if j < k then part.segLen j + 1 else 0

/-- Definitional unfolding of `BlockPartition.segOffset`. -/
theorem segOffset_def (k : Fin part.threads) :
    part.segOffset k = ∑ j : Fin part.threads, if j < k then part.segLen j + 1 else 0 := rfl

@[simp]
theorem segOffset_zero : part.segOffset ⟨0, part.threads_pos⟩ = 0 := by
  simp [segOffset_def, Fin.lt_def]

theorem segOffset_succ (s : Fin (part.threads - 1)) :
    part.segOffset ⟨s.val + 1, by omega⟩ =
      part.segOffset ⟨s.val, by omega⟩ + part.segLen ⟨s.val, by omega⟩ + 1 := by
  let ks : Fin part.threads := ⟨s.val, by omega⟩
  let ksp1 : Fin part.threads := ⟨s.val + 1, by omega⟩
  have hs1 : ks < ksp1 := by simp [ks, ksp1, Fin.lt_def]
  change (∑ j : Fin part.threads, if j < ksp1 then part.segLen j + 1 else 0) =
    (∑ j : Fin part.threads, if j < ks then part.segLen j + 1 else 0) + part.segLen ks + 1
  have hsplit : ∀ j : Fin part.threads,
      (if j < ksp1 then part.segLen j + 1 else 0) =
        (if j < ks then part.segLen j + 1 else 0) +
          if j = ks then part.segLen ks + 1 else 0 := by
    intro j
    rcases lt_trichotomy j.val s.val with h | h | h
    · have hj1 : j < ksp1 := by simp [ksp1, Fin.lt_def]; omega
      have hj2 : j < ks := by simp [ks, Fin.lt_def]; omega
      have hj3 : j ≠ ks := by intro he; rw [he] at h; omega
      simp [hj1, hj2, hj3]
    · have hj : j = ks := Fin.ext h
      subst hj
      simp [hs1]
    · have hj1 : ¬ j < ksp1 := by simp [ksp1, Fin.lt_def]; omega
      have hj2 : ¬ j < ks := by simp [ks, Fin.lt_def]; omega
      have hj3 : j ≠ ks := by intro he; rw [he] at h; omega
      simp [hj1, hj2, hj3]
  calc
    ∑ j : Fin part.threads, (if j < ksp1 then part.segLen j + 1 else 0)
        = ∑ j : Fin part.threads, ((if j < ks then part.segLen j + 1 else 0) +
            if j = ks then part.segLen ks + 1 else 0) :=
          Finset.sum_congr rfl fun j _ ↦ hsplit j
    _ = (∑ j : Fin part.threads, if j < ks then part.segLen j + 1 else 0) +
          (∑ j : Fin part.threads, if j = ks then part.segLen ks + 1 else 0) :=
          Finset.sum_add_distrib
    _ = (∑ j : Fin part.threads, if j < ks then part.segLen j + 1 else 0) + part.segLen ks + 1 := by
          simp [Nat.add_assoc]

theorem segOffset_add_segLen_le (k : Fin part.threads) :
    part.segOffset k + part.segLen k +
        (∑ j : Fin part.threads, if k < j then part.segLen j + 1 else 0) =
      part.horizon + 1 := by
  have hsplit :
      (∑ j : Fin part.threads, (part.segLen j + 1)) =
        part.segOffset k + (part.segLen k + 1) +
          (∑ j : Fin part.threads, if k < j then part.segLen j + 1 else 0) := by
    have hfun : ∀ j : Fin part.threads,
        part.segLen j + 1 =
          (if j < k then part.segLen j + 1 else 0) +
          (if j = k then part.segLen j + 1 else 0) +
          (if k < j then part.segLen j + 1 else 0) := by
      intro j
      rcases lt_trichotomy j.val k.val with h | h | h
      · have h1 : j < k := h
        have h2 : j ≠ k := ne_of_lt h
        have h3 : ¬ k < j := by omega
        simp [h1, h2, h3]
      · have hj : j = k := Fin.ext h
        subst hj
        simp
      · have h1 : ¬ j < k := by omega
        have h2 : j ≠ k := ne_of_gt h
        have h3 : k < j := h
        simp [h1, h2, h3]
    simp only [segOffset_def]
    calc
      ∑ j : Fin part.threads, (part.segLen j + 1)
          = ∑ j : Fin part.threads,
              ((if j < k then part.segLen j + 1 else 0) +
                (if j = k then part.segLen j + 1 else 0) +
                (if k < j then part.segLen j + 1 else 0)) :=
            Finset.sum_congr rfl fun j _ ↦ hfun j
      _ = (∑ j : Fin part.threads, if j < k then part.segLen j + 1 else 0) +
            (∑ j : Fin part.threads, if j = k then part.segLen j + 1 else 0) +
            (∑ j : Fin part.threads, if k < j then part.segLen j + 1 else 0) := by
            simp [Finset.sum_add_distrib]
      _ = (∑ j : Fin part.threads, if j < k then part.segLen j + 1 else 0) +
            (part.segLen k + 1) +
            (∑ j : Fin part.threads, if k < j then part.segLen j + 1 else 0) := by
            simp
  have htot : ∑ j : Fin part.threads, (part.segLen j + 1) =
      (∑ j : Fin part.threads, part.segLen j) + part.threads := by
    simp [Finset.sum_add_distrib]
  have hp : 1 ≤ part.threads := part.threads_pos
  have := part.sum_segLen_add_sep
  omega

/-- Natural-number position in temporal order of a permuted block index `b : PermBlock`. -/
def toOrigStageVal : PermBlock part.threads part.segLen → ℕ
  | .seg k i => part.segOffset k + i.val
  | .sep s => part.segOffset ⟨s.val, by omega⟩ + part.segLen ⟨s.val, by omega⟩
  | .glob => part.horizon + 1

theorem toOrigStageVal_lt_of_seg (k : Fin part.threads) (i : Fin (part.segLen k)) :
    part.segOffset k + i.val < part.horizon + 1 := by
  have h := part.segOffset_add_segLen_le k
  omega

theorem toOrigStageVal_lt_of_sep (s : Fin (part.threads - 1)) :
    part.segOffset ⟨s.val, by omega⟩ + part.segLen ⟨s.val, by omega⟩ < part.horizon + 1 := by
  let k : Fin part.threads := ⟨s.val, by omega⟩
  let kl : Fin part.threads := ⟨part.threads - 1, Nat.sub_lt part.threads_pos Nat.one_pos⟩
  have hkl : k < kl := Nat.lt_of_lt_of_le s.isLt (Nat.le_refl _)
  have h1 : part.segLen kl + 1 ≤
      ∑ j : Fin part.threads, if k < j then part.segLen j + 1 else 0 := by
    simpa [hkl] using Finset.single_le_sum
      (f := fun j : Fin part.threads ↦ if k < j then part.segLen j + 1 else 0)
      (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ kl)
  have h := part.segOffset_add_segLen_le k
  have hpos := part.segLen_pos kl
  change part.segOffset k + part.segLen k < part.horizon + 1
  omega

/-- Temporal block index corresponding to a permuted block index. -/
def permToOrigBlock : PermBlock part.threads part.segLen → OrigBlock part.horizon
  | .seg k i => .stage ⟨part.segOffset k + i.val, part.toOrigStageVal_lt_of_seg k i⟩
  | .sep s => .stage ⟨part.segOffset ⟨s.val, by omega⟩ + part.segLen ⟨s.val, by omega⟩,
      part.toOrigStageVal_lt_of_sep s⟩
  | .glob => .glob

/-- Map from temporal stage index `t : Fin (part.horizon + 1)` to its segment/separator block. -/
noncomputable def stageToPermAux (k : Fin part.threads) (t : ℕ)
    (ht : part.segOffset k ≤ t) : PermBlock part.threads part.segLen :=
  if h1 : t < part.segOffset k + part.segLen k then
    .seg k ⟨t - part.segOffset k, by omega⟩
  else if h2 : t = part.segOffset k + part.segLen k then
    if hk : k.val < part.threads - 1 then
      .sep ⟨k.val, hk⟩
    else
      .seg k ⟨0, part.segLen_pos k⟩
  else
    if hk1 : k.val + 1 < part.threads then
      stageToPermAux ⟨k.val + 1, hk1⟩ t (by
        have hsucc := part.segOffset_succ ⟨k.val, by omega⟩
        have hkeq : (⟨k.val, by omega⟩ : Fin part.threads) = k := Fin.ext rfl
        rw [hkeq] at hsucc
        change part.segOffset ⟨k.val + 1, hk1⟩ ≤ t
        rw [hsucc]
        omega)
    else
      .seg k ⟨0, part.segLen_pos k⟩
termination_by part.threads - 1 - k.val

theorem toOrigStageVal_stageToPermAux (k : Fin part.threads) (t : ℕ)
    (ht : part.segOffset k ≤ t) (htb : t < part.horizon + 1) :
    part.toOrigStageVal (part.stageToPermAux k t ht) = t := by
  unfold stageToPermAux
  split_ifs with h1 h2 hk hk1
  · simp [toOrigStageVal]; omega
  · simp [toOrigStageVal]; omega
  · exfalso
    have hnot : ∀ j : Fin part.threads, ¬ k < j := fun j hkj ↦ by
      have hkj' : k.val < j.val := hkj
      omega
    have hzero : (∑ j : Fin part.threads, if k < j then part.segLen j + 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hkj ↦ False.elim (hnot j hkj)
    have hsum := part.segOffset_add_segLen_le k
    rw [hzero, add_zero] at hsum
    omega
  · exact toOrigStageVal_stageToPermAux ⟨k.val + 1, hk1⟩ t _ htb
  · exfalso
    have hnot : ∀ j : Fin part.threads, ¬ k < j := fun j hkj ↦ by
      have hkj' : k.val < j.val := hkj
      omega
    have hzero : (∑ j : Fin part.threads, if k < j then part.segLen j + 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hkj ↦ False.elim (hnot j hkj)
    have hsum := part.segOffset_add_segLen_le k
    rw [hzero, add_zero] at hsum
    omega
termination_by part.threads - 1 - k.val

/-- Inverse block map from temporal `OrigBlock` to permuted `PermBlock`. -/
noncomputable def origToPermBlock : OrigBlock part.horizon → PermBlock part.threads part.segLen
  | .stage t => part.stageToPermAux ⟨0, part.threads_pos⟩ t.val (by simp)
  | .glob => .glob

private theorem segOffset_le_of_lt {k₁ k₂ : Fin part.threads} (hk : k₁ < k₂) :
    part.segOffset k₁ + part.segLen k₁ + 1 ≤ part.segOffset k₂ := by
  have hk1 : k₁.val + 1 ≤ k₂.val := hk
  have hs : ∀ s : ℕ, (hs_lt : s < part.threads) → k₁.val + 1 ≤ s →
      part.segOffset k₁ + part.segLen k₁ + 1 ≤ part.segOffset ⟨s, hs_lt⟩ := by
    intro s hs_lt hks
    induction s with
    | zero => omega
    | succ s ih =>
      have hs_lt2 : s < part.threads - 1 := by omega
      let sFin : Fin part.threads := ⟨s, by omega⟩
      have hsucc := part.segOffset_succ ⟨s, hs_lt2⟩
      change part.segOffset ⟨s + 1, hs_lt⟩ =
        part.segOffset sFin + part.segLen sFin + 1 at hsucc
      rcases eq_or_lt_of_le hks with heq | hlt
      · have hs_eq : sFin = k₁ := Fin.ext (by dsimp [sFin]; omega)
        rw [hsucc, hs_eq]
      · have ihr := ih (by omega) (by omega)
        rw [hsucc]
        change part.segOffset k₁ + part.segLen k₁ + 1 ≤ part.segOffset sFin at ihr
        omega
  exact hs k₂.val k₂.isLt hk1

theorem toOrigStageVal_injective :
    Function.Injective (toOrigStageVal part) := by
  intro a b hab
  cases a with
  | seg k₁ i₁ =>
    cases b with
    | seg k₂ i₂ =>
      simp only [toOrigStageVal] at hab
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exfalso; have := part.segOffset_le_of_lt hlt; omega
      · congr 1; exact Fin.ext (by omega)
      · exfalso; have := part.segOffset_le_of_lt hgt; omega
    | sep s =>
      simp only [toOrigStageVal] at hab
      let ks : Fin part.threads := ⟨s.val, by omega⟩
      rcases lt_trichotomy k₁.val s.val with hlt | heq | hgt
      · exfalso
        have hlt' : k₁ < ks := hlt
        have := part.segOffset_le_of_lt hlt'
        change part.segOffset k₁ + ↑i₁ = part.segOffset ks + part.segLen ks at hab
        omega
      · exfalso
        have hkeq : k₁ = ks := Fin.ext heq
        have h1 := congrArg part.segOffset hkeq
        have h2 := congrArg part.segLen hkeq
        have hilt : i₁.val < part.segLen k₁ := i₁.isLt
        change part.segOffset k₁ + ↑i₁ = part.segOffset ks + part.segLen ks at hab
        omega
      · exfalso
        have hgt' : ks < k₁ := hgt
        have := part.segOffset_le_of_lt hgt'
        change part.segOffset k₁ + ↑i₁ = part.segOffset ks + part.segLen ks at hab
        omega
    | glob =>
      exfalso
      have := part.toOrigStageVal_lt_of_seg k₁ i₁
      simp [toOrigStageVal] at hab
      omega
  | sep s₁ =>
    cases b with
    | seg k₂ i₂ =>
      simp only [toOrigStageVal] at hab
      let ks : Fin part.threads := ⟨s₁.val, by omega⟩
      rcases lt_trichotomy k₂.val s₁.val with hlt | heq | hgt
      · exfalso
        have hlt' : k₂ < ks := hlt
        have := part.segOffset_le_of_lt hlt'
        change part.segOffset ks + part.segLen ks = part.segOffset k₂ + ↑i₂ at hab
        omega
      · exfalso
        have hkeq : k₂ = ks := Fin.ext heq
        have h1 := congrArg part.segOffset hkeq
        have h2 := congrArg part.segLen hkeq
        have hilt : i₂.val < part.segLen k₂ := i₂.isLt
        change part.segOffset ks + part.segLen ks = part.segOffset k₂ + ↑i₂ at hab
        omega
      · exfalso
        have hgt' : ks < k₂ := hgt
        have := part.segOffset_le_of_lt hgt'
        change part.segOffset ks + part.segLen ks = part.segOffset k₂ + ↑i₂ at hab
        omega
    | sep s₂ =>
      simp only [toOrigStageVal] at hab
      rcases lt_trichotomy s₁.val s₂.val with hlt | heq | hgt
      · exfalso
        have hlt' : (⟨s₁.val, by omega⟩ : Fin part.threads) < ⟨s₂.val, by omega⟩ := hlt
        have := part.segOffset_le_of_lt hlt'
        omega
      · exact congrArg PermBlock.sep (Fin.ext heq)
      · exfalso
        have hgt' : (⟨s₂.val, by omega⟩ : Fin part.threads) < ⟨s₁.val, by omega⟩ := hgt
        have := part.segOffset_le_of_lt hgt'
        omega
    | glob =>
      exfalso; have := part.toOrigStageVal_lt_of_sep s₁; simp [toOrigStageVal] at hab; omega
  | glob =>
    cases b with
    | seg k₂ i₂ =>
      exfalso; have := part.toOrigStageVal_lt_of_seg k₂ i₂; simp [toOrigStageVal] at hab; omega
    | sep s₂ =>
      exfalso; have := part.toOrigStageVal_lt_of_sep s₂; simp [toOrigStageVal] at hab; omega
    | glob => rfl

/-- Explicit bijection between temporal blocks `OrigBlock part.horizon` and permuted region blocks
`PermBlock part.threads part.segLen`. -/
noncomputable def blockEquiv :
    PermBlock part.threads part.segLen ≃ OrigBlock part.horizon where
  toFun := part.permToOrigBlock
  invFun := part.origToPermBlock
  left_inv x := by
    apply part.toOrigStageVal_injective
    cases x with
    | seg k i =>
      exact part.toOrigStageVal_stageToPermAux ⟨0, part.threads_pos⟩ (part.segOffset k + i.val)
        (by simp) (part.toOrigStageVal_lt_of_seg k i)
    | sep s =>
      exact part.toOrigStageVal_stageToPermAux ⟨0, part.threads_pos⟩
        (part.segOffset ⟨s.val, by omega⟩ + part.segLen ⟨s.val, by omega⟩)
        (by simp) (part.toOrigStageVal_lt_of_sep s)
    | glob => rfl
  right_inv y := by
    cases y with
    | stage t =>
      have h := part.toOrigStageVal_stageToPermAux ⟨0, part.threads_pos⟩ t.val (by simp) t.isLt
      change part.permToOrigBlock (part.stageToPermAux ⟨0, part.threads_pos⟩ t.val (by simp)) =
        .stage t
      cases hperm : part.stageToPermAux ⟨0, part.threads_pos⟩ t.val (by simp) with
      | seg k i =>
        rw [hperm] at h
        simp only [permToOrigBlock]
        exact congrArg OrigBlock.stage (Fin.ext h)
      | sep s =>
        rw [hperm] at h
        simp only [permToOrigBlock]
        exact congrArg OrigBlock.stage (Fin.ext h)
      | glob =>
        rw [hperm] at h
        simp only [toOrigStageVal] at h
        omega
    | glob => rfl

/-- Dimension of each permuted block index `b : PermBlock`. -/
def permBlockDim : PermBlock part.threads part.segLen → ℕ
  | .seg k i => part.segDim k i
  | .sep s => part.sepDim s
  | .glob => part.globalDim

/-- Dimension of each temporal block index `o : OrigBlock part.horizon`. -/
noncomputable def origBlockDim (o : OrigBlock part.horizon) : ℕ :=
  part.permBlockDim (part.blockEquiv.symm o)

/-- Scalar index type in permuted order: `(b : PermBlock) × Fin (part.permBlockDim b)`. -/
abbrev PermIdx := (b : PermBlock part.threads part.segLen) × Fin (part.permBlockDim b)

/-- Scalar index type in temporal order: `(o : OrigBlock part.horizon) × Fin (part.origBlockDim o)`.
-/
abbrev OrigIdx := (o : OrigBlock part.horizon) × Fin (part.origBlockDim o)

/-- Lexicographical comparison key for `PermIdx`. -/
def permIdxKey (x : part.PermIdx) : (ℕ ×ₗ ℕ ×ₗ ℕ) ×ₗ ℕ :=
  toLex (PermBlock.toKey x.1, x.2.val)

theorem permIdxKey_injective : Function.Injective (part.permIdxKey) := by
  intro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ h
  simp only [permIdxKey, toLex_inj, Prod.mk.injEq] at h
  have hb : b₁ = b₂ := PermBlock.toKey_injective h.1
  subst hb
  exact congrArg (Sigma.mk b₁) (Fin.ext h.2)

instance instLinearOrderPermIdx : LinearOrder part.PermIdx :=
  LinearOrder.lift' part.permIdxKey part.permIdxKey_injective

/-- Lexicographical comparison key for `OrigIdx`. -/
noncomputable def origIdxKey (y : part.OrigIdx) : (ℕ ×ₗ ℕ) ×ₗ ℕ :=
  toLex (OrigBlock.toKey y.1, y.2.val)

theorem origIdxKey_injective : Function.Injective (part.origIdxKey) := by
  intro ⟨o₁, i₁⟩ ⟨o₂, i₂⟩ h
  simp only [origIdxKey, toLex_inj, Prod.mk.injEq] at h
  have ho : o₁ = o₂ := OrigBlock.toKey_injective h.1
  subst ho
  exact congrArg (Sigma.mk o₁) (Fin.ext h.2)

noncomputable instance instLinearOrderOrigIdx : LinearOrder part.OrigIdx :=
  LinearOrder.lift' part.origIdxKey part.origIdxKey_injective

/-- Block-lexicographic order on `PermIdx`: if `x₁.1 < x₂.1`, then `x₁ < x₂`. -/
theorem permIdx_lt_of_fst_lt {x₁ x₂ : part.PermIdx} (h : x₁.1 < x₂.1) : x₁ < x₂ := by
  change part.permIdxKey x₁ < part.permIdxKey x₂
  change PermBlock.toKey x₁.1 < PermBlock.toKey x₂.1 at h
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

/-- Block-lexicographic order on `PermIdx`: equal blocks compare by intra-block index. -/
theorem permIdx_lt_of_fst_eq {x₁ x₂ : part.PermIdx} (h1 : x₁.1 = x₂.1)
    (h2 : x₁.2.val < x₂.2.val) : x₁ < x₂ := by
  change part.permIdxKey x₁ < part.permIdxKey x₂
  rcases x₁ with ⟨b₁, a₁⟩
  rcases x₂ with ⟨b₂, a₂⟩
  dsimp at h1 h2
  subst h1
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, h2⟩)

/-- Monotonicity of projection from `PermIdx` to `PermBlock`. -/
theorem permIdx_fst_le_of_lt {x₁ x₂ : part.PermIdx} (h : x₁ < x₂) : x₁.1 ≤ x₂.1 := by
  change part.permIdxKey x₁ < part.permIdxKey x₂ at h
  change PermBlock.toKey x₁.1 ≤ PermBlock.toKey x₂.1
  rcases Prod.Lex.lt_iff.mp h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq (congrArg PermBlock.toKey (PermBlock.toKey_injective heq))

/-- Intra-block strict inequality from `PermIdx` inequality on equal blocks. -/
theorem permIdx_snd_lt_of_lt_of_fst_eq {x₁ x₂ : part.PermIdx} (h : x₁ < x₂)
    (h1 : x₁.1 = x₂.1) : x₁.2.val < x₂.2.val := by
  change part.permIdxKey x₁ < part.permIdxKey x₂ at h
  rcases x₁ with ⟨b₁, a₁⟩
  rcases x₂ with ⟨b₂, a₂⟩
  dsimp at h1 ⊢
  subst h1
  rcases Prod.Lex.lt_iff.mp h with hlt | ⟨_, ha⟩
  · exact absurd hlt (lt_irrefl _)
  · exact ha

/-- Dimension equality between a permuted block and its corresponding temporal block. -/
theorem origBlockDim_blockEquiv (b : PermBlock part.threads part.segLen) :
    part.origBlockDim (part.blockEquiv b) = part.permBlockDim b := by
  simp [origBlockDim]

/-- Scalar index bijection mapping permuted indices `PermIdx` to temporal indices `OrigIdx`. -/
noncomputable def idxEquiv : part.PermIdx ≃ part.OrigIdx :=
  Equiv.sigmaCongr part.blockEquiv fun b ↦ finCongr (part.origBlockDim_blockEquiv b).symm

/-- Orthogonal permutation matrix $P \in \mathbb{R}^{\text{PermIdx} \times \text{OrigIdx}}$
implementing $\hat{\Psi} = P \Psi Pᵀ$ and $\hat{r} = P r$ (Section 3.1, line 292 & line 554). -/
noncomputable def permMatrix : Matrix part.PermIdx part.OrigIdx ℝ :=
  Matrix.of fun p o ↦ if part.idxEquiv p = o then 1 else 0

/-- Definitional unfolding of `BlockPartition.permMatrix`. -/
theorem permMatrix_def :
    part.permMatrix = Matrix.of fun p o ↦ if part.idxEquiv p = o then 1 else 0 := rfl

@[simp]
theorem permMatrix_apply (p : part.PermIdx) (o : part.OrigIdx) :
    part.permMatrix p o = if part.idxEquiv p = o then 1 else 0 := rfl

/-- Applying $P$ to a temporal vector reorders its entries by `idxEquiv`. -/
theorem permMatrix_mulVec (v : part.OrigIdx → ℝ) (p : part.PermIdx) :
    (part.permMatrix *ᵥ v) p = v (part.idxEquiv p) := by
  simp [Matrix.mulVec, dotProduct]

/-- Applying $Pᵀ$ to a permuted vector restores temporal order. -/
theorem permMatrix_transpose_mulVec (w : part.PermIdx → ℝ) (o : part.OrigIdx) :
    (part.permMatrixᵀ *ᵥ w) o = w (part.idxEquiv.symm o) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, permMatrix_apply, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_eq_single (part.idxEquiv.symm o)]
  · simp
  · intro p _ hp
    have hne : part.idxEquiv p ≠ o := fun h ↦ hp (part.idxEquiv.eq_symm_apply.mpr h)
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Orthogonality $P Pᵀ = I$ of the block permutation matrix. -/
@[simp]
theorem permMatrix_mul_transpose : part.permMatrix * part.permMatrixᵀ = 1 := by
  ext p₁ p₂
  rw [Matrix.mul_apply, Finset.sum_eq_single (part.idxEquiv p₁)]
  · simp [Matrix.one_apply, eq_comm]
  · intro o _ ho
    simp [Ne.symm ho]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Orthogonality $Pᵀ P = I$ of the block permutation matrix. -/
@[simp]
theorem permMatrix_transpose_mul : part.permMatrixᵀ * part.permMatrix = 1 := by
  ext o₁ o₂
  rw [Matrix.mul_apply, Finset.sum_eq_single (part.idxEquiv.symm o₁)]
  · simp [Matrix.one_apply]
  · intro p _ hp
    have hne : part.idxEquiv p ≠ o₁ := fun h ↦ hp (part.idxEquiv.eq_symm_apply.mpr h)
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Conjugation $P M Pᵀ$ equals `M.submatrix idxEquiv idxEquiv`. -/
theorem permMatrix_mul_mul_transpose (M : Matrix part.OrigIdx part.OrigIdx ℝ) :
    part.permMatrix * M * part.permMatrixᵀ = M.submatrix part.idxEquiv part.idxEquiv := by
  ext p₁ p₂
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  rw [Finset.sum_eq_single (part.idxEquiv p₁)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (part.idxEquiv p₂)]
    · simp
    · intro o₂ _ ho₂
      simp [Ne.symm ho₂]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro o₁ _ ho₁
    simp [Ne.symm ho₁]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- The permutation matrix has injective `mulVec`. -/
theorem permMatrix_mulVec_injective : Function.Injective part.permMatrix.mulVec := by
  intro v₁ v₂ h
  ext o
  have hp := congrFun h (part.idxEquiv.symm o)
  simpa [permMatrix_mulVec] using hp

/-- Conjugating a positive-definite temporal matrix by $P$ preserves positive definiteness. -/
theorem posDef_permMatrix_conj {M : Matrix part.OrigIdx part.OrigIdx ℝ} (hM : M.PosDef) :
    (part.permMatrix * M * part.permMatrixᵀ).PosDef := by
  rw [part.permMatrix_mul_mul_transpose M]
  exact hM.submatrix part.idxEquiv.injective

end BlockPartition

end PartitionAndPermutation

/-! ### 4. Structured Block-Tridiagonal-Arrow KKT Matrix Carrier -/

/-- Block-tridiagonal-arrow symmetric KKT matrix $\Psi$ indexed by a thread
partition `part : BlockPartition`:
- Diagonal stage blocks $D_{ik}$ ($1 \le k \le p, 1 \le i \le N_k$);
- Subdiagonal intra-segment coupling blocks $E_{ik}$ ($i < N_k$);
- Separator diagonal blocks $A_k$ ($2 \le k \le p$, `s : Fin (p - 1)` for `k = s + 2`);
- Cross-segment blocks $F_k$ (`sep s` $\leftarrow$ `(k = s, last)`, $1 \le k \le p - 1$)
  and $B_k$ (`sep s` $\leftarrow$ `(k = s + 1, first)`, $2 \le k \le p$);
- Global-variable arrow blocks $G_{ik}$, $Q_k$, and $R$. -/
structure BlockTridiagArrowKKT (part : BlockPartition) where
  /-- Diagonal segment blocks $D_{i,k}$ (symmetric). -/
  D : ∀ k : Fin part.threads, ∀ i : Fin (part.segLen k),
    Matrix (Fin (part.segDim k i)) (Fin (part.segDim k i)) ℝ
  /-- Symmetry of $D_{i,k}$. -/
  D_symm : ∀ k i, (D k i).IsSymm
  /-- Subdiagonal intra-segment coupling blocks $E_{i,k}$ linking stage $i$ to $i+1$. -/
  E : ∀ k : Fin part.threads, ∀ i : Fin (part.segLen k - 1),
    Matrix (Fin (part.segDim k ⟨i.val + 1, by omega⟩)) (Fin (part.segDim k ⟨i.val, by omega⟩)) ℝ
  /-- Separator diagonal blocks $A_k$ ($k = s + 2$ in 1-based indexing), symmetric. -/
  A : ∀ s : Fin (part.threads - 1), Matrix (Fin (part.sepDim s)) (Fin (part.sepDim s)) ℝ
  /-- Symmetry of $A_k$. -/
  A_symm : ∀ s, (A s).IsSymm
  /-- Coupling blocks $F_k$ linking the last stage of segment $k$ to separator $k + 1$. -/
  F : ∀ s : Fin (part.threads - 1),
    Matrix (Fin (part.sepDim s))
      (Fin (part.segDim ⟨s.val, by omega⟩ ⟨part.segLen ⟨s.val, by omega⟩ - 1,
        Nat.sub_lt (part.segLen_pos _) Nat.one_pos⟩)) ℝ
  /-- Coupling blocks $B_k$ linking the first stage of segment $k$ ($k \ge 2$) to separator $k$. -/
  B : ∀ s : Fin (part.threads - 1),
    Matrix (Fin (part.sepDim s))
      (Fin (part.segDim ⟨s.val + 1, by omega⟩ ⟨0, part.segLen_pos _⟩)) ℝ
  /-- Global-arrow coupling blocks $G_{i,k}$ for segment stages. -/
  G : ∀ k : Fin part.threads, ∀ i : Fin (part.segLen k),
    Matrix (Fin part.globalDim) (Fin (part.segDim k i)) ℝ
  /-- Global-arrow coupling blocks $Q_k$ for separator stages. -/
  Q : ∀ s : Fin (part.threads - 1), Matrix (Fin part.globalDim) (Fin (part.sepDim s)) ℝ
  /-- Global diagonal block $R \in \mathbb{S}^{n_g}$ (symmetric). -/
  R : Matrix (Fin part.globalDim) (Fin part.globalDim) ℝ
  /-- Symmetry of $R$. -/
  R_symm : R.IsSymm

namespace BlockTridiagArrowKKT

/-- Raw entrywise subdiagonal lookup of `K.E k j` at natural indices `a, b` for `j + 1 < segLen k`,
returning `0` out of bounds. -/
def rawE {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (k : Fin part.threads) (j a b : ℕ) : ℝ :=
  if hj : j + 1 < part.segLen k then
    if ha : a < part.segDim k ⟨j + 1, hj⟩ then
      if hb : b < part.segDim k ⟨j, Nat.lt_of_succ_lt hj⟩ then
        K.E k ⟨j, Nat.lt_sub_of_add_lt hj⟩ ⟨a, ha⟩ ⟨b, hb⟩
      else 0
    else 0
  else 0

/-- Entrywise lookup of the `(b₁, b₂)` block of $\hat{\Psi}$ at raw natural-number offsets
`(a, b)`. -/
def permutedBlockEntry {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (b₁ b₂ : PermBlock part.threads part.segLen) (a b : ℕ) : ℝ :=
  match b₁, b₂ with
  | .seg k₁ i₁, .seg k₂ i₂ =>
    if k₁ = k₂ then
      if i₁.val = i₂.val then
        if ha : a < part.segDim k₁ i₁ then
          if hb : b < part.segDim k₁ i₁ then K.D k₁ i₁ ⟨a, ha⟩ ⟨b, hb⟩ else 0
        else 0
      else if i₁.val = i₂.val + 1 then rawE K k₁ i₂.val a b
      else if i₂.val = i₁.val + 1 then rawE K k₁ i₁.val b a
      else 0
    else 0
  | .sep s, .seg k i =>
    if k.val = s.val ∧ i.val + 1 = part.segLen k then
      if ha : a < part.sepDim s then
        if hb : b < part.segDim ⟨s.val, by omega⟩ ⟨part.segLen ⟨s.val, by omega⟩ - 1,
            Nat.sub_lt (part.segLen_pos _) Nat.one_pos⟩ then
          K.F s ⟨a, ha⟩ ⟨b, hb⟩
        else 0
      else 0
    else if k.val = s.val + 1 ∧ i.val = 0 then
      if ha : a < part.sepDim s then
        if hb : b < part.segDim ⟨s.val + 1, by omega⟩ ⟨0, part.segLen_pos _⟩ then
          K.B s ⟨a, ha⟩ ⟨b, hb⟩
        else 0
      else 0
    else 0
  | .seg k i, .sep s =>
    if k.val = s.val ∧ i.val + 1 = part.segLen k then
      if ha : a < part.segDim ⟨s.val, by omega⟩ ⟨part.segLen ⟨s.val, by omega⟩ - 1,
          Nat.sub_lt (part.segLen_pos _) Nat.one_pos⟩ then
        if hb : b < part.sepDim s then K.F s ⟨b, hb⟩ ⟨a, ha⟩ else 0
      else 0
    else if k.val = s.val + 1 ∧ i.val = 0 then
      if ha : a < part.segDim ⟨s.val + 1, by omega⟩ ⟨0, part.segLen_pos _⟩ then
        if hb : b < part.sepDim s then K.B s ⟨b, hb⟩ ⟨a, ha⟩ else 0
      else 0
    else 0
  | .sep s₁, .sep s₂ =>
    if s₁ = s₂ then
      if ha : a < part.sepDim s₁ then
        if hb : b < part.sepDim s₁ then K.A s₁ ⟨a, ha⟩ ⟨b, hb⟩ else 0
      else 0
    else 0
  | .glob, .seg k i =>
    if ha : a < part.globalDim then
      if hb : b < part.segDim k i then K.G k i ⟨a, ha⟩ ⟨b, hb⟩ else 0
    else 0
  | .seg k i, .glob =>
    if ha : a < part.segDim k i then
      if hb : b < part.globalDim then K.G k i ⟨b, hb⟩ ⟨a, ha⟩ else 0
    else 0
  | .glob, .sep s =>
    if ha : a < part.globalDim then
      if hb : b < part.sepDim s then K.Q s ⟨a, ha⟩ ⟨b, hb⟩ else 0
    else 0
  | .sep s, .glob =>
    if ha : a < part.sepDim s then
      if hb : b < part.globalDim then K.Q s ⟨b, hb⟩ ⟨a, ha⟩ else 0
    else 0
  | .glob, .glob =>
    if ha : a < part.globalDim then
      if hb : b < part.globalDim then K.R ⟨a, ha⟩ ⟨b, hb⟩ else 0
    else 0

/-- Block-by-block matrix of the permuted KKT matrix $\hat{\Psi}$ on
`b₁ b₂ : PermBlock part.threads part.segLen`. -/
def permutedBlock {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (b₁ b₂ : PermBlock part.threads part.segLen) :
    Matrix (Fin (part.permBlockDim b₁)) (Fin (part.permBlockDim b₂)) ℝ :=
  Matrix.of fun r c ↦ K.permutedBlockEntry b₁ b₂ r.val c.val

/-- The permuted KKT matrix
$\hat{\Psi} : \mathrm{Matrix}\ \mathrm{PermIdx}\ \mathrm{PermIdx}\ \mathbb{R}$. -/
def permutedMatrix {part : BlockPartition} (K : BlockTridiagArrowKKT part) :
    Matrix part.PermIdx part.PermIdx ℝ :=
  Matrix.of fun p₁ p₂ ↦ K.permutedBlock p₁.1 p₂.1 p₁.2 p₂.2

/-- Definitional unfolding of `BlockTridiagArrowKKT.permutedMatrix`. -/
theorem permutedMatrix_def {part : BlockPartition} (K : BlockTridiagArrowKKT part) :
    K.permutedMatrix = Matrix.of fun p₁ p₂ ↦ K.permutedBlock p₁.1 p₂.1 p₁.2 p₂.2 := rfl

@[simp]
theorem permutedMatrix_apply {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (p₁ p₂ : part.PermIdx) :
    K.permutedMatrix p₁ p₂ = K.permutedBlock p₁.1 p₂.1 p₁.2 p₂.2 := rfl

/-- The unpermuted KKT matrix
$\Psi : \mathrm{Matrix}\ \mathrm{OrigIdx}\ \mathrm{OrigIdx}\ \mathbb{R}$
obtained by conjugating $\hat{\Psi}$ back along `idxEquiv.symm`. -/
noncomputable def toMatrix {part : BlockPartition} (K : BlockTridiagArrowKKT part) :
    Matrix part.OrigIdx part.OrigIdx ℝ :=
  K.permutedMatrix.submatrix part.idxEquiv.symm part.idxEquiv.symm

/-- Definitional unfolding of `BlockTridiagArrowKKT.toMatrix`. -/
theorem toMatrix_def {part : BlockPartition} (K : BlockTridiagArrowKKT part) :
    K.toMatrix = K.permutedMatrix.submatrix part.idxEquiv.symm part.idxEquiv.symm := rfl

@[simp]
theorem toMatrix_apply {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (o₁ o₂ : part.OrigIdx) :
    K.toMatrix o₁ o₂ = K.permutedMatrix (part.idxEquiv.symm o₁) (part.idxEquiv.symm o₂) := rfl

/-- Exact conjugation relation $\hat{\Psi} = P \Psi Pᵀ$ (`ifacconf.tex` line 292 & line 554). -/
@[simp]
theorem permutedMatrix_eq_conj {part : BlockPartition} (K : BlockTridiagArrowKKT part) :
    K.permutedMatrix = part.permMatrix * K.toMatrix * part.permMatrixᵀ := by
  rw [part.permMatrix_mul_mul_transpose K.toMatrix, toMatrix_def, Matrix.submatrix_submatrix]
  ext p₁ p₂
  simp

/-- Equivalence $\Psi = Pᵀ \hat{\Psi} P$. -/
theorem toMatrix_eq_conj {part : BlockPartition} (K : BlockTridiagArrowKKT part) :
    K.toMatrix = part.permMatrixᵀ * K.permutedMatrix * part.permMatrix := by
  rw [K.permutedMatrix_eq_conj, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    part.permMatrix_transpose_mul, Matrix.one_mul, Matrix.mul_assoc,
    part.permMatrix_transpose_mul, Matrix.mul_one]

/-- Symmetry of raw block lookup `permutedBlockEntry`. -/
theorem permutedBlockEntry_symm {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (b₁ b₂ : PermBlock part.threads part.segLen) (a b : ℕ) :
    K.permutedBlockEntry b₁ b₂ a b = K.permutedBlockEntry b₂ b₁ b a := by
  cases b₁ <;> cases b₂
  case seg.seg k₁ i₁ k₂ i₂ =>
    by_cases hk : k₁ = k₂
    · subst hk
      rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
      · simp only [permutedBlockEntry, ↓reduceIte]
        split_ifs <;> first | rfl | omega
      · have hfe : i₁ = i₂ := Fin.ext heq
        subst hfe
        simp only [permutedBlockEntry, ↓reduceIte]
        by_cases ha : a < part.segDim k₁ i₁ <;> by_cases hb : b < part.segDim k₁ i₁ <;>
          simp only [ha, hb, ↓reduceDIte]
        exact (congrFun (congrFun (K.D_symm k₁ i₁).eq ⟨a, ha⟩) ⟨b, hb⟩).symm
      · simp only [permutedBlockEntry, ↓reduceIte]
        split_ifs <;> first | rfl | omega
    · have hk' : k₂ ≠ k₁ := Ne.symm hk
      simp [permutedBlockEntry, hk, hk']
  case seg.sep k i s =>
    simp only [permutedBlockEntry]
    split_ifs <;> rfl
  case sep.seg s k i =>
    simp only [permutedBlockEntry]
    split_ifs <;> rfl
  case sep.sep s₁ s₂ =>
    by_cases hs : s₁ = s₂
    · subst hs
      simp only [permutedBlockEntry, ↓reduceIte]
      by_cases ha : a < part.sepDim s₁ <;> by_cases hb : b < part.sepDim s₁ <;>
        simp only [ha, hb, ↓reduceDIte]
      exact (congrFun (congrFun (K.A_symm s₁).eq ⟨a, ha⟩) ⟨b, hb⟩).symm
    · have hs' : s₂ ≠ s₁ := Ne.symm hs
      simp [permutedBlockEntry, hs, hs']
  case glob.seg k i =>
    simp only [permutedBlockEntry]
    by_cases ha : a < part.globalDim <;> by_cases hb : b < part.segDim k i <;> simp [ha, hb]
  case seg.glob k i =>
    simp only [permutedBlockEntry]
    by_cases ha : a < part.segDim k i <;> by_cases hb : b < part.globalDim <;> simp [ha, hb]
  case glob.sep s =>
    simp only [permutedBlockEntry]
    by_cases ha : a < part.globalDim <;> by_cases hb : b < part.sepDim s <;> simp [ha, hb]
  case sep.glob s =>
    simp only [permutedBlockEntry]
    by_cases ha : a < part.sepDim s <;> by_cases hb : b < part.globalDim <;> simp [ha, hb]
  case glob.glob =>
    simp only [permutedBlockEntry]
    by_cases ha : a < part.globalDim <;> by_cases hb : b < part.globalDim <;>
      simp only [ha, hb, ↓reduceDIte]
    exact (congrFun (congrFun K.R_symm.eq ⟨a, ha⟩) ⟨b, hb⟩).symm

/-- Symmetry of every permuted block `(K.permutedBlock b₁ b₂)ᵀ = K.permutedBlock b₂ b₁`. -/
theorem permutedBlock_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (b₁ b₂ : PermBlock part.threads part.segLen) :
    (K.permutedBlock b₁ b₂)ᵀ = K.permutedBlock b₂ b₁ := by
  ext r c
  exact K.permutedBlockEntry_symm b₁ b₂ c.val r.val

/-- $\hat{\Psi}$ is symmetric. -/
theorem permutedMatrix_isSymm {part : BlockPartition} (K : BlockTridiagArrowKKT part) :
    K.permutedMatrix.IsSymm := by
  ext p₁ p₂
  exact (K.permutedBlockEntry_symm p₁.1 p₂.1 p₁.2.val p₂.2.val).symm

/-- $\Psi$ is symmetric. -/
theorem toMatrix_isSymm {part : BlockPartition} (K : BlockTridiagArrowKKT part) :
    K.toMatrix.IsSymm := by
  ext o₁ o₂
  change K.permutedMatrix (part.idxEquiv.symm o₂) (part.idxEquiv.symm o₁) =
    K.permutedMatrix (part.idxEquiv.symm o₁) (part.idxEquiv.symm o₂)
  exact (congrFun (congrFun K.permutedMatrix_isSymm.eq (part.idxEquiv.symm o₂))
    (part.idxEquiv.symm o₁)).symm

theorem permutedMatrix_seg_seg_diag {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (k : Fin part.threads) (i : Fin (part.segLen k)) (a b : Fin (part.segDim k i)) :
    K.permutedMatrix ⟨.seg k i, a⟩ ⟨.seg k i, b⟩ = K.D k i a b := by
  change K.permutedBlockEntry (.seg k i) (.seg k i) a.val b.val = _
  simp [permutedBlockEntry, a.isLt, b.isLt]
theorem permutedMatrix_seg_seg_subdiag {part : BlockPartition}
    (K : BlockTridiagArrowKKT part) (k : Fin part.threads) (i : Fin (part.segLen k - 1))
    (a : Fin (part.segDim k ⟨i.val + 1, by omega⟩))
    (b : Fin (part.segDim k ⟨i.val, by omega⟩)) :
    K.permutedMatrix ⟨.seg k ⟨i.val + 1, by omega⟩, a⟩ ⟨.seg k ⟨i.val, by omega⟩, b⟩ =
      K.E k i a b := by
  have hj : i.val + 1 < part.segLen k := by omega
  change K.permutedBlockEntry (.seg k ⟨i.val + 1, hj⟩) (.seg k ⟨i.val, by omega⟩) a.val b.val = _
  simp [permutedBlockEntry, rawE, hj, a.isLt, b.isLt]
theorem permutedMatrix_seg_seg_eq_zero_of_ne {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    {k₁ k₂ : Fin part.threads} (hk : k₁ ≠ k₂) (i₁ : Fin (part.segLen k₁))
    (i₂ : Fin (part.segLen k₂)) (a : Fin (part.segDim k₁ i₁)) (b : Fin (part.segDim k₂ i₂)) :
    K.permutedMatrix ⟨.seg k₁ i₁, a⟩ ⟨.seg k₂ i₂, b⟩ = 0 := by
  change K.permutedBlockEntry (.seg k₁ i₁) (.seg k₂ i₂) a.val b.val = 0
  simp [permutedBlockEntry, hk]
theorem permutedMatrix_seg_seg_eq_zero_of_dist {part : BlockPartition}
    (K : BlockTridiagArrowKKT part) (k : Fin part.threads) {i₁ i₂ : Fin (part.segLen k)}
    (h0 : i₁.val ≠ i₂.val) (h1 : i₁.val ≠ i₂.val + 1) (h2 : i₂.val ≠ i₁.val + 1)
    (a : Fin (part.segDim k i₁)) (b : Fin (part.segDim k i₂)) :
    K.permutedMatrix ⟨.seg k i₁, a⟩ ⟨.seg k i₂, b⟩ = 0 := by
  change K.permutedBlockEntry (.seg k i₁) (.seg k i₂) a.val b.val = 0
  simp [permutedBlockEntry, h0, h1, h2]
theorem permutedMatrix_sep_seg_left {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (s : Fin (part.threads - 1)) (a : Fin (part.sepDim s))
    (b : Fin (part.segDim ⟨s.val, by omega⟩
      ⟨part.segLen ⟨s.val, by omega⟩ - 1, Nat.sub_lt (part.segLen_pos _) Nat.one_pos⟩)) :
    K.permutedMatrix ⟨.sep s, a⟩ ⟨.seg ⟨s.val, by omega⟩
      ⟨part.segLen ⟨s.val, by omega⟩ - 1, Nat.sub_lt (part.segLen_pos _) Nat.one_pos⟩, b⟩ =
      K.F s a b := by
  let k : Fin part.threads := ⟨s.val, by omega⟩
  have h1 : part.segLen k - 1 + 1 = part.segLen k := by have := part.segLen_pos k; omega
  change K.permutedBlockEntry (.sep s) (.seg k ⟨part.segLen k - 1, _⟩) a.val b.val = _
  simp [permutedBlockEntry, k, h1, a.isLt]
theorem permutedMatrix_sep_seg_right {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (s : Fin (part.threads - 1)) (a : Fin (part.sepDim s))
    (b : Fin (part.segDim ⟨s.val + 1, by omega⟩ ⟨0, part.segLen_pos _⟩)) :
    K.permutedMatrix ⟨.sep s, a⟩ ⟨.seg ⟨s.val + 1, by omega⟩ ⟨0, part.segLen_pos _⟩, b⟩ =
      K.B s a b := by
  change K.permutedBlockEntry (.sep s) (.seg ⟨s.val + 1, by omega⟩ ⟨0, _⟩) a.val b.val = _
  simp [permutedBlockEntry, a.isLt]
theorem permutedMatrix_sep_seg_eq_zero_of_ne {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (s : Fin (part.threads - 1)) (k : Fin part.threads) (hk0 : k.val ≠ s.val)
    (hk1 : k.val ≠ s.val + 1) (i : Fin (part.segLen k)) (a : Fin (part.sepDim s))
    (b : Fin (part.segDim k i)) : K.permutedMatrix ⟨.sep s, a⟩ ⟨.seg k i, b⟩ = 0 := by
  change K.permutedBlockEntry (.sep s) (.seg k i) a.val b.val = 0
  simp [permutedBlockEntry, hk0, hk1]
theorem permutedMatrix_sep_seg_eq_zero_of_left_lt {part : BlockPartition}
    (K : BlockTridiagArrowKKT part) (s : Fin (part.threads - 1)) (k : Fin part.threads)
    (hk0 : k.val = s.val) {i : Fin (part.segLen k)} (hi : i.val + 1 ≠ part.segLen k)
    (a : Fin (part.sepDim s)) (b : Fin (part.segDim k i)) :
    K.permutedMatrix ⟨.sep s, a⟩ ⟨.seg k i, b⟩ = 0 := by
  change K.permutedBlockEntry (.sep s) (.seg k i) a.val b.val = 0
  simp [permutedBlockEntry, hi, show k.val ≠ s.val + 1 by omega]
theorem permutedMatrix_sep_seg_eq_zero_of_right_pos {part : BlockPartition}
    (K : BlockTridiagArrowKKT part) (s : Fin (part.threads - 1)) (k : Fin part.threads)
    (hk1 : k.val = s.val + 1) {i : Fin (part.segLen k)} (hi : i.val ≠ 0)
    (a : Fin (part.sepDim s)) (b : Fin (part.segDim k i)) :
    K.permutedMatrix ⟨.sep s, a⟩ ⟨.seg k i, b⟩ = 0 := by
  change K.permutedBlockEntry (.sep s) (.seg k i) a.val b.val = 0
  simp [permutedBlockEntry, show k.val ≠ s.val by omega, hi]
theorem permutedMatrix_sep_sep_diag {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (s : Fin (part.threads - 1)) (a b : Fin (part.sepDim s)) :
    K.permutedMatrix ⟨.sep s, a⟩ ⟨.sep s, b⟩ = K.A s a b := by
  change K.permutedBlockEntry (.sep s) (.sep s) a.val b.val = _
  simp [permutedBlockEntry, a.isLt, b.isLt]
theorem permutedMatrix_sep_sep_eq_zero {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    {s₁ s₂ : Fin (part.threads - 1)} (hs : s₁ ≠ s₂)
    (a : Fin (part.sepDim s₁)) (b : Fin (part.sepDim s₂)) :
    K.permutedMatrix ⟨.sep s₁, a⟩ ⟨.sep s₂, b⟩ = 0 := by
  change K.permutedBlockEntry (.sep s₁) (.sep s₂) a.val b.val = 0; simp [permutedBlockEntry, hs]
theorem permutedMatrix_glob_seg {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (k : Fin part.threads) (i : Fin (part.segLen k)) (a : Fin part.globalDim)
    (b : Fin (part.segDim k i)) : K.permutedMatrix ⟨.glob, a⟩ ⟨.seg k i, b⟩ = K.G k i a b := by
  change K.permutedBlockEntry .glob (.seg k i) a.val b.val = _
  simp [permutedBlockEntry, a.isLt, b.isLt]
theorem permutedMatrix_glob_sep {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (s : Fin (part.threads - 1)) (a : Fin part.globalDim) (b : Fin (part.sepDim s)) :
    K.permutedMatrix ⟨.glob, a⟩ ⟨.sep s, b⟩ = K.Q s a b := by
  change K.permutedBlockEntry .glob (.sep s) a.val b.val = _
  simp [permutedBlockEntry, a.isLt, b.isLt]
theorem permutedMatrix_glob_glob {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (a b : Fin part.globalDim) : K.permutedMatrix ⟨.glob, a⟩ ⟨.glob, b⟩ = K.R a b := by
  change K.permutedBlockEntry .glob .glob a.val b.val = _
  simp [permutedBlockEntry, a.isLt, b.isLt]
end BlockTridiagArrowKKT

end Papers.arxiv_2511_00946
