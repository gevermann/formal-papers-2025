module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eleanor Jones and Yuji Nakatsukasa, "SubApSnap: Solving parameter-dependent linear systems with a
snapshot and subsampling", arXiv:2510.04825v1 (submitted 2025-10-06, announced 2025-10-07),
https://arxiv.org/abs/2510.04825v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
public import PaperLib.NumericalAnalysis.ModelReduction.Deim

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# SubApSnap Definitions, Subsampling Matrices, and Structural Properties

Core definitions and algebraic properties of the SubApSnap algorithm for parameter-dependent linear
systems $A(p) x(p) = b(p)$ (`arXiv:2510.04825`, Section 3):

1. **Row-subsampling matrices (`rowSelectionMatrix`, `IsSubsamplingMatrix`)**:
   canonical $s \times n$ row-submatrices of $I_n$ selecting rows indexed by an injective map
   `idx : s → n`, agreement with `(Matrix.deimSelectionMatrix idx)ᵀ` over `ℝ`, row-restriction
   identities, unitary-row relation $S S^{\mathsf{H}} = I_s$, Euclidean spectral norm bounds
   $\|S\|_2 \le 1$ (and $\|S\|_2 = 1$ when $s \neq \emptyset$), and unitarity when $s = n$.
2. **ApSnap and SubApSnap solvers (`apSnapCoeff`, `apSnapSol`, `subApSnapCoeff`, `subApSnapSol`)**:
   canonical minimum-norm least-squares solvers for $\min_c \|A X c - b\|_2$ and
   $\min_{\hat c} \|S(A X \hat c - b)\|_2$, uniqueness under full column rank, row-locality (only
   the $s$ rows of $A$ and entries of $b$ selected by `idx` are read), and right-basis invariance
   under thin QR $X = Q_X R_X$.
3. **Zero residual at snapshots, $s = r$ interpolation, structured pencils, and DEIM**: exact zero
   residual whenever $b = A x_j$ for a snapshot column $x_j$ of $X$, coordinatewise interpolation at
   the $r$ selected rows when $s = r$, affine and delay-pencil row-compressed updates, and exact
   identification of the $A = I$ specialization with `Matrix.deimProj`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_04825`:

- `rowSelectionMatrix`, `IsSubsamplingMatrix`, `IsSubsamplingMatrix.mul_conjTranspose`,
  `IsSubsamplingMatrix.l2_opNorm_le_one`, `IsSubsamplingMatrix.l2_opNorm_eq_one`,
  `isUnitaryCols_l2_opNorm_le_one`, `isUnitaryCols_l2_opNorm_eq_one`,
  `isUnitaryCols_minSingularValue_eq_one`.
- `apSnapCoeff`, `apSnapSol`, `subApSnapCoeff`, `subApSnapSol`,
  `subApSnapCoeff_isLeastSquaresSol`, `subApSnapSol_eq_of_eqOn_rows`, `apSnapSol_mul_right_eq`,
  `subApSnapSol_mul_right_eq`.
- `apSnap_residual_eq_zero_of_col_eq`, `subApSnap_residual_eq_zero_of_col_eq`,
  `subApSnap_interp_of_card_eq`, `subsampled_affinePencil_mul`, `subsampled_delayPencil_mul`,
  `subApSnapSol_one_eq_deimProj`, `subApSnap_defs_witness_fin_three`.

## Source correspondence

- `main.tex` (`arXiv:2510.04825`, published `2025-10-06`):
  - Eq. `(3.1)` (`\label{eq:snapshotLS}`): `apSnapCoeff`, `apSnapSol`,
    `apSnapCoeff_isLeastSquaresSol`.
  - Eqs. `(3.3)`–`(3.4)` (`\label{eq:subsamplepic}`, `\label{eq:diagram}`), row-submatrix
    definition (line 314), and $s = r$ interpolation (line 377): `rowSelectionMatrix`,
    `IsSubsamplingMatrix`, `subApSnapCoeff`, `subApSnapSol`, `subApSnap_interp_of_card_eq`.
  - Section 3.1 (`\label{alg:subapsnap}`, affine pencil lines 432–436, thin QR postprocessing
    line 442): `subApSnapSol_eq_of_eqOn_rows`, `subsampled_affinePencil_mul`,
    `apSnapSol_mul_right_eq`, `subApSnapSol_mul_right_eq`.
  - Section 3.4 (`\label{sec:subapsnapvsDEIM}`,
    eqs. `\label{eq:deim}`–`\label{eq:subapsnapvsdeim}`): `subApSnapSol_one_eq_deimProj`.
  - Section 5.2 (lines 974, 979, zero residual at snapshot points):
    `apSnap_residual_eq_zero_of_col_eq`, `subApSnap_residual_eq_zero_of_col_eq`.
  - Section 6.2.2 (line 1235, delay-pencil precomputation): `subsampled_delayPencil_mul`.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2510_04825

/-! ### 1. Row-Subsampling Matrices and Unitary-Column Norm Identities -/

section UnitaryNorms

variable {𝕜 n r : Type*} [RCLike 𝕜] [Fintype n] [Fintype r] [DecidableEq r]

/-- If `U : Matrix n r 𝕜` has unitary columns (`Uᴴ * U = 1`), then `‖U‖₂ ≤ 1`. -/
theorem isUnitaryCols_l2_opNorm_le_one {U : Matrix n r 𝕜} (hU : U.IsUnitaryCols) :
    ‖U‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change ‖U.toEuclideanLin x‖ ≤ 1 * ‖x‖
  rw [hU.norm_toEuclideanLin, one_mul]

/-- If `U : Matrix n r 𝕜` has unitary columns and `r` is nonempty, then `‖U‖₂ = 1`. -/
theorem isUnitaryCols_l2_opNorm_eq_one [Nonempty r] {U : Matrix n r 𝕜}
    (hU : U.IsUnitaryCols) : ‖U‖ = 1 := by
  classical
  have h1 : ‖U‖ = ‖(1 : Matrix r r 𝕜)‖ := by simpa using hU.l2_opNorm_mul (1 : Matrix r r 𝕜)
  rw [h1, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal, pi_norm_const]
  simp

/-- If `U : Matrix n r 𝕜` has unitary columns and `r` is nonempty, then `U.minSingularValue = 1`. -/
theorem isUnitaryCols_minSingularValue_eq_one [Nonempty r] {U : Matrix n r 𝕜}
    (hU : U.IsUnitaryCols) : U.minSingularValue = 1 := by
  let k : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 r)) :=
    ⟨Fintype.card r - 1, by rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos one_pos⟩
  have hcard : Fintype.card r - 1 = (k : ℕ) := rfl
  rw [Matrix.minSingularValue_def, hcard, ← U.toEuclideanLin.norm_apply_rightSingularBasis k,
    hU.norm_toEuclideanLin, OrthonormalBasis.norm_eq_one]

end UnitaryNorms

section SubsamplingBasic

variable {𝕜 s n : Type*}

/-- Canonical $s \times n$ row-submatrix of $I_n$ selecting rows `idx 0, ..., idx (s - 1)`. -/
def rowSelectionMatrix [Zero 𝕜] [One 𝕜] [DecidableEq n] (idx : s → n) : Matrix s n 𝕜 :=
  Matrix.of fun i j ↦ if j = idx i then 1 else 0

/-- Definitional unfolding of `rowSelectionMatrix`. -/
theorem rowSelectionMatrix_def [Zero 𝕜] [One 𝕜] [DecidableEq n] (idx : s → n) :
    rowSelectionMatrix (𝕜 := 𝕜) idx = Matrix.of fun i j ↦ if j = idx i then 1 else 0 := by rfl

/-- Entry formula for `rowSelectionMatrix`. -/
@[simp, grind =]
theorem rowSelectionMatrix_apply [Zero 𝕜] [One 𝕜] [DecidableEq n] (idx : s → n) (i : s) (j : n) :
    rowSelectionMatrix (𝕜 := 𝕜) idx i j = if j = idx i then 1 else 0 := by rfl

/-- Over `ℝ`, `rowSelectionMatrix idx` is the transpose of `Matrix.deimSelectionMatrix idx`. -/
theorem rowSelectionMatrix_eq_transpose_deimSelectionMatrix [DecidableEq n] (idx : s → n) :
    rowSelectionMatrix (𝕜 := ℝ) idx = (Matrix.deimSelectionMatrix idx)ᵀ := by
  ext i j
  simp [rowSelectionMatrix_apply, Matrix.deimSelectionMatrix_apply]

/-- Left-multiplying a vector `v : n → 𝕜` by `rowSelectionMatrix idx` restricts `v` to `idx`. -/
@[simp, grind =]
theorem rowSelectionMatrix_mulVec [Semiring 𝕜] [Fintype n] [DecidableEq n] (idx : s → n)
    (v : n → 𝕜) :
    rowSelectionMatrix (𝕜 := 𝕜) idx *ᵥ v = v ∘ idx := by
  ext i
  simp [Matrix.mulVec, dotProduct, rowSelectionMatrix_apply]

/-- Euclidean-space action of `rowSelectionMatrix idx`. -/
theorem rowSelectionMatrix_toEuclideanLin_ofLp [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (idx : s → n) (v : EuclideanSpace 𝕜 n) :
    ((rowSelectionMatrix (𝕜 := 𝕜) idx).toEuclideanLin v).ofLp = v.ofLp ∘ idx := by
  simp [Matrix.toLpLin_apply]

/-- Left-multiplying a matrix `A` by `rowSelectionMatrix idx` extracts the row submatrix
`A.submatrix idx id`. -/
@[simp, grind =]
theorem rowSelectionMatrix_mul {r : Type*} [Semiring 𝕜] [Fintype n] [DecidableEq n] (idx : s → n)
    (A : Matrix n r 𝕜) :
    rowSelectionMatrix (𝕜 := 𝕜) idx * A = A.submatrix idx id := by
  ext i j
  simp [Matrix.mul_apply, rowSelectionMatrix_apply]

/-- For an injective index map `idx : s → n`, `rowSelectionMatrix idx` has orthonormal rows:
`S * Sᴴ = 1`. -/
theorem rowSelectionMatrix_mul_conjTranspose [Semiring 𝕜] [StarRing 𝕜] [Fintype n] [DecidableEq n]
    [DecidableEq s] {idx : s → n} (hidx : Function.Injective idx) :
    rowSelectionMatrix (𝕜 := 𝕜) idx * (rowSelectionMatrix (𝕜 := 𝕜) idx)ᴴ = 1 := by
  rw [rowSelectionMatrix_mul]
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, Matrix.conjTranspose_apply, rowSelectionMatrix_apply,
    Matrix.one_apply, hidx.eq_iff, apply_ite star, star_one, star_zero]

/-- A matrix `S : Matrix s n 𝕜` is a *row-subsampling matrix* if it equals `rowSelectionMatrix idx`
for some injective index map `idx : s → n`. -/
def IsSubsamplingMatrix [Zero 𝕜] [One 𝕜] [DecidableEq n] (S : Matrix s n 𝕜) : Prop :=
  ∃ idx : s → n, Function.Injective idx ∧ S = rowSelectionMatrix (𝕜 := 𝕜) idx

/-- Definitional unfolding of `IsSubsamplingMatrix`. -/
theorem isSubsamplingMatrix_def [Zero 𝕜] [One 𝕜] [DecidableEq n] (S : Matrix s n 𝕜) :
    IsSubsamplingMatrix S ↔ ∃ idx : s → n, Function.Injective idx ∧ S = rowSelectionMatrix idx :=
  by rfl

/-- Simplification characterization of `IsSubsamplingMatrix`. -/
@[simp, grind =]
theorem isSubsamplingMatrix_iff [Zero 𝕜] [One 𝕜] [DecidableEq n] {S : Matrix s n 𝕜} :
    IsSubsamplingMatrix S ↔ ∃ idx : s → n, Function.Injective idx ∧ S = rowSelectionMatrix idx :=
  by rfl

/-- `rowSelectionMatrix idx` is a subsampling matrix whenever `idx` is injective. -/
theorem isSubsamplingMatrix_rowSelectionMatrix [Zero 𝕜] [One 𝕜] [DecidableEq n] {idx : s → n}
    (hidx : Function.Injective idx) : IsSubsamplingMatrix (rowSelectionMatrix (𝕜 := 𝕜) idx) :=
  ⟨idx, hidx, rfl⟩

/-- The identity matrix is a subsampling matrix (`idx = id`). -/
theorem isSubsamplingMatrix_one [Zero 𝕜] [One 𝕜] [DecidableEq n] :
    IsSubsamplingMatrix (1 : Matrix n n 𝕜) := by
  refine ⟨id, Function.injective_id, ?_⟩
  ext i j
  simp [rowSelectionMatrix_apply, Matrix.one_apply, eq_comm]

/-- A subsampling matrix satisfies `S * Sᴴ = 1`. -/
theorem IsSubsamplingMatrix.mul_conjTranspose [Semiring 𝕜] [StarRing 𝕜] [Fintype n] [DecidableEq n]
    [DecidableEq s] {S : Matrix s n 𝕜} (hS : IsSubsamplingMatrix S) : S * Sᴴ = 1 := by
  rcases hS with ⟨idx, hidx, rfl⟩
  exact rowSelectionMatrix_mul_conjTranspose hidx

/-- The conjugate transpose of a subsampling matrix has unitary columns (`(Sᴴ)ᴴ * Sᴴ = 1`). -/
theorem IsSubsamplingMatrix.isUnitaryCols_conjTranspose [Semiring 𝕜] [StarRing 𝕜] [Fintype n]
    [DecidableEq n] [DecidableEq s] {S : Matrix s n 𝕜} (hS : IsSubsamplingMatrix S) :
    Sᴴ.IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_conjTranspose]
  exact hS.mul_conjTranspose

/-- Subsampling enforces `Fintype.card s ≤ Fintype.card n`. -/
theorem IsSubsamplingMatrix.card_le [Zero 𝕜] [One 𝕜] [Fintype s] [Fintype n] [DecidableEq n]
    {S : Matrix s n 𝕜} (hS : IsSubsamplingMatrix S) : Fintype.card s ≤ Fintype.card n := by
  rcases hS with ⟨idx, hidx, _⟩
  exact Fintype.card_le_of_injective idx hidx

/-- Every subsampling matrix has Euclidean spectral norm `‖S‖₂ ≤ 1`. -/
theorem IsSubsamplingMatrix.l2_opNorm_le_one [RCLike 𝕜] [Fintype s] [Fintype n] [DecidableEq n]
    {S : Matrix s n 𝕜} (hS : IsSubsamplingMatrix S) : ‖S‖ ≤ 1 := by
  classical
  rw [← Matrix.l2_opNorm_conjTranspose]
  exact isUnitaryCols_l2_opNorm_le_one hS.isUnitaryCols_conjTranspose

/-- Every nonempty subsampling matrix has Euclidean spectral norm `‖S‖₂ = 1`. -/
theorem IsSubsamplingMatrix.l2_opNorm_eq_one [RCLike 𝕜] [Fintype s] [Fintype n] [DecidableEq n]
    [Nonempty s] {S : Matrix s n 𝕜} (hS : IsSubsamplingMatrix S) : ‖S‖ = 1 := by
  classical
  rw [← Matrix.l2_opNorm_conjTranspose]
  exact isUnitaryCols_l2_opNorm_eq_one hS.isUnitaryCols_conjTranspose

/-- When `Fintype.card s = Fintype.card n` (full sampling `s = n`), a subsampling matrix has
unitary columns (`Sᴴ * S = 1`) as well as unitary rows. -/
theorem IsSubsamplingMatrix.isUnitaryCols_of_card_eq [Semiring 𝕜] [StarRing 𝕜] [Fintype s]
    [Fintype n] [DecidableEq n] {S : Matrix s n 𝕜} (hS : IsSubsamplingMatrix S)
    (hcard : Fintype.card s = Fintype.card n) : S.IsUnitaryCols := by
  classical
  rcases hS with ⟨idx, hidx, rfl⟩
  have hbij : Function.Bijective idx := (Fintype.bijective_iff_injective_and_card idx).mpr
    ⟨hidx, hcard⟩
  rw [Matrix.isUnitaryCols_iff]
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rowSelectionMatrix_apply,
    Matrix.one_apply, apply_ite star, star_one, star_zero]
  obtain ⟨i₁, rfl⟩ := hbij.2 j₁
  have hterm : ∀ i : s,
      (if idx i₁ = idx i then (1 : 𝕜) else 0) * (if j₂ = idx i then 1 else 0) =
        if i = i₁ then (if j₂ = idx i₁ then 1 else 0) else 0 := fun i ↦ by
    by_cases hi : i = i₁
    · subst hi; simp
    · simp [hi, hidx.eq_iff, Ne.symm hi]
  simp_rw [hterm]
  simp [eq_comm]

/-- When `Fintype.card s = Fintype.card n` and `r` is finite, a subsampling matrix preserves the
smallest singular value: `(S * B).minSingularValue = B.minSingularValue`. -/
theorem IsSubsamplingMatrix.minSingularValue_mul_of_card_eq {r : Type*} [RCLike 𝕜] [Fintype s]
    [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r] {S : Matrix s n 𝕜}
    (hS : IsSubsamplingMatrix S) (hcard : Fintype.card s = Fintype.card n) (B : Matrix n r 𝕜) :
    (S * B).minSingularValue = B.minSingularValue :=
  (hS.isUnitaryCols_of_card_eq hcard).minSingularValue_mul B

end SubsamplingBasic

/-! ### 2. ApSnap and SubApSnap Formulations, Row Locality, and Right-Basis Invariance -/

section Helpers

private lemma toEuclideanLin_mul_vec {𝕜 m' p' q' : Type*} [RCLike 𝕜] [Fintype p'] [Fintype q']
    [DecidableEq p'] [DecidableEq q'] (M : Matrix m' p' 𝕜) (N : Matrix p' q' 𝕜)
    (x : EuclideanSpace 𝕜 q') :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (by simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec])

private lemma isLeastSquaresSol_mul_right_iff {𝕜 m' r : Type*} [RCLike 𝕜] [Fintype m'] [Fintype r]
    [DecidableEq r] {B : Matrix m' r 𝕜} {R : Matrix r r 𝕜} (hR : IsUnit R)
    (y : EuclideanSpace 𝕜 m') (c : EuclideanSpace 𝕜 r) :
    (B * R).IsLeastSquaresSol y c ↔ B.IsLeastSquaresSol y (R.toEuclideanLin c) := by
  have hdetR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hinv_cancel (z : EuclideanSpace 𝕜 r) : R.toEuclideanLin (R⁻¹.toEuclideanLin z) = z := by
    rw [← toEuclideanLin_mul_vec, Matrix.mul_nonsing_inv R hdetR]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  simp only [Matrix.isLeastSquaresSol_iff, toEuclideanLin_mul_vec]
  constructor
  · intro h z
    have hle := h (R⁻¹.toEuclideanLin z)
    rwa [hinv_cancel z] at hle
  · intro h z
    exact h (R.toEuclideanLin z)

end Helpers

section ApSnapSolvers

variable {𝕜 n r : Type*} [RCLike 𝕜] [Fintype n] [Fintype r]

/-- **Thin QR / right-factor invariance of ApSnap**: if `X = Q * R` with `IsUnit R`, then
`c` solves `(A * X).IsLeastSquaresSol b c` iff `R *ᵥ c` solves `(A * Q).IsLeastSquaresSol b`. -/
theorem apSnap_isLeastSquaresSol_mul_right_iff [DecidableEq r] (A : Matrix n n 𝕜)
    {X Q : Matrix n r 𝕜} {R : Matrix r r 𝕜} (hR : IsUnit R) (hX : X = Q * R)
    (b : EuclideanSpace 𝕜 n) (c : EuclideanSpace 𝕜 r) :
    (A * X).IsLeastSquaresSol b c ↔ (A * Q).IsLeastSquaresSol b (R.toEuclideanLin c) := by
  rw [hX, ← Matrix.mul_assoc]
  exact isLeastSquaresSol_mul_right_iff hR b c

variable [DecidableEq n]

/-- Canonical ApSnap coefficient vector `(A * X)⁺ b` solving $\min_c \|A X c - b\|_2$. -/
noncomputable def apSnapCoeff (A : Matrix n n 𝕜) (X : Matrix n r 𝕜) (b : EuclideanSpace 𝕜 n) :
    EuclideanSpace 𝕜 r :=
  (A * X).pinv.toEuclideanLin b

/-- Definitional unfolding of `apSnapCoeff`. -/
theorem apSnapCoeff_def (A : Matrix n n 𝕜) (X : Matrix n r 𝕜) (b : EuclideanSpace 𝕜 n) :
    apSnapCoeff A X b = (A * X).pinv.toEuclideanLin b := by rfl

variable [DecidableEq r]

/-- Canonical ApSnap approximate solution `X *ᵥ (A * X)⁺ b` in `span(X)`. -/
noncomputable def apSnapSol (A : Matrix n n 𝕜) (X : Matrix n r 𝕜)
    (b : EuclideanSpace 𝕜 n) : EuclideanSpace 𝕜 n :=
  X.toEuclideanLin (apSnapCoeff A X b)

/-- Definitional unfolding of `apSnapSol`. -/
theorem apSnapSol_def (A : Matrix n n 𝕜) (X : Matrix n r 𝕜)
    (b : EuclideanSpace 𝕜 n) :
    apSnapSol A X b = X.toEuclideanLin (apSnapCoeff A X b) := by rfl

/-- `apSnapCoeff A X b` is a Euclidean least-squares minimizer of $\min_c \|A X c - b\|_2$. -/
theorem apSnapCoeff_isLeastSquaresSol (A : Matrix n n 𝕜) (X : Matrix n r 𝕜)
    (b : EuclideanSpace 𝕜 n) : (A * X).IsLeastSquaresSol b (apSnapCoeff A X b) := by
  rw [apSnapCoeff_def]
  exact (A * X).isLeastSquaresSol_pinv b

/-- If `(A * X).mulVec` is injective, every ApSnap least-squares minimizer equals
`apSnapCoeff A X b`. -/
theorem eq_apSnapCoeff_of_isLeastSquaresSol {A : Matrix n n 𝕜} {X : Matrix n r 𝕜}
    (hinj : Function.Injective (A * X).mulVec) (b : EuclideanSpace 𝕜 n)
    {c : EuclideanSpace 𝕜 r} (hc : (A * X).IsLeastSquaresSol b c) :
    c = apSnapCoeff A X b := by
  have hlin_inj : Function.Injective (A * X).toEuclideanLin := fun x y hxy ↦
    WithLp.ofLp_injective 2 (hinj (congrArg WithLp.ofLp hxy))
  have h1 := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hc
  have h2 := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
    (apSnapCoeff_isLeastSquaresSol A X b)
  exact hlin_inj (h1.trans h2.symm)

/-- Under `X = Q * R` with `IsUnit R` and full-column-rank `A * Q`, `apSnapSol A X b =
apSnapSol A Q b`. -/
theorem apSnapSol_mul_right_eq (A : Matrix n n 𝕜) {X Q : Matrix n r 𝕜}
    {R : Matrix r r 𝕜} (hR : IsUnit R) (hX : X = Q * R)
    (hinj : Function.Injective (A * Q).mulVec) (b : EuclideanSpace 𝕜 n) :
    apSnapSol A X b = apSnapSol A Q b := by
  have hcQ : (A * Q).IsLeastSquaresSol b (R.toEuclideanLin (apSnapCoeff A X b)) :=
    (apSnap_isLeastSquaresSol_mul_right_iff A hR hX b _).mp
      (apSnapCoeff_isLeastSquaresSol A X b)
  have hcoeff : R.toEuclideanLin (apSnapCoeff A X b) = apSnapCoeff A Q b :=
    eq_apSnapCoeff_of_isLeastSquaresSol hinj b hcQ
  rw [apSnapSol_def, apSnapSol_def, ← hcoeff, ← toEuclideanLin_mul_vec, ← hX]

end ApSnapSolvers

section SubApSnapSolvers

variable {𝕜 s n r : Type*} [RCLike 𝕜] [Fintype s] [Fintype n] [Fintype r]

/-- **Thin QR / right-factor invariance of SubApSnap**: if `X = Q * R` with `IsUnit R`, then
`cHat` solves `(S * (A * X)).IsLeastSquaresSol (S b) cHat` iff `R *ᵥ cHat` solves
`(S * (A * Q)).IsLeastSquaresSol (S b)`. -/
theorem subApSnap_isLeastSquaresSol_mul_right_iff [DecidableEq n] [DecidableEq r]
    (S : Matrix s n 𝕜) (A : Matrix n n 𝕜) {X Q : Matrix n r 𝕜} {R : Matrix r r 𝕜} (hR : IsUnit R)
    (hX : X = Q * R) (b : EuclideanSpace 𝕜 n) (cHat : EuclideanSpace 𝕜 r) :
    (S * (A * X)).IsLeastSquaresSol (S.toEuclideanLin b) cHat ↔
      (S * (A * Q)).IsLeastSquaresSol (S.toEuclideanLin b) (R.toEuclideanLin cHat) := by
  rw [hX, ← Matrix.mul_assoc A Q R, ← Matrix.mul_assoc S (A * Q) R]
  exact isLeastSquaresSol_mul_right_iff hR (S.toEuclideanLin b) cHat

variable [DecidableEq s] [DecidableEq n]

/-- Canonical SubApSnap coefficient vector `((S * A) * X)⁺ (S b)` solving
$\min_{\hat c} \|S (A X \hat c - b)\|_2$. -/
noncomputable def subApSnapCoeff (S : Matrix s n 𝕜) (A : Matrix n n 𝕜) (X : Matrix n r 𝕜)
    (b : EuclideanSpace 𝕜 n) : EuclideanSpace 𝕜 r :=
  ((S * A) * X).pinv.toEuclideanLin (S.toEuclideanLin b)

/-- Definitional unfolding of `subApSnapCoeff`. -/
theorem subApSnapCoeff_def (S : Matrix s n 𝕜) (A : Matrix n n 𝕜) (X : Matrix n r 𝕜)
    (b : EuclideanSpace 𝕜 n) :
    subApSnapCoeff S A X b = ((S * A) * X).pinv.toEuclideanLin (S.toEuclideanLin b) := by rfl

/-- Canonical SubApSnap approximate solution `X *ᵥ ((S * A) * X)⁺ (S b)` in `span(X)`. -/
noncomputable def subApSnapSol [DecidableEq r] (S : Matrix s n 𝕜) (A : Matrix n n 𝕜)
    (X : Matrix n r 𝕜) (b : EuclideanSpace 𝕜 n) : EuclideanSpace 𝕜 n :=
  X.toEuclideanLin (subApSnapCoeff S A X b)

/-- Definitional unfolding of `subApSnapSol`. -/
theorem subApSnapSol_def [DecidableEq r] (S : Matrix s n 𝕜) (A : Matrix n n 𝕜)
    (X : Matrix n r 𝕜) (b : EuclideanSpace 𝕜 n) :
    subApSnapSol S A X b = X.toEuclideanLin (subApSnapCoeff S A X b) := by rfl

/-- `subApSnapCoeff S A X b` solves the subsampled least-squares problem
$\min_{\hat c} \|(S A X)\hat c - S b\|_2$. -/
theorem subApSnapCoeff_isLeastSquaresSol [DecidableEq r] (S : Matrix s n 𝕜) (A : Matrix n n 𝕜)
    (X : Matrix n r 𝕜) (b : EuclideanSpace 𝕜 n) :
    (S * (A * X)).IsLeastSquaresSol (S.toEuclideanLin b) (subApSnapCoeff S A X b) := by
  rw [subApSnapCoeff_def, ← Matrix.mul_assoc]
  exact ((S * A) * X).isLeastSquaresSol_pinv (S.toEuclideanLin b)

/-- If `(S * (A * X)).mulVec` is injective, every SubApSnap least-squares minimizer coincides with
`subApSnapCoeff S A X b`. -/
theorem eq_subApSnapCoeff_of_isLeastSquaresSol [DecidableEq r] {S : Matrix s n 𝕜} {A : Matrix n n 𝕜}
    {X : Matrix n r 𝕜} (hinj : Function.Injective (S * (A * X)).mulVec)
    (b : EuclideanSpace 𝕜 n) {cHat : EuclideanSpace 𝕜 r}
    (hcHat : (S * (A * X)).IsLeastSquaresSol (S.toEuclideanLin b) cHat) :
    cHat = subApSnapCoeff S A X b := by
  have hlin_inj : Function.Injective (S * (A * X)).toEuclideanLin := fun x y hxy ↦
    WithLp.ofLp_injective 2 (hinj (congrArg WithLp.ofLp hxy))
  have h1 := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hcHat
  have h2 := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
    (subApSnapCoeff_isLeastSquaresSol S A X b)
  exact hlin_inj (h1.trans h2.symm)

/-- **Row-locality of SubApSnap**: with `S = rowSelectionMatrix idx`, `subApSnapSol S A X b`
depends only on the rows `idx i` of `A` and entries `idx i` of `b`, never reading the remaining
rows of `A` or entries of `b`. -/
theorem subApSnapSol_eq_of_eqOn_rows [DecidableEq r] (idx : s → n) {A₁ A₂ : Matrix n n 𝕜}
    (X : Matrix n r 𝕜) {b₁ b₂ : EuclideanSpace 𝕜 n}
    (hA : ∀ i : s, ∀ j : n, A₁ (idx i) j = A₂ (idx i) j)
    (hb : ∀ i : s, b₁.ofLp (idx i) = b₂.ofLp (idx i)) :
    subApSnapSol (rowSelectionMatrix idx) A₁ X b₁ =
      subApSnapSol (rowSelectionMatrix idx) A₂ X b₂ := by
  have hSA : rowSelectionMatrix (𝕜 := 𝕜) idx * A₁ = rowSelectionMatrix (𝕜 := 𝕜) idx * A₂ := by
    rw [rowSelectionMatrix_mul, rowSelectionMatrix_mul]
    ext i j
    exact hA i j
  have hSb : (rowSelectionMatrix (𝕜 := 𝕜) idx).toEuclideanLin b₁ =
      (rowSelectionMatrix (𝕜 := 𝕜) idx).toEuclideanLin b₂ := WithLp.ofLp_injective 2 <| by
    rw [rowSelectionMatrix_toEuclideanLin_ofLp, rowSelectionMatrix_toEuclideanLin_ofLp]
    ext i
    exact hb i
  rw [subApSnapSol_def, subApSnapCoeff_def, subApSnapSol_def, subApSnapCoeff_def, hSA, hSb]

/-- Under `X = Q * R` with `IsUnit R` and full-column-rank `S * (A * Q)`,
`subApSnapSol S A X b = subApSnapSol S A Q b`. -/
theorem subApSnapSol_mul_right_eq [DecidableEq r] (S : Matrix s n 𝕜) (A : Matrix n n 𝕜)
    {X Q : Matrix n r 𝕜} {R : Matrix r r 𝕜} (hR : IsUnit R) (hX : X = Q * R)
    (hinj : Function.Injective (S * (A * Q)).mulVec) (b : EuclideanSpace 𝕜 n) :
    subApSnapSol S A X b = subApSnapSol S A Q b := by
  have hcQ : (S * (A * Q)).IsLeastSquaresSol (S.toEuclideanLin b)
      (R.toEuclideanLin (subApSnapCoeff S A X b)) :=
    (subApSnap_isLeastSquaresSol_mul_right_iff S A hR hX b _).mp
      (subApSnapCoeff_isLeastSquaresSol S A X b)
  have hcoeff : R.toEuclideanLin (subApSnapCoeff S A X b) = subApSnapCoeff S A Q b :=
    eq_subApSnapCoeff_of_isLeastSquaresSol hinj b hcQ
  rw [subApSnapSol_def, subApSnapSol_def, ← hcoeff, ← toEuclideanLin_mul_vec, ← hX]

end SubApSnapSolvers

/-! ### 3. Snapshot Exactness, Interpolation (`s = r`), Pencils, and DEIM -/

section SnapshotAndSpecialization

private lemma mulVec_single_one_eq_col {𝕜 n r : Type*} [RCLike 𝕜] [Fintype r] [DecidableEq r]
    (X : Matrix n r 𝕜) (j : r) :
    X *ᵥ (EuclideanSpace.single j (1 : 𝕜)).ofLp = X.col j := by
  ext i
  simp [Matrix.mulVec, dotProduct]

variable {𝕜 s n r : Type*} [RCLike 𝕜] [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]

/-- **Exact zero ApSnap residual at snapshot columns**: if column `j` of `X` is an exact solution
`A *ᵥ X.col j = b.ofLp`, then every ApSnap minimizer achieves zero residual
`‖A *ᵥ (X *ᵥ c) - b‖₂ = 0`. -/
theorem apSnap_residual_eq_zero_of_col_eq {A : Matrix n n 𝕜} {X : Matrix n r 𝕜}
    {b : EuclideanSpace 𝕜 n} (j : r) (hcol : A *ᵥ X.col j = b.ofLp)
    {c : EuclideanSpace 𝕜 r} (hc : (A * X).IsLeastSquaresSol b c) :
    ‖A.toEuclideanLin (X.toEuclideanLin c) - b‖ = 0 := by
  let e : EuclideanSpace 𝕜 r := EuclideanSpace.single j 1
  have hex : (A * X).toEuclideanLin e = b := WithLp.ofLp_injective 2 <| by
    change (A * X) *ᵥ e.ofLp = b.ofLp
    rw [← Matrix.mulVec_mulVec, mulVec_single_one_eq_col X j, hcol]
  have hle : ‖(A * X).toEuclideanLin c - b‖ ≤ ‖(A * X).toEuclideanLin e - b‖ := hc e
  rw [hex, sub_self, norm_zero] at hle
  rw [← toEuclideanLin_mul_vec]
  exact le_antisymm hle (norm_nonneg _)

variable [Fintype s]

/-- **Exact zero SubApSnap residual at snapshot columns**: if column `j` of `X` solves
`A *ᵥ X.col j = b.ofLp` and `(S * (A * X)).mulVec` is injective, then any SubApSnap minimizer
`cHat` equals `EuclideanSpace.single j 1`, `X *ᵥ cHat` recovers the snapshot column `X.col j`,
and `‖A *ᵥ (X *ᵥ cHat) - b‖₂ = 0`. -/
theorem subApSnap_residual_eq_zero_of_col_eq {S : Matrix s n 𝕜} {A : Matrix n n 𝕜}
    {X : Matrix n r 𝕜} {b : EuclideanSpace 𝕜 n} (j : r) (hcol : A *ᵥ X.col j = b.ofLp)
    (hinj : Function.Injective (S * (A * X)).mulVec) {cHat : EuclideanSpace 𝕜 r}
    (hcHat : (S * (A * X)).IsLeastSquaresSol (S.toEuclideanLin b) cHat) :
    cHat = EuclideanSpace.single j 1 ∧
      X.toEuclideanLin cHat = WithLp.toLp 2 (X.col j) ∧
      ‖A.toEuclideanLin (X.toEuclideanLin cHat) - b‖ = 0 := by
  classical
  let e : EuclideanSpace 𝕜 r := EuclideanSpace.single j 1
  have hex : (S * (A * X)).toEuclideanLin e = S.toEuclideanLin b := WithLp.ofLp_injective 2 <| by
    change (S * (A * X)) *ᵥ e.ofLp = S *ᵥ b.ofLp
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mulVec_single_one_eq_col X j, hcol]
  have he_sol : (S * (A * X)).IsLeastSquaresSol (S.toEuclideanLin b) e :=
    Matrix.isLeastSquaresSol_of_toEuclideanLin_eq hex
  have hceq : cHat = e :=
    (eq_subApSnapCoeff_of_isLeastSquaresSol hinj b hcHat).trans
      (eq_subApSnapCoeff_of_isLeastSquaresSol hinj b he_sol).symm
  have hXeq : X.toEuclideanLin cHat = WithLp.toLp 2 (X.col j) := WithLp.ofLp_injective 2 <| by
    rw [hceq]
    exact mulVec_single_one_eq_col X j
  refine ⟨hceq, hXeq, ?_⟩
  rw [hXeq]
  apply norm_eq_zero.mpr
  exact WithLp.ofLp_injective 2 (by change A *ᵥ X.col j - b.ofLp = 0; rw [hcol, sub_self])

/-- **Interpolation property for `s = r`**: when `Fintype.card s = Fintype.card r` and
`(S * (A * X)).mulVec` is injective, the sketched system is invertible and
`S *ᵥ (A *ᵥ (subApSnapSol S A X b) - b) = 0`. -/
theorem subApSnap_interp_of_card_eq [DecidableEq s] (hcard : Fintype.card s = Fintype.card r)
    {S : Matrix s n 𝕜} {A : Matrix n n 𝕜} {X : Matrix n r 𝕜}
    (hinj : Function.Injective (S * (A * X)).mulVec) (b : EuclideanSpace 𝕜 n) :
    S.toEuclideanLin (A.toEuclideanLin (subApSnapSol S A X b) - b) = 0 := by
  let e : r ≃ s := Fintype.equivOfCardEq hcard.symm
  let M : Matrix s r 𝕜 := S * (A * X)
  let M' : Matrix r r 𝕜 := M.submatrix e id
  have hinj' : Function.Injective M'.mulVec := fun x y hxy ↦ hinj <| by
    ext i
    have hi := congrFun hxy (e.symm i)
    simpa [M', Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using hi
  have hM'_unit : IsUnit M' := (Matrix.mulVec_injective_iff_isUnit).mp hinj'
  have hdet' : IsUnit M'.det := (Matrix.isUnit_iff_isUnit_det M').mp hM'_unit
  let rhs : r → 𝕜 := fun j ↦ (S.toEuclideanLin b).ofLp (e j)
  let x₀ : r → 𝕜 := M'⁻¹ *ᵥ rhs
  have hMx₀ : M *ᵥ x₀ = (S.toEuclideanLin b).ofLp := by
    ext i
    have hmul : M' *ᵥ (M'⁻¹ *ᵥ rhs) = rhs := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M' hdet', Matrix.one_mulVec]
    have hi := congrFun hmul (e.symm i)
    simpa [M', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, x₀, rhs] using hi
  let c₀ : EuclideanSpace 𝕜 r := WithLp.toLp 2 x₀
  have hc₀_eq : M.toEuclideanLin c₀ = S.toEuclideanLin b :=
    WithLp.ofLp_injective 2 hMx₀
  have hc₀_sol : M.IsLeastSquaresSol (S.toEuclideanLin b) c₀ :=
    Matrix.isLeastSquaresSol_of_toEuclideanLin_eq hc₀_eq
  have hcoeff : subApSnapCoeff S A X b = c₀ :=
    (eq_subApSnapCoeff_of_isLeastSquaresSol hinj b hc₀_sol).symm
  rw [subApSnapSol_def, hcoeff, map_sub, ← toEuclideanLin_mul_vec, ← toEuclideanLin_mul_vec,
    Matrix.mul_assoc S A X]
  exact sub_eq_zero.mpr hc₀_eq

/-- Coordinatewise `s = r` interpolation readout for `S = rowSelectionMatrix idx`:
`(A *ᵥ (subApSnapSol S A X b)) (idx i) = b (idx i)` for every `i : s`. -/
theorem subApSnap_interp_apply_of_card_eq [DecidableEq s] (hcard : Fintype.card s = Fintype.card r)
    (idx : s → n) {A : Matrix n n 𝕜} {X : Matrix n r 𝕜}
    (hinj : Function.Injective ((rowSelectionMatrix idx) * (A * X)).mulVec)
    (b : EuclideanSpace 𝕜 n) (i : s) :
    (A.toEuclideanLin (subApSnapSol (rowSelectionMatrix idx) A X b)).ofLp (idx i) =
      b.ofLp (idx i) := by
  have h0 := congrFun (congrArg WithLp.ofLp
    (subApSnap_interp_of_card_eq hcard hinj b)) i
  rw [map_sub, PiLp.sub_apply, rowSelectionMatrix_toEuclideanLin_ofLp,
    rowSelectionMatrix_toEuclideanLin_ofLp] at h0
  exact sub_eq_zero.mp h0

end SnapshotAndSpecialization

section PencilsAndDeim

/-- **Affine-pencil row-compressed update**: for `A(p) = p • E - A₀`,
`S * (A(p_*) * X) = S * (A(p₀) * X) + (p_* - p₀) • (S * E * X)`. -/
theorem subsampled_affinePencil_mul {𝕜 s n r : Type*} [CommRing 𝕜] [Fintype n] (S : Matrix s n 𝕜)
    (E A₀ : Matrix n n 𝕜) (X : Matrix n r 𝕜) (p₀ pStar : 𝕜) :
    S * ((pStar • E - A₀) * X) = S * ((p₀ • E - A₀) * X) + (pStar - p₀) • (S * E * X) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, sub_smul,
    Matrix.mul_assoc]
  abel

/-- **Delay-pencil row-compressed update**: for
`M(p) = p • 1 - A₀ - Complex.exp (τ * p) • A₁`,
`S * (M(p) * X) = p • (S * X) - S * A₀ * X - Complex.exp (τ * p) • (S * A₁ * X)`. -/
theorem subsampled_delayPencil_mul {s n r : Type*} [Fintype n] [DecidableEq n] (S : Matrix s n ℂ)
    (A₀ A₁ : Matrix n n ℂ) (X : Matrix n r ℂ) (τ p : ℂ) :
    S * ((p • (1 : Matrix n n ℂ) - A₀ - Complex.exp (τ * p) • A₁) * X) =
      p • (S * X) - S * A₀ * X - Complex.exp (τ * p) • (S * A₁ * X) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
    Matrix.one_mul]

/-- **SubApSnap strictly generalizes DEIM**: when `A = 1`, `X = U : Matrix n r ℝ`,
`S = rowSelectionMatrix idx = (Matrix.deimSelectionMatrix idx)ᵀ`, and `IsUnit (S * U)` (`s = r`),
`subApSnapSol S 1 U y` equals `Matrix.deimProj U (Matrix.deimSelectionMatrix idx) *ᵥ y`. -/
theorem subApSnapSol_one_eq_deimProj {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]
    [DecidableEq r] (idx : r → n) {U : Matrix n r ℝ}
    (hInv : IsUnit ((Matrix.deimSelectionMatrix idx)ᵀ * U)) (y : EuclideanSpace ℝ n) :
    subApSnapSol (rowSelectionMatrix idx) 1 U y =
      WithLp.toLp 2 (Matrix.deimProj U (Matrix.deimSelectionMatrix idx) *ᵥ y.ofLp) := by
  let S : Matrix r n ℝ := rowSelectionMatrix idx
  have hS : S = (Matrix.deimSelectionMatrix idx)ᵀ :=
    rowSelectionMatrix_eq_transpose_deimSelectionMatrix idx
  have h1U : (1 : Matrix n n ℝ) * U = U := Matrix.one_mul U
  have hinj : Function.Injective (S * ((1 : Matrix n n ℝ) * U)).mulVec := by
    rw [h1U, hS]
    exact Matrix.mulVec_injective_of_isUnit hInv
  have hdet : IsUnit (S * U).det := (Matrix.isUnit_iff_isUnit_det _).mp (hS ▸ hInv)
  let cHat : EuclideanSpace ℝ r := WithLp.toLp 2 ((S * U)⁻¹ *ᵥ (S *ᵥ y.ofLp))
  have hcHat_eq : (S * ((1 : Matrix n n ℝ) * U)).toEuclideanLin cHat = S.toEuclideanLin y :=
    WithLp.ofLp_injective 2 <| by
      change (S * ((1 : Matrix n n ℝ) * U)) *ᵥ ((S * U)⁻¹ *ᵥ (S *ᵥ y.ofLp)) = S *ᵥ y.ofLp
      rw [h1U, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (S * U) hdet, Matrix.one_mulVec]
  have hcoeff : subApSnapCoeff S 1 U y = cHat :=
    (eq_subApSnapCoeff_of_isLeastSquaresSol hinj y
      (Matrix.isLeastSquaresSol_of_toEuclideanLin_eq hcHat_eq)).symm
  apply WithLp.ofLp_injective 2
  rw [subApSnapSol_def, hcoeff]
  change U *ᵥ ((S * U)⁻¹ *ᵥ (S *ᵥ y.ofLp)) =
    Matrix.deimProj U (Matrix.deimSelectionMatrix idx) *ᵥ y.ofLp
  rw [Matrix.deimProj_def, ← hS, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

end PencilsAndDeim

/-! ### 4. Concrete `[Nontrivial]` `Fin 3 × Fin 2` Instantiation Witness -/

section Witness

/-- Concrete `3 × 2` (`n = 3, r = 2, s = 2`) instantiation verifying subsampling properties,
exact zero residual at a snapshot column, $s = r$ row interpolation, and right-basis invariance. -/
theorem subApSnap_defs_witness_fin_three :
    let idx : Fin 2 → Fin 3 := Fin.castSucc
    let S : Matrix (Fin 2) (Fin 3) ℝ := rowSelectionMatrix idx
    let A : Matrix (Fin 3) (Fin 3) ℝ := 1
    let X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 0
    let b₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let b₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    IsSubsamplingMatrix S ∧ ‖S‖ = 1 ∧
      subApSnapSol S A (X * R) b₂ = subApSnapSol S A X b₂ ∧
      ‖A.toEuclideanLin (subApSnapSol S A X b₁) - b₁‖ = 0 ∧
      (∀ i : Fin 2, (A.toEuclideanLin (subApSnapSol S A X b₂)).ofLp (idx i) = b₂.ofLp (idx i)) ∧
      subApSnapSol S A X b₂ =
        WithLp.toLp 2 (Matrix.deimProj X (Matrix.deimSelectionMatrix idx) *ᵥ b₂.ofLp) := by
  let idx : Fin 2 → Fin 3 := Fin.castSucc
  let S : Matrix (Fin 2) (Fin 3) ℝ := rowSelectionMatrix idx
  let A : Matrix (Fin 3) (Fin 3) ℝ := 1
  let X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 0
  let b₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let b₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  have hidx : Function.Injective idx := Fin.castSucc_injective 2
  have hS : IsSubsamplingMatrix S := isSubsamplingMatrix_rowSelectionMatrix hidx
  have hSX : (Matrix.deimSelectionMatrix idx)ᵀ * X = 1 := by
    rw [Matrix.transpose_deimSelectionMatrix_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, idx]
  have hSX' : S * (A * X) = 1 := by
    change rowSelectionMatrix idx * ((1 : Matrix (Fin 3) (Fin 3) ℝ) * X) = 1
    rw [Matrix.one_mul X, rowSelectionMatrix_eq_transpose_deimSelectionMatrix]
    exact hSX
  have hinj : Function.Injective (S * (A * X)).mulVec := by
    rw [hSX']
    exact Matrix.mulVec_injective_of_isUnit isUnit_one
  have hR : IsUnit R := by
    rw [Matrix.mulVec_injective_iff_isUnit.symm]
    intro x y hxy
    ext j
    have hj := congrFun hxy j
    have hmul : (R *ᵥ x) j = 2 * x j := by
      fin_cases j <;> simp [R, Matrix.mulVec, dotProduct]
    have hmul' : (R *ᵥ y) j = 2 * y j := by
      fin_cases j <;> simp [R, Matrix.mulVec, dotProduct]
    rw [hmul, hmul'] at hj
    linarith
  have hcol : A *ᵥ X.col 0 = b₁.ofLp := by
    ext i
    fin_cases i <;> simp [A, X, b₁]
  have hres0 := (subApSnap_residual_eq_zero_of_col_eq 0 hcol hinj
    (subApSnapCoeff_isLeastSquaresSol S A X b₁)).2.2
  refine ⟨hS, hS.l2_opNorm_eq_one, subApSnapSol_mul_right_eq S A hR rfl hinj b₂, hres0,
    fun i ↦ subApSnap_interp_apply_of_card_eq rfl idx hinj b₂ i,
    subApSnapSol_one_eq_deimProj idx (by rw [hSX]; exact isUnit_one) b₂⟩

end Witness

end Papers.arxiv_2510_04825
