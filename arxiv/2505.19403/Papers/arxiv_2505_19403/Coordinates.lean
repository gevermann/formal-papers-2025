module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camille Mondon, Huong Thi Trinh, Anne
   Ruiz-Gazen, Christine Thomas-Agnan, "ICS for complex data with application to outlier
   detection for density data", arXiv:2505.19403 (v1), https://arxiv.org/abs/2505.19403.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19403.WeightedCov
public import PaperLib.Statistics.Whitening.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Coordinate Representations, Matrix Equivalence, and Empirical ICS

Formalizes Section 2.3 ("Implementation") and the empirical ICS remark of
`arXiv:2505.19403v1` (`index.tex:640-735, 2068-2100`):

1. **Gram matrix and coordinate representations** (`index.tex:640-651`): `basisGram`, `coordVec`,
   the linear isometric equivalence `gramSqrtIso : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p)` given by
   `x ↦ G_B^{1/2} [x]_B`, coordinate matrices `basisCoordMatrix`, and the transformed bases
   `coordBasis`, `gramSqrtBasis`, `gramCoordBasis`, and `matrixBasis`.
2. **Coordinate equivalence of ICS**: four-way
   equivalence between solving `ICS(X, Cov_{w₁}^E, Cov_{w₂}^E)` in `E` and solving multivariate
   ICS in `ℝ^p` for `(G_B^{1/2} [H]_B, G_B^{1/2} [X]_B)`, `([H]_B, G_B [X]_B)`, and
   `(G_B [H]_B, [X]_B)` (`cor_coord_one_iff_two`, `cor_coord_two_iff_three`,
   `cor_coord_three_iff_four`, `cor_coord`, and `cor_coord_matrix`).
3. **Dual eigenbasis coordinate matrix** (`index.tex:707-710`):
   `dualEigenbasis_coordMatrix`, proving `[H^*]_B = ([H]_Bᵀ G_B)⁻¹`.
4. **Empirical ICS and empirical weighted covariance** (`index.tex:712-735`): using the canonical
   upstream empirical measure `TauCeti.Probability.empiricalFiniteMeasure`, establishes discrete
   covariance and weighted covariance formulas (`empirical_covOp_inner`,
   `mem_weightedCovDomain_empirical_iff`, `empirical_weightedCovOp_inner`, `empirical_cov4Op_inner`)
   and law-pushforward invariance (`weightedCovOp_eq_empirical_of_map`).

## Main declarations

- `Papers.arxiv_2505_19403.basisGram`
- `Papers.arxiv_2505_19403.coordVec`
- `Papers.arxiv_2505_19403.gramSqrtIso`
- `Papers.arxiv_2505_19403.basisCoordMatrix`
- `Papers.arxiv_2505_19403.matrixBasis`
- `Papers.arxiv_2505_19403.coordBasis`
- `Papers.arxiv_2505_19403.gramSqrtBasis`
- `Papers.arxiv_2505_19403.gramCoordBasis`
- `Papers.arxiv_2505_19403.inner_weightedCovOp_coord_eq`
- `Papers.arxiv_2505_19403.cor_coord`
- `Papers.arxiv_2505_19403.cor_coord_matrix`
- `Papers.arxiv_2505_19403.dualEigenbasis_coordMatrix`
- `Papers.arxiv_2505_19403.empirical_covOp_inner`
- `Papers.arxiv_2505_19403.mem_weightedCovDomain_empirical_iff`
- `Papers.arxiv_2505_19403.empirical_weightedCovOp_inner`
- `Papers.arxiv_2505_19403.empirical_cov4Op_inner`
- `Papers.arxiv_2505_19403.weightedCovOp_eq_empirical_of_map`

## Source correspondence

- Gram matrix and coordinate map (`index.tex:640-651`): `basisGram`, `basisGram_posDef`,
  `basisGram_isSymm`, `coordVec`, `gramSqrtIso`, `basisCoordMatrix`, `matrixBasis`, `coordBasis`,
  `gramSqrtBasis`, `gramCoordBasis`.
- `\label{cor-coord}`, `\label{eq-cor-coord}` (`index.tex:653-690, 2068-2100`):
  `inner_weightedCovOp_coord_eq`, `cor_coord_one_iff_two`, `cor_coord_two_iff_three`,
  `cor_coord_three_iff_four`, `cor_coord`, `cor_coord_matrix`.
- Dual basis matrix formula (`index.tex:707-710`):
  `transpose_basisCoordMatrix_mul_basisGram_mul_basisCoordMatrix`, `dualEigenbasis_coordMatrix`.
- Empirical ICS remark (`index.tex:712-735`): `empirical_covOp_inner`,
  `mem_weightedCovDomain_empirical_iff`, `empirical_weightedCovOp_inner`, `empirical_cov4Op_inner`,
  `weightedCovOp_eq_empirical_of_map`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped RealInnerProductSpace InnerProductSpace Matrix ENNReal

namespace Papers.arxiv_2505_19403

/-! ### 1. Gram Matrix and Coordinate Representations (`index.tex:640-651`) -/

section GramCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Gram matrix `G_B = (⟪B i, B j⟫)_{i,j}` of a basis `B : Module.Basis (Fin p) ℝ E`. -/
noncomputable def basisGram {p : ℕ} (B : Module.Basis (Fin p) ℝ E) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.gram ℝ B

theorem basisGram_def {p : ℕ} (B : Module.Basis (Fin p) ℝ E) :
    basisGram B = Matrix.gram ℝ B := (rfl)

@[simp, grind =]
theorem basisGram_apply {p : ℕ} (B : Module.Basis (Fin p) ℝ E) (i j : Fin p) :
    basisGram B i j = ⟪B i, B j⟫_ℝ := (rfl)

/-- The Gram matrix `basisGram B` is symmetric. -/
theorem basisGram_isSymm {p : ℕ} (B : Module.Basis (Fin p) ℝ E) : (basisGram B).IsSymm :=
  Matrix.isHermitian_gram ℝ B

/-- The Gram matrix `basisGram B` of any basis `B` is positive definite. -/
theorem basisGram_posDef {p : ℕ} (B : Module.Basis (Fin p) ℝ E) : (basisGram B).PosDef :=
  Matrix.posDef_gram_of_linearIndependent B.linearIndependent

theorem basisGram_det_pos {p : ℕ} (B : Module.Basis (Fin p) ℝ E) : 0 < (basisGram B).det :=
  (basisGram_posDef B).det_pos

theorem basisGram_det_ne_zero {p : ℕ} (B : Module.Basis (Fin p) ℝ E) : (basisGram B).det ≠ 0 :=
  (basisGram_det_pos B).ne'

/-- The coordinate linear equivalence `[·]_B : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p)` sending each
`x ∈ E` to its coordinate vector in the basis `B`. -/
noncomputable def coordVec {p : ℕ} (B : Module.Basis (Fin p) ℝ E) :
    E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
  B.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm

theorem coordVec_def {p : ℕ} (B : Module.Basis (Fin p) ℝ E) :
    coordVec B = B.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm := (rfl)

@[simp, grind =]
theorem coordVec_apply {p : ℕ} (B : Module.Basis (Fin p) ℝ E) (x : E) (i : Fin p) :
    coordVec B x i = B.repr x i := by
  simp [coordVec, Module.Basis.equivFun_apply]

@[simp, grind =]
theorem coordVec_symm_apply {p : ℕ} (B : Module.Basis (Fin p) ℝ E)
    (v : EuclideanSpace ℝ (Fin p)) :
    (coordVec B).symm v = ∑ i : Fin p, v i • B i := by
  simp [coordVec, Module.Basis.equivFun_symm_apply]

@[simp, grind =]
theorem coordVec_basis {p : ℕ} (B : Module.Basis (Fin p) ℝ E) (i : Fin p) :
    coordVec B (B i) = EuclideanSpace.basisFun (Fin p) ℝ i := by
  ext j
  simp [Finsupp.single_apply, eq_comm]

/-- Inner product in `E` expressed via coordinates in `B` and the Gram matrix `G_B`:
`⟪x, y⟫_E = [x]_Bᵀ G_B [y]_B`. -/
theorem inner_eq_dotProduct_basisGram_coordVec {p : ℕ} (B : Module.Basis (Fin p) ℝ E) (x y : E) :
    ⟪x, y⟫_ℝ = (coordVec B x).ofLp ⬝ᵥ (basisGram B) *ᵥ (coordVec B y).ofLp := by
  have hgram := Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) (v := B)
    (coordVec B x).ofLp (coordVec B y).ofLp
  have hcx : (coordVec B x).ofLp = fun i ↦ B.repr x i := by
    ext i
    exact coordVec_apply B x i
  have hcy : (coordVec B y).ofLp = fun i ↦ B.repr y i := by
    ext i
    exact coordVec_apply B y i
  have hx : ∑ i : Fin p, (coordVec B x).ofLp i • B i = x := by
    rw [hcx]
    exact B.sum_repr x
  have hy : ∑ i : Fin p, (coordVec B y).ofLp i • B i = y := by
    rw [hcy]
    exact B.sum_repr y
  rw [hx, hy] at hgram
  simpa [basisGram_def] using hgram.symm

/-- Inner product in `E` expressed using `Matrix.toEuclideanLin (basisGram B)`:
`⟪[x]_B, G_B [y]_B⟫_{ℝ^p} = ⟪x, y⟫_E`. -/
theorem inner_coordVec_toEuclideanLin_basisGram {p : ℕ} (B : Module.Basis (Fin p) ℝ E)
    (x y : E) :
    ⟪coordVec B x, (basisGram B).toEuclideanLin (coordVec B y)⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM,
    ← inner_eq_dotProduct_basisGram_coordVec]

private lemma covSqrt_basisGram_det_ne_zero {p : ℕ} (B : Module.Basis (Fin p) ℝ E) :
    (Matrix.covSqrt (basisGram B)).det ≠ 0 :=
  (basisGram_posDef B).posDef_covSqrt.det_pos.ne'

/-- The isometric coordinate equivalence `φ_B : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p)` given by
`x ↦ G_B^{1/2} [x]_B` (`index.tex:2070-2073`). -/
noncomputable def gramSqrtIso {p : ℕ} (B : Module.Basis (Fin p) ℝ E) :
    E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p) :=
  let S := Matrix.covSqrt (basisGram B)
  let f : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
    (coordVec B).trans (Matrix.toEuclideanCLE S (covSqrt_basisGram_det_ne_zero B)).toLinearEquiv
  f.isometryOfInner fun x y ↦ by
    have hS_symm : Sᴴ = S := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.isSymm_covSqrt (basisGram B)).eq
    have hS_sq : S * S = basisGram B := (basisGram_posDef B).posSemidef.covSqrt_mul_self
    have hf : ∀ z : E, f z = Matrix.toEuclideanCLM (𝕜 := ℝ) S (coordVec B z) := fun z ↦ by
      simp [f, Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLM_apply]
    rw [hf x, hf y, ← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
      hS_symm, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, hS_sq,
      Matrix.toEuclideanCLM_apply, inner_coordVec_toEuclideanLin_basisGram]

theorem gramSqrtIso_def {p : ℕ} (B : Module.Basis (Fin p) ℝ E) :
    ⇑(gramSqrtIso B) =
      fun x ↦ (Matrix.covSqrt (basisGram B)).toEuclideanLin (coordVec B x) := by
  funext x
  change (Matrix.toEuclideanCLE (Matrix.covSqrt (basisGram B)) (covSqrt_basisGram_det_ne_zero B))
    (coordVec B x) = _
  rw [Matrix.toEuclideanCLE_apply]

@[simp, grind =]
theorem gramSqrtIso_apply {p : ℕ} (B : Module.Basis (Fin p) ℝ E) (x : E) :
    gramSqrtIso B x = (Matrix.covSqrt (basisGram B)).toEuclideanLin (coordVec B x) := by
  change (Matrix.toEuclideanCLE (Matrix.covSqrt (basisGram B)) (covSqrt_basisGram_det_ne_zero B))
    (coordVec B x) = _
  rw [Matrix.toEuclideanCLE_apply]

theorem gramSqrtIso_symm_apply {p : ℕ} (B : Module.Basis (Fin p) ℝ E)
    (v : EuclideanSpace ℝ (Fin p)) :
    (gramSqrtIso B).symm v =
      (coordVec B).symm ((Matrix.covSqrt (basisGram B))⁻¹.toEuclideanLin v) := by
  change (coordVec B).symm
    ((Matrix.toEuclideanCLE (Matrix.covSqrt (basisGram B))
      (covSqrt_basisGram_det_ne_zero B)).symm v) = _
  rw [Matrix.toEuclideanCLE_symm_apply]

/-- The `(p × p)` coordinate matrix `[H]_B` whose columns are the coordinate vectors `[h_j]_B` of
a basis `H` with respect to `B` (`index.tex:686-688`). -/
noncomputable def basisCoordMatrix {p : ℕ} (B H : Module.Basis (Fin p) ℝ E) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ B.repr (H j) i

theorem basisCoordMatrix_def {p : ℕ} (B H : Module.Basis (Fin p) ℝ E) :
    basisCoordMatrix B H = Matrix.of fun i j ↦ B.repr (H j) i := (rfl)

@[simp, grind =]
theorem basisCoordMatrix_apply {p : ℕ} (B H : Module.Basis (Fin p) ℝ E) (i j : Fin p) :
    basisCoordMatrix B H i j = B.repr (H j) i := (rfl)

theorem basisCoordMatrix_eq_toMatrix {p : ℕ} (B H : Module.Basis (Fin p) ℝ E) :
    basisCoordMatrix B H = B.toMatrix H := by
  ext i j
  rw [basisCoordMatrix_apply, Module.Basis.toMatrix_apply]

/-- The coordinate matrix `[H]_B` of a basis `H` in a basis `B` is non-singular. -/
theorem isUnit_det_basisCoordMatrix {p : ℕ} (B H : Module.Basis (Fin p) ℝ E) :
    IsUnit (basisCoordMatrix B H).det := by
  rw [basisCoordMatrix_eq_toMatrix, ← Module.Basis.det_apply]
  exact B.isUnit_det H

theorem basisCoordMatrix_det_ne_zero {p : ℕ} (B H : Module.Basis (Fin p) ℝ E) :
    (basisCoordMatrix B H).det ≠ 0 :=
  (isUnit_det_basisCoordMatrix B H).ne_zero

/-- The basis of `EuclideanSpace ℝ (Fin p)` whose columns are the columns of an invertible
`(p × p)` matrix `M`. -/
noncomputable def matrixBasis {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (hM : IsUnit M.det) :
    Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)) :=
  (EuclideanSpace.basisFun (Fin p) ℝ).toBasis.map
    (Matrix.toEuclideanCLE M hM.ne_zero).toLinearEquiv

theorem matrixBasis_def {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (hM : IsUnit M.det) :
    matrixBasis M hM =
      (EuclideanSpace.basisFun (Fin p) ℝ).toBasis.map
        (Matrix.toEuclideanCLE M hM.ne_zero).toLinearEquiv := (rfl)

@[simp, grind =]
theorem matrixBasis_apply {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (hM : IsUnit M.det) (j : Fin p) :
    matrixBasis M hM j = M.toEuclideanLin (EuclideanSpace.basisFun (Fin p) ℝ j) := by
  simp [matrixBasis, Matrix.toEuclideanCLE_apply]

@[simp, grind =]
theorem basisMatrix_matrixBasis {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (hM : IsUnit M.det) :
    basisMatrix (matrixBasis M hM) = M := by
  ext i j
  rw [basisMatrix_apply, matrixBasis_apply, ← Matrix.toEuclideanCLM_apply,
    Matrix.toEuclideanCLM_apply_apply]
  simp [EuclideanSpace.basisFun_apply]

/-- The basis `[H]_B = ([h_1]_B, ..., [h_p]_B)` in `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def coordBasis {p : ℕ} (B H : Module.Basis (Fin p) ℝ E) :
    Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)) :=
  H.map (coordVec B)

theorem coordBasis_def {p : ℕ} (B H : Module.Basis (Fin p) ℝ E) :
    coordBasis B H = H.map (coordVec B) := (rfl)

@[simp, grind =]
theorem coordBasis_apply {p : ℕ} (B H : Module.Basis (Fin p) ℝ E) (j : Fin p) :
    coordBasis B H j = coordVec B (H j) := (rfl)

@[simp, grind =]
theorem basisMatrix_coordBasis {p : ℕ} (B H : Module.Basis (Fin p) ℝ E) :
    basisMatrix (coordBasis B H) = basisCoordMatrix B H := by
  ext i j
  simp [basisMatrix_apply, coordBasis_apply, coordVec_apply, basisCoordMatrix_apply]

theorem coordBasis_eq_matrixBasis {p : ℕ} (B H : Module.Basis (Fin p) ℝ E) :
    coordBasis B H = matrixBasis (basisCoordMatrix B H) (isUnit_det_basisCoordMatrix B H) := by
  ext j i
  rw [coordBasis_apply, coordVec_apply, matrixBasis_apply, ← Matrix.toEuclideanCLM_apply,
    Matrix.toEuclideanCLM_apply_apply]
  simp [EuclideanSpace.basisFun_apply]

/-- The basis `G_B^{1/2} [H]_B` in `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def gramSqrtBasis {p : ℕ} (B H : Module.Basis (Fin p) ℝ E) :
    Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)) :=
  H.map (gramSqrtIso B).toLinearEquiv

theorem gramSqrtBasis_def {p : ℕ} (B H : Module.Basis (Fin p) ℝ E) :
    gramSqrtBasis B H = H.map (gramSqrtIso B).toLinearEquiv := (rfl)

@[simp, grind =]
theorem gramSqrtBasis_apply {p : ℕ} (B H : Module.Basis (Fin p) ℝ E) (j : Fin p) :
    gramSqrtBasis B H j = gramSqrtIso B (H j) := (rfl)

@[simp, grind =]
theorem basisMatrix_gramSqrtBasis {p : ℕ} (B H : Module.Basis (Fin p) ℝ E) :
    basisMatrix (gramSqrtBasis B H) = Matrix.covSqrt (basisGram B) * basisCoordMatrix B H := by
  ext i j
  rw [basisMatrix_apply, gramSqrtBasis_apply, gramSqrtIso_apply, ← Matrix.toEuclideanCLM_apply,
    Matrix.toEuclideanCLM_apply_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coordVec_apply, basisCoordMatrix_apply]

/-- The basis `G_B [H]_B` in `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def gramCoordBasis {p : ℕ} (B H : Module.Basis (Fin p) ℝ E) :
    Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)) :=
  (coordBasis B H).map
    (Matrix.toEuclideanCLE (basisGram B) (basisGram_det_ne_zero B)).toLinearEquiv

theorem gramCoordBasis_def {p : ℕ} (B H : Module.Basis (Fin p) ℝ E) :
    gramCoordBasis B H =
      (coordBasis B H).map
        (Matrix.toEuclideanCLE (basisGram B) (basisGram_det_ne_zero B)).toLinearEquiv := (rfl)

@[simp, grind =]
theorem gramCoordBasis_apply {p : ℕ} (B H : Module.Basis (Fin p) ℝ E) (j : Fin p) :
    gramCoordBasis B H j = (basisGram B).toEuclideanLin (coordVec B (H j)) := by
  simp [gramCoordBasis, Matrix.toEuclideanCLE_apply]

@[simp, grind =]
theorem basisMatrix_gramCoordBasis {p : ℕ} (B H : Module.Basis (Fin p) ℝ E) :
    basisMatrix (gramCoordBasis B H) = basisGram B * basisCoordMatrix B H := by
  ext i j
  rw [basisMatrix_apply, gramCoordBasis_apply, ← Matrix.toEuclideanCLM_apply,
    Matrix.toEuclideanCLM_apply_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coordVec_apply, basisCoordMatrix_apply]

end GramCoordinates

/-! ### 2. Coordinate Equivalence Corollary (`cor-coord`, `eq-cor-coord`) -/

section CoordHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma toEuclideanCLE_covSqrt_adjoint {p : ℕ} (B : Module.Basis (Fin p) ℝ E) :
    ((Matrix.toEuclideanCLE (Matrix.covSqrt (basisGram B))
      (covSqrt_basisGram_det_ne_zero B) : EuclideanSpace ℝ (Fin p) ≃L[ℝ]
        EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) →L[ℝ]
          EuclideanSpace ℝ (Fin p)).adjoint =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.covSqrt (basisGram B)) := by
  rw [Matrix.coe_toEuclideanCLE, Matrix.adjoint_toEuclideanCLM,
    Matrix.conjTranspose_eq_transpose_of_trivial, (Matrix.isSymm_covSqrt (basisGram B)).eq]

private lemma toEuclideanCLE_basisGram_adjoint {p : ℕ} (B : Module.Basis (Fin p) ℝ E) :
    ((Matrix.toEuclideanCLE (basisGram B) (basisGram_det_ne_zero B) :
      EuclideanSpace ℝ (Fin p) ≃L[ℝ] EuclideanSpace ℝ (Fin p)) :
        EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)).adjoint =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (basisGram B) := by
  rw [Matrix.coe_toEuclideanCLE, Matrix.adjoint_toEuclideanCLM,
    Matrix.conjTranspose_eq_transpose_of_trivial, (basisGram_isSymm B).eq]

private lemma gramSqrt_comp_coordVec_eq_gram {p : ℕ} (B : Module.Basis (Fin p) ℝ E) (v : E) :
    (Matrix.toEuclideanCLE (Matrix.covSqrt (basisGram B)) (covSqrt_basisGram_det_ne_zero B))
      (gramSqrtIso B v) = (basisGram B).toEuclideanLin (coordVec B v) := by
  rw [gramSqrtIso_apply, Matrix.toEuclideanCLE_apply, ← Matrix.toEuclideanCLM_apply,
    ← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.mul_def, ← map_mul, (basisGram_posDef B).posSemidef.covSqrt_mul_self]

private lemma basisGram_comp_coordVec_eq_gram {p : ℕ} (B : Module.Basis (Fin p) ℝ E) (v : E) :
    (Matrix.toEuclideanCLE (basisGram B) (basisGram_det_ne_zero B)) (coordVec B v) =
      (basisGram B).toEuclideanLin (coordVec B v) := by
  rw [Matrix.toEuclideanCLE_apply]

end CoordHelpers

section CoordEquivalence

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private lemma mem_weightedCovDomain_gramSqrtIso {P : Measure Ω} [IsFiniteMeasure P] {p : ℕ}
    (B : Module.Basis (Fin p) ℝ E) {w : ℝ → ℝ} {X : Ω → E}
    (hX : X ∈ weightedCovDomain P E w) :
    (fun ω ↦ gramSqrtIso B (X ω)) ∈ weightedCovDomain P (EuclideanSpace ℝ (Fin p)) w :=
  (mem_weightedCovDomain_comp_isometry_iff (gramSqrtIso B)).mpr hX

private lemma mem_weightedCovDomain_coordVec {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    (B : Module.Basis (Fin p) ℝ E) {w : ℝ → ℝ} (hw : Measurable w) {X : Ω → E}
    (hX : X ∈ weightedCovDomain P E w) :
    (fun ω ↦ coordVec B (X ω)) ∈ weightedCovDomain P (EuclideanSpace ℝ (Fin p)) w := by
  let A := Matrix.toEuclideanCLE (Matrix.covSqrt (basisGram B)) (covSqrt_basisGram_det_ne_zero B)
  have hY2 : (fun ω ↦ gramSqrtIso B (X ω)) ∈
      weightedCovDomain P (EuclideanSpace ℝ (Fin p)) w :=
    mem_weightedCovDomain_gramSqrtIso B hX
  have heq : (fun ω ↦ coordVec B (X ω)) = fun ω ↦ A.symm (gramSqrtIso B (X ω)) + 0 := by
    funext ω
    rw [add_zero, gramSqrtIso_apply,
      ← Matrix.toEuclideanCLE_apply (Matrix.covSqrt (basisGram B))
        (covSqrt_basisGram_det_ne_zero B)]
    exact (A.symm_apply_apply (coordVec B (X ω))).symm
  rw [heq]
  exact (isAffineInvariant_iff _).mp (isAffineInvariant_weightedCovDomain hw) _ hY2 A.symm 0

/-- Bilinear-form chain `\label{eq-cor-coord}` (`index.tex:2091-2095`): for any measurable `w` and
`X ∈ weightedCovDomain P E w`, the four weighted covariance forms in `E` and `ℝ^p` agree. -/
theorem inner_weightedCovOp_coord_eq {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    (B : Module.Basis (Fin p) ℝ E) {w : ℝ → ℝ} (hw : Measurable w) {X : Ω → E}
    (hX : X ∈ weightedCovDomain P E w) (x y : E) :
    ⟪weightedCovOp P w X x, y⟫_ℝ =
      ⟪weightedCovOp P w (fun ω ↦ gramSqrtIso B (X ω)) (gramSqrtIso B x), gramSqrtIso B y⟫_ℝ ∧
    ⟪weightedCovOp P w (fun ω ↦ gramSqrtIso B (X ω)) (gramSqrtIso B x), gramSqrtIso B y⟫_ℝ =
      ⟪weightedCovOp P w (fun ω ↦ (basisGram B).toEuclideanLin (coordVec B (X ω))) (coordVec B x),
        coordVec B y⟫_ℝ ∧
    ⟪weightedCovOp P w (fun ω ↦ (basisGram B).toEuclideanLin (coordVec B (X ω))) (coordVec B x),
        coordVec B y⟫_ℝ =
      ⟪weightedCovOp P w (fun ω ↦ coordVec B (X ω)) ((basisGram B).toEuclideanLin (coordVec B x)),
        (basisGram B).toEuclideanLin (coordVec B y)⟫_ℝ := by
  have h12 : ⟪weightedCovOp P w X x, y⟫_ℝ =
      ⟪weightedCovOp P w (fun ω ↦ gramSqrtIso B (X ω)) (gramSqrtIso B x), gramSqrtIso B y⟫_ℝ := by
    rw [weightedCovOp_comp_isometry (gramSqrtIso B) hX, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    change ⟪weightedCovOp P w X x, y⟫_ℝ =
      ⟪gramSqrtIso B (weightedCovOp P w X ((gramSqrtIso B).symm (gramSqrtIso B x))),
        gramSqrtIso B y⟫_ℝ
    rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.inner_map_map]
  have hY2 : (fun ω ↦ gramSqrtIso B (X ω)) ∈
      weightedCovDomain P (EuclideanSpace ℝ (Fin p)) w :=
    mem_weightedCovDomain_gramSqrtIso B hX
  have hY4 : (fun ω ↦ coordVec B (X ω)) ∈
      weightedCovDomain P (EuclideanSpace ℝ (Fin p)) w :=
    mem_weightedCovDomain_coordVec B hw hX
  let A := Matrix.toEuclideanCLE (Matrix.covSqrt (basisGram B)) (covSqrt_basisGram_det_ne_zero B)
  have hAadj : A.toContinuousLinearMap.adjoint =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.covSqrt (basisGram B)) :=
    toEuclideanCLE_covSqrt_adjoint B
  have hAdj : ∀ u v : EuclideanSpace ℝ (Fin p),
      ⟪A.toContinuousLinearMap u, v⟫_ℝ =
        ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.covSqrt (basisGram B)) v⟫_ℝ :=
    fun u v ↦ by rw [← ContinuousLinearMap.adjoint_inner_right, hAadj]
  have hY3_eq : (fun ω ↦ (basisGram B).toEuclideanLin (coordVec B (X ω))) =
      fun ω ↦ A (gramSqrtIso B (X ω)) + 0 := by
    funext ω
    rw [add_zero]
    exact (gramSqrt_comp_coordVec_eq_gram B (X ω)).symm
  have h23 :
      ⟪weightedCovOp P w (fun ω ↦ gramSqrtIso B (X ω)) (gramSqrtIso B x), gramSqrtIso B y⟫_ℝ =
      ⟪weightedCovOp P w (fun ω ↦ (basisGram B).toEuclideanLin (coordVec B (X ω))) (coordVec B x),
        coordVec B y⟫_ℝ := by
    rw [hY3_eq, weightedCovOp_affine hY2 A 0, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hAadj, hAdj]
    have hAx : Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.covSqrt (basisGram B)) (coordVec B x) =
        gramSqrtIso B x := by
      rw [Matrix.toEuclideanCLM_apply, gramSqrtIso_apply]
    have hAy : Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.covSqrt (basisGram B)) (coordVec B y) =
        gramSqrtIso B y := by
      rw [Matrix.toEuclideanCLM_apply, gramSqrtIso_apply]
    rw [hAx, hAy]
  let G := Matrix.toEuclideanCLE (basisGram B) (basisGram_det_ne_zero B)
  have hGadj : G.toContinuousLinearMap.adjoint =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (basisGram B) :=
    toEuclideanCLE_basisGram_adjoint B
  have hGAdj : ∀ u v : EuclideanSpace ℝ (Fin p),
      ⟪G.toContinuousLinearMap u, v⟫_ℝ =
        ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (basisGram B) v⟫_ℝ :=
    fun u v ↦ by rw [← ContinuousLinearMap.adjoint_inner_right, hGadj]
  have hY3_eq' : (fun ω ↦ (basisGram B).toEuclideanLin (coordVec B (X ω))) =
      fun ω ↦ G (coordVec B (X ω)) + 0 := by
    funext ω
    rw [add_zero]
    exact (basisGram_comp_coordVec_eq_gram B (X ω)).symm
  have h34 :
      ⟪weightedCovOp P w (fun ω ↦ (basisGram B).toEuclideanLin (coordVec B (X ω))) (coordVec B x),
        coordVec B y⟫_ℝ =
      ⟪weightedCovOp P w (fun ω ↦ coordVec B (X ω)) ((basisGram B).toEuclideanLin (coordVec B x)),
        (basisGram B).toEuclideanLin (coordVec B y)⟫_ℝ := by
    rw [hY3_eq', weightedCovOp_affine hY4 G 0, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hGadj, hGAdj]
    simp only [Matrix.toEuclideanCLM_apply]
  exact ⟨h12, h23, h34⟩

/-- Equivalence `(1) ↔ (2)` of `\label{cor-coord}` (`index.tex:668-675`). -/
theorem cor_coord_one_iff_two {P : Measure Ω} [IsFiniteMeasure P] {p : ℕ}
    (B : Module.Basis (Fin p) ℝ E) {w₁ w₂ : ℝ → ℝ} {X : Ω → E}
    (hX : X ∈ weightedCovDomain P E w₁ ∩ weightedCovDomain P E w₂)
    (H : Module.Basis (Fin p) ℝ E) (Λ : Fin p → ℝ) :
    IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) X H Λ ↔
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ (Matrix.covSqrt (basisGram B)).toEuclideanLin (coordVec B (X ω)))
        (gramSqrtBasis B H) Λ := by
  have heq : (fun ω ↦ (Matrix.covSqrt (basisGram B)).toEuclideanLin (coordVec B (X ω))) =
      fun ω ↦ gramSqrtIso B (X ω) := by
    funext ω
    exact (gramSqrtIso_apply B (X ω)).symm
  rw [heq, gramSqrtBasis_def]
  exact isICSSolution_weightedCovOp_comp_isometry_iff (gramSqrtIso B) hX H Λ

/-- Equivalence `(2) ↔ (3)` of `\label{cor-coord}` (`index.tex:672-679`). -/
theorem cor_coord_two_iff_three {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    (B : Module.Basis (Fin p) ℝ E) {w₁ w₂ : ℝ → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    {X : Ω → E} (hX : X ∈ weightedCovDomain P E w₁ ∩ weightedCovDomain P E w₂)
    (H : Module.Basis (Fin p) ℝ E) (Λ : Fin p → ℝ) :
    IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ (Matrix.covSqrt (basisGram B)).toEuclideanLin (coordVec B (X ω)))
        (gramSqrtBasis B H) Λ ↔
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ (basisGram B).toEuclideanLin (coordVec B (X ω)))
        (coordBasis B H) Λ := by
  have h1 := fun j j' ↦ (inner_weightedCovOp_coord_eq B hw₁ hX.1 (H j) (H j')).2.1
  have h2 := fun j j' ↦ (inner_weightedCovOp_coord_eq B hw₂ hX.2 (H j) (H j')).2.1
  simp only [isICSSolution_iff, gramSqrtBasis_apply, coordBasis_apply]
  have heq : (fun ω ↦ (Matrix.covSqrt (basisGram B)).toEuclideanLin (coordVec B (X ω))) =
      fun ω ↦ gramSqrtIso B (X ω) := by
    funext ω
    exact (gramSqrtIso_apply B (X ω)).symm
  rw [heq]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact forall₂_congr fun j j' ↦ by rw [h1 j j']
  · exact forall₂_congr fun j j' ↦ by rw [h2 j j']

/-- Equivalence `(3) ↔ (4)` of `\label{cor-coord}` (`index.tex:676-683`). -/
theorem cor_coord_three_iff_four {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    (B : Module.Basis (Fin p) ℝ E) {w₁ w₂ : ℝ → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    {X : Ω → E} (hX : X ∈ weightedCovDomain P E w₁ ∩ weightedCovDomain P E w₂)
    (H : Module.Basis (Fin p) ℝ E) (Λ : Fin p → ℝ) :
    IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ (basisGram B).toEuclideanLin (coordVec B (X ω)))
        (coordBasis B H) Λ ↔
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ coordVec B (X ω))
        (gramCoordBasis B H) Λ := by
  have h1 := fun j j' ↦ (inner_weightedCovOp_coord_eq B hw₁ hX.1 (H j) (H j')).2.2
  have h2 := fun j j' ↦ (inner_weightedCovOp_coord_eq B hw₂ hX.2 (H j) (H j')).2.2
  simp only [isICSSolution_iff, coordBasis_apply, gramCoordBasis_apply]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact forall₂_congr fun j j' ↦ by rw [h1 j j']
  · exact forall₂_congr fun j j' ↦ by rw [h2 j j']

/-- Equivalence `(1) ↔ (3)` of `\label{cor-coord}`: coordinate-free ICS in `E` reduces to
multivariate ICS on `G_B [X]_B` with eigenbasis `[H]_B`. -/
theorem cor_coord_one_iff_three {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    (B : Module.Basis (Fin p) ℝ E) {w₁ w₂ : ℝ → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    {X : Ω → E} (hX : X ∈ weightedCovDomain P E w₁ ∩ weightedCovDomain P E w₂)
    (H : Module.Basis (Fin p) ℝ E) (Λ : Fin p → ℝ) :
    IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) X H Λ ↔
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ (basisGram B).toEuclideanLin (coordVec B (X ω)))
        (coordBasis B H) Λ :=
  (cor_coord_one_iff_two B hX H Λ).trans (cor_coord_two_iff_three B hw₁ hw₂ hX H Λ)

/-- Equivalence `(1) ↔ (4)` of `\label{cor-coord}`: coordinate-free ICS in `E` reduces to
multivariate ICS on `[X]_B` with eigenbasis `G_B [H]_B`. -/
theorem cor_coord_one_iff_four {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    (B : Module.Basis (Fin p) ℝ E) {w₁ w₂ : ℝ → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    {X : Ω → E} (hX : X ∈ weightedCovDomain P E w₁ ∩ weightedCovDomain P E w₂)
    (H : Module.Basis (Fin p) ℝ E) (Λ : Fin p → ℝ) :
    IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) X H Λ ↔
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ coordVec B (X ω))
        (gramCoordBasis B H) Λ :=
  (cor_coord_one_iff_three B hw₁ hw₂ hX H Λ).trans (cor_coord_three_iff_four B hw₁ hw₂ hX H Λ)

/-- **Four-way coordinate equivalence (`\label{cor-coord}`, `index.tex:653-690`)**:
solving `ICS(X, Cov_{w₁}^E, Cov_{w₂}^E)` in `E` is equivalent to each of the three multivariate
ICS formulations in `EuclideanSpace ℝ (Fin p)` with respect to any basis `B` of `E`. -/
theorem cor_coord {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    (B : Module.Basis (Fin p) ℝ E) {w₁ w₂ : ℝ → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    {X : Ω → E} (hX : X ∈ weightedCovDomain P E w₁ ∩ weightedCovDomain P E w₂)
    (H : Module.Basis (Fin p) ℝ E) (Λ : Fin p → ℝ) :
    [ IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) X H Λ,
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ (Matrix.covSqrt (basisGram B)).toEuclideanLin (coordVec B (X ω)))
        (gramSqrtBasis B H) Λ,
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ (basisGram B).toEuclideanLin (coordVec B (X ω)))
        (coordBasis B H) Λ,
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂)
        (fun ω ↦ coordVec B (X ω))
        (gramCoordBasis B H) Λ ].TFAE := by
  tfae_have 1 ↔ 2 := cor_coord_one_iff_two B hX H Λ
  tfae_have 2 ↔ 3 := cor_coord_two_iff_three B hw₁ hw₂ hX H Λ
  tfae_have 3 ↔ 4 := cor_coord_three_iff_four B hw₁ hw₂ hX H Λ
  tfae_finish

/-- Matrix characterization of `(1) ↔ (3)` in `\label{cor-coord}`: `(H, Λ)` solves
`ICS(X, Cov_{w₁}^E, Cov_{w₂}^E)` iff `Λ` is antitone and `[H]_B` simultaneously diagonalizes
the scatter matrices of `G_B [X]_B` in `ℝ^p`. -/
theorem cor_coord_matrix {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    (B : Module.Basis (Fin p) ℝ E) {w₁ w₂ : ℝ → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    {X : Ω → E} (hX : X ∈ weightedCovDomain P E w₁ ∩ weightedCovDomain P E w₂)
    (H : Module.Basis (Fin p) ℝ E) (Λ : Fin p → ℝ) :
    IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) X H Λ ↔
      Antitone Λ ∧
      (basisCoordMatrix B H)ᵀ *
        euclideanOpMatrix (weightedCovOp P w₁
          (fun ω ↦ (basisGram B).toEuclideanLin (coordVec B (X ω)))) *
        basisCoordMatrix B H = 1 ∧
      (basisCoordMatrix B H)ᵀ *
        euclideanOpMatrix (weightedCovOp P w₂
          (fun ω ↦ (basisGram B).toEuclideanLin (coordVec B (X ω)))) *
        basisCoordMatrix B H = Matrix.diagonal Λ := by
  rw [cor_coord_one_iff_three B hw₁ hw₂ hX H Λ, isICSSolution_euclidean_iff_matrix,
    basisMatrix_coordBasis]

end CoordEquivalence

/-! ### 3. Dual Eigenbasis Coordinate Matrix Formula (`index.tex:707-710`) -/

section DualCoordMatrix

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Matrix multiplication of coordinate matrices through the Gram matrix equals the matrix of
inner products: `([H]_Bᵀ G_B [H']_B)_{j, j'} = ⟪H j, H' j'⟫_E`. -/
theorem transpose_basisCoordMatrix_mul_basisGram_mul_basisCoordMatrix {p : ℕ}
    (B H H' : Module.Basis (Fin p) ℝ E) (j j' : Fin p) :
    ((basisCoordMatrix B H)ᵀ * basisGram B * basisCoordMatrix B H') j j' = ⟪H j, H' j'⟫_ℝ := by
  rw [inner_eq_dotProduct_basisGram_coordVec B (H j) (H' j'), Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, basisCoordMatrix_apply, coordVec_apply,
    dotProduct, Matrix.mulVec_apply, Matrix.row_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Any biorthogonal pair of bases `H, H'` satisfies `[H']_B = ([H]_Bᵀ G_B)⁻¹`. -/
theorem basisCoordMatrix_eq_inv_transpose_mul_basisGram_of_biorthogonal {p : ℕ}
    (B H H' : Module.Basis (Fin p) ℝ E)
    (hbio : ∀ j j' : Fin p, ⟪H j, H' j'⟫_ℝ = if j = j' then 1 else 0) :
    (basisCoordMatrix B H)ᵀ * basisGram B * basisCoordMatrix B H' = 1 ∧
      basisCoordMatrix B H' = ((basisCoordMatrix B H)ᵀ * basisGram B)⁻¹ := by
  have hmul : (basisCoordMatrix B H)ᵀ * basisGram B * basisCoordMatrix B H' = 1 := by
    ext j j'
    rw [transpose_basisCoordMatrix_mul_basisGram_mul_basisCoordMatrix, hbio j j', Matrix.one_apply]
  exact ⟨hmul, (Matrix.inv_eq_right_inv hmul).symm⟩

/-- **Dual eigenbasis coordinate matrix formula (`index.tex:707-710`)**:
identifying `H` and its dual basis `H^* = S₁[X] H` with `[H]_B` and `[H^*]_B`, we have
`([H]_Bᵀ G_B) [H^*]_B = 1` and `[H^*]_B = ([H]_Bᵀ G_B)⁻¹`. -/
theorem dualEigenbasis_coordMatrix [FiniteDimensional ℝ E] {p : ℕ}
    (B : Module.Basis (Fin p) ℝ E) {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hSymm : (S₁ X : E →ₗ[ℝ] E).IsSymmetric)
    (hICS : IsICSSolution S₁ S₂ X H Λ) (hUnit : IsUnit (S₁ X)) :
    (basisCoordMatrix B H)ᵀ * basisGram B *
        basisCoordMatrix B (dualEigenbasis (S₁ X) hUnit H) = 1 ∧
      basisCoordMatrix B (dualEigenbasis (S₁ X) hUnit H) =
        ((basisCoordMatrix B H)ᵀ * basisGram B)⁻¹ :=
  basisCoordMatrix_eq_inv_transpose_mul_basisGram_of_biorthogonal B H
    (dualEigenbasis (S₁ X) hUnit H) (inner_basis_dualEigenbasis hSymm hICS hUnit)

end DualCoordMatrix

/-! ### 4. Empirical ICS and Empirical Weighted Covariance (`index.tex:712-735`) -/

section EmpiricalICS

/-- Empirical centered covariance operator bilinear form (`index.tex:717-730`) with respect to
the canonical uniform empirical probability measure on `Fin n`:
`⟪Cov[x] u, v⟫ = n⁻¹ * ∑ i, ⟪x i - x̄, u⟫ * ⟪x i - x̄, v⟫`. -/
theorem empirical_covOp_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {n : ℕ} [NeZero n] (x : Fin n → E) (u v : E) :
    ⟪covOp (empiricalFiniteMeasure (id : Fin n → Fin n) : Measure (Fin n)) x u, v⟫_ℝ =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        ⟪x i - (n : ℝ)⁻¹ • ∑ k : Fin n, x k, u⟫_ℝ *
        ⟪x i - (n : ℝ)⁻¹ • ∑ k : Fin n, x k, v⟫_ℝ := by
  have hmean :
      ∫ i : Fin n, x i ∂(empiricalFiniteMeasure (id : Fin n → Fin n) : Measure (Fin n)) =
        (n : ℝ)⁻¹ • ∑ k : Fin n, x k := by
    rw [integral_empiricalFiniteMeasure_of_measurableSingletonClass, Fintype.card_fin]
    rfl
  rw [inner_covOp MemLp.of_discrete u v, hmean,
    integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  simp only [Fintype.card_fin, id_eq, smul_eq_mul]

/-- Every finite sample `x : Fin n → E` belongs to
`weightedCovDomain (empiricalFiniteMeasure id : Measure (Fin n)) E w` iff
`covOp (empiricalFiniteMeasure id : Measure (Fin n)) x` is invertible. -/
theorem mem_weightedCovDomain_empirical_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (w : ℝ → ℝ) (x : Fin n → E) :
    x ∈ weightedCovDomain
        (empiricalFiniteMeasure (id : Fin n → Fin n) : Measure (Fin n)) E w ↔
      IsUnit (covOp (empiricalFiniteMeasure (id : Fin n → Fin n) : Measure (Fin n)) x) := by
  rw [mem_weightedCovDomain_iff]
  exact ⟨fun h ↦ h.2.1, fun hUnit ↦ ⟨MemLp.of_discrete, hUnit, MemLp.of_discrete⟩⟩

/-- Empirical weighted covariance operator bilinear form (`index.tex:717-730`):
`⟪Cov_w[x] u, v⟫ = n⁻¹ * ∑ i, w(‖Cov[x]^{-1/2}(x_i - x̄)‖)^2 * ⟪x_i - x̄, u⟫ * ⟪x_i - x̄, v⟫`. -/
theorem empirical_weightedCovOp_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {n : ℕ} {w : ℝ → ℝ} (hw : Measurable w) {x : Fin n → E}
    (hx : x ∈ weightedCovDomain
      (empiricalFiniteMeasure (id : Fin n → Fin n) : Measure (Fin n)) E w) (u v : E) :
    ⟪weightedCovOp (empiricalFiniteMeasure (id : Fin n → Fin n) : Measure (Fin n)) w x u, v⟫_ℝ =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (w ‖(bilinOfCLM (covOp (empiricalFiniteMeasure (id : Fin n → Fin n) : Measure (Fin n))
            x)).metricChangeTransport (x i - (n : ℝ)⁻¹ • ∑ k : Fin n, x k)‖) ^ 2 *
          ⟪x i - (n : ℝ)⁻¹ • ∑ k : Fin n, x k, u⟫_ℝ *
          ⟪x i - (n : ℝ)⁻¹ • ∑ k : Fin n, x k, v⟫_ℝ := by
  have hmean :
      ∫ i : Fin n, x i ∂(empiricalFiniteMeasure (id : Fin n → Fin n) : Measure (Fin n)) =
        (n : ℝ)⁻¹ • ∑ k : Fin n, x k := by
    rw [integral_empiricalFiniteMeasure_of_measurableSingletonClass, Fintype.card_fin]
    rfl
  rw [inner_weightedCovOp hw hx u v, hmean,
    integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  simp only [Fintype.card_fin, id_eq, smul_eq_mul]

/-- Empirical fourth-order moment operator bilinear form (`\label{exm-cov4}`,
`index.tex:717-730`). -/
theorem empirical_cov4Op_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {n p : ℕ} [NeZero n] {x : Fin n → E}
    (hUnit : IsUnit
      (covOp (empiricalFiniteMeasure (id : Fin n → Fin n) : Measure (Fin n)) x))
    (u v : E) :
    ⟪cov4Op (empiricalFiniteMeasure (id : Fin n → Fin n) : Measure (Fin n)) p x u, v⟫_ℝ =
      ((p : ℝ) + 2)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖(bilinOfCLM (covOp (empiricalFiniteMeasure (id : Fin n → Fin n) : Measure (Fin n))
            x)).metricChangeTransport (x i - (n : ℝ)⁻¹ • ∑ k : Fin n, x k)‖ ^ 2 *
          ⟪x i - (n : ℝ)⁻¹ • ∑ k : Fin n, x k, u⟫_ℝ *
          ⟪x i - (n : ℝ)⁻¹ • ∑ k : Fin n, x k, v⟫_ℝ) := by
  have hmean :
      ∫ i : Fin n, x i ∂(empiricalFiniteMeasure (id : Fin n → Fin n) : Measure (Fin n)) =
        (n : ℝ)⁻¹ • ∑ k : Fin n, x k := by
    rw [integral_empiricalFiniteMeasure_of_measurableSingletonClass, Fintype.card_fin]
    rfl
  rw [inner_cov4Op MemLp.of_discrete hUnit u v, hmean,
    integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  simp only [Fintype.card_fin, id_eq, smul_eq_mul]

/-- Any random object `X : Ω → E` whose law is the canonical empirical distribution
`(empiricalFiniteMeasure x : Measure E)` has the same centered covariance and `w`-weighted
covariance operators as the finite sample `x : Fin n → E` under
`(empiricalFiniteMeasure id : Measure (Fin n))` (`index.tex:715-730`). -/
theorem weightedCovOp_eq_empirical_of_map {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {P : Measure Ω} {n : ℕ} {w : ℝ → ℝ}
    (hw : Measurable w) {x : Fin n → E} {X : Ω → E} (hmX : AEMeasurable X P)
    (hLaw : P.map X = (empiricalFiniteMeasure x : Measure E)) :
    covOp P X = covOp (empiricalFiniteMeasure (id : Fin n → Fin n) : Measure (Fin n)) x ∧
      weightedCovOp P w X =
        weightedCovOp (empiricalFiniteMeasure (id : Fin n → Fin n) : Measure (Fin n)) w x := by
  let P₀ : Measure (Fin n) := (empiricalFiniteMeasure (id : Fin n → Fin n) : Measure (Fin n))
  have hmap_emp : P₀.map x = (empiricalFiniteMeasure x : Measure E) := by
    have hm := map_empiricalFiniteMeasure (Measurable.of_discrete : Measurable x)
      (id : Fin n → Fin n)
    simpa [P₀, FiniteMeasure.toMeasure_map] using congrArg FiniteMeasure.toMeasure hm
  have hmap : P.map X = P₀.map x := hLaw.trans hmap_emp.symm
  have hcov : covOp P X = covOp P₀ x := by
    rw [covOp_def, hmap, ← covOp_def]
  have hmx : AEMeasurable x P₀ := (Measurable.of_discrete (f := x)).aemeasurable
  have hmean : ∫ t, X t ∂P = ∫ i, x i ∂P₀ := by
    calc ∫ t, X t ∂P = ∫ z : E, id z ∂(P.map X) :=
          (integral_map hmX aestronglyMeasurable_id).symm
      _ = ∫ z : E, id z ∂(P₀.map x) := by rw [hmap]
      _ = ∫ i, x i ∂P₀ := integral_map hmx aestronglyMeasurable_id
  let g : E → E := fun z ↦
    w ‖(bilinOfCLM (covOp P₀ x)).metricChangeTransport (z - ∫ i, x i ∂P₀)‖ •
      (z - ∫ i, x i ∂P₀)
  have hg : Measurable g := by
    have hsub : Measurable (fun z : E ↦ z - ∫ i, x i ∂P₀) :=
      (continuous_id.sub continuous_const).measurable
    have hnorm : Measurable (fun z : E ↦
        ‖(bilinOfCLM (covOp P₀ x)).metricChangeTransport (z - ∫ i, x i ∂P₀)‖) :=
      ((bilinOfCLM (covOp P₀ x)).metricChangeTransport.continuous.comp
        (continuous_id.sub continuous_const)).norm.measurable
    exact (hw.comp hnorm).smul hsub
  have h1 : weightedCenteredRV P w X = g ∘ X := by
    funext ω
    simp only [weightedCenteredRV_apply, Function.comp_apply, g, hcov, hmean]
  have h2 : weightedCenteredRV P₀ w x = g ∘ x := by
    funext i
    simp only [weightedCenteredRV_apply, Function.comp_apply, g]
  have hw_eq : weightedCovOp P w X = weightedCovOp P₀ w x := by
    rw [weightedCovOp_def, weightedCovOp_def, h1, h2,
      ← hg.aemeasurable.map_map_of_aemeasurable hmX, hmap,
      hg.aemeasurable.map_map_of_aemeasurable hmx]
  exact ⟨hcov, hw_eq⟩

end EmpiricalICS

end Papers.arxiv_2505_19403
