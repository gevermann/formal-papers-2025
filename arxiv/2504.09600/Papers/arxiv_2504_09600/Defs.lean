module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Phoebus Rosakis,
"Uniqueness for Some Mixed Problems of Nonlinear Elastostatics", arXiv:2504.09600 (v1),
https://arxiv.org/abs/2504.09600. Original paper copyright (c) 2025 Phoebus Rosakis,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv-2504.09600/README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Foundations of Mixed Boundary-Value Problems in Nonlinear Elastostatics

This module establishes the kinematic, constitutive, geometric, and boundary-value definitions
for mixed displacement/traction problems of nonlinear elastostatics in $\mathbb{R}^N$, together
with foundational geometric and kinematic boundary lemmas.

## Main declarations

- `Papers.«arxiv-2504.09600».linPos`, `Papers.«arxiv-2504.09600».orthPos`,
`Papers.«arxiv-2504.09600».cofactorMatrix`,
  `Papers.«arxiv-2504.09600».conformalSet`, `Papers.«arxiv-2504.09600».detLevelSet`:
  orientation-preserving matrices
  $\mathrm{Lin}_+$, proper rotations $\mathrm{Orth}_+$, the cofactor matrix
  $\mathrm{Cof}(F) = (\mathrm{adj}\, F)^{\mathsf{T}}$, conformal matrices $\mathcal{C}$, and
  determinant level sets $\mathcal{A}_J$.
- `Papers.«arxiv-2504.09600».deformationGradOn`, `Papers.«arxiv-2504.09600».matrixDiv`,
`Papers.«arxiv-2504.09600».IsStoredEnergy`,
  `Papers.«arxiv-2504.09600».piolaStress`: deformation gradient $\nabla y$ within a reference region
  $\Omega$,
  row-wise matrix divergence $\mathrm{div}\, M$, $C^2$ stored-energy regularity on
  $\mathrm{Lin}_+$, and the first Piola--Kirchhoff stress tensor $S(F) = DW(F)$.
- `Papers.«arxiv-2504.09600».IsRankOneConvexEnergy`,
`Papers.«arxiv-2504.09600».IsStrictRankOneConvexEnergy`,
  `Papers.«arxiv-2504.09600».IsConvexAt`, `Papers.«arxiv-2504.09600».IsStrictConvexAt`,
  `Papers.«arxiv-2504.09600».IsZeroBoundaryC1`,
  `Papers.«arxiv-2504.09600».IsQuasiconvexAt`, `Papers.«arxiv-2504.09600».IsStrictQuasiconvexAt`,
  `Papers.«arxiv-2504.09600».IsClassicalEquilibrium`: constitutive convexity/quasiconvexity
  conditions and
  classical elastostatic equilibrium on $\Omega$.
- `Papers.«arxiv-2504.09600».MixedBoundaryRegion`,
`Papers.«arxiv-2504.09600».MixedBoundaryRegion.surfaceMeasure`,
  `Papers.«arxiv-2504.09600».MixedBoundaryRegion.IsRegularBoundaryPt`,
  `Papers.«arxiv-2504.09600».MixedBoundaryRegion.IsAdmissibleMixedRegion`,
  `Papers.«arxiv-2504.09600».MixedBoundaryRegion.IsOriginPartitioned`: reference regions partitioned
  into
  Dirichlet ($\mathcal{D}$) and traction ($\mathcal{L}$) boundary parts, $C^1$ regular boundary
  points, piecewise-$C^1$ Gauss--Green admissibility, and the origin partition condition.
- `Papers.«arxiv-2504.09600».SolvesProblemA`, `Papers.«arxiv-2504.09600».dilatationEnergy`,
  `Papers.«arxiv-2504.09600».SolvesProblemB`: mixed displacement/dead-load traction problem and
  mixed
  displacement/Cauchy-pressure live-load problem for dilatations.
- `MixedBoundaryRegion.IsRegularBoundaryPt.norm_outwardNormal_eq_one`,
  `MixedBoundaryRegion.IsRegularBoundaryPt.inner_sub_outwardNormal_nonneg_of_starConvex`,
  `Papers.«arxiv-2504.09600».exists_vecMulVec_deformationGradOn_sub_of_eqOn_dirichlet`,
  `Papers.«arxiv-2504.09600».eq_linear_of_deformationGradOn_const_of_eqOn_dirichlet`: unit-normal
  normalization, star-shapedness normal inequality, rank-one boundary jump compatibility on
  $\mathcal{D}$, and constancy-to-linearity rigidity on admissible regions.

## Source correspondence

Corresponds to `UniquenessMixed.tex`:
- Section 2 (`\label{s2}`), `\label{d1}`, `\label{cleq}`: `Papers.«arxiv-2504.09600».linPos`,
  `Papers.«arxiv-2504.09600».IsStoredEnergy`, `Papers.«arxiv-2504.09600».piolaStress`,
  `Papers.«arxiv-2504.09600».IsRankOneConvexEnergy`,
  `Papers.«arxiv-2504.09600».IsStrictRankOneConvexEnergy`,
  `Papers.«arxiv-2504.09600».IsConvexAt`, `Papers.«arxiv-2504.09600».IsStrictConvexAt`,
  `Papers.«arxiv-2504.09600».IsZeroBoundaryC1`, `Papers.«arxiv-2504.09600».IsQuasiconvexAt`,
  `Papers.«arxiv-2504.09600».IsStrictQuasiconvexAt`,
  `Papers.«arxiv-2504.09600».IsClassicalEquilibrium`.
- Section 3 (`\label{s3}`), `\label{bcu}`, `\label{bcs}`, `\label{coo}`, `\label{r1D}`:
  `Papers.«arxiv-2504.09600».MixedBoundaryRegion`,
  `Papers.«arxiv-2504.09600».MixedBoundaryRegion.IsOriginPartitioned`,
  `Papers.«arxiv-2504.09600».SolvesProblemA`, `Papers.«arxiv-2504.09600».orthPos`,
  `Papers.«arxiv-2504.09600».exists_vecMulVec_deformationGradOn_sub_of_eqOn_dirichlet`,
  `Papers.«arxiv-2504.09600».eq_linear_of_deformationGradOn_const_of_eqOn_dirichlet`.
- Section 5 (`\label{s5}`), `\label{ph}`, `\label{bcup}`, `\label{bcsp}`:
  `Papers.«arxiv-2504.09600».cofactorMatrix`, `Papers.«arxiv-2504.09600».conformalSet`,
  `Papers.«arxiv-2504.09600».detLevelSet`,
  `Papers.«arxiv-2504.09600».dilatationEnergy`, `Papers.«arxiv-2504.09600».SolvesProblemB`.
-/

public section

namespace Papers.arxiv_2504_09600

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.Frobenius ContDiff ENNReal RealInnerProductSpace Gradient Topology

/-! ### Matrices and Constitutive Matrix Sets -/

/-- The set $\mathrm{Lin}_+$ of real $N \times N$ matrices with strictly positive determinant. -/
def linPos (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℝ) := {F | 0 < F.det}

theorem linPos_def (N : ℕ) : linPos N = {F | 0 < F.det} := by rfl

@[simp, grind =]
theorem mem_linPos_iff {N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ} :
    F ∈ linPos N ↔ 0 < F.det := by rfl

/-- The set $\mathrm{Lin}_+$ of positive-determinant matrices is open in
$\mathbb{R}^{N \times N}$. -/
theorem isOpen_linPos (N : ℕ) : IsOpen (linPos N) :=
  isOpen_lt continuous_const continuous_id.matrix_det

/-- The $N \times N$ identity matrix belongs to $\mathrm{Lin}_+$. -/
theorem one_mem_linPos (N : ℕ) : (1 : Matrix (Fin N) (Fin N) ℝ) ∈ linPos N := by simp

/-- The group $\mathrm{Orth}_+$ of proper orthogonal $N \times N$ real matrices
($R^{\mathsf{T}} R = I$ and $\det R = 1$). -/
def orthPos (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℝ) := {R | Rᵀ * R = 1 ∧ R.det = 1}

theorem orthPos_def (N : ℕ) : orthPos N = {R | Rᵀ * R = 1 ∧ R.det = 1} := by rfl

@[simp, grind =]
theorem mem_orthPos_iff {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ} :
    R ∈ orthPos N ↔ Rᵀ * R = 1 ∧ R.det = 1 := by rfl

/-- Membership in `orthPos N` coincides with membership in
`Matrix.specialUnitaryGroup (Fin N) ℝ`. -/
theorem mem_orthPos_iff_mem_specialUnitaryGroup {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ} :
    R ∈ orthPos N ↔ R ∈ Matrix.specialUnitaryGroup (Fin N) ℝ := by
  rw [mem_orthPos_iff, Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff',
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Every proper orthogonal matrix has positive determinant and hence belongs to `linPos N`. -/
theorem orthPos_subset_linPos (N : ℕ) : orthPos N ⊆ linPos N := fun _ hR ↦ by
  rw [mem_linPos_iff, hR.2]; exact zero_lt_one

/-- The $N \times N$ identity matrix belongs to `orthPos N`. -/
theorem one_mem_orthPos (N : ℕ) : (1 : Matrix (Fin N) (Fin N) ℝ) ∈ orthPos N := by simp

/-- Proper orthogonal matrices are closed under matrix multiplication. -/
theorem mul_mem_orthPos {N : ℕ} {Q R : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ orthPos N) (hR : R ∈ orthPos N) : Q * R ∈ orthPos N :=
  ⟨by rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q R, hQ.1, Matrix.one_mul,
        hR.1],
   by rw [Matrix.det_mul, hQ.2, hR.2, mul_one]⟩

/-- Right-orthogonality $R R^{\mathsf{T}} = I$ for any $R \in \mathrm{Orth}_+$. -/
theorem mul_transpose_of_mem_orthPos {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : R ∈ orthPos N) : R * Rᵀ = 1 :=
  mul_eq_one_comm.mp hR.1

/-- Proper orthogonal matrices are closed under transposition. -/
theorem transpose_mem_orthPos {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : R ∈ orthPos N) : Rᵀ ∈ orthPos N :=
  ⟨by simpa using mul_transpose_of_mem_orthPos hR, by rw [Matrix.det_transpose, hR.2]⟩

/-- The cofactor matrix $\mathrm{Cof}(F) = (\mathrm{adj}\, F)^{\mathsf{T}}$ of an $N \times N$ real
matrix $F$. -/
def cofactorMatrix {N : ℕ} (F : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  F.adjugateᵀ

theorem cofactorMatrix_def {N : ℕ} (F : Matrix (Fin N) (Fin N) ℝ) :
    cofactorMatrix F = F.adjugateᵀ := by rfl

@[simp, grind =]
theorem cofactorMatrix_apply {N : ℕ} (F : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    cofactorMatrix F i j = F.adjugate j i := by rfl

/-- The cofactor matrix of the identity matrix is the identity matrix. -/
@[simp]
theorem cofactorMatrix_one (N : ℕ) : cofactorMatrix (1 : Matrix (Fin N) (Fin N) ℝ) = 1 := by
  rw [cofactorMatrix_def, Matrix.adjugate_one, Matrix.transpose_one]

/-- For $F \in \mathrm{Lin}_+$, the cofactor matrix satisfies
$\mathrm{Cof}(F) = (\det F) F^{-\mathsf{T}}$. -/
theorem cofactorMatrix_eq_det_smul_inv_transpose {N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : F ∈ linPos N) : cofactorMatrix F = F.det • (F⁻¹)ᵀ := by
  have hdet : F.det ≠ 0 := (mem_linPos_iff.mp hF).ne'
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.transpose_smul, smul_smul,
    mul_inv_cancel₀ hdet, one_smul, cofactorMatrix_def]

/-- In dimension $N = 2$, `cofactorMatrix` agrees with `Matrix.cofactorFinTwo`. -/
theorem cofactorMatrix_eq_cofactorFinTwo (F : Matrix (Fin 2) (Fin 2) ℝ) :
    cofactorMatrix F = Matrix.cofactorFinTwo F :=
  (Matrix.cofactorFinTwo_eq_transpose_adjugate F).symm

/-- The set $\mathcal{C} = \{\delta R \mid \delta > 0,\; R \in \mathrm{Orth}_+\}$ of
orientation-preserving conformal $N \times N$ real matrices. -/
def conformalSet (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  {F | ∃ δ > (0 : ℝ), ∃ R ∈ orthPos N, F = δ • R}

theorem conformalSet_def (N : ℕ) :
    conformalSet N = {F | ∃ δ > (0 : ℝ), ∃ R ∈ orthPos N, F = δ • R} := by rfl

@[simp, grind =]
theorem mem_conformalSet_iff {N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ} :
    F ∈ conformalSet N ↔ ∃ δ > (0 : ℝ), ∃ R ∈ orthPos N, F = δ • R := by rfl

/-- Every conformal matrix in $\mathcal{C}$ has positive determinant and lies in
$\mathrm{Lin}_+$. -/
theorem conformalSet_subset_linPos (N : ℕ) : conformalSet N ⊆ linPos N := by
  rintro F ⟨δ, hδ, R, hR, rfl⟩
  rw [mem_linPos_iff, Matrix.det_smul, Fintype.card_fin, hR.2, mul_one]
  exact pow_pos hδ N

/-- The determinant level set $\mathcal{A}_J = \{F \in \mathrm{Lin}_+ \mid \det F = J\}$. -/
def detLevelSet (N : ℕ) (J : ℝ) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  {F ∈ linPos N | F.det = J}

theorem detLevelSet_def (N : ℕ) (J : ℝ) :
    detLevelSet N J = {F ∈ linPos N | F.det = J} := by rfl

@[simp, grind =]
theorem mem_detLevelSet_iff {N : ℕ} {J : ℝ} {F : Matrix (Fin N) (Fin N) ℝ} :
    F ∈ detLevelSet N J ↔ F ∈ linPos N ∧ F.det = J := by rfl

/-! ### Kinematics, Deformation Gradient on $\Omega$, Matrix Divergence, and Piola Stress -/

/-- The matrix representation of the Fréchet derivative of $y : \mathbb{R}^N \to \mathbb{R}^N$
within a reference set $\Omega \subseteq \mathbb{R}^N$ at $x$. -/
noncomputable def deformationGradOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.toEuclideanLin.symm (fderivWithin ℝ y Ω x).toLinearMap

theorem deformationGradOn_def {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    deformationGradOn Ω y x =
      Matrix.toEuclideanLin.symm (fderivWithin ℝ y Ω x).toLinearMap := by rfl

@[simp, grind =]
theorem deformationGradOn_toEuclideanLin_apply {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x v : EuclideanSpace ℝ (Fin N)) :
    (deformationGradOn Ω y x).toEuclideanLin v = fderivWithin ℝ y Ω x v :=
  LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply _) v

/-- At interior points of $\Omega$, `deformationGradOn Ω y x` coincides with the ambient Jacobian
matrix `Matrix.deformationMatrix y x`. -/
theorem deformationGradOn_eq_deformationMatrix_of_mem_interior {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ interior Ω) :
    deformationGradOn Ω y x = Matrix.deformationMatrix y x := by
  apply Matrix.toEuclideanLin.injective
  ext v
  rw [deformationGradOn_toEuclideanLin_apply, Matrix.deformationMatrix_mulVec,
    fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]

/-- If $y \in C^1(\Omega, \mathbb{R}^N)$ on a set $\Omega$ of unique differentiability, then
`deformationGradOn Ω y` is continuous on $\Omega$. -/
theorem continuousOn_deformationGradOn {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hΩ : UniqueDiffOn ℝ Ω) (hy : ContDiffOn ℝ 1 y Ω) :
    ContinuousOn (deformationGradOn Ω y) Ω := by
  let Φ : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) →ₗ[ℝ]
      Matrix (Fin N) (Fin N) ℝ :=
    { toFun := fun L ↦ Matrix.toEuclideanLin.symm L.toLinearMap
      map_add' := fun L₁ L₂ ↦ by simp
      map_smul' := fun c L ↦ by simp }
  exact Φ.continuous_of_finiteDimensional.comp_continuousOn
    (hy.continuousOn_fderivWithin hΩ le_rfl)

/-- The deformation gradient within $\Omega$ of the homogeneous linear map $w \mapsto F_0 w$ at a
point of unique differentiability is $F_0$. -/
theorem deformationGradOn_linear {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (F₀ : Matrix (Fin N) (Fin N) ℝ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : UniqueDiffWithinAt ℝ Ω x) :
    deformationGradOn Ω (fun w ↦ F₀.toEuclideanLin w) x = F₀ := by
  have hf : HasFDerivWithinAt (fun w ↦ F₀.toEuclideanLin w)
      (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) F₀) Ω x :=
    (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) F₀).hasFDerivWithinAt
  rw [deformationGradOn_def, hf.fderivWithin hx, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.toEuclideanLin.symm_apply_apply]

/-- The deformation gradient within $\Omega$ of the uniform dilatation $w \mapsto c w$ at a point of
unique differentiability is $c I$. -/
theorem deformationGradOn_smul_id {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (c : ℝ) {x : EuclideanSpace ℝ (Fin N)} (hx : UniqueDiffWithinAt ℝ Ω x) :
    deformationGradOn Ω (fun w ↦ c • w) x = c • 1 := by
  have hlin : (fun w : EuclideanSpace ℝ (Fin N) ↦ c • w) =
      fun w ↦ (c • (1 : Matrix (Fin N) (Fin N) ℝ)).toEuclideanLin w := by ext w i; simp
  rw [hlin, deformationGradOn_linear (c • 1) hx]

/-- Additivity of `deformationGradOn` for maps differentiable within $\Omega$ at a point of unique
differentiability. -/
theorem deformationGradOn_add {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {y₁ y₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin N)} (hx : UniqueDiffWithinAt ℝ Ω x)
    (hy₁ : DifferentiableWithinAt ℝ y₁ Ω x) (hy₂ : DifferentiableWithinAt ℝ y₂ Ω x) :
    deformationGradOn Ω (fun w ↦ y₁ w + y₂ w) x =
      deformationGradOn Ω y₁ x + deformationGradOn Ω y₂ x := by
  apply Matrix.toEuclideanLin.injective; ext v; simp [fderivWithin_fun_add hx hy₁ hy₂]

/-- Subtraction linearity of `deformationGradOn` for maps differentiable within $\Omega$ at a point
of unique differentiability. -/
theorem deformationGradOn_sub {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {y₁ y₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin N)} (hx : UniqueDiffWithinAt ℝ Ω x)
    (hy₁ : DifferentiableWithinAt ℝ y₁ Ω x) (hy₂ : DifferentiableWithinAt ℝ y₂ Ω x) :
    deformationGradOn Ω (fun w ↦ y₁ w - y₂ w) x =
      deformationGradOn Ω y₁ x - deformationGradOn Ω y₂ x := by
  apply Matrix.toEuclideanLin.injective; ext v; simp [fderivWithin_fun_sub hx hy₁ hy₂]

private noncomputable def matrixEntryCLM {N : ℕ} (i j : Fin N) :
    Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Row-wise divergence $(\mathrm{div}\, M)_i(x) = \sum_{j=0}^{N-1} \partial_j M_{ij}(x)$ of a
matrix field $M : \mathbb{R}^N \to \mathbb{R}^{N \times N}$. -/
noncomputable def matrixDiv {N : ℕ}
    (M : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin N, fderiv ℝ (fun w ↦ M w i j) x (EuclideanSpace.single j 1)

theorem matrixDiv_def {N : ℕ}
    (M : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    matrixDiv M x =
      WithLp.toLp 2 fun i ↦
        ∑ j : Fin N, fderiv ℝ (fun w ↦ M w i j) x (EuclideanSpace.single j 1) := by rfl

@[simp, grind =]
theorem matrixDiv_apply {N : ℕ}
    (M : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    matrixDiv M x i = ∑ j : Fin N, fderiv ℝ (fun w ↦ M w i j) x (EuclideanSpace.single j 1) := by
  rfl

/-- The row-wise divergence of a constant matrix field vanishes identically. -/
@[simp]
theorem matrixDiv_const {N : ℕ} (M₀ : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    matrixDiv (fun _ ↦ M₀) x = 0 := by ext i; simp

/-- Additivity of `matrixDiv` for matrix fields differentiable at $x$. -/
theorem matrixDiv_add {N : ℕ}
    {M₁ M₂ : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {x : EuclideanSpace ℝ (Fin N)}
    (hM₁ : DifferentiableAt ℝ M₁ x) (hM₂ : DifferentiableAt ℝ M₂ x) :
    matrixDiv (fun w ↦ M₁ w + M₂ w) x = matrixDiv M₁ x + matrixDiv M₂ x := by
  ext i
  simp only [matrixDiv_apply, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h₁ : DifferentiableAt ℝ (fun w ↦ M₁ w i j) x :=
    (matrixEntryCLM i j).differentiableAt.comp x hM₁
  have h₂ : DifferentiableAt ℝ (fun w ↦ M₂ w i j) x :=
    (matrixEntryCLM i j).differentiableAt.comp x hM₂
  have hfun : (fun w ↦ (M₁ w + M₂ w) i j) = fun w ↦ M₁ w i j + M₂ w i j := rfl
  rw [hfun, fderiv_fun_add h₁ h₂]; rfl

/-- Subtraction linearity of `matrixDiv` for matrix fields differentiable at $x$. -/
theorem matrixDiv_sub {N : ℕ}
    {M₁ M₂ : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {x : EuclideanSpace ℝ (Fin N)}
    (hM₁ : DifferentiableAt ℝ M₁ x) (hM₂ : DifferentiableAt ℝ M₂ x) :
    matrixDiv (fun w ↦ M₁ w - M₂ w) x = matrixDiv M₁ x - matrixDiv M₂ x := by
  ext i
  simp only [matrixDiv_apply, PiLp.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h₁ : DifferentiableAt ℝ (fun w ↦ M₁ w i j) x :=
    (matrixEntryCLM i j).differentiableAt.comp x hM₁
  have h₂ : DifferentiableAt ℝ (fun w ↦ M₂ w i j) x :=
    (matrixEntryCLM i j).differentiableAt.comp x hM₂
  have hfun : (fun w ↦ (M₁ w - M₂ w) i j) = fun w ↦ M₁ w i j - M₂ w i j := rfl
  rw [hfun, fderiv_fun_sub h₁ h₂]; rfl

/-- Constant scalar homogeneity of `matrixDiv`. -/
theorem matrixDiv_smul {N : ℕ} (c : ℝ)
    (M : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    matrixDiv (fun w ↦ c • M w) x = c • matrixDiv M x := by
  ext i
  simp only [matrixDiv_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change fderiv ℝ (c • fun w ↦ M w i j) x (EuclideanSpace.single j 1) =
    c * fderiv ℝ (fun w ↦ M w i j) x (EuclideanSpace.single j 1)
  rw [fderiv_const_smul_field]; simp

/-- Predicate asserting that $W : \mathbb{R}^{N \times N} \to \mathbb{R}$ is a $C^2$ stored-energy
function on $\mathrm{Lin}_+$. -/
def IsStoredEnergy {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 W (linPos N)

theorem isStoredEnergy_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ) :
    IsStoredEnergy W = ContDiffOn ℝ 2 W (linPos N) := by rfl

@[simp, grind =]
theorem isStoredEnergy_iff {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ} :
    IsStoredEnergy W ↔ ContDiffOn ℝ 2 W (linPos N) := by rfl

/-- The first Piola--Kirchhoff stress tensor $S(F) = DW(F)$ with entries
$S_{ij}(F) = DW(F)(e_i \otimes e_j)$. -/
noncomputable def piolaStress {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (F : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ W F (Matrix.single i j 1)

theorem piolaStress_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (F : Matrix (Fin N) (Fin N) ℝ) :
    piolaStress W F = Matrix.of fun i j ↦ fderiv ℝ W F (Matrix.single i j 1) := by rfl

@[simp, grind =]
theorem piolaStress_apply {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (F : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    piolaStress W F i j = fderiv ℝ W F (Matrix.single i j 1) := by rfl

/-- The Frobenius inner product $\langle S(F), H \rangle_{\mathrm{F}}$ equals the directional
Fréchet derivative $DW(F)[H]$ for every $F, H \in \mathbb{R}^{N \times N}$. -/
theorem frobInner_piolaStress_eq_fderiv {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (F H : Matrix (Fin N) (Fin N) ℝ) :
    Matrix.frobInner (piolaStress W F) H = fderiv ℝ W F H := by
  have hH : H = ∑ i : Fin N, ∑ j : Fin N, H i j • Matrix.single i j (1 : ℝ) := by
    ext i' j'; simp [Matrix.sum_apply, Matrix.single, ite_and]
  conv_rhs => rw [hH]
  rw [map_sum, Matrix.frobInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, piolaStress_apply, mul_comm]

/-- A $C^2$ stored-energy function $W$ is Fréchet differentiable at every $F \in \mathrm{Lin}_+$. -/
theorem hasFDerivAt_of_isStoredEnergy {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    (hW : IsStoredEnergy W) {F : Matrix (Fin N) (Fin N) ℝ} (hF : F ∈ linPos N) :
    HasFDerivAt W (fderiv ℝ W F) F :=
  ((hW.contDiffAt ((isOpen_linPos N).mem_nhds hF)).differentiableAt (by decide)).hasFDerivAt

/-- If $W \in C^2(\mathrm{Lin}_+, \mathbb{R})$, then its Piola stress $S = DW$ belongs to
$C^1(\mathrm{Lin}_+, \mathbb{R}^{N \times N})$. -/
theorem contDiffOn_piolaStress {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    (hW : IsStoredEnergy W) : ContDiffOn ℝ 1 (piolaStress W) (linPos N) := by
  have hfderiv := hW.fderivWithin (isOpen_linPos N).uniqueDiffOn (m := 1) (by norm_num)
  have heq : EqOn (fun F ↦ ∑ i : Fin N, ∑ j : Fin N,
      fderivWithin ℝ W (linPos N) F (Matrix.single i j 1) • Matrix.single i j (1 : ℝ))
      (piolaStress W) (linPos N) := by
    intro F hF
    dsimp only
    rw [fderivWithin_of_isOpen (isOpen_linPos N) hF]
    ext i' j'
    simp [Matrix.sum_apply, Matrix.single, ite_and]
  refine (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ?_).congr heq.symm
  exact (hfderiv.clm_apply contDiffOn_const).smul contDiffOn_const

/-- At any minimizer $F_0 \in \mathrm{Lin}_+$ of $W$ on $\mathrm{Lin}_+$, the Piola stress
$S(F_0)$ vanishes. -/
theorem piolaStress_eq_zero_of_isMinOn_linPos {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {F₀ : Matrix (Fin N) (Fin N) ℝ} (hF₀ : F₀ ∈ linPos N)
    (hmin : ∀ F ∈ linPos N, W F ≥ W F₀) :
    piolaStress W F₀ = 0 := by
  have hloc : IsLocalMin W F₀ := IsMinOn.isLocalMin hmin ((isOpen_linPos N).mem_nhds hF₀)
  have hf : fderiv ℝ W F₀ = 0 := hloc.fderiv_eq_zero
  ext i j; simp [piolaStress_apply, hf]

/-! ### Constitutive Convexity, Quasiconvexity, Equilibrium, and Mixed Boundary Problems -/

/-- Subgradient rank-one convexity of $W$ on $\mathrm{Lin}_+$:
$W(A) - W(F) \ge \langle S(F), A - F \rangle_{\mathrm{F}}$ whenever $A, F \in \mathrm{Lin}_+$
differ by a rank-one matrix $a \otimes b$. -/
def IsRankOneConvexEnergy {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ) : Prop :=
  ∀ A ∈ linPos N, ∀ F ∈ linPos N,
    (∃ a b : Fin N → ℝ, A - F = Matrix.vecMulVec a b) →
      W A - W F ≥ Matrix.frobInner (piolaStress W F) (A - F)

theorem isRankOneConvexEnergy_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ) :
    IsRankOneConvexEnergy W =
      (∀ A ∈ linPos N, ∀ F ∈ linPos N,
        (∃ a b : Fin N → ℝ, A - F = Matrix.vecMulVec a b) →
          W A - W F ≥ Matrix.frobInner (piolaStress W F) (A - F)) := by rfl

@[simp, grind =]
theorem isRankOneConvexEnergy_iff {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ} :
    IsRankOneConvexEnergy W ↔
      ∀ A ∈ linPos N, ∀ F ∈ linPos N,
        (∃ a b : Fin N → ℝ, A - F = Matrix.vecMulVec a b) →
          W A - W F ≥ Matrix.frobInner (piolaStress W F) (A - F) := by rfl

/-- Strict subgradient rank-one convexity of $W$ on $\mathrm{Lin}_+$:
$W(A) - W(F) > \langle S(F), A - F \rangle_{\mathrm{F}}$ whenever distinct
$A, F \in \mathrm{Lin}_+$ differ by a rank-one matrix $a \otimes b$. -/
def IsStrictRankOneConvexEnergy {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ) : Prop :=
  ∀ A ∈ linPos N, ∀ F ∈ linPos N, A ≠ F →
    (∃ a b : Fin N → ℝ, A - F = Matrix.vecMulVec a b) →
      W A - W F > Matrix.frobInner (piolaStress W F) (A - F)

theorem isStrictRankOneConvexEnergy_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ) :
    IsStrictRankOneConvexEnergy W =
      (∀ A ∈ linPos N, ∀ F ∈ linPos N, A ≠ F →
        (∃ a b : Fin N → ℝ, A - F = Matrix.vecMulVec a b) →
          W A - W F > Matrix.frobInner (piolaStress W F) (A - F)) := by rfl

@[simp, grind =]
theorem isStrictRankOneConvexEnergy_iff {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ} :
    IsStrictRankOneConvexEnergy W ↔
      ∀ A ∈ linPos N, ∀ F ∈ linPos N, A ≠ F →
        (∃ a b : Fin N → ℝ, A - F = Matrix.vecMulVec a b) →
          W A - W F > Matrix.frobInner (piolaStress W F) (A - F) := by rfl

/-- Strict rank-one convexity on $\mathrm{Lin}_+$ implies rank-one convexity on $\mathrm{Lin}_+$. -/
theorem IsStrictRankOneConvexEnergy.isRankOneConvexEnergy {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ} (hW : IsStrictRankOneConvexEnergy W) :
    IsRankOneConvexEnergy W := fun A hA F hF hab ↦ by
  rcases eq_or_ne A F with rfl | hne
  · simp
  · exact (hW A hA F hF hne hab).le

/-- $F_0 \in \mathrm{Lin}_+$ is a point of convexity of $W$ on $\mathrm{Lin}_+$ if
$W(A) - W(F_0) \ge \langle S(F_0), A - F_0 \rangle_{\mathrm{F}}$ for all $A \in \mathrm{Lin}_+$. -/
def IsConvexAt {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (F₀ : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  F₀ ∈ linPos N ∧ ∀ A ∈ linPos N, W A - W F₀ ≥ Matrix.frobInner (piolaStress W F₀) (A - F₀)

theorem isConvexAt_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (F₀ : Matrix (Fin N) (Fin N) ℝ) :
    IsConvexAt W F₀ =
      (F₀ ∈ linPos N ∧
        ∀ A ∈ linPos N, W A - W F₀ ≥ Matrix.frobInner (piolaStress W F₀) (A - F₀)) := by rfl

@[simp, grind =]
theorem isConvexAt_iff {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {F₀ : Matrix (Fin N) (Fin N) ℝ} :
    IsConvexAt W F₀ ↔
      F₀ ∈ linPos N ∧
        ∀ A ∈ linPos N, W A - W F₀ ≥ Matrix.frobInner (piolaStress W F₀) (A - F₀) := by rfl

/-- $F_0 \in \mathrm{Lin}_+$ is a point of strict convexity of $W$ on $\mathrm{Lin}_+$ if
$W(A) > W(F_0) + \langle S(F_0), A - F_0 \rangle_{\mathrm{F}}$ for all
$A \in \mathrm{Lin}_+ \setminus \{F_0\}$. -/
def IsStrictConvexAt {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (F₀ : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  F₀ ∈ linPos N ∧
    ∀ A ∈ linPos N, A ≠ F₀ → W A > W F₀ + Matrix.frobInner (piolaStress W F₀) (A - F₀)

theorem isStrictConvexAt_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (F₀ : Matrix (Fin N) (Fin N) ℝ) :
    IsStrictConvexAt W F₀ =
      (F₀ ∈ linPos N ∧
        ∀ A ∈ linPos N, A ≠ F₀ →
          W A > W F₀ + Matrix.frobInner (piolaStress W F₀) (A - F₀)) := by rfl

@[simp, grind =]
theorem isStrictConvexAt_iff {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {F₀ : Matrix (Fin N) (Fin N) ℝ} :
    IsStrictConvexAt W F₀ ↔
      F₀ ∈ linPos N ∧
        ∀ A ∈ linPos N, A ≠ F₀ →
          W A > W F₀ + Matrix.frobInner (piolaStress W F₀) (A - F₀) := by rfl

/-- Strict convexity of $W$ at $F_0$ implies convexity of $W$ at $F_0$. -/
theorem IsStrictConvexAt.isConvexAt {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {F₀ : Matrix (Fin N) (Fin N) ℝ} (hW : IsStrictConvexAt W F₀) :
    IsConvexAt W F₀ := by
  refine ⟨hW.1, fun A hA ↦ ?_⟩
  rcases eq_or_ne A F₀ with rfl | hne
  · simp
  · linarith [hW.2 A hA hne]

/-- Predicate for $C^1_0(\Omega, \mathbb{R}^N)$ test variations: $v \in C^1(\Omega, \mathbb{R}^N)$
vanishing identically on $\partial\Omega$. -/
def IsZeroBoundaryC1 {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) : Prop :=
  ContDiffOn ℝ 1 v Ω ∧ ∀ x ∈ frontier Ω, v x = 0

theorem isZeroBoundaryC1_def {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    IsZeroBoundaryC1 Ω v = (ContDiffOn ℝ 1 v Ω ∧ ∀ x ∈ frontier Ω, v x = 0) := by rfl

@[simp, grind =]
theorem isZeroBoundaryC1_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} :
    IsZeroBoundaryC1 Ω v ↔ ContDiffOn ℝ 1 v Ω ∧ ∀ x ∈ frontier Ω, v x = 0 := by rfl

/-- Quasiconvexity of $W$ at $F_0 \in \mathrm{Lin}_+$ over $\Omega$:
$\int_\Omega W(F_0 + \nabla v(x))\,dx \ge |\Omega| W(F_0)$ for every admissible variation
$v \in C^1_0(\Omega, \mathbb{R}^N)$ with $F_0 + \nabla v \in \mathrm{Lin}_+$ on $\Omega$. -/
def IsQuasiconvexAt {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (F₀ : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  F₀ ∈ linPos N ∧
    ∀ v, IsZeroBoundaryC1 Ω v →
      (∀ x ∈ Ω, F₀ + deformationGradOn Ω v x ∈ linPos N) →
        ∫ x in Ω, W (F₀ + deformationGradOn Ω v x) ≥ volume.real Ω * W F₀

theorem isQuasiconvexAt_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (F₀ : Matrix (Fin N) (Fin N) ℝ) :
    IsQuasiconvexAt W Ω F₀ =
      (F₀ ∈ linPos N ∧
        ∀ v, IsZeroBoundaryC1 Ω v →
          (∀ x ∈ Ω, F₀ + deformationGradOn Ω v x ∈ linPos N) →
            ∫ x in Ω, W (F₀ + deformationGradOn Ω v x) ≥ volume.real Ω * W F₀) := by rfl

@[simp, grind =]
theorem isQuasiconvexAt_iff {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {F₀ : Matrix (Fin N) (Fin N) ℝ} :
    IsQuasiconvexAt W Ω F₀ ↔
      F₀ ∈ linPos N ∧
        ∀ v, IsZeroBoundaryC1 Ω v →
          (∀ x ∈ Ω, F₀ + deformationGradOn Ω v x ∈ linPos N) →
            ∫ x in Ω, W (F₀ + deformationGradOn Ω v x) ≥ volume.real Ω * W F₀ := by rfl

/-- Strict quasiconvexity of $W$ at $F_0 \in \mathrm{Lin}_+$ over $\Omega$: strict inequality
$\int_\Omega W(F_0 + \nabla v(x))\,dx > |\Omega| W(F_0)$ holds for every nonzero admissible
variation $v \in C^1_0(\Omega, \mathbb{R}^N)$ with $F_0 + \nabla v \in \mathrm{Lin}_+$ on
$\Omega$. -/
def IsStrictQuasiconvexAt {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (F₀ : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  F₀ ∈ linPos N ∧
    ∀ v, IsZeroBoundaryC1 Ω v →
      (∀ x ∈ Ω, F₀ + deformationGradOn Ω v x ∈ linPos N) →
      (∃ x ∈ Ω, v x ≠ 0) →
        ∫ x in Ω, W (F₀ + deformationGradOn Ω v x) > volume.real Ω * W F₀

theorem isStrictQuasiconvexAt_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (F₀ : Matrix (Fin N) (Fin N) ℝ) :
    IsStrictQuasiconvexAt W Ω F₀ =
      (F₀ ∈ linPos N ∧
        ∀ v, IsZeroBoundaryC1 Ω v →
          (∀ x ∈ Ω, F₀ + deformationGradOn Ω v x ∈ linPos N) →
          (∃ x ∈ Ω, v x ≠ 0) →
            ∫ x in Ω, W (F₀ + deformationGradOn Ω v x) > volume.real Ω * W F₀) := by rfl

@[simp, grind =]
theorem isStrictQuasiconvexAt_iff {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {F₀ : Matrix (Fin N) (Fin N) ℝ} :
    IsStrictQuasiconvexAt W Ω F₀ ↔
      F₀ ∈ linPos N ∧
        ∀ v, IsZeroBoundaryC1 Ω v →
          (∀ x ∈ Ω, F₀ + deformationGradOn Ω v x ∈ linPos N) →
          (∃ x ∈ Ω, v x ≠ 0) →
            ∫ x in Ω, W (F₀ + deformationGradOn Ω v x) > volume.real Ω * W F₀ := by rfl

/-- Strict quasiconvexity of $W$ at $F_0$ over $\Omega$ implies quasiconvexity at $F_0$. -/
theorem IsStrictQuasiconvexAt.isQuasiconvexAt {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {F₀ : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsStrictQuasiconvexAt W Ω F₀) :
    IsQuasiconvexAt W Ω F₀ := by
  refine ⟨hW.1, fun v hv hlin ↦ ?_⟩
  by_cases hex : ∃ x ∈ Ω, v x ≠ 0
  · exact (hW.2 v hv hlin hex).le
  · push Not at hex
    have hv_cl : ∀ x ∈ closure Ω, v x = 0 := by
      rw [closure_eq_self_union_frontier]
      rintro x (hx | hx)
      · exact hex x hx
      · exact hv.2 x hx
    have hgrad_cl : ∀ x ∈ closure Ω, W (F₀ + deformationGradOn Ω v x) = W F₀ := fun x hx ↦ by
      have hf0 : fderivWithin ℝ v Ω x = 0 :=
        (fderivWithin_congr hex (hv_cl x hx)).trans (fderivWithin_const_apply 0)
      have h0 : deformationGradOn Ω v x = 0 := by rw [deformationGradOn_def, hf0]; simp
      rw [h0, add_zero]
    have hempty : (closure Ω)ᶜ ∩ Ω = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
      exact fun hnot hmem ↦ hnot (subset_closure hmem)
    have hnull : (volume.restrict Ω) (closure Ω)ᶜ = 0 := by
      rw [Measure.restrict_apply isClosed_closure.isOpen_compl.measurableSet, hempty,
        measure_empty]
    have hae_cl : ∀ᵐ x ∂volume.restrict Ω, x ∈ closure Ω := mem_ae_iff.mpr hnull
    have hae_eq :
        (fun x ↦ W (F₀ + deformationGradOn Ω v x)) =ᵐ[volume.restrict Ω] fun _ ↦ W F₀ :=
      hae_cl.mono hgrad_cl
    rw [integral_congr_ae hae_eq, setIntegral_const, smul_eq_mul]

/-- A classical elastostatic equilibrium on $\Omega$ is a deformation
$y \in C^2(\mathrm{int}\,\Omega, \mathbb{R}^N) \cap C^1(\Omega, \mathbb{R}^N)$ satisfying
$\nabla y \in \mathrm{Lin}_+$ on $\Omega$ and $\mathrm{div}\, S(\nabla y) = 0$ on
$\mathrm{int}\,\Omega$. -/
def IsClassicalEquilibrium {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) : Prop :=
  ContDiffOn ℝ 2 y (interior Ω) ∧
    ContDiffOn ℝ 1 y Ω ∧
    (∀ x ∈ Ω, deformationGradOn Ω y x ∈ linPos N) ∧
    ∀ x ∈ interior Ω, matrixDiv (fun w ↦ piolaStress W (deformationGradOn Ω y w)) x = 0

theorem isClassicalEquilibrium_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    IsClassicalEquilibrium W Ω y =
      (ContDiffOn ℝ 2 y (interior Ω) ∧ ContDiffOn ℝ 1 y Ω ∧
        (∀ x ∈ Ω, deformationGradOn Ω y x ∈ linPos N) ∧
        ∀ x ∈ interior Ω,
          matrixDiv (fun w ↦ piolaStress W (deformationGradOn Ω y w)) x = 0) := by rfl

@[simp, grind =]
theorem isClassicalEquilibrium_iff {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} :
    IsClassicalEquilibrium W Ω y ↔
      ContDiffOn ℝ 2 y (interior Ω) ∧ ContDiffOn ℝ 1 y Ω ∧
        (∀ x ∈ Ω, deformationGradOn Ω y x ∈ linPos N) ∧
        ∀ x ∈ interior Ω,
          matrixDiv (fun w ↦ piolaStress W (deformationGradOn Ω y w)) x = 0 := by rfl

/-! ### Mixed Boundary Regions, Admissibility, and the Partition Condition -/

/-- A reference region in $\mathbb{R}^N$ equipped with a boundary partition into displacement
(Dirichlet) and traction parts together with an outward normal vector field. -/
@[ext]
structure MixedBoundaryRegion (N : ℕ) where
  /-- The reference region $\Omega \subseteq \mathbb{R}^N$. -/
  region : Set (EuclideanSpace ℝ (Fin N))
  /-- The displacement (Dirichlet) boundary subset $\mathcal{D} \subseteq \partial\Omega$. -/
  dirichletPart : Set (EuclideanSpace ℝ (Fin N))
  /-- The traction boundary subset $\mathcal{L} \subseteq \partial\Omega$. -/
  tractionPart : Set (EuclideanSpace ℝ (Fin N))
  /-- The outward normal vector field $n : \mathbb{R}^N \to \mathbb{R}^N$. -/
  outwardNormal : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)

/-- Every ambient dimension $N$ admits distinct `MixedBoundaryRegion` structures. -/
instance instNontrivialMixedBoundaryRegion (N : ℕ) : Nontrivial (MixedBoundaryRegion N) :=
  ⟨⟨∅, ∅, ∅, 0⟩, ⟨univ, ∅, ∅, 0⟩, fun h ↦ by
    have hset : (∅ : Set (EuclideanSpace ℝ (Fin N))) = univ :=
      congrArg MixedBoundaryRegion.region h
    exact notMem_empty (0 : EuclideanSpace ℝ (Fin N)) (hset.symm ▸ mem_univ 0)⟩

private lemma eventually_lt_zero_of_hasFDerivAt_neg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ : E → ℝ} {L : E →L[ℝ] ℝ} {x v : E}
    (hρ : HasFDerivAt ρ L x) (hρx : ρ x = 0) (hLv : L v < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ρ (x + t • v) < 0 := by
  let c : ℝ := (-L v) / (2 * (‖v‖ + 1))
  have hc : 0 < c := div_pos (neg_pos.mpr hLv) (by positivity)
  have hcont : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
  have h0 : x + (0 : ℝ) • v = x := by simp
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ‖ρ (x + t • v) - ρ x - L (x + t • v - x)‖ ≤
      c * ‖x + t • v - x‖ :=
    (hcont.tendsto' 0 x h0).eventually ((hasFDerivAt_iff_isLittleO.mp hρ).bound hc)
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t ht ht0
  have ht_pos : 0 < t := ht0
  have hsub : x + t • v - x = t • v := add_sub_cancel_left x (t • v)
  rw [hρx, sub_zero, hsub, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht_pos.le,
    Real.norm_eq_abs] at ht
  have hbound : ρ (x + t • v) - t * L v ≤ c * (t * ‖v‖) := (le_abs_self _).trans ht
  have hc_mul : c * (t * ‖v‖) ≤ t * (-L v / 2) := by
    have h1 : ‖v‖ ≤ ‖v‖ + 1 := le_add_of_nonneg_right zero_le_one
    have h2 : c * (‖v‖ + 1) = -L v / 2 := by
      dsimp only [c]
      have hne : ‖v‖ + 1 ≠ 0 := by positivity
      field_simp
    nlinarith
  nlinarith [mul_neg_of_pos_of_neg ht_pos hLv]

namespace MixedBoundaryRegion

/-- The $(N - 1)$-dimensional Euclidean Hausdorff surface measure restricted to $\partial\Omega$. -/
noncomputable def surfaceMeasure {N : ℕ} (R : MixedBoundaryRegion N) :
    Measure (EuclideanSpace ℝ (Fin N)) :=
  (μHE[N - 1] : Measure (EuclideanSpace ℝ (Fin N))).restrict (frontier R.region)

theorem surfaceMeasure_def {N : ℕ} (R : MixedBoundaryRegion N) :
    R.surfaceMeasure =
      (μHE[N - 1] : Measure (EuclideanSpace ℝ (Fin N))).restrict (frontier R.region) := by rfl

/-- A point $x$ is a $C^1$ regular boundary point of $R$ if locally around $x$ the region $\Omega$
is the sublevel set $\{\rho \le 0\}$ of a $C^1$ defining function $\rho$ with $\rho(x) = 0$,
$\nabla\rho(x) \ne 0$, and outward unit normal $n(x) = \|\nabla\rho(x)\|^{-1} \nabla\rho(x)$. -/
def IsRegularBoundaryPt {N : ℕ} (R : MixedBoundaryRegion N)
    (x : EuclideanSpace ℝ (Fin N)) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ ρ : EuclideanSpace ℝ (Fin N) → ℝ,
    ContDiffOn ℝ 1 ρ U ∧ (∀ y ∈ U, y ∈ R.region ↔ ρ y ≤ 0) ∧
      ρ x = 0 ∧ ∇ ρ x ≠ 0 ∧ R.outwardNormal x = ‖∇ ρ x‖⁻¹ • ∇ ρ x

theorem isRegularBoundaryPt_def {N : ℕ} (R : MixedBoundaryRegion N)
    (x : EuclideanSpace ℝ (Fin N)) :
    R.IsRegularBoundaryPt x =
      (∃ U ∈ 𝓝 x, ∃ ρ : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiffOn ℝ 1 ρ U ∧ (∀ y ∈ U, y ∈ R.region ↔ ρ y ≤ 0) ∧
          ρ x = 0 ∧ ∇ ρ x ≠ 0 ∧ R.outwardNormal x = ‖∇ ρ x‖⁻¹ • ∇ ρ x) := by rfl

@[simp, grind =]
theorem isRegularBoundaryPt_iff {N : ℕ} {R : MixedBoundaryRegion N}
    {x : EuclideanSpace ℝ (Fin N)} :
    R.IsRegularBoundaryPt x ↔
      ∃ U ∈ 𝓝 x, ∃ ρ : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiffOn ℝ 1 ρ U ∧ (∀ y ∈ U, y ∈ R.region ↔ ρ y ≤ 0) ∧
          ρ x = 0 ∧ ∇ ρ x ≠ 0 ∧ R.outwardNormal x = ‖∇ ρ x‖⁻¹ • ∇ ρ x := by rfl

/-- Piecewise-$C^1$ Gauss--Green admissibility of a mixed boundary region $R$ in $\mathbb{R}^N$:
$\Omega$ is compact with nonempty connected interior, $\overline{\mathrm{int}\,\Omega} = \Omega$,
and unique differentiability on $\Omega$, $|\partial\Omega| = 0$,
$\partial\Omega = \mathcal{D} \sqcup \mathcal{L}$ with measurable $\mathcal{D}$ having nonempty
relative interior $\mathcal{D} \setminus \overline{\mathcal{L}}$ and dense regular Dirichlet
points, finite surface measure, $\mathcal{H}^{N-1}$-a.e. $C^1$ boundary regularity, and the
Gauss--Green divergence theorem for vector fields continuous on $\Omega$ and $C^1$ with bounded
divergence on $\mathrm{int}\,\Omega$. -/
def IsAdmissibleMixedRegion {N : ℕ} (R : MixedBoundaryRegion N) : Prop :=
  1 ≤ N ∧ IsCompact R.region ∧ (interior R.region).Nonempty ∧ IsConnected (interior R.region) ∧
  closure (interior R.region) = R.region ∧ UniqueDiffOn ℝ R.region ∧
  volume (frontier R.region) = 0 ∧ R.dirichletPart ∪ R.tractionPart = frontier R.region ∧
  Disjoint R.dirichletPart R.tractionPart ∧ MeasurableSet R.dirichletPart ∧
  (R.dirichletPart \ closure R.tractionPart).Nonempty ∧ IsFiniteMeasure R.surfaceMeasure ∧
  Measurable R.outwardNormal ∧
  (∀ᵐ x ∂R.surfaceMeasure,
    (x ∈ R.dirichletPart \ closure R.tractionPart ∨
      x ∈ R.tractionPart \ closure R.dirichletPart) ∧ R.IsRegularBoundaryPt x) ∧
  R.dirichletPart ⊆
    closure {x ∈ R.dirichletPart \ closure R.tractionPart | R.IsRegularBoundaryPt x} ∧
  (∀ V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
    ContinuousOn V R.region → ContDiffOn ℝ 1 V (interior R.region) →
    (∃ C : ℝ, ∀ x ∈ interior R.region, ‖fderivDivergence V x‖ ≤ C) →
    IntegrableOn (fderivDivergence V) R.region volume ∧
    IntegrableOn (fun x ↦ ⟪V x, R.outwardNormal x⟫_ℝ) (frontier R.region) R.surfaceMeasure ∧
    ∫ x in R.region, fderivDivergence V x =
      ∫ x in frontier R.region, ⟪V x, R.outwardNormal x⟫_ℝ ∂R.surfaceMeasure)

theorem isAdmissibleMixedRegion_def {N : ℕ} (R : MixedBoundaryRegion N) :
    R.IsAdmissibleMixedRegion =
      (1 ≤ N ∧ IsCompact R.region ∧ (interior R.region).Nonempty ∧
      IsConnected (interior R.region) ∧ closure (interior R.region) = R.region ∧
      UniqueDiffOn ℝ R.region ∧ volume (frontier R.region) = 0 ∧
      R.dirichletPart ∪ R.tractionPart = frontier R.region ∧
      Disjoint R.dirichletPart R.tractionPart ∧ MeasurableSet R.dirichletPart ∧
      (R.dirichletPart \ closure R.tractionPart).Nonempty ∧ IsFiniteMeasure R.surfaceMeasure ∧
      Measurable R.outwardNormal ∧
      (∀ᵐ x ∂R.surfaceMeasure,
        (x ∈ R.dirichletPart \ closure R.tractionPart ∨
          x ∈ R.tractionPart \ closure R.dirichletPart) ∧ R.IsRegularBoundaryPt x) ∧
      R.dirichletPart ⊆
        closure {x ∈ R.dirichletPart \ closure R.tractionPart | R.IsRegularBoundaryPt x} ∧
      (∀ V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
        ContinuousOn V R.region → ContDiffOn ℝ 1 V (interior R.region) →
        (∃ C : ℝ, ∀ x ∈ interior R.region, ‖fderivDivergence V x‖ ≤ C) →
        IntegrableOn (fderivDivergence V) R.region volume ∧
        IntegrableOn (fun x ↦ ⟪V x, R.outwardNormal x⟫_ℝ) (frontier R.region) R.surfaceMeasure ∧
        ∫ x in R.region, fderivDivergence V x =
          ∫ x in frontier R.region, ⟪V x, R.outwardNormal x⟫_ℝ ∂R.surfaceMeasure)) := by rfl

@[simp, grind =]
theorem isAdmissibleMixedRegion_iff {N : ℕ} {R : MixedBoundaryRegion N} :
    R.IsAdmissibleMixedRegion ↔
      1 ≤ N ∧ IsCompact R.region ∧ (interior R.region).Nonempty ∧
      IsConnected (interior R.region) ∧ closure (interior R.region) = R.region ∧
      UniqueDiffOn ℝ R.region ∧ volume (frontier R.region) = 0 ∧
      R.dirichletPart ∪ R.tractionPart = frontier R.region ∧
      Disjoint R.dirichletPart R.tractionPart ∧ MeasurableSet R.dirichletPart ∧
      (R.dirichletPart \ closure R.tractionPart).Nonempty ∧ IsFiniteMeasure R.surfaceMeasure ∧
      Measurable R.outwardNormal ∧
      (∀ᵐ x ∂R.surfaceMeasure,
        (x ∈ R.dirichletPart \ closure R.tractionPart ∨
          x ∈ R.tractionPart \ closure R.dirichletPart) ∧ R.IsRegularBoundaryPt x) ∧
      R.dirichletPart ⊆
        closure {x ∈ R.dirichletPart \ closure R.tractionPart | R.IsRegularBoundaryPt x} ∧
      (∀ V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
        ContinuousOn V R.region → ContDiffOn ℝ 1 V (interior R.region) →
        (∃ C : ℝ, ∀ x ∈ interior R.region, ‖fderivDivergence V x‖ ≤ C) →
        IntegrableOn (fderivDivergence V) R.region volume ∧
        IntegrableOn (fun x ↦ ⟪V x, R.outwardNormal x⟫_ℝ) (frontier R.region) R.surfaceMeasure ∧
        ∫ x in R.region, fderivDivergence V x =
          ∫ x in frontier R.region, ⟪V x, R.outwardNormal x⟫_ℝ ∂R.surfaceMeasure) := by rfl

/-- Ambient dimension bound $1 \le N$ for an admissible mixed region. -/
theorem IsAdmissibleMixedRegion.one_le_dim {N : ℕ} {R : MixedBoundaryRegion N}
    (hR : R.IsAdmissibleMixedRegion) : 1 ≤ N := hR.1

/-- Compactness of $\Omega$ for an admissible mixed region. -/
theorem IsAdmissibleMixedRegion.isCompact_region {N : ℕ} {R : MixedBoundaryRegion N}
    (hR : R.IsAdmissibleMixedRegion) : IsCompact R.region := hR.2.1

/-- Nonemptiness of $\mathrm{int}\,\Omega$ for an admissible mixed region. -/
theorem IsAdmissibleMixedRegion.interior_nonempty {N : ℕ} {R : MixedBoundaryRegion N}
    (hR : R.IsAdmissibleMixedRegion) : (interior R.region).Nonempty := hR.2.2.1

/-- Connectedness of $\mathrm{int}\,\Omega$ for an admissible mixed region. -/
theorem IsAdmissibleMixedRegion.isConnected_interior {N : ℕ} {R : MixedBoundaryRegion N}
    (hR : R.IsAdmissibleMixedRegion) : IsConnected (interior R.region) := hR.2.2.2.1

/-- Regular-closedness $\overline{\mathrm{int}\,\Omega} = \Omega$ for an admissible mixed region. -/
theorem IsAdmissibleMixedRegion.closure_interior_eq {N : ℕ} {R : MixedBoundaryRegion N}
    (hR : R.IsAdmissibleMixedRegion) : closure (interior R.region) = R.region := hR.2.2.2.2.1

/-- Unique differentiability on $\Omega$ for an admissible mixed region. -/
theorem IsAdmissibleMixedRegion.uniqueDiffOn_region {N : ℕ} {R : MixedBoundaryRegion N}
    (hR : R.IsAdmissibleMixedRegion) : UniqueDiffOn ℝ R.region := hR.2.2.2.2.2.1

/-- Vanishing Lebesgue volume of $\partial\Omega$ for an admissible mixed region. -/
theorem IsAdmissibleMixedRegion.volume_frontier_eq_zero {N : ℕ} {R : MixedBoundaryRegion N}
    (hR : R.IsAdmissibleMixedRegion) : volume (frontier R.region) = 0 := hR.2.2.2.2.2.2.1

/-- Boundary decomposition $\mathcal{D} \cup \mathcal{L} = \partial\Omega$. -/
theorem IsAdmissibleMixedRegion.dirichletPart_union_tractionPart {N : ℕ}
    {R : MixedBoundaryRegion N} (hR : R.IsAdmissibleMixedRegion) :
    R.dirichletPart ∪ R.tractionPart = frontier R.region := hR.2.2.2.2.2.2.2.1

/-- Disjointness of $\mathcal{D}$ and $\mathcal{L}$ for an admissible mixed region. -/
theorem IsAdmissibleMixedRegion.disjoint_dirichletPart_tractionPart {N : ℕ}
    {R : MixedBoundaryRegion N} (hR : R.IsAdmissibleMixedRegion) :
    Disjoint R.dirichletPart R.tractionPart := hR.2.2.2.2.2.2.2.2.1

/-- Measurability of the Dirichlet boundary subset $\mathcal{D}$. -/
theorem IsAdmissibleMixedRegion.measurableSet_dirichletPart {N : ℕ}
    {R : MixedBoundaryRegion N} (hR : R.IsAdmissibleMixedRegion) :
    MeasurableSet R.dirichletPart := hR.2.2.2.2.2.2.2.2.2.1

/-- Nonemptiness of $\mathcal{D} \setminus \overline{\mathcal{L}}$ for an admissible mixed
region. -/
theorem IsAdmissibleMixedRegion.dirichletPart_sdiff_closure_nonempty {N : ℕ}
    {R : MixedBoundaryRegion N} (hR : R.IsAdmissibleMixedRegion) :
    (R.dirichletPart \ closure R.tractionPart).Nonempty := hR.2.2.2.2.2.2.2.2.2.2.1

/-- Finiteness of the surface measure $\mathcal{H}^{N-1} \llcorner \partial\Omega$. -/
theorem IsAdmissibleMixedRegion.isFiniteMeasure_surfaceMeasure {N : ℕ}
    {R : MixedBoundaryRegion N} (hR : R.IsAdmissibleMixedRegion) :
    IsFiniteMeasure R.surfaceMeasure := hR.2.2.2.2.2.2.2.2.2.2.2.1

/-- Borel measurability of the outward normal vector field. -/
theorem IsAdmissibleMixedRegion.measurable_outwardNormal {N : ℕ}
    {R : MixedBoundaryRegion N} (hR : R.IsAdmissibleMixedRegion) :
    Measurable R.outwardNormal := hR.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Surface-measure a.e. boundary regularity on
$(\mathcal{D} \setminus \overline{\mathcal{L}}) \cup
(\mathcal{L} \setminus \overline{\mathcal{D}})$. -/
theorem IsAdmissibleMixedRegion.ae_regularBoundaryPt {N : ℕ}
    {R : MixedBoundaryRegion N} (hR : R.IsAdmissibleMixedRegion) :
    ∀ᵐ x ∂R.surfaceMeasure,
      (x ∈ R.dirichletPart \ closure R.tractionPart ∨
        x ∈ R.tractionPart \ closure R.dirichletPart) ∧ R.IsRegularBoundaryPt x :=
  hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Density of regular Dirichlet interior points inside $\mathcal{D}$. -/
theorem IsAdmissibleMixedRegion.dirichletPart_subset_closure_regular {N : ℕ}
    {R : MixedBoundaryRegion N} (hR : R.IsAdmissibleMixedRegion) :
    R.dirichletPart ⊆
      closure {x ∈ R.dirichletPart \ closure R.tractionPart | R.IsRegularBoundaryPt x} :=
  hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Gauss--Green divergence theorem on an admissible mixed region $R$. -/
theorem IsAdmissibleMixedRegion.divergence_theorem {N : ℕ}
    {R : MixedBoundaryRegion N} (hR : R.IsAdmissibleMixedRegion)
    {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hV_cont : ContinuousOn V R.region)
    (hV_diff : ContDiffOn ℝ 1 V (interior R.region))
    (hV_bdd : ∃ C : ℝ, ∀ x ∈ interior R.region, ‖fderivDivergence V x‖ ≤ C) :
    IntegrableOn (fderivDivergence V) R.region volume ∧
    IntegrableOn (fun x ↦ ⟪V x, R.outwardNormal x⟫_ℝ) (frontier R.region) R.surfaceMeasure ∧
    ∫ x in R.region, fderivDivergence V x =
      ∫ x in frontier R.region, ⟪V x, R.outwardNormal x⟫_ℝ ∂R.surfaceMeasure :=
  hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 V hV_cont hV_diff hV_bdd

/-- Closedness of $\Omega$ for an admissible mixed region. -/
theorem IsAdmissibleMixedRegion.isClosed_region {N : ℕ} {R : MixedBoundaryRegion N}
    (hR : R.IsAdmissibleMixedRegion) : IsClosed R.region :=
  hR.isCompact_region.isClosed

/-- Connectedness of $\Omega$ for an admissible mixed region. -/
theorem IsAdmissibleMixedRegion.isConnected_region {N : ℕ} {R : MixedBoundaryRegion N}
    (hR : R.IsAdmissibleMixedRegion) : IsConnected R.region :=
  hR.closure_interior_eq ▸ hR.isConnected_interior.closure

/-- Inclusion $\mathcal{D} \subseteq \partial\Omega$ for an admissible mixed region. -/
theorem IsAdmissibleMixedRegion.dirichletPart_subset_frontier {N : ℕ}
    {R : MixedBoundaryRegion N} (hR : R.IsAdmissibleMixedRegion) :
    R.dirichletPart ⊆ frontier R.region :=
  hR.dirichletPart_union_tractionPart ▸ subset_union_left

/-- Inclusion $\mathcal{L} \subseteq \partial\Omega$ for an admissible mixed region. -/
theorem IsAdmissibleMixedRegion.tractionPart_subset_frontier {N : ℕ}
    {R : MixedBoundaryRegion N} (hR : R.IsAdmissibleMixedRegion) :
    R.tractionPart ⊆ frontier R.region :=
  hR.dirichletPart_union_tractionPart ▸ subset_union_right

/-- Inclusion $\partial\Omega \subseteq \Omega$ for an admissible mixed region. -/
theorem IsAdmissibleMixedRegion.frontier_subset_region {N : ℕ}
    {R : MixedBoundaryRegion N} (hR : R.IsAdmissibleMixedRegion) :
    frontier R.region ⊆ R.region :=
  frontier_subset_iff_isClosed.mpr hR.isClosed_region

/-- Inclusion $\mathcal{D} \subseteq \Omega$ for an admissible mixed region. -/
theorem IsAdmissibleMixedRegion.dirichletPart_subset_region {N : ℕ}
    {R : MixedBoundaryRegion N} (hR : R.IsAdmissibleMixedRegion) :
    R.dirichletPart ⊆ R.region :=
  hR.dirichletPart_subset_frontier.trans hR.frontier_subset_region

/-- Inclusion $\mathcal{L} \subseteq \Omega$ for an admissible mixed region. -/
theorem IsAdmissibleMixedRegion.tractionPart_subset_region {N : ℕ}
    {R : MixedBoundaryRegion N} (hR : R.IsAdmissibleMixedRegion) :
    R.tractionPart ⊆ R.region :=
  hR.tractionPart_subset_frontier.trans hR.frontier_subset_region

/-- Measurability of the traction boundary subset
$\mathcal{L} = \partial\Omega \setminus \mathcal{D}$. -/
theorem IsAdmissibleMixedRegion.measurableSet_tractionPart {N : ℕ}
    {R : MixedBoundaryRegion N} (hR : R.IsAdmissibleMixedRegion) :
    MeasurableSet R.tractionPart := by
  have heq : R.tractionPart = frontier R.region \ R.dirichletPart := by
    rw [← hR.dirichletPart_union_tractionPart, union_comm]
    exact (union_sdiff_right.trans
      (sdiff_eq_left.mpr hR.disjoint_dirichletPart_tractionPart.symm)).symm
  rw [heq]
  exact isClosed_frontier.measurableSet.diff hR.measurableSet_dirichletPart

/-- Nonemptiness of the Dirichlet boundary part $\mathcal{D}$ for an admissible mixed region. -/
theorem IsAdmissibleMixedRegion.dirichletPart_nonempty {N : ℕ}
    {R : MixedBoundaryRegion N} (hR : R.IsAdmissibleMixedRegion) :
    R.dirichletPart.Nonempty :=
  hR.dirichletPart_sdiff_closure_nonempty.mono sdiff_subset

/-- Existence of a $C^1$ regular boundary point in
$\mathcal{D} \setminus \overline{\mathcal{L}}$. -/
theorem IsAdmissibleMixedRegion.exists_regular_dirichletPt {N : ℕ}
    {R : MixedBoundaryRegion N} (hR : R.IsAdmissibleMixedRegion) :
    ∃ x ∈ R.dirichletPart \ closure R.tractionPart, R.IsRegularBoundaryPt x := by
  have hne :
      (closure {x ∈ R.dirichletPart \ closure R.tractionPart | R.IsRegularBoundaryPt x}).Nonempty :=
    hR.dirichletPart_nonempty.mono hR.dirichletPart_subset_closure_regular
  obtain ⟨x, hx⟩ := closure_nonempty_iff.mp hne
  exact ⟨x, hx.1, hx.2⟩

/-- The origin Partition Condition: $x \cdot n(x) \ge 0$ on $\mathcal{D}$ and $x \cdot n(x) \le 0$
on $\mathcal{L}$. -/
def IsOriginPartitioned {N : ℕ} (R : MixedBoundaryRegion N) : Prop :=
  (∀ x ∈ R.dirichletPart, 0 ≤ ⟪x, R.outwardNormal x⟫_ℝ) ∧
    (∀ x ∈ R.tractionPart, ⟪x, R.outwardNormal x⟫_ℝ ≤ 0)

theorem isOriginPartitioned_def {N : ℕ} (R : MixedBoundaryRegion N) :
    R.IsOriginPartitioned =
      ((∀ x ∈ R.dirichletPart, 0 ≤ ⟪x, R.outwardNormal x⟫_ℝ) ∧
        (∀ x ∈ R.tractionPart, ⟪x, R.outwardNormal x⟫_ℝ ≤ 0)) := by rfl

@[simp, grind =]
theorem isOriginPartitioned_iff {N : ℕ} {R : MixedBoundaryRegion N} :
    R.IsOriginPartitioned ↔
      (∀ x ∈ R.dirichletPart, 0 ≤ ⟪x, R.outwardNormal x⟫_ℝ) ∧
        (∀ x ∈ R.tractionPart, ⟪x, R.outwardNormal x⟫_ℝ ≤ 0) := by rfl

/-! ### Foundational Boundary Normal and Unique-Differentiability Lemmas -/

/-- At every $C^1$ regular boundary point $x$, the outward normal $n(x)$ has unit Euclidean norm. -/
theorem IsRegularBoundaryPt.norm_outwardNormal_eq_one {N : ℕ} {R : MixedBoundaryRegion N}
    {x : EuclideanSpace ℝ (Fin N)} (hreg : R.IsRegularBoundaryPt x) :
    ‖R.outwardNormal x‖ = 1 := by
  obtain ⟨_, _, ρ, _, _, _, hgrad, hn⟩ := hreg
  rw [hn]; exact norm_smul_inv_norm hgrad

/-- Every $C^1$ regular boundary point of $R$ is a point of unique differentiability of $\Omega$. -/
theorem IsRegularBoundaryPt.uniqueDiffWithinAt {N : ℕ} {R : MixedBoundaryRegion N}
    {x : EuclideanSpace ℝ (Fin N)} (hreg : R.IsRegularBoundaryPt x) :
    UniqueDiffWithinAt ℝ R.region x := by
  obtain ⟨U, hU, ρ, hρ_diff, hρ_reg, hρx, hgrad, -⟩ := hreg
  have hx_reg : x ∈ R.region := (hρ_reg x (mem_of_mem_nhds hU)).mpr hρx.le
  have hρ_fd : HasFDerivAt ρ
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (∇ ρ x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp
      (((hρ_diff.contDiffAt hU).differentiableAt one_ne_zero).hasGradientAt)
  have hhalf_sub : {v : EuclideanSpace ℝ (Fin N) | ⟪∇ ρ x, v⟫_ℝ < 0} ⊆
      tangentConeAt ℝ R.region x := fun v hv ↦ by
    have hcont : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hU0 : (fun t : ℝ ↦ x + t • v) ⁻¹' U ∈ 𝓝 (0 : ℝ) := hcont (by simpa using hU)
    refine mem_tangentConeAt_of_add_smul_mem (tendsto_id'.mpr (nhdsGT_le_nhdsNE 0)) ?_
    filter_upwards [nhdsWithin_le_nhds hU0,
      eventually_lt_zero_of_hasFDerivAt_neg hρ_fd hρx hv] with t htU hneg
    exact (hρ_reg (x + t • v) htU).mpr hneg.le
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin N) | ⟪∇ ρ x, v⟫_ℝ < 0} :=
    isOpen_lt (continuous_const.inner continuous_id) continuous_const
  have hmem : -∇ ρ x ∈ {v : EuclideanSpace ℝ (Fin N) | ⟪∇ ρ x, v⟫_ℝ < 0} := by
    change ⟪∇ ρ x, -∇ ρ x⟫_ℝ < 0
    rw [inner_neg_right, Left.neg_neg_iff, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hgrad)
  have htop : Submodule.span ℝ (tangentConeAt ℝ R.region x) = ⊤ := by
    apply (Submodule.span ℝ (tangentConeAt ℝ R.region x)).eq_top_of_nonempty_interior'
    exact ⟨-∇ ρ x, interior_mono (hhalf_sub.trans Submodule.subset_span)
      (mem_interior_iff_mem_nhds.mpr (hopen.mem_nhds hmem))⟩
  rw [uniqueDiffWithinAt_iff, htop]
  exact ⟨dense_univ, subset_closure hx_reg⟩

/-- If every boundary point of $\Omega$ is a $C^1$ regular boundary point, then $\Omega$ has unique
differentiability everywhere on $\Omega$. -/
theorem uniqueDiffOn_of_frontier_regular {N : ℕ} (R : MixedBoundaryRegion N)
    (hfr : ∀ x ∈ frontier R.region, R.IsRegularBoundaryPt x) :
    UniqueDiffOn ℝ R.region := fun x hx ↦ by
  by_cases hx_int : x ∈ interior R.region
  · exact (isOpen_interior.uniqueDiffWithinAt hx_int).mono interior_subset
  · exact (hfr x ⟨subset_closure hx, hx_int⟩).uniqueDiffWithinAt

/-- If $\Omega$ is star-shaped with respect to $x_0$, then $(x - x_0) \cdot n(x) \ge 0$ at every
$C^1$ regular boundary point $x$. -/
theorem IsRegularBoundaryPt.inner_sub_outwardNormal_nonneg_of_starConvex {N : ℕ}
    {R : MixedBoundaryRegion N} {x₀ x : EuclideanSpace ℝ (Fin N)}
    (hstar : StarConvex ℝ x₀ R.region) (hreg : R.IsRegularBoundaryPt x) :
    0 ≤ ⟪x - x₀, R.outwardNormal x⟫_ℝ := by
  obtain ⟨U, hU, ρ, hρ_diff, hρ_reg, hρx, _, hn⟩ := hreg
  have hx_reg : x ∈ R.region := (hρ_reg x (mem_of_mem_nhds hU)).mpr hρx.le
  have hρ_fd : HasFDerivAt ρ
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (∇ ρ x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp
      (((hρ_diff.contDiffAt hU).differentiableAt one_ne_zero).hasGradientAt)
  have hinner : 0 ≤ ⟪x - x₀, ∇ ρ x⟫_ℝ := by
    by_contra! hlt
    let v : EuclideanSpace ℝ (Fin N) := -(x - x₀)
    have hLv : (-(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (∇ ρ x))) v < 0 := by
      change -⟪∇ ρ x, -(x - x₀)⟫_ℝ < 0
      simpa [inner_neg_right, real_inner_comm] using hlt
    have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ρ (x + t • v) := by
      filter_upwards [eventually_lt_zero_of_hasFDerivAt_neg hρ_fd.neg (by simp [hρx]) hLv]
        with t ht
      rw [Pi.neg_apply, neg_lt_zero] at ht
      exact ht
    have hcont : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
    have hU0 : (fun t : ℝ ↦ x + t • v) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      (hcont.tendsto' 0 x (by simp)) hU
    have hev_all : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        x + t • v ∈ U ∧ 0 < ρ (x + t • v) ∧ t ∈ Ioo (0 : ℝ) 1 := by
      filter_upwards [nhdsWithin_le_nhds hU0, hev_pos, Ioo_mem_nhdsGT zero_lt_one]
        with t h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨t, htU, ht_gt, ht_ivl⟩ := hev_all.exists
    have hseg : t • x₀ + (1 - t) • x ∈ R.region :=
      hstar hx_reg ht_ivl.1.le (sub_nonneg.mpr ht_ivl.2.le) (add_sub_cancel t 1)
    have heq : x + t • v = t • x₀ + (1 - t) • x := by
      simp only [v, smul_neg, sub_smul, one_smul, smul_sub]; abel
    have hle : ρ (x + t • v) ≤ 0 := (hρ_reg (x + t • v) htU).mp (heq ▸ hseg)
    linarith
  rw [hn, inner_smul_right]
  exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hinner

end MixedBoundaryRegion

/-! ### Mixed Boundary-Value Problems A and B -/

/-- A deformation $y$ solves the mixed displacement/dead-load traction problem (Problem A) with
prescribed homogeneous gradient $F_0$ if $y$ is a classical equilibrium on $\Omega$,
$y(x) = F_0 x$ on $\mathcal{D}$, and $S(\nabla y(x)) n(x) = S(F_0) n(x)$ on $\mathcal{L}$. -/
def SolvesProblemA {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ) (R : MixedBoundaryRegion N)
    (F₀ : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) : Prop :=
  IsClassicalEquilibrium W R.region y ∧
    (∀ x ∈ R.dirichletPart, y x = F₀.toEuclideanLin x) ∧
    (∀ x ∈ R.tractionPart,
      (piolaStress W (deformationGradOn R.region y x)).toEuclideanLin (R.outwardNormal x) =
        (piolaStress W F₀).toEuclideanLin (R.outwardNormal x))

theorem solvesProblemA_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (R : MixedBoundaryRegion N) (F₀ : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    SolvesProblemA W R F₀ y =
      (IsClassicalEquilibrium W R.region y ∧
        (∀ x ∈ R.dirichletPart, y x = F₀.toEuclideanLin x) ∧
        (∀ x ∈ R.tractionPart,
          (piolaStress W (deformationGradOn R.region y x)).toEuclideanLin (R.outwardNormal x) =
            (piolaStress W F₀).toEuclideanLin (R.outwardNormal x))) := by rfl

@[simp, grind =]
theorem solvesProblemA_iff {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {R : MixedBoundaryRegion N} {F₀ : Matrix (Fin N) (Fin N) ℝ}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} :
    SolvesProblemA W R F₀ y ↔
      IsClassicalEquilibrium W R.region y ∧
        (∀ x ∈ R.dirichletPart, y x = F₀.toEuclideanLin x) ∧
        (∀ x ∈ R.tractionPart,
          (piolaStress W (deformationGradOn R.region y x)).toEuclideanLin (R.outwardNormal x) =
            (piolaStress W F₀).toEuclideanLin (R.outwardNormal x)) := by rfl

/-- The dilatation stored-energy restriction $\varphi(J) = W(J^{1/N} I)$. -/
noncomputable def dilatationEnergy {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ) (J : ℝ) : ℝ :=
  W ((J ^ (1 / (N : ℝ))) • (1 : Matrix (Fin N) (Fin N) ℝ))

theorem dilatationEnergy_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ) :
    dilatationEnergy W = fun J ↦ W ((J ^ (1 / (N : ℝ))) • (1 : Matrix (Fin N) (Fin N) ℝ)) := by rfl

@[simp, grind =]
theorem dilatationEnergy_apply {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ) (J : ℝ) :
    dilatationEnergy W J = W ((J ^ (1 / (N : ℝ))) • (1 : Matrix (Fin N) (Fin N) ℝ)) := by rfl

/-- A deformation $y$ solves the mixed displacement/Cauchy-pressure problem (Problem B) with
prescribed volume ratio $J_0$ if $y$ is a classical equilibrium on $\Omega$,
$y(x) = J_0^{1/N} x$ on $\mathcal{D}$, and
$S(\nabla y(x)) n(x) = \varphi'(J_0) \mathrm{Cof}(\nabla y(x)) n(x)$ on $\mathcal{L}$. -/
def SolvesProblemB {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ) (R : MixedBoundaryRegion N)
    (J₀ : ℝ) (y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) : Prop :=
  IsClassicalEquilibrium W R.region y ∧
    (∀ x ∈ R.dirichletPart, y x = (J₀ ^ (1 / (N : ℝ))) • x) ∧
    (∀ x ∈ R.tractionPart,
      (piolaStress W (deformationGradOn R.region y x)).toEuclideanLin (R.outwardNormal x) =
        deriv (dilatationEnergy W) J₀ •
          (cofactorMatrix (deformationGradOn R.region y x)).toEuclideanLin (R.outwardNormal x))

theorem solvesProblemB_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (R : MixedBoundaryRegion N) (J₀ : ℝ)
    (y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    SolvesProblemB W R J₀ y =
      (IsClassicalEquilibrium W R.region y ∧
        (∀ x ∈ R.dirichletPart, y x = (J₀ ^ (1 / (N : ℝ))) • x) ∧
        (∀ x ∈ R.tractionPart,
          (piolaStress W (deformationGradOn R.region y x)).toEuclideanLin (R.outwardNormal x) =
            deriv (dilatationEnergy W) J₀ •
              (cofactorMatrix (deformationGradOn R.region y x)).toEuclideanLin
                (R.outwardNormal x))) := by rfl

@[simp, grind =]
theorem solvesProblemB_iff {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {R : MixedBoundaryRegion N} {J₀ : ℝ}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} :
    SolvesProblemB W R J₀ y ↔
      IsClassicalEquilibrium W R.region y ∧
        (∀ x ∈ R.dirichletPart, y x = (J₀ ^ (1 / (N : ℝ))) • x) ∧
        (∀ x ∈ R.tractionPart,
          (piolaStress W (deformationGradOn R.region y x)).toEuclideanLin (R.outwardNormal x) =
            deriv (dilatationEnergy W) J₀ •
              (cofactorMatrix (deformationGradOn R.region y x)).toEuclideanLin
                (R.outwardNormal x)) := by rfl

/-! ### Kinematic Compatibility on Dirichlet Boundaries and Constancy Rigidity -/

private lemma tangent_ker_of_eqOn_dirichlet {N : ℕ} {R : MixedBoundaryRegion N}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {x τ : EuclideanSpace ℝ (Fin N)}
    (hR : R.IsAdmissibleMixedRegion) (hg : HasFDerivWithinAt g L R.region x)
    (hgD : ∀ w ∈ R.dirichletPart, g w = 0)
    (hx : x ∈ R.dirichletPart \ closure R.tractionPart)
    (hreg : R.IsRegularBoundaryPt x) (hτ : ⟪τ, R.outwardNormal x⟫_ℝ = 0) :
    L τ = 0 := by
  have he_norm : ‖R.outwardNormal x‖ = 1 := hreg.norm_outwardNormal_eq_one
  obtain ⟨U, hU, ρ, hρ_diff, hρ_reg, hρx, hgrad, hn⟩ := hreg
  let e : EuclideanSpace ℝ (Fin N) := R.outwardNormal x
  have he_inner : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  have hc₀_pos : 0 < ‖∇ ρ x‖ := norm_pos_iff.mpr hgrad
  have hgrad_eq : ∇ ρ x = ‖∇ ρ x‖ • e := by
    dsimp only [e]; rw [hn, smul_smul, mul_inv_cancel₀ hc₀_pos.ne', one_smul]
  have hU_int : interior U ∈ 𝓝 x := isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU)
  have hnot_cl : (closure R.tractionPart)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx.2
  have hfderiv_cont : ContinuousOn (fderiv ℝ ρ) (interior U) :=
    ((hρ_diff.mono interior_subset).continuousOn_fderivWithin isOpen_interior.uniqueDiffOn
      le_rfl).congr fun w hw ↦ (fderivWithin_of_isOpen isOpen_interior hw).symm
  have hgrad_cont : ContinuousAt (fun w ↦ ⟪∇ ρ w, e⟫_ℝ) x :=
    (((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin N))).symm.continuous.comp_continuousOn hfderiv_cont).inner
      continuousOn_const).continuousAt hU_int
  have hpos_nhds : {w | 0 < ⟪∇ ρ w, e⟫_ℝ} ∈ 𝓝 x := by
    apply hgrad_cont (Ioi_mem_nhds _)
    dsimp only
    rw [hgrad_eq, inner_smul_left, RCLike.conj_to_real, he_inner, mul_one]; exact hc₀_pos
  obtain ⟨δ₀, hδ₀_pos, hball⟩ :=
    Metric.mem_nhds_iff.mp (inter_mem (inter_mem hU_int hnot_cl) hpos_nhds)
  have hmem_dirichlet : ∀ w ∈ ball x δ₀, ρ w = 0 → w ∈ R.dirichletPart := by
    intro w hw hρw
    obtain ⟨⟨hwU_int, hwnot_cl⟩, hw_pos⟩ := hball hw
    have hw_reg : w ∈ R.region := (hρ_reg w (interior_subset hwU_int)).mpr hρw.le
    have hnot_int : w ∉ interior R.region := fun hw_int ↦ by
      have hloc : IsLocalMax ρ w := by
        filter_upwards [isOpen_interior.mem_nhds hwU_int, isOpen_interior.mem_nhds hw_int]
          with z hzU hz_int
        rw [hρw]; exact (hρ_reg z (interior_subset hzU)).mp (interior_subset hz_int)
      have hg0 : ∇ ρ w = 0 := by simp [gradient, hloc.fderiv_eq_zero]
      have hlt : (0 : ℝ) < ⟪∇ ρ w, e⟫_ℝ := hw_pos
      rw [hg0, inner_zero_left] at hlt; exact lt_irrefl 0 hlt
    have hw_fr : w ∈ R.dirichletPart ∪ R.tractionPart :=
      hR.dirichletPart_union_tractionPart ▸ ⟨subset_closure hw_reg, hnot_int⟩
    exact hw_fr.resolve_right fun hwT ↦ hwnot_cl (subset_closure hwT)
  have hρ_fd : HasFDerivAt ρ
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (∇ ρ x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp
      (((hρ_diff.contDiffAt hU).differentiableAt one_ne_zero).hasGradientAt)
  have hτe : ⟪e, τ⟫_ℝ = 0 := by rw [real_inner_comm]; exact hτ
  have hnorm_le : ∀ ε : ℝ, 0 < ε → ‖L τ‖ ≤ ε * (‖τ‖ + ε + ‖L e‖) := fun ε hε ↦ by
    obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
      Metric.mem_nhdsWithin_iff.mp ((hasFDerivWithinAt_iff_isLittleO.mp hg).bound hε)
    have hLv1 : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (∇ ρ x))
        (τ - ε • e) < 0 := by
      change ⟪∇ ρ x, τ - ε • e⟫_ℝ < 0
      rw [hgrad_eq, inner_smul_left, RCLike.conj_to_real, inner_sub_right, inner_smul_right,
        hτe, he_inner, mul_one, zero_sub, mul_neg]
      exact neg_lt_zero.mpr (mul_pos hc₀_pos hε)
    have hLv2 : (-(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (∇ ρ x)))
        (τ + ε • e) < 0 := by
      change -⟪∇ ρ x, τ + ε • e⟫_ℝ < 0
      rw [hgrad_eq, inner_smul_left, RCLike.conj_to_real, inner_add_right, inner_smul_right,
        hτe, he_inner, mul_one, zero_add]
      exact neg_lt_zero.mpr (mul_pos hc₀_pos hε)
    have hev1 := eventually_lt_zero_of_hasFDerivAt_neg hρ_fd hρx hLv1
    have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ρ (x + t • (τ + ε • e)) := by
      filter_upwards [eventually_lt_zero_of_hasFDerivAt_neg hρ_fd.neg (by simp [hρx]) hLv2]
        with t ht
      rw [Pi.neg_apply, neg_lt_zero] at ht
      exact ht
    let R_bound : ℝ := min δ₀ r₁ / (‖τ‖ + ε + 1)
    have hR_pos : 0 < R_bound := div_pos (lt_min hδ₀_pos hr₁_pos) (by positivity)
    have hev_all : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t ∈ Ioo 0 R_bound ∧ ρ (x + t • (τ - ε • e)) < 0 ∧ 0 < ρ (x + t • (τ + ε • e)) := by
      filter_upwards [Ioo_mem_nhdsGT hR_pos, hev1, hev2] with t h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨t, ht_ivl, hφ1, hφ2⟩ := hev_all.exists
    have ht_pos : 0 < t := ht_ivl.1
    have ht_rad : t * (‖τ‖ + ε) < min δ₀ r₁ := by
      have hdenom : 0 < ‖τ‖ + ε + 1 := by positivity
      linarith [(lt_div_iff₀ hdenom).mp ht_ivl.2]
    let ψ : ℝ → ℝ := fun s ↦ ρ (x + t • τ + s • e)
    have hseg_norm : ∀ s : ℝ, |s| ≤ t * ε → ‖x + t • τ + s • e - x‖ ≤ t * (‖τ‖ + ε) :=
      fun s hs ↦ by
        calc ‖x + t • τ + s • e - x‖
            = ‖t • τ + s • e‖ := by congr 1; abel
          _ ≤ ‖t • τ‖ + ‖s • e‖ := norm_add_le _ _
          _ = t * ‖τ‖ + |s| := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, Real.norm_eq_abs,
                he_norm, mul_one]
          _ ≤ t * (‖τ‖ + ε) := by linarith
    have hball_seg : ∀ s ∈ Icc (-(t * ε)) (t * ε), x + t • τ + s • e ∈ ball x δ₀ :=
      fun s hs ↦ mem_ball_iff_norm.mpr
        ((hseg_norm s (abs_le.mpr hs)).trans_lt (ht_rad.trans_le (min_le_left _ _)))
    have hψ_cont : ContinuousOn ψ (Icc (-(t * ε)) (t * ε)) :=
      hρ_diff.continuousOn.comp
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        fun s hs ↦ interior_subset (hball (hball_seg s hs)).1.1
    have hzero_mem : (0 : ℝ) ∈ Icc (ψ (-(t * ε))) (ψ (t * ε)) := by
      have hl : ψ (-(t * ε)) = ρ (x + t • (τ - ε • e)) := by
        dsimp only [ψ]; congr 1; rw [smul_sub, smul_smul, neg_smul]; abel
      have hr : ψ (t * ε) = ρ (x + t • (τ + ε • e)) := by
        dsimp only [ψ]; congr 1; rw [smul_add, smul_smul]; abel
      rw [hl, hr]; exact ⟨hφ1.le, hφ2.le⟩
    obtain ⟨s, hs_mem, hψs⟩ :=
      intermediate_value_Icc (by nlinarith [mul_pos ht_pos hε]) hψ_cont hzero_mem
    let w : EuclideanSpace ℝ (Fin N) := x + t • τ + s • e
    have hw_dir : w ∈ R.dirichletPart := hmem_dirichlet w (hball_seg s hs_mem) hψs
    have hs_abs : |s| ≤ t * ε := abs_le.mpr hs_mem
    have hw_norm : ‖w - x‖ ≤ t * (‖τ‖ + ε) := hseg_norm s hs_abs
    have hL_bound : ‖g w - g x - L (w - x)‖ ≤ ε * ‖w - x‖ :=
      hr₁ ⟨mem_ball_iff_norm.mpr (hw_norm.trans_lt (ht_rad.trans_le (min_le_right _ _))),
        hR.dirichletPart_subset_region hw_dir⟩
    rw [hgD w hw_dir, hgD x hx.1, sub_zero, zero_sub, norm_neg] at hL_bound
    have hw_sub : w - x = t • τ + s • e := by dsimp only [w]; abel
    have htLτ : t * ‖L τ‖ ≤ t * (ε * (‖τ‖ + ε + ‖L e‖)) := by
      calc t * ‖L τ‖
          = ‖t • L τ‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        _ = ‖L (w - x) - s • L e‖ := by
            rw [hw_sub, map_add, map_smul, map_smul, add_sub_cancel_right]
        _ ≤ ‖L (w - x)‖ + ‖s • L e‖ := norm_sub_le _ _
        _ ≤ ε * ‖w - x‖ + |s| * ‖L e‖ := by rw [norm_smul, Real.norm_eq_abs]; linarith
        _ ≤ ε * (t * (‖τ‖ + ε)) + (t * ε) * ‖L e‖ := by gcongr
        _ = t * (ε * (‖τ‖ + ε + ‖L e‖)) := by ring
    exact le_of_mul_le_mul_left htLτ ht_pos
  have htend : Tendsto (fun ε : ℝ ↦ ε * (‖τ‖ + ε + ‖L e‖)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun ε : ℝ ↦ ε * (‖τ‖ + ε + ‖L e‖) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact norm_le_zero_iff.mp
    (ge_of_tendsto htend (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hnorm_le)))

/-- At any $C^1$ regular boundary point $x \in \mathcal{D} \setminus \overline{\mathcal{L}}$ where
$y \in C^1(\Omega, \mathbb{R}^N)$ satisfies $y(w) = F_0 w$ on $\mathcal{D}$, the jump
$\nabla y(x) - F_0$ is the rank-one outer product $((\nabla y(x) - F_0) n(x)) \otimes n(x)$. -/
theorem exists_vecMulVec_deformationGradOn_sub_of_eqOn_dirichlet {N : ℕ}
    {R : MixedBoundaryRegion N}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {F₀ : Matrix (Fin N) (Fin N) ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hR : R.IsAdmissibleMixedRegion) (hy : ContDiffOn ℝ 1 y R.region)
    (hbc : ∀ w ∈ R.dirichletPart, y w = F₀.toEuclideanLin w)
    (hx : x ∈ R.dirichletPart \ closure R.tractionPart)
    (hreg : R.IsRegularBoundaryPt x) :
    deformationGradOn R.region y x - F₀ =
      Matrix.vecMulVec
        ((deformationGradOn R.region y x - F₀) *ᵥ WithLp.ofLp (R.outwardNormal x))
        (WithLp.ofLp (R.outwardNormal x)) := by
  let e : EuclideanSpace ℝ (Fin N) := R.outwardNormal x
  have he_inner : ⟪e, e⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hreg.norm_outwardNormal_eq_one, one_pow]
  let g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun w ↦ y w - F₀.toEuclideanLin w
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    fderivWithin ℝ y R.region x - Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) F₀
  have hy_diff : DifferentiableWithinAt ℝ y R.region x :=
    (hy.contDiffWithinAt (hR.dirichletPart_subset_region hx.1)).differentiableWithinAt one_ne_zero
  have hg_fderiv : HasFDerivWithinAt g L R.region x :=
    hy_diff.hasFDerivWithinAt.sub
      (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) F₀).hasFDerivWithinAt
  have hgD : ∀ w ∈ R.dirichletPart, g w = 0 := fun w hw ↦ sub_eq_zero.mpr (hbc w hw)
  let H : Matrix (Fin N) (Fin N) ℝ := deformationGradOn R.region y x - F₀
  have hHL : ∀ v : EuclideanSpace ℝ (Fin N), H.toEuclideanLin v = L v := fun v ↦ by
    simp only [H, L, map_sub, LinearMap.sub_apply, deformationGradOn_toEuclideanLin_apply,
      sub_apply]
    rfl
  have hH_decomp :
      ∀ v : EuclideanSpace ℝ (Fin N), H.toEuclideanLin v = ⟪v, e⟫_ℝ • H.toEuclideanLin e := by
    intro v
    let τ : EuclideanSpace ℝ (Fin N) := v - ⟪v, e⟫_ℝ • e
    have hτ : ⟪τ, e⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, he_inner, mul_one, sub_self]
    have h0 : H.toEuclideanLin τ = 0 := by
      rw [hHL, tangent_ker_of_eqOn_dirichlet hR hg_fderiv hgD hx hreg hτ]
    rw [map_sub, map_smul] at h0
    exact sub_eq_zero.mp h0
  ext i j
  have hcol := congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u.ofLp i)
    (hH_decomp (EuclideanSpace.single j 1))
  have hlhs : (H.toEuclideanLin (EuclideanSpace.single j 1)).ofLp i = H i j := by
    change (H *ᵥ Pi.single j (1 : ℝ)) i = H i j
    simp
  have hinner_j : ⟪EuclideanSpace.single j (1 : ℝ), e⟫_ℝ = e.ofLp j := by
    simp [PiLp.inner_apply, PiLp.single_apply]
  have hrhs : (H.toEuclideanLin e).ofLp i = (H *ᵥ e.ofLp) i := rfl
  rw [hlhs, PiLp.smul_apply, hinner_j, hrhs, smul_eq_mul, mul_comm] at hcol
  exact hcol.trans (Matrix.vecMulVec_apply _ _ i j).symm

/-- If $y \in C^1(\Omega, \mathbb{R}^N)$ on an admissible mixed region has constant deformation
gradient $\nabla y = F_0$ on $\mathrm{int}\,\Omega$ and agrees with $x \mapsto F_0 x$ at at least
one point of $\mathcal{D}$, then $y(x) = F_0 x$ for all $x \in \Omega$. -/
theorem eq_linear_of_deformationGradOn_const_of_eqOn_dirichlet {N : ℕ}
    {R : MixedBoundaryRegion N}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {F₀ : Matrix (Fin N) (Fin N) ℝ} (hR : R.IsAdmissibleMixedRegion)
    (hy : ContDiffOn ℝ 1 y R.region)
    (hconst : ∀ x ∈ interior R.region, deformationGradOn R.region y x = F₀)
    (hpt : ∃ x₀ ∈ R.dirichletPart, y x₀ = F₀.toEuclideanLin x₀) :
    ∀ x ∈ R.region, y x = F₀.toEuclideanLin x := by
  let g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦ y x - F₀.toEuclideanLin x
  have hg_cont : ContinuousOn g R.region :=
    hy.continuousOn.sub (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) F₀).continuous.continuousOn
  have hy_diff_int : DifferentiableOn ℝ y (interior R.region) :=
    (hy.mono interior_subset).differentiableOn one_ne_zero
  have hg_diff_int : DifferentiableOn ℝ g (interior R.region) :=
    hy_diff_int.sub
      (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) F₀).differentiable.differentiableOn
  have hg_fderiv_zero : (interior R.region).EqOn (fderiv ℝ g) 0 := by
    intro x hx
    have hyx : DifferentiableAt ℝ y x :=
      (hy_diff_int x hx).differentiableAt (isOpen_interior.mem_nhds hx)
    have hfg : fderiv ℝ g x =
        fderiv ℝ y x - Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) F₀ :=
      (hyx.hasFDerivAt.sub (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) F₀).hasFDerivAt).fderiv
    ext v
    simp [hfg, ← fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx),
      ← deformationGradOn_toEuclideanLin_apply, hconst x hx]
  obtain ⟨c, hc_int⟩ :=
    isOpen_interior.exists_is_const_of_fderiv_eq_zero hR.isConnected_interior.isPreconnected
      hg_diff_int hg_fderiv_zero
  have hc_reg : EqOn g (fun _ ↦ c) R.region :=
    EqOn.of_subset_closure hc_int hg_cont continuousOn_const interior_subset
      hR.closure_interior_eq.ge
  obtain ⟨x₀, hx₀D, hyx₀⟩ := hpt
  have hc0 : c = 0 := (hc_reg (hR.dirichletPart_subset_region hx₀D)).symm.trans
    (sub_eq_zero.mpr hyx₀)
  exact fun x hx ↦ sub_eq_zero.mp ((hc_reg hx).trans hc0)

end Papers.arxiv_2504_09600
