module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, "Parallelepipeds of maximal
   facet area and total edge length in ellipsoids, through prescribed boundary points",
   arXiv:2510.16488 (v4), https://arxiv.org/abs/2510.16488v4. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Ellipsoids, CFC Square Roots, and Orthogonal Column Frames

Boundary and solid ellipsoids in `EuclideanSpace ℝ (Fin n)` defined via quadratic forms
$\langle x, A^{-1} x \rangle$, their continuous-functional-calculus (CFC) square-root images of
the unit sphere and closed unit ball, and orthogonal matrix column frames with sign-flipping
invariance.

## Main declarations

* **Ellipsoids and CFC square-root factorization**: `ellipsoid`, `solidEllipsoid`,
  `ellipsoid_def`, `mem_ellipsoid_iff`, `solidEllipsoid_def`, `mem_solidEllipsoid_iff`,
  `ellipsoid_subset_solidEllipsoid`, `ellipsoid_one_eq_sphere`, `posDef_cfcSqrt`,
  `cfcSqrt_mul_self`, `cfcSqrt_transpose`, `inv_cfcSqrt_mul_self_inv`,
  `mem_ellipsoid_iff_inv_sqrt_mem_sphere`, `ellipsoid_eq_image_sphere`,
  `solidEllipsoid_eq_image_closedBall`, `frontier_solidEllipsoid`, `isCompact_ellipsoid`.
* **Orthogonal matrix columns and column sign-flipping**: `orthCol`, `orthCol_apply`,
  `inner_orthCol_eq`, `orthonormal_orthCol_of_mem_orthogonalGroup`,
  `orthCol_linearIndependent_of_mem_orthogonalGroup`, `inner_orthCol_eq_transpose_mulVec`,
  `sum_sq_inner_orthCol_eq_norm_sq`, `flipCols`, `flipCols_apply`, `orthCol_flipCols`,
  `flipCols_mem_orthogonalGroup`, `flipCols_transpose_mul_diag`.

## Source correspondence

* `main.tex` (`arXiv:2510.16488v4`):
  - Section 1 (`lines 98–104`) and Section 2 (`\label{lem:parametrisation}`, `lines 168–226`):
    `ellipsoid`, `solidEllipsoid`, `ellipsoid_eq_image_sphere`,
    `mem_ellipsoid_iff_inv_sqrt_mem_sphere`.
  - Section 3 (`\label{eq:vertex-condition}`, `lines 302–314`) and
    Section 4 (`lines 391–425`):
    `orthCol`, `flipCols`, `flipCols_mem_orthogonalGroup`, `flipCols_transpose_mul_diag`.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder Pointwise

namespace Papers.arxiv_2510_16488

/-! ### Ellipsoids and CFC Square-Root Factorization -/

section Ellipsoid

/-- The boundary ellipsoid $\{x \in \mathbb{R}^n \mid \langle x, A^{-1} x \rangle = 1\}$
associated to an $n \times n$ real matrix $A$. -/
@[expose]
def ellipsoid {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ⟪x, A⁻¹.toEuclideanLin x⟫_ℝ = 1}

/-- The solid ellipsoid $\{x \in \mathbb{R}^n \mid \langle x, A^{-1} x \rangle \le 1\}$
associated to an $n \times n$ real matrix $A$. -/
@[expose]
def solidEllipsoid {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ⟪x, A⁻¹.toEuclideanLin x⟫_ℝ ≤ 1}

theorem ellipsoid_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ellipsoid A = {x | ⟪x, A⁻¹.toEuclideanLin x⟫_ℝ = 1} := rfl

@[simp, grind =]
theorem mem_ellipsoid_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ellipsoid A ↔ ⟪x, A⁻¹.toEuclideanLin x⟫_ℝ = 1 := Iff.rfl

theorem solidEllipsoid_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    solidEllipsoid A = {x | ⟪x, A⁻¹.toEuclideanLin x⟫_ℝ ≤ 1} := rfl

@[simp, grind =]
theorem mem_solidEllipsoid_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ solidEllipsoid A ↔ ⟪x, A⁻¹.toEuclideanLin x⟫_ℝ ≤ 1 := Iff.rfl

/-- Every point of the boundary ellipsoid lies in the solid ellipsoid. -/
theorem ellipsoid_subset_solidEllipsoid {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ellipsoid A ⊆ solidEllipsoid A := fun _ hx ↦ le_of_eq hx

/-- The ellipsoid associated to the identity matrix is the unit sphere. -/
theorem ellipsoid_one_eq_sphere (n : ℕ) :
    ellipsoid (1 : Matrix (Fin n) (Fin n) ℝ) = Metric.sphere 0 1 := by
  ext x
  rw [mem_ellipsoid_iff, inv_one, Matrix.toLpLin_one, LinearMap.id_apply,
    real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg x) zero_le_one,
    one_pow]

/-- The CFC square root of a positive-definite real matrix is positive definite. -/
theorem posDef_cfcSqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef :=
  (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).posDef_iff_isUnit.mpr
    (hA.isStrictlyPositive.isUnit_cfcSqrt A)

/-- Squaring the CFC square root of a positive-definite real matrix recovers the matrix. -/
theorem cfcSqrt_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    CFC.sqrt A * CFC.sqrt A = A :=
  CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg

/-- The CFC square root of any real square matrix is symmetric. -/
theorem cfcSqrt_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq]

/-- The inverse CFC square root squares to the inverse matrix for positive-definite `A`. -/
theorem inv_cfcSqrt_mul_self_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ := by
  rw [hA.posSemidef.inv_sqrt, CFC.sqrt_mul_sqrt_self A⁻¹ hA.inv.posSemidef.nonneg]

private theorem inner_inv_eq_norm_sq_inv_cfcSqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, A⁻¹.toEuclideanLin x⟫_ℝ = ‖(CFC.sqrt A)⁻¹.toEuclideanLin x‖ ^ 2 := by
  have htr : ((CFC.sqrt A)⁻¹)ᴴ = (CFC.sqrt A)⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv,
      cfcSqrt_transpose]
  rw [← real_inner_self_eq_norm_sq]
  have h1 : ⟪(CFC.sqrt A)⁻¹.toEuclideanLin x,
      (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin ((CFC.sqrt A)⁻¹.toEuclideanLin x)⟫_ℝ =
      ⟪x, ((CFC.sqrt A)⁻¹ᴴ * 1 * (CFC.sqrt A)⁻¹).toEuclideanLin x⟫_ℝ :=
    Matrix.inner_toEuclideanLin_toEuclideanLin _ _ _
  have h1' : (CFC.sqrt A)⁻¹.toEuclideanLin x =
      (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin ((CFC.sqrt A)⁻¹.toEuclideanLin x) := by
    simp
  conv_rhs => enter [3]; rw [h1']
  rw [h1, htr, Matrix.mul_one, inv_cfcSqrt_mul_self_inv hA]

/-- A vector lies on `ellipsoid A` iff its image under `(CFC.sqrt A)⁻¹` lies on the unit
sphere. -/
theorem mem_ellipsoid_iff_inv_sqrt_mem_sphere {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ ellipsoid A ↔ (CFC.sqrt A)⁻¹.toEuclideanLin x ∈ Metric.sphere 0 1 := by
  rw [mem_ellipsoid_iff, inner_inv_eq_norm_sq_inv_cfcSqrt hA, mem_sphere_zero_iff_norm,
    ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]

/-- For positive-definite `A`, `ellipsoid A` is the image of the unit sphere under
`CFC.sqrt A`. -/
theorem ellipsoid_eq_image_sphere {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ellipsoid A = (CFC.sqrt A).toEuclideanLin '' Metric.sphere 0 1 := by
  let hB := posDef_cfcSqrt hA
  let e := (CFC.sqrt A).toEuclideanCLE hB.det_pos.ne'
  have he : ∀ u, (CFC.sqrt A).toEuclideanLin u = e u :=
    fun u ↦ (Matrix.toEuclideanCLE_apply _ _ u).symm
  ext x
  rw [mem_ellipsoid_iff_inv_sqrt_mem_sphere hA, ← Matrix.toEuclideanCLE_symm_apply _ hB.det_pos.ne']
  constructor
  · intro hx
    exact ⟨e.symm x, hx, by rw [he, e.apply_symm_apply]⟩
  · rintro ⟨u, hu, rfl⟩
    rw [he, e.symm_apply_apply]
    exact hu

/-- For positive-definite `A`, `solidEllipsoid A` is the image of the closed unit ball under
`CFC.sqrt A`. -/
theorem solidEllipsoid_eq_image_closedBall {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) :
    solidEllipsoid A = (CFC.sqrt A).toEuclideanLin '' Metric.closedBall 0 1 := by
  let hB := posDef_cfcSqrt hA
  let e := (CFC.sqrt A).toEuclideanCLE hB.det_pos.ne'
  have he : ∀ u, (CFC.sqrt A).toEuclideanLin u = e u :=
    fun u ↦ (Matrix.toEuclideanCLE_apply _ _ u).symm
  ext x
  have hxmem : x ∈ solidEllipsoid A ↔ e.symm x ∈ Metric.closedBall 0 1 := by
    rw [mem_solidEllipsoid_iff, inner_inv_eq_norm_sq_inv_cfcSqrt hA,
      mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
      one_pow, ← Matrix.toEuclideanCLE_symm_apply _ hB.det_pos.ne']
  rw [hxmem]
  constructor
  · intro hx
    exact ⟨e.symm x, hx, by rw [he, e.apply_symm_apply]⟩
  · rintro ⟨u, hu, rfl⟩
    rw [he, e.symm_apply_apply]
    exact hu

/-- The topological frontier of `solidEllipsoid A` equals `ellipsoid A` for all `n : ℕ`,
including `n = 0`. -/
theorem frontier_solidEllipsoid {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    frontier (solidEllipsoid A) = ellipsoid A := by
  cases n with
  | zero =>
    have hs : solidEllipsoid A = Set.univ := by
      ext x
      have hx : x = 0 := Subsingleton.elim x 0
      simp [hx]
    have he : ellipsoid A = ∅ := by
      ext x
      have hx : x = 0 := Subsingleton.elim x 0
      simp [hx]
    rw [hs, he, frontier_univ]
  | succ k =>
    let hB := posDef_cfcSqrt hA
    let e := ((CFC.sqrt A).toEuclideanCLE hB.det_pos.ne').toHomeomorph
    have he_eq : ((CFC.sqrt A).toEuclideanLin : EuclideanSpace ℝ (Fin (k + 1)) → _) = e :=
      funext fun u ↦ (Matrix.toEuclideanCLE_apply _ _ u).symm
    have hfront :
        frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) = Metric.sphere 0 1 :=
      frontier_closedBall' 0 1
    rw [solidEllipsoid_eq_image_closedBall hA, ellipsoid_eq_image_sphere hA, he_eq,
      ← e.image_frontier, hfront]

/-- The boundary ellipsoid of a positive-definite real matrix is compact. -/
theorem isCompact_ellipsoid {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    IsCompact (ellipsoid A) := by
  rw [ellipsoid_eq_image_sphere hA]
  exact (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).image
    (CFC.sqrt A).toEuclideanLin.continuous_of_finiteDimensional

end Ellipsoid

/-! ### Orthogonal Matrix Columns and Column Sign-Flipping -/

section OrthCol

/-- The $i$-th column of an $n \times n$ real matrix $U$, viewed in `EuclideanSpace ℝ (Fin n)`. -/
@[expose]
def orthCol {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (U.col i)

@[simp]
theorem orthCol_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    orthCol U i j = U j i := rfl

@[simp]
theorem inner_orthCol_eq {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ⟪orthCol U i, orthCol U j⟫_ℝ = (Uᵀ * U) i j := by
  simp [orthCol, PiLp.inner_apply, Matrix.mul_apply, mul_comm]

/-- Columns of an orthogonal matrix form an orthonormal family in `EuclideanSpace ℝ (Fin n)`. -/
theorem orthonormal_orthCol_of_mem_orthogonalGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Orthonormal ℝ (orthCol U) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_orthCol_eq, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU, Matrix.one_apply]

/-- Columns of an orthogonal matrix are linearly independent. -/
theorem orthCol_linearIndependent_of_mem_orthogonalGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    LinearIndependent ℝ (orthCol U) :=
  (orthonormal_orthCol_of_mem_orthogonalGroup hU).linearIndependent

/-- Inner product with the $i$-th column of `U` equals the $i$-th entry of `Uᵀ *ᵥ y`. -/
theorem inner_orthCol_eq_transpose_mulVec {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪orthCol U i, y⟫_ℝ = (Uᵀ *ᵥ y.ofLp) i := by
  simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- For an orthogonal matrix `U`, the squared inner products with columns of `U` sum to `‖y‖²`. -/
theorem sum_sq_inner_orthCol_eq_norm_sq {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ∑ i, ⟪orthCol U i, y⟫_ℝ ^ 2 = ‖y‖ ^ 2 := by
  have hnorm : ‖Uᵀ.toEuclideanLin y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have h1' : Uᵀ.toEuclideanLin y = (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin
        (Uᵀ.toEuclideanLin y) := by simp
    nth_rw 2 [h1']
    rw [Matrix.inner_toEuclideanLin_toEuclideanLin]
    have hUU : (Uᵀ)ᴴ * 1 * Uᵀ = 1 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, Matrix.mul_one]
      exact (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU
    rw [hUU, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [← hnorm, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_orthCol_eq_transpose_mulVec]
  rfl

/-- Flip the signs of columns of `U` at the indices where `ε j = false`. -/
@[expose]
def flipCols {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (ε : Fin n → Bool) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (if ε j then (1 : ℝ) else -1) * U i j

@[simp]
theorem flipCols_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (ε : Fin n → Bool)
    (i j : Fin n) :
    flipCols U ε i j = (if ε j then (1 : ℝ) else -1) * U i j := rfl

@[simp]
theorem orthCol_flipCols {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (ε : Fin n → Bool) (i : Fin n) :
    orthCol (flipCols U ε) i = (if ε i then (1 : ℝ) else -1) • orthCol U i := by
  ext j
  cases h : ε i <;> simp [h]

/-- Flipping column signs preserves membership in the orthogonal group. -/
theorem flipCols_mem_orthogonalGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (ε : Fin n → Bool) :
    flipCols U ε ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  rw [← inner_orthCol_eq, orthCol_flipCols, orthCol_flipCols, real_inner_smul_left,
    real_inner_smul_right, inner_orthCol_eq, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU]
  by_cases hij : i = j
  · subst hij
    cases ε i <;> simp
  · simp [Matrix.one_apply_ne hij]

/-- Flipping column signs preserves the diagonal of `Uᵀ * M * U` for every matrix `M`. -/
@[simp]
theorem flipCols_transpose_mul_diag {n : ℕ} (U M : Matrix (Fin n) (Fin n) ℝ) (ε : Fin n → Bool) :
    Matrix.diag ((flipCols U ε)ᵀ * M * flipCols U ε) = Matrix.diag (Uᵀ * M * U) := by
  ext i
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, flipCols_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases h : ε i <;> simp [h]

end OrthCol

end Papers.arxiv_2510_16488
