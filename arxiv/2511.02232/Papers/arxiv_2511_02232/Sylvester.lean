module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhigang Jia, Meiyue Shao, Yanjun Shao, "On
   Eigenvector Computation and Eigenvalue Reordering for the Non-Hermitian Quaternion Eigenvalue
   Problem", arXiv:2511.02232, https://arxiv.org/abs/2511.02232v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Quaternion.RightSpectrum
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Homogeneous, Scalar, and Upper-Triangular Quaternion Sylvester Equations

Over Hamilton's division ring $\mathbb{H}$, computing a right eigenvector $x \in \mathbb{H}^n$
associated with a known right eigenvalue $\lambda \in \mathbb{H}$ of $A \in M_n(\mathbb{H})$
amounts to solving the homogeneous quaternion Sylvester equation $A x - x \lambda = 0$. Unlike the
complex eigenvalue problem $(A - \lambda I) x = 0$, right quaternion scaling $x \mapsto x u$ acts
simultaneously on $\lambda$ by conjugation $\lambda \mapsto u^{-1} \lambda u$. Consequently, when
$\lambda \in \mathbb{C}$ is fixed, one cannot in general normalize any coordinate of $x$ to $1$ (or
to any embedded complex scalar), as demonstrated by an explicit $2 \times 2$ non-Hermitian matrix
whose right eigenspace for $\lambda = \mathbf{i}$ has nonvanishing $\mathbf{j}$--$\mathbf{k}$ part
in every coordinate unless $\mathbf{i}$ is replaced by a similar non-complex representative in its
conjugacy class.

Once $A$ is reduced to upper-triangular quaternion Schur form $T$ with complex diagonal entries,
eigenvector computation and eigenvalue swapping reduce to solving nondegenerate scalar and
upper-triangular quaternion Sylvester equations without doubling the matrix dimension:

1. **Scalar quaternion Sylvester equation**: For $\alpha, \beta, \gamma \in \mathbb{H}$, the linear
   map $\chi \mapsto \alpha \chi - \chi \beta$ admits a unique solution $\chi \in \mathbb{H}$ for a
   given right-hand side $\gamma$ if and only if $\alpha$ and $\beta$ are not quaternion-similar
   (Johnson's criterion). Conjugating $\alpha$ and $\beta$ by unit quaternions to their canonical
   upper-half-plane complex representatives reduces the general equation to the complex-coefficient
   case $\alpha, \beta \in \mathbb{C}$, where writing $\chi = \chi_1 + \chi_2 \mathbf{j}$ and
   $\gamma = \gamma_1 + \gamma_2 \mathbf{j}$ decouples $(\alpha - \beta)\chi_1 = \gamma_1$ and
   $(\alpha - \overline{\beta})\chi_2 = \gamma_2$.
2. **Upper-triangular vector Sylvester equation**: For an upper-triangular matrix
   $T \in M_n(\mathbb{H})$ with embedded complex diagonal entries and $\lambda \in \mathbb{C}$
   outside the right spectrum of $T$, back-substitution from $n - 1$ down to $0$ uniquely solves
   $T x - x \lambda = b$. Both the block-recursive solver and the repaired in-place iterative loop
   are formalized and proved equivalent under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_02232.isRightEigenpair_iff_sylv_eq_zero`,
  `Papers.arxiv_2511_02232.isRightEigenpair_coeComplex_iff_quatToComplex_sylv`: homogeneous
  quaternion Sylvester formulation of right eigenpairs and its doubled complex-adjoint counterpart.
* `Papers.arxiv_2511_02232.motivationMatrix`, `Papers.arxiv_2511_02232.motivationVec₁`,
  `Papers.arxiv_2511_02232.motivationVec₂`,
  `Papers.arxiv_2511_02232.not_isHermitian_motivationMatrix`,
  `Papers.arxiv_2511_02232.isRightEigenpair_motivationMatrix_one`,
  `Papers.arxiv_2511_02232.isRightEigenpair_motivationMatrix_I`,
  `Papers.arxiv_2511_02232.not_isQuatSimilar_one_I`,
  `Papers.arxiv_2511_02232.motivationMatrix_eigenvector_I_not_complex_coord`,
  `Papers.arxiv_2511_02232.exists_isQuatSimilar_I_motivationMatrix_coord_zero_eq_one`: the
  motivating $2 \times 2$ non-Hermitian quaternion matrix, its right eigenpairs for $1$ and
  $\mathbf{i}$, the obstruction to normalizing any coordinate of an $\mathbf{i}$-eigenvector to a
  complex number, and recovery of unit first coordinate after conjugating $\mathbf{i}$ within its
  similarity class.
* `Papers.arxiv_2511_02232.complexScalarSylvSolve`,
  `Papers.arxiv_2511_02232.algScalarSylvSolve`,
  `Papers.arxiv_2511_02232.not_isQuatSimilar_coeComplex_iff`,
  `Papers.arxiv_2511_02232.existsUnique_coeComplex_scalarSylvester`,
  `Papers.arxiv_2511_02232.unit_conj_scalarSylvester`,
  `Papers.arxiv_2511_02232.existsUnique_quatScalarSylvester_iff`: closed-form and checked complex
  scalar Sylvester solvers, unit-quaternion reduction, and Johnson's necessary and sufficient
  non-similarity criterion on $\mathbb{H}$.
* `Papers.arxiv_2511_02232.triuSylvSolve`, `Papers.arxiv_2511_02232.algTriuSylvIter`,
  `Papers.arxiv_2511_02232.algTriuSylvIter_eq_triuSylvSolve`,
  `Papers.arxiv_2511_02232.triuSylvSolve_spec`,
  `Papers.arxiv_2511_02232.existsUnique_triuSylv`: block-recursive and in-place iterative
  back-substitution solvers for $T x - x \lambda = b$, their equivalence, and existence and
  uniqueness when $\lambda \notin \sigma_{\mathrm{R}}(T)$.
* `Papers.arxiv_2511_02232.algTriuSylvLiteral`,
  `Papers.arxiv_2511_02232.algTriuSylvLiteral_counterexample`: literal transcription of the
  printed pseudocode update in step 4 of the back-substitution loop together with a $2 \times 2$
  non-Hermitian counterexample contrasting it with the repaired column index.

## Source correspondence

* Section 3.1 (`\label{subsec:motivation}`, equation `\label{eq:shifted2}`, Footnote 2, and the
  $2 \times 2$ example on lines 313--365 of `allinone.tex`):
  `isRightEigenpair_iff_sylv_eq_zero`, `isRightEigenpair_coeComplex_iff_quatToComplex_sylv`,
  `motivationMatrix`, `motivationVec₁`, `motivationVec₂`, `not_isHermitian_motivationMatrix`,
  `isRightEigenpair_motivationMatrix_one`, `isRightEigenpair_motivationMatrix_I`,
  `not_isQuatSimilar_one_I`, `motivationMatrix_eigenvector_I_not_complex_coord`,
  `exists_isQuatSimilar_I_motivationMatrix_coord_zero_eq_one`.
* Section 3.2, Lemma 1, equations `\label{eq:sylv-scalar-complex}`
  and `\label{eq:sylv-scalar-sol}`, and Algorithm 2 (`\label{alg:Qsylv}`, lines 366--444):
  `cFst_coeComplex_sylv`, `cSnd_coeComplex_sylv`, `complexScalarSylvSolve`, `algScalarSylvSolve`,
  `not_isQuatSimilar_coeComplex_iff`, `not_isQuatSimilar_coeComplex_iff_ne_of_im_nonneg`,
  `complexScalarSylvSolve_spec`, `eq_complexScalarSylvSolve_of_sylv`,
  `existsUnique_coeComplex_scalarSylvester`, `unit_conj_scalarSylvester`,
  `existsUnique_quatScalarSylvester_iff`.
* Section 3.2, equations `\label{eq:QTsylv}`,
  and Algorithm 3 (`\label{alg:QTsylv}`, lines 445--499):
  `triuSylvSolve`, `triuSylvSolve_snoc_last`, `triuSylvSolve_snoc_castSucc`, `algTriuSylvIter`,
  `algTriuSylvIter_eq_triuSylvSolve`, `triuSylvSolve_spec`, `eq_triuSylvSolve_of_sylv`,
  `existsUnique_triuSylv`, `algTriuSylvLiteral`, `algTriuSylvLiteral_counterexample`.

## Formalization Notes

* In Section 3.2, step 4 (line 495) of the printed back-substitution pseudocode for
  $T x - x \lambda = b$ (`\label{alg:QTsylv}` in `arXiv:2511.02232`) writes the off-diagonal
  right-hand side update in 1-based MATLAB colon notation as
  `b(1:i-1) <- b(1:i-1) - T(1:i-1, i-1) b(i)` instead of using the `i`-th column `T(1:i-1, i)`
  prescribed by the preceding block equation $T_{1,1} x_1 - x_1 \lambda = b_1 - T_{1,2} x_2$.
  For $2 \times 2$ non-Hermitian upper-triangular matrices with
  standardized complex diagonal entries and nonzero $(0, 1)$ entry, `algTriuSylvLiteral` leaves a
  nonzero residual (`algTriuSylvLiteral_counterexample`), whereas updating with column `i` in
  `algTriuSylvIter` agrees identically with `triuSylvSolve` and solves $T x - x \lambda = b$.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2511_02232

/-! ### Section 3.1: Homogeneous Sylvester formulation and $2 \times 2$ motivating example -/

/-- Homogeneous vector Sylvester formulation of the right eigenvalue equation over any ring:
`(x, lam)` is a right eigenpair of `A` if and only if `x ≠ 0` and `A *ᵥ x - x * lam = 0`. -/
theorem isRightEigenpair_iff_sylv_eq_zero {n R : Type*} [Fintype n] [Ring R]
    (A : Matrix n n R) (x : n → R) (lam : R) :
    Matrix.IsRightEigenpair A x lam ↔ x ≠ 0 ∧ A *ᵥ x - (fun i ↦ x i * lam) = 0 := by
  rw [Matrix.isRightEigenpair_iff, sub_eq_zero]

/-- Doubled complex-adjoint homogeneous linear system equivalent to the quaternion right eigenpair
equation `A *ᵥ x - x * (lam : ℍ[ℝ]) = 0` for an embedded complex scalar `lam : ℂ`. -/
theorem isRightEigenpair_coeComplex_iff_quatToComplex_sylv {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℍ[ℝ]) (x : n → ℍ[ℝ]) (lam : ℂ) :
    Matrix.IsRightEigenpair A x (lam : ℍ[ℝ]) ↔
      Quaternion.vecToComplex n x ≠ 0 ∧
        (A.quatToComplex - lam • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)) *ᵥ
          Quaternion.vecToComplex n x = 0 := by
  rw [Matrix.isRightEigenpair_coeComplex_iff_quatToComplex, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_eq_zero]

/-- The motivating $2 \times 2$ non-Hermitian quaternion matrix
$\begin{pmatrix} 2 - \mathbf{i} - 2\mathbf{j} & -1 + \mathbf{i} + 2\mathbf{j} \\
2 - 2\mathbf{i} - 2\mathbf{j} & -1 + 2\mathbf{i} + 2\mathbf{j} \end{pmatrix}$. -/
def motivationMatrix : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => ⟨2, -1, -2, 0⟩
    | 0, 1 => ⟨-1, 1, 2, 0⟩
    | 1, 0 => ⟨2, -2, -2, 0⟩
    | 1, 1 => ⟨-1, 2, 2, 0⟩

/-- Explicit entry formula for `motivationMatrix` at `(0, 0)`. -/
@[simp, grind =]
theorem motivationMatrix_zero_zero : motivationMatrix 0 0 = ⟨2, -1, -2, 0⟩ := (rfl)

/-- Explicit entry formula for `motivationMatrix` at `(0, 1)`. -/
@[simp, grind =]
theorem motivationMatrix_zero_one : motivationMatrix 0 1 = ⟨-1, 1, 2, 0⟩ := (rfl)

/-- Explicit entry formula for `motivationMatrix` at `(1, 0)`. -/
@[simp, grind =]
theorem motivationMatrix_one_zero : motivationMatrix 1 0 = ⟨2, -2, -2, 0⟩ := (rfl)

/-- Explicit entry formula for `motivationMatrix` at `(1, 1)`. -/
@[simp, grind =]
theorem motivationMatrix_one_one : motivationMatrix 1 1 = ⟨-1, 2, 2, 0⟩ := (rfl)

/-- The right eigenvector $(1, 1)^{\mathsf{T}}$ of `motivationMatrix` for right eigenvalue $1$. -/
def motivationVec₁ : Fin 2 → ℍ[ℝ] := ![1, 1]

/-- Defining formula for `motivationVec₁`. -/
theorem motivationVec₁_def : motivationVec₁ = ![1, 1] := (rfl)

/-- First coordinate of `motivationVec₁`. -/
@[simp, grind =]
theorem motivationVec₁_zero : motivationVec₁ 0 = 1 := (rfl)

/-- Second coordinate of `motivationVec₁`. -/
@[simp, grind =]
theorem motivationVec₁_one : motivationVec₁ 1 = 1 := (rfl)

/-- The right eigenvector $(1 - \mathbf{j} + \mathbf{k}, 2 - \mathbf{j} + \mathbf{k})^{\mathsf{T}}$
of `motivationMatrix` for right eigenvalue $\mathbf{i}$. -/
def motivationVec₂ : Fin 2 → ℍ[ℝ] := ![⟨1, 0, -1, 1⟩, ⟨2, 0, -1, 1⟩]

/-- Defining formula for `motivationVec₂`. -/
theorem motivationVec₂_def : motivationVec₂ = ![⟨1, 0, -1, 1⟩, ⟨2, 0, -1, 1⟩] := (rfl)

/-- First coordinate of `motivationVec₂`. -/
@[simp, grind =]
theorem motivationVec₂_zero : motivationVec₂ 0 = ⟨1, 0, -1, 1⟩ := (rfl)

/-- Second coordinate of `motivationVec₂`. -/
@[simp, grind =]
theorem motivationVec₂_one : motivationVec₂ 1 = ⟨2, 0, -1, 1⟩ := (rfl)

/-- `motivationMatrix` is non-Hermitian. -/
theorem not_isHermitian_motivationMatrix : ¬ motivationMatrix.IsHermitian := fun hH ↦ by
  have h00 := congrArg QuaternionAlgebra.imI (congr_fun₂ hH 0 0)
  simp [Matrix.conjTranspose_apply] at h00; norm_num at h00

/-- `(motivationVec₁, 1)` is a right eigenpair of `motivationMatrix`. -/
theorem isRightEigenpair_motivationMatrix_one :
    Matrix.IsRightEigenpair motivationMatrix motivationVec₁ 1 := by
  rw [Matrix.isRightEigenpair_iff]
  refine ⟨fun h0 ↦ by have h := congrArg QuaternionAlgebra.re (congr_fun h0 0); simp at h,
    funext fun r ↦ ?_⟩
  fin_cases r <;> ext <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- `(motivationVec₂, ⟨0, 1, 0, 0⟩)` is a right eigenpair of `motivationMatrix`. -/
theorem isRightEigenpair_motivationMatrix_I :
    Matrix.IsRightEigenpair motivationMatrix motivationVec₂ ⟨0, 1, 0, 0⟩ := by
  rw [Matrix.isRightEigenpair_iff]
  refine ⟨fun h0 ↦ by have h := congrArg QuaternionAlgebra.re (congr_fun h0 0); simp at h,
    funext fun r ↦ ?_⟩
  fin_cases r <;> ext <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- The right eigenvalues $1$ and $\mathbf{i}$ of `motivationMatrix` belong to distinct quaternion
similarity classes. -/
theorem not_isQuatSimilar_one_I : ¬ Quaternion.IsQuatSimilar (1 : ℍ[ℝ]) ⟨0, 1, 0, 0⟩ := by
  rw [Quaternion.isQuatSimilar_iff_re_eq_and_normSq_eq]; simp

/-- Complete characterization of the right kernel of $y \mapsto A y - y \mathbf{i}$ for
`motivationMatrix`: every solution is a right complex multiple of `motivationVec₂`. -/
theorem motivationMatrix_mulVec_eq_mul_I_iff (y : Fin 2 → ℍ[ℝ]) :
    (motivationMatrix *ᵥ y = fun r ↦ y r * ⟨0, 1, 0, 0⟩) ↔
      ∃ c : ℂ, y = fun r ↦ motivationVec₂ r * (c : ℍ[ℝ]) := by
  refine ⟨fun hy ↦ ?_, ?_⟩
  · have h0 := congr_fun hy 0; have h1 := congr_fun hy 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, motivationMatrix_zero_zero,
      motivationMatrix_zero_one, motivationMatrix_one_zero, motivationMatrix_one_one] at h0 h1
    have h0re := congrArg QuaternionAlgebra.re h0; have h0i := congrArg QuaternionAlgebra.imI h0
    have h0j := congrArg QuaternionAlgebra.imJ h0; have h0k := congrArg QuaternionAlgebra.imK h0
    have h1re := congrArg QuaternionAlgebra.re h1; have h1i := congrArg QuaternionAlgebra.imI h1
    have h1j := congrArg QuaternionAlgebra.imJ h1; have h1k := congrArg QuaternionAlgebra.imK h1
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      at h0re h0i h0j h0k h1re h1i h1j h1k
    refine ⟨Quaternion.cFst (y 0), funext fun r ↦ ?_⟩
    fin_cases r <;> ext <;> simp <;> linarith
  · rintro ⟨c, rfl⟩
    have hvec := (Matrix.isRightEigenpair_iff _ _ _).mp isRightEigenpair_motivationMatrix_I |>.2
    funext r
    have hr := congr_fun hvec r
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hr ⊢
    have hcomm : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * (c : ℍ[ℝ]) = (c : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ := by ext <;> simp
    rw [← mul_assoc, ← mul_assoc, ← add_mul, hr, mul_assoc, hcomm, ← mul_assoc]

/-- Complex-normalization obstruction: for every right eigenvector `y` of `motivationMatrix`
associated with right eigenvalue $\mathbf{i}$ and every coordinate `r : Fin 2`, the second complex
component `Quaternion.cSnd (y r)` is nonzero; in particular no coordinate of `y` lies in embedded
`ℂ` or equals `1`. -/
theorem motivationMatrix_eigenvector_I_not_complex_coord {y : Fin 2 → ℍ[ℝ]}
    (hy : Matrix.IsRightEigenpair motivationMatrix y ⟨0, 1, 0, 0⟩) (r : Fin 2) :
    Quaternion.cSnd (y r) ≠ 0 := by
  obtain ⟨hy0, hyeq⟩ := (Matrix.isRightEigenpair_iff _ _ _).mp hy
  obtain ⟨c, rfl⟩ := (motivationMatrix_mulVec_eq_mul_I_iff y).mp hyeq
  have hc0 : c ≠ 0 := fun hc ↦ hy0 (funext fun i ↦ by simp [hc])
  have hfac : (-1 + Complex.I : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.im h
  have hcsnd : Quaternion.cSnd (motivationVec₂ r) = -1 + Complex.I := by
    fin_cases r <;> apply Complex.ext <;> simp
  rw [Quaternion.cSnd_mul, Quaternion.cSnd_coeComplex, mul_zero, zero_add,
    Quaternion.cFst_coeComplex, hcsnd]
  exact mul_ne_zero hfac (star_ne_zero.mpr hc0)

/-- Corollary of `motivationMatrix_eigenvector_I_not_complex_coord`: no coordinate of any right
eigenvector of `motivationMatrix` for right eigenvalue $\mathbf{i}$ is an embedded complex number
(and in particular no coordinate can be normalized to `1`). -/
theorem motivationMatrix_eigenvector_I_ne_coeComplex {y : Fin 2 → ℍ[ℝ]}
    (hy : Matrix.IsRightEigenpair motivationMatrix y ⟨0, 1, 0, 0⟩) (r : Fin 2) (z : ℂ) :
    y r ≠ (z : ℍ[ℝ]) := fun h ↦
  motivationMatrix_eigenvector_I_not_complex_coord hy r (by rw [h, Quaternion.cSnd_coeComplex])

/-- Replacing $\mathbf{i}$ by a quaternion-similar non-complex representative in its conjugacy
orbit restores unit normalization: right-scaling `motivationVec₂` by `(motivationVec₂ 0)⁻¹` yields
a right eigenpair `(y', lam')` with `y' 0 = 1`, `IsQuatSimilar ⟨0, 1, 0, 0⟩ lam'`, and
`Quaternion.cSnd lam' ≠ 0`. -/
theorem exists_isQuatSimilar_I_motivationMatrix_coord_zero_eq_one :
    ∃ (lam' : ℍ[ℝ]) (y' : Fin 2 → ℍ[ℝ]),
      Quaternion.IsQuatSimilar ⟨0, 1, 0, 0⟩ lam' ∧
      Quaternion.cSnd lam' ≠ 0 ∧
      y' 0 = 1 ∧
      Matrix.IsRightEigenpair motivationMatrix y' lam' := by
  let u : ℍ[ℝ] := (motivationVec₂ 0)⁻¹
  have hv0 : motivationVec₂ 0 ≠ 0 := fun h0 ↦ by simpa using congrArg QuaternionAlgebra.re h0
  have hu0 : u ≠ 0 := inv_ne_zero hv0
  let lam' : ℍ[ℝ] := u⁻¹ * ⟨0, 1, 0, 0⟩ * u
  let y' : Fin 2 → ℍ[ℝ] := fun r ↦ motivationVec₂ r * u
  have hsim : Quaternion.IsQuatSimilar ⟨0, 1, 0, 0⟩ lam' :=
    (Quaternion.isQuatSimilar_iff _ _).mpr ⟨u, hu0, rfl⟩
  have hy' : Matrix.IsRightEigenpair motivationMatrix y' lam' :=
    isRightEigenpair_motivationMatrix_I.smul_right hu0
  have hy'0 : y' 0 = 1 := mul_inv_cancel₀ hv0
  have hcsnd : Quaternion.cSnd lam' ≠ 0 := by
    intro h0
    have hcoe : lam' = (Quaternion.cFst lam' : ℍ[ℝ]) :=
      Quaternion.ext_cFst_cSnd (by simp) (by simp [h0])
    obtain ⟨hre, hns⟩ := (Quaternion.isQuatSimilar_iff_re_eq_and_normSq_eq _ _).mp hsim
    have hre_eq : (Quaternion.cFst lam').re = 0 := by simpa using hre.symm
    have hns_eq : Quaternion.normSq lam' = 1 := by simpa [Quaternion.normSq_def'] using hns.symm
    rw [hcoe, Quaternion.normSq_def'] at hns_eq
    simp only [Quaternion.re_coeComplex, Quaternion.imI_coeComplex, Quaternion.imJ_coeComplex,
      Quaternion.imK_coeComplex, hre_eq] at hns_eq
    have him2 : (Quaternion.cFst lam').im ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp him2 with him1 | him_neg1
    · have hcf : Quaternion.cFst lam' = Complex.I := Complex.ext hre_eq him1
      have hlam_I : lam' = ⟨0, 1, 0, 0⟩ := by rw [hcoe, hcf]; ext <;> simp
      rw [hlam_I] at hy'
      exact motivationMatrix_eigenvector_I_ne_coeComplex hy' 0 1 (by simpa using hy'0)
    · have hcf : Quaternion.cFst lam' = -Complex.I :=
        Complex.ext (by simpa using hre_eq) (by simpa using him_neg1)
      have hlam_negI : lam' = ⟨0, -1, 0, 0⟩ := by rw [hcoe, hcf]; ext <;> simp
      have hj0 : (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) ≠ 0 := fun hj ↦ by
        have h := congrArg QuaternionAlgebra.imJ hj; norm_num at h
      have hy'' := hy'.smul_right hj0
      have hconj_j : (⟨0, 0, 1, 0⟩ : ℍ[ℝ])⁻¹ * lam' * ⟨0, 0, 1, 0⟩ = ⟨0, 1, 0, 0⟩ := by
        have hjinv : (⟨0, 0, 1, 0⟩ : ℍ[ℝ])⁻¹ = ⟨0, 0, -1, 0⟩ := by
          rw [Quaternion.inv_def]; ext <;> simp [Quaternion.normSq_def']
        rw [hlam_negI, hjinv]; ext <;> simp
      rw [hconj_j] at hy''
      obtain ⟨c, hc⟩ := (motivationMatrix_mulVec_eq_mul_I_iff _).mp
        (((Matrix.isRightEigenpair_iff _ _ _).mp hy'').2)
      have hc0 := congr_fun hc 0
      change y' 0 * ⟨0, 0, 1, 0⟩ = motivationVec₂ 0 * (c : ℍ[ℝ]) at hc0
      rw [hy'0, one_mul] at hc0
      have hfst := congrArg Quaternion.cFst hc0
      have hsnd := congrArg Quaternion.cSnd hc0
      have h1fst : Quaternion.cFst (⟨1, 0, -1, 1⟩ : ℍ[ℝ]) = 1 := by apply Complex.ext <;> simp
      simp only [Quaternion.cFst_j, Quaternion.cFst_mul, motivationVec₂_zero,
        Quaternion.cSnd_coeComplex, star_zero, mul_zero, sub_zero,
        Quaternion.cFst_coeComplex, h1fst, one_mul] at hfst
      simp [← hfst] at hsnd
  exact ⟨lam', y', hsim, hcsnd, hy'0, hy'⟩

/-! ### Section 3.2: Scalar quaternion Sylvester equation -/

/-- First right complex component of the complex-coefficient scalar Sylvester operator
`(α : ℍ[ℝ]) * χ - χ * (β : ℍ[ℝ])`: it equals `(α - β) * cFst χ`. -/
@[grind =]
theorem cFst_coeComplex_sylv (α β : ℂ) (χ : ℍ[ℝ]) :
    Quaternion.cFst ((α : ℍ[ℝ]) * χ - χ * (β : ℍ[ℝ])) = (α - β) * Quaternion.cFst χ := by
  simp only [Quaternion.cFst_sub, Quaternion.cFst_mul, Quaternion.cFst_coeComplex,
    Quaternion.cSnd_coeComplex, zero_mul, star_zero, mul_zero, sub_zero]
  ring

/-- Second right complex component of the complex-coefficient scalar Sylvester operator
`(α : ℍ[ℝ]) * χ - χ * (β : ℍ[ℝ])`: it equals `(α - star β) * cSnd χ`. -/
@[grind =]
theorem cSnd_coeComplex_sylv (α β : ℂ) (χ : ℍ[ℝ]) :
    Quaternion.cSnd ((α : ℍ[ℝ]) * χ - χ * (β : ℍ[ℝ])) = (α - star β) * Quaternion.cSnd χ := by
  simp only [Quaternion.cSnd_sub, Quaternion.cSnd_mul, Quaternion.cFst_coeComplex,
    Quaternion.cSnd_coeComplex, mul_zero, zero_mul, add_zero, zero_add]
  ring

/-- Closed-form complex-coefficient scalar quaternion Sylvester solver returning
$\chi = (\gamma_1 / (\alpha - \beta)) + (\gamma_2 / (\alpha - \overline{\beta}))\mathbf{j}$ for
$\gamma = \gamma_1 + \gamma_2 \mathbf{j} \in \mathbb{H}$ and $\alpha, \beta \in \mathbb{C}$. -/
noncomputable def complexScalarSylvSolve (α β : ℂ) (γ : ℍ[ℝ]) : ℍ[ℝ] :=
  ((Quaternion.cFst γ / (α - β) : ℂ) : ℍ[ℝ]) +
    ((Quaternion.cSnd γ / (α - star β) : ℂ) : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩

/-- Defining formula for `complexScalarSylvSolve`. -/
theorem complexScalarSylvSolve_def (α β : ℂ) (γ : ℍ[ℝ]) :
    complexScalarSylvSolve α β γ =
      ((Quaternion.cFst γ / (α - β) : ℂ) : ℍ[ℝ]) +
        ((Quaternion.cSnd γ / (α - star β) : ℂ) : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ := (rfl)

/-- First right complex component of `complexScalarSylvSolve α β γ`. -/
@[simp, grind =]
theorem cFst_complexScalarSylvSolve (α β : ℂ) (γ : ℍ[ℝ]) :
    Quaternion.cFst (complexScalarSylvSolve α β γ) = Quaternion.cFst γ / (α - β) := by
  simp [complexScalarSylvSolve_def]

/-- Second right complex component of `complexScalarSylvSolve α β γ`. -/
@[simp, grind =]
theorem cSnd_complexScalarSylvSolve (α β : ℂ) (γ : ℍ[ℝ]) :
    Quaternion.cSnd (complexScalarSylvSolve α β γ) = Quaternion.cSnd γ / (α - star β) := by
  simp [complexScalarSylvSolve_def]

/-- Checked scalar quaternion Sylvester solver returning `some (complexScalarSylvSolve α β γ)`
when `α ≠ β` and `α ≠ star β`, and `none` in the degenerate case. -/
noncomputable def algScalarSylvSolve (α β : ℂ) (γ : ℍ[ℝ]) : Option ℍ[ℝ] := by
  classical
  exact if α ≠ β ∧ α ≠ star β then some (complexScalarSylvSolve α β γ) else none

/-- In the nondegenerate case `α ≠ β` and `α ≠ star β`, `algScalarSylvSolve` returns
`some (complexScalarSylvSolve α β γ)`. -/
@[grind =]
theorem algScalarSylvSolve_of_ne {α β : ℂ} (h₁ : α ≠ β) (h₂ : α ≠ star β) (γ : ℍ[ℝ]) :
    algScalarSylvSolve α β γ = some (complexScalarSylvSolve α β γ) := by
  unfold algScalarSylvSolve
  exact ite_eq_left_iff.mpr fun h ↦ (h ⟨h₁, h₂⟩).elim

/-- In the degenerate case `¬ (α ≠ β ∧ α ≠ star β)`, `algScalarSylvSolve` reports an exception
(`none`). -/
@[grind =]
theorem algScalarSylvSolve_of_not {α β : ℂ} (h : ¬ (α ≠ β ∧ α ≠ star β)) (γ : ℍ[ℝ]) :
    algScalarSylvSolve α β γ = none := by
  unfold algScalarSylvSolve
  exact ite_eq_right_iff.mpr fun h' ↦ (h h').elim

/-- Two embedded complex numbers `(α : ℍ[ℝ])` and `(β : ℍ[ℝ])` are quaternion-similar if and only
if `α = β` or `α = star β`. -/
theorem isQuatSimilar_coeComplex_iff (α β : ℂ) :
    Quaternion.IsQuatSimilar (α : ℍ[ℝ]) (β : ℍ[ℝ]) ↔ α = β ∨ α = star β := by
  rw [Quaternion.isQuatSimilar_iff_re_eq_and_normSq_eq]
  simp only [Quaternion.re_coeComplex, Quaternion.normSq_def', Quaternion.imI_coeComplex,
    Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  refine ⟨fun ⟨hre, hns⟩ ↦ ?_, ?_⟩
  · have him_sq : α.im ^ 2 = β.im ^ 2 := by rw [hre] at hns; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
    · exact .inl (Complex.ext hre him)
    · exact .inr (Complex.ext (by simpa using hre) (by simpa using him))
  · rintro (rfl | rfl) <;> simp

/-- Negated form of `isQuatSimilar_coeComplex_iff`: `(α : ℍ[ℝ])` and `(β : ℍ[ℝ])` belong to
distinct quaternion similarity classes if and only if `α ≠ β` and `α ≠ star β`. -/
theorem not_isQuatSimilar_coeComplex_iff (α β : ℂ) :
    ¬ Quaternion.IsQuatSimilar (α : ℍ[ℝ]) (β : ℍ[ℝ]) ↔ α ≠ β ∧ α ≠ star β := by
  rw [isQuatSimilar_coeComplex_iff, not_or]

/-- For standardized complex representatives in the closed upper half-plane (`0 ≤ α.im` and
`0 ≤ β.im`), quaternion non-similarity reduces simply to `α ≠ β`. -/
theorem not_isQuatSimilar_coeComplex_iff_ne_of_im_nonneg {α β : ℂ}
    (hα : 0 ≤ α.im) (hβ : 0 ≤ β.im) :
    ¬ Quaternion.IsQuatSimilar (α : ℍ[ℝ]) (β : ℍ[ℝ]) ↔ α ≠ β := by
  rw [not_isQuatSimilar_coeComplex_iff]
  refine ⟨And.left, fun hne ↦ ⟨hne, fun hstar ↦ hne ?_⟩⟩
  have him : α.im = -β.im := by simpa using congrArg Complex.im hstar
  have him0 : β.im = 0 := by linarith
  exact Complex.ext (by simpa using congrArg Complex.re hstar) (by linarith)

/-- When `α ≠ β` and `α ≠ star β`, `complexScalarSylvSolve α β γ` solves the scalar quaternion
Sylvester equation `(α : ℍ[ℝ]) * χ - χ * (β : ℍ[ℝ]) = γ`. -/
theorem complexScalarSylvSolve_spec {α β : ℂ} (h₁ : α ≠ β) (h₂ : α ≠ star β) (γ : ℍ[ℝ]) :
    (α : ℍ[ℝ]) * complexScalarSylvSolve α β γ - complexScalarSylvSolve α β γ * (β : ℍ[ℝ]) = γ := by
  apply Quaternion.ext_cFst_cSnd
  · rw [cFst_coeComplex_sylv, cFst_complexScalarSylvSolve,
      mul_div_cancel₀ _ (sub_ne_zero.mpr h₁)]
  · rw [cSnd_coeComplex_sylv, cSnd_complexScalarSylvSolve,
      mul_div_cancel₀ _ (sub_ne_zero.mpr h₂)]

/-- Uniqueness of the solution to `(α : ℍ[ℝ]) * χ - χ * (β : ℍ[ℝ]) = γ` when `α ≠ β` and
`α ≠ star β`: every solution equals `complexScalarSylvSolve α β γ`. -/
theorem eq_complexScalarSylvSolve_of_sylv {α β : ℂ} (h₁ : α ≠ β) (h₂ : α ≠ star β)
    {χ γ : ℍ[ℝ]} (hχ : (α : ℍ[ℝ]) * χ - χ * (β : ℍ[ℝ]) = γ) :
    χ = complexScalarSylvSolve α β γ := by
  have hfst := congrArg Quaternion.cFst hχ
  have hsnd := congrArg Quaternion.cSnd hχ
  rw [cFst_coeComplex_sylv] at hfst
  rw [cSnd_coeComplex_sylv] at hsnd
  apply Quaternion.ext_cFst_cSnd
  · rw [cFst_complexScalarSylvSolve, eq_div_iff (sub_ne_zero.mpr h₁), mul_comm, hfst]
  · rw [cSnd_complexScalarSylvSolve, eq_div_iff (sub_ne_zero.mpr h₂), mul_comm, hsnd]

/-- Complex-coefficient scalar Sylvester existence and uniqueness: for `α, β : ℂ` and `γ : ℍ[ℝ]`,
there exists a unique `χ : ℍ[ℝ]` with `(α : ℍ[ℝ]) * χ - χ * (β : ℍ[ℝ]) = γ` if and only if
`α ≠ β ∧ α ≠ star β`. -/
theorem existsUnique_coeComplex_scalarSylvester (α β : ℂ) (γ : ℍ[ℝ]) :
    (∃! χ : ℍ[ℝ], (α : ℍ[ℝ]) * χ - χ * (β : ℍ[ℝ]) = γ) ↔ α ≠ β ∧ α ≠ star β := by
  refine ⟨fun ⟨χ, hχ, huniq⟩ ↦ ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨complexScalarSylvSolve α β γ, complexScalarSylvSolve_spec h₁ h₂ γ,
      fun _ h ↦ eq_complexScalarSylvSolve_of_sylv h₁ h₂ h⟩⟩
  · subst h1
    have hχ' : (α : ℍ[ℝ]) * (χ + 1) - (χ + 1) * (α : ℍ[ℝ]) = γ := by
      rw [mul_add, add_mul, mul_one, one_mul, ← hχ]; abel
    have hsub := congrArg (fun q ↦ q - χ) (huniq (χ + 1) hχ')
    simp only [add_sub_cancel_left, sub_self] at hsub
    exact one_ne_zero hsub
  · subst h2
    let j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
    have hj_comm' : ((star β : ℂ) : ℍ[ℝ]) * j = j * (β : ℍ[ℝ]) := by ext <;> simp [j]
    have hχ' : ((star β : ℂ) : ℍ[ℝ]) * (χ + j) - (χ + j) * (β : ℍ[ℝ]) = γ := by
      rw [mul_add, add_mul, hj_comm', ← hχ]; abel
    have hsub := congrArg (fun q ↦ q - χ) (huniq (χ + j) hχ')
    simp only [add_sub_cancel_left, sub_self] at hsub
    have hj1 := congrArg QuaternionAlgebra.imJ hsub
    norm_num [j] at hj1

private theorem star_mul_self_of_norm_eq_one {ξ : ℍ[ℝ]} (hξ : ‖ξ‖ = 1) : star ξ * ξ = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hξ, mul_one,
    Quaternion.coe_one]

private theorem mul_star_self_of_norm_eq_one {ξ : ℍ[ℝ]} (hξ : ‖ξ‖ = 1) : ξ * star ξ = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hξ, mul_one,
    Quaternion.coe_one]

/-- Every real quaternion `q` can be conjugated by a unit quaternion `ξ` (`‖ξ‖ = 1`) into its
canonical upper-half-plane complex representative `(Quaternion.stdUpperHalfRep q : ℍ[ℝ])`. -/
theorem exists_norm_eq_one_conj_stdUpperHalfRep (q : ℍ[ℝ]) :
    ∃ ξ : ℍ[ℝ], ‖ξ‖ = 1 ∧ star ξ * q * ξ = (Quaternion.stdUpperHalfRep q : ℍ[ℝ]) := by
  obtain ⟨u, hu0, hu⟩ :=
    (Quaternion.isQuatSimilar_iff _ _).mp (Quaternion.isQuatSimilar_coeComplex_stdUpperHalfRep q)
  let r : ℝ := ‖u‖⁻¹
  let ξ : ℍ[ℝ] := r • u
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hnorm_ne : ‖u‖ ≠ 0 := hnorm_pos.ne'
  have hξ_norm : ‖ξ‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnorm_pos, inv_mul_cancel₀ hnorm_ne]
  refine ⟨ξ, hξ_norm, ?_⟩
  have hstar_ξ : star ξ = ξ⁻¹ := by
    have hξ0 : ξ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ_norm; norm_num at hξ_norm
    exact mul_right_cancel₀ hξ0 ((star_mul_self_of_norm_eq_one hξ_norm).trans
      (inv_mul_cancel₀ hξ0).symm)
  have hξ_eq : ξ = (r : ℍ[ℝ]) * u := (Quaternion.coe_mul_eq_smul r u).symm
  have hc0 : (r : ℍ[ℝ]) ≠ 0 := fun h0 ↦ inv_ne_zero hnorm_ne (Quaternion.coe_injective h0)
  rw [hstar_ξ, hξ_eq, mul_inv_rev]
  calc
    (u⁻¹ * (r : ℍ[ℝ])⁻¹) * q * ((r : ℍ[ℝ]) * u) =
        u⁻¹ * ((r : ℍ[ℝ])⁻¹ * (q * (r : ℍ[ℝ])) * u) := by simp only [mul_assoc]
    _ = u⁻¹ * (((r : ℍ[ℝ])⁻¹ * (r : ℍ[ℝ])) * q * u) := by
      rw [← Quaternion.coe_commutes r q, mul_assoc (r : ℍ[ℝ])⁻¹ (r : ℍ[ℝ]) q]
    _ = (Quaternion.stdUpperHalfRep q : ℍ[ℝ]) := by
      rw [inv_mul_cancel₀ hc0, one_mul, ← mul_assoc u⁻¹ q u, hu]

/-- Unit-quaternion reduction for the scalar Sylvester operator: if `‖ξ₁‖ = 1` and `‖ξ₂‖ = 1`,
conjugating `α` by `ξ₁`, `β` by `ξ₂`, and transforming `χ ↦ star ξ₁ * χ * ξ₂` intertwines the
scalar Sylvester operators via `star ξ₁ * (α * χ - χ * β) * ξ₂`. -/
theorem unit_conj_scalarSylvester {ξ₁ ξ₂ : ℍ[ℝ]} (hξ₁ : ‖ξ₁‖ = 1) (hξ₂ : ‖ξ₂‖ = 1)
    (α β χ : ℍ[ℝ]) :
    (star ξ₁ * α * ξ₁) * (star ξ₁ * χ * ξ₂) - (star ξ₁ * χ * ξ₂) * (star ξ₂ * β * ξ₂) =
      star ξ₁ * (α * χ - χ * β) * ξ₂ := by
  have h1 := mul_star_self_of_norm_eq_one hξ₁
  have h2 := mul_star_self_of_norm_eq_one hξ₂
  have hleft : (star ξ₁ * α * ξ₁) * (star ξ₁ * χ * ξ₂) = star ξ₁ * (α * χ) * ξ₂ := by
    calc
      (star ξ₁ * α * ξ₁) * (star ξ₁ * χ * ξ₂) =
          star ξ₁ * α * (ξ₁ * star ξ₁) * χ * ξ₂ := by simp only [mul_assoc]
      _ = star ξ₁ * (α * χ) * ξ₂ := by rw [h1, mul_one, mul_assoc (star ξ₁) α χ]
  have hright : (star ξ₁ * χ * ξ₂) * (star ξ₂ * β * ξ₂) = star ξ₁ * (χ * β) * ξ₂ := by
    calc
      (star ξ₁ * χ * ξ₂) * (star ξ₂ * β * ξ₂) =
          star ξ₁ * χ * (ξ₂ * star ξ₂) * β * ξ₂ := by simp only [mul_assoc]
      _ = star ξ₁ * (χ * β) * ξ₂ := by rw [h2, mul_one, mul_assoc (star ξ₁) χ β]
  rw [hleft, hright, mul_sub, sub_mul]

/-- **Johnson's scalar quaternion Sylvester theorem**: for any quaternions `α, β, γ : ℍ[ℝ]`, the
scalar Sylvester equation `α * χ - χ * β = γ` admits a unique solution `χ : ℍ[ℝ]` if and only if
`α` and `β` are not quaternion-similar (`¬ Quaternion.IsQuatSimilar α β`). -/
theorem existsUnique_quatScalarSylvester_iff (α β γ : ℍ[ℝ]) :
    (∃! χ : ℍ[ℝ], α * χ - χ * β = γ) ↔ ¬ Quaternion.IsQuatSimilar α β := by
  obtain ⟨ξ₁, hξ₁, hα⟩ := exists_norm_eq_one_conj_stdUpperHalfRep α
  obtain ⟨ξ₂, hξ₂, hβ⟩ := exists_norm_eq_one_conj_stdUpperHalfRep β
  let αc : ℂ := Quaternion.stdUpperHalfRep α
  let βc : ℂ := Quaternion.stdUpperHalfRep β
  let γ' : ℍ[ℝ] := star ξ₁ * γ * ξ₂
  have hs1 := star_mul_self_of_norm_eq_one hξ₁; have hm1 := mul_star_self_of_norm_eq_one hξ₁
  have hs2 := star_mul_self_of_norm_eq_one hξ₂; have hm2 := mul_star_self_of_norm_eq_one hξ₂
  let e : ℍ[ℝ] ≃ ℍ[ℝ] :=
    { toFun := fun χ ↦ star ξ₁ * χ * ξ₂
      invFun := fun ψ ↦ ξ₁ * ψ * star ξ₂
      left_inv := fun χ ↦ by
        calc
          ξ₁ * (star ξ₁ * χ * ξ₂) * star ξ₂ = (ξ₁ * star ξ₁) * χ * (ξ₂ * star ξ₂) := by
            simp only [mul_assoc]
          _ = χ := by rw [hm1, hm2, one_mul, mul_one]
      right_inv := fun ψ ↦ by
        calc
          star ξ₁ * (ξ₁ * ψ * star ξ₂) * ξ₂ = (star ξ₁ * ξ₁) * ψ * (star ξ₂ * ξ₂) := by
            simp only [mul_assoc]
          _ = ψ := by rw [hs1, hs2, one_mul, mul_one] }
  have heq_iff : ∀ χ : ℍ[ℝ],
      (α * χ - χ * β = γ) ↔ ((αc : ℍ[ℝ]) * e χ - e χ * (βc : ℍ[ℝ]) = γ') := by
    intro χ
    have hconj := unit_conj_scalarSylvester hξ₁ hξ₂ α β χ
    rw [hα, hβ] at hconj
    change (α * χ - χ * β = γ) ↔
      (αc : ℍ[ℝ]) * (star ξ₁ * χ * ξ₂) - (star ξ₁ * χ * ξ₂) * (βc : ℍ[ℝ]) = star ξ₁ * γ * ξ₂
    rw [hconj]
    refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
    calc
      α * χ - χ * β = (ξ₁ * star ξ₁) * (α * χ - χ * β) * (ξ₂ * star ξ₂) := by
        rw [hm1, hm2, one_mul, mul_one]
      _ = ξ₁ * (star ξ₁ * (α * χ - χ * β) * ξ₂) * star ξ₂ := by simp only [mul_assoc]
      _ = (ξ₁ * star ξ₁) * γ * (ξ₂ * star ξ₂) := by rw [h]; simp only [mul_assoc]
      _ = γ := by rw [hm1, hm2, one_mul, mul_one]
  have hex : (∃! χ : ℍ[ℝ], α * χ - χ * β = γ) ↔
      (∃! ψ : ℍ[ℝ], (αc : ℍ[ℝ]) * ψ - ψ * (βc : ℍ[ℝ]) = γ') := by
    simp_rw [heq_iff]; exact e.existsUnique_congr (fun _ ↦ Iff.rfl)
  have hsim_iff : Quaternion.IsQuatSimilar α β ↔
      Quaternion.IsQuatSimilar (αc : ℍ[ℝ]) (βc : ℍ[ℝ]) := by
    have hsimα := Quaternion.isQuatSimilar_coeComplex_stdUpperHalfRep α
    have hsimβ := Quaternion.isQuatSimilar_coeComplex_stdUpperHalfRep β
    exact ⟨fun h ↦ hsimα.symm.trans (h.trans hsimβ), fun h ↦ hsimα.trans (h.trans hsimβ.symm)⟩
  rw [hex, existsUnique_coeComplex_scalarSylvester, hsim_iff, not_isQuatSimilar_coeComplex_iff]

/-! ### Section 3.2: Upper-triangular vector Sylvester equation and back substitution -/

/-- Recursive back-substitution solver for the upper-triangular quaternion Sylvester equation
$T x - x \lambda = b$ with `T : Matrix (Fin n) (Fin n) ℍ[ℝ]`, `lam : ℂ`, and `b : Fin n → ℍ[ℝ]`. -/
noncomputable def triuSylvSolve :
    ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℍ[ℝ] → ℂ → (Fin n → ℍ[ℝ]) → (Fin n → ℍ[ℝ])
  | 0, _, _, _ => 0
  | n + 1, T, lam, b =>
    let xLast := complexScalarSylvSolve (Quaternion.cFst (T (Fin.last n) (Fin.last n))) lam
      (b (Fin.last n))
    let bInit : Fin n → ℍ[ℝ] := fun i ↦ b i.castSucc - T i.castSucc (Fin.last n) * xLast
    Fin.snoc (triuSylvSolve (T.submatrix Fin.castSucc Fin.castSucc) lam bInit) xLast

/-- Base case `n = 0` of `triuSylvSolve`. -/
@[simp, grind =]
theorem triuSylvSolve_zero (T : Matrix (Fin 0) (Fin 0) ℍ[ℝ]) (lam : ℂ) (b : Fin 0 → ℍ[ℝ]) :
    triuSylvSolve T lam b = 0 := (rfl)

/-- Recursive step `n + 1` of `triuSylvSolve` partitioned as `Fin.snoc` of the leading `n`-vector
and the bottom scalar Sylvester solution. -/
theorem triuSylvSolve_succ {n : ℕ} (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) (lam : ℂ)
    (b : Fin (n + 1) → ℍ[ℝ]) :
    triuSylvSolve T lam b =
      let xLast := complexScalarSylvSolve (Quaternion.cFst (T (Fin.last n) (Fin.last n))) lam
        (b (Fin.last n))
      Fin.snoc (triuSylvSolve (T.submatrix Fin.castSucc Fin.castSucc) lam
        (fun i ↦ b i.castSucc - T i.castSucc (Fin.last n) * xLast)) xLast := (rfl)

/-- Bottom entry `Fin.last n` of `triuSylvSolve` on `Fin (n + 1)`, matching the bottom scalar
equation $T_{2,2} x_2 - x_2 \lambda = b_2$. -/
@[simp, grind =]
theorem triuSylvSolve_snoc_last {n : ℕ} (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) (lam : ℂ)
    (b : Fin (n + 1) → ℍ[ℝ]) :
    triuSylvSolve T lam b (Fin.last n) =
      complexScalarSylvSolve (Quaternion.cFst (T (Fin.last n) (Fin.last n))) lam
        (b (Fin.last n)) := by
  rw [triuSylvSolve_succ, Fin.snoc_last]

/-- Leading `n`-subvector of `triuSylvSolve` on `Fin (n + 1)`, matching the deflated block
equation $T_{1,1} x_1 - x_1 \lambda = b_1 - T_{1,2} x_2$. -/
@[simp, grind =]
theorem triuSylvSolve_snoc_castSucc {n : ℕ} (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ])
    (lam : ℂ) (b : Fin (n + 1) → ℍ[ℝ]) (i : Fin n) :
    triuSylvSolve T lam b i.castSucc =
      triuSylvSolve (T.submatrix Fin.castSucc Fin.castSucc) lam
        (fun k ↦ b k.castSucc - T k.castSucc (Fin.last n) * triuSylvSolve T lam b (Fin.last n))
        i := by
  rw [triuSylvSolve_snoc_last, triuSylvSolve_succ, Fin.snoc_castSucc]

/-- Single in-place step at index `i : Fin n` of the repaired upper-triangular Sylvester
back-substitution loop: overwrites `state i` with the scalar Sylvester solution `χ` and subtracts
`T k i * χ` from `state k` for all `k < i`. -/
noncomputable def algTriuSylvStep {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) (lam : ℂ) (i : Fin n)
    (state : Fin n → ℍ[ℝ]) : Fin n → ℍ[ℝ] :=
  let χ := complexScalarSylvSolve (Quaternion.cFst (T i i)) lam (state i)
  fun k ↦ if k = i then χ else if k < i then state k - T k i * χ else state k

/-- Downward loop executing `algTriuSylvStep` from `m - 1` down to `0` (for `m ≤ n`). -/
noncomputable def algTriuSylvLoop {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) (lam : ℂ) :
    ∀ (m : ℕ), m ≤ n → (Fin n → ℍ[ℝ]) → (Fin n → ℍ[ℝ])
  | 0, _, state => state
  | m + 1, hm, state =>
    algTriuSylvLoop T lam m (Nat.le_of_succ_le hm) (algTriuSylvStep T lam ⟨m, hm⟩ state)

/-- In-place iterative back-substitution algorithm for $T x - x \lambda = b$, sweeping `i` from
`n - 1` down to `0` and updating `b(0:i-1) <- b(0:i-1) - T(0:i-1, i) * b(i)`. -/
noncomputable def algTriuSylvIter {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) (lam : ℂ)
    (b : Fin n → ℍ[ℝ]) : Fin n → ℍ[ℝ] :=
  algTriuSylvLoop T lam n le_rfl b

/-- Defining formula for `algTriuSylvIter`. -/
theorem algTriuSylvIter_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) (lam : ℂ)
    (b : Fin n → ℍ[ℝ]) :
    algTriuSylvIter T lam b = algTriuSylvLoop T lam n le_rfl b := (rfl)

private theorem algTriuSylvLoop_preserves_ge {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) (lam : ℂ) :
    ∀ (m : ℕ) (hm : m ≤ n) (state : Fin n → ℍ[ℝ]) (j : Fin n),
      m ≤ j.val → algTriuSylvLoop T lam m hm state j = state j
  | 0, _, _, _, _ => rfl
  | m + 1, hm, state, j, hj => by
    rw [algTriuSylvLoop, algTriuSylvLoop_preserves_ge T lam m (Nat.le_of_succ_le hm) _ j
      (Nat.le_of_succ_le hj)]
    simp only [algTriuSylvStep]
    have hne : j ≠ ⟨m, hm⟩ := fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
    have hnlt : ¬ j < ⟨m, hm⟩ := by rw [Fin.lt_def]; dsimp; omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, ite_eq_right_iff.mpr fun h ↦ (hnlt h).elim]

private theorem algTriuSylvLoop_castSucc {n : ℕ}
    (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) (lam : ℂ) :
    ∀ (m : ℕ) (hm : m ≤ n) (state : Fin (n + 1) → ℍ[ℝ]) (k : Fin n),
      algTriuSylvLoop T lam m (Nat.le_succ_of_le hm) state k.castSucc =
        algTriuSylvLoop (T.submatrix Fin.castSucc Fin.castSucc) lam m hm
          (fun r ↦ state r.castSucc) k
  | 0, _, _, _ => rfl
  | m + 1, hm, state, k => by
    simp only [algTriuSylvLoop]
    rw [algTriuSylvLoop_castSucc T lam m (Nat.le_of_succ_le hm)]
    congr 1; funext r
    simp only [algTriuSylvStep, Matrix.submatrix_apply]
    let mFin : Fin n := ⟨m, hm⟩
    have hm_eq : (⟨m, hm⟩ : Fin n) = mFin := rfl
    have hcast_eq : (⟨m, Nat.le_succ_of_le hm⟩ : Fin (n + 1)) = mFin.castSucc := rfl
    rw [hm_eq, hcast_eq]
    by_cases h1 : r = mFin
    · subst h1; simp
    · have h1' : r.castSucc ≠ mFin.castSucc := fun h ↦ h1 (Fin.castSucc_injective n h)
      rw [ite_eq_right_iff.mpr fun h ↦ (h1' h).elim, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
      by_cases hlt : r < mFin
      · have hlt' : r.castSucc < mFin.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
        rw [ite_eq_left_iff.mpr fun h ↦ (h hlt').elim, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
      · have hlt' : ¬ r.castSucc < mFin.castSucc :=
          fun h ↦ hlt (Fin.castSucc_lt_castSucc_iff.mp h)
        rw [ite_eq_right_iff.mpr fun h ↦ (hlt' h).elim, ite_eq_right_iff.mpr fun h ↦ (hlt h).elim]

/-- The in-place iterative back-substitution loop `algTriuSylvIter` computes the exact same vector
as the block-recursive solver `triuSylvSolve`. -/
theorem algTriuSylvIter_eq_triuSylvSolve {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) (lam : ℂ)
    (b : Fin n → ℍ[ℝ]) :
    algTriuSylvIter T lam b = triuSylvSolve T lam b := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [algTriuSylvIter_def, algTriuSylvLoop,
        algTriuSylvLoop_preserves_ge T lam n (Nat.le_succ n) _ (Fin.last n) le_rfl]
      have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
      rw [hlast, triuSylvSolve_snoc_last]; simp [algTriuSylvStep]
    · rw [algTriuSylvIter_def, algTriuSylvLoop, algTriuSylvLoop_castSucc T lam n le_rfl,
        ← algTriuSylvIter_def, ih, triuSylvSolve_snoc_castSucc]
      congr 1; funext k
      have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
      rw [hlast, triuSylvSolve_snoc_last]
      simp [algTriuSylvStep, Fin.castSucc_ne_last k, Fin.castSucc_lt_last k]

private theorem mulVec_triu_snoc_castSucc {n : ℕ}
    {T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]} (y : Fin n → ℍ[ℝ]) (w : ℍ[ℝ]) (i : Fin n) :
    (T *ᵥ Fin.snoc y w) i.castSucc =
      (T.submatrix Fin.castSucc Fin.castSucc *ᵥ y) i + T i.castSucc (Fin.last n) * w := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Matrix.submatrix_apply]

private theorem mulVec_triu_snoc_last {n : ℕ}
    {T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]} (hT : T.IsUpperTriangular)
    (y : Fin n → ℍ[ℝ]) (w : ℍ[ℝ]) :
    (T *ᵥ Fin.snoc y w) (Fin.last n) = T (Fin.last n) (Fin.last n) * w := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_last]
  have hsum : ∑ k : Fin n, T (Fin.last n) k.castSucc * Fin.snoc (α := fun _ ↦ ℍ[ℝ]) y w k.castSucc =
      0 := Finset.sum_eq_zero fun k _ ↦ by
    have hk0 : T (Fin.last n) k.castSucc = 0 := hT (Fin.castSucc_lt_last k)
    rw [hk0, zero_mul]
  rw [hsum, zero_add]

private theorem not_mem_rightEigenvalues_submatrix_castSucc {n : ℕ}
    {T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]} (hT : T.IsUpperTriangular)
    {μ : ℍ[ℝ]} (hμ : μ ∉ T.rightEigenvalues) :
    μ ∉ (T.submatrix Fin.castSucc Fin.castSucc).rightEigenvalues := by
  intro hmem
  obtain ⟨y, hy⟩ := (Matrix.mem_rightEigenvalues_iff _ _).mp hmem
  obtain ⟨hy0, hy⟩ := (Matrix.isRightEigenpair_iff _ _ _).mp hy
  apply hμ
  rw [Matrix.mem_rightEigenvalues_iff]
  refine ⟨Fin.snoc y 0, (Matrix.isRightEigenpair_iff _ _ _).mpr
    ⟨fun h0 ↦ hy0 (funext fun i ↦ by simpa using congr_fun h0 i.castSucc), funext fun j ↦ ?_⟩⟩
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [mulVec_triu_snoc_last hT, Fin.snoc_last, mul_zero, zero_mul]
  · rw [mulVec_triu_snoc_castSucc, mul_zero, add_zero, Fin.snoc_castSucc]
    exact congr_fun hy i

/-- **Existence and uniqueness for upper-triangular quaternion Sylvester equations**: if
`T : Matrix (Fin n) (Fin n) ℍ[ℝ]` is upper triangular with complex diagonal entries
(`∀ i, cSnd (T i i) = 0`) and `(lam : ℍ[ℝ]) ∉ T.rightEigenvalues`, then for every right-hand side
`b : Fin n → ℍ[ℝ]`, `triuSylvSolve T lam b` is the unique vector `x : Fin n → ℍ[ℝ]` satisfying
`T *ᵥ x - (fun i ↦ x i * (lam : ℍ[ℝ])) = b`. -/
theorem existsUnique_triuSylv_eq_triuSylvSolve {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (lam : ℂ) (b : Fin n → ℍ[ℝ]) (hT : T.IsUpperTriangular)
    (hdiag : ∀ i : Fin n, Quaternion.cSnd (T i i) = 0)
    (hlam : (lam : ℍ[ℝ]) ∉ T.rightEigenvalues) :
    T *ᵥ triuSylvSolve T lam b - (fun i ↦ triuSylvSolve T lam b i * (lam : ℍ[ℝ])) = b ∧
      ∀ x : Fin n → ℍ[ℝ], T *ᵥ x - (fun i ↦ x i * (lam : ℍ[ℝ])) = b →
        x = triuSylvSolve T lam b := by
  induction n with
  | zero => refine ⟨funext fun i ↦ Fin.elim0 i, fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    let T₁₁ := T.submatrix Fin.castSucc Fin.castSucc
    have hT₁₁ : T₁₁.IsUpperTriangular := fun i j hij ↦ hT hij
    have hdiag₁₁ : ∀ i : Fin n, Quaternion.cSnd (T₁₁ i i) = 0 := fun i ↦ hdiag i.castSucc
    have hlam₁₁ : (lam : ℍ[ℝ]) ∉ T₁₁.rightEigenvalues :=
      not_mem_rightEigenvalues_submatrix_castSucc hT hlam
    let αLast : ℂ := Quaternion.cFst (T (Fin.last n) (Fin.last n))
    have hT_last : T (Fin.last n) (Fin.last n) = (αLast : ℍ[ℝ]) :=
      Quaternion.ext_cFst_cSnd (by simp [αLast]) (by simp [hdiag (Fin.last n)])
    have h_not_eig_of_comm :
        ∀ w : ℍ[ℝ], w ≠ 0 → (αLast : ℍ[ℝ]) * w = w * (lam : ℍ[ℝ]) → False := by
      intro w hw0 hw_comm
      let rhs : Fin n → ℍ[ℝ] := fun i ↦ -(T i.castSucc (Fin.last n) * w)
      have hy_sol := (ih T₁₁ rhs hT₁₁ hdiag₁₁ hlam₁₁).1
      let y : Fin n → ℍ[ℝ] := triuSylvSolve T₁₁ lam rhs
      apply hlam
      rw [Matrix.mem_rightEigenvalues_iff]
      refine ⟨Fin.snoc y w, (Matrix.isRightEigenpair_iff _ _ _).mpr
        ⟨fun h0 ↦ hw0 (by simpa using congr_fun h0 (Fin.last n)), funext fun j ↦ ?_⟩⟩
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [mulVec_triu_snoc_last hT, Fin.snoc_last, hT_last, hw_comm]
      · rw [mulVec_triu_snoc_castSucc, Fin.snoc_castSucc]
        have hi := congr_fun hy_sol i
        simp only [Pi.sub_apply, rhs] at hi
        exact eq_of_sub_eq_zero (by
          calc
            (T₁₁ *ᵥ y) i + T i.castSucc (Fin.last n) * w - y i * (lam : ℍ[ℝ]) =
                ((T₁₁ *ᵥ y) i - y i * (lam : ℍ[ℝ])) + T i.castSucc (Fin.last n) * w := by abel
            _ = -(T i.castSucc (Fin.last n) * w) + T i.castSucc (Fin.last n) * w := by rw [hi]
            _ = 0 := neg_add_cancel _)
    have hne₁ : αLast ≠ lam := fun heq ↦ h_not_eig_of_comm 1 one_ne_zero (by simp [heq])
    have hne₂ : αLast ≠ star lam := fun heq ↦ by
      have hj0 : (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) ≠ 0 := fun hj ↦ by
        have h := congrArg QuaternionAlgebra.imJ hj; norm_num at h
      exact h_not_eig_of_comm ⟨0, 0, 1, 0⟩ hj0 (by rw [heq]; ext <;> simp)
    let xLast := complexScalarSylvSolve αLast lam (b (Fin.last n))
    let bInit : Fin n → ℍ[ℝ] := fun i ↦ b i.castSucc - T i.castSucc (Fin.last n) * xLast
    obtain ⟨hsol₁₁, huniq₁₁⟩ := ih T₁₁ bInit hT₁₁ hdiag₁₁ hlam₁₁
    refine ⟨?_, fun x hx ↦ ?_⟩
    · funext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [Pi.sub_apply, triuSylvSolve_succ]
        rw [mulVec_triu_snoc_last hT, Fin.snoc_last]
        nth_rw 1 [hT_last]
        exact complexScalarSylvSolve_spec hne₁ hne₂ (b (Fin.last n))
      · simp only [Pi.sub_apply, triuSylvSolve_succ]
        rw [mulVec_triu_snoc_castSucc, Fin.snoc_castSucc]
        have hi := congr_fun hsol₁₁ i
        simp only [Pi.sub_apply, bInit] at hi
        calc
          (T₁₁ *ᵥ triuSylvSolve T₁₁ lam bInit) i + T i.castSucc (Fin.last n) * xLast -
              triuSylvSolve T₁₁ lam bInit i * (lam : ℍ[ℝ]) =
              ((T₁₁ *ᵥ triuSylvSolve T₁₁ lam bInit) i -
                triuSylvSolve T₁₁ lam bInit i * (lam : ℍ[ℝ])) +
                T i.castSucc (Fin.last n) * xLast := by abel
          _ = b i.castSucc := by rw [hi, sub_add_cancel]
    · have hsnoc_x : x = Fin.snoc (fun i ↦ x i.castSucc) (x (Fin.last n)) :=
        (Fin.snoc_init_self x).symm
      have hx_last_eq : (αLast : ℍ[ℝ]) * x (Fin.last n) - x (Fin.last n) * (lam : ℍ[ℝ]) =
          b (Fin.last n) := by
        have hlast := congr_fun hx (Fin.last n)
        simp only [Pi.sub_apply] at hlast
        rwa [hsnoc_x, mulVec_triu_snoc_last hT, Fin.snoc_last, hT_last] at hlast
      have hxLast : x (Fin.last n) = xLast :=
        eq_complexScalarSylvSolve_of_sylv hne₁ hne₂ hx_last_eq
      have hxInit_eq : T₁₁ *ᵥ (fun i ↦ x i.castSucc) -
          (fun i ↦ x i.castSucc * (lam : ℍ[ℝ])) = bInit := by
        funext i
        have hi := congr_fun hx i.castSucc
        simp only [Pi.sub_apply] at hi ⊢
        rw [hsnoc_x, mulVec_triu_snoc_castSucc, Fin.snoc_castSucc, hxLast] at hi
        dsimp [bInit]
        exact eq_sub_of_add_eq (by rw [← hi]; abel)
      rw [hsnoc_x, huniq₁₁ (fun i ↦ x i.castSucc) hxInit_eq, hxLast, triuSylvSolve_succ]

/-- Correctness of `triuSylvSolve`: for any upper-triangular `T` with complex diagonal entries and
`(lam : ℍ[ℝ]) ∉ T.rightEigenvalues`, `triuSylvSolve T lam b` solves
`T *ᵥ x - (fun i ↦ x i * (lam : ℍ[ℝ])) = b`. -/
theorem triuSylvSolve_spec {n : ℕ} {T : Matrix (Fin n) (Fin n) ℍ[ℝ]} {lam : ℂ}
    (b : Fin n → ℍ[ℝ]) (hT : T.IsUpperTriangular)
    (hdiag : ∀ i : Fin n, Quaternion.cSnd (T i i) = 0)
    (hlam : (lam : ℍ[ℝ]) ∉ T.rightEigenvalues) :
    T *ᵥ triuSylvSolve T lam b - (fun i ↦ triuSylvSolve T lam b i * (lam : ℍ[ℝ])) = b :=
  (existsUnique_triuSylv_eq_triuSylvSolve T lam b hT hdiag hlam).1

/-- Uniqueness of the upper-triangular Sylvester solution: under `T.IsUpperTriangular`,
`∀ i, cSnd (T i i) = 0`, and `(lam : ℍ[ℝ]) ∉ T.rightEigenvalues`, any solution `x` to
`T *ᵥ x - (fun i ↦ x i * (lam : ℍ[ℝ])) = b` equals `triuSylvSolve T lam b`. -/
theorem eq_triuSylvSolve_of_sylv {n : ℕ} {T : Matrix (Fin n) (Fin n) ℍ[ℝ]} {lam : ℂ}
    {x b : Fin n → ℍ[ℝ]} (hT : T.IsUpperTriangular)
    (hdiag : ∀ i : Fin n, Quaternion.cSnd (T i i) = 0)
    (hlam : (lam : ℍ[ℝ]) ∉ T.rightEigenvalues)
    (hx : T *ᵥ x - (fun i ↦ x i * (lam : ℍ[ℝ])) = b) :
    x = triuSylvSolve T lam b :=
  (existsUnique_triuSylv_eq_triuSylvSolve T lam b hT hdiag hlam).2 x hx

/-- Existence and uniqueness theorem for the upper-triangular quaternion Sylvester equation
$T x - x \lambda = b$. -/
theorem existsUnique_triuSylv {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) (lam : ℂ)
    (b : Fin n → ℍ[ℝ]) (hT : T.IsUpperTriangular)
    (hdiag : ∀ i : Fin n, Quaternion.cSnd (T i i) = 0)
    (hlam : (lam : ℍ[ℝ]) ∉ T.rightEigenvalues) :
    ∃! x : Fin n → ℍ[ℝ], T *ᵥ x - (fun i ↦ x i * (lam : ℍ[ℝ])) = b :=
  ⟨triuSylvSolve T lam b, triuSylvSolve_spec b hT hdiag hlam,
    fun _ hx ↦ eq_triuSylvSolve_of_sylv hT hdiag hlam hx⟩

/-- Correctness of the repaired iterative back-substitution solver `algTriuSylvIter`. -/
theorem algTriuSylvIter_spec {n : ℕ} {T : Matrix (Fin n) (Fin n) ℍ[ℝ]} {lam : ℂ}
    (b : Fin n → ℍ[ℝ]) (hT : T.IsUpperTriangular)
    (hdiag : ∀ i : Fin n, Quaternion.cSnd (T i i) = 0)
    (hlam : (lam : ℍ[ℝ]) ∉ T.rightEigenvalues) :
    T *ᵥ algTriuSylvIter T lam b - (fun i ↦ algTriuSylvIter T lam b i * (lam : ℍ[ℝ])) = b := by
  rw [algTriuSylvIter_eq_triuSylvSolve]
  exact triuSylvSolve_spec b hT hdiag hlam

/-! ### Literal step-4 column-index discrepancy in printed back substitution -/

/-- Single step of the literal printed back-substitution pseudocode at index `i : Fin n`: when
`0 < i.val`, step 4 subtracts column `i - 1` (`T k ⟨i.val - 1, _⟩ * χ`) instead of column `i`
from `state k` for `k < i`. -/
noncomputable def algTriuSylvLiteralStep {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) (lam : ℂ)
    (i : Fin n) (state : Fin n → ℍ[ℝ]) : Fin n → ℍ[ℝ] :=
  let χ := complexScalarSylvSolve (Quaternion.cFst (T i i)) lam (state i)
  fun k ↦
    if k = i then χ
    else if k < i then
      state k - T k ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ * χ
    else state k

private noncomputable def algTriuSylvLiteralLoop {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ])
    (lam : ℂ) : ∀ (m : ℕ), m ≤ n → (Fin n → ℍ[ℝ]) → (Fin n → ℍ[ℝ])
  | 0, _, state => state
  | m + 1, hm, state =>
    algTriuSylvLiteralLoop T lam m (Nat.le_of_succ_le hm)
      (algTriuSylvLiteralStep T lam ⟨m, hm⟩ state)

/-- Literal transcription of the printed back-substitution pseudocode loop, executing the column
`i - 1` update `b(0:i-1) <- b(0:i-1) - T(0:i-1, i-1) * b(i)` at each step. -/
noncomputable def algTriuSylvLiteral {n : ℕ} (T : Matrix (Fin n) (Fin n) ℍ[ℝ]) (lam : ℂ)
    (b : Fin n → ℍ[ℝ]) : Fin n → ℍ[ℝ] :=
  algTriuSylvLiteralLoop T lam n le_rfl b

/-- Concrete $2 \times 2$ non-Hermitian upper-triangular counterexample with distinct standardized
eigenvalues $1, 2 \in \mathbb{C}_+$ and $\lambda = 0 \notin \sigma_{\mathrm{R}}(T)$ showing that
the literal column-`i - 1` update in `algTriuSylvLiteral` fails to solve $T x - x \lambda = b$,
whereas the repaired column-`i` update in `algTriuSylvIter` solves it exactly. -/
theorem algTriuSylvLiteral_counterexample :
    ∃ (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (lam : ℂ) (b : Fin 2 → ℍ[ℝ]),
      T.IsUpperTriangular ∧
      ¬ T.IsHermitian ∧
      (∀ i : Fin 2, Quaternion.cSnd (T i i) = 0 ∧ 0 ≤ (Quaternion.cFst (T i i)).im) ∧
      T 0 0 = ((1 : ℂ) : ℍ[ℝ]) ∧
      T 1 1 = ((2 : ℂ) : ℍ[ℝ]) ∧
      (lam : ℍ[ℝ]) ∉ T.rightEigenvalues ∧
      T *ᵥ algTriuSylvLiteral T lam b -
        (fun i ↦ algTriuSylvLiteral T lam b i * (lam : ℍ[ℝ])) ≠ b ∧
      T *ᵥ algTriuSylvIter T lam b -
        (fun i ↦ algTriuSylvIter T lam b i * (lam : ℍ[ℝ])) = b := by
  let T : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => ((1 : ℂ) : ℍ[ℝ])
      | 0, 1 => ⟨0, 0, 1, 0⟩
      | 1, 0 => 0
      | 1, 1 => ((2 : ℂ) : ℍ[ℝ])
  let lam : ℂ := 0
  let b : Fin 2 → ℍ[ℝ] := ![0, ((2 : ℂ) : ℍ[ℝ])]
  have hT : T.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [T] at hij ⊢
  have hnotH : ¬ T.IsHermitian := by
    intro hH
    have h01 := congrArg QuaternionAlgebra.imJ (congr_fun₂ hH 0 1)
    simp [T, Matrix.conjTranspose_apply] at h01
  have hdiag : ∀ i : Fin 2, Quaternion.cSnd (T i i) = 0 ∧ 0 ≤ (Quaternion.cFst (T i i)).im := by
    intro i
    fin_cases i <;> simp [T]
  have hlam : (lam : ℍ[ℝ]) ∉ T.rightEigenvalues := by
    intro hmem
    rw [Matrix.mem_rightEigenvalues_iff] at hmem
    obtain ⟨x, hx⟩ := hmem
    rw [Matrix.isRightEigenpair_iff] at hx
    obtain ⟨hx0, hx⟩ := hx
    have h1 := congr_fun hx 1
    have h0 := congr_fun hx 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, T, Matrix.of_apply, lam,
      Quaternion.coeComplex_zero, mul_zero, zero_mul, zero_add] at h0 h1
    have hx1 : x 1 = 0 := by
      have h20 : (((2 : ℂ) : ℍ[ℝ])) ≠ 0 := by
        intro h2
        have hr := congrArg QuaternionAlgebra.re h2
        simp at hr
      exact (mul_eq_zero.mp h1).resolve_left h20
    rw [hx1, mul_zero, add_zero, Quaternion.coeComplex_one, one_mul] at h0
    apply hx0
    funext i
    fin_cases i <;> assumption
  refine ⟨T, lam, b, hT, hnotH, hdiag, rfl, rfl, hlam, ?_,
    algTriuSylvIter_spec b hT (fun i ↦ (hdiag i).1) hlam⟩
  intro hlit
  have h0 := congr_fun hlit 0
  have hsol1 : complexScalarSylvSolve 2 0 (((2 : ℂ) : ℍ[ℝ])) = 1 := by
    apply Quaternion.ext_cFst_cSnd <;> simp
  have hsol0 : complexScalarSylvSolve 1 0 (-1 : ℍ[ℝ]) = -1 := by
    apply Quaternion.ext_cFst_cSnd <;> simp
  have hxLit1 : algTriuSylvLiteral T lam b 1 = 1 := by
    simp [algTriuSylvLiteral, algTriuSylvLiteralLoop, algTriuSylvLiteralStep, T, lam, b, hsol1]
  have hxLit0 : algTriuSylvLiteral T lam b 0 = -1 := by
    simp [algTriuSylvLiteral, algTriuSylvLiteralLoop, algTriuSylvLiteralStep, T, lam, b, hsol1,
      hsol0]
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hxLit0, hxLit1, T, lam, b,
    Matrix.of_apply, Quaternion.coeComplex_zero, mul_zero, sub_zero] at h0
  have hj := congrArg QuaternionAlgebra.imJ h0
  simp at hj

end Papers.arxiv_2511_02232
