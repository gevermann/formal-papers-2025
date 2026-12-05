module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Houcine Bergou, Soumia Boucherouite,
   Aritra Dutta, Xin Li, Anna Ma, "Where Have All the Kaczmarz Iterates Gone?",
   arXiv:2510.08563, https://arxiv.org/abs/2510.08563. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Kaczmarz
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Probability.ProductMeasure

/-!
# Kaczmarz Carriers, Subspace Projections, Condition Numbers, and Markov Trajectories

This module develops the foundational Euclidean carriers, subspace decompositions, matrix norms,
and randomized Kaczmarz (RK) Markov-chain measure infrastructure used in the formalization of
Bergou, Boucherouite, Dutta, Li, and Ma, *"Where Have All the Kaczmarz Iterates Gone?"*
(`arXiv:2510.08563`). All declarations reside in `Papers.arxiv_2510_08563` and are proved in
Lean with standard Lean axioms.

## Main declarations

- **Row vectors and inner-product bridges**: `rowVec`, `inner_rowVec`, `inner_self_rowVec`,
  `sum_inner_rowVec_mul`, `sum_norm_sq_inner_rowVec`, `sum_mul_inner_rowVec`.
- **Consistency, least squares, row space, and null space**: `IsConsistent`, `leastSquaresSol`,
  `rowSpace`, `nullSpace`, `nullSpace_eq_rowSpace_orthogonal`, `rowSpace_eq_nullSpace_orthogonal`,
  `rowVec_mem_rowSpace`, `leastSquaresSol_mem_rowSpace`,
  `isLeastSquaresSol_iff_sub_leastSquaresSol_mem_nullSpace`.
- **Orthogonal projections (`v^r`, `v^n`)**: `rowProj`, `nullProj`, `rowProj_add_nullProj`,
  `inner_rowProj_nullProj`, `norm_sq_eq_norm_rowProj_sq_add_norm_nullProj_sq`,
  `toEuclideanLin_nullProj`, `toEuclideanLin_rowProj`, `inner_rowVec_nullProj`,
  `inner_rowVec_rowProj`, `sub_mem_rowSpace_iff_nullProj_eq`.
- **Frobenius norm and scaled condition number**: `frobeniusNorm`,
  `frobeniusNorm_sq_eq_sum_singularValues_sq`, `minPosSingularValue_sq_le_frobeniusNorm_sq`,
  `scaledCondNumber`, `one_le_scaledCondNumber`, `one_sub_inv_scaledCondNumber_nonneg`,
  `one_sub_inv_scaledCondNumber_lt_one`.
- **RK update, infinite product measure, trajectory, and one-step Markov identities**: `rkStep`,
  `ofLp_rkStep_eq_kaczmarzStep`, `rkStep_error_decomp`, `norm_rkStep_error_sq`, `rkRowProb`,
  `rkRowPMF`, `rkMeasure`, `rkTrajectory`, `integrable_comp_rkTrajectory`,
  `integral_comp_rkTrajectory_zero`, `integral_comp_rkTrajectory_succ`,
  `sum_rkRowProb_norm_rkStep_error_sq_le`, `sum_rkRowProb_inner_rkStep_error`.

## Source correspondence

- `\label{eq:ka}` and `\label{eq:rknoisy}` (`Final_SIMAX_Submission_2025.tex`): `rkStep`,
  `ofLp_rkStep_eq_kaczmarzStep`, `rkRowProb`, `rkRowPMF`, `rkMeasure`, `rkTrajectory`.
- `\label{notations}`: `rowVec`, `leastSquaresSol`, `rowSpace`, `nullSpace`, `rowProj`,
  `nullProj`, `frobeniusNorm`, `scaledCondNumber`.
- `\label{1star}` (Section `\label{sec:singular_vectors}`): `rkStep_error_decomp`,
  `norm_rkStep_error_sq`, `sum_rkRowProb_norm_rkStep_error_sq_le`,
  `sum_rkRowProb_inner_rkStep_error`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_08563

open scoped Matrix InnerProductSpace ENNReal

/-! ### 1. Row vectors and Euclidean inner-product bridges -/

section RowVectors

variable {m n : ℕ}

/-- The `i`-th row of `A : Matrix (Fin m) (Fin n) ℝ` viewed in `EuclideanSpace ℝ (Fin n)`. -/
def rowVec (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A i)

/-- Definitional unfolding of `rowVec`. -/
theorem rowVec_def (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowVec A i = WithLp.toLp 2 (A i) := by
  rfl

/-- Extracting the underlying coordinate function of `rowVec A i` recovers the row `A i`. -/
@[simp, grind =]
theorem ofLp_rowVec (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (rowVec A i).ofLp = A i := by
  rw [rowVec_def]

/-- Every row vector of the zero matrix is zero. -/
@[simp, grind =]
theorem rowVec_zero (i : Fin m) :
    rowVec (0 : Matrix (Fin m) (Fin n) ℝ) i = 0 := by
  ext j
  simp [rowVec_def]

/-- The Euclidean inner product `⟪rowVec A i, x⟫` equals the `i`-th coordinate of `A x`. -/
theorem inner_rowVec (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (rowVec A i) x = (A.toEuclideanLin x).ofLp i := by
  simp only [rowVec_def, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

/-- Symmetric form `⟪x, rowVec A i⟫ = (A x)_i`. -/
theorem inner_self_rowVec (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin m) :
    inner ℝ x (rowVec A i) = (A.toEuclideanLin x).ofLp i := by
  rw [real_inner_comm, inner_rowVec]

/-- Summing `⟪rowVec A i, x⟫ * ⟪rowVec A i, y⟫` over rows gives `⟪A x, A y⟫`. -/
theorem sum_inner_rowVec_mul (A : Matrix (Fin m) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin m, inner ℝ (rowVec A i) x * inner ℝ (rowVec A i) y =
      inner ℝ (A.toEuclideanLin x) (A.toEuclideanLin y) := by
  simp_rw [inner_rowVec, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    mul_comm]

/-- Summing `⟪rowVec A i, x⟫ ^ 2` over rows equals `‖A x‖ ^ 2`. -/
theorem sum_norm_sq_inner_rowVec (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin m, (inner ℝ (rowVec A i) x) ^ 2 = ‖A.toEuclideanLin x‖ ^ 2 := by
  simpa [sq, real_inner_self_eq_norm_sq] using sum_inner_rowVec_mul A x x

/-- Summing `w_i * ⟪rowVec A i, y⟫` over rows equals `⟪w, A y⟫`. -/
theorem sum_mul_inner_rowVec (A : Matrix (Fin m) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin m, w.ofLp i * inner ℝ (rowVec A i) y =
      inner ℝ w (A.toEuclideanLin y) := by
  simp_rw [inner_rowVec, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    mul_comm]

end RowVectors

/-! ### 2. Consistency, least squares, row space, and null space -/

section SubspacesAndLeastSquares

variable {m n : ℕ}

/-- A real linear system `A x = b` is consistent when `b` lies in the range of `A`. -/
def IsConsistent (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ x : EuclideanSpace ℝ (Fin n), A.toEuclideanLin x = b

/-- Definitional characterization of `IsConsistent`. -/
theorem isConsistent_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    IsConsistent A b ↔ ∃ x : EuclideanSpace ℝ (Fin n), A.toEuclideanLin x = b := by
  rfl

/-- `IsConsistent A b` holds if and only if `b ∈ LinearMap.range A.toEuclideanLin`. -/
theorem isConsistent_iff_mem_range (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    IsConsistent A b ↔ b ∈ LinearMap.range A.toEuclideanLin := by
  rfl

/-- The minimum-norm Euclidean least-squares solution `A⁺ b` of `(A, b)`. -/
noncomputable def leastSquaresSol (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  A.pinv.toEuclideanLin b

/-- Definitional formula for `leastSquaresSol`. -/
theorem leastSquaresSol_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    leastSquaresSol A b = A.pinv.toEuclideanLin b := by
  rfl

/-- The least-squares solution for the zero matrix is `0`. -/
@[simp, grind =]
theorem leastSquaresSol_zero_left (b : EuclideanSpace ℝ (Fin m)) :
    leastSquaresSol (0 : Matrix (Fin m) (Fin n) ℝ) b = 0 := by
  simp [leastSquaresSol_def]

/-- The least-squares solution for the zero right-hand side is `0`. -/
@[simp, grind =]
theorem leastSquaresSol_zero_right (A : Matrix (Fin m) (Fin n) ℝ) :
    leastSquaresSol A 0 = 0 := by
  simp [leastSquaresSol_def]

/-- `leastSquaresSol A b` is a Euclidean least-squares minimizer for `(A, b)`. -/
theorem isLeastSquaresSol_leastSquaresSol (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    A.IsLeastSquaresSol b (leastSquaresSol A b) := by
  rw [leastSquaresSol_def]
  exact Matrix.isLeastSquaresSol_pinv A b

/-- When `(A, b)` is consistent, `leastSquaresSol A b` solves `A x = b` exactly. -/
theorem toEuclideanLin_leastSquaresSol_of_isConsistent {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (h : IsConsistent A b) :
    A.toEuclideanLin (leastSquaresSol A b) = b := by
  obtain ⟨x, rfl⟩ := h
  rw [leastSquaresSol_def]
  have hmul : A.toEuclideanLin (A.pinv.toEuclideanLin (A.toEuclideanLin x)) =
      (A * A.pinv * A).toEuclideanLin x := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hmul, Matrix.mul_pinv_mul_self]

/-- When `A` has trivial kernel and `A x = b`, `leastSquaresSol A b = x`. -/
theorem leastSquaresSol_eq_of_injective {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hinj : Function.Injective A.toEuclideanLin) (hx : A.toEuclideanLin x = b) :
    leastSquaresSol A b = x :=
  hinj ((toEuclideanLin_leastSquaresSol_of_isConsistent ⟨x, hx⟩).trans hx.symm)

/-- The row space `range (Aᵀ)` of `A` as a submodule of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def rowSpace (A : Matrix (Fin m) (Fin n) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.range Aᵀ.toEuclideanLin

/-- The null space `ker A` of `A` as a submodule of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def nullSpace (A : Matrix (Fin m) (Fin n) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.ker A.toEuclideanLin

/-- Definitional formula for `rowSpace`. -/
theorem rowSpace_def (A : Matrix (Fin m) (Fin n) ℝ) :
    rowSpace A = LinearMap.range Aᵀ.toEuclideanLin := by
  rfl

/-- Definitional formula for `nullSpace`. -/
theorem nullSpace_def (A : Matrix (Fin m) (Fin n) ℝ) :
    nullSpace A = LinearMap.ker A.toEuclideanLin := by
  rfl

/-- Membership in `nullSpace A` means `A.toEuclideanLin v = 0`. -/
theorem mem_nullSpace_iff (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ nullSpace A ↔ A.toEuclideanLin v = 0 := by
  rw [nullSpace_def]
  exact LinearMap.mem_ker

private lemma transpose_toEuclideanLin_eq_adjoint (A : Matrix (Fin m) (Fin n) ℝ) :
    Aᵀ.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

/-- The null space of `A` is the orthogonal complement of the row space of `A`. -/
theorem nullSpace_eq_rowSpace_orthogonal (A : Matrix (Fin m) (Fin n) ℝ) :
    nullSpace A = (rowSpace A)ᗮ := by
  ext v
  rw [mem_nullSpace_iff, rowSpace_def, transpose_toEuclideanLin_eq_adjoint,
    Submodule.mem_orthogonal']
  simp only [LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    LinearMap.adjoint_inner_right]
  constructor
  · intro hv y
    rw [hv, inner_zero_left]
  · intro hv
    exact inner_self_eq_zero.mp (hv (A.toEuclideanLin v))

/-- The row space of `A` is the orthogonal complement of the null space of `A`. -/
theorem rowSpace_eq_nullSpace_orthogonal (A : Matrix (Fin m) (Fin n) ℝ) :
    rowSpace A = (nullSpace A)ᗮ := by
  rw [nullSpace_eq_rowSpace_orthogonal, Submodule.orthogonal_orthogonal]

/-- If `A` has full column rank (injective `A.toEuclideanLin`), its row space is all of `ℝ^n`. -/
theorem rowSpace_eq_top_of_injective {A : Matrix (Fin m) (Fin n) ℝ}
    (hinj : Function.Injective A.toEuclideanLin) :
    rowSpace A = ⊤ := by
  rw [rowSpace_eq_nullSpace_orthogonal, nullSpace_def, LinearMap.ker_eq_bot.mpr hinj]
  simp

/-- Every row vector `rowVec A i` belongs to `rowSpace A`. -/
theorem rowVec_mem_rowSpace (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowVec A i ∈ rowSpace A := by
  rw [rowSpace_def]
  refine ⟨EuclideanSpace.single i 1, ?_⟩
  ext j
  simp [rowVec_def, Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single]

/-- The Moore–Penrose least-squares solution `leastSquaresSol A b` lies in `rowSpace A`. -/
theorem leastSquaresSol_mem_rowSpace (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    leastSquaresSol A b ∈ rowSpace A := by
  have hpinv : A.pinv = Aᵀ * (A.pinvᵀ * A.pinv) := by
    calc A.pinv = (A.pinv * A) * A.pinv := (Matrix.pinv_mul_self_mul_pinv A).symm
      _ = (A.pinv * A)ᴴ * A.pinv := by rw [(Matrix.isHermitian_pinv_mul A).eq]
      _ = Aᴴ * A.pinvᴴ * A.pinv := by rw [Matrix.conjTranspose_mul]
      _ = Aᵀ * (A.pinvᵀ * A.pinv) := by
            simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
  rw [rowSpace_def]
  refine ⟨(A.pinvᵀ * A.pinv).toEuclideanLin b, ?_⟩
  rw [leastSquaresSol_def]
  conv_rhs => rw [hpinv]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- A vector `x` is a least-squares solution for `(A, b)` iff `x - A⁺ b ∈ nullSpace A`. -/
theorem isLeastSquaresSol_iff_sub_leastSquaresSol_mem_nullSpace
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} :
    A.IsLeastSquaresSol b x ↔ x - leastSquaresSol A b ∈ nullSpace A := by
  rw [Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq, mem_nullSpace_iff, map_sub, sub_eq_zero,
    leastSquaresSol_def, Matrix.toEuclideanLin, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same]

end SubspacesAndLeastSquares

/-! ### 3. Orthogonal projections onto row space and null space -/

section OrthogonalProjections

variable {m n : ℕ}

/-- The orthogonal projection `v^r` of `v` onto `rowSpace A`. -/
noncomputable def rowProj (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (rowSpace A).starProjection v

/-- The orthogonal projection `v^n` of `v` onto `nullSpace A`. -/
noncomputable def nullProj (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (nullSpace A).starProjection v

/-- Definitional formula for `rowProj`. -/
theorem rowProj_def (A : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    rowProj A v = (rowSpace A).starProjection v := by
  rfl

/-- Definitional formula for `nullProj`. -/
theorem nullProj_def (A : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    nullProj A v = (nullSpace A).starProjection v := by
  rfl

/-- `rowProj A 0 = 0`. -/
@[simp, grind =]
theorem rowProj_zero (A : Matrix (Fin m) (Fin n) ℝ) : rowProj A 0 = 0 := by
  rw [rowProj_def]
  exact map_zero _

/-- `nullProj A 0 = 0`. -/
@[simp, grind =]
theorem nullProj_zero (A : Matrix (Fin m) (Fin n) ℝ) : nullProj A 0 = 0 := by
  rw [nullProj_def]
  exact map_zero _

/-- Additivity of `rowProj A`. -/
theorem rowProj_add (A : Matrix (Fin m) (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    rowProj A (u + v) = rowProj A u + rowProj A v := by
  simp only [rowProj_def, map_add]

/-- Additivity of `nullProj A`. -/
theorem nullProj_add (A : Matrix (Fin m) (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    nullProj A (u + v) = nullProj A u + nullProj A v := by
  simp only [nullProj_def, map_add]

/-- Subtraction compatibility of `rowProj A`. -/
theorem rowProj_sub (A : Matrix (Fin m) (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    rowProj A (u - v) = rowProj A u - rowProj A v := by
  simp only [rowProj_def, map_sub]

/-- Subtraction compatibility of `nullProj A`. -/
theorem nullProj_sub (A : Matrix (Fin m) (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    nullProj A (u - v) = nullProj A u - nullProj A v := by
  simp only [nullProj_def, map_sub]

/-- Scalar-multiplication compatibility of `rowProj A`. -/
theorem rowProj_smul (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    rowProj A (c • v) = c • rowProj A v := by
  simp only [rowProj_def, map_smul]

/-- Scalar-multiplication compatibility of `nullProj A`. -/
theorem nullProj_smul (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    nullProj A (c • v) = c • nullProj A v := by
  simp only [nullProj_def, map_smul]

/-- `rowProj A v` lies in `rowSpace A`. -/
theorem rowProj_mem_rowSpace (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    rowProj A v ∈ rowSpace A := by
  rw [rowProj_def]
  exact Submodule.starProjection_apply_mem (rowSpace A) v

/-- `nullProj A v` lies in `nullSpace A`. -/
theorem nullProj_mem_nullSpace (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    nullProj A v ∈ nullSpace A := by
  rw [nullProj_def]
  exact Submodule.starProjection_apply_mem (nullSpace A) v

/-- `rowProj A v` lies in `(ker A.toEuclideanLin)ᗮ`. -/
theorem rowProj_mem_orthogonal_ker (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    rowProj A v ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
  rw [← nullSpace_def, ← rowSpace_eq_nullSpace_orthogonal]
  exact rowProj_mem_rowSpace A v

/-- Orthogonal decomposition `v^r + v^n = v`. -/
theorem rowProj_add_nullProj (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    rowProj A v + nullProj A v = v := by
  rw [rowProj_def, nullProj_def, nullSpace_eq_rowSpace_orthogonal]
  exact Submodule.starProjection_add_starProjection_orthogonal v

/-- Orthogonal decomposition `v^n + v^r = v`. -/
theorem nullProj_add_rowProj (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    nullProj A v + rowProj A v = v := by
  rw [add_comm, rowProj_add_nullProj]

/-- The row-space projection of `u` is orthogonal to the null-space projection of `v`. -/
theorem inner_rowProj_nullProj (A : Matrix (Fin m) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (rowProj A u) (nullProj A v) = 0 := by
  have hv : nullProj A v ∈ (rowSpace A)ᗮ := by
    rw [← nullSpace_eq_rowSpace_orthogonal]
    exact nullProj_mem_nullSpace A v
  rw [real_inner_comm]
  exact ((Submodule.mem_orthogonal' _ _).mp hv) (rowProj A u) (rowProj_mem_rowSpace A u)

/-- Pythagorean norm identity `‖v‖ ^ 2 = ‖v^r‖ ^ 2 + ‖v^n‖ ^ 2`. -/
theorem norm_sq_eq_norm_rowProj_sq_add_norm_nullProj_sq (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 = ‖rowProj A v‖ ^ 2 + ‖nullProj A v‖ ^ 2 := by
  rw [rowProj_def, nullProj_def, nullSpace_eq_rowSpace_orthogonal]
  exact Submodule.norm_sq_eq_add_norm_sq_starProjection v (rowSpace A)

/-- `rowProj A v = v` iff `v ∈ rowSpace A`. -/
theorem rowProj_eq_self_iff (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    rowProj A v = v ↔ v ∈ rowSpace A := by
  rw [rowProj_def]
  exact Submodule.starProjection_eq_self_iff

/-- `nullProj A v = 0` iff `v ∈ rowSpace A`. -/
theorem nullProj_eq_zero_iff (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    nullProj A v = 0 ↔ v ∈ rowSpace A := by
  rw [nullProj_def, Submodule.starProjection_apply_eq_zero_iff,
    ← rowSpace_eq_nullSpace_orthogonal]

/-- `nullProj A v = v` iff `v ∈ nullSpace A`. -/
theorem nullProj_eq_self_iff (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    nullProj A v = v ↔ v ∈ nullSpace A := by
  rw [nullProj_def]
  exact Submodule.starProjection_eq_self_iff

/-- `rowProj A v = 0` iff `v ∈ nullSpace A`. -/
theorem rowProj_eq_zero_iff (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    rowProj A v = 0 ↔ v ∈ nullSpace A := by
  rw [rowProj_def, Submodule.starProjection_apply_eq_zero_iff,
    ← nullSpace_eq_rowSpace_orthogonal]

/-- Idempotence of `rowProj A`. -/
@[simp, grind =]
theorem rowProj_rowProj (A : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    rowProj A (rowProj A v) = rowProj A v :=
  (rowProj_eq_self_iff A _).mpr (rowProj_mem_rowSpace A v)

/-- Idempotence of `nullProj A`. -/
@[simp, grind =]
theorem nullProj_nullProj (A : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    nullProj A (nullProj A v) = nullProj A v :=
  (nullProj_eq_self_iff A _).mpr (nullProj_mem_nullSpace A v)

/-- Applying `rowProj A` to `nullProj A v` yields `0`. -/
@[simp, grind =]
theorem rowProj_nullProj (A : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    rowProj A (nullProj A v) = 0 :=
  (rowProj_eq_zero_iff A _).mpr (nullProj_mem_nullSpace A v)

/-- Applying `nullProj A` to `rowProj A v` yields `0`. -/
@[simp, grind =]
theorem nullProj_rowProj (A : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    nullProj A (rowProj A v) = 0 :=
  (nullProj_eq_zero_iff A _).mpr (rowProj_mem_rowSpace A v)

/-- `A` annihilates `nullProj A v`. -/
@[simp, grind =]
theorem toEuclideanLin_nullProj (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    A.toEuclideanLin (nullProj A v) = 0 :=
  (mem_nullSpace_iff A _).mp (nullProj_mem_nullSpace A v)

/-- Applying `A` to `rowProj A v` gives `A v`. -/
@[simp, grind =]
theorem toEuclideanLin_rowProj (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    A.toEuclideanLin (rowProj A v) = A.toEuclideanLin v := by
  conv_rhs => rw [← rowProj_add_nullProj A v]
  rw [map_add, toEuclideanLin_nullProj, add_zero]

/-- Every row of `A` is orthogonal to `nullProj A v`. -/
@[simp, grind =]
theorem inner_rowVec_nullProj (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (rowVec A i) (nullProj A v) = 0 := by
  rw [inner_rowVec, toEuclideanLin_nullProj, PiLp.zero_apply]

/-- Inner product of any row of `A` with `rowProj A v` equals that with `v`. -/
@[simp, grind =]
theorem inner_rowVec_rowProj (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (rowVec A i) (rowProj A v) = inner ℝ (rowVec A i) v := by
  rw [inner_rowVec, inner_rowVec, toEuclideanLin_rowProj]

/-- `rowProj A` fixes `leastSquaresSol A b`. -/
@[simp, grind =]
theorem rowProj_leastSquaresSol (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    rowProj A (leastSquaresSol A b) = leastSquaresSol A b :=
  (rowProj_eq_self_iff A _).mpr (leastSquaresSol_mem_rowSpace A b)

/-- `nullProj A` kills `leastSquaresSol A b`. -/
@[simp, grind =]
theorem nullProj_leastSquaresSol (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    nullProj A (leastSquaresSol A b) = 0 :=
  (nullProj_eq_zero_iff A _).mpr (leastSquaresSol_mem_rowSpace A b)

/-- `x - y ∈ rowSpace A` holds iff `nullProj A x = nullProj A y`. -/
theorem sub_mem_rowSpace_iff_nullProj_eq (A : Matrix (Fin m) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    x - y ∈ rowSpace A ↔ nullProj A x = nullProj A y := by
  rw [← nullProj_eq_zero_iff A (x - y), nullProj_sub, sub_eq_zero]

end OrthogonalProjections

/-! ### 4. Frobenius norm and scaled condition number -/

section FrobeniusAndCondition

variable {m n : ℕ}

/-- The Frobenius norm `‖A‖_F = √(∑_{i, j} A_{ij}^2)` of `A : Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def frobeniusNorm (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2)

/-- Definitional formula for `frobeniusNorm`. -/
theorem frobeniusNorm_def (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm A = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) := by
  rfl

/-- `frobeniusNorm A` is nonnegative. -/
theorem frobeniusNorm_nonneg (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frobeniusNorm A := by
  rw [frobeniusNorm_def]
  exact Real.sqrt_nonneg _

/-- The Frobenius norm of the zero matrix is `0`. -/
@[simp, grind =]
theorem frobeniusNorm_zero :
    frobeniusNorm (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  simp [frobeniusNorm_def]

/-- Squared Frobenius norm as the double sum of squared entries. -/
theorem frobeniusNorm_sq (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm A ^ 2 = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by
  rw [frobeniusNorm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Squared Frobenius norm as the sum of squared Euclidean row norms. -/
theorem frobeniusNorm_sq_eq_sum_rowVec (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm A ^ 2 = ∑ i : Fin m, ‖rowVec A i‖ ^ 2 := by
  rw [frobeniusNorm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp [rowVec_def, Real.norm_eq_abs, sq_abs]

/-- `0 < frobeniusNorm A` if and only if `A ≠ 0`. -/
theorem frobeniusNorm_pos_iff {A : Matrix (Fin m) (Fin n) ℝ} :
    0 < frobeniusNorm A ↔ A ≠ 0 := by
  rw [frobeniusNorm_def, Real.sqrt_pos, ne_eq]
  have hnn : ∀ i : Fin m, 0 ≤ ∑ j : Fin n, (A i j) ^ 2 := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · intro hpos h0
    simp [h0] at hpos
  · intro hne
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hnn i) fun h0 ↦ hne ?_
    have hsum := Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hnn i) |>.mp h0.symm
    ext i j
    have hi := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (A i j)) |>.mp
      (hsum i (Finset.mem_univ i))
    exact sq_eq_zero_iff.mp (hi j (Finset.mem_univ j))

/-- `frobeniusNorm A = 0` if and only if `A = 0`. -/
theorem frobeniusNorm_eq_zero_iff {A : Matrix (Fin m) (Fin n) ℝ} :
    frobeniusNorm A = 0 ↔ A = 0 := by
  rw [← not_iff_not, ← ne_eq, ← ne_eq, ← frobeniusNorm_pos_iff]
  exact ⟨fun h ↦ lt_of_le_of_ne (frobeniusNorm_nonneg A) h.symm, fun h ↦ h.ne'⟩

/-- Squared Frobenius norm equals the sum of squared singular values. -/
theorem frobeniusNorm_sq_eq_sum_singularValues_sq (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm A ^ 2 = ∑ j : Fin n, A.toEuclideanLin.singularValues j ^ 2 := by
  let T := A.toEuclideanLin
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    simp [finrank_euclideanSpace]
  let v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    T.rightSingularBasis.reindex (finCongr hdim)
  have hnorm_v (k : Fin n) : ‖T (v k)‖ ^ 2 = T.singularValues k ^ 2 := by
    simp [v, OrthonormalBasis.reindex_apply]
  calc frobeniusNorm A ^ 2
      = ∑ i : Fin m, ‖rowVec A i‖ ^ 2 := frobeniusNorm_sq_eq_sum_rowVec A
    _ = ∑ i : Fin m, ∑ k : Fin n, ‖inner ℝ (v k) (rowVec A i)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (v.sum_sq_norm_inner_right (rowVec A i)).symm
    _ = ∑ k : Fin n, ∑ i : Fin m, (inner ℝ (rowVec A i) (v k)) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
    _ = ∑ k : Fin n, ‖T (v k)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ sum_norm_sq_inner_rowVec A (v k)
    _ = ∑ k : Fin n, T.singularValues k ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ hnorm_v k

/-- Each squared singular value `σ_j(A)^2` (`j < n`) is bounded above by `‖A‖_F^2`. -/
theorem singularValues_sq_le_frobeniusNorm_sq (A : Matrix (Fin m) (Fin n) ℝ)
    {j : ℕ} (hj : j < n) :
    A.toEuclideanLin.singularValues j ^ 2 ≤ frobeniusNorm A ^ 2 := by
  rw [frobeniusNorm_sq_eq_sum_singularValues_sq]
  exact Finset.single_le_sum (f := fun k : Fin n ↦ A.toEuclideanLin.singularValues k ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ⟨j, hj⟩)

/-- The squared smallest positive singular value `σ_min^+(A)^2` is at most `‖A‖_F^2`. -/
theorem minPosSingularValue_sq_le_frobeniusNorm_sq (A : Matrix (Fin m) (Fin n) ℝ) :
    A.minPosSingularValue ^ 2 ≤ frobeniusNorm A ^ 2 := by
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  · have hpos : 0 < A.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hA
    have hlt : A.rank - 1 < n := by
      by_contra hge
      have hle : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ A.rank - 1 := by
        simpa [finrank_euclideanSpace] using not_lt.mp hge
      have h0 : A.minPosSingularValue = 0 := by
        rw [Matrix.minPosSingularValue_def]
        exact A.toEuclideanLin.singularValues_of_finrank_le hle
      exact hpos.ne' h0
    rw [Matrix.minPosSingularValue_def]
    exact singularValues_sq_le_frobeniusNorm_sq A hlt

/-- The squared domain-minimum singular value `σ_{|n|}(A)^2` is at most `‖A‖_F^2`. -/
theorem minSingularValue_sq_le_frobeniusNorm_sq (A : Matrix (Fin m) (Fin n) ℝ) :
    A.minSingularValue ^ 2 ≤ frobeniusNorm A ^ 2 :=
  le_trans
    (pow_le_pow_left₀ A.minSingularValue_nonneg (Matrix.minSingularValue_le_minPosSingularValue A)
      2)
    (minPosSingularValue_sq_le_frobeniusNorm_sq A)

/-- The scaled condition number `R(A) = ‖A‖_F^2 / σ_min^+(A)^2`. -/
noncomputable def scaledCondNumber (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  frobeniusNorm A ^ 2 / A.minPosSingularValue ^ 2

/-- Definitional formula for `scaledCondNumber`. -/
theorem scaledCondNumber_def (A : Matrix (Fin m) (Fin n) ℝ) :
    scaledCondNumber A = frobeniusNorm A ^ 2 / A.minPosSingularValue ^ 2 := by
  rfl

/-- For every nonzero matrix `A`, `1 ≤ scaledCondNumber A`. -/
theorem one_le_scaledCondNumber {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    1 ≤ scaledCondNumber A := by
  have hpos : 0 < A.minPosSingularValue ^ 2 :=
    pow_pos (Matrix.minPosSingularValue_pos_iff.mpr hA) 2
  rw [scaledCondNumber_def, one_le_div hpos]
  exact minPosSingularValue_sq_le_frobeniusNorm_sq A

/-- For every nonzero matrix `A`, `0 < scaledCondNumber A`. -/
theorem scaledCondNumber_pos {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    0 < scaledCondNumber A :=
  lt_of_lt_of_le zero_lt_one (one_le_scaledCondNumber hA)

/-- Reciprocal identity `1 / R(A) = σ_min^+(A)^2 / ‖A‖_F^2`. -/
theorem inv_scaledCondNumber_eq (A : Matrix (Fin m) (Fin n) ℝ) :
    1 / scaledCondNumber A = A.minPosSingularValue ^ 2 / frobeniusNorm A ^ 2 := by
  rw [scaledCondNumber_def, one_div_div]

/-- For nonzero `A`, the contraction factor `1 - 1 / scaledCondNumber A` is nonnegative. -/
theorem one_sub_inv_scaledCondNumber_nonneg {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    0 ≤ 1 - 1 / scaledCondNumber A := by
  rw [sub_nonneg, div_le_one (scaledCondNumber_pos hA)]
  exact one_le_scaledCondNumber hA

/-- For nonzero `A`, the contraction factor `1 - 1 / scaledCondNumber A` is strictly below `1`. -/
theorem one_sub_inv_scaledCondNumber_lt_one {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    1 - 1 / scaledCondNumber A < 1 :=
  sub_lt_self 1 (one_div_pos.mpr (scaledCondNumber_pos hA))

end FrobeniusAndCondition

/-! ### 5. Randomized Kaczmarz step, probability measure, trajectory, and Markov identities -/

section RandomizedKaczmarz

variable {m n : ℕ}

/-- Single randomized Kaczmarz projection step onto row `i` of `A x = b`. -/
noncomputable def rkStep (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - ((inner ℝ (rowVec A i) x - b.ofLp i) / ‖rowVec A i‖ ^ 2) • rowVec A i

/-- Definitional formula for `rkStep`. -/
theorem rkStep_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    rkStep A b i x =
      x - ((inner ℝ (rowVec A i) x - b.ofLp i) / ‖rowVec A i‖ ^ 2) • rowVec A i := by
  rfl

/-- Coordinate correspondence between `rkStep` and `Matrix.kaczmarzStep`. -/
theorem ofLp_rkStep_eq_kaczmarzStep (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    (rkStep A b i x).ofLp = Matrix.kaczmarzStep (A i) (b.ofLp i) x.ofLp := by
  have hinner : inner ℝ (rowVec A i) x = A i ⬝ᵥ x.ofLp := by
    simp [rowVec_def, PiLp.inner_apply, dotProduct, mul_comm]
  have hnorm : ‖rowVec A i‖ ^ 2 = A i ⬝ᵥ A i := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [rowVec_def, dotProduct, sq]
  rw [rkStep_def, Matrix.kaczmarzStep_def, hinner, hnorm]
  ext j
  simp [rowVec_def]

/-- When row `i` of `A` vanishes, `rkStep A b i` is the identity map. -/
theorem rkStep_of_rowVec_eq_zero {A : Matrix (Fin m) (Fin n) ℝ}
    (b : EuclideanSpace ℝ (Fin m)) {i : Fin m} (hi : rowVec A i = 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    rkStep A b i x = x := by
  simp [rkStep_def, hi]

/-- The step increment `rkStep A b i x - x` lies in `rowSpace A`. -/
theorem rkStep_sub_mem_rowSpace (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    rkStep A b i x - x ∈ rowSpace A := by
  rw [rkStep_def, sub_sub_cancel_left]
  exact (rowSpace A).neg_mem ((rowSpace A).smul_mem _ (rowVec_mem_rowSpace A i))

/-- `rkStep` preserves the null-space component `nullProj A`. -/
@[simp, grind =]
theorem nullProj_rkStep (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    nullProj A (rkStep A b i x) = nullProj A x :=
  ((sub_mem_rowSpace_iff_nullProj_eq A _ _).mp (rkStep_sub_mem_rowSpace A b i x))

/-- Exact decomposition of `rkStep A b i x - x₀^n - x_*^r` into homogeneous projection error
and residual step. -/
theorem rkStep_error_decomp (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (i : Fin m) (x x₀ x_star : EuclideanSpace ℝ (Fin n)) :
    rkStep A b i x - nullProj A x₀ - rowProj A x_star =
      (x - nullProj A x₀ - rowProj A x_star) -
        (inner ℝ (rowVec A i) (x - nullProj A x₀ - rowProj A x_star) /
          ‖rowVec A i‖ ^ 2) • rowVec A i -
        ((inner ℝ (rowVec A i) x_star - b.ofLp i) / ‖rowVec A i‖ ^ 2) • rowVec A i := by
  have hnum :
      inner ℝ (rowVec A i) (x - nullProj A x₀ - rowProj A x_star) +
        (inner ℝ (rowVec A i) x_star - b.ofLp i) =
      inner ℝ (rowVec A i) x - b.ofLp i := by
    simp only [inner_sub_right, inner_rowVec_nullProj, inner_rowVec_rowProj]
    ring
  have hcoeff :
      ((inner ℝ (rowVec A i) x - b.ofLp i) / ‖rowVec A i‖ ^ 2) • rowVec A i =
        (inner ℝ (rowVec A i) (x - nullProj A x₀ - rowProj A x_star) /
          ‖rowVec A i‖ ^ 2) • rowVec A i +
        ((inner ℝ (rowVec A i) x_star - b.ofLp i) / ‖rowVec A i‖ ^ 2) • rowVec A i := by
    rw [← add_smul, ← add_div, hnum]
  rw [rkStep_def, hcoeff]
  abel

/-- Exact one-step Pythagorean squared-norm identity whenever `rowVec A i ≠ 0`. -/
theorem norm_rkStep_error_sq {A : Matrix (Fin m) (Fin n) ℝ}
    (b : EuclideanSpace ℝ (Fin m)) {i : Fin m} (hi : rowVec A i ≠ 0)
    (x x₀ x_star : EuclideanSpace ℝ (Fin n)) :
    ‖rkStep A b i x - nullProj A x₀ - rowProj A x_star‖ ^ 2 =
      ‖x - nullProj A x₀ - rowProj A x_star‖ ^ 2 -
        (inner ℝ (rowVec A i) (x - nullProj A x₀ - rowProj A x_star)) ^ 2 /
          ‖rowVec A i‖ ^ 2 +
        (inner ℝ (rowVec A i) x_star - b.ofLp i) ^ 2 / ‖rowVec A i‖ ^ 2 := by
  set a := rowVec A i
  set z := x - nullProj A x₀ - rowProj A x_star
  set c₁ := inner ℝ a z / ‖a‖ ^ 2
  set c₂ := (inner ℝ a x_star - b.ofLp i) / ‖a‖ ^ 2
  have ha_sq : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hi)
  have hcomm : inner ℝ z a = inner ℝ a z := real_inner_comm a z
  have horth : inner ℝ (z - c₁ • a) (-(c₂ • a)) = 0 := by
    rw [inner_neg_right, inner_smul_right, inner_sub_left, inner_smul_left,
      real_inner_self_eq_norm_sq, hcomm, starRingEnd_apply, star_trivial]
    simp only [c₁, div_mul_cancel₀ _ ha_sq, sub_self, mul_zero, neg_zero]
  have hdecomp : rkStep A b i x - nullProj A x₀ - rowProj A x_star =
      (z - c₁ • a) + -(c₂ • a) := by
    rw [rkStep_error_decomp A b i x x₀ x_star, sub_eq_add_neg]
  have hpyth : ‖rkStep A b i x - nullProj A x₀ - rowProj A x_star‖ ^ 2 =
      ‖z - c₁ • a‖ ^ 2 + ‖-(c₂ • a)‖ ^ 2 := by
    rw [hdecomp, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq]
  have h1 : ‖z - c₁ • a‖ ^ 2 = ‖z‖ ^ 2 - (inner ℝ a z) ^ 2 / ‖a‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs, hcomm]
    simp only [c₁]
    field_simp [ha_sq]
    ring
  have h2 : ‖-(c₂ • a)‖ ^ 2 = (inner ℝ a x_star - b.ofLp i) ^ 2 / ‖a‖ ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [c₂]
    field_simp [ha_sq]
  rw [hpyth, h1, h2]

/-- The randomized Kaczmarz row sampling probability `‖a_i‖^2 / ‖A‖_F^2`. -/
noncomputable def rkRowProb (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : ℝ :=
  ‖rowVec A i‖ ^ 2 / frobeniusNorm A ^ 2

/-- Definitional formula for `rkRowProb`. -/
theorem rkRowProb_def (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rkRowProb A i = ‖rowVec A i‖ ^ 2 / frobeniusNorm A ^ 2 := by
  rfl

/-- Each row sampling probability `rkRowProb A i` is nonnegative. -/
theorem rkRowProb_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    0 ≤ rkRowProb A i := by
  rw [rkRowProb_def]
  exact div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- For nonzero `A`, the row sampling probabilities sum to `1`. -/
theorem sum_rkRowProb {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    ∑ i : Fin m, rkRowProb A i = 1 := by
  have hF : frobeniusNorm A ^ 2 ≠ 0 :=
    pow_ne_zero 2 (frobeniusNorm_pos_iff.mpr hA).ne'
  simp_rw [rkRowProb_def]
  rw [← Finset.sum_div, ← frobeniusNorm_sq_eq_sum_rowVec, div_self hF]

/-- The row-sampling `PMF` on `Fin m` with mass `rkRowProb A i`. -/
noncomputable def rkRowPMF (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) : PMF (Fin m) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (rkRowProb A i)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ rkRowProb_nonneg A i), sum_rkRowProb hA,
      ENNReal.ofReal_one]

/-- Evaluation formula for `rkRowPMF`. -/
theorem rkRowPMF_apply (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) (i : Fin m) :
    (rkRowPMF A hA) i = ENNReal.ofReal (rkRowProb A i) := by
  rfl

/-- Real-valued mass of `rkRowPMF A hA` at index `i`. -/
theorem toReal_rkRowPMF_apply (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) (i : Fin m) :
    ((rkRowPMF A hA) i).toReal = rkRowProb A i := by
  rw [rkRowPMF_apply, ENNReal.toReal_ofReal (rkRowProb_nonneg A i)]

/-- The infinite product probability measure on `ℕ → Fin m` of i.i.d. draws from `rkRowPMF`. -/
noncomputable def rkMeasure (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) :
    MeasureTheory.Measure (ℕ → Fin m) :=
  MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ (rkRowPMF A hA).toMeasure)

/-- Definitional formula for `rkMeasure`. -/
theorem rkMeasure_def (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) :
    rkMeasure A hA =
      MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ (rkRowPMF A hA).toMeasure) := by
  rfl

/-- `rkMeasure A hA` is a probability measure. -/
instance instIsProbabilityMeasureRkMeasure (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) :
    MeasureTheory.IsProbabilityMeasure (rkMeasure A hA) := by
  rw [rkMeasure_def]
  infer_instance

/-- The randomized Kaczmarz iterate trajectory `k ↦ ω ↦ x_k(ω)`. -/
noncomputable def rkTrajectory (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → (ℕ → Fin m) → EuclideanSpace ℝ (Fin n)
  | 0, _ => x₀
  | k + 1, ω => rkStep A b (ω k) (rkTrajectory A b x₀ k ω)

/-- At `k = 0`, `rkTrajectory A b x₀ 0 ω = x₀`. -/
@[simp, grind =]
theorem rkTrajectory_zero (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (ω : ℕ → Fin m) :
    rkTrajectory A b x₀ 0 ω = x₀ := by
  rfl

/-- Step recurrence for `rkTrajectory`. -/
@[simp, grind =]
theorem rkTrajectory_succ (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : ℕ → Fin m) :
    rkTrajectory A b x₀ (k + 1) ω = rkStep A b (ω k) (rkTrajectory A b x₀ k ω) := by
  rfl

/-- Every iterate `rkTrajectory A b x₀ k ω` has the same null-space component as `x₀`. -/
theorem nullProj_rkTrajectory (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (ω : ℕ → Fin m) :
    nullProj A (rkTrajectory A b x₀ k ω) = nullProj A x₀ := by
  induction k with
  | zero => rw [rkTrajectory_zero]
  | succ k ih => rw [rkTrajectory_succ, nullProj_rkStep, ih]

/-- For every `x_star`, `rkTrajectory A b x₀ k ω - x₀^n - x_*^r` lies in `rowSpace A`. -/
theorem rkTrajectory_sub_mem_rowSpace (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ x_star : EuclideanSpace ℝ (Fin n))
    (k : ℕ) (ω : ℕ → Fin m) :
    rkTrajectory A b x₀ k ω - nullProj A x₀ - rowProj A x_star ∈ rowSpace A := by
  rw [← nullProj_eq_zero_iff, nullProj_sub, nullProj_sub, nullProj_rkTrajectory,
    nullProj_nullProj, sub_self, nullProj_rowProj, sub_zero]

private noncomputable def rkTrajFin (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    (k : ℕ) → (Finset.range k → Fin m) → EuclideanSpace ℝ (Fin n)
  | 0, _ => x₀
  | k + 1, η =>
    rkStep A b (η ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩)
      (rkTrajFin A b x₀ k fun t ↦ η ⟨t.1, Finset.range_mono (Nat.le_succ k) t.2⟩)

private lemma rkTrajectory_eq_rkTrajFin_restrict (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (ω : ℕ → Fin m) :
    rkTrajectory A b x₀ k ω = rkTrajFin A b x₀ k ((Finset.range k).restrict ω) := by
  induction k with
  | zero => rw [rkTrajectory_zero, rkTrajFin]
  | succ k ih =>
    rw [rkTrajectory_succ, rkTrajFin, ih]
    rfl

private lemma stronglyMeasurable_of_finite {X E : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite X] [NormedAddCommGroup E]
    (f : X → E) :
    MeasureTheory.StronglyMeasurable f := by
  classical
  have _ : Fintype X := Fintype.ofFinite X
  have heq : f = fun x ↦ ∑ y : X, Set.indicator {y} (fun _ ↦ f y) x := by
    ext x
    simp
  have hsum : ∀ s : Finset X,
      MeasureTheory.StronglyMeasurable (fun x ↦ ∑ y ∈ s, Set.indicator {y} (fun _ ↦ f y) x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact MeasureTheory.stronglyMeasurable_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have ha_meas : MeasureTheory.StronglyMeasurable (fun _ : X ↦ f a) :=
        MeasureTheory.stronglyMeasurable_const
      exact (ha_meas.indicator (MeasurableSet.singleton a)).add ih
  rw [heq]
  exact hsum Finset.univ

private noncomputable def finsetRangeSuccEquiv (k : ℕ) (α : Type*) :
    (Finset.range (k + 1) → α) ≃ (Finset.range k → α) × α where
  toFun η := (fun t ↦ η ⟨t.1, Finset.range_mono (Nat.le_succ k) t.2⟩,
    η ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩)
  invFun p t := if ht : (t : ℕ) < k then p.1 ⟨t, Finset.mem_range.mpr ht⟩ else p.2
  left_inv η := by
    ext t
    have hlt : (t : ℕ) < k + 1 := Finset.mem_range.mp t.2
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with ht | ht
    · simp [ht]
    · have hk : ¬ (t : ℕ) < k := by omega
      simp only [hk, ↓reduceDIte]
      congr 1
      exact Subtype.ext ht.symm
  right_inv p := by
    ext t
    · have ht : (t : ℕ) < k := Finset.mem_range.mp t.2
      simp [ht]
    · simp

private lemma rkTrajFin_succ_symm (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (η' : Finset.range k → Fin m) (i : Fin m) :
    rkTrajFin A b x₀ (k + 1) ((finsetRangeSuccEquiv k (Fin m)).symm (η', i)) =
      rkStep A b i (rkTrajFin A b x₀ k η') := by
  have h1 : ((finsetRangeSuccEquiv k (Fin m)).symm (η', i))
      ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩ = i := by
    simp [finsetRangeSuccEquiv]
  have h2 : (fun t : Finset.range k ↦
      ((finsetRangeSuccEquiv k (Fin m)).symm (η', i))
        ⟨t.1, Finset.range_mono (Nat.le_succ k) t.2⟩) = η' := by
    ext t
    have ht : (t : ℕ) < k := Finset.mem_range.mp t.2
    simp [finsetRangeSuccEquiv, ht]
  rw [rkTrajFin, h1, h2]

private lemma pi_toMeasure_real_singleton {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    (k : ℕ) (η : Finset.range k → Fin m) :
    (MeasureTheory.Measure.pi (fun _ : Finset.range k ↦ (rkRowPMF A hA).toMeasure)).real {η} =
      ∏ t : Finset.range k, rkRowProb A (η t) := by
  rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), toReal_rkRowPMF_apply]

/-- Every composition `ω ↦ g (rkTrajectory A b x₀ k ω)` is Bochner integrable under `rkMeasure`. -/
theorem integrable_comp_rkTrajectory {E : Type*} [NormedAddCommGroup E]
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (g : EuclideanSpace ℝ (Fin n) → E) :
    MeasureTheory.Integrable (fun ω ↦ g (rkTrajectory A b x₀ k ω)) (rkMeasure A hA) := by
  have hm : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    apply hA
    ext i
    exact i.elim0
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let f : (Finset.range k → Fin m) → E := fun η ↦ g (rkTrajFin A b x₀ k η)
  have hf_meas : MeasureTheory.StronglyMeasurable f := stronglyMeasurable_of_finite f
  have hpt (ω : ℕ → Fin m) :
      g (rkTrajectory A b x₀ k ω) = f ((Finset.range k).restrict ω) :=
    congrArg g (rkTrajectory_eq_rkTrajFin_restrict A b x₀ k ω)
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun ω ↦ g (rkTrajectory A b x₀ k ω)) (rkMeasure A hA) := by
    simp_rw [hpt]
    exact (hf_meas.comp_measurable (Finset.measurable_restrict _)).aestronglyMeasurable
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun η ↦ ‖f η‖)
  refine MeasureTheory.Integrable.of_bound hmeas C (MeasureTheory.ae_of_all _ fun ω ↦ ?_)
  rw [hpt ω]
  exact Finset.le_sup' (fun η ↦ ‖f η‖) (Finset.mem_univ ((Finset.range k).restrict ω))

/-- Zero-step expectation identity for `rkTrajectory`. -/
theorem integral_comp_rkTrajectory_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → E) :
    ∫ ω, g (rkTrajectory A b x₀ 0 ω) ∂rkMeasure A hA = g x₀ := by
  simp [rkTrajectory_zero]

/-- One-step Markov expectation identity for `rkTrajectory`. -/
theorem integral_comp_rkTrajectory_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (b : EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) (g : EuclideanSpace ℝ (Fin n) → E) :
    ∫ ω, g (rkTrajectory A b x₀ (k + 1) ω) ∂rkMeasure A hA =
      ∫ ω, (∑ i : Fin m, rkRowProb A i • g (rkStep A b i (rkTrajectory A b x₀ k ω)))
        ∂rkMeasure A hA := by
  by_cases hE : CompleteSpace E
  swap
  · simp only [MeasureTheory.integral_of_not_completeSpace hE]
  have _ : CompleteSpace E := hE
  let μ₀ := (rkRowPMF A hA).toMeasure
  let f₁ : (Finset.range (k + 1) → Fin m) → E := fun η ↦ g (rkTrajFin A b x₀ (k + 1) η)
  let f₂ : (Finset.range k → Fin m) → E := fun η' ↦
    ∑ i : Fin m, rkRowProb A i • g (rkStep A b i (rkTrajFin A b x₀ k η'))
  have hf₁ : MeasureTheory.AEStronglyMeasurable f₁
      (MeasureTheory.Measure.pi fun _ : Finset.range (k + 1) ↦ μ₀) :=
    (stronglyMeasurable_of_finite f₁).aestronglyMeasurable
  have hf₂ : MeasureTheory.AEStronglyMeasurable f₂
      (MeasureTheory.Measure.pi fun _ : Finset.range k ↦ μ₀) :=
    (stronglyMeasurable_of_finite f₂).aestronglyMeasurable
  have hLHS : ∫ ω, g (rkTrajectory A b x₀ (k + 1) ω) ∂rkMeasure A hA =
      ∫ η, f₁ η ∂MeasureTheory.Measure.pi fun _ : Finset.range (k + 1) ↦ μ₀ := by
    have heq : (fun ω ↦ g (rkTrajectory A b x₀ (k + 1) ω)) =
        fun ω ↦ f₁ ((Finset.range (k + 1)).restrict ω) := by
      ext ω
      exact congrArg g (rkTrajectory_eq_rkTrajFin_restrict A b x₀ (k + 1) ω)
    rw [heq, rkMeasure_def]
    exact MeasureTheory.integral_restrict_infinitePi _ hf₁
  have hRHS :
      ∫ ω, (∑ i : Fin m, rkRowProb A i • g (rkStep A b i (rkTrajectory A b x₀ k ω)))
        ∂rkMeasure A hA =
      ∫ η', f₂ η' ∂MeasureTheory.Measure.pi fun _ : Finset.range k ↦ μ₀ := by
    have heq : (fun ω ↦
          ∑ i : Fin m, rkRowProb A i • g (rkStep A b i (rkTrajectory A b x₀ k ω))) =
        fun ω ↦ f₂ ((Finset.range k).restrict ω) := by
      ext ω
      simp [f₂, rkTrajectory_eq_rkTrajFin_restrict]
    rw [heq, rkMeasure_def]
    exact MeasureTheory.integral_restrict_infinitePi _ hf₂
  rw [hLHS, hRHS, MeasureTheory.integral_fintype (.of_finite),
    MeasureTheory.integral_fintype (.of_finite)]
  let e := finsetRangeSuccEquiv k (Fin m)
  rw [Fintype.sum_equiv e _ (fun p ↦
    ((MeasureTheory.Measure.pi fun _ : Finset.range k ↦ μ₀).real {p.1} * rkRowProb A p.2) •
      g (rkStep A b p.2 (rkTrajFin A b x₀ k p.1))) (fun η ↦ ?_)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun η' _ ↦ ?_
    dsimp only
    rw [pi_toMeasure_real_singleton hA k η', Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_assoc, smul_eq_mul]
  · have he_symm : e.symm ((e η).1, (e η).2) = η := e.symm_apply_apply η
    have hval : f₁ η = g (rkStep A b (e η).2 (rkTrajFin A b x₀ k (e η).1)) := by
      dsimp only [f₁]
      conv_lhs => rw [← he_symm]
      exact congrArg g (rkTrajFin_succ_symm A b x₀ k (e η).1 (e η).2)
    have hprob :
        (MeasureTheory.Measure.pi fun _ : Finset.range (k + 1) ↦ μ₀).real {η} =
          (MeasureTheory.Measure.pi fun _ : Finset.range k ↦ μ₀).real {(e η).1} *
            rkRowProb A (e η).2 := by
      rw [pi_toMeasure_real_singleton hA (k + 1) η, pi_toMeasure_real_singleton hA k (e η).1]
      let f_ext : ℕ → ℝ := fun t ↦ if h : t < k + 1 then rkRowProb A (η ⟨t, Finset.mem_range.mpr h⟩)
        else 0
      have hL : (∏ t : Finset.range (k + 1), rkRowProb A (η t)) =
          ∏ t ∈ Finset.range (k + 1), f_ext t := by
        rw [← Finset.prod_coe_sort (Finset.range (k + 1)) f_ext]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        have ht : (t : ℕ) < k + 1 := Finset.mem_range.mp t.2
        dsimp only [f_ext]
        split_ifs
        rfl
      have hR : (∏ t : Finset.range k, rkRowProb A ((e η).1 t)) =
          ∏ t ∈ Finset.range k, f_ext t := by
        rw [← Finset.prod_coe_sort (Finset.range k) f_ext]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        have ht : (t : ℕ) < k + 1 := Nat.lt_succ_of_lt (Finset.mem_range.mp t.2)
        dsimp only [f_ext]
        split_ifs
        simp [e, finsetRangeSuccEquiv]
      have hk : k < k + 1 := Nat.lt_succ_self k
      rw [hL, hR, Finset.prod_range_succ]
      dsimp only [f_ext]
      split_ifs
      simp [e, finsetRangeSuccEquiv]
    rw [hval, hprob]

/-- Conditional one-step expected squared error contraction bound. -/
theorem sum_rkRowProb_norm_rkStep_error_sq_le {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    (b : EuclideanSpace ℝ (Fin m)) {x x₀ : EuclideanSpace ℝ (Fin n)}
    (hx : nullProj A x = nullProj A x₀) (x_star : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin m, rkRowProb A i * ‖rkStep A b i x - nullProj A x₀ - rowProj A x_star‖ ^ 2 ≤
      (1 - 1 / scaledCondNumber A) * ‖x - nullProj A x₀ - rowProj A x_star‖ ^ 2 +
        ‖A.toEuclideanLin x_star - b‖ ^ 2 / frobeniusNorm A ^ 2 := by
  set z := x - nullProj A x₀ - rowProj A x_star
  have hF_pos : 0 < frobeniusNorm A ^ 2 := pow_pos (frobeniusNorm_pos_iff.mpr hA) 2
  have hterm : ∀ i : Fin m,
      rkRowProb A i * ‖rkStep A b i x - nullProj A x₀ - rowProj A x_star‖ ^ 2 ≤
        rkRowProb A i * ‖z‖ ^ 2 - (inner ℝ (rowVec A i) z) ^ 2 / frobeniusNorm A ^ 2 +
          (inner ℝ (rowVec A i) x_star - b.ofLp i) ^ 2 / frobeniusNorm A ^ 2 := by
    intro i
    by_cases hi : rowVec A i = 0
    · have hp0 : rkRowProb A i = 0 := by simp [rkRowProb_def, hi]
      rw [hp0, zero_mul, zero_mul, hi, inner_zero_left, zero_pow two_ne_zero, zero_div, sub_zero,
        zero_add]
      exact div_nonneg (sq_nonneg _) hF_pos.le
    · have hnorm_ne : ‖rowVec A i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hi)
      rw [norm_rkStep_error_sq b hi x x₀ x_star]
      simp only [rkRowProb_def]
      dsimp only [z]
      refine le_of_eq ?_
      field_simp [hnorm_ne, hF_pos.ne']
  have hsum :
      ∑ i : Fin m, rkRowProb A i * ‖rkStep A b i x - nullProj A x₀ - rowProj A x_star‖ ^ 2 ≤
        ∑ i : Fin m, (rkRowProb A i * ‖z‖ ^ 2 -
          (inner ℝ (rowVec A i) z) ^ 2 / frobeniusNorm A ^ 2 +
          (inner ℝ (rowVec A i) x_star - b.ofLp i) ^ 2 / frobeniusNorm A ^ 2) :=
    Finset.sum_le_sum fun i _ ↦ hterm i
  have hrhs_eq :
      ∑ i : Fin m, (rkRowProb A i * ‖z‖ ^ 2 -
          (inner ℝ (rowVec A i) z) ^ 2 / frobeniusNorm A ^ 2 +
          (inner ℝ (rowVec A i) x_star - b.ofLp i) ^ 2 / frobeniusNorm A ^ 2) =
        ‖z‖ ^ 2 - ‖A.toEuclideanLin z‖ ^ 2 / frobeniusNorm A ^ 2 +
          ‖A.toEuclideanLin x_star - b‖ ^ 2 / frobeniusNorm A ^ 2 := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_rkRowProb hA,
      one_mul, ← Finset.sum_div, sum_norm_sq_inner_rowVec]
    congr 2
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.sub_apply, inner_rowVec, Real.norm_eq_abs, sq_abs]
  have hz_orth : z ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
    rw [← nullSpace_def, ← rowSpace_eq_nullSpace_orthogonal, ← nullProj_eq_zero_iff]
    simp [z, nullProj_sub, hx]
  have hcoerc : (1 / scaledCondNumber A) * ‖z‖ ^ 2 ≤
      ‖A.toEuclideanLin z‖ ^ 2 / frobeniusNorm A ^ 2 := by
    rw [inv_scaledCondNumber_eq, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (Matrix.sq_minPosSingularValue_mul_norm_sq_le_of_mem_orthogonal_ker A hz_orth) hF_pos.le
  refine hsum.trans (hrhs_eq.le.trans ?_)
  linarith

/-- Conditional one-step expected inner-product identity along any vector `v`. -/
theorem sum_rkRowProb_inner_rkStep_error {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    (b : EuclideanSpace ℝ (Fin m)) (x x₀ x_star v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin m, rkRowProb A i *
        inner ℝ (rkStep A b i x - nullProj A x₀ - rowProj A x_star) v =
      inner ℝ (x - nullProj A x₀ - rowProj A x_star) v -
        inner ℝ (A.toEuclideanLin (x - nullProj A x₀ - rowProj A x_star))
          (A.toEuclideanLin v) / frobeniusNorm A ^ 2 -
        inner ℝ (A.toEuclideanLin x_star - b) (A.toEuclideanLin v) / frobeniusNorm A ^ 2 := by
  set z := x - nullProj A x₀ - rowProj A x_star
  have hF_pos : 0 < frobeniusNorm A ^ 2 := pow_pos (frobeniusNorm_pos_iff.mpr hA) 2
  have hterm : ∀ i : Fin m,
      rkRowProb A i * inner ℝ (rkStep A b i x - nullProj A x₀ - rowProj A x_star) v =
        rkRowProb A i * inner ℝ z v -
          (inner ℝ (rowVec A i) z * inner ℝ (rowVec A i) v) / frobeniusNorm A ^ 2 -
          ((inner ℝ (rowVec A i) x_star - b.ofLp i) * inner ℝ (rowVec A i) v) /
            frobeniusNorm A ^ 2 := by
    intro i
    by_cases hi : rowVec A i = 0
    · have hp0 : rkRowProb A i = 0 := by simp [rkRowProb_def, hi]
      simp [hp0, hi]
    · have hnorm_ne : ‖rowVec A i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hi)
      rw [rkStep_error_decomp A b i x x₀ x_star]
      simp only [z, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial, rkRowProb_def]
      field_simp [hnorm_ne, hF_pos.ne']
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_rkRowProb hA, one_mul,
    ← Finset.sum_div, sum_inner_rowVec_mul]
  congr 2
  have hres (i : Fin m) :
      inner ℝ (rowVec A i) x_star - b.ofLp i = (A.toEuclideanLin x_star - b).ofLp i := by
    rw [PiLp.sub_apply, inner_rowVec]
  simp_rw [hres, sum_mul_inner_rowVec]

end RandomizedKaczmarz

end Papers.arxiv_2510_08563
