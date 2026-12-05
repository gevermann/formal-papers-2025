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

public import Papers.arxiv_2510_08563.Defs

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Singular-Vector Analysis of Randomized Kaczmarz Iterates

This module formalizes the singular-vector directional convergence analysis, extended consistent
Steinerberger identities, expected-iterate norm bound, and horizon comparisons for the randomized
Kaczmarz (RK) algorithm applied to general (possibly inconsistent and rank-deficient) linear
systems from Bergou, Boucherouite, Dutta, Li, and Ma, *"Where Have All the Kaczmarz Iterates
Gone?"* (`arXiv:2510.08563`). All declarations live in `Papers.arxiv_2510_08563` and are proved
in Lean with standard Lean axioms.

## Main declarations

- **Canonical `Fin n`-indexed SVD vectors and basis-free predicates**: `rightSingularVec`,
  `leftSingularVec`, `apply_rightSingularVec`, `adjoint_leftSingularVec`,
  `transpose_leftSingularVec`, `orthonormal_rightSingularVec`, `sum_inner_rightSingularVec_smul`,
  `sum_sq_inner_rightSingularVec`, `singularValues_pos_iff_lt_rank`,
  `rightSingularVec_mem_rowSpace_of_lt_rank`, `rightSingularVec_mem_nullSpace_of_rank_le`,
  `sum_sq_inner_leftSingularVec_le`, `IsRightSingularPair`, `isRightSingularPair_rightSingularVec`,
  `IsSingularTriple`, `isSingularTriple_of_lt_rank`.
- **Directional expectation along singular vectors**: `expected_inner_sub_of_isSingularTriple`,
  `expected_inner_sub_rightSingularVec`.
- **Consistent Steinerberger identities**: `steinerberger_extended_of_isRightSingularPair`,
  `steinerberger_extended_rightSingularVec`, `steinerberger_of_isRightSingularPair`,
  `steinerberger_rightSingularVec`.
- **Expected-iterate norm bound and comparison remarks**: `rkExpectedIterate`,
  `norm_expected_rkTrajectory_sub_le`, `norm_rkExpectedIterate_sub_le`,
  `norm_expected_rkTrajectory_sub_le_sqrt_expected_norm_sq`,
  `sqrt_rms_bound_le_mean_bound_of_init_le_two_horizon`,
  `mean_bound_le_sqrt_rms_bound_of_two_horizon_le`, `tendsto_rms_and_mean_bounds_horizon`.

## Source correspondence

- `\label{sec:singular_vectors}` (`Final_SIMAX_Submission_2025.tex`): all declarations in this
  module.
- `\label{Steinerberger}`: `steinerberger_of_isRightSingularPair`, `steinerberger_rightSingularVec`.
- `\label{thm:singular value additive noisy case}`:
  `expected_inner_sub_of_isSingularTriple`, `expected_inner_sub_rightSingularVec`.
- `\label{Steinerberger-extended}`: `steinerberger_extended_of_isRightSingularPair`,
  `steinerberger_extended_rightSingularVec`.
- `\label{cor:better estimate}`: `rkExpectedIterate`,
  `norm_expected_rkTrajectory_sub_le`, `norm_rkExpectedIterate_sub_le`.
- `\label{remark:after-error_of_the_mean}`:
  `norm_expected_rkTrajectory_sub_le_sqrt_expected_norm_sq`,
  `sqrt_rms_bound_le_mean_bound_of_init_le_two_horizon`,
  `mean_bound_le_sqrt_rms_bound_of_two_horizon_le`, `tendsto_rms_and_mean_bounds_horizon`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_08563

open scoped Matrix InnerProductSpace Topology

/-! ### 1. Canonical SVD vectors and basis-free singular pairs/triples -/

section SingularVectorsAPI

variable {m n : ℕ}

private lemma transpose_toEuclideanLin_eq_adjoint (A : Matrix (Fin m) (Fin n) ℝ) :
    Aᵀ.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

/-- The `j`-th canonical right singular vector of `A : Matrix (Fin m) (Fin n) ℝ` indexed by
`Fin n`. -/
noncomputable def rightSingularVec (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  A.toEuclideanLin.rightSingularBasis (Fin.cast (finrank_euclideanSpace_fin).symm j)

/-- Definitional formula for `rightSingularVec`. -/
theorem rightSingularVec_def (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    rightSingularVec A j =
      A.toEuclideanLin.rightSingularBasis (Fin.cast (finrank_euclideanSpace_fin).symm j) := by
  rfl

/-- The `j`-th canonical left singular vector of `A : Matrix (Fin m) (Fin n) ℝ` indexed by
`Fin n` (zero when `j ≥ \mathrm{rank}(A)`). -/
noncomputable def leftSingularVec (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin m) :=
  A.toEuclideanLin.leftSingularVector (Fin.cast (finrank_euclideanSpace_fin).symm j)

/-- Definitional formula for `leftSingularVec`. -/
theorem leftSingularVec_def (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    leftSingularVec A j =
      A.toEuclideanLin.leftSingularVector (Fin.cast (finrank_euclideanSpace_fin).symm j) := by
  rfl

private noncomputable def rightSingularBasisFin (A : Matrix (Fin m) (Fin n) ℝ) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  A.toEuclideanLin.rightSingularBasis.reindex (finCongr finrank_euclideanSpace_fin)

private lemma rightSingularBasisFin_apply (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    rightSingularBasisFin A j = rightSingularVec A j := by
  simp only [rightSingularBasisFin, OrthonormalBasis.reindex_apply, rightSingularVec_def]
  rfl

/-- Forward singular relation `A v_j = σ_j u_j`. -/
theorem apply_rightSingularVec (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    A.toEuclideanLin (rightSingularVec A j) =
      A.toEuclideanLin.singularValues j • leftSingularVec A j := by
  rw [rightSingularVec_def, leftSingularVec_def, A.toEuclideanLin.apply_rightSingularBasis]
  simp

/-- Adjoint singular relation `(A†) u_j = σ_j v_j`. -/
theorem adjoint_leftSingularVec (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    LinearMap.adjoint A.toEuclideanLin (leftSingularVec A j) =
      A.toEuclideanLin.singularValues j • rightSingularVec A j := by
  rw [leftSingularVec_def, rightSingularVec_def, A.toEuclideanLin.adjoint_leftSingularVector]
  simp

/-- Transpose singular relation `Aᵀ u_j = σ_j v_j`. -/
theorem transpose_leftSingularVec (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    Aᵀ.toEuclideanLin (leftSingularVec A j) =
      A.toEuclideanLin.singularValues j • rightSingularVec A j := by
  rw [transpose_toEuclideanLin_eq_adjoint]
  exact adjoint_leftSingularVec A j

/-- The canonical right singular vectors `rightSingularVec A` form an orthonormal family on
`Fin n`. -/
theorem orthonormal_rightSingularVec (A : Matrix (Fin m) (Fin n) ℝ) :
    Orthonormal ℝ (rightSingularVec A) := by
  have hfun : (⇑(rightSingularBasisFin A) : Fin n → EuclideanSpace ℝ (Fin n)) =
      rightSingularVec A := funext (rightSingularBasisFin_apply A)
  exact hfun ▸ (rightSingularBasisFin A).orthonormal

/-- Every canonical right singular vector has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_rightSingularVec (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    ‖rightSingularVec A j‖ = 1 :=
  (orthonormal_rightSingularVec A).1 j

/-- Orthonormality inner product formula for `rightSingularVec A`. -/
theorem inner_rightSingularVec (A : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    inner ℝ (rightSingularVec A i) (rightSingularVec A j) = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (orthonormal_rightSingularVec A) i j

/-- Parseval vector expansion in the canonical right singular basis on `Fin n`. -/
theorem sum_inner_rightSingularVec_smul (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, inner ℝ (rightSingularVec A j) x • rightSingularVec A j = x := by
  simpa only [rightSingularBasisFin_apply] using (rightSingularBasisFin A).sum_repr' x

/-- Parseval norm-squared identity in the canonical right singular basis on `Fin n`. -/
theorem sum_sq_inner_rightSingularVec (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, (inner ℝ x (rightSingularVec A j)) ^ 2 = ‖x‖ ^ 2 := by
  have h := (rightSingularBasisFin A).sum_sq_norm_inner_right x
  rw [← h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rightSingularBasisFin_apply, real_inner_comm, Real.norm_eq_abs, sq_abs]

/-- Parseval inner-product identity in the canonical right singular basis on `Fin n`. -/
theorem inner_eq_sum_inner_rightSingularVec (A : Matrix (Fin m) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x y =
      ∑ j : Fin n, inner ℝ x (rightSingularVec A j) * inner ℝ y (rightSingularVec A j) := by
  conv_lhs => rw [← sum_inner_rightSingularVec_smul A x]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm (rightSingularVec A j) x,
    real_inner_comm (rightSingularVec A j) y]

/-- The `j`-th singular value of `A` is strictly positive iff `j < \mathrm{rank}(A)`. -/
theorem singularValues_pos_iff_lt_rank (A : Matrix (Fin m) (Fin n) ℝ) (j : ℕ) :
    0 < A.toEuclideanLin.singularValues j ↔ j < A.rank := by
  rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
    ← A.rank_eq_finrank_range_toEuclideanLin]

/-- For `(j : ℕ) < \mathrm{rank}(A)`, the left singular vector `leftSingularVec A j` has unit
Euclidean norm. -/
theorem norm_leftSingularVec_of_lt_rank {A : Matrix (Fin m) (Fin n) ℝ} {j : Fin n}
    (hj : (j : ℕ) < A.rank) :
    ‖leftSingularVec A j‖ = 1 := by
  have hσ : A.toEuclideanLin.singularValues
      (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm j) ≠ 0 :=
    ((singularValues_pos_iff_lt_rank A j).mpr hj).ne'
  rw [leftSingularVec_def]
  exact A.toEuclideanLin.orthonormal_leftSingularVector.norm_eq_one ⟨_, hσ⟩

/-- For `(j : ℕ) < \mathrm{rank}(A)`, `rightSingularVec A j` belongs to `rowSpace A`. -/
theorem rightSingularVec_mem_rowSpace_of_lt_rank {A : Matrix (Fin m) (Fin n) ℝ} {j : Fin n}
    (hj : (j : ℕ) < A.rank) :
    rightSingularVec A j ∈ rowSpace A := by
  have hσ : A.toEuclideanLin.singularValues j ≠ 0 :=
    ((singularValues_pos_iff_lt_rank A j).mpr hj).ne'
  rw [rowSpace_def]
  refine ⟨(A.toEuclideanLin.singularValues j)⁻¹ • leftSingularVec A j, ?_⟩
  rw [map_smul, transpose_leftSingularVec, smul_smul, inv_mul_cancel₀ hσ, one_smul]

/-- For `\mathrm{rank}(A) ≤ (j : ℕ)`, `rightSingularVec A j` belongs to `nullSpace A`. -/
theorem rightSingularVec_mem_nullSpace_of_rank_le {A : Matrix (Fin m) (Fin n) ℝ} {j : Fin n}
    (hj : A.rank ≤ (j : ℕ)) :
    rightSingularVec A j ∈ nullSpace A := by
  have hσ0 : A.toEuclideanLin.singularValues j = 0 := by
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← A.rank_eq_finrank_range_toEuclideanLin]
    exact hj
  rw [mem_nullSpace_iff, apply_rightSingularVec, hσ0, zero_smul]

/-- Every vector in `rowSpace A` is orthogonal to `rightSingularVec A j` whenever
`\mathrm{rank}(A) ≤ (j : ℕ)`. -/
theorem inner_eq_zero_of_mem_rowSpace_of_rank_le {A : Matrix (Fin m) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ rowSpace A) {j : Fin n} (hj : A.rank ≤ (j : ℕ)) :
    inner ℝ x (rightSingularVec A j) = 0 := by
  have hnull : rightSingularVec A j ∈ (rowSpace A)ᗮ := by
    rw [← nullSpace_eq_rowSpace_orthogonal]
    exact rightSingularVec_mem_nullSpace_of_rank_le hj
  rw [real_inner_comm]
  exact ((Submodule.mem_orthogonal' _ _).mp hnull) x hx

/-- Bessel's inequality for the `Fin n`-indexed canonical left singular vectors of `A`. -/
theorem sum_sq_inner_leftSingularVec_le (A : Matrix (Fin m) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    ∑ j : Fin n, (inner ℝ w (leftSingularVec A j)) ^ 2 ≤ ‖w‖ ^ 2 := by
  have hb := A.toEuclideanLin.sum_norm_inner_leftSingularVector_sq_le w
  let e : Fin n ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    (finCongr finrank_euclideanSpace_fin).symm
  have heq :
      ∑ j : Fin n, (inner ℝ w (leftSingularVec A j)) ^ 2 =
        ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
          ‖inner ℝ (A.toEuclideanLin.leftSingularVector i) w‖ ^ 2 := by
    refine Fintype.sum_equiv e _ _ fun j ↦ ?_
    rw [leftSingularVec_def, real_inner_comm, Real.norm_eq_abs, sq_abs]
    rfl
  rw [heq]
  exact hb

/-- Basis-free predicate stating that `(σ, v)` is a right singular pair of `A`: `0 ≤ σ`,
`‖v‖ = 1`, and `(Aᵀ * A) v = σ ^ 2 • v`. -/
def IsRightSingularPair (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : Prop :=
  0 ≤ σ ∧ ‖v‖ = 1 ∧ (Aᵀ * A).toEuclideanLin v = σ ^ 2 • v

/-- Definitional characterization of `IsRightSingularPair`. -/
theorem isRightSingularPair_def (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsRightSingularPair A σ v ↔ 0 ≤ σ ∧ ‖v‖ = 1 ∧ (Aᵀ * A).toEuclideanLin v = σ ^ 2 • v := by
  rfl

/-- For any right singular pair `(σ, v)` of `A` and any `z`,
`⟪A z, A v⟫ = σ ^ 2 * ⟪z, v⟫`. -/
theorem inner_toEuclideanLin_of_isRightSingularPair {A : Matrix (Fin m) (Fin n) ℝ} {σ : ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : IsRightSingularPair A σ v)
    (z : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (A.toEuclideanLin z) (A.toEuclideanLin v) = σ ^ 2 * inner ℝ z v := by
  have hcomp : Aᵀ.toEuclideanLin (A.toEuclideanLin v) = (Aᵀ * A).toEuclideanLin v := by
    apply WithLp.ofLp_injective 2
    simp [Matrix.mulVec_mulVec]
  rw [← LinearMap.adjoint_inner_right, ← transpose_toEuclideanLin_eq_adjoint, hcomp, hv.2.2,
    inner_smul_right, mul_comm]

/-- Every canonical pair `(σ_j(A), rightSingularVec A j)` is a right singular pair of `A`. -/
theorem isRightSingularPair_rightSingularVec (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    IsRightSingularPair A (A.toEuclideanLin.singularValues j) (rightSingularVec A j) := by
  refine ⟨A.toEuclideanLin.singularValues_nonneg j, norm_rightSingularVec A j, ?_⟩
  have hcomp : (Aᵀ * A).toEuclideanLin (rightSingularVec A j) =
      (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin)
        (A.toEuclideanLin.rightSingularBasis (Fin.cast (finrank_euclideanSpace_fin).symm j)) := by
    rw [← transpose_toEuclideanLin_eq_adjoint, LinearMap.comp_apply, rightSingularVec_def]
    apply WithLp.ofLp_injective 2
    simp [Matrix.mulVec_mulVec]
  rw [hcomp, A.toEuclideanLin.adjoint_comp_self_rightSingularBasis]
  simp [rightSingularVec_def]

/-- Basis-free predicate stating that `(σ, u, v)` is a nonzero singular triple of `A`:
`0 < σ`, `‖u‖ = 1`, `‖v‖ = 1`, `A v = σ • u`, and `Aᵀ u = σ • v`. -/
def IsSingularTriple (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < σ ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ A.toEuclideanLin v = σ • u ∧ Aᵀ.toEuclideanLin u = σ • v

/-- Definitional characterization of `IsSingularTriple`. -/
theorem isSingularTriple_def (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    IsSingularTriple A σ u v ↔
      0 < σ ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ A.toEuclideanLin v = σ • u ∧ Aᵀ.toEuclideanLin u = σ • v := by
  rfl

/-- Extracting the underlying right singular pair from a singular triple. -/
theorem IsSingularTriple.isRightSingularPair {A : Matrix (Fin m) (Fin n) ℝ} {σ : ℝ}
    {u : EuclideanSpace ℝ (Fin m)} {v : EuclideanSpace ℝ (Fin n)}
    (huv : IsSingularTriple A σ u v) :
    IsRightSingularPair A σ v := by
  refine ⟨huv.1.le, huv.2.2.1, ?_⟩
  have hcomp : (Aᵀ * A).toEuclideanLin v = Aᵀ.toEuclideanLin (A.toEuclideanLin v) := by
    apply WithLp.ofLp_injective 2
    simp [Matrix.mulVec_mulVec]
  rw [hcomp, huv.2.2.2.1, map_smul, huv.2.2.2.2, smul_smul, sq]

/-- Every canonical triple `(σ_j(A), leftSingularVec A j, rightSingularVec A j)` with
`(j : ℕ) < \mathrm{rank}(A)` satisfies `IsSingularTriple`. -/
theorem isSingularTriple_of_lt_rank {A : Matrix (Fin m) (Fin n) ℝ} {j : Fin n}
    (hj : (j : ℕ) < A.rank) :
    IsSingularTriple A (A.toEuclideanLin.singularValues j)
      (leftSingularVec A j) (rightSingularVec A j) :=
  ⟨(singularValues_pos_iff_lt_rank A j).mpr hj, norm_leftSingularVec_of_lt_rank hj,
    norm_rightSingularVec A j, apply_rightSingularVec A j, transpose_leftSingularVec A j⟩

end SingularVectorsAPI

/-! ### 2. Exact expected inner-product identity along singular vectors -/

section SingularVectorExpectation

variable {m n : ℕ}

/-- **Exact directional expectation identity along any singular triple** `(σ, u, v)` of
`A_tilde` for randomized Kaczmarz iterates started at arbitrary `x₀` relative to an arbitrary
reference point `x_star`. -/
theorem expected_inner_sub_of_isSingularTriple {A_tilde : Matrix (Fin m) (Fin n) ℝ}
    (hA_tilde : A_tilde ≠ 0) (b_tilde : EuclideanSpace ℝ (Fin m))
    (x₀ x_star : EuclideanSpace ℝ (Fin n)) {σ : ℝ}
    {u : EuclideanSpace ℝ (Fin m)} {v : EuclideanSpace ℝ (Fin n)}
    (huv : IsSingularTriple A_tilde σ u v) (k : ℕ) :
    ∫ ω, inner ℝ (rkTrajectory A_tilde b_tilde x₀ k ω -
        nullProj A_tilde x₀ - rowProj A_tilde x_star) v ∂rkMeasure A_tilde hA_tilde =
      (1 - σ ^ 2 / frobeniusNorm A_tilde ^ 2) ^ k *
        inner ℝ (rowProj A_tilde x₀ - rowProj A_tilde x_star) v -
      (1 - (1 - σ ^ 2 / frobeniusNorm A_tilde ^ 2) ^ k) *
        (inner ℝ (A_tilde.toEuclideanLin x_star - b_tilde) u / σ) := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ inner ℝ (x - nullProj A_tilde x₀ - rowProj A_tilde x_star) v
  let r : ℝ := 1 - σ ^ 2 / frobeniusNorm A_tilde ^ 2
  let d : ℝ := inner ℝ (A_tilde.toEuclideanLin x_star - b_tilde) u
  have hσ_ne : σ ≠ 0 := huv.1.ne'
  have hF_ne : frobeniusNorm A_tilde ^ 2 ≠ 0 :=
    pow_ne_zero 2 (frobeniusNorm_pos_iff.mpr hA_tilde).ne'
  change ∫ ω, g (rkTrajectory A_tilde b_tilde x₀ k ω) ∂rkMeasure A_tilde hA_tilde =
    r ^ k * inner ℝ (rowProj A_tilde x₀ - rowProj A_tilde x_star) v - (1 - r ^ k) * (d / σ)
  induction k with
  | zero =>
    rw [integral_comp_rkTrajectory_zero]
    have hsplit : x₀ - nullProj A_tilde x₀ = rowProj A_tilde x₀ :=
      sub_eq_of_eq_add (rowProj_add_nullProj A_tilde x₀).symm
    simp [g, hsplit]
  | succ k ih =>
    rw [integral_comp_rkTrajectory_succ]
    have hstep (ω : ℕ → Fin m) :
        (∑ i : Fin m, rkRowProb A_tilde i •
          g (rkStep A_tilde b_tilde i (rkTrajectory A_tilde b_tilde x₀ k ω))) =
          r * g (rkTrajectory A_tilde b_tilde x₀ k ω) -
            (σ * d) / frobeniusNorm A_tilde ^ 2 := by
      simp only [smul_eq_mul, g]
      rw [sum_rkRowProb_inner_rkStep_error hA_tilde b_tilde
        (rkTrajectory A_tilde b_tilde x₀ k ω) x₀ x_star v]
      rw [inner_toEuclideanLin_of_isRightSingularPair huv.isRightSingularPair, huv.2.2.2.1,
        inner_smul_right]
      simp only [r, d]
      ring
    simp_rw [hstep]
    have hint_g : MeasureTheory.Integrable
        (fun ω ↦ g (rkTrajectory A_tilde b_tilde x₀ k ω)) (rkMeasure A_tilde hA_tilde) :=
      integrable_comp_rkTrajectory hA_tilde b_tilde x₀ k g
    rw [MeasureTheory.integral_sub (hint_g.const_mul r) (MeasureTheory.integrable_const _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const,
      MeasureTheory.probReal_univ, smul_eq_mul, one_mul, ih]
    have hr : r + σ ^ 2 / frobeniusNorm A_tilde ^ 2 = 1 := by simp [r]
    calc r * (r ^ k * inner ℝ (rowProj A_tilde x₀ - rowProj A_tilde x_star) v -
          (1 - r ^ k) * (d / σ)) - (σ * d) / frobeniusNorm A_tilde ^ 2
        = r ^ (k + 1) * inner ℝ (rowProj A_tilde x₀ - rowProj A_tilde x_star) v -
            ((r + σ ^ 2 / frobeniusNorm A_tilde ^ 2) - r ^ (k + 1)) * (d / σ) := by
          field_simp [hσ_ne, hF_ne]
          ring
      _ = r ^ (k + 1) * inner ℝ (rowProj A_tilde x₀ - rowProj A_tilde x_star) v -
            (1 - r ^ (k + 1)) * (d / σ) := by
          rw [hr]

/-- **Exact directional expectation identity along the `j`-th canonical singular vectors** for
`(j : ℕ) < \mathrm{rank}(A_tilde)`. -/
theorem expected_inner_sub_rightSingularVec {A_tilde : Matrix (Fin m) (Fin n) ℝ}
    (hA_tilde : A_tilde ≠ 0) (b_tilde : EuclideanSpace ℝ (Fin m))
    (x₀ x_star : EuclideanSpace ℝ (Fin n)) {j : Fin n} (hj : (j : ℕ) < A_tilde.rank) (k : ℕ) :
    ∫ ω, inner ℝ (rkTrajectory A_tilde b_tilde x₀ k ω -
        nullProj A_tilde x₀ - rowProj A_tilde x_star) (rightSingularVec A_tilde j)
        ∂rkMeasure A_tilde hA_tilde =
      (1 - A_tilde.toEuclideanLin.singularValues j ^ 2 / frobeniusNorm A_tilde ^ 2) ^ k *
        inner ℝ (rowProj A_tilde x₀ - rowProj A_tilde x_star) (rightSingularVec A_tilde j) -
      (1 - (1 - A_tilde.toEuclideanLin.singularValues j ^ 2 / frobeniusNorm A_tilde ^ 2) ^ k) *
        (inner ℝ (A_tilde.toEuclideanLin x_star - b_tilde) (leftSingularVec A_tilde j) /
          A_tilde.toEuclideanLin.singularValues j) :=
  expected_inner_sub_of_isSingularTriple hA_tilde b_tilde x₀ x_star
    (isSingularTriple_of_lt_rank hj) k

end SingularVectorExpectation

/-! ### 3. Consistent low-rank and full-column-rank Steinerberger identities -/

section SteinerbergerConsistent

variable {m n : ℕ}

/-- **Low-rank consistent Steinerberger identity** along any right singular pair `(σ, v)` of
`A` when `A x = b` is consistent and `x₀ ∈ rowSpace A`. -/
theorem steinerberger_extended_of_isRightSingularPair {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ≠ 0) {b : EuclideanSpace ℝ (Fin m)} (hcons : IsConsistent A b)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ rowSpace A) {σ : ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : IsRightSingularPair A σ v) (k : ℕ) :
    ∫ ω, inner ℝ (rkTrajectory A b x₀ k ω - leastSquaresSol A b) v ∂rkMeasure A hA =
      (1 - σ ^ 2 / frobeniusNorm A ^ 2) ^ k * inner ℝ (x₀ - leastSquaresSol A b) v := by
  have hx₀_null : nullProj A x₀ = 0 := (nullProj_eq_zero_iff A x₀).mpr hx₀
  have hres0 : A.toEuclideanLin (leastSquaresSol A b) - b = 0 :=
    sub_eq_zero.mpr (toEuclideanLin_leastSquaresSol_of_isConsistent hcons)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ inner ℝ (x - leastSquaresSol A b) v
  let r : ℝ := 1 - σ ^ 2 / frobeniusNorm A ^ 2
  change ∫ ω, g (rkTrajectory A b x₀ k ω) ∂rkMeasure A hA =
    r ^ k * inner ℝ (x₀ - leastSquaresSol A b) v
  induction k with
  | zero =>
    rw [integral_comp_rkTrajectory_zero]
    simp [g, r]
  | succ k ih =>
    rw [integral_comp_rkTrajectory_succ]
    have hstep (ω : ℕ → Fin m) :
        (∑ i : Fin m, rkRowProb A i •
          g (rkStep A b i (rkTrajectory A b x₀ k ω))) =
          r * g (rkTrajectory A b x₀ k ω) := by
      have hid := sum_rkRowProb_inner_rkStep_error hA b
        (rkTrajectory A b x₀ k ω) x₀ (leastSquaresSol A b) v
      rw [hx₀_null, sub_zero, rowProj_leastSquaresSol, hres0, inner_zero_left, zero_div,
        sub_zero, inner_toEuclideanLin_of_isRightSingularPair hv] at hid
      simp only [sub_zero] at hid
      simp only [smul_eq_mul, g, r]
      rw [hid]
      ring
    simp_rw [hstep]
    rw [MeasureTheory.integral_const_mul, ih, pow_succ', mul_assoc]

/-- **Low-rank consistent Steinerberger identity** along the `j`-th canonical right singular
vector `rightSingularVec A j`. -/
theorem steinerberger_extended_rightSingularVec {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ≠ 0) {b : EuclideanSpace ℝ (Fin m)} (hcons : IsConsistent A b)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ rowSpace A) (j : Fin n) (k : ℕ) :
    ∫ ω, inner ℝ (rkTrajectory A b x₀ k ω - leastSquaresSol A b)
        (rightSingularVec A j) ∂rkMeasure A hA =
      (1 - A.toEuclideanLin.singularValues j ^ 2 / frobeniusNorm A ^ 2) ^ k *
        inner ℝ (x₀ - leastSquaresSol A b) (rightSingularVec A j) :=
  steinerberger_extended_of_isRightSingularPair hA hcons hx₀
    (isRightSingularPair_rightSingularVec A j) k

/-- **Full-column-rank consistent Steinerberger identity** along any right singular pair `(σ, v)`
of `A` for arbitrary initialization `x₀`. -/
theorem steinerberger_of_isRightSingularPair {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    (hinj : Function.Injective A.toEuclideanLin) {b : EuclideanSpace ℝ (Fin m)}
    (hcons : IsConsistent A b) (x₀ : EuclideanSpace ℝ (Fin n)) {σ : ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : IsRightSingularPair A σ v) (k : ℕ) :
    ∫ ω, inner ℝ (rkTrajectory A b x₀ k ω - leastSquaresSol A b) v ∂rkMeasure A hA =
      (1 - σ ^ 2 / frobeniusNorm A ^ 2) ^ k * inner ℝ (x₀ - leastSquaresSol A b) v := by
  have hx₀ : x₀ ∈ rowSpace A := by
    rw [rowSpace_eq_top_of_injective hinj]
    trivial
  exact steinerberger_extended_of_isRightSingularPair hA hcons hx₀ hv k

/-- **Full-column-rank consistent Steinerberger identity** along the `j`-th canonical right
singular vector `rightSingularVec A j` for arbitrary initialization `x₀`. -/
theorem steinerberger_rightSingularVec {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    (hinj : Function.Injective A.toEuclideanLin) {b : EuclideanSpace ℝ (Fin m)}
    (hcons : IsConsistent A b) (x₀ : EuclideanSpace ℝ (Fin n)) (j : Fin n) (k : ℕ) :
    ∫ ω, inner ℝ (rkTrajectory A b x₀ k ω - leastSquaresSol A b)
        (rightSingularVec A j) ∂rkMeasure A hA =
      (1 - A.toEuclideanLin.singularValues j ^ 2 / frobeniusNorm A ^ 2) ^ k *
        inner ℝ (x₀ - leastSquaresSol A b) (rightSingularVec A j) :=
  steinerberger_of_isRightSingularPair hA hinj hcons x₀
    (isRightSingularPair_rightSingularVec A j) k

end SteinerbergerConsistent

/-! ### 4. Expected-iterate norm bound and convergence-horizon comparisons -/

section MeanBoundAndRemarks

variable {m n : ℕ}

/-- The expected `k`-th randomized Kaczmarz iterate `E[x_k]` under `rkMeasure A hA`. -/
noncomputable def rkExpectedIterate (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  ∫ ω, rkTrajectory A b x₀ k ω ∂rkMeasure A hA

/-- Definitional formula for `rkExpectedIterate`. -/
theorem rkExpectedIterate_def (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    rkExpectedIterate A hA b x₀ k = ∫ ω, rkTrajectory A b x₀ k ω ∂rkMeasure A hA := by
  rfl

private lemma finset_sum_abs_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    ∑ j ∈ s, |f j| * |g j| ≤
      Real.sqrt (∑ j ∈ s, f j ^ 2) * Real.sqrt (∑ j ∈ s, g j ^ 2) := by
  refine (pow_le_pow_iff_left₀
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) two_ne_zero).mp ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun j ↦ |f j|) (fun j ↦ |g j|)
  simp_rw [sq_abs] at hcs
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact hcs

/-- **Euclidean error bound for the mean RK iterate**:
`‖E[x_k] - x₀^n - x_*^r‖ ≤ (1 - 1 / R(A_tilde)) ^ k * ‖x₀^r - x_*^r‖ +`
`‖A_tilde x_* - b_tilde‖ / σ_min^+(A_tilde)`. -/
theorem norm_expected_rkTrajectory_sub_le {A_tilde : Matrix (Fin m) (Fin n) ℝ}
    (hA_tilde : A_tilde ≠ 0) (b_tilde : EuclideanSpace ℝ (Fin m))
    (x₀ x_star : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖(∫ ω, rkTrajectory A_tilde b_tilde x₀ k ω ∂rkMeasure A_tilde hA_tilde) -
        nullProj A_tilde x₀ - rowProj A_tilde x_star‖ ≤
      (1 - 1 / scaledCondNumber A_tilde) ^ k *
        ‖rowProj A_tilde x₀ - rowProj A_tilde x_star‖ +
      ‖A_tilde.toEuclideanLin x_star - b_tilde‖ / A_tilde.minPosSingularValue := by
  let μ := rkMeasure A_tilde hA_tilde
  let d : EuclideanSpace ℝ (Fin n) :=
    (∫ ω, rkTrajectory A_tilde b_tilde x₀ k ω ∂μ) -
      nullProj A_tilde x₀ - rowProj A_tilde x_star
  have hσ_min_pos : 0 < A_tilde.minPosSingularValue :=
    Matrix.minPosSingularValue_pos_iff.mpr hA_tilde
  have hF_pos : 0 < frobeniusNorm A_tilde ^ 2 := pow_pos (frobeniusNorm_pos_iff.mpr hA_tilde) 2
  have hrate_nn : 0 ≤ 1 - 1 / scaledCondNumber A_tilde :=
    one_sub_inv_scaledCondNumber_nonneg hA_tilde
  have hrhs_nn : 0 ≤ (1 - 1 / scaledCondNumber A_tilde) ^ k *
      ‖rowProj A_tilde x₀ - rowProj A_tilde x_star‖ +
      ‖A_tilde.toEuclideanLin x_star - b_tilde‖ / A_tilde.minPosSingularValue :=
    add_nonneg (mul_nonneg (pow_nonneg hrate_nn k) (norm_nonneg _))
      (div_nonneg (norm_nonneg _) hσ_min_pos.le)
  change ‖d‖ ≤ _
  by_cases hd0 : ‖d‖ = 0
  · rw [hd0]
    exact hrhs_nn
  have hd_pos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0)
  have hd_int :
      d = ∫ ω, (rkTrajectory A_tilde b_tilde x₀ k ω -
        nullProj A_tilde x₀ - rowProj A_tilde x_star) ∂μ := by
    have hint1 : MeasureTheory.Integrable (fun ω ↦ rkTrajectory A_tilde b_tilde x₀ k ω) μ :=
      integrable_comp_rkTrajectory hA_tilde b_tilde x₀ k id
    have hint2 : MeasureTheory.Integrable
        (fun ω ↦ rkTrajectory A_tilde b_tilde x₀ k ω - nullProj A_tilde x₀) μ :=
      hint1.sub (MeasureTheory.integrable_const _)
    rw [MeasureTheory.integral_sub hint2 (MeasureTheory.integrable_const _),
      MeasureTheory.integral_sub hint1 (MeasureTheory.integrable_const _),
      MeasureTheory.integral_const, MeasureTheory.integral_const,
      MeasureTheory.probReal_univ]
    simp only [one_smul]
    rfl
  have hinner_d (j : Fin n) :
      inner ℝ d (rightSingularVec A_tilde j) =
        ∫ ω, inner ℝ (rkTrajectory A_tilde b_tilde x₀ k ω -
          nullProj A_tilde x₀ - rowProj A_tilde x_star) (rightSingularVec A_tilde j) ∂μ := by
    have hint_diff : MeasureTheory.Integrable
        (fun ω ↦ rkTrajectory A_tilde b_tilde x₀ k ω -
          nullProj A_tilde x₀ - rowProj A_tilde x_star) μ :=
      integrable_comp_rkTrajectory hA_tilde b_tilde x₀ k
        (fun x ↦ x - nullProj A_tilde x₀ - rowProj A_tilde x_star)
    have hcomm := (innerSL ℝ (rightSingularVec A_tilde j)).integral_comp_comm hint_diff
    simpa only [innerSL_apply_apply, real_inner_comm, hd_int] using hcomm.symm
  let c : Fin n → ℝ := fun j ↦ inner ℝ d (rightSingularVec A_tilde j) / ‖d‖
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < A_tilde.rank)
  have hc_zero_of_notMem {j : Fin n} (hj : j ∉ S) : c j = 0 := by
    have hge : A_tilde.rank ≤ (j : ℕ) := by simpa [S] using hj
    have hpt (ω : ℕ → Fin m) :
        inner ℝ (rkTrajectory A_tilde b_tilde x₀ k ω -
          nullProj A_tilde x₀ - rowProj A_tilde x_star) (rightSingularVec A_tilde j) = 0 :=
      inner_eq_zero_of_mem_rowSpace_of_rank_le
        (rkTrajectory_sub_mem_rowSpace A_tilde b_tilde x₀ x_star k ω) hge
    have h0 : inner ℝ d (rightSingularVec A_tilde j) = 0 := by
      rw [hinner_d j]
      simp [hpt]
    simp [c, h0]
  have hd_eq_sum : ‖d‖ = ∑ j ∈ S, c j * inner ℝ d (rightSingularVec A_tilde j) := by
    have hfull : ∑ j : Fin n, c j * inner ℝ d (rightSingularVec A_tilde j) = ‖d‖ := by
      simp_rw [c, div_mul_eq_mul_div, ← sq, ← Finset.sum_div, sum_sq_inner_rightSingularVec,
        sq, mul_div_cancel_right₀ _ hd0]
    rw [← hfull]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_).symm
    simp [hc_zero_of_notMem hj]
  have hc_sq_sum : ∑ j ∈ S, c j ^ 2 = 1 := by
    have hfull : ∑ j : Fin n, c j ^ 2 = 1 := by
      simp_rw [c, div_pow, ← Finset.sum_div, sum_sq_inner_rightSingularVec,
        div_self (pow_ne_zero 2 hd0)]
    rw [← hfull]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
      simp [hc_zero_of_notMem hj]
  let α : Fin n → ℝ :=
    fun j ↦ inner ℝ (rowProj A_tilde x₀ - rowProj A_tilde x_star) (rightSingularVec A_tilde j)
  let β : Fin n → ℝ :=
    fun j ↦ inner ℝ (A_tilde.toEuclideanLin x_star - b_tilde) (leftSingularVec A_tilde j)
  have hterm (j : Fin n) (hj : j ∈ S) :
      c j * inner ℝ d (rightSingularVec A_tilde j) ≤
        (1 - 1 / scaledCondNumber A_tilde) ^ k * (|c j| * |α j|) +
          (|c j| * |β j|) / A_tilde.minPosSingularValue := by
    have hj_rank : (j : ℕ) < A_tilde.rank := (Finset.mem_filter.mp hj).2
    let σj := A_tilde.toEuclideanLin.singularValues j
    have hσ_le_σj : A_tilde.minPosSingularValue ≤ σj := by
      rw [Matrix.minPosSingularValue_def]
      exact A_tilde.toEuclideanLin.singularValues_antitone (Nat.le_sub_one_of_lt hj_rank)
    have hσj_pos : 0 < σj := hσ_min_pos.trans_le hσ_le_σj
    have hσj_sq_le_F : σj ^ 2 ≤ frobeniusNorm A_tilde ^ 2 :=
      singularValues_sq_le_frobeniusNorm_sq A_tilde j.isLt
    have hρj_nn : 0 ≤ 1 - σj ^ 2 / frobeniusNorm A_tilde ^ 2 := by
      rw [sub_nonneg, div_le_one hF_pos]
      exact hσj_sq_le_F
    have hρj_le_one : 1 - σj ^ 2 / frobeniusNorm A_tilde ^ 2 ≤ 1 := by
      linarith [div_nonneg (sq_nonneg σj) hF_pos.le]
    have hρj_le_rate :
        1 - σj ^ 2 / frobeniusNorm A_tilde ^ 2 ≤ 1 - 1 / scaledCondNumber A_tilde := by
      rw [inv_scaledCondNumber_eq]
      have hsq_le : A_tilde.minPosSingularValue ^ 2 ≤ σj ^ 2 :=
        pow_le_pow_left₀ hσ_min_pos.le hσ_le_σj 2
      linarith [div_le_div_of_nonneg_right hsq_le hF_pos.le]
    have hpow_le :
        (1 - σj ^ 2 / frobeniusNorm A_tilde ^ 2) ^ k ≤
          (1 - 1 / scaledCondNumber A_tilde) ^ k :=
      pow_le_pow_left₀ hρj_nn hρj_le_rate k
    have hpow_nn : 0 ≤ (1 - σj ^ 2 / frobeniusNorm A_tilde ^ 2) ^ k := pow_nonneg hρj_nn k
    have hpow_le_one : (1 - σj ^ 2 / frobeniusNorm A_tilde ^ 2) ^ k ≤ 1 :=
      pow_le_one₀ hρj_nn hρj_le_one
    have hsub_one_nn : 0 ≤ 1 - (1 - σj ^ 2 / frobeniusNorm A_tilde ^ 2) ^ k :=
      sub_nonneg.mpr hpow_le_one
    have hsub_one_le : 1 - (1 - σj ^ 2 / frobeniusNorm A_tilde ^ 2) ^ k ≤ 1 := by linarith
    have hexp :
        inner ℝ d (rightSingularVec A_tilde j) =
          (1 - σj ^ 2 / frobeniusNorm A_tilde ^ 2) ^ k * α j -
            (1 - (1 - σj ^ 2 / frobeniusNorm A_tilde ^ 2) ^ k) * (β j / σj) := by
      rw [hinner_d j]
      exact expected_inner_sub_rightSingularVec hA_tilde b_tilde x₀ x_star hj_rank k
    have habs_exp :
        |inner ℝ d (rightSingularVec A_tilde j)| ≤
          (1 - 1 / scaledCondNumber A_tilde) ^ k * |α j| +
            |β j| / A_tilde.minPosSingularValue := by
      rw [hexp]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hpow_nn]
        exact mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
      · rw [abs_mul, abs_div, abs_of_nonneg hsub_one_nn, abs_of_pos hσj_pos]
        calc (1 - (1 - σj ^ 2 / frobeniusNorm A_tilde ^ 2) ^ k) * (|β j| / σj)
            ≤ 1 * (|β j| / σj) :=
              mul_le_mul_of_nonneg_right hsub_one_le (div_nonneg (abs_nonneg _) hσj_pos.le)
          _ = |β j| / σj := one_mul _
          _ ≤ |β j| / A_tilde.minPosSingularValue :=
              div_le_div_of_nonneg_left (abs_nonneg _) hσ_min_pos hσ_le_σj
    calc c j * inner ℝ d (rightSingularVec A_tilde j)
        ≤ |c j * inner ℝ d (rightSingularVec A_tilde j)| := le_abs_self _
      _ = |c j| * |inner ℝ d (rightSingularVec A_tilde j)| := abs_mul _ _
      _ ≤ |c j| * ((1 - 1 / scaledCondNumber A_tilde) ^ k * |α j| +
            |β j| / A_tilde.minPosSingularValue) :=
          mul_le_mul_of_nonneg_left habs_exp (abs_nonneg _)
      _ = (1 - 1 / scaledCondNumber A_tilde) ^ k * (|c j| * |α j|) +
            (|c j| * |β j|) / A_tilde.minPosSingularValue := by ring
  have hsum_le :
      ‖d‖ ≤ (1 - 1 / scaledCondNumber A_tilde) ^ k * (∑ j ∈ S, |c j| * |α j|) +
        (∑ j ∈ S, |c j| * |β j|) / A_tilde.minPosSingularValue := by
    rw [hd_eq_sum]
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  have hcs_α : ∑ j ∈ S, |c j| * |α j| ≤ ‖rowProj A_tilde x₀ - rowProj A_tilde x_star‖ := by
    refine (finset_sum_abs_mul_le_sqrt_mul_sqrt S c α).trans ?_
    rw [hc_sq_sum, Real.sqrt_one, one_mul]
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq
      (sum_sq_inner_rightSingularVec A_tilde (rowProj A_tilde x₀ - rowProj A_tilde x_star))
  have hcs_β : ∑ j ∈ S, |c j| * |β j| ≤ ‖A_tilde.toEuclideanLin x_star - b_tilde‖ := by
    refine (finset_sum_abs_mul_le_sqrt_mul_sqrt S c β).trans ?_
    rw [hc_sq_sum, Real.sqrt_one, one_mul]
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans
      (sum_sq_inner_leftSingularVec_le A_tilde (A_tilde.toEuclideanLin x_star - b_tilde))
  exact hsum_le.trans (add_le_add
    (mul_le_mul_of_nonneg_left hcs_α (pow_nonneg hrate_nn k))
    (div_le_div_of_nonneg_right hcs_β hσ_min_pos.le))

/-- Error bound for `rkExpectedIterate A_tilde hA_tilde b_tilde x₀ k`. -/
theorem norm_rkExpectedIterate_sub_le {A_tilde : Matrix (Fin m) (Fin n) ℝ}
    (hA_tilde : A_tilde ≠ 0) (b_tilde : EuclideanSpace ℝ (Fin m))
    (x₀ x_star : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖rkExpectedIterate A_tilde hA_tilde b_tilde x₀ k -
        nullProj A_tilde x₀ - rowProj A_tilde x_star‖ ≤
      (1 - 1 / scaledCondNumber A_tilde) ^ k *
        ‖rowProj A_tilde x₀ - rowProj A_tilde x_star‖ +
      ‖A_tilde.toEuclideanLin x_star - b_tilde‖ / A_tilde.minPosSingularValue := by
  rw [rkExpectedIterate_def]
  exact norm_expected_rkTrajectory_sub_le hA_tilde b_tilde x₀ x_star k

/-- **Jensen inequality for the mean RK iterate**: the norm of the expected error is bounded by the
square root of the expected squared error. -/
theorem norm_expected_rkTrajectory_sub_le_sqrt_expected_norm_sq
    {A_tilde : Matrix (Fin m) (Fin n) ℝ} (hA_tilde : A_tilde ≠ 0)
    (b_tilde : EuclideanSpace ℝ (Fin m))
    (x₀ x_star : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖(∫ ω, rkTrajectory A_tilde b_tilde x₀ k ω ∂rkMeasure A_tilde hA_tilde) -
        nullProj A_tilde x₀ - rowProj A_tilde x_star‖ ≤
      Real.sqrt (∫ ω, ‖rkTrajectory A_tilde b_tilde x₀ k ω -
        nullProj A_tilde x₀ - rowProj A_tilde x_star‖ ^ 2 ∂rkMeasure A_tilde hA_tilde) := by
  let μ := rkMeasure A_tilde hA_tilde
  let f : (ℕ → Fin m) → EuclideanSpace ℝ (Fin n) :=
    fun ω ↦ rkTrajectory A_tilde b_tilde x₀ k ω - nullProj A_tilde x₀ - rowProj A_tilde x_star
  let e : EuclideanSpace ℝ (Fin n) := ∫ ω, f ω ∂μ
  have hint_f : MeasureTheory.Integrable f μ :=
    integrable_comp_rkTrajectory hA_tilde b_tilde x₀ k
      (fun x ↦ x - nullProj A_tilde x₀ - rowProj A_tilde x_star)
  have he_eq : e = (∫ ω, rkTrajectory A_tilde b_tilde x₀ k ω ∂μ) -
      nullProj A_tilde x₀ - rowProj A_tilde x_star := by
    have hint1 : MeasureTheory.Integrable (fun ω ↦ rkTrajectory A_tilde b_tilde x₀ k ω) μ :=
      integrable_comp_rkTrajectory hA_tilde b_tilde x₀ k id
    have hint2 : MeasureTheory.Integrable
        (fun ω ↦ rkTrajectory A_tilde b_tilde x₀ k ω - nullProj A_tilde x₀) μ :=
      hint1.sub (MeasureTheory.integrable_const _)
    change ∫ ω, (rkTrajectory A_tilde b_tilde x₀ k ω -
      nullProj A_tilde x₀ - rowProj A_tilde x_star) ∂μ = _
    rw [MeasureTheory.integral_sub hint2 (MeasureTheory.integrable_const _),
      MeasureTheory.integral_sub hint1 (MeasureTheory.integrable_const _),
      MeasureTheory.integral_const, MeasureTheory.integral_const,
      MeasureTheory.probReal_univ]
    simp only [one_smul]
  rw [← he_eq]
  refine Real.le_sqrt_of_sq_le ?_
  have hvar_nn : 0 ≤ ∫ ω, ‖f ω - e‖ ^ 2 ∂μ :=
    MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hpt (ω : ℕ → Fin m) : ‖f ω - e‖ ^ 2 = ‖f ω‖ ^ 2 - 2 * inner ℝ (f ω) e + ‖e‖ ^ 2 :=
    norm_sub_sq_real (f ω) e
  have hint_norm_sq : MeasureTheory.Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ :=
    integrable_comp_rkTrajectory hA_tilde b_tilde x₀ k
      (fun x ↦ ‖x - nullProj A_tilde x₀ - rowProj A_tilde x_star‖ ^ 2)
  have hint_inner : MeasureTheory.Integrable (fun ω ↦ 2 * inner ℝ (f ω) e) μ :=
    integrable_comp_rkTrajectory hA_tilde b_tilde x₀ k
      (fun x ↦ 2 * inner ℝ (x - nullProj A_tilde x₀ - rowProj A_tilde x_star) e)
  have hint_sub : MeasureTheory.Integrable (fun ω ↦ ‖f ω‖ ^ 2 - 2 * inner ℝ (f ω) e) μ :=
    hint_norm_sq.sub hint_inner
  have hint_inner_eval : ∫ ω, inner ℝ (f ω) e ∂μ = ‖e‖ ^ 2 := by
    have hcomm := (innerSL ℝ e).integral_comp_comm hint_f
    simp only [innerSL_apply_apply] at hcomm
    calc ∫ ω, inner ℝ (f ω) e ∂μ
        = ∫ ω, inner ℝ e (f ω) ∂μ := by simp_rw [real_inner_comm]
      _ = inner ℝ e e := hcomm.trans rfl
      _ = ‖e‖ ^ 2 := real_inner_self_eq_norm_sq e
  simp_rw [hpt] at hvar_nn
  rw [MeasureTheory.integral_add hint_sub (MeasureTheory.integrable_const _),
    MeasureTheory.integral_sub hint_norm_sq hint_inner, MeasureTheory.integral_const_mul,
    hint_inner_eval, MeasureTheory.integral_const, MeasureTheory.probReal_univ,
    smul_eq_mul, one_mul] at hvar_nn
  dsimp only [f] at hvar_nn
  linarith

/-- When `‖x₀^r - x_*^r‖ ≤ 2 * ‖A_tilde x_* - b_tilde‖ / σ_min^+(A_tilde)`, the square root of
the mean-squared-error bound is at most the mean-error bound. -/
theorem sqrt_rms_bound_le_mean_bound_of_init_le_two_horizon
    {A_tilde : Matrix (Fin m) (Fin n) ℝ} (hA_tilde : A_tilde ≠ 0)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (x₀ x_star : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (hle : ‖rowProj A_tilde x₀ - rowProj A_tilde x_star‖ ≤
      2 * (‖A_tilde.toEuclideanLin x_star - b_tilde‖ / A_tilde.minPosSingularValue)) :
    Real.sqrt ((1 - 1 / scaledCondNumber A_tilde) ^ k *
        ‖rowProj A_tilde x₀ - rowProj A_tilde x_star‖ ^ 2 +
        ‖A_tilde.toEuclideanLin x_star - b_tilde‖ ^ 2 / A_tilde.minPosSingularValue ^ 2) ≤
      (1 - 1 / scaledCondNumber A_tilde) ^ k *
        ‖rowProj A_tilde x₀ - rowProj A_tilde x_star‖ +
      ‖A_tilde.toEuclideanLin x_star - b_tilde‖ / A_tilde.minPosSingularValue := by
  set ρ := 1 - 1 / scaledCondNumber A_tilde
  set a := ‖rowProj A_tilde x₀ - rowProj A_tilde x_star‖
  set h := ‖A_tilde.toEuclideanLin x_star - b_tilde‖ / A_tilde.minPosSingularValue
  have hρ_nn : 0 ≤ ρ := one_sub_inv_scaledCondNumber_nonneg hA_tilde
  have hρ_lt : ρ < 1 := one_sub_inv_scaledCondNumber_lt_one hA_tilde
  have ha_nn : 0 ≤ a := norm_nonneg _
  have hh_nn : 0 ≤ h := div_nonneg (norm_nonneg _) (Matrix.minPosSingularValue_nonneg A_tilde)
  have hρk_nn : 0 ≤ ρ ^ k := pow_nonneg hρ_nn k
  have hρk_le : ρ ^ k ≤ 1 := pow_le_one₀ hρ_nn hρ_lt.le
  have hrhs_nn : 0 ≤ ρ ^ k * a + h := add_nonneg (mul_nonneg hρk_nn ha_nn) hh_nn
  refine Real.sqrt_le_iff.mpr ⟨hrhs_nn, ?_⟩
  have hsq_h : ‖A_tilde.toEuclideanLin x_star - b_tilde‖ ^ 2 / A_tilde.minPosSingularValue ^ 2 =
      h ^ 2 := (div_pow _ _ 2).symm
  rw [hsq_h]
  have hprod_nn : 0 ≤ ρ ^ k * a * (2 * h - a * (1 - ρ ^ k)) := by
    refine mul_nonneg (mul_nonneg hρk_nn ha_nn) ?_
    have ha_le : a * (1 - ρ ^ k) ≤ a := mul_le_of_le_one_right ha_nn (by linarith)
    linarith
  linarith

/-- When
`2 * ‖A_tilde x_* - b_tilde‖ / σ_min^+(A_tilde) ≤
  ‖x₀^r - x_*^r‖ * (1 - (1 - σ_min^+(A_tilde)^2 / ‖A_tilde‖_F^2)^k)`,
the mean-error bound is at most the square root of the mean-squared-error bound. -/
theorem mean_bound_le_sqrt_rms_bound_of_two_horizon_le
    {A_tilde : Matrix (Fin m) (Fin n) ℝ} (hA_tilde : A_tilde ≠ 0)
    (b_tilde : EuclideanSpace ℝ (Fin m)) (x₀ x_star : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (hle : 2 * (‖A_tilde.toEuclideanLin x_star - b_tilde‖ / A_tilde.minPosSingularValue) ≤
      ‖rowProj A_tilde x₀ - rowProj A_tilde x_star‖ *
        (1 - (1 - A_tilde.minPosSingularValue ^ 2 / frobeniusNorm A_tilde ^ 2) ^ k)) :
    (1 - 1 / scaledCondNumber A_tilde) ^ k *
        ‖rowProj A_tilde x₀ - rowProj A_tilde x_star‖ +
      ‖A_tilde.toEuclideanLin x_star - b_tilde‖ / A_tilde.minPosSingularValue ≤
      Real.sqrt ((1 - 1 / scaledCondNumber A_tilde) ^ k *
        ‖rowProj A_tilde x₀ - rowProj A_tilde x_star‖ ^ 2 +
        ‖A_tilde.toEuclideanLin x_star - b_tilde‖ ^ 2 / A_tilde.minPosSingularValue ^ 2) := by
  set ρ := 1 - 1 / scaledCondNumber A_tilde
  set a := ‖rowProj A_tilde x₀ - rowProj A_tilde x_star‖
  set h := ‖A_tilde.toEuclideanLin x_star - b_tilde‖ / A_tilde.minPosSingularValue
  have hρ_eq : 1 - A_tilde.minPosSingularValue ^ 2 / frobeniusNorm A_tilde ^ 2 = ρ := by
    rw [← inv_scaledCondNumber_eq]
  rw [hρ_eq] at hle
  have hρ_nn : 0 ≤ ρ := one_sub_inv_scaledCondNumber_nonneg hA_tilde
  have ha_nn : 0 ≤ a := norm_nonneg _
  have hρk_nn : 0 ≤ ρ ^ k := pow_nonneg hρ_nn k
  refine Real.le_sqrt_of_sq_le ?_
  have hsq_h : ‖A_tilde.toEuclideanLin x_star - b_tilde‖ ^ 2 / A_tilde.minPosSingularValue ^ 2 =
      h ^ 2 := (div_pow _ _ 2).symm
  rw [hsq_h]
  have hprod_nn : 0 ≤ ρ ^ k * a * (a * (1 - ρ ^ k) - 2 * h) :=
    mul_nonneg (mul_nonneg hρk_nn ha_nn) (sub_nonneg.mpr hle)
  linarith

/-- Asymptotically as `k → ∞`, both the square-root mean-squared-error bound and the mean-error
bound converge to the same convergence horizon `‖A_tilde x_* - b_tilde‖ / σ_min^+(A_tilde)`. -/
theorem tendsto_rms_and_mean_bounds_horizon {A_tilde : Matrix (Fin m) (Fin n) ℝ}
    (hA_tilde : A_tilde ≠ 0) (b_tilde : EuclideanSpace ℝ (Fin m))
    (x₀ x_star : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto (fun k : ℕ ↦
      Real.sqrt ((1 - 1 / scaledCondNumber A_tilde) ^ k *
          ‖rowProj A_tilde x₀ - rowProj A_tilde x_star‖ ^ 2 +
          ‖A_tilde.toEuclideanLin x_star - b_tilde‖ ^ 2 / A_tilde.minPosSingularValue ^ 2))
        Filter.atTop
        (nhds (‖A_tilde.toEuclideanLin x_star - b_tilde‖ / A_tilde.minPosSingularValue)) ∧
    Filter.Tendsto (fun k : ℕ ↦
      (1 - 1 / scaledCondNumber A_tilde) ^ k *
          ‖rowProj A_tilde x₀ - rowProj A_tilde x_star‖ +
        ‖A_tilde.toEuclideanLin x_star - b_tilde‖ / A_tilde.minPosSingularValue)
        Filter.atTop
        (nhds (‖A_tilde.toEuclideanLin x_star - b_tilde‖ / A_tilde.minPosSingularValue)) := by
  set ρ := 1 - 1 / scaledCondNumber A_tilde
  set a := ‖rowProj A_tilde x₀ - rowProj A_tilde x_star‖
  set h := ‖A_tilde.toEuclideanLin x_star - b_tilde‖ / A_tilde.minPosSingularValue
  have hρ_lim : Filter.Tendsto (fun k : ℕ ↦ ρ ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (one_sub_inv_scaledCondNumber_nonneg hA_tilde)
      (one_sub_inv_scaledCondNumber_lt_one hA_tilde)
  have hh_nn : 0 ≤ h := div_nonneg (norm_nonneg _) (Matrix.minPosSingularValue_nonneg A_tilde)
  have hsq_h : ‖A_tilde.toEuclideanLin x_star - b_tilde‖ ^ 2 / A_tilde.minPosSingularValue ^ 2 =
      h ^ 2 := (div_pow _ _ 2).symm
  constructor
  · have h_inner : Filter.Tendsto (fun k : ℕ ↦ ρ ^ k * a ^ 2 + h ^ 2) Filter.atTop
        (nhds (0 * a ^ 2 + h ^ 2)) :=
      (hρ_lim.mul tendsto_const_nhds).add tendsto_const_nhds
    have h_sqrt : Filter.Tendsto (fun k : ℕ ↦ Real.sqrt (ρ ^ k * a ^ 2 + h ^ 2)) Filter.atTop
        (nhds (Real.sqrt (0 * a ^ 2 + h ^ 2))) :=
      (Real.continuous_sqrt.continuousAt).tendsto.comp h_inner
    simpa [hsq_h, Real.sqrt_sq hh_nn] using h_sqrt
  · have h_mean : Filter.Tendsto (fun k : ℕ ↦ ρ ^ k * a + h) Filter.atTop
        (nhds (0 * a + h)) :=
      (hρ_lim.mul tendsto_const_nhds).add tendsto_const_nhds
    simpa using h_mean

end MeanBoundAndRemarks

end Papers.arxiv_2510_08563
