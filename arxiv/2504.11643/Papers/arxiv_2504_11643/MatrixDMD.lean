module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Oprea, Alex Townsend, Yunan Yang,
   "The Distributional Koopman Operator for Random Dynamical Systems", arXiv:2504.11643,
   https://arxiv.org/abs/2504.11643, DOI: https://doi.org/10.1007/s00498-025-00423-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Rectangular Matrix Moore–Penrose Pseudoinverse, DMD Least Squares, and Neumann Perturbation

This module formalizes under standard Lean axioms the matrix-analytic infrastructure underlying
Dynamic Mode Decomposition (DMD) for the Stochastic Koopman Operator (SKO) and the Distributional
Koopman Operator (DKO) in Oprea, Townsend, and Yang (`arXiv:2504.11643`).

Starting from the singular-system Moore–Penrose pseudoinverse on finite-dimensional Euclidean
spaces, we construct the rectangular real matrix pseudoinverse `matrixMoorePenrose`, establish the
four Penrose equations, uniqueness, and the full-row-rank closed form `Aᵀ (A Aᵀ)⁻¹`, and prove the
Pythagorean Frobenius-norm decomposition and normal equations for the least-squares DMD estimator
`Φ Ψ⁺`. We then package the snapshot matrices and DMD estimators for both SKO trajectories and DKO
probability-measure pairs, together with row-combination identities and empirical moment entry
formulas. Finally, we prove the Frobenius-norm Neumann series perturbation bound for `(G - E)⁻¹`
and the asymptotic matrix-product-inverse convergence bridge used in the large-data convergence
theorem.

## Main declarations

* `Papers.arxiv_2504_11643.matrixMoorePenrose`: the Moore–Penrose pseudoinverse of a rectangular
  real matrix `A : Matrix n m ℝ`.
* `Papers.arxiv_2504_11643.eq_matrixMoorePenrose_of_penrose`: characterization of
  `matrixMoorePenrose` by the four matrix Penrose equations.
* `Papers.arxiv_2504_11643.isUnit_mul_transpose_iff_rank_eq` and
  `Papers.arxiv_2504_11643.matrixMoorePenrose_eq_transpose_mul_inv`: equivalence between
  invertibility of `A * Aᵀ` and full row rank `A.rank = Fintype.card n`, and the resulting closed
  form `matrixMoorePenrose A = Aᵀ * (A * Aᵀ)⁻¹`.
* `Papers.arxiv_2504_11643.dmdLeastSquares`,
  `Papers.arxiv_2504_11643.dmdLeastSquares_normal_eq`, and
  `Papers.arxiv_2504_11643.frobenius_sq_sub_mul_eq`: the DMD least-squares matrix `Φ * Ψ⁺`, its
  normal equations, Pythagorean Frobenius decomposition, and uniqueness under full row rank.
* `Papers.arxiv_2504_11643.skoPsiMatrix`, `Papers.arxiv_2504_11643.skoPhiMatrix`, and
  `Papers.arxiv_2504_11643.skoDMDMatrix`: snapshot matrices and DMD estimator for SKO trajectory
  data.
* `Papers.arxiv_2504_11643.dkoPsiMatrix`, `Papers.arxiv_2504_11643.dkoPhiMatrix`, and
  `Papers.arxiv_2504_11643.dkoDMDMatrix`: snapshot matrices and DMD estimator for DKO
  probability-distribution pairs, with row-combination and empirical Gram/cross-moment identities.
* `Papers.arxiv_2504_11643.isUnit_sub_and_frobenius_inv_sub_le` and
  `Papers.arxiv_2504_11643.tendsto_frobenius_mul_inv_of_entrywise`: Frobenius-norm Neumann series
  inverse perturbation estimate and entrywise-to-Frobenius convergence of `Ym * (Gm)⁻¹` to
  `Y * G⁻¹`.

## Source correspondence

* Section 2.4, Algorithm 1 (`algo:SKO`): `skoPsiMatrix`, `skoPhiMatrix`, `skoDMDMatrix`.
* Section 3.4, Equations (3)–(6) (`eq:DMDDKO`, `eq:approx`, `eq:LeastSquaresProblem`,
  `eq:NormalEquationsDKO`) and Algorithm 2 (`algo:DKO`): `matrixMoorePenrose`,
  `isUnit_mul_transpose_iff_rank_eq`, `matrixMoorePenrose_eq_transpose_mul_inv`,
  `dmdLeastSquares`, `dmdLeastSquares_normal_eq`, `frobenius_sq_sub_mul_eq`,
  `eq_dmdLeastSquares_iff_normal_eq`, `eq_dmdLeastSquares_iff_forall_frobenius_le`,
  `dkoPsiMatrix`, `dkoPhiMatrix`, `dkoDMDMatrix`, `vecMul_dkoPhiMatrix_apply`,
  `vecMul_mul_dkoPsiMatrix_apply`.
* Section 5, Equations (9)–(10) (`eq:Dinf`, `eq:I1`) and the proof of Theorem 1
  (`thm:convergence`): `dmdLeastSquares_eq_scaled_inv`, `scaled_dkoPsi_gram_apply`,
  `scaled_dkoPhi_psi_apply`, `isUnit_sub_and_frobenius_inv_sub_le`,
  `frobenius_mul_inv_sub_le`, `tendsto_frobenius_mul_inv_of_entrywise`.
-/

public section

open Filter Matrix MeasureTheory
open scoped Matrix InnerProductSpace Topology Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_11643

/-! ### 1. Rectangular Matrix Moore–Penrose Pseudoinverse -/

section MoorePenrose

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The Moore–Penrose pseudoinverse `A⁺ : Matrix m n ℝ` of a rectangular real matrix
`A : Matrix n m ℝ`, defined by transporting `LinearMap.moorePenroseInverse` along
`Matrix.toEuclideanLin` in the standard orthonormal bases of `EuclideanSpace ℝ m` and
`EuclideanSpace ℝ n`. -/
noncomputable def matrixMoorePenrose (A : Matrix n m ℝ) : Matrix m n ℝ :=
  Matrix.toEuclideanLin.symm A.toEuclideanLin.moorePenroseInverse

/-- Definitional unfolding of `matrixMoorePenrose` via `Matrix.toEuclideanLin`. -/
theorem matrixMoorePenrose_def (A : Matrix n m ℝ) :
    matrixMoorePenrose A = Matrix.toEuclideanLin.symm A.toEuclideanLin.moorePenroseInverse := by
  rfl

/-- The Euclidean linear map induced by `matrixMoorePenrose A` is the Moore–Penrose inverse of
`A.toEuclideanLin`. -/
@[simp]
theorem toEuclideanLin_matrixMoorePenrose (A : Matrix n m ℝ) :
    (matrixMoorePenrose A).toEuclideanLin = A.toEuclideanLin.moorePenroseInverse :=
  Matrix.toEuclideanLin.apply_symm_apply _

/-- First Penrose identity for rectangular real matrices: `A * A⁺ * A = A`. -/
theorem mul_matrixMoorePenrose_mul (A : Matrix n m ℝ) :
    A * matrixMoorePenrose A * A = A := by
  apply Matrix.toEuclideanLin.injective
  simpa only [Matrix.toEuclideanLin, toLpLin_mul_same, LinearMap.comp_assoc,
    toEuclideanLin_matrixMoorePenrose] using
    A.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self

/-- Second Penrose identity for rectangular real matrices: `A⁺ * A * A⁺ = A⁺`. -/
theorem matrixMoorePenrose_mul_self (A : Matrix n m ℝ) :
    matrixMoorePenrose A * A * matrixMoorePenrose A = matrixMoorePenrose A := by
  apply Matrix.toEuclideanLin.injective
  simpa only [Matrix.toEuclideanLin, toLpLin_mul_same, LinearMap.comp_assoc,
    toEuclideanLin_matrixMoorePenrose] using
    A.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self'

/-- Third Penrose identity for rectangular real matrices: `(A * A⁺)ᵀ = A * A⁺`. -/
theorem transpose_mul_matrixMoorePenrose (A : Matrix n m ℝ) :
    (A * matrixMoorePenrose A)ᵀ = A * matrixMoorePenrose A := by
  have hSymm : (A * matrixMoorePenrose A).toEuclideanLin.IsSymmetric := by
    simpa only [Matrix.toEuclideanLin, toLpLin_mul_same, toEuclideanLin_matrixMoorePenrose] using
      A.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp
  have hHerm : (A * matrixMoorePenrose A).IsHermitian :=
    Matrix.isSymmetric_toEuclideanLin_iff.mp hSymm
  rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at hHerm

/-- Symmetry of the left projection matrix `A * A⁺`. -/
theorem isSymm_mul_matrixMoorePenrose (A : Matrix n m ℝ) :
    (A * matrixMoorePenrose A).IsSymm :=
  transpose_mul_matrixMoorePenrose A

/-- Fourth Penrose identity for rectangular real matrices: `(A⁺ * A)ᵀ = A⁺ * A`. -/
theorem transpose_matrixMoorePenrose_mul (A : Matrix n m ℝ) :
    (matrixMoorePenrose A * A)ᵀ = matrixMoorePenrose A * A := by
  have hSymm : (matrixMoorePenrose A * A).toEuclideanLin.IsSymmetric := by
    simpa only [Matrix.toEuclideanLin, toLpLin_mul_same, toEuclideanLin_matrixMoorePenrose] using
      A.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp'
  have hHerm : (matrixMoorePenrose A * A).IsHermitian :=
    Matrix.isSymmetric_toEuclideanLin_iff.mp hSymm
  rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at hHerm

/-- Symmetry of the right projection matrix `A⁺ * A`. -/
theorem isSymm_matrixMoorePenrose_mul (A : Matrix n m ℝ) :
    (matrixMoorePenrose A * A).IsSymm :=
  transpose_matrixMoorePenrose_mul A

/-- Uniqueness of the rectangular matrix Moore–Penrose pseudoinverse: any matrix `B` satisfying
the four Penrose equations for `A` equals `matrixMoorePenrose A`. -/
theorem eq_matrixMoorePenrose_of_penrose {A : Matrix n m ℝ} {B : Matrix m n ℝ}
    (h₁ : A * B * A = A) (h₂ : B * A * B = B)
    (h₃ : (A * B)ᵀ = A * B) (h₄ : (B * A)ᵀ = B * A) :
    B = matrixMoorePenrose A := by
  have h₃' : (A * B).IsHermitian := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using h₃
  have h₄' : (B * A).IsHermitian := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using h₄
  have hMP : A.toEuclideanLin.IsMoorePenroseInverse B.toEuclideanLin :=
    Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose h₁ h₂ h₃' h₄'
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_matrixMoorePenrose]
  exact (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse A.toEuclideanLin).mp hMP

omit [DecidableEq m] in
/-- For a rectangular real matrix `A : Matrix n m ℝ`, the Gram matrix `A * Aᵀ` is invertible if
and only if `A` has full row rank `A.rank = Fintype.card n`. -/
theorem isUnit_mul_transpose_iff_rank_eq (A : Matrix n m ℝ) :
    IsUnit (A * Aᵀ) ↔ A.rank = Fintype.card n := by
  classical
  let L : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ n := A.toEuclideanLin
  have hAdj : (Aᵀ).toEuclideanLin = L.adjoint := by
    rw [← conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hEnd : (toLpLinAlgEquiv 2) (A * Aᵀ) = L ∘ₗ L.adjoint := by
    change (A * Aᵀ).toEuclideanLin = L ∘ₗ L.adjoint
    rw [Matrix.toEuclideanLin, toLpLin_mul_same, ← hAdj]
  have hUnitIff : IsUnit (A * Aᵀ) ↔ IsUnit (L ∘ₗ L.adjoint : Module.End ℝ (EuclideanSpace ℝ n)) :=
    ⟨fun h ↦ hEnd ▸ h.map (toLpLinAlgEquiv (R := ℝ) 2), fun h ↦ by
      have h' := (hEnd.symm ▸ h).map (toLpLinAlgEquiv (R := ℝ) 2).symm
      rwa [AlgEquiv.symm_apply_apply] at h'⟩
  rw [hUnitIff, Module.End.isUnit_iff]
  have hBijIff :
      Function.Bijective (L ∘ₗ L.adjoint) ↔ LinearMap.range (L ∘ₗ L.adjoint) = ⊤ := by
    rw [Function.Bijective, LinearMap.injective_iff_surjective, and_self, LinearMap.range_eq_top]
  rw [hBijIff, L.range_self_comp_adjoint, A.rank_eq_finrank_range_toEuclideanLin]
  refine ⟨fun hTop ↦ ?_, fun hRank ↦ Submodule.eq_top_of_finrank_eq ?_⟩
  · rw [hTop, finrank_top, finrank_euclideanSpace]
  · rwa [finrank_euclideanSpace]

/-- Closed-form formula for the Moore–Penrose pseudoinverse of a matrix `A` with invertible row
Gram matrix `A * Aᵀ`: `matrixMoorePenrose A = Aᵀ * (A * Aᵀ)⁻¹`. -/
theorem matrixMoorePenrose_eq_transpose_mul_inv {A : Matrix n m ℝ} (hA : IsUnit (A * Aᵀ)) :
    matrixMoorePenrose A = Aᵀ * (A * Aᵀ)⁻¹ := by
  have hdet : IsUnit (A * Aᵀ).det := (isUnit_iff_isUnit_det _).mp hA
  have hR : A * (Aᵀ * (A * Aᵀ)⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hdet]
  symm
  refine eq_matrixMoorePenrose_of_penrose ?_ ?_ ?_ ?_
  · rw [hR, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hR, Matrix.mul_one]
  · rw [hR, transpose_one]
  · have hSymm : (A * Aᵀ)ᵀ = A * Aᵀ := by simp [transpose_mul]
    calc
      (Aᵀ * (A * Aᵀ)⁻¹ * A)ᵀ = Aᵀ * ((A * Aᵀ)⁻¹)ᵀ * Aᵀᵀ := by
        simp only [transpose_mul, Matrix.mul_assoc]
      _ = Aᵀ * (A * Aᵀ)⁻¹ * A := by
        rw [transpose_nonsing_inv, hSymm, transpose_transpose]

/-- Full-row-rank version of `matrixMoorePenrose_eq_transpose_mul_inv`. -/
theorem matrixMoorePenrose_eq_transpose_mul_inv_of_rank_eq {A : Matrix n m ℝ}
    (hA : A.rank = Fintype.card n) :
    matrixMoorePenrose A = Aᵀ * (A * Aᵀ)⁻¹ :=
  matrixMoorePenrose_eq_transpose_mul_inv ((isUnit_mul_transpose_iff_rank_eq A).mpr hA)

end MoorePenrose

/-! ### 2. Frobenius Least Squares and Normal Equations -/

section LeastSquares

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The DMD least-squares estimator `Φ * Ψ⁺` minimizing the Frobenius residual `‖Φ - D * Ψ‖`
over `D : Matrix n n ℝ`. -/
noncomputable def dmdLeastSquares (Φ Ψ : Matrix n m ℝ) : Matrix n n ℝ :=
  Φ * matrixMoorePenrose Ψ

/-- Definitional unfolding of `dmdLeastSquares`. -/
theorem dmdLeastSquares_def (Φ Ψ : Matrix n m ℝ) :
    dmdLeastSquares Φ Ψ = Φ * matrixMoorePenrose Ψ := by
  rfl

/-- The DMD least-squares matrix `dmdLeastSquares Φ Ψ` always satisfies the normal equations
`Φ * Ψᵀ = dmdLeastSquares Φ Ψ * (Ψ * Ψᵀ)`. -/
theorem dmdLeastSquares_normal_eq (Φ Ψ : Matrix n m ℝ) :
    Φ * Ψᵀ = dmdLeastSquares Φ Ψ * (Ψ * Ψᵀ) := by
  have hΨ : matrixMoorePenrose Ψ * Ψ * Ψᵀ = Ψᵀ :=
    calc
      matrixMoorePenrose Ψ * Ψ * Ψᵀ = (matrixMoorePenrose Ψ * Ψ)ᵀ * Ψᵀ := by
        rw [transpose_matrixMoorePenrose_mul]
      _ = (Ψ * (matrixMoorePenrose Ψ * Ψ))ᵀ := by
        rw [← transpose_mul Ψ (matrixMoorePenrose Ψ * Ψ)]
      _ = (Ψ * matrixMoorePenrose Ψ * Ψ)ᵀ := by rw [Matrix.mul_assoc]
      _ = Ψᵀ := by rw [mul_matrixMoorePenrose_mul]
  calc
    Φ * Ψᵀ = Φ * (matrixMoorePenrose Ψ * Ψ * Ψᵀ) := by rw [hΨ]
    _ = dmdLeastSquares Φ Ψ * (Ψ * Ψᵀ) := by
      simp only [dmdLeastSquares_def, Matrix.mul_assoc]

/-- Pythagorean decomposition of the squared Frobenius residual `‖Φ - D * Ψ‖ ^ 2` around the
least-squares estimator `dmdLeastSquares Φ Ψ`. -/
theorem frobenius_sq_sub_mul_eq (Φ Ψ : Matrix n m ℝ) (D : Matrix n n ℝ) :
    ‖Φ - D * Ψ‖ ^ 2 =
      ‖Φ - dmdLeastSquares Φ Ψ * Ψ‖ ^ 2 + ‖(dmdLeastSquares Φ Ψ - D) * Ψ‖ ^ 2 := by
  let R : Matrix n m ℝ := Φ - dmdLeastSquares Φ Ψ * Ψ
  let Δ : Matrix n m ℝ := (dmdLeastSquares Φ Ψ - D) * Ψ
  have hDecomp : Φ - D * Ψ = R + Δ := by
    dsimp only [R, Δ]
    rw [Matrix.sub_mul]
    abel
  have hRΨ : R * Ψᵀ = 0 := by
    dsimp only [R]
    rw [Matrix.sub_mul, Matrix.mul_assoc, dmdLeastSquares_normal_eq Φ Ψ, sub_self]
  have hOrth : ⟪R, Δ⟫_ℝ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      Matrix.trace_mul_comm]
    have hZero : Δ * Rᵀ = 0 := by
      calc
        Δ * Rᵀ = (dmdLeastSquares Φ Ψ - D) * (Ψ * Rᵀ) := by simp only [Δ, Matrix.mul_assoc]
        _ = (dmdLeastSquares Φ Ψ - D) * (R * Ψᵀ)ᵀ := by rw [transpose_mul, transpose_transpose]
        _ = 0 := by rw [hRΨ, transpose_zero, Matrix.mul_zero]
    rw [hZero, trace_zero]
  rw [hDecomp]
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero R Δ hOrth

/-- Squared Frobenius optimality of `dmdLeastSquares Φ Ψ` among all `n × n` real matrices. -/
theorem frobenius_sq_dmdLeastSquares_le (Φ Ψ : Matrix n m ℝ) (D : Matrix n n ℝ) :
    ‖Φ - dmdLeastSquares Φ Ψ * Ψ‖ ^ 2 ≤ ‖Φ - D * Ψ‖ ^ 2 := by
  rw [frobenius_sq_sub_mul_eq Φ Ψ D]
  linarith [sq_nonneg ‖(dmdLeastSquares Φ Ψ - D) * Ψ‖]

/-- Frobenius-norm optimality of `dmdLeastSquares Φ Ψ`: for every `D : Matrix n n ℝ`,
`‖Φ - dmdLeastSquares Φ Ψ * Ψ‖ ≤ ‖Φ - D * Ψ‖`. -/
theorem frobenius_dmdLeastSquares_le (Φ Ψ : Matrix n m ℝ) (D : Matrix n n ℝ) :
    ‖Φ - dmdLeastSquares Φ Ψ * Ψ‖ ≤ ‖Φ - D * Ψ‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (frobenius_sq_dmdLeastSquares_le Φ Ψ D)

/-- When `Ψ * Ψᵀ` is invertible, `dmdLeastSquares Φ Ψ = Φ * Ψᵀ * (Ψ * Ψᵀ)⁻¹`. -/
theorem dmdLeastSquares_eq_mul_transpose_inv {Φ Ψ : Matrix n m ℝ} (hΨ : IsUnit (Ψ * Ψᵀ)) :
    dmdLeastSquares Φ Ψ = Φ * Ψᵀ * (Ψ * Ψᵀ)⁻¹ := by
  rw [dmdLeastSquares_def, matrixMoorePenrose_eq_transpose_mul_inv hΨ, ← Matrix.mul_assoc]

/-- Full-row-rank version of `dmdLeastSquares_eq_mul_transpose_inv`. -/
theorem dmdLeastSquares_eq_mul_transpose_inv_of_rank_eq {Φ Ψ : Matrix n m ℝ}
    (hΨ : Ψ.rank = Fintype.card n) :
    dmdLeastSquares Φ Ψ = Φ * Ψᵀ * (Ψ * Ψᵀ)⁻¹ :=
  dmdLeastSquares_eq_mul_transpose_inv ((isUnit_mul_transpose_iff_rank_eq Ψ).mpr hΨ)

omit [Fintype m] [DecidableEq m] in
/-- For `0 < k`, scaling a square real matrix `G` by `(k : ℝ)⁻¹` preserves invertibility in both
directions. -/
theorem isUnit_inv_natCast_smul_iff {k : ℕ} (hk : 0 < k) (G : Matrix n n ℝ) :
    IsUnit ((k : ℝ)⁻¹ • G) ↔ IsUnit G := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let M : Matrix n n ℝ := (k : ℝ)⁻¹ • G
    have hdet : IsUnit M.det := (isUnit_iff_isUnit_det _).mp h
    let N : Matrix n n ℝ := (k : ℝ)⁻¹ • M⁻¹
    have hG : G = (k : ℝ) • M := by simp [M, smul_smul, mul_inv_cancel₀ hk_ne]
    have hGN : G * N = 1 := by
      rw [hG]
      simp only [N, smul_mul_smul_comm, mul_inv_cancel₀ hk_ne, mul_nonsing_inv M hdet, one_smul]
    have hNG : N * G = 1 := by
      rw [hG]
      simp only [N, smul_mul_smul_comm, inv_mul_cancel₀ hk_ne, nonsing_inv_mul M hdet, one_smul]
    exact ⟨⟨G, N, hGN, hNG⟩, rfl⟩
  · have hdet : IsUnit G.det := (isUnit_iff_isUnit_det _).mp h
    let M : Matrix n n ℝ := (k : ℝ)⁻¹ • G
    let N : Matrix n n ℝ := (k : ℝ) • G⁻¹
    have hMN : M * N = 1 := by
      simp only [M, N, smul_mul_smul_comm, inv_mul_cancel₀ hk_ne, mul_nonsing_inv _ hdet, one_smul]
    have hNM : N * M = 1 := by
      simp only [M, N, smul_mul_smul_comm, mul_inv_cancel₀ hk_ne, nonsing_inv_mul _ hdet, one_smul]
    exact ⟨⟨M, N, hMN, hNM⟩, rfl⟩

/-- Scaling an invertible Gram matrix `Ψ * Ψᵀ` by `(k : ℝ)⁻¹` for `0 < k` preserves invertibility,
and expresses `dmdLeastSquares Φ Ψ` as the product of empirical second-moment matrices
`((k : ℝ)⁻¹ • (Φ * Ψᵀ)) * ((k : ℝ)⁻¹ • (Ψ * Ψᵀ))⁻¹`. -/
theorem dmdLeastSquares_eq_scaled_inv {k : ℕ} (Φ : Matrix n (Fin k) ℝ) {Ψ : Matrix n (Fin k) ℝ}
    (hk : 0 < k) (hΨ : IsUnit (Ψ * Ψᵀ)) :
    IsUnit ((k : ℝ)⁻¹ • (Ψ * Ψᵀ)) ∧
      dmdLeastSquares Φ Ψ = ((k : ℝ)⁻¹ • (Φ * Ψᵀ)) * ((k : ℝ)⁻¹ • (Ψ * Ψᵀ))⁻¹ := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hdet : IsUnit (Ψ * Ψᵀ).det := (isUnit_iff_isUnit_det _).mp hΨ
  let M : Matrix n n ℝ := (k : ℝ)⁻¹ • (Ψ * Ψᵀ)
  let N : Matrix n n ℝ := (k : ℝ) • (Ψ * Ψᵀ)⁻¹
  have hMN : M * N = 1 := by
    simp only [M, N, smul_mul_smul_comm, inv_mul_cancel₀ hk_ne, mul_nonsing_inv _ hdet, one_smul]
  have hNM : N * M = 1 := by
    simp only [M, N, smul_mul_smul_comm, mul_inv_cancel₀ hk_ne, nonsing_inv_mul _ hdet, one_smul]
  have hUnit : IsUnit M := ⟨⟨M, N, hMN, hNM⟩, rfl⟩
  have hInv : M⁻¹ = N := Matrix.inv_eq_right_inv hMN
  refine ⟨hUnit, ?_⟩
  change dmdLeastSquares Φ Ψ = ((k : ℝ)⁻¹ • (Φ * Ψᵀ)) * M⁻¹
  rw [hInv, dmdLeastSquares_eq_mul_transpose_inv hΨ]
  simp only [N, smul_mul_smul_comm, inv_mul_cancel₀ hk_ne, one_smul]

/-- Variant of `dmdLeastSquares_eq_scaled_inv` assuming invertibility of the scaled Gram matrix
`(k : ℝ)⁻¹ • (Ψ * Ψᵀ)` directly. -/
theorem dmdLeastSquares_eq_scaled_inv_of_isUnit_scaled {k : ℕ}
    (Φ : Matrix n (Fin k) ℝ) {Ψ : Matrix n (Fin k) ℝ}
    (hk : 0 < k) (hΨ : IsUnit ((k : ℝ)⁻¹ • (Ψ * Ψᵀ))) :
    dmdLeastSquares Φ Ψ = ((k : ℝ)⁻¹ • (Φ * Ψᵀ)) * ((k : ℝ)⁻¹ • (Ψ * Ψᵀ))⁻¹ :=
  (dmdLeastSquares_eq_scaled_inv Φ hk ((isUnit_inv_natCast_smul_iff hk (Ψ * Ψᵀ)).mp hΨ)).2

/-- Under invertibility of `Ψ * Ψᵀ`, `dmdLeastSquares Φ Ψ` is the unique solution to the normal
equations `Φ * Ψᵀ = D * (Ψ * Ψᵀ)`. -/
theorem eq_dmdLeastSquares_iff_normal_eq {Φ Ψ : Matrix n m ℝ} (hΨ : IsUnit (Ψ * Ψᵀ))
    (D : Matrix n n ℝ) :
    D = dmdLeastSquares Φ Ψ ↔ Φ * Ψᵀ = D * (Ψ * Ψᵀ) := by
  refine ⟨fun h ↦ h ▸ dmdLeastSquares_normal_eq Φ Ψ, fun h ↦ ?_⟩
  have hdet : IsUnit (Ψ * Ψᵀ).det := (isUnit_iff_isUnit_det _).mp hΨ
  rw [dmdLeastSquares_eq_mul_transpose_inv hΨ, h, Matrix.mul_assoc,
    mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Full-row-rank version of `eq_dmdLeastSquares_iff_normal_eq`. -/
theorem eq_dmdLeastSquares_iff_normal_eq_of_rank_eq {Φ Ψ : Matrix n m ℝ}
    (hΨ : Ψ.rank = Fintype.card n) (D : Matrix n n ℝ) :
    D = dmdLeastSquares Φ Ψ ↔ Φ * Ψᵀ = D * (Ψ * Ψᵀ) :=
  eq_dmdLeastSquares_iff_normal_eq ((isUnit_mul_transpose_iff_rank_eq Ψ).mpr hΨ) D

/-- Under invertibility of `Ψ * Ψᵀ`, `dmdLeastSquares Φ Ψ` is the unique global minimizer of the
Frobenius residual `D' ↦ ‖Φ - D' * Ψ‖`. -/
theorem eq_dmdLeastSquares_iff_forall_frobenius_le {Φ Ψ : Matrix n m ℝ} (hΨ : IsUnit (Ψ * Ψᵀ))
    (D : Matrix n n ℝ) :
    D = dmdLeastSquares Φ Ψ ↔ ∀ D' : Matrix n n ℝ, ‖Φ - D * Ψ‖ ≤ ‖Φ - D' * Ψ‖ := by
  refine ⟨fun h D' ↦ h ▸ frobenius_dmdLeastSquares_le Φ Ψ D', fun hMin ↦ ?_⟩
  have hLe : ‖Φ - D * Ψ‖ ^ 2 ≤ ‖Φ - dmdLeastSquares Φ Ψ * Ψ‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hMin (dmdLeastSquares Φ Ψ))
  rw [frobenius_sq_sub_mul_eq Φ Ψ D] at hLe
  have hSqZero : ‖(dmdLeastSquares Φ Ψ - D) * Ψ‖ ^ 2 ≤ 0 := by linarith
  have hNormZero : ‖(dmdLeastSquares Φ Ψ - D) * Ψ‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hSqZero (sq_nonneg _))
  have hMulZero : (dmdLeastSquares Φ Ψ - D) * Ψ = 0 := norm_eq_zero.mp hNormZero
  have hdet : IsUnit (Ψ * Ψᵀ).det := (isUnit_iff_isUnit_det _).mp hΨ
  have hDiffZero : dmdLeastSquares Φ Ψ - D = 0 := by
    calc
      dmdLeastSquares Φ Ψ - D
        = (dmdLeastSquares Φ Ψ - D) * ((Ψ * Ψᵀ) * (Ψ * Ψᵀ)⁻¹) := by
          rw [mul_nonsing_inv _ hdet, Matrix.mul_one]
      _ = ((dmdLeastSquares Φ Ψ - D) * Ψ) * Ψᵀ * (Ψ * Ψᵀ)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hMulZero, Matrix.zero_mul, Matrix.zero_mul]
  exact (sub_eq_zero.mp hDiffZero).symm

/-- Full-row-rank version of `eq_dmdLeastSquares_iff_forall_frobenius_le`. -/
theorem eq_dmdLeastSquares_iff_forall_frobenius_le_of_rank_eq {Φ Ψ : Matrix n m ℝ}
    (hΨ : Ψ.rank = Fintype.card n) (D : Matrix n n ℝ) :
    D = dmdLeastSquares Φ Ψ ↔ ∀ D' : Matrix n n ℝ, ‖Φ - D * Ψ‖ ≤ ‖Φ - D' * Ψ‖ :=
  eq_dmdLeastSquares_iff_forall_frobenius_le ((isUnit_mul_transpose_iff_rank_eq Ψ).mpr hΨ) D

end LeastSquares

/-! ### 3. SKO DMD and DKO DMD Snapshot Matrices and Estimators -/

section SKO_DKO_DMD

/-- Past-snapshot observable matrix `Ψ_m` for SKO DMD from `n` state-space observables `ĥ` and a
single trajectory `x : Fin (m + 1) → M`, with `(i, j)`-entry `ĥ i (x j.castSucc)`. -/
def skoPsiMatrix {M : Type*} {n m : ℕ} (ĥ : Fin n → M → ℝ) (x : Fin (m + 1) → M) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ĥ i (x j.castSucc)

/-- Definitional unfolding of `skoPsiMatrix`. -/
theorem skoPsiMatrix_def {M : Type*} {n m : ℕ} (ĥ : Fin n → M → ℝ) (x : Fin (m + 1) → M) :
    skoPsiMatrix ĥ x = Matrix.of fun i j ↦ ĥ i (x j.castSucc) := by
  rfl

/-- Entry formula for `skoPsiMatrix`. -/
@[simp, grind =]
theorem skoPsiMatrix_apply {M : Type*} {n m : ℕ} (ĥ : Fin n → M → ℝ) (x : Fin (m + 1) → M)
    (i : Fin n) (j : Fin m) :
    skoPsiMatrix ĥ x i j = ĥ i (x j.castSucc) := by
  rfl

/-- Shifted-snapshot observable matrix `Φ_m` for SKO DMD from `n` state-space observables `ĥ` and
a single trajectory `x : Fin (m + 1) → M`, with `(i, j)`-entry `ĥ i (x j.succ)`. -/
def skoPhiMatrix {M : Type*} {n m : ℕ} (ĥ : Fin n → M → ℝ) (x : Fin (m + 1) → M) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ĥ i (x j.succ)

/-- Definitional unfolding of `skoPhiMatrix`. -/
theorem skoPhiMatrix_def {M : Type*} {n m : ℕ} (ĥ : Fin n → M → ℝ) (x : Fin (m + 1) → M) :
    skoPhiMatrix ĥ x = Matrix.of fun i j ↦ ĥ i (x j.succ) := by
  rfl

/-- Entry formula for `skoPhiMatrix`. -/
@[simp, grind =]
theorem skoPhiMatrix_apply {M : Type*} {n m : ℕ} (ĥ : Fin n → M → ℝ) (x : Fin (m + 1) → M)
    (i : Fin n) (j : Fin m) :
    skoPhiMatrix ĥ x i j = ĥ i (x j.succ) := by
  rfl

/-- The `n × n` SKO DMD matrix `S_m = Φ_m * Ψ_m⁺` associated with observables `ĥ` and trajectory
snapshots `x`. -/
noncomputable def skoDMDMatrix {M : Type*} {n m : ℕ} (ĥ : Fin n → M → ℝ) (x : Fin (m + 1) → M) :
    Matrix (Fin n) (Fin n) ℝ :=
  dmdLeastSquares (skoPhiMatrix ĥ x) (skoPsiMatrix ĥ x)

/-- Definitional unfolding of `skoDMDMatrix`. -/
theorem skoDMDMatrix_def {M : Type*} {n m : ℕ} (ĥ : Fin n → M → ℝ) (x : Fin (m + 1) → M) :
    skoDMDMatrix ĥ x = dmdLeastSquares (skoPhiMatrix ĥ x) (skoPsiMatrix ĥ x) := by
  rfl

/-- Input-distribution snapshot matrix `Ψ_m` for DKO DMD from `n` distributional observables `h`
and `m` input probability measures `π : Fin m → ProbabilityMeasure M`. -/
def dkoPsiMatrix {M : Type*} [MeasurableSpace M] {n m : ℕ}
    (h : Fin n → ProbabilityMeasure M → ℝ) (π : Fin m → ProbabilityMeasure M) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ h i (π j)

/-- Definitional unfolding of `dkoPsiMatrix`. -/
theorem dkoPsiMatrix_def {M : Type*} [MeasurableSpace M] {n m : ℕ}
    (h : Fin n → ProbabilityMeasure M → ℝ) (π : Fin m → ProbabilityMeasure M) :
    dkoPsiMatrix h π = Matrix.of fun i j ↦ h i (π j) := by
  rfl

/-- Entry formula for `dkoPsiMatrix`. -/
@[simp, grind =]
theorem dkoPsiMatrix_apply {M : Type*} [MeasurableSpace M] {n m : ℕ}
    (h : Fin n → ProbabilityMeasure M → ℝ) (π : Fin m → ProbabilityMeasure M)
    (i : Fin n) (j : Fin m) :
    dkoPsiMatrix h π i j = h i (π j) := by
  rfl

/-- Output-distribution snapshot matrix `Φ_m` for DKO DMD from `n` distributional observables `h`
and `m` evolved probability measures `μ : Fin m → ProbabilityMeasure M`. -/
def dkoPhiMatrix {M : Type*} [MeasurableSpace M] {n m : ℕ}
    (h : Fin n → ProbabilityMeasure M → ℝ) (μ : Fin m → ProbabilityMeasure M) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ h i (μ j)

/-- Definitional unfolding of `dkoPhiMatrix`. -/
theorem dkoPhiMatrix_def {M : Type*} [MeasurableSpace M] {n m : ℕ}
    (h : Fin n → ProbabilityMeasure M → ℝ) (μ : Fin m → ProbabilityMeasure M) :
    dkoPhiMatrix h μ = Matrix.of fun i j ↦ h i (μ j) := by
  rfl

/-- Entry formula for `dkoPhiMatrix`. -/
@[simp, grind =]
theorem dkoPhiMatrix_apply {M : Type*} [MeasurableSpace M] {n m : ℕ}
    (h : Fin n → ProbabilityMeasure M → ℝ) (μ : Fin m → ProbabilityMeasure M)
    (i : Fin n) (j : Fin m) :
    dkoPhiMatrix h μ i j = h i (μ j) := by
  rfl

/-- The `n × n` DKO DMD matrix `D_m = Φ_m * Ψ_m⁺` associated with distributional observables `h`
and input-output probability measure snapshots `(π, μ)`. -/
noncomputable def dkoDMDMatrix {M : Type*} [MeasurableSpace M] {n m : ℕ}
    (h : Fin n → ProbabilityMeasure M → ℝ) (π μ : Fin m → ProbabilityMeasure M) :
    Matrix (Fin n) (Fin n) ℝ :=
  dmdLeastSquares (dkoPhiMatrix h μ) (dkoPsiMatrix h π)

/-- Definitional unfolding of `dkoDMDMatrix`. -/
theorem dkoDMDMatrix_def {M : Type*} [MeasurableSpace M] {n m : ℕ}
    (h : Fin n → ProbabilityMeasure M → ℝ) (π μ : Fin m → ProbabilityMeasure M) :
    dkoDMDMatrix h π μ = dmdLeastSquares (dkoPhiMatrix h μ) (dkoPsiMatrix h π) := by
  rfl

/-- Row-combination identity for the output snapshot matrix: the `j`-th coordinate of
`g ᵥ* dkoPhiMatrix h μ` evaluates `∑ i, g i * h i (μ j)`. -/
theorem vecMul_dkoPhiMatrix_apply {M : Type*} [MeasurableSpace M] {n m : ℕ}
    (g : Fin n → ℝ) (h : Fin n → ProbabilityMeasure M → ℝ)
    (μ : Fin m → ProbabilityMeasure M) (j : Fin m) :
    (g ᵥ* dkoPhiMatrix h μ) j = ∑ i : Fin n, g i * h i (μ j) := by
  simp [Matrix.vecMul, dotProduct]

/-- Row-combination identity for a candidate matrix `D` acting on `dkoPsiMatrix h π`: the `j`-th
coordinate of `g ᵥ* (D * dkoPsiMatrix h π)` equals `∑ i, g i * ∑ k, D i k * h k (π j)`. -/
theorem vecMul_mul_dkoPsiMatrix_apply {M : Type*} [MeasurableSpace M] {n m : ℕ}
    (g : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (h : Fin n → ProbabilityMeasure M → ℝ) (π : Fin m → ProbabilityMeasure M) (j : Fin m) :
    (g ᵥ* (D * dkoPsiMatrix h π)) j =
      ∑ i : Fin n, g i * ∑ k : Fin n, D i k * h k (π j) := by
  simp [Matrix.vecMul, dotProduct, Matrix.mul_apply]

/-- Empirical Gram-matrix entry formula for `(m : ℝ)⁻¹ • (Ψ_m * Ψ_mᵀ)`. -/
theorem scaled_dkoPsi_gram_apply {M : Type*} [MeasurableSpace M] {n m : ℕ}
    (h : Fin n → ProbabilityMeasure M → ℝ) (π : Fin m → ProbabilityMeasure M)
    (i j : Fin n) :
    ((m : ℝ)⁻¹ • (dkoPsiMatrix h π * (dkoPsiMatrix h π)ᵀ)) i j =
      (m : ℝ)⁻¹ * ∑ k : Fin m, h i (π k) * h j (π k) := by
  simp [Matrix.mul_apply]

/-- Empirical cross-moment entry formula for `(m : ℝ)⁻¹ • (Φ_m * Ψ_mᵀ)`. -/
theorem scaled_dkoPhi_psi_apply {M : Type*} [MeasurableSpace M] {n m : ℕ}
    (h : Fin n → ProbabilityMeasure M → ℝ) (π μ : Fin m → ProbabilityMeasure M)
    (i j : Fin n) :
    ((m : ℝ)⁻¹ • (dkoPhiMatrix h μ * (dkoPsiMatrix h π)ᵀ)) i j =
      (m : ℝ)⁻¹ * ∑ k : Fin m, h i (μ k) * h j (π k) := by
  simp [Matrix.mul_apply]

/-- When `0 < m` and the empirical Gram matrix `(m : ℝ)⁻¹ • (Ψ_m * Ψ_mᵀ)` is invertible,
`dkoDMDMatrix h π μ` equals the empirical cross-moment matrix right-multiplied by the inverse
empirical Gram matrix. -/
theorem dkoDMDMatrix_eq_scaled_inv_of_isUnit_scaled {M : Type*} [MeasurableSpace M] {n m : ℕ}
    (h : Fin n → ProbabilityMeasure M → ℝ) (π μ : Fin m → ProbabilityMeasure M)
    (hm : 0 < m)
    (hUnit : IsUnit ((m : ℝ)⁻¹ • (dkoPsiMatrix h π * (dkoPsiMatrix h π)ᵀ))) :
    dkoDMDMatrix h π μ =
      ((m : ℝ)⁻¹ • (dkoPhiMatrix h μ * (dkoPsiMatrix h π)ᵀ)) *
        ((m : ℝ)⁻¹ • (dkoPsiMatrix h π * (dkoPsiMatrix h π)ᵀ))⁻¹ := by
  rw [dkoDMDMatrix_def]
  exact dmdLeastSquares_eq_scaled_inv_of_isUnit_scaled (dkoPhiMatrix h μ) hm hUnit

end SKO_DKO_DMD

/-! ### 4. Neumann Series Perturbation Bound and Asymptotic Matrix-Inverse Convergence -/

section NeumannPerturbation

private theorem iterate_mul_eq_pow_succ {R : Type*} [Monoid R] (A : R) (s : ℕ) :
    (· * A)^[s] A = A ^ (s + 1) := by
  induction s with
  | zero => simp
  | succ s ih => rw [Function.iterate_succ_apply', ih, ← pow_succ]

/-- Frobenius-norm Neumann series perturbation bound for square real matrices: if `G` is
invertible and `‖G⁻¹‖ * ‖E‖ < 1`, then `G - E` is invertible, its inverse admits the convergent
Neumann expansion `(G - E)⁻¹ = (∑' s : ℕ, (G⁻¹ * E) ^ s) * G⁻¹`, and
`‖G⁻¹ - (G - E)⁻¹‖ ≤ ‖G⁻¹‖ ^ 2 * ‖E‖ / (1 - ‖G⁻¹‖ * ‖E‖)`. -/
theorem isUnit_sub_and_frobenius_inv_sub_le {n : ℕ} {G E : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsUnit G) (hE : ‖G⁻¹‖ * ‖E‖ < 1) :
    IsUnit (G - E) ∧
      (G - E)⁻¹ = (∑' s : ℕ, (G⁻¹ * E) ^ s) * G⁻¹ ∧
      ‖G⁻¹ - (G - E)⁻¹‖ ≤ ‖G⁻¹‖ ^ 2 * ‖E‖ / (1 - ‖G⁻¹‖ * ‖E‖) := by
  let A : Matrix (Fin n) (Fin n) ℝ := G⁻¹ * E
  have hA : ‖A‖ < 1 := (norm_mul_le G⁻¹ E).trans_lt hE
  have hdetG : IsUnit G.det := (isUnit_iff_isUnit_det _).mp hG
  have hGGinv : G * G⁻¹ = 1 := mul_nonsing_inv G hdetG
  have hGinvG : G⁻¹ * G = 1 := nonsing_inv_mul G hdetG
  have hFactor : G * (1 - A) = G - E := by
    simp only [A, mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hGGinv, Matrix.one_mul]
  let S : Matrix (Fin n) (Fin n) ℝ := ∑' s : ℕ, A ^ s
  have hOneSubS : (1 - A) * S = 1 := mul_neg_geom_series A hA
  have hSOneSub : S * (1 - A) = 1 := geom_series_mul_neg A hA
  have hRightInv : (G - E) * (S * G⁻¹) = 1 := by
    calc
      (G - E) * (S * G⁻¹) = G * ((1 - A) * S) * G⁻¹ := by
        rw [← hFactor]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hOneSubS, Matrix.mul_one, hGGinv]
  have hLeftInv : (S * G⁻¹) * (G - E) = 1 := by
    calc
      (S * G⁻¹) * (G - E) = S * (G⁻¹ * G) * (1 - A) := by
        rw [← hFactor]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hGinvG, Matrix.mul_one, hSOneSub]
  have hUnitSub : IsUnit (G - E) := ⟨⟨G - E, S * G⁻¹, hRightInv, hLeftInv⟩, rfl⟩
  have hInvEq : (G - E)⁻¹ = S * G⁻¹ := Matrix.inv_eq_right_inv hRightInv
  refine ⟨hUnitSub, hInvEq, ?_⟩
  have hDiff : (G - E)⁻¹ - G⁻¹ = (∑' s : ℕ, A ^ (s + 1)) * G⁻¹ := by
    have hSucc : (∑' s : ℕ, A ^ (s + 1)) = S - 1 := geom_series_succ A hA
    rw [hInvEq, hSucc, sub_mul, Matrix.one_mul]
  have hTail : ‖∑' s : ℕ, A ^ (s + 1)‖ ≤ ‖A‖ / (1 - ‖A‖) := by
    have hIter := tsum_iterate_mul_le_of_norm_lt_one A hA
    simp_rw [iterate_mul_eq_pow_succ] at hIter
    exact hIter
  have hqPos : 0 < 1 - ‖G⁻¹‖ * ‖E‖ := sub_pos.mpr hE
  have hA_le : ‖A‖ ≤ ‖G⁻¹‖ * ‖E‖ := norm_mul_le G⁻¹ E
  have hFrac : ‖A‖ / (1 - ‖A‖) ≤ (‖G⁻¹‖ * ‖E‖) / (1 - ‖G⁻¹‖ * ‖E‖) := by
    gcongr
  calc
    ‖G⁻¹ - (G - E)⁻¹‖ = ‖(G - E)⁻¹ - G⁻¹‖ := norm_sub_rev _ _
    _ = ‖(∑' s : ℕ, A ^ (s + 1)) * G⁻¹‖ := by rw [hDiff]
    _ ≤ ‖∑' s : ℕ, A ^ (s + 1)‖ * ‖G⁻¹‖ := norm_mul_le _ _
    _ ≤ ((‖G⁻¹‖ * ‖E‖) / (1 - ‖G⁻¹‖ * ‖E‖)) * ‖G⁻¹‖ := by
      gcongr
      exact hTail.trans hFrac
    _ = ‖G⁻¹‖ ^ 2 * ‖E‖ / (1 - ‖G⁻¹‖ * ‖E‖) := by ring

/-- Two-term Frobenius triangle-inequality splitting for `‖Y * G⁻¹ - Y' * G'⁻¹‖`. -/
theorem frobenius_mul_inv_sub_le {n : ℕ} (Y G Y' G' : Matrix (Fin n) (Fin n) ℝ) :
    ‖Y * G⁻¹ - Y' * G'⁻¹‖ ≤ ‖Y‖ * ‖G⁻¹ - G'⁻¹‖ + ‖Y - Y'‖ * ‖G'⁻¹‖ := by
  calc
    ‖Y * G⁻¹ - Y' * G'⁻¹‖
      = ‖Y * (G⁻¹ - G'⁻¹) + (Y - Y') * G'⁻¹‖ := by
        congr 1
        simp only [mul_sub, sub_mul]
        abel
    _ ≤ ‖Y * (G⁻¹ - G'⁻¹)‖ + ‖(Y - Y') * G'⁻¹‖ := norm_add_le _ _
    _ ≤ ‖Y‖ * ‖G⁻¹ - G'⁻¹‖ + ‖Y - Y'‖ * ‖G'⁻¹‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)

/-- Asymptotic convergence bridge in Frobenius norm: if `Gm` and `Ym` converge entrywise to `G`
(with `IsUnit G`) and `Y`, and `Dm m = Ym m * (Gm m)⁻¹` holds eventually whenever `Gm m` is
invertible, then `Gm m` is eventually invertible and `‖Y * G⁻¹ - Dm m‖ → 0` as `m → ∞`. -/
theorem tendsto_frobenius_mul_inv_of_entrywise {n : ℕ}
    {Y G : Matrix (Fin n) (Fin n) ℝ} (hG : IsUnit G)
    {Ym Gm Dm : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hGm : ∀ i j, Tendsto (fun m ↦ Gm m i j) atTop (𝓝 (G i j)))
    (hYm : ∀ i j, Tendsto (fun m ↦ Ym m i j) atTop (𝓝 (Y i j)))
    (hDm : ∀ᶠ m in atTop, IsUnit (Gm m) → Dm m = Ym m * (Gm m)⁻¹) :
    (∀ᶠ m in atTop, IsUnit (Gm m)) ∧
      Tendsto (fun m ↦ ‖Y * G⁻¹ - Dm m‖) atTop (𝓝 0) := by
  have hGm_lim : Tendsto Gm atTop (𝓝 G) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hGm i j
  have hYm_lim : Tendsto Ym atTop (𝓝 Y) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hYm i j
  let Em : ℕ → Matrix (Fin n) (Fin n) ℝ := fun m ↦ G - Gm m
  have hEm_norm : Tendsto (fun m ↦ ‖Em m‖) atTop (𝓝 0) := by
    have hSub : Tendsto Em atTop (𝓝 (G - G)) :=
      (tendsto_const_nhds (x := G)).sub hGm_lim
    rw [sub_self] at hSub
    simpa only [norm_zero] using hSub.norm
  have hProd_lim : Tendsto (fun m ↦ ‖G⁻¹‖ * ‖Em m‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using hEm_norm.const_mul ‖G⁻¹‖
  have hSmall : ∀ᶠ m in atTop, ‖G⁻¹‖ * ‖Em m‖ < 1 :=
    hProd_lim.eventually (Iio_mem_nhds zero_lt_one)
  have hSubEq : ∀ m, G - Em m = Gm m := fun m ↦ sub_sub_cancel G (Gm m)
  have hEvUnit : ∀ᶠ m in atTop, IsUnit (Gm m) := by
    filter_upwards [hSmall] with m hm
    simpa only [hSubEq m] using (isUnit_sub_and_frobenius_inv_sub_le hG hm).1
  have hInvDiff_lim : Tendsto (fun m ↦ ‖G⁻¹ - (Gm m)⁻¹‖) atTop (𝓝 0) := by
    have hBound_lim :
        Tendsto (fun m ↦ ‖G⁻¹‖ ^ 2 * ‖Em m‖ / (1 - ‖G⁻¹‖ * ‖Em m‖)) atTop (𝓝 0) := by
      have hNum : Tendsto (fun m ↦ ‖G⁻¹‖ ^ 2 * ‖Em m‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using hEm_norm.const_mul (‖G⁻¹‖ ^ 2)
      have hDen : Tendsto (fun m ↦ 1 - ‖G⁻¹‖ * ‖Em m‖) atTop (𝓝 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hProd_lim
      have hDiv := Filter.Tendsto.div hNum hDen one_ne_zero
      rwa [zero_div] at hDiv
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hBound_lim
    filter_upwards [hSmall] with m hm
    simpa only [hSubEq m] using (isUnit_sub_and_frobenius_inv_sub_le hG hm).2.2
  have hInvNorm_bdd :
      Tendsto (fun m ↦ ‖(Gm m)⁻¹‖) atTop (𝓝 ‖G⁻¹‖) := by
    have hSub : Tendsto (fun m ↦ ‖G⁻¹‖ - ‖G⁻¹ - (Gm m)⁻¹‖) atTop (𝓝 ‖G⁻¹‖) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := ‖G⁻¹‖)).sub hInvDiff_lim
    have hAdd : Tendsto (fun m ↦ ‖G⁻¹‖ + ‖G⁻¹ - (Gm m)⁻¹‖) atTop (𝓝 ‖G⁻¹‖) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := ‖G⁻¹‖)).add hInvDiff_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hSub hAdd
      (fun m ↦ ?_) (fun m ↦ ?_)
    · linarith [norm_sub_norm_le G⁻¹ (Gm m)⁻¹, norm_sub_rev G⁻¹ (Gm m)⁻¹]
    · calc
        ‖(Gm m)⁻¹‖ = ‖G⁻¹ - (G⁻¹ - (Gm m)⁻¹)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖G⁻¹‖ + ‖G⁻¹ - (Gm m)⁻¹‖ := norm_sub_le _ _
  have hYDiff_lim : Tendsto (fun m ↦ ‖Y - Ym m‖) atTop (𝓝 0) := by
    have hSub : Tendsto (fun m ↦ Y - Ym m) atTop (𝓝 (Y - Y)) :=
      (tendsto_const_nhds (x := Y)).sub hYm_lim
    rw [sub_self] at hSub
    simpa only [norm_zero] using hSub.norm
  have hUpper_lim :
      Tendsto (fun m ↦ ‖Y‖ * ‖G⁻¹ - (Gm m)⁻¹‖ + ‖Y - Ym m‖ * ‖(Gm m)⁻¹‖) atTop (𝓝 0) := by
    have hI₁ : Tendsto (fun m ↦ ‖Y‖ * ‖G⁻¹ - (Gm m)⁻¹‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hInvDiff_lim.const_mul ‖Y‖
    have hI₂ : Tendsto (fun m ↦ ‖Y - Ym m‖ * ‖(Gm m)⁻¹‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using hYDiff_lim.mul hInvNorm_bdd
    simpa only [add_zero] using hI₁.add hI₂
  have hProdDiff_lim : Tendsto (fun m ↦ ‖Y * G⁻¹ - Ym m * (Gm m)⁻¹‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun m ↦ frobenius_mul_inv_sub_le Y G (Ym m) (Gm m))
      hUpper_lim
  refine ⟨hEvUnit, hProdDiff_lim.congr' ?_⟩
  filter_upwards [hEvUnit, hDm] with m hmUnit hmDm
  rw [hmDm hmUnit]

end NeumannPerturbation

end Papers.arxiv_2504_11643
