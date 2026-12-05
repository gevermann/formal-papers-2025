module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phuc Tran, Nisheeth K. Vishnoi, Van H. Vu,
   "Spectral Perturbation Bounds for Low-Rank Approximation with Applications to Privacy",
   arXiv:2510.25670 (v1), https://arxiv.org/abs/2510.25670. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Spectral Carriers, Complexification, and Rectangular Contour Functionals

This module defines the shared spectral carriers, rank-one outer products, truncated spectral
functional calculus, halving distances, noise-eigenspace interaction parameters, and rectangular
contour-integral functionals for `arXiv:2510.25670v1`:

1. **Descending eigenvalues, eigengaps, and singular values (`eigval`, `eigengap`, `singVal`)**:
   `Fin n`-indexed descending eigenvalues of Hermitian matrices over `[RCLike 𝕜]`, spectral gaps,
   Euclidean singular values, Weyl bounds, sign-reversal under negation, and the permutation
   relating singular values to absolute eigenvalues.
2. **Ordered eigenbases, rank-one outer matrices, and truncated SVD separation
   (`IsOrderedEigenbasis`, `orderedEigenbasis`, `outerMatrix`, `spectralSubsum`,
   `truncatedSVD_eq_spectralSubsum_of_gap`)**: canonical orthonormal eigenbases, rank-one outer
   products `u vᴴ`, spectral subsums, and equality with `Matrix.truncatedSVD` whenever a strict
   absolute-eigenvalue gap separates a `p`-element index set from its complement.
3. **Complexification and truncated spectral functionals (`toComplexMatrix`, `spectralTrunc`)**:
   isometric `⋆`-homomorphic embedding of matrices and orthonormal bases from `𝕜` into `ℂ`, and
   basis-independent truncated functional calculus `f_p(A)` under a spectral gap.
4. **Halving distances, interaction parameters, and rectangular contour integrals
   (`halvingDistPSD`, `halvingDistNeg`, `halvingDistSymm`, `interactionPos`, `interactionNeg`,
   `interactionSymm`, `matResolvent`, `rectFrontierSet`, `rectLineIntegral`, `rectArcIntegral`,
   `contourF`, `contourF1`, `contourFs`)**: spectral cluster halving indices, eigenvector-noise
   alignment suprema, matrix resolvents, and rectangular Cauchy–Dunford contour functionals.

All results are proved under standard Lean axioms.
-/

public section

open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2510_25670

section EigenvaluesAndSingularValues

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The `i`-th largest eigenvalue (0-indexed in descending order) of a Hermitian `n × n` matrix
`A` over `𝕜`. -/
noncomputable def eigval {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (i : Fin n) : ℝ :=
  hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

/-- Definitional formula for `eigval` in terms of `Matrix.IsHermitian.eigenvalues₀`. -/
theorem eigval_def {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (i : Fin n) :
    eigval hA i = hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by rfl

/-- `eigval` depends only on the underlying matrix `A`. -/
@[simp]
theorem eigval_congr {A B : Matrix (Fin n) (Fin n) 𝕜} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin n) :
    eigval hA i = eigval hB i := by
  subst h; rfl

/-- The ordered eigenvalues `eigval hA` are antitone (nonincreasing). -/
theorem eigval_antitone {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    Antitone (eigval hA) :=
  fun _ _ hij ↦ hA.eigenvalues₀_antitone hij

/-- Every eigenvalue of the zero matrix is `0`. -/
@[simp]
theorem eigval_zero (i : Fin n) :
    eigval (Matrix.isHermitian_zero (n := Fin n) (α := 𝕜)) i = 0 := by
  let hZ : (0 : Matrix (Fin n) (Fin n) 𝕜).IsHermitian := Matrix.isHermitian_zero
  let k : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm i
  simpa only [eigval_def, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply,
    Pi.zero_apply] using congrFun (hZ.eigenvalues_eq_zero_iff.mpr rfl)
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) k)

/-- All eigenvalues of a positive-semidefinite matrix are nonnegative. -/
theorem eigval_nonneg_of_posSemidef {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef)
    (i : Fin n) : 0 ≤ eigval hA.isHermitian i :=
  hA.eigenvalues₀_nonneg _

/-- Weyl's perturbation bound for descending eigenvalues in the Euclidean spectral norm. -/
theorem abs_eigval_sub_le {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (i : Fin n) :
    |eigval hA i - eigval hB i| ≤ ‖A - B‖ :=
  hA.abs_eigenvalues₀_sub_le_norm hB _

/-- Every eigenvalue of a Hermitian matrix has absolute value at most its spectral norm. -/
theorem abs_eigval_le_l2_opNorm {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (i : Fin n) :
    |eigval hA i| ≤ ‖A‖ := by
  simpa using abs_eigval_sub_le hA Matrix.isHermitian_zero i

/-- For a positive-semidefinite matrix of positive size, the spectral norm equals the top
eigenvalue. -/
theorem l2_opNorm_eq_eigval_zero_of_posSemidef {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef)
    (hn : 0 < n) : ‖A‖ = eigval hA.isHermitian ⟨0, hn⟩ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact hA.l2_opNorm_eq_eigenvalues₀_zero

/-- Uniqueness of sorted eigenvalues from any orthonormal eigenbasis with antitone real weights. -/
theorem eigval_eq_of_eigenbasis {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) {μ : Fin n → ℝ}
    (hμ : Antitone μ) (hu : ∀ i, A.toEuclideanLin (u i) = (μ i : 𝕜) • u i) (i : Fin n) :
    eigval hA i = μ i := by
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let e : Fin (Fintype.card (Fin n)) ≃o Fin n := Fin.castOrderIso (Fintype.card_fin n)
  let w : OrthonormalBasis (Fin (Fintype.card (Fin n))) 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    u.reindex e.symm.toEquiv
  have hμ' : Antitone (μ ∘ e) := hμ.comp_monotone e.monotone
  have hw : ∀ k, A.toEuclideanLin (w k) = ((μ ∘ e) k : 𝕜) • w k := fun k ↦ by
    simpa [w] using hu (e k)
  have heq := hS.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace w hμ' hw
  simpa [eigval_def, Matrix.IsHermitian.eigenvalues₀, e] using
    congrFun heq (Fin.cast (Fintype.card_fin n).symm i)

/-- A predicate asserting that `u` is an orthonormal eigenbasis of `A` ordered consistently with
`eigval hA`. -/
def IsOrderedEigenbasis {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) : Prop :=
  ∀ i : Fin n, A.toEuclideanLin (u i) = (eigval hA i : 𝕜) • u i

/-- Definitional unfolding of `IsOrderedEigenbasis`. -/
theorem isOrderedEigenbasis_def {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) :
    IsOrderedEigenbasis hA u ↔ ∀ i : Fin n, A.toEuclideanLin (u i) = (eigval hA i : 𝕜) • u i := by
  rfl

/-- Simplification characterization of `IsOrderedEigenbasis`. -/
@[simp]
theorem isOrderedEigenbasis_iff {A : Matrix (Fin n) (Fin n) 𝕜} {hA : A.IsHermitian}
    {u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))} :
    IsOrderedEigenbasis hA u ↔ ∀ i : Fin n, A.toEuclideanLin (u i) = (eigval hA i : 𝕜) • u i := by
  rfl

/-- Canonical orthonormal eigenbasis of `A` ordered consistently with `eigval hA`. -/
noncomputable def orderedEigenbasis {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
    finrank_euclideanSpace).reindex (Fin.castOrderIso (Fintype.card_fin n)).toEquiv

/-- Definitional formula for `orderedEigenbasis`. -/
theorem orderedEigenbasis_def {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    orderedEigenbasis hA =
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis
        finrank_euclideanSpace).reindex (Fin.castOrderIso (Fintype.card_fin n)).toEquiv := by rfl

/-- `orderedEigenbasis hA` satisfies `IsOrderedEigenbasis hA`. -/
theorem isOrderedEigenbasis_orderedEigenbasis {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) : IsOrderedEigenbasis hA (orderedEigenbasis hA) := fun i ↦ by
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have h := hS.apply_eigenvectorBasis finrank_euclideanSpace
    (Fin.cast (Fintype.card_fin n).symm i)
  simp [orderedEigenbasis_def, eigval_def, Matrix.IsHermitian.eigenvalues₀, h]

/-- Negating a Hermitian matrix reverses and negates its ordered eigenvalues. -/
theorem eigval_neg {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (i : Fin n) :
    eigval hA.neg i = -eigval hA i.rev := by
  let u := (orderedEigenbasis hA).reindex Fin.revPerm
  have hμ : Antitone (fun k : Fin n ↦ -eigval hA k.rev) := fun a b hab ↦
    neg_le_neg (eigval_antitone hA (Fin.rev_anti hab))
  have hu : ∀ k : Fin n, (-A).toEuclideanLin (u k) = ((-eigval hA k.rev : ℝ) : 𝕜) • u k :=
    fun k ↦ by
      have hk := isOrderedEigenbasis_orderedEigenbasis hA k.rev
      simp [u, hk, neg_smul]
  exact eigval_eq_of_eigenbasis hA.neg u hμ hu i

/-- The `k`-th spectral gap `λ_{k-1} - λ_k` (for `1 ≤ k < n`, corresponding to 1-indexed
`λ_k - λ_{k+1}`) of a Hermitian matrix. -/
noncomputable def eigengap {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) : ℝ :=
  eigval hA ⟨k - 1, by omega⟩ - eigval hA ⟨k, by omega⟩

/-- Definitional formula for `eigengap`. -/
theorem eigengap_def {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    eigengap hA k hk1 hkn = eigval hA ⟨k - 1, by omega⟩ - eigval hA ⟨k, by omega⟩ := by rfl

/-- Spectral gaps between consecutive descending eigenvalues are nonnegative. -/
theorem eigengap_nonneg {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    0 ≤ eigengap hA k hk1 hkn :=
  sub_nonneg.mpr (eigval_antitone hA (Fin.le_def.mpr (by dsimp; omega)))

/-- Decomposition `λ_{k-1} = δ_k + λ_k`. -/
theorem eigval_pred_eq_eigengap_add {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    eigval hA ⟨k - 1, by omega⟩ = eigengap hA k hk1 hkn + eigval hA ⟨k, by omega⟩ := by
  simp [eigengap_def]

/-- For a positive-semidefinite matrix, `δ_k ≤ λ_{k-1}`. -/
theorem eigengap_le_eigval_of_posSemidef {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    eigengap hA.isHermitian k hk1 hkn ≤ eigval hA.isHermitian ⟨k - 1, by omega⟩ := by
  have hnonneg := eigval_nonneg_of_posSemidef hA ⟨k, hkn⟩
  rw [eigengap_def]
  linarith

/-- Every spectral gap is at most `2 * ‖A‖`. -/
theorem eigengap_le_two_mul_l2_opNorm {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    eigengap hA k hk1 hkn ≤ 2 * ‖A‖ := by
  have h1 := le_abs_self (eigval hA ⟨k - 1, by omega⟩)
  have h2 := neg_le_abs (eigval hA ⟨k, hkn⟩)
  have h3 := abs_eigval_le_l2_opNorm hA ⟨k - 1, by omega⟩
  have h4 := abs_eigval_le_l2_opNorm hA ⟨k, hkn⟩
  rw [eigengap_def]
  linarith

/-- The `i`-th singular value (0-indexed in descending order) of `A : Matrix (Fin n) (Fin n) 𝕜`. -/
noncomputable def singVal (A : Matrix (Fin n) (Fin n) 𝕜) (i : ℕ) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues i

/-- Definitional formula for `singVal`. -/
theorem singVal_def (A : Matrix (Fin n) (Fin n) 𝕜) (i : ℕ) :
    singVal A i = (Matrix.toEuclideanLin A).singularValues i := by rfl

/-- Singular values are nonnegative. -/
theorem singVal_nonneg (A : Matrix (Fin n) (Fin n) 𝕜) (i : ℕ) : 0 ≤ singVal A i :=
  (Matrix.toEuclideanLin A).singularValues_nonneg i

/-- Singular values are antitone (nonincreasing). -/
theorem singVal_antitone (A : Matrix (Fin n) (Fin n) 𝕜) : Antitone (singVal A) :=
  (Matrix.toEuclideanLin A).singularValues_antitone

/-- The top singular value `singVal A 0` equals the Euclidean spectral norm `‖A‖`. -/
theorem singVal_zero_eq_l2_opNorm (A : Matrix (Fin n) (Fin n) 𝕜) : singVal A 0 = ‖A‖ := by
  rw [singVal_def, ← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
    Matrix.l2_opNorm_def]
  rfl

/-- Singular values at indices `n ≤ i` vanish. -/
theorem singVal_of_ge (A : Matrix (Fin n) (Fin n) 𝕜) {i : ℕ} (hi : n ≤ i) :
    singVal A i = 0 := by
  rw [singVal_def]
  exact (Matrix.toEuclideanLin A).singularValues_of_finrank_le_right
    (by simpa [finrank_euclideanSpace] using hi)

/-- Mirsky–Weyl perturbation bound for singular values in the Euclidean spectral norm. -/
theorem abs_singVal_sub_le (A B : Matrix (Fin n) (Fin n) 𝕜) (i : ℕ) :
    |singVal A i - singVal B i| ≤ ‖A - B‖ := by
  rw [singVal_def, singVal_def]
  refine ((Matrix.toEuclideanLin A).abs_singularValues_sub_singularValues_le
    (Matrix.toEuclideanLin B) i).trans_eq ?_
  rw [← map_sub, Matrix.l2_opNorm_def]
  rfl

/-- Eckart–Young spectral error identity: `‖A - A.truncatedSVD p‖ = singVal A p`. -/
theorem l2_opNorm_sub_truncatedSVD_eq_singVal (A : Matrix (Fin n) (Fin n) 𝕜) (p : ℕ) :
    ‖A - A.truncatedSVD p‖ = singVal A p :=
  Matrix.l2_opNorm_sub_truncatedSVD A p

private lemma adjoint_comp_self_orderedEigenbasis {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) {u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))}
    (hu : IsOrderedEigenbasis hA u) (k : Fin n) :
    (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) (u k) =
      ((eigval hA k ^ 2 : ℝ) : 𝕜) • u k := by
  have hadj : LinearMap.adjoint A.toEuclideanLin = A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]
  rw [LinearMap.comp_apply, hadj, hu k, map_smul, hu k, smul_smul, sq, RCLike.ofReal_mul]

/-- For a positive-semidefinite matrix, singular values coincide with ordered eigenvalues on
`0 ≤ i < n`. -/
theorem singVal_eq_eigval_of_posSemidef {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef)
    {i : ℕ} (hi : i < n) : singVal A i = eigval hA.isHermitian ⟨i, hi⟩ := by
  let u := orderedEigenbasis hA.isHermitian
  have hμ : Antitone (fun k : Fin n ↦ eigval hA.isHermitian k ^ 2) := fun a b hab ↦
    pow_le_pow_left₀ (eigval_nonneg_of_posSemidef hA b) (eigval_antitone hA.isHermitian hab) 2
  have he := adjoint_comp_self_orderedEigenbasis hA.isHermitian
    (isOrderedEigenbasis_orderedEigenbasis hA.isHermitian)
  have hsq := A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    u hμ he ⟨i, hi⟩
  exact (sq_eq_sq₀ (singVal_nonneg A i) (eigval_nonneg_of_posSemidef hA ⟨i, hi⟩)).mp hsq

/-- For any Hermitian matrix, its singular values are a permutation of the absolute values of its
ordered eigenvalues. -/
theorem exists_perm_singVal_eq_abs_eigval {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, singVal A i.val = |eigval hA (σ i)| := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun k : Fin n ↦ -|eigval hA k|)
  refine ⟨σ, fun i ↦ ?_⟩
  let u := (orderedEigenbasis hA).reindex σ.symm
  have hmono := Tuple.monotone_sort (fun k : Fin n ↦ -|eigval hA k|)
  have hanti : Antitone (fun k : Fin n ↦ |eigval hA (σ k)|) := fun a b hab ↦
    neg_le_neg_iff.mp (hmono hab)
  have hμ : Antitone (fun k : Fin n ↦ |eigval hA (σ k)| ^ 2) := fun a b hab ↦
    pow_le_pow_left₀ (abs_nonneg _) (hanti hab) 2
  have he : ∀ k : Fin n, (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) (u k) =
      ((|eigval hA (σ k)| ^ 2 : ℝ) : 𝕜) • u k := fun k ↦ by
    simpa [u, sq_abs] using adjoint_comp_self_orderedEigenbasis hA
      (isOrderedEigenbasis_orderedEigenbasis hA) (σ k)
  have hsq := A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis u hμ he i
  exact (sq_eq_sq₀ (singVal_nonneg A i.val) (abs_nonneg _)).mp hsq

end EigenvaluesAndSingularValues

section OuterProductsAndTruncatedSVD

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Rank-one outer-product matrix `u vᴴ` associated to Euclidean vectors `u` and `v`. -/
noncomputable def outerMatrix (u v : EuclideanSpace 𝕜 (Fin n)) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ u.ofLp i * star (v.ofLp j)

/-- Definitional formula for `outerMatrix`. -/
theorem outerMatrix_def (u v : EuclideanSpace 𝕜 (Fin n)) :
    outerMatrix u v = Matrix.of fun i j ↦ u.ofLp i * star (v.ofLp j) := by rfl

/-- Entrywise evaluation of `outerMatrix`. -/
@[simp]
theorem outerMatrix_apply (u v : EuclideanSpace 𝕜 (Fin n)) (i j : Fin n) :
    outerMatrix u v i j = u.ofLp i * star (v.ofLp j) := by rfl

/-- Conjugate transpose of `outerMatrix u v` swaps `u` and `v`. -/
@[simp]
theorem conjTranspose_outerMatrix (u v : EuclideanSpace 𝕜 (Fin n)) :
    (outerMatrix u v)ᴴ = outerMatrix v u := by
  ext i j
  simp [Matrix.conjTranspose_apply, mul_comm]

/-- Action of `outerMatrix u v` on `EuclideanSpace 𝕜 (Fin n)`: `(u vᴴ) x = ⟪v, x⟫ • u`. -/
theorem toEuclideanLin_outerMatrix (u v x : EuclideanSpace 𝕜 (Fin n)) :
    (outerMatrix u v).toEuclideanLin x = ⟪v, x⟫_𝕜 • u := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, outerMatrix_apply, Pi.star_apply]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Spectral operator norm of a rank-one outer-product matrix: `‖u vᴴ‖ = ‖u‖ * ‖v‖`. -/
theorem l2_opNorm_outerMatrix (u v : EuclideanSpace 𝕜 (Fin n)) :
    ‖outerMatrix u v‖ = ‖u‖ * ‖v‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg u) (norm_nonneg v))
      fun x ↦ ?_
    rw [Matrix.toEuclideanCLM_apply, toEuclideanLin_outerMatrix, norm_smul]
    calc ‖⟪v, x⟫_𝕜‖ * ‖u‖
        ≤ (‖v‖ * ‖x‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm v x) (norm_nonneg u)
      _ = ‖u‖ * ‖v‖ * ‖x‖ := by ring
  · by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hle := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) (outerMatrix u v)).le_opNorm v
      rw [Matrix.toEuclideanCLM_apply, toEuclideanLin_outerMatrix, norm_smul,
        inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at hle
      exact le_of_mul_le_mul_right (by linarith) hvpos

/-- Product of two rank-one outer matrices: `(u₁ v₁ᴴ) (u₂ v₂ᴴ) = ⟪v₁, u₂⟫ • (u₁ v₂ᴴ)`. -/
theorem outerMatrix_mul_outerMatrix (u₁ v₁ u₂ v₂ : EuclideanSpace 𝕜 (Fin n)) :
    outerMatrix u₁ v₁ * outerMatrix u₂ v₂ = ⟪v₁, u₂⟫_𝕜 • outerMatrix u₁ v₂ := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, outerMatrix_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [outerMatrix_apply, Pi.star_apply]
  ring

/-- Resolution of the identity along any orthonormal basis of `EuclideanSpace 𝕜 (Fin n)`. -/
theorem one_eq_sum_outerMatrix (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) :
    (1 : Matrix (Fin n) (Fin n) 𝕜) = ∑ i : Fin n, outerMatrix (u i) (u i) := by
  refine Matrix.toEuclideanLin.injective ?_
  ext x : 1
  simp only [map_sum, LinearMap.sum_apply, toEuclideanLin_outerMatrix, u.sum_repr',
    Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Spectral decomposition of a Hermitian matrix along any ordered orthonormal eigenbasis. -/
theorem spectral_decomp_of_isOrderedEigenbasis {A : Matrix (Fin n) (Fin n) 𝕜}
    {hA : A.IsHermitian} {u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))}
    (hu : IsOrderedEigenbasis hA u) :
    A = ∑ i : Fin n, (eigval hA i : 𝕜) • outerMatrix (u i) (u i) := by
  refine Matrix.toEuclideanLin.injective ?_
  ext x : 1
  conv_lhs => rw [← u.sum_repr' x]
  rw [map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, hu i, map_smul, LinearMap.smul_apply, toEuclideanLin_outerMatrix, smul_comm]

/-- Partial spectral sum `∑_{i ∈ S} λ_i u_i u_iᴴ` over an index subset `S : Finset (Fin n)`. -/
noncomputable def spectralSubsum {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (S : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  ∑ i ∈ S, (eigval hA i : 𝕜) • outerMatrix (u i) (u i)

/-- Definitional formula for `spectralSubsum`. -/
theorem spectralSubsum_def {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (S : Finset (Fin n)) :
    spectralSubsum hA u S = ∑ i ∈ S, (eigval hA i : 𝕜) • outerMatrix (u i) (u i) := by rfl

/-- The spectral subsum over the empty index set is `0`. -/
@[simp]
theorem spectralSubsum_empty {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) :
    spectralSubsum hA u ∅ = 0 := by
  simp [spectralSubsum_def]

/-- Additivity of `spectralSubsum` across disjoint index sets. -/
theorem spectralSubsum_union_disjoint {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) {S₁ S₂ : Finset (Fin n)}
    (hdisj : Disjoint S₁ S₂) :
    spectralSubsum hA u (S₁ ∪ S₂) = spectralSubsum hA u S₁ + spectralSubsum hA u S₂ := by
  classical
  exact Finset.sum_union hdisj

private lemma map_top_indices_eq_of_gap {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    {S : Finset (Fin n)} {p : ℕ} (hp : S.card = p)
    (hsep : ∀ i ∈ S, ∀ j ∉ S, |eigval hA j| < |eigval hA i|)
    {σ : Equiv.Perm (Fin n)} (hσ : ∀ k : Fin n, singVal A k.val = |eigval hA (σ k)|) :
    (Finset.univ.filter fun k : Fin n ↦ k.val < p).map σ.toEmbedding = S := by
  classical
  let F₀ : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k.val < p
  let T : Finset (Fin n) := F₀.map σ.toEmbedding
  have hp_le : p ≤ n := hp ▸ (S.card_le_univ.trans_eq (Fintype.card_fin n))
  have hTcard : T.card = S.card := by
    rw [Finset.card_map, Fin.card_filter_val_lt, min_eq_right hp_le, hp]
  have hsub : T ⊆ S := fun j hjT ↦ by
    by_contra hjS
    have hnotSub : ¬ S ⊆ T := fun hST ↦ hjS (Finset.eq_of_subset_of_card_le hST hTcard.le ▸ hjT)
    obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.mp hnotSub
    obtain ⟨k₁, hk₁F, rfl⟩ := Finset.mem_map.mp hjT
    have hk₁ : k₁.val < p := (Finset.mem_filter.mp hk₁F).2
    have hk₂F : σ.symm i ∉ F₀ := fun hmem ↦
      hiT (Finset.mem_map.mpr ⟨σ.symm i, hmem, by simp⟩)
    have hk₂ : p ≤ (σ.symm i).val := not_lt.mp fun hlt ↦ hk₂F (Finset.mem_filter.mpr ⟨by simp, hlt⟩)
    have hle_idx : k₁ ≤ σ.symm i := Fin.le_def.mpr (hk₁.le.trans hk₂)
    have hle_sv : |eigval hA i| ≤ |eigval hA (σ k₁)| := by
      calc |eigval hA i| = |eigval hA (σ (σ.symm i))| := by simp
        _ = singVal A (σ.symm i).val := (hσ _).symm
        _ ≤ singVal A k₁.val := singVal_antitone A hle_idx
        _ = |eigval hA (σ k₁)| := hσ k₁
    exact (not_lt_of_ge hle_sv) (hsep i hiS (σ k₁) hjS)
  exact Finset.eq_of_subset_of_card_le hsub hTcard.ge

/-- Under strict separation between `S` (`S.card = p`, `1 ≤ p`) and `Sᶜ`, `singVal A (p - 1)` is
attained at some `i ∈ S` and lower-bounds `|eigval hA i|` on `S`. -/
theorem exists_singVal_pred_eq_of_gap {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    {S : Finset (Fin n)} {p : ℕ} (hp : S.card = p) (hp1 : 1 ≤ p)
    (hsep : ∀ i ∈ S, ∀ j ∉ S, |eigval hA j| < |eigval hA i|) :
    (∃ i ∈ S, singVal A (p - 1) = |eigval hA i|) ∧
      ∀ i ∈ S, singVal A (p - 1) ≤ |eigval hA i| := by
  obtain ⟨σ, hσ⟩ := exists_perm_singVal_eq_abs_eigval hA
  have hT := map_top_indices_eq_of_gap hA hp hsep hσ
  have hp_le : p ≤ n := hp ▸ (S.card_le_univ.trans_eq (Fintype.card_fin n))
  let k₀ : Fin n := ⟨p - 1, by omega⟩
  refine ⟨⟨σ k₀, ?_, hσ k₀⟩, fun i hiS ↦ ?_⟩
  · rw [← hT]
    exact Finset.mem_map.mpr ⟨k₀, Finset.mem_filter.mpr ⟨by simp, by simp [k₀]; omega⟩, rfl⟩
  · rw [← hT] at hiS
    obtain ⟨k, hkF, rfl⟩ := Finset.mem_map.mp hiS
    have hk : k.val ≤ p - 1 := by have := (Finset.mem_filter.mp hkF).2; omega
    calc singVal A (p - 1) ≤ singVal A k.val := singVal_antitone A hk
      _ = |eigval hA (σ k)| := hσ k

/-- Under strict separation between `S` (`S.card = p`, `p < n`) and `Sᶜ`, `singVal A p` is attained
at some `j ∉ S` and upper-bounds `|eigval hA j|` outside `S`. -/
theorem exists_singVal_eq_of_gap {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    {S : Finset (Fin n)} {p : ℕ} (hp : S.card = p) (hpn : p < n)
    (hsep : ∀ i ∈ S, ∀ j ∉ S, |eigval hA j| < |eigval hA i|) :
    (∃ j ∉ S, singVal A p = |eigval hA j|) ∧
      ∀ j ∉ S, |eigval hA j| ≤ singVal A p := by
  obtain ⟨σ, hσ⟩ := exists_perm_singVal_eq_abs_eigval hA
  have hT := map_top_indices_eq_of_gap hA hp hsep hσ
  let k₀ : Fin n := ⟨p, hpn⟩
  refine ⟨⟨σ k₀, ?_, hσ k₀⟩, fun j hjS ↦ ?_⟩
  · rw [← hT]
    intro hmem
    obtain ⟨k, hkF, hk_eq⟩ := Finset.mem_map.mp hmem
    have hkk₀ : k = k₀ := σ.injective hk_eq
    have hklt : k.val < p := (Finset.mem_filter.mp hkF).2
    rw [hkk₀] at hklt
    exact lt_irrefl p hklt
  · rw [← hT] at hjS
    have hk : p ≤ (σ.symm j).val := not_lt.mp fun hlt ↦ hjS (Finset.mem_map.mpr
      ⟨σ.symm j, Finset.mem_filter.mpr ⟨by simp, hlt⟩, by simp⟩)
    calc |eigval hA j| = |eigval hA (σ (σ.symm j))| := by simp
      _ = singVal A (σ.symm j).val := (hσ _).symm
      _ ≤ singVal A p := singVal_antitone A hk

/-- **Truncated SVD spectral-subsum bridge.** If `u` is an ordered orthonormal eigenbasis of a
Hermitian matrix `A` and `S` (`S.card = p`) is strictly separated in absolute eigenvalue from `Sᶜ`,
then `A.truncatedSVD p = spectralSubsum hA u S`. -/
theorem truncatedSVD_eq_spectralSubsum_of_gap {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    {u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))} (hu : IsOrderedEigenbasis hA u)
    {S : Finset (Fin n)} {p : ℕ} (hp : S.card = p)
    (hsep : ∀ i ∈ S, ∀ j ∉ S, |eigval hA j| < |eigval hA i|) :
    A.truncatedSVD p = spectralSubsum hA u S := by
  classical
  let L := A.toEuclideanLin
  let v := L.rightSingularBasis
  let V := v.spanIndices {m | (m : ℕ) < p}
  let W := u.spanIndices (S : Set (Fin n))
  have hp_le : p ≤ n := hp ▸ (S.card_le_univ.trans_eq (Fintype.card_fin n))
  obtain ⟨σ, hσ⟩ := exists_perm_singVal_eq_abs_eigval hA
  have hT := map_top_indices_eq_of_gap hA hp hsep hσ
  have hVW_le : V ≤ W := by
    change v.spanIndices _ ≤ W
    rw [OrthonormalBasis.spanIndices_eq_span, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    rw [SetLike.mem_coe, u.mem_spanIndices_iff]
    intro j hjS
    have hm_lt : (m : ℕ) < p := hm
    let m' : Fin n := ⟨m.val, hm_lt.trans_le hp_le⟩
    have hm'S : σ m' ∈ S := by
      rw [← hT]
      exact Finset.mem_map.mpr ⟨m', Finset.mem_filter.mpr ⟨by simp, hm_lt⟩, rfl⟩
    have hgt : |eigval hA j| < L.singularValues m.val := by
      calc |eigval hA j| < |eigval hA (σ m')| := hsep (σ m') hm'S j hjS
        _ = singVal A m'.val := (hσ m').symm
        _ = L.singularValues m.val := rfl
    have hsq_ne : L.singularValues m.val ^ 2 ≠ eigval hA j ^ 2 := by
      rw [← sq_abs (eigval hA j)]
      exact ne_of_gt (pow_lt_pow_left₀ hgt (abs_nonneg _) two_ne_zero)
    have hrhs : ⟪u j, (LinearMap.adjoint L ∘ₗ L) (v m)⟫_𝕜 =
        ((L.singularValues m.val ^ 2 : ℝ) : 𝕜) * ⟪u j, v m⟫_𝕜 := by
      rw [L.adjoint_comp_self_rightSingularBasis m, inner_smul_right]
    have hlhs : ⟪u j, (LinearMap.adjoint L ∘ₗ L) (v m)⟫_𝕜 =
        ((eigval hA j ^ 2 : ℝ) : 𝕜) * ⟪u j, v m⟫_𝕜 := by
      rw [← LinearMap.adjoint_inner_left, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint,
        adjoint_comp_self_orderedEigenbasis hA hu j, inner_smul_left, starRingEnd_apply,
        RCLike.star_def, RCLike.conj_ofReal]
    have hzero : (((L.singularValues m.val ^ 2 - eigval hA j ^ 2 : ℝ) : 𝕜)) * ⟪u j, v m⟫_𝕜 = 0 := by
      rw [RCLike.ofReal_sub, sub_mul, ← hrhs, ← hlhs, sub_self]
    have hcoeff_ne : (((L.singularValues m.val ^ 2 - eigval hA j ^ 2 : ℝ) : 𝕜)) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr hsq_ne
    simpa [u.repr_apply_apply] using (mul_eq_zero.mp hzero).resolve_left hcoeff_ne
  have hfinrank : Module.finrank 𝕜 V = Module.finrank 𝕜 W := by
    rw [v.finrank_spanIndices_set, u.finrank_spanIndices S, hp, ← Finset.coe_filter_univ,
      Set.ncard_coe_finset, Fin.card_filter_val_lt, finrank_euclideanSpace, Fintype.card_fin,
      min_eq_right hp_le]
  have hVW : V = W := Submodule.eq_of_le_of_finrank_eq hVW_le hfinrank
  refine Matrix.toEuclideanLin.injective ?_
  have htr : (A.truncatedSVD p).toEuclideanLin = L ∘ₗ (V.starProjection : _ →ₗ[𝕜] _) := by
    rw [Matrix.truncatedSVD_def]
    exact Matrix.toEuclideanLin.apply_symm_apply _
  rw [htr, hVW]
  ext x : 1
  have hx_split : x = (∑ i ∈ S, ⟪u i, x⟫_𝕜 • u i) + ∑ i ∈ Sᶜ, ⟪u i, x⟫_𝕜 • u i := by
    rw [Finset.sum_add_sum_compl, u.sum_repr']
  have hmemW : (∑ i ∈ S, ⟪u i, x⟫_𝕜 • u i) ∈ W :=
    Submodule.sum_mem W fun i hi ↦ Submodule.smul_mem W _ (u.mem_spanIndices_of_mem hi)
  have hmemW_orth : (∑ i ∈ Sᶜ, ⟪u i, x⟫_𝕜 • u i) ∈ Wᗮ := by
    rw [u.orthogonal_spanIndices]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (u.mem_spanIndices_of_mem ?_)
    simpa using hi
  have hproj : W.starProjection x = ∑ i ∈ S, ⟪u i, x⟫_𝕜 • u i := by
    conv_lhs => rw [hx_split]
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmemW,
      (Submodule.starProjection_apply_eq_zero_iff W).mpr hmemW_orth, add_zero]
  rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hproj, map_sum, spectralSubsum_def,
    map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, hu i, map_smul, LinearMap.smul_apply, toEuclideanLin_outerMatrix, smul_comm]

end OuterProductsAndTruncatedSVD

section ComplexificationAndSpectralTrunc

/-- Canonical isometric ring homomorphism `x ↦ re x + im x * I` from `𝕜` (`[RCLike 𝕜]`) to `ℂ`. -/
def toComplexHom (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →+* ℂ where
  toFun x := (RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I
  map_one' := by simp
  map_mul' x y := by apply Complex.ext <;> simp [RCLike.mul_re, RCLike.mul_im]
  map_zero' := by simp
  map_add' x y := by simp only [map_add, Complex.ofReal_add]; ring

@[simp]
theorem toComplexHom_complex (z : ℂ) : toComplexHom ℂ z = z := by
  apply Complex.ext <;> simp [toComplexHom]

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

theorem toComplexHom_apply (x : 𝕜) :
    toComplexHom 𝕜 x = (RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I := by rfl

@[simp]
theorem toComplexHom_ofReal (r : ℝ) : toComplexHom 𝕜 (r : 𝕜) = (r : ℂ) := by
  simp [toComplexHom_apply]

theorem toComplexHom_star (x : 𝕜) : toComplexHom 𝕜 (star x) = star (toComplexHom 𝕜 x) := by
  apply Complex.ext <;> simp [toComplexHom_apply, RCLike.star_def]

@[simp]
theorem toComplexHom_starRingEnd (x : 𝕜) :
    toComplexHom 𝕜 (starRingEnd 𝕜 x) = starRingEnd ℂ (toComplexHom 𝕜 x) :=
  toComplexHom_star x

@[simp]
theorem toComplexHom_real_smul (r : ℝ) (x : 𝕜) :
    toComplexHom 𝕜 (r • x) = r • toComplexHom 𝕜 x := by
  apply Complex.ext <;> simp [toComplexHom_apply, RCLike.smul_re, RCLike.smul_im]

@[simp]
theorem norm_toComplexHom (x : 𝕜) : ‖toComplexHom 𝕜 x‖ = ‖x‖ :=
  RCLike.norm_to_complex x

/-- Entrywise complexification of a Euclidean vector in `EuclideanSpace 𝕜 (Fin n)`. -/
noncomputable def toComplexVec (v : EuclideanSpace 𝕜 (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i ↦ toComplexHom 𝕜 (v.ofLp i)

theorem toComplexVec_def (v : EuclideanSpace 𝕜 (Fin n)) :
    toComplexVec v = WithLp.toLp 2 fun i ↦ toComplexHom 𝕜 (v.ofLp i) := by rfl

@[simp]
theorem toComplexVec_ofLp_apply (v : EuclideanSpace 𝕜 (Fin n)) (i : Fin n) :
    (toComplexVec v).ofLp i = toComplexHom 𝕜 (v.ofLp i) := by rfl

@[simp]
theorem inner_toComplexVec (u v : EuclideanSpace 𝕜 (Fin n)) :
    ⟪toComplexVec u, toComplexVec v⟫_ℂ = toComplexHom 𝕜 ⟪u, v⟫_𝕜 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    toComplexVec_ofLp_apply, map_sum, map_mul, toComplexHom_star]

@[simp]
theorem norm_toComplexVec (v : EuclideanSpace 𝕜 (Fin n)) : ‖toComplexVec v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, toComplexVec_ofLp_apply, norm_toComplexHom]

/-- Orthonormal basis of `EuclideanSpace ℂ (Fin n)` induced by `u` under `toComplexVec`. -/
noncomputable def toComplexBasis (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) :
    OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) := by
  have hon : Orthonormal ℂ (fun i : Fin n ↦ toComplexVec (u i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_toComplexVec, orthonormal_iff_ite.mp u.orthonormal i j]
    split_ifs <;> simp
  refine OrthonormalBasis.mk hon ?_
  by_cases hn : Nonempty (Fin n)
  · have : Nonempty (Fin n) := hn
    have hcard : Fintype.card (Fin n) = Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
      simp [finrank_euclideanSpace]
    have hb := (basisOfLinearIndependentOfCardEqFinrank hon.linearIndependent hcard).span_eq
    rw [coe_basisOfLinearIndependentOfCardEqFinrank] at hb
    rw [hb]
  · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    intro x _
    rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem _

@[simp]
theorem toComplexBasis_apply (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)))
    (i : Fin n) : toComplexBasis u i = toComplexVec (u i) := by
  simp [toComplexBasis]

/-- Entrywise complexification of a rectangular matrix `A : Matrix (Fin m) (Fin n) 𝕜`. -/
def toComplexMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) ℂ :=
  A.map (toComplexHom 𝕜)

theorem toComplexMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    toComplexMatrix A = A.map (toComplexHom 𝕜) := by rfl

@[simp]
theorem toComplexMatrix_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin m) (j : Fin n) :
    toComplexMatrix A i j = toComplexHom 𝕜 (A i j) := by rfl

@[simp]
theorem toComplexMatrix_complex {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    toComplexMatrix A = A := by ext i j; simp

@[simp]
theorem toComplexMatrix_zero {m n : ℕ} :
    toComplexMatrix (0 : Matrix (Fin m) (Fin n) 𝕜) = 0 := by ext i j; simp

@[simp]
theorem toComplexMatrix_one :
    toComplexMatrix (1 : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

@[simp]
theorem toComplexMatrix_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) 𝕜) :
    toComplexMatrix (A + B) = toComplexMatrix A + toComplexMatrix B := by ext i j; simp

@[simp]
theorem toComplexMatrix_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) 𝕜) :
    toComplexMatrix (A - B) = toComplexMatrix A - toComplexMatrix B := by ext i j; simp

@[simp]
theorem toComplexMatrix_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    toComplexMatrix (-A) = -toComplexMatrix A := by ext i j; simp

@[simp]
theorem toComplexMatrix_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) 𝕜)
    (B : Matrix (Fin m) (Fin n) 𝕜) :
    toComplexMatrix (A * B) = toComplexMatrix A * toComplexMatrix B := by
  ext i j; simp [Matrix.mul_apply]

@[simp]
theorem toComplexMatrix_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    toComplexMatrix Aᴴ = (toComplexMatrix A)ᴴ := by
  ext i j; simp [Matrix.conjTranspose_apply]

theorem toComplexMatrix_smul {m n : ℕ} (c : 𝕜) (A : Matrix (Fin m) (Fin n) 𝕜) :
    toComplexMatrix (c • A) = toComplexHom 𝕜 c • toComplexMatrix A := by ext i j; simp

@[simp]
theorem toComplexMatrix_real_smul {m n : ℕ} (r : ℝ) (A : Matrix (Fin m) (Fin n) 𝕜) :
    toComplexMatrix (r • A) = r • toComplexMatrix A := by ext i j; simp

theorem toComplexMatrix_smul_ofReal {m n : ℕ} (r : ℝ) (A : Matrix (Fin m) (Fin n) 𝕜) :
    toComplexMatrix ((r : 𝕜) • A) = (r : ℂ) • toComplexMatrix A := by ext i j; simp [smul_eq_mul]

@[simp]
theorem toComplexMatrix_sum {ι : Type*} {m n : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin m) (Fin n) 𝕜) :
    toComplexMatrix (∑ k ∈ s, f k) = ∑ k ∈ s, toComplexMatrix (f k) := by
  ext i j; simp [Matrix.sum_apply]

@[simp]
theorem toComplexMatrix_outerMatrix (u v : EuclideanSpace 𝕜 (Fin n)) :
    toComplexMatrix (outerMatrix u v) = outerMatrix (toComplexVec u) (toComplexVec v) := by
  ext i j; simp

/-- Equivariance of `toEuclideanLin` with respect to `toComplexMatrix` and `toComplexVec`. -/
theorem toEuclideanLin_toComplexMatrix_toComplexVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜)
    (v : EuclideanSpace 𝕜 (Fin n)) :
    (toComplexMatrix A).toEuclideanLin (toComplexVec v) = toComplexVec (A.toEuclideanLin v) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- `toComplexMatrix` preserves Hermiticity. -/
theorem isHermitian_toComplexMatrix {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    (toComplexMatrix A).IsHermitian := by
  rw [Matrix.IsHermitian, ← toComplexMatrix_conjTranspose, hA.eq]

theorem eigval_toComplexMatrix {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (i : Fin n) :
    eigval (isHermitian_toComplexMatrix hA) i = eigval hA i := by
  let u := toComplexBasis (orderedEigenbasis hA)
  have hu : ∀ k : Fin n, (toComplexMatrix A).toEuclideanLin (u k) =
      (eigval hA k : ℂ) • u k := fun k ↦ by
    have hk := isOrderedEigenbasis_orderedEigenbasis hA k
    rw [toComplexBasis_apply, toEuclideanLin_toComplexMatrix_toComplexVec, hk]
    ext j
    simp
  exact eigval_eq_of_eigenbasis (isHermitian_toComplexMatrix hA) u (eigval_antitone hA) hu i

theorem eigengap_toComplexMatrix {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) :
    eigengap (isHermitian_toComplexMatrix hA) k hk1 hkn = eigengap hA k hk1 hkn := by
  simp [eigengap_def, eigval_toComplexMatrix hA]

/-- `toComplexBasis` maps any ordered eigenbasis of `A` to an ordered eigenbasis of
`toComplexMatrix A`. -/
theorem isOrderedEigenbasis_toComplexMatrix {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    {u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))} (hu : IsOrderedEigenbasis hA u) :
    IsOrderedEigenbasis (isHermitian_toComplexMatrix hA) (toComplexBasis u) := fun i ↦ by
  rw [eigval_toComplexMatrix hA, toComplexBasis_apply, toEuclideanLin_toComplexMatrix_toComplexVec,
    hu i]
  ext j
  simp

/-- `toComplexMatrix` preserves positive semidefiniteness. -/
theorem posSemidef_toComplexMatrix {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) :
    (toComplexMatrix A).PosSemidef := by
  rw [(isHermitian_toComplexMatrix hA.isHermitian).posSemidef_iff_eigenvalues_nonneg]
  intro i
  let k := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm i
  change 0 ≤ (isHermitian_toComplexMatrix hA.isHermitian).eigenvalues₀ k
  have hk := eigval_toComplexMatrix hA.isHermitian (Fin.cast (Fintype.card_fin n) k)
  rw [eigval_def, eigval_def] at hk
  have hcast : Fin.cast (Fintype.card_fin n).symm (Fin.cast (Fintype.card_fin n) k) = k := by
    ext; rfl
  rw [hcast] at hk
  rw [hk]
  exact hA.eigenvalues₀_nonneg k

/-- `toComplexMatrix` is an isometry for the Euclidean `ℓ²` operator norm. -/
@[simp]
theorem l2_opNorm_toComplexMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    ‖toComplexMatrix A‖ = ‖A‖ := by
  by_cases hn : 0 < n
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self,
      Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self]
    have hmul : (toComplexMatrix A)ᴴ * toComplexMatrix A = toComplexMatrix (Aᴴ * A) := by
      rw [← toComplexMatrix_conjTranspose, ← toComplexMatrix_mul]
    have heq := eigval_toComplexMatrix (Matrix.isHermitian_conjTranspose_mul_self A) ⟨0, hn⟩
    have hcongr := eigval_congr hmul
      (Matrix.isHermitian_conjTranspose_mul_self (toComplexMatrix A))
      (isHermitian_toComplexMatrix (Matrix.isHermitian_conjTranspose_mul_self A)) ⟨0, hn⟩
    simpa [eigval_def] using hcongr.trans heq
  · have : IsEmpty (Fin n) := ⟨fun i ↦ hn (Nat.zero_le i.val |>.trans_lt i.isLt)⟩
    rw [Subsingleton.elim (toComplexMatrix A) 0, Subsingleton.elim A 0, norm_zero, norm_zero]

@[simp]
theorem singVal_toComplexMatrix (A : Matrix (Fin n) (Fin n) 𝕜) (i : ℕ) :
    singVal (toComplexMatrix A) i = singVal A i := by
  by_cases hi : i < n
  · refine (sq_eq_sq₀ (singVal_nonneg _ _) (singVal_nonneg _ _)).mp ?_
    let hG := Matrix.isHermitian_conjTranspose_mul_self A
    let u := orderedEigenbasis hG
    have hu : IsOrderedEigenbasis hG u := isOrderedEigenbasis_orderedEigenbasis hG
    have hanti := eigval_antitone hG
    have he₁ : ∀ k : Fin n,
        (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) (u k) =
          (eigval hG k : 𝕜) • u k := fun k ↦ by
      rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
      exact hu k
    have he₂ : ∀ k : Fin n,
        (LinearMap.adjoint (toComplexMatrix A).toEuclideanLin ∘ₗ
          (toComplexMatrix A).toEuclideanLin) (toComplexBasis u k) =
          (eigval hG k : ℂ) • toComplexBasis u k := fun k ↦ by
      rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        ← toComplexMatrix_conjTranspose, ← toComplexMatrix_mul]
      have huC := isOrderedEigenbasis_toComplexMatrix hG hu k
      rw [eigval_toComplexMatrix hG] at huC
      exact huC
    rw [singVal_def, singVal_def,
      (toComplexMatrix A).toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
        (toComplexBasis u) hanti he₂ ⟨i, hi⟩,
      A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis u hanti he₁ ⟨i, hi⟩]
  · rw [singVal_of_ge _ (not_lt.mp hi), singVal_of_ge _ (not_lt.mp hi)]

theorem toComplexMatrix_spectralSubsum {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (S : Finset (Fin n)) :
    toComplexMatrix (spectralSubsum hA u S) =
      spectralSubsum (isHermitian_toComplexMatrix hA) (toComplexBasis u) S := by
  simp [spectralSubsum_def, eigval_toComplexMatrix hA]

/-- Rank-`p` truncated spectral functional `f_p(A) = ∑_{i < p} f(λ_i) u_i u_iᴴ` over `ℂ`. -/
noncomputable def spectralTrunc {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (f : ℂ → ℂ) (p : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < p),
    f (eigval hA i) •
      toComplexMatrix (outerMatrix (orderedEigenbasis hA i) (orderedEigenbasis hA i))

/-- Definitional formula for `spectralTrunc`. -/
theorem spectralTrunc_def {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (f : ℂ → ℂ) (p : ℕ) :
    spectralTrunc hA f p =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < p),
        f (eigval hA i) •
          toComplexMatrix
            (outerMatrix (orderedEigenbasis hA i) (orderedEigenbasis hA i)) := by rfl

@[simp]
theorem spectralTrunc_zero {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (f : ℂ → ℂ) :
    spectralTrunc hA f 0 = 0 := by
  simp [spectralTrunc_def]

/-- Basis-independence of `spectralTrunc` across any ordered orthonormal eigenbasis `u` whenever
`p = 0`, `n ≤ p`, or `0 < eigengap hA p hp1 hpn`. -/
theorem spectralTrunc_eq_of_isOrderedEigenbasis {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (f : ℂ → ℂ) (p : ℕ)
    {u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))} (hu : IsOrderedEigenbasis hA u)
    (hgap : p = 0 ∨ n ≤ p ∨ ∃ (hp1 : 1 ≤ p) (hpn : p < n), 0 < eigengap hA p hp1 hpn) :
    spectralTrunc hA f p =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < p),
        f (eigval hA i) • toComplexMatrix (outerMatrix (u i) (u i)) := by
  let B := toComplexMatrix A
  let hB := isHermitian_toComplexMatrix hA
  let v₁ := toComplexBasis (orderedEigenbasis hA)
  let v₂ := toComplexBasis u
  have hv₁ : IsOrderedEigenbasis hB v₁ :=
    isOrderedEigenbasis_toComplexMatrix hA (isOrderedEigenbasis_orderedEigenbasis hA)
  have hv₂ : IsOrderedEigenbasis hB v₂ := isOrderedEigenbasis_toComplexMatrix hA hu
  have horth : ∀ i j : Fin n, eigval hA i ≠ eigval hA j → ⟪v₁ i, v₂ j⟫_ℂ = 0 := fun i j hne ↦ by
    have hsymm : B.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
    have h1 := hsymm (v₁ i) (v₂ j)
    rw [hv₁ i, hv₂ j, eigval_toComplexMatrix hA, eigval_toComplexMatrix hA, inner_smul_left,
      inner_smul_right, starRingEnd_apply, RCLike.star_def, RCLike.conj_ofReal] at h1
    have hsub : ((eigval hA i - eigval hA j : ℝ) : ℂ) * ⟪v₁ i, v₂ j⟫_ℂ = 0 := by
      rw [← RCLike.ofReal_eq_complex_ofReal, RCLike.ofReal_sub, sub_mul, h1, sub_self]
    have hne' : ((eigval hA i - eigval hA j : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr hne
    exact (mul_eq_zero.mp hsub).resolve_left hne'
  have hcut : ∀ i j : Fin n, i.val < p → ¬ j.val < p → eigval hA i ≠ eigval hA j := by
    intro i j hi hj
    rcases hgap with rfl | hnp | ⟨hp1, hpn, hpos⟩
    · exact (Nat.not_lt_zero _ hi).elim
    · exact (hj (j.isLt.trans_le hnp)).elim
    · have hi' : eigval hA ⟨p - 1, by omega⟩ ≤ eigval hA i :=
        eigval_antitone hA (Fin.le_def.mpr (by dsimp; omega))
      have hj' : eigval hA j ≤ eigval hA ⟨p, hpn⟩ :=
        eigval_antitone hA (Fin.le_def.mpr (by dsimp; omega))
      rw [eigengap_def] at hpos
      linarith
  refine Matrix.toEuclideanLin.injective ?_
  refine v₂.toBasis.ext fun j ↦ ?_
  rw [OrthonormalBasis.coe_toBasis]
  have hrhs : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < p),
      f (eigval hA i) • toComplexMatrix (outerMatrix (u i) (u i))).toEuclideanLin (v₂ j) =
      if j.val < p then f (eigval hA j) • v₂ j else 0 := by
    simp only [toComplexMatrix_outerMatrix, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, toEuclideanLin_outerMatrix]
    have hterm : ∀ i : Fin n,
        f (eigval hA i) • ⟪toComplexVec (u i), v₂ j⟫_ℂ • toComplexVec (u i) =
          if i = j then f (eigval hA j) • v₂ j else 0 := fun i ↦ by
      have hi_eq : toComplexVec (u i) = v₂ i := (toComplexBasis_apply u i).symm
      rw [hi_eq, orthonormal_iff_ite.mp v₂.orthonormal i j]
      split_ifs with hij
      · subst hij; simp
      · simp
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' _ j]
    simp
  rw [hrhs, spectralTrunc_def]
  simp only [toComplexMatrix_outerMatrix, map_sum, LinearMap.sum_apply,
    map_smul, LinearMap.smul_apply, toEuclideanLin_outerMatrix]
  have hlhs_rw : ∀ i : Fin n,
      f (eigval hA i) • ⟪toComplexVec (orderedEigenbasis hA i), v₂ j⟫_ℂ •
        toComplexVec (orderedEigenbasis hA i) =
      f (eigval hA i) • ⟪v₁ i, v₂ j⟫_ℂ • v₁ i := fun i ↦ by
    have hi_eq : toComplexVec (orderedEigenbasis hA i) = v₁ i :=
      (toComplexBasis_apply (orderedEigenbasis hA) i).symm
    rw [hi_eq]
  simp_rw [hlhs_rw]
  split_ifs with hj
  · conv_rhs => rw [← v₁.sum_repr' (v₂ j), Finset.smul_sum]
    have hcompl : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < p),
        f (eigval hA j) • ⟪v₁ i, v₂ j⟫_ℂ • v₁ i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' : ¬ i.val < p := (Finset.mem_filter.mp hi).2
      rw [horth i j (hcut j i hj hi').symm, zero_smul, smul_zero]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < p),
      hcompl, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases heq : eigval hA i = eigval hA j
    · rw [heq]
    · rw [horth i j heq, zero_smul, smul_zero, smul_zero]
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [horth i j (hcut i j (Finset.mem_filter.mp hi).2 hj), zero_smul, smul_zero]

/-- For the identity function `z ↦ z` on a positive-semidefinite matrix with positive `p`-th
eigengap, `spectralTrunc` coincides with the complexified `truncatedSVD`. -/
theorem spectralTrunc_id_eq_toComplexMatrix_truncatedSVD {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) {p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    (hgap : 0 < eigengap hA.isHermitian p hp1 hpn) :
    spectralTrunc hA.isHermitian (fun z ↦ z) p = toComplexMatrix (A.truncatedSVD p) := by
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < p
  have hpS : S.card = p := by
    rw [Fin.card_filter_val_lt, min_eq_right hpn.le]
  have hsep : ∀ i ∈ S, ∀ j ∉ S, |eigval hA.isHermitian j| < |eigval hA.isHermitian i| := by
    intro i hi j hj
    have hi_lt : i.val < p := (Finset.mem_filter.mp hi).2
    have hj_ge : p ≤ j.val := not_lt.mp fun hlt ↦ hj (Finset.mem_filter.mpr ⟨by simp, hlt⟩)
    have h0j := eigval_nonneg_of_posSemidef hA j
    have hj_le : eigval hA.isHermitian j ≤ eigval hA.isHermitian ⟨p, hpn⟩ :=
      eigval_antitone hA.isHermitian (Fin.le_def.mpr hj_ge)
    have hi_ge : eigval hA.isHermitian ⟨p - 1, by omega⟩ ≤ eigval hA.isHermitian i :=
      eigval_antitone hA.isHermitian (Fin.le_def.mpr (by dsimp; omega))
    rw [eigengap_def] at hgap
    rw [abs_of_nonneg h0j, abs_of_nonneg (eigval_nonneg_of_posSemidef hA i)]
    linarith
  have hsvd := truncatedSVD_eq_spectralSubsum_of_gap hA.isHermitian
    (isOrderedEigenbasis_orderedEigenbasis hA.isHermitian) hpS hsep
  rw [hsvd, spectralSubsum_def, toComplexMatrix_sum, spectralTrunc_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toComplexMatrix_smul_ofReal]

end ComplexificationAndSpectralTrunc

section HalvingInteractionAndContours

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Halving distance `r ∈ [1, n]` for the top spectrum at index `p`: smallest positive integer `r`
such that `λ_r ≤ λ_{p-1} / 2` whenever `r < n`. -/
noncomputable def halvingDistPSD {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n) : ℕ :=
  sInf {r : ℕ | 1 ≤ r ∧ r ≤ n ∧
    ∀ hr : r < n, eigval hA ⟨r, hr⟩ ≤ eigval hA ⟨p - 1, by omega⟩ / 2}

theorem halvingDistPSD_def {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n) :
    halvingDistPSD hA p hp1 hpn =
      sInf {r : ℕ | 1 ≤ r ∧ r ≤ n ∧
        ∀ hr : r < n, eigval hA ⟨r, hr⟩ ≤ eigval hA ⟨p - 1, by omega⟩ / 2} := by rfl

private lemma halvingDistPSD_mem {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n) :
    1 ≤ halvingDistPSD hA p hp1 hpn ∧ halvingDistPSD hA p hp1 hpn ≤ n ∧
      ∀ hr : halvingDistPSD hA p hp1 hpn < n,
        eigval hA ⟨halvingDistPSD hA p hp1 hpn, hr⟩ ≤ eigval hA ⟨p - 1, by omega⟩ / 2 :=
  Nat.sInf_mem (s := {r : ℕ | 1 ≤ r ∧ r ≤ n ∧
    ∀ hr : r < n, eigval hA ⟨r, hr⟩ ≤ eigval hA ⟨p - 1, by omega⟩ / 2})
    ⟨n, by omega, le_rfl, fun hr ↦ (Nat.lt_irrefl n hr).elim⟩

theorem one_le_halvingDistPSD {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n) : 1 ≤ halvingDistPSD hA p hp1 hpn :=
  (halvingDistPSD_mem hA p hp1 hpn).1

theorem halvingDistPSD_le {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n) : halvingDistPSD hA p hp1 hpn ≤ n :=
  (halvingDistPSD_mem hA p hp1 hpn).2.1

theorem eigval_halvingDistPSD_le {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n) (hr : halvingDistPSD hA p hp1 hpn < n) :
    eigval hA ⟨halvingDistPSD hA p hp1 hpn, hr⟩ ≤ eigval hA ⟨p - 1, by omega⟩ / 2 :=
  (halvingDistPSD_mem hA p hp1 hpn).2.2 hr

theorem lt_eigval_of_lt_halvingDistPSD {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n) {m : ℕ} (hm1 : 1 ≤ m)
    (hmr : m < halvingDistPSD hA p hp1 hpn) (hmn : m < n) :
    eigval hA ⟨p - 1, by omega⟩ / 2 < eigval hA ⟨m, hmn⟩ := by
  by_contra hle
  push Not at hle
  exact not_le_of_gt hmr (Nat.sInf_le (s := {r : ℕ | 1 ≤ r ∧ r ≤ n ∧
    ∀ hr : r < n, eigval hA ⟨r, hr⟩ ≤ eigval hA ⟨p - 1, by omega⟩ / 2})
    ⟨hm1, hmn.le, fun _ ↦ hle⟩)

theorem le_halvingDistPSD_of_eigval_pos {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n) (hpos : 0 < eigval hA ⟨p - 1, by omega⟩) :
    p ≤ halvingDistPSD hA p hp1 hpn := by
  by_contra hlt
  push Not at hlt
  have hrn : halvingDistPSD hA p hp1 hpn < n := by omega
  have h1 := eigval_halvingDistPSD_le hA p hp1 hpn hrn
  have h2 : eigval hA ⟨p - 1, by omega⟩ ≤ eigval hA ⟨halvingDistPSD hA p hp1 hpn, hrn⟩ :=
    eigval_antitone hA (Fin.le_def.mpr (by dsimp; omega))
  linarith

theorem halvingDistPSD_toComplexMatrix {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n) :
    halvingDistPSD (isHermitian_toComplexMatrix hA) p hp1 hpn =
      halvingDistPSD hA p hp1 hpn := by
  simp only [halvingDistPSD_def, eigval_toComplexMatrix hA]

/-- Halving distance `r₂ ∈ [1, n]` for the negative tail at tail count `q`: smallest `r₂ ∈ [1, n]`
satisfying `|λ_{n-q}| / 2 ≤ λ_{n-r₂} - λ_{n-q}` when one exists, and `n` otherwise. -/
noncomputable def halvingDistNeg {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (q : ℕ) (hq1 : 1 ≤ q) (hqn : q ≤ n) : ℕ :=
  sInf {r₂ : ℕ | r₂ = n ∨ ∃ hr1 : 1 ≤ r₂, r₂ ≤ n ∧
    |eigval hA ⟨n - q, by omega⟩| / 2 ≤
      eigval hA ⟨n - r₂, Nat.sub_lt (by omega) hr1⟩ - eigval hA ⟨n - q, by omega⟩}

theorem halvingDistNeg_def {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (q : ℕ) (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    halvingDistNeg hA q hq1 hqn =
      sInf {r₂ : ℕ | r₂ = n ∨ ∃ hr1 : 1 ≤ r₂, r₂ ≤ n ∧
        |eigval hA ⟨n - q, by omega⟩| / 2 ≤
          eigval hA ⟨n - r₂, Nat.sub_lt (by omega) hr1⟩ - eigval hA ⟨n - q, by omega⟩} := by rfl

private lemma halvingDistNeg_mem {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (q : ℕ) (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    halvingDistNeg hA q hq1 hqn = n ∨
      ∃ hr1 : 1 ≤ halvingDistNeg hA q hq1 hqn, halvingDistNeg hA q hq1 hqn ≤ n ∧
        |eigval hA ⟨n - q, by omega⟩| / 2 ≤
          eigval hA ⟨n - halvingDistNeg hA q hq1 hqn, Nat.sub_lt (by omega) hr1⟩ -
            eigval hA ⟨n - q, by omega⟩ :=
  Nat.sInf_mem (s := {r₂ : ℕ | r₂ = n ∨ ∃ hr1 : 1 ≤ r₂, r₂ ≤ n ∧
    |eigval hA ⟨n - q, by omega⟩| / 2 ≤
      eigval hA ⟨n - r₂, Nat.sub_lt (by omega) hr1⟩ - eigval hA ⟨n - q, by omega⟩})
    ⟨n, Or.inl rfl⟩

theorem one_le_halvingDistNeg {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (q : ℕ) (hq1 : 1 ≤ q) (hqn : q ≤ n) : 1 ≤ halvingDistNeg hA q hq1 hqn := by
  rcases halvingDistNeg_mem hA q hq1 hqn with h | ⟨hr1, _⟩
  · omega
  · exact hr1

theorem halvingDistNeg_le {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (q : ℕ) (hq1 : 1 ≤ q) (hqn : q ≤ n) : halvingDistNeg hA q hq1 hqn ≤ n := by
  rcases halvingDistNeg_mem hA q hq1 hqn with h | ⟨_, hrn, _⟩
  · omega
  · exact hrn

theorem eigval_sub_ge_of_halvingDistNeg {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (q : ℕ) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (h0 : 0 ≤ eigval hA ⟨0, by omega⟩) (hq_neg : eigval hA ⟨n - q, by omega⟩ ≤ 0) :
    |eigval hA ⟨n - q, by omega⟩| / 2 ≤
      eigval hA ⟨n - halvingDistNeg hA q hq1 hqn,
        Nat.sub_lt (by omega) (one_le_halvingDistNeg hA q hq1 hqn)⟩ -
        eigval hA ⟨n - q, by omega⟩ := by
  rcases halvingDistNeg_mem hA q hq1 hqn with h | ⟨_, _, hge⟩
  · have hzero : (⟨n - halvingDistNeg hA q hq1 hqn,
        Nat.sub_lt (by omega) (one_le_halvingDistNeg hA q hq1 hqn)⟩ : Fin n) =
        ⟨0, by omega⟩ := by ext; simp [h]
    rw [hzero, abs_of_nonpos hq_neg]
    linarith
  · exact hge

theorem eigval_sub_lt_of_lt_halvingDistNeg {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (q : ℕ) (hq1 : 1 ≤ q) (hqn : q ≤ n) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : m < halvingDistNeg hA q hq1 hqn) :
    eigval hA ⟨n - m, Nat.sub_lt (by omega) hm1⟩ - eigval hA ⟨n - q, by omega⟩ <
      |eigval hA ⟨n - q, by omega⟩| / 2 := by
  have hmn : m < n := hm.trans_le (halvingDistNeg_le hA q hq1 hqn)
  by_contra hge
  push Not at hge
  exact not_le_of_gt hm (Nat.sInf_le (s := {r₂ : ℕ | r₂ = n ∨ ∃ hr1 : 1 ≤ r₂, r₂ ≤ n ∧
    |eigval hA ⟨n - q, by omega⟩| / 2 ≤
      eigval hA ⟨n - r₂, Nat.sub_lt (by omega) hr1⟩ - eigval hA ⟨n - q, by omega⟩})
    (Or.inr ⟨hm1, hmn.le, hge⟩))

theorem le_halvingDistNeg_of_eigval_neg {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (q : ℕ) (hq1 : 1 ≤ q) (hqn : q ≤ n) (hq_neg : eigval hA ⟨n - q, by omega⟩ < 0) :
    q ≤ halvingDistNeg hA q hq1 hqn := by
  by_contra hlt
  push Not at hlt
  rcases halvingDistNeg_mem hA q hq1 hqn with h | ⟨hr1, _, hge⟩
  · omega
  · have hanti : eigval hA ⟨n - halvingDistNeg hA q hq1 hqn, Nat.sub_lt (by omega) hr1⟩ ≤
        eigval hA ⟨n - q, by omega⟩ :=
      eigval_antitone hA (Fin.le_def.mpr (by dsimp; omega))
    have habs : 0 < |eigval hA ⟨n - q, by omega⟩| := abs_pos.mpr (ne_of_lt hq_neg)
    linarith

theorem halvingDistNeg_toComplexMatrix {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (q : ℕ) (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    halvingDistNeg (isHermitian_toComplexMatrix hA) q hq1 hqn =
      halvingDistNeg hA q hq1 hqn := by
  simp only [halvingDistNeg_def, eigval_toComplexMatrix hA]

/-- Combined symmetric halving distance `max r₁ r₂` for positive count `k` and negative count
`p - k`. -/
noncomputable def halvingDistSymm {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (p k : ℕ) (hk1 : 1 ≤ k) (hkp : k < p) (hpn : p < n) : ℕ :=
  max (halvingDistPSD hA k hk1 (by omega)) (halvingDistNeg hA (p - k) (by omega) (by omega))

theorem halvingDistSymm_def {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (p k : ℕ) (hk1 : 1 ≤ k) (hkp : k < p) (hpn : p < n) :
    halvingDistSymm hA p k hk1 hkp hpn =
      max (halvingDistPSD hA k hk1 (by omega))
        (halvingDistNeg hA (p - k) (by omega) (by omega)) := by rfl

theorem le_halvingDistSymm_left {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (p k : ℕ) (hk1 : 1 ≤ k) (hkp : k < p) (hpn : p < n) :
    halvingDistPSD hA k hk1 (by omega) ≤ halvingDistSymm hA p k hk1 hkp hpn :=
  le_max_left _ _

theorem le_halvingDistSymm_right {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (p k : ℕ) (hk1 : 1 ≤ k) (hkp : k < p) (hpn : p < n) :
    halvingDistNeg hA (p - k) (by omega) (by omega) ≤ halvingDistSymm hA p k hk1 hkp hpn :=
  le_max_right _ _

theorem halvingDistSymm_toComplexMatrix {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (p k : ℕ) (hk1 : 1 ≤ k) (hkp : k < p) (hpn : p < n) :
    halvingDistSymm (isHermitian_toComplexMatrix hA) p k hk1 hkp hpn =
      halvingDistSymm hA p k hk1 hkp hpn := by
  simp [halvingDistSymm_def, halvingDistPSD_toComplexMatrix hA, halvingDistNeg_toComplexMatrix hA]

private lemma norm_inner_basis_le_l2_opNorm (E : Matrix (Fin n) (Fin n) 𝕜)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (i j : Fin n) :
    ‖⟪u i, E.toEuclideanLin (u j)⟫_𝕜‖ ≤ ‖E‖ := by
  calc ‖⟪u i, E.toEuclideanLin (u j)⟫_𝕜‖
      ≤ ‖u i‖ * ‖E.toEuclideanLin (u j)‖ := norm_inner_le_norm _ _
    _ = ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) E) (u j)‖ := by
        rw [u.norm_eq_one i, one_mul, Matrix.toEuclideanCLM_apply]
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) E‖ * ‖u j‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖E‖ := by rw [u.norm_eq_one j, mul_one, Matrix.l2_opNorm_toEuclideanCLM]

/-- Top-spectrum noise-eigenspace interaction parameter `max_{i, j < r} ‖⟪u_i, E u_j⟫‖`. -/
noncomputable def interactionPos (E : Matrix (Fin n) (Fin n) 𝕜)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (r : ℕ) : ℝ :=
  (((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.val < r ∧ p.2.val < r).sup
    (fun p ↦ ‖⟪u p.1, E.toEuclideanLin (u p.2)⟫_𝕜‖₊) : NNReal) : ℝ)

theorem interactionPos_def (E : Matrix (Fin n) (Fin n) 𝕜)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (r : ℕ) :
    interactionPos E u r =
      (((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.val < r ∧ p.2.val < r).sup
        (fun p ↦ ‖⟪u p.1, E.toEuclideanLin (u p.2)⟫_𝕜‖₊) : NNReal) : ℝ) := by rfl

theorem interactionPos_nonneg (E : Matrix (Fin n) (Fin n) 𝕜)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (r : ℕ) :
    0 ≤ interactionPos E u r := by
  rw [interactionPos_def]
  exact NNReal.coe_nonneg _

theorem norm_inner_le_interactionPos (E : Matrix (Fin n) (Fin n) 𝕜)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) {r : ℕ} {i j : Fin n}
    (hi : i.val < r) (hj : j.val < r) :
    ‖⟪u i, E.toEuclideanLin (u j)⟫_𝕜‖ ≤ interactionPos E u r := by
  rw [interactionPos_def]
  exact Finset.le_sup (f := fun p : Fin n × Fin n ↦ ‖⟪u p.1, E.toEuclideanLin (u p.2)⟫_𝕜‖₊)
    (b := (i, j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hj⟩)

theorem interactionPos_mono (E : Matrix (Fin n) (Fin n) 𝕜)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    interactionPos E u r₁ ≤ interactionPos E u r₂ := by
  rw [interactionPos_def, interactionPos_def]
  exact NNReal.coe_le_coe.mpr (Finset.sup_mono fun (p : Fin n × Fin n) hp ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ p,
      (Finset.mem_filter.mp hp).2.1.trans_le hr, (Finset.mem_filter.mp hp).2.2.trans_le hr⟩)

theorem interactionPos_le_l2_opNorm (E : Matrix (Fin n) (Fin n) 𝕜)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (r : ℕ) :
    interactionPos E u r ≤ ‖E‖ := by
  rw [interactionPos_def]
  exact NNReal.coe_le_coe.mpr (Finset.sup_le fun (p : Fin n × Fin n) _ ↦
    show ‖⟪u p.1, E.toEuclideanLin (u p.2)⟫_𝕜‖₊ ≤ ⟨‖E‖, norm_nonneg E⟩ from
      NNReal.coe_le_coe.mp (norm_inner_basis_le_l2_opNorm E u p.1 p.2))

@[simp]
theorem interactionPos_toComplexMatrix (E : Matrix (Fin n) (Fin n) 𝕜)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (r : ℕ) :
    interactionPos (toComplexMatrix E) (toComplexBasis u) r = interactionPos E u r := by
  rw [interactionPos_def, interactionPos_def]
  congr 1
  refine Finset.sup_congr rfl fun ⟨i, j⟩ _ ↦ ?_
  ext
  simp [toEuclideanLin_toComplexMatrix_toComplexVec]

/-- Bottom-spectrum noise-eigenspace interaction parameter
`max_{i.rev < r₂, j.rev < r₂} ‖⟪u_i, E u_j⟫‖`. -/
noncomputable def interactionNeg (E : Matrix (Fin n) (Fin n) 𝕜)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (r₂ : ℕ) : ℝ :=
  (((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.rev.val < r₂ ∧ p.2.rev.val < r₂).sup
    (fun p ↦ ‖⟪u p.1, E.toEuclideanLin (u p.2)⟫_𝕜‖₊) : NNReal) : ℝ)

theorem interactionNeg_def (E : Matrix (Fin n) (Fin n) 𝕜)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (r₂ : ℕ) :
    interactionNeg E u r₂ =
      (((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.rev.val < r₂ ∧ p.2.rev.val < r₂).sup
        (fun p ↦ ‖⟪u p.1, E.toEuclideanLin (u p.2)⟫_𝕜‖₊) : NNReal) : ℝ) := by rfl

theorem interactionNeg_nonneg (E : Matrix (Fin n) (Fin n) 𝕜)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (r₂ : ℕ) :
    0 ≤ interactionNeg E u r₂ := by
  rw [interactionNeg_def]
  exact NNReal.coe_nonneg _

theorem norm_inner_le_interactionNeg (E : Matrix (Fin n) (Fin n) 𝕜)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) {r₂ : ℕ} {i j : Fin n}
    (hi : i.rev.val < r₂) (hj : j.rev.val < r₂) :
    ‖⟪u i, E.toEuclideanLin (u j)⟫_𝕜‖ ≤ interactionNeg E u r₂ := by
  rw [interactionNeg_def]
  exact Finset.le_sup (f := fun p : Fin n × Fin n ↦ ‖⟪u p.1, E.toEuclideanLin (u p.2)⟫_𝕜‖₊)
    (b := (i, j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hj⟩)

theorem interactionNeg_mono (E : Matrix (Fin n) (Fin n) 𝕜)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    interactionNeg E u r₁ ≤ interactionNeg E u r₂ := by
  rw [interactionNeg_def, interactionNeg_def]
  exact NNReal.coe_le_coe.mpr (Finset.sup_mono fun (p : Fin n × Fin n) hp ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ p,
      (Finset.mem_filter.mp hp).2.1.trans_le hr, (Finset.mem_filter.mp hp).2.2.trans_le hr⟩)

theorem interactionNeg_le_l2_opNorm (E : Matrix (Fin n) (Fin n) 𝕜)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (r₂ : ℕ) :
    interactionNeg E u r₂ ≤ ‖E‖ := by
  rw [interactionNeg_def]
  exact NNReal.coe_le_coe.mpr (Finset.sup_le fun (p : Fin n × Fin n) _ ↦
    show ‖⟪u p.1, E.toEuclideanLin (u p.2)⟫_𝕜‖₊ ≤ ⟨‖E‖, norm_nonneg E⟩ from
      NNReal.coe_le_coe.mp (norm_inner_basis_le_l2_opNorm E u p.1 p.2))

@[simp]
theorem interactionNeg_toComplexMatrix (E : Matrix (Fin n) (Fin n) 𝕜)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (r₂ : ℕ) :
    interactionNeg (toComplexMatrix E) (toComplexBasis u) r₂ = interactionNeg E u r₂ := by
  rw [interactionNeg_def, interactionNeg_def]
  congr 1
  refine Finset.sup_congr rfl fun ⟨i, j⟩ _ ↦ ?_
  ext
  simp [toEuclideanLin_toComplexMatrix_toComplexVec]

/-- Combined symmetric interaction parameter `max (interactionPos E u r₁) (interactionNeg E u r₂)`.
-/
noncomputable def interactionSymm (E : Matrix (Fin n) (Fin n) 𝕜)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (r₁ r₂ : ℕ) : ℝ :=
  max (interactionPos E u r₁) (interactionNeg E u r₂)

theorem interactionSymm_def (E : Matrix (Fin n) (Fin n) 𝕜)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (r₁ r₂ : ℕ) :
    interactionSymm E u r₁ r₂ = max (interactionPos E u r₁) (interactionNeg E u r₂) := by rfl

theorem interactionSymm_nonneg (E : Matrix (Fin n) (Fin n) 𝕜)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (r₁ r₂ : ℕ) :
    0 ≤ interactionSymm E u r₁ r₂ :=
  (interactionPos_nonneg E u r₁).trans (le_max_left _ _)

theorem le_interactionSymm_left (E : Matrix (Fin n) (Fin n) 𝕜)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (r₁ r₂ : ℕ) :
    interactionPos E u r₁ ≤ interactionSymm E u r₁ r₂ :=
  le_max_left _ _

theorem le_interactionSymm_right (E : Matrix (Fin n) (Fin n) 𝕜)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (r₁ r₂ : ℕ) :
    interactionNeg E u r₂ ≤ interactionSymm E u r₁ r₂ :=
  le_max_right _ _

theorem interactionSymm_le_l2_opNorm (E : Matrix (Fin n) (Fin n) 𝕜)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (r₁ r₂ : ℕ) :
    interactionSymm E u r₁ r₂ ≤ ‖E‖ :=
  max_le (interactionPos_le_l2_opNorm E u r₁) (interactionNeg_le_l2_opNorm E u r₂)

@[simp]
theorem interactionSymm_toComplexMatrix (E : Matrix (Fin n) (Fin n) 𝕜)
    (u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n))) (r₁ r₂ : ℕ) :
    interactionSymm (toComplexMatrix E) (toComplexBasis u) r₁ r₂ =
      interactionSymm E u r₁ r₂ := by
  simp [interactionSymm_def]

/-- Matrix resolvent `(z • 1 - A)⁻¹` at spectral parameter `z : ℂ`. -/
noncomputable def matResolvent (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹

theorem matResolvent_def (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    matResolvent A z = (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A)⁻¹ := by rfl

/-- Closed rectangular contour boundary in `ℂ` with x-interval `[a, b]` and y-interval `[-T, T]`.
-/
def rectFrontierSet (a b T : ℝ) : Set ℂ :=
  ((fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I) '' Set.Icc (-T) T) ∪
    ((fun x : ℝ ↦ (x : ℂ) + (T : ℂ) * Complex.I) '' Set.Icc a b) ∪
    ((fun t : ℝ ↦ (b : ℂ) + (t : ℂ) * Complex.I) '' Set.Icc (-T) T) ∪
    ((fun x : ℝ ↦ (x : ℂ) - (T : ℂ) * Complex.I) '' Set.Icc a b)

theorem rectFrontierSet_def (a b T : ℝ) :
    rectFrontierSet a b T =
      ((fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I) '' Set.Icc (-T) T) ∪
        ((fun x : ℝ ↦ (x : ℂ) + (T : ℂ) * Complex.I) '' Set.Icc a b) ∪
        ((fun t : ℝ ↦ (b : ℂ) + (t : ℂ) * Complex.I) '' Set.Icc (-T) T) ∪
        ((fun x : ℝ ↦ (x : ℂ) - (T : ℂ) * Complex.I) '' Set.Icc a b) := by rfl

theorem mem_rectFrontierSet_left {a b T t : ℝ} (ht : t ∈ Set.Icc (-T) T) :
    (a : ℂ) + (t : ℂ) * Complex.I ∈ rectFrontierSet a b T :=
  Or.inl (Or.inl (Or.inl ⟨t, ht, rfl⟩))

theorem mem_rectFrontierSet_top {a b T x : ℝ} (hx : x ∈ Set.Icc a b) :
    (x : ℂ) + (T : ℂ) * Complex.I ∈ rectFrontierSet a b T :=
  Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩))

theorem mem_rectFrontierSet_right {a b T t : ℝ} (ht : t ∈ Set.Icc (-T) T) :
    (b : ℂ) + (t : ℂ) * Complex.I ∈ rectFrontierSet a b T :=
  Or.inl (Or.inr ⟨t, ht, rfl⟩)

theorem mem_rectFrontierSet_bottom {a b T x : ℝ} (hx : x ∈ Set.Icc a b) :
    (x : ℂ) - (T : ℂ) * Complex.I ∈ rectFrontierSet a b T :=
  Or.inr ⟨x, hx, rfl⟩

theorem isCompact_rectFrontierSet (a b T : ℝ) : IsCompact (rectFrontierSet a b T) := by
  rw [rectFrontierSet_def]
  have hc1 : Continuous fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I := by fun_prop
  have hc2 : Continuous fun x : ℝ ↦ (x : ℂ) + (T : ℂ) * Complex.I := by fun_prop
  have hc3 : Continuous fun t : ℝ ↦ (b : ℂ) + (t : ℂ) * Complex.I := by fun_prop
  have hc4 : Continuous fun x : ℝ ↦ (x : ℂ) - (T : ℂ) * Complex.I := by fun_prop
  exact (((isCompact_Icc.image hc1).union (isCompact_Icc.image hc2)).union
    (isCompact_Icc.image hc3)).union (isCompact_Icc.image hc4)

/-- Counterclockwise complex line integral `∮_Γ g(z) dz` of a matrix-valued integrand around the
rectangle `[a, b] × [-T, T]`. -/
noncomputable def rectLineIntegral (g : ℂ → Matrix (Fin n) (Fin n) ℂ) (a b T : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (∫ x : ℝ in a..b, g ((x : ℂ) - (T : ℂ) * Complex.I)) -
    (∫ x : ℝ in a..b, g ((x : ℂ) + (T : ℂ) * Complex.I)) +
    Complex.I • (∫ y : ℝ in (-T)..T, g ((b : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I • (∫ y : ℝ in (-T)..T, g ((a : ℂ) + (y : ℂ) * Complex.I))

theorem rectLineIntegral_def (g : ℂ → Matrix (Fin n) (Fin n) ℂ) (a b T : ℝ) :
    rectLineIntegral g a b T =
      (∫ x : ℝ in a..b, g ((x : ℂ) - (T : ℂ) * Complex.I)) -
        (∫ x : ℝ in a..b, g ((x : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in (-T)..T, g ((b : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in (-T)..T, g ((a : ℂ) + (y : ℂ) * Complex.I)) := by rfl

/-- Arc-length integral `∮_Γ φ(z) |dz|` of a real-valued integrand around the rectangle
`[a, b] × [-T, T]`. -/
noncomputable def rectArcIntegral (φ : ℂ → ℝ) (a b T : ℝ) : ℝ :=
  (∫ t : ℝ in (-T)..T, φ ((a : ℂ) + (t : ℂ) * Complex.I)) +
    (∫ x : ℝ in a..b, φ ((x : ℂ) + (T : ℂ) * Complex.I)) +
    (∫ t : ℝ in (-T)..T, φ ((b : ℂ) + (t : ℂ) * Complex.I)) +
    (∫ x : ℝ in a..b, φ ((x : ℂ) - (T : ℂ) * Complex.I))

theorem rectArcIntegral_def (φ : ℂ → ℝ) (a b T : ℝ) :
    rectArcIntegral φ a b T =
      (∫ t : ℝ in (-T)..T, φ ((a : ℂ) + (t : ℂ) * Complex.I)) +
        (∫ x : ℝ in a..b, φ ((x : ℂ) + (T : ℂ) * Complex.I)) +
        (∫ t : ℝ in (-T)..T, φ ((b : ℂ) + (t : ℂ) * Complex.I)) +
        (∫ x : ℝ in a..b, φ ((x : ℂ) - (T : ℂ) * Complex.I)) := by rfl

/-- Perturbation contour functional
`F(f) = (2π)⁻¹ ∮_Γ ‖f(z) ((zI - (A + E))⁻¹ - (zI - A)⁻¹)‖ |dz|`. -/
noncomputable def contourF (A E : Matrix (Fin n) (Fin n) ℂ) (f : ℂ → ℂ) (a b T : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    rectArcIntegral (fun z ↦ ‖f z • (matResolvent (A + E) z - matResolvent A z)‖) a b T

theorem contourF_def (A E : Matrix (Fin n) (Fin n) ℂ) (f : ℂ → ℂ) (a b T : ℝ) :
    contourF A E f a b T =
      (1 / (2 * Real.pi)) *
        rectArcIntegral (fun z ↦ ‖f z • (matResolvent (A + E) z - matResolvent A z)‖) a b T := by
  rfl

/-- First-order contour functional `F₁(f) = (2π)⁻¹ ∮_Γ ‖f(z) (zI - A)⁻¹ E (zI - A)⁻¹‖ |dz|`. -/
noncomputable def contourF1 (A E : Matrix (Fin n) (Fin n) ℂ) (f : ℂ → ℂ) (a b T : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    rectArcIntegral (fun z ↦ ‖f z • (matResolvent A z * E * matResolvent A z)‖) a b T

theorem contourF1_def (A E : Matrix (Fin n) (Fin n) ℂ) (f : ℂ → ℂ) (a b T : ℝ) :
    contourF1 A E f a b T =
      (1 / (2 * Real.pi)) *
        rectArcIntegral (fun z ↦ ‖f z • (matResolvent A z * E * matResolvent A z)‖) a b T := by
  rfl

/-- Order-`s` Dyson–Neumann contour term
`F_s(f) = (2π)⁻¹ ∮_Γ ‖f(z) (zI - A)⁻¹ (E (zI - A)⁻¹)^s‖ |dz|`. -/
noncomputable def contourFs (A E : Matrix (Fin n) (Fin n) ℂ) (f : ℂ → ℂ) (s : ℕ)
    (a b T : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    rectArcIntegral (fun z ↦ ‖f z • (matResolvent A z * (E * matResolvent A z) ^ s)‖) a b T

theorem contourFs_def (A E : Matrix (Fin n) (Fin n) ℂ) (f : ℂ → ℂ) (s : ℕ) (a b T : ℝ) :
    contourFs A E f s a b T =
      (1 / (2 * Real.pi)) *
        rectArcIntegral
          (fun z ↦ ‖f z • (matResolvent A z * (E * matResolvent A z) ^ s)‖) a b T := by rfl

@[simp]
theorem contourFs_one_eq_contourF1 (A E : Matrix (Fin n) (Fin n) ℂ) (f : ℂ → ℂ) (a b T : ℝ) :
    contourFs A E f 1 a b T = contourF1 A E f a b T := by
  simp only [contourFs_def, contourF1_def, pow_one, Matrix.mul_assoc]

end HalvingInteractionAndContours

end Papers.arxiv_2510_25670
