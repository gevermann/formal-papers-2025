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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2510_25670.Defs
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Tactic.FinCases
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Classical Perturbation Bounds and Error Metric Comparisons

This module formalizes the classical baseline perturbation bounds for low-rank matrix
approximation, norm and rank comparison bridges between spectral, Frobenius, and residual
change-in-error metrics, and the two-dimensional rank-one rotation analysis for
`arXiv:2510.25670v1`:

1. **Eckart–Young–Mirsky and Weyl perturbation bounds**: assumption-free triangle-inequality and
   Mirsky–Weyl perturbation bounds for `Matrix.truncatedSVD`, positive-semidefinite eigenvalue
   specializations, and simultaneous eigenvalue/singular-value perturbation bounds for Hermitian
   perturbations.
2. **Frobenius norm, matrix rank, and reconstruction-error bridges**: encapsulated Frobenius norm
   `frobNorm`, singular-value sum identity, vanishing singular values past matrix rank, rank-`p`
   Frobenius-to-spectral factor `√(2p)`, and reverse-triangle bounds for residual error shifts.
3. **Planar rank-one rotation metrics, residual discrepancy, and isotropic-floor repair**:
   exact spectral, Frobenius, and cross-residual identities for rotated rank-one projections in
   `ℝ²`, the quarter-turn counterexample refuting zero cross-residual error on `diag(1, 0)`, and
   the sharp isotropic-floor perturbation family exhibiting identically zero change-in-error
   under arbitrary eigenspace rotation.

All results are proved under standard Lean axioms.
-/

public section

open scoped Matrix ComplexOrder InnerProductSpace

namespace Papers.arxiv_2510_25670

section EckartYoungAndWeyl

open scoped Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Triangle-inequality decomposition of the spectral distance between two rank-`p` truncated
singular-value approximations into the two individual rank-`p` approximation residuals and the
matrix perturbation `‖B - A‖`. -/
theorem eckart_young_mirsky_triangle (A B : Matrix (Fin n) (Fin n) 𝕜) (p : ℕ) :
    ‖B.truncatedSVD p - A.truncatedSVD p‖ ≤
      ‖A - A.truncatedSVD p‖ + ‖B - A‖ + ‖B - B.truncatedSVD p‖ := by
  have hdecomp : B.truncatedSVD p - A.truncatedSVD p =
      (A - A.truncatedSVD p) + (B - A) - (B - B.truncatedSVD p) := by abel
  rw [hdecomp]
  linarith [norm_sub_le (A - A.truncatedSVD p + (B - A)) (B - B.truncatedSVD p),
    norm_add_le (A - A.truncatedSVD p) (B - A)]

/-- Intermediate Eckart–Young–Mirsky bound expressing the spectral distance between rank-`p`
approximations via `singVal A p`, `‖B - A‖`, and `singVal B p`. -/
theorem eckart_young_mirsky_step (A B : Matrix (Fin n) (Fin n) 𝕜) (p : ℕ) :
    ‖B.truncatedSVD p - A.truncatedSVD p‖ ≤ singVal A p + ‖B - A‖ + singVal B p := by
  simpa only [l2_opNorm_sub_truncatedSVD_eq_singVal] using
    eckart_young_mirsky_triangle A B p

/-- Classical assumption-free Eckart–Young–Mirsky spectral perturbation bound for best rank-`p`
approximations: `‖B.truncatedSVD p - A.truncatedSVD p‖ ≤ 2 * (singVal A p + ‖B - A‖)`. -/
theorem eckart_young_mirsky_perturbation (A B : Matrix (Fin n) (Fin n) 𝕜) (p : ℕ) :
    ‖B.truncatedSVD p - A.truncatedSVD p‖ ≤ 2 * (singVal A p + ‖B - A‖) := by
  have hstep := eckart_young_mirsky_step A B p
  have hweyl : singVal B p - singVal A p ≤ ‖B - A‖ :=
    (le_abs_self _).trans (abs_singVal_sub_le B A p)
  linarith

/-- Additive-perturbation form of the classical Eckart–Young–Mirsky spectral bound for `A + E`. -/
theorem eckart_young_mirsky_perturbation_add (A E : Matrix (Fin n) (Fin n) 𝕜) (p : ℕ) :
    ‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤ 2 * (singVal A p + ‖E‖) := by
  simpa only [add_sub_cancel_left] using eckart_young_mirsky_perturbation A (A + E) p

/-- Positive-semidefinite specialization of the Eckart–Young–Mirsky perturbation bound in terms
of the ordered eigenvalue `eigval hA.isHermitian ⟨p, hp⟩`. -/
theorem eckart_young_mirsky_perturbation_posSemidef {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (E : Matrix (Fin n) (Fin n) 𝕜) {p : ℕ} (hp : p < n) :
    ‖(A + E).truncatedSVD p - A.truncatedSVD p‖ ≤
      2 * (eigval hA.isHermitian ⟨p, hp⟩ + ‖E‖) := by
  rw [← singVal_eq_eigval_of_posSemidef hA hp]
  exact eckart_young_mirsky_perturbation_add A E p

/-- Two-matrix positive-semidefinite form of the Eckart–Young–Mirsky perturbation bound. -/
theorem eckart_young_mirsky_perturbation_posSemidef_sub {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (B : Matrix (Fin n) (Fin n) 𝕜) {p : ℕ} (hp : p < n) :
    ‖B.truncatedSVD p - A.truncatedSVD p‖ ≤
      2 * (eigval hA.isHermitian ⟨p, hp⟩ + ‖B - A‖) := by
  rw [← singVal_eq_eigval_of_posSemidef hA hp]
  exact eckart_young_mirsky_perturbation A B p

/-- Additive Weyl eigenvalue perturbation inequality for Hermitian matrices `A` and `E`. -/
theorem abs_eigval_add_sub_le {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hE : E.IsHermitian) (i : Fin n) :
    |eigval (hA.add hE) i - eigval hA i| ≤ ‖E‖ := by
  simpa only [add_sub_cancel_left] using abs_eigval_sub_le (hA.add hE) hA i

/-- Additive Mirsky–Weyl singular-value perturbation inequality for arbitrary square matrices. -/
theorem abs_singVal_add_sub_le (A E : Matrix (Fin n) (Fin n) 𝕜) (i : ℕ) :
    |singVal (A + E) i - singVal A i| ≤ ‖E‖ := by
  simpa only [add_sub_cancel_left] using abs_singVal_sub_le (A + E) A i

/-- Combined Weyl eigenvalue and singular-value perturbation bounds for Hermitian matrices `A`
and `E` at every index `i : Fin n`. -/
theorem weyl_eigenvalue_and_singularValue_perturbation {A E : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (hE : E.IsHermitian) (i : Fin n) :
    |eigval (hA.add hE) i - eigval hA i| ≤ ‖E‖ ∧
      |singVal (A + E) i.val - singVal A i.val| ≤ ‖E‖ :=
  ⟨abs_eigval_add_sub_le hA hE i, abs_singVal_add_sub_le A E i.val⟩

end EckartYoungAndWeyl

section FrobeniusAndRankBridges

/-- The Frobenius norm `‖A‖_F` of an `m × n` matrix over `𝕜`, packaged as an explicit function to
coexist cleanly with `Matrix.Norms.L2Operator` in theorem signatures. -/
noncomputable def frobNorm {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) : ℝ :=
  open scoped Matrix.Norms.Frobenius in ‖A‖

/-- Definitional unfolding of `frobNorm` in terms of `Matrix.Norms.Frobenius`. -/
theorem frobNorm_def {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    frobNorm A = (open scoped Matrix.Norms.Frobenius in ‖A‖) := by rfl

/-- The Frobenius norm is nonnegative. -/
theorem frobNorm_nonneg {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) : 0 ≤ frobNorm A := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_nonneg A

/-- The Frobenius norm of the zero matrix is `0`. -/
@[simp]
theorem frobNorm_zero {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ} :
    frobNorm (0 : Matrix (Fin m) (Fin n) 𝕜) = 0 := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_zero

/-- Negating a matrix preserves its Frobenius norm. -/
@[simp]
theorem frobNorm_neg {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) : frobNorm (-A) = frobNorm A := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_neg A

/-- Symmetry of Frobenius distance `frobNorm (A - B) = frobNorm (B - A)`. -/
theorem frobNorm_sub_comm {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) 𝕜) : frobNorm (A - B) = frobNorm (B - A) := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_sub_rev A B

/-- Scalar homogeneity of `frobNorm` over `𝕜`. -/
theorem frobNorm_smul {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ} (c : 𝕜)
    (A : Matrix (Fin m) (Fin n) 𝕜) : frobNorm (c • A) = ‖c‖ * frobNorm A := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_smul c A

/-- Real scalar homogeneity of `frobNorm`. -/
theorem frobNorm_real_smul {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ} (r : ℝ)
    (A : Matrix (Fin m) (Fin n) 𝕜) : frobNorm (r • A) = |r| * frobNorm A := by
  have hr : (r • A : Matrix (Fin m) (Fin n) 𝕜) = (r : 𝕜) • A := by
    ext i j; simp [Algebra.smul_def]
  rw [hr, frobNorm_smul, RCLike.norm_ofReal]

/-- The squared Frobenius norm equals the sum of squared entry norms. -/
theorem frobNorm_sq_eq_sum_norm_sq {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    frobNorm A ^ 2 = ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  change ‖A‖ ^ 2 = _
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two]

/-- Explicit square-root formula for `frobNorm`. -/
theorem frobNorm_eq_sqrt_sum_norm_sq {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    frobNorm A = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2) := by
  rw [← frobNorm_sq_eq_sum_norm_sq, Real.sqrt_sq (frobNorm_nonneg A)]

/-- Complexification preserves the Frobenius norm. -/
@[simp]
theorem frobNorm_toComplexMatrix {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) : frobNorm (toComplexMatrix A) = frobNorm A := by
  refine (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  simp only [frobNorm_sq_eq_sum_norm_sq, toComplexMatrix_apply, norm_toComplexHom]

/-- For a square `n × n` matrix, the squared Frobenius norm equals the sum of its squared
singular values. -/
theorem frobNorm_sq_eq_sum_singVal_sq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    frobNorm A ^ 2 = ∑ j : Fin n, singVal A j.val ^ 2 := by
  have hsq : frobNorm A ^ 2 =
      ∑ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin n))) ↦ 0 ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin A).singularValues j) ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    simpa only [frobNorm_def, Matrix.truncatedSVD_zero, sub_zero] using
      Matrix.frobenius_norm_sub_truncatedSVD_sq A 0
  rw [hsq]
  have hmin : min (Fintype.card (Fin n)) (Fintype.card (Fin n)) = n := by simp
  refine Finset.sum_bij (fun j _ ↦ Fin.cast hmin j) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro _ _ _ _ h; exact Fin.cast_injective hmin h
  · intro k _
    exact ⟨Fin.cast hmin.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩,
      by simp⟩
  · intro j _; simp [singVal_def]

/-- Every singular value at index `i ≥ r` vanishes whenever `A.rank ≤ r`. -/
theorem singVal_eq_zero_of_rank_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) {r : ℕ} (hr : A.rank ≤ r) {i : ℕ} (hi : r ≤ i) :
    singVal A i = 0 := by
  by_cases hin : i < n
  · have hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = n := by
      simp [finrank_euclideanSpace]
    have hfin : Module.finrank 𝕜 (LinearMap.range A.toEuclideanLin) ≤ i := by
      rw [← Matrix.rank_eq_finrank_range_toEuclideanLin]
      exact hr.trans hi
    have hsq : singVal A i ^ 2 = 0 := by
      rw [singVal_def, A.toEuclideanLin.sq_singularValues_eq_eigenvalues_self_comp_adjoint hn hin]
      exact (A.toEuclideanLin.eigenvalues_self_comp_adjoint_eq_zero_iff hn hin).mpr hfin
    exact sq_eq_zero_iff.mp hsq
  · exact singVal_of_ge A (not_lt.mp hin)

/-- If `A.rank ≤ p`, then its rank-`p` truncated singular-value approximation equals `A`. -/
theorem truncatedSVD_eq_self_of_rank_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) {p : ℕ} (hr : A.rank ≤ p) :
    A.truncatedSVD p = A := by
  open scoped Matrix.Norms.L2Operator in
  have hnorm : ‖A - A.truncatedSVD p‖ = 0 := by
    rw [l2_opNorm_sub_truncatedSVD_eq_singVal]
    exact singVal_eq_zero_of_rank_le A hr le_rfl
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm

section SpectralFrobeniusComparison

open scoped Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The Euclidean spectral norm is bounded above by the Frobenius norm: `‖A‖ ≤ frobNorm A`. -/
theorem l2_opNorm_le_frobNorm (A : Matrix (Fin n) (Fin n) 𝕜) :
    ‖A‖ ≤ frobNorm A := by
  by_cases hn : 0 < n
  · have hsq : ‖A‖ ^ 2 ≤ frobNorm A ^ 2 := by
      rw [← singVal_zero_eq_l2_opNorm A, frobNorm_sq_eq_sum_singVal_sq A]
      exact Finset.single_le_sum (f := fun j : Fin n ↦ singVal A j.val ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ ⟨0, hn⟩)
    exact abs_le_of_sq_le_sq' hsq (frobNorm_nonneg A) |>.2
  · have : IsEmpty (Fin n) := ⟨fun i ↦ hn (Nat.zero_le i.val |>.trans_lt i.isLt)⟩
    rw [Subsingleton.elim A 0, norm_zero, frobNorm_zero]

/-- Rank-aware upper bound on the Frobenius norm in terms of the Euclidean spectral norm:
`frobNorm A ≤ √(rank A) * ‖A‖`. -/
theorem frobNorm_le_sqrt_rank_mul_l2_opNorm (A : Matrix (Fin n) (Fin n) 𝕜) :
    frobNorm A ≤ Real.sqrt (A.rank : ℝ) * ‖A‖ := by
  have hrhs_nonneg : 0 ≤ Real.sqrt (A.rank : ℝ) * ‖A‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg A)
  have hsq : frobNorm A ^ 2 ≤ (Real.sqrt (A.rank : ℝ) * ‖A‖) ^ 2 := by
    rw [frobNorm_sq_eq_sum_singVal_sq A,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val < A.rank)]
    have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.val < A.rank),
        singVal A j.val ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [singVal_eq_zero_of_rank_le A le_rfl (not_lt.mp (Finset.mem_filter.mp hj).2)]
      simp
    rw [htail, add_zero]
    have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < A.rank),
        singVal A j.val ^ 2 ≤ ‖A‖ ^ 2 := fun j _ ↦ by
      have hle : singVal A j.val ≤ ‖A‖ :=
        (singVal_antitone A (Nat.zero_le j.val)).trans_eq (singVal_zero_eq_l2_opNorm A)
      exact pow_le_pow_left₀ (singVal_nonneg A j.val) hle 2
    have hcard : ((Finset.univ.filter (fun j : Fin n ↦ j.val < A.rank)).card : ℝ) ≤
        (A.rank : ℝ) := by
      rw [Fin.card_filter_val_lt]
      exact_mod_cast Nat.min_le_right n A.rank
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < A.rank), singVal A j.val ^ 2
        ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < A.rank), ‖A‖ ^ 2 :=
          Finset.sum_le_sum hterm
      _ = ((Finset.univ.filter (fun j : Fin n ↦ j.val < A.rank)).card : ℝ) * ‖A‖ ^ 2 := by
          simp
      _ ≤ (A.rank : ℝ) * ‖A‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sq_nonneg ‖A‖)
      _ = (Real.sqrt (A.rank : ℝ) * ‖A‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg A.rank)]
  exact (abs_le_of_sq_le_sq' hsq hrhs_nonneg).2

/-- If `A.rank ≤ r`, then `frobNorm A ≤ √r * ‖A‖`. -/
theorem frobNorm_le_sqrt_mul_l2_opNorm_of_rank_le (A : Matrix (Fin n) (Fin n) 𝕜)
    {r : ℕ} (hr : A.rank ≤ r) :
    frobNorm A ≤ Real.sqrt (r : ℝ) * ‖A‖ :=
  (frobNorm_le_sqrt_rank_mul_l2_opNorm A).trans <|
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr hr)) (norm_nonneg A)

/-- Frobenius-to-spectral norm bridge for differences of rank-`p` truncated SVDs: since each
truncated SVD has rank at most `p`, their difference has rank at most `2p`, yielding
`frobNorm (B.truncatedSVD p - A.truncatedSVD p) ≤ √(2p) * ‖B.truncatedSVD p - A.truncatedSVD p‖`.
-/
theorem frobNorm_truncatedSVD_sub_le (A B : Matrix (Fin n) (Fin n) 𝕜) (p : ℕ) :
    frobNorm (B.truncatedSVD p - A.truncatedSVD p) ≤
      Real.sqrt (2 * (p : ℝ)) * ‖B.truncatedSVD p - A.truncatedSVD p‖ := by
  have hrank : (B.truncatedSVD p - A.truncatedSVD p).rank ≤ 2 * p := by
    rw [sub_eq_add_neg]
    calc (B.truncatedSVD p + -A.truncatedSVD p).rank
        ≤ (B.truncatedSVD p).rank + (-A.truncatedSVD p).rank := Matrix.rank_add_le _ _
      _ = (B.truncatedSVD p).rank + (A.truncatedSVD p).rank := by rw [Matrix.rank_neg]
      _ ≤ p + p := add_le_add (B.rank_truncatedSVD_le p) (A.rank_truncatedSVD_le p)
      _ = 2 * p := (two_mul p).symm
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    frobNorm_le_sqrt_mul_l2_opNorm_of_rank_le (B.truncatedSVD p - A.truncatedSVD p) hrank

/-- Reverse triangle inequality bounding the reconstruction-error shift
`|‖B.truncatedSVD p - A‖ - ‖A.truncatedSVD p - A‖|` by the spectral perturbation
`‖B.truncatedSVD p - A.truncatedSVD p‖`. -/
theorem abs_reconError_sub_le (A B : Matrix (Fin n) (Fin n) 𝕜) (p : ℕ) :
    |‖B.truncatedSVD p - A‖ - ‖A.truncatedSVD p - A‖| ≤
      ‖B.truncatedSVD p - A.truncatedSVD p‖ := by
  simpa only [sub_sub_sub_cancel_right] using
    abs_norm_sub_norm_le (B.truncatedSVD p - A) (A.truncatedSVD p - A)

/-- Reverse triangle inequality in the residual `‖A - A_p‖ - ‖A - B_p‖` convention. -/
theorem abs_changeInError_le (A B : Matrix (Fin n) (Fin n) 𝕜) (p : ℕ) :
    |‖A - A.truncatedSVD p‖ - ‖A - B.truncatedSVD p‖| ≤
      ‖B.truncatedSVD p - A.truncatedSVD p‖ := by
  rw [norm_sub_rev A (A.truncatedSVD p), norm_sub_rev A (B.truncatedSVD p), abs_sub_comm]
  exact abs_reconError_sub_le A B p

end SpectralFrobeniusComparison

end FrobeniusAndRankBridges

section RankOneRotationMetrics

open scoped Matrix.Norms.L2Operator

/-- Base rank-one diagonal projection matrix `diag(1, 0)` in `ℝ^{2 × 2}`. -/
def rankOneBaseMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 0]

/-- Definitional formula for `rankOneBaseMat`. -/
theorem rankOneBaseMat_def : rankOneBaseMat = Matrix.diagonal ![1, 0] := by rfl

/-- Planar rotation matrix `R_θ = [[cos θ, -sin θ], [sin θ, cos θ]]` in `ℝ^{2 × 2}`. -/
noncomputable def rotMat2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => Real.cos θ
    | 0, 1 => -Real.sin θ
    | 1, 0 => Real.sin θ
    | 1, 1 => Real.cos θ

/-- Definitional formula for `rotMat2`. -/
theorem rotMat2_def (θ : ℝ) :
    rotMat2 θ = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => Real.cos θ
      | 0, 1 => -Real.sin θ
      | 1, 0 => Real.sin θ
      | 1, 1 => Real.cos θ := by rfl

/-- Top-left entry `(0, 0)` of `rotMat2 θ`. -/
@[simp] theorem rotMat2_zero_zero (θ : ℝ) : rotMat2 θ 0 0 = Real.cos θ := by rfl

/-- Top-right entry `(0, 1)` of `rotMat2 θ`. -/
@[simp] theorem rotMat2_zero_one (θ : ℝ) : rotMat2 θ 0 1 = -Real.sin θ := by rfl

/-- Bottom-left entry `(1, 0)` of `rotMat2 θ`. -/
@[simp] theorem rotMat2_one_zero (θ : ℝ) : rotMat2 θ 1 0 = Real.sin θ := by rfl

/-- Bottom-right entry `(1, 1)` of `rotMat2 θ`. -/
@[simp] theorem rotMat2_one_one (θ : ℝ) : rotMat2 θ 1 1 = Real.cos θ := by rfl

/-- At `θ = 0`, `rotMat2 0` is the `2 × 2` identity matrix. -/
@[simp]
theorem rotMat2_zero : rotMat2 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Negating the rotation angle transposes `rotMat2`. -/
theorem rotMat2_neg (θ : ℝ) : rotMat2 (-θ) = (rotMat2 θ)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Orthogonality relation `(rotMat2 θ)ᵀ * rotMat2 θ = 1`. -/
theorem rotMat2_transpose_mul_self (θ : ℝ) : (rotMat2 θ)ᵀ * rotMat2 θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Orthogonality relation `rotMat2 θ * (rotMat2 θ)ᵀ = 1`. -/
theorem rotMat2_mul_transpose_self (θ : ℝ) : rotMat2 θ * (rotMat2 θ)ᵀ = 1 := by
  simpa only [rotMat2_neg, Matrix.transpose_transpose] using rotMat2_transpose_mul_self (-θ)

/-- Rotated rank-one projection matrix `R_θ diag(1, 0) R_θᵀ` in `ℝ^{2 × 2}`. -/
noncomputable def rotatedRankOneMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rotMat2 θ * rankOneBaseMat * (rotMat2 θ)ᵀ

/-- Definitional formula for `rotatedRankOneMat`. -/
theorem rotatedRankOneMat_def (θ : ℝ) :
    rotatedRankOneMat θ = rotMat2 θ * rankOneBaseMat * (rotMat2 θ)ᵀ := by rfl

/-- At `θ = 0`, `rotatedRankOneMat 0` coincides with `rankOneBaseMat`. -/
@[simp]
theorem rotatedRankOneMat_zero : rotatedRankOneMat 0 = rankOneBaseMat := by
  simp [rotatedRankOneMat_def]

/-- Isotropic-floor rank-one rotated perturbation `I_2 + ε R_θ diag(1, 0) R_θᵀ` in `ℝ^{2 × 2}`. -/
noncomputable def isotropicPertMat (ε θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ) + ε • rotatedRankOneMat θ

/-- Definitional formula for `isotropicPertMat`. -/
theorem isotropicPertMat_def (ε θ : ℝ) :
    isotropicPertMat ε θ = (1 : Matrix (Fin 2) (Fin 2) ℝ) + ε • rotatedRankOneMat θ := by rfl

private lemma norm_toEuclideanLin_rotMat2 (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖(rotMat2 θ).toEuclideanLin x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rotMat2_zero_zero, rotMat2_zero_one,
    rotMat2_one_zero, rotMat2_one_one]
  calc (Real.cos θ * x.ofLp 0 + -Real.sin θ * x.ofLp 1) ^ 2 +
        (Real.sin θ * x.ofLp 0 + Real.cos θ * x.ofLp 1) ^ 2
      = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by ring
    _ = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by rw [Real.sin_sq_add_cos_sq, one_mul]

private lemma l2_opNorm_rotMat2_conj_le (θ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖rotMat2 θ * M * (rotMat2 θ)ᵀ‖ ≤ ‖M‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hact : (rotMat2 θ * M * (rotMat2 θ)ᵀ).toEuclideanLin x =
      (rotMat2 θ).toEuclideanLin (M.toEuclideanLin ((rotMat2 (-θ)).toEuclideanLin x)) := by
    rw [rotMat2_neg]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [Matrix.toEuclideanCLM_apply, hact, norm_toEuclideanLin_rotMat2]
  calc ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M) ((rotMat2 (-θ)).toEuclideanLin x)‖
      ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M‖ *
          ‖(rotMat2 (-θ)).toEuclideanLin x‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M‖ * ‖x‖ := by
          rw [norm_toEuclideanLin_rotMat2]

private lemma l2_opNorm_rotMat2_conj (θ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖rotMat2 θ * M * (rotMat2 θ)ᵀ‖ = ‖M‖ := by
  refine le_antisymm (l2_opNorm_rotMat2_conj_le θ M) ?_
  have hinv : rotMat2 (-θ) * (rotMat2 θ * M * (rotMat2 θ)ᵀ) * (rotMat2 (-θ))ᵀ = M := by
    rw [rotMat2_neg, Matrix.transpose_transpose]
    calc (rotMat2 θ)ᵀ * (rotMat2 θ * M * (rotMat2 θ)ᵀ) * rotMat2 θ
        = ((rotMat2 θ)ᵀ * rotMat2 θ) * M * ((rotMat2 θ)ᵀ * rotMat2 θ) := by
            simp only [Matrix.mul_assoc]
      _ = M := by rw [rotMat2_transpose_mul_self, one_mul, mul_one]
  simpa only [hinv] using l2_opNorm_rotMat2_conj_le (-θ) (rotMat2 θ * M * (rotMat2 θ)ᵀ)

private lemma l2_opNorm_diagonal_two (a b : ℝ) :
    ‖(Matrix.diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ)‖ = max |a| |b| := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
  refine le_antisymm ?_ ?_
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (abs_nonneg a)) fun x ↦ ?_
    have hsq : ‖D.toEuclideanLin x‖ ^ 2 ≤ (max |a| |b| * ‖x‖) ^ 2 := by
      have ha : a ^ 2 ≤ max |a| |b| ^ 2 := by
        rw [← sq_abs a]
        exact pow_le_pow_left₀ (abs_nonneg a) (le_max_left _ _) 2
      have hb : b ^ 2 ≤ max |a| |b| ^ 2 := by
        rw [← sq_abs b]
        exact pow_le_pow_left₀ (abs_nonneg b) (le_max_right _ _) 2
      simp only [D, mul_pow, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
        Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    have hrhs : 0 ≤ max |a| |b| * ‖x‖ :=
      mul_nonneg (le_max_of_le_left (abs_nonneg a)) (norm_nonneg x)
    exact (abs_le_of_sq_le_sq' hsq hrhs).2
  · refine max_le ?_ ?_
    · simpa [D] using Matrix.norm_apply_le_l2_opNorm D 0 0
    · simpa [D] using Matrix.norm_apply_le_l2_opNorm D 1 1

private noncomputable def rotVec0 (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private noncomputable def rotVec1 (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

private noncomputable def rotBasis2 (θ : ℝ) :
    OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![rotVec0 θ, rotVec1 θ]
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> fin_cases j <;>
      simp [v, rotVec0, rotVec1, dotProduct, Fin.sum_univ_two]
    · linear_combination Real.sin_sq_add_cos_sq θ
    · ring
    · ring
    · linear_combination Real.sin_sq_add_cos_sq θ
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    simp [finrank_euclideanSpace]
  refine OrthonormalBasis.mk hon ?_
  have hb := (basisOfLinearIndependentOfCardEqFinrank hon.linearIndependent hcard).span_eq
  rw [coe_basisOfLinearIndependentOfCardEqFinrank] at hb
  rw [hb]

private lemma outerMatrix_rotVec0_eq_rotatedRankOneMat (θ : ℝ) :
    outerMatrix (rotVec0 θ) (rotVec0 θ) = rotatedRankOneMat θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [outerMatrix_apply, rotVec0, rotatedRankOneMat_def, rankOneBaseMat_def,
      Matrix.mul_apply, Fin.sum_univ_two]

private lemma rotMat2_conj_diagonal_posSemidef {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (θ : ℝ) :
    (rotMat2 θ * Matrix.diagonal ![a, b] * (rotMat2 θ)ᵀ).PosSemidef := by
  have hD : (Matrix.diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp [ha, hb]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    Matrix.mul_assoc] using hD.conjTranspose_mul_mul_same (rotMat2 θ)ᵀ

private lemma rotMat2_conj_diagonal_truncatedSVD_one {a b : ℝ} (hb0 : 0 ≤ b) (hba : b < a)
    (θ : ℝ) :
    (rotMat2 θ * Matrix.diagonal ![a, b] * (rotMat2 θ)ᵀ).truncatedSVD 1 =
      a • rotatedRankOneMat θ := by
  let M := rotMat2 θ * Matrix.diagonal ![a, b] * (rotMat2 θ)ᵀ
  have ha0 : 0 ≤ a := hb0.trans hba.le
  have hM : M.IsHermitian := (rotMat2_conj_diagonal_posSemidef ha0 hb0 θ).isHermitian
  let u := rotBasis2 θ
  have hμ : Antitone (![a, b] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [hba.le] at hij ⊢
  have hu_act : ∀ k : Fin 2, M.toEuclideanLin (u k) = (![a, b] k : ℝ) • u k := fun k ↦ by
    fin_cases k
    · ext idx
      fin_cases idx <;>
        simp [M, u, rotBasis2, rotVec0, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination a * Real.cos θ * Real.sin_sq_add_cos_sq θ
      · linear_combination a * Real.sin θ * Real.sin_sq_add_cos_sq θ
    · ext idx
      fin_cases idx <;>
        simp [M, u, rotBasis2, rotVec1, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination -(b * Real.sin θ) * Real.sin_sq_add_cos_sq θ
      · linear_combination b * Real.cos θ * Real.sin_sq_add_cos_sq θ
  have heig : ∀ k : Fin 2, eigval hM k = ![a, b] k :=
    eigval_eq_of_eigenbasis hM u hμ hu_act
  have hu_ord : IsOrderedEigenbasis hM u := by
    rw [isOrderedEigenbasis_iff]
    intro k
    rw [heig k]
    exact hu_act k
  let S : Finset (Fin 2) := {0}
  have hsep : ∀ i ∈ S, ∀ j ∉ S, |eigval hM j| < |eigval hM i| := by
    intro i hi j hj
    fin_cases i
    · fin_cases j
      · exact (hj (Finset.mem_singleton_self 0)).elim
      · have h0 : eigval hM 0 = a := heig 0
        have h1 : eigval hM 1 = b := heig 1
        change |eigval hM 1| < |eigval hM 0|
        rw [h0, h1, abs_of_nonneg ha0, abs_of_nonneg hb0]
        exact hba
    · simp [S] at hi
  rw [truncatedSVD_eq_spectralSubsum_of_gap hM hu_ord (Finset.card_singleton 0) hsep,
    spectralSubsum_def, Finset.sum_singleton, heig 0]
  have hu0 : u 0 = rotVec0 θ := by simp [u, rotBasis2]
  simp [hu0, outerMatrix_rotVec0_eq_rotatedRankOneMat]

private noncomputable def sinReflMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => -Real.sin θ
    | 0, 1 => Real.cos θ
    | 1, 0 => Real.cos θ
    | 1, 1 => Real.sin θ

private lemma rotatedRankOneMat_sub_rankOneBaseMat_eq (θ : ℝ) :
    rotatedRankOneMat θ - rankOneBaseMat = Real.sin θ • sinReflMat θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotatedRankOneMat_def, rankOneBaseMat_def, sinReflMat, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma l2_opNorm_sinReflMat (θ : ℝ) : ‖sinReflMat θ‖ = 1 := by
  have hnorm_vec : ∀ x : EuclideanSpace ℝ (Fin 2), ‖(sinReflMat θ).toEuclideanLin x‖ = ‖x‖ := by
    intro x
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, sinReflMat, Matrix.of_apply]
    calc (-Real.sin θ * x.ofLp 0 + Real.cos θ * x.ofLp 1) ^ 2 +
          (Real.cos θ * x.ofLp 0 + Real.sin θ * x.ofLp 1) ^ 2
        = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by ring
      _ = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by rw [Real.sin_sq_add_cos_sq, one_mul]
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [Matrix.toEuclideanCLM_apply, hnorm_vec, one_mul]
  · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hle := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (sinReflMat θ)).le_opNorm e₀
    rw [Matrix.toEuclideanCLM_apply, hnorm_vec, he₀, mul_one] at hle
    exact hle

private lemma frobNorm_sinReflMat (θ : ℝ) : frobNorm (sinReflMat θ) = Real.sqrt 2 := by
  rw [frobNorm_eq_sqrt_sum_norm_sq]
  congr 1
  simp only [Fin.sum_univ_two, sinReflMat, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- `rankOneBaseMat` is positive semidefinite. -/
theorem posSemidef_rankOneBaseMat : rankOneBaseMat.PosSemidef := by
  rw [rankOneBaseMat_def]
  simpa only [rotMat2_zero, Matrix.transpose_one, one_mul, mul_one] using
    rotMat2_conj_diagonal_posSemidef zero_le_one le_rfl 0

/-- Every rotated rank-one projection `rotatedRankOneMat θ` is positive semidefinite. -/
theorem posSemidef_rotatedRankOneMat (θ : ℝ) : (rotatedRankOneMat θ).PosSemidef := by
  rw [rotatedRankOneMat_def, rankOneBaseMat_def]
  exact rotMat2_conj_diagonal_posSemidef zero_le_one le_rfl θ

/-- The rank-`1` truncated SVD of `rankOneBaseMat` equals `rankOneBaseMat`. -/
@[simp]
theorem truncatedSVD_one_rankOneBaseMat : rankOneBaseMat.truncatedSVD 1 = rankOneBaseMat := by
  conv_lhs => rw [rankOneBaseMat_def]
  simpa only [rotMat2_zero, Matrix.transpose_one, one_mul, mul_one, rotatedRankOneMat_zero,
    one_smul] using rotMat2_conj_diagonal_truncatedSVD_one le_rfl zero_lt_one 0

/-- The rank-`1` truncated SVD of `rotatedRankOneMat θ` equals `rotatedRankOneMat θ`. -/
@[simp]
theorem truncatedSVD_one_rotatedRankOneMat (θ : ℝ) :
    (rotatedRankOneMat θ).truncatedSVD 1 = rotatedRankOneMat θ := by
  simpa only [rotatedRankOneMat_def, rankOneBaseMat_def, one_smul] using
    rotMat2_conj_diagonal_truncatedSVD_one le_rfl zero_lt_one θ

/-- Exact spectral distance `‖rotatedRankOneMat θ - rankOneBaseMat‖ = |sin θ|`. -/
theorem l2_opNorm_rotatedRankOneMat_sub_rankOneBaseMat (θ : ℝ) :
    ‖rotatedRankOneMat θ - rankOneBaseMat‖ = |Real.sin θ| := by
  rw [rotatedRankOneMat_sub_rankOneBaseMat_eq, norm_smul, Real.norm_eq_abs,
    l2_opNorm_sinReflMat, mul_one]

/-- Exact Frobenius distance `frobNorm (rotatedRankOneMat θ - rankOneBaseMat) = √2 * |sin θ|`. -/
theorem frobNorm_rotatedRankOneMat_sub_rankOneBaseMat (θ : ℝ) :
    frobNorm (rotatedRankOneMat θ - rankOneBaseMat) = Real.sqrt 2 * |Real.sin θ| := by
  rw [rotatedRankOneMat_sub_rankOneBaseMat_eq, frobNorm_real_smul, frobNorm_sinReflMat, mul_comm]

/-- Complete metric identities for the rank-one planar rotation family `rankOneBaseMat` and
`rotatedRankOneMat θ`: both matrices are positive semidefinite and fixed by `truncatedSVD 1`,
their individual rank-one residuals vanish, their spectral and Frobenius subspace drifts equal
`|sin θ|` and `√2 * |sin θ|`, and the cross-residual `‖A - B_1‖` equals `|sin θ|`. -/
theorem example_rankOne_rotation_metrics (θ : ℝ) :
    (rankOneBaseMat.PosSemidef ∧ (rotatedRankOneMat θ).PosSemidef) ∧
      (rankOneBaseMat.truncatedSVD 1 = rankOneBaseMat ∧
        (rotatedRankOneMat θ).truncatedSVD 1 = rotatedRankOneMat θ) ∧
      (‖rankOneBaseMat - rankOneBaseMat.truncatedSVD 1‖ = 0 ∧
        ‖rotatedRankOneMat θ - (rotatedRankOneMat θ).truncatedSVD 1‖ = 0) ∧
      ‖(rotatedRankOneMat θ).truncatedSVD 1 - rankOneBaseMat.truncatedSVD 1‖ = |Real.sin θ| ∧
      frobNorm ((rotatedRankOneMat θ).truncatedSVD 1 - rankOneBaseMat.truncatedSVD 1) =
        Real.sqrt 2 * |Real.sin θ| ∧
      ‖rankOneBaseMat - (rotatedRankOneMat θ).truncatedSVD 1‖ = |Real.sin θ| := by
  refine ⟨⟨posSemidef_rankOneBaseMat, posSemidef_rotatedRankOneMat θ⟩,
    ⟨truncatedSVD_one_rankOneBaseMat, truncatedSVD_one_rotatedRankOneMat θ⟩,
    ⟨by simp, by simp⟩, ?_, ?_, ?_⟩
  · simpa using l2_opNorm_rotatedRankOneMat_sub_rankOneBaseMat θ
  · simpa using frobNorm_rotatedRankOneMat_sub_rankOneBaseMat θ
  · rw [truncatedSVD_one_rotatedRankOneMat, norm_sub_rev]
    exact l2_opNorm_rotatedRankOneMat_sub_rankOneBaseMat θ

/-- Quarter-turn (`θ = π / 2`) counterexample on `rankOneBaseMat = diag(1, 0)`: the cross-residual
`‖rankOneBaseMat - (rotatedRankOneMat (π / 2)).truncatedSVD 1‖` equals `1 ≠ 0`, and the resulting
change-in-error equals `1` rather than `0`. -/
theorem counterexample_example_utility_metrics_pi_div_two :
    ‖rankOneBaseMat - (rotatedRankOneMat (Real.pi / 2)).truncatedSVD 1‖ = 1 ∧
      ‖rankOneBaseMat - (rotatedRankOneMat (Real.pi / 2)).truncatedSVD 1‖ ≠ 0 ∧
      |‖rankOneBaseMat - rankOneBaseMat.truncatedSVD 1‖ -
        ‖rankOneBaseMat - (rotatedRankOneMat (Real.pi / 2)).truncatedSVD 1‖| = 1 := by
  have hcross : ‖rankOneBaseMat - (rotatedRankOneMat (Real.pi / 2)).truncatedSVD 1‖ = 1 := by
    rw [(example_rankOne_rotation_metrics (Real.pi / 2)).2.2.2.2.2, Real.sin_pi_div_two, abs_one]
  refine ⟨hcross, ?_, ?_⟩
  · rw [hcross]; exact one_ne_zero
  · rw [truncatedSVD_one_rankOneBaseMat, sub_self, norm_zero, hcross]
    norm_num

private lemma isotropicPertMat_eq_rotMat2_conj (ε θ : ℝ) :
    isotropicPertMat ε θ = rotMat2 θ * Matrix.diagonal ![1 + ε, 1] * (rotMat2 θ)ᵀ := by
  have hdiag : (Matrix.diagonal ![1 + ε, 1] : Matrix (Fin 2) (Fin 2) ℝ) =
      1 + ε • rankOneBaseMat := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rankOneBaseMat_def]
  rw [hdiag, Matrix.mul_add, Matrix.add_mul, mul_one, rotMat2_mul_transpose_self,
    Matrix.mul_smul, Matrix.smul_mul, ← rotatedRankOneMat_def, ← isotropicPertMat_def]

private lemma l2_opNorm_one_sub_truncatedSVD_one :
    ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 : Matrix (Fin 2) (Fin 2) ℝ).truncatedSVD 1‖ = 1 := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hpsd : I₂.PosSemidef := Matrix.PosSemidef.one
  rw [l2_opNorm_sub_truncatedSVD_eq_singVal, singVal_eq_eigval_of_posSemidef hpsd (by decide)]
  let u := EuclideanSpace.basisFun (Fin 2) ℝ
  have hμ : Antitone (fun _ : Fin 2 ↦ (1 : ℝ)) := fun _ _ _ ↦ le_rfl
  have hu : ∀ i : Fin 2, I₂.toEuclideanLin (u i) = ((1 : ℝ) : ℝ) • u i := fun i ↦ by
    simp [I₂, Matrix.toEuclideanLin]
  exact eigval_eq_of_eigenbasis hpsd.isHermitian u hμ hu ⟨1, by decide⟩

/-- Sharp isotropic-floor repair for planar rank-one subspace rotation: relative to the isotropic
positive-semidefinite reference `I_2 = (1 : Matrix (Fin 2) (Fin 2) ℝ)`, the perturbed family
`isotropicPertMat ε θ = I_2 + ε R_θ diag(1, 0) R_θᵀ` (`0 < ε ≤ 1`) is positive semidefinite with
unique best rank-`1` approximation `(1 + ε) • rotatedRankOneMat θ`, achieves constant residual
`‖I_2 - I_2.truncatedSVD 1‖ = ‖I_2 - (isotropicPertMat ε θ).truncatedSVD 1‖ = 1` and identically
zero change-in-error for every rotation angle `θ`, while exhibiting spectral drift
`(1 + ε) * |sin θ|` and Frobenius drift `(1 + ε) * √2 * |sin θ|` relative to `θ = 0`. -/
theorem repaired_isotropic_rotation_zero_recon_change {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (θ : ℝ) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      (isotropicPertMat ε θ).PosSemidef ∧
      (isotropicPertMat ε θ).truncatedSVD 1 = (1 + ε) • rotatedRankOneMat θ ∧
      (‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 : Matrix (Fin 2) (Fin 2) ℝ).truncatedSVD 1‖ = 1 ∧
        ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - (isotropicPertMat ε θ).truncatedSVD 1‖ = 1) ∧
      |‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 : Matrix (Fin 2) (Fin 2) ℝ).truncatedSVD 1‖ -
        ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - (isotropicPertMat ε θ).truncatedSVD 1‖| = 0 ∧
      ‖(isotropicPertMat ε θ).truncatedSVD 1 - (isotropicPertMat ε 0).truncatedSVD 1‖ =
        (1 + ε) * |Real.sin θ| ∧
      frobNorm ((isotropicPertMat ε θ).truncatedSVD 1 - (isotropicPertMat ε 0).truncatedSVD 1) =
        (1 + ε) * Real.sqrt 2 * |Real.sin θ| := by
  have hpsd_pert : (isotropicPertMat ε θ).PosSemidef := by
    rw [isotropicPertMat_eq_rotMat2_conj]
    exact rotMat2_conj_diagonal_posSemidef (by linarith) zero_le_one θ
  have hsvd_θ : (isotropicPertMat ε θ).truncatedSVD 1 = (1 + ε) • rotatedRankOneMat θ := by
    rw [isotropicPertMat_eq_rotMat2_conj]
    exact rotMat2_conj_diagonal_truncatedSVD_one zero_le_one (by linarith) θ
  have hsvd_0 : (isotropicPertMat ε 0).truncatedSVD 1 = (1 + ε) • rankOneBaseMat := by
    rw [isotropicPertMat_eq_rotMat2_conj, rotMat2_conj_diagonal_truncatedSVD_one zero_le_one
      (by linarith) 0, rotatedRankOneMat_zero]
  have hres_θ : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - (isotropicPertMat ε θ).truncatedSVD 1‖ = 1 := by
    rw [hsvd_θ]
    have hdiff : (1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 + ε) • rotatedRankOneMat θ =
        rotMat2 θ * Matrix.diagonal ![-ε, 1] * (rotMat2 θ)ᵀ := by
      have hdiag : (Matrix.diagonal ![-ε, 1] : Matrix (Fin 2) (Fin 2) ℝ) =
          1 - (1 + ε) • rankOneBaseMat := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [rankOneBaseMat_def]
      rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, mul_one, rotMat2_mul_transpose_self,
        Matrix.mul_smul, Matrix.smul_mul, ← rotatedRankOneMat_def]
    rw [hdiff, l2_opNorm_rotMat2_conj, l2_opNorm_diagonal_two, abs_neg,
      abs_of_pos hε0, abs_one, max_eq_right hε1]
  have h1pos : 0 ≤ 1 + ε := by linarith
  refine ⟨Matrix.PosSemidef.one, hpsd_pert, hsvd_θ,
    ⟨l2_opNorm_one_sub_truncatedSVD_one, hres_θ⟩, ?_, ?_, ?_⟩
  · rw [l2_opNorm_one_sub_truncatedSVD_one, hres_θ, sub_self, abs_zero]
  · rw [hsvd_θ, hsvd_0, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1pos,
      l2_opNorm_rotatedRankOneMat_sub_rankOneBaseMat]
  · rw [hsvd_θ, hsvd_0, ← smul_sub, frobNorm_real_smul, abs_of_nonneg h1pos,
      frobNorm_rotatedRankOneMat_sub_rankOneBaseMat, mul_assoc]

end RankOneRotationMetrics

end Papers.arxiv_2510_25670
