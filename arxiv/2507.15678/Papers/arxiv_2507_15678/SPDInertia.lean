module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Mohamed Aboussalah, Abdessalam
   Ed-dib, "GeoHNNs: Geometric Hamiltonian Neural Networks", arXiv:2507.15678 (v1),
   https://arxiv.org/abs/2507.15678. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2507_15678.LagrangianHamiltonian

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Symmetric Positive Definite Inertia Geometry and GeoHNN Parameterizations

This module formalizes in Lean with standard Lean axioms the Riemannian geometry of symmetric
positive definite (SPD) inertia matrices, affine-invariant metric (AIM) properties, and the
GeoHNN inertia and Hamiltonian model from Section 3.1 of Aboussalah and Ed-dib,
*GeoHNNs: Geometric Hamiltonian Neural Networks* (`arXiv:2507.15678v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2507_15678`:
* `isSymm_symmetrizedInertia`, `isHermitian_symmetrizedPart`,
  `posDef_symmetrizedInertia_iff_minEigenvalue`, `posDef_symmetrizedInertia_of_minEigenvalue_lt`,
  `posDef_symmetrizedInertia_of_posSemidef`, `not_posDef_symmetrizedInertia_counterexample`:
  Euclidean symmetrization, exact spectral threshold `-λ_min < ε`, and negative-definite
  counterexample.
* `posDef_choleskyInertia`, `posDef_choleskyInertia_of_lowerTriangular`,
  `exists_cholesky_midpoint_det_gt_one`: Cholesky outer-product SPD guarantees and determinant
  swelling effect vs. unit-determinant AIM geodesic midpoint.
* `aim_dist_congr`, `aim_dist_inv`, `posDef_spdExpMatrix`, `spdExpMap_zero_isSymm`,
  `dist_spdExpMap_basepoint`, `dist_spdExpMap_one`, `dist_spdExpMap_smul_basepoint`,
  `geodesic_spdExpMap_eq`, `hasDerivAt_spdExpMap_zero`, `geodesic_spdExpMap_speed`,
  `traceMetric_spdExpMap_tangent`: Affine Invariant Metric properties and SPD exponential map
  geodesic / tangent-velocity characterization.
* `geoHNNInertia`, `geoHNNInertia_mul_inverseInertia`, `geoHNNInverseInertia_mul_inertia`,
  `geoHNNHamiltonian_zero_lt_of_ne_zero`, `geoHNNHamiltonian_legendre`,
  `contMDiff_geoHNNInverseInertia`, `contMDiff_geoHNNInertia`,
  `contMDiff_geoHNNCotangentHamiltonian`, `geoHNNRiemannianMetric`,
  `geoHNNCotangentHamiltonian_eq_mechanicalHamiltonian`,
  `geoHNNCotangentHamiltonian_conserved_along_ivp`, `isMIntegralCurve_geoHNN_legendre_iff`,
  `riemannianGeoHNNHamiltonian`, `riemannianGeoHNNHamiltonian_eq_mechanicalHamiltonian`,
  `contMDiff_riemannianGeoHNNHamiltonian`, `riemannianGeoHNNHamiltonian_conserved_along_ivp`:
  GeoHNN inertia, smoothness, Riemannian metric, Legendre duality, and Hamiltonian conservation.

## Source correspondence

* `Project/Sections/methodology.tex:4--52`: Section 3.1 on SPD inertia parameterizations
  (Euclidean symmetrization, Cholesky factorization, Affine Invariant Metric, SPD exponential map,
  inertia and potential energy networks, and GeoHNN Hamiltonian).

## Formalization Notes

* Symmetrization (`Project/Sections/methodology.tex:10--12`): `½(M + Mᵀ) + ε I` is SPD if and
  only if `ε > -λ_min(½(M + Mᵀ))` (`posDef_symmetrizedInertia_iff_minEigenvalue`); requiring only
  `ε > 0` fails for `M = -4 I₂`, `ε = 1` (`not_posDef_symmetrizedInertia_counterexample`), and
  succeeds when `½(M + Mᵀ)` is positive semidefinite (`posDef_symmetrizedInertia_of_posSemidef`).
-/

public section

namespace Papers.arxiv_2507_15678

open Matrix
open scoped MatrixOrder

/-! ### 1. Symmetrization, Cholesky Factorization, and Swelling Effect -/

section InertiaParameterizations
/-- The Euclidean symmetrization `½(A + Aᵀ) + ε I` is symmetric for every `A` and `ε`. -/
theorem isSymm_symmetrizedInertia {n : Type*} [DecidableEq n] (A : Matrix n n ℝ) (ε : ℝ) :
    (symmetrizedInertia A ε).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, Matrix.one_apply, add_comm, eq_comm]
/-- The symmetric part `½(A + Aᵀ)` of any real square matrix `A` is Hermitian. -/
theorem isHermitian_symmetrizedPart {n : Type*} (A : Matrix n n ℝ) :
    ((2⁻¹ : ℝ) • (A + Aᵀ)).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext i j; simp [add_comm, mul_add]
/-- Exact spectral threshold for Euclidean symmetrization: `½(A + Aᵀ) + ε I` is SPD if and
only if `ε > -λ_min(½(A + Aᵀ))`. -/
theorem posDef_symmetrizedInertia_iff_minEigenvalue {n : Type*} [Fintype n] [Nonempty n]
    [DecidableEq n] (A : Matrix n n ℝ) (ε : ℝ)
    (hSymm : ((2⁻¹ : ℝ) • (A + Aᵀ)).IsHermitian := isHermitian_symmetrizedPart A) :
    (symmetrizedInertia A ε).PosDef ↔ -hSymm.minEigenvalue < ε := by
  have hHerm : (symmetrizedInertia A ε).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmetrizedInertia A ε)
  constructor
  · intro hPos
    obtain ⟨i, hi⟩ := hSymm.isLeast_range_eigenvalues_minEigenvalue.1
    let v : EuclideanSpace ℝ n := hSymm.eigenvectorBasis i
    let x : n → ℝ := v.ofLp
    have hv_norm : ‖v‖ = 1 := hSymm.eigenvectorBasis.orthonormal.norm_eq_one i
    have hx_ne : x ≠ 0 := fun hx0 ↦ by
      have hv0 : v = 0 := WithLp.ofLp_injective 2 hx0
      rw [hv0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
    have hx_dot : x ⬝ᵥ x = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [x, dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
    have hmul : ((2⁻¹ : ℝ) • (A + Aᵀ)).mulVec x = hSymm.minEigenvalue • x := by
      have h1 := hSymm.mulVec_eigenvectorBasis i
      rw [hi] at h1; exact h1
    have hpos_eval := hPos.dotProduct_mulVec_pos hx_ne
    have heval : star x ⬝ᵥ (symmetrizedInertia A ε).mulVec x = hSymm.minEigenvalue + ε := by
      rw [symmetrizedInertia_def, add_mulVec, smul_mulVec ε (1 : Matrix n n ℝ) x, one_mulVec, hmul,
        dotProduct_add, star_trivial, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hx_dot]
      ring
    linarith
  · intro hε
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hxdot : 0 < x ⬝ᵥ x := lt_of_lt_of_le (sq_pos_iff.mpr hi) <| by
      simpa [dotProduct, sq] using Finset.single_le_sum (f := fun j ↦ x j ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hmin := hSymm.minEigenvalue_mul_dotProduct_le x
    have heval : star x ⬝ᵥ (symmetrizedInertia A ε).mulVec x =
        x ⬝ᵥ ((2⁻¹ : ℝ) • (A + Aᵀ)).mulVec x + ε * (x ⬝ᵥ x) := by
      rw [symmetrizedInertia_def, add_mulVec, smul_mulVec ε (1 : Matrix n n ℝ) x, one_mulVec,
        dotProduct_add, star_trivial, dotProduct_smul, smul_eq_mul]
    nlinarith
/-- Sufficiency form of `posDef_symmetrizedInertia_iff_minEigenvalue`: if `-λ_min < ε`, then
`½(A + Aᵀ) + ε I` is SPD. -/
theorem posDef_symmetrizedInertia_of_minEigenvalue_lt {n : Type*} [Fintype n] [Nonempty n]
    [DecidableEq n] {A : Matrix n n ℝ} {ε : ℝ}
    {hSymm : ((2⁻¹ : ℝ) • (A + Aᵀ)).IsHermitian} (hε : -hSymm.minEigenvalue < ε) :
    (symmetrizedInertia A ε).PosDef :=
  (posDef_symmetrizedInertia_iff_minEigenvalue A ε hSymm).mpr hε
/-- When `½(A + Aᵀ)` is positive semidefinite and `ε > 0`, `½(A + Aᵀ) + ε I` is SPD. -/
theorem posDef_symmetrizedInertia_of_posSemidef {n : Type*} [DecidableEq n] {A : Matrix n n ℝ}
    {ε : ℝ} (hA : ((2⁻¹ : ℝ) • (A + Aᵀ)).PosSemidef) (hε : 0 < ε) :
    (symmetrizedInertia A ε).PosDef := by
  rw [symmetrizedInertia_def, add_comm]; exact (Matrix.PosDef.one.smul hε).add_posSemidef hA
/-- Counterexample showing `½(A + Aᵀ) + ε I` is not SPD for `A = -4 I` on `ℝ²` and `ε = 1 > 0`. -/
theorem not_posDef_symmetrizedInertia_counterexample : (0 : ℝ) < 1 ∧
    ¬ (symmetrizedInertia ((-4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1).PosDef := by
  refine ⟨zero_lt_one, fun hPos ↦ ?_⟩
  have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num at this
  have hEval : star (![1, 0] : Fin 2 → ℝ) ⬝ᵥ
      (symmetrizedInertia ((-4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1).mulVec ![1, 0] = -3 := by
    simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct]; norm_num
  linarith [hPos.dotProduct_mulVec_pos hv]
private lemma posDef_choleskyInertia_of_det_ne_zero {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hDet : L.det ≠ 0) : (choleskyInertia L).PosDef := by
  rw [choleskyInertia_def]
  have hU := (isUnit_iff_isUnit_det Lᵀ).mpr (by rw [det_transpose]; exact Ne.isUnit hDet)
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    PosDef.conjTranspose_mul_self Lᵀ (mulVec_injective_of_isUnit hU)
/-- For any triangular matrix `L` on `Fin d` with nonzero diagonal entries, `L Lᵀ` is SPD. -/
theorem posDef_choleskyInertia {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hTri : L.BlockTriangular id) (hDiag : ∀ i, L i i ≠ 0) : (choleskyInertia L).PosDef :=
  posDef_choleskyInertia_of_det_ne_zero <| by
    rw [det_of_isUpperTriangular hTri]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hDiag i
/-- Lower-triangular counterpart of `posDef_choleskyInertia` (`L i j = 0` for `i < j`). -/
theorem posDef_choleskyInertia_of_lowerTriangular {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hLower : L.BlockTriangular OrderDual.toDual) (hDiag : ∀ i, L i i ≠ 0) :
    (choleskyInertia L).PosDef := posDef_choleskyInertia_of_det_ne_zero <| by
  rw [det_of_isLowerTriangular L hLower]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hDiag i
private lemma exp_diag_two (a b : ℝ) :
    NormedSpace.exp (diagonal ![a, b]) = diagonal ![Real.exp a, Real.exp b] := by
  rw [exp_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [← Real.exp_eq_exp_ℝ]
private lemma rpow_diag_four_quarter (s : ℝ) : (diagonal ![(4 : ℝ), 4⁻¹]) ^ s =
    diagonal ![Real.exp (s * Real.log 4), Real.exp (-(s * Real.log 4))] := by
  open scoped Matrix.Norms.L2Operator in
  have hPos : (diagonal ![(4 : ℝ), 4⁻¹]).PosDef :=
    PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hHerm : (diagonal ![Real.log 4, -Real.log 4]).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hPos.rpow_eq_exp_smul_cfc_log s, show diagonal ![(4 : ℝ), 4⁻¹] =
      NormedSpace.exp (diagonal ![Real.log 4, -Real.log 4]) by
      rw [exp_diag_two, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)],
    hHerm.cfc_log_exp, show s • diagonal ![Real.log 4, -Real.log 4] =
      diagonal ![s * Real.log 4, -(s * Real.log 4)] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_neg], exp_diag_two]
/-- Swelling effect of Cholesky midpoint interpolation (`det > 1`) vs unit-det AIM geodesic. -/
theorem exists_cholesky_midpoint_det_gt_one :
    ∃ (L₁ L₂ : Matrix (Fin 2) (Fin 2) ℝ) (hPos₁ : (choleskyInertia L₁).PosDef)
      (hPos₂ : (choleskyInertia L₂).PosDef),
      L₁.BlockTriangular OrderDual.toDual ∧ L₂.BlockTriangular OrderDual.toDual ∧
      (∀ i, 0 < L₁ i i) ∧ (∀ i, 0 < L₂ i i) ∧ (choleskyInertia L₁).det = 1 ∧
      (choleskyInertia L₂).det = 1 ∧ 1 < (choleskyInertia ((2⁻¹ : ℝ) • (L₁ + L₂))).det ∧
      (PosDefMatrix.geodesic ⟨choleskyInertia L₁, hPos₁⟩
        ⟨choleskyInertia L₂, hPos₂⟩ (1 / 2) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  open scoped Matrix.Norms.L2Operator in
  let L₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 2⁻¹]; let L₂ := diagonal ![(2⁻¹ : ℝ), 2]
  have hPos₁ : (choleskyInertia L₁).PosDef := posDef_choleskyInertia
    (blockTriangular_diagonal _) fun i ↦ by fin_cases i <;> simp [L₁]
  have hPos₂ : (choleskyInertia L₂).PosDef := posDef_choleskyInertia
    (blockTriangular_diagonal _) fun i ↦ by fin_cases i <;> simp [L₂]
  refine ⟨L₁, L₂, hPos₁, hPos₂, blockTriangular_diagonal _, blockTriangular_diagonal _,
    fun i ↦ by fin_cases i <;> simp [L₁], fun i ↦ by fin_cases i <;> simp [L₂], ?_, ?_, ?_, ?_⟩
  · rw [choleskyInertia_def, det_mul, det_transpose, det_fin_two]; simp [L₁]
  · rw [choleskyInertia_def, det_mul, det_transpose, det_fin_two]; simp [L₂]
  · rw [choleskyInertia_def, det_mul, det_transpose, det_fin_two]; simp [L₁, L₂]; norm_num
  · have hM₁ : choleskyInertia L₁ = diagonal ![(4 : ℝ), 4⁻¹] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [L₁, Fin.sum_univ_two] <;> norm_num
    have hM₂ : choleskyInertia L₂ = diagonal ![(4⁻¹ : ℝ), 4] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [L₂, Fin.sum_univ_two] <;> norm_num
    have hLog4 : (1 / 2 : ℝ) * Real.log 4 = Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
    have hSqrt : (diagonal ![(4 : ℝ), 4⁻¹]) ^ (1 / 2 : ℝ) = L₁ := by
      rw [rpow_diag_four_quarter, hLog4, Real.exp_neg, Real.exp_log zero_lt_two]
    have hInv : (diagonal ![(4 : ℝ), 4⁻¹]) ^ (-(1 / 2 : ℝ)) = L₂ := by
      rw [rpow_diag_four_quarter, neg_mul, hLog4, neg_neg, Real.exp_neg, Real.exp_log zero_lt_two]
    have hHerm : (diagonal ![-Real.log 16, Real.log 16]).IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hArg : L₂ * diagonal ![(4⁻¹ : ℝ), 4] * L₂ =
        NormedSpace.exp (diagonal ![-Real.log 16, Real.log 16]) := by
      rw [exp_diag_two, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 16)]
      ext i j; fin_cases i <;> fin_cases j <;> simp [L₂] <;> norm_num
    have hHalf : (1 / 2 : ℝ) • diagonal ![-Real.log 16, Real.log 16] =
        diagonal ![-Real.log 4, Real.log 4] := by
      rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, Real.log_pow]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hGeo1 : (PosDefMatrix.geodesic ⟨choleskyInertia L₁, hPos₁⟩
        ⟨choleskyInertia L₂, hPos₂⟩ (1 / 2) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      rw [PosDefMatrix.coe_geodesic, PosDefMatrix.coe_mk, PosDefMatrix.coe_mk, hM₁, hM₂, hSqrt,
        hInv, hArg, hHerm.cfc_log_exp, hHalf, exp_diag_two, Real.exp_neg,
        Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      ext i j; fin_cases i <;> fin_cases j <;> simp [L₁] <;> norm_num
    rw [hGeo1, det_one]
end InertiaParameterizations

/-! ### 2. Affine Invariant Metric, SPD Exponential Map, and GeoHNN Model -/

section AIMAndGeoHNN
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- Congruence invariance `d_AIM(Aᵀ P A, Aᵀ Q A) = d_AIM(P, Q)` of the Affine Invariant Metric. -/
theorem aim_dist_congr (A : Matrix n n ℝ) (hA : IsUnit A) (P Q : PosDefMatrix n) :
    dist (P.congr A hA) (Q.congr A hA) = dist P Q := PosDefMatrix.dist_congr A hA P Q
/-- Inversion isometry `d_AIM(P⁻¹, Q⁻¹) = d_AIM(P, Q)` of the Affine Invariant Metric. -/
theorem aim_dist_inv (P Q : PosDefMatrix n) : dist P⁻¹ Q⁻¹ = dist P Q := PosDefMatrix.dist_inv P Q
/-- For every SPD basepoint `M₀` and symmetric `Ξ`, `spdExpMatrix M₀ Ξ` is positive definite. -/
theorem posDef_spdExpMatrix (M₀ : PosDefMatrix n) {Ξ : Matrix n n ℝ} (hΞ : Ξ.IsSymm) :
    (spdExpMatrix M₀ Ξ).PosDef := by rw [← coe_spdExpMap M₀ Ξ hΞ]; exact (spdExpMap M₀ Ξ hΞ).prop
/-- At zero tangent perturbation `Ξ = 0`, the SPD exponential map returns `M₀`. -/
theorem spdExpMap_zero_isSymm (M₀ : PosDefMatrix n) : spdExpMap M₀ 0 isSymm_zero = M₀ :=
  spdExpMap_zero M₀ isSymm_zero
omit [DecidableEq n] in
private lemma frobNorm_smul_abs (t : ℝ) (M : Matrix n n ℝ) :
    PosDefMatrix.frobNorm (t • M) = |t| * PosDefMatrix.frobNorm M := by
  rw [PosDefMatrix.frobNorm_def, PosDefMatrix.frobNorm_def, PosDefMatrix.frobNormSq_def,
    PosDefMatrix.frobNormSq_def]
  have hsum : (∑ i, ∑ j, (t • M) i j ^ 2) = t ^ 2 * ∑ i, ∑ j, M i j ^ 2 := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [hsum, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]
/-- The AIM distance from `M₀` to `Exp_{M₀}(Ξ)` equals `‖M₀^{-1/2} Ξ M₀^{-1/2}‖_F`. -/
theorem dist_spdExpMap_basepoint (M₀ : PosDefMatrix n) (Ξ : Matrix n n ℝ) (hΞ : Ξ.IsSymm) :
    dist (spdExpMap M₀ Ξ hΞ) M₀ = PosDefMatrix.frobNorm
      ((M₀ : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * Ξ * (M₀ : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))) := by
  open scoped Matrix.Norms.L2Operator in
  rw [dist_comm, PosDefMatrix.dist_def, coe_spdExpMap, spdExpMatrix_def]
  let A : Matrix n n ℝ := (M₀ : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))
  let B : Matrix n n ℝ := (M₀ : Matrix n n ℝ) ^ (1 / 2 : ℝ)
  have hAB : A * B = 1 := by
    dsimp [A, B]; rw [← M₀.coe_invSqrt, ← M₀.coe_sqrt]; exact M₀.invSqrt_mul_sqrt
  have hBA : B * A = 1 := by
    dsimp [A, B]; rw [← M₀.coe_sqrt, ← M₀.coe_invSqrt]; exact M₀.sqrt_mul_invSqrt
  have hAssoc : A * (B * NormedSpace.exp (A * Ξ * A) * B) * A = NormedSpace.exp (A * Ξ * A) := by
    simp only [Matrix.mul_assoc]; rw [hBA, mul_one, ← Matrix.mul_assoc A B, hAB, one_mul]
  have hAT : Aᵀ = A := by
    dsimp [A]; rw [← M₀.coe_invSqrt, ← conjTranspose_eq_transpose_of_trivial]
    exact M₀.invSqrt.prop.1.eq
  have hHerm : (A * Ξ * A).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, hAT,
      hΞ.eq, Matrix.mul_assoc]
  change PosDefMatrix.frobNorm (cfc Real.log (A * (B * NormedSpace.exp (A * Ξ * A) * B) * A)) =
    PosDefMatrix.frobNorm (A * Ξ * A)
  rw [hAssoc, hHerm.cfc_log_exp]
/-- At the identity basepoint `M₀ = 1`, `d_AIM(Exp_I(Ξ), I) = ‖Ξ‖_F`. -/
theorem dist_spdExpMap_one (Ξ : Matrix n n ℝ) (hΞ : Ξ.IsSymm) :
    dist (spdExpMap (1 : PosDefMatrix n) Ξ hΞ) 1 = PosDefMatrix.frobNorm Ξ := by
  open scoped Matrix.Norms.L2Operator in
  have hLog1 : cfc Real.log (1 : Matrix n n ℝ) = 0 := by
    rw [← NormedSpace.exp_zero (𝔸 := Matrix n n ℝ), isHermitian_zero.cfc_log_exp]
  have hInv1 : ((1 : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))) = 1 := by
    rw [PosDef.one.rpow_eq_exp_smul_cfc_log, hLog1, smul_zero, NormedSpace.exp_zero]
  rw [dist_spdExpMap_basepoint, PosDefMatrix.coe_one, hInv1, one_mul, mul_one]
/-- Ray distance formula `d_AIM(Exp_{M₀}(t Ξ), M₀) = |t| d_AIM(Exp_{M₀}(Ξ), M₀)`. -/
theorem dist_spdExpMap_smul_basepoint (M₀ : PosDefMatrix n) (Ξ : Matrix n n ℝ)
    (hΞ : Ξ.IsSymm) (t : ℝ) :
    dist (spdExpMap M₀ (t • Ξ) (hΞ.smul t)) M₀ = |t| * dist (spdExpMap M₀ Ξ hΞ) M₀ := by
  rw [dist_spdExpMap_basepoint, dist_spdExpMap_basepoint, Matrix.mul_smul, Matrix.smul_mul,
    frobNorm_smul_abs]
/-- The ray `t ↦ Exp_{M₀}(t Ξ)` coincides with the affine-invariant geodesic from `M₀` to
`Exp_{M₀}(Ξ)` for every `t : ℝ`. -/
theorem geodesic_spdExpMap_eq (M₀ : PosDefMatrix n) (Ξ : Matrix n n ℝ) (hΞ : Ξ.IsSymm)
    (t : ℝ) :
    PosDefMatrix.geodesic M₀ (spdExpMap M₀ Ξ hΞ) t = spdExpMap M₀ (t • Ξ) (hΞ.smul t) := by
  open scoped Matrix.Norms.L2Operator in
  ext : 1
  rw [PosDefMatrix.coe_geodesic, coe_spdExpMap, coe_spdExpMap, spdExpMatrix_def, spdExpMatrix_def]
  let A : Matrix n n ℝ := (M₀ : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))
  let B : Matrix n n ℝ := (M₀ : Matrix n n ℝ) ^ (1 / 2 : ℝ)
  have hAB : A * B = 1 := by
    dsimp [A, B]; rw [← M₀.coe_invSqrt, ← M₀.coe_sqrt]; exact M₀.invSqrt_mul_sqrt
  have hBA : B * A = 1 := by
    dsimp [A, B]; rw [← M₀.coe_sqrt, ← M₀.coe_invSqrt]; exact M₀.sqrt_mul_invSqrt
  have hAssoc : A * (B * NormedSpace.exp (A * Ξ * A) * B) * A = NormedSpace.exp (A * Ξ * A) := by
    simp only [Matrix.mul_assoc]; rw [hBA, mul_one, ← Matrix.mul_assoc A B, hAB, one_mul]
  have hAT : Aᵀ = A := by
    dsimp [A]; rw [← M₀.coe_invSqrt, ← conjTranspose_eq_transpose_of_trivial]
    exact M₀.invSqrt.prop.1.eq
  have hHerm : (A * Ξ * A).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, hAT,
      hΞ.eq, Matrix.mul_assoc]
  change B * NormedSpace.exp (t • cfc Real.log (A * (B * NormedSpace.exp (A * Ξ * A) * B) * A)) *
      B = B * NormedSpace.exp (A * (t • Ξ) * A) * B
  rw [hAssoc, hHerm.cfc_log_exp, Matrix.mul_smul, Matrix.smul_mul]
/-- Initial velocity of the geodesic exponential ray `t ↦ Exp_{M₀}(t Ξ)` at `t = 0` is `Ξ`. -/
theorem hasDerivAt_spdExpMap_zero (M₀ : PosDefMatrix n) (Ξ : Matrix n n ℝ) (hΞ : Ξ.IsSymm) :
    HasDerivAt (fun t : ℝ ↦ (spdExpMap M₀ (t • Ξ) (hΞ.smul t) : Matrix n n ℝ)) Ξ 0 := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  let A : Matrix n n ℝ := (M₀ : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))
  let B : Matrix n n ℝ := (M₀ : Matrix n n ℝ) ^ (1 / 2 : ℝ)
  let H : Matrix n n ℝ := A * Ξ * A
  have hAB : A * B = 1 := by
    dsimp [A, B]; rw [← M₀.coe_invSqrt, ← M₀.coe_sqrt]; exact M₀.invSqrt_mul_sqrt
  have hBA : B * A = 1 := by
    dsimp [A, B]; rw [← M₀.coe_sqrt, ← M₀.coe_invSqrt]; exact M₀.sqrt_mul_invSqrt
  have hfun : (fun t : ℝ ↦ (spdExpMap M₀ (t • Ξ) (hΞ.smul t) : Matrix n n ℝ)) =
      fun t : ℝ ↦ B * NormedSpace.exp (t • H) * B := by
    funext t; simp [coe_spdExpMap, spdExpMatrix_def, A, B, H]
  have hderiv : HasDerivAt (fun t : ℝ ↦ B * NormedSpace.exp (t • H) * B) (B * (1 * H) * B) 0 := by
    have h0 := hasDerivAt_exp_smul_const H (0 : ℝ)
    rw [zero_smul, NormedSpace.exp_zero] at h0
    exact (h0.const_mul B).mul_const B
  have hval : B * (1 * H) * B = Ξ := by
    dsimp [H]; rw [one_mul]; simp only [Matrix.mul_assoc, hAB, mul_one]
    rw [← Matrix.mul_assoc B A, hBA, one_mul]
  rw [hfun, ← hval]; exact hderiv
/-- Constant Riemannian speed along the exponential geodesic `t ↦ Exp_{M₀}(t Ξ)`. -/
theorem geodesic_spdExpMap_speed (M₀ : PosDefMatrix n) (Ξ : Matrix n n ℝ) (hΞ : Ξ.IsSymm)
    (t : ℝ) :
    PosDefMatrix.traceMetric (spdExpMap M₀ (t • Ξ) (hΞ.smul t))
      (deriv (fun s : ℝ ↦ (spdExpMap M₀ (s • Ξ) (hΞ.smul s) : Matrix n n ℝ)) t)
      (deriv (fun s : ℝ ↦ (spdExpMap M₀ (s • Ξ) (hΞ.smul s) : Matrix n n ℝ)) t) =
      dist (spdExpMap M₀ Ξ hΞ) M₀ ^ 2 := by
  have hfun : (fun s : ℝ ↦ (spdExpMap M₀ (s • Ξ) (hΞ.smul s) : Matrix n n ℝ)) =
      fun s : ℝ ↦ (PosDefMatrix.geodesic M₀ (spdExpMap M₀ Ξ hΞ) s : Matrix n n ℝ) :=
    funext fun s ↦ congrArg PosDefMatrix.val (geodesic_spdExpMap_eq M₀ Ξ hΞ s).symm
  rw [← geodesic_spdExpMap_eq M₀ Ξ hΞ t, hfun, dist_comm (spdExpMap M₀ Ξ hΞ) M₀]
  exact PosDefMatrix.geodesic_speed M₀ (spdExpMap M₀ Ξ hΞ) t
/-- At the basepoint `M₀`, the trace metric norm squared of `Ξ` equals `d_AIM(Exp_{M₀}(Ξ), M₀)²`. -/
theorem traceMetric_spdExpMap_tangent (M₀ : PosDefMatrix n) (Ξ : Matrix n n ℝ) (hΞ : Ξ.IsSymm) :
    PosDefMatrix.traceMetric M₀ Ξ Ξ = dist (spdExpMap M₀ Ξ hΞ) M₀ ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  have hspd := geodesic_spdExpMap_speed M₀ Ξ hΞ 0
  have h0 : spdExpMap M₀ ((0 : ℝ) • Ξ) (hΞ.smul 0) = M₀ := by ext : 1; simp
  have hd : deriv (fun s : ℝ ↦ (spdExpMap M₀ (s • Ξ) (hΞ.smul s) : Matrix n n ℝ)) 0 = Ξ :=
    (hasDerivAt_spdExpMap_zero M₀ Ξ hΞ).deriv
  rw [h0, hd] at hspd
  exact hspd
section GeoHNNModel
variable (M₀ : PosDefMatrix n) {Q : Type*} (netM : Q → Matrix n n ℝ)
  (hSymm : ∀ q, (netM q).IsSymm)
/-- SPD inertia matrix `M(q) = (M(q)⁻¹)⁻¹ ∈ PosDefMatrix n` of a GeoHNN model. -/
noncomputable def geoHNNInertia (q : Q) : PosDefMatrix n :=
  (geoHNNInverseInertia M₀ netM hSymm q)⁻¹
theorem geoHNNInertia_def :
    geoHNNInertia M₀ netM hSymm = fun q ↦ (geoHNNInverseInertia M₀ netM hSymm q)⁻¹ := by rfl
@[simp] theorem geoHNNInertia_apply (q : Q) :
    geoHNNInertia M₀ netM hSymm q = (geoHNNInverseInertia M₀ netM hSymm q)⁻¹ := by rfl
/-- Exact matrix inverse pairing `M(q) * M(q)⁻¹ = I`. -/
theorem geoHNNInertia_mul_inverseInertia (q : Q) :
    (geoHNNInertia M₀ netM hSymm q : Matrix n n ℝ) *
      (geoHNNInverseInertia M₀ netM hSymm q : Matrix n n ℝ) = 1 := by
  rw [geoHNNInertia_apply, PosDefMatrix.coe_inv]
  exact nonsing_inv_mul _
    ((isUnit_iff_isUnit_det _).mp (geoHNNInverseInertia M₀ netM hSymm q).prop.isUnit)
/-- Reverse matrix inverse pairing `M(q)⁻¹ * M(q) = I`. -/
theorem geoHNNInverseInertia_mul_inertia (q : Q) :
    (geoHNNInverseInertia M₀ netM hSymm q : Matrix n n ℝ) *
      (geoHNNInertia M₀ netM hSymm q : Matrix n n ℝ) = 1 := by
  rw [geoHNNInertia_apply, PosDefMatrix.coe_inv]
  exact mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).mp (geoHNNInverseInertia M₀ netM hSymm q).prop.isUnit)
/-- Strict positivity of the GeoHNN kinetic energy: `H(q, 0) < H(q, p)` whenever `p ≠ 0`. -/
theorem geoHNNHamiltonian_zero_lt_of_ne_zero (netV : Q → ℝ) (q : Q) {p : n → ℝ} (hp : p ≠ 0) :
    geoHNNHamiltonian M₀ netM hSymm netV q 0 < geoHNNHamiltonian M₀ netM hSymm netV q p := by
  simp only [geoHNNHamiltonian_apply, mulVec_zero, dotProduct_zero, mul_zero, zero_add]
  linarith [show 0 < dotProduct p ((spdExpMatrix M₀ (netM q)).mulVec p) by
    simpa using (posDef_spdExpMatrix M₀ (hSymm q)).dotProduct_mulVec_pos hp]
/-- Legendre duality for GeoHNN: `H(q, M(q) q̇) = ½ q̇ᵀ M(q) q̇ + V(q)`. -/
theorem geoHNNHamiltonian_legendre (netV : Q → ℝ) (q : Q) (dq : n → ℝ) :
    geoHNNHamiltonian M₀ netM hSymm netV q
        ((geoHNNInertia M₀ netM hSymm q : Matrix n n ℝ).mulVec dq) =
      (2⁻¹ : ℝ) * dotProduct dq ((geoHNNInertia M₀ netM hSymm q : Matrix n n ℝ).mulVec dq) +
        netV q := by
  have hInv := geoHNNInverseInertia_mul_inertia M₀ netM hSymm q
  simp only [geoHNNInverseInertia_apply, coe_spdExpMap] at hInv
  have hMul : (spdExpMatrix M₀ (netM q)).mulVec
      ((geoHNNInertia M₀ netM hSymm q : Matrix n n ℝ).mulVec dq) = dq := by
    rw [mulVec_mulVec, hInv, one_mulVec]
  have hSymmM : (geoHNNInertia M₀ netM hSymm q : Matrix n n ℝ)ᵀ =
      (geoHNNInertia M₀ netM hSymm q : Matrix n n ℝ) := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact (geoHNNInertia M₀ netM hSymm q).prop.1.eq
  rw [geoHNNHamiltonian_apply, hMul, dotProduct_mulVec, ← mulVec_transpose, hSymmM]
end GeoHNNModel
end AIMAndGeoHNN

/-! ### 3. Smoothness, Riemannian Metric Bridge, and Coordinate-Free GeoHNN -/

section SmoothAndRiemannianGeoHNN
open Bundle
open scoped ContDiff Manifold
section SmoothInertiaAndMetric
private lemma contMDiff_spdExpMatrix {d : ℕ} (M₀ : PosDefMatrix (Fin d)) :
    ContMDiff 𝓘(ℝ, Fin d → Fin d → ℝ) 𝓘(ℝ, Fin d → Fin d → ℝ) ∞
      (fun Ξ : Fin d → Fin d → ℝ ↦ fun i j ↦ spdExpMatrix M₀ (Matrix.of Ξ) i j) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.l2OpNormedAlgebraReal
  let toM : (Fin d → Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let ofM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Fin d → Fin d → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun M i j ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have h : ContDiff ℝ ∞ (fun Ξ : Matrix (Fin d) (Fin d) ℝ ↦ spdExpMatrix M₀ Ξ) := by
    simp only [spdExpMatrix_def]
    exact (contDiff_const.mul ((NormedSpace.contDiff_exp ℝ).comp
      ((contDiff_const.mul contDiff_id).mul contDiff_const))).mul contDiff_const
  exact (ofM.contDiff.comp (h.comp toM.contDiff)).contMDiff
/-- Smoothness of `geoHNNInverseInertia` (`q ↦ Exp_{M₀}(N_M(q))`) when `N_M` is smooth. -/
theorem contMDiff_geoHNNInverseInertia {d : ℕ} {E H Q : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Q]
    [ChartedSpace H Q] (M₀ : PosDefMatrix (Fin d)) (netM : Q → Matrix (Fin d) (Fin d) ℝ)
    (hSymm : ∀ q, (netM q).IsSymm)
    (hM : ContMDiff I 𝓘(ℝ, Fin d → Fin d → ℝ) ∞ fun q i j ↦ netM q i j) :
    ContMDiff I 𝓘(ℝ, Fin d → Fin d → ℝ) ∞
      fun q i j ↦ (geoHNNInverseInertia M₀ netM hSymm q : Matrix (Fin d) (Fin d) ℝ) i j := by
  have h : (fun q i j ↦ (geoHNNInverseInertia M₀ netM hSymm q : Matrix (Fin d) (Fin d) ℝ) i j) =
      (fun Ξ i j ↦ spdExpMatrix M₀ (Matrix.of Ξ) i j) ∘ fun q i j ↦ netM q i j := by
    funext q; simp only [geoHNNInverseInertia_apply, coe_spdExpMap]; rfl
  rw [h]; exact (contMDiff_spdExpMatrix M₀).comp hM
private noncomputable def matToEuclidCLM {d : ℕ} : (Fin d → Fin d → ℝ) →L[ℝ]
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (Matrix.of M)
      map_add' := fun A B ↦ by
        have h : Matrix.of (A + B) = Matrix.of A + Matrix.of B := rfl; rw [h, map_add]
      map_smul' := fun c A ↦ by
        have h : Matrix.of (c • A) = c • Matrix.of A := rfl; rw [h, map_smul]; rfl }
private lemma contMDiffAt_posDef_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    ContMDiffAt 𝓘(ℝ, Fin d → Fin d → ℝ) 𝓘(ℝ, Fin d → Fin d → ℝ) ∞
      (fun M : Fin d → Fin d → ℝ ↦ fun i j ↦ (Matrix.of M)⁻¹ i j) (fun i j ↦ A i j) := by
  let e := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
  let ofL : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ]
      (Fin d → Fin d → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun L i j ↦ e.symm L i j
        map_add' := fun _ _ ↦ by simp only [map_add]; rfl
        map_smul' := fun _ _ ↦ by simp only [map_smul]; rfl }
  have hm : ∀ M, Ring.inverse (e (Matrix.of M)) = e (Ring.inverse (Matrix.of M)) := fun M ↦
    (map_ringInverse e.toRingEquiv (Matrix.of M)).symm
  have hFun : (fun M : Fin d → Fin d → ℝ ↦ fun i j ↦ (Matrix.of M)⁻¹ i j) =
      fun M ↦ ofL (Ring.inverse (matToEuclidCLM M)) := by
    funext M; ext i j
    change (Matrix.of M)⁻¹ i j = e.symm (Ring.inverse (e (Matrix.of M))) i j
    rw [hm, e.symm_apply_apply, ← Matrix.nonsing_inv_eq_ringInverse]
  have hInv : ContDiffAt ℝ ∞ Ring.inverse (matToEuclidCLM fun i j ↦ A i j) :=
    contDiffAt_ringInverse ℝ (hA.isUnit.map e.toMonoidHom).unit
  rw [hFun]
  exact ((ofL.contDiff.contDiffAt (x := Ring.inverse (matToEuclidCLM fun i j ↦ A i j))).comp
    (fun i j ↦ A i j)
    (hInv.comp (fun i j ↦ A i j) matToEuclidCLM.contDiff.contDiffAt)).contMDiffAt
/-- Smoothness of `geoHNNInertia` (`q ↦ (Exp_{M₀}(N_M(q)))⁻¹`) when `N_M` is smooth. -/
theorem contMDiff_geoHNNInertia {d : ℕ} {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q]
    (M₀ : PosDefMatrix (Fin d)) (netM : Q → Matrix (Fin d) (Fin d) ℝ)
    (hSymm : ∀ q, (netM q).IsSymm)
    (hM : ContMDiff I 𝓘(ℝ, Fin d → Fin d → ℝ) ∞ fun q i j ↦ netM q i j) :
    ContMDiff I 𝓘(ℝ, Fin d → Fin d → ℝ) ∞
      fun q i j ↦ (geoHNNInertia M₀ netM hSymm q : Matrix (Fin d) (Fin d) ℝ) i j := by
  have h : (fun q i j ↦ (geoHNNInertia M₀ netM hSymm q : Matrix (Fin d) (Fin d) ℝ) i j) =
      (fun M i j ↦ (Matrix.of M)⁻¹ i j) ∘ fun q i j ↦
        (geoHNNInverseInertia M₀ netM hSymm q : Matrix (Fin d) (Fin d) ℝ) i j := by
    funext q; simp only [geoHNNInertia_apply, PosDefMatrix.coe_inv]; rfl
  rw [h]; exact fun q ↦ (contMDiffAt_posDef_inv (geoHNNInverseInertia M₀ netM hSymm q).prop).comp q
    (contMDiff_geoHNNInverseInertia M₀ netM hSymm hM q)
private noncomputable def geoBilinCLM {d : ℕ} : (Fin d → Fin d → ℝ) →L[ℝ]
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) (innerSL ℝ)).comp matToEuclidCLM
private lemma geoBilinCLM_apply_apply {d : ℕ} (A : Fin d → Fin d → ℝ)
    (u w : EuclideanSpace ℝ (Fin d)) : geoBilinCLM A u w = w.ofLp ⬝ᵥ (Matrix.of A *ᵥ u.ofLp) := by
  change inner ℝ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (Matrix.of A) u) w = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanCLM_apply]; rfl
private lemma contMDiff_euclidBilinSection {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (hB : ContMDiff (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      ∞ B) :
    ContMDiff (𝓡 d) ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) ∞
      (fun q ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
        (E := fun x ↦ TangentSpace (𝓡 d) x →L[ℝ] TangentSpace (𝓡 d) x →L[ℝ] ℝ) q (B q)) := by
  intro q₀; refine (contMDiffAt_hom_bundle (E₁ := TangentSpace (𝓡 d))
    (E₂ := fun x ↦ TangentSpace (𝓡 d) x →L[ℝ] ℝ) _).mpr ⟨contMDiffAt_id, ?_⟩
  refine (hB q₀).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_); ext u w
  simp [ContinuousLinearMap.inCoordinates, hom_trivializationAt_apply,
    Trivial.fiberBundle_trivializationAt']; rfl
/-- Smooth Riemannian metric on `ℝ^d` induced by the GeoHNN inertia `M(q) = Exp_{M₀}(N_M(q))⁻¹`. -/
noncomputable def geoHNNRiemannianMetric {d : ℕ} (M₀ : PosDefMatrix (Fin d))
    (netM : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (hSymm : ∀ q, (netM q).IsSymm)
    (hM : ContMDiff (𝓡 d) 𝓘(ℝ, Fin d → Fin d → ℝ) ∞ fun q i j ↦ netM q i j) :
    ContMDiffRiemannianMetric (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
      (fun q : EuclideanSpace ℝ (Fin d) ↦ TangentSpace (𝓡 d) q) where
  inner q := geoBilinCLM fun i j ↦ (geoHNNInertia M₀ netM hSymm q : Matrix (Fin d) (Fin d) ℝ) i j
  symm q v w := by
    have hT : (geoHNNInertia M₀ netM hSymm q : Matrix (Fin d) (Fin d) ℝ)ᵀ =
        (geoHNNInertia M₀ netM hSymm q : Matrix (Fin d) (Fin d) ℝ) := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact (geoHNNInertia M₀ netM hSymm q).prop.1.eq
    have hMat : Matrix.of (fun i j ↦
        (geoHNNInertia M₀ netM hSymm q : Matrix (Fin d) (Fin d) ℝ) i j) =
        (geoHNNInertia M₀ netM hSymm q : Matrix (Fin d) (Fin d) ℝ) := by ext i j; rfl
    change geoBilinCLM _ (NormedSpace.fromTangentSpace q v) (NormedSpace.fromTangentSpace q w) =
      geoBilinCLM _ (NormedSpace.fromTangentSpace q w) (NormedSpace.fromTangentSpace q v)
    rw [geoBilinCLM_apply_apply, geoBilinCLM_apply_apply, hMat]
    calc w.ofLp ⬝ᵥ ((geoHNNInertia M₀ netM hSymm q : Matrix (Fin d) (Fin d) ℝ) *ᵥ v.ofLp)
        = ((geoHNNInertia M₀ netM hSymm q : Matrix (Fin d) (Fin d) ℝ).vecMul w.ofLp) ⬝ᵥ v.ofLp :=
          dotProduct_mulVec _ _ _
      _ = ((geoHNNInertia M₀ netM hSymm q : Matrix (Fin d) (Fin d) ℝ)ᵀ.vecMul w.ofLp) ⬝ᵥ v.ofLp :=
          by rw [hT]
      _ = v.ofLp ⬝ᵥ ((geoHNNInertia M₀ netM hSymm q : Matrix (Fin d) (Fin d) ℝ) *ᵥ w.ofLp) := by
          rw [vecMul_transpose, dotProduct_comm]
  pos q v hv := by
    have hMat : Matrix.of (fun i j ↦
        (geoHNNInertia M₀ netM hSymm q : Matrix (Fin d) (Fin d) ℝ) i j) =
        (geoHNNInertia M₀ netM hSymm q : Matrix (Fin d) (Fin d) ℝ) := by ext i j; rfl
    change 0 < geoBilinCLM _ (NormedSpace.fromTangentSpace q v) (NormedSpace.fromTangentSpace q v)
    rw [geoBilinCLM_apply_apply, hMat, NormedSpace.fromTangentSpace_apply]
    simpa [star_trivial] using (geoHNNInertia M₀ netM hSymm q).prop.dotProduct_mulVec_pos
      (fun h ↦ hv (WithLp.ofLp_injective 2 h))
  isVonNBounded q := ContinuousLinearMap.isVonNBounded_setOf_lt_one_of_pos _ fun v hv ↦ by
    have hMat : Matrix.of (fun i j ↦
        (geoHNNInertia M₀ netM hSymm q : Matrix (Fin d) (Fin d) ℝ) i j) =
        (geoHNNInertia M₀ netM hSymm q : Matrix (Fin d) (Fin d) ℝ) := by ext i j; rfl
    change 0 < geoBilinCLM _ (NormedSpace.fromTangentSpace q v) (NormedSpace.fromTangentSpace q v)
    rw [geoBilinCLM_apply_apply, hMat, NormedSpace.fromTangentSpace_apply]
    simpa [star_trivial] using (geoHNNInertia M₀ netM hSymm q).prop.dotProduct_mulVec_pos
      (fun h ↦ hv (WithLp.ofLp_injective 2 h))
  contMDiff := contMDiff_euclidBilinSection _
    (geoBilinCLM.contDiff.contMDiff.comp (contMDiff_geoHNNInertia M₀ netM hSymm hM))
private lemma tangent_sum_single {d : ℕ} (q : EuclideanSpace ℝ (Fin d)) (w : TangentSpace (𝓡 d) q) :
    w = ∑ i : Fin d, (NormedSpace.fromTangentSpace q w).ofLp i •
      (NormedSpace.fromTangentSpace q).symm (EuclideanSpace.single i (1 : ℝ)) := by
  apply (NormedSpace.fromTangentSpace q).injective; rw [map_sum]; ext j; simp [Pi.single_apply]
private lemma geoHNNRiemannianMetric_inverse_apply {d : ℕ} (M₀ : PosDefMatrix (Fin d))
    (netM : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (hSymm : ∀ q, (netM q).IsSymm)
    (hM : ContMDiff (𝓡 d) 𝓘(ℝ, Fin d → Fin d → ℝ) ∞ fun q i j ↦ netM q i j)
    (q : EuclideanSpace ℝ (Fin d)) (p : TangentSpace (𝓡 d) q →L[ℝ] ℝ) :
    ((geoHNNRiemannianMetric M₀ netM hSymm hM).inner q).inverse p =
      (NormedSpace.fromTangentSpace q).symm (WithLp.toLp 2 ((spdExpMatrix M₀ (netM q)).mulVec
        (fun i ↦ p ((NormedSpace.fromTangentSpace q).symm (EuclideanSpace.single i 1))))) := by
  let g := geoHNNRiemannianMetric M₀ netM hSymm hM
  let pVec : Fin d → ℝ :=
    fun i ↦ p ((NormedSpace.fromTangentSpace q).symm (EuclideanSpace.single i (1 : ℝ)))
  let v : TangentSpace (𝓡 d) q :=
    (NormedSpace.fromTangentSpace q).symm (WithLp.toLp 2 ((spdExpMatrix M₀ (netM q)).mulVec pVec))
  refine ((ContinuousLinearMap.isInvertible_of_pos
    (g.pos q)).inverse_apply_eq).mpr (ContinuousLinearMap.ext fun w ↦ ?_)
  have hMul : (geoHNNInertia M₀ netM hSymm q : Matrix (Fin d) (Fin d) ℝ).mulVec
      (NormedSpace.fromTangentSpace q v).ofLp = pVec := by
    have hId := geoHNNInertia_mul_inverseInertia M₀ netM hSymm q
    simp only [geoHNNInverseInertia_apply, coe_spdExpMap] at hId
    rw [show (NormedSpace.fromTangentSpace q v).ofLp = (spdExpMatrix M₀ (netM q)).mulVec pVec from
      rfl, mulVec_mulVec, hId, one_mulVec]
  calc p w = ∑ i : Fin d, (NormedSpace.fromTangentSpace q w).ofLp i * pVec i := by
        conv_lhs => rw [tangent_sum_single q w, map_sum]; simp only [map_smul, smul_eq_mul, pVec]
    _ = (NormedSpace.fromTangentSpace q w).ofLp ⬝ᵥ
          ((geoHNNInertia M₀ netM hSymm q : Matrix (Fin d) (Fin d) ℝ).mulVec
            (NormedSpace.fromTangentSpace q v).ofLp) := by rw [hMul]; rfl
    _ = g.inner q v w :=
        (geoBilinCLM_apply_apply _ (NormedSpace.fromTangentSpace q v)
          (NormedSpace.fromTangentSpace q w)).symm
/-- `geoHNNCotangentHamiltonian` equals the mechanical Hamiltonian of `geoHNNRiemannianMetric`. -/
theorem geoHNNCotangentHamiltonian_eq_mechanicalHamiltonian {d : ℕ} (M₀ : PosDefMatrix (Fin d))
    (netM : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (hSymm : ∀ q, (netM q).IsSymm)
    (netV : EuclideanSpace ℝ (Fin d) → ℝ)
    (hM : ContMDiff (𝓡 d) 𝓘(ℝ, Fin d → Fin d → ℝ) ∞ fun q i j ↦ netM q i j) :
    geoHNNCotangentHamiltonian M₀ netM hSymm netV =
      (mechanicalLagrangian_isHyperregular (geoHNNRiemannianMetric M₀ netM hSymm hM)
        netV).hamiltonian := by
  funext z
  rw [hamiltonian_mechanical_eq, geoHNNCotangentHamiltonian_apply,
    geoHNNRiemannianMetric_inverse_apply]
  let pVec : Fin d → ℝ := fun i ↦
    z.2 ((NormedSpace.fromTangentSpace z.proj).symm (EuclideanSpace.single i (1 : ℝ)))
  let v : TangentSpace (𝓡 d) z.proj :=
    (NormedSpace.fromTangentSpace z.proj).symm
      (WithLp.toLp 2 ((spdExpMatrix M₀ (netM z.proj)).mulVec pVec))
  have hz : z.2 v = ∑ i : Fin d, ((spdExpMatrix M₀ (netM z.proj)).mulVec pVec) i * pVec i := by
    conv_lhs => rw [tangent_sum_single z.proj v, map_sum]
    simp only [map_smul, smul_eq_mul, v, ContinuousLinearEquiv.apply_symm_apply,
      WithLp.ofLp_toLp, pVec]
  change 2⁻¹ * dotProduct pVec ((spdExpMatrix M₀ (netM z.proj)).mulVec pVec) + netV z.proj =
    2⁻¹ * z.2 v + netV z.proj
  rw [hz, dotProduct]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
/-- Smoothness (`ContMDiff`) of `geoHNNCotangentHamiltonian` on `T*ℝ^d`. -/
theorem contMDiff_geoHNNCotangentHamiltonian {d : ℕ} (M₀ : PosDefMatrix (Fin d))
    (netM : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (hSymm : ∀ q, (netM q).IsSymm)
    (netV : EuclideanSpace ℝ (Fin d) → ℝ)
    (hM : ContMDiff (𝓡 d) 𝓘(ℝ, Fin d → Fin d → ℝ) ∞ fun q i j ↦ netM q i j)
    (hV : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ netV) :
    ContMDiff ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      (geoHNNCotangentHamiltonian M₀ netM hSymm netV) := by
  rw [geoHNNCotangentHamiltonian_eq_mechanicalHamiltonian M₀ netM hSymm netV hM]
  exact (mechanicalLagrangian_isHyperregular (geoHNNRiemannianMetric M₀ netM hSymm hM)
    netV).contMDiff_hamiltonian
    (TauCeti.contMDiff_mechanicalLagrangian (geoHNNRiemannianMetric M₀ netM hSymm hM).contMDiff hV)
/-- Exact energy conservation along canonical cotangent Hamiltonian IVP solutions for GeoHNN. -/
theorem geoHNNCotangentHamiltonian_conserved_along_ivp {d : ℕ} (M₀ : PosDefMatrix (Fin d))
    (netM : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (hSymm : ∀ q, (netM q).IsSymm)
    (netV : EuclideanSpace ℝ (Fin d) → ℝ)
    (hM : ContMDiff (𝓡 d) 𝓘(ℝ, Fin d → Fin d → ℝ) ∞ fun q i j ↦ netM q i j)
    (hV : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ netV) {calI : Set ℝ} {t₀ : ℝ}
    {z₀ : TauCeti.CotangentBundle (𝓡 d) (EuclideanSpace ℝ (Fin d))}
    {γ : ℝ → TauCeti.CotangentBundle (𝓡 d) (EuclideanSpace ℝ (Fin d))}
    (hconn : IsPreconnected calI) (ht₀ : t₀ ∈ calI)
    (hsol : IsManifoldIVPSolution ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
      ((TauCeti.CotangentBundle.symplecticForm (𝓡 d)
        (EuclideanSpace ℝ (Fin d))).hamiltonianVectorField
        (geoHNNCotangentHamiltonian M₀ netM hSymm netV)) calI t₀ z₀ γ)
    {t : ℝ} (ht : t ∈ calI) :
    geoHNNCotangentHamiltonian M₀ netM hSymm netV (γ t) =
      geoHNNCotangentHamiltonian M₀ netM hSymm netV z₀ :=
  hamiltonian_conserved_along_ivp TauCeti.CotangentBundle.isSymplectic_symplecticForm hconn ht₀
    hsol (fun s _ ↦ ((contMDiff_geoHNNCotangentHamiltonian M₀ netM hSymm netV hM hV)
      (γ s)).mdifferentiableAt (by simp)) ht
/-- Legendre equivalence between Cartan Lagrangian flow and GeoHNN cotangent Hamiltonian flow. -/
theorem isMIntegralCurve_geoHNN_legendre_iff {d : ℕ} (M₀ : PosDefMatrix (Fin d))
    (netM : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (hSymm : ∀ q, (netM q).IsSymm)
    (netV : EuclideanSpace ℝ (Fin d) → ℝ)
    (hM : ContMDiff (𝓡 d) 𝓘(ℝ, Fin d → Fin d → ℝ) ∞ fun q i j ↦ netM q i j)
    (hV : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ netV)
    {γ : ℝ → TangentBundle (𝓡 d) (EuclideanSpace ℝ (Fin d))} :
    let g := geoHNNRiemannianMetric M₀ netM hSymm hM
    IsMIntegralCurve (TauCeti.legendreMap (TauCeti.mechanicalLagrangian g.inner netV) ∘ γ)
        ((TauCeti.CotangentBundle.symplecticForm (𝓡 d)
          (EuclideanSpace ℝ (Fin d))).hamiltonianVectorField
          (geoHNNCotangentHamiltonian M₀ netM hSymm netV)) ↔
      IsMIntegralCurve γ ((TauCeti.cartanTwoForm (TauCeti.mechanicalLagrangian g.inner netV)
          (TauCeti.contMDiff_mechanicalLagrangian g.contMDiff hV)).hamiltonianVectorField
        (TauCeti.lagrangianEnergy (TauCeti.mechanicalLagrangian g.inner netV))) := by
  intro g; rw [geoHNNCotangentHamiltonian_eq_mechanicalHamiltonian M₀ netM hSymm netV hM]
  exact isMIntegralCurve_mechanicalLegendre_comp_iff g hV
end SmoothInertiaAndMetric
section CoordinateFreeGeoHNN
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]
  [IsManifold I ∞ Q]
  (g : ContMDiffRiemannianMetric I ∞ E (fun q : Q ↦ TangentSpace I q)) (V : Q → ℝ)
/-- Coordinate-free GeoHNN Hamiltonian `H(q, p) = ½ p(g_q⁻¹ p) + V(q)` on `T*Q`. -/
noncomputable def riemannianGeoHNNHamiltonian (z : TauCeti.CotangentBundle I Q) : ℝ :=
  2⁻¹ * z.2 ((g.inner z.proj).inverse z.2) + V z.proj
theorem riemannianGeoHNNHamiltonian_def : riemannianGeoHNNHamiltonian g V =
    fun z : TauCeti.CotangentBundle I Q ↦ 2⁻¹ * z.2 ((g.inner z.proj).inverse z.2) + V z.proj := by
  rfl
@[simp] theorem riemannianGeoHNNHamiltonian_apply (z : TauCeti.CotangentBundle I Q) :
    riemannianGeoHNNHamiltonian g V z = 2⁻¹ * z.2 ((g.inner z.proj).inverse z.2) + V z.proj := by
  rfl
variable [FiniteDimensional ℝ E]
/-- `riemannianGeoHNNHamiltonian g V` equals the hyperregular mechanical Hamiltonian of `(g, V)`. -/
theorem riemannianGeoHNNHamiltonian_eq_mechanicalHamiltonian : riemannianGeoHNNHamiltonian g V =
    (TauCeti.isHyperregularLagrangian_mechanicalLagrangian g.symm g.pos V).hamiltonian :=
  funext fun z ↦ (hamiltonian_mechanical_eq g V z).symm
/-- Smoothness (`ContMDiff`) of the coordinate-free Riemannian GeoHNN Hamiltonian on `T*Q`. -/
theorem contMDiff_riemannianGeoHNNHamiltonian [CompleteSpace E]
    [BoundarylessManifold I.tangent (TangentBundle I Q)] {V : Q → ℝ}
    (hV : ContMDiff I 𝓘(ℝ, ℝ) ∞ V) :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ (riemannianGeoHNNHamiltonian g V) := by
  rw [riemannianGeoHNNHamiltonian_eq_mechanicalHamiltonian g V]
  exact (mechanicalLagrangian_isHyperregular g V).contMDiff_hamiltonian
    (TauCeti.contMDiff_mechanicalLagrangian g.contMDiff hV)
/-- Exact energy conservation along canonical cotangent Hamiltonian IVP solutions on `T*Q`. -/
theorem riemannianGeoHNNHamiltonian_conserved_along_ivp [CompleteSpace E]
    [BoundarylessManifold I.tangent (TangentBundle I Q)] {V : Q → ℝ}
    (hV : ContMDiff I 𝓘(ℝ, ℝ) ∞ V) {calI : Set ℝ} {t₀ : ℝ}
    {z₀ : TauCeti.CotangentBundle I Q} {γ : ℝ → TauCeti.CotangentBundle I Q}
    (hconn : IsPreconnected calI) (ht₀ : t₀ ∈ calI)
    (hsol : IsManifoldIVPSolution (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      ((TauCeti.CotangentBundle.symplecticForm I Q).hamiltonianVectorField
        (riemannianGeoHNNHamiltonian g V)) calI t₀ z₀ γ)
    {t : ℝ} (ht : t ∈ calI) :
    riemannianGeoHNNHamiltonian g V (γ t) = riemannianGeoHNNHamiltonian g V z₀ :=
  hamiltonian_conserved_along_ivp TauCeti.CotangentBundle.isSymplectic_symplecticForm hconn ht₀
    hsol (fun s _ ↦ ((contMDiff_riemannianGeoHNNHamiltonian g hV) (γ s)).mdifferentiableAt
      (by simp)) ht
end CoordinateFreeGeoHNN
end SmoothAndRiemannianGeoHNN

end Papers.arxiv_2507_15678
