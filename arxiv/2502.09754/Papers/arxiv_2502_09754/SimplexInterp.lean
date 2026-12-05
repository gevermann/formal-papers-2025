module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremiah Buenger, Weizhang Huang, Erik Van
   Vleck, "Robust Adaptive Meshing, Mesh Density Functions, and Nonlocal Observations for
   Ensemble Based Data Assimilation", arXiv:2502.09754 (v1), https://arxiv.org/abs/2502.09754.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.CrouzeixRaviart
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2502_09754.MeshDensity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Determinant

/-!
# Simplicial $P^1$ Lagrange Interpolation and Anisotropic $L^\infty(K)$ / $L^2(K)$ Error Bounds

This module formalizes the simplicial $P^1$ Lagrange interpolation operator and its anisotropic
elementwise $L^\infty(K)$ and $L^2(K)$ error estimates in Lean under standard Lean axioms, forming
the finite element foundation for the nonlocal observation quadrature and goal-oriented metric
tensor derivation.

First, we define the simplicial $P^1$ Lagrange interpolant
$$(\pi_K u)(x) = \sum_{j=0}^d \lambda_j(x)\,u(x_j^K)$$
on a nondegenerate $d$-simplex $K \subset \mathbb{R}^d$ via the barycentric coordinates
`FiniteElement.barycentricCoord K`, proving vertex interpolation, exact reproduction of arbitrary
real-valued affine maps, linearity, and continuity.

Second, we define the canonical $d \times d$ element Jacobian matrix $F_K'$ of the affine chart
`FiniteElement.simplexChart K` from the standard reference $d$-simplex onto $K$, identify $F_K'$
both with `FiniteElement.affineGradMatrix (FiniteElement.simplexChart K).toAffineMap` and with the
standard-basis matrix of `(FiniteElement.simplexChart K).linear`, establish invertibility, and prove
the element volume formula $|K| = |\hat{K}|\,|\det(F_K')|$.

Third, we establish the positive semidefinite quadratic-form trace inequality
$\xi^{\mathsf{T}} Q \xi \le \mathrm{tr}(Q)\,\|\xi\|_2^2$ via spectral diagonalization and combine
it with a second-order Lagrange remainder argument along simplex segments to prove explicit $C^2$
anisotropic $L^\infty(K)$ and $L^2(K)$ interpolation error estimates with sharp constant $1$,
specialized to the symmetric matrix absolute value $|H_K|$:
$$\|u - \pi_K u\|_{L^2(K)} \le
  |K|^{1/2}\,\mathrm{tr}\!\left((F_K')^{\mathsf{T}} |H_K| F_K'\right).$$

## Main declarations

* `Papers.arxiv_2502_09754.simplexP1Interp`, `Papers.arxiv_2502_09754.simplexP1Interp_vertex`,
  and `Papers.arxiv_2502_09754.simplexP1Interp_eq_of_affine`: simplicial $P^1$ Lagrange
  interpolant, vertex interpolation, affine reproduction, linearity, and continuity.
* `Papers.arxiv_2502_09754.simplexJacobianMatrix`,
  `Papers.arxiv_2502_09754.simplexJacobianMatrix_eq_affineGradMatrix`,
  `Papers.arxiv_2502_09754.toMatrix_simplexChart_linear`, and
  `Papers.arxiv_2502_09754.volume_closedInterior_eq_mul_abs_det`: canonical element Jacobian
  matrix $F_K'$, bridge to `FiniteElement.affineGradMatrix`, determinant nonvanishing,
  invertibility, and reference-element volume scaling.
* `Papers.arxiv_2502_09754.dotProduct_mulVec_le_trace_mul_sum_sq`,
  `Papers.arxiv_2502_09754.abs_sub_simplexP1Interp_le_trace`,
  `Papers.arxiv_2502_09754.sqrt_setIntegral_sub_simplexP1Interp_sq_le`,
  `Papers.arxiv_2502_09754.abs_sub_simplexP1Interp_le_symmMatrixAbs_trace`, and
  `Papers.arxiv_2502_09754.sqrt_setIntegral_sub_simplexP1Interp_sq_le_symmMatrixAbs`: positive
  semidefinite quadratic-form trace inequality and explicit anisotropic $L^\infty(K)$ and $L^2(K)$
  $P^1$ Lagrange interpolation error bounds.

## Source correspondence

* `main.tex` (`arXiv:2502.09754v1`), Section 4.2.1
  (`\label{sec:NonLocObs}`, lines 720–736): simplicial element vertex values
  $u(x_j^K)$, element volume $|K|$, and approximate element Hessian $H_K$.
* `main.tex` (`arXiv:2502.09754v1`), Appendix A
  (`\label{AppA}`, lines 1650–1675): linear interpolation operator $\pi_h u$, reference-to-physical
  element affine Jacobian $F_K'$, matrix absolute value $|H_K| = \sqrt{H_K^2}$, and anisotropic
  $L^2(K)$ interpolation estimate
  $\|u - \pi_h u\|_{L^2(K)} \lesssim C |K|^{1/2} \mathrm{tr}((F_K')^{\mathsf{T}} |H_K| F_K')$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_09754

open MeasureTheory
open scoped Matrix

/-! ### 1. Simplicial $P^1$ Lagrange Interpolant -/

/-- Simplicial $P^1$ Lagrange interpolant on a $d$-simplex $K \subset \mathbb{R}^d$:
$$(\pi_K u)(x) = \sum_{j=0}^d \lambda_j(x)\,u(x_j^K),$$
where $\lambda_j$ are the barycentric coordinates of $K$. -/
noncomputable def simplexP1Interp {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin (d + 1), FiniteElement.barycentricCoord K j x * u (K.points j)

theorem simplexP1Interp_def {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexP1Interp K u x =
      ∑ j : Fin (d + 1), FiniteElement.barycentricCoord K j x * u (K.points j) := by
  rfl

/-- `simplexP1Interp K u` interpolates `u` at every vertex of `K`. -/
@[simp, grind =]
theorem simplexP1Interp_vertex {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin (d + 1)) :
    simplexP1Interp K u (K.points i) = u (K.points i) := by
  rw [simplexP1Interp_def]
  simp [FiniteElement.barycentricCoord_apply_vertex]

/-- Helper: every point `x` equals the barycentric linear combination of the vertices of `K`. -/
private theorem sum_barycentricCoord_smul_points {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin (d + 1), FiniteElement.barycentricCoord K j x • K.points j = x := by
  have hx : Finset.univ.affineCombination ℝ K.points
      (fun j ↦ FiniteElement.barycentricCoord K j x) = x := by
    simpa only [FiniteElement.barycentricCoord_def, FiniteElement.simplexAffineBasis_def] using
      (FiniteElement.simplexAffineBasis K).affineCombination_coord_eq_self x
  rwa [Finset.affineCombination_eq_linear_combination _ _ _
    (FiniteElement.sum_barycentricCoord K x)] at hx

/-- Helper: barycentric-weighted vertex displacements from `x` sum to zero. -/
private theorem sum_barycentricCoord_smul_points_sub {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin (d + 1), FiniteElement.barycentricCoord K j x • (K.points j - x) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib, sum_barycentricCoord_smul_points,
    ← Finset.sum_smul, FiniteElement.sum_barycentricCoord, one_smul, sub_self]

/-- `simplexP1Interp K` reproduces every real-valued affine map identically on $\mathbb{R}^d$. -/
theorem simplexP1Interp_eq_of_affine {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexP1Interp K u x = u x := by
  have hw := FiniteElement.sum_barycentricCoord K x
  have hx : Finset.univ.affineCombination ℝ K.points
      (fun j ↦ FiniteElement.barycentricCoord K j x) = x := by
    simpa only [FiniteElement.barycentricCoord_def, FiniteElement.simplexAffineBasis_def] using
      (FiniteElement.simplexAffineBasis K).affineCombination_coord_eq_self x
  have hmap := Finset.univ.map_affineCombination K.points
    (fun j ↦ FiniteElement.barycentricCoord K j x) hw u
  rw [hx, Finset.affineCombination_eq_linear_combination _ _ _ hw] at hmap
  simpa [simplexP1Interp_def, smul_eq_mul] using hmap.symm

/-- Linearity of `simplexP1Interp K` with respect to function addition. -/
theorem simplexP1Interp_add {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexP1Interp K (u + v) x = simplexP1Interp K u x + simplexP1Interp K v x := by
  simp only [simplexP1Interp_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Linearity of `simplexP1Interp K` with respect to scalar multiplication. -/
theorem simplexP1Interp_smul {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (c : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexP1Interp K (c • u) x = c * simplexP1Interp K u x := by
  rw [simplexP1Interp_def, simplexP1Interp_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- `simplexP1Interp K u` is continuous on $\mathbb{R}^d$ for every function `u`. -/
theorem continuous_simplexP1Interp {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    Continuous (simplexP1Interp K u) := by
  unfold simplexP1Interp
  suffices ∀ s : Finset (Fin (d + 1)),
      Continuous fun x ↦ ∑ j ∈ s, FiniteElement.barycentricCoord K j x * u (K.points j) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact ((FiniteElement.barycentricCoord K j).continuous_of_finiteDimensional.mul
      continuous_const).add ih

/-! ### 2. Canonical Element Jacobian Matrix and Volume Scaling -/

/-- Canonical $d \times d$ Jacobian matrix $F_K'$ of the affine chart from the standard reference
$d$-simplex onto $K$, whose $c$-th column is the edge vector $x_{c+1}^K - x_0^K$. -/
noncomputable def simplexJacobianMatrix {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r c ↦ (K.points c.succ - K.points 0).ofLp r

theorem simplexJacobianMatrix_def {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexJacobianMatrix K = Matrix.of fun r c ↦ (K.points c.succ - K.points 0).ofLp r := by
  rfl

@[simp, grind =]
theorem simplexJacobianMatrix_apply {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (r c : Fin d) :
    simplexJacobianMatrix K r c = (K.points c.succ - K.points 0).ofLp r := by
  rfl

/-- Helper: action of `(FiniteElement.simplexChart K).linear` on the $c$-th standard basis vector
`EuclideanSpace.single c 1`. -/
private theorem simplexChart_linear_single {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (c : Fin d) :
    (FiniteElement.simplexChart K).linear (EuclideanSpace.single c (1 : ℝ)) =
      K.points c.succ - K.points 0 := by
  have hv0 : FiniteElement.simplexChart K 0 = K.points 0 := by
    simpa using FiniteElement.simplexChart_apply_vertex K 0
  have hvc : FiniteElement.simplexChart K (EuclideanSpace.single c (1 : ℝ)) =
      K.points c.succ := by
    simpa [FiniteElement.refSimplex_points_succ] using
      FiniteElement.simplexChart_apply_vertex K c.succ
  calc
    (FiniteElement.simplexChart K).linear (EuclideanSpace.single c (1 : ℝ))
      = (FiniteElement.simplexChart K).toAffineMap.linear
          (EuclideanSpace.single c (1 : ℝ) -ᵥ (0 : EuclideanSpace ℝ (Fin d))) := by simp
    _ = (FiniteElement.simplexChart K).toAffineMap (EuclideanSpace.single c (1 : ℝ)) -ᵥ
          (FiniteElement.simplexChart K).toAffineMap 0 :=
        (FiniteElement.simplexChart K).toAffineMap.linear_apply_vsub _ _
    _ = K.points c.succ - K.points 0 := by
        change FiniteElement.simplexChart K (EuclideanSpace.single c (1 : ℝ)) -ᵥ
          FiniteElement.simplexChart K 0 = _
        rw [hvc, hv0, vsub_eq_sub]

/-- `simplexJacobianMatrix K` agrees with the canonical affine Jacobian matrix
`FiniteElement.affineGradMatrix (FiniteElement.simplexChart K).toAffineMap`. -/
theorem simplexJacobianMatrix_eq_affineGradMatrix {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexJacobianMatrix K =
      FiniteElement.affineGradMatrix (FiniteElement.simplexChart K).toAffineMap := by
  ext r c
  rw [simplexJacobianMatrix_apply, FiniteElement.affineGradMatrix_apply]
  change (K.points c.succ - K.points 0).ofLp r =
    ((FiniteElement.simplexChart K).linear (EuclideanSpace.single c (1 : ℝ))).ofLp r
  rw [simplexChart_linear_single]

/-- `simplexJacobianMatrix K` represents the linear part `(FiniteElement.simplexChart K).linear`
with respect to the standard orthonormal coordinates on `EuclideanSpace ℝ (Fin d)`. -/
theorem toMatrix_simplexChart_linear {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (FiniteElement.simplexChart K).linear.toLinearMap =
      simplexJacobianMatrix K := by
  ext r c
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  change ((FiniteElement.simplexChart K).linear (EuclideanSpace.single c (1 : ℝ))).ofLp r = _
  rw [simplexChart_linear_single, simplexJacobianMatrix_apply]

/-- Coordinate action of `(FiniteElement.simplexChart K).linear` via `simplexJacobianMatrix K`. -/
theorem ofLp_simplexChart_linear {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (v : EuclideanSpace ℝ (Fin d)) :
    ((FiniteElement.simplexChart K).linear v).ofLp = simplexJacobianMatrix K *ᵥ v.ofLp := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hm := LinearMap.toMatrix_mulVec_repr b b
    (FiniteElement.simplexChart K).linear.toLinearMap v
  rw [toMatrix_simplexChart_linear] at hm
  ext r
  have hrepr : ∀ w : EuclideanSpace ℝ (Fin d), (b.repr w : Fin d → ℝ) = w.ofLp := fun w ↦ by
    ext i; simp [b]
  simpa [hrepr] using (congrFun hm r).symm

/-- Determinant agreement between `simplexJacobianMatrix K` and
`(FiniteElement.simplexChart K).linear`. -/
theorem det_simplexJacobianMatrix {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (simplexJacobianMatrix K).det =
      LinearMap.det (FiniteElement.simplexChart K).linear.toLinearMap := by
  rw [← toMatrix_simplexChart_linear K, LinearMap.det_toMatrix]

/-- The Jacobian determinant of any nondegenerate $d$-simplex is nonzero. -/
theorem det_simplexJacobianMatrix_ne_zero {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (simplexJacobianMatrix K).det ≠ 0 := by
  rw [det_simplexJacobianMatrix]
  exact abs_pos.mp (FiniteElement.abs_det_simplexChart_pos K)

/-- `simplexJacobianMatrix K` is invertible (`IsUnit`) for every $d$-simplex `K`. -/
theorem isUnit_simplexJacobianMatrix {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    IsUnit (simplexJacobianMatrix K) := by
  exact (simplexJacobianMatrix K).isUnit_iff_isUnit_det.mpr
    (det_simplexJacobianMatrix_ne_zero K).isUnit

/-- Volume formula relating `K.closedInterior` to `(FiniteElement.refSimplex d).closedInterior`
and `|(simplexJacobianMatrix K).det|`. -/
theorem volume_closedInterior_eq_mul_abs_det {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (MeasureTheory.volume K.closedInterior).toReal =
      (MeasureTheory.volume (FiniteElement.refSimplex d).closedInterior).toReal *
        |(simplexJacobianMatrix K).det| := by
  have hint := FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul K fun _ ↦ (1 : ℝ)
  simp only [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
    MeasureTheory.measureReal_def, ← det_simplexJacobianMatrix K] at hint
  linarith

/-! ### 3. Anisotropic $L^\infty(K)$ and $L^2(K)$ Error Estimates -/

/-- Positive semidefinite quadratic-form trace inequality: for any $d \times d$ positive
semidefinite real matrix $Q$ and vector $\xi \in \mathbb{R}^d$,
$\xi^{\mathsf{T}} Q \xi \le \mathrm{tr}(Q) \sum_i \xi_i^2$. -/
theorem dotProduct_mulVec_le_trace_mul_sum_sq {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef) (ξ : Fin d → ℝ) :
    dotProduct ξ (Q *ᵥ ξ) ≤ Q.trace * ∑ i : Fin d, (ξ i) ^ 2 := by
  let hQh := hQ.isHermitian
  let U : Matrix (Fin d) (Fin d) ℝ := (hQh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let lam := hQh.eigenvalues
  let η : Fin d → ℝ := Uᵀ *ᵥ ξ
  have hlam_nn : ∀ i, 0 ≤ lam i := hQ.eigenvalues_nonneg
  have hU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hQh.eigenvectorUnitary
  have hspec : Q = U * Matrix.diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hQh.spectral_theorem
  have htr : Q.trace = ∑ i : Fin d, lam i := by simpa [lam] using hQh.trace_eq_sum_eigenvalues
  have hquad : dotProduct ξ (Q *ᵥ ξ) = ∑ i : Fin d, lam i * (η i) ^ 2 := by
    rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    change dotProduct η (Matrix.diagonal lam *ᵥ η) = _
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hnorm_eq : ∑ i : Fin d, (η i) ^ 2 = ∑ i : Fin d, (ξ i) ^ 2 := by
    have hdot : dotProduct η η = dotProduct ξ ξ := by
      dsimp [η]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hU,
        Matrix.one_mulVec]
    simpa only [dotProduct, sq] using hdot
  rw [hquad, ← hnorm_eq, htr, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ ↦ hlam_nn j) (Finset.mem_univ i)) (sq_nonneg (η i))

/-- Helper: 1D second-order Lagrange remainder on $[0, 1]$ proved via double Rolle's theorem. -/
private theorem exists_second_order_lagrange_remainder {g g' g'' : ℝ → ℝ}
    (hg' : ∀ t, HasDerivAt g (g' t) t) (hg'' : ∀ t, HasDerivAt g' (g'' t) t) :
    ∃ τ ∈ Set.Ioo (0 : ℝ) 1, g 1 - g 0 - g' 0 = (1 / 2 : ℝ) * g'' τ := by
  let R : ℝ := g 1 - g 0 - g' 0
  let h : ℝ → ℝ := fun t ↦ g t - g 0 - t * g' 0 - R * t ^ 2
  let h' : ℝ → ℝ := fun t ↦ g' t - g' 0 - R * (2 * t)
  let h'' : ℝ → ℝ := fun t ↦ g'' t - 2 * R
  have hh_deriv : ∀ t, HasDerivAt h (h' t) t := fun t ↦ by
    have ht1 : HasDerivAt (fun s : ℝ ↦ s * g' 0) (1 * g' 0) t := (hasDerivAt_id t).mul_const _
    have ht2 : HasDerivAt (fun s : ℝ ↦ R * s ^ 2) (R * ((2 : ℕ) * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul R
    have hd := (((hg' t).sub_const (g 0)).fun_sub ht1).fun_sub ht2
    convert hd using 1; dsimp [h']; ring
  have hh'_deriv : ∀ t, HasDerivAt h' (h'' t) t := fun t ↦ by
    have ht : HasDerivAt (fun s : ℝ ↦ R * (2 * s)) (R * (2 * 1)) t :=
      ((hasDerivAt_id t).const_mul 2).const_mul R
    have hd := ((hg'' t).sub_const (g' 0)).fun_sub ht
    convert hd using 1; dsimp [h'']; ring
  have hh_cont : Continuous h :=
    continuous_iff_continuousAt.mpr fun t ↦ (hh_deriv t).continuousAt
  have h01 : h 0 = h 1 := by dsimp [h, R]; ring
  obtain ⟨c, hc, hderiv_c⟩ := exists_deriv_eq_zero zero_lt_one hh_cont.continuousOn h01
  rw [(hh_deriv c).deriv] at hderiv_c
  have hh'_cont : Continuous h' :=
    continuous_iff_continuousAt.mpr fun t ↦ (hh'_deriv t).continuousAt
  have h'0c : h' 0 = h' c := by rw [hderiv_c]; dsimp [h']; ring
  obtain ⟨τ, hτ, hderiv_τ⟩ := exists_deriv_eq_zero hc.1 hh'_cont.continuousOn h'0c
  rw [(hh'_deriv τ).deriv] at hderiv_τ
  refine ⟨τ, ⟨hτ.1, hτ.2.trans hc.2⟩, ?_⟩
  dsimp [h'', R] at hderiv_τ; linarith

/-- Helper: sum of squares of nonnegative reals is bounded by the square of their sum. -/
private theorem sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  rw [sq (∑ i ∈ s, f i), Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hi) (hf i hi)

/-- Helper: for any $x \in K.\mathrm{closedInterior}$ and vertex $j$, $x_j^K - x = F_K' \xi_j$
for a reference displacement $\xi_j \in \mathbb{R}^d$ satisfying $\sum_r \xi_{j,r}^2 \le 2$. -/
private theorem exists_ref_displacement_sum_sq_le_two {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K.closedInterior) (j : Fin (d + 1)) :
    ∃ ξ : Fin d → ℝ,
      (K.points j - x).ofLp = simplexJacobianMatrix K *ᵥ ξ ∧ ∑ r : Fin d, (ξ r) ^ 2 ≤ 2 := by
  let lam : Fin (d + 1) → ℝ := fun k ↦ FiniteElement.barycentricCoord K k x
  have hlam_nn : ∀ k, 0 ≤ lam k :=
    (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg K x).mp hx
  have hlam_sum : ∑ k : Fin (d + 1), lam k = 1 := FiniteElement.sum_barycentricCoord K x
  have hsum_succ : ∑ c : Fin d, lam c.succ = 1 - lam 0 := by
    rw [Fin.sum_univ_succ] at hlam_sum; linarith
  have hx_sub : (x - K.points 0).ofLp = simplexJacobianMatrix K *ᵥ (fun c ↦ lam c.succ) := by
    have hx_comb : x - K.points 0 = ∑ k : Fin (d + 1), lam k • (K.points k - K.points 0) := by
      simp only [lam, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        FiniteElement.sum_barycentricCoord, one_smul, sum_barycentricCoord_smul_points]
    rw [Fin.sum_univ_succ, sub_self, smul_zero, zero_add] at hx_comb
    ext r
    rw [hx_comb, WithLp.ofLp_sum]
    simp only [WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, simplexJacobianMatrix_apply]
    exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  refine Fin.cases ?_ (fun m ↦ ?_) j
  · refine ⟨fun c ↦ -lam c.succ, ?_, ?_⟩
    · have hneg : (K.points 0 - x).ofLp = -(x - K.points 0).ofLp := by
        ext r; simp
      rw [hneg, hx_sub, ← Matrix.mulVec_neg]; rfl
    · have hsq : ∑ c : Fin d, (-lam c.succ) ^ 2 ≤ (∑ c : Fin d, lam c.succ) ^ 2 := by
        simpa only [neg_sq] using
          sum_sq_le_sq_sum_of_nonneg Finset.univ (fun c _ ↦ hlam_nn c.succ)
      have hle1 : ∑ c : Fin d, lam c.succ ≤ 1 := by linarith [hlam_nn 0]
      have hnn : 0 ≤ ∑ c : Fin d, lam c.succ :=
        Finset.sum_nonneg fun c _ ↦ hlam_nn c.succ
      have hpow : (∑ c : Fin d, lam c.succ) ^ 2 ≤ 1 := by nlinarith
      linarith
  · refine ⟨fun c ↦ (if c = m then 1 else 0) - lam c.succ, ?_, ?_⟩
    · ext r
      have hm_col : (K.points m.succ - K.points 0).ofLp r =
          (simplexJacobianMatrix K *ᵥ fun c ↦ if c = m then (1 : ℝ) else 0) r := by
        simp [Matrix.mulVec, dotProduct]
      have hsplit : (K.points m.succ - x).ofLp r =
          (K.points m.succ - K.points 0).ofLp r - (x - K.points 0).ofLp r := by simp
      rw [hsplit, hm_col, congrFun hx_sub r, ← Pi.sub_apply, ← Matrix.mulVec_sub]
      rfl
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      simp only [ite_true]
      have herase_eq : ∑ c ∈ Finset.univ.erase m,
            ((if c = m then (1 : ℝ) else 0) - lam c.succ) ^ 2 =
          ∑ c ∈ Finset.univ.erase m, (lam c.succ) ^ 2 := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        rw [ite_eq_right_iff.mpr fun hcm ↦ absurd hcm (Finset.ne_of_mem_erase hc), zero_sub,
          neg_sq]
      rw [herase_eq]
      have hS_le : ∑ c ∈ Finset.univ.erase m, (lam c.succ) ^ 2 ≤
          (∑ c ∈ Finset.univ.erase m, lam c.succ) ^ 2 :=
        sum_sq_le_sq_sum_of_nonneg _ (fun c _ ↦ hlam_nn c.succ)
      have hS_sum : lam m.succ + ∑ c ∈ Finset.univ.erase m, lam c.succ = 1 - lam 0 :=
        (Finset.add_sum_erase Finset.univ (fun c : Fin d ↦ lam c.succ)
          (Finset.mem_univ m)).trans hsum_succ
      have hS_nn : 0 ≤ ∑ c ∈ Finset.univ.erase m, lam c.succ :=
        Finset.sum_nonneg fun c _ ↦ hlam_nn c.succ
      have hm_nn := hlam_nn m.succ
      have h0_nn := hlam_nn 0
      nlinarith

/-- Pointwise $L^\infty(K)$ error bound for simplicial $P^1$ Lagrange interpolation with explicit
constant $1$: if $u \in C^2(\mathbb{R}^d)$ and a positive semidefinite matrix $P$ dominates the
second derivative $|D^2 u(y)[v, v]| \le v^{\mathsf{T}} P v$ on $K$, then
$|u(x) - (\pi_K u)(x)| \le \mathrm{tr}((F_K')^{\mathsf{T}} P F_K')$ for every $x \in K$. -/
theorem abs_sub_simplexP1Interp_le_trace {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP_psd : P.PosSemidef)
    (hP_bound : ∀ y ∈ K.closedInterior, ∀ v : EuclideanSpace ℝ (Fin d),
      |fderiv ℝ (fderiv ℝ u) y v v| ≤ dotProduct v.ofLp (P *ᵥ v.ofLp))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K.closedInterior) :
    |u x - simplexP1Interp K u x| ≤
      ((simplexJacobianMatrix K)ᵀ * P * simplexJacobianMatrix K).trace := by
  let F := simplexJacobianMatrix K
  let Q := Fᵀ * P * F
  have hQ_psd : Q.PosSemidef := by
    simpa [Q, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP_psd.conjTranspose_mul_mul_same F
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hfu_diff : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hconv : Convex ℝ K.closedInterior :=
    K.convexHull_eq_closedInterior ▸ convex_convexHull ℝ (Set.range K.points)
  have hvertex_rem : ∀ j : Fin (d + 1),
      |u (K.points j) - u x - fderiv ℝ u x (K.points j - x)| ≤ Q.trace := fun j ↦ by
    let w := K.points j - x
    let g : ℝ → ℝ := fun t ↦ u (x + t • w)
    let g' : ℝ → ℝ := fun t ↦ fderiv ℝ u (x + t • w) w
    let g'' : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ u) (x + t • w) w w
    have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • w) w t := fun t ↦ by
      simpa [one_smul] using ((hasDerivAt_id t).smul_const w).const_add x
    have hg' : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦
      (hu_diff (x + t • w)).hasFDerivAt.comp_hasDerivAt t (hγ t)
    have hg'' : ∀ t : ℝ, HasDerivAt g' (g'' t) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ u (x + s • w))
          (fderiv ℝ (fderiv ℝ u) (x + t • w) w) t :=
        (hfu_diff (x + t • w)).hasFDerivAt.comp_hasDerivAt t (hγ t)
      exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt t h1
    obtain ⟨τ, hτ, hrem⟩ := exists_second_order_lagrange_remainder hg' hg''
    have hg0 : g 0 = u x := by simp [g]
    have hg1 : g 1 = u (K.points j) := by simp [g, w]
    have hg'0 : g' 0 = fderiv ℝ u x w := by simp [g']
    rw [hg1, hg0, hg'0] at hrem
    have hmem : x + τ • w ∈ K.closedInterior := by
      have heq : x + τ • w = (1 - τ) • x + τ • K.points j := by
        dsimp [w]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [heq]
      exact hconv hx (K.point_mem_closedInterior j) (sub_nonneg.mpr hτ.2.le) hτ.1.le (by ring)
    obtain ⟨ξ, hξ_eq, hξ_sq⟩ := exists_ref_displacement_sum_sq_le_two K hx j
    have hw_quad : dotProduct w.ofLp (P *ᵥ w.ofLp) = dotProduct ξ (Q *ᵥ ξ) := by
      have hw_ofLp : w.ofLp = F *ᵥ ξ := hξ_eq
      rw [hw_ofLp]
      symm
      dsimp [Q]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hQ_tr_nn : 0 ≤ Q.trace := by
      rw [show Q.trace = ∑ i, hQ_psd.isHermitian.eigenvalues i by
        simpa using hQ_psd.isHermitian.trace_eq_sum_eigenvalues]
      exact Finset.sum_nonneg fun i _ ↦ hQ_psd.eigenvalues_nonneg i
    have hquad_le : dotProduct w.ofLp (P *ᵥ w.ofLp) ≤ 2 * Q.trace := by
      calc
        dotProduct w.ofLp (P *ᵥ w.ofLp) = dotProduct ξ (Q *ᵥ ξ) := hw_quad
        _ ≤ Q.trace * ∑ r : Fin d, (ξ r) ^ 2 := dotProduct_mulVec_le_trace_mul_sum_sq hQ_psd ξ
        _ ≤ Q.trace * 2 := mul_le_mul_of_nonneg_left hξ_sq hQ_tr_nn
        _ = 2 * Q.trace := mul_comm _ _
    have habs_g'' : |g'' τ| ≤ 2 * Q.trace :=
      (hP_bound (x + τ • w) hmem w).trans hquad_le
    rw [hrem, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  let lam : Fin (d + 1) → ℝ := fun j ↦ FiniteElement.barycentricCoord K j x
  have hlam_nn : ∀ j, 0 ≤ lam j :=
    (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg K x).mp hx
  have hlam_sum : ∑ j : Fin (d + 1), lam j = 1 := FiniteElement.sum_barycentricCoord K x
  have hlin_zero : ∑ j : Fin (d + 1), lam j * fderiv ℝ u x (K.points j - x) = 0 := by
    have hmap := congrArg (fderiv ℝ u x) (sum_barycentricCoord_smul_points_sub K x)
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero, lam] using hmap
  have hdiff_eq : simplexP1Interp K u x - u x =
      ∑ j : Fin (d + 1), lam j * (u (K.points j) - u x - fderiv ℝ u x (K.points j - x)) := by
    have hu_sum : u x = ∑ j : Fin (d + 1), lam j * u x := by
      rw [← Finset.sum_mul, hlam_sum, one_mul]
    calc
      simplexP1Interp K u x - u x
        = (∑ j : Fin (d + 1), lam j * u (K.points j)) -
            (∑ j : Fin (d + 1), lam j * u x) -
            ∑ j : Fin (d + 1), lam j * fderiv ℝ u x (K.points j - x) := by
          rw [simplexP1Interp_def, ← hu_sum, hlin_zero, sub_zero]
      _ = ∑ j : Fin (d + 1), lam j *
            (u (K.points j) - u x - fderiv ℝ u x (K.points j - x)) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [abs_sub_comm, hdiff_eq]
  calc
    |∑ j : Fin (d + 1), lam j * (u (K.points j) - u x - fderiv ℝ u x (K.points j - x))|
      ≤ ∑ j : Fin (d + 1), |lam j * (u (K.points j) - u x - fderiv ℝ u x (K.points j - x))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin (d + 1), lam j * |u (K.points j) - u x - fderiv ℝ u x (K.points j - x)| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hlam_nn j)]
    _ ≤ ∑ j : Fin (d + 1), lam j * Q.trace :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hvertex_rem j) (hlam_nn j)
    _ = Q.trace := by rw [← Finset.sum_mul, hlam_sum, one_mul]

/-- Anisotropic $L^2(K)$ error bound for simplicial $P^1$ Lagrange interpolation with explicit
constant $1$:
$$\|u - \pi_K u\|_{L^2(K)} \le |K|^{1/2}\,\mathrm{tr}\!\left((F_K')^{\mathsf{T}} P F_K'\right).$$ -/
theorem sqrt_setIntegral_sub_simplexP1Interp_sq_le {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP_psd : P.PosSemidef)
    (hP_bound : ∀ y ∈ K.closedInterior, ∀ v : EuclideanSpace ℝ (Fin d),
      |fderiv ℝ (fderiv ℝ u) y v v| ≤ dotProduct v.ofLp (P *ᵥ v.ofLp)) :
    Real.sqrt (∫ x in K.closedInterior, (u x - simplexP1Interp K u x) ^ 2) ≤
      Real.sqrt (MeasureTheory.volume K.closedInterior).toReal *
        ((simplexJacobianMatrix K)ᵀ * P * simplexJacobianMatrix K).trace := by
  let T_tr := ((simplexJacobianMatrix K)ᵀ * P * simplexJacobianMatrix K).trace
  have hQ_psd : ((simplexJacobianMatrix K)ᵀ * P * simplexJacobianMatrix K).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP_psd.conjTranspose_mul_mul_same (simplexJacobianMatrix K)
  have hT_nn : 0 ≤ T_tr := by
    dsimp [T_tr]
    rw [show ((simplexJacobianMatrix K)ᵀ * P * simplexJacobianMatrix K).trace =
        ∑ i, hQ_psd.isHermitian.eigenvalues i by
      simpa using hQ_psd.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.sum_nonneg fun i _ ↦ hQ_psd.eigenvalues_nonneg i
  have hf_cont : Continuous (fun x ↦ (u x - simplexP1Interp K u x) ^ 2) :=
    (hu.continuous.sub (continuous_simplexP1Interp K u)).pow 2
  have hf_int : IntegrableOn (fun x ↦ (u x - simplexP1Interp K u x) ^ 2)
      K.closedInterior MeasureTheory.volume :=
    hf_cont.continuousOn.integrableOn_compact (FiniteElement.isCompact_closedInterior K)
  have hc_int : IntegrableOn (fun _ ↦ T_tr ^ 2) K.closedInterior MeasureTheory.volume :=
    integrableOn_const (FiniteElement.isCompact_closedInterior K).measure_lt_top.ne
  have hmono : ∫ x in K.closedInterior, (u x - simplexP1Interp K u x) ^ 2 ≤
      ∫ _ in K.closedInterior, T_tr ^ 2 := by
    refine MeasureTheory.setIntegral_mono_on hf_int hc_int
      (FiniteElement.isClosed_closedInterior K).measurableSet fun x hx ↦ ?_
    rw [← sq_abs (u x - simplexP1Interp K u x)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_sub_simplexP1Interp_le_trace K hu hP_psd hP_bound hx) 2
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def] at hmono
  calc
    Real.sqrt (∫ x in K.closedInterior, (u x - simplexP1Interp K u x) ^ 2)
      ≤ Real.sqrt ((MeasureTheory.volume K.closedInterior).toReal * T_tr ^ 2) :=
        Real.sqrt_le_sqrt hmono
    _ = Real.sqrt (MeasureTheory.volume K.closedInterior).toReal * T_tr := by
        rw [Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_sq hT_nn]

/-- Specialization of `abs_sub_simplexP1Interp_le_trace` to the matrix absolute value $|H_K|$ of a
symmetric Hessian bound $H_K$. -/
theorem abs_sub_simplexP1Interp_le_symmMatrixAbs_trace {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    {H_K : Matrix (Fin d) (Fin d) ℝ} (hH_symm : H_K.IsSymm)
    (hH_bound : ∀ y ∈ K.closedInterior, ∀ v : EuclideanSpace ℝ (Fin d),
      |fderiv ℝ (fderiv ℝ u) y v v| ≤ |dotProduct v.ofLp (H_K *ᵥ v.ofLp)|)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K.closedInterior) :
    |u x - simplexP1Interp K u x| ≤
      ((simplexJacobianMatrix K)ᵀ * symmMatrixAbs H_K * simplexJacobianMatrix K).trace := by
  exact abs_sub_simplexP1Interp_le_trace K hu (posSemidef_symmMatrixAbs H_K)
    (fun y hy v ↦ (hH_bound y hy v).trans (abs_dotProduct_mulVec_le_symmMatrixAbs hH_symm v.ofLp))
    hx

/-- Specialization of `sqrt_setIntegral_sub_simplexP1Interp_sq_le` to `symmMatrixAbs H_K`:
$$\|u - \pi_K u\|_{L^2(K)} \le
  |K|^{1/2}\,\mathrm{tr}\!\left((F_K')^{\mathsf{T}} |H_K| F_K'\right).$$ -/
theorem sqrt_setIntegral_sub_simplexP1Interp_sq_le_symmMatrixAbs {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    {H_K : Matrix (Fin d) (Fin d) ℝ} (hH_symm : H_K.IsSymm)
    (hH_bound : ∀ y ∈ K.closedInterior, ∀ v : EuclideanSpace ℝ (Fin d),
      |fderiv ℝ (fderiv ℝ u) y v v| ≤ |dotProduct v.ofLp (H_K *ᵥ v.ofLp)|) :
    Real.sqrt (∫ x in K.closedInterior, (u x - simplexP1Interp K u x) ^ 2) ≤
      Real.sqrt (MeasureTheory.volume K.closedInterior).toReal *
        ((simplexJacobianMatrix K)ᵀ * symmMatrixAbs H_K * simplexJacobianMatrix K).trace := by
  exact sqrt_setIntegral_sub_simplexP1Interp_sq_le K hu (posSemidef_symmMatrixAbs H_K)
    fun y hy v ↦ (hH_bound y hy v).trans (abs_dotProduct_mulVec_le_symmMatrixAbs hH_symm v.ofLp)

end Papers.arxiv_2502_09754
