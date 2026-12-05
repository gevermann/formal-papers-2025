module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constant Pinteaux, Gijs M. Tuynman, "The
   rolling tangent space, a forgotten vision on parallel transport and geodesics",
   arXiv:2510.10247v2, https://arxiv.org/abs/2510.10247v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10247.VariationalGeodesics
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Geodesic Equations in Local Submanifold Coordinates

This module formalizes the induced Riemannian metric, Christoffel symbols, coordinate covariant
acceleration, and arbitrary-speed local-coordinate geodesic equations on an embedded $C^2$
submanifold $M \subset \mathbb{R}^\nu$ for Constant Pinteaux and Gijs M. Tuynman, *The rolling
tangent space, a forgotten vision on parallel transport and geodesics* (`arXiv:2510.10247v2`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_10247.coordBasisVec`, `Papers.arxiv_2510_10247.coordMetric`,
  `Papers.arxiv_2510_10247.invCoordMetric`, `Papers.arxiv_2510_10247.coordMetricBilin`:
  coordinate partial-derivative basis vectors $\partial_i \psi(u)$, induced Gram metric matrix
  $\mathbf{g}_{ij}(u) = \langle \partial_i \psi(u), \partial_j \psi(u) \rangle$, inverse matrix
  $\mathbf{g}^{-1}(u)$, and continuous bilinear metric field on $\mathbb{R}^n$.
- `Papers.arxiv_2510_10247.coordChristoffel`,
  `Papers.arxiv_2510_10247.coordChristoffel_eq_christoffelSecondKind`,
  `Papers.arxiv_2510_10247.coordChristoffel_eq_invCoordMetric_inner_fderiv2`:
  classical coordinate Christoffel symbols $\Gamma^j_{\ell k}(u)$, exact agreement with
  `TauCeti.Manifold.christoffelSecondKind`, and the Gauss second-derivative projection identity
  $\Gamma^j_{\ell k}(u) = \sum_m g^{jm}(u) \langle \partial_m \psi(u),
  \partial_\ell \partial_k \psi(u) \rangle$.
- `Papers.arxiv_2510_10247.coordCovariantAccel`,
  `Papers.arxiv_2510_10247.covariantDerivAlong_deriv_coord_eq`,
  `Papers.arxiv_2510_10247.isGeodesicAlong_coord_iff`:
  coordinate covariant acceleration $c_j''(t) + \sum_{k,\ell} \Gamma^j_{\ell k}(c(t))
  c_\ell'(t) c_k'(t)$, local-coordinate expansion of $\frac{D\gamma'}{dt}(t)$, and the sharp
  bidirectional characterization of arbitrary-speed geodesics in local coordinates.
- `Papers.arxiv_2510_10247.sphericalChartDomainS2`,
  `Papers.arxiv_2510_10247.sphericalParamS2`,
  `Papers.arxiv_2510_10247.expEquatorIntervalS2`,
  `Papers.arxiv_2510_10247.expEquatorCoordS2`,
  `Papers.arxiv_2510_10247.counterexample_printed_geodesic_coord_eq`:
  spherical-coordinate parametrization on $S^2 \subset \mathbb{R}^3$ and exponentially
  reparametrized equator geodesic $c(t) = (e^t, 0)$ disproving the unmultiplied right-hand side.

## Source correspondence

- `RollingTanSpace260520_arXiv.tex` lines 2616–2630: `coordBasisVec`, `coordMetric`,
  `invCoordMetric`, `coordMetricBilin`, `coordChristoffel`,
  `coordChristoffel_eq_christoffelSecondKind`, `coordChristoffel_eq_invCoordMetric_inner_fderiv2`,
  `coordCovariantAccel`, `covariantDerivAlong_deriv_coord_eq`, `isGeodesicAlong_coord_iff`.

## Formalization Notes

- In `\label{ExpressionEquationsGeodesiquesCoordonneesLocales}`
  (`RollingTanSpace260520_arXiv.tex`, lines 2620–2626, `arXiv:2510.10247v2`), the right-hand side
  of the $j$-th coordinate geodesic equation omits the factor $c_j'(t)$, equating the $j$-th
  vector component of $\frac{D\gamma'}{dt}(t)$ to the scalar tangential-acceleration ratio
  $\langle \gamma'(t), \frac{D\gamma'}{dt}(t) \rangle / \|\gamma'(t)\|^2$ independent of $j$. On
  $S^2 \subset \mathbb{R}^3$ in spherical coordinates $\psi(u_0, u_1) = (\cos u_1 \cos u_0,
  \cos u_1 \sin u_0, \sin u_1)$ along the regular geodesic $c(t) = (e^t, 0)$ at $t = 0$, the
  latitude component $j = 1$ has left-hand side $0$ while the printed right-hand side equals $1$
  (`counterexample_printed_geodesic_coord_eq`). Multiplying the right-hand side by $c_j'(t)$
  yields the exact equivalence (`isGeodesicAlong_coord_iff`). See
  `README.md#formalization-notes`.
-/

public section

open scoped ContDiff InnerProductSpace Manifold Matrix Topology

namespace Papers.arxiv_2510_10247

/-! ### Induced metric and Christoffel symbols in local coordinates -/

section LocalCoordinateMetricAndChristoffel

variable {ν n : ℕ}

private theorem pi_eq_sum_single (v : Fin n → ℝ) :
    v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

/-- The $i$-th coordinate basis vector $\partial_i \psi(u) = d\psi_u(e_i) \in \mathbb{R}^\nu$ of a
local parametrization $\psi : \mathbb{R}^n \to \mathbb{R}^\nu$ at $u \in \mathbb{R}^n$. -/
noncomputable def coordBasisVec (ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν))
    (u : Fin n → ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin ν) :=
  fderiv ℝ ψ u (Pi.single i 1)

/-- Definitional unfolding of `coordBasisVec` as an $n$-tuple of ambient vectors. -/
theorem coordBasisVec_def (ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν)) (u : Fin n → ℝ) :
    coordBasisVec ψ u = fun i ↦ fderiv ℝ ψ u (Pi.single i 1) := by rfl

/-- Evaluation of `coordBasisVec` on the $i$-th standard basis index. -/
@[simp]
theorem coordBasisVec_apply (ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν))
    (u : Fin n → ℝ) (i : Fin n) :
    coordBasisVec ψ u i = fderiv ℝ ψ u (Pi.single i 1) := by rfl

/-- The Fréchet derivative $d\psi_u(v)$ expands in `coordBasisVec ψ u` with coefficients $v_i$. -/
theorem fderiv_eq_sum_coordBasisVec (ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν))
    (u v : Fin n → ℝ) :
    fderiv ℝ ψ u v = ∑ i : Fin n, v i • coordBasisVec ψ u i := by
  conv_lhs => rw [pi_eq_sum_single v]
  simp only [map_sum, map_smul, coordBasisVec_apply]

/-- The induced Riemannian metric matrix $\mathbf{g}_{ij}(u) =
\langle \partial_i \psi(u), \partial_j \psi(u) \rangle$ of a parametrization $\psi$ at $u$. -/
noncomputable def coordMetric (ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν))
    (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ⟪coordBasisVec ψ u i, coordBasisVec ψ u j⟫_ℝ

/-- Definitional unfolding of `coordMetric`. -/
theorem coordMetric_def (ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν)) (u : Fin n → ℝ) :
    coordMetric ψ u = Matrix.of fun i j ↦ ⟪coordBasisVec ψ u i, coordBasisVec ψ u j⟫_ℝ := by rfl

/-- Entrywise evaluation of `coordMetric`. -/
@[simp]
theorem coordMetric_apply (ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν))
    (u : Fin n → ℝ) (i j : Fin n) :
    coordMetric ψ u i j = ⟪coordBasisVec ψ u i, coordBasisVec ψ u j⟫_ℝ := by rfl

/-- Symmetry of the entries of `coordMetric`. -/
theorem coordMetric_symm (ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν))
    (u : Fin n → ℝ) (i j : Fin n) :
    coordMetric ψ u i j = coordMetric ψ u j i := by
  simp only [coordMetric_apply, real_inner_comm]

/-- The induced metric matrix `coordMetric ψ u` is symmetric. -/
theorem coordMetric_isSymm (ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν)) (u : Fin n → ℝ) :
    (coordMetric ψ u).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, coordMetric_symm]

/-- Ambient inner product of linear combinations of `coordBasisVec ψ u` via `coordMetric ψ u`. -/
theorem inner_sum_coordBasisVec (ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν))
    (u v w : Fin n → ℝ) :
    ⟪∑ i : Fin n, v i • coordBasisVec ψ u i, ∑ m : Fin n, w m • coordBasisVec ψ u m⟫_ℝ =
      ∑ i : Fin n, ∑ m : Fin n, v i * coordMetric ψ u i m * w m := by
  rw [sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real, coordMetric_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- When `coordBasisVec ψ u` is linearly independent, `coordMetric ψ u` is invertible. -/
theorem isUnit_coordMetric_of_linearIndependent
    {ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν)} {u : Fin n → ℝ}
    (hli : LinearIndependent ℝ (coordBasisVec ψ u)) :
    IsUnit (coordMetric ψ u) := by
  have heq : coordMetric ψ u = frameMetric (fun i (_ : ℝ) ↦ coordBasisVec ψ u i) 0 := by
    ext i j; simp only [coordMetric_apply, frameMetric_apply]
  exact heq ▸ isUnit_frameMetric_of_linearIndependent hli

/-- The inverse metric matrix $\mathbf{g}^{-1}(u) = (\mathrm{coordMetric}\;\psi\;u)^{-1}$. -/
noncomputable def invCoordMetric (ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν))
    (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (coordMetric ψ u)⁻¹

/-- Definitional unfolding of `invCoordMetric`. -/
theorem invCoordMetric_def (ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν)) (u : Fin n → ℝ) :
    invCoordMetric ψ u = (coordMetric ψ u)⁻¹ := by rfl

/-- Left inverse identity $\mathbf{g}^{-1}(u)\mathbf{g}(u) = I_n$ under linear independence. -/
theorem invCoordMetric_mul_coordMetric
    {ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν)} {u : Fin n → ℝ}
    (hli : LinearIndependent ℝ (coordBasisVec ψ u)) :
    invCoordMetric ψ u * coordMetric ψ u = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_coordMetric_of_linearIndependent hli))

/-- Right inverse identity $\mathbf{g}(u)\mathbf{g}^{-1}(u) = I_n$ under linear independence. -/
theorem coordMetric_mul_invCoordMetric
    {ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν)} {u : Fin n → ℝ}
    (hli : LinearIndependent ℝ (coordBasisVec ψ u)) :
    coordMetric ψ u * invCoordMetric ψ u = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_coordMetric_of_linearIndependent hli))

/-- Continuous bilinear-form field $(v, w) \mapsto \langle d\psi_u(v), d\psi_u(w) \rangle$ on
$\mathbb{R}^n$ representing the pullback metric $\psi^* \langle \cdot, \cdot \rangle$. -/
noncomputable def coordMetricBilin (ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν))
    (u : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ (Fin n → ℝ) (EuclideanSpace ℝ (Fin ν)) ℝ).flip
    (fderiv ℝ ψ u)).comp ((innerSL ℝ).comp (fderiv ℝ ψ u))

/-- Definitional unfolding of `coordMetricBilin`. -/
theorem coordMetricBilin_def (ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν)) (u : Fin n → ℝ) :
    coordMetricBilin ψ u =
      ((ContinuousLinearMap.compL ℝ (Fin n → ℝ) (EuclideanSpace ℝ (Fin ν)) ℝ).flip
        (fderiv ℝ ψ u)).comp ((innerSL ℝ).comp (fderiv ℝ ψ u)) := by rfl

/-- Evaluation of `coordMetricBilin` on coordinate tangent vectors $v, w \in \mathbb{R}^n$. -/
@[simp]
theorem coordMetricBilin_apply (ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν))
    (u v w : Fin n → ℝ) :
    coordMetricBilin ψ u v w = ⟪fderiv ℝ ψ u v, fderiv ℝ ψ u w⟫_ℝ := by rfl

/-- The bilinear form underlying `coordMetricBilin ψ u` is symmetric at every $u$. -/
theorem isSymm_toBilinForm_coordMetricBilin
    (ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν)) (u : Fin n → ℝ) :
    (coordMetricBilin ψ u).toBilinForm.IsSymm :=
  ContinuousLinearMap.isSymm_toBilinForm_iff.mpr fun v w ↦ by
    simp only [coordMetricBilin_apply, real_inner_comm]

/-- In the standard basis of $\mathbb{R}^n$, the Gram matrix of `coordMetricBilin ψ u` equals
`coordMetric ψ u`. -/
theorem toMatrix₂_coordMetricBilin
    (ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν)) (u : Fin n → ℝ) :
    LinearMap.toMatrix₂ (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
      (coordMetricBilin ψ u).toBilinForm = coordMetric ψ u := by
  ext i j; simp [LinearMap.toMatrix₂_apply]

/-- When `coordBasisVec ψ u` is linearly independent, `(coordMetricBilin ψ u).toBilinForm` is
nondegenerate. -/
theorem nondegenerate_toBilinForm_coordMetricBilin
    {ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν)} {u : Fin n → ℝ}
    (hli : LinearIndependent ℝ (coordBasisVec ψ u)) :
    (coordMetricBilin ψ u).toBilinForm.Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (Pi.basisFun ℝ (Fin n))]
  change (LinearMap.toMatrix₂ (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
    (coordMetricBilin ψ u).toBilinForm).det ≠ 0
  rw [toMatrix₂_coordMetricBilin]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_coordMetric_of_linearIndependent hli)).ne_zero

private theorem hasFDerivAt_fderiv_eval {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν)} (hψ : ContDiffOn ℝ 2 ψ U)
    {u : Fin n → ℝ} (hu : u ∈ U) (v : Fin n → ℝ) :
    HasFDerivAt (fun x ↦ fderiv ℝ ψ x v)
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin ν)) v).comp
        (fderiv ℝ (fderiv ℝ ψ) u)) u :=
  (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin ν)) v).hasFDerivAt.comp u
    (((hψ.contDiffAt (hU.mem_nhds hu)).fderiv_right (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt

/-- For a $C^2$ parametrization $\psi$ on an open set $U \subset \mathbb{R}^n$,
`coordMetricBilin ψ` is differentiable at every $u \in U$. -/
theorem differentiableAt_coordMetricBilin {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν)} (hψ : ContDiffOn ℝ 2 ψ U)
    {u : Fin n → ℝ} (hu : u ∈ U) :
    DifferentiableAt ℝ (coordMetricBilin ψ) u :=
  TauCeti.differentiableAt_clm_apply₂.mpr fun v w ↦
    ((hasFDerivAt_fderiv_eval hU hψ hu v).inner ℝ
      (hasFDerivAt_fderiv_eval hU hψ hu w)).differentiableAt

/-- Classical Christoffel symbols of the second kind $\Gamma^j_{\ell k}(u)$ associated to the
induced metric `coordMetric ψ` in local coordinates. -/
noncomputable def coordChristoffel (ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν))
    (u : Fin n → ℝ) (j ℓ k : Fin n) : ℝ :=
  (2⁻¹ : ℝ) * ∑ m : Fin n, invCoordMetric ψ u j m *
    (fderiv ℝ (fun x ↦ coordMetric ψ x m ℓ) u (Pi.single k 1) +
      fderiv ℝ (fun x ↦ coordMetric ψ x m k) u (Pi.single ℓ 1) -
      fderiv ℝ (fun x ↦ coordMetric ψ x ℓ k) u (Pi.single m 1))

/-- Definitional unfolding of `coordChristoffel`. -/
theorem coordChristoffel_def (ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν))
    (u : Fin n → ℝ) (j ℓ k : Fin n) :
    coordChristoffel ψ u j ℓ k =
      (2⁻¹ : ℝ) * ∑ m : Fin n, invCoordMetric ψ u j m *
        (fderiv ℝ (fun x ↦ coordMetric ψ x m ℓ) u (Pi.single k 1) +
          fderiv ℝ (fun x ↦ coordMetric ψ x m k) u (Pi.single ℓ 1) -
          fderiv ℝ (fun x ↦ coordMetric ψ x ℓ k) u (Pi.single m 1)) := by rfl

/-- Symmetry $\Gamma^j_{\ell k}(u) = \Gamma^j_{k \ell}(u)$ in the lower coordinate indices. -/
theorem coordChristoffel_symm (ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν))
    (u : Fin n → ℝ) (j ℓ k : Fin n) :
    coordChristoffel ψ u j ℓ k = coordChristoffel ψ u j k ℓ := by
  rw [coordChristoffel_def, coordChristoffel_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show (fun x ↦ coordMetric ψ x ℓ k) = fun x ↦ coordMetric ψ x k ℓ from
    funext fun x ↦ coordMetric_symm ψ x ℓ k]
  ring

/-- On an open set $U \subset \mathbb{R}^n$ where $\psi$ is $C^2$ and `coordBasisVec ψ u` is
linearly independent, `coordChristoffel ψ u j ℓ k` coincides with the $j$-th component of the
canonical Levi-Civita Christoffel symbol `TauCeti.Manifold.christoffelSecondKind`. -/
theorem coordChristoffel_eq_christoffelSecondKind {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν)} (hψ : ContDiffOn ℝ 2 ψ U)
    {u : Fin n → ℝ} (hu : u ∈ U) (hli : LinearIndependent ℝ (coordBasisVec ψ u))
    (j ℓ k : Fin n) :
    coordChristoffel ψ u j ℓ k =
      TauCeti.Manifold.christoffelSecondKind (coordMetricBilin ψ) u
        (Pi.single ℓ 1) (Pi.single k 1) j := by
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) := Pi.basisFun ℝ (Fin n)
  have hnd := nondegenerate_toBilinForm_coordMetricBilin hli
  have hg_diff := differentiableAt_coordMetricBilin hU hψ hu
  have hrepr := TauCeti.Manifold.repr_christoffelSecondKind
    (isSymm_toBilinForm_coordMetricBilin ψ u) hnd b ℓ k j
  simp only [b, Pi.basisFun_repr, Pi.basisFun_apply] at hrepr
  rw [hrepr, toMatrix₂_coordMetricBilin, ← invCoordMetric_def, coordChristoffel_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← TauCeti.fderiv_clm_apply_const_apply₂ hg_diff,
    ← TauCeti.fderiv_clm_apply_const_apply₂ hg_diff,
    ← TauCeti.fderiv_clm_apply_const_apply₂ hg_diff]
  have h1 : (fun y ↦ coordMetricBilin ψ y (Pi.single k 1) (Pi.single m 1)) =
      fun x ↦ coordMetric ψ x m k := funext fun x ↦ coordMetric_symm ψ x k m
  have h2 : (fun y ↦ coordMetricBilin ψ y (Pi.single ℓ 1) (Pi.single m 1)) =
      fun x ↦ coordMetric ψ x m ℓ := funext fun x ↦ coordMetric_symm ψ x ℓ m
  change invCoordMetric ψ u j m * _ = invCoordMetric ψ u j m * _
  rw [h1, h2]
  change _ = invCoordMetric ψ u j m * (_ + _ - fderiv ℝ (fun x ↦ coordMetric ψ x ℓ k) u _)
  ring

private theorem fderiv_coordMetric_apply {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν)} (hψ : ContDiffOn ℝ 2 ψ U)
    {u : Fin n → ℝ} (hu : u ∈ U) (i j : Fin n) (a : Fin n → ℝ) :
    fderiv ℝ (fun x ↦ coordMetric ψ x i j) u a =
      ⟪fderiv ℝ (fderiv ℝ ψ) u a (Pi.single i 1), coordBasisVec ψ u j⟫_ℝ +
        ⟪coordBasisVec ψ u i, fderiv ℝ (fderiv ℝ ψ) u a (Pi.single j 1)⟫_ℝ := by
  have hi := hasFDerivAt_fderiv_eval hU hψ hu (Pi.single i 1)
  have hj := hasFDerivAt_fderiv_eval hU hψ hu (Pi.single j 1)
  have hdf := DFunLike.congr_fun (hi.inner ℝ hj).fderiv a
  simp only [fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at hdf
  simpa only [coordMetric_apply, coordBasisVec_apply, add_comm] using hdf

/-- The Christoffel symbol of the first kind of `coordMetricBilin ψ` on standard basis vectors
equals $\langle \partial_m \psi(u), \partial_\ell \partial_k \psi(u) \rangle$. -/
theorem christoffelFirstKind_coordMetricBilin_basis {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν)} (hψ : ContDiffOn ℝ 2 ψ U)
    {u : Fin n → ℝ} (hu : u ∈ U) (ℓ k m : Fin n) :
    TauCeti.Manifold.christoffelFirstKind (coordMetricBilin ψ) u
      (Pi.single ℓ 1) (Pi.single k 1) (Pi.single m 1) =
      ⟪coordBasisVec ψ u m, fderiv ℝ (fderiv ℝ ψ) u (Pi.single ℓ 1) (Pi.single k 1)⟫_ℝ := by
  have hg_diff := differentiableAt_coordMetricBilin hU hψ hu
  have hsymm : IsSymmSndFDerivAt ℝ ψ u :=
    (hψ.contDiffAt (hU.mem_nhds hu)).isSymmSndFDerivAt (by simp)
  rw [TauCeti.Manifold.christoffelFirstKind_apply,
    ← TauCeti.fderiv_clm_apply_const_apply₂ hg_diff,
    ← TauCeti.fderiv_clm_apply_const_apply₂ hg_diff,
    ← TauCeti.fderiv_clm_apply_const_apply₂ hg_diff]
  change (fderiv ℝ (fun x ↦ coordMetric ψ x k m) u (Pi.single ℓ 1) +
    fderiv ℝ (fun x ↦ coordMetric ψ x ℓ m) u (Pi.single k 1) -
    fderiv ℝ (fun x ↦ coordMetric ψ x ℓ k) u (Pi.single m 1)) / 2 = _
  rw [fderiv_coordMetric_apply hU hψ hu k m (Pi.single ℓ 1),
    fderiv_coordMetric_apply hU hψ hu ℓ m (Pi.single k 1),
    fderiv_coordMetric_apply hU hψ hu ℓ k (Pi.single m 1),
    hsymm.eq (Pi.single k 1) (Pi.single ℓ 1),
    hsymm.eq (Pi.single m 1) (Pi.single ℓ 1),
    hsymm.eq (Pi.single m 1) (Pi.single k 1),
    real_inner_comm (fderiv ℝ (fderiv ℝ ψ) u (Pi.single ℓ 1) (Pi.single k 1))
      (coordBasisVec ψ u m),
    real_inner_comm (fderiv ℝ (fderiv ℝ ψ) u (Pi.single ℓ 1) (Pi.single m 1))
      (coordBasisVec ψ u k)]
  ring

/-- Gauss projection identity for `coordChristoffel`: on an open set $U \subset \mathbb{R}^n$
where $\psi$ is $C^2$ and `coordBasisVec ψ u` is linearly independent,
$\Gamma^j_{\ell k}(u) = \sum_{m=1}^n g^{jm}(u) \langle \partial_m \psi(u),
\partial_\ell \partial_k \psi(u) \rangle$. -/
theorem coordChristoffel_eq_invCoordMetric_inner_fderiv2 {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν)} (hψ : ContDiffOn ℝ 2 ψ U)
    {u : Fin n → ℝ} (hu : u ∈ U) (hli : LinearIndependent ℝ (coordBasisVec ψ u))
    (j ℓ k : Fin n) :
    coordChristoffel ψ u j ℓ k =
      ∑ m : Fin n, invCoordMetric ψ u j m *
        ⟪coordBasisVec ψ u m, fderiv ℝ (fderiv ℝ ψ) u (Pi.single ℓ 1) (Pi.single k 1)⟫_ℝ := by
  rw [coordChristoffel_eq_christoffelSecondKind hU hψ hu hli]
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) := Pi.basisFun ℝ (Fin n)
  have hnd := nondegenerate_toBilinForm_coordMetricBilin hli
  have hrepr := LinearMap.BilinForm.Nondegenerate.repr_eq_sum_inv_toMatrix₂_mul_apply hnd b
    (TauCeti.Manifold.christoffelSecondKind (coordMetricBilin ψ) u
      (Pi.single ℓ 1) (Pi.single k 1)) j
  simp only [b, Pi.basisFun_repr, Pi.basisFun_apply] at hrepr
  rw [hrepr, toMatrix₂_coordMetricBilin, ← invCoordMetric_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcomm := ContinuousLinearMap.isSymm_toBilinForm_iff.mp
    (isSymm_toBilinForm_coordMetricBilin ψ u) (Pi.single m 1)
    (TauCeti.Manifold.christoffelSecondKind (coordMetricBilin ψ) u
      (Pi.single ℓ 1) (Pi.single k 1))
  change invCoordMetric ψ u j m * coordMetricBilin ψ u (Pi.single m 1) _ = _
  rw [hcomm, TauCeti.Manifold.apply_christoffelSecondKind hnd,
    christoffelFirstKind_coordMetricBilin_basis hU hψ hu]

end LocalCoordinateMetricAndChristoffel

/-! ### Coordinate covariant acceleration and local-coordinate geodesic equation -/

section CoordinateCovariantAccelerationAndGeodesics

variable {ν n : ℕ}

/-- The $j$-th coordinate covariant acceleration
$c_j''(t) + \sum_{k, \ell} \Gamma^j_{\ell k}(c(t))\, c_\ell'(t)\, c_k'(t)$ of $c$ on $I$. -/
noncomputable def coordCovariantAccel (ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν))
    (I : Set ℝ) (c : ℝ → Fin n → ℝ) (t : ℝ) (j : Fin n) : ℝ :=
  derivWithin (fun τ ↦ derivWithin c I τ j) I t +
    ∑ k : Fin n, ∑ ℓ : Fin n,
      coordChristoffel ψ (c t) j ℓ k * derivWithin c I t ℓ * derivWithin c I t k

/-- Definitional unfolding of `coordCovariantAccel` as a vector in $\mathbb{R}^n$. -/
theorem coordCovariantAccel_def (ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν))
    (I : Set ℝ) (c : ℝ → Fin n → ℝ) (t : ℝ) :
    coordCovariantAccel ψ I c t =
      fun j ↦ derivWithin (fun τ ↦ derivWithin c I τ j) I t +
        ∑ k : Fin n, ∑ ℓ : Fin n,
          coordChristoffel ψ (c t) j ℓ k * derivWithin c I t ℓ * derivWithin c I t k := by rfl

/-- Componentwise evaluation of `coordCovariantAccel`. -/
@[simp]
theorem coordCovariantAccel_apply (ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν))
    (I : Set ℝ) (c : ℝ → Fin n → ℝ) (t : ℝ) (j : Fin n) :
    coordCovariantAccel ψ I c t j =
      derivWithin (fun τ ↦ derivWithin c I τ j) I t +
        ∑ k : Fin n, ∑ ℓ : Fin n,
          coordChristoffel ψ (c t) j ℓ k * derivWithin c I t ℓ * derivWithin c I t k := by rfl

/-- Velocity expansion of $\gamma = \psi \circ c$ in `coordBasisVec ψ (c t)`. -/
theorem derivWithin_comp_eq_sum_coordBasisVec {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν)} (hψ : ContDiffOn ℝ 2 ψ U)
    {I : Set ℝ} (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {c : ℝ → Fin n → ℝ} (hc : ContDiffOn ℝ 1 c I) (hcU : Set.MapsTo c I U)
    {t : ℝ} (ht : t ∈ I) :
    derivWithin (ψ ∘ c) I t = ∑ j : Fin n, derivWithin c I t j • coordBasisVec ψ (c t) j := by
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial hI hIn
  have hψ_fd := ((hψ.contDiffAt (hU.mem_nhds (hcU ht))).differentiableAt two_ne_zero).hasFDerivAt
  have hc_d := (hc.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  rw [(hψ_fd.comp_hasDerivWithinAt t hc_d).derivWithin (hu t ht), fderiv_eq_sum_coordBasisVec]

/-- Regularity of $\psi \circ c$ at $t \in I$ is equivalent to `derivWithin c I t ≠ 0` when
`coordBasisVec ψ (c t)` is linearly independent. -/
theorem derivWithin_comp_ne_zero_iff {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν)} (hψ : ContDiffOn ℝ 2 ψ U)
    {I : Set ℝ} (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {c : ℝ → Fin n → ℝ} (hc : ContDiffOn ℝ 1 c I) (hcU : Set.MapsTo c I U)
    {t : ℝ} (ht : t ∈ I) (hli : LinearIndependent ℝ (coordBasisVec ψ (c t))) :
    derivWithin (ψ ∘ c) I t ≠ 0 ↔ derivWithin c I t ≠ 0 := by
  rw [derivWithin_comp_eq_sum_coordBasisVec hU hψ hI hIn hc hcU ht]
  exact not_congr ⟨fun h0 ↦ funext (Fintype.linearIndependent_iff.mp hli _ h0),
    fun h0 ↦ by simp [h0]⟩

private theorem tangentProj_eq_sum_invCoordMetric {M : Set (EuclideanSpace ℝ (Fin ν))}
    {ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν)} {c : ℝ → Fin n → ℝ} {t : ℝ}
    (hli : LinearIndependent ℝ (coordBasisVec ψ (c t)))
    (hspan : Submodule.span ℝ (Set.range (coordBasisVec ψ (c t))) = tangentSubspace M (ψ (c t)))
    (w : EuclideanSpace ℝ (Fin ν)) :
    tangentProj M (ψ ∘ c) t w =
      ∑ j : Fin n, (∑ m : Fin n, invCoordMetric ψ (c t) j m * ⟪coordBasisVec ψ (c t) m, w⟫_ℝ) •
        coordBasisVec ψ (c t) j := by
  let p : EuclideanSpace ℝ (Fin ν) :=
    ∑ j : Fin n, (∑ m : Fin n, invCoordMetric ψ (c t) j m * ⟪coordBasisVec ψ (c t) m, w⟫_ℝ) •
      coordBasisVec ψ (c t) j
  have hp_mem : p ∈ tangentSubspace M ((ψ ∘ c) t) := by
    change p ∈ tangentSubspace M (ψ (c t)); rw [← hspan]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have horth : w - p ∈ (tangentSubspace M ((ψ ∘ c) t))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro z hz
    change z ∈ tangentSubspace M (ψ (c t)) at hz; rw [← hspan] at hz
    induction hz using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨i, rfl⟩ := hy
      have hvec : (coordMetric ψ (c t) *ᵥ
          (invCoordMetric ψ (c t) *ᵥ fun m ↦ ⟪coordBasisVec ψ (c t) m, w⟫_ℝ)) i =
          ⟪coordBasisVec ψ (c t) i, w⟫_ℝ := by
        rw [Matrix.mulVec_mulVec, coordMetric_mul_invCoordMetric hli, Matrix.one_mulVec]
      have hip : ⟪coordBasisVec ψ (c t) i, p⟫_ℝ = ⟪coordBasisVec ψ (c t) i, w⟫_ℝ := by
        simp only [p, inner_sum, inner_smul_right]; rw [← hvec]
        simp only [Matrix.mulVec, dotProduct, coordMetric_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [inner_sub_right, hip, sub_self]
    | zero => simp
    | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul _ _ _ hx => rw [inner_smul_left, hx, mul_zero]
  have hzero : tangentProj M (ψ ∘ c) t (w - p) = 0 := tangentProj_eq_zero_iff.mpr horth
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero.trans (tangentProj_of_mem hp_mem)

/-- In local $C^2$ submanifold coordinates $\psi : U \to \mathbb{R}^\nu$ along a $C^2$ coordinate
curve $c : I \to U$ with $\gamma = \psi \circ c$, the covariant derivative of $\gamma'$ expands in
`coordBasisVec ψ (c t)` with coefficients `coordCovariantAccel ψ I c t`. -/
theorem covariantDerivAlong_deriv_coord_eq {M : Set (EuclideanSpace ℝ (Fin ν))}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν)} (hψ : ContDiffOn ℝ 2 ψ U)
    {I : Set ℝ} (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {c : ℝ → Fin n → ℝ} (hc : ContDiffOn ℝ 2 c I) (hcU : Set.MapsTo c I U)
    (hframe : ∀ u ∈ U, LinearIndependent ℝ (coordBasisVec ψ u) ∧
      Submodule.span ℝ (Set.range (coordBasisVec ψ u)) = tangentSubspace M (ψ u))
    {t : ℝ} (ht : t ∈ I) :
    covariantDerivAlong M I (ψ ∘ c) (derivWithin (ψ ∘ c) I) t =
      ∑ j : Fin n, coordCovariantAccel ψ I c t j • coordBasisVec ψ (c t) j := by
  have huI : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial hI hIn
  have hc1 : ContDiffOn ℝ 1 c I := hc.of_le one_le_two
  have hc'_cd : ContDiffOn ℝ 1 (derivWithin c I) I :=
    hc.derivWithin huI (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)
  have hc_d := (hc1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hsymm : IsSymmSndFDerivAt ℝ ψ (c t) :=
    (hψ.contDiffAt (hU.mem_nhds (hcU ht))).isSymmSndFDerivAt (by simp)
  have hdc'_comp : ∀ ℓ : Fin n, HasDerivWithinAt (fun τ ↦ derivWithin c I τ ℓ)
      (derivWithin (fun τ ↦ derivWithin c I τ ℓ) I t) I t := fun ℓ ↦
    ((contDiffOn_pi.mp hc'_cd ℓ).differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hdbasis : ∀ ℓ : Fin n, HasDerivWithinAt (fun τ ↦ coordBasisVec ψ (c τ) ℓ)
      (∑ k : Fin n, derivWithin c I t k •
        fderiv ℝ (fderiv ℝ ψ) (c t) (Pi.single ℓ 1) (Pi.single k 1)) I t := by
    intro ℓ
    have hcomp := (hasFDerivAt_fderiv_eval hU hψ (hcU ht) (Pi.single ℓ 1)).comp_hasDerivWithinAt
      t hc_d
    have hval : ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin ν)) (Pi.single ℓ 1)).comp
        (fderiv ℝ (fderiv ℝ ψ) (c t))) (derivWithin c I t) =
        ∑ k : Fin n, derivWithin c I t k •
          fderiv ℝ (fderiv ℝ ψ) (c t) (Pi.single ℓ 1) (Pi.single k 1) := by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      conv_lhs => rw [pi_eq_sum_single (derivWithin c I t)]
      simp only [map_sum, map_smul, sum_apply, smul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hsymm.eq (Pi.single k 1) (Pi.single ℓ 1)]
    rwa [hval] at hcomp
  have hd_sum : HasDerivWithinAt (derivWithin (ψ ∘ c) I)
      (∑ ℓ : Fin n, (derivWithin c I t ℓ • ∑ k : Fin n, derivWithin c I t k •
          fderiv ℝ (fderiv ℝ ψ) (c t) (Pi.single ℓ 1) (Pi.single k 1) +
        derivWithin (fun τ ↦ derivWithin c I τ ℓ) I t • coordBasisVec ψ (c t) ℓ)) I t :=
    (HasDerivWithinAt.fun_sum fun ℓ _ ↦ (hdc'_comp ℓ).smul (hdbasis ℓ)).congr
      (fun _ hτ ↦ derivWithin_comp_eq_sum_coordBasisVec hU hψ hI hIn hc1 hcU hτ)
      (derivWithin_comp_eq_sum_coordBasisVec hU hψ hI hIn hc1 hcU ht)
  obtain ⟨hli, hspan⟩ := hframe (c t) (hcU ht)
  have hproj_basis : ∀ j : Fin n,
      tangentProj M (ψ ∘ c) t (coordBasisVec ψ (c t) j) = coordBasisVec ψ (c t) j := fun j ↦ by
    apply tangentProj_of_mem
    change coordBasisVec ψ (c t) j ∈ tangentSubspace M (ψ (c t))
    exact hspan ▸ Submodule.subset_span ⟨j, rfl⟩
  have hproj_fderiv2 : ∀ ℓ k : Fin n,
      tangentProj M (ψ ∘ c) t (fderiv ℝ (fderiv ℝ ψ) (c t) (Pi.single ℓ 1) (Pi.single k 1)) =
        ∑ j : Fin n, coordChristoffel ψ (c t) j ℓ k • coordBasisVec ψ (c t) j := fun ℓ k ↦ by
    rw [tangentProj_eq_sum_invCoordMetric hli hspan]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← coordChristoffel_eq_invCoordMetric_inner_fderiv2 hU hψ (hcU ht) hli j ℓ k]
  rw [covariantDerivAlong_def, hd_sum.derivWithin (huI t ht), map_sum]
  simp only [map_add, map_smul, map_sum, hproj_basis, hproj_fderiv2, Finset.sum_add_distrib]
  have hswap :
      (∑ ℓ : Fin n, derivWithin c I t ℓ • ∑ k : Fin n, derivWithin c I t k •
        ∑ j : Fin n, coordChristoffel ψ (c t) j ℓ k • coordBasisVec ψ (c t) j) =
      ∑ j : Fin n, (∑ k : Fin n, ∑ ℓ : Fin n,
        coordChristoffel ψ (c t) j ℓ k * derivWithin c I t ℓ * derivWithin c I t k) •
          coordBasisVec ψ (c t) j := by
    simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext k
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun ℓ _ ↦ congrArg (· • _) (by ring)
  rw [hswap, add_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← add_smul, ← coordCovariantAccel_apply]

/-- Ambient decomposition of the covariant derivative of `normalizedSpeed I γ` along a regular
$C^2$ curve $\gamma$ whose velocity lies in $T_{\gamma(t)} M$. -/
theorem covariantDerivAlong_normalizedSpeed_eq {M : Set (EuclideanSpace ℝ (Fin ν))}
    {I : Set ℝ} (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} (hγ : ContDiffOn ℝ 2 γ I)
    (htan : ∀ t ∈ I, derivWithin γ I t ∈ tangentSubspace M (γ t))
    (hreg : ∀ t ∈ I, derivWithin γ I t ≠ 0) {t : ℝ} (ht : t ∈ I) :
    covariantDerivAlong M I γ (normalizedSpeed I γ) t =
      (‖derivWithin γ I t‖)⁻¹ •
        (covariantDerivAlong M I γ (derivWithin γ I) t -
          (⟪derivWithin γ I t, covariantDerivAlong M I γ (derivWithin γ I) t⟫_ℝ /
            ‖derivWithin γ I t‖ ^ 2) • derivWithin γ I t) := by
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial hI hIn
  let v : ℝ → EuclideanSpace ℝ (Fin ν) := derivWithin γ I
  have hv_d : HasDerivWithinAt v (derivWithin v I t) I t :=
    ((hγ.derivWithin hu (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).differentiableOn
      one_ne_zero t ht).hasDerivWithinAt
  have hnorm_ne : ‖v t‖ ≠ 0 := norm_ne_zero_iff.mpr (hreg t ht)
  have hsq_d : HasDerivWithinAt (fun τ ↦ ‖v τ‖ ^ 2) (2 * ⟪v t, derivWithin v I t⟫_ℝ) I t := by
    convert hv_d.inner ℝ hv_d using 1
    · ext τ; exact (real_inner_self_eq_norm_sq (v τ)).symm
    · rw [real_inner_comm (derivWithin v I t) (v t)]; ring
  have hsqrt_d := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnorm_ne)).comp_hasDerivWithinAt t hsq_d
  have hnorm_d : HasDerivWithinAt (fun τ ↦ ‖v τ‖) (⟪v t, derivWithin v I t⟫_ℝ / ‖v t‖) I t := by
    have hval : (1 / (2 * Real.sqrt (‖v t‖ ^ 2))) * (2 * ⟪v t, derivWithin v I t⟫_ℝ) =
        ⟪v t, derivWithin v I t⟫_ℝ / ‖v t‖ := by
      rw [Real.sqrt_sq (norm_nonneg (v t))]; field_simp
    rw [hval] at hsqrt_d
    exact hsqrt_d.congr (fun τ _ ↦ (Real.sqrt_sq (norm_nonneg (v τ))).symm)
      (Real.sqrt_sq (norm_nonneg (v t))).symm
  have hns_d : HasDerivWithinAt (normalizedSpeed I γ)
      ((‖v t‖)⁻¹ • derivWithin v I t +
        (-(⟪v t, derivWithin v I t⟫_ℝ / ‖v t‖) / ‖v t‖ ^ 2) • v t) I t := by
    rw [normalizedSpeed_def]
    exact (hnorm_d.inv hnorm_ne).smul hv_d
  have hin_eq : ⟪v t, derivWithin v I t⟫_ℝ = ⟪v t, covariantDerivAlong M I γ v t⟫_ℝ := by
    rw [covariantDerivAlong_def, inner_tangentProj_right (htan t ht)]
  rw [covariantDerivAlong_def, hns_d.derivWithin (hu t ht), map_add, map_smul, map_smul,
    tangentProj_of_mem (htan t ht), ← covariantDerivAlong_def, hin_eq, smul_sub, smul_smul]
  have hcoef : -(⟪v t, covariantDerivAlong M I γ v t⟫_ℝ / ‖v t‖) / ‖v t‖ ^ 2 =
      -((‖v t‖)⁻¹ * (⟪v t, covariantDerivAlong M I γ v t⟫_ℝ / ‖v t‖ ^ 2)) := by field_simp
  rw [hcoef, neg_smul]; abel

/-- Bidirectional local-coordinate characterization of arbitrary-speed geodesics on $M$: for a
local $C^2$ parametrization $\psi : U \to \mathbb{R}^\nu$ whose coordinate basis vectors span
$T_{\psi(u)} M$ and a regular $C^2$ coordinate curve $c : I \to U$, $\gamma = \psi \circ c$ is a
geodesic along $M$ if and only if its coordinate covariant acceleration is proportional at every
$t \in I$ to $c'(t)$ with the induced-metric tangential-acceleration ratio. -/
theorem isGeodesicAlong_coord_iff {M : Set (EuclideanSpace ℝ (Fin ν))}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin ν)} (hψ : ContDiffOn ℝ 2 ψ U)
    {I : Set ℝ} (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {c : ℝ → Fin n → ℝ} (hc : ContDiffOn ℝ 2 c I) (hcU : Set.MapsTo c I U)
    (hframe : ∀ u ∈ U, LinearIndependent ℝ (coordBasisVec ψ u) ∧
      Submodule.span ℝ (Set.range (coordBasisVec ψ u)) = tangentSubspace M (ψ u))
    (hreg : ∀ t ∈ I, derivWithin (ψ ∘ c) I t ≠ 0) :
    IsGeodesicAlong M I (ψ ∘ c) ↔
      ∀ t ∈ I, ∀ j : Fin n,
        coordCovariantAccel ψ I c t j =
          ((∑ i : Fin n, ∑ m : Fin n,
              derivWithin c I t i * coordMetric ψ (c t) i m * coordCovariantAccel ψ I c t m) /
            (∑ i : Fin n, ∑ m : Fin n,
              derivWithin c I t i * coordMetric ψ (c t) i m * derivWithin c I t m)) *
            derivWithin c I t j := by
  have hγ : ContDiffOn ℝ 2 (ψ ∘ c) I := hψ.comp hc hcU
  have hc1 : ContDiffOn ℝ 1 c I := hc.of_le one_le_two
  have htan : ∀ t ∈ I, derivWithin (ψ ∘ c) I t ∈ tangentSubspace M ((ψ ∘ c) t) := fun t ht ↦ by
    rw [derivWithin_comp_eq_sum_coordBasisVec hU hψ hI hIn hc1 hcU ht]
    change _ ∈ tangentSubspace M (ψ (c t)); rw [← (hframe (c t) (hcU ht)).2]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hns_diff : DifferentiableOn ℝ (normalizedSpeed I (ψ ∘ c)) I :=
    (contDiffOn_normalizedSpeed hI hIn hγ hreg).differentiableOn one_ne_zero
  have hns_tan : IsTangentFieldAlong M I (ψ ∘ c) (normalizedSpeed I (ψ ∘ c)) :=
    isTangentFieldAlong_iff.mpr fun t ht ↦ by
      rw [normalizedSpeed_apply]; exact Submodule.smul_mem _ _ (htan t ht)
  have hpt : ∀ t ∈ I,
      covariantDerivAlong M I (ψ ∘ c) (normalizedSpeed I (ψ ∘ c)) t = 0 ↔
        ∀ j : Fin n, coordCovariantAccel ψ I c t j =
          ((∑ i : Fin n, ∑ m : Fin n,
              derivWithin c I t i * coordMetric ψ (c t) i m * coordCovariantAccel ψ I c t m) /
            (∑ i : Fin n, ∑ m : Fin n,
              derivWithin c I t i * coordMetric ψ (c t) i m * derivWithin c I t m)) *
            derivWithin c I t j := by
    intro t ht
    rw [covariantDerivAlong_normalizedSpeed_eq hI hIn hγ htan hreg ht,
      smul_eq_zero_iff_right (inv_ne_zero (norm_ne_zero_iff.mpr (hreg t ht))), sub_eq_zero]
    have hnum : ⟪derivWithin (ψ ∘ c) I t,
        covariantDerivAlong M I (ψ ∘ c) (derivWithin (ψ ∘ c) I) t⟫_ℝ =
        ∑ i : Fin n, ∑ m : Fin n,
          derivWithin c I t i * coordMetric ψ (c t) i m * coordCovariantAccel ψ I c t m := by
      rw [derivWithin_comp_eq_sum_coordBasisVec hU hψ hI hIn hc1 hcU ht,
        covariantDerivAlong_deriv_coord_eq hU hψ hI hIn hc hcU hframe ht, inner_sum_coordBasisVec]
    have hden : ‖derivWithin (ψ ∘ c) I t‖ ^ 2 =
        ∑ i : Fin n, ∑ m : Fin n,
          derivWithin c I t i * coordMetric ψ (c t) i m * derivWithin c I t m := by
      rw [← real_inner_self_eq_norm_sq,
        derivWithin_comp_eq_sum_coordBasisVec hU hψ hI hIn hc1 hcU ht, inner_sum_coordBasisVec]
    rw [hnum, hden, covariantDerivAlong_deriv_coord_eq hU hψ hI hIn hc hcU hframe ht,
      derivWithin_comp_eq_sum_coordBasisVec hU hψ hI hIn hc1 hcU ht, Finset.smul_sum]
    refine ⟨fun hcov0 j ↦ ?_, fun h ↦ Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, h j]⟩
    simp only [smul_smul] at hcov0
    have hsub0 : ∑ k : Fin n,
        (coordCovariantAccel ψ I c t k -
          ((∑ i : Fin n, ∑ m : Fin n,
              derivWithin c I t i * coordMetric ψ (c t) i m * coordCovariantAccel ψ I c t m) /
            (∑ i : Fin n, ∑ m : Fin n,
              derivWithin c I t i * coordMetric ψ (c t) i m * derivWithin c I t m)) *
            derivWithin c I t k) • coordBasisVec ψ (c t) k = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hcov0, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (hframe (c t) (hcU ht)).1 _ hsub0 j)
  rw [isGeodesicAlong_def, isCovariantParallelAlong_def]
  exact ⟨fun h t ht ↦ (hpt t ht).mp (h.2.2 t ht),
    fun h ↦ ⟨hns_diff, hns_tan, fun t ht ↦ (hpt t ht).mpr (h t ht)⟩⟩

end CoordinateCovariantAccelerationAndGeodesics

/-! ### Spherical-coordinate counterexample on $S^2 \subset \mathbb{R}^3$ -/

section SphericalCoordinateCounterexample

private noncomputable def mkE3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a, b, c]

private theorem mkE3_eq_sum (a b c : ℝ) :
    mkE3 a b c = a • mkE3 1 0 0 + b • mkE3 0 1 0 + c • mkE3 0 0 1 := by
  ext i; fin_cases i <;> simp [mkE3]

private theorem hasDerivAt_mkE3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h0 : HasDerivAt f₀ d₀ t) (h1 : HasDerivAt f₁ d₁ t) (h2 : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun τ ↦ mkE3 (f₀ τ) (f₁ τ) (f₂ τ)) (mkE3 d₀ d₁ d₂) t := by
  have hsum := ((h0.smul_const (mkE3 1 0 0)).add
    (h1.smul_const (mkE3 0 1 0))).add (h2.smul_const (mkE3 0 0 1))
  rw [← mkE3_eq_sum d₀ d₁ d₂] at hsum
  exact hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ mkE3_eq_sum (f₀ τ) (f₁ τ) (f₂ τ))

private theorem inner_mkE3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪mkE3 a₀ a₁ a₂, mkE3 b₀ b₁ b₂⟫_ℝ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [mkE3, mkE3, PiLp.inner_apply, Fin.sum_univ_three]
  change b₀ * a₀ + b₁ * a₁ + b₂ * a₂ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂; ring

/-- Open spherical-coordinate domain $(0, 2\pi) \times (-\pi/2, \pi/2) \subset \mathbb{R}^2$. -/
def sphericalChartDomainS2 : Set (Fin 2 → ℝ) :=
  {u | u 0 ∈ Set.Ioo 0 (2 * Real.pi) ∧ u 1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)}

/-- Definitional unfolding of `sphericalChartDomainS2`. -/
theorem sphericalChartDomainS2_def :
    sphericalChartDomainS2 =
      {u | u 0 ∈ Set.Ioo 0 (2 * Real.pi) ∧ u 1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)} := by rfl

/-- Standard spherical-coordinate parametrization
$\psi(u_0, u_1) = (\cos u_1 \cos u_0, \cos u_1 \sin u_0, \sin u_1)$ of $S^2 \subset
\mathbb{R}^3$. -/
noncomputable def sphericalParamS2 (u : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![Real.cos (u 1) * Real.cos (u 0), Real.cos (u 1) * Real.sin (u 0), Real.sin (u 1)]

/-- Definitional unfolding of `sphericalParamS2`. -/
theorem sphericalParamS2_def (u : Fin 2 → ℝ) :
    sphericalParamS2 u = WithLp.toLp 2
      ![Real.cos (u 1) * Real.cos (u 0), Real.cos (u 1) * Real.sin (u 0),
        Real.sin (u 1)] := by rfl

/-- Open parameter interval $(-\log 2, \log 2) \subset \mathbb{R}$ on which $e^t \in (1/2, 2)$. -/
noncomputable def expEquatorIntervalS2 : Set ℝ :=
  Set.Ioo (-Real.log 2) (Real.log 2)

/-- Definitional unfolding of `expEquatorIntervalS2`. -/
theorem expEquatorIntervalS2_def :
    expEquatorIntervalS2 = Set.Ioo (-Real.log 2) (Real.log 2) := by rfl

/-- Exponentially reparametrized equator curve $c(t) = (e^t, 0)$ in spherical coordinates. -/
noncomputable def expEquatorCoordS2 (t : ℝ) : Fin 2 → ℝ :=
  ![Real.exp t, 0]

/-- Definitional unfolding of `expEquatorCoordS2`. -/
theorem expEquatorCoordS2_def (t : ℝ) :
    expEquatorCoordS2 t = ![Real.exp t, 0] := by rfl

private theorem isOpen_sphericalChartDomainS2 : IsOpen sphericalChartDomainS2 :=
  (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))

private theorem isOpen_expEquatorIntervalS2 : IsOpen expEquatorIntervalS2 := isOpen_Ioo

private theorem ordConnected_expEquatorIntervalS2 : expEquatorIntervalS2.OrdConnected :=
  Set.ordConnected_Ioo

private theorem zero_mem_expEquatorIntervalS2 : (0 : ℝ) ∈ expEquatorIntervalS2 :=
  ⟨neg_neg_of_pos (Real.log_pos one_lt_two), Real.log_pos one_lt_two⟩

private theorem contDiff_sphericalParamS2 {r : ℕ∞ω} : ContDiff ℝ r sphericalParamS2 := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  rw [contDiff_euclidean]; intro i; fin_cases i
  · exact (Real.contDiff_cos.comp p1.contDiff).mul (Real.contDiff_cos.comp p0.contDiff)
  · exact (Real.contDiff_cos.comp p1.contDiff).mul (Real.contDiff_sin.comp p0.contDiff)
  · exact Real.contDiff_sin.comp p1.contDiff

private theorem sphericalParamS2_mem_unitSphere (u : Fin 2 → ℝ) :
    sphericalParamS2 u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖sphericalParamS2 u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪mkE3 (Real.cos (u 1) * Real.cos (u 0)) (Real.cos (u 1) * Real.sin (u 0))
        (Real.sin (u 1)),
      mkE3 (Real.cos (u 1) * Real.cos (u 0)) (Real.cos (u 1) * Real.sin (u 0))
        (Real.sin (u 1))⟫_ℝ = 1
    rw [inner_mkE3]
    calc
      Real.cos (u 1) * Real.cos (u 0) * (Real.cos (u 1) * Real.cos (u 0)) +
          Real.cos (u 1) * Real.sin (u 0) * (Real.cos (u 1) * Real.sin (u 0)) +
          Real.sin (u 1) * Real.sin (u 1) =
        Real.cos (u 1) ^ 2 * (Real.cos (u 0) ^ 2 + Real.sin (u 0) ^ 2) +
          Real.sin (u 1) ^ 2 := by ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.cos_sq_add_sin_sq]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (sphericalParamS2 u)])

private theorem coordBasisVec_sphericalParamS2_zero (u : Fin 2 → ℝ) :
    coordBasisVec sphericalParamS2 u 0 =
      WithLp.toLp 2
        ![-(Real.cos (u 1) * Real.sin (u 0)), Real.cos (u 1) * Real.cos (u 0), 0] := by
  have hψ : HasFDerivAt sphericalParamS2 (fderiv ℝ sphericalParamS2 u)
      (u + (0 : ℝ) • Pi.single (0 : Fin 2) (1 : ℝ)) := by
    simpa using ((contDiff_sphericalParamS2 (r := 1)).differentiable one_ne_zero u).hasFDerivAt
  have hline : HasDerivAt (fun τ : ℝ ↦ u + τ • Pi.single (0 : Fin 2) (1 : ℝ))
      (Pi.single 0 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (0 : Fin 2) (1 : ℝ))).const_add u
  have hcomp1 : HasDerivAt (sphericalParamS2 ∘ fun τ : ℝ ↦ u + τ • Pi.single 0 1)
      (coordBasisVec sphericalParamS2 u 0) 0 :=
    hψ.comp_hasDerivAt (0 : ℝ) hline
  have h0 : HasDerivAt (fun τ : ℝ ↦ u 0 + τ) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (u 0)
  have hd := hasDerivAt_mkE3
    (((Real.hasDerivAt_cos (u 0 + 0)).scomp (0 : ℝ) h0).const_mul (Real.cos (u 1)))
    (((Real.hasDerivAt_sin (u 0 + 0)).scomp (0 : ℝ) h0).const_mul (Real.cos (u 1)))
    (hasDerivAt_const (0 : ℝ) (Real.sin (u 1)))
  have hd' : HasDerivAt (sphericalParamS2 ∘ fun τ : ℝ ↦ u + τ • Pi.single 0 1)
      (mkE3 (-(Real.cos (u 1) * Real.sin (u 0))) (Real.cos (u 1) * Real.cos (u 0)) 0) 0 := by
    simp only [add_zero, one_smul, mul_neg] at hd
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by
      ext k; fin_cases k <;> simp [mkE3, sphericalParamS2_def])
  exact hcomp1.unique hd'

private theorem coordBasisVec_sphericalParamS2_one (u : Fin 2 → ℝ) :
    coordBasisVec sphericalParamS2 u 1 =
      WithLp.toLp 2
        ![-(Real.sin (u 1) * Real.cos (u 0)), -(Real.sin (u 1) * Real.sin (u 0)),
          Real.cos (u 1)] := by
  have hψ : HasFDerivAt sphericalParamS2 (fderiv ℝ sphericalParamS2 u)
      (u + (0 : ℝ) • Pi.single (1 : Fin 2) (1 : ℝ)) := by
    simpa using ((contDiff_sphericalParamS2 (r := 1)).differentiable one_ne_zero u).hasFDerivAt
  have hline : HasDerivAt (fun τ : ℝ ↦ u + τ • Pi.single (1 : Fin 2) (1 : ℝ))
      (Pi.single 1 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (1 : Fin 2) (1 : ℝ))).const_add u
  have hcomp1 : HasDerivAt (sphericalParamS2 ∘ fun τ : ℝ ↦ u + τ • Pi.single 1 1)
      (coordBasisVec sphericalParamS2 u 1) 0 :=
    hψ.comp_hasDerivAt (0 : ℝ) hline
  have h1 : HasDerivAt (fun τ : ℝ ↦ u 1 + τ) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (u 1)
  have hd := hasDerivAt_mkE3
    (((Real.hasDerivAt_cos (u 1 + 0)).scomp (0 : ℝ) h1).mul_const (Real.cos (u 0)))
    (((Real.hasDerivAt_cos (u 1 + 0)).scomp (0 : ℝ) h1).mul_const (Real.sin (u 0)))
    ((Real.hasDerivAt_sin (u 1 + 0)).scomp (0 : ℝ) h1)
  have hd' : HasDerivAt (sphericalParamS2 ∘ fun τ : ℝ ↦ u + τ • Pi.single 1 1)
      (mkE3 (-(Real.sin (u 1) * Real.cos (u 0))) (-(Real.sin (u 1) * Real.sin (u 0)))
        (Real.cos (u 1))) 0 := by
    simp only [add_zero, one_smul, neg_mul] at hd
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by
      ext k; fin_cases k <;> simp [mkE3, sphericalParamS2_def])
  exact hcomp1.unique hd'

private theorem coordMetric_sphericalParamS2 (u : Fin 2 → ℝ) :
    coordMetric sphericalParamS2 u 0 0 = Real.cos (u 1) ^ 2 ∧
      coordMetric sphericalParamS2 u 0 1 = 0 ∧
      coordMetric sphericalParamS2 u 1 0 = 0 ∧
      coordMetric sphericalParamS2 u 1 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coordMetric_apply, coordBasisVec_sphericalParamS2_zero]
    change ⟪mkE3 (-(Real.cos (u 1) * Real.sin (u 0))) (Real.cos (u 1) * Real.cos (u 0)) 0,
      mkE3 (-(Real.cos (u 1) * Real.sin (u 0))) (Real.cos (u 1) * Real.cos (u 0)) 0⟫_ℝ = _
    rw [inner_mkE3]
    calc
      -(Real.cos (u 1) * Real.sin (u 0)) * -(Real.cos (u 1) * Real.sin (u 0)) +
          Real.cos (u 1) * Real.cos (u 0) * (Real.cos (u 1) * Real.cos (u 0)) + 0 * 0 =
        Real.cos (u 1) ^ 2 * (Real.sin (u 0) ^ 2 + Real.cos (u 0) ^ 2) := by ring
      _ = Real.cos (u 1) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  · rw [coordMetric_apply, coordBasisVec_sphericalParamS2_zero,
      coordBasisVec_sphericalParamS2_one]
    change ⟪mkE3 (-(Real.cos (u 1) * Real.sin (u 0))) (Real.cos (u 1) * Real.cos (u 0)) 0,
      mkE3 (-(Real.sin (u 1) * Real.cos (u 0))) (-(Real.sin (u 1) * Real.sin (u 0)))
        (Real.cos (u 1))⟫_ℝ = 0
    rw [inner_mkE3]; ring
  · rw [coordMetric_symm, coordMetric_apply, coordBasisVec_sphericalParamS2_zero,
      coordBasisVec_sphericalParamS2_one]
    change ⟪mkE3 (-(Real.cos (u 1) * Real.sin (u 0))) (Real.cos (u 1) * Real.cos (u 0)) 0,
      mkE3 (-(Real.sin (u 1) * Real.cos (u 0))) (-(Real.sin (u 1) * Real.sin (u 0)))
        (Real.cos (u 1))⟫_ℝ = 0
    rw [inner_mkE3]; ring
  · rw [coordMetric_apply, coordBasisVec_sphericalParamS2_one]
    change ⟪mkE3 (-(Real.sin (u 1) * Real.cos (u 0))) (-(Real.sin (u 1) * Real.sin (u 0)))
        (Real.cos (u 1)),
      mkE3 (-(Real.sin (u 1) * Real.cos (u 0))) (-(Real.sin (u 1) * Real.sin (u 0)))
        (Real.cos (u 1))⟫_ℝ = 1
    rw [inner_mkE3]
    calc
      -(Real.sin (u 1) * Real.cos (u 0)) * -(Real.sin (u 1) * Real.cos (u 0)) +
          -(Real.sin (u 1) * Real.sin (u 0)) * -(Real.sin (u 1) * Real.sin (u 0)) +
          Real.cos (u 1) * Real.cos (u 1) =
        Real.sin (u 1) ^ 2 * (Real.cos (u 0) ^ 2 + Real.sin (u 0) ^ 2) +
          Real.cos (u 1) ^ 2 := by ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.sin_sq_add_cos_sq]

private theorem linearIndependent_and_span_sphericalParamS2 {u : Fin 2 → ℝ}
    (hu : u ∈ sphericalChartDomainS2) :
    LinearIndependent ℝ (coordBasisVec sphericalParamS2 u) ∧
      Submodule.span ℝ (Set.range (coordBasisVec sphericalParamS2 u)) =
        tangentSubspace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
          (sphericalParamS2 u) := by
  obtain ⟨hg00, hg01, hg10, hg11⟩ := coordMetric_sphericalParamS2 u
  have hcos_pos : 0 < Real.cos (u 1) := Real.cos_pos_of_mem_Ioo hu.2
  have hli : LinearIndependent ℝ (coordBasisVec sphericalParamS2 u) := by
    rw [Fintype.linearIndependent_iff]; intro a ha i
    have hin : ∀ j : Fin 2, ⟪coordBasisVec sphericalParamS2 u j,
        ∑ k : Fin 2, a k • coordBasisVec sphericalParamS2 u k⟫_ℝ = 0 := fun j ↦ by
      rw [ha, inner_zero_right]
    fin_cases i
    · have h0 := hin 0
      simp only [Fin.sum_univ_two, inner_add_right, inner_smul_right, ← coordMetric_apply,
        hg00, hg01, mul_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 hcos_pos.ne')
    · have h1 := hin 1
      simp only [Fin.sum_univ_two, inner_add_right, inner_smul_right, ← coordMetric_apply,
        hg10, hg11, mul_zero, zero_add, mul_one] at h1
      exact h1
  have hmem : ∀ i : Fin 2, coordBasisVec sphericalParamS2 u i ∈
      tangentSubspace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (sphericalParamS2 u) := by
    intro i; rw [mem_tangentSubspace_unitSphere_iff (sphericalParamS2_mem_unitSphere u)]
    fin_cases i
    · rw [Fin.zero_eta, coordBasisVec_sphericalParamS2_zero]
      change ⟪mkE3 (Real.cos (u 1) * Real.cos (u 0)) (Real.cos (u 1) * Real.sin (u 0))
          (Real.sin (u 1)),
        mkE3 (-(Real.cos (u 1) * Real.sin (u 0))) (Real.cos (u 1) * Real.cos (u 0)) 0⟫_ℝ = 0
      rw [inner_mkE3]; ring
    · rw [Fin.mk_one, coordBasisVec_sphericalParamS2_one]
      change ⟪mkE3 (Real.cos (u 1) * Real.cos (u 0)) (Real.cos (u 1) * Real.sin (u 0))
          (Real.sin (u 1)),
        mkE3 (-(Real.sin (u 1) * Real.cos (u 0))) (-(Real.sin (u 1) * Real.sin (u 0)))
          (Real.cos (u 1))⟫_ℝ = 0
      rw [inner_mkE3]
      calc
        Real.cos (u 1) * Real.cos (u 0) * -(Real.sin (u 1) * Real.cos (u 0)) +
            Real.cos (u 1) * Real.sin (u 0) * -(Real.sin (u 1) * Real.sin (u 0)) +
            Real.sin (u 1) * Real.cos (u 1) =
          Real.sin (u 1) * Real.cos (u 1) *
            (1 - (Real.cos (u 0) ^ 2 + Real.sin (u 0) ^ 2)) := by ring
        _ = 0 := by rw [Real.cos_sq_add_sin_sq, sub_self, mul_zero]
  have hle : Submodule.span ℝ (Set.range (coordBasisVec sphericalParamS2 u)) ≤
      tangentSubspace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (sphericalParamS2 u) :=
    Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ hmem i
  have hfin_span :
      Module.finrank ℝ (Submodule.span ℝ (Set.range (coordBasisVec sphericalParamS2 u))) = 2 := by
    simpa using finrank_span_eq_card hli
  have hfin_tan : Module.finrank ℝ
      (tangentSubspace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (sphericalParamS2 u)) =
      2 := by
    rw [tangentSubspace_def]
    exact (isEmbeddedSubmanifold_unitSphere 2 2).finrank_submanifoldTangentSubspace
      (by norm_num : (1 : ℕ∞ω) ≤ 2) (sphericalParamS2_mem_unitSphere u)
  exact ⟨hli, Submodule.eq_of_le_of_finrank_eq hle (hfin_span.trans hfin_tan.symm)⟩

private theorem sphericalParamS2_comp_expEquatorCoordS2 :
    sphericalParamS2 ∘ expEquatorCoordS2 = equatorS2 ∘ Real.exp := by
  ext t k; fin_cases k <;> simp [sphericalParamS2_def, expEquatorCoordS2_def, equatorS2_def]

private theorem contDiff_expEquatorCoordS2 {r : ℕ∞ω} : ContDiff ℝ r expEquatorCoordS2 := by
  rw [contDiff_pi]; intro i; fin_cases i
  · exact Real.contDiff_exp
  · exact contDiff_const

private theorem mapsTo_expEquatorCoordS2 :
    Set.MapsTo expEquatorCoordS2 expEquatorIntervalS2 sphericalChartDomainS2 := by
  intro t ht
  rw [expEquatorIntervalS2_def] at ht; rw [sphericalChartDomainS2_def]
  refine ⟨⟨by simpa [expEquatorCoordS2_def] using Real.exp_pos t, ?_⟩, ?_⟩
  · have hexp_lt : Real.exp t < 2 :=
      (Real.exp_lt_exp.mpr ht.2).trans_eq (Real.exp_log zero_lt_two)
    have h2_lt : (2 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    simpa [expEquatorCoordS2_def] using hexp_lt.trans h2_lt
  · simp only [expEquatorCoordS2_def, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_Ioo]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem deriv_expEquatorCoordS2 (t : ℝ) :
    deriv expEquatorCoordS2 t = ![Real.exp t, 0] := by
  ext i
  have hd := ((contDiff_expEquatorCoordS2 (r := 1)).differentiable one_ne_zero t).hasDerivAt
  have hpi := (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd
  fin_cases i
  · simpa [expEquatorCoordS2_def] using hpi.unique (Real.hasDerivAt_exp t)
  · simpa [expEquatorCoordS2_def] using hpi.unique (hasDerivAt_const t (0 : ℝ))

private theorem hasDerivAt_equatorFrameS2_zero (s : ℝ) :
    HasDerivAt (equatorFrameS2 0) (-equatorS2 s) s := by
  have hd := hasDerivAt_mkE3 (Real.hasDerivAt_sin s).neg (Real.hasDerivAt_cos s)
    (hasDerivAt_const s (0 : ℝ))
  have hval : mkE3 (-Real.cos s) (-Real.sin s) 0 = -equatorS2 s := by
    ext k; fin_cases k <;> simp [mkE3, equatorS2_def]
  rw [hval] at hd
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ equatorFrameS2_zero τ)

private theorem isGeodesicAlong_equatorS2_univ :
    IsGeodesicAlong (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) Set.univ equatorS2 := by
  have hnt : (Set.univ : Set ℝ).Nontrivial :=
    nontrivial_of_isOpen_nonempty isOpen_univ ⟨0, Set.mem_univ 0⟩
  have hreg : ∀ t ∈ (Set.univ : Set ℝ), derivWithin equatorS2 Set.univ t ≠ 0 := fun t _ ↦ by
    rw [derivWithin_univ]; exact deriv_equatorS2_ne_zero t
  have hcov : ∀ t ∈ (Set.univ : Set ℝ),
      covariantDerivAlong (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) Set.univ
        equatorS2 (derivWithin equatorS2 Set.univ) t = 0 := by
    intro t _
    have hd_eq : derivWithin equatorS2 Set.univ = equatorFrameS2 0 :=
      funext fun s ↦ by rw [derivWithin_univ, deriv_equatorS2]
    rw [covariantDerivAlong_def, hd_eq, derivWithin_univ,
      (hasDerivAt_equatorFrameS2_zero t).deriv, tangentProj_eq_zero_iff,
      Submodule.mem_orthogonal]
    intro v hv
    rw [mem_tangentSubspace_unitSphere_iff (equatorS2_mem_unitSphere t)] at hv
    rw [inner_neg_right, real_inner_comm, hv, neg_zero]
  exact ((covariantDerivAlong_deriv_eq_zero_iff Set.ordConnected_univ hnt
    contDiff_equatorS2.contDiffOn (fun t _ ↦ equatorS2_mem_unitSphere t) hreg).mp hcov).1

private theorem isGeodesicAlong_sphericalParamS2_comp_expEquatorCoordS2 :
    IsGeodesicAlong (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      expEquatorIntervalS2 (sphericalParamS2 ∘ expEquatorCoordS2) := by
  rw [sphericalParamS2_comp_expEquatorCoordS2]
  have hIn : expEquatorIntervalS2.Nontrivial :=
    nontrivial_of_isOpen_nonempty isOpen_expEquatorIntervalS2 ⟨0, zero_mem_expEquatorIntervalS2⟩
  have hnt_univ : (Set.univ : Set ℝ).Nontrivial :=
    nontrivial_of_isOpen_nonempty isOpen_univ ⟨0, Set.mem_univ 0⟩
  exact isGeodesicAlong_comp_of_derivWithin_ne_zero Set.ordConnected_univ hnt_univ
    ordConnected_expEquatorIntervalS2 hIn contDiff_equatorS2.contDiffOn
    Real.contDiff_exp.contDiffOn (Set.mapsTo_univ _ _)
    (fun t _ ↦ by rw [derivWithin_univ]; exact deriv_equatorS2_ne_zero t)
    (fun τ hτ ↦ by
      rw [derivWithin_of_isOpen isOpen_expEquatorIntervalS2 hτ, Real.deriv_exp]
      exact (Real.exp_pos τ).ne')
    isGeodesicAlong_equatorS2_univ

private theorem coordCovariantAccel_expEquatorCoordS2 {t : ℝ} (ht : t ∈ expEquatorIntervalS2) :
    coordCovariantAccel sphericalParamS2 expEquatorIntervalS2 expEquatorCoordS2 t 0 =
      Real.exp t ∧
      coordCovariantAccel sphericalParamS2 expEquatorIntervalS2 expEquatorCoordS2 t 1 = 0 := by
  have hIn : expEquatorIntervalS2.Nontrivial :=
    nontrivial_of_isOpen_nonempty isOpen_expEquatorIntervalS2 ⟨0, zero_mem_expEquatorIntervalS2⟩
  have hcov_coord := covariantDerivAlong_deriv_coord_eq
    (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) isOpen_sphericalChartDomainS2
    contDiff_sphericalParamS2.contDiffOn ordConnected_expEquatorIntervalS2 hIn
    contDiff_expEquatorCoordS2.contDiffOn mapsTo_expEquatorCoordS2
    (fun _ hu ↦ linearIndependent_and_span_sphericalParamS2 hu) ht
  have hd1_I : Set.EqOn (derivWithin (sphericalParamS2 ∘ expEquatorCoordS2) expEquatorIntervalS2)
      (fun τ ↦ Real.exp τ • equatorFrameS2 0 (Real.exp τ)) expEquatorIntervalS2 := fun τ hτ ↦ by
    rw [derivWithin_of_isOpen isOpen_expEquatorIntervalS2 hτ,
      sphericalParamS2_comp_expEquatorCoordS2,
      ((hasDerivAt_equatorS2 (Real.exp τ)).scomp τ (Real.hasDerivAt_exp τ)).deriv]
  have hd_frame : HasDerivAt (fun τ ↦ equatorFrameS2 0 (Real.exp τ))
      (Real.exp t • (-equatorS2 (Real.exp t))) t :=
    (hasDerivAt_equatorFrameS2_zero (Real.exp t)).scomp t (Real.hasDerivAt_exp t)
  have hd2_at : HasDerivWithinAt
      (derivWithin (sphericalParamS2 ∘ expEquatorCoordS2) expEquatorIntervalS2)
      (Real.exp t • (Real.exp t • (-equatorS2 (Real.exp t))) +
        Real.exp t • equatorFrameS2 0 (Real.exp t))
      expEquatorIntervalS2 t :=
    (((Real.hasDerivAt_exp t).smul hd_frame).hasDerivWithinAt).congr hd1_I (hd1_I ht)
  have hbasis0 : equatorFrameS2 0 (Real.exp t) =
      coordBasisVec sphericalParamS2 (expEquatorCoordS2 t) 0 := by
    rw [coordBasisVec_sphericalParamS2_zero]; ext k; fin_cases k <;> simp [expEquatorCoordS2_def]
  have hpt_eq : (sphericalParamS2 ∘ expEquatorCoordS2) t = equatorS2 (Real.exp t) :=
    congrFun sphericalParamS2_comp_expEquatorCoordS2 t
  have hproj_norm : tangentProj (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (sphericalParamS2 ∘ expEquatorCoordS2) t (equatorS2 (Real.exp t)) = 0 := by
    rw [tangentProj_eq_zero_iff, Submodule.mem_orthogonal]; intro v hv
    change v ∈ tangentSubspace (Metric.sphere 0 1)
      ((sphericalParamS2 ∘ expEquatorCoordS2) t) at hv
    rw [hpt_eq, mem_tangentSubspace_unitSphere_iff (equatorS2_mem_unitSphere _)] at hv
    rw [real_inner_comm]; exact hv
  obtain ⟨hli, hspan⟩ := linearIndependent_and_span_sphericalParamS2 (mapsTo_expEquatorCoordS2 ht)
  have hproj_b0 : tangentProj (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (sphericalParamS2 ∘ expEquatorCoordS2) t
      (coordBasisVec sphericalParamS2 (expEquatorCoordS2 t) 0) =
      coordBasisVec sphericalParamS2 (expEquatorCoordS2 t) 0 := by
    apply tangentProj_of_mem
    change _ ∈ tangentSubspace _ (sphericalParamS2 (expEquatorCoordS2 t))
    exact hspan ▸ Submodule.subset_span ⟨0, rfl⟩
  have huI := uniqueDiffOn_of_ordConnected_nontrivial ordConnected_expEquatorIntervalS2 hIn
  have hcov_val :
      covariantDerivAlong (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) expEquatorIntervalS2
        (sphericalParamS2 ∘ expEquatorCoordS2)
        (derivWithin (sphericalParamS2 ∘ expEquatorCoordS2) expEquatorIntervalS2) t =
      Real.exp t • coordBasisVec sphericalParamS2 (expEquatorCoordS2 t) 0 := by
    rw [covariantDerivAlong_def, hd2_at.derivWithin (huI t ht), hbasis0, map_add, map_smul,
      map_smul, map_neg, hproj_norm, neg_zero, smul_zero, smul_zero, zero_add, map_smul, hproj_b0]
  rw [hcov_val] at hcov_coord
  let diff : Fin 2 → ℝ :=
    ![coordCovariantAccel sphericalParamS2 expEquatorIntervalS2 expEquatorCoordS2 t 0 -
        Real.exp t,
      coordCovariantAccel sphericalParamS2 expEquatorIntervalS2 expEquatorCoordS2 t 1]
  have hsum0 : ∑ j : Fin 2, diff j • coordBasisVec sphericalParamS2 (expEquatorCoordS2 t) j =
      0 := by
    rw [Fin.sum_univ_two]; rw [Fin.sum_univ_two] at hcov_coord
    simp only [diff, Matrix.cons_val_zero, Matrix.cons_val_one, sub_smul]
    rw [hcov_coord]; abel
  exact ⟨sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli diff hsum0 0),
    Fintype.linearIndependent_iff.mp hli diff hsum0 1⟩

/-- Counterexample on $S^2 \subset \mathbb{R}^3$ in spherical coordinates along the regular
exponentially reparametrized equator geodesic $c(t) = (e^t, 0)$ on $(-\log 2, \log 2)$: all
submanifold, local-chart, curve-regularity, and geodesic hypotheses hold, while at $t = 0$ and
$j = 1$ the coordinate covariant acceleration equals $0$ whereas the unmultiplied scalar fraction
equals $1 \ne 0$. -/
theorem counterexample_printed_geodesic_coord_eq :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 2
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    IsOpen sphericalChartDomainS2 ∧
    ContDiffOn ℝ 2 sphericalParamS2 sphericalChartDomainS2 ∧
    sphericalParamS2 '' sphericalChartDomainS2 ⊆
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
    (∀ u ∈ sphericalChartDomainS2,
      LinearIndependent ℝ (coordBasisVec sphericalParamS2 u) ∧
        Submodule.span ℝ (Set.range (coordBasisVec sphericalParamS2 u)) =
          tangentSubspace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
            (sphericalParamS2 u)) ∧
    IsOpen expEquatorIntervalS2 ∧
    expEquatorIntervalS2.OrdConnected ∧
    (0 : ℝ) ∈ expEquatorIntervalS2 ∧
    ContDiffOn ℝ 2 expEquatorCoordS2 expEquatorIntervalS2 ∧
    Set.MapsTo expEquatorCoordS2 expEquatorIntervalS2 sphericalChartDomainS2 ∧
    (∀ t ∈ expEquatorIntervalS2, deriv (sphericalParamS2 ∘ expEquatorCoordS2) t ≠ 0) ∧
    IsGeodesicAlong (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      expEquatorIntervalS2 (sphericalParamS2 ∘ expEquatorCoordS2) ∧
    coordCovariantAccel sphericalParamS2 expEquatorIntervalS2 expEquatorCoordS2 0 1 = 0 ∧
    (∑ i : Fin 2, ∑ m : Fin 2,
        derivWithin expEquatorCoordS2 expEquatorIntervalS2 0 i *
          coordMetric sphericalParamS2 (expEquatorCoordS2 0) i m *
          coordCovariantAccel sphericalParamS2 expEquatorIntervalS2 expEquatorCoordS2 0 m) /
      (∑ i : Fin 2, ∑ m : Fin 2,
        derivWithin expEquatorCoordS2 expEquatorIntervalS2 0 i *
          coordMetric sphericalParamS2 (expEquatorCoordS2 0) i m *
          derivWithin expEquatorCoordS2 expEquatorIntervalS2 0 m) = 1 ∧
    coordCovariantAccel sphericalParamS2 expEquatorIntervalS2 expEquatorCoordS2 0 1 ≠
      (∑ i : Fin 2, ∑ m : Fin 2,
          derivWithin expEquatorCoordS2 expEquatorIntervalS2 0 i *
            coordMetric sphericalParamS2 (expEquatorCoordS2 0) i m *
            coordCovariantAccel sphericalParamS2 expEquatorIntervalS2 expEquatorCoordS2 0 m) /
        (∑ i : Fin 2, ∑ m : Fin 2,
          derivWithin expEquatorCoordS2 expEquatorIntervalS2 0 i *
            coordMetric sphericalParamS2 (expEquatorCoordS2 0) i m *
            derivWithin expEquatorCoordS2 expEquatorIntervalS2 0 m) := by
  have h0I := zero_mem_expEquatorIntervalS2
  obtain ⟨ha0, ha1⟩ := coordCovariantAccel_expEquatorCoordS2 h0I
  rw [Real.exp_zero] at ha0
  obtain ⟨hg00, hg01, hg10, hg11⟩ := coordMetric_sphericalParamS2 (expEquatorCoordS2 0)
  have hg00_val : coordMetric sphericalParamS2 (expEquatorCoordS2 0) 0 0 = 1 := by
    rw [hg00]; simp [expEquatorCoordS2_def]
  have hdc0 : derivWithin expEquatorCoordS2 expEquatorIntervalS2 0 = ![1, 0] := by
    rw [derivWithin_of_isOpen isOpen_expEquatorIntervalS2 h0I, deriv_expEquatorCoordS2,
      Real.exp_zero]
  have hfrac :
      (∑ i : Fin 2, ∑ m : Fin 2,
          derivWithin expEquatorCoordS2 expEquatorIntervalS2 0 i *
            coordMetric sphericalParamS2 (expEquatorCoordS2 0) i m *
            coordCovariantAccel sphericalParamS2 expEquatorIntervalS2 expEquatorCoordS2 0 m) /
        (∑ i : Fin 2, ∑ m : Fin 2,
          derivWithin expEquatorCoordS2 expEquatorIntervalS2 0 i *
            coordMetric sphericalParamS2 (expEquatorCoordS2 0) i m *
            derivWithin expEquatorCoordS2 expEquatorIntervalS2 0 m) = 1 := by
    simp only [Fin.sum_univ_two, hdc0, Matrix.cons_val_zero, Matrix.cons_val_one,
      hg00_val, hg01, hg10, hg11, ha0, ha1]
    norm_num
  refine ⟨isEmbeddedSubmanifold_unitSphere 2 2, isOpen_sphericalChartDomainS2,
    contDiff_sphericalParamS2.contDiffOn,
    by rintro _ ⟨u, -, rfl⟩; exact sphericalParamS2_mem_unitSphere u,
    fun _ hu ↦ linearIndependent_and_span_sphericalParamS2 hu,
    isOpen_expEquatorIntervalS2, ordConnected_expEquatorIntervalS2, h0I,
    contDiff_expEquatorCoordS2.contDiffOn, mapsTo_expEquatorCoordS2,
    fun t _ ↦ ?_, isGeodesicAlong_sphericalParamS2_comp_expEquatorCoordS2,
    ha1, hfrac, by rw [ha1, hfrac]; exact zero_ne_one⟩
  rw [sphericalParamS2_comp_expEquatorCoordS2,
    ((hasDerivAt_equatorS2 (Real.exp t)).scomp t (Real.hasDerivAt_exp t)).deriv]
  exact smul_ne_zero (Real.exp_pos t).ne'
    (deriv_equatorS2 (Real.exp t) ▸ deriv_equatorS2_ne_zero (Real.exp t))

end SphericalCoordinateCounterexample

end Papers.arxiv_2510_10247
