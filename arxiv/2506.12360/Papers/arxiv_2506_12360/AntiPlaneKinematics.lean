module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria P. Fernando, S. M. Mallikarjunaiah,
   "$\xi$-Based adaptive phase field model for quasi-static anti-plane fracture",
   arXiv:2506.12360v1, https://arxiv.org/abs/2506.12360. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Continuum Deformation Kinematics, Strain Linearization, and Anti-Plane Shear Reduction

This module formalizes under standard Lean axioms the three-dimensional continuum-mechanical and
anti-plane shear kinematic foundations of quasi-static brittle fracture (`arXiv:2506.12360v1`):

1. **Finite-strain kinematics and small-gradient linearization**: the displacement field
   $\mathbf{u}(\mathbf{X}) = \mathbf{f}(\mathbf{X}) - \mathbf{X}$, the deformation gradient
   $\mathbf{F} = \mathbf{I} + \nabla \mathbf{u}$, the left and right Cauchy–Green tensors
   $\mathbf{B} = \mathbf{F}\mathbf{F}^{\mathsf{T}}$ and
   $\mathbf{C} = \mathbf{F}^{\mathsf{T}}\mathbf{F}$, the Green–Saint Venant strain tensor
   $\mathbf{E} = \tfrac{1}{2}(\mathbf{C} - \mathbf{I})$, the linearized infinitesimal strain tensor
   $\boldsymbol{\varepsilon}(\mathbf{H}) = \tfrac{1}{2}(\mathbf{H} + \mathbf{H}^{\mathsf{T}})$,
   symmetry and orthogonal frame-indifference identities, the exact quadratic remainder
   $\mathbf{E}(\mathbf{I} + \mathbf{H}) - \boldsymbol{\varepsilon}(\mathbf{H}) =
   \tfrac{1}{2}\mathbf{H}^{\mathsf{T}}\mathbf{H}$, the Frobenius norm bound
   $\|\mathbf{E}(\mathbf{I} + \mathbf{H}) - \boldsymbol{\varepsilon}(\mathbf{H})\| \le
   \tfrac{1}{2}\|\mathbf{H}\|^2$, Fréchet differentiability at $\mathbf{H} = \mathbf{0}$, and the
   $o(\|\mathbf{H}\|)$ asymptotic linearization.
2. **Anti-plane shear kinematics and isotropic Hookean stress simplification**: the out-of-plane
   displacement $\mathbf{u}(x_1, x_2, x_3) = (0, 0, u(x_1, x_2))$, its $3 \times 3$ Jacobian in the
   standard orthonormal basis of $\mathbb{R}^3$, the pure-shear trace-free infinitesimal strain
   tensor $\boldsymbol{\varepsilon}$ with sole non-vanishing components
   $\varepsilon_{13} = \varepsilon_{31} = \tfrac{1}{2}\partial_1 u$ and
   $\varepsilon_{23} = \varepsilon_{32} = \tfrac{1}{2}\partial_2 u$, reduction of the 3D isotropic
   Hooke law $\boldsymbol{\sigma} = \lambda (\mathrm{tr}\,\boldsymbol{\varepsilon})\mathbf{I} +
   2\mu\boldsymbol{\varepsilon}$ to $\boldsymbol{\sigma} = 2\mu\boldsymbol{\varepsilon}$
   independently of $\lambda$, and the strain energy density identity
   $\tfrac{1}{2}\boldsymbol{\sigma} : \boldsymbol{\varepsilon} = \tfrac{\mu}{2}\|\nabla u\|^2$.

## Main declarations

* `Papers.«arxiv-2506.12360».displacementField`, `deformationGradOfDispGrad`, `leftCauchyGreen`,
  `rightCauchyGreen`, `greenSaintVenantStrain`, `linearizedStrain`, `linearizedStrainCLM`.
* `Papers.«arxiv-2506.12360».greenSaintVenantStrain_one_add`,
  `Papers.«arxiv-2506.12360».norm_greenSaintVenantStrain_sub_linearizedStrain_le`,
  `Papers.«arxiv-2506.12360».hasFDerivAt_greenSaintVenantStrain_one_add_zero`,
  `Papers.«arxiv-2506.12360».greenSaintVenantStrain_sub_linearizedStrain_isLittleO`.
* `Papers.«arxiv-2506.12360».inPlaneProj`, `inPlaneIncl`, `antiPlaneDisplacement`,
  `antiPlaneDispGradMatrix`, `antiPlaneStrainMatrix`, `isotropicHookeStress`,
  `antiPlaneStressMatrix`.
* `Papers.«arxiv-2506.12360».euclideanJacobianMatrix_antiPlaneDisplacement`,
  `Papers.«arxiv-2506.12360».isotropicHookeStress_antiPlaneStrainMatrix`,
  `Papers.«arxiv-2506.12360».antiPlane_strainEnergyDensity_eq`,
  `Papers.«arxiv-2506.12360».eqOn_antiPlaneDisplacement_iff`.

## Source correspondence

Corresponds to `Paper-1-draft.tex` (`arXiv:2506.12360v1`):
* Section 2 opening (lines 206–225, `Eqs. (1)–(4)`, `\label{LAssumption}`):
  `displacementField`, `deformationGradOfDispGrad`, `leftCauchyGreen`, `rightCauchyGreen`,
  `greenSaintVenantStrain`, `linearizedStrain`, `greenSaintVenantStrain_one_add`,
  `norm_greenSaintVenantStrain_sub_linearizedStrain_le`,
  `greenSaintVenantStrain_sub_linearizedStrain_isLittleO`.
* Section 2 anti-plane reduction (lines 226–235, `Eqs. (5)–(6)`, `\label{eq:dis}`,
  `\label{Eq:Constitutive}`) and line 280: `inPlaneProj`, `inPlaneIncl`, `antiPlaneDisplacement`,
  `antiPlaneDispGradMatrix`, `euclideanJacobianMatrix_antiPlaneDisplacement`,
  `antiPlaneStrainMatrix`, `isotropicHookeStress`, `antiPlaneStressMatrix`,
  `isotropicHookeStress_antiPlaneStrainMatrix`, `antiPlane_strainEnergyDensity_eq`,
  `eqOn_antiPlaneDisplacement_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_12360

open Filter Metric Set TopologicalSpace WithLp
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace Topology

/-! ### Section 1: Finite-Strain Continuum Kinematics and Small-Gradient Linearization -/

/-- Three-dimensional displacement vector field $\mathbf{u}(\mathbf{X}) = \mathbf{f}(\mathbf{X}) -
\mathbf{X}$ associated with a deformation map $\mathbf{f} : \mathbb{R}^3 \to \mathbb{R}^3$. -/
def displacementField (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  f X - X

theorem displacementField_def (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    displacementField f = fun X ↦ f X - X := by rfl

@[simp, grind =]
theorem displacementField_apply (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3)) : displacementField f X = f X - X := by rfl

/-- Deformation gradient tensor $\mathbf{F} = \mathbf{I} + \mathbf{H}$ expressed in terms of a
$3 \times 3$ displacement gradient matrix $\mathbf{H}$. -/
def deformationGradOfDispGrad (H : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := 1 + H

theorem deformationGradOfDispGrad_def (H : Matrix (Fin 3) (Fin 3) ℝ) :
    deformationGradOfDispGrad H = 1 + H := by rfl

@[simp, grind =]
theorem deformationGradOfDispGrad_apply (H : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    deformationGradOfDispGrad H i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + H i j := by rfl

@[simp, grind =]
theorem deformationGradOfDispGrad_zero : deformationGradOfDispGrad 0 = 1 := by
  simp [deformationGradOfDispGrad]

/-- The $3 \times 3$ Jacobian matrix of the Fréchet derivative of a map
$\mathbf{f} : \mathbb{R}^3 \to \mathbb{R}^3$ at $\mathbf{X}$ in the standard orthonormal basis of
`EuclideanSpace ℝ (Fin 3)`. -/
def euclideanJacobianMatrix (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (fderiv ℝ f X).toLinearMap

theorem euclideanJacobianMatrix_def (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3)) :
    euclideanJacobianMatrix f X =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (fderiv ℝ f X).toLinearMap := by rfl

@[simp, grind =]
theorem euclideanJacobianMatrix_apply (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    euclideanJacobianMatrix f X i j = fderiv ℝ f X (EuclideanSpace.single j 1) i := by
  simp [euclideanJacobianMatrix, LinearMap.toMatrix_apply]

/-- For a differentiable deformation $\mathbf{f}$, the Fréchet derivative of $\mathbf{f}$ at
$\mathbf{X}$ decomposes as the identity plus the Fréchet derivative of its displacement field. -/
theorem fderiv_eq_id_add_fderiv_displacementField
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {X : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ f X) :
    fderiv ℝ f X =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) + fderiv ℝ (displacementField f) X := by
  have hdisp : HasFDerivAt (displacementField f)
      (fderiv ℝ f X - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) X :=
    hf.hasFDerivAt.sub (hasFDerivAt_id X)
  rw [hdisp.fderiv]
  abel

/-- In standard Euclidean coordinates, the Jacobian matrix of a differentiable deformation equals
`1 + H` where `H` is the Jacobian matrix of its displacement field. -/
theorem euclideanJacobianMatrix_eq_deformationGradOfDispGrad
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {X : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ f X) :
    euclideanJacobianMatrix f X =
      deformationGradOfDispGrad (euclideanJacobianMatrix (displacementField f) X) := by
  ext i j
  simp [fderiv_eq_id_add_fderiv_displacementField hf, Matrix.one_apply, PiLp.single_apply]

/-- Left Cauchy–Green deformation tensor $\mathbf{B} = \mathbf{F}\mathbf{F}^{\mathsf{T}}$. -/
def leftCauchyGreen (F : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := F * Fᵀ

theorem leftCauchyGreen_def (F : Matrix (Fin 3) (Fin 3) ℝ) : leftCauchyGreen F = F * Fᵀ := by rfl

@[simp, grind =]
theorem leftCauchyGreen_apply (F : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    leftCauchyGreen F i j = ∑ k : Fin 3, F i k * F j k := by
  simp [leftCauchyGreen, Matrix.mul_apply]

@[simp, grind =]
theorem leftCauchyGreen_one : leftCauchyGreen 1 = 1 := by simp [leftCauchyGreen]

/-- Right Cauchy–Green deformation tensor $\mathbf{C} = \mathbf{F}^{\mathsf{T}}\mathbf{F}$. -/
def rightCauchyGreen (F : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Fᵀ * F

theorem rightCauchyGreen_def (F : Matrix (Fin 3) (Fin 3) ℝ) : rightCauchyGreen F = Fᵀ * F := by rfl

@[simp, grind =]
theorem rightCauchyGreen_apply (F : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    rightCauchyGreen F i j = ∑ k : Fin 3, F k i * F k j := by
  simp [rightCauchyGreen, Matrix.mul_apply]

@[simp, grind =]
theorem rightCauchyGreen_one : rightCauchyGreen 1 = 1 := by simp [rightCauchyGreen]

/-- Green–Saint Venant (Lagrangian) finite strain tensor
$\mathbf{E}(\mathbf{F}) = \tfrac{1}{2}(\mathbf{F}^{\mathsf{T}}\mathbf{F} - \mathbf{I})$. -/
def greenSaintVenantStrain (F : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (rightCauchyGreen F - 1)

theorem greenSaintVenantStrain_def (F : Matrix (Fin 3) (Fin 3) ℝ) :
    greenSaintVenantStrain F = (1 / 2 : ℝ) • (rightCauchyGreen F - 1) := by rfl

@[simp, grind =]
theorem greenSaintVenantStrain_apply (F : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    greenSaintVenantStrain F i j =
      (1 / 2 : ℝ) * (rightCauchyGreen F i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
  simp [greenSaintVenantStrain]

@[simp, grind =]
theorem greenSaintVenantStrain_one : greenSaintVenantStrain 1 = 0 := by
  simp [greenSaintVenantStrain]

/-- Infinitesimal (linearized) strain tensor
$\boldsymbol{\varepsilon}(\mathbf{H}) = \tfrac{1}{2}(\mathbf{H} + \mathbf{H}^{\mathsf{T}})$. -/
def linearizedStrain (H : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (H + Hᵀ)

theorem linearizedStrain_def (H : Matrix (Fin 3) (Fin 3) ℝ) :
    linearizedStrain H = (1 / 2 : ℝ) • (H + Hᵀ) := by rfl

@[simp, grind =]
theorem linearizedStrain_apply (H : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    linearizedStrain H i j = (1 / 2 : ℝ) * (H i j + H j i) := by simp [linearizedStrain]

@[simp, grind =]
theorem linearizedStrain_zero : linearizedStrain 0 = 0 := by simp [linearizedStrain]

/-- Symmetry of the left Cauchy–Green tensor $\mathbf{B} = \mathbf{F}\mathbf{F}^{\mathsf{T}}$. -/
theorem isSymm_leftCauchyGreen (F : Matrix (Fin 3) (Fin 3) ℝ) : (leftCauchyGreen F).IsSymm := by
  rw [Matrix.IsSymm, leftCauchyGreen_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Symmetry of the right Cauchy–Green tensor $\mathbf{C} = \mathbf{F}^{\mathsf{T}}\mathbf{F}$. -/
theorem isSymm_rightCauchyGreen (F : Matrix (Fin 3) (Fin 3) ℝ) : (rightCauchyGreen F).IsSymm := by
  rw [Matrix.IsSymm, rightCauchyGreen_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Symmetry of the Green–Saint Venant strain tensor $\mathbf{E}(\mathbf{F})$. -/
theorem isSymm_greenSaintVenantStrain (F : Matrix (Fin 3) (Fin 3) ℝ) :
    (greenSaintVenantStrain F).IsSymm := by
  rw [Matrix.IsSymm, greenSaintVenantStrain_def, Matrix.transpose_smul, Matrix.transpose_sub,
    (isSymm_rightCauchyGreen F).eq, Matrix.transpose_one]

/-- Symmetry of the linearized strain tensor $\boldsymbol{\varepsilon}(\mathbf{H})$. -/
theorem isSymm_linearizedStrain (H : Matrix (Fin 3) (Fin 3) ℝ) : (linearizedStrain H).IsSymm := by
  rw [Matrix.IsSymm, linearizedStrain_def, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm]

/-- Frame indifference (material objectivity) of the right Cauchy–Green tensor under left
multiplication by an orthogonal matrix $\mathbf{Q}$ with $\mathbf{Q}^{\mathsf{T}}\mathbf{Q} =
\mathbf{I}$. -/
theorem rightCauchyGreen_orthogonal_mul {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1)
    (F : Matrix (Fin 3) (Fin 3) ℝ) : rightCauchyGreen (Q * F) = rightCauchyGreen F := by
  calc
    rightCauchyGreen (Q * F) = (Fᵀ * Qᵀ) * (Q * F) := by
      rw [rightCauchyGreen_def, Matrix.transpose_mul]
    _ = Fᵀ * (Qᵀ * Q) * F := by simp only [Matrix.mul_assoc]
    _ = rightCauchyGreen F := by rw [hQ, Matrix.mul_one, rightCauchyGreen_def]

/-- Frame indifference of the Green–Saint Venant finite strain tensor under left multiplication by
an orthogonal matrix $\mathbf{Q}$ satisfying $\mathbf{Q}^{\mathsf{T}}\mathbf{Q} = \mathbf{I}$. -/
theorem greenSaintVenantStrain_orthogonal_mul {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1)
    (F : Matrix (Fin 3) (Fin 3) ℝ) :
    greenSaintVenantStrain (Q * F) = greenSaintVenantStrain F := by
  rw [greenSaintVenantStrain_def, rightCauchyGreen_orthogonal_mul hQ, greenSaintVenantStrain_def]

/-- Exact algebraic decomposition of the Green–Saint Venant strain tensor around the identity into
its linearized part plus the quadratic displacement-gradient remainder
$\tfrac{1}{2}\mathbf{H}^{\mathsf{T}}\mathbf{H}$. -/
theorem greenSaintVenantStrain_one_add (H : Matrix (Fin 3) (Fin 3) ℝ) :
    greenSaintVenantStrain (1 + H) = linearizedStrain H + (1 / 2 : ℝ) • (Hᵀ * H) := by
  have hexp : (1 + H)ᵀ * (1 + H) - 1 = (H + Hᵀ) + Hᵀ * H := by
    rw [Matrix.transpose_add, Matrix.transpose_one]
    noncomm_ring
  rw [greenSaintVenantStrain_def, rightCauchyGreen_def, hexp, smul_add, linearizedStrain_def]

/-- Exact quadratic remainder formula for small-strain linearization. -/
theorem greenSaintVenantStrain_one_add_sub_linearizedStrain (H : Matrix (Fin 3) (Fin 3) ℝ) :
    greenSaintVenantStrain (1 + H) - linearizedStrain H = (1 / 2 : ℝ) • (Hᵀ * H) := by
  rw [greenSaintVenantStrain_one_add, add_sub_cancel_left]

/-- Exact Frobenius-norm bound on the nonlinear strain linearization remainder:
$\|\mathbf{E}(\mathbf{I} + \mathbf{H}) - \boldsymbol{\varepsilon}(\mathbf{H})\| \le
\tfrac{1}{2}\|\mathbf{H}\|^2$. -/
theorem norm_greenSaintVenantStrain_sub_linearizedStrain_le (H : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖greenSaintVenantStrain (1 + H) - linearizedStrain H‖ ≤ (1 / 2 : ℝ) * ‖H‖ ^ 2 := by
  rw [greenSaintVenantStrain_one_add_sub_linearizedStrain, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hmul : ‖Hᵀ * H‖ ≤ ‖H‖ ^ 2 := by
    calc
      ‖Hᵀ * H‖ ≤ ‖Hᵀ‖ * ‖H‖ := Matrix.frobenius_norm_mul Hᵀ H
      _ = ‖H‖ ^ 2 := by rw [Matrix.frobenius_norm_transpose, sq]
  exact mul_le_mul_of_nonneg_left hmul (by norm_num)

/-- Continuous linear map packaging the linearized strain operator
$\mathbf{H} \mapsto \tfrac{1}{2}(\mathbf{H} + \mathbf{H}^{\mathsf{T}})$ with respect to the
Frobenius norm on $3 \times 3$ matrices. -/
def linearizedStrainCLM : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.mkContinuous
    { toFun := linearizedStrain
      map_add' := fun A B ↦ by
        simp [linearizedStrain, Matrix.transpose_add, add_add_add_comm, smul_add]
      map_smul' := fun c A ↦ by
        simp [linearizedStrain, Matrix.transpose_smul, smul_add, smul_comm c] }
    1
    (fun H ↦ by
      calc
        ‖linearizedStrain H‖ = (1 / 2 : ℝ) * ‖H + Hᵀ‖ := by
          rw [linearizedStrain_def, norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * (‖H‖ + ‖Hᵀ‖) := by gcongr; exact norm_add_le H Hᵀ
        _ = 1 * ‖H‖ := by rw [Matrix.frobenius_norm_transpose]; ring)

theorem linearizedStrainCLM_def (H : Matrix (Fin 3) (Fin 3) ℝ) :
    linearizedStrainCLM H = linearizedStrain H := by rfl

@[simp, grind =]
theorem linearizedStrainCLM_apply (H : Matrix (Fin 3) (Fin 3) ℝ) :
    linearizedStrainCLM H = linearizedStrain H := by rfl

/-- Asymptotic small-gradient linearization: the discrepancy between the Green–Saint Venant strain
$\mathbf{E}(\mathbf{I} + \mathbf{H})$ and the linearized strain
$\boldsymbol{\varepsilon}(\mathbf{H})$ is $o(\|\mathbf{H}\|)$ as $\mathbf{H} \to \mathbf{0}$. -/
theorem greenSaintVenantStrain_sub_linearizedStrain_isLittleO :
    (fun H : Matrix (Fin 3) (Fin 3) ℝ ↦ greenSaintVenantStrain (1 + H) - linearizedStrain H)
      =o[𝓝 0] id := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : Matrix (Fin 3) (Fin 3) ℝ) (mul_pos two_pos hc)]
    with H hH
  rw [mem_ball_zero_iff] at hH
  calc
    ‖greenSaintVenantStrain (1 + H) - linearizedStrain H‖
      ≤ (1 / 2 : ℝ) * ‖H‖ ^ 2 := norm_greenSaintVenantStrain_sub_linearizedStrain_le H
    _ = ((1 / 2 : ℝ) * ‖H‖) * ‖H‖ := by ring
    _ ≤ c * ‖id H‖ := by
      rw [id_eq]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg H)

/-- The linearized strain operator is the exact Fréchet derivative of
$\mathbf{H} \mapsto \mathbf{E}(\mathbf{I} + \mathbf{H})$ at $\mathbf{H} = \mathbf{0}$. -/
theorem hasFDerivAt_greenSaintVenantStrain_one_add_zero :
    HasFDerivAt (fun H : Matrix (Fin 3) (Fin 3) ℝ ↦ greenSaintVenantStrain (1 + H))
      linearizedStrainCLM 0 := by
  refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  filter_upwards [Metric.ball_mem_nhds (0 : Matrix (Fin 3) (Fin 3) ℝ) (mul_pos two_pos hc)]
    with H hH
  rw [mem_ball_zero_iff] at hH
  simp only [add_zero, greenSaintVenantStrain_one, sub_zero]
  change ‖greenSaintVenantStrain (1 + H) - linearizedStrain H‖ ≤ c * ‖H‖
  calc
    ‖greenSaintVenantStrain (1 + H) - linearizedStrain H‖
      ≤ (1 / 2 : ℝ) * ‖H‖ ^ 2 := norm_greenSaintVenantStrain_sub_linearizedStrain_le H
    _ = ((1 / 2 : ℝ) * ‖H‖) * ‖H‖ := by ring
    _ ≤ c * ‖H‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg H)

/-! ### Section 2: Anti-Plane Shear Kinematics and Isotropic Hooke Law Simplification -/

/-- Orthogonal projection $\mathbb{R}^3 \to \mathbb{R}^2$ onto the in-plane coordinates
$(x_1, x_2, x_3) \mapsto (x_1, x_2)$. -/
def inPlaneProj : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ toLp 2 ![x 0, x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
    1
    (fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
      simpa using sq_nonneg (x 2))

theorem inPlaneProj_def (x : EuclideanSpace ℝ (Fin 3)) :
    inPlaneProj x = toLp 2 ![x 0, x 1] := by rfl

@[simp, grind =] theorem inPlaneProj_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    inPlaneProj x 0 = x 0 := by rfl

@[simp, grind =] theorem inPlaneProj_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    inPlaneProj x 1 = x 1 := by rfl

/-- Anti-plane displacement vector field $\mathbf{u}(x_1, x_2, x_3) = (0, 0, u(x_1, x_2))$
determined by a scalar out-of-plane displacement $u : \mathbb{R}^2 \to \mathbb{R}$. -/
def antiPlaneDisplacement (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![0, 0, u (inPlaneProj x)]

theorem antiPlaneDisplacement_def (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    antiPlaneDisplacement u x = toLp 2 ![0, 0, u (inPlaneProj x)] := by rfl

@[simp, grind =] theorem antiPlaneDisplacement_apply_zero (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : antiPlaneDisplacement u x 0 = 0 := by rfl

@[simp, grind =] theorem antiPlaneDisplacement_apply_one (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : antiPlaneDisplacement u x 1 = 0 := by rfl

@[simp, grind =] theorem antiPlaneDisplacement_apply_two (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : antiPlaneDisplacement u x 2 = u (inPlaneProj x) := by rfl

/-- The $3 \times 3$ displacement gradient matrix associated with an in-plane scalar gradient
$g = (g_0, g_1) \in \mathbb{R}^2$, having $(g_0, g_1, 0)$ in the third row and zeros elsewhere. -/
def antiPlaneDispGradMatrix (g : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 2 then (if h : j.1 < 2 then g ⟨j.1, h⟩ else 0) else 0

theorem antiPlaneDispGradMatrix_def (g : EuclideanSpace ℝ (Fin 2)) :
    antiPlaneDispGradMatrix g =
      Matrix.of fun i j ↦ if i = 2 then (if h : j.1 < 2 then g ⟨j.1, h⟩ else 0) else 0 := by rfl

@[simp, grind =] theorem antiPlaneDispGradMatrix_apply (g : EuclideanSpace ℝ (Fin 2))
    (i j : Fin 3) :
    antiPlaneDispGradMatrix g i j =
      if i = 2 then (if h : j.1 < 2 then g ⟨j.1, h⟩ else 0) else 0 := by rfl

/-- When the out-of-plane displacement $u$ is differentiable at $(x_1, x_2)$, the anti-plane
displacement field $\mathbf{u}$ is differentiable at $\mathbf{x}$ and its $3 \times 3$ Jacobian
matrix in the standard orthonormal basis of $\mathbb{R}^3$ equals
`antiPlaneDispGradMatrix (_root_.gradient u (inPlaneProj x))`. -/
theorem euclideanJacobianMatrix_antiPlaneDisplacement
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hu : DifferentiableAt ℝ u (inPlaneProj x)) :
    euclideanJacobianMatrix (antiPlaneDisplacement u) x =
      antiPlaneDispGradMatrix (_root_.gradient u (inPlaneProj x)) := by
  let e₂ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have h_eq : antiPlaneDisplacement u = fun y ↦ e₂ (u (inPlaneProj y)) := by
    ext y i; fin_cases i <;> simp [e₂, antiPlaneDisplacement]
  have hderiv : HasFDerivAt (antiPlaneDisplacement u)
      (e₂.comp ((fderiv ℝ u (inPlaneProj x)).comp inPlaneProj)) x := by
    rw [h_eq]; exact e₂.hasFDerivAt.comp x (hu.hasFDerivAt.comp x inPlaneProj.hasFDerivAt)
  have hg0 : fderiv ℝ u (inPlaneProj x) (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      _root_.gradient u (inPlaneProj x) 0 := by
    rw [← inner_gradient_left,
      EuclideanSpace.inner_basisFun_real (Fin 2) (_root_.gradient u (inPlaneProj x)) 0]
  have hg1 : fderiv ℝ u (inPlaneProj x) (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      _root_.gradient u (inPlaneProj x) 1 := by
    rw [← inner_gradient_left,
      EuclideanSpace.inner_basisFun_real (Fin 2) (_root_.gradient u (inPlaneProj x)) 1]
  have hproj0 : inPlaneProj (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.basisFun (Fin 2) ℝ 0 := by ext k; fin_cases k <;> simp [inPlaneProj_def]
  have hproj1 : inPlaneProj (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.basisFun (Fin 2) ℝ 1 := by ext k; fin_cases k <;> simp [inPlaneProj_def]
  have hproj2 : inPlaneProj (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
    ext k; fin_cases k <;> simp [inPlaneProj_def]
  ext i j
  rw [euclideanJacobianMatrix_apply, hderiv.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  fin_cases j
  · change (e₂ (fderiv ℝ u (inPlaneProj x) (inPlaneProj (EuclideanSpace.single 0 1)))) i =
      antiPlaneDispGradMatrix (_root_.gradient u (inPlaneProj x)) i 0
    rw [hproj0, hg0]; fin_cases i <;> simp [e₂]
  · change (e₂ (fderiv ℝ u (inPlaneProj x) (inPlaneProj (EuclideanSpace.single 1 1)))) i =
      antiPlaneDispGradMatrix (_root_.gradient u (inPlaneProj x)) i 1
    rw [hproj1, hg1]; fin_cases i <;> simp [e₂]
  · change (e₂ (fderiv ℝ u (inPlaneProj x) (inPlaneProj (EuclideanSpace.single 2 1)))) i =
      antiPlaneDispGradMatrix (_root_.gradient u (inPlaneProj x)) i 2
    rw [hproj2, map_zero, map_zero]; fin_cases i <;> simp

/-- Infinitesimal strain matrix $\boldsymbol{\varepsilon}$ of an anti-plane displacement with
in-plane scalar gradient $g \in \mathbb{R}^2$. -/
def antiPlaneStrainMatrix (g : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  linearizedStrain (antiPlaneDispGradMatrix g)

theorem antiPlaneStrainMatrix_def (g : EuclideanSpace ℝ (Fin 2)) :
    antiPlaneStrainMatrix g = linearizedStrain (antiPlaneDispGradMatrix g) := by rfl

@[simp, grind =] theorem antiPlaneStrainMatrix_zero_zero (g : EuclideanSpace ℝ (Fin 2)) :
    antiPlaneStrainMatrix g 0 0 = 0 := by simp [antiPlaneStrainMatrix]
@[simp, grind =] theorem antiPlaneStrainMatrix_one_one (g : EuclideanSpace ℝ (Fin 2)) :
    antiPlaneStrainMatrix g 1 1 = 0 := by simp [antiPlaneStrainMatrix]
@[simp, grind =] theorem antiPlaneStrainMatrix_two_two (g : EuclideanSpace ℝ (Fin 2)) :
    antiPlaneStrainMatrix g 2 2 = 0 := by simp [antiPlaneStrainMatrix]
@[simp, grind =] theorem antiPlaneStrainMatrix_zero_one (g : EuclideanSpace ℝ (Fin 2)) :
    antiPlaneStrainMatrix g 0 1 = 0 := by simp [antiPlaneStrainMatrix]
@[simp, grind =] theorem antiPlaneStrainMatrix_one_zero (g : EuclideanSpace ℝ (Fin 2)) :
    antiPlaneStrainMatrix g 1 0 = 0 := by simp [antiPlaneStrainMatrix]
@[simp, grind =] theorem antiPlaneStrainMatrix_zero_two (g : EuclideanSpace ℝ (Fin 2)) :
    antiPlaneStrainMatrix g 0 2 = (1 / 2 : ℝ) * g 0 := by simp [antiPlaneStrainMatrix]
@[simp, grind =] theorem antiPlaneStrainMatrix_two_zero (g : EuclideanSpace ℝ (Fin 2)) :
    antiPlaneStrainMatrix g 2 0 = (1 / 2 : ℝ) * g 0 := by simp [antiPlaneStrainMatrix]
@[simp, grind =] theorem antiPlaneStrainMatrix_one_two (g : EuclideanSpace ℝ (Fin 2)) :
    antiPlaneStrainMatrix g 1 2 = (1 / 2 : ℝ) * g 1 := by simp [antiPlaneStrainMatrix]
@[simp, grind =] theorem antiPlaneStrainMatrix_two_one (g : EuclideanSpace ℝ (Fin 2)) :
    antiPlaneStrainMatrix g 2 1 = (1 / 2 : ℝ) * g 1 := by simp [antiPlaneStrainMatrix]

/-- Symmetry of the anti-plane infinitesimal strain matrix. -/
theorem isSymm_antiPlaneStrainMatrix (g : EuclideanSpace ℝ (Fin 2)) :
    (antiPlaneStrainMatrix g).IsSymm :=
  isSymm_linearizedStrain (antiPlaneDispGradMatrix g)

/-- Anti-plane shear produces a pure-shear (trace-free / volume-preserving) infinitesimal strain
tensor: $\mathrm{tr}\,\boldsymbol{\varepsilon} = 0$. -/
@[simp, grind =] theorem trace_antiPlaneStrainMatrix (g : EuclideanSpace ℝ (Fin 2)) :
    Matrix.trace (antiPlaneStrainMatrix g) = 0 := by simp [Matrix.trace, Fin.sum_univ_three]

/-- Three-dimensional isotropic linear elastic Hooke stress tensor
$\boldsymbol{\sigma} = \lambda (\mathrm{tr}\,\boldsymbol{\varepsilon})\mathbf{I} +
2\mu\boldsymbol{\varepsilon}$ with Lamé parameters $\lambda, \mu \in \mathbb{R}$. -/
def isotropicHookeStress (lam mu : ℝ) (eps : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (lam * Matrix.trace eps) • 1 + (2 * mu) • eps

theorem isotropicHookeStress_def (lam mu : ℝ) (eps : Matrix (Fin 3) (Fin 3) ℝ) :
    isotropicHookeStress lam mu eps = (lam * Matrix.trace eps) • 1 + (2 * mu) • eps := by rfl

@[simp, grind =] theorem isotropicHookeStress_apply (lam mu : ℝ) (eps : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) :
    isotropicHookeStress lam mu eps i j =
      lam * Matrix.trace eps * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + 2 * mu * eps i j := by
  simp [isotropicHookeStress, mul_assoc]

/-- Anti-plane pure-shear Cauchy stress matrix $\boldsymbol{\sigma} = 2\mu\boldsymbol{\varepsilon}$
for shear modulus $\mu \in \mathbb{R}$ and in-plane displacement gradient $g \in \mathbb{R}^2$. -/
def antiPlaneStressMatrix (mu : ℝ) (g : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 * mu) • antiPlaneStrainMatrix g

theorem antiPlaneStressMatrix_def (mu : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    antiPlaneStressMatrix mu g = (2 * mu) • antiPlaneStrainMatrix g := by rfl

/-- Under anti-plane shear, the full 3D isotropic Hooke constitutive relation reduces identically
to $\boldsymbol{\sigma} = 2\mu\boldsymbol{\varepsilon}$ for every first Lamé parameter $\lambda$
and shear modulus $\mu$. -/
@[simp, grind =]
theorem isotropicHookeStress_antiPlaneStrainMatrix (lam mu : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    isotropicHookeStress lam mu (antiPlaneStrainMatrix g) =
      (2 * mu) • antiPlaneStrainMatrix g := by
  simp [isotropicHookeStress]

theorem isotropicHookeStress_antiPlaneStrainMatrix_eq_antiPlaneStressMatrix
    (lam mu : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    isotropicHookeStress lam mu (antiPlaneStrainMatrix g) = antiPlaneStressMatrix mu g := by
  simp [antiPlaneStressMatrix]

@[simp, grind =] theorem antiPlaneStressMatrix_zero_zero (mu : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    antiPlaneStressMatrix mu g 0 0 = 0 := by simp [antiPlaneStressMatrix]
@[simp, grind =] theorem antiPlaneStressMatrix_one_one (mu : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    antiPlaneStressMatrix mu g 1 1 = 0 := by simp [antiPlaneStressMatrix]
@[simp, grind =] theorem antiPlaneStressMatrix_two_two (mu : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    antiPlaneStressMatrix mu g 2 2 = 0 := by simp [antiPlaneStressMatrix]
@[simp, grind =] theorem antiPlaneStressMatrix_zero_one (mu : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    antiPlaneStressMatrix mu g 0 1 = 0 := by simp [antiPlaneStressMatrix]
@[simp, grind =] theorem antiPlaneStressMatrix_one_zero (mu : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    antiPlaneStressMatrix mu g 1 0 = 0 := by simp [antiPlaneStressMatrix]
@[simp, grind =] theorem antiPlaneStressMatrix_zero_two (mu : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    antiPlaneStressMatrix mu g 0 2 = mu * g 0 := by simp [antiPlaneStressMatrix]; ring
@[simp, grind =] theorem antiPlaneStressMatrix_two_zero (mu : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    antiPlaneStressMatrix mu g 2 0 = mu * g 0 := by simp [antiPlaneStressMatrix]; ring
@[simp, grind =] theorem antiPlaneStressMatrix_one_two (mu : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    antiPlaneStressMatrix mu g 1 2 = mu * g 1 := by simp [antiPlaneStressMatrix]; ring
@[simp, grind =] theorem antiPlaneStressMatrix_two_one (mu : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    antiPlaneStressMatrix mu g 2 1 = mu * g 1 := by simp [antiPlaneStressMatrix]; ring

/-- Symmetry of the anti-plane shear Cauchy stress matrix. -/
theorem isSymm_antiPlaneStressMatrix (mu : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    (antiPlaneStressMatrix mu g).IsSymm := by
  rw [Matrix.IsSymm, antiPlaneStressMatrix_def, Matrix.transpose_smul,
    (isSymm_antiPlaneStrainMatrix g).eq]

/-- Exact linear-elastic strain energy density identity under anti-plane shear:
$\tfrac{1}{2}\sum_{i,j=1}^3 \sigma_{ij}\varepsilon_{ij} = \tfrac{\mu}{2}\|g\|^2$. -/
theorem antiPlane_strainEnergyDensity_eq (mu : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    (1 / 2 : ℝ) *
        (∑ i : Fin 3, ∑ j : Fin 3,
          antiPlaneStressMatrix mu g i j * antiPlaneStrainMatrix g i j) =
      (mu / 2) * ‖g‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [Fin.sum_univ_three, antiPlaneStressMatrix_zero_zero, antiPlaneStressMatrix_zero_one,
    antiPlaneStressMatrix_zero_two, antiPlaneStressMatrix_one_zero, antiPlaneStressMatrix_one_one,
    antiPlaneStressMatrix_one_two, antiPlaneStressMatrix_two_zero, antiPlaneStressMatrix_two_one,
    antiPlaneStressMatrix_two_two, antiPlaneStrainMatrix_zero_two, antiPlaneStrainMatrix_one_two,
    antiPlaneStrainMatrix_two_zero, antiPlaneStrainMatrix_two_one]
  ring

/-- Mid-plane embedding $(x_1, x_2) \mapsto (x_1, x_2, 0)$ of $\mathbb{R}^2$ into $\mathbb{R}^3$. -/
def inPlaneIncl (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![y 0, y 1, 0]

theorem inPlaneIncl_def (y : EuclideanSpace ℝ (Fin 2)) :
    inPlaneIncl y = toLp 2 ![y 0, y 1, 0] := by rfl

@[simp, grind =]
theorem inPlaneProj_inPlaneIncl (y : EuclideanSpace ℝ (Fin 2)) :
    inPlaneProj (inPlaneIncl y) = y := by ext i; fin_cases i <;> rfl

/-- Matching the 3D anti-plane displacement $(0, 0, u)$ to the 3D anti-plane boundary load
$(0, 0, g)$ on $\Gamma_D$ is equivalent to matching the scalar out-of-plane component $u = g$ on
$\Gamma_D$. -/
theorem eqOn_antiPlaneDisplacement_iff (u g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Γ_D : Set (EuclideanSpace ℝ (Fin 2))) :
    Set.EqOn (antiPlaneDisplacement u ∘ inPlaneIncl)
        (antiPlaneDisplacement g ∘ inPlaneIncl) Γ_D ↔ Set.EqOn u g Γ_D := by
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · simpa [Function.comp_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) (h hy)
  · ext i; fin_cases i <;> simp [Function.comp_apply, h hy]

end Papers.arxiv_2506_12360
end
end
