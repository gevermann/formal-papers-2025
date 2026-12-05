module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanpeng Gong, Yida He, Yue Mei, Xiaoying
   Zhuang, Fei Qin, Timon Rabczuk, "Physics-Informed Kolmogorov-Arnold Networks for
   multi-material elasticity problems in electronic packaging", arXiv:2508.16999,
   https://arxiv.org/abs/2508.16999v1, DOI: https://doi.org/10.1016/j.apm.2026.116793. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.NumericalAnalysis.Approximation.RvachevDistance.BoundaryStructure
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2508_16999.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Deep Energy Method, Elastic Constitutive Laws, and Admissible Displacement Fields

Formalization of Section 2 (Deep Energy Method, potential energy variational problem, admissible
displacement fields, and distance functions), Section 4 (multi-material potential energy
additivity), planar displacement magnitude, and planar von
Mises stress from Yanpeng Gong, Yida He, Yue Mei, Xiaoying Zhuang, Fei Qin, and Timon Rabczuk,
*Physics-Informed Kolmogorov-Arnold Networks for multi-material elasticity problems in electronic
packaging* (`PIKAN_manuscritp.tex`, `arXiv:2508.16999`,
*Applied Mathematical Modelling* **156** (2026), 116793).

## Main declarations

- **Planar & $d$-dimensional kinematics and displacement magnitude**:
  `Papers.arxiv_2508_16999.dispGradMatrix`, `Papers.arxiv_2508_16999.dispStrainField`,
  `Papers.arxiv_2508_16999.isSymm_dispStrainField`,
  `Papers.arxiv_2508_16999.dispStrainField_add`,
  `Papers.arxiv_2508_16999.dispStrainField_sub`, `Papers.arxiv_2508_16999.dispStrainField_smul`,
  `Papers.arxiv_2508_16999.dispStrainField_const`,
  `Papers.arxiv_2508_16999.dispStrainField_skew_linear`,
  `Papers.arxiv_2508_16999.dispMagnitude`, `Papers.arxiv_2508_16999.dispMagnitude_eq_norm`,
  `Papers.arxiv_2508_16999.dispMagnitude_nonneg`,
  `Papers.arxiv_2508_16999.dispMagnitude_eq_zero_iff`,
  `Papers.arxiv_2508_16999.dispMagnitude_add_le`.
- **Isotropic elastic moduli, Hooke constitutive laws, energy positivity & von Mises stress**:
  `Papers.arxiv_2508_16999.IsotropicModuli.IsPlaneStressAdmissible`,
  `Papers.arxiv_2508_16999.IsotropicModuli.IsThreeDimAdmissible`,
  `Papers.arxiv_2508_16999.IsotropicModuli.shearModulus`,
  `Papers.arxiv_2508_16999.IsotropicModuli.planeStressLambda`,
  `Papers.arxiv_2508_16999.IsotropicModuli.planeStrainLambda`,
  `Papers.arxiv_2508_16999.lameStressTensor`, `Papers.arxiv_2508_16999.planeStressTensor`,
  `Papers.arxiv_2508_16999.planeStrainTensor`, `Papers.arxiv_2508_16999.strainEnergyDensity`,
  `Papers.arxiv_2508_16999.lameStrainEnergyDensity`,
  `Papers.arxiv_2508_16999.lameStrainEnergyDensity_add`,
  `Papers.arxiv_2508_16999.lameStrainEnergyDensity_pos_of_ne_zero`,
  `Papers.arxiv_2508_16999.planeStressEnergyDensity_pos_of_ne_zero`,
  `Papers.arxiv_2508_16999.planeStrainEnergyDensity_pos_of_ne_zero`,
  `Papers.arxiv_2508_16999.planarVonMisesStress`,
  `Papers.arxiv_2508_16999.planarVonMisesStress_nonneg`,
  `Papers.arxiv_2508_16999.planarVonMisesStress_eq_zero_iff`,
  `Papers.arxiv_2508_16999.planarVonMisesStress_uniaxial`,
  `Papers.arxiv_2508_16999.planarVonMisesStress_pureShear`.
- **Deep Energy Method variational principle & multi-material domain additivity**:
  `Papers.arxiv_2508_16999.internalStrainEnergy`, `Papers.arxiv_2508_16999.externalWork`,
  `Papers.arxiv_2508_16999.potentialEnergyLoss`,
  `Papers.arxiv_2508_16999.potentialEnergyLoss_sub_eq_internalStrainEnergy`,
  `Papers.arxiv_2508_16999.isMinOn_potentialEnergyLoss_of_virtualWork`,
  `Papers.arxiv_2508_16999.ae_dispStrainField_eq_of_isMinOn`,
  `Papers.arxiv_2508_16999.multiMaterialPotentialEnergy_eq_sum`.
- **Boundary distance & admissible displacement fields**:
  `Papers.arxiv_2508_16999.boundaryDistance`,
  `Papers.arxiv_2508_16999.exists_mem_dist_eq_boundaryDistance`,
  `Papers.arxiv_2508_16999.lipschitzWith_boundaryDistance`,
  `Papers.arxiv_2508_16999.boundaryDistance_nonneg`,
  `Papers.arxiv_2508_16999.boundaryDistance_eq_zero_iff`,
  `Papers.arxiv_2508_16999.hadamardEuclid`, `Papers.arxiv_2508_16999.admissibleDisp`,
  `Papers.arxiv_2508_16999.scalarAdmissibleDisp`,
  `Papers.arxiv_2508_16999.admissibleDisp_eq_of_mem_essentialBdy`,
  `Papers.arxiv_2508_16999.admissibleDisp_coord_eq_of_mem`,
  `Papers.arxiv_2508_16999.dirichletBoundaryLoss_admissibleDisp_eq_zero`,
  `Papers.arxiv_2508_16999.hasFDerivAt_scalarAdmissibleDisp`,
  `Papers.arxiv_2508_16999.uniaxialBarWitness_finTwo`,
  `Papers.arxiv_2508_16999.uniaxialRectangleLebesgueWitness_finTwo`.

## Source correspondence

- `PIKAN_manuscritp.tex`:
  - Section 2.1:
    `internalStrainEnergy`, `externalWork`, `potentialEnergyLoss`,
    `potentialEnergyLoss_sub_eq_internalStrainEnergy`,
    `isMinOn_potentialEnergyLoss_of_virtualWork`, `ae_dispStrainField_eq_of_isMinOn`.
  - Section 2.2:
    `boundaryDistance`, `exists_mem_dist_eq_boundaryDistance`, `lipschitzWith_boundaryDistance`,
    `boundaryDistance_nonneg`, `boundaryDistance_eq_zero_iff`, `hadamardEuclid`,
    `admissibleDisp`, `scalarAdmissibleDisp`, `admissibleDisp_eq_of_mem_essentialBdy`,
    `admissibleDisp_coord_eq_of_mem`, `dirichletBoundaryLoss_admissibleDisp_eq_zero`,
    `hasFDerivAt_scalarAdmissibleDisp`, `uniaxialBarWitness_finTwo`,
    `uniaxialRectangleLebesgueWitness_finTwo`.
  - Section 4:
    `multiMaterialPotentialEnergy_eq_sum`.
  - Section 5 (`\label{eq:displacement_magnitude}` and von Mises stress evaluations at L770, L1469):
    `dispMagnitude`, `dispMagnitude_eq_norm`, `planarVonMisesStress`,
    `planarVonMisesStress_eq_zero_iff`, `planarVonMisesStress_uniaxial`,
    `planarVonMisesStress_pureShear`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_16999

open Elasticity Matrix MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Planar and $d$-Dimensional Kinematics and Displacement Magnitude -/

section Kinematics

variable {d : ℕ}

/-- Matrix representation of the Fréchet displacement gradient $\nabla u(x)$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def dispGradMatrix
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.deformationMatrix u x

/-- Definitional unfolding of `Papers.arxiv_2508_16999.dispGradMatrix`. -/
theorem dispGradMatrix_def
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    dispGradMatrix u x = Matrix.deformationMatrix u x := rfl

/-- Action of `dispGradMatrix u x` on a vector `v` recovers `fderiv ℝ u x v`. -/
@[simp, grind =]
theorem dispGradMatrix_toEuclideanLin
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x v : EuclideanSpace ℝ (Fin d)) :
    (dispGradMatrix u x).toEuclideanLin v = fderiv ℝ u x v :=
  Matrix.deformationMatrix_mulVec u x v

/-- Infinitesimal linearized strain tensor
$\varepsilon(u)(x) = \frac{1}{2}(\nabla u(x) + \nabla u(x)^\top)$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def dispStrainField
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.infinitesimalStrain (dispGradMatrix u x)

/-- Definitional unfolding of `Papers.arxiv_2508_16999.dispStrainField`. -/
theorem dispStrainField_def
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    dispStrainField u x = Matrix.infinitesimalStrain (dispGradMatrix u x) := rfl

/-- Entrywise formula for `dispStrainField`. -/
@[simp, grind =]
theorem dispStrainField_apply
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    dispStrainField u x i j =
      (1 / 2 : ℝ) * (dispGradMatrix u x i j + dispGradMatrix u x j i) :=
  Matrix.infinitesimalStrain_apply (dispGradMatrix u x) i j

/-- The infinitesimal strain field `dispStrainField u x` is always symmetric. -/
theorem isSymm_dispStrainField
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : (dispStrainField u x).IsSymm :=
  Matrix.isSymm_infinitesimalStrain (dispGradMatrix u x)

private lemma dispGradMatrix_add
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    dispGradMatrix (fun y ↦ u y + v y) x = dispGradMatrix u x + dispGradMatrix v x := by
  apply Matrix.toEuclideanLin.injective; ext w i
  simp [dispGradMatrix_toEuclideanLin, fderiv_fun_add hu hv]

private lemma dispGradMatrix_sub
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    dispGradMatrix (fun y ↦ u y - v y) x = dispGradMatrix u x - dispGradMatrix v x := by
  apply Matrix.toEuclideanLin.injective; ext w i
  simp [dispGradMatrix_toEuclideanLin, fderiv_fun_sub hu hv]

private lemma dispGradMatrix_smul
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (c : ℝ) (hu : DifferentiableAt ℝ u x) :
    dispGradMatrix (fun y ↦ c • u y) x = c • dispGradMatrix u x := by
  apply Matrix.toEuclideanLin.injective; ext w i
  have hf := congrArg
    (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ (L w).ofLp i)
    (hu.hasFDerivAt.const_smul c).fderiv
  have hfn : (fun y ↦ c • u y) = c • u := rfl
  rw [hfn]; simpa [dispGradMatrix_toEuclideanLin] using hf

/-- Linearity of `dispStrainField` under pointwise addition of differentiable displacements. -/
theorem dispStrainField_add
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    dispStrainField (fun y ↦ u y + v y) x = dispStrainField u x + dispStrainField v x := by
  rw [dispStrainField_def, dispGradMatrix_add hu hv, Matrix.infinitesimalStrain_add]
  rfl

/-- Linearity of `dispStrainField` under pointwise subtraction of differentiable
displacements. -/
theorem dispStrainField_sub
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    dispStrainField (fun y ↦ u y - v y) x = dispStrainField u x - dispStrainField v x := by
  rw [dispStrainField_def, dispGradMatrix_sub hu hv]
  ext i j
  simp only [Matrix.infinitesimalStrain_apply, Matrix.sub_apply, dispStrainField_apply]
  ring

/-- Homogeneity of `dispStrainField` under scalar multiplication of differentiable
displacements. -/
theorem dispStrainField_smul
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (c : ℝ) (hu : DifferentiableAt ℝ u x) :
    dispStrainField (fun y ↦ c • u y) x = c • dispStrainField u x := by
  rw [dispStrainField_def, dispGradMatrix_smul c hu]
  ext i j
  simp only [Matrix.infinitesimalStrain_apply, Matrix.smul_apply, smul_eq_mul,
    dispStrainField_apply]
  ring

/-- Constant rigid-body translations produce identically zero infinitesimal strain. -/
theorem dispStrainField_const
    (c x : EuclideanSpace ℝ (Fin d)) :
    dispStrainField (fun _ ↦ c) x = 0 := by
  have h0 : dispGradMatrix (fun _ ↦ c) x = 0 := by
    apply Matrix.toEuclideanLin.injective
    ext w
    rw [dispGradMatrix_toEuclideanLin, fderiv_const_apply]
    simp
  rw [dispStrainField_def, h0, Matrix.infinitesimalStrain_zero]

/-- Skew-symmetric infinitesimal rigid rotations `y ↦ A.toEuclideanLin y + c` (`Aᵀ = -A`)
produce zero infinitesimal strain. -/
theorem dispStrainField_skew_linear
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = -A) (c x : EuclideanSpace ℝ (Fin d)) :
    dispStrainField (fun y ↦ A.toEuclideanLin y + c) x = 0 := by
  rw [dispStrainField_def, dispGradMatrix_def, Matrix.deformationMatrix_affine A c x]
  exact Matrix.infinitesimalStrain_eq_zero_of_transpose_eq_neg hA

end Kinematics

section DisplacementMagnitude

/-- Planar displacement magnitude $u_{\mathrm{mag}} = \sqrt{u_x^2 + u_y^2}$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def dispMagnitude (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (u 0 ^ 2 + u 1 ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2508_16999.dispMagnitude`. -/
theorem dispMagnitude_def (u : EuclideanSpace ℝ (Fin 2)) :
    dispMagnitude u = Real.sqrt (u 0 ^ 2 + u 1 ^ 2) := rfl

/-- Exact identification of `dispMagnitude u` with the Euclidean norm `‖u‖` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem dispMagnitude_eq_norm (u : EuclideanSpace ℝ (Fin 2)) :
    dispMagnitude u = ‖u‖ := by
  rw [dispMagnitude_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

/-- Nonnegativity of planar displacement magnitude. -/
theorem dispMagnitude_nonneg (u : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ dispMagnitude u :=
  Real.sqrt_nonneg _

/-- Planar displacement magnitude vanishes if and only if the displacement vector is zero. -/
@[simp, grind =]
theorem dispMagnitude_eq_zero_iff (u : EuclideanSpace ℝ (Fin 2)) :
    dispMagnitude u = 0 ↔ u = 0 := by
  rw [dispMagnitude_eq_norm, norm_eq_zero]

/-- Triangle inequality for planar displacement magnitude. -/
theorem dispMagnitude_add_le (u v : EuclideanSpace ℝ (Fin 2)) :
    dispMagnitude (u + v) ≤ dispMagnitude u + dispMagnitude v := by
  simp only [dispMagnitude_eq_norm]
  exact norm_add_le u v

end DisplacementMagnitude

/-! ### 2. Isotropic Moduli, Hooke Constitutive Laws, Energy Positivity, and von Mises Stress -/

section ConstitutiveLaws

/-- Plane-stress admissibility predicate `0 < E` and `-1 < ν < 1`. -/
def IsotropicModuli.IsPlaneStressAdmissible (m : IsotropicModuli) : Prop :=
  0 < m.youngModulus ∧ -1 < m.poissonRatio ∧ m.poissonRatio < 1

/-- Definitional unfolding of `IsotropicModuli.IsPlaneStressAdmissible`. -/
theorem IsotropicModuli.isPlaneStressAdmissible_def (m : IsotropicModuli) :
    m.IsPlaneStressAdmissible =
      (0 < m.youngModulus ∧ -1 < m.poissonRatio ∧ m.poissonRatio < 1) := rfl

/-- Characterization of `IsotropicModuli.IsPlaneStressAdmissible`. -/
@[simp, grind =]
theorem IsotropicModuli.isPlaneStressAdmissible_iff (m : IsotropicModuli) :
    m.IsPlaneStressAdmissible ↔
      0 < m.youngModulus ∧ -1 < m.poissonRatio ∧ m.poissonRatio < 1 := Iff.rfl

/-- Three-dimensional / plane-strain admissibility predicate `0 < E` and `-1 < ν < 1 / 2`. -/
def IsotropicModuli.IsThreeDimAdmissible (m : IsotropicModuli) : Prop :=
  0 < m.youngModulus ∧ -1 < m.poissonRatio ∧ m.poissonRatio < 1 / 2

/-- Definitional unfolding of `IsotropicModuli.IsThreeDimAdmissible`. -/
theorem IsotropicModuli.isThreeDimAdmissible_def (m : IsotropicModuli) :
    m.IsThreeDimAdmissible =
      (0 < m.youngModulus ∧ -1 < m.poissonRatio ∧ m.poissonRatio < 1 / 2) := rfl

/-- Characterization of `IsotropicModuli.IsThreeDimAdmissible`. -/
@[simp, grind =]
theorem IsotropicModuli.isThreeDimAdmissible_iff (m : IsotropicModuli) :
    m.IsThreeDimAdmissible ↔
      0 < m.youngModulus ∧ -1 < m.poissonRatio ∧ m.poissonRatio < 1 / 2 := Iff.rfl

/-- Shear modulus $\mu = E / (2(1 + \nu))$. -/
noncomputable def IsotropicModuli.shearModulus (m : IsotropicModuli) : ℝ :=
  m.youngModulus / (2 * (1 + m.poissonRatio))

/-- Definitional unfolding of `IsotropicModuli.shearModulus`. -/
theorem IsotropicModuli.shearModulus_def (m : IsotropicModuli) :
    m.shearModulus = m.youngModulus / (2 * (1 + m.poissonRatio)) := rfl

/-- Effective plane-stress first Lamé parameter $\lambda_{\mathrm{ps}} = E \nu / (1 - \nu^2)$. -/
noncomputable def IsotropicModuli.planeStressLambda (m : IsotropicModuli) : ℝ :=
  m.youngModulus * m.poissonRatio / (1 - m.poissonRatio ^ 2)

/-- Definitional unfolding of `IsotropicModuli.planeStressLambda`. -/
theorem IsotropicModuli.planeStressLambda_def (m : IsotropicModuli) :
    m.planeStressLambda = m.youngModulus * m.poissonRatio / (1 - m.poissonRatio ^ 2) := rfl

/-- Plane-strain / three-dimensional first Lamé parameter
$\lambda = E \nu / ((1 + \nu)(1 - 2\nu))$. -/
noncomputable def IsotropicModuli.planeStrainLambda (m : IsotropicModuli) : ℝ :=
  m.youngModulus * m.poissonRatio / ((1 + m.poissonRatio) * (1 - 2 * m.poissonRatio))

/-- Definitional unfolding of `IsotropicModuli.planeStrainLambda`. -/
theorem IsotropicModuli.planeStrainLambda_def (m : IsotropicModuli) :
    m.planeStrainLambda =
      m.youngModulus * m.poissonRatio / ((1 + m.poissonRatio) * (1 - 2 * m.poissonRatio)) := rfl

/-- Positivity of `m.shearModulus` under plane-stress admissibility. -/
theorem IsotropicModuli.shearModulus_pos_of_planeStress {m : IsotropicModuli}
    (hm : m.IsPlaneStressAdmissible) : 0 < m.shearModulus := by
  rcases hm with ⟨hE, hν1, _⟩; rw [IsotropicModuli.shearModulus_def]; exact div_pos hE (by linarith)

/-- Positivity of `m.shearModulus` under three-dimensional / plane-strain admissibility. -/
theorem IsotropicModuli.shearModulus_pos_of_threeDim {m : IsotropicModuli}
    (hm : m.IsThreeDimAdmissible) : 0 < m.shearModulus := by
  rcases hm with ⟨hE, hν1, _⟩; rw [IsotropicModuli.shearModulus_def]; exact div_pos hE (by linarith)

/-- Positivity of `2 * m.planeStressLambda + 2 * m.shearModulus = E / (1 - ν)` under
plane-stress admissibility. -/
theorem IsotropicModuli.two_mul_planeStressLambda_add_two_mul_shearModulus_pos
    {m : IsotropicModuli} (hm : m.IsPlaneStressAdmissible) :
    0 < 2 * m.planeStressLambda + 2 * m.shearModulus := by
  rcases hm with ⟨hE, hν1, hν2⟩
  have h1 : 1 - m.poissonRatio ≠ 0 := by linarith
  have h2 : 1 + m.poissonRatio ≠ 0 := by linarith
  have h3 : 1 - m.poissonRatio ^ 2 ≠ 0 := by nlinarith
  rw [show 2 * m.planeStressLambda + 2 * m.shearModulus = m.youngModulus / (1 - m.poissonRatio) by
    rw [IsotropicModuli.planeStressLambda_def, IsotropicModuli.shearModulus_def]
    field_simp [h1, h2, h3]; ring]
  exact div_pos hE (by linarith)

/-- Positivity of `2 * m.planeStrainLambda + 2 * m.shearModulus = E / ((1 + ν)(1 - 2ν))` under
three-dimensional admissibility. -/
theorem IsotropicModuli.two_mul_planeStrainLambda_add_two_mul_shearModulus_pos
    {m : IsotropicModuli} (hm : m.IsThreeDimAdmissible) :
    0 < 2 * m.planeStrainLambda + 2 * m.shearModulus := by
  rcases hm with ⟨hE, hν1, hν2⟩
  have h1 : 1 + m.poissonRatio ≠ 0 := by linarith
  have h2 : 1 - 2 * m.poissonRatio ≠ 0 := by linarith
  rw [show 2 * m.planeStrainLambda + 2 * m.shearModulus =
      m.youngModulus / ((1 + m.poissonRatio) * (1 - 2 * m.poissonRatio)) by
    rw [IsotropicModuli.planeStrainLambda_def, IsotropicModuli.shearModulus_def]
    field_simp [h1, h2]; ring]
  exact div_pos hE (mul_pos (by linarith) (by linarith))

/-- Positivity of `3 * m.planeStrainLambda + 2 * m.shearModulus = E / (1 - 2ν)` in three
dimensions under `IsThreeDimAdmissible`. -/
theorem IsotropicModuli.three_mul_planeStrainLambda_add_two_mul_shearModulus_pos
    {m : IsotropicModuli} (hm : m.IsThreeDimAdmissible) :
    0 < 3 * m.planeStrainLambda + 2 * m.shearModulus := by
  rcases hm with ⟨hE, hν1, hν2⟩
  have h1 : 1 + m.poissonRatio ≠ 0 := by linarith
  have h2 : 1 - m.poissonRatio * 2 ≠ 0 := by linarith
  rw [show 3 * m.planeStrainLambda + 2 * m.shearModulus =
    m.youngModulus / (1 - 2 * m.poissonRatio) by
    rw [IsotropicModuli.planeStrainLambda_def, IsotropicModuli.shearModulus_def]
    field_simp [h1, h2]; ring]
  exact div_pos hE (by linarith)

variable {d : ℕ}

/-- Isotropic Hooke stress tensor
$\sigma(\varepsilon) = \lambda (\mathrm{tr}\,\varepsilon) I + 2 \mu \varepsilon$. -/
def lameStressTensor (lam mu : ℝ) (ε : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  lam • Matrix.trace ε • (1 : Matrix (Fin d) (Fin d) ℝ) + (2 * mu) • ε

/-- Definitional unfolding of `Papers.arxiv_2508_16999.lameStressTensor`. -/
theorem lameStressTensor_def (lam mu : ℝ) (ε : Matrix (Fin d) (Fin d) ℝ) :
    lameStressTensor lam mu ε =
      lam • Matrix.trace ε • (1 : Matrix (Fin d) (Fin d) ℝ) + (2 * mu) • ε := rfl

/-- Entrywise evaluation of `lameStressTensor`. -/
@[simp, grind =]
theorem lameStressTensor_apply (lam mu : ℝ) (ε : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    lameStressTensor lam mu ε i j =
      lam * Matrix.trace ε * (1 : Matrix (Fin d) (Fin d) ℝ) i j + (2 * mu) * ε i j := by
  simp only [lameStressTensor_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- Zero strain yields zero Hooke stress. -/
@[simp, grind =]
theorem lameStressTensor_zero (lam mu : ℝ) :
    lameStressTensor lam mu (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  ext i j; simp

/-- Additivity of `lameStressTensor` in strain. -/
theorem lameStressTensor_add (lam mu : ℝ) (ε η : Matrix (Fin d) (Fin d) ℝ) :
    lameStressTensor lam mu (ε + η) =
      lameStressTensor lam mu ε + lameStressTensor lam mu η := by
  ext i j; simp only [lameStressTensor_apply, Matrix.add_apply, trace_add]; ring

/-- Scalar homogeneity of `lameStressTensor` in strain. -/
theorem lameStressTensor_smul (lam mu c : ℝ) (ε : Matrix (Fin d) (Fin d) ℝ) :
    lameStressTensor lam mu (c • ε) = c • lameStressTensor lam mu ε := by
  ext i j; simp only [lameStressTensor_apply, Matrix.smul_apply, trace_smul, smul_eq_mul]; ring

/-- Symmetry preservation of `lameStressTensor`. -/
theorem isSymm_lameStressTensor {lam mu : ℝ} {ε : Matrix (Fin d) (Fin d) ℝ} (hε : ε.IsSymm) :
    (lameStressTensor lam mu ε).IsSymm := by
  ext i j
  simp only [transpose_apply, lameStressTensor_apply, hε.apply j i]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Plane-stress 2D Hooke constitutive stress tensor
$\sigma = \lambda_{\mathrm{ps}} (\mathrm{tr}\,\varepsilon) I + 2 \mu \varepsilon$. -/
noncomputable def planeStressTensor (m : IsotropicModuli)
    (ε : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  lameStressTensor m.planeStressLambda m.shearModulus ε

/-- Definitional unfolding of `Papers.arxiv_2508_16999.planeStressTensor`. -/
theorem planeStressTensor_def (m : IsotropicModuli) (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStressTensor m ε = lameStressTensor m.planeStressLambda m.shearModulus ε := rfl

/-- Plane-strain 2D Hooke constitutive stress tensor
$\sigma = \lambda (\mathrm{tr}\,\varepsilon) I + 2 \mu \varepsilon$. -/
noncomputable def planeStrainTensor (m : IsotropicModuli)
    (ε : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  lameStressTensor m.planeStrainLambda m.shearModulus ε

/-- Definitional unfolding of `Papers.arxiv_2508_16999.planeStrainTensor`. -/
theorem planeStrainTensor_def (m : IsotropicModuli) (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainTensor m ε = lameStressTensor m.planeStrainLambda m.shearModulus ε := rfl

/-- General elastic strain energy density
$\psi(\sigma, \varepsilon) = \frac{1}{2} \sigma_{ij} \varepsilon_{ij}$. -/
noncomputable def strainEnergyDensity (σ ε : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, σ i j * ε i j

/-- Definitional unfolding of `Papers.arxiv_2508_16999.strainEnergyDensity`. -/
theorem strainEnergyDensity_def (σ ε : Matrix (Fin d) (Fin d) ℝ) :
    strainEnergyDensity σ ε = (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, σ i j * ε i j := rfl

/-- `strainEnergyDensity` written via the Frobenius inner product. -/
theorem strainEnergyDensity_eq_frobenius_inner (σ ε : Matrix (Fin d) (Fin d) ℝ) :
    strainEnergyDensity σ ε = (1 / 2 : ℝ) * ⟪σ, ε⟫_ℝ := by
  rw [strainEnergyDensity_def, frobenius_real_inner_eq_sum_mul]

/-- Linear-elastic isotropic Lamé strain energy density
$\psi_{\lambda, \mu}(\varepsilon) = \frac{1}{2} \sigma_{\lambda,\mu}(\varepsilon) : \varepsilon$.
-/
noncomputable def lameStrainEnergyDensity (lam mu : ℝ)
    (ε : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  strainEnergyDensity (lameStressTensor lam mu ε) ε

/-- Definitional unfolding of `Papers.arxiv_2508_16999.lameStrainEnergyDensity`. -/
theorem lameStrainEnergyDensity_def (lam mu : ℝ) (ε : Matrix (Fin d) (Fin d) ℝ) :
    lameStrainEnergyDensity lam mu ε = strainEnergyDensity (lameStressTensor lam mu ε) ε := rfl

/-- Zero strain has zero Lamé strain energy density. -/
@[simp, grind =]
theorem lameStrainEnergyDensity_zero (lam mu : ℝ) :
    lameStrainEnergyDensity lam mu (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [lameStrainEnergyDensity_def, strainEnergyDensity_def]

private lemma sum_one_mul_eq_trace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j * A i j = A.trace := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma sum_lameStressTensor_mul {d : ℕ} (lam mu : ℝ) (ε η : Matrix (Fin d) (Fin d) ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, lameStressTensor lam mu ε i j * η i j =
      lam * ε.trace * η.trace + 2 * mu * ∑ i : Fin d, ∑ j : Fin d, ε i j * η i j := by
  have h1 : ∀ i j : Fin d, lameStressTensor lam mu ε i j * η i j =
      lam * ε.trace * ((1 : Matrix (Fin d) (Fin d) ℝ) i j * η i j) +
        (2 * mu) * (ε i j * η i j) := fun i j ↦ by simp only [lameStressTensor_apply]; ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, sum_one_mul_eq_trace]

/-- Orthogonal trace-deviatoric decomposition of Lamé strain energy density:
$\psi_{\lambda,\mu}(\varepsilon) =
\frac{d\lambda + 2\mu}{2d} (\mathrm{tr}\,\varepsilon)^2 + \mu \|\mathrm{dev}\,\varepsilon\|_F^2$
for $d \ge 1$. -/
theorem lameStrainEnergyDensity_eq_trace_add_deviatoric [NeZero d] (lam mu : ℝ)
    (ε : Matrix (Fin d) (Fin d) ℝ) :
    lameStrainEnergyDensity lam mu ε =
      (((d : ℝ) * lam + 2 * mu) / (2 * (d : ℝ))) * ε.trace ^ 2 +
        mu * ‖Elasticity.deviatoric ε‖ ^ 2 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hnorm : ∑ i : Fin d, ∑ j : Fin d, ε i j * ε i j = ‖ε‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  have hsum :
      ∑ i : Fin d, ∑ j : Fin d, lameStressTensor lam mu ε i j * ε i j =
        lam * ε.trace ^ 2 + 2 * mu * ‖ε‖ ^ 2 := by
    rw [sum_lameStressTensor_mul, hnorm]; ring
  rw [lameStrainEnergyDensity_def, strainEnergyDensity_def, hsum,
    Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric]
  simp only [Fintype.card_fin]
  field_simp [hd0]
  ring

/-- Symmetry of the Lamé stress-strain bilinear contraction
`∑ i j, σ(ε)_{ij} η_{ij} = ∑ i j, σ(η)_{ij} ε_{ij}`. -/
theorem sum_lameStressTensor_mul_comm (lam mu : ℝ) (ε η : Matrix (Fin d) (Fin d) ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, lameStressTensor lam mu ε i j * η i j =
      ∑ i : Fin d, ∑ j : Fin d, lameStressTensor lam mu η i j * ε i j := by
  rw [sum_lameStressTensor_mul, sum_lameStressTensor_mul]
  have hcomm : ∑ i : Fin d, ∑ j : Fin d, ε i j * η i j =
      ∑ i : Fin d, ∑ j : Fin d, η i j * ε i j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm (ε i j) (η i j)
  rw [hcomm]; ring

/-- Quadratic polarization identity for `lameStrainEnergyDensity` (holding unconditionally in
`ε` and `η`, and in particular for symmetric strains). -/
theorem lameStrainEnergyDensity_add (lam mu : ℝ) (ε η : Matrix (Fin d) (Fin d) ℝ) :
    lameStrainEnergyDensity lam mu (ε + η) =
      lameStrainEnergyDensity lam mu ε + lameStrainEnergyDensity lam mu η +
        ∑ i : Fin d, ∑ j : Fin d, lameStressTensor lam mu ε i j * η i j := by
  have hcross := sum_lameStressTensor_mul_comm lam mu ε η
  simp only [lameStrainEnergyDensity_def, strainEnergyDensity_def, lameStressTensor_add]
  have h1 : ∀ i j : Fin d,
      (lameStressTensor lam mu ε + lameStressTensor lam mu η) i j * (ε + η) i j =
        lameStressTensor lam mu ε i j * ε i j + lameStressTensor lam mu η i j * η i j +
          lameStressTensor lam mu ε i j * η i j +
          lameStressTensor lam mu η i j * ε i j := fun i j ↦ by simp only [Matrix.add_apply]; ring
  simp_rw [h1, Finset.sum_add_distrib]
  linarith

/-- Nonnegativity of `lameStrainEnergyDensity` whenever `0 ≤ mu` and `0 ≤ d * lam + 2 * mu`. -/
theorem lameStrainEnergyDensity_nonneg [NeZero d] {lam mu : ℝ}
    (hmu : 0 ≤ mu) (hbulk : 0 ≤ (d : ℝ) * lam + 2 * mu) (ε : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ lameStrainEnergyDensity lam mu ε := by
  rw [lameStrainEnergyDensity_eq_trace_add_deviatoric]
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  exact add_nonneg (mul_nonneg (div_nonneg hbulk (by linarith)) (sq_nonneg _))
    (mul_nonneg hmu (sq_nonneg _))

/-- Strict positive definiteness of `lameStrainEnergyDensity` on nonzero matrices whenever
`0 < mu` and `0 < d * lam + 2 * mu` (in particular for all nonzero symmetric strains). -/
theorem lameStrainEnergyDensity_pos_of_ne_zero [NeZero d] {lam mu : ℝ}
    (hmu : 0 < mu) (hbulk : 0 < (d : ℝ) * lam + 2 * mu)
    {ε : Matrix (Fin d) (Fin d) ℝ} (hε : ε ≠ 0) :
    0 < lameStrainEnergyDensity lam mu ε := by
  rw [lameStrainEnergyDensity_eq_trace_add_deviatoric]
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hnorm_pos : 0 < ‖ε‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hε)
  have hpyth := Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric ε
  simp only [Fintype.card_fin] at hpyth
  have hc1 : 0 < ((d : ℝ) * lam + 2 * mu) / (2 * (d : ℝ)) := div_pos hbulk (by linarith)
  by_cases htr : 0 < ε.trace ^ 2
  · exact add_pos_of_pos_of_nonneg (mul_pos hc1 htr) (mul_nonneg hmu.le (sq_nonneg _))
  · push Not at htr
    have htr0 : ε.trace ^ 2 = 0 := le_antisymm htr (sq_nonneg _)
    have hdev : 0 < ‖Elasticity.deviatoric ε‖ ^ 2 := by
      rw [htr0, mul_zero, zero_add] at hpyth; linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg hc1.le (sq_nonneg _)) (mul_pos hmu hdev)

/-- Strict positive definiteness of plane-stress strain energy density on nonzero strains under
`m.IsPlaneStressAdmissible`. -/
theorem planeStressEnergyDensity_pos_of_ne_zero {m : IsotropicModuli}
    (hm : m.IsPlaneStressAdmissible) {ε : Matrix (Fin 2) (Fin 2) ℝ} (hε : ε ≠ 0) :
    0 < strainEnergyDensity (planeStressTensor m ε) ε :=
  lameStrainEnergyDensity_pos_of_ne_zero (IsotropicModuli.shearModulus_pos_of_planeStress hm)
    (by simpa using IsotropicModuli.two_mul_planeStressLambda_add_two_mul_shearModulus_pos hm) hε

/-- Strict positive definiteness of plane-strain strain energy density on nonzero strains under
`m.IsThreeDimAdmissible`. -/
theorem planeStrainEnergyDensity_pos_of_ne_zero {m : IsotropicModuli}
    (hm : m.IsThreeDimAdmissible) {ε : Matrix (Fin 2) (Fin 2) ℝ} (hε : ε ≠ 0) :
    0 < strainEnergyDensity (planeStrainTensor m ε) ε :=
  lameStrainEnergyDensity_pos_of_ne_zero (IsotropicModuli.shearModulus_pos_of_threeDim hm)
    (by simpa using IsotropicModuli.two_mul_planeStrainLambda_add_two_mul_shearModulus_pos hm) hε

/-- Planar von Mises equivalent stress
$\sigma_{\mathrm{vM}}(\sigma) =
\sqrt{\sigma_{xx}^2 - \sigma_{xx}\sigma_{yy} + \sigma_{yy}^2 + 3\tau_{xy}^2}$
with symmetrized shear $\tau_{xy} = (\sigma_{01} + \sigma_{10}) / 2$. -/
noncomputable def planarVonMisesStress (σ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.sqrt (σ 0 0 ^ 2 - σ 0 0 * σ 1 1 + σ 1 1 ^ 2 + 3 * ((σ 0 1 + σ 1 0) / 2) ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2508_16999.planarVonMisesStress`. -/
theorem planarVonMisesStress_def (σ : Matrix (Fin 2) (Fin 2) ℝ) :
    planarVonMisesStress σ =
      Real.sqrt (σ 0 0 ^ 2 - σ 0 0 * σ 1 1 + σ 1 1 ^ 2 + 3 * ((σ 0 1 + σ 1 0) / 2) ^ 2) := rfl

private lemma planarVonMises_radicand_nonneg (σ : Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ σ 0 0 ^ 2 - σ 0 0 * σ 1 1 + σ 1 1 ^ 2 + 3 * ((σ 0 1 + σ 1 0) / 2) ^ 2 := by
  have hid : σ 0 0 ^ 2 - σ 0 0 * σ 1 1 + σ 1 1 ^ 2 + 3 * ((σ 0 1 + σ 1 0) / 2) ^ 2 =
      (3 / 4 : ℝ) * (σ 0 0 - σ 1 1) ^ 2 + (1 / 4 : ℝ) * (σ 0 0 + σ 1 1) ^ 2 +
        3 * ((σ 0 1 + σ 1 0) / 2) ^ 2 := by ring
  rw [hid]; positivity

/-- Exact simplification of `planarVonMisesStress` for a symmetric `2 × 2` stress tensor. -/
theorem planarVonMisesStress_of_isSymm {σ : Matrix (Fin 2) (Fin 2) ℝ} (hσ : σ.IsSymm) :
    planarVonMisesStress σ =
      Real.sqrt (σ 0 0 ^ 2 - σ 0 0 * σ 1 1 + σ 1 1 ^ 2 + 3 * σ 0 1 ^ 2) := by
  rw [planarVonMisesStress_def, hσ.apply 1 0]; ring_nf

/-- Nonnegativity of `planarVonMisesStress`. -/
theorem planarVonMisesStress_nonneg (σ : Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ planarVonMisesStress σ := Real.sqrt_nonneg _

/-- For a symmetric `2 × 2` stress tensor `σ`, `planarVonMisesStress σ = 0 ↔ σ = 0`. -/
theorem planarVonMisesStress_eq_zero_iff {σ : Matrix (Fin 2) (Fin 2) ℝ} (hσ : σ.IsSymm) :
    planarVonMisesStress σ = 0 ↔ σ = 0 := by
  rw [planarVonMisesStress_def, Real.sqrt_eq_zero (planarVonMises_radicand_nonneg σ),
    show σ 0 0 ^ 2 - σ 0 0 * σ 1 1 + σ 1 1 ^ 2 + 3 * ((σ 0 1 + σ 1 0) / 2) ^ 2 =
      (3 / 4 : ℝ) * (σ 0 0 - σ 1 1) ^ 2 + (1 / 4 : ℝ) * (σ 0 0 + σ 1 1) ^ 2 + 3 * σ 0 1 ^ 2 by
      rw [hσ.apply 1 0]; ring]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have hsub : σ 0 0 - σ 1 1 = 0 := sq_eq_zero_iff.mp (by
    nlinarith [sq_nonneg (σ 0 0 - σ 1 1), sq_nonneg (σ 0 0 + σ 1 1), sq_nonneg (σ 0 1)])
  have hadd : σ 0 0 + σ 1 1 = 0 := sq_eq_zero_iff.mp (by
    nlinarith [sq_nonneg (σ 0 0 - σ 1 1), sq_nonneg (σ 0 0 + σ 1 1), sq_nonneg (σ 0 1)])
  have h01 : σ 0 1 = 0 := sq_eq_zero_iff.mp (by
    nlinarith [sq_nonneg (σ 0 0 - σ 1 1), sq_nonneg (σ 0 0 + σ 1 1), sq_nonneg (σ 0 1)])
  have h10 : σ 1 0 = 0 := by rw [← hσ.apply 1 0]; exact h01
  ext i j; fin_cases i <;> fin_cases j <;> simp [show σ 0 0 = 0 by linarith,
    show σ 1 1 = 0 by linarith, h01, h10]

/-- Planar von Mises stress under uniaxial tension `σ = diag(s, 0)` equals `|s|`. -/
theorem planarVonMisesStress_uniaxial (s : ℝ) :
    planarVonMisesStress (Matrix.diagonal ![s, (0 : ℝ)]) = |s| := by
  rw [planarVonMisesStress_def]; simp [Real.sqrt_sq_eq_abs]

/-- Planar von Mises stress under pure shear `σ_{01} = σ_{10} = τ`, `σ_{00} = σ_{11} = 0`
equals `√3 * |τ|`. -/
theorem planarVonMisesStress_pureShear (τ : ℝ) :
    planarVonMisesStress (Matrix.of fun i j : Fin 2 ↦ if i ≠ j then τ else 0) =
      Real.sqrt 3 * |τ| := by
  rw [planarVonMisesStress_def]
  simp only [Matrix.of_apply, ne_eq, not_true_eq_false, ↓reduceIte, zero_ne_one, not_false_eq_true,
    one_ne_zero]
  rw [show (0 : ℝ) ^ 2 - 0 * 0 + 0 ^ 2 + 3 * ((τ + τ) / 2) ^ 2 = 3 * τ ^ 2 by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]

end ConstitutiveLaws

/-! ### 3. Deep Energy Method Variational Principle and Multi-Material Additivity -/

section DeepEnergyMethod

variable {d : ℕ}

/-- Internal elastic strain energy
$\Psi_{\mathrm{in}}(u) =
\int_{x \in \Omega} \psi_{\lambda(x),\mu(x)}(\varepsilon(u(x))) \, \mathrm{d}\mu(x)$
for spatially varying (including piecewise-constant multi-material) Lamé fields `lamField`,
`muField`. -/
noncomputable def internalStrainEnergy
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (lamField muField : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x in Ω, lameStrainEnergyDensity (lamField x) (muField x) (dispStrainField u x) ∂μ

/-- Definitional unfolding of `Papers.arxiv_2508_16999.internalStrainEnergy`. -/
theorem internalStrainEnergy_def
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (lamField muField : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    internalStrainEnergy μ lamField muField Ω u =
      ∫ x in Ω, lameStrainEnergyDensity (lamField x) (muField x) (dispStrainField u x) ∂μ := rfl

/-- External traction work functional
$\Psi_{\mathrm{ex}}(u) =
\int_{x \in \Gamma_\sigma} \langle \bar{p}(x), u(x) \rangle \, \mathrm{d}\nu(x)$. -/
noncomputable def externalWork
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (pBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Γσ : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x in Γσ, ⟪pBar x, u x⟫_ℝ ∂ν

/-- Definitional unfolding of `Papers.arxiv_2508_16999.externalWork`. -/
theorem externalWork_def
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (pBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Γσ : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    externalWork ν pBar Γσ u = ∫ x in Γσ, ⟪pBar x, u x⟫_ℝ ∂ν := rfl

/-- Total potential energy loss functional
$\mathcal{L}(u) = \Psi_{\mathrm{in}}(u) - \Psi_{\mathrm{ex}}(u)$. -/
noncomputable def potentialEnergyLoss
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (lamField muField : EuclideanSpace ℝ (Fin d) → ℝ)
    (pBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ω Γσ : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  internalStrainEnergy μ lamField muField Ω u - externalWork ν pBar Γσ u

/-- Definitional unfolding of `Papers.arxiv_2508_16999.potentialEnergyLoss`. -/
theorem potentialEnergyLoss_def
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (lamField muField : EuclideanSpace ℝ (Fin d) → ℝ)
    (pBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ω Γσ : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    potentialEnergyLoss μ ν lamField muField pBar Ω Γσ u =
      internalStrainEnergy μ lamField muField Ω u - externalWork ν pBar Γσ u := rfl

/-- Additivity of `externalWork` under subtraction of displacement fields. -/
theorem externalWork_sub
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {pBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Γσ : Set (EuclideanSpace ℝ (Fin d))}
    {w u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hw : IntegrableOn (fun x ↦ ⟪pBar x, w x⟫_ℝ) Γσ ν)
    (hu : IntegrableOn (fun x ↦ ⟪pBar x, u x⟫_ℝ) Γσ ν) :
    externalWork ν pBar Γσ (fun x ↦ w x - u x) =
      externalWork ν pBar Γσ w - externalWork ν pBar Γσ u := by
  simp only [externalWork_def]
  have hfun : (fun x ↦ ⟪pBar x, w x - u x⟫_ℝ) = (fun x ↦ ⟪pBar x, w x⟫_ℝ - ⟪pBar x, u x⟫_ℝ) :=
    funext fun x ↦ inner_sub_right (pBar x) (w x) (u x)
  rw [hfun]
  exact integral_sub hw hu

/-- Nonnegativity of `internalStrainEnergy` when `0 ≤ muField x` and
`0 ≤ d * lamField x + 2 * muField x` on a measurable domain `Ω`. -/
theorem internalStrainEnergy_nonneg [NeZero d]
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {lamField muField : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : NullMeasurableSet Ω μ)
    (hmu : ∀ x ∈ Ω, 0 ≤ muField x)
    (hbulk : ∀ x ∈ Ω, 0 ≤ (d : ℝ) * lamField x + 2 * muField x)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ internalStrainEnergy μ lamField muField Ω u := by
  rw [internalStrainEnergy_def]
  refine setIntegral_nonneg_of_ae_restrict ?_
  filter_upwards [ae_restrict_mem₀ hΩ] with x hx
  exact lameStrainEnergyDensity_nonneg (hmu x hx) (hbulk x hx) (dispStrainField u x)

/-- Quadratic potential-energy difference identity for the Deep Energy Method functional:
under differentiability on `Ω`, integrability, and the weak virtual-work identity on `v = w - u`,
$\mathcal{L}(w) - \mathcal{L}(u) = \Psi_{\mathrm{in}}(w - u)$. -/
theorem potentialEnergyLoss_sub_eq_internalStrainEnergy
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    {lamField muField : EuclideanSpace ℝ (Fin d) → ℝ}
    {pBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω Γσ : Set (EuclideanSpace ℝ (Fin d))}
    {u w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_diff : ∀ x ∈ Ω, DifferentiableAt ℝ u x)
    (hw_diff : ∀ x ∈ Ω, DifferentiableAt ℝ w x)
    (hΩ : NullMeasurableSet Ω μ)
    (hint_u : IntegrableOn
      (fun x ↦ lameStrainEnergyDensity (lamField x) (muField x) (dispStrainField u x)) Ω μ)
    (hint_diff : IntegrableOn
      (fun x ↦ lameStrainEnergyDensity (lamField x) (muField x)
        (dispStrainField (fun y ↦ w y - u y) x)) Ω μ)
    (hint_cross : IntegrableOn
      (fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
        lameStressTensor (lamField x) (muField x) (dispStrainField u x) i j *
          dispStrainField (fun y ↦ w y - u y) x i j) Ω μ)
    (hwork_w : IntegrableOn (fun x ↦ ⟪pBar x, w x⟫_ℝ) Γσ ν)
    (hwork_u : IntegrableOn (fun x ↦ ⟪pBar x, u x⟫_ℝ) Γσ ν)
    (hvw : (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d,
        lameStressTensor (lamField x) (muField x) (dispStrainField u x) i j *
          dispStrainField (fun y ↦ w y - u y) x i j ∂μ) =
      externalWork ν pBar Γσ (fun x ↦ w x - u x)) :
    potentialEnergyLoss μ ν lamField muField pBar Ω Γσ w -
        potentialEnergyLoss μ ν lamField muField pBar Ω Γσ u =
      internalStrainEnergy μ lamField muField Ω (fun x ↦ w x - u x) := by
  have hpoint : EqOn
      (fun x ↦ lameStrainEnergyDensity (lamField x) (muField x) (dispStrainField w x))
      (fun x ↦ lameStrainEnergyDensity (lamField x) (muField x) (dispStrainField u x) +
        lameStrainEnergyDensity (lamField x) (muField x)
          (dispStrainField (fun y ↦ w y - u y) x) +
        ∑ i : Fin d, ∑ j : Fin d,
          lameStressTensor (lamField x) (muField x) (dispStrainField u x) i j *
            dispStrainField (fun y ↦ w y - u y) x i j) Ω := by
    intro x hx; dsimp only
    have hadd := dispStrainField_add (hu_diff x hx) ((hw_diff x hx).sub (hu_diff x hx))
    rw [show (fun y ↦ u y + (w - u) y) = w from funext fun y ↦ add_sub_cancel (u y) (w y)] at hadd
    rw [hadd]
    exact lameStrainEnergyDensity_add (lamField x) (muField x) (dispStrainField u x)
      (dispStrainField (fun y ↦ w y - u y) x)
  have hin_w : internalStrainEnergy μ lamField muField Ω w =
      internalStrainEnergy μ lamField muField Ω u +
        internalStrainEnergy μ lamField muField Ω (fun x ↦ w x - u x) +
        ∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d,
          lameStressTensor (lamField x) (muField x) (dispStrainField u x) i j *
            dispStrainField (fun y ↦ w y - u y) x i j ∂μ := by
    have hadd₁ := integral_add (hint_u.add hint_diff) hint_cross
    have hadd₂ := integral_add hint_u hint_diff
    rw [internalStrainEnergy_def, setIntegral_congr_fun₀ hΩ hpoint]
    exact hadd₁.trans (congrArg (· + _) hadd₂)
  rw [potentialEnergyLoss_def, potentialEnergyLoss_def, hin_w, hvw,
    externalWork_sub hwork_w hwork_u]; ring

/-- **Principle of Minimum Potential Energy** for the Deep Energy Method loss functional:
if `u ∈ admSet` satisfies the weak virtual-work variational equation against every admissible
variation `w - u` (`w ∈ admSet`), and the Lamé parameters satisfy `0 ≤ muField x` and
`0 ≤ d * lamField x + 2 * muField x` on the measurable domain `Ω`, then `u` minimizes
`potentialEnergyLoss` over `admSet` (`IsMinOn`). -/
theorem isMinOn_potentialEnergyLoss_of_virtualWork [NeZero d]
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    {lamField muField : EuclideanSpace ℝ (Fin d) → ℝ}
    {pBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω Γσ : Set (EuclideanSpace ℝ (Fin d))}
    {admSet : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_mem : u ∈ admSet)
    (hΩ : NullMeasurableSet Ω μ)
    (hmu : ∀ x ∈ Ω, 0 ≤ muField x)
    (hbulk : ∀ x ∈ Ω, 0 ≤ (d : ℝ) * lamField x + 2 * muField x)
    (hdiff : ∀ v ∈ admSet, ∀ x ∈ Ω, DifferentiableAt ℝ v x)
    (hint_in : IntegrableOn
      (fun x ↦ lameStrainEnergyDensity (lamField x) (muField x) (dispStrainField u x)) Ω μ)
    (hint_diff : ∀ w ∈ admSet, IntegrableOn
      (fun x ↦ lameStrainEnergyDensity (lamField x) (muField x)
        (dispStrainField (fun y ↦ w y - u y) x)) Ω μ)
    (hint_cross : ∀ w ∈ admSet, IntegrableOn
      (fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
        lameStressTensor (lamField x) (muField x) (dispStrainField u x) i j *
          dispStrainField (fun y ↦ w y - u y) x i j) Ω μ)
    (hwork : ∀ v ∈ admSet, IntegrableOn (fun x ↦ ⟪pBar x, v x⟫_ℝ) Γσ ν)
    (hvw : ∀ w ∈ admSet,
      (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d,
        lameStressTensor (lamField x) (muField x) (dispStrainField u x) i j *
          dispStrainField (fun y ↦ w y - u y) x i j ∂μ) =
        externalWork ν pBar Γσ (fun x ↦ w x - u x)) :
    IsMinOn (potentialEnergyLoss μ ν lamField muField pBar Ω Γσ) admSet u := by
  intro w hw
  have hsub := potentialEnergyLoss_sub_eq_internalStrainEnergy (hdiff u hu_mem) (hdiff w hw) hΩ
    hint_in (hint_diff w hw) (hint_cross w hw) (hwork w hw) (hwork u hu_mem) (hvw w hw)
  have hnonneg := internalStrainEnergy_nonneg hΩ hmu hbulk (fun x ↦ w x - u x)
  change potentialEnergyLoss μ ν lamField muField pBar Ω Γσ u ≤
    potentialEnergyLoss μ ν lamField muField pBar Ω Γσ w
  linarith

/-- **A.e. strain uniqueness for minimizers**: under strict positive definiteness of the Lamé
fields on `Ω`, any competitor `w` attaining the same potential energy as a virtual-work minimizer
`u` satisfies `dispStrainField w x = dispStrainField u x` for `μ`-a.e. `x ∈ Ω`. -/
theorem ae_dispStrainField_eq_of_isMinOn [NeZero d]
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    {lamField muField : EuclideanSpace ℝ (Fin d) → ℝ}
    {pBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω Γσ : Set (EuclideanSpace ℝ (Fin d))}
    {u w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_diff : ∀ x ∈ Ω, DifferentiableAt ℝ u x)
    (hw_diff : ∀ x ∈ Ω, DifferentiableAt ℝ w x)
    (hΩ : NullMeasurableSet Ω μ)
    (hmu : ∀ x ∈ Ω, 0 < muField x)
    (hbulk : ∀ x ∈ Ω, 0 < (d : ℝ) * lamField x + 2 * muField x)
    (hint_u : IntegrableOn
      (fun x ↦ lameStrainEnergyDensity (lamField x) (muField x) (dispStrainField u x)) Ω μ)
    (hint_diff : IntegrableOn
      (fun x ↦ lameStrainEnergyDensity (lamField x) (muField x)
        (dispStrainField (fun y ↦ w y - u y) x)) Ω μ)
    (hint_cross : IntegrableOn
      (fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
        lameStressTensor (lamField x) (muField x) (dispStrainField u x) i j *
          dispStrainField (fun y ↦ w y - u y) x i j) Ω μ)
    (hwork_w : IntegrableOn (fun x ↦ ⟪pBar x, w x⟫_ℝ) Γσ ν)
    (hwork_u : IntegrableOn (fun x ↦ ⟪pBar x, u x⟫_ℝ) Γσ ν)
    (hvw : (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d,
        lameStressTensor (lamField x) (muField x) (dispStrainField u x) i j *
          dispStrainField (fun y ↦ w y - u y) x i j ∂μ) =
      externalWork ν pBar Γσ (fun x ↦ w x - u x))
    (heq : potentialEnergyLoss μ ν lamField muField pBar Ω Γσ w =
      potentialEnergyLoss μ ν lamField muField pBar Ω Γσ u) :
    ∀ᵐ x ∂(μ.restrict Ω), dispStrainField w x = dispStrainField u x := by
  have hsub := potentialEnergyLoss_sub_eq_internalStrainEnergy hu_diff hw_diff hΩ hint_u
    hint_diff hint_cross hwork_w hwork_u hvw
  have hnn : 0 ≤ᵐ[μ.restrict Ω]
      (fun x ↦ lameStrainEnergyDensity (lamField x) (muField x)
        (dispStrainField (fun y ↦ w y - u y) x)) := by
    filter_upwards [ae_restrict_mem₀ hΩ] with x hx
    exact lameStrainEnergyDensity_nonneg (hmu x hx).le (hbulk x hx).le _
  have hzero : (∫ x in Ω, lameStrainEnergyDensity (lamField x) (muField x)
      (dispStrainField (fun y ↦ w y - u y) x) ∂μ) = 0 := by
    rw [← internalStrainEnergy_def]; linarith
  have hae0 := (setIntegral_eq_zero_iff_of_nonneg_ae hnn hint_diff).mp hzero
  filter_upwards [hae0, ae_restrict_mem₀ hΩ] with x hx_ae hxΩ
  have hstrain0 : dispStrainField (fun y ↦ w y - u y) x = 0 := by
    by_contra hne
    have hpos := lameStrainEnergyDensity_pos_of_ne_zero (hmu x hxΩ) (hbulk x hxΩ) hne
    rw [hx_ae] at hpos; exact lt_irrefl 0 hpos
  rwa [dispStrainField_sub (hw_diff x hxΩ) (hu_diff x hxΩ), sub_eq_zero] at hstrain0

/-- **Multi-material domain-partition additivity**: for pairwise `μ`-a.e.-disjoint
null-measurable material subdomains `Ωs : Fin n → Set (EuclideanSpace ℝ (Fin d))`, the total
potential energy over `⋃ i, Ωs i` splits as the sum of subdomain strain energies minus external
work. -/
theorem multiMaterialPotentialEnergy_eq_sum {n : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    {lamField muField : EuclideanSpace ℝ (Fin d) → ℝ}
    {pBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ωs : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    {Γσ : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : ∀ i : Fin n, NullMeasurableSet (Ωs i) μ)
    (hdisj : Pairwise (fun i j ↦ AEDisjoint μ (Ωs i) (Ωs j)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hint : ∀ i : Fin n, IntegrableOn
      (fun x ↦ lameStrainEnergyDensity (lamField x) (muField x) (dispStrainField u x))
      (Ωs i) μ) :
    potentialEnergyLoss μ ν lamField muField pBar (⋃ i, Ωs i) Γσ u =
      (∑ i : Fin n, internalStrainEnergy μ lamField muField (Ωs i) u) -
        externalWork ν pBar Γσ u := by
  rw [potentialEnergyLoss_def]; congr 1; simp only [internalStrainEnergy_def]
  rw [integral_iUnion_ae hmeas hdisj (integrableOn_finite_iUnion.mpr hint), tsum_fintype]

end DeepEnergyMethod

/-! ### 4. Boundary Distance Functions and Admissible Displacement Fields -/

section AdmissibleDisplacements

open PaperLib

variable {d : ℕ}

/-- Shortest Euclidean distance $\mathbf{D}(x) = \min_{y \in \Gamma_u} \|x - y\|$ from `x` to the
essential boundary $\Gamma_u \subseteq \mathbb{R}^d$, realized via `Metric.infDist`. -/
noncomputable def boundaryDistance
    (Γu : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Metric.infDist x Γu

/-- Definitional unfolding of `Papers.arxiv_2508_16999.boundaryDistance`. -/
theorem boundaryDistance_def
    (Γu : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    boundaryDistance Γu x = Metric.infDist x Γu := rfl

/-- Minimum attainment for `boundaryDistance`: on any nonempty compact essential boundary `Γu`,
the infimum distance is attained at a point `y ∈ Γu` and minimizes `‖x - z‖` over `z ∈ Γu`. -/
theorem exists_mem_dist_eq_boundaryDistance
    {Γu : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Γu.Nonempty) (hcomp : IsCompact Γu) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ y ∈ Γu, ‖x - y‖ = boundaryDistance Γu x ∧ ∀ z ∈ Γu, boundaryDistance Γu x ≤ ‖x - z‖ := by
  obtain ⟨y, hy, hyd⟩ := hcomp.exists_infDist_eq_dist hne x
  exact ⟨y, hy, by rw [boundaryDistance_def, hyd, dist_eq_norm],
    fun z hz ↦ by rw [boundaryDistance_def, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hz⟩

/-- `boundaryDistance Γu` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin d)`. -/
theorem lipschitzWith_boundaryDistance (Γu : Set (EuclideanSpace ℝ (Fin d))) :
    LipschitzWith 1 (boundaryDistance Γu) := Metric.lipschitz_infDist_pt Γu

/-- Unconditional nonnegativity of `boundaryDistance` for any boundary set `Γu`. -/
theorem boundaryDistance_nonneg (Γu : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ boundaryDistance Γu x := Metric.infDist_nonneg

/-- Exact zero-locus characterization: for a nonempty closed essential boundary `Γu`,
`boundaryDistance Γu x = 0 ↔ x ∈ Γu`. -/
theorem boundaryDistance_eq_zero_iff {Γu : Set (EuclideanSpace ℝ (Fin d))}
    (hne : Γu.Nonempty) (hclosed : IsClosed Γu) (x : EuclideanSpace ℝ (Fin d)) :
    boundaryDistance Γu x = 0 ↔ x ∈ Γu := (hclosed.mem_iff_infDist_zero hne).symm

/-- Componentwise Hadamard product `u ⊙ v` on `EuclideanSpace ℝ (Fin d)`. -/
def hadamardEuclid (u v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ u.ofLp i * v.ofLp i

/-- Definitional unfolding of `Papers.arxiv_2508_16999.hadamardEuclid`. -/
theorem hadamardEuclid_def (u v : EuclideanSpace ℝ (Fin d)) :
    hadamardEuclid u v = WithLp.toLp 2 (fun i ↦ u.ofLp i * v.ofLp i) := rfl

/-- Coordinate evaluation of `hadamardEuclid`. -/
@[simp, grind =]
theorem hadamardEuclid_apply (u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (hadamardEuclid u v).ofLp i = u.ofLp i * v.ofLp i := rfl

/-- Hadamard multiplication by zero on the left vanishes. -/
@[simp, grind =]
theorem hadamardEuclid_zero_left (v : EuclideanSpace ℝ (Fin d)) :
    hadamardEuclid (0 : EuclideanSpace ℝ (Fin d)) v = 0 := by ext i; simp

/-- Hadamard multiplication by zero on the right vanishes. -/
@[simp, grind =]
theorem hadamardEuclid_zero_right (u : EuclideanSpace ℝ (Fin d)) :
    hadamardEuclid u (0 : EuclideanSpace ℝ (Fin d)) = 0 := by ext i; simp

/-- Admissible displacement field
$\mathbf{u}^{\mathrm{pred}}(x) = \mathbf{P}(x) + \mathbf{D}(x) \odot \mathbf{F}(x)$
automatically enforcing essential boundary conditions via distance-function masking. -/
def admissibleDisp (P D F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  P x + hadamardEuclid (D x) (F x)

/-- Definitional unfolding of `Papers.arxiv_2508_16999.admissibleDisp`. -/
theorem admissibleDisp_def (P D F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : admissibleDisp P D F x = P x + hadamardEuclid (D x) (F x) :=
      rfl

/-- Scalar-distance specialization
$\mathbf{u}^{\mathrm{pred}}(x) = \mathbf{P}(x) + \varphi(x) \mathbf{F}(x)$
using a scalar boundary distance function `φ = boundaryDistance Γu`. -/
def scalarAdmissibleDisp (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  P x + φ x • F x

/-- Definitional unfolding of `Papers.arxiv_2508_16999.scalarAdmissibleDisp`. -/
theorem scalarAdmissibleDisp_def (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : scalarAdmissibleDisp P φ F x = P x + φ x • F x := rfl

/-- Coordinatewise bridge between `scalarAdmissibleDisp` and `Rvachev.dirichletStructure`. -/
theorem scalarAdmissibleDisp_coord_eq_dirichletStructure
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (scalarAdmissibleDisp P φ F x).ofLp i =
      Rvachev.dirichletStructure (fun y ↦ (P y).ofLp i) φ (fun y ↦ (F y).ofLp i) x := by
  simp [scalarAdmissibleDisp_def, Rvachev.dirichletStructure_def]

/-- **Exact full Dirichlet boundary satisfaction** for `admissibleDisp`: whenever `D x = 0` on
`Γu`, `admissibleDisp P D F x = P x` for every unconstrained trial field `F`. -/
theorem admissibleDisp_eq_of_mem_essentialBdy {Γu : Set (EuclideanSpace ℝ (Fin d))}
    {P D F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hD : ∀ x ∈ Γu, D x = 0) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Γu) :
    admissibleDisp P D F x = P x := by
  rw [admissibleDisp_def, hD x hx, hadamardEuclid_zero_left, add_zero]

/-- **Exact homogeneous Dirichlet boundary satisfaction**: when `P = 0` and `D x = 0` on `Γu`,
`admissibleDisp P D F x = 0` for every `F`. -/
theorem admissibleDisp_eq_zero_of_mem_essentialBdy {Γu : Set (EuclideanSpace ℝ (Fin d))}
    {D F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hD : ∀ x ∈ Γu, D x = 0) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Γu) :
    admissibleDisp (fun _ ↦ 0) D F x = 0 := admissibleDisp_eq_of_mem_essentialBdy hD hx

/-- **Exact scalar-distance Dirichlet boundary satisfaction**: using `boundaryDistance Γu`,
`scalarAdmissibleDisp P (boundaryDistance Γu) F x = P x` for every `x ∈ Γu` and every `F`. -/
theorem scalarAdmissibleDisp_boundaryDistance_eq_of_mem {Γu : Set (EuclideanSpace ℝ (Fin d))}
    (P F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Γu) :
    scalarAdmissibleDisp P (boundaryDistance Γu) F x = P x := by
  rw [scalarAdmissibleDisp_def, boundaryDistance_def, Metric.infDist_zero_of_mem hx,
    zero_smul, add_zero]

/-- **Exact componentwise symmetry boundary satisfaction**: when the `i`-th distance component
`(D x).ofLp i` vanishes on `Γc i`, the `i`-th displacement component agrees with `(P x).ofLp i` for
every unconstrained trial field `F`. -/
theorem admissibleDisp_coord_eq_of_mem {Γc : Fin d → Set (EuclideanSpace ℝ (Fin d))}
    {P D F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hD : ∀ i, ∀ x ∈ Γc i, (D x).ofLp i = 0)
    {i : Fin d} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Γc i) :
    (admissibleDisp P D F x).ofLp i = (P x).ofLp i := by
  simp [admissibleDisp_def, hD i x hx]

/-- **Identical vanishing of the Dirichlet boundary collocation loss**: for every boundary
collocation grid `pts_b : ι_b → EuclideanSpace ℝ (Fin d)` lying in `Γu`,
`NeuralNetwork.dirichletBoundaryLoss P pts_b (admissibleDisp P D F) = 0` identically for every
trial field `F`, eliminating boundary penalty terms. -/
theorem dirichletBoundaryLoss_admissibleDisp_eq_zero {ι_b : Type*} [Fintype ι_b]
    {Γu : Set (EuclideanSpace ℝ (Fin d))} {P D : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    (hD : ∀ x ∈ Γu, D x = 0) (pts_b : ι_b → EuclideanSpace ℝ (Fin d)) (hpts : ∀ j, pts_b j ∈ Γu)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    NeuralNetwork.dirichletBoundaryLoss P pts_b (admissibleDisp P D F) = 0 := by
  rw [NeuralNetwork.dirichletBoundaryLoss_eq]
  have hsum : ∑ j : ι_b, ‖admissibleDisp P D F (pts_b j) - P (pts_b j)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [admissibleDisp_eq_of_mem_essentialBdy hD (hpts j), sub_self, norm_zero, sq, mul_zero]
  rw [hsum, zero_div]

/-- Continuity of `admissibleDisp P D F` when `P`, `D`, and `F` are continuous. -/
theorem continuous_admissibleDisp {P D F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hP : Continuous P) (hD : Continuous D) (hF : Continuous F) :
    Continuous (admissibleDisp P D F) :=
  hP.add ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp hD)).mul
      ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp hF))))

/-- Fréchet derivative product rule for `scalarAdmissibleDisp P φ F`. -/
theorem hasFDerivAt_scalarAdmissibleDisp {P F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {P' F' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {φ' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hP : HasFDerivAt P P' x) (hφ : HasFDerivAt φ φ' x) (hF : HasFDerivAt F F' x) :
    HasFDerivAt (scalarAdmissibleDisp P φ F) (P' + φ x • F' + φ'.smulRight (F x)) x := by
  have hall := hP.add (hφ.smul hF)
  exact (hall.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_fderiv
    (by ext v; simp [add_assoc])

/-! ### 5. Concrete Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

private def affineFinTwo (a₀ b₀ c₀ a₁ b₁ c₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[a₀ * x 0 + b₀ * x 1 + c₀, a₁ * x 0 + b₁ * x 1 + c₁]

private def affineMatFinTwo (a₀ b₀ a₁ b₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a₀, b₀; a₁, b₁]

private lemma affineFinTwo_eq_toEuclideanLin (a₀ b₀ c₀ a₁ b₁ c₁ : ℝ) :
    affineFinTwo a₀ b₀ c₀ a₁ b₁ c₁ =
      fun x ↦ (affineMatFinTwo a₀ b₀ a₁ b₁).toEuclideanLin x + !₂[c₀, c₁] := by
  ext x i; fin_cases i <;>
    simp [affineFinTwo, affineMatFinTwo, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]

private lemma differentiableAt_affineFinTwo (a₀ b₀ c₀ a₁ b₁ c₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : DifferentiableAt ℝ (affineFinTwo a₀ b₀ c₀ a₁ b₁ c₁) x := by
  rw [affineFinTwo_eq_toEuclideanLin]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (affineMatFinTwo a₀ b₀ a₁ b₁)).differentiableAt.add
    (differentiableAt_const _)

private lemma continuous_affineFinTwo (a₀ b₀ c₀ a₁ b₁ c₁ : ℝ) :
    Continuous (affineFinTwo a₀ b₀ c₀ a₁ b₁ c₁) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (differentiableAt_affineFinTwo a₀ b₀ c₀ a₁ b₁ c₁ x).continuousAt

private lemma dispStrainField_affineFinTwo (a₀ b₀ c₀ a₁ b₁ c₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    dispStrainField (affineFinTwo a₀ b₀ c₀ a₁ b₁ c₁) x =
      Matrix.infinitesimalStrain (affineMatFinTwo a₀ b₀ a₁ b₁) := by
  rw [affineFinTwo_eq_toEuclideanLin, dispStrainField_def, dispGradMatrix_def,
    Matrix.deformationMatrix_affine]

private lemma affineFinTwo_sub (a₀ b₀ c₀ a₁ b₁ c₁ a₀' b₀' c₀' a₁' b₁' c₁' : ℝ) :
    (fun x ↦ affineFinTwo a₀ b₀ c₀ a₁ b₁ c₁ x - affineFinTwo a₀' b₀' c₀' a₁' b₁' c₁' x) =
      affineFinTwo (a₀ - a₀') (b₀ - b₀') (c₀ - c₀') (a₁ - a₁') (b₁ - b₁') (c₁ - c₁') := by
  ext x i; fin_cases i <;> simp [affineFinTwo] <;> ring

private lemma measurePreserving_euclidFinTwoToProd :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma measurableSet_rectFinTwo (L H : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc 0 L ∧ x 1 ∈ Icc 0 H} :=
  measurePreserving_euclidFinTwoToProd.measurable (measurableSet_Icc.prod measurableSet_Icc)

private lemma volume_rectFinTwo {L H : ℝ} (hL : 0 < L) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) {x | x 0 ∈ Icc 0 L ∧ x 1 ∈ Icc 0 H} =
      ENNReal.ofReal (L * H) := by
  have hpre : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) ⁻¹' (Icc 0 L ×ˢ Icc 0 H) =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc 0 L ∧ x 1 ∈ Icc 0 H} := rfl
  rw [← hpre,
    measurePreserving_euclidFinTwoToProd.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    sub_zero, sub_zero, ← ENNReal.ofReal_mul hL.le]

private lemma integrableOn_const_rectFinTwo {L H : ℝ} (hL : 0 < L) (c : ℝ) :
    IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c)
      {x | x 0 ∈ Icc 0 L ∧ x 1 ∈ Icc 0 H} volume :=
  integrableOn_const (hs := by rw [volume_rectFinTwo hL]; exact ENNReal.ofReal_ne_top)

private lemma setIntegral_const_rectFinTwo {L H : ℝ} (hL : 0 < L) (hH : 0 < H) (c : ℝ) :
    (∫ _ in {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc 0 L ∧ x 1 ∈ Icc 0 H}, c ∂volume) =
      L * H * c := by
  rw [setIntegral_const, Measure.real, volume_rectFinTwo hL,
    ENNReal.toReal_ofReal (mul_nonneg hL.le hH.le), smul_eq_mul]

private lemma continuous_rightEdgeEmb (L : ℝ) :
    Continuous (fun y : ℝ ↦ (!₂[L, y] : EuclideanSpace ℝ (Fin 2))) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)

private lemma restrict_rightEdge_pushforward (L H : ℝ) :
    (Measure.map (fun y : ℝ ↦ (!₂[L, y] : EuclideanSpace ℝ (Fin 2)))
        (volume.restrict (Icc 0 H))).restrict
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = L ∧ x 1 ∈ Icc 0 H} =
    Measure.map (fun y : ℝ ↦ (!₂[L, y] : EuclideanSpace ℝ (Fin 2)))
      (volume.restrict (Icc 0 H)) := by
  have hΓ : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 0 = L ∧ x 1 ∈ Icc 0 H} :=
    measurePreserving_euclidFinTwoToProd.measurable
      ((measurableSet_singleton L).prod measurableSet_Icc)
  rw [Measure.restrict_map (continuous_rightEdgeEmb L).measurable hΓ,
    show (fun y : ℝ ↦ (!₂[L, y] : EuclideanSpace ℝ (Fin 2))) ⁻¹'
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = L ∧ x 1 ∈ Icc 0 H} = Icc 0 H by ext y; simp,
    Measure.restrict_restrict measurableSet_Icc, inter_self]

private lemma integrableOn_rightEdge_pushforward (L H T : ℝ)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hv : Continuous v) :
    IntegrableOn (fun x ↦ ⟪(!₂[T, 0] : EuclideanSpace ℝ (Fin 2)), v x⟫_ℝ)
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = L ∧ x 1 ∈ Icc 0 H}
      (Measure.map (fun y : ℝ ↦ !₂[L, y]) (volume.restrict (Icc 0 H))) := by
  rw [IntegrableOn, restrict_rightEdge_pushforward]
  have hg : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ⟪(!₂[T, 0] : EuclideanSpace ℝ (Fin 2)), v x⟫_ℝ) := continuous_const.inner hv
  exact (integrable_map_measure hg.aestronglyMeasurable
    (continuous_rightEdgeEmb L).measurable.aemeasurable).mpr
    (hg.comp (continuous_rightEdgeEmb L)).integrableOn_Icc

private lemma externalWork_rightEdge_pushforward (L H T : ℝ)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hv : Continuous v) :
    externalWork (Measure.map (fun y : ℝ ↦ !₂[L, y]) (volume.restrict (Icc 0 H)))
      (fun _ ↦ !₂[T, 0]) {x : EuclideanSpace ℝ (Fin 2) | x 0 = L ∧ x 1 ∈ Icc 0 H} v =
    ∫ y in Icc 0 H, T * (v !₂[L, y] 0) ∂volume := by
  rw [externalWork_def, restrict_rightEdge_pushforward]
  have hg : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ⟪(!₂[T, 0] : EuclideanSpace ℝ (Fin 2)), v x⟫_ℝ) := continuous_const.inner hv
  rw [integral_map (continuous_rightEdgeEmb L).measurable.aemeasurable hg.aestronglyMeasurable]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma planeStressTensor_uniaxialDisp {m : IsotropicModuli}
    (hm : m.IsPlaneStressAdmissible) (T : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planeStressTensor m
      (dispStrainField
        (affineFinTwo (T / m.youngModulus) 0 0 0 (-(m.poissonRatio * T / m.youngModulus)) 0) x) =
      Matrix.diagonal ![T, (0 : ℝ)] := by
  rcases hm with ⟨hE, hν1, hν2⟩
  have hE0 : m.youngModulus ≠ 0 := hE.ne'
  have h1p : 1 + m.poissonRatio ≠ 0 := by linarith
  have h1m : 1 - m.poissonRatio ≠ 0 := by linarith
  have h1sq : 1 - m.poissonRatio ^ 2 ≠ 0 := by nlinarith
  rw [dispStrainField_affineFinTwo, planeStressTensor_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [lameStressTensor_apply, Matrix.infinitesimalStrain_apply, affineMatFinTwo,
      IsotropicModuli.planeStressLambda_def, IsotropicModuli.shearModulus_def,
      Matrix.trace, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
      Matrix.diagonal_apply] <;>
    norm_num <;> field_simp [hE0, h1p, h1m, h1sq] <;> ring

/-- Concrete intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`:
for `Γu = {x | x 0 = 0}` with boundary function `P = 0`, distance vector `D(x) = (x₀, x₀)`,
and trial output `F = (1/2, 0)`, the admissible affine displacement `u(x) = admissibleDisp P D F x`
satisfies exact Dirichlet boundary conditions on `Γu`, has constant symmetric strain
`diag(1/2, 0)`, strictly positive Lamé strain energy density (`λ = 1, μ = 1/2`), planar von Mises
stress `√3 / 2`, and achieves a global minimum (`IsMinOn`) of `potentialEnergyLoss` over the
two-parameter family of admissible uniaxial-shear fields `admissibleDisp P D (fun _ ↦ (a, b))`
under point-mass interior and traction measures at `x₁ = (1, 0)`. -/
theorem uniaxialBarWitness_finTwo :
    let Γu : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0}
    let P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let D : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x 0, x 0]
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := admissibleDisp P D F
    let ε₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 / 2 : ℝ), 0]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac x₁
    let ν : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac x₁
    let pBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ x₁
    let admSet : Set (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
      {w | ∃ a b : ℝ, w = admissibleDisp P D (fun _ ↦ WithLp.toLp 2 ![a, b])}
    (∀ x ∈ Γu, u x = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), dispStrainField u x = ε₀) ∧
      0 < lameStrainEnergyDensity (1 : ℝ) (1 / 2 : ℝ) ε₀ ∧
      planarVonMisesStress (lameStressTensor (1 : ℝ) (1 / 2 : ℝ) ε₀) = Real.sqrt 3 / 2 ∧
      IsMinOn (potentialEnergyLoss μ ν (fun _ ↦ 1) (fun _ ↦ 1 / 2) pBar Set.univ {x₁})
        admSet u := by
  dsimp only
  let P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let D : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![x 0, x 0]
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
  let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := admissibleDisp P D F
  let ε₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 / 2 : ℝ), 0]
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac x₁
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac x₁
  have hD : ∀ x ∈ ({x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} : Set _), D x = 0 :=
    fun x hx ↦ by ext i; fin_cases i <;> exact hx
  have hadm_aff : ∀ a b : ℝ,
      admissibleDisp P D (fun _ ↦ WithLp.toLp 2 ![a, b]) = affineFinTwo a 0 0 b 0 0 := fun a b ↦ by
    ext x i; fin_cases i <;> simp [admissibleDisp_def, P, D, affineFinTwo] <;> ring
  have hu_aff : u = affineFinTwo (1 / 2) 0 0 0 0 0 := hadm_aff (1 / 2) 0
  have hstrain : ∀ x : EuclideanSpace ℝ (Fin 2), dispStrainField u x = ε₀ := fun x ↦ by
    rw [hu_aff, dispStrainField_affineFinTwo]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.infinitesimalStrain_apply, affineMatFinTwo, ε₀]; norm_num
  refine ⟨fun x hx ↦ admissibleDisp_eq_zero_of_mem_essentialBdy hD hx, hstrain, ?_, ?_, ?_⟩
  · refine lameStrainEnergyDensity_pos_of_ne_zero (by norm_num) (by norm_num) fun h0 ↦ ?_
    have h00 := congrFun (congrFun h0 0) 0; simp at h00
  · rw [planarVonMisesStress_def]
    have h00 : lameStressTensor 1 (1 / 2) ε₀ 0 0 = 1 := by
      simp [lameStressTensor_apply, ε₀]; norm_num
    have h11 : lameStressTensor 1 (1 / 2) ε₀ 1 1 = 1 / 2 := by simp [lameStressTensor_apply, ε₀]
    have h01 : lameStressTensor 1 (1 / 2) ε₀ 0 1 = 0 := by simp [lameStressTensor_apply, ε₀]
    have h10 : lameStressTensor 1 (1 / 2) ε₀ 1 0 = 0 := by simp [lameStressTensor_apply, ε₀]
    rw [h00, h11, h01, h10,
      show (1 : ℝ) ^ 2 - 1 * (1 / 2) + (1 / 2) ^ 2 + 3 * ((0 + 0) / 2) ^ 2 = 3 / 4 by norm_num,
      Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · refine isMinOn_potentialEnergyLoss_of_virtualWork (d := 2) (μ := μ) (ν := ν) (u := u)
      ⟨1 / 2, 0, rfl⟩ MeasurableSet.univ.nullMeasurableSet
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      (by rintro w ⟨a, b,
        rfl⟩ x _; rw [hadm_aff a b]; exact differentiableAt_affineFinTwo a 0 0 b 0 0 x)
      (by simp only [IntegrableOn, Measure.restrict_univ, μ]; exact integrable_dirac (by norm_num))
      (fun _ _ ↦ by
        simp only [IntegrableOn, Measure.restrict_univ, μ]; exact integrable_dirac (by norm_num))
      (fun _ _ ↦ by
        simp only [IntegrableOn, Measure.restrict_univ, μ]; exact integrable_dirac (by norm_num))
      (fun _ _ ↦ by
        simp only [IntegrableOn, ν, Measure.restrict_singleton]
        exact (integrable_dirac (by norm_num)).smul_measure (by dsimp only [x₁]; simp))
      ?_
    rintro w ⟨a, b, rfl⟩
    have hw_diff : DifferentiableAt ℝ (admissibleDisp P D (fun _ ↦ WithLp.toLp 2 ![a, b])) x₁ := by
      rw [hadm_aff a b]; exact differentiableAt_affineFinTwo a 0 0 b 0 0 x₁
    have hu_diff : DifferentiableAt ℝ u x₁ := by
      rw [hu_aff]; exact differentiableAt_affineFinTwo (1 / 2) 0 0 0 0 0 x₁
    have hu_x1 : dispStrainField u x₁ = ε₀ := hstrain x₁
    have hsub_aff : (fun y ↦ admissibleDisp P D (fun _ ↦ WithLp.toLp 2 ![a, b]) y - u y) =
        affineFinTwo (a - 1 / 2) 0 0 b 0 0 := by
      rw [hadm_aff a b, hu_aff, affineFinTwo_sub]; ring_nf
    have hdiff_const : ∀ y : EuclideanSpace ℝ (Fin 2),
        dispStrainField (fun z ↦ admissibleDisp P D (fun _ ↦ WithLp.toLp 2 ![a, b]) z - u z) y =
        dispStrainField (fun z ↦ admissibleDisp P D (fun _ ↦ WithLp.toLp 2 ![a, b]) z - u z) x₁ :=
      fun _ ↦ by rw [hsub_aff, dispStrainField_affineFinTwo, dispStrainField_affineFinTwo]
    have hu_const : ∀ y : EuclideanSpace ℝ (Fin 2), dispStrainField u y = dispStrainField u x₁ :=
      fun y ↦ by rw [hstrain y, hu_x1]
    rw [setIntegral_univ, integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      rw [hu_const y, hdiff_const y])]
    rw [externalWork_def, show ν = Measure.dirac x₁ from rfl, Measure.restrict_singleton,
      Measure.dirac_apply, Set.indicator_of_mem (Set.mem_singleton x₁), Pi.one_apply, one_smul,
      show μ = Measure.dirac x₁ from rfl, integral_dirac, integral_dirac,
      dispStrainField_sub hw_diff hu_diff, hu_x1, hadm_aff a b, dispStrainField_affineFinTwo]
    simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.infinitesimalStrain_apply,
      lameStressTensor_apply, ε₀, affineMatFinTwo, Matrix.of_apply, Matrix.diagonal_apply,
      Matrix.diag_apply, Matrix.one_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      star_trivial, PiLp.sub_apply, affineFinTwo, u, admissibleDisp_def, P, D, F,
      Matrix.trace, hadamardEuclid_def]
    simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, mul_one,
      mul_zero, add_zero, sub_self, one_ne_zero, ↓reduceIte, zero_ne_one]
    ring

/-- Concrete 2D Lebesgue-measure variational minimum witness on the rectangle `[0, L] × [0, H]`
(`0 < L`, `0 < H`) for a plane-stress admissible material `m : IsotropicModuli` under uniform
right-edge tensile traction `pBar = !₂[T, 0]` integrated against the 1D boundary pushforward
measure `Measure.map (fun y : ℝ ↦ !₂[L, y]) (volume.restrict (Icc 0 H))`:
the exact plane-stress uniaxial equilibrium displacement
`u*(x, y) = !₂[(T / m.youngModulus) * x, -(m.poissonRatio * T / m.youngModulus) * y]`
vanishes in its axial component on the clamped left edge `{0} × [0, H]`, produces uniform uniaxial
plane stress `diag(T, 0)`, satisfies the weak virtual-work variational equation against all affine
admissible variations `w - u*`, and globally minimizes `potentialEnergyLoss` (`IsMinOn`) over all
affine admissible fields vanishing on `x 0 = 0`. -/
theorem uniaxialRectangleLebesgueWitness_finTwo
    (m : IsotropicModuli) (hm : m.IsPlaneStressAdmissible)
    {L H : ℝ} (hL : 0 < L) (hH : 0 < H) (T : ℝ) :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Icc 0 L ∧ x 1 ∈ Icc 0 H}
    let Γu : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0 ∧ x 1 ∈ Icc 0 H}
    let Γσ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = L ∧ x 1 ∈ Icc 0 H}
    let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
      Measure.map (fun y : ℝ ↦ !₂[L, y]) (volume.restrict (Icc 0 H))
    let pBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[T, 0]
    let uStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ !₂[(T / m.youngModulus) * x 0, -(m.poissonRatio * T / m.youngModulus) * x 1]
    let admSet : Set (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
      {w | (∃ a₀ b₀ c₀ a₁ b₁ c₁ : ℝ,
              w = fun x ↦ !₂[a₀ * x 0 + b₀ * x 1 + c₀, a₁ * x 0 + b₁ * x 1 + c₁]) ∧
            ∀ x, x 0 = 0 → w x 0 = 0}
    (∀ x ∈ Γu, uStar x 0 = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        planeStressTensor m (dispStrainField uStar x) = Matrix.diagonal ![T, (0 : ℝ)]) ∧
      (∀ w ∈ admSet,
        (∫ x in Ω, ∑ i : Fin 2, ∑ j : Fin 2,
          lameStressTensor m.planeStressLambda m.shearModulus (dispStrainField uStar x) i j *
            dispStrainField (fun y ↦ w y - uStar y) x i j ∂volume) =
          externalWork ν pBar Γσ (fun x ↦ w x - uStar x)) ∧
      IsMinOn
        (potentialEnergyLoss volume ν (fun _ ↦ m.planeStressLambda) (fun _ ↦ m.shearModulus)
          pBar Ω Γσ)
        admSet uStar := by
  dsimp only
  let uStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ !₂[(T / m.youngModulus) * x 0, -(m.poissonRatio * T / m.youngModulus) * x 1]
  have hu_aff : uStar =
      affineFinTwo (T / m.youngModulus) 0 0 0 (-(m.poissonRatio * T / m.youngModulus)) 0 := by
    ext x i; fin_cases i <;> simp [uStar, affineFinTwo]
  have hu_mem : uStar ∈
      {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) |
        (∃ a₀ b₀ c₀ a₁ b₁ c₁ : ℝ,
          w = fun x ↦ !₂[a₀ * x 0 + b₀ * x 1 + c₀, a₁ * x 0 + b₁ * x 1 + c₁]) ∧
        ∀ x, x 0 = 0 → w x 0 = 0} :=
    ⟨⟨T / m.youngModulus, 0, 0, 0, -(m.poissonRatio * T / m.youngModulus), 0,
      by ext x i; fin_cases i <;> simp [uStar]⟩, fun x hx ↦ by simp [uStar, hx]⟩
  have hadm_rep : ∀ w ∈
      {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) |
        (∃ a₀ b₀ c₀ a₁ b₁ c₁ : ℝ,
          w = fun x ↦ !₂[a₀ * x 0 + b₀ * x 1 + c₀, a₁ * x 0 + b₁ * x 1 + c₁]) ∧
        ∀ x, x 0 = 0 → w x 0 = 0},
      ∃ a₀ a₁ b₁ c₁ : ℝ, w = affineFinTwo a₀ 0 0 a₁ b₁ c₁ := by
    rintro w ⟨⟨a₀, b₀, c₀, a₁, b₁, c₁, rfl⟩, hclamp⟩
    have hc₀ : c₀ = 0 := by simpa using hclamp !₂[0, 0] (by simp)
    have hb₀ : b₀ = 0 := by simpa [hc₀] using hclamp !₂[0, 1] (by simp)
    exact ⟨a₀, a₁, b₁, c₁, by ext x i; fin_cases i <;> simp [affineFinTwo, hb₀, hc₀]⟩
  have hstress : ∀ x : EuclideanSpace ℝ (Fin 2),
      planeStressTensor m (dispStrainField uStar x) = Matrix.diagonal ![T, (0 : ℝ)] := fun x ↦ by
    rw [hu_aff]; exact planeStressTensor_uniaxialDisp hm T x
  have hpoint : ∀ (a₀ a₁ b₁ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      (∑ i : Fin 2, ∑ j : Fin 2,
        lameStressTensor m.planeStressLambda m.shearModulus (dispStrainField uStar x) i j *
          dispStrainField (fun y ↦ affineFinTwo a₀ 0 0 a₁ b₁ c₁ y - uStar y) x i j) =
      T * (a₀ - T / m.youngModulus) := fun a₀ a₁ b₁ c₁ x ↦ by
    have hst := hstress x; rw [planeStressTensor_def] at hst
    rw [hst, hu_aff, affineFinTwo_sub, dispStrainField_affineFinTwo]
    simp only [Fin.sum_univ_two, Matrix.infinitesimalStrain_apply, affineMatFinTwo,
      Matrix.of_apply, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_ne_zero, ↓reduceIte, zero_ne_one]
    ring
  have hvw : ∀ w ∈
      {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) |
        (∃ a₀ b₀ c₀ a₁ b₁ c₁ : ℝ,
          w = fun x ↦ !₂[a₀ * x 0 + b₀ * x 1 + c₀, a₁ * x 0 + b₁ * x 1 + c₁]) ∧
        ∀ x, x 0 = 0 → w x 0 = 0},
      (∫ x in {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc 0 L ∧ x 1 ∈ Icc 0 H},
        ∑ i : Fin 2, ∑ j : Fin 2,
          lameStressTensor m.planeStressLambda m.shearModulus (dispStrainField uStar x) i j *
            dispStrainField (fun y ↦ w y - uStar y) x i j ∂volume) =
        externalWork (Measure.map (fun y : ℝ ↦ !₂[L, y]) (volume.restrict (Icc 0 H)))
          (fun _ ↦ !₂[T, 0]) {x | x 0 = L ∧ x 1 ∈ Icc 0 H} (fun x ↦ w x - uStar x) := by
    intro w hw
    obtain ⟨a₀, a₁, b₁, c₁, rfl⟩ := hadm_rep w hw
    have hu_cont : Continuous uStar := by rw [hu_aff]; exact continuous_affineFinTwo _ _ _ _ _ _
    have hsub_cont : Continuous (fun y ↦ affineFinTwo a₀ 0 0 a₁ b₁ c₁ y - uStar y) :=
      (continuous_affineFinTwo a₀ 0 0 a₁ b₁ c₁).sub hu_cont
    simp_rw [hpoint a₀ a₁ b₁ c₁]
    rw [setIntegral_const_rectFinTwo hL hH,
      externalWork_rightEdge_pushforward L H T hsub_cont]
    have hy_const : ∀ y : ℝ,
        T * (affineFinTwo a₀ 0 0 a₁ b₁ c₁ !₂[L, y] - uStar !₂[L, y]) 0 =
          T * ((a₀ - T / m.youngModulus) * L) := fun y ↦ by
      change T * ((a₀ * L + 0 * y + 0) - (T / m.youngModulus) * L) =
        T * ((a₀ - T / m.youngModulus) * L)
      ring
    simp_rw [hy_const]
    rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hH.le, smul_eq_mul]
    ring
  refine ⟨fun x hx ↦ by simp [hx.1], hstress, hvw, ?_⟩
  refine isMinOn_potentialEnergyLoss_of_virtualWork (d := 2) (μ := volume)
    (ν := Measure.map (fun y : ℝ ↦ !₂[L, y]) (volume.restrict (Icc 0 H))) (u := uStar)
    hu_mem (measurableSet_rectFinTwo L H).nullMeasurableSet
    (fun _ _ ↦ (IsotropicModuli.shearModulus_pos_of_planeStress hm).le)
    (fun _ _ ↦ (IsotropicModuli.two_mul_planeStressLambda_add_two_mul_shearModulus_pos hm).le)
    (fun v hv x _ ↦ by
      obtain ⟨a₀, a₁, b₁, c₁, rfl⟩ := hadm_rep v hv
      exact differentiableAt_affineFinTwo a₀ 0 0 a₁ b₁ c₁ x)
    (by simp_rw [hu_aff, dispStrainField_affineFinTwo]; exact integrableOn_const_rectFinTwo hL _)
    (fun w hw ↦ by
      obtain ⟨a₀, a₁, b₁, c₁, rfl⟩ := hadm_rep w hw
      simp_rw [hu_aff, affineFinTwo_sub, dispStrainField_affineFinTwo]
      exact integrableOn_const_rectFinTwo hL _)
    (fun w hw ↦ by
      obtain ⟨a₀, a₁, b₁, c₁, rfl⟩ := hadm_rep w hw
      simp_rw [hpoint a₀ a₁ b₁ c₁]; exact integrableOn_const_rectFinTwo hL _)
    (fun v hv ↦ by
      obtain ⟨a₀, a₁, b₁, c₁, rfl⟩ := hadm_rep v hv
      exact integrableOn_rightEdge_pushforward L H T (continuous_affineFinTwo a₀ 0 0 a₁ b₁ c₁))
    hvw

end AdmissibleDisplacements

end Papers.arxiv_2508_16999

