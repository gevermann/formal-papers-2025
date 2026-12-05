module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isidora Rapajić, Srboljub Simić, Endre
   Süli, "Modelling Capillary Rise with a Slip Boundary Condition: Well-posedness and Long-time
   Dynamics of Solutions to Washburn's Equation", arXiv:2502.14312,
   https://arxiv.org/abs/2502.14312, DOI: https://doi.org/10.1016/j.physd.2025. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Capillary Rise with Slip: Cylindrical Geometry and Local Balance Laws

This module formalizes the 3D Euclidean cylindrical coordinate framework and local continuum
mass and momentum balance reductions for pipe flow in a circular capillary tube of constant radius
`R`, following Rapajić, Simić, and Süli (`arXiv:2502.14312`, Section 2 and Appendices A–B.1).

1. **Euclidean 3D carriers, cylindrical frame, and pipe geometry**: Cartesian basis vectors
   `cartEx`, `cartEy`, `cylAxialVec`, rotating cylindrical basis vectors `cylRadialVec`,
   `cylAzimuthVec`, cylindrical-to-Cartesian map `cylToCart`, right-handed 3D cross product
   `vecCross`, cylindrical orthonormal basis `cylOrthonormalBasis`, and the 3D pipe domain
   `pipeDomain` with its boundary pieces `pipeBottomDomain`, `pipeWallDomain`, `pipeTopDomain`.
2. **Local balance laws in cylindrical coordinates**: 3D divergence `spatialDiv3D`, 3D curl
   `spatialCurl3D`, cylindrical divergence `cylDiv`, convective derivative `cylConvective`,
   Laplacian `cylLaplacian`, local mass/momentum balance predicates (`IsCylindricalMassBalance`,
   `IsCylindricalMomentumBalance`), proof that an axially parallel flow satisfies `∂_z v_z = 0`
   and `∂_r p = ∂_φ p = 0`, and curl evaluation for axisymmetric axial velocity fields.

## Main declarations

- `CapillaryRiseWithSlip.cartEx`, `CapillaryRiseWithSlip.cartEy`,
  `CapillaryRiseWithSlip.cylAxialVec`, `CapillaryRiseWithSlip.cylRadialVec`,
  `CapillaryRiseWithSlip.cylAzimuthVec`, `CapillaryRiseWithSlip.cylToCart`,
  `CapillaryRiseWithSlip.vecCross`, `CapillaryRiseWithSlip.cylOrthonormalBasis`.
- `CapillaryRiseWithSlip.pipeDomain`, `CapillaryRiseWithSlip.pipeBottomDomain`,
  `CapillaryRiseWithSlip.pipeWallDomain`, `CapillaryRiseWithSlip.pipeTopDomain`.
- `CapillaryRiseWithSlip.cylVectorField`, `CapillaryRiseWithSlip.cylDiv`,
  `CapillaryRiseWithSlip.spatialDiv3D`, `CapillaryRiseWithSlip.spatialCurl3D`,
  `CapillaryRiseWithSlip.IsCylindricalMassBalance`,
  `CapillaryRiseWithSlip.IsCylindricalMomentumBalance`,
  `CapillaryRiseWithSlip.cylDiv_eq_spatialDiv3D`,
  `CapillaryRiseWithSlip.cylDiv_of_axiallyParallel`,
  `CapillaryRiseWithSlip.spatialDiv3D_axiallyParallel_eq_zero_iff`,
  `CapillaryRiseWithSlip.vz_indep_z_phi_of_partialZ_partialPhi_zero`,
  `CapillaryRiseWithSlip.pressure_partial_eq_zero_of_cylMomentum`,
  `CapillaryRiseWithSlip.cylMomentum_reduced_of_axiallyParallel`,
  `CapillaryRiseWithSlip.pressure_depends_only_on_z`,
  `CapillaryRiseWithSlip.fderiv_axiallyParallel_cylRadialVec`,
  `CapillaryRiseWithSlip.fderiv_axiallyParallel_cylAzimuthVec`,
  `CapillaryRiseWithSlip.fderiv_axiallyParallel_cylAxialVec`,
  `CapillaryRiseWithSlip.spatialCurl3D_axiallyParallel`.

## Source correspondence

- `CapillaryRiseWithSlip.tex` (`arXiv:2502.14312`):
  - Section 2:
    - `\label{eq::MassBL}`: `spatialDiv3D`, `spatialDiv3D_axiallyParallel_eq_zero_iff`.
    - `\label{eq::MomentumBL}`,
      `\label{eq::VelocityField-Local}`: `cylDiv_of_axiallyParallel`,
      `vz_indep_z_phi_of_partialZ_partialPhi_zero`.
    - `\label{eq::PressureField}`: `pressure_partial_eq_zero_of_cylMomentum`,
      `pressure_depends_only_on_z`.
  - Appendix A:
    - `\label{eq::MassBalanceCylindrical}`: `cylDiv`, `IsCylindricalMassBalance`,
      `cylDiv_eq_spatialDiv3D`.
    - `\label{eq::MomentumBalanceCylindrical}`: `IsCylindricalMomentumBalance`,
      `cylMomentum_reduced_of_axiallyParallel`.
  - Appendix B.1: `pipeDomain`, `pipeBottomDomain`, `pipeWallDomain`, `pipeTopDomain`.

## Formalization Notes

None.
-/

@[expose] public section

namespace CapillaryRiseWithSlip

open Set
open scoped RealInnerProductSpace

/-! ### 1. Euclidean 3D Carriers, Cylindrical Frame, and Pipe Geometry -/

section CylindricalGeometry

/-- First standard Cartesian unit vector `e_x = (1, 0, 0)` in `EuclideanSpace ℝ (Fin 3)`. -/
def cartEx : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]

/-- Second standard Cartesian unit vector `e_y = (0, 1, 0)` in `EuclideanSpace ℝ (Fin 3)`. -/
def cartEy : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0]

/-- Axial unit vector `e_z = (0, 0, 1)` along the pipe axis in `EuclideanSpace ℝ (Fin 3)`. -/
def cylAxialVec : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 1]

/-- Definitional expansion of `cartEx`. -/
theorem cartEx_def : cartEx = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0] := rfl

/-- Definitional expansion of `cartEy`. -/
theorem cartEy_def : cartEy = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0] := rfl

/-- Definitional expansion of `cylAxialVec`. -/
theorem cylAxialVec_def : cylAxialVec = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 1] := rfl

@[simp, grind =] theorem cartEx_apply_zero : cartEx 0 = 1 := rfl
@[simp, grind =] theorem cartEx_apply_one : cartEx 1 = 0 := rfl
@[simp, grind =] theorem cartEx_apply_two : cartEx 2 = 0 := rfl

@[simp, grind =] theorem cartEy_apply_zero : cartEy 0 = 0 := rfl
@[simp, grind =] theorem cartEy_apply_one : cartEy 1 = 1 := rfl
@[simp, grind =] theorem cartEy_apply_two : cartEy 2 = 0 := rfl

@[simp, grind =] theorem cylAxialVec_apply_zero : cylAxialVec 0 = 0 := rfl
@[simp, grind =] theorem cylAxialVec_apply_one : cylAxialVec 1 = 0 := rfl
@[simp, grind =] theorem cylAxialVec_apply_two : cylAxialVec 2 = 1 := rfl

/-- The axial unit vector `cylAxialVec` is nonzero. -/
theorem cylAxialVec_ne_zero : cylAxialVec ≠ 0 := by
  intro h
  have h2 : cylAxialVec 2 = (0 : EuclideanSpace ℝ (Fin 3)) 2 := congrArg (fun x ↦ x 2) h
  simp at h2

/-- Scalar multiples of `cylAxialVec` are injective in the scalar factor. -/
theorem cylAxialVec_smul_inj {a b : ℝ} (h : a • cylAxialVec = b • cylAxialVec) : a = b := by
  have h2 : (a • cylAxialVec) 2 = (b • cylAxialVec) 2 := congrArg (fun x ↦ x 2) h
  simpa using h2

/-- Cylindrical radial unit vector `e_r(φ) = (cos φ, sin φ, 0)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cylRadialVec (φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Real.cos φ, Real.sin φ, 0]

/-- Cylindrical azimuthal unit vector `e_φ(φ) = (-sin φ, cos φ, 0)` in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cylAzimuthVec (φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-Real.sin φ, Real.cos φ, 0]

/-- Definitional expansion of `cylRadialVec`. -/
theorem cylRadialVec_def (φ : ℝ) :
    cylRadialVec φ = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Real.cos φ, Real.sin φ, 0] := rfl

/-- Definitional expansion of `cylAzimuthVec`. -/
theorem cylAzimuthVec_def (φ : ℝ) :
    cylAzimuthVec φ = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-Real.sin φ, Real.cos φ, 0] := rfl

@[simp, grind =] theorem cylRadialVec_apply_zero (φ : ℝ) : cylRadialVec φ 0 = Real.cos φ := rfl
@[simp, grind =] theorem cylRadialVec_apply_one (φ : ℝ) : cylRadialVec φ 1 = Real.sin φ := rfl
@[simp, grind =] theorem cylRadialVec_apply_two (φ : ℝ) : cylRadialVec φ 2 = 0 := rfl

@[simp, grind =] theorem cylAzimuthVec_apply_zero (φ : ℝ) : cylAzimuthVec φ 0 = -Real.sin φ := rfl
@[simp, grind =] theorem cylAzimuthVec_apply_one (φ : ℝ) : cylAzimuthVec φ 1 = Real.cos φ := rfl
@[simp, grind =] theorem cylAzimuthVec_apply_two (φ : ℝ) : cylAzimuthVec φ 2 = 0 := rfl

/-- Decomposition of `cylRadialVec φ` in the Cartesian basis `cartEx`, `cartEy`. -/
theorem cylRadialVec_eq (φ : ℝ) :
    cylRadialVec φ = Real.cos φ • cartEx + Real.sin φ • cartEy := by
  ext i
  fin_cases i <;> simp

/-- Decomposition of `cylAzimuthVec φ` in the Cartesian basis `cartEx`, `cartEy`. -/
theorem cylAzimuthVec_eq (φ : ℝ) :
    cylAzimuthVec φ = (-Real.sin φ) • cartEx + Real.cos φ • cartEy := by
  ext i
  fin_cases i <;> simp

/-- Decomposition of `cartEx` in the rotating cylindrical frame `{e_r(φ), e_φ(φ)}`. -/
theorem cartEx_eq_cyl (φ : ℝ) :
    cartEx = Real.cos φ • cylRadialVec φ - Real.sin φ • cylAzimuthVec φ := by
  ext i
  fin_cases i
  · simp [← sq, Real.cos_sq_add_sin_sq]
  · simp [mul_comm]
  · simp

/-- Decomposition of `cartEy` in the rotating cylindrical frame `{e_r(φ), e_φ(φ)}`. -/
theorem cartEy_eq_cyl (φ : ℝ) :
    cartEy = Real.sin φ • cylRadialVec φ + Real.cos φ • cylAzimuthVec φ := by
  ext i
  fin_cases i
  · simp [mul_comm]
  · simp [← sq, Real.sin_sq_add_cos_sq]
  · simp

@[simp, grind =]
theorem cylRadialVec_zero : cylRadialVec 0 = cartEx := by
  ext i
  fin_cases i <;> simp

@[simp, grind =]
theorem cylAzimuthVec_zero : cylAzimuthVec 0 = cartEy := by
  ext i
  fin_cases i <;> simp

/-- `2π`-periodicity of `cylRadialVec`. -/
@[simp, grind =]
theorem cylRadialVec_add_two_pi (φ : ℝ) :
    cylRadialVec (φ + 2 * Real.pi) = cylRadialVec φ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `2π`-periodicity of `cylAzimuthVec`. -/
@[simp, grind =]
theorem cylAzimuthVec_add_two_pi (φ : ℝ) :
    cylAzimuthVec (φ + 2 * Real.pi) = cylAzimuthVec φ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma norm_eq_one_of_inner_self {v : EuclideanSpace ℝ (Fin 3)} (h : ⟪v, v⟫ = 1) :
    ‖v‖ = 1 := by
  have hsq : ‖v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, h]
  nlinarith [norm_nonneg v]

@[simp, grind =]
theorem norm_cartEx : ‖cartEx‖ = 1 := by
  refine norm_eq_one_of_inner_self ?_
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp

@[simp, grind =]
theorem norm_cartEy : ‖cartEy‖ = 1 := by
  refine norm_eq_one_of_inner_self ?_
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp

@[simp, grind =]
theorem norm_cylAxialVec : ‖cylAxialVec‖ = 1 := by
  refine norm_eq_one_of_inner_self ?_
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp

@[simp, grind =]
theorem norm_cylRadialVec (φ : ℝ) : ‖cylRadialVec φ‖ = 1 := by
  refine norm_eq_one_of_inner_self ?_
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [Real.cos_sq_add_sin_sq]

@[simp, grind =]
theorem norm_cylAzimuthVec (φ : ℝ) : ‖cylAzimuthVec φ‖ = 1 := by
  refine norm_eq_one_of_inner_self ?_
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [Real.sin_sq_add_cos_sq]

@[simp, grind =]
theorem inner_cylRadialVec_cylAzimuthVec (φ : ℝ) :
    ⟪cylRadialVec φ, cylAzimuthVec φ⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp; ring

@[simp, grind =]
theorem inner_cylAzimuthVec_cylRadialVec (φ : ℝ) :
    ⟪cylAzimuthVec φ, cylRadialVec φ⟫ = 0 := by
  rw [real_inner_comm, inner_cylRadialVec_cylAzimuthVec]

@[simp, grind =]
theorem inner_cylRadialVec_cylAxialVec (φ : ℝ) :
    ⟪cylRadialVec φ, cylAxialVec⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp

@[simp, grind =]
theorem inner_cylAxialVec_cylRadialVec (φ : ℝ) :
    ⟪cylAxialVec, cylRadialVec φ⟫ = 0 := by
  rw [real_inner_comm, inner_cylRadialVec_cylAxialVec]

@[simp, grind =]
theorem inner_cylAzimuthVec_cylAxialVec (φ : ℝ) :
    ⟪cylAzimuthVec φ, cylAxialVec⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp

@[simp, grind =]
theorem inner_cylAxialVec_cylAzimuthVec (φ : ℝ) :
    ⟪cylAxialVec, cylAzimuthVec φ⟫ = 0 := by
  rw [real_inner_comm, inner_cylAzimuthVec_cylAxialVec]

/-- Orthonormality of the cylindrical frame `![cylRadialVec φ, cylAzimuthVec φ, cylAxialVec]`. -/
theorem orthonormal_cylFrame (φ : ℝ) :
    Orthonormal ℝ ![cylRadialVec φ, cylAzimuthVec φ, cylAxialVec] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [norm_cylRadialVec, norm_cylAzimuthVec, norm_cylAxialVec]

/-- Cylindrical orthonormal basis `{e_r(φ), e_φ(φ), e_z}` of `EuclideanSpace ℝ (Fin 3)` at
azimuth angle `φ`. -/
noncomputable def cylOrthonormalBasis (φ : ℝ) :
    OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  OrthonormalBasis.mkOfOrthogonalEqBot (orthonormal_cylFrame φ) <| by
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_orthogonal] at hw
    have hr : ⟪cylRadialVec φ, w⟫ = 0 :=
      hw _ (Submodule.subset_span ⟨0, rfl⟩)
    have hφ : ⟪cylAzimuthVec φ, w⟫ = 0 :=
      hw _ (Submodule.subset_span ⟨1, rfl⟩)
    have hz : ⟪cylAxialVec, w⟫ = 0 :=
      hw _ (Submodule.subset_span ⟨2, rfl⟩)
    rw [PiLp.inner_apply, Fin.sum_univ_three] at hr hφ hz
    simp only [RCLike.inner_apply, conj_trivial, cylRadialVec_apply_zero, cylRadialVec_apply_one,
      cylRadialVec_apply_two, cylAzimuthVec_apply_zero, cylAzimuthVec_apply_one,
      cylAzimuthVec_apply_two, cylAxialVec_apply_zero, cylAxialVec_apply_one,
      cylAxialVec_apply_two, mul_zero, add_zero, zero_add] at hr hφ hz
    have hw0 : w 0 = 0 := by
      calc
        w 0 = w 0 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
        _ = (w 0 * Real.cos φ + w 1 * Real.sin φ) * Real.cos φ -
              (w 0 * (-Real.sin φ) + w 1 * Real.cos φ) * Real.sin φ := by ring
        _ = 0 := by rw [hr, hφ]; ring
    have hw1 : w 1 = 0 := by
      calc
        w 1 = w 1 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
        _ = (w 0 * Real.cos φ + w 1 * Real.sin φ) * Real.sin φ +
              (w 0 * (-Real.sin φ) + w 1 * Real.cos φ) * Real.cos φ := by ring
        _ = 0 := by rw [hr, hφ]; ring
    ext i
    fin_cases i
    · exact hw0
    · exact hw1
    · simpa using hz

@[simp, grind =]
theorem cylOrthonormalBasis_zero (φ : ℝ) : cylOrthonormalBasis φ 0 = cylRadialVec φ := by
  simp [cylOrthonormalBasis]

@[simp, grind =]
theorem cylOrthonormalBasis_one (φ : ℝ) : cylOrthonormalBasis φ 1 = cylAzimuthVec φ := by
  simp [cylOrthonormalBasis]

@[simp, grind =]
theorem cylOrthonormalBasis_two (φ : ℝ) : cylOrthonormalBasis φ 2 = cylAxialVec := by
  simp [cylOrthonormalBasis]

/-- Angular derivative `d/dφ (e_r(φ)) = e_φ(φ)`. -/
theorem hasDerivAt_cylRadialVec (φ : ℝ) : HasDerivAt cylRadialVec (cylAzimuthVec φ) φ := by
  have h : cylRadialVec = fun ψ ↦ Real.cos ψ • cartEx + Real.sin ψ • cartEy :=
    funext cylRadialVec_eq
  rw [h, cylAzimuthVec_eq]
  exact ((Real.hasDerivAt_cos φ).smul_const cartEx).add
    ((Real.hasDerivAt_sin φ).smul_const cartEy)

/-- Angular derivative `d/dφ (e_φ(φ)) = -e_r(φ)`. -/
theorem hasDerivAt_cylAzimuthVec (φ : ℝ) : HasDerivAt cylAzimuthVec (-cylRadialVec φ) φ := by
  have h : cylAzimuthVec = fun ψ ↦ (-Real.sin ψ) • cartEx + Real.cos ψ • cartEy :=
    funext cylAzimuthVec_eq
  rw [h, cylRadialVec_eq, neg_add, ← neg_smul, ← neg_smul]
  exact (((Real.hasDerivAt_sin φ).neg).smul_const cartEx).add
    ((Real.hasDerivAt_cos φ).smul_const cartEy)

/-- Continuity of `cylRadialVec`. -/
@[fun_prop]
theorem continuous_cylRadialVec : Continuous cylRadialVec :=
  continuous_iff_continuousAt.mpr fun φ ↦ (hasDerivAt_cylRadialVec φ).continuousAt

/-- Continuity of `cylAzimuthVec`. -/
@[fun_prop]
theorem continuous_cylAzimuthVec : Continuous cylAzimuthVec :=
  continuous_iff_continuousAt.mpr fun φ ↦ (hasDerivAt_cylAzimuthVec φ).continuousAt

/-- Right-handed 3D vector cross product `a × b` on `EuclideanSpace ℝ (Fin 3)`. -/
def vecCross (a b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Definitional expansion of `vecCross`. -/
theorem vecCross_def (a b : EuclideanSpace ℝ (Fin 3)) :
    vecCross a b = (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] := rfl

/-- Connection between `vecCross` and Mathlib's `crossProduct` on `Fin 3 → ℝ`. -/
theorem vecCross_eq_crossProduct (a b : EuclideanSpace ℝ (Fin 3)) :
    vecCross a b = (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      (crossProduct (WithLp.equiv 2 (Fin 3 → ℝ) a) (WithLp.equiv 2 (Fin 3 → ℝ) b)) := by
  ext i
  fin_cases i <;> rfl

@[simp, grind =]
theorem vecCross_apply_zero (a b : EuclideanSpace ℝ (Fin 3)) :
    vecCross a b 0 = a 1 * b 2 - a 2 * b 1 := rfl

@[simp, grind =]
theorem vecCross_apply_one (a b : EuclideanSpace ℝ (Fin 3)) :
    vecCross a b 1 = a 2 * b 0 - a 0 * b 2 := rfl

@[simp, grind =]
theorem vecCross_apply_two (a b : EuclideanSpace ℝ (Fin 3)) :
    vecCross a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

@[simp, grind =]
theorem vecCross_self (a : EuclideanSpace ℝ (Fin 3)) : vecCross a a = 0 := by
  ext i
  fin_cases i <;> simp [mul_comm]

theorem vecCross_anticomm (a b : EuclideanSpace ℝ (Fin 3)) :
    vecCross a b = -vecCross b a := by
  ext i
  fin_cases i <;> simp <;> ring

@[simp, grind =]
theorem vecCross_zero_left (b : EuclideanSpace ℝ (Fin 3)) : vecCross 0 b = 0 := by
  ext i
  fin_cases i <;> simp

@[simp, grind =]
theorem vecCross_zero_right (a : EuclideanSpace ℝ (Fin 3)) : vecCross a 0 = 0 := by
  ext i
  fin_cases i <;> simp

@[simp, grind =]
theorem vecCross_neg_left (a b : EuclideanSpace ℝ (Fin 3)) :
    vecCross (-a) b = -vecCross a b := by
  ext i
  fin_cases i <;> simp <;> ring

@[simp, grind =]
theorem vecCross_neg_right (a b : EuclideanSpace ℝ (Fin 3)) :
    vecCross a (-b) = -vecCross a b := by
  ext i
  fin_cases i <;> simp <;> ring

@[simp, grind =]
theorem vecCross_smul_left (c : ℝ) (a b : EuclideanSpace ℝ (Fin 3)) :
    vecCross (c • a) b = c • vecCross a b := by
  ext i
  fin_cases i <;> simp <;> ring

@[simp, grind =]
theorem vecCross_smul_right (c : ℝ) (a b : EuclideanSpace ℝ (Fin 3)) :
    vecCross a (c • b) = c • vecCross a b := by
  ext i
  fin_cases i <;> simp <;> ring

theorem vecCross_add_left (a₁ a₂ b : EuclideanSpace ℝ (Fin 3)) :
    vecCross (a₁ + a₂) b = vecCross a₁ b + vecCross a₂ b := by
  ext i
  fin_cases i <;> simp <;> ring

theorem vecCross_add_right (a b₁ b₂ : EuclideanSpace ℝ (Fin 3)) :
    vecCross a (b₁ + b₂) = vecCross a b₁ + vecCross a b₂ := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Right-handed cross product identity `e_r(φ) × e_φ(φ) = e_z`. -/
@[simp, grind =]
theorem vecCross_cylRadialVec_cylAzimuthVec (φ : ℝ) :
    vecCross (cylRadialVec φ) (cylAzimuthVec φ) = cylAxialVec := by
  ext i
  fin_cases i
  · simp
  · simp
  · simp [← sq, Real.cos_sq_add_sin_sq]

/-- Right-handed cross product identity `e_φ(φ) × e_z = e_r(φ)`. -/
@[simp, grind =]
theorem vecCross_cylAzimuthVec_cylAxialVec (φ : ℝ) :
    vecCross (cylAzimuthVec φ) cylAxialVec = cylRadialVec φ := by
  ext i
  fin_cases i <;> simp

/-- Right-handed cross product identity `e_z × e_r(φ) = e_φ(φ)`. -/
@[simp, grind =]
theorem vecCross_cylAxialVec_cylRadialVec (φ : ℝ) :
    vecCross cylAxialVec (cylRadialVec φ) = cylAzimuthVec φ := by
  ext i
  fin_cases i <;> simp

/-- Right-handed cross product identity `e_z × e_φ(φ) = -e_r(φ)`. -/
@[simp, grind =]
theorem vecCross_cylAxialVec_cylAzimuthVec (φ : ℝ) :
    vecCross cylAxialVec (cylAzimuthVec φ) = -cylRadialVec φ := by
  ext i
  fin_cases i <;> simp

/-- Right-handed cross product identity `e_r(φ) × e_z = -e_φ(φ)`. -/
@[simp, grind =]
theorem vecCross_cylRadialVec_cylAxialVec (φ : ℝ) :
    vecCross (cylRadialVec φ) cylAxialVec = -cylAzimuthVec φ := by
  ext i
  fin_cases i <;> simp

/-- Cylindrical-to-Cartesian coordinate map `(r, φ, z) ↦ (r cos φ, r sin φ, z)` into
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cylToCart (r φ z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![r * Real.cos φ, r * Real.sin φ, z]

/-- Definitional expansion of `cylToCart`. -/
theorem cylToCart_def (r φ z : ℝ) :
    cylToCart r φ z = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![r * Real.cos φ, r * Real.sin φ, z] :=
  rfl

@[simp, grind =]
theorem cylToCart_apply_zero (r φ z : ℝ) : cylToCart r φ z 0 = r * Real.cos φ := rfl

@[simp, grind =]
theorem cylToCart_apply_one (r φ z : ℝ) : cylToCart r φ z 1 = r * Real.sin φ := rfl

@[simp, grind =]
theorem cylToCart_apply_two (r φ z : ℝ) : cylToCart r φ z 2 = z := rfl

/-- Frame decomposition `cylToCart r φ z = r • e_r(φ) + z • e_z`. -/
theorem cylToCart_eq (r φ z : ℝ) :
    cylToCart r φ z = r • cylRadialVec φ + z • cylAxialVec := by
  ext i
  fin_cases i <;> simp

/-- Radial derivative `∂_r (cylToCart r φ z) = e_r(φ)`. -/
theorem hasDerivAt_cylToCart_r (r φ z : ℝ) :
    HasDerivAt (fun s ↦ cylToCart s φ z) (cylRadialVec φ) r := by
  have h : (fun s ↦ cylToCart s φ z) = fun s ↦ s • cylRadialVec φ + z • cylAxialVec :=
    funext fun s ↦ cylToCart_eq s φ z
  rw [h]
  simpa using ((hasDerivAt_id r).smul_const (cylRadialVec φ)).add_const (z • cylAxialVec)

/-- Azimuthal derivative `∂_φ (cylToCart r φ z) = r • e_φ(φ)`. -/
theorem hasDerivAt_cylToCart_phi (r φ z : ℝ) :
    HasDerivAt (fun ψ ↦ cylToCart r ψ z) (r • cylAzimuthVec φ) φ := by
  have h : (fun ψ ↦ cylToCart r ψ z) = fun ψ ↦ r • cylRadialVec ψ + z • cylAxialVec :=
    funext fun ψ ↦ cylToCart_eq r ψ z
  rw [h]
  exact ((hasDerivAt_cylRadialVec φ).const_smul r).add_const (z • cylAxialVec)

/-- Axial derivative `∂_z (cylToCart r φ z) = e_z`. -/
theorem hasDerivAt_cylToCart_z (r φ z : ℝ) :
    HasDerivAt (fun s ↦ cylToCart r φ s) cylAxialVec z := by
  have h : (fun s ↦ cylToCart r φ s) = fun s ↦ r • cylRadialVec φ + s • cylAxialVec :=
    funext fun s ↦ cylToCart_eq r φ s
  rw [h]
  simpa using ((hasDerivAt_id z).smul_const cylAxialVec).const_add (r • cylRadialVec φ)

/-- The 3D cylindrical fluid volume `𝒫_t` of radius `R` and height `H` in
`EuclideanSpace ℝ (Fin 3)`. -/
def pipeDomain (R H : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2 ∧ x 2 ∈ Icc 0 H}

/-- The bottom base `∂𝒫_{t1}` (`z = 0`) of the cylindrical fluid column. -/
def pipeBottomDomain (R : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2 ∧ x 2 = 0}

/-- The vertical lateral wall `∂𝒫_{t2}` (`r = R`) of the cylindrical fluid column. -/
def pipeWallDomain (R H : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ^ 2 + x 1 ^ 2 = R ^ 2 ∧ x 2 ∈ Icc 0 H}

/-- The top meniscus base `∂𝒫_{t3}` (`z = H`) of the cylindrical fluid column. -/
def pipeTopDomain (R H : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2 ∧ x 2 = H}

@[simp, grind =]
theorem mem_pipeDomain_iff {R H : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ pipeDomain R H ↔ x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2 ∧ x 2 ∈ Icc 0 H := Iff.rfl

@[simp, grind =]
theorem mem_pipeBottomDomain_iff {R : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ pipeBottomDomain R ↔ x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2 ∧ x 2 = 0 := Iff.rfl

@[simp, grind =]
theorem mem_pipeWallDomain_iff {R H : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ pipeWallDomain R H ↔ x 0 ^ 2 + x 1 ^ 2 = R ^ 2 ∧ x 2 ∈ Icc 0 H := Iff.rfl

@[simp, grind =]
theorem mem_pipeTopDomain_iff {R H : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ pipeTopDomain R H ↔ x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2 ∧ x 2 = H := Iff.rfl

theorem pipeBottomDomain_subset_pipeDomain {R H : ℝ} (hH : 0 ≤ H) :
    pipeBottomDomain R ⊆ pipeDomain R H := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  simp only [mem_Icc, hx.2]
  exact ⟨le_rfl, hH⟩

theorem pipeWallDomain_subset_pipeDomain (R H : ℝ) :
    pipeWallDomain R H ⊆ pipeDomain R H := by
  intro x hx
  exact ⟨hx.1.le, hx.2⟩

theorem pipeTopDomain_subset_pipeDomain {R H : ℝ} (hH : 0 ≤ H) :
    pipeTopDomain R H ⊆ pipeDomain R H := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  simp only [mem_Icc, hx.2]
  exact ⟨hH, le_rfl⟩

private lemma cylToCart_radius_sq (r φ z : ℝ) :
    cylToCart r φ z 0 ^ 2 + cylToCart r φ z 1 ^ 2 = r ^ 2 := by
  simp only [cylToCart_apply_zero, cylToCart_apply_one]
  calc
    (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by
      ring
    _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Cylindrical parameter boxes `r ∈ [0, R], z ∈ [0, H]` map into `pipeDomain R H`. -/
theorem cylToCart_mem_pipeDomain {R H r φ z : ℝ} (hr : r ∈ Icc 0 R) (hz : z ∈ Icc 0 H) :
    cylToCart r φ z ∈ pipeDomain R H := by
  refine ⟨?_, by simpa using hz⟩
  rw [cylToCart_radius_sq]
  exact pow_le_pow_left₀ hr.1 hr.2 2

/-- Cylindrical parameter disk `r ∈ [0, R], z = 0` maps into `pipeBottomDomain R`. -/
theorem cylToCart_mem_pipeBottomDomain {R r φ : ℝ} (hr : r ∈ Icc 0 R) :
    cylToCart r φ 0 ∈ pipeBottomDomain R := by
  refine ⟨?_, rfl⟩
  rw [cylToCart_radius_sq]
  exact pow_le_pow_left₀ hr.1 hr.2 2

/-- Cylindrical parameter lateral cylinder `r = R, z ∈ [0, H]` maps into `pipeWallDomain R H`. -/
theorem cylToCart_mem_pipeWallDomain {R H φ z : ℝ} (hz : z ∈ Icc 0 H) :
    cylToCart R φ z ∈ pipeWallDomain R H :=
  ⟨cylToCart_radius_sq R φ z, by simpa using hz⟩

/-- Cylindrical parameter top disk `r ∈ [0, R], z = H` maps into `pipeTopDomain R H`. -/
theorem cylToCart_mem_pipeTopDomain {R H r φ : ℝ} (hr : r ∈ Icc 0 R) :
    cylToCart r φ H ∈ pipeTopDomain R H := by
  refine ⟨?_, rfl⟩
  rw [cylToCart_radius_sq]
  exact pow_le_pow_left₀ hr.1 hr.2 2

end CylindricalGeometry

/-! ### 2. Local Balance Laws in Cylindrical Coordinates (Sec 2.2, Appendix A) -/

section LocalBalanceLaws

/-- A 3D velocity field built from cylindrical components `(v_r, v_φ, v_z)` on `(t, r, φ, z)`. -/
noncomputable def cylVectorField (vr vφ vz : ℝ → ℝ → ℝ → ℝ → ℝ) (t r φ z : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  vr t r φ z • cylRadialVec φ + vφ t r φ z • cylAzimuthVec φ + vz t r φ z • cylAxialVec

/-- Definitional expansion of `cylVectorField`. -/
theorem cylVectorField_def (vr vφ vz : ℝ → ℝ → ℝ → ℝ → ℝ) (t r φ z : ℝ) :
    cylVectorField vr vφ vz t r φ z =
      vr t r φ z • cylRadialVec φ + vφ t r φ z • cylAzimuthVec φ + vz t r φ z • cylAxialVec :=
  rfl

/-- Partial time derivative `∂_t f(t, r, φ, z)` of a scalar cylindrical field. -/
noncomputable def partialT (f : ℝ → ℝ → ℝ → ℝ → ℝ) (t r φ z : ℝ) : ℝ :=
  deriv (fun s ↦ f s r φ z) t

/-- Partial radial derivative `∂_r f(t, r, φ, z)` of a scalar cylindrical field. -/
noncomputable def partialR (f : ℝ → ℝ → ℝ → ℝ → ℝ) (t r φ z : ℝ) : ℝ :=
  deriv (fun s ↦ f t s φ z) r

/-- Partial azimuthal derivative `∂_φ f(t, r, φ, z)` of a scalar cylindrical field. -/
noncomputable def partialPhi (f : ℝ → ℝ → ℝ → ℝ → ℝ) (t r φ z : ℝ) : ℝ :=
  deriv (fun s ↦ f t r s z) φ

/-- Partial axial derivative `∂_z f(t, r, φ, z)` of a scalar cylindrical field. -/
noncomputable def partialZ (f : ℝ → ℝ → ℝ → ℝ → ℝ) (t r φ z : ℝ) : ℝ :=
  deriv (fun s ↦ f t r φ s) z

theorem partialT_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (t r φ z : ℝ) :
    partialT f t r φ z = deriv (fun s ↦ f s r φ z) t := rfl

theorem partialR_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (t r φ z : ℝ) :
    partialR f t r φ z = deriv (fun s ↦ f t s φ z) r := rfl

theorem partialPhi_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (t r φ z : ℝ) :
    partialPhi f t r φ z = deriv (fun s ↦ f t r s z) φ := rfl

theorem partialZ_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (t r φ z : ℝ) :
    partialZ f t r φ z = deriv (fun s ↦ f t r φ s) z := rfl

@[simp, grind =]
theorem partialT_zero (t r φ z : ℝ) :
    partialT (fun _ _ _ _ ↦ 0) t r φ z = 0 := by
  simp [partialT_def]

@[simp, grind =]
theorem partialR_zero (t r φ z : ℝ) :
    partialR (fun _ _ _ _ ↦ 0) t r φ z = 0 := by
  simp [partialR_def]

@[simp, grind =]
theorem partialPhi_zero (t r φ z : ℝ) :
    partialPhi (fun _ _ _ _ ↦ 0) t r φ z = 0 := by
  simp [partialPhi_def]

@[simp, grind =]
theorem partialZ_zero (t r φ z : ℝ) :
    partialZ (fun _ _ _ _ ↦ 0) t r φ z = 0 := by
  simp [partialZ_def]

/-- Cartesian 3D spatial divergence `∇ · u(x)` as the trace of the Fréchet derivative
`fderiv ℝ u x` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def spatialDiv3D (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (fderiv ℝ u x : _ →ₗ[ℝ] _)

/-- Definitional expansion of `spatialDiv3D`. -/
theorem spatialDiv3D_def (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv3D u x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (fderiv ℝ u x : _ →ₗ[ℝ] _) :=
  rfl

/-- Cartesian 3D curl `∇ × u(x)` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def spatialCurl3D (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![fderiv ℝ (fun y ↦ u y 2) x cartEy - fderiv ℝ (fun y ↦ u y 1) x cylAxialVec,
      fderiv ℝ (fun y ↦ u y 0) x cylAxialVec - fderiv ℝ (fun y ↦ u y 2) x cartEx,
      fderiv ℝ (fun y ↦ u y 1) x cartEx - fderiv ℝ (fun y ↦ u y 0) x cartEy]

/-- Definitional expansion of `spatialCurl3D`. -/
theorem spatialCurl3D_def (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialCurl3D u x = (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![fderiv ℝ (fun y ↦ u y 2) x cartEy - fderiv ℝ (fun y ↦ u y 1) x cylAxialVec,
        fderiv ℝ (fun y ↦ u y 0) x cylAxialVec - fderiv ℝ (fun y ↦ u y 2) x cartEx,
        fderiv ℝ (fun y ↦ u y 1) x cartEx - fderiv ℝ (fun y ↦ u y 0) x cartEy] := rfl

@[simp, grind =]
theorem spatialCurl3D_apply_zero (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialCurl3D u x 0 =
      fderiv ℝ (fun y ↦ u y 2) x cartEy - fderiv ℝ (fun y ↦ u y 1) x cylAxialVec := rfl

@[simp, grind =]
theorem spatialCurl3D_apply_one (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialCurl3D u x 1 =
      fderiv ℝ (fun y ↦ u y 0) x cylAxialVec - fderiv ℝ (fun y ↦ u y 2) x cartEx := rfl

@[simp, grind =]
theorem spatialCurl3D_apply_two (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialCurl3D u x 2 =
      fderiv ℝ (fun y ↦ u y 1) x cartEx - fderiv ℝ (fun y ↦ u y 0) x cartEy := rfl

private lemma fderiv_coord_apply {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x) (i : Fin 3)
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y ↦ u y i) x v = fderiv ℝ u x v i := by
  let proj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcomp : (fun y ↦ u y i) = proj ∘ u := rfl
  rw [hcomp, fderiv_comp x proj.differentiableAt hu, proj.fderiv]
  rfl

/-- Cylindrical divergence `(1 / r) ∂_r(r v_r) + (1 / r) ∂_φ v_φ + ∂_z v_z`
(`eq::MassBalanceCylindrical`). -/
noncomputable def cylDiv (vr vφ vz : ℝ → ℝ → ℝ → ℝ → ℝ) (t r φ z : ℝ) : ℝ :=
  r⁻¹ * partialR (fun t' r' φ' z' ↦ r' * vr t' r' φ' z') t r φ z +
    r⁻¹ * partialPhi vφ t r φ z +
    partialZ vz t r φ z

/-- Definitional expansion of `cylDiv`. -/
theorem cylDiv_def (vr vφ vz : ℝ → ℝ → ℝ → ℝ → ℝ) (t r φ z : ℝ) :
    cylDiv vr vφ vz t r φ z =
      r⁻¹ * partialR (fun t' r' φ' z' ↦ r' * vr t' r' φ' z') t r φ z +
        r⁻¹ * partialPhi vφ t r φ z +
        partialZ vz t r φ z := rfl

/-- Cylindrical convective derivative `(v · ∇) f = v_r ∂_r f + (v_φ / r) ∂_φ f + v_z ∂_z f`. -/
noncomputable def cylConvective (vr vφ vz f : ℝ → ℝ → ℝ → ℝ → ℝ) (t r φ z : ℝ) : ℝ :=
  vr t r φ z * partialR f t r φ z +
    (vφ t r φ z / r) * partialPhi f t r φ z +
    vz t r φ z * partialZ f t r φ z

/-- Definitional expansion of `cylConvective`. -/
theorem cylConvective_def (vr vφ vz f : ℝ → ℝ → ℝ → ℝ → ℝ) (t r φ z : ℝ) :
    cylConvective vr vφ vz f t r φ z =
      vr t r φ z * partialR f t r φ z +
        (vφ t r φ z / r) * partialPhi f t r φ z +
        vz t r φ z * partialZ f t r φ z := rfl

/-- Cylindrical scalar Laplacian `(1 / r) ∂_r(r ∂_r f) + (1 / r^2) ∂_φ^2 f + ∂_z^2 f`. -/
noncomputable def cylLaplacian (f : ℝ → ℝ → ℝ → ℝ → ℝ) (t r φ z : ℝ) : ℝ :=
  r⁻¹ * partialR (fun t' r' φ' z' ↦ r' * partialR f t' r' φ' z') t r φ z +
    (r ^ 2)⁻¹ * partialPhi (partialPhi f) t r φ z +
    partialZ (partialZ f) t r φ z

/-- Definitional expansion of `cylLaplacian`. -/
theorem cylLaplacian_def (f : ℝ → ℝ → ℝ → ℝ → ℝ) (t r φ z : ℝ) :
    cylLaplacian f t r φ z =
      r⁻¹ * partialR (fun t' r' φ' z' ↦ r' * partialR f t' r' φ' z') t r φ z +
        (r ^ 2)⁻¹ * partialPhi (partialPhi f) t r φ z +
        partialZ (partialZ f) t r φ z := rfl

/-- Pointwise cylindrical mass balance (`eq::MassBalanceCylindrical`): `cylDiv vr vφ vz = 0`. -/
def IsCylindricalMassBalance (vr vφ vz : ℝ → ℝ → ℝ → ℝ → ℝ) (t r φ z : ℝ) : Prop :=
  cylDiv vr vφ vz t r φ z = 0

@[simp, grind =]
theorem isCylindricalMassBalance_iff (vr vφ vz : ℝ → ℝ → ℝ → ℝ → ℝ) (t r φ z : ℝ) :
    IsCylindricalMassBalance vr vφ vz t r φ z ↔ cylDiv vr vφ vz t r φ z = 0 := Iff.rfl

/-- Pointwise cylindrical Navier–Stokes momentum balance (`eq::MomentumBalanceCylindrical`)
with density `ρ`, kinematic viscosity `ν`, and gravitational acceleration `g`. -/
def IsCylindricalMomentumBalance (ρ ν g : ℝ) (vr vφ vz p : ℝ → ℝ → ℝ → ℝ → ℝ)
    (t r φ z : ℝ) : Prop :=
  (partialT vr t r φ z + cylConvective vr vφ vz vr t r φ z - vφ t r φ z ^ 2 / r =
      -(1 / ρ) * partialR p t r φ z +
        ν * (cylLaplacian vr t r φ z - vr t r φ z / r ^ 2 -
          (2 / r ^ 2) * partialPhi vφ t r φ z)) ∧
  (partialT vφ t r φ z + cylConvective vr vφ vz vφ t r φ z + vr t r φ z * vφ t r φ z / r =
      -(1 / (ρ * r)) * partialPhi p t r φ z +
        ν * (cylLaplacian vφ t r φ z - vφ t r φ z / r ^ 2 +
          (2 / r ^ 2) * partialPhi vr t r φ z)) ∧
  (partialT vz t r φ z + cylConvective vr vφ vz vz t r φ z =
      -(1 / ρ) * partialZ p t r φ z + ν * cylLaplacian vz t r φ z - g)

theorem isCylindricalMomentumBalance_def (ρ ν g : ℝ) (vr vφ vz p : ℝ → ℝ → ℝ → ℝ → ℝ)
    (t r φ z : ℝ) :
    IsCylindricalMomentumBalance ρ ν g vr vφ vz p t r φ z ↔
      (partialT vr t r φ z + cylConvective vr vφ vz vr t r φ z - vφ t r φ z ^ 2 / r =
          -(1 / ρ) * partialR p t r φ z +
            ν * (cylLaplacian vr t r φ z - vr t r φ z / r ^ 2 -
              (2 / r ^ 2) * partialPhi vφ t r φ z)) ∧
      (partialT vφ t r φ z + cylConvective vr vφ vz vφ t r φ z + vr t r φ z * vφ t r φ z / r =
          -(1 / (ρ * r)) * partialPhi p t r φ z +
            ν * (cylLaplacian vφ t r φ z - vφ t r φ z / r ^ 2 +
              (2 / r ^ 2) * partialPhi vr t r φ z)) ∧
      (partialT vz t r φ z + cylConvective vr vφ vz vz t r φ z =
          -(1 / ρ) * partialZ p t r φ z + ν * cylLaplacian vz t r φ z - g) :=
  Iff.rfl

/-- Bridge from 3D Cartesian divergence `spatialDiv3D` to cylindrical divergence `cylDiv`
for a differentiable 3D velocity field matching `cylVectorField vr vφ vz t` at `r ≠ 0`. -/
theorem cylDiv_eq_spatialDiv3D {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {vr vφ vz : ℝ → ℝ → ℝ → ℝ → ℝ} {t r φ z : ℝ}
    (hr : r ≠ 0)
    (hu : DifferentiableAt ℝ u (cylToCart r φ z))
    (hmatch : ∀ r' φ' z', u (cylToCart r' φ' z') = cylVectorField vr vφ vz t r' φ' z')
    (hvr_r : DifferentiableAt ℝ (fun s ↦ vr t s φ z) r)
    (hvφ_r : DifferentiableAt ℝ (fun s ↦ vφ t s φ z) r)
    (hvz_r : DifferentiableAt ℝ (fun s ↦ vz t s φ z) r)
    (hvr_φ : DifferentiableAt ℝ (fun ψ ↦ vr t r ψ z) φ)
    (hvφ_φ : DifferentiableAt ℝ (fun ψ ↦ vφ t r ψ z) φ)
    (hvz_φ : DifferentiableAt ℝ (fun ψ ↦ vz t r ψ z) φ)
    (hvr_z : DifferentiableAt ℝ (fun s ↦ vr t r φ s) z)
    (hvφ_z : DifferentiableAt ℝ (fun s ↦ vφ t r φ s) z)
    (hvz_z : DifferentiableAt ℝ (fun s ↦ vz t r φ s) z) :
    spatialDiv3D u (cylToCart r φ z) = cylDiv vr vφ vz t r φ z := by
  rw [spatialDiv3D_def,
    LinearMap.trace_eq_sum_inner (fderiv ℝ u (cylToCart r φ z) : _ →ₗ[ℝ] _)
      (cylOrthonormalBasis φ),
    Fin.sum_univ_three]
  simp only [cylOrthonormalBasis_zero, cylOrthonormalBasis_one, cylOrthonormalBasis_two,
    ContinuousLinearMap.coe_coe]
  have hcomp_r : HasDerivAt (fun s ↦ cylVectorField vr vφ vz t s φ z)
      (fderiv ℝ u (cylToCart r φ z) (cylRadialVec φ)) r := by
    have h1 := hu.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_cylToCart_r r φ z)
    simpa [Function.comp_def, hmatch] using h1
  have hder_r : HasDerivAt (fun s ↦ cylVectorField vr vφ vz t s φ z)
      (partialR vr t r φ z • cylRadialVec φ + partialR vφ t r φ z • cylAzimuthVec φ +
        partialR vz t r φ z • cylAxialVec) r := by
    have h1 := hvr_r.hasDerivAt.smul_const (cylRadialVec φ)
    have h2 := hvφ_r.hasDerivAt.smul_const (cylAzimuthVec φ)
    have h3 := hvz_r.hasDerivAt.smul_const cylAxialVec
    exact (h1.add h2).add h3
  have hDr : fderiv ℝ u (cylToCart r φ z) (cylRadialVec φ) =
      partialR vr t r φ z • cylRadialVec φ + partialR vφ t r φ z • cylAzimuthVec φ +
        partialR vz t r φ z • cylAxialVec :=
    hcomp_r.unique hder_r
  have hcomp_φ : HasDerivAt (fun ψ ↦ cylVectorField vr vφ vz t r ψ z)
      (fderiv ℝ u (cylToCart r φ z) (r • cylAzimuthVec φ)) φ := by
    have h1 := hu.hasFDerivAt.comp_hasDerivAt φ (hasDerivAt_cylToCart_phi r φ z)
    simpa [Function.comp_def, hmatch] using h1
  have hder_φ : HasDerivAt (fun ψ ↦ cylVectorField vr vφ vz t r ψ z)
      ((vr t r φ z • cylAzimuthVec φ + partialPhi vr t r φ z • cylRadialVec φ) +
        (vφ t r φ z • (-cylRadialVec φ) + partialPhi vφ t r φ z • cylAzimuthVec φ) +
        partialPhi vz t r φ z • cylAxialVec) φ := by
    have h1 := hvr_φ.hasDerivAt.smul (hasDerivAt_cylRadialVec φ)
    have h2 := hvφ_φ.hasDerivAt.smul (hasDerivAt_cylAzimuthVec φ)
    have h3 := hvz_φ.hasDerivAt.smul_const cylAxialVec
    exact (h1.add h2).add h3
  have hDφ : r • fderiv ℝ u (cylToCart r φ z) (cylAzimuthVec φ) =
      (vr t r φ z • cylAzimuthVec φ + partialPhi vr t r φ z • cylRadialVec φ) +
        (vφ t r φ z • (-cylRadialVec φ) + partialPhi vφ t r φ z • cylAzimuthVec φ) +
        partialPhi vz t r φ z • cylAxialVec := by
    rw [← map_smul]
    exact hcomp_φ.unique hder_φ
  have hcomp_z : HasDerivAt (fun s ↦ cylVectorField vr vφ vz t r φ s)
      (fderiv ℝ u (cylToCart r φ z) cylAxialVec) z := by
    have h1 := hu.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_cylToCart_z r φ z)
    simpa [Function.comp_def, hmatch] using h1
  have hder_z : HasDerivAt (fun s ↦ cylVectorField vr vφ vz t r φ s)
      (partialZ vr t r φ z • cylRadialVec φ + partialZ vφ t r φ z • cylAzimuthVec φ +
        partialZ vz t r φ z • cylAxialVec) z := by
    have h1 := hvr_z.hasDerivAt.smul_const (cylRadialVec φ)
    have h2 := hvφ_z.hasDerivAt.smul_const (cylAzimuthVec φ)
    have h3 := hvz_z.hasDerivAt.smul_const cylAxialVec
    exact (h1.add h2).add h3
  have hDz : fderiv ℝ u (cylToCart r φ z) cylAxialVec =
      partialZ vr t r φ z • cylRadialVec φ + partialZ vφ t r φ z • cylAzimuthVec φ +
        partialZ vz t r φ z • cylAxialVec :=
    hcomp_z.unique hder_z
  have ht1 : ⟪cylRadialVec φ, fderiv ℝ u (cylToCart r φ z) (cylRadialVec φ)⟫ =
      partialR vr t r φ z := by
    rw [hDr, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, real_inner_self_eq_norm_sq, norm_cylRadialVec,
      inner_cylRadialVec_cylAzimuthVec, inner_cylRadialVec_cylAxialVec]
    ring
  have ht2 : ⟪cylAzimuthVec φ, fderiv ℝ u (cylToCart r φ z) (cylAzimuthVec φ)⟫ =
      r⁻¹ * (vr t r φ z + partialPhi vφ t r φ z) := by
    have hsmul : fderiv ℝ u (cylToCart r φ z) (cylAzimuthVec φ) =
        r⁻¹ • (r • fderiv ℝ u (cylToCart r φ z) (cylAzimuthVec φ)) := by
      rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
    rw [hsmul, inner_smul_right, hDφ]
    simp only [inner_add_right, inner_smul_right, inner_neg_right, inner_cylAzimuthVec_cylRadialVec,
      inner_cylAzimuthVec_cylAxialVec, real_inner_self_eq_norm_sq, norm_cylAzimuthVec]
    ring
  have ht3 : ⟪cylAxialVec, fderiv ℝ u (cylToCart r φ z) cylAxialVec⟫ = partialZ vz t r φ z := by
    rw [hDz, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, real_inner_self_eq_norm_sq, norm_cylAxialVec,
      inner_cylAxialVec_cylRadialVec, inner_cylAxialVec_cylAzimuthVec]
    ring
  have hprod : partialR (fun t' r' φ' z' ↦ r' * vr t' r' φ' z') t r φ z =
      vr t r φ z + r * partialR vr t r φ z := by
    have hd : HasDerivAt (fun s ↦ s * vr t s φ z) (1 * vr t r φ z + r * partialR vr t r φ z) r :=
      (hasDerivAt_id r).mul hvr_r.hasDerivAt
    simpa [partialR_def] using hd.deriv
  rw [ht1, ht2, ht3, cylDiv_def, hprod]
  field_simp
  ring

/-- Under `v_r ≡ 0` and `v_φ ≡ 0` (`eq::VelocityAssumptions`), the cylindrical continuity
equation (`eq::MassBalanceCylindrical`) simplifies to `∂_z v_z = 0` (`eq::VelocityField`). -/
theorem cylDiv_of_axiallyParallel {vr vφ vz : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hvr : ∀ t r φ z, vr t r φ z = 0) (hvφ : ∀ t r φ z, vφ t r φ z = 0)
    (t r φ z : ℝ) :
    cylDiv vr vφ vz t r φ z = partialZ vz t r φ z := by
  rw [cylDiv_def, partialR_def, partialPhi_def]
  have hr0 : deriv (fun s ↦ s * vr t s φ z) r = 0 := by
    simp [hvr]
  have hφ0 : deriv (fun ψ ↦ vφ t r ψ z) φ = 0 := by
    simp [hvφ]
  rw [hr0, hφ0]
  ring

/-- For an axially parallel 3D velocity field `u x = w x • e_z` matching `v_z` along the axis
(including at `r = 0`), the 3D divergence `∇ · u` vanishes iff `∂_z v_z = 0`. -/
theorem spatialDiv3D_axiallyParallel_eq_zero_iff
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3) → ℝ} {vz : ℝ → ℝ → ℝ → ℝ → ℝ} {t r φ z : ℝ}
    (hu : DifferentiableAt ℝ u (cylToCart r φ z))
    (hax : ∀ y, u y = w y • cylAxialVec)
    (hmatch : ∀ s, w (cylToCart r φ s) = vz t r φ s) :
    spatialDiv3D u (cylToCart r φ z) = 0 ↔ partialZ vz t r φ z = 0 := by
  rw [spatialDiv3D_def,
    LinearMap.trace_eq_sum_inner (fderiv ℝ u (cylToCart r φ z) : _ →ₗ[ℝ] _)
      (EuclideanSpace.basisFun (Fin 3) ℝ),
    Fin.sum_univ_three]
  have hb0 : EuclideanSpace.basisFun (Fin 3) ℝ 0 = cartEx := by
    ext j; fin_cases j <;> simp
  have hb1 : EuclideanSpace.basisFun (Fin 3) ℝ 1 = cartEy := by
    ext j; fin_cases j <;> simp
  have hb2 : EuclideanSpace.basisFun (Fin 3) ℝ 2 = cylAxialVec := by
    ext j; fin_cases j <;> simp
  have h0 : fderiv ℝ (fun y ↦ u y 0) (cylToCart r φ z) = 0 := by
    have hfun : (fun y ↦ u y 0) = fun _ ↦ 0 := funext fun y ↦ by simp [hax y]
    rw [hfun]
    simp
  have h1 : fderiv ℝ (fun y ↦ u y 1) (cylToCart r φ z) = 0 := by
    have hfun : (fun y ↦ u y 1) = fun _ ↦ 0 := funext fun y ↦ by simp [hax y]
    rw [hfun]
    simp
  have hproj2 : DifferentiableAt ℝ (EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (u (cylToCart r φ z)) :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt
  have hcomp_z : HasDerivAt (fun s ↦ u (cylToCart r φ s) 2)
      (fderiv ℝ (fun y ↦ u y 2) (cylToCart r φ z) cylAxialVec) z :=
    (hproj2.comp _ hu).hasFDerivAt.comp_hasDerivAt z (hasDerivAt_cylToCart_z r φ z)
  have hfun_z : (fun s ↦ u (cylToCart r φ s) 2) = fun s ↦ vz t r φ s := by
    ext s
    simp [hax, hmatch]
  rw [hfun_z] at hcomp_z
  have h2eq : fderiv ℝ (fun y ↦ u y 2) (cylToCart r φ z) cylAxialVec = partialZ vz t r φ z :=
    hcomp_z.deriv.symm
  have ht0 : ⟪cartEx, fderiv ℝ u (cylToCart r φ z) cartEx⟫ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    have hc : fderiv ℝ u (cylToCart r φ z) cartEx 0 = 0 := by
      rw [← fderiv_coord_apply hu 0 cartEx, h0]
      rfl
    simp [hc]
  have ht1 : ⟪cartEy, fderiv ℝ u (cylToCart r φ z) cartEy⟫ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    have hc : fderiv ℝ u (cylToCart r φ z) cartEy 1 = 0 := by
      rw [← fderiv_coord_apply hu 1 cartEy, h1]
      rfl
    simp [hc]
  have ht2 : ⟪cylAxialVec, fderiv ℝ u (cylToCart r φ z) cylAxialVec⟫ = partialZ vz t r φ z := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, cylAxialVec_apply_zero, cylAxialVec_apply_one,
      cylAxialVec_apply_two, mul_zero, add_zero, zero_add, mul_one]
    rw [← fderiv_coord_apply hu 2, h2eq]
  simp only [hb0, hb1, hb2, ContinuousLinearMap.coe_coe, ht0, ht1, ht2, zero_add]

/-- Under `∂_z v_z = 0` on `[0, H]` and axial symmetry `∂_φ v_z = 0` on `ℝ`, `v_z` is
independent of `(z, φ)` (`eq::VelocityField-Local`). -/
theorem vz_indep_z_phi_of_partialZ_partialPhi_zero {vz : ℝ → ℝ → ℝ → ℝ → ℝ} {t r H : ℝ}
    (hdiff_z : ∀ φ, ∀ z ∈ Icc 0 H, DifferentiableAt ℝ (fun s ↦ vz t r φ s) z)
    (hdiff_φ : ∀ φ z, DifferentiableAt ℝ (fun ψ ↦ vz t r ψ z) φ)
    (hdz : ∀ φ, ∀ z ∈ Icc 0 H, partialZ vz t r φ z = 0)
    (hdφ : ∀ φ z, partialPhi vz t r φ z = 0)
    {φ₁ φ₂ z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Icc 0 H) (hz₂ : z₂ ∈ Icc 0 H) :
    vz t r φ₁ z₁ = vz t r φ₂ z₂ := by
  have hz_eq : vz t r φ₁ z₁ = vz t r φ₁ z₂ := by
    have hle := (convex_Icc 0 H).norm_image_sub_le_of_norm_deriv_le (C := 0) (hdiff_z φ₁)
      (fun s hs ↦ by
        have hs0 := hdz φ₁ s hs
        rw [partialZ_def] at hs0
        simp [hs0])
      hz₂ hz₁
    simpa [sub_eq_zero] using hle
  have hφ_eq : vz t r φ₁ z₂ = vz t r φ₂ z₂ :=
    is_const_of_deriv_eq_zero (fun ψ ↦ hdiff_φ ψ z₂) (fun ψ ↦ hdφ ψ z₂) φ₁ φ₂
  exact hz_eq.trans hφ_eq

/-- Under cylindrical momentum balance (`eq::MomentumBalanceCylindrical`) and
`v_r ≡ 0, v_φ ≡ 0` (`eq::VelocityAssumptions`), the radial and azimuthal pressure derivatives
vanish: `∂_r p = 0` and `∂_φ p = 0`. -/
theorem pressure_partial_eq_zero_of_cylMomentum {ρ ν g : ℝ} {vr vφ vz p : ℝ → ℝ → ℝ → ℝ → ℝ}
    {t r φ z : ℝ} (hρ : ρ ≠ 0) (hr : r ≠ 0)
    (hmom : IsCylindricalMomentumBalance ρ ν g vr vφ vz p t r φ z)
    (hvr : ∀ t' r' φ' z', vr t' r' φ' z' = 0)
    (hvφ : ∀ t' r' φ' z', vφ t' r' φ' z' = 0) :
    partialR p t r φ z = 0 ∧ partialPhi p t r φ z = 0 := by
  have hm := (isCylindricalMomentumBalance_def ρ ν g vr vφ vz p t r φ z).mp hmom
  have hvr_zero : vr = fun _ _ _ _ ↦ 0 := funext fun a ↦ funext fun b ↦
    funext fun c ↦ funext (hvr a b c)
  have hvφ_zero : vφ = fun _ _ _ _ ↦ 0 := funext fun a ↦ funext fun b ↦
    funext fun c ↦ funext (hvφ a b c)
  subst hvr_zero hvφ_zero
  have hLvr : cylLaplacian (fun _ _ _ _ ↦ 0) t r φ z = 0 := by
    simp [cylLaplacian_def, partialR_def, partialPhi_def, partialZ_def]
  have hCvr : cylConvective (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) vz
      (fun _ _ _ _ ↦ 0) t r φ z = 0 := by
    simp [cylConvective_def]
  have hradial := hm.1
  have hazim := hm.2.1
  simp only [partialT_zero, hCvr, hLvr, partialPhi_zero, zero_pow two_ne_zero, zero_div,
    sub_zero, mul_zero, add_zero] at hradial hazim
  have hpr : partialR p t r φ z = 0 := by
    have hinv : -(1 / ρ) ≠ 0 := by simp [hρ]
    exact mul_left_cancel₀ hinv (hradial.symm.trans (mul_zero _).symm)
  have hpφ : partialPhi p t r φ z = 0 := by
    have hinv : -(1 / (ρ * r)) ≠ 0 := by simp [hρ, hr]
    exact mul_left_cancel₀ hinv (hazim.symm.trans (mul_zero _).symm)
  exact ⟨hpr, hpφ⟩

/-- Full reduction of the cylindrical momentum balance (`eq::MomentumBalanceCylindrical`) under
`v_r ≡ 0, v_φ ≡ 0, ∂_z v_z ≡ 0, ∂_φ v_z ≡ 0`. -/
theorem cylMomentum_reduced_of_axiallyParallel {ρ ν g : ℝ} {vr vφ vz p : ℝ → ℝ → ℝ → ℝ → ℝ}
    {t r φ z : ℝ} (hρ : ρ ≠ 0) (hr : r ≠ 0)
    (hmom : IsCylindricalMomentumBalance ρ ν g vr vφ vz p t r φ z)
    (hvr : ∀ t' r' φ' z', vr t' r' φ' z' = 0)
    (hvφ : ∀ t' r' φ' z', vφ t' r' φ' z' = 0)
    (hdz : ∀ s, partialZ vz t r φ s = 0)
    (hdφ : ∀ ψ, partialPhi vz t r ψ z = 0) :
    partialR p t r φ z = 0 ∧ partialPhi p t r φ z = 0 ∧
      partialT vz t r φ z = -(1 / ρ) * partialZ p t r φ z +
        ν * (r⁻¹ * partialR (fun t' r' φ' z' ↦ r' * partialR vz t' r' φ' z') t r φ z) - g := by
  have hp := pressure_partial_eq_zero_of_cylMomentum hρ hr hmom hvr hvφ
  have hax := ((isCylindricalMomentumBalance_def ρ ν g vr vφ vz p t r φ z).mp hmom).2.2
  have hconv : cylConvective vr vφ vz vz t r φ z = 0 := by
    rw [cylConvective_def, hvr, hvφ, hdz z]
    ring
  have hdφ2 : partialPhi (partialPhi vz) t r φ z = 0 := by
    rw [partialPhi_def]
    have hfun : (fun s ↦ partialPhi vz t r s z) = 0 := funext hdφ
    rw [hfun]
    simp
  have hdz2 : partialZ (partialZ vz) t r φ z = 0 := by
    rw [partialZ_def]
    have hfun : (fun s ↦ partialZ vz t r φ s) = 0 := funext hdz
    rw [hfun]
    simp
  have hlap : cylLaplacian vz t r φ z =
      r⁻¹ * partialR (fun t' r' φ' z' ↦ r' * partialR vz t' r' φ' z') t r φ z := by
    rw [cylLaplacian_def, hdφ2, hdz2]
    ring
  rw [hconv, hlap, add_zero] at hax
  exact ⟨hp.1, hp.2, hax⟩

/-- Under stationary pressure, cylindrical momentum balance (`eq::MomentumBalanceCylindrical`),
and `v_r ≡ 0, v_φ ≡ 0`, the pressure field depends only on `z` (`eq::PressureField`). -/
theorem pressure_depends_only_on_z {ρ ν g R : ℝ} {vr vφ vz p : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hρ : ρ ≠ 0) (hR : 0 < R)
    (hstat : ∀ t r φ z, p t r φ z = p 0 r φ z)
    (hcont_r : ∀ φ z, ContinuousOn (fun r ↦ p 0 r φ z) (Icc 0 R))
    (hdiff_r : ∀ φ z, ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (fun s ↦ p 0 s φ z) r)
    (hdiff_φ : ∀ r ∈ Ioo 0 R, ∀ φ z, DifferentiableAt ℝ (fun ψ ↦ p 0 r ψ z) φ)
    (hmom : ∀ r ∈ Ioo 0 R, ∀ φ z, IsCylindricalMomentumBalance ρ ν g vr vφ vz p 0 r φ z)
    (hvr : ∀ t r φ z, vr t r φ z = 0)
    (hvφ : ∀ t r φ z, vφ t r φ z = 0) :
    ∃ pZ : ℝ → ℝ, ∀ t, ∀ r ∈ Icc 0 R, ∀ φ z, p t r φ z = pZ z := by
  refine ⟨fun z ↦ p 0 0 0 z, fun t r hr φ z ↦ ?_⟩
  rw [hstat t r φ z]
  have hconst_r : ∀ ψ s, s ∈ Ioo 0 R → p 0 s ψ z = p 0 (R / 2) ψ z := by
    intro ψ s hs
    have hmem : R / 2 ∈ Ioo 0 R := ⟨by linarith, by linarith⟩
    refine (isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 R).isPreconnected
      (fun u hu ↦ (hdiff_r ψ z u hu).differentiableWithinAt) (fun u hu ↦ ?_) hs hmem)
    exact (pressure_partial_eq_zero_of_cylMomentum hρ hu.1.ne' (hmom u hu ψ z) hvr hvφ).1
  have hconst_r_closed : ∀ ψ s, s ∈ Icc 0 R → p 0 s ψ z = p 0 (R / 2) ψ z := by
    intro ψ s hs
    have hcl : Icc 0 R = closure (Ioo 0 R) := (closure_Ioo hR.ne).symm
    have hsub : Ioo 0 R ⊆ (fun u ↦ p 0 u ψ z) ⁻¹' {p 0 (R / 2) ψ z} :=
      fun u hu ↦ hconst_r ψ u hu
    have hpre : IsClosed ((Icc 0 R) ∩ (fun u ↦ p 0 u ψ z) ⁻¹' {p 0 (R / 2) ψ z}) :=
      (hcont_r ψ z).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hsub_icc : Ioo 0 R ⊆ Icc 0 R ∩ (fun u ↦ p 0 u ψ z) ⁻¹' {p 0 (R / 2) ψ z} :=
      fun u hu ↦ ⟨Ioo_subset_Icc_self hu, hsub hu⟩
    have hclos := hpre.closure_subset_iff.mpr hsub_icc
    rw [← hcl] at hclos
    exact (hclos hs).2
  have hmem_mid : R / 2 ∈ Ioo 0 R := ⟨by linarith, by linarith⟩
  have hconst_φ : p 0 (R / 2) φ z = p 0 (R / 2) 0 z := by
    refine is_const_of_deriv_eq_zero (fun ψ ↦ hdiff_φ (R / 2) hmem_mid ψ z) (fun ψ ↦ ?_) φ 0
    exact (pressure_partial_eq_zero_of_cylMomentum hρ hmem_mid.1.ne'
      (hmom (R / 2) hmem_mid ψ z) hvr hvφ).2
  have hzero_mem : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, hR.le⟩
  calc
    p 0 r φ z = p 0 (R / 2) φ z := hconst_r_closed φ r hr
    _ = p 0 (R / 2) 0 z := hconst_φ
    _ = p 0 0 0 z := (hconst_r_closed 0 0 hzero_mem).symm


/-- Directional derivative of an axially parallel 3D velocity field
`u(cylToCart r φ z) = vz r • e_z` along `e_r(φ)`. -/
theorem fderiv_axiallyParallel_cylRadialVec
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {vz : ℝ → ℝ} {r φ z : ℝ}
    (hu : DifferentiableAt ℝ u (cylToCart r φ z))
    (hmatch : ∀ r' φ' z', u (cylToCart r' φ' z') = vz r' • cylAxialVec)
    (hvz : DifferentiableAt ℝ vz r) :
    fderiv ℝ u (cylToCart r φ z) (cylRadialVec φ) = deriv vz r • cylAxialVec := by
  have h1 := hu.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_cylToCart_r r φ z)
  have hfun : (u ∘ fun s ↦ cylToCart s φ z) = fun s ↦ vz s • cylAxialVec :=
    funext fun s ↦ hmatch s φ z
  rw [hfun] at h1
  exact h1.unique (hvz.hasDerivAt.smul_const cylAxialVec)

/-- Directional derivative of an axially parallel 3D velocity field
`u(cylToCart r φ z) = vz r • e_z` along `e_φ(φ)` at `r ≠ 0`. -/
theorem fderiv_axiallyParallel_cylAzimuthVec
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {vz : ℝ → ℝ} {r φ z : ℝ}
    (hr : r ≠ 0) (hu : DifferentiableAt ℝ u (cylToCart r φ z))
    (hmatch : ∀ r' φ' z', u (cylToCart r' φ' z') = vz r' • cylAxialVec) :
    fderiv ℝ u (cylToCart r φ z) (cylAzimuthVec φ) = 0 := by
  have h1 := hu.hasFDerivAt.comp_hasDerivAt φ (hasDerivAt_cylToCart_phi r φ z)
  have hfun : (u ∘ fun ψ ↦ cylToCart r ψ z) = fun _ ↦ vz r • cylAxialVec :=
    funext fun ψ ↦ hmatch r ψ z
  rw [hfun] at h1
  have h0 : r • fderiv ℝ u (cylToCart r φ z) (cylAzimuthVec φ) = 0 := by
    rw [← map_smul]
    exact h1.unique (hasDerivAt_const φ (vz r • cylAxialVec))
  exact (smul_eq_zero.mp h0).resolve_left hr

/-- Directional derivative of an axially parallel 3D velocity field
`u(cylToCart r φ z) = vz r • e_z` along `e_z`. -/
theorem fderiv_axiallyParallel_cylAxialVec
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {vz : ℝ → ℝ} {r φ z : ℝ}
    (hu : DifferentiableAt ℝ u (cylToCart r φ z))
    (hmatch : ∀ r' φ' z', u (cylToCart r' φ' z') = vz r' • cylAxialVec) :
    fderiv ℝ u (cylToCart r φ z) cylAxialVec = 0 := by
  have h1 := hu.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_cylToCart_z r φ z)
  have hfun : (u ∘ fun s ↦ cylToCart r φ s) = fun _ ↦ vz r • cylAxialVec :=
    funext fun s ↦ hmatch r φ s
  rw [hfun] at h1
  exact h1.unique (hasDerivAt_const z (vz r • cylAxialVec))

/-- 3D curl of an axially parallel 3D velocity field `u(cylToCart r φ z) = vz r • e_z`
at `r ≠ 0`: `∇ × u = -(∂_r v_z) e_φ(φ)`. -/
theorem spatialCurl3D_axiallyParallel
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {vz : ℝ → ℝ} {r φ z : ℝ}
    (hr : r ≠ 0) (hu : DifferentiableAt ℝ u (cylToCart r φ z))
    (hax : ∀ y, ∃ w : ℝ, u y = w • cylAxialVec)
    (hmatch : ∀ r' φ' z', u (cylToCart r' φ' z') = vz r' • cylAxialVec)
    (hvz : DifferentiableAt ℝ vz r) :
    spatialCurl3D u (cylToCart r φ z) = (-(deriv vz r)) • cylAzimuthVec φ := by
  have hu0 : ∀ y, u y 0 = 0 := fun y ↦ by obtain ⟨w, hw⟩ := hax y; simp [hw]
  have hu1 : ∀ y, u y 1 = 0 := fun y ↦ by obtain ⟨w, hw⟩ := hax y; simp [hw]
  have hD0_0 : fderiv ℝ (fun y ↦ u y 0) (cylToCart r φ z) = 0 := by
    have hfun : (fun y ↦ u y 0) = fun _ ↦ 0 := funext hu0
    rw [hfun]
    simp
  have hD1_0 : fderiv ℝ (fun y ↦ u y 1) (cylToCart r φ z) = 0 := by
    have hfun : (fun y ↦ u y 1) = fun _ ↦ 0 := funext hu1
    rw [hfun]
    simp
  have hDr := fderiv_axiallyParallel_cylRadialVec hu hmatch hvz
  have hDφ := fderiv_axiallyParallel_cylAzimuthVec hr hu hmatch
  have hD_ex : fderiv ℝ u (cylToCart r φ z) cartEx =
      (Real.cos φ * deriv vz r) • cylAxialVec := by
    rw [cartEx_eq_cyl φ, map_sub, map_smul, map_smul, hDr, hDφ, smul_zero, sub_zero, smul_smul]
  have hD_ey : fderiv ℝ u (cylToCart r φ z) cartEy =
      (Real.sin φ * deriv vz r) • cylAxialVec := by
    rw [cartEy_eq_cyl φ, map_add, map_smul, map_smul, hDr, hDφ, smul_zero, add_zero, smul_smul]
  ext i
  fin_cases i
  · change spatialCurl3D u (cylToCart r φ z) 0 = (-(deriv vz r) • cylAzimuthVec φ) 0
    rw [spatialCurl3D_apply_zero, hD1_0, zero_apply, sub_zero,
      fderiv_coord_apply hu 2 cartEy, hD_ey]
    simp; ring
  · change spatialCurl3D u (cylToCart r φ z) 1 = (-(deriv vz r) • cylAzimuthVec φ) 1
    rw [spatialCurl3D_apply_one, hD0_0, zero_apply, zero_sub,
      fderiv_coord_apply hu 2 cartEx, hD_ex]
    simp; ring
  · change spatialCurl3D u (cylToCart r φ z) 2 = (-(deriv vz r) • cylAzimuthVec φ) 2
    simp [hD0_0, hD1_0]

end LocalBalanceLaws

end CapillaryRiseWithSlip
